import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2568379 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3440987) (lf 90119) (lf 90119)) (lf 7046766631) (lf 12953526449) (lf 128108608643271)) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (lf 1360113478899417102) (lf 120410416439435) (lf 131957301805228)) (node (node (lf 47832447000599) (lf 128655343566906) (lf 47832447000599) (lf 47832447000599)) (lf 133603213598867) (lf 133605092909203) (lf 7852630077)) (node (lf 103914386137229) (lf 136901614297241) (lf 120410617757850) (lf 3457325))) (node (node (node (lf 11208302727) (lf 3457383) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 56629748359175) (lf 13282196222757367775272)) (node (node (lf 113811198697611) (lf 102264782405656) (lf 113811198697611) (lf 113811198697611)) (lf 26941189333009) (lf 15906480331) (lf 64329148555347)) (node (node (lf 31338296188951) (lf 131955220676686) (lf 31338296188951) (lf 31338296188951)) (lf 12148170901) (lf 14832803989) (lf 8657969249)) (node (lf 53330676293661) (lf 1414163272302936090) (lf 123709890977997) (lf 3424567))) (node (node (node (lf 110512261177481) (lf 3408241) (lf 110512261177481) (lf 110512261177481)) (lf 129205167055019) (lf 127008023044231) (lf 59930565173323)) (node (node (lf 6493974569610265067656) (lf 123155772080156) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 13893189774) (lf 2007157)) (node (node (lf 828750302635262088) (lf 128658296356966) (lf 828750302635262088) (lf 828750302635262088)) (lf 1396146124410372118) (lf 14430126230) (lf 3547567)) (node (lf 123708011454609) (lf 4094124061) (lf 6376054863) (lf 3473729))) (node (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 50033081294923) (lf 1941613)) (node (node (lf 12013723795) (lf 1982578) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 63227757764691) (lf 2039929)) (node (lf 837755303000948874) (lf 31339772715033) (lf 66526426767385) (lf 3293473)) (node (lf 56628540137479) (lf 1581231) (lf 63229100089443) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 89464347826477860678582280) (lf 869298094524989600) (lf 1044962122311188646)) (node (node (lf 1171471) (lf 1179664) (lf 1171471) (lf 1171471)) (lf 97318524510351) (lf 981897982156300426) (lf 13577380161132188991568)) (node (node (lf 10256777027746147745798) (lf 113262583201856) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 1089973376620322962) (lf 1089988771796639890) (lf 1711438234930479164)) (node (lf 6936696433977169445004) (lf 106115288604825) (lf 6510321755) (lf 3457327))) (node (node (node (lf 13355835527) (lf 3309929) (lf 13355835527) (lf 13355835527)) (lf 32438747488267) (lf 56630687883271) (lf 132506789404841)) (node (node (lf 927837190414786694) (lf 123155503644696) (lf 927837190414786694) (lf 927837190414786694)) (lf 62125695688721) (lf 15906480269) (lf 1666395641519816786)) (node (node (lf 84628054252200188107210760) (lf 131955757547606) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 16443187381) (lf 52232775721043) (lf 3187075)) (node (lf 53330676293649) (lf 12550824107) (lf 123709890928797) (lf 3211577))) (node (node (node (lf 900812294652502150) (lf 3359091) (lf 900812294652502150) (lf 900812294652502150)) (lf 1053944579064430763) (lf 1646665) (lf 1630362445917470762)) (node (node (lf 792721505079378056) (lf 136349911810076) (lf 792721505079378056) (lf 792721505079378056)) (lf 106114751766673) (lf 53331750412361) (lf 7852679253)) (node (node (lf 50031738724379) (lf 131957099724906) (lf 50031738724379) (lf 50031738724379)) (lf 12416639143) (lf 53332287348821) (lf 3490065)) (node (lf 160532187676712) (lf 4094074909) (lf 53332555735073) (lf 3178821))) (node (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 58829174300683) (lf 7315742765)) (node (node (lf 14161436819) (lf 102266795671606) (lf 14161436819) (lf 14161436819)) (lf 32439284424723) (lf 63227757748243) (lf 66527500640313)) (node (lf 1286173) (lf 66524816023605) (lf 12765570287955625001034) (lf 3260709)) (node (lf 100616656707719) (lf 105565600006318) (lf 133606435250403) (lf 3490127)))) (node (node (node (node (lf 1543626759) (lf 3490145) (lf 1543626759) (lf 1543626759)) (lf 15637749927) (lf 1679561) (lf 66528037642343)) (node (node (lf 43433863536651) (lf 105562780467216) (lf 43433863536651) (lf 43433863536651)) (lf 11745452199) (lf 5436448843) (lf 132507057856689)) (node (node (lf 118207768879239) (lf 126456722931776) (lf 118207768879239) (lf 118207768879239)) (lf 3557187605) (lf 7852433491) (lf 25636634718)) (node (lf 8117414155484147122316) (lf 7084382990303170461848) (lf 6510321749) (lf 3309873))) (node (node (node (lf 13745036271623) (lf 3441003) (lf 13745036271623) (lf 13745036271623)) (lf 10994520702001000833034) (lf 127007486189767) (lf 136905372803273)) (node (node (lf 44532435656719) (lf 133051108442136) (lf 44532435656719) (lf 44532435656719)) (lf 62126769446929) (lf 43435743043599) (lf 134706483716307)) (node (node (lf 101715094462601) (lf 128657491050586) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759956) (lf 52232641470487) (lf 3285391)) (node (lf 106113677893785) (lf 35738222026805) (lf 1008927827197264028) (lf 3391803))) (node (node (node (lf 5033287691) (lf 3506547) (lf 5033287691) (lf 5033287691)) (lf 1417261) (lf 5973352521) (lf 130307900334251)) (node (node (lf 3422740499) (lf 1572928) (lf 3422740499) (lf 3422740499)) (lf 132504104607913) (lf 62127843434513) (lf 13724918087124272185396)) (node (node (lf 10404368996933625331722) (lf 136355683172466) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 828762948696850582) (lf 53332287348761) (lf 3490073)) (node (lf 12081004712) (lf 103916399665309) (lf 106390194929471084095471648) (lf 3293509))) (node (node (node (lf 24740957921293) (lf 3441021) (lf 24740957921293) (lf 24740957921293)) (lf 15906349229) (lf 12175328519691929477130) (lf 13429734148749316948012)) (node (node (lf 117108257235091) (lf 128655075131446) (lf 117108257235091) (lf 117108257235091)) (lf 11289920813158069854226) (lf 120410953392339) (lf 13872528070709319761976)) (node (lf 51131384569877) (lf 94298575369917379513745432) (lf 121510733439179) (lf 3211559)) (node (lf 127005338427527) (lf 35738221944865) (lf 1892455) (lf 3342675)))) (node (node (node (node (lf 4764917767) (lf 3342691) (lf 4764917767) (lf 4764917767)) (lf 12416524425) (lf 1630279) (lf 66527500754985)) (node (node (lf 113809185431691) (lf 128652524994576) (lf 113809185431691) (lf 113809185431691)) (lf 35737416622125) (lf 6241787981) (lf 16175169712)) (node (node (lf 819738705199775878) (lf 136352327729216) (lf 819738705199775878) (lf 819738705199775878)) (lf 7852236853) (lf 14832804051) (lf 1056833)) (node (lf 35736342732825) (lf 33539064422427) (lf 6510321693) (lf 3326259))) (node (node (node (lf 92919001325703) (lf 3244397) (lf 92919001325703) (lf 92919001325703)) (lf 129204361732267) (lf 127007083520135) (lf 1080992019110232232)) (node (node (lf 82209907429036952849072136) (lf 102265050841116) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 97318524526737) (lf 12322848423038629232654) (lf 134156727894226)) (node (node (lf 720660063086346376) (lf 126458870415456) (lf 720660063086346376) (lf 720660063086346376)) (lf 30239992635415) (lf 12617996332616565440534) (lf 3416479)) (node (lf 123708011454621) (lf 33539064504349) (lf 6510338135) (lf 3350935))) (node (node (node (lf 9597722763) (lf 3252619) (lf 9597722763) (lf 9597722763)) (lf 4094042157) (lf 13490512009) (lf 1062978719843958954)) (node (node (lf 10403094675) (lf 1835104) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320616) (lf 53331750363153) (lf 136905641074869)) (node (lf 120407060603019) (lf 66524279136309) (lf 53332287332377) (lf 3293467)) (node (lf 56628540153895) (lf 864795044787683500) (lf 15101296800) (lf 3342663))) (node (node (node (lf 95118293049483) (lf 3359103) (lf 95118293049483) (lf 95118293049483)) (lf 26941189349415) (lf 129207314784459) (lf 132507057627309)) (node (node (lf 954862087250813074) (lf 113262180548666) (lf 954862087250813074) (lf 954862087250813074)) (lf 133603213615283) (lf 120410819158163) (lf 16712106168)) (node (lf 121508719730843) (lf 136901614297269) (lf 990912328639266970) (lf 3162411)) (node (lf 1035927981128999046) (lf 11806492703664571285536) (lf 1612345848116297798) (lf 3490135))))) (node (node (node (node (node (lf 155659) (lf 3473755) (lf 155659) (lf 155659)) (lf 3825606697) (lf 12953526433) (lf 128108608413863)) (node (node (lf 918820095555379338) (lf 3506559) (lf 918820095555379338) (lf 918820095555379338)) (lf 1360113478899384334) (lf 129206509461643) (lf 1974385)) (node (node (lf 47832446984211) (lf 131953878499386) (lf 47832446984211) (lf 47832446984211)) (lf 837769598330101906) (lf 133605361344659) (lf 7852499005)) (node (lf 121506572181645) (lf 106115288703129) (lf 1810525) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3506535) (lf 13355786375) (lf 13355786375)) (lf 32438747504683) (lf 56630687948871) (lf 13282196226605859799080)) (node (node (lf 113811198697607) (lf 105563317338136) (lf 113811198697607) (lf 113811198697607)) (lf 62125695688745) (lf 13758980237) (lf 64329148555315)) (node (node (lf 48929945346057) (lf 133054732320846) (lf 48929945346057) (lf 48929945346057)) (lf 16443154611) (lf 16443416725) (lf 8657969217)) (node (lf 35736342700049) (lf 1414162721943142426) (lf 123709890977949) (lf 3473719))) (node (node (node (lf 110512261243017) (lf 3457393) (lf 110512261243017) (lf 110512261243017)) (lf 129204361715851) (lf 963883583378350214) (lf 59930564976683)) (node (node (lf 720655664502898824) (lf 128653330300956) (lf 720655664502898824) (lf 720655664502898824)) (lf 106114751783057) (lf 13893157006) (lf 8121131123)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 12416639155) (lf 118211594469526) (lf 3383707)) (node (lf 864779649611399312) (lf 4362575925) (lf 1843297) (lf 3506497))) (node (node (node (lf 11476787339) (lf 3506553) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 58829979623499) (lf 7584194667)) (node (node (lf 14161207443) (lf 2031736) (lf 14161207443) (lf 14161207443)) (lf 32439284441139) (lf 63228026200147) (lf 66528306077785)) (node (lf 981886983818403986) (lf 66524279136297) (lf 1794139) (lf 3178789)) (node (lf 10847144907794660253702) (lf 1532087) (lf 194620672491619) (lf 3342667)))) (node (node (node (node (lf 1204363) (lf 3375457) (lf 1204363) (lf 1204363)) (lf 11879653543) (lf 630857) (lf 127558852591782)) (node (node (lf 25839664226315) (lf 95667175669776) (lf 25839664226315) (lf 25839664226315)) (lf 11879702695) (lf 1053955576194228362) (lf 13577380161132188991536)) (node (node (lf 100615582834835) (lf 117660629778496) (lf 100615582834835) (lf 100615582834835)) (lf 1482805) (lf 1089990970819895442) (lf 1711438234930348092)) (node (lf 8117288054694580748428) (lf 136902151184553) (lf 53332555816989) (lf 3506479))) (node (node (node (lf 11208417415) (lf 3342697) (lf 11208417415) (lf 11208417415)) (lf 58827831894059) (lf 12027736546106405347334) (lf 136904835915977)) (node (node (lf 927837190347636870) (lf 126454038577176) (lf 927837190347636870) (lf 927837190347636870)) (lf 62126769446957) (lf 1062970472097464460) (lf 1666395641519816754)) (node (node (lf 84122774184073) (lf 136353804124246) (lf 84122774184073) (lf 84122774184073)) (lf 12685058197) (lf 48934106587159) (lf 3195139)) (node (lf 10625612834976674545680) (lf 12550758555) (lf 123709890863261) (lf 3277113))) (node (node (node (lf 1138699) (lf 3391859) (lf 1138699) (lf 1138699)) (lf 1053937981860438154) (lf 5436416071) (lf 1630362445917274154)) (node (node (lf 792721505079361672) (lf 1425454) (lf 792721505079361672) (lf 792721505079361672)) (lf 132504104607917) (lf 62127843434569) (lf 7852679221)) (node (node (lf 50031738707987) (lf 136355146301546) (lf 50031738707987) (lf 50031738707987)) (lf 12416639127) (lf 66526426882133) (lf 3211543)) (node (lf 1417385) (lf 4094009373) (lf 53332287299617) (lf 3195205))) (node (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 58829979607051) (lf 7584194637)) (node (node (lf 7748434236364146507923) (lf 105565330604086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878470707) (lf 63228026183699) (lf 13872528070710125199448)) (node (lf 33537319477275) (lf 35737953443865) (lf 12765570287955625000986) (lf 3309861)) (node (lf 127005875314855) (lf 1581121) (lf 15705358563) (lf 3539279)))) (node (node (node (node (lf 2617368583) (lf 3514795) (lf 2617368583) (lf 2617368583)) (lf 12416589993) (lf 1745097) (lf 62129454243913)) (node (node (lf 43433863536647) (lf 113259361976336) (lf 43433863536647) (lf 43433863536647)) (lf 11745452175) (lf 6241755211) (lf 16175169768)) (node (node (lf 118209782161559) (lf 128655746220096) (lf 118209782161559) (lf 118209782161559)) (lf 7852171315) (lf 6241853525) (lf 1056889)) (node (lf 8117414157133615890572) (lf 9150449853405433594024) (lf 53332555767837) (lf 3162419))) (node (node (node (lf 22541666230281) (lf 3457387) (lf 22541666230281) (lf 22541666230281)) (lf 10994736874783114616842) (lf 113812943986823) (lf 136905372803241)) (node (node (lf 44533509398543) (lf 136349643374616) (lf 44533509398543) (lf 44533509398543)) (lf 91882494582086001678942224) (lf 12322848423588720623686) (lf 134706483716275)) (node (node (lf 101715094446217) (lf 131956025983066) (lf 101715094446217) (lf 101715094446217)) (lf 1499191) (lf 12617996333166656897094) (lf 3293443)) (node (lf 123705863938201) (lf 35738222026797) (lf 995415378645057692) (lf 3473723))) (node (node (node (lf 2885902347) (lf 3539315) (lf 2885902347) (lf 2885902347)) (lf 3288703019) (lf 7047094345) (lf 130307900137643)) (node (node (lf 5570224147) (lf 1687630) (lf 5570224147) (lf 5570224147)) (lf 132503030800529) (lf 62128917192781) (lf 136905641320661)) (node (lf 102814874558611) (lf 1515577) (lf 66526426882121) (lf 3162395)) (node (lf 1368103) (lf 103916399599773) (lf 106390194929471083827036192) (lf 3342661))) (node (node (node (lf 86321394720907) (lf 3473789) (lf 86321394720907) (lf 86321394720907)) (lf 15906218125) (lf 120410416455883) (lf 132507057873101)) (node (node (lf 99516339626131) (lf 131953610063926) (lf 99516339626131) (lf 99516339626131)) (lf 11289920815357093109778) (lf 133605092925651) (lf 136905641238713)) (node (lf 85837127663781805736230924) (lf 94300641405253634983526424) (lf 121510733439131) (lf 3309863)) (node (lf 127005875298439) (lf 35737953509409) (lf 57731273482311) (lf 3359063)))) (node (node (node (node (lf 4765048839) (lf 3359079) (lf 4765048839) (lf 4765048839)) (lf 15637881001) (lf 47834058006599) (lf 66528037642313)) (node (node (lf 96216999387271) (lf 131951059927056) (lf 96216999387271) (lf 96216999387271)) (lf 26941189365777) (lf 7315529805) (lf 16175136944)) (node (node (lf 963853893275631750) (lf 123159127523406) (lf 963853893275631750) (lf 963853893275631750)) (lf 93091568025198314593337364) (lf 16443416787) (lf 8658034801)) (node (lf 53328528777241) (lf 32439015923739) (lf 6241820701) (lf 3391797))) (node (node (node (lf 110511187370119) (lf 3309933) (lf 110511187370119) (lf 110511187370119)) (lf 102815948431499) (lf 127008023109831) (lf 1117020816129196200)) (node (node (lf 88520417992841) (lf 105563585773596) (lf 88520417992841) (lf 88520417992841)) (lf 132503030849709) (lf 113813078204559) (lf 134156727894194)) (node (node (lf 828750302635278484) (lf 128657893703776) (lf 828750302635278484) (lf 828750302635278484)) (lf 1396146674501828646) (lf 118211661586583) (lf 3449251)) (node (lf 106113677861009) (lf 4094124085) (lf 6510338127) (lf 3375425))) (node (node (node (lf 10403029131) (lf 3375481) (lf 10403029131) (lf 10403029131)) (lf 7315267629) (lf 15638012041) (lf 129758144315562)) (node (node (lf 12013707411) (lf 1884262) (lf 12013707411) (lf 12013707411)) (lf 8855234388183685070992) (lf 62128917192721) (lf 136355885498580)) (node (lf 120409073885339) (lf 35737953558569) (lf 66526963769417) (lf 3522845)) (node (lf 30239724199943) (lf 851282596235411612) (lf 1843360) (lf 3162443))) (node (node (node (lf 112710479093899) (lf 3383707) (lf 112710479093899) (lf 112710479093899)) (lf 26941189349391) (lf 120410282221707) (lf 131957302051020)) (node (node (lf 954862087519248530) (lf 119859250413626) (lf 954862087519248530) (lf 954862087519248530)) (lf 133602810945683) (lf 133604958691475) (lf 136905574121656)) (node (lf 121506840682645) (lf 136902151184567) (lf 120960977617050) (lf 3244331)) (node (lf 1384489) (lf 11806492703664302850080) (lf 1612345848116297766) (lf 3539287))))) (node (node (node (node (node (lf 141838208024582) (lf 3490139) (lf 141838208024582) (lf 141838208024582)) (lf 7046832169) (lf 12953460897) (lf 127558852821190)) (node (node (lf 918828891648401546) (lf 3539327) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360112928808026126) (lf 129207314768011) (lf 62129722695729)) (node (node (lf 47832446984199) (lf 133053390143546) (lf 47832446984199) (lf 47832446984199)) (lf 1089971177462849682) (lf 1089990970954121427) (lf 7315628093)) (node (lf 121508719730837) (lf 136902151184565) (lf 53332555817045) (lf 3408175))) (node (node (node (lf 10134610055) (lf 3539303) (lf 10134610055) (lf 10134610055)) (lf 58827026571307) (lf 47834057990151) (lf 136905372803303)) (node (node (lf 783705509597364358) (lf 117657945423896) (lf 783705509597364358) (lf 783705509597364358)) (lf 35737416622097) (lf 15906611405) (lf 64329148424243)) (node (node (lf 48932092846103) (lf 136353267253326) (lf 48932092846103) (lf 48932092846103)) (lf 12685090997) (lf 1098999269653364884) (lf 8657838145)) (node (lf 53328528744465) (lf 12685107371) (lf 121510733455517) (lf 3506487))) (node (node (node (lf 756688309946753158) (lf 3482023) (lf 756688309946753158) (lf 756688309946753158)) (lf 129205167022219) (lf 1035941177416278150) (lf 58830516477995)) (node (node (lf 792713258540826760) (lf 131951865233436) (lf 792713258540826760) (lf 792713258540826760)) (lf 132504104607919) (lf 113813011087502) (lf 66528306159701)) (node (node (lf 32437539397651) (lf 133056342933606) (lf 32437539397651) (lf 32437539397651)) (lf 101717107957927) (lf 14430027926) (lf 3211535)) (node (lf 368681) (lf 4362575917) (lf 53332555800657) (lf 3522881))) (node (node (node (lf 13624270987) (lf 3539321) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 58829979639883) (lf 62129722712109)) (node (node (lf 12013756563) (lf 105564793733166) (lf 12013756563) (lf 12013756563)) (lf 63225610018867) (lf 63228026216531) (lf 66528306077753)) (node (lf 981886983818403978) (lf 66524279136281) (lf 51133398278171) (lf 3195173)) (node (lf 10847144912192706764806) (lf 1532079) (lf 194621209362531) (lf 3359055)))) (node (node (node (node (lf 9799024774) (lf 3408225) (lf 9799024774) (lf 9799024774)) (lf 12416524455) (lf 696397) (lf 127008761233574)) (node (node (lf 43431850270727) (lf 100065222246416) (lf 43431850270727) (lf 43431850270727)) (lf 97318524477583) (lf 1053962173263995018) (lf 13577380161132188794928)) (node (node (lf 118207768879251) (lf 119859653066816) (lf 118207768879251) (lf 118207768879251)) (lf 3825639475) (lf 1744981) (lf 1711438234393477180)) (node (lf 8117414157133615939732) (lf 136902151184537) (lf 6241869909) (lf 3522863))) (node (node (node (lf 13355901063) (lf 3359083) (lf 13355901063) (lf 13355901063)) (lf 58827026554891) (lf 12027736550504451858438) (lf 136904835915945)) (node (node (lf 1187857) (lf 128653061865496) (lf 1187857) (lf 1187857)) (lf 62126769446953) (lf 1695823) (lf 1666395641519685682)) (node (node (lf 101715094462613) (lf 123159932829786) (lf 101715094462613) (lf 101715094462613)) (lf 16443220149) (lf 52232775720983) (lf 3227907)) (node (lf 10625756950164750401552) (lf 846779546229620890) (lf 1008927827197329612) (lf 3309881))) (node (node (node (lf 1812062219) (lf 3424627) (lf 1812062219) (lf 1812062219)) (lf 1053944578930204810) (lf 5973286983) (lf 1630361895557480490)) (node (node (lf 1204243) (lf 1490998) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 62128917192783) (lf 8121131093)) (node (node (lf 50031738707979) (lf 133057014022256) (lf 50031738707979) (lf 50031738707979)) (lf 12282388631) (lf 53332287348809) (lf 3277079)) (node (lf 1482921) (lf 106115557187757) (lf 106390194929471084095537232) (lf 3227973))) (node (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 12175256455500821782538) (lf 7584194605)) (node (node (lf 29139004497941) (lf 113261912113206) (lf 29139004497941) (lf 29139004497941)) (lf 63225610002451) (lf 12470512451469814947858) (lf 13872528070710125199416)) (node (lf 51129237069845) (lf 66524816023593) (lf 12765570287955624935450) (lf 3326245)) (node (lf 127004935774343) (lf 35738222010417) (lf 16242229475) (lf 3162451)))) (node (node (node (node (lf 4764852231) (lf 3162467) (lf 4764852231) (lf 4764852231)) (lf 11879653513) (lf 1745101) (lf 62129454243881)) (node (node (lf 9961593089371192508422) (lf 123154966773776) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 792729753094504590) (lf 7315497035) (lf 132506990739632)) (node (node (lf 118209782145171) (lf 131954281152576) (lf 118209782145171) (lf 118209782145171)) (lf 4094107701) (lf 7852466261) (lf 1056881)) (node (lf 1318945) (lf 1531963) (lf 6510321741) (lf 3277107))) (node (node (node (lf 40133852274697) (lf 3506539) (lf 40133852274697) (lf 40133852274697)) (lf 10994736881380184383498) (lf 127008023060679) (lf 132506789159081)) (node (node (lf 44533509529617) (lf 1277980) (lf 44533509529617) (lf 44533509529617)) (lf 91882494649641645356941328) (lf 12322848423588720623630) (lf 134706483585203)) (node (node (lf 101715631349897) (lf 133055537627226) (lf 101715631349897) (lf 101715631349897)) (lf 31339772796967) (lf 12617996333166656897046) (lf 3326211)) (node (lf 106113677893777) (lf 35738222026781) (lf 1008927826794610844) (lf 3506491))) (node (node (node (lf 5033385995) (lf 3309941) (lf 5033385995) (lf 5033385995)) (lf 4094009387) (lf 7047159881) (lf 129758144512202)) (node (node (lf 3422773267) (lf 1753174) (lf 3422773267) (lf 3422773267)) (lf 132504104607889) (lf 53331750395921) (lf 136905641320629)) (node (lf 120407060603027) (lf 35737953558581) (lf 66526426882073) (lf 3244315)) (node (lf 30239724216359) (lf 106115557138589) (lf 1843420) (lf 3162439))) (node (node (node (lf 95117487743115) (lf 3506557) (lf 95117487743115) (lf 95117487743115)) (lf 8707709976289488486540) (lf 129206509478091) (lf 132507057873069)) (node (node (lf 99516339658901) (lf 136351656640566) (lf 99516339658901) (lf 99516339658901)) (lf 133602945179827) (lf 118211795902611) (lf 16712106216)) (node (lf 121506840682651) (lf 94300641436780481642561560) (lf 121510733373595) (lf 3326247)) (node (lf 819750800968704134) (lf 11806492703664571351088) (lf 57731273482279) (lf 3424599)))) (node (node (node (node (lf 9597689991) (lf 3408231) (lf 9597689991) (lf 9597689991)) (lf 15637749897) (lf 56630151028807) (lf 66528037642281)) (node (node (lf 113809185431687) (lf 1245208) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688749) (lf 7315628109) (lf 132506990739632)) (node (node (lf 963870385950048390) (lf 126457662455886) (lf 963870385950048390) (lf 963870385950048390)) (lf 12416622771) (lf 14295916693) (lf 8658034785)) (node (lf 35736342732817) (lf 1414163272303001642) (lf 6241755165) (lf 3359031))) (node (node (node (lf 92919001391241) (lf 3285391) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 118211393151111) (lf 1117024664621220008)) (node (node (lf 97317584773263) (lf 113260167282716) (lf 97317584773263) (lf 97317584773263)) (lf 106114751783081) (lf 13893189830) (lf 134156727763122)) (node (node (lf 828746454143238280) (lf 131956428636256) (lf 828746454143238280) (lf 828746454143238280)) (lf 1396146674501828630) (lf 14430126278) (lf 3482023)) (node (lf 123705863905425) (lf 33539064438813) (lf 6376087639) (lf 3408193))) (node (node (node (lf 11476770955) (lf 3408249) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 127556839325832) (lf 1062978719843958954)) (node (node (lf 14161191059) (lf 1917034) (lf 14161191059) (lf 14161191059)) (lf 8855301943827497320592) (lf 1728595) (lf 134706416484532)) (node (lf 120409073868947) (lf 35737953558553) (lf 53332287234073) (lf 3178785)) (node (lf 56628540203047) (lf 1581243) (lf 15101296800) (lf 3195211))) (node (node (node (lf 95118293082253) (lf 3408255) (lf 95118293082253) (lf 95118293082253)) (lf 25841409253391) (lf 129206375243915) (lf 131957302050988)) (node (node (lf 1237015) (lf 123157785346106) (lf 1237015) (lf 1237015)) (lf 133603213631667) (lf 133605361377491) (lf 16712007864)) (node (lf 103914654638221) (lf 101717107875993) (lf 120960977551514) (lf 3309867)) (node (lf 3288670247) (lf 12953559225) (lf 1612345848116068390) (lf 3359067))))) (node (node (node (node (node (lf 1138823) (lf 3539291) (lf 1138823) (lf 1138823)) (lf 7046897705) (lf 106115288670369) (lf 127558852821158)) (node (node (lf 918828892453707914) (lf 85771570872336) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879702699) (lf 1053962173398221003) (lf 62129722499121)) (node (node (lf 10256632912558071889926) (lf 136351925076026) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1089973376486105234) (lf 981902380739747986) (lf 1711438234930479196)) (node (lf 121508719730829) (lf 136901614280857) (lf 53332555817037) (lf 3440943))) (node (node (node (lf 11208351879) (lf 3211625) (lf 11208351879) (lf 11208351879)) (lf 58827831877675) (lf 56630151012359) (lf 132506789404873)) (node (node (lf 927837190414786698) (lf 119856968712216) (lf 927837190414786698) (lf 927837190414786698)) (lf 62126769446959) (lf 14832738445) (lf 63228563054643)) (node (node (lf 84628054252200188107210772) (lf 123159664394326) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 12416622741) (lf 1761367) (lf 3162371)) (node (lf 53330676293657) (lf 103916399648939) (lf 121510733389981) (lf 3522871))) (node (node (node (lf 900812294115631238) (lf 3539313) (lf 900812294115631238) (lf 900812294115631238)) (lf 837765199746654346) (lf 1035945575462789254) (lf 1630362445917470794)) (node (node (lf 792721505079378060) (lf 133051376877596) (lf 792721505079378060) (lf 792721505079378060)) (lf 132503030849681) (lf 53331750412365) (lf 66528306159669)) (node (node (lf 32437539397643) (lf 136354877866086) (lf 32437539397643) (lf 32437539397643)) (lf 101717107957911) (lf 118211594469526) (lf 3244303)) (node (lf 434217) (lf 4362575901) (lf 53332555800609) (lf 3547567))) (node (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 50033081278475) (lf 7315742797)) (node (node (lf 14161240211) (lf 131953073193006) (lf 14161240211) (lf 14161240211)) (lf 63225878454323) (lf 50033618214931) (lf 66528305946681)) (node (lf 981886983751221386) (lf 35737953542169) (lf 51133398212635) (lf 3227941)) (node (lf 127005338443943) (lf 1499311) (lf 194621209395299) (lf 3457359)))) (node (node (node (node (lf 1105927) (lf 3440993) (lf 1105927) (lf 1105927)) (lf 11342766217) (lf 178126521466952) (lf 1908841)) (node (node (lf 43433863553039) (lf 102264245534736) (lf 43433863553039) (lf 43433863553039)) (lf 11879702671) (lf 1679437) (lf 13577380161131920359472)) (node (node (lf 100615582834823) (lf 123158187999296) (lf 100615582834823) (lf 100615582834823)) (lf 4094074931) (lf 5973385299) (lf 1056863)) (node (lf 8117414157133615939724) (lf 136901614182553) (lf 6241869853) (lf 3211569))) (node (node (node (lf 13356032135) (lf 3391851) (lf 13356032135) (lf 13356032135)) (lf 58827831861259) (lf 118211393167559) (lf 128108608430249)) (node (node (lf 26940249612303) (lf 131951596797976) (lf 26940249612303) (lf 26940249612303)) (lf 62125695639569) (lf 44535523139655) (lf 1666395090623021106)) (node (node (lf 101715631349911) (lf 126458467762266) (lf 101715631349911) (lf 101715631349911)) (lf 16443154581) (lf 48934106488855) (lf 3260675)) (node (lf 88521223381137) (lf 1548349) (lf 1008927827197329564) (lf 3359035))) (node (node (node (lf 2885804043) (lf 3473779) (lf 2885804043) (lf 2885804043)) (lf 1053944579064422538) (lf 7047028807) (lf 130307900334283)) (node (node (lf 1812127763) (lf 1523770) (lf 1812127763) (lf 1812127763)) (lf 106114751733905) (lf 53331750412305) (lf 8121131061)) (node (node (lf 10404224881745549475850) (lf 136355548954736) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 12282290327) (lf 66526963769431) (lf 3293463)) (node (lf 1482925) (lf 106115557187741) (lf 106390194929471084095537184) (lf 3260741))) (node (node (node (lf 15944059559947) (lf 3416479) (lf 15944059559947) (lf 15944059559947)) (lf 12684992653) (lf 12175328513094859710474) (lf 7315497005)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (lf 63225878437907) (lf 12470512453668838203410) (lf 13872528070710125068344)) (node (lf 51131384569883) (lf 66524816023577) (lf 12765570287405265141786) (lf 3162407)) (node (lf 127005875364007) (lf 35738222010401) (lf 16242262243) (lf 3293523)))) (node (node (node (node (lf 2617434119) (lf 3309923) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 14228750536) (lf 66527500755017)) (node (node (lf 96216999387275) (lf 126453501706256) (lf 96216999387275) (lf 96216999387275)) (lf 1450033) (lf 5167996941) (lf 132506990739632)) (node (node (lf 118209782145159) (lf 133053792796736) (lf 118209782145159) (lf 118209782145159)) (lf 7852204085) (lf 7852499029) (lf 1056865)) (node (lf 18143888220177) (lf 33539064487963) (lf 53332555702301) (lf 3309875))) (node (node (node (lf 84122371432583) (lf 3539307) (lf 84122371432583) (lf 84122371432583)) (lf 96218878664843) (lf 118210990497927) (lf 136904835670185)) (node (node (lf 82209907429036952849072140) (lf 100066027552796) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 106114751783085) (lf 12322848423588720590862) (lf 133605898215603)) (node (node (lf 6789122479188201341064) (lf 136354072559706) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339772796951) (lf 12617996333166656798742) (lf 3350935)) (node (lf 123705863938193) (lf 4362575931) (lf 6510338139) (lf 3522875))) (node (node (node (lf 5033517067) (lf 3342709) (lf 5033517067) (lf 5033517067)) (lf 7315234859) (lf 15638012103) (lf 129758144512170)) (node (node (lf 5570256915) (lf 1785946) (lf 5570256915) (lf 5570256915)) (lf 7084346957107568115856) (lf 62128917192777) (lf 134706483601589)) (node (lf 102814874558603) (lf 31339772813337) (lf 66526963769429) (lf 3277083)) (node (lf 56628003282983) (lf 106115557073053) (lf 15101296800) (lf 3211591))) (node (node (node (lf 112709673787531) (lf 3539325) (lf 112709673787531) (lf 112709673787531)) (lf 1433647) (lf 113813212455051) (lf 130307900154029)) (node (node (lf 117108525703317) (lf 105565599039546) (lf 117108525703317) (lf 117108525703317)) (lf 102816485367955) (lf 133605361361107) (lf 136905574121656)) (node (lf 121506572230805) (lf 101717107974297) (lf 120960977617098) (lf 3375401)) (node (lf 1035923583082487942) (lf 11806492703664571351072) (lf 57731273252903) (lf 3473751)))) (node (node (node (node (lf 10134560903) (lf 3424615) (lf 10134560903) (lf 10134560903)) (lf 8560118009301034123400) (lf 56630687899719) (lf 13282160193960348811304)) (node (node (lf 113811198713999) (lf 100065759117336) (lf 113811198713999) (lf 113811198713999)) (lf 35737416622121) (lf 14832738507) (lf 1990771)) (node (node (lf 1253401) (lf 128656685744206) (lf 1253401) (lf 1253401)) (lf 12685058227) (lf 16443482325) (lf 8658034753)) (node (lf 53328528777233) (lf 1414163272303001626) (lf 123709890978005) (lf 3408183))) (node (node (node (lf 110511187435657) (lf 3375473) (lf 110511187435657) (lf 110511187435657)) (lf 129204227498123) (lf 127007486173319) (lf 1925227)) (node (node (lf 97316510998665) (lf 119857237147676) (lf 97316510998665) (lf 97316510998665)) (lf 97318524493969) (lf 113813011087502) (lf 133605831098546)) (node (node (lf 828750302635278472) (lf 136354475212896) (lf 828750302635278472) (lf 828750302635278472)) (lf 1396146674501730326) (lf 118211594469526) (lf 3514795)) (node (lf 123708011454617) (lf 4094124077) (lf 6376087631) (lf 3440961))) (node (node (node (lf 13624254603) (lf 3424633) (lf 13624254603) (lf 13624254603)) (lf 90673421238059478307651596) (lf 1663051) (lf 129207784521898)) (node (node (lf 10403111059) (lf 1966192) (lf 10403111059) (lf 10403111059)) (lf 8855301943827497287824) (lf 50033618231379) (lf 136355885252788)) (node (lf 120409073868939) (lf 66524816023607) (lf 66526963769369) (lf 3244321)) (node (lf 56628003266567) (lf 1581239) (lf 1859683) (lf 3244363))) (node (node (node (lf 112710479126669) (lf 3441023) (lf 112710479126669) (lf 112710479126669)) (lf 1360113478899417126) (lf 129207314800843) (lf 130307833036972)) (node (node (lf 30238247673875) (lf 126456320278586) (lf 30238247673875) (lf 30238247673875)) (lf 133602945163411) (lf 120410953375891) (lf 7852630109)) (node (lf 121508719763613) (lf 136901614297257) (lf 990912328639266970) (lf 3326251)) (node (lf 3825541159) (lf 12953559201) (lf 1612345298024710182) (lf 3391835))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23924a9c4fd0a79 0x2242472c2a90562 0x222e472888b054e 0x224626685bb0965) (w 0x206a472c1110019 0x21843c3481b90f6 0x184449f4787903e 0x157c45549559272)) (q (w 0x1eea4acc61112af 0x157c457495b90f6 0x2924aec94f127a 0x27c260495f80c6) (w 0x1f163a087c492c3 0x157c44e496387f6 0x255c49c496591c6 0x218442f4947928e))) (q (q (w 0x1bb44b3c7bf12af 0x17a4302496987f6 0x25b6280800c92d7 0x203a4b7c87b0f05) (w 0x174c42fc85f10c2 0x25ce30886ea92e3 0x25d63a188790e21 0x202a4bbc87b10b5)) (q (w 0x21ec43c497990f6 0x25f6388880b12f7 0x206c42d497f8ba6 0x1ebe43d87ae9303) (w 0x237c4c1c4db1111 0x1f44404876a930b 0x20824c3c40f0392 0x262e2ff89898e7a)))) (q (q (q (w 0x216a4c6c2ff0019 0x25cc388897b92f6 0x1e0e4ad8782931f 0x15da4bbc9770f39) (w 0x84431e499188fe 0x265601284c29327 0x21e44cbc87b107d 0x266e25584169333)) (q (w 0x9fa3a4c8130e91 0x1ac432a499d83ba 0x26864b7883e933f 0x1c424d1c2a707f5) (w 0x90446749a59106 0x4442a249a79196 0x23642db88d69353 0x26b611582809357))) (q (q (w 0x26c646589af919e 0xfec2e986e90d1d 0x26ce3dd880b107e 0x1e4a4dac3010019) (w 0xbc43b1879390ce 0xd7c19d49b78392 0x26ee1db83f49373 0x1c224dec3290dbd)) (q (w 0x26fe38986cf0776 0x2706151861d0d15 0x1eea4e1c31d0605 0xe0c0e849c58f5e) (w 0x21b4437880c938f 0x272e1f088ca9393 0x21aa4e6c1b311b1 0x204c40849cf8e86))))) (q (q (q (q (w 0x17443e1c7c313a3 0x1f9a4eac3f913a7 0x275e44087e7908a 0x276646c872511a1) (w 0x1e2c3f4c8130fd1 0x1cee39d87a08f17 0x1e86436886f0f79 0x16f446b49db87f2)) (q (w 0x5540ac800c93bb 0x27860ab800c93bf 0x21ec3fe49e382a6 0x1ed639f87b493cb) (w 0x20123d8c86f0f61 0x277c47d47b58f6a 0x279443549e793c6 0x27ae21d84bc93d3))) (q (q (w 0x271a43fc87f0e21 0x140c00649c78712 0x1e224f7c48513db 0x1f0414189f18e7a) (w 0x27d64b7886a93e7 0x58e0b2800b02c5 0x59646985c111a9 0x1bba3cec87b0f39)) (q (w 0x1e743dd49f792ce 0xe7a4fdc33f13f3 0x1cfc3d249fd85c2 0x1fd643087f493ff) (w 0x216c3f9c87b0fe5 0x1e2442288809403 0x280e14187898e22 0xa0c3c6c7410f19)))) (q (q (q (w 0x281e2a788e2940b 0x21b2504c7f31015 0x275446c4a0b90de 0xd7c49f49d591a2) (w 0x1d92506c8ef121e 0x1ea60e487a910d2 0x1cfe39f88110ba1 0x1da417987310f29)) (q (w 0x1e563e4840e8e63 0x1db2408c38903a1 0x236239bc1c90e6e 0x13fc2a0476d8b72) (w 0x906120865a941f 0x195a508c4810019 0x27cc1fc4a138bd2 0x285e43d87e4942b))) (q (q (w 0x21bc3ff4a199016 0x1c6438989189437 0x1c5c389893e943b 0x1c6c390893e943f) (w 0x14840c280fa9443 0x194052432b8656 0x2352511c4c3097a 0x12042bb49dd93ba)) (q (w 0xfe44ad8878944b 0x289e1e3895b8e22 0xdca514c6110bf9 0x1db446a43738f52) (w 0x28ae2f088dc8edb 0xc8407d4a2d91c2 0x28c62d3818a945f 0x1a6a519c4f50a81)))))) (q (q (q (q (q (w 0x220a51ac20b0422 0x1c744a748839026 0x210a510ca21127a 0x163c4964a378e7a) (w 0x21ec416492d9182 0x130a51dc85b1473 0x8ac1d04a3d887e 0xa941fd4a3f8782)) (q (w 0xa944f983fa9483 0x268434549f38e1e 0x2136430884c9343 0x290e02e80630181) (w 0x20b634589971059 0x1a6a43dc87b1091 0x13c429f4a458c76 0x292610982d6948f))) (q (q (w 0x27ca525c7a107ed 0x27ce465888903ba 0x274526c0990019 0x294651c886a949f) (w 0x21ec41f4a538c8e 0x295e278841694ab 0x212252cc86f0f3d 0x86c22e49cf939e)) (q (w 0x297642d86f094b7 0x217252fc7af10b5 0x217637687071416 0x1c9a530c21303a1) (w 0x143b18a6390ce 0x8941168a658392 0x1b1636286ee94cf 0x238a534c55f0ddd)))) (q (q (q (w 0x21bc4254a6b8d86 0x1bbc296833c94db 0x1d0c39c885b0f3e 0x1ce638788491096) (w 0x14a419e89770ddd 0x1c3c39c86ad0a62 0x14c614b86988a53 0xfe239cc22b0509)) (q (w 0x12424c2810f06 0x2102393c7290e4e 0xb426147299416 0x212e36186ac9083) (w 0x25de19f89770de1 0x22ca3c2c86f0f09 0x237a537c35d06be 0x37c0064a718cc6))) (q (q (w 0x1d063a087b694e7 0x17fa3dbc36514d1 0x160c3834a6983ba 0x29de3d7886a94eb) (w 0x197a53cc73d0f45 0x197a53dc06700d2 0x14a253ec06300ca 0xaa434745298d86)) (q (w 0x18443784a7f89b6 0x1f964cb87e49503 0x234a39ec73d0f81 0x11fc4cbc8d90b76) (w 0x1cf44214a839356 0x2342421c3fb0e7b 0x26841404a8586be 0xfdc4fc833c950f))))) (q (q (q (q (w 0x14fe086853e93f3 0x20ca544c60f08b9 0x1ece3d98833908a 0xcec410ca791041) (w 0xbac1cf4a798bfe 0x2a36115864a9517 0x1ece32587b30741 0xc0a547c86f105d)) (q (w 0x1d041ce4a91863e 0x1e163c2882e9527 0x1a6a417c1dd0675 0x219c3f64a95852e) (w 0x219c3ed47ed8f92 0x2a5e23f85808fb7 0x239e47382a51135 0x239a54cc277054e))) (q (q (w 0x1c3c54048e79116 0x2a6e331870c9503 0x151254ec3651231 0x13f42c04a9f885e) (w 0x2a8e331868c9543 0xa0a40fc861103d 0x10bc20b48619342 0x2a962d084169343)) (q (w 0x12f2553c3c11175 0x85c31d4aa9885e 0x151a555c6930d32 0x29643ff4aad887a) (w 0x296628c84168fff 0x1bd437e83290db9 0x2a962cf8aa4955f 0xb72558c5550ddd)))) (q (q (q (w 0x244a16ec2df0396 0xcfa16fc9110bc2 0x2ad62fe8ab39042 0x2ade30786c10de9) (w 0x18e255cc60f0df9 0x2aee37a86f90436 0x294e3878a530e19 0x1c3255ec8330c95)) (q (w 0x8ac331828113ea 0x27c414049f58e1e 0x1d0c435870c957f 0x1453187c88e87) (w 0xba45324a63881e 0xcb436f4ac185c6 0x1e41eb81889587 0x1060208416958b))) (q (q (w 0x16be2d784150b61 0x1ae22d8c4fd0a81 0x13dc2bd8ac78a3e 0x2b2e23f84bc9593) (w 0x2b3637a821b0df1 0x312398c7310391 0x45c0064acf894e 0x127c2bd4ad1822a)) (q (w 0xbf435f4ad38b02 0x1c444bd86ee95ab 0x173a56bc6c312f7 0x286c43e497d92fa) (w 0x2b6e388856915b3 0x2b762db87170b12 0xbac2b587ff0679 0x119c53147ff89ca))))))) (q (q (q (q (q (q (w 0x1a4245446788c2 0xfda245c57b0aee 0xfda56fc719078e 0x19fa4fbc71f13ee) (w 0x1d0c3fe4ae1894a 0x14ec29247438ad2 0x2b8e16886948ffb 0x122572c6630c8d)) (q (w 0x1a6a573c02308b2 0x28242e94ae98c4a 0x137c5314a098a6e 0x183c34d4aeb89ce) (w 0x2b82577c29715db 0x2bc634d869304da 0x2bce40288131349 0x18442af89710de1))) (q (q (w 0x31c00e804892e3 0x10ec2a34af58196 0x2be62c4856c95ef 0x2bee03480610981) (w 0x2014354881310a1 0x1cd43dc87e295fb 0x1a2a57fc00508de 0x135c3444b01855a)) (q (w 0x18745804b038c26 0x2c1617086bc9603 0x2c124ffc9ff0ff1 0x19d40e84b058d82) (w 0x2c261c581d0960f 0x1b2585c4cd0d11 0x18a43034b0d80e6 0x2c4626485d2961f)))) (q (q (q (w 0x1fe2589c20b03ed 0x1c42441c7111106 0x99c1234b1590fa 0x150e2228542962f) (w 0x25f258cc59912f9 0x21bc43e4b1b8b12 0x21f6388886d90da 0x1f4c2074b1d8e0e)) (q (w 0x2c7e01b81368fa7 0x2c3a590c86b0e11 0x7b60e8868103da 0xfdc587c7a10e19) (w 0x176a591c3b7034e 0x99c32f4b25837e 0x25e42e64b278d02 0x204c3fc487990f2))) (q (q (w 0x1c44436870c8ff3 0x25e612289b490db 0xe8c594c7411109 0x120c00643a38e22) (w 0x1e9e3e387a69657 0x2cb6388833d110a 0x1502597c10106ca 0x25f2598c53d005a)) (q (w 0xa425e4b33834e 0x942624b358982 0xe7a59bcaad087a 0x1f943444b398782) (w 0x14f259dc4cd1122 0x111a59ecb31088a 0x1a3259fc4bd166a 0x25e41234b41899a))))) (q (q (q (q (w 0x2d1625285d49687 0x26643884b47882e 0x205443387c89333 0xdfc0e847c9881e) (w 0x2d2e30885f89693 0x18b4303820d0df9 0x18b40f58606969b 0x1b5417a86ba969f)) (q (w 0x1f363e6840e96a3 0x1c1a5a9c38703a1 0xbc2214b558e52 0x18325abc6050c0e) (w 0x264c3064b59887e 0x189437a49938c0a 0x2d7601384c296b7 0x15da5afc475167d))) (q (q (w 0x1c2a5b0c4790b42 0x1f442074b638d82 0x2d962ef86b88fa3 0x1ae435f83230dbd) (w 0x21e643c871096cf 0x20123f6c7ed081d 0x57c2c048059026 0x2ca6594871096d3)) (q (w 0x14925b5c60f0bf1 0x1ac244452581ee 0xe7a5b6c6570caa 0xb2c0e84b299652) (w 0x1c4456c856a96df 0x2dc6307869495b3 0x22425b9c4230965 0x98c1234b758846)))) (q (q (q (w 0x38400643a7874e 0x2de621d853c96ef 0x1c425bdc6250d25 0xdec37c49d793ae) (w 0x28be06d8a2e86f7 0x2b0a473c3eb11cd 0x1c6c4b94ac38a3e 0x28ce0868a3292e7)) (q (w 0x2be23dbc71d0f6d 0x1c6c4e04af98b6e 0x2cee3908b3a9383 0x2c6a504c5b91411) (w 0x1c645134b1b8b6e 0x25c638e8970944f 0x232a4d9c71f1365 0x1ccc0024b7d87ce))) (q (q (w 0x1cd639a80048e67 0x12395c72b0009 0x1cbc002472d8e5a 0x1cbe3b181c8800b) (w 0x7223b1c7650391 0x1da40e447658ece 0x7263b581c88ecf 0x97a104c7770411)) (q (w 0x1e6c18d425f8f02 0x1da63e5840e8637 0x1c42207c7cf081d 0x2204388476b910a) (w 0xc6e437831a8e23 0x1d4212fc84504bd 0x1f1c3ad47519026 0x1dde43388148eb7)))))) (q (q (q (q (q (w 0x1d4a3c0c8670fa9 0x219c3b7475390ce 0x1de643387788edf 0x1caa3cdc8690fb9) (w 0x21a43b1472b90d2 0x1da643487688ec7 0x1d92396c8590e59 0x21643e6476590b2)) (q (w 0x1641e80048f8f 0x103a3b3c83d0ecd 0x20243a7440f907a 0x1d6640487588e9f) (w 0x1f823b0c8090ec1 0x20243f747cb9012 0x1cce40487328f9b 0x1dd23e7c8090fa1))) (q (q (w 0x1ee43bf47758f72 0x1e663dc87988eff 0x26ea39ac7b90e69 0x1c5c58d47b98e32) (w 0x1f562de87fe8fa3 0x12f23eec49f0ba9 0x7cc18147e18832 0x3422085068fdf)) (q (w 0x11945b947ff81d2 0x9b40e58a449013 0x205655588138cfe 0x270a41ec1491671) (w 0xfb43764845868e 0x282c42d868b0e12 0x1c4458a8975146e 0x219e01081f690b3)))) (q (q (q (w 0x1a62434c3b507ed 0x18644c3486f894a 0x25d43dd48818c2e 0x26ee4cc868c910b) (w 0x1e5a522c2d103a1 0x280429a4b1b8e66 0xb2c5224b398dde 0x2dce2398b3e948b)) (q (w 0x1afa563c519158d 0x12325bfc6bb0a36 0x130c25e8b8180ca 0x1a6c136867e9707) (w 0xf1439b4b858d26 0x1c344f4856c970f 0x2e261e0858f0292 0x2d925c5c6d316b5))) (q (q (w 0x2c3c1fc4b6589ba 0x2e3e0748506971b 0x17945c8c7351031 0x2e560db85d89727) (w 0x1af25cbc88507f5 0x89c4c34b9989ba 0x2e763128af09737 0x1a6c33082971719)) (q (w 0x26ea5c6c6250d26 0x101434d49bb8cc6 0x2e86505870a973f 0x15aa5d1c7c507ed) (w 0x21ac38549e993d2 0x2ce60808b38974b 0x1d0e33184650e85 0xfda584c3851611))))) (q (q (q (q (w 0x27a43854ba7910a 0x2ea61e0814913d3 0x19400384470985 0x20f4352856a9757) (w 0x276c3854bad8e16 0x99c34049db878e 0x2ec65938654975f 0x2ce25d9c1010a69)) (q (w 0x106c2334b3986ca 0x1f3c4144bb5884a 0x19c43e7883a9053 0x187a5dbc25d1077) (w 0x178a413c763104e 0x28ec5724bb99722 0x28ee36185e112e6 0x2ea25ddc0690019))) (q (q (w 0xf540e84ba98b1e 0x19b43358986977b 0x2f064cc8688977f 0x20f25e1c6630d11) (w 0xd2c37c4bc58e82 0x117c0a1857c978f 0x2ec623f8bb09793 0x15025e5c62516ad)) (q (w 0x5245d64bcd89ba 0x2bf42b44bad8b1e 0x63c06c80f895fb 0x1fb427640f98326) (w 0x2f3e232856889db 0x10b256dc46515b5 0x133443c4bd1802a 0x2f4e103861e90f3)))) (q (q (q (w 0x7425eac5df0d5d 0xfda5ebc2d3059a 0x80c3764bd9834e 0x1c1a5edc61d0d1e) (w 0x137429e4bdd8cc6 0x22442b48bdf8832 0x14f4071850a97c3 0x20e43384be38a8a)) (q (w 0x20e62ef86aa8ce3 0x2db25f2c4350c09 0x115c3494be78822 0x12d45e884b297d3) (w 0x2fae16a869a97a3 0x109429b80110971 0x2fb62f48654884b 0x12ca5f7c4350c15))) (q (q (w 0x1cd25f8c4990926 0x12dc25980510022 0x14dc06984ee97e7 0x2fcc3f84bf58a66) (w 0x14cc29b80d309de 0x1bac5e986ee89df 0x2f4e0aa800c8fe3 0x2fde33984790ca9)) (q (w 0x12dc259805108e1 0x2fee27f800c97f3 0x191a5fec4190a89 0x10225ffc49d0926) (w 0x1cdc4154c0185aa 0x301621a853c9807 0x272638589c90b9d 0x2f72603cac716cd)))))))) (q (q (q (q (q (q (q (w 0x5645504bdd8d86 0x57c242857c9813 0x303601e821e9817 0x303e30684570c0d) (w 0x17a45f6849f16d9 0x304e22085449823 0xfea60ac437082d 0x4340064c178f76)) (q (w 0x3bc0754c198222 0x15f407385089837 0x1af40a189fc983b 0xdb43dc49fd8af6) (w 0xedc4ad4c1f855a 0x122400585069843 0x309621185329847 0x1c2a613c4dd0a65))) (q (q (w 0xab41fa4c298dce 0x1b3c3668bbf06da 0x1a22615c70d0e16 0x10d45f14c2d8cd6) (w 0x189c5c24c2f8826 0x13743564c318822 0x30d62cc85d09867 0x30de2d385a5082d)) (q (w 0x195432f84a5175d 0x1d943bd8232975f 0x2fe43ed87948ef7 0x1cfe39f89a49873) (w 0x1a6261dc8290c41 0xbc0fa4c3d85aa 0x151261fc6070c0a 0xd4c37c4c41886a)))) (q (q (q (w 0x1bf41a48c3e9887 0x1a4a1a4c607169a 0x19cc32a4c458ce6 0x31263188416988f) (w 0x19dc625c067048d 0x1812626c6550cbe 0x18ac5f24c4f8c56 0x16442a485cc97cb)) (q (w 0x314e28f8aae98a3 0x2aba62ac62516b6 0x2cf262bc4130c62 0x30742bb4c5994b2) (w 0x316e1c781d0983b 0xfda62ec38d0df9 0x5542bd4c5f876e 0x318e1db83f898c3))) (q (q (w 0xd42632c6250691 0x312633c35305c2 0x21343544c69810e 0x183c3024c6b90fe) (w 0x31be30785fc98db 0x1b72638c3790df1 0x2d340e84c73865a 0xdfe1bf86fc98eb)) (q (w 0xe3c63bc03d027d 0x31ee13082d698f3 0x31f631c81cd0db9 0x197263fc5df0cad) (w 0x1394612465d88be 0x1b546384c259106 0x292e525870a98e3 0x1afa640cb4d187d))))) (q (q (q (q (w 0xb3434e4c838a06 0x2e361db8b8c990b 0x2f8650b89e517c1 0x321e25284a10aed) (w 0x1be25dec3d71779 0x13345e14c898702 0x1b5417c86bc9787 0x32365a986f89917)) (q (w 0x1aea647c07d0181 0x2f925c7c6b9171e 0x17a41a44be58bd2 0x179c3bb872e9923) (w 0x325622f87e09927 0x15a25d6c3c11759 0x1fcc4f28533192a 0x2ebc20a8c1c992b))) (q (q (w 0x10ec3024c979762 0x326e23a84169933 0x2bfc3ec840b0855 0x6402a80cf0e6a) (w 0x14d429985690ad6 0x2bfe36c86f88fb3 0xace15987630f1d 0x327621e89950a89)) (q (w 0x105a262c0990989 0x1f6c2374c9f8a36 0x146c4c847db8f2a 0x15445d94ca18a3e) (w 0x328e02a87da9767 0x316a64bc47f192d 0x30dc2be4ca5870e 0x1b2c17286aa994f)))) (q (q (q (w 0x1f6627287d89953 0x32ae209842f17c5 0x197c656c0630981 0x12f2658c483195f) (w 0x11d46234cb38862 0x3c607880ea988f 0x173a65ac6c30e15 0xab439b485f90be)) (q (w 0x7642fd4cb78556 0x139464a41d98c32 0x32e618689b6992b 0x5740afc15f0019) (w 0x32f622f84c09977 0x17e265fc4fb082d 0x9c0fa4cc18832 0x1f3c42a86d09987))) (q (q (w 0x331618c851510ab 0x1502663c4570979 0x1ae2664c501022a 0x33362798ccb8da6) (w 0x33163868cc50e0d 0x576281815d0b01 0x12f2667c4a10d25 0x18c45c24cd188ea)) (q (w 0x324266ac41719a7 0x10445af4c918c4a 0x335e27b86b896bf 0x1a6a66cc0e11385) (w 0x2e042614cdb8426 0x1a5a5c0c43b13d6 0x10bc5c14cdd8cc2 0x12844094cdf8822)))))) (q (q (q (q (q (w 0x338605284c09027 0x2e12671c0f30311 0x204c5554ccf999e 0x2b8e3148ae29027) (w 0x2962672c6c10d79 0x27943ec4a59893e 0x1f662e7880b0fe6 0x2e12673c2e10d5d)) (q (w 0x11cc2fc8ce98c1e 0x33ae26184c10832 0x19324fcc2eb13f1 0x7cc5ac422f845e) (w 0x31862818c6096b3 0x33b60f9843f0c15 0x10ec2a280e316f1 0x33c619481d099df))) (q (q (w 0x18b4679c38f0df9 0x313e2188c4e99eb 0x12f267bc20b03e9 0x10cc2614cf98942) (w 0x33f61eb81d099f7 0x14ca67fc4e50a69 0x1b0c4fb4d0189ca 0x10bc280853c9a07)) (q (w 0x341e3da83a09a0b 0x105a684c0bd12bd 0x100c37e4d0b8a3e 0x343e3a083a09a1b) (w 0x1bf23eac1010fa9 0x1b345df4d118716 0x128c0424d138d9e 0x345e0a4856a9a2b)))) (q (q (q (w 0x1bb268cc5e91325 0x73c3404a0d941a 0x38c0064d1b8dbe 0x10f42a24d1d8056) (w 0x1cbc3bc82349a3f 0x348e28185809a43 0x1f42692c36f11e9 0x274c6314d278abe)) (q (w 0x17a432f49d38b12 0x34ae1e0870c9a53 0x2efa47ac55f11e9 0x318a696c61b0c3a) (w 0xf0c1fb4d2f961e 0xc5c3854d3186d2 0x1cba699c3c307ee 0x105a69ac299053e))) (q (q (w 0x175469bc5ab0b52 0xec41b383f69a73 0xa6414f81c89a77 0x258623a89609a7b) (w 0x22de2d583c7116d 0x33da4b1c96310ed 0x1af2146c027051a 0x177c6364cf781ca)) (q (w 0x15f4073857698db 0x340e1db8d029a7f 0x6326a0c6610d31 0x8545734d4382a6) (w 0x350a6a2c0c3018e 0x26042fe4d4381e6 0x3640c949818de2 0x116c57a4d47831e))))) (q (q (q (q (w 0x7e26a4c0cb043a 0x17a459341f98422 0x1b5435d4b2797da 0x1b8c3834d4b85f2) (w 0x2d965b28ae49a9b 0x105a6a7c149147d 0x1840064d518862 0x7744e54d5381be)) (q (w 0x355e1f288ca9aab 0xa0c0ee83e31199 0x67c45a4d599362 0x160404c8a729ab7) (w 0x15044cb89ab0982 0x22d26aec76d1662 0x29dc54d4d5f8782 0x13026b0c3c1147e))) (q (q (w 0x12fa6b1c9970132 0x26aa6b2c43d013a 0x37c2a04d678b02 0x26ac27f8d5c9ad3) (w 0x358c0064d5d8eda 0x265c3b68d651aba 0x10f404e84c29abb 0x359627f8d689ac7)) (q (w 0x12043b68d63001a 0x35ae4cb89ab1aba 0x2b7c19f8d5511a1 0x20941a987c50f4e) (w 0x33ae4098ceb0df2 0x66c07e8115119a 0x30dc28f88b50a82 0x28cc44e88d90af6)))) (q (q (q (w 0x11cc20b8ac9145a 0x10ec46d8a830bd6 0x13fc261842f1ad6 0x35742408d63001a) (w 0x35564d5876d132e 0x13fc6aa84bb0a79 0x12043b68d63001a 0x35564cb89ab1aba)) (q (w 0x23826b5c1d30505 0x2b443b64d6d8d7e 0x358e6b1800c95a3 0x326b7c53d0ed9) (w 0xf1c45a4d719ad2 0x160c61b88d114a6 0x23340ee857b1396 0x150440f8ad10bfe))) (q (q (w 0x2b245168ae51062 0x3420b84ff1aca 0x10f421788db0bd6 0x117c3b684190876) (w 0x265c4d5848108e6 0x23746aa88df0cc6 0x14f2418cd5d1506 0x2b245b34d5589fe)) (q (w 0x157c51d88e109fa 0x35546b14a3b91c6 0x265c4d584810eda 0x32418c8311aba) (w 0x37c2c04cef99de 0x10f44d5800d0a82 0x35563b689971ade 0x359a629cc530de9))))))) (q (q (q (q (q (q (w 0x35566aa899715f6 0x17c446f8abb1475 0x3f456888cd19d6 0x147c45a8541145a) (w 0x23742ba8c37158e 0x12ec22f85f10bd6 0x105c519889d034a 0x1204006842f08e6)) (q (w 0x35bc21e89ab1aaa 0x20c444489970eda 0x35a42bd44bb91b2 0x120400684bb0aeb) (w 0x35bc21e89ab1aaa 0x2aea25dc9970eda 0x1a2251dcaaf18fa 0x29ac30886a914aa))) (q (q (w 0x3252ac70f11c6 0x2332051c0a10146 0x1e346ac4ad183ba 0x183c14b85f9104a) (w 0x12944658af10d32 0x13042be80890142 0x3420b847715f6 0x237420c843d085e)) (q (w 0x13f451684f109fe 0x265c3b689ab0976 0x120464e800c98fb 0x265c4d5876d097a) (w 0x26ac25d84ff18fa 0x11cc25e4c7d8eda 0x12f2675c9ab132e 0x20fc51c8ae508be)))) (q (q (q (w 0x136c4cb870f0d12 0x198c46c88311112 0x7c50884bc9aab 0x105c2a28d551512) (w 0x13c427f899719d6 0x28b463e88df11ba 0x12ec3b689ab09fa 0x33ac2178a3a99d7)) (q (w 0x237c26d866314aa 0x13c44708a2d18fa 0x237425d84dd09fa 0x23644d589970eda) (w 0x12ee2f888311112 0x10f4418ccb10019 0x17b456589970eda 0x265c3b684ff09fa))) (q (q (w 0x2bec6b84a559356 0x2a0c52a8b370b02 0x26ac4cb876d0976 0x1d943ef44bb8be2) (w 0x2cde57d857c94ab 0x151263ec3dd11a1 0x1834675c53d1a3a 0x12ec46d843b0bde)) (q (w 0x26ac2408a830eda 0x10ec4d58953132e 0x1db44cb84bb11b6 0x12ec46d876d13d6) (w 0x74c4bb44bb932e 0x1db6302860d0c1e 0x208619f88210bfd 0x19224bbc2bb0d31))))) (q (q (q (q (w 0x1a2c2fd899784f2 0x1c3c51b89891066 0x27ee4fd83fa9357 0x1ae4541c3230605) (w 0x19a43844d558d7e 0x357627e86be9ab3 0x13f435c83230d7d 0x359612a8a649ac7)) (q (w 0x13f46b183030d7d 0x31a60e78c689ac7 0x7d24fdc35d13f5 0x359e302860d0422) (w 0x35a61da819d07f1 0x19326b7c0ef0275 0x12943404d738bbe 0x197c58b86549aeb))) (q (q (w 0x1e163c2864a962f 0x17fa6bbc43b0c19 0x10d420b4d798832 0x35f621d8d669af7) (w 0x29926bfc47f0cbd 0x1aa26c0c1df03ae 0xaa44474d838bc2 0x361e17586ac9b0b)) (q (w 0x362622f86610cb5 0x1cba6c5c7290d1d 0xa9c4fd47798ef2 0x363653686ac93f7) (w 0xcea6c7c78d04fd 0x1e0c13f4d9185d6 0x364e21d860a8f07 0x18326cac4570a89)))) (q (q (q (w 0x1bb26cbc0270052 0x365420b4d998d86 0x36761528c629b37 0x1422294c2eb0a51) (w 0x115c2614d9f8a32 0x18943034da1970a 0xb8c1dd839c9b47 0x369e5b586f49b4b)) (q (w 0x2a026d4c457088d 0xdbc2aa83fb12ce 0x1c45324dab8e1e 0x1784355406f80de) (w 0x36be31886929b5b 0x36c632b84a10cbd 0x2a1e39182a7150d 0x234c6d9c08f1111))) (q (q (w 0x36de26688d89b6b 0x1a3a6dcc2a711a1 0x16842be4dbb89a2 0x36fe2c488d69b7b) (w 0x195a6e0c5990b9d 0x110c6b34dc38cea 0x130a6e2c489000e 0x120c006843f1b2e)) (q (w 0x333427b83e51b8a 0x36c46e18abb082e 0x7444e1823d0cbe 0x3a456686f9063a) (w 0x2cea6e2c6bb0d72 0x236c46988d90846 0x15c42ea88d511be 0x117c35c8b8f1762)))))) (q (q (q (q (q (w 0x2b7446c4b3b8cc2 0xe4409785db11ae 0x2cec27e83dd1b2a 0x117c6e284130c56) (w 0x13746d8865f0cae 0x270c11e8dc30c1e 0x2b3437c831d03a2 0x1aec35c80e90dea)) (q (w 0x371638a86889677 0x23446e3c1a11169 0x2c2e3908b0a9b93 0xedc549ca930ed5) (w 0x3736399877c9b97 0x373e2b985190a15 0x179a6e8c7e50969 0x1aec4704dd38eee))) (q (q (w 0x217e42f86ee9bab 0x18326ebcc0f0885 0x108c4854dd98bd2 0x17a4303490b9222) (w 0x377628c85069bb7 0x24826efc03b0271 0x18ea6f0c4cf09b6 0x136c4b84de39b2a)) (q (w 0x285c25a4971834a 0x1cdc40c85e49bcb 0x37a623284b29bcf 0x105a6f5c5010a81) (w 0xe140e84ded89ea 0x16242cc88be9bdf 0x37ce25380849be3 0x16ca5ccc6c11731)))) (q (q (q (w 0x24b26fac4110826 0x2cc408c492d9be2 0x25c0064df18a82 0x99c0e84df78136) (w 0xb0415d81d09bf3 0x37f611c8dc29bf7 0x12146ffc1590af9 0x380e0ca85da9c03)) (q (w 0x1c2c43b87c507f2 0xf7c46588d1054e 0x1742702c71507ce 0x2b1c2ea4e07899a) (w 0x382e308868a9c13 0xb4c0e84e0d854e 0x384601f81389c1f 0x82c2044e138376))) (q (q (w 0x1e043974e15841a 0x386631286949c2f 0x2cca70dc06902c1 0x36d45024b338e4a) (w 0x18cc66d86fc940b 0x38761c586f699b7 0x236a70fc46511ad 0x11942b64e21945a)) (q (w 0x38960ad857a9c47 0x142c5f180090889 0x1c543318bc09c4f 0x38a61a186f89783) (w 0x38ae3278b3b0d76 0x1e5c0f281c705e1 0x4c06a87330ee6 0x9fc140839d0742))))) (q (q (q (q (w 0xfd43dd896f0f5e 0x1341d041c78456 0x1eec4b787af0502 0x71e11583f5038e) (w 0x2aea716c22b0c91 0x2222717c6bb0bd2 0x173c0d48063159e 0x12ec46c824713a2)) (q (w 0x1c2c702865b10ea 0x1c8c1f38583093e 0x233c1ef88d1076e 0x174255487587c6) (w 0x196c31c81cb048e 0x2b3e1f383e317da 0x16242668d8b0e15 0x234c46b85d511b2))) (q (q (w 0xa9c567847508f2 0x237c39183e71196 0xf7c46883b70c1e 0x318a567c3e3119e) (w 0x85c34788750b96 0x1f1451b81cb043a 0x21dc43988d90c72 0x127c3858e0517da)) (q (w 0x105c1db8acf0b06 0x183c71786c10da6 0x232c15383e3119e 0xf7c468872307ce) (w 0x36fc2e7487591be 0x233c45a89d11c4a 0x1bbc1db83c710c6 0x69c1b7871313ee)))) (q (q (q (w 0xc0c0058b1690c7 0x7444fbc1eb03ce 0x1ae435f86d512f2 0x220c2994d8b8bd2) (w 0x17a436a8c749107 0x342f48cb09c0b 0x17a470286bb01d2 0x11d465f4e05887e)) (q (w 0x99c11f8bed001a 0x32fe218843f1c0a 0x120c20b84fb0019 0x17a465f865f1b62) (w 0x181a65fc431087e 0x19dc6c581d10c5a 0x105c6d8847517da 0x32fc35c86d30daa))) (q (q (w 0x32fe218843f0bd2 0x15ac2a585531945 0x1fcc4f285330ad2 0x22d42c7870710d6) (w 0x39c46b89dd0322 0xcb426e88d50a06 0x3745c786c10dbe 0x12a45b388310a06)) (q (w 0x2fb438d8661094a 0x123c623847511be 0x12b42f4863f082a 0x6540c5483191c6) (w 0x202c41e85cf116a 0x14cc3fd87f30e82 0x175446c85890a9e 0xebc0c847fb8e26))))))))) (q (q (q (q (q (q (q (q (w 0x1fec4674c47916a 0x197c4bc806700ba 0x235c4ee800d0906 0x137427b851d09f6) (w 0x2dfc1708ac711aa 0x27dc30347fb8bd2 0x99c4bc81d10c52 0x17a45f6865f164e)) (q (w 0x20f452f86ea93ef 0x64461f88b50c1e 0x91c1d381cb04ca 0xe9e467871305c2) (w 0x37ec0e886290d2d 0xe9e32983a71bfa 0x18a4303820b0d35 0x153c1d38dc303a2))) (q (q (w 0xe9e24185d511b2 0x9cc13881911169 0x297e33086811712 0x72c11c863d187d) (w 0x23442af88629947 0x38241f0889d11b2 0x181c10d821d027a 0x328c0e8824703ce)) (q (w 0x233c1d38a5f1426 0x26d45bb82ff01ca 0x27dc22f8483001a 0x148c46b89dd0e26) (w 0x1ae44c886c10dae 0x105c5638b7f0ff6 0x235465f88e31062 0x17a421d843f0862)))) (q (q (q (w 0x150422143a78832 0x91c0f38c0f0ff7 0x1ac1d385e903a2 0x30fc22b87fa9063) (w 0x38441881cb0472 0x2407482fb05fe 0x91a418c3a70bd2 0x2d9a431c1cb07ce)) (q (w 0x1ac24484150ffe 0x357a3ffc5e9074e 0x50c1ce8a138322 0x98c58a83a30f62) (w 0x1c4c43181d104ca 0x1ae436b85230606 0x11e420b8ac709ee 0x110421c81650ffe))) (q (q (w 0x17a44678831001a 0x1ac11088e3074e 0x141a132c3a905c2 0x25b21d4c4430012) (w 0x11e41d447ff8882 0x27b45b64831882e 0x1ffc41884110872 0x1ac13286bf16fe)) (q (w 0x9961d385e90ca6 0x308a431c4850019 0x1e2c14149ed93de 0x10e44f68b668f17) (w 0x36c41d38413086a 0x1fea611c5e904ca 0x18f23fdc00901c2 0x7b45ab81cb1b86))))) (q (q (q (q (w 0x1b5c3fd800d0882 0xe9c24284f70d72 0x308c20b8b7f0cae 0x1fee2f482651b62) (w 0x1c1c384858f188d 0x148c389897510d6 0x110c27986b90d82 0x16fc003805f00d2)) (q (w 0x2b1c3fd88d70912 0x36c43308c23082e 0x234c2f482650cae 0x27da132c8e3074e) (w 0x2dfc27986b90dae 0x27523fdc5e9082a 0xf0426682a70342 0x22d446c892d11a2))) (q (q (w 0xcbc0c88b4507be 0x30fc17a86bb065a 0x235c2df81cd0c7a 0x237c38d84a51196) (w 0x2a1c46849d591c6 0x87406283df1b66 0x7ac303860f042e 0x1b7c0e886bb0606)) (q (w 0x105c33988df13aa 0x110c46588cf0ff6 0x90c033824500ba 0x234c003800b14fa) (w 0x2fb41338661074e 0x17a4132865f0442 0x1ffc3fd8b6693ab 0x1fee13285e90882)))) (q (q (q (w 0xea62f483a916cd 0x236446885891645 0x227470483e106ca 0x233c12388cd027a) (w 0xbe417a831d0642 0x99c33081ed0e26 0x2dfc20a865f17da 0x8c01683a90bd2)) (q (w 0x235c4ea87fb0886 0xea613288e3074e 0x13dc35c86d703d9 0x154c3e341ed882a) (w 0x2fe429987df0a96 0x1a2441f8a170fe6 0x1374062888909a2 0x18f45b3871b042e))) (q (q (w 0x123c5fb84a911be 0x365c01181ed082e 0x5945ab84430c1e 0x234c20c863f11aa) (w 0x99c33088e3074e 0x17a4132865f17da 0x1fea0f6c3a90ac6 0xea40f68aa100ce)) (q (w 0x7b62f482650cbe 0x9fc6da82970189 0x1c4c38843a9850a 0x17446583a913e2) (w 0x8844718a7d0486 0x59422c82650cbe 0x303c0e98435074e 0x2d9a1d4c5e903da)))))) (q (q (q (q (q (w 0x155459c454b8a06 0x7bc1f18b168f8f 0x22742aa8b39119a 0x137468e80dd027a) (w 0x1b045b389bd0e26 0xea4006854b171e 0x116460788d502ca 0x7b420984350872)) (q (w 0xe9c2f488e304ca 0x197c1338c7481bb 0x104421c89ed17da 0x1b5436983a70bd2) (w 0x18b46fc41ed81ba 0x20c45ab8db117da 0x17a43ff81ed082e 0x37436a86d3074e))) (q (q (w 0x181c0178d8a83db 0x2fb413381d10c5a 0x2d0a132c0dd0bd2 0x18b4303802f03ce) (w 0x79e06e85e903a2 0x181c61f802f1319 0x22d45e287ea8753 0x36c46c81911122)) (q (w 0x106400685d501ca 0xc0a2a5c2e111a6 0xea42a58009159e 0x98c11e8239119e) (w 0x2dec46f81e70396 0x127c25084a311ae 0x36c4132845f08f2 0x1b4c36083a7082e)))) (q (q (q (w 0x17a435f80dd0daa 0x1c242c18a1283cf 0x9cc138886b0e0e 0x195c38a89750cc2) (w 0xea46fe823911be 0x233c63a85e90396 0x344da80e501b6 0x18ac21a843902ca)) (q (w 0x1b540f686bf03ce 0x3741d385e90d82 0x1aec17a8b3a81b7 0xc0a0f6c5e903cf) (w 0x1ae435d80e91c52 0xbf459d42658bd2 0x36c35d81ed04ca 0x197a06dc0dd0bd2))) (q (q (w 0x36c11f86571c56 0x1bf20f6c5e901ba 0x105c3158c0f068a 0x8fc6d881ed0da6) (w 0x36c17a8b4f03a2 0x32020f6c5e901ba 0x36c420b862b07ca 0x1b4c36a830312f2)) (q (w 0x36c00580070bd2 0x7b459d81ed01ba 0x27b20f6c0dd0bd2 0x197c6d88417086a) (w 0x1afc06d8007074e 0x9962f481ed16fe 0x31d21a2c5d50975 0x1aec36a8265047e))))) (q (q (q (q (w 0x17a406e80db03da 0x19cc313841681b7 0x18f42088b2681bb 0x2dfc36a81ed81ba) (w 0x359c0e882f50d76 0x1ac121823f17da 0x17a43068211000e 0x32121c0db12d6)) (q (w 0x1aec12380e903e2 0x99636a8d4b0d72 0xbe400681f1048d 0xe9e35c86bb01d2) (w 0x9941d386d703d9 0x844133865303a2 0x36c4b585e90c1a 0xf8c12341ed8486))) (q (q (w 0x34d413f43a983de 0xcec06882f30f26 0x21943c687a7067e 0xf74468835f0dda) (w 0x1a7c4658247072a 0x8840e9896b0c1e 0x238c38986c10616 0x9941d383a9119a)) (q (w 0x36c3068243039e 0x27340c644398bd2 0x5242c18589116a 0x23422a5c56f0ad2) (w 0x4ec46c8793837e 0x1bac376854f06be 0x22742a5880112ae 0x235c46a89dd0f8e)))) (q (q (q (w 0x344f7850101ce 0x10e413b81f1134e 0x347438983a9119a 0xca41978b6709ba) (w 0x238c36086d7065a 0x18340e78265074e 0x36c4b5860f0bd2 0x7b45f6845f0486)) (q (w 0x189443a8d6684cb 0x141c36f80090c56 0x8e40f6851b0d6a 0x25ac108826503a2) (w 0xe9e2f480db0c1a 0x3a41d4c7ef0019 0x11e467583a68873 0x2dfc36f862b082e))) (q (q (w 0x2fb412184390d76 0x9940e8823d03da 0x25ac2f4860d0422 0xbfc6b341ed81b6) (w 0xe9e30683a90012 0x8f41d381ed0d7d 0x90c13281d10472 0x25ac2f4860d0422)) (q (w 0xf9418141ed81b6 0x21820f7c1cf03de 0x3144448db50552 0x183c1d38a7d0906) (w 0x36c30681d312d6 0x7b432b86610cbe 0x1de211cc8cb0bd2 0x13c11a835906c6))))))) (q (q (q (q (q (q (w 0x1e9c13f82830676 0xaa434588470f1a 0x359c6cb80c51112 0x8e41ca82fd119a) (w 0x1aec17081ef1196 0x18f4209845b0dbe 0x74c307863f11c6 0x36c4b5860d0422)) (q (w 0x73c46f87150cc2 0x1a04139826d04a2 0x17a40f686571b62 0x105c3698b3a8473) (w 0x36c406d896b0c56 0x297a121c5e903da 0xbf446783a700d2 0x14744ee88d70486))) (q (q (w 0x333435c81ef09ee 0x105c3698ac716fe 0x1c540e782390c56 0x18344b588df0d02) (w 0x117c6d8865701b6 0x7be2f481ed0cbe 0x153c1b281010ed9 0x175409e88d9113a)) (q (w 0x18346b3802b0042 0x64211cc8d5119a 0x7c4006805f00d2 0x27745c488b50472) (w 0x233c27984f711ae 0xc7c18e83210d72 0x1b5c38982f505f2 0x238c0e88ac716fe)))) (q (q (q (w 0x7bc3128dc301ba 0x36c4b5860d0422 0x195c330865f08be 0x2dfa0f7c5e903da) (w 0x370c06e81d105f6 0x36c4b5860d0422 0x7bc2f481ed0cae 0x104c3698d1881bb)) (q (w 0x90e31584168473 0x3a435c823916ce 0x7b46d880db12d6 0x7be06e81ef0bd2) (w 0x2dfc20b862b1a35 0x36c406e81ef0d76 0x36c4b581ed0cae 0x1a40b340db8bd2))) (q (q (w 0xd4019898681bb 0xd623f84c08067 0x7b62a786fd11c5 0x69c392835d172d) (w 0x17844c5871083df 0x153c2aa88a88473 0x22cc2a8893e84cb 0x157c452426584ca)) (q (w 0x3a418342f9924e 0x24aa17ec3230d6a 0x1a22132c26505f2 0x115c59e42f9907e) (w 0x136c61a431d8a7a 0x6ec0d88889116a 0x44c46a43a7832a 0x3841a68a828753))))) (q (q (q (q (w 0x2dfc27985410d72 0x152e06d88e08873 0x1a6a344c4111b41 0x115c37e46d78c66) (w 0x106c61d476d8a7a 0x1fbe1f188ce8fd7 0x23623f9c459008d 0x105a3fdc8890352)) (q (w 0x168c2eb47ff8db2 0x20c607a81409003 0x20c2423c6c10661 0x147c6394861870e) (w 0x22960738dce90eb 0x2332454c05f1a29 0x1fec468492787be 0x24ae38c8c628ff7))) (q (q (w 0x350a4b5c7151545 0x1c4c65a497987a2 0x263638a8a9a9317 0x20224d3c5bd19fd) (w 0x16e462848098b7e 0x27563898d30939b 0x38324f6c7211c0d 0x1c945ec49ef8e36)) (q (w 0x284e3908bc293ef 0x358252fc5bf1849 0x108c3f54a838e2a 0x263e38d898e8fd7) (w 0x1092543c71315ad 0x10445b944258b82 0x21e639088789537 0x292a551c71b17b5)))) (q (q (q (w 0x16dc4e94a4b8e32 0x2b3e38c8d3293a7 0x21621d3c721074d 0x16dc3ec48598e26) (w 0x29c00380a88fb3 0x2a63908b02814f 0x2eca4e6c7171399 0x16f46804ad78b72)) (q (w 0x27b62dd89ec9607 0x3672591c71b17b9 0x16ec43c4b398e32 0x2b6e2df8ada90f3) (w 0x30824e9c72513a5 0x1c646e54b438e32 0x16f62de8c9496af 0x256a5b9c7251719))) (q (q (w 0x23c25b4b8d876a 0x16e62dc8423099e 0x2ece5bf86df0d75 0x586003800902c1) (w 0x261a5e1c3c71495 0x17842fd4bc584ba 0xbc30181f897b3 0x2e262328b8883f3)) (q (w 0x15125edc4230bf9 0x303c31e4bdd888a 0x704444463d8c0e 0x13342688c2191b2) (w 0x195403582469847 0x23405c4c258cae 0x188660186208173 0x246e44a84d11235)))))) (q (q (q (q (q (w 0x235a5aacb550d15 0xf044c54c359606 0x195c6d886809877 0x25143088950988f) (w 0x25466eb860c928b 0x1932628c4830981 0x116c0244c6388ca 0xea61d4889c8093)) (q (w 0x9d2639c5710a79 0x146c36e40838106 0x320636c81d098eb 0x18e264ac51f1475) (w 0x18443764ca3998e 0x1d5e0028756996b 0x15f265fc4fd1661 0xf40e84cc782b6))) (q (q (w 0x1d2c0834ccd8192 0x12145b4474b8e56 0x2d8e5b186f899ff 0x1ca64c6872912d5) (w 0x36ea680c0251aa5 0x38843554d158c1e 0x34c6089889c9a33 0xaa44444d3386de)) (q (w 0x354e3308aaa9a87 0x3586389887d1315 0x21ac2b58b990e15 0x2e664d28975100a) (w 0x13ba6c5c42311a5 0x11fc59f44ef8846 0x2e964ba8ba49b3b 0x23846d0c0db11b9)))) (q (q (q (w 0xe2c31686fc9b97 0x34b42a986ea9b9f 0xcf26ebc713177e 0x38746f74dfb85d6) (w 0xde45a44def8dee 0x19c0358aa09693 0x381e2b884bc9c0b 0x23b2704c6c11b05)) (q (w 0xa0a48ec91d03ba 0x1e144d647878f0e 0x189461f47858456 0x1ece11587b29c1b) (w 0x20a414c8290c45 0x77455a4083849e 0x2ad607e8540849f 0x21270ec71d0e7d))) (q (q (w 0x2160c9818d00b6 0x22d2710c71d12fd 0x16fc4694e2b8292 0x157c38e85cc9c5f) (w 0x363e6c7876a9c63 0x115c4a94e3383ba 0x34240831c9c6b 0x254c35e860101c2)) (q (w 0x105c28f8ac7197e 0x2b4c2d88aa11c6a 0x1c4271bc4fd0af6 0x13c6b24e398e2a) (w 0x10226b2c28304fe 0x7744654e3b86a6 0xa9c42189ee9c7b 0x38fe15383f89087))))) (q (q (q (q (w 0x8ca720c2e90681 0x8ce1ce839f00a6 0x722721c4a90d01 0x462722c1ff062e) (w 0x2c003838706f2 0x62403f85ac9c8f 0x13946c34e49831a 0x1b443cc88569b0f)) (q (w 0x1be23ccc31305e2 0x222c48a4e4b8d82 0x7744a04a999532 0x23c614189ad11e2) (w 0x2c3e3dc8719161d 0x38b2726c21305b1 0x85416c4e4f8cc6 0x2e5a728c0c70186))) (q (q (w 0x3842a04e5386be 0x395e21184b69cab 0x31a683cd070ad9 0x1f3a72cc27304da) (w 0xdbc4fb4e5b8b22 0x39762e3870a93ef 0x30b25c3c3c3170d 0x32dc42b4c2d89a6)) (q (w 0x398602782349cbf 0xae615c82bf03a1 0xafe2ca85910fa5 0x397e18b8e5f0da1) (w 0x398613f8e610505 0x396a588c55b1621 0x7ec0e84e5b8b2a 0x1b0c3678de69cc7)))) (q (q (q (w 0x399e10386209ccb 0x9fc140801303c9 0x39a600b81e283cb 0x1cda6a6cd4d0b99) (w 0x3692735c36306b2 0x54c0064e6d8442 0x39c606b84ec9cdf 0x1c22739c44d1a25)) (q (w 0x622372c68b0dca 0x1dbc0f24e7580e6 0x27451e4e778e5e 0x39ee04f81649cf3) (w 0x174273ec8330c91 0x26fc0e44e7f8b12 0x21ac614897c9d03 0x2c4439b82bf12ea))) (q (q (w 0x25d440589d507ee 0x3472614c9750f76 0x11fc59a4d1d8902 0xe845e4864c9d07) (w 0x13025e4c7af1472 0x3a1e04c8e858902 0x1bda744c2971685 0x1d943384e8b8c4a)) (q (w 0x343e687876a8ce3 0x3a3633984750cb5 0x3a3e33984790cb5 0x3a460b2847f13b9) (w 0x1752749c59f19a9 0x1bc05b4e958b06 0x1afc5bf850680df 0x1c34321856c816f)))))))) (q (q (q (q (q (q (q (w 0x137436089e88c87 0x20461eb881093d3 0x1be274bce5b0391 0x39fa74cc6d5070a) (w 0x1f4a73fc71509b6 0x162c68b4e9b8aae 0x1dbe3b7872e9d3b 0x1a6a619c6c11865)) (q (w 0xef43974e9f8c62 0x3a8638d8cb4877b 0x2d6a751c58b0e7d 0x177c7164ea58d82) (w 0x3aa620c8c6e9d4f 0x17ec2ff844f0c45 0xd8c0ea833a9d57 0x3abe0e085da9d5b))) (q (q (w 0x2b02758c5e70bf5 0x88c11481db03aa 0x3ad62ad85cc9d67 0x2a4a75bc3130e15) (w 0x179c2ff4a938456 0xcf275cc819002a 0x178a75dc0fd06a6 0x9fa75ec72f0eee)) (q (w 0xa646144ebf8446 0x3b0672d8d3c9853 0x26dc6c0829f04fd 0x335e3698cd69d87) (w 0x3b16130826d0cb5 0x1a6434d86791891 0x3b26115839c9d8f 0xe841ce80d51971)))) (q (q (q (w 0x107426484b29973 0x10763f187d308e2 0x1aba238c07d018d 0x42c0064ecb8bc2) (w 0x3b3e01f813c9d9b 0x252768c45f097d 0x1bf2769c72d0e8e 0x193276ac3810c56)) (q (w 0x3b5e2f08b15151e 0x3b6639b882b1d55 0x2d0a76dc25b0ce1 0x1cf44f74edd854e) (w 0x2adc384473d9256 0x2ade31a841693df 0x231a546c4651519 0x2c6c17948c78d86))) (q (q (w 0x3b8635e88e09dbf 0x1c32771c6290d35 0xd5469e87cf0936 0x3b7e06a8ede9dcb) (w 0x1c2a773c2a51091 0x19dc32d4ee98b12 0x3bae35886f88cef 0x2e82776c42314d1)) (q (w 0x1adc59d4ba18d82 0x18dc37e46b58d6a 0x15342648a089677 0xb347634a098836) (w 0x3bc611e86769ddf 0x226a779c45b008d 0x224e6f08893099a 0x2e9244dc637082d))))) (q (q (q (q (w 0xb4c34d4ba58b12 0x349444f4de18c66 0x2a744514d2594de 0x40444e4a6f94de) (w 0x3bd6153895a953b 0x195277bc3870df1 0x26643474c9b9936 0x280e0ee8a029333)) (q (w 0x3b3277cc4191605 0x108c11c4ecd821e 0x183c0f64efb83ba 0xa9404788489dfb) (w 0x2d061538b409dff 0x2342291c523145d 0xf1c4624f0187f6 0x27b43e189a29e07))) (q (q (w 0x3c1652486fc8f87 0x164e2cb85930fa5 0x17f22cbc36d170d 0x395a3c3c1dd0f0e) (w 0x2ca23c5c1dd0f16 0x112c5fa4f0785c2 0x23341af8ba69e13 0x189437e4ba791c6)) (q (w 0x1c2c24d8bb69e17 0xb342384bb78e0e 0x286c248856c88e3 0x3c362c38b150e7e) (w 0x2322787cb87057d 0x240b348c9878e 0xebc13a4f11800e 0x3c5603f818a9e27)))) (q (q (q (w 0x3c5e20b86310df9 0x3c662558d4701b9 0x3c6e2d280f70315 0x3ac278ec0f5026d) (w 0xdf463b4f1f8eee 0x3c8607a813a98ef 0x394a791c45310a9 0x30a792c71f054e)) (q (w 0x1c8c77a4f2780e6 0x8f433a82749deb 0x3c640c74f2980fa 0x3cae1758b289e33) (w 0x3cb608281031da5 0x53e3968755029d 0x182c46d4f2f81ae 0x3cce2ef85fe9e63))) (q (q (w 0x3cd619d81dd11b5 0x3ad2719c2211c65 0x1b5437c4eb58992 0x2f6a79cc3871e6f) (w 0x153c3784bdb83ba 0x248279dc72506be 0x4ea48fc91f0cc6 0x13244bf4f3d81ee)) (q (w 0x13943574f3f8a9a 0x83c4334f4185d6 0x3d0e2c4893090cf 0x9be1ec826f0315) (w 0x325bfcb7f11c1 0x3d1e0608f4580e6 0x1ae435d80e91385 0x3d2636a8e8a8d77)))))) (q (q (q (q (q (w 0x3d2e0a5814d0e65 0xdd27a6c089097d 0x19845bd47a98f52 0x3d4636a86f69e9f) (w 0x298a7a9c4dd0afd 0x34c3a54a6389c2 0x2f623a5c5370a66 0x29ac3554bd983ba)) (q (w 0x350c46f4f5585d6 0x3d5e4d888dc9a87 0x2fc2554f598f1a 0x240c11589489eb7) (w 0x356e6ad88889ebb 0x237a6c2cd851205 0xe0c4084f5f899a 0x183c0e9860a9023))) (q (q (w 0x3d8e0d3889c9ec3 0x66e44e819b1169 0x234c46f84cd1c41 0x157c4834f6591c6) (w 0x3da620c860a9ecf 0x2fb6694826717d9 0x22f27b3cf671141 0x154446a4f6b8b32)) (q (w 0x22240d2889c9edb 0x3dc648f870c9edf 0x3dce0da82c90811 0x23727bac47f162d) (w 0x13344bf4a7194e2 0x3de665089bc9eef 0x64a650cca10dbd 0xf5c03c8275080e)))) (q (q (q (w 0x3df624f806c9ef7 0x6427b9c3d71ee5 0x3dec03383d700f2 0x3dee0ac85788323) (w 0x15124a6ca871299 0x34744f54f7f8876 0x10ec4c98b79185e 0x25344a7463d8c7a)) (q (w 0x202c2678de4929b 0x29764ba8a5c9a3b 0x1bfc17c4de58c22 0x18444c7887912ea) (w 0x13f447042f9899a 0x3b8e1688ee29f03 0x10227c1c26d05b5 0x3e1e0d88f85977a))) (q (q (w 0x29fa7c4c0ab018d 0xbc0fb4a7f8c22 0x103c33680a89f17 0x1b3c1b887ab0ece) (w 0x216c4b98a5d0d9a 0x25d441f8611185a 0x1d9e308899886e3 0x25ce1e0822b1a1d)) (q (w 0x30724ccc6631639 0x3e3620a8479175e 0x3e3e1e781b10811 0x263a7c8ce590cf9) (w 0x8740244f938d86 0x390e1398e428093 0x395a54cc2771531 0x16fc6f44e578b82))))) (q (q (q (q (w 0x3a762db8e9c9bd3 0x30b24d1c7231345 0x16ec5884c2d8e2a 0x382e38d8e0a9623) (w 0x3ad273fc5b71cfd 0xb347944eb58e3a 0x29fe38d8a7e9e53 0x12ea421c7231085)) (q (w 0x1c5c5d24f959d5e 0x1c9639287c2974b 0x25f23e1c5c11df5 0x1c746a64efb8e2e) (w 0x30ae3918c2a9a9b 0x3ad2588c71d1621 0x1c5c7744eb58b76 0x3ca61e98f289dd3))) (q (q (w 0x2c3a2dfc5bf1c45 0x1c8c5a04b0f876e 0x388e38f8e529683 0x2e924ddc7151375) (w 0x2fdc7c645b78b6e 0x10762dd841c974b 0x3b92277c5c109dd 0x133c25a45bb8e32)) (q (w 0x170644788f9011e 0xe72447c6631275 0xb9c4404e5384ae 0x1aac333866909c2) (w 0x1b0c2f08e2d18d6 0x21fc42687111066 0x3e362aa889c9dcb 0x386a6c5cd8b11b5)))) (q (q (q (w 0x1afc2bd857705fe 0x3d7415488989f2f 0x26fc6f34f998456 0x379e3318e4f1382) (w 0x311a7cdc1491505 0x36fc4be4f9d84e2 0x297454389449f3f 0x3e8e36188e09f43)) (q (w 0x1c343848599118d 0x3e966ad88d8918f 0x22e24a6cfa11299 0x261a7d0c8fd1632) (w 0xa242604fa783ae 0x13cc59e4fa98cb6 0x3dfc108863c9f57 0x15da108cc991aee))) (q (q (w 0x163c7cd463d89fa 0x233c46e88b511ae 0x105a7cdc8df1eff 0x163c61d4c05980a) (w 0x3eb661884169877 0x3e5e27e8c071f2d 0x227445a81971111 0x24a42a7893c9f5f)) (q (w 0x3e344714929929e 0x3ec65fe85f89f1b 0x36627d9ce2b11ad 0x257442d88b10c22) (w 0x25344ba855f128e 0x366608a8a0e928f 0x234272bc4cd1cad 0x83c0fb4f639ec6))))))) (q (q (q (q (q (q (w 0x3ede7c989169f6b 0x5f6064817d0189 0x228a7dccdb904fd 0x24527ddc8af1dba) (w 0x22c27dbc9111f6e 0xdbc45788ab1f26 0xf7c4a6c94d1f6e 0x24327dbc5c304ca)) (q (w 0x3ef63e888fb1dba 0x12642c886cf1101 0x25ec52e82991c42 0x22bc1b78b431666) (w 0x232c48a89431206 0x15f42408f649f7f 0x170c132897d0b06 0xf8c4658fbf1f7a))) (q (q (w 0x3f061ef85c304ca 0x18403484c11ec9 0x3f062e182651f82 0x15ec7e1c58312f9) (w 0x7340fb4fc58a06 0x32867bc8ca106a2 0x17ac7e280df1eca 0xbfc28186bd0d7e)) (q (w 0x3efc7de8fc1001a 0x3edc1f183df1196 0x3d8c1f385c304ca 0xedc72e4f6587be) (w 0x21ac37388a31f76 0x25d44a3855f1ece 0xf9c2e1894d1196 0x2eec2bb494787be)))) (q (q (q (w 0x160c27e8cc90af6 0xf7c7df897d1f7a 0xf8c4658f65128e 0x253628f86bc928f) (w 0x2eee2a085b5069a 0xf9c1ef8f63128d 0x2d0c4ea8cb6928f 0x30b461587d30b8e)) (q (w 0x25d451b87bb10d6 0x25644518e39076e 0x155c2ad8f6712ba 0xf7c1f189470abe) (w 0x3e4c47049478b86 0x34f44ad495991b6 0x25f415f8e5b170e 0xdb45e2868a92bb))) (q (q (w 0x268c18a84d30dd2 0x1f4a4d9cef51366 0x18743358d61170e 0xa9c347868d128a) (w 0x237a4a2c5c70b96 0x74c633495992b2 0x28a436186ad0dda 0x1ab648889170c22)) (q (w 0x25d441f87bb1365 0x26ce153855b0aae 0x216c41f86ad128a 0x207c58a8a6d12ea) (w 0x237c2ad855710fe 0x15142a0841909ba 0x25642a788d50226 0x1ab64a383df1196))))) (q (q (q (q (w 0x24124a2c47f1a7d 0x1b9c36183f7076e 0x1ab61f386ac92b3 0x17ec489822118fd) (w 0xa8c330866304fe 0x27c44c489c103ae 0x184471c8371146e 0x135c68943719222)) (q (w 0x18444c78e0b0d1e 0x37941b68975107e 0x47c1b882a711b6 0xdc6465833307be) (w 0x251a4c7c09918a1 0x329a1b8c3e706e2 0xdc446f49c182b2 0x77c0a5872686e3))) (q (q (w 0x30b4514856b0f2a 0x269451b8989100a 0x184471c804b0b12 0x244447b800d121a) (w 0x172c3b388da978b 0x232c5e289b3054e 0x1374664855b0aae 0x150427e85450832)) (q (w 0xdc42a788d50226 0xf7c4a383e30d5a 0x12547d349b387ce 0x1c342fe87b904b6) (w 0x207c37186e70d9e 0x21fc2db87bb10d6 0x155c4658add12ea 0x240c1db89430ab6)))) (q (q (q (w 0x245449983e70b12 0x137427e84191366 0x235408985410a8a 0xf8c35683710a9e) (w 0x23421b8c3df128e 0x1e0c1fc46ad87be 0x228c0898a0e8f07 0x251e2a7855f11aa)) (q (w 0x26ce07781af026d 0x140c35f8a970bd5 0x36640064a0f85fe 0x153c2a088d4978b) (w 0x382e0d7818898cf 0xc840ca8e751b91 0x372272ec307063e 0xfc0614e6f9cde))) (q (q (w 0xdc61b888e29ceb 0x15aa641c2ff1905 0x22145204f65979a 0x142c2098bdc910b) (w 0x1ae0358cac9483 0x25725eec4e51d95 0x2754375836d0c2e 0x21fc4ab86c3150e)) (q (w 0x1f42656c9750f76 0x3de646a8ecb8a9e 0x142c20984151029 0x290652085409f27) (w 0x34f44ad859707f5 0x2b7423187d30f9e 0x165e4ba87bb13aa 0x234c7d3cadb11b9)))))) (q (q (q (q (q (w 0x23742cb88d09f6f 0x156c6988c6709ba 0xf7c3e8855f0aae 0x165e1f38f791196) (w 0x1f3c3738d3d07f5 0x2b7439f8491176e 0x21ac3dd858913aa 0x23442ad855712ea)) (q (w 0x1a0c6988c6709ba 0x23542af83710c7e 0x232c2cb87d10a9e 0x1ac32d449187be) (w 0xf9c24845978906 0x10442508aaa8923 0x235a7bccb83097a 0x156c76044918922))) (q (q (w 0x32b45a189d51ac2 0x3eee4ba87bb076e 0x34f44ae87cd1e11 0x2d0c2c889d5053e) (w 0x1eec2a7897f12fa 0x25764d287f912ea 0x34f43738e5b0e15 0xedc5a189d507ee)) (q (w 0x156c4ba886b0f76 0x1c243078cdc9e13 0x1b0c4e44fbd8dd6 0x3efe22c84449393) (w 0x14cc2428bfb11a9 0x31ac2f085f31226 0x160c2bd857d09ba 0x216c361897d0dd6)))) (q (q (q (w 0x17ce4d287f912ea 0x19542be866114e9 0x31ac2f08913090a 0x340898c6709ba) (w 0x157c4a388d51146 0x1b0c2f685f30a9e 0x244448b897510d6 0x142420988128be7)) (q (w 0x27dc381897a9027 0x25d43dd897d06de 0x22ac7dd88b09147 0x228608988a31142) (w 0x13c44508d9b1709 0x17cc005847b1026 0xf8c46583710922 0x2754760481387be))) (q (q (w 0x2412450c8ff1256 0x112c4508cad12ba 0x25fc4be88d50a66 0x25d44d287f90f76) (w 0x15f426e881317f6 0x158c4be85830af6 0xf7c1f185f31196 0x32b449148138922)) (q (w 0x14cc22588a10846 0x15ec2be84dd08fe 0x25fc3dd87f90b06 0x23544ba89a512fa) (w 0x13fc43148a39196 0x228c7e1857b0afa 0x12441f185f31026 0x360c480481387be))))) (q (q (q (q (w 0x1c2c1db88ff120a 0x3eec48048a392b2 0x2412455c6a90bc2 0x22ac45048b19e12) (w 0x156c4ac88a31162 0x21344ba886b0f76 0xedc7b348a390fe 0x319c2c181131ac2)) (q (w 0x22c445184dd0af6 0x1c1a455c54f11aa 0x160c43587bb12b2 0x25d432a857d0cc2) (w 0x3664455800d090a 0x17b4409854f11aa 0x12441f185f31196 0x7da2f9c3e707be))) (q (q (w 0x34c46334813946a 0x22ae2a788d50abe 0x242a458c4590279 0x228646a84231142) (w 0x2844484895d11f1 0x1fe4299844b1142 0x26944be897f0f76 0x23542a7856312ea)) (q (w 0x13f41f183e71196 0x15ec2be84dd0a06 0x12442f9869f07be 0x13f46988540920b) (w 0x25f42a7855f11aa 0x24142c184910be6 0x241614b892a8be7 0x10631a804108b9)))) (q (q (q (w 0x24344978cad1269 0x39c7c9490b8fa2 0xf7c465890b1156 0x22ae1f385f306e2) (w 0x230a485c5991175 0xedc687822b1632 0x170c7d0897d1216 0x248e0a1815916fa)) (q (w 0x94c4db86c31f79 0xfdc18682970406 0xedc594895b1a1e 0x1eec42d886b1216) (w 0x170c4ba8fa112fa 0x248c00680cd02aa 0x24be65d81430666 0x23dc48989731175))) (q (q (w 0x319c26e8b7d1146 0x153c2af81430752 0x3664006815907be 0x32ec497854f11aa) (w 0x17cc1b883df1156 0x17b453d85f28753 0x39c0b348a38752 0x228c7cf8a7318ce)) (q (w 0x231a451c3e30be6 0x94c186836d0ce2 0x343c4ad8b2907ee 0x21ac4858499076e) (w 0x25f44bf8fa10f76 0x55431f85c312ea 0x17b453d8143001a 0x153c5e288d49157)))))))))) (q (q (q (q (q (w 0xf8c4518a7b1156 0xdc434183df0752 0x321d4c5ed0be6 0x204c1a848a394f6) (w 0x22c422348ab86a6 0x39407386be918f 0x12440af85f29217 0x153c491800c82bf)) (q (w 0x17cc248815f11aa 0x5647cb415f87be 0x57c27e8ad5001a 0xea42f584911216) (w 0x22ac4bd415f8be6 0x3cfc4508c269157 0x1f142c18f6b0aee 0x21fc3b5897d0fea))) (q (q (w 0x228662888d50a9e 0x228427e8bbb0aed 0x19c0ac865b0ce6 0x232c006806900c2) (w 0x17cc2e183df07c6 0x12441d4815f06e2 0x319c36088aa82bf 0x39406f80e70d7a)) (q (w 0xea42f9837102be 0x16fc469415f87ce 0x235c6df83a991ba 0x29ac1db85b68923) (w 0x235c47088d1119e 0x39ba2f9c3df07c6 0x1502450cdc902ae 0xdb452e48ab81ce)))) (q (q (q (w 0x343c06a8881136e 0xedc1158a930cd2 0x77c14c8ebe9103 0x108c75a874b1076) (w 0x220446e898f11a6 0x1c3436786cd0936 0x36fc2e683b70b6e 0x1fd44ba886b1016)) (q (w 0x12c3b5878d10fe 0x234446788d70a9e 0x1a7c341833311aa 0x3d8c08f85c30ff6) (w 0x3d92440c3df11b6 0x19a476149238b12 0x24be1db822b1526 0x77c2138f330ca9))) (q (q (w 0x3ad42b4846708be 0x263c2a088d309ba 0x1b34330892f11ba 0x16dc386814b0d9e) (w 0x1a7c6df83b71246 0x207c4ba886b1016 0x286c3b5878d10fe 0x233c46b804b162a)) (q (w 0x34440811311a2 0x1fec7b183710666 0x57c440c8db0b86 0x5342b7492387be) (w 0x1d3425e800508be 0x235c467810711a6 0x14d420c84290846 0x140446a854f0a66))))) (q (q (q (q (w 0x42c07780eb09ba 0x286c49180cd05fe 0xf8c43f8b150fea 0x3d8c6e488db023e) (w 0x57c1ef83331196 0x2284440456f8be6 0x1bba440c3df02be 0x4da491c35319ca)) (q (w 0x319c49183511f6a 0x39406f80d901ce 0x232c4ba885b1102 0xf7c2f9856f1ec6) (w 0x329a06cc15f032a 0x120425e456f88f6 0x106421188d30be7 0xfcc35086ee9103))) (q (q (w 0x440ef82830bfe 0x220429b85330e96 0x2f5a0efc04b0a9e 0x378c1a8869b06ee) (w 0x23540898c7703ee 0x1fd440f878d03be 0x25d443f876b10b6 0xf8c72e86ad11c2)) (q (w 0x6541b88333001a 0x3d8c08f85c30ff6 0x57c06c88cb11b6 0x2fc7de41df87be) (w 0x30dc0c6818b075e 0x2a1c1a989b3007e 0x25d442d886b0d86 0x1fec0ca8917128e)))) (q (q (w 0x3d8c077810b0b86 0x57c06c81df1b92 0x309205fc3df06e2 0x1654330883b04a2) (w 0x358438488dd0b22 0x1bac1db86171dca 0x21ac42d868314d6 0x153c46788cb12ea)) (w 0x1a846cc88d48d43 0x77c1f180bf11c2 0x36446d83710bda 0x17f)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,220453289410566),(25,25390246351217788077613065),(26,129207314800782),(32,72845602970113498817044625),(36,128103306305670),(53,13892935819),(55,370240508544743051130977787889309098033158),(65,321265438430319699119964784956359499186314),(66,544755279439118145865691332752),(81,113811198722191),(83,113261375783055),(84,13577312604388663763017),(91,8966135553199758000274),(92,673463562802440916150167601159),(95,337600321797850796949040951388166995845214),(108,41210733363338403848959186255104188510),(109,16309379303),(110,981896331680506002),(120,64383048328715367900954771),(124,544757697290793403921059741836),(167,2139948428184489377798),(174,1094495119531794579),(175,5030607089436986091373690085949472),(176,102265051635847),(177,119859250954395),(178,14362984543),(190,6973661979718022447240),(200,584374196584054767858239045771),(205,85772108308513),(227,174243515532930815350438074963846827999279),(228,222104838832168),(236,13208413748962376736809),(242,747804643539490373091471999016),(243,9187577560622870315189),(246,1044936275129999447),(247,3579091724402445123609),(252,128106460790951),(260,124523196595302106745061384),(264,74962330121229603585056975),(279,13355924648406880313355),(281,777516413555760094553181634604),(284,38689869460746878073749542),(288,1062978718233223343),(289,1121524415823773900),(295,31435871654542306642878486),(303,128452353101016640017219596),(306,1117015867252736089),(311,4462605538907061055616509398958228),(326,100067437764751),(345,33851841631294956146851856),(348,98967926202513),(351,224306882388040),(366,1080969475564880016),(367,8634112159971199967296),(380,316949224232528777659311390799),(382,134704335896755),(397,126034796609696959604080660),(398,1049465171444646094),(405,121508719665298),(418,1802335),(420,1121523866068074670),(440,614090803521052000414520320094),(441,36269877760486248263516184),(445,136905573802167),(447,136904768413865),(465,4722789853673566847002),(467,106392593294463479491338334),(468,12766200854575686836250),(478,14314948153214964662301),(519,220457719136328),(526,67797402372312750923445173886997069834),(530,103375480398456633684475911),(540,1094498968695120058),(563,27506161805062804009533446),(568,8892109854235006476430),(581,8634067138824709456076),(584,12766200861180407062554),(605,1835103),(610,932356186828841099),(630,34457559077345613054541842),(631,56831271426894235342291427456484769871),(657,134702188167317),(658,9003002017000365203609),(660,36574249222369283047620663),(664,16175169585),(671,968389381894381715),(673,69521167673662057521266822),(677,15772475506),(695,8080597252170094690443),(698,990912328974876819),(713,1837521980522823709),(715,129758144356491),(727,123160135155868),(728,133605361377430),(731,63778184716348),(732,100949106403997718168330257),(733,517244485545700965753035444333808472956975),(734,124829228345221518832894039),(735,12765628834750780792858),(736,6774834895136207209545971211386927),(761,120410416398475),(784,36271648864101102147436584),(798,1094495670428688586),(801,63145347830451359732031829871780257818),(814,1062978719843696715),(824,33853944816841031007174696),(827,1058458625931321514),(836,1085496166949920910),(854,1499200),(858,9187573052623585460403),(861,9003105606937009922230),(866,113643749955256794804297784),(875,136905372336297),(882,7708226811946639649682388093968432),(904,28455207006),(914,279803768724178326555694850080),(915,213856219643910),(916,4169446096401391386672),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,34456525915544702910005266),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,11142315338119445266446),(925,3449143),(926,2454451369135528068880331086094368),(927,4722803383716721328160),(928,3547451),(929,2596428236058526387165762186502204),(932,3514641),(935,3318039),(936,3514649),(937,3186971),(939,155582103371782),(940,3318043),(941,3547421),(944,3318049),(945,216057524879400),(946,218256548134952),(947,38690090848697360352673840),(948,216059672625224),(949,28992077918),(950,1121514518809747640),(951,162181455118376),(954,3350823),(955,3187043),(956,164380478373928),(957,32038452888361113923944458),(959,3350827),(960,3187015),(961,316932297315451575566866890784),(962,32644945066125572801159182),(963,31435871654541756417302542),(964,20335034462),(965,2089320948200596116642836349575182),(966,3547439),(969,123705863905344),(970,213310893555784),(972,36272091640008663909163026),(973,3219787),(974,3383607),(976,3121473),(979,3547447),(980,36270136028414079079350296),(983,3383611),(984,3416379),(985,32644945066126123295170586),(986,2842939),(987,13872496542762679066649),(988,1441187618846343216),(993,316947410622438421332469669935),(994,3547457),(995,316949224343168704206558650393),(996,195168951697480),(997,3318091),(998,3318099),(999,222656742391880),(1000,53332421574688),(1001,224306009833544),(1002,2332704912893443004169322554933273),(1004,174243681666147888533857810186315397447712),(1005,32039633624114613744893962),(1006,15101173963),(1008,13893189703),(1010,3023183),(1011,3481935),(1012,3514703),(1013,297137346941367964621597106216),(1014,186372858675272),(1015,1499194),(1016,7627077366491404415415201427030088),(1017,896308694488260742),(1018,3449175),(1020,3514711),(1021,123158188392481),(1022,73752592532275843088703636),(1023,1121531011081502901),(1024,123709756276893),(1026,3514715),(1028,100949254004974105169363023),(1032,869298644347756697),(1033,1085493965711794310),(1034,9150670556728431050952),(1037,3383655),(1039,3449191),(1040,31133455732197912253612054),(1043,33853797224871843798024232),(1044,36271907132035531643879464),(1046,13392912720395093475376),(1047,11437445227251558137903),(1048,6789217058629136621704),(1049,3481963),(1052,1666456664482406450),(1053,33853944816845430664527916),(1054,1414180314733232157),(1056,113809588076679),(1057,299615645646426766220542205984),(1058,837771247530205330),(1059,6936804533563976482933),(1060,316932297315451575566866841614),(1061,1666398390298755122),(1062,3449203),(1066,36272091640008665385730100),(1068,36574286196933771651694657),(1070,38690090862210908685041720),(1071,2596448045819348736855267885908000),(1072,9187293788211378331784),(1073,1058466322579603590),(1075,126455515504777),(1076,96718788228419618752167965),(1078,576520132240310332),(1079,132505983885488),(1082,134706416558269),(1084,508960090381549647),(1085,3383667),(1086,25569525854),(1087,28186771550),(1088,986364741365194823),(1089,4722789869618968805446),(1090,38689094508318756245340177),(1093,864786795631353905),(1095,1053965465691201632),(1096,12322934001327489499206),(1097,1080977169931051089),(1101,1121524414548639913),(1104,7084391982655930638369),(1105,1058470167649075334),(1106,133055739748507),(1108,111611974123661),(1109,118207903088787),(1112,7416487435122425118868),(1115,68010231737541454230691894),(1123,569517102945257196904988704902),(1124,1116978477548445757),(1138,968358042658816138),(1139,1080959577744744497),(1144,747786514375139103323181146126),(1146,9150404769024406110233),(1154,1441249191900176416),(1157,133605830647955),(1165,8265069165717538734161),(1166,8486430115490425069607),(1167,1080992567254687822),(1171,1581110),(1172,9150666047630171045977),(1173,1441187618846277664),(1174,123159933321309),(1186,1058466873409659027),(1190,1094496219781808306),(1192,8523413693231168536710),(1193,133605361377478),(1194,9150621011627119288416),(1195,3449209),(1197,4722789856972772868128),(1199,783720353071489158),(1200,1058459725644292241),(1201,14056995480656868147232),(1202,136349643186265),(1203,3088705),(1204,316949224343213728106459562016),(1205,1657386792460615728),(1206,1094492921112117382),(1207,3383599),(1208,299615645461932319828600889361),(1210,27717009502),(1211,132506990272685),(1212,8117409665079062012051),(1213,4722911482202540408888),(1214,4722803383716721393696),(1215,4722803383716452892704),(1216,316949223900487379383126261798),(1217,79172421296209),(1218,131951059804241),(1219,3099395317540793450536),(1220,3481959),(1221,1711434386572542012),(1222,1711429987989159996),(1223,129206508986507),(1224,1058466873409683663),(1225,9150666051479267770566),(1226,113812742267015),(1227,109411771653782901061181479),(1228,4722888962556008579164),(1229,8707854111270720045196),(1230,11142297321521979711530),(1231,9039999100585275711690),(1232,968390482010407111),(1233,11806425149669892284448),(1234,28723642462),(1235,12618090910408166268950),(1236,118210788794503),(1237,8620303888645783627377463232553007),(1238,11142315338119512449038),(1239,11142671148878353784846),(1240,11142671185715952746510),(1241,55616380669045303061651592),(1242,1094477525801844870),(1243,34456378341592113233592338),(1244,11437526296992653131814),(1245,508965588073840688),(1246,136355885252793),(1247,1711434386102509621),(1248,986399382491603083),(1249,837771247731761298),(1250,2629947),(1251,106115288629401),(1252,2596448045517117281951610592264224),(1253,1581102),(1254,1585320400987529296),(1255,3121523),(1256,3514721),(1257,29319808793399880902377504),(1258,1441218405574549536),(1259,22482518110),(1260,15033958529),(1261,38689906286660137274048541),(1262,14631485535),(1263,120407060603014),(1264,842259452384133254),(1265,102814874558598),(1266,3383643),(1267,707150362641645626),(1268,606654394809610878207796936730),(1269,127008023109834),(1270,12987016787981905813536),(1271,14020646962702467276860),(1272,3481903),(1273,3529495828900049872501464530944014),(1274,2292177233096428516290289721532430),(1276,2596433175123707895498212230037526),(1277,2596428223363366232483282861367318),(1278,777500098112323837167787278395),(1279,2810167),(1280,3088727),(1281,38689426680315922522431502),(1282,15975808188523768832038),(1283,136345952133207),(1284,38689205287875036433350678),(1285,3416445),(1286,62478746394127924395127306217507848288),(1287,73450730030264758886940819),(1289,13577312603838975057999),(1290,316932297315451575566598406158),(1291,3383631),(1292,2892111),(1293,3416411),(1294,16644571265),(1295,16644833409),(1296,136355549806721),(1297,932353986194964614),(1298,990912328639307915),(1299,423374102322216989),(1300,13208413754460270542886),(1301,128650578813027),(1302,133056611278947),(1303,116560246309013),(1304,66196252509633430609363084),(1305,118211795427475),(1306,16174620839),(1307,3481969),(1308,3383659),(1309,9187568551774012473544),(1310,127007485706375),(1311,11585037195888474431514),(1312,599232500292500697545736077446),(1313,6494024117452704669832),(1314,132504104632497),(1315,986406530189934742),(1316,7084382987553988771984),(1317,4280058992004488953888),(1318,932325396946477190),(1319,113809252556943),(1320,3121515),(1321,32644945174231758020362300),(1322,181972664418344),(1323,986406530055766216),(1324,121510196502728),(1325,905332389169143944),(1326,4722911475605470642232),(1327,38689869442725882091987023),(1328,101716906614956),(1329,284752506234715910802440798214),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,16643956851),(1334,3416435),(1335,1116998270905163831),(1336,16108044397),(1339,3121467),(1340,31133455732197912253710374),(1341,129207784136843),(1342,129207784038539),(1343,111225640025575111036100625),(1344,113643491664804369251631160),(1345,34156102421708652494954522),(1346,105561236906039),(1347,544998783139381304),(1348,110514207260777),(1349,11585073225236054728730),(1350,109411771653779054783848495),(1351,3416427),(1352,851282596369686674),(1353,38689574254271261716135983),(1354,16175136817),(1355,1058466323049865370),(1356,1080969473349263407),(1357,1035948325181448397),(1358,83568722632727),(1359,118211393167510),(1360,1094495120404332698),(1361,113652604392412726822567977),(1362,123709890977992),(1363,864776894657568827),(1364,118211393175753),(1365,1117025214578606280),(1366,968389382498336903),(1367,136905439903956),(1368,113643749955257344492765209),(1369,1616823056242884630),(1370,14430126103),(1371,1085495617529675945),(1372,16711614569),(1373,1121530463741853896),(1374,1914089222441615402),(1375,1914056233065988110),(1376,17833685210871661313736710),(1377,136355885326525),(1378,58337054090517623562469515),(1379,133605831188693),(1380,1094498968963555482),(1381,129207314800838),(1382,16712106153),(1383,14020966698481915174944),(1384,100062470725671),(1385,120410617782426),(1386,1094498968359362743),(1387,12618009843415447429145),(1388,4722789871818260496410),(1389,4722848418613416312911),(1390,53332421525578),(1391,1441187618644819997),(1392,130307833176236),(1393,1085497268072095913),(1394,1630365194696540234),(1395,109412682498185),(1396,136905372786864),(1397,27506272503542194532073478),(1398,16174678121),(1399,16174096433),(1400,132506856521949),(1401,23287824478),(1402,60452784991338113027678348),(1403,1040449725517127830),(1404,1558298803491651610),(1405,13892804747),(1406,287236849347507371761057022026),(1407,136903493353653),(1408,111225898316026438285271081),(1409,12618090910408166268998),(1410,133604756594739),(1411,1085497818096238760),(1412,136902151184556),(1413,13577312604388730871887),(1414,61057026490673648194666635),(1415,3984911086825069019184),(1416,12987052816778052313120),(1417,1035925232752582790),(1418,27918336094),(1419,8670987639222433071242),(1420,4722803383716452499485),(1421,168776242905094),(1422,576524531226361948),(1423,55616491349509745386070151),(1424,1855553423006335036),(1425,14020070494803673833564),(1426,15101075609),(1427,8966198612941531087050),(1428,4722789854223926706202),(1429,1058459725509836934),(1430,4722789852024635015190),(1431,38690090763120168722120729),(1432,14430126215),(1433,3579091739248066830361),(1434,13893189767),(1435,990912328437940363),(1436,11806208973588639514641),(1437,136902688047273),(1438,1035946125889749192),(1439,1035945575932575944),(1440,111225344855148633803726895),(1441,423374103060545568),(1442,15906644173),(1443,130307229122760),(1444,136901614297260),(1445,13208413754460270772294),(1446,136904701657257),(1447,1121523315976364201),(1448,1121529913046130869),(1449,1121498023584923801),(1450,38689906381259372707414064),(1451,423374103060561962),(1452,1040455772629557383),(1453,136905574195431),(1454,113812742398087),(1455,1058472370632253645),(1456,1058469622188753101),(1457,14020646993490134925372),(1458,109416789780668749611425866),(1459,1117026313418997970),(1460,986403780672577675),(1461,1612416766616289350),(1462,8707921672962785788108),(1463,1085473625149415592),(1464,132506990280809),(1465,616566985867583820107105132576),(1466,100949475365906288218857546),(1467,98416425255046),(1468,127008023134415),(1469,136905372827879),(1470,1499182),(1471,124259109585010),(1472,8634116677871190270156),(1473,1053962173465329862),(1474,132506856521932),(1475,224854490456104),(1476,316945295002213565533790887965),(1477,1121529914053157077),(1478,38689094508320405579890717),(1479,9003105606939157643476),(1480,195164521971718),(1481,4206317070394803175430),(1482,123709823361169),(1483,4722789856972504432672),(1484,601692661014457536417509113882),(1485,264944558653512676857186967592),(1486,1121528814071767261),(1487,132506721984673),(1488,1878135743378587708),(1489,15975456864322930016288),(1490,8929282601847367581901),(1491,74960116007462272821067808),(1492,38689906295681632461873181),(1493,8486466158039729242251),(1494,7708172398800219968447085843800093),(1495,1080993118353596618),(1496,8855495625552529318092),(1497,1117026313418735794),(1498,27506272508047443628711954),(1499,7707632597100673135379230344486984),(1500,3911169165215450349574),(1502,106115557032093),(1503,4169455099202062680104),(1504,508965588745044048),(1505,4280058992004220321821),(1507,136905573720215),(1508,1022604971449958754996294475818),(1509,75264524642109967228846280),(1510,14429634643),(1511,104576031423286146071412815),(1512,6775131975356348764950071230414920),(1513,986374640459923590),(1514,1666456664415027250),(1515,132503232192657),(1516,108203104088588605979025455),(1517,108202698242195238399959087),(1518,111829881547431942942285874),(1519,14429085767),(1520,8377167514680766094460943858262090),(1521,1089990971021230278),(1522,9187573052624927908041),(1523,8707921672962785788105),(1524,132506990485703),(1525,132506721984657),(1526,1094503917571096749),(1527,1044962121573015718),(1528,12322848430735546228806),(1529,1012735900909727103666564030482),(1530,6937420966373282454330931436748870),(1531,1085496717980950733),(1532,6775141880085588885621298107613254),(1534,14429634631),(1535,1630361895557636173),(1536,8892199941622528737425),(1537,198465338834984),(1538,1040449725651370188),(1539,1117026313419071698),(1540,8966104026352293486731),(1541,1058466873409495179),(1542,70124486732194071539032209),(1543,127008761258150),(1544,73450951463264434129682638),(1545,127008022642823),(1546,968390481809039495),(1547,15200693613226860347424),(1548,118207768879242),(1549,63475173277808086433841299),(1550,8929215044004330766538),(1551,11806461204855794393129),(1552,106113677393936),(1553,869283246352506959),(1554,8707921672960638042284),(1556,174244678404583228306106436062843748286496),(1557,940931148387079202435282509884),(1558,1657386792259428429),(1559,1089998118048161993),(1560,132506856513737),(1561,1666466566462398514),(1562,12618554794363924963398),(1563,121510733349021),(1564,55497418992198156086805039802011418694),(1565,14020070494802197045277),(1566,132506990420113),(1567,8560329705972183711912),(1568,127008023060630),(1569,16712106041),(1570,132506923630797),(1571,1080993118353195178),(1572,1121528814004502732),(1573,837765199746654363),(1574,71032730754029767500349595),(1575,1121523315976560841),(1577,136905439903965),(1578,1121529364297343197),(1579,136905439977673),(1580,8486497687635368706248),(1581,1121498024121827481),(1582,136904768495769),(1583,11806492703664504242208),(1584,1094495670428213395),(1585,13355924648408021327914),(1586,1121528813870399662),(1588,505134246415729269340753707144),(1589,4722888963654916227154),(1590,127006881423459),(1591,1612416766616059942),(1592,136905506611381),(1593,995415928602190022),(1594,134706416476340),(1595,6752269527285920612497),(1596,9187239745015581425809),(1597,7084346957107501006992),(1598,1531968),(1599,129758144053347),(1600,1121531011685253288),(1601,1094498968963309715),(1602,1085497268139040913),(1603,130306826453197),(1604,136905573720217),(1605,1121529911972421813),(1606,1121530459177943193),(1607,53199119357155448965939336),(1608,9187573055923731357870),(1609,4206335084795594637352),(1610,75264672265609850461593800),(1611,73148867582310617599099087),(1612,1044962122311327951),(1613,8707921672962383143112),(1614,14430101639),(1615,134704336044232),(1616,337600820359877644276815514421655892050054),(1617,8855486620551492485288),(1618,136901614207129),(1619,986399382491603098),(1620,1666395090622799925),(1621,1089990971021189321),(1623,1058470171139195019),(1624,129207784562827),(1625,127007486197961),(1626,113643749955257346237980728),(1627,1842034374364004401),(1628,6368958884011645846577117779017768),(1630,13892698187),(1631,133605361377415),(1632,1612398074985767010),(1633,819750800968704143),(1634,7707632598309672750977353947643976),(1635,990912328102273181),(1636,133605092679827),(1637,1121529913046376658),(1638,54408155911279365730738318),(1639,132506856521931),(1640,129206509478086),(1641,1121528814071546057),(1642,1121528814071611596),(1643,1121529913046425813),(1644,837771247731761303),(1645,16712081577),(1646,132506721845357),(1647,1053962174002225353),(1648,7637861869307659632774),(1649,56826191963904516446904460),(1651,1666430276136091730),(1652,132506856292457),(1653,118210788909194),(1654,1044962121035997319),(1655,1040449725315235974),(1656,134702590951592),(1657,136904768299161),(1658,136904701190297),(1659,1099011913835307155),(1660,130306021105862),(1661,113812943519879),(1662,869298644012302493),(1663,1058466323049701515),(1664,10403111055),(1665,36574249190831991028121632),(1666,1094492920844198035),(1667,232760536037143348928926007322),(1668,6530931122447393611910),(1669,134705007132872),(1670,136904768495777),(1671,4722789854223926640666),(1672,136904768495785),(1673,4464639049123836264488),(1674,111229772163807112736407569),(1675,104575551798932480008347677),(1676,111834567592453638510764082),(1677,9150688574425945243852),(1678,106691282672723124969152526),(1679,118211392749703),(1680,32038674276311596202786826),(1681,1094495119531524243),(1682,1116992773347090489),(1683,544988887332945945),(1684,1094503917571096746),(1685,14020102016151365050397),(1686,4464621032526035189812),(1687,316945294448680621889538097184),(1688,118209782145048),(1689,7932924193448164597817),(1690,1747432393037717551),(1691,123709890822301),(1692,15101132957),(1693,96718788228419618550841369),(1694,1819489987075645487),(1695,120960977551507),(1696,16174678125),(1697,131951059410991),(1698,7342524800849396482188),(1699,8117414157133615882380),(1700,8596975459854200217740),(1701,1121529913046163637),(1702,7708187195749282681807231766986832),(1703,11585037213481465929757),(1704,1040448076048335047),(1705,1117025214175707245),(1706,8966135548799832473746),(1707,1531950),(1708,14020102020550418202669),(1709,85771571437601),(1710,1094498968963571890),(1711,10469482555),(1712,544998783139414076),(1713,73450582456316567458594962),(1714,6125438744705404038538038238920710),(1715,8523413684433464967302),(1716,96718788228419618215272465),(1717,1360178899908419598),(1718,124258908258418),(1719,6789122481387425939603),(1720,968389379008577670),(1721,1630427866859126826),(1722,131957301944492),(1723,1040455773166624934),(1724,1612398074918617126),(1725,1040449725651321031),(1726,69823804979453883109982342),(1727,1058470171944542378),(1728,31131758528153741401669642),(1729,13651113095330943262802),(1730,8855274904080005603375),(1731,111829918476942290041921591),(1732,129204025663563),(1733,126457662332999),(1734,1878064824006098994),(1735,4722789847626051567654),(1736,11437499272096421175334),(1737,1044962121573064870),(1738,128107534688406),(1739,127008760782983),(1740,120410953146515),(1742,8671005662968670707912),(1743,1089992620221554834),(1744,16309346410),(1745,1121528813870399654),(1746,1414162722278776874),(1747,13208990287230585815110),(1748,1049465171377447046),(1749,2454451367624075745539355601797145),(1750,13651113095330943262770),(1751,136905372827849),(1752,129207784546474),(1753,79170139185167),(1754,113259361722383),(1755,123152886276175),(1756,105560699969583),(1757,111225898279992691517685777),(1758,1013430326440575130),(1759,14630527069),(1760,106390194929471083826642973),(1761,1085496717980573866),(1762,1657386792527921232),(1763,85768417058849),(1764,105563586043937),(1765,15503081578),(1766,164378196393990),(1767,136904701386921),(1768,13614120508748389236750),(1769,213862662881379),(1770,134155586650226),(1771,7626485627525553365355790273511464),(1772,1094503917571063974),(1773,1094503917638443174),(1774,995415378779332754),(1775,7416311777694326096007),(1776,136905372278929),(1778,38690090848697360352739384),(1779,517290349550164463064450039035320150122540),(1780,12322906976431257542726),(1781,133605092409491),(1782,968389932053233811),(1783,1121530463204679852),(1784,968389380820631698),(1785,995390085313699978),(1786,121510666248348),(1787,96217066512527),(1788,130304208887976),(1789,11437499272096421175318),(1790,1085496717980590253),(1791,990912328102027403),(1792,1058466873409249419),(1793,1843233),(1794,1094495120404078731),(1795,995415928333787334),(1796,13651694059682874056786),(1797,56825306493165181198278796),(1798,75264524642109965081100456),(1799,1085466478122467473),(1800,7416311777694326096017),(1801,7416460396482029322385),(1802,869298093518282912),(1803,179773641162792),(1804,1121528814205984944),(1805,914332989407846546),(1806,4464548966684787605536),(1807,119853948723275),(1808,4464548966684519170080),(1809,4464535439940503601184),(1810,990912328639144093),(1811,599232500292500700848365093064),(1812,136905573720243),(1813,85768014356507),(1814,13355929156955920621615),(1815,13825204315),(1816,106389936675054052161749017),(1817,51686301618930709220950063),(1818,1094502817254269129),(1819,1094502817254269082),(1820,28455084126),(1821,869298093987987513),(1822,95664424280103),(1823,96718788444595699669393440),(1824,11437247068317056942099),(1825,16108069005),(1826,1819518574713471015),(1827,1121498024188764299),(1828,4543799557155107736773363735101585),(1829,16711614581),(1830,8855301948225745174700),(1831,13355951674954057474095),(1832,594269253716565678909459382412),(1833,11585046203638290464813),(1834,118211594313875),(1835,100949475365906288218857486),(1836,1067448230181216398),(1837,222657614946376),(1839,297140974715081595626671513649),(1840,747805852612901954708832616486),(1841,12081004585),(1842,4464639043075850993704),(1843,36271648864101102483046444),(1844,10847144907794660253719),(1845,1842038771873669164),(1846,1414224295198384181),(1848,34457559077345613054541851),(1849,36574323090422467819790376),(1850,7416311777693990502540),(1851,6125540256393235927987932551790632),(1852,127007485730951),(1853,963866537256673375),(1854,1914089222441812010),(1855,12987016787981838319633),(1856,122115527851568498404065320),(1857,129207314800775),(1858,120410415939723),(1859,120410415964299),(1860,797188815453642784),(1861,1121530463808970936),(1862,1085496716705767594),(1863,1085496717511073962),(1864,129206979223647),(1865,75264524655620216825012428),(1866,1843293),(1867,3579087224650907090984),(1868,136905506693301),(1869,15053088153034193207368),(1870,12765583798204147130397),(1871,136905372541104),(1872,13872496542763753201720),(1873,38689205319406831364472861),(1874,136905372786805),(1875,13356465085861937504303),(1876,1612416773058781222),(1877,891425031574052344718489354278),(1878,11437526291494759424041),(1879,15101075601),(1880,108211921663782136115421222),(1881,2176963526717933445159),(1882,12987052816778924777545),(1883,14020102007353124495411),(1884,1010267275124060900622499700743),(1885,1396217599444312114),(1886,3911169165217732329512),(1887,11142099159290017587238),(1888,29319882544347378251866159),(1890,129206173704365),(1891,1121528812594921645),(1892,11585037196439035723823),(1893,544988887333396512),(1894,100615582834826),(1895,7416419864085382987921),(1896,113812742193227),(1897,2877773149089082458118),(1898,1121523314298642585),(1899,38689869460746878073782314),(1900,7261399777570449922909246547361830),(1901,33853944816841031007215656),(1902,4169387534761419202592),(1903,34456525915544701768908806),(1904,134154512908402),(1905,132506654875817),(1907,316932297315447069217789190158),(1908,1711431636585504828),(1909,1121529913113469112),(1910,108202661326189092844003375),(1911,1121528812594897041),(1912,1058458625931436205),(1913,1049431081818857606),(1914,4169387534761486311456),(1915,136905573703833),(1916,12618469225971206258775),(1917,436900847076180000),(1918,828720062306918487),(1919,316936528740341710701602275345),(1920,11806780968675070836768),(1921,1080949679992610877),(1922,75264192425049314269954192),(1923,6604510890821396422682),(1925,136905372786872),(1926,38689205319406831163146266),(1927,3579087224651779645480),(1928,119859250946183),(1929,8707655931444491026493),(1930,66498483964537087903039633),(1931,1121528812595151032),(1932,4787193425973100968219013121548428),(1933,66196547657538609962229900),(1934,55617266144289887205113992),(1935,117581244339748101895807014),(1936,6789217058629136621718),(1937,297140974715045566830726447156),(1938,36574175430877293685628960),(1939,5903665248452677296264),(1940,8892389092256384262289),(1941,38689869402176441069002778),(1942,26297014516404308202872842),(1943,3062420740409147867142),(1944,127556637737062),(1946,11438017184404234190895),(1947,136905506619573),(1948,136905506594969),(1949,113643491624268673533354039),(1950,7859141725703172726934),(1952,111829881506892948957519927),(1953,1053962166686457949),(1954,707145415577936006),(1955,435803256654173686345998860422),(1956,9187573055923462537397),(1957,1824007880823758854),(1958,113813011087375),(1959,136905372786797),(1960,1121529913448792245),(1961,990912328102002771),(1962,13651707570481151828023),(1963,11142887365099632590862),(1964,15975934312411535114254),(1965,71334740848004539675189385),(1966,8855491099955487432747),(1967,131947905556559),(1968,127006881423399),(1969,105563317608481),(1972,127558852329543),(1974,117654254460953),(1975,83572548182049),(1976,940906974040069925068044091452),(1977,869295894763380881),(1978,71032730817082911062605962),(1979,38689795628729638756933664),(1980,74962293200719308108980422),(1981,8117553796212875042955),(1982,66800715464475091397607563),(1983,8634058113479888216111),(1984,120410953375858),(1985,8855504605810728960144),(1986,7121271971551621939357),(1987,7121271971551621914777),(1988,510084495341827310257418879110),(1989,1035937327380496551),(1990,136349643120727),(1991,7121285486749087408281),(1992,8855504637145870639246),(1994,12953198687),(1995,614091710068004932917424218268),(1996,594281947880267333963476230187),(1997,8855491117552640426031),(1998,8855504637700055998634),(2001,16241336437),(2002,123155772473377),(2003,8633652737832016035919),(2004,8707921662516351344815),(2005,8966153565948933161160),(2006,1085496168560623820),(2007,85772108693537),(2008,13208837113166275862626),(2009,119857236893723),(2011,8634004038394227417170),(2012,11142698173774585741350),(2015,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568379,get4 s2568379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x160424285eb16cd 0x153c440888283bf 0x77c26e84fd11aa 0x3d8c0ca80731e36) (w 0x236c6e485c30ff6 0xbfc0858c1a83bf 0x2fc0ef800d0a06 0x57c06c8dc91ec6)) (q (w 0x3646e489df07be 0x16b205fc15f07be 0xf9c05f40d9958e 0x77e2748a6282bf) (w 0x1a8624080a10981 0x12ec3a5c5a30ba9 0x27bc4d5488182c2 0xfe43de87c11416))) (q (q (w 0xa9c38783c70cc6 0x22d446e88df145a 0x176c25d488391b6 0x22061f18880922f) (w 0x220644083e31e21 0x11b4188849702e5 0x1f7c764864b05e2 0x1d6c3a08a390f2e)) (q (w 0x21dc43587330e5a 0x198c4c68145028e 0x237c1e08a830456 0x245c0ca88b5119e) (w 0x1a7c1a285830b46 0x12b42b184bb001e 0x28b4727417382ca 0x24ac3dd8a3902e6)))) (q (q (q (w 0x65446d88df054e 0x17520b9c8dd122e 0x2cd474881731d26 0xf7c54d88d10fde) (w 0x5941f388cb0666 0x198c41641738976 0x2374178c70f1c9e 0x237c3f782a71596)) (q (w 0x234430786250bbe 0x10fc1ef860b0c1a 0xf9c465817303e6 0x36f20b9c3e302ca) (w 0x13c421b84170fba 0x5cc08b85410a8a 0x27740b9c8810976 0x125e71788d68623))) (q (q (w 0x45c3adc545087a 0x1eea0b9c1730622 0x36ac44e43119792 0x1e5e25d81950366) (w 0x105a3efc1b90bb1 0x1e5c0b0482d99f6 0xbc23cbcac9122e 0x18444168797145a)) (q (w 0x5942f58a9b11b6 0x237c15388dd11c6 0x23440b28173147a 0x23543f783e71196) (w 0x28f440a479787be 0x1e5c59a8cfb08e6 0x22d20b9c17302ca 0x25bc3dd8d690e96))))) (q (q (q (q (w 0x27444482a51eae 0x12ec38781730112 0xf9c46588d102ca 0x59474183df0fde) (w 0x1d2e1a98a4a82e7 0x347a0b9c3e302e5 0x13c460a4797822e 0xd12416cb310a8a)) (q (w 0x45c25d882d0b42 0x20b64ee817382e6 0x20b408b81730eb5 0x1d6e1db89f482e7) (w 0x1d6a416cbc31171 0xd1426085830112 0x237c00682a70902 0xf9c46888cb0fde))) (q (q (w 0x320c0b988dd07be 0x348a3adc1650bd6 0x5cc23f800d1a02 0x237c39e88da9103) (w 0x2a640ca88e30fde 0xf7c48b86f511a2 0x5cc4658acb1b52 0x160432d86b10cc2)) (q (w 0x2bec658898f00c6 0x11fc01a88810142 0xedc3a5473d8eb6 0x36a40ca88cf0dfa) (w 0x3284565891711a2 0x1af42c183df0d82 0x3417f85031a7e 0xf9c23f817307c6)))) (q (q (q (w 0x1fba3a5c73d0eb6 0x2a641a88353161e 0x72c1ef81f711a2 0x1adc2c186610d02) (w 0x232c2c0857d0cb6 0x2bec658898f00c6 0x2a6c39e874b0142 0x1d6c0b9803508fe)) (q (w 0x24ac3d08d2a8e7b 0x1cf639e81648e97 0x2d9a3adc76d082d 0x13f471b8ac90dfa) (w 0x167c3ad8f969103 0x1a40ac85770b42 0x15041a3800d1102 0x12ec64186bf15aa))) (q (q (w 0x292a1a3c4fd02e6 0x346a3adc82d076e 0xd2c32d86bd0eda 0x15dc2cf8417069a) (w 0x150400684851c0a 0xd1c2f58b611992 0x5cc25d873d09fa 0x1cf603284c2868f)) (q (w 0x12f2416c34d0d7d 0x6e47bf48818a76 0x220245cc8cb0976 0x125c491c53b0e7a) (w 0x27740b98115001a 0x70a416c82d068e 0xf7c4c785db1a72 0x120c440853d085e)))))) (q (q (q (q (q (w 0x125c25d882d0bd6 0x44c0b98115001a 0x232a416c34713ba 0x13041f180a11efe) (w 0x13cc20b84771a72 0x5cc46f8cc9001a 0x277441684bb153e 0x346588541068e)) (q (w 0xd1c4ee882d1992 0x13cc2a0492f82e6 0x12ec2798b46926b 0x120c035865b0a82) (w 0x3324006892f0bd6 0x27744168a9f02e6 0xd1e1a38497068e 0xdbc416c6631085))) (q (q (w 0x1844178484391a2 0x232c46882a711c6 0x24ac2d1831085e3 0x245c0ca8883076e) (w 0x1fbc516822b05e2 0xf9c46888cb054e 0x277425d834707be 0x325c46e88df11b6)) (q (w 0x5944ee83470bda 0x36640b9800c85e3 0x37b42a0431185e2 0x2f7c6c1492f953e) (w 0x21ac40d887b1696 0x22e442149478bc2 0x65446d88cb07c6 0x25660de889c9087)))) (q (q (q (w 0xf9c26080a51086 0xd1424f88df0bb6 0x3408a892f11ba 0xbc4188849702e6) (w 0x28ec47148438976 0x2a7c49784151086 0xc4424b800d022a 0x210e178834702e6)) (q (w 0x11d41f183e7162d 0x125c0068115125e 0x17b40b988430622 0x2cda188c2f1068e) (w 0x105a421c3110902 0x2c8a497c2f11552 0x12044974947928e 0x210c2cf85a10622))) (q (q (w 0x14ec2c048438976 0x257623d8576925f 0x2cf24b9ca2d15c9 0x1b0c4a349ef89e2) (w 0x213c70486f8928f 0x237c46589ab0696 0x23741a388e10bc2 0x273c6c1484f91b6)) (q (w 0x1b24d5c70f0e0e 0x25c0e88075046e 0xdec37c81c31c8e 0x44c42789ab0d82) (w 0x176c26e88a50ae2 0x183c18e8d950c6e 0x105c2d1866318a6 0x12ec2cf83110b42))))) (q (q (q (q (w 0xd142c1894711c6 0x237c46e834711c2 0x8de42182f111b6 0x12142f68a7b0af9) (w 0x210e1888237068e 0x2d523adc36f0eb5 0x2ebc421484f8e1e 0xd1c2f68237090a)) (q (w 0x160c4a342378622 0x236c17888e3068a 0x23741a388e111be 0x28ec28f85d49087) (w 0x125c65588431576 0xd1c11b84bb05e2 0xc4411b84971962 0x22d211bc3470bda))) (q (q (w 0xf7c46887ef0e96 0x160c2d18661052e 0x17545f4869b032a 0x12f459f8da90bb6) (w 0x5cc387800d0902 0xbc64ee82370976 0x1a243ad89590149 0x17b44708f7514d6)) (q (w 0x12ec2d18583032a 0x1af406f8ca08623 0xbfc2818a0f0bd6 0x5cc47183111906) (w 0xf8c46882f10016 0x17542cf841707be 0x277411b84bb1536 0x19d45eb8f0485e3)))) (q (q (q (w 0x31c474f8cd50c62 0x105c1788daf18ae 0x12ec54d85d50b3e 0x245c11b83df13ba) (w 0x10bc63942f187ce 0x167c188c4171552 0xbc425d85d50b42 0x14f4491800c868f)) (q (w 0x2aac25288148e97 0x1502421cf79085e 0x229628c851f178e 0x1a6404482971091) (w 0x33543ee8b450982 0x23741158843114a 0x17541f388cb0e1e 0x1fbc1db85db032a))) (q (q (w 0xbc41ef88d1068e 0x2caa48bc4bb046e 0x248e54f8aa9022a 0x1f142a08d3307ed) (w 0x1c3420b88770a32 0x248c55586610ce6 0x176c0ca870f11c6 0x1fbc1db85d50b06)) (q (w 0xbc41ef88d102e6 0x248e48b84bb046e 0x10bc6fa81b71445 0x342434c49598976) (w 0x27de74684c113eb 0x256420b87dd168a 0x175448b8923114a 0x5cc1f383470bb6))))))) (q (q (q (q (q (q (w 0xbc617882370976 0x1d6c471434782ca 0x227435e876d0d82 0x2344089834d0696) (w 0xf8c27e83df0a82 0xd2e1788497068e 0x29244588a2f06a1 0x2fa434d8b850cea)) (q (w 0x44c0de85451b2a 0x204c468875b113a 0x238c36183df07ce 0x6541a588e118ae) (w 0x168420b82370bb6 0x168c0b983470b3e 0x125c25d83450b06 0x111211bc3e305e2))) (q (q (w 0xedc46742f188ae 0xa9c3c287ee868f 0xf9c1ef88cb11a2 0x117c04488df0cc6) (w 0x2b2c25e84c311ba 0x16842cf84170862 0x5944ee84bb068a 0x3a4425e434b846e)) (q (w 0x167c20b8c310862 0x27741a583450b42 0xd2e11b84bb02ca 0xd36261806519dd) (w 0x8dc0b989eb0876 0x257424541738696 0xf8c3ad88d08917 0x12ec2ed819507be)))) (q (q (q (w 0x1e16153868a8eb7 0x238444e86c30eb5 0x10d42a289530226 0x16842cf85a3082e) (w 0x12ec47183450b06 0x314a3adc34b046e 0x105c21a862b12a6 0x1d6c2ea85a10b3e)) (q (w 0x125c1a582370976 0x8de466817382e6 0x18221a5c70f13f1 0x2342304c60f03a6) (w 0xac306475b8382 0x196a015cc130882 0x1e4c44e48138442 0x12ec3c9c36506be))) (q (q (w 0x1e4c29448a5846e 0x14a60b988cd0976 0x23823c9cd710af5 0x14a646a88cf0a52) (w 0xf74465888311a1 0x3274677488387ca 0x233a48bc9eb0906 0xac444449239b22)) (q (w 0x25761f288ce92b3 0x283e0ee89f99196 0x2352508c4190a79 0x350c4e54a2d953a) (w 0x27ce4f988d0945f 0x27ac5c0847719dd 0x198c4d588da94c7 0x237c26e86c10c56))))) (q (q (q (q (w 0x315c3b686f90dfa 0x12ec2ed88a511c6 0xd4c47083450b06 0xcfc30486ec94e7) (w 0x21dc43887a712ae 0x237c2a28b2301fa 0x160c3878c31086a 0x1b0c46e8237068a)) (q (w 0x168418e8b848c13 0x1bb253ac4bb068a 0x360c43d885b19d2 0x251c46f8a7509ba) (w 0x1b0c2d085830e1e 0x237446d83450976 0x16842cf84170c12 0x2572304c4bb068a))) (q (q (w 0x31414b82d9161e 0x70c1c881cf010e 0x160c0b9840311a2 0xd1425d85a30b42) (w 0x4bc08c8007004a 0x13fc4d586c10df2 0x18dc33188db09ba 0x18ac18e8d9508b6)) (q (w 0x238c62b8aaf11be 0x160c0b985db0c12 0x237453985ef11c2 0x12ec2d0859f082e) (w 0x251c46d4087868a 0x18ac2f68bae8c13 0x315c3b686fd0ae2 0x105c2ed88a511c6)))) (q (q (q (w 0x12ec1a2859f0b42 0x7d24a3c353010e 0x117451a828b0042 0x26ae313869b0c16) (w 0x216c19f8f610dd9 0x1aa4429887b0f4e 0x3f44d58baf0bbe 0x14f42a284dd0ae2)) (q (w 0x26ae0b9870f086a 0x1014383896311a1 0x2fa434d8661052e 0x654387853d063a) (w 0xf7414b8f0092c7 0xbac30788cf0d36 0x21ec4ab884b0dda 0x21dc43588710f8a))) (q (q (w 0x15c432a86610e0e 0x160c387896309ba 0x1b0c4d585db032a 0x12ec2d0859f082e) (w 0x27e24b1c345046e 0x3f420c8dfb049e 0x2ebc2b885410a7a 0x21943d38345046e)) (q (w 0x258c46f86110dda 0x1c3c4d588db0bda 0x167c2d08417046e 0x12ec3618947010e) (w 0x2eba4a3c8e1068a 0x18ac18e85ed0ae2 0x251c4718c57155e 0xd142cf85a1082e)))))) (q (q (q (q (q (w 0x167c18880870976 0x21e25d83450b42 0x3843b6812f1be1 0x15040b98d5d16ce) (w 0x167c2d084170bb6 0xc4625d834509fa 0x238c46788a5161d 0x3409786fd19fe)) (q (w 0x2a8446880df1be2 0x19843278297080a 0x160c0b98be90d36 0x176c71a8cbf0a82) (w 0x254c21a83110bd6 0xd142cf85a1082e 0x37e04384fd0976 0x216c19e8b050dd9))) (q (q (w 0x2d2c412881b0f4e 0x8dc38788a50c22 0xf941a38a4a928f 0x77446583e111a2) (w 0x1bd41a986c11042 0x237c4a388e30eda 0x65418885df01be 0x150407e85830bb6)) (q (w 0x236c20c8e35046e 0x168420b8953086a 0x13f425d83450b3e 0x168c45a4087810e) (w 0x234206fc3450976 0x14a41ee83119786 0x160c2ed8195114a 0xd1425d8fa301be)))) (q (q (q (w 0x22942ed4529810e 0x117c4b948218976 0x315c46f86371946 0x2b2c46e862b11b6) (w 0x14a44718aaf08ae 0xd142cf85a1082e 0x251e04384bb02ca 0x220c4358d2b119d)) (q (w 0x160c38789471472 0x65431580df0b46 0x2b2c46e86630bb6 0x237c0b28aaf08ae) (w 0x105c29488e318ae 0x12ec043859f0b42 0x381c5b34529868a 0x30c45c285eb08ae))) (q (q (w 0x27ca441c59f0b42 0x236c202828f017a 0x10c422b80890d36 0x6544418acb006a) (w 0x105c0b282370bb6 0x12ec1a2859f0b42 0x21c47188210a52 0x251e63e88ce9107)) (q (w 0x25ce1e08963878e 0x15c45b385df14a6 0x160c21884bd08be 0x167c2d0841702ca) (w 0x237c331852901be 0xd1425d80871106 0x260429688d49357 0x1a8446581dd049e))))) (q (q (q (q (w 0x1c3c20c8433001a 0x168420b8165046e 0x208425d83450b3e 0x21c46f88db0c22) (w 0x15c428184bd0867 0x23744d585eb16ce 0x12ec0b283450b3e 0x21c44188e30a52)) (q (w 0x34ac0ae88ce8a5b 0xd142c1870f0866 0x1602219c52901be 0x1ac006850319ee) (w 0x1b0421986610cb6 0x206c505885b0dda 0x236c5a58611103a 0x2cd459385df0832))) (q (q (w 0x14b423f8bb11596 0x1684387888311be 0x14a425d8165068a 0x10ce04388e31042) (w 0xca409a82190721 0x343422e86fd0dea 0x176c0b984310c56 0x3434468452d8976)) (q (w 0x1c1c43b87c515be 0x1bf437a83530d82 0x65406f85830e1e 0x12ec1a284330bb6) (w 0xf741ff80829043 0x2222041cf9507c2 0xa9c15888cb1cf6 0x213c14b808311a2)))) (q (q (q (w 0x1ae436086d503a2 0x12f426185710902 0x19ec2ed85a30b06 0x183c294852d0bd6) (w 0x198c410863708ae 0x23740b28cd511be 0x167c2d084170866 0x20e04384bb068a)) (q (w 0xffe6a182a70eb5 0x34341a986c10621 0x2b2c22b86fd0dea 0x10cc2ed81950106) (w 0x21c0b2841701be 0x160c25d85a10b3e 0x127c5c04083868a 0x27741a2884313d6))) (q (q (w 0x1822043c083092e 0x17bc04388df0422 0x2384471858311ba 0x20c1a289dd092e) (w 0x12944f58aaa81bf 0x37ec5074165893e 0x1c1c43b87a7067e 0x236c55580fd0cc2)) (q (w 0x176c48b8541114a 0x1c3c0b284170a32 0x1b0c11b89dd0b06 0x125c47184bb068a) (w 0x129464d42118106 0x20c24b8345082a 0x1e9c6fd895c8623 0x1bb412788651196)))))))) (q (q (q (q (q (q (q (w 0x12ec38785db114a 0x14f407e8419046e 0xc4420b85190a82 0x245c46d85ed0c22) (w 0x237c47183450d86 0x125c65580df0422 0x37e04188e113ba 0x232c45c882d11a1)) (q (w 0x20c452819511ba 0xc46387885c8423 0x232c108882d18f9 0x296400684c10142) (w 0xc4436086b90a02 0x198c2c18195114a 0x18442f588dd068a 0x37c64e8a6311b6))) (q (q (w 0x21c46f89dd092e 0x12ec2ed808311c6 0x20c24b89dd19be 0x29e40508e3c810f) (w 0x10641708b770982 0x14f435e85df0c9e 0x13cc28f8ac70a82 0x8dc0b28aab082e)) (q (w 0x236c64e88e3114a 0x37c0438345122e 0x59604189dd092e 0x2b1c5b38a59175d) (w 0x1a2c1048d128423 0x22746a185610246 0x1bb446881bf0382 0x216c4d1833f1502)))) (q (q (q (w 0x206c3e287a7107e 0x1c3c0ee85fb104a 0x22940ca82370976 0x2a02091c8df0c22) (w 0x2d2c0ec870d1ce6 0x1efc40d8a0b12ae 0x292c1fb87bb0f7a 0xf8446788d1076e)) (q (w 0x177c09188cb07ca 0x236c0b288df0422 0x1c3c0ca88a5122e 0x37c47182370b06) (w 0xd1424b808713ba 0x21e25d85db0106 0x341454f8c9d0e95 0x277406f8087085e))) (q (q (w 0x355a043c083092e 0xbac19a88cf0506 0xa5c3c68a6d1b5a 0x1a64412881d0112) (w 0x127c25285f90982 0x147c5f184170832 0x8dc1a986f90d82 0x183c47085e1092e)) (q (w 0x20c4ee808718a6 0x14c414140df868a 0x130420b8089094a 0x3f42a08a590a32) (w 0x20943c687a7067e 0x125c1a281dd0bf6 0x48e04189dd046e 0x1eec07e881b1f61))))) (q (q (q (q (w 0x23441db83f70696 0x232c1f283e1119e 0x8dc38780df0246 0x23842f085db032a) (w 0x314c30788dd11b6 0x12ec64e8a63068a 0x20c4ee8497010e 0x48e64a8aba81bf)) (q (w 0x3274531834501be 0x20c4ee8497010e 0x1e1c14788ca81bf 0x1a6420c8089052e) (w 0x127c25284bd0982 0x2bc430788db046e 0x125c64e8a63068a 0xd120b2c08313ba))) (q (q (w 0xffc1414209958e 0x237c11b84bb03ba 0x15045bb86be851f 0x232c050800d0a02) (w 0x1c1c43b878d051e 0x2aec04486630d82 0x127c0b284c111be 0x17ac06f8209082e)) (q (w 0x1c3c64e8a6311b6 0x21c2ed84970b06 0x237425d834513ba 0x129432a40df8106) (w 0x59628f8417093e 0x129426089f50cb1 0x10641274209893e 0x14642a0853d01fa)))) (q (q (q (w 0x1be41a98209082e 0x176c11b88cb02ca 0x245c2f688db193a 0x314c307849701be) (w 0xd1404189dd010e 0x3ea434c42098976 0x31a2127c49f094a 0x70c1c8809f058e)) (q (w 0x464024800b0806 0x147c2a086f9025e 0x82412784170a32 0x176c0b98c530c66) (w 0x37c64e8d39068a 0x277425d8087092e 0x12944fb40498106 0xb8453c4209893e))) (q (q (w 0x1af42ef841906a6 0x147c563853d0df2 0x774104841709e6 0x176c11b83451196) (w 0x21c48b88db193a 0x20c4ee84970976 0x1af2104c0df0092 0x147c2a086f919b2)) (q (w 0x93c1f2841709e6 0xd140b980490412 0x277424b808701be 0x3f44fd40498106) (w 0x15040ee88d1113a 0x1ac446581c1037a 0x196c32a829312be 0x28ec24f84a50982)))))) (q (q (q (q (q (w 0x237c55d851f082e 0x245c64e88db0092 0x125c1a2870f01be 0x27742ed8195046e) (w 0x12625d80870106 0x462043c1b31be9 0x341454f8087193a 0x5cc2ed80491956)) (q (w 0x277425d8497068a 0xf1c4c640498106 0x37e6bd89528107 0x49c09480ed0065) (w 0x4a6331864a8067 0x1b5a0b9c1dd0f05 0x383431286070416 0x8de5c58faa8413))) (q (q (w 0xc6a127cd370bad 0x3ea076c0ed05c6 0x3ee09c813f064e 0x121a147ca6f11d5) (w 0x2bcc2df4293893e 0x244c48487130292 0x246447b890d1176 0x1245d343118092)) (q (w 0xa401285448637 0x198c38a8b888053 0x234c46e88b511be 0x253a1a2c04911ae) (w 0x235a1a5c7130e2a 0x10ce26e83ff9f6e 0x121e2688dd112d5 0xc6a24bcf6f11b1)))) (q (q (q (w 0x16fa25dc8d1076e 0x24ac468452993ca 0xf04683452d852e 0x26322b8c0490292) (w 0x21ac32585bf0732 0x26944ba8833100a 0x12433187151c72 0x1247838b988c13)) (q (w 0x129456385b28c9f 0x193a33dcc110bd2 0x1c64387c3b71c56 0x14b434c474b8b06) (w 0x176c2d98195168a 0x201c3e28311046e 0x38ac3a589130b7e 0x160c6fa88d3072a))) (q (q (w 0x15c445a431191ae 0x193a296c4650456 0x230c4a583c10e26 0x22d2296ce2b0a5a) (w 0x1d0446e8571947e 0x2cf426e856b100e 0x234c715852d173a 0xf8446585831bea)) (q (w 0xc4646b80490622 0x1be40e8837907d1 0x1ac41308405050e 0x195432d86990c66) (w 0x2d1424f8c451556 0x2cf428c85db0b66 0xe546fa83110cf6 0x1c6477f88888623))))) (q (q (q (q (w 0x2374468822b076e 0x34dc7448e9e8a5b 0x65402487190976 0x1d2e2ed88d107ce) (w 0x12444482a51685 0x6543a588cb11a2 0x6e418885db036e 0x2d0a188c3110bb6)) (q (w 0x104c2d6474b8092 0x34742e8475b8822 0x23e02484cf011e 0x2b6a3c1c6d516b5) (w 0x276425d478789ba 0x2cf23dfc3110ff6 0x206e5ce84338866 0x160c4ec875b0f7e))) (q (q (w 0x14b446947bf8622 0x241434c452d8ff6 0x232c1f387be903b 0x742296c3110a5a) (w 0x2e7425d47bf98e2 0xa5c3a5482193b2 0x16b4252882d8d32 0x208641085eb158e)) (q (w 0x238c3a5829f1851 0x1241db88d911a6 0xc445ce8b7d1087 0xb4c16687be909f) (w 0x16b425286991556 0x208442785eb158e 0x14b418889d90eb6 0x7743c482848f7f)))) (q (q (q (w 0x1efc46847898092 0x1a64330886c8f7f 0xb1c410c0490b06 0x44c3c38540909f) (w 0x23747b1884f07d2 0x27641ca858311b2 0xc443df88d30a5a 0x14b646b88d1076e)) (q (w 0x30442f484a501b1 0x210c5be84ba81b3 0x2b3c42a44bb93b2 0x282c28a84c70992) (w 0x16dc3e8873f0f8a 0x1efe024876b162a 0x1a6c34c8633160d 0x12ec37087be9087))) (q (q (w 0x1a7c2c188d911a6 0x12ee18889d9076e 0x2c545058d530e19 0x1efe02483b70b06) (w 0xb1c5eb8c7107d1 0x21966a0870c909f 0xe543df884f1041 0x14b406c89d90eb6)) (q (w 0xc4425d87fb076e 0xd4c5b144bb91a2 0x12ee25d88d68a5b 0x19343dfc5df180d) (w 0x2c541ff8a8f09ba 0x23742c189cb0456 0x234c46e84650092 0x29145848f369043))))))) (q (q (q (q (q (q (w 0x16b4437884f8596 0x20845ce85eb158e 0x2362410c4bb0622 0xc44410886d8e2e) (w 0x220e2528aaa9043 0x16b4452c5191679 0x3643ad88831173 0x245e1888821120b)) (q (w 0x245c427886f1171 0x208406c84bb0eb6 0x3b1443743118622 0x3cdc0e844bb893e) (w 0x21bc16882cb080e 0x2407085429043 0x22e616a886e8a87 0xdfa188c31111ad))) (q (q (w 0x150c4e149178c66 0x147c35e837b0df2 0xedc7b8437b8a32 0x119430445439212) (w 0x150c304c8df11ba 0x1d0a2a1cb151416 0x52432747438092 0x1824469464f8782)) (q (w 0x235c18886098b06 0x257e18888de9297 0x160c327870f1175 0x2efa387c3110696) (w 0x234460f8d370892 0x1c3438586cf0d9a 0x282c3b587c50b06 0x234245dc049162a)))) (q (q (q (w 0x1c3c45d8981876e 0x238c188834b12be 0x22ee75a8d128e1f 0x23624d5c1e11451) (w 0x234245dc8d31176 0x1c2c46f88bb183e 0x282c3b587c50e1a 0x1244d289d1162a)) (q (w 0x2efc3808aa29177 0x21e475a8b0b0aae 0x24444878611099a 0xedc1dd8909122a) (w 0x274441f885b1176 0xd2c02489a512ea 0x160c38780d911c6 0x22d2387c94b0622))) (q (q (w 0xc441a585830c9e 0x27760dc85da9177 0x26aa45dc70f1176 0x3ad42ab8467084e) (w 0x236c46988cd05f2 0x15a40a588d911be 0xf7c59e84dd0ad6 0x286c3ad870f0b06)) (q (w 0x207c4d289d1162a 0x252c45d80d910fe 0x238c02483110696 0x90c37a42f991ae) (w 0x150a121c5a90b56 0xd2e02483110b06 0x2f9433d8d3701b1 0x317a1a5c2f90696))))) (q (q (q (q (w 0x1be446883531c06 0x1dac3e2870b0d82 0x26040248b151416 0x1b0455d44278b06) (w 0x1b044c0870a8a87 0x282c213875b1576 0xc442c1834b162a 0xd121a5c04905f2)) (q (w 0x18121a2c3110cf6 0x301431584350d62 0x31b2121c2431a6e 0x37a43238a130832) (w 0x21cc50b8a39146e 0x263433184cd10d6 0x384422442788ca 0x2cf44f48aba8e1f))) (q (q (w 0x1242c18df51c56 0x1c5438c8914908b 0xd2e188834b10e7 0xd161a589dd0689) (w 0x22ee37a86010d71 0xc441a280d90c11 0xd146af8844868b 0xd2c4ee831105f2)) (q (w 0x1ac432a83fe8c13 0x127c55d8b3d09ba 0x1d6c1bd8417094a 0xe542c183450c12) (w 0xbe617c834b0622 0xbe617c871512bd 0x235a188c8bb0a79 0x1245f042f985f2)))) (q (q (q (w 0xd2e4358ee8868b 0x17fa1bdc88f1279 0x2f3c46e4609866a 0x223e14388ca908b) (w 0x2b924a5c6631519 0x1e1c5b3495f88ca 0x26060de85da8f0f 0x1afa4d5cdc911b1)) (q (w 0x27a62a08d5501c2 0x4e2422c0491089 0x234a4f9c0ef021a 0xa9c1fa49f59ebe) (w 0x27e67b188d893ef 0x238c46f8b4b11b5 0xc0c4e1883093f7 0x211642288d2941f))) (q (q (w 0x23a251ace2b0751 0x21bc14b8e230fde 0x28ee48388f70092 0x28741f1831b11a1) (w 0x16cc2ed81951476 0x238a529c2f90b5e 0x234402488b71c46 0x294c1f1886f052e)) (q (w 0x6542d982f91476 0x2e1251dc5af0bb6 0x2b1c29e8b3d0c02 0x37d451d84150a32) (w 0x22dc79288c89477 0x22d245bc0491e06 0x2326468889d0332 0x237446f887d0105)))))) (q (q (q (q (q (w 0x1b045b2487d8092 0x2c544cc8adb151e 0x230c4628a5388ca 0x2874468887d117a) (w 0x21f62c18a3b0092 0x233a45ec88318b1 0x34941fb4a3b85f2 0x22de50e88d1116e)) (q (w 0x36d454c88130501 0x1f143c688b7037a 0x127c0ca8a1d0ed6 0x232c1f18049094a) (w 0x16cc252849f0482 0x229451d88bd0b5e 0x176c6fa887d0cf6 0x294a409c8d70b5e))) (q (q (w 0x1c4c471487d8092 0x204c1ee8a3a916f 0x22f61ee88ce9027 0x37d440985831035) (w 0x294e38c88d09037 0x206a531c7191219 0xf3413a481b94a6 0x18cc14281d10442)) (q (w 0x236c466869d03ba 0x2114403878d109e 0xf7c46b85eb1a96 0x7044658db5119e) (w 0x2cf426e881b07c2 0x176c5ce84a5094e 0xbe42c182370b66 0x8de40985af1bea)))) (q (q (q (w 0x22644a48d150de9 0x15a438584650d82 0x1f044f28a0b146e 0xf1c1fc87bb0f7a) (w 0x2e843de481b8092 0xf1c26e83f90622 0x1194243481b9036 0x12446188c5110e)) (q (w 0x121c40d88d0890f 0x21cc54c8db511a6 0x22bc1ae88f2890f 0x206e1e38e3f15be) (w 0x1c2c26e86c10621 0x1ef44f28a0b108a 0x22d41e3881b0f76 0x6f41f1887311a2))) (q (q (w 0x257446588cf090e 0x65411b82f90b06 0x38fa0dec5af1026 0xf1c04188cb0f42) (w 0x24c44998a6307ca 0x6f447d88bf121a 0x65411b82f90b06 0x1244398b14837b)) (q (w 0x2cf426e88451436 0x160c0de88d7090f 0x237a0dec2371bea 0x22f40de42378e2a) (w 0x6f62d782f90bb6 0x236c46683c702e5 0x234438c88b511a2 0xa1c37c88cb1692))))) (q (q (q (q (w 0x88435882971d8a 0x208432d865510de 0x16cc2528b3d14b2 0x19ec45285db032a) (w 0x16bc4098df5037a 0x225c0ee888c82e7 0x5cc4cf8aba8b5f 0x229452c85b3094a)) (q (w 0x204c0de867b167a 0x16ac7d641739bea 0x39546f841bd8b52 0x19ee17c895c8b67) (w 0x25323d0c1111825 0x1cfc46c48138a32 0x234797481b8092 0x12d42b485bf009a))) (q (q (w 0x17444058a1713ca 0x22240248465099e 0x155c738408d91ba 0x286c47183ff0922) (w 0x131c264897d162a 0x234c248c0491036 0x276446c869f0a4e 0x2e742c18173037a)) (q (w 0x20860de88d89037 0x12c25c8013029d 0x4340068419067e 0x1504598853d01fa) (w 0x16fc06b80491ec6 0x286c39d87e709ba 0x2c5443f871115b6 0x238c466846506be)))) (q (q (q (w 0x2344422c04911ba 0x27640b485831042 0x206c17c81bd11a6 0xbe446783e302e6) (w 0xffa40dcb9d11ae 0x17ac5b384dd143a 0x206c2f58ac70b06 0x16ac6698d369043)) (q (w 0x160c4ec8432909f 0x5cc410884f0eb6 0x3bbc0e844339036 0x177c33386469037) (w 0x16b42868ac709da 0x170406b82d510de 0x202c3f385bf1d6a 0x25d43888a1b151e))) (q (q (w 0x6f447e8add162a 0x232c34f85830a4e 0x11940b9843307c2 0xbe438988f91202) (w 0x2b1c3c341bd8092 0x241c38981bd0bd6 0xbe42c188f91202 0x17020dec43307ba)) (q (w 0x16b438b88b913ae 0x232c23289dd11fa 0x13b602488f91202 0x13b2286c08d11b1) (w 0x2e742f58ac707ba 0x5cc0de82f907c2 0xf7447d41bd8866 0x6f621982f9037a))))))))) (q (q (q (q (q (q (q (q (w 0x257c3838b011cc9 0x279451b883310d6 0x1d0c2b483c51006 0x10ce024866308ca) (w 0x13b62d485ab1809 0x20fc4358d4d1425 0x198c41a8a3913a2 0x257a2e0c049099a)) (q (w 0x13b447e85c10f7e 0x240c483843309ba 0x160c47c890111ee 0x3c92219ca1d0be2) (w 0x249449088ed1c06 0x232c7d380491212 0xf8c26e8a1d0b06 0x2362276c3e509da))) (q (q (w 0x124634f85270922 0x170649d887d1279 0x2874489887d1229 0x199c42284908ccf) (w 0x5a42c188d30b82 0x6f421984ed143a 0x10cc1f182f902e6 0x10ce17c8173037a)) (q (w 0x90a248c4cd1291 0x25aa121c5a90b56 0x274441f89ed07e2 0x13b626688351472) (w 0x25ac0298529107d 0x20643bf8cb70462 0x13b4572864b0bca 0x198c26683c50786)))) (q (q (q (w 0x240c47e8465084e 0x17c447c890111ee 0x29444c6423184ee 0x109e49d893d12be) (w 0x26d2118c3e50461 0x1832294c6bf1662 0x8c20f8c44103e2 0x6f417c869f0b06)) (q (w 0x8c60b984330486 0xa9c26684ed0e51 0x240c47e88cb12be 0x13b647c890111ee) (w 0x2c0a9824b0759 0x16a60e88cf51be2 0x4b408689e10311 0x16a40e58391025e))) (q (q (w 0x147c35985ad094e 0xf8c30083110dfa 0x322c2a08b310a7a 0x90c11885df09da) (w 0x160c17c81bd02e6 0x1194248412f8866 0xc4602484b9096e 0x18040e88e470a89)) (q (w 0x8ec37a8acd0df2 0x12464f1800d075a 0x5d406187fb0a19 0xe42286c1690b06) (w 0x92c56686f9039e 0x7c469850d075a 0x276460980290222 0x129c24883e3000e))))) (q (q (q (q (w 0x146435b86b10b5a 0x177c276812f0a02 0x5cc21982430462 0x7e2c182f9037a) (w 0x393410c80cb0119 0x276417c8f630dfa 0x33d42c185df084e 0xebc469862d02d2)) (q (w 0xf440e8817f030e 0x177c276801f07a6 0xbe40de81730486 0x7e11884330b06) (w 0x13344b58345107d 0x23f44658465054e 0x23e448088f71206 0x4be4b68528811b))) (q (q (w 0x1b404489d70621 0x278c09781d10476 0x23646b38b4d0832 0x234c6a584a713b2) (w 0x1242c18243011a 0x90c04683e30056 0x7c56385ad0b06 0xbe421982430462)) (q (w 0x235c0de829302e6 0x176a00fc2f9117a 0x1afc2d9802b8366 0x7c2f583ff09ba) (w 0xf8c439858302e6 0xf740de82f9119e 0x121a046c2f9119e 0x7c046875b0b06)))) (q (q (q (w 0xbe446783dd037a 0x127c120401f91ae 0x2214444408d894a 0x6dc02488d11a4a) (w 0x232c50e81950366 0x28ec1f183dd0bb6 0x2414097c1730cf6 0x1cec79a4187803e)) (q (w 0x8c6024887f037b 0x23bc44f88f51665 0x8c60248d250462 0x2444475828f105d) (w 0x12443f873b0462 0x3b7c1e18eb68463 0x287c58a8a0b0462 0x10644fd42318092))) (q (q (w 0x3c1188c190a8a 0x15a42b5800d00aa 0x1a7c59e84dd0a02 0x207c58a8a1b1196) (w 0x9140248a1f10fe 0x160c108865b0bbe 0x16b4252849f11a2 0x1d6c51d82f9114a)) (q (w 0x4bc0c3801f01b2 0xf8c51d83dd0cf6 0x19d4524412f9476 0x36bc74f86fd036e) (w 0x1db20c3c6310bb6 0x1eec1fd83531dd6 0xa04244896f175e 0x36d4110824511a2)))))) (q (q (q (q (q (w 0x5d40db83ad1532 0x21cc2d5819502fe 0x34dc0c388cb0bb6 0x5cc00f8a3b07ca) (w 0x16cc04385da82eb 0x4bc69b81750d6a 0x28ec1ee8173003e 0x5d61f18a3a810f)) (q (w 0x6545cb4087810e 0x23441a983271c92 0x1b5437c804913b2 0xe941d58c7b03a2) (w 0x3bc432d82970c66 0x127c252886f0d26 0x23ca046c5ad011a 0x2aea0bfc94303ba))) (q (q (w 0x19540c3cb3d0d62 0x12940978173011a 0x22942d68a3b093e 0x7c043875b01b2) (w 0x232c14b8e32811b 0x12941f0886f0cb6 0x2eba0b9c049093e 0x23f438b8173030e)) (q (w 0x127c17c88ff11d2 0x1d6c06c88a50b5a 0x7c046812f010e 0x235c0ba808d07ba) (w 0x156c2ab8986803f 0x22d40ce8888810f 0x3660248ad8811b 0x389a097ce1f11b9)))) (q (q (q (w 0x5ce00f8b3d114a 0x5d661d8a771079 0x14ca0c3c04910bd 0x1242e942118092) (w 0x90e02485ce8463 0x15aa125c0490ad9 0x1242b442938092 0xc4602485d085f3)) (q (w 0x14da1a2c0490b99 0x12429c43a58092 0x10ce0248534884f 0x12da243c0490969) (w 0x12425944918092 0x12d602484b88967 0x25f225bc049144d 0x12454344b98092))) (q (q (w 0x14360248b2c89db 0x25d2294c049165d 0x1245d445338092 0x14de024897a8a6b) (w 0x1daa29cc04910b1 0x12443f45698092 0x15b60248b148ad7 0x1c422d4c0491349)) (q (w 0x12457e45ab8092 0x17060248bf88b5b 0x1f1a2e6c04917a1 0x1245f945cf8092) (w 0xe8e02483a28ba3 0x2eb22e9c04917e9 0x1245f846678092 0x1c460248c388cf7))))) (q (q (q (q (w 0x2d5a394c04912fd 0x12468b47438092 0x1dae0248bc08eb7 0x31aa11cc0490471) (w 0x1244b8476d8092 0x7be02481ee8eff 0x1cfa3c3c0491719 0x1241d3473f8092)) (q (w 0x1efe0248b1c874f 0x2ca23e3c0491ac1 0x1245cc48038092 0x20be0248e309043) (w 0x388241ac0491c45 0x12470e483d8092 0x213e0248e38908b 0x2a4a321c0490c85))) (q (q (w 0x1244dd48598092 0x21ce0248edc90bf 0x353243ec04912b5 0x124751487f8092) (w 0x22360248ed6910f 0x363a44bc0491df5 0x12450148af8092 0x1e2e024878a9173)) (q (w 0x343a45fc0491e19 0x12479248c58092 0x23ce0248ef491db 0x379247ac0491e55) (w 0x1244cc49058092 0x24860248dc0920f 0x2c62492c04914b9 0x1244e449318092)))) (q (q (q (w 0x2fe02480be9267 0x22120afc04902bd 0x1241b848858092 0x250e0248f7686e3) (w 0x5ca024c0490ecd 0x18cc6884767954a 0x256e1c28afe929b 0x196a4aec7f90749)) (q (w 0x257e23e84ab00ba 0x270a4b6ca2d1199 0xb2c76343438686 0x1e0e3c181d092df) (w 0x1bd437e86d514c1 0x3a7c6d7863104da 0x19d4762869892e3 0x84c570869c92eb))) (q (q (w 0x25c4470497b8396 0x17ac33a869892e3 0xb2c5c58ac712fb 0x294c4a68e9903a2) (w 0x21bc20b85d511c2 0x25c44a681d10596 0x23842ea8a531d32 0x25fe55285d492e3)) (q (w 0x25c44ccc69f18ae 0x1d045458926933f 0x163c1e0875b100e 0x22d446784e51c56) (w 0x267c4b881b911ae 0x3382403c8d50eb7 0x2c0b98a5907c2 0x146c28585d50012))))))) (q (q (q (q (q (q (w 0x70437e86f90c4a 0x201c2a0840318ae 0x201e4b8869f133e 0x146c493c4030df1) (w 0x1a7c4cf80e30a16 0x34324d2c80712e2 0x315c22289bb8c4a 0x25c434f8b310a7a)) (q (w 0x270e4d2875b11aa 0x1f742468165124d 0x46400580a50982 0x6fc59883e107be) (w 0x37d44d288070382 0x31542f6899f0372 0x25c434f89c30baa 0x5961ee875b11aa))) (q (q (w 0x2d6c785832918e9 0x1f76039818a8eb7 0x201e2ac855d0fa5 0x2df21c8c3290721) (w 0x26426149279c7e 0x1be43188c9e933f 0xf8c17e49a58dfa 0xc4217ec6f906a2)) (q (w 0x46a4e1c4c70b0e 0x9fa4e4c0070016 0x1d413a49d783fe 0x18a41be8c0c80eb) (w 0x2864188427583d6 0x2dec1368ae886fb 0x278633a8e1893b3 0x153c2d489d10689)))) (q (q (q (w 0x1d840e449e38e3a 0x1f144358c2a93cb 0x1c641db85690a66 0x280e04c8f2693f7) (w 0xe8a50bca0b0ad9 0xf1c71f4a198456 0x157e2af8242943b 0x31ea513c4e501b1)) (q (w 0xd432f80bd0512 0xa0c46540bd88fe 0x105c5bd8b5e8513 0x2247684a2d9b5e) (w 0x97412b83a09477 0xa3e692828e94a3 0x1bd252cc2eb0681 0x389c2824a5d863a))) (q (q (w 0x298602687268a0b 0x305a531c63319e5 0x26b446e4a6f8a66 0x23a253ac8cf14e7) (w 0x23a647888ff1172 0x109a478c4e50525 0x68c4424a7789ca 0x2a0651b85aa94f3)) (q (w 0x109a327c58f0c9d 0x36342b64a838ff2 0x2a365d18568950f 0x26e04d80370191) (w 0x90a549cabd0b55 0x1fc0654aa38b12 0x1c961a98724957b 0xb660e681cf05b1))))) (q (q (q (q (w 0x1bf2564c3851ea1 0x16aa1c8c6f50722 0x14cc5904ad59066 0x42256cc6630e2a) (w 0x3542570c0030002 0x2bce26084c308e6 0x1cc257ec4db0621 0x13341184aff81a2)) (q (w 0x2c162c5824a9603 0x16a2413c205104d 0x183c4b44b078fd2 0x25a634c8693052e) (w 0x2a4a571cae303a1 0x39c2834a9388ca 0x1c322b9c5190ae6 0x27c42d54b0f942e))) (q (q (w 0xa147cc8d84962b 0x15343e94b198506 0x2c1c4044b1d8a92 0x13fc27e83049013) (w 0x1c5c2cc873e9643 0x2c160a48b049647 0x6741da8a5310f9 0x1b0c29a419d87d6)) (q (w 0x25764ae85a88a6b 0xedc5874b278846 0x1efe36187be961f 0x1e52594caeb0421) (w 0x15ea595c4d509b2 0x1752596c5771c36 0x4d402247678ece 0x130c10680bb003a)))) (q (q (q (w 0x176c37e845d0c16 0x15b200ec62b0862 0xbec470404594a6 0x4d656a864c8177) (w 0xbee468883511c5 0x2b565298a6f11a1 0x1aaa17dc2fb1199 0xbac1d14b2f8d86)) (q (w 0x9fe153827e8747 0x932599c7150b51 0xa5403582670ca6 0x99e3398a2c849b) (w 0x2c3c38485170da1 0x1b46299886b076e 0x130426181f90499 0xb1c04f869b0d32))) (q (q (w 0x11fc657424d87ce 0x2cde01d813c945b 0x11725a1c1af1c21 0x54c0c4462f8c5e) (w 0x2d1e0dd80ca968b 0x34625a4c4cd10bd 0x2d36470804514da 0x23744698a1311bd)) (q (w 0x2d5e153896a96ab 0x1a2a5b0cd371729 0x29da5b1c8df14e2 0x36e446f4a778846) (w 0x2dde52985a896cb 0x243c49e837b0f09 0x241c2e2878594a6 0x294c299883f0ed6)))))) (q (q (q (q (q (w 0x1e16509878496f7 0xfe228dc51b0a15 0x1be2509c9151e06 0x11f432d4b818a36) (w 0x2e366df88d89713 0x26ac3fd81570fb9 0x246c49e4b95832a 0x3043fd48939126)) (q (w 0x20fc5b1491b832a 0xa9c5b14b978a66 0x177c5d94b9991be 0x13442484ba191c2) (w 0x2e9e2298e669747 0xe921bcc3791e91 0x2eb62a88ba98202 0x2d720b0c1610af9))) (q (q (w 0x2920fbc1f71f16 0x4542a34b5d9b2e 0x2cda08ac43b0a02 0x2adc34d4b378702) (w 0x2ec62a78242956f 0x3d725ddc99f1445 0xe242044bc1854e 0x2344684bc5859e)) (q (w 0x5960b28a52978f 0x2f125e4c23d1b85 0x1c5c4904bc58376 0x2f3e38c8c5e9243) (w 0x9d25e8c7231c7d 0x1c8457e427585a6 0x2a8e38b8aa295fb 0x57a580c7211601)))) (q (q (q (w 0x2894245415f8e3a 0x28763918a1c8917 0x2cfa29ac7130a69 0x1c7405f4a259756) (w 0x61e38e8186817f 0x2292076c3b901d9 0x1044441471d8826 0x229610d897a9107)) (q (w 0x2eea074c0e90a81 0x1c54483497b800e 0x24c638b8930920f 0x122499c7131265) (w 0x104c02040498e36 0x1c8e39189268083 0x25a2493ca531425 0x65c019471f8e3e))) (q (q (w 0x65e1f685ba8067 0xfe61f58a5307f1 0x24120afc6e102bd 0x1b8405f45bb8e36) (w 0x3b61ab80ec817f 0x1efa074c0e101d1 0x1c6458747138e26 0x1c8639089428e37)) (q (w 0x22423dfc10f166d 0x1284246490588be 0x250e54288cc891b 0x35624b4c299104d) (w 0x19e434c4a13877e 0x2c3e02488da950b 0x1cfa59bcd8b0421 0x1c3c35e4bab971a))))) (q (q (q (q (w 0x22ee36988ba9777 0x236450f855f11c5 0x236469388e28abf 0x64a50fc89d11ae) (w 0x58e0b3816300b6 0x14da137c26f0319 0x274c4684bdf86ca 0x1afa4e9c8d7119e)) (q (w 0x1afa074c50101d2 0x266a180c5010602 0x1840b3499b88ba 0x6540c789aa97c3) (w 0x24fc4aa8a0c97cb 0x238a49fca21127a 0x32d447149559286 0xd943bf4a0d91b6))) (q (q (w 0x238c44e88df1112 0x1dfe46c88db119a 0x237a510c35f179d 0x2fc6468895992b2) (w 0x4344d949d393a6 0x2eae5d588d897e7 0x3aa158c2b110f9 0x58c0c64bf5821a)) (q (w 0x2fe6211821082c7 0x2fee2be8d9f0b01 0x197a602c3b71a5d 0x2702603c6551bf2) (w 0x6bc5734c0d8902 0x109a062c0c7018a 0x17524ffc34113fe 0x31145ad801d1a16)))) (q (q (q (w 0x12ec0e84ae78c4a 0x133448444bb882e 0x12146044909922a 0x305626689029813) (w 0x79a36bc2c10dad 0x12143c941e78daa 0x13f631e84fd1662 0x1e4e25984930e21)) (q (w 0x90c11884c9057d 0x14c129877a982f 0x238a613c39f073a 0x2aa2614c89d06de) (w 0x41a39ec42f0e7a 0x1922000c0030002 0x155459340039cca 0x2362615c8d512da))) (q (q (w 0x3bc5a24c398b92 0x30ae615889c968b 0x22243fd822b1dcd 0x2240518a4f1196) (w 0x17ac35f4c3b91a2 0x45617f8501022a 0x68c6988a9f049d 0x30ec4248195011a)) (q (w 0x232c444822b054a 0x294c04480a3149e 0x127c4d041a387d6 0x350a127c4c10986) (w 0x3e6c45c8301149e 0xc0604486830e2a 0x1a640b282971171 0xc0446f85db1556)))))))) (q (q (q (q (q (q (w 0xc062f588db0112 0xc0446580e90145 0x25c445b40e98bd6 0x233c1a381a28603) (w 0xf7c1f1811511a2 0x282c022411591ba 0x22d42c188df0106 0x7420d1c8d11a6e)) (q (w 0xde431289d906fe 0xdfe1ef8da10346 0x1c8c3608c891191 0x14cc50587bb0e16) (w 0x23441e38a53008a 0xbf235fc8b507be 0xe042a285410c06 0x1afc46f46038226))) (q (q (w 0x34dc2c1837f18aa 0x23441e387c686ff 0x22d4391c3df0d7f 0x353c3f7497191c6) (w 0xf9c46580450f62 0x23846d088b511ae 0x2a9469b837f12e2 0x14c21bfc3df0b06)) (q (w 0x1eec38683f50cc2 0x294c02285331416 0x1c2c3608e8a8a63 0x14c4505835312aa) (w 0x1c641e381a3008a 0x34dc45a858307d6 0x233a0d1cda106fe 0x235c18083dd0c9e)))) (q (q (q (w 0x1a7c69b88b5154a 0x22f238cc1a311a2 0x1c54299886b1a56 0x234438c88df14e2) (w 0x22d42c180db0346 0x20c4a340db9a6e 0x21ac3a08a1b0cce 0x237429985690ada)) (q (w 0x22d455288d70b06 0x1c5406d88e11a6e 0xbac0ba408391be 0x68e1ee86be82eb) (w 0x31f235fc175119e 0x68c4714719878e 0x286c33388cf0b06 0x14cc43588e10ada))) (q (q (w 0x15a43a08aa511ae 0x22d406d88df0e2a 0x199c4b141a39a6e 0x21ac470856d1436) (w 0x1d0455288d70a66 0x22d406d87150ad2 0xcd41fa48bd9a6e 0xf744688fb9054e)) (q (w 0x177c46582210d5e 0x117c5d782410cb6 0x1e343dd88cd05f2 0x286c33388cf14da) (w 0x1d0455288d70ada 0x238469b88b50ad2 0x21ac45e870d0cc2 0xdfc06d80830a66))))) (q (q (q (q (w 0x20e2c188df0e2a 0x235437c8ebb0a81 0x20c26e84e50d4a 0x68c45e870b0d82) (w 0x14cc2b4886b0f4e 0x233455288d70b06 0x1c541bf80db11c2 0x1f1c470408391be)) (q (w 0x36c62a88e30b06 0x198442e41a38106 0x90634d86990c1e 0x68a2e7c4e50b9d) (w 0x238c0ba88cf0e32 0x36c470808318aa 0x2a9446b837f119a 0x2332041cd37116a))) (q (q (w 0x2a9446b85830d7e 0x23844718d37116a 0x22d42c188e30e46 0x1c2a06dc8e11a6e) (w 0x294c2c186c1142e 0x34dc45a88d1078e 0x1be41a98a8c8347 0x36c0d18c891192)) (q (w 0xf7c46883c714a6 0x1c2a0d1cd37116a 0x14cc43583c70a86 0x233c63e88df0e2a) (w 0x201443587410cce 0x1c5459985330ad2 0x2a9446b858311be 0x20c4708d37116a)))) (q (q (q (w 0x38ac47a437f81b6 0x235c1ee88cf0782 0x238469b88b5154a 0x176a0d1c1a3119a) (w 0xdfc06d81a302ca 0x21ac14b886481b7 0x160c1e38533096e 0x294c4688d37116a)) (q (w 0x176c0ca837f01b6 0x23441e3853081b7 0x22d42c183530806 0x18cc25d41a39a6e) (w 0x1be437e86d30daa 0x23420d1c0db0346 0x21bc4b7829713b6 0x1b5431981d10b06))) (q (q (w 0x22d437c86fd0d82 0x65434f83011a6e 0x20c2f58ac7082e 0x23421bfc1a301b6) (w 0x2f0c34e81d10596 0xd4c36086f30daa 0x45407488cc896f 0x12dc5c7801f049e)) (q (w 0x105c252837f114a 0x6540d185eb158e 0x34dc45a8aa50b06 0x3a62ed80db0106) (w 0x2aac33089730e19 0x3a4299886b116a 0x20c06d869f0602 0x234a041c5831a6e)))))) (q (q (q (q (q (w 0xed445a40e98922 0x68e3318dc4822b 0x93e09f83270271 0x12aa180c22b1189) (w 0xa9c346437f80ca 0x9ac06182dc896f 0x32741a689ea85bb 0x12ee34f8c56869b)) (q (w 0xd6c69a8ebf0e5d 0x2443c4453186aa 0x40c72045438452 0x81c0ff85fa8d3b) (w 0x99e20a82668d4b 0x2dba35fce9f082d 0xcd43dc46f39dc6 0x14cc42c88af0f76))) (q (q (w 0x1be238cc3b70456 0x178447f46bb8d76 0x153c39447239202 0x2196115899c90bb) (w 0x3bb2452c7e90969 0x1e242b58645103e 0x12d62118b07096a 0x278a322c21d1de5)) (q (w 0x69439448bd8b12 0xf7c4fc41a5899e 0x258e3078cc0928f 0x11b24b7ca810d1d) (w 0x97624a825d14aa 0x2c3a236c3df0ff5 0x25c646f88e3054e 0x4f40d785230df1)))) (q (q (q (w 0x127c59a4973827e 0x285e3a588fc93b7 0x285c3a587d111f5 0x2a0623a8b1694ab) (w 0x148c0d788e714a9 0xf6409e813f17ca 0x2a7e31c81cb043a 0xa5c5eb87fb14a9)) (q (w 0x233a52aca9f0d32 0xa5c5eb87fb0e96 0x2dec4804a9f8d32 0x6bc473874b1206) (w 0x4f409f8be50a46 0x18e40e5821d07b2 0x128c7888a55153e 0x183c20884730942))) (q (q (w 0x2a0459a88cb0d82 0x1bf437c86b316b2 0x1c35683df05ea 0xe041f3810f06a2) (w 0xc8c37c413d87c6 0xd44004813d060e 0x4f61f18381021e 0x285c529898312dd)) (q (w 0x25cc0ca88e711be 0x105c22d8631027e 0x183c19183070da6 0xf7c09e86fd0df2) (w 0x43c1a880090d5a 0x4f61f1838107ce 0x116c3df817b027d 0xe0408784170b6a))))) (q (q (w 0x276c37e86f90a3e 0x7da09ec381027a 0x4f40f481f307ce 0x5ee47988de827b) (w 0x1ab43f781e9876e 0x33b2191c3e71196 0x2f3c46744a18c4a 0x15a43e286ad06a6)) (w 0x148e1f183df14a6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1252030384833749003),(1,7342531893376476957884493351698472),(2,220453289410566),(14,1121523315909451977),(15,1094496220117393614),(20,14429577351),(21,15100780697),(25,46524764912514075155380629188968103953),(26,129207314800782),(32,8892249488366194991249),(34,3408064),(36,544997684231667760),(53,13892935819),(55,370240508544743051130977787889309098033158),(58,71333560125763489681776779),(65,132506252452040),(66,544755279439118145865691332752),(67,36573585112554983955726376),(70,85771571175457),(71,316941969902739739749866799121),(77,6494042131851751071879),(81,113811198722191),(83,113261375783055),(84,13577312604388663763017),(91,8966135553199758000274),(92,673463562802440916150167601159),(93,99517816004722),(94,581900130853543210723604496545),(95,8486326528304707739745),(98,60150553536432805996773516),(108,576511335945879578),(109,133056008265928),(110,981896331680506002),(111,8966158071747718054092),(116,1504315530608689166),(118,126034796605192810220724249),(120,64383048328715367900954771),(124,544757697290793403921059741836),(125,64078972100324597892792456),(138,85766269542459),(145,9187568551774012547272),(148,1630365194696343594),(151,128657490829387),(154,576519582752784426),(158,9187487468835623346311),(167,2139948428184489377798),(174,1094495119531794579),(175,1035928528602734689),(176,8117553791813754781831),(177,544759510679549847462585991314),(178,1121528813467213953),(185,8486497689285240144072),(186,4464630029826598035485),(189,1080899648723738656),(190,6973661979718022447240),(191,8855473083357954695207),(195,36574286124867380446691360),(200,584374196584054767858239045771),(203,63140195989465449921024832864002646063),(205,85772108308513),(206,292766414593564689),(209,1657386792460812368),(210,4722803380417313579025),(222,15533194368767754649647),(227,174243515532930815350438074963846827999279),(228,222104838832168),(236,13208413748962376736809),(239,34759827421229969580310534),(242,747804643539490373091471999016),(243,1121529913650462901),(244,1080899648656629792),(246,1044936275129999447),(247,436884901674221593),(248,1040455773166362759),(251,1035941725427007655),(252,128106460790951),(260,9187564043226314096814),(264,1540279456911474758),(279,13355924648406880313355),(280,12987084341976047943712),(281,777516413555760094553181634604),(283,1966209),(284,4722884455657577693222),(288,72844274462222634080501816),(289,12987084341976316444704),(293,1558296054712582170),(294,1085481322133446801),(295,815239503753166984),(302,269898132273184108093777444874),(303,128452353101016640017219596),(306,1117015867252736089),(307,9187564045424532250829),(311,544751652587908354480348020884),(314,8892371075658583056529),(319,11142342363015744405542),(324,1360182748199043086),(326,100067437764751),(327,1116998272919207993),(329,1558296054712647706),(344,4722875425365692776465),(345,33851841631294956146851856),(348,98967926202513),(351,224306882388040),(364,1080969475833340078),(366,594269253827255157698803646600),(367,8634112159971199967296),(376,1049465170840576134),(380,1558296054712647754),(381,1116998272918356000),(382,9187428909396083916950),(384,4722848401019082498074),(392,12987084341976316379168),(397,9150404786065225777184),(398,1049465171444646094),(401,16107626528),(405,121508719665298),(417,102266997989522),(418,12987084341976316444752),(419,12482781245),(420,1121523866068074670),(421,1855546824661360700),(422,127008023109830),(440,74962256289190918019350625),(441,36269877760486248263516184),(444,9187573055923462529205),(445,1080992568462647392),(446,12359895043470191624224),(447,8707854107418469433483),(456,9187523489386238115992),(465,4722884429266077171738),(466,1540279456911376406),(467,12987377111140561461345),(468,12766200854575686836250),(478,14314948153214964662301),(508,1441187618913386528),(511,8634058124473125273682),(519,220457719136328),(526,67797402372312750923445173886997069834),(530,103375480398456633684475911),(531,1540278906820018198),(537,1540279456911474710),(540,1094498968695120058),(563,27506161805062804009533446),(566,123157584412705),(568,8892109854235006476430),(579,1504246261309063182),(581,1053963273782313099),(582,1067481769178652810),(584,1504246261309030414),(587,123155504037921),(592,9187564043225039036551),(601,1504246261309063238),(602,316944992623153177490748727310),(603,111225898279994890608189487),(604,576514084792107040),(605,136905372541043),(610,932356186828841099),(630,66528171720760),(631,56831271426894235342291427456484769871),(638,1094503916833038551),(642,73148498570860252624437448),(646,576491542320398358),(653,1103514964244193426),(657,12416639008),(658,9003002017000365203609),(660,4722911466257004249113),(662,14020646962701393166393),(664,960732746783178471124440047654),(665,3383424),(666,4464630029828141572125),(667,576527280542253112),(668,4464634545524142047297),(671,968389381894381715),(673,38689426612764127604891659),(677,15772475506),(687,12987624843750588809241),(692,3539072),(693,3440768),(694,3408000),(695,8080597252170094690443),(696,11585257898659300106266),(697,121510397894811),(698,990912328974876819),(713,1837521980522823709),(715,129758144356491),(724,3506304),(725,3473536),(726,35063091961364546388115530),(727,8486322008206566809616),(728,133605361377430),(729,968389380820852888),(731,63778184716348),(732,100949106403997718168330257),(733,544997684231733304),(734,124829228345221518832894039),(735,12765628834750780792858),(736,827043686533867342118183862342),(742,827042477460455760500823244872),(743,316949224343263281998092230681),(744,123624987840968476690931730),(745,846853145309220565352855535686),(761,120410416398475),(769,9187528014428556943513),(772,108202661326179745518772275),(784,36271648864101102147436584),(791,1040442028130115720),(798,1094495670428688586),(801,7708172342584394489531290641326106),(802,128102769434758),(807,1094445084302598173),(814,1062978719843696715),(819,940939013525417476616874319901),(824,33853944816841031007174696),(827,1058458625931321514),(829,1504253408134668358),(836,1085496166949920910),(846,11437373171306787553299),(848,120410416210059),(850,1612345298024603689),(854,1499200),(858,9187573052623585460403),(861,9187577560622266007734),(863,1121528812595151024),(866,113643749955256794804297784),(872,921066079282282640084342104116),(875,136905372328105),(882,7708226811946639649682388093968432),(889,1085494516742783153),(903,102266997989527),(904,6774587278111916776881606179225670),(905,66528171884636),(908,38689574123666322498125871),(909,59379802447931),(910,1035949424760234190),(911,72846488039983529633185824),(912,508960090113040416),(913,8634112156672665083962),(914,458071970269077539887304269856),(915,213856219643910),(916,576514084523606048),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,34456525915544702910005266),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,11142315338119445266446),(925,3449143),(926,118211393167499),(927,576514084792041504),(928,3547451),(929,35738087735338),(932,3514641),(933,35738087718944),(935,3318039),(936,3514649),(937,3186971),(939,155582103371782),(940,3318043),(941,1121529364297343187),(944,3318049),(945,216057524879400),(946,218256548134952),(947,1035951623783432392),(948,216059672625224),(949,62129588469840),(950,576524531696156754),(951,162181455118376),(954,3350823),(955,3187043),(956,164380478373928),(957,32038452888361113923944458),(959,74962256289213461229142160),(960,3187015),(961,9187573055923462439080),(962,61149356163834651869991949892990918703),(963,4722659249284238802973),(964,4722830383870988599310),(965,255041945181199821217651351566),(966,3547439),(969,6774587279018832520536411041497158),(970,213310893555784),(971,118211393020039),(972,36272091640008663909163026),(973,3219787),(974,3383607),(976,127008022667399),(979,3547447),(980,36270136028414079079350296),(983,3383611),(984,3416379),(985,32644945066126123295170586),(986,2842939),(987,13872496542762679066649),(988,1441187618846343216),(993,316947410622438421332469669935),(994,3547457),(995,66528171753532),(996,195168951697480),(997,3318091),(998,3318099),(999,222656742391880),(1000,53332421574688),(1001,224306009833544),(1002,2332704912893443004169322554933273),(1004,174243681666147888533857810186315397447712),(1005,32039633624114613744893962),(1006,66496823744058005491163275),(1007,123709823656093),(1008,13893189703),(1010,3023183),(1011,3481935),(1012,3514703),(1013,297137346941367964621597106216),(1014,186372858675272),(1015,1499194),(1016,7627077366491404415415201427030088),(1017,896308694488260742),(1018,3449175),(1020,3514711),(1021,123158188392481),(1022,73752592532275843088703636),(1023,1121531011081502901),(1024,123709756276893),(1025,576493741612089370),(1026,3514715),(1027,1837521980254421017),(1028,38689574294820702671994959),(1032,869298644347756697),(1033,133605495578802),(1034,9150670556728431050952),(1037,9187564032777866510481),(1038,11807001704431043960864),(1039,3449191),(1040,73448811158990298909474842),(1043,33853797224871843798065196),(1044,36271907132035531643879464),(1046,1085497256930926624),(1047,12987052816778924785689),(1048,6789217058629136621704),(1049,3481963),(1050,544971292731113504),(1052,1666456664482406450),(1053,33853944816845430664527916),(1054,544988887132012576),(1056,113809588076679),(1057,1121528814138458288),(1058,544988887400448032),(1059,6936804533563976482933),(1060,316932297315451575566866841614),(1061,1666398390298755122),(1062,3449203),(1063,3473521),(1066,36272091640008665385730100),(1068,4722848401019082522671),(1070,4722911471756710117408),(1071,62129588273200),(1072,9187293788211378331784),(1073,1058466322579603590),(1074,91277847448039477437923375),(1075,126455515504777),(1076,96718788228419618752167965),(1078,1835137),(1079,132505983885488),(1081,508942495980576800),(1082,134706416558269),(1084,508960090381549647),(1085,3383667),(1086,576496490458251296),(1087,940940819793613608619046830160),(1088,968389932254576791),(1089,1117025214175879373),(1090,4722659247634904252433),(1091,4722803382066648186909),(1093,864786795631353905),(1094,4722884455657577725994),(1095,11879669806),(1096,12322934001327489499206),(1097,1080987069696835665),(1099,53332488683552),(1101,1121524414548639913),(1104,7084391982655930638369),(1105,1058470167649075334),(1106,1932087675817869326),(1108,111611974123661),(1109,118207903088787),(1111,576487143736950822),(1112,7416487435122425118868),(1115,2031745),(1116,4722830383871055749134),(1117,9187573050424696651975),(1118,544988887333396560),(1119,4722803382066446860314),(1122,576493741612023834),(1123,569517102945257196904988704902),(1124,105563586494497),(1138,968358042658816138),(1140,6125867125761287662362824324538382),(1142,4464621008333423632416),(1144,12765664863547799822362),(1145,508942496047685664),(1146,4722884429816101527578),(1154,12323339334091253866566),(1155,63779258589276),(1156,8855365002463449587776),(1157,133605830647955),(1163,136905372393641),(1165,67706930240855147390500897),(1166,8486430115490425069607),(1167,1080992567254687822),(1168,1585320401054203933),(1169,11437819058456290058278),(1170,576527279736946744),(1171,96722920871102612439957536),(1172,9150666047630171045977),(1173,1441187618846277664),(1174,123159933321309),(1175,8080642289268698595479),(1176,53332219789341),(1177,36574249231379233027620896),(1178,133605092925590),(1183,7626800101776549316084055187292256),(1185,105565331071033),(1186,1058466873409659027),(1187,123157584478241),(1189,109411956121219791879364655),(1190,136905372475561),(1192,8523413693231168536710),(1193,133605361377478),(1194,136352328237113),(1195,3449209),(1196,131951059542065),(1197,136903493427381),(1198,576509136654090262),(1199,1062978719441330315),(1200,1058459725644292241),(1201,1612416773058781282),(1202,136349643186265),(1203,3088705),(1204,277330306866150151540777033775),(1205,1657386792460615728),(1206,117659959230487),(1207,576522881690370096),(1208,9150666050919712956463),(1210,132506923385005),(1211,132506990272685),(1212,8117409665079062012051),(1213,113812742455435),(1214,1085493969268637869),(1215,15101288648),(1216,15100747921),(1218,131951059804241),(1219,3099395317540793450536),(1220,3481959),(1221,1711434386572542012),(1222,1711429987989159996),(1223,129206508986507),(1224,1058466873409683663),(1225,9150666051479267770566),(1226,113812742267015),(1227,109411771653782901061181479),(1228,1121528813467689075),(1229,584377824357759404861687955592),(1230,11142297321521979711530),(1231,113812742217867),(1232,968390482010407111),(1233,11806425149669892284448),(1234,1121528812528042168),(1235,12618090910408166268950),(1236,118210788794503),(1237,123158188490785),(1238,11142315338119512449038),(1239,11142671148878353784846),(1240,11142671185715952746510),(1241,55616380669045303061651592),(1242,1094477525801844870),(1243,34456378341592113233592338),(1244,11437526296992653131814),(1245,1121528813870129313),(1246,136355885252793),(1247,1711434386102509621),(1248,986399382491603083),(1249,106390194929469433955590176),(1250,2629947),(1251,106115288629401),(1252,117657945956491),(1253,1581102),(1254,1585320400987529296),(1255,3121523),(1256,3514721),(1257,594277112398539002248107261984),(1258,1441218405574549536),(1259,11142090152090762821673),(1260,136905372786861),(1261,121509928083591),(1262,15101075613),(1263,120407060603014),(1264,9187564045425672847533),(1265,544988887400505424),(1266,158882920235048),(1267,707150362641645626),(1268,8966135551550222188726),(1269,127008023109834),(1270,12987016787981905813536),(1271,8486488680436583743688),(1272,3481903),(1273,7932820613957418115208),(1274,131955220553809),(1275,96718788444595699669467183),(1276,123158188458017),(1277,4464621023177971605563),(1278,777500098112323837167787278395),(1279,26297162157928486757777430),(1280,3088727),(1281,7637672708777528352904),(1282,15975808188523768832038),(1283,136345952133207),(1284,38689205287875036433350678),(1285,3416445),(1286,113648177664733993184927800),(1287,460568707343608968540253733000),(1288,14430126151),(1289,14020102020550418194477),(1290,316932297315451575566598406158),(1292,4722848400468722704410),(1293,3416411),(1294,11806425149669288181789),(1295,1117015867521171488),(1296,11806461178467112640544),(1297,932353986194964614),(1298,1035945575932559499),(1299,4722884447410435317786),(1300,13208413754460270542886),(1301,128650578813027),(1302,1058470171944542347),(1303,131954348523569),(1304,66196252509633430609363084),(1305,118211795427475),(1306,104580717400719211002290235),(1307,3481969),(1308,3383659),(1309,113812741644303),(1310,127007485706375),(1311,11585037195888474431514),(1312,599232500292500697545736077446),(1313,6494024117452704669832),(1314,132504104632497),(1315,986406530189934742),(1316,7084382987553988771984),(1317,4280058992004488953888),(1318,932325396946477190),(1319,113809252556943),(1320,1414190210337841178),(1321,1572993),(1323,986406530055766216),(1324,11437499272096353927190),(1325,905332389169143944),(1326,9187577553474702426318),(1327,38689869442725882091987023),(1328,1751915099662180358),(1329,136905372278937),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,16643956851),(1334,3416435),(1335,576496490189815840),(1336,16108044397),(1337,11142887295272188502030),(1338,11142887365091176865806),(1339,103367400792108542871592982),(1340,4722659247634904195089),(1341,129207784136843),(1342,129207784038539),(1343,111225640025575111036100625),(1344,71032730763038616022532234),(1345,1932092074401251350),(1346,132504909906093),(1347,576524531696025650),(1348,110514207260777),(1349,11585073225236054728730),(1350,576496490458316832),(1351,3416427),(1352,851282596369686674),(1353,4722852930459380867114),(1354,16175136817),(1355,1058466323049865370),(1356,1080969473349263407),(1357,1035948325181448397),(1358,83568722632727),(1360,1094495120404332698),(1361,1585320401255989280),(1362,123709890977992),(1363,864776894657568827),(1364,118211393175753),(1365,1117025214578606280),(1366,968389382498336903),(1367,136905439903956),(1368,113643749955257344492765209),(1369,1616823056242884630),(1370,14430126103),(1371,1085484072120484009),(1372,16711614569),(1373,1121530463741853896),(1374,7563957791726800871560),(1375,1914056233065988110),(1376,17833685210871661313736710),(1377,136355885326525),(1378,58337054090517623562469515),(1380,1121529913448865973),(1381,129207314800838),(1382,16712106153),(1383,14020966698481915174944),(1384,100062470725671),(1385,120410617782426),(1386,105556874756128),(1387,12618009843415447429145),(1388,63779258589244),(1389,4722848418613416312911),(1390,53332421525578),(1391,1441187618644819997),(1392,1252047977019793419),(1393,8892393620046609809580),(1394,1630365194696540234),(1395,9187564045425673248975),(1396,136905372786864),(1397,27506272503542194532073478),(1398,16174678121),(1399,16174096433),(1400,132506856521949),(1401,1040451924674601102),(1402,60452784991338113027678348),(1403,1040449725517127830),(1404,1558298803491651610),(1405,13892804747),(1406,12987016787981905428497),(1407,34456525915544702910005271),(1408,12987016787981637378080),(1409,12618090910408166268998),(1410,12765583798203610259485),(1411,2744448),(1412,136902151184556),(1413,13577312604388730871887),(1414,61057026490673648194666635),(1416,12987052816778052313120),(1417,1035925232752582790),(1418,2482304),(1419,8670987639222433071242),(1420,747788327911460538984306098190),(1421,168776242905094),(1422,1837521980254511180),(1423,55616491349509745386070151),(1424,8080642294215360282803),(1425,53331682918429),(1426,15101075609),(1427,4722830402015615115286),(1428,6936809416135599331503817682403334),(1429,1747449987371507729),(1430,8117553796211801292946),(1431,1666398390298886194),(1432,14430126215),(1433,3506289),(1434,13893189767),(1435,12618608887587232473170),(1436,11806208973588639514641),(1437,136902688047273),(1438,1035946125889749192),(1439,1035945575932575944),(1440,111225344855148633803726895),(1441,7416298266895443984529),(1442,56826413324833400894414988),(1443,7121235930108675588232),(1444,508965588275159088),(1445,13208413754460270772294),(1446,8929278100444950724658),(1447,1121523315976364201),(1448,1121529913046130869),(1449,1121498023584923801),(1450,13577884630817484636257),(1451,13577312603837364183087),(1452,1040455772629557383),(1453,136905574195431),(1454,8523413671236775043210),(1455,1058472370632253645),(1456,123708481183889),(1457,13577884630812250144816),(1458,131954280636463),(1459,1117026313418997970),(1460,986403780672577675),(1461,1612416766616289350),(1462,8707921672962785788108),(1464,132506990280809),(1465,616566985867583820107105132576),(1466,100949475365906288218857546),(1467,3506368),(1468,127008023134415),(1470,1499182),(1471,124259109585010),(1472,9187568539678109270162),(1473,1053962173465329862),(1474,132506856521932),(1475,224854490456104),(1476,1062978718434410635),(1477,1121529914053157077),(1478,15034171485),(1480,195164521971718),(1481,4206317070394803175430),(1482,67707963330605608711839777),(1483,1080992562020155440),(1484,111230030895613953186471983),(1485,264944558653512676857186967592),(1486,1121528814071767261),(1487,132506721984673),(1488,1116991675580694627),(1489,12322933991431280402446),(1490,8929282601847367581901),(1491,36271648864106050285371436),(1492,12617969311017995788313),(1493,1008926171889008672),(1494,12618009843414642122777),(1495,1080993118353596618),(1496,106390195037559124419862560),(1497,1117026313418735794),(1498,27506272508047443628711954),(1499,7707632597100673135379230344486984),(1500,3911169165215450349574),(1501,9003105598140916899991),(1502,106115557032093),(1503,4169455099202062680104),(1504,72544183090809514660061227),(1506,869298093518168209),(1507,105563586428961),(1508,1085496717980688557),(1509,75264524642109967228846280),(1510,14429634643),(1511,1441187618846343200),(1512,11806425149670160719904),(1513,986374640459923590),(1514,1666456664415027250),(1515,132503232192657),(1516,108203104088588605979025455),(1517,108202698242195238399959087),(1518,111829881547431942942285874),(1519,4722911482202137485337),(1520,981886983751221391),(1521,1089990971021230278),(1522,67707963330606158870315041),(1523,8707921672962785788105),(1524,132506990485703),(1525,132506721984657),(1526,1094503917571096749),(1527,1044962121573015718),(1528,131954281414705),(1529,64986551913254707258335368),(1530,64987511238522682488291475),(1531,1085496717980950733),(1532,12618036865563303231567),(1533,8929210537655118545042),(1534,14429634631),(1535,1630361895557636173),(1536,8892199941622528737425),(1537,198465338834984),(1538,38689611138754958659551264),(1539,1058470170803470504),(1540,8966176086146227085451),(1541,1058466873409495179),(1542,986402131270672523),(1543,127008761258150),(1544,73450951463264434129682638),(1545,127008022642823),(1546,8855274878243026100282),(1547,123323420685034151867965472),(1548,118207768879242),(1549,63475173277808086433841299),(1550,8929215044004330766538),(1551,11806461204855794393129),(1552,106113677393936),(1553,869283246352506959),(1554,8707921672960638042284),(1555,6368939076971017257972522568499240),(1556,136349642924089),(1557,64684246648843011349078095),(1558,1657386792259428429),(1559,1089998118048161993),(1560,132506856513737),(1561,1666466566462398514),(1562,12618554794363924963398),(1563,121510733349021),(1564,123151544098849),(1566,132506990420113),(1567,8560329705972183711912),(1568,127008023060630),(1569,16712106041),(1570,132506923630797),(1571,1080993118353195178),(1572,1121528814004502732),(1573,837765199746654363),(1574,71032730754029767500349595),(1575,1121523315976560841),(1577,136905439903965),(1578,1121529364297343197),(1579,136905439977673),(1581,1121498024121827481),(1582,136904768495769),(1584,1094495670428213395),(1585,13355924648408021327914),(1586,1121528813870399662),(1591,1612416766616059942),(1592,136905506611381),(1594,134706416476340),(1595,6752269527285920612497),(1596,9187239745015581425809),(1599,129758144053347),(1600,1121531011685253288),(1601,1094498968963309715),(1602,1085497268139040913),(1603,130306826453197),(1604,136905573720217),(1606,1121530459177943193),(1607,53199119357155448965939336),(1608,9187573055923731357870),(1609,4206335084795594637352),(1611,73148867582310617599099087),(1612,1044962122311327951),(1614,14430101639),(1618,136901614207129),(1619,986399382491603098),(1620,1666395090622799925),(1621,1089990971021189321),(1625,127007486197961),(1627,1842034374364004401),(1628,6368958884011645846577117779017768),(1630,13892698187),(1631,133605361377415),(1633,819750800968704143),(1634,7707632598309672750977353947643976),(1635,990912328102273181),(1636,133605092679827),(1637,1121529913046376658),(1638,54408155911279365730738318),(1639,132506856521931),(1640,129206509478086),(1642,1121528814071611596),(1643,1121529913046425813),(1645,16712081577),(1646,132506721845357),(1649,56826191963904516446904460),(1651,1666430276136091730),(1653,118210788909194),(1654,1044962121035997319),(1656,134702590951592),(1658,136904701190297),(1660,130306021105862),(1661,113812943519879),(1662,869298644012302493),(1663,1058466323049701515),(1665,36574249190831991028121632),(1666,1094492920844198035),(1673,4464639049123836264488),(1679,118211392749703),(1680,32038674276311596202786826),(1684,1094503917571096746),(1685,14020102016151365050397),(1686,4464621032526035189812),(1688,118209782145048),(1690,1747432393037717551),(1691,123709890822301),(1692,15101132957),(1693,96718788228419618550841369),(1694,1819489987075645487),(1695,120960977551507),(1696,16174678125),(1697,131951059410991),(1698,7342524800849396482188),(1699,8117414157133615882380),(1700,8596975459854200217740),(1701,1121529913046163637),(1705,1117025214175707245),(1707,1531950),(1709,85771571437601),(1710,1094498968963571890),(1713,73450582456316567458594962),(1714,6125438744705404038538038238920710),(1715,8523413684433464967302),(1717,1360178899908419598),(1718,124258908258418),(1719,6789122481387425939603),(1721,1630427866859126826),(1722,131957301944492),(1723,1040455773166624934),(1724,1612398074918617126),(1725,1040449725651321031),(1726,69823804979453883109982342),(1727,1058470171944542378),(1728,31131758528153741401669642),(1731,111829918476942290041921591),(1732,129204025663563),(1733,126457662332999),(1736,11437499272096421175334),(1737,1044962121573064870),(1742,8671005662968670707912),(1745,1121528813870399654),(1746,1414162722278776874),(1747,13208990287230585815110),(1748,1049465171377447046),(1751,136905372827849),(1752,129207784546474),(1753,79170139185167),(1754,113259361722383),(1755,123152886276175),(1757,111225898279992691517685777),(1759,14630527069),(1762,1657386792527921232),(1763,85768417058849),(1764,105563586043937),(1765,15503081578),(1766,164378196393990),(1767,136904701386921),(1769,213862662881379),(1770,134155586650226),(1771,7626485627525553365355790273511464),(1772,1094503917571063974),(1773,1094503917638443174),(1774,995415378779332754),(1775,7416311777694326096007),(1776,136905372278929),(1779,517290349550164463064450039035320150122540),(1780,12322906976431257542726),(1781,133605092409491),(1783,1121530463204679852),(1785,995390085313699978),(1786,121510666248348),(1787,96217066512527),(1788,130304208887976),(1789,11437499272096421175318),(1790,1085496717980590253),(1791,990912328102027403),(1792,1058466873409249419),(1793,1843233),(1794,1094495120404078731),(1797,56825306493165181198278796),(1798,75264524642109965081100456),(1799,1085466478122467473),(1801,7416460396482029322385),(1802,869298093518282912),(1803,179773641162792),(1804,1121528814205984944),(1810,990912328639144093),(1812,136905573720243),(1813,85768014356507),(1814,13355929156955920621615),(1818,1094502817254269129),(1819,1094502817254269082),(1821,869298093987987513),(1825,16108069005),(1826,1819518574713471015),(1828,4543799557155107736773363735101585),(1829,16711614581),(1831,13355951674954057474095),(1832,594269253716565678909459382412),(1833,11585046203638290464813),(1835,100949475365906288218857486),(1836,1067448230181216398),(1837,222657614946376),(1839,297140974715081595626671513649),(1840,747805852612901954708832616486),(1841,12081004585),(1842,4464639043075850993704),(1843,36271648864101102483046444),(1844,10847144907794660253719),(1845,1842038771873669164),(1846,1414224295198384181),(1850,7416311777693990502540),(1851,6125540256393235927987932551790632),(1852,127007485730951),(1854,1914089222441812010),(1855,12987016787981838319633),(1856,122115527851568498404065320),(1857,129207314800775),(1858,120410415939723),(1859,120410415964299),(1861,1121530463808970936),(1862,1085496716705767594),(1863,1085496717511073962),(1866,1843293),(1867,3579087224650907090984),(1868,136905506693301),(1869,15053088153034193207368),(1870,12765583798204147130397),(1871,136905372541104),(1872,13872496542763753201720),(1874,136905372786805),(1875,13356465085861937504303),(1876,1612416773058781222),(1877,891425031574052344718489354278),(1878,11437526291494759424041),(1879,15101075601),(1880,108211921663782136115421222),(1881,2176963526717933445159),(1884,1010267275124060900622499700743),(1886,3911169165217732329512),(1888,29319882544347378251866159),(1892,11585037196439035723823),(1893,544988887333396512),(1894,100615582834826),(1895,7416419864085382987921),(1897,2877773149089082458118),(1898,1121523314298642585),(1900,7261399777570449922909246547361830),(1901,33853944816841031007215656),(1904,134154512908402),(1905,132506654875817),(1908,1711431636585504828),(1910,108202661326189092844003375),(1911,1121528812594897041),(1915,136905573703833),(1916,12618469225971206258775),(1918,828720062306918487),(1925,136905372786872),(1927,3579087224651779645480),(1928,119859250946183),(1929,8707655931444491026493),(1930,66498483964537087903039633),(1931,1121528812595151032),(1932,4787193425973100968219013121548428),(1933,66196547657538609962229900),(1934,55617266144289887205113992),(1935,117581244339748101895807014),(1936,6789217058629136621718),(1937,297140974715045566830726447156),(1939,5903665248452677296264),(1940,8892389092256384262289),(1942,26297014516404308202872842),(1944,127556637737062),(1948,136905506594969),(1949,113643491624268673533354039),(1950,7859141725703172726934),(1952,111829881506892948957519927),(1953,1053962166686457949),(1954,707145415577936006),(1955,435803256654173686345998860422),(1957,1824007880823758854),(1958,113813011087375),(1959,136905372786797),(1961,990912328102002771),(1962,13651707570481151828023),(1963,11142887365099632590862),(1964,15975934312411535114254),(1965,71334740848004539675189385),(1969,105563317608481),(1972,127558852329543),(1974,117654254460953),(1975,83572548182049),(1977,869295894763380881),(1978,71032730817082911062605962),(1981,8117553796212875042955),(1982,66800715464475091397607563),(1984,120410953375858),(1985,8855504605810728960144),(1986,7121271971551621939357),(1987,7121271971551621914777),(1988,510084495341827310257418879110),(1989,1035937327380496551),(1990,136349643120727),(1991,7121285486749087408281),(1992,8855504637145870639246),(1998,8855504637700055998634),(2002,123155772473377),(2004,8707921662516351344815),(2007,85772108693537),(2009,119857236893723),(2012,11142698173774585741350),(2015,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1af23dfc4a111bd 0x105c27b86d31c52 0x239c2398b3491cf 0x2b2a473cced0c56) (w 0x2d6447385ef087e 0x94359835091cf 0x2d640f98a3d0df2 0xf7c5298b988d67)) (q (w 0x10fc0f98dd90c1e 0x268c3e08a3719da 0x232c35686b306a6 0x128409e894707ce) (w 0x276c5c146b38f7e 0x7cc6ec86b30baa 0x1fba359c8e7087e 0xa9c2b487c51256))) (q (q (w 0x4f44fc83e71196 0x237c1ef8a530d5a 0x32240e144a18942 0x176c2ea8d390a3e) (w 0x12846688e79082e 0x2d6431586b30bde 0x12861ef843f19da 0x1a643308e950e35)) (q (w 0xedc495817b052e 0xf7c52985690f8a 0x233c1f388cb0d5a 0x2604464417b9c06) (w 0x5ee1f1817a8c57 0x11fc359ca9b19a9 0x21023dfc4a1166a 0x20743f747c1804a)))) (q (q (q (w 0x15a40e787c50cfe 0x1ab41ef8a53060e 0x4f44a383e30012 0x128459a847f1536) (w 0x17ac1a88cd702f6 0x18cc0fb87bf0f82 0x128459a847f199e 0x4f44a3852307ce)) (q (w 0x2e3438d41f782f6 0x21f414b86990cc2 0x251c0fb88cf076e 0x294c1f186ad027a) (w 0xc8c3cb817b07be 0xfdc14b8f1283ef 0x294c2b4432387f6 0x4f44a344a187be))) (q (q (w 0x26a209ec17b03ee 0xddc78e417b887a 0xdde03e80c283ef 0xddc21ecc7703a1) (w 0x27401b89ab03ee 0x43c1ef819508da 0x11b628e813886ef 0x251a08bc1171559)) (q (w 0x3e2c2a2437786ee 0x1dc035806c8a47 0x1de04c8afb08ee 0x1d2c39f86870e35) (w 0x34fc0b0800c8d5b 0x1efe1538a6e82c3 0x1c1a3f7c6750cb5 0x1f4c36685370a26))))) (q (q (q (q (w 0x21ac3dd83f5170e 0x20fc345861b0a66 0x1a14384481d8a66 0x1374425484187ea) (w 0x251e7ce865691cf 0x1af23b5c76b11bd 0x376a4b9ca911586 0xa2e3128c910516)) (q (w 0x7c1a6c43b0699 0x15045dd86f89307 0x105c4d4c4f30da6 0x1a647d4824693b7) (w 0x3a3423a867312ea 0x18040708546942f 0xbe22a3c6b90d7a 0xbd405b46b9900a))) (q (q (w 0xbd63f28dba816f 0x1b42018c0310171 0x32dc35180b990ae 0x198c6d286490e86) (w 0x15a43a0884f1066 0x2e235ec3b715b2 0x3c8c34540b9996e 0x19243a186bd0d46)) (q (w 0x213c4198a371b4a 0x2b6428b85690e82 0x198c38d8499076e 0x1a8c2298b9a8d47) (w 0x217c345835b0932 0x1f144278a370f72 0xedc56c85170ad2 0x176a24cc6630e36)))) (q (q (q (w 0x137c56d41b7836e 0x153c490458d8b1a 0x1af65168f748d47 0x1ca42c284c90fa5) (w 0x27444e188070972 0xdac53744b98b52 0x153c1d2436b853e 0xdf424346d18846)) (q (w 0x16042bd845f0b06 0x1154374882886fb 0xd9419f46e9840e 0x20a62aa8ba88fcb) (w 0x215e10b820b0c15 0x2e8a490c7010d55 0xf043e342f585ea 0x29563618ad894a7))) (q (q (w 0x2f3a54fcb071bd1 0x200a296c3b70a5a 0x37ea38ac7150782 0x15945434aad8e76) (w 0x1b0c17587c711ea 0x2b0e6ec88e08acb 0x2b1e2e3852b0525 0x16162c285870f29)) (q (w 0x161e2c384c70689 0x2c1e261807f1a89 0xbac6c882790739 0x2d66330871a961f) (w 0x2dbe2d385a501bd 0x21fa5bdcd5d11c1 0x172c2e385571a5a 0x202c36184ed0dda)))))) (q (q (q (q (q (w 0x1c5c299886b10b6 0x238c41e88d88e2f 0x2242618db4907b 0x82456485ee971f) (w 0x235a5ccc3df0c4a 0x2b041ce4a35946a 0x177c3538d6c9737 0x59411b46a789ba)) (q (w 0x2a920b2c8b70bb6 0x238211bc01f1c6a 0x17a461248b79822 0xf746124ba387ba) (w 0x73c74c85ed1753 0x5960b2886c9777 0x3a644ad8c57082d 0x654600849690db))) (q (q (w 0x2f0e6f588e092b7 0x3cc0c48df312f1 0x3ce0e7815307a2 0x2554468895915a9) (w 0x1e0e4ec878292b3 0x26ac315c62b178d 0x1a3c1f9892492f3 0x14cc41f861b0996)) (q (w 0x2efc37244cb82ca 0x5941fa836906da 0x1b5e36b88ca95ab 0x32600c07d03a1) (w 0x1ee44674c1181de 0x5944fb4c3b91a2 0x233455688ce93ef 0x25ba556c1650ad6)))) (q (q (q (w 0x2ed42434c5182ca 0xbac1aa8c26976b 0x25c5864c578406 0x120461b8f7a961b) (w 0x317e1648db498b3 0x29c2633c5e903cd 0x1b0435585df184a 0x1a3430786610dee)) (q (w 0x9dc46f89f512de 0x23640b2856b109a 0x20fc46682eb1d5e 0xe141ee88cf0a66) (w 0xa5c16a816507be 0x25be6da88e118be 0x2382183c69f060d 0x17a447046d58daa))) (q (q (w 0x1b6e34f86da8bd3 0x238236ec69f0db9 0x1a7c2f749b5936a 0x1ade35b88e08bdf) (w 0xfea358c6b111c1 0x5941fa43fb82ca 0xc1634f830487eb 0x8c2285c69f0a15)) (q (w 0x594121423182ca 0x1bbe0b286ee8487 0x1baa378c1650de1 0x59437646eb82ca) (w 0x13ce27988e08ddb 0x238227bc4f711c1 0x1a7c28444fb89f6 0x140e28188e08a13))))) (q (q (q (q (w 0x1a32280c50111c1 0x594383468d82ca 0x1c360b2870c8e0f 0x1c22345c1650d15) (w 0x594188470982ca 0xd160b283448623 0xc22385c1650e15 0x1b4c47043098d3e)) (q (w 0xbfe17f88e08da7 0x1a3a1fbc16507ed 0x2a84470468f82ca 0x17b634f85ec9543) (w 0x2aba362c1650d89 0x2d9c4704aaf8d3e 0x14360b2850c96cf 0x2f8a294c1650a51))) (q (q (w 0x2e2c4704be38d3e 0x14ce0b285329717 0x1fc229bc1650a6d 0x5942b447f182ca) (w 0x15ae0b2856a8ad3 0x16a22b6c1650ad9 0x5942d545a982ca 0x2b6e0b28ada8b57)) (q (w 0x3152333c1650ccd 0x32444704c558d3e 0x30be34f8c2e98bf 0x2382634c1651989) (w 0x27f4470495392a6 0x307634f8c1c93fb 0x2382635ccc911c1 0x5744704c6d98e2)))) (q (q (q (w 0x31c634f8caa82bb 0x238252fc16514bd 0x1a7c64b4c739a0a 0x31f60b28d3a98f7) (w 0x1f62630cc6111c1 0x59442447d982ca 0x32266b188e09093 0x2382394c1650e51)) (q (w 0x1a7c6294c8b9a96 0x21d634f887498a7 0x1db211cc1650471 0x5940e3476d82ca) (w 0x2ece5d988e0838f 0x23823c3c1650f0d 0x59439f4c91997e 0x10e621c88e08e7f))) (q (q (w 0x2382558c1651561 0x5944014c959c0a 0x59441088e09007 0x325e71b88e09043) (w 0x190a2d8c5b111c1 0x59442c464382ca 0x21f60b2887c90b3 0x221a5a8cb5111c1)) (q (w 0x34a4470488782ca 0x22360b2888c9937 0xc6a457c165115d 0x59445c431b82ca) (w 0x2ede0b28bb69173 0x231245fc165117d 0x59450448c582ca 0x1f0e0b287c29413))))))) (q (q (q (q (q (q (w 0x238250ac1651429 0x59447a4bed97da 0x24960b2892491eb 0x2e9264fc1651a55) (w 0x5944424ba58d3e 0xdc60b28370910b 0x2902641cc8311c1 0x242c4704a418d3e)) (q (w 0x23e0b2808e9217 0x1e2200fc01f11c1 0x27a4470478982ca 0x18f631e88e093d3) (w 0x36206fc0df11c1 0x5941ff40d982ca 0x23840b2864e87ff 0x48e34f81228c9f))) (q (q (w 0x1d6a35ac6b511c1 0x5944e1475b8d3e 0x289e0b28a269387 0x23a2537c16514dd) (w 0x1a7c28248e982ca 0x328674c88e08a0b 0x31d253cc16514f1 0x59458a4c758d3e)) (q (w 0xe8e0b283a2962b 0x2c9a434c16510d1 0x2b244704b2782ca 0x4d60b281349593) (w 0x2022549c1651525 0x5945d8480982ca 0x25760b2895c9763 0x2e021bcc37911c1)))) (q (q (q (w 0x5945cb4b818d3e 0x2d8e0b28b62972f 0x2a1a5a6c69f1699 0x1a7c28d4a8782ca) (w 0x284e0b28a128a37 0x238245dc8bb11c1 0x1a7c5fd4ca39996 0x13f627e88e097f7)) (q (w 0xac20f3c1e711c1 0x59454642b182ca 0x30ae0b28c2a951b 0x3012120c1650481) (w 0x59450c4c0582ca 0x28360b28a0c9433 0x305a5efc16517bd 0x5942e74c1782ca))) (q (q (w 0x36e34f80da8b9f 0x23825d5c1651755 0x5942a14c099812 0x260e4c188e08a87) (w 0x23821b5c16506d5 0x59418040b7816e 0x151e2a388e08603 0x2382145c28b11c1)) (q (w 0x5943df497392e6 0x1ab60b286ac8f7f 0x126225ac1650969 0x59425c449982ca) (w 0x21060b288408973 0x23824d4c9a911c1 0x59425b4935926a 0x20760b2881c896f))))) (q (q (q (q (w 0xdf2191c1650645 0x1aec470437d82ca 0x1c660b287188d77 0x2e20d2c1650349) (w 0x5942c640b982ca 0xbd60b282f48b1b 0x238242ec16510b9 0x59454f48139026)) (q (w 0x1b960b286e4953f 0x1592296c1650a59 0x5942c3456582ca 0x161e4ed88e082cb) (w 0x23824edcb6f11c1 0x2e8c4704237846e 0x1e0e3c188e096df 0x23825d1cf3911c1))) (q (q (w 0x1a7c4b748e198ce 0xa2644582888d3f 0x318a445c6030df9 0x1984386496f8bc2) (w 0x319e1ae8a8c98c7 0x32ae2a084f5155d 0x163c1e086430741 0x1e746fd41498292)) (q (w 0x178473e458f8f76 0x17ac5a846438b56 0x26143464cad86f2 0x15a2657c8df11b2) (w 0x28ac7164cb19eb2 0x63a65ac8db11ba 0x1a2a65dcd4702ce 0x130a5d3c68d174e)))) (q (q (q (w 0x2f644754cbf8112 0x1432475c9111226 0xbac50c4cc185d6 0x2ba41628208998b) (w 0x332e2cc8a529993 0x269c669c7f50ad5 0x336613483d899af 0x301266fc2c71d3d)) (q (w 0x1c22602c2970cc2 0x7a3dec7bd1416 0x11e46634ce18b46 0x33962c4873e998f) (w 0x2342674c35f11c5 0x133c4f14cef8636 0x32163188c8499e7 0x16aa41ac83511a1))) (q (q (w 0x1c3267bc5fb1312 0x134c1a2466f8cde 0xcf4734833a9a03 0xb3403e80ca867b) (w 0x341e2a785ba9a0b 0x359a684ce1503e9 0x3422685c0071af6 0x2c44d64d0987be)) (q (w 0x343e0cd88d89a1b 0x16c2688c1db0681 0x3866448b7b01c2 0x345627085170ed9) (w 0x345e04d8f45018d 0x24dc68cc36509d9 0x2a1a49bc10119ae 0x335c36184ed066e)))))) (q (q (q (q (q (w 0x227c45388b309ca 0x229e3d38568913f 0x2d6a01cc039026d 0xb0415d8f0b19e2) (w 0x22ce1af83f68577 0xfd266bc4e5150d 0x2f2a678c5690f8a 0x21ac3854bcb8976)) (q (w 0x2a9e1a38aa69a37 0x23d45138703150d 0x15b268ec2eb09ca 0x34964c68d239416) (w 0x2ea2693c2570469 0x2c947d74d2987c2 0xa9455f4bc7978e 0x293c46888890b56))) (q (q (w 0x29343fd4d2b8112 0x340328880949b 0xdca440c02501c6 0x27c418a828303ae) (w 0x16ac442887d04aa 0x220408d8d2b023e 0xccc04488db017e 0x28c46582a5004a)) (q (w 0x234444481a901c6 0x7fc70b40bf87be 0x153400d842b04aa 0x10cc21382810506) (w 0x21f43fa89f1062a 0xa942b585ab110a 0x234444484dd0352 0x3f446a85f107be)))) (q (q (q (w 0x2fc4f588cb0112 0x28c256800d00ca 0x22d200dc0e3004a 0xa940ce80bf8056) (w 0x28c08d88891196 0x23440718025149e 0x4f47c6402587be 0x130a051c00d1d9a)) (q (w 0x1fd4213819d8832 0x137446a81d78ad6 0x1b4c283437381fa 0x12fc24086f91702) (w 0x1fd421384190132 0x10ae46a84dd0ad6 0xe04215801b03ad 0x3f446c815f11c6))) (q (q (w 0x3b3408788d509ba 0x941b941d781c6 0x961f188cf03ae 0x28c0ebccd30865) (w 0x137407e80251392 0x75a012c8d501c6 0x75e46a88e30a9e 0x183c2198a010de1)) (q (w 0x4f467688e31852 0x3f44e4811b0146 0xf7c46880e309ba 0x25ea012c02511aa) (w 0x15ac3fa84270832 0x23540128ecd07ce 0x14b2012c0fd09ba 0x65429987bb10d6))))) (q (q (q (q (w 0x28e2ea85830bb6 0x15842ea858313f5 0x175208dc8df0b76 0x10ae39e83738106) (w 0x28c4718c290235 0xf7c46883e3119e 0xd3446d8d310226 0x38c3cb800d0856)) (q (w 0x6c26140a3804a 0x9405188d90a76 0x1e5c006853b133e 0x1a3a00dc0e3004a) (w 0x1efc47b40258c1e 0x1a40c540a39206 0x2a0c2d4411b80be 0x10ce0d787dc8857))) (q (q (w 0x6c07187c10239 0x2a9c1a388f68037 0x141e0d8818a868f 0x241a378cd43195d) (w 0x265400647c19b7e 0x38e00d853b01c6 0x31423eecd431171 0x46c4d548818c1e)) (q (w 0x39d420b411b832a 0x131423b805f132b 0x25543df44778132 0x25ea262c8df11a2) (w 0x267e00d80e30a76 0x38c4cf80a10985 0x219200dc01b0a76 0x24e447e893d0552)))) (q (q (q (w 0x1e34477893b112a 0x5fa071c5690e7e 0x6c29e417f89b6 0x141c4b98188912b) (w 0x17fa477c1b107be 0x236c2b5881f15a2 0x232c1ef89e90bbe 0x77452c493987ba)) (q (w 0x1cec46d88cd119e 0xf7449c89738ad6 0x10645bc88cb07be 0x1b7c5078ee09273) (w 0x624290812b01ea 0x3f449c4521831e 0x47444a801b07c2 0x233a44ac3df000e))) (q (q (w 0x1fa4248493991ea 0x36d44cfc5a911a6 0x14f420c89cb1393 0x50401e88931403) (w 0x34dc4e381d10a16 0x141c1ea83d7003e 0x105403d8a310312 0x272a283c1b10822)) (q (w 0xf7c29d860b12e6 0x232a29dca0101fa 0x16420c82951392 0x13cc477853d00ba) (w 0x47428384170a76 0x1c08c8c5d112a 0x3e3c69c889307be 0xf410e820f042a)))))))) (q (q (q (q (q (q (q (w 0x46409888950086 0xcc2021c3df000e 0x1664a983090db6 0xb6a02ec50b003d) (w 0x62403c807307c2 0x4c40218f87177a 0xf7c00381190362 0x50456289c68087)) (q (w 0x1c08c81b10086 0x30bc4b9404387be 0xf7c00f83dd0a0f 0x342c58a88e88a77) (w 0x17aa477c8cb0bde 0xf744778c8901be 0x127c20b853b090a 0x29c0c78db500da))) (q (q (w 0x1e41308f731196 0x102414b83df056e 0x317429040df8362 0x3e0455083dd00be) (w 0x23ba02fc1b107be 0xf7c003847b10c6 0x14860c1857c856f 0x63c61b892f08b9)) (q (w 0x17c1ee82b70a42 0x85c14b80f70256 0x102407a81d1057a 0x63a02fc1b1025a) (w 0x105a15bc07b1efa 0x8841ee82b70a0e 0xf7c2b4878d0502 0xa0a283c1b101fa)))) (q (q (q (w 0x1fa43c68491123a 0x106421a85a90ad2 0x1ec449841708ba 0x141c00f818f0bae) (w 0x232c0538db500be 0x7445e28217057a 0x3f4204829701be 0x4b444a81b1023a)) (q (w 0x10c07b80f50256 0x17e1ef80070232 0x233406fc7dd11b5 0x232c6da83df08bb) (w 0x141c21a862e8a0f 0x121c4694507977a 0x1b422f85a90fd2 0x232c6da80a70492))) (q (q (w 0x10644e442499126 0x1b425586511326 0x232c6e7824908fa 0x233406f8893014e) (w 0x36d42eb8507082e 0xf5c0d883df1196 0x4741f083cf177a 0x46407b812b112a)) (q (w 0x6040c283df000e 0x2d1a06fc04300be 0x2ef40c080df059e 0x464021812b00be) (w 0x3d5a021c3df000e 0x17e4658db51a86 0x208206fc5690f1a 0x233449c88d7171a))))) (q (q (q (q (w 0xebc0bc8a910bae 0x5640a181b107be 0x22e446d417982ae 0x182c20c899e8303) (w 0x224c1ef88cd0302 0x102414b88cb1b6a 0x5040bb85d7030b 0x85410b82bd0416)) (q (w 0x6c41c48bc50812 0x143417588ce8417 0x4b40c88249803e 0x55c0ac80fd06a6) (w 0x6442ed81848323 0x7d40d882db1f06 0x6161ef820b000e 0xd4c096824902c5))) (q (q (w 0xf840c2419181fa 0x5e40d881910812 0x2254021815902ae 0xf7c003811d0232) (w 0x37a0c2c3df119a 0x12ac20b8c2f17da 0x5dc07b81d10302 0x61432281411062)) (q (w 0x10247c1829700b6 0x232c6da88cd0322 0x1a410583e10362 0x55c44a8179023a) (w 0x1c08c804302b2 0x100406040df87be 0xa5c5cb40c18262 0x129462e865b0c1e)))) (q (q (q (w 0xcc428f84170db6 0xfc0b1801f0612 0x3dcc0e880c301ea 0x6c406f80c10812) (w 0x5e4105805b00c2 0x1a40ac815700ce 0x47408c88950086 0x1bf2021c3df000e)) (q (w 0xb4434d40698c66 0x2cf428e81408183 0x1e2446d40df882e 0x11f432d8221119a) (w 0x25cc5d941778ce6 0x2af46da81770bd6 0x18a431a821d01be 0xf7418180690182))) (q (q (w 0xf7c0e6838905a2 0x3061f088cb0362 0x37e00386451061 0x5de00380471061) (w 0x116429e805900b9 0x104420980850282 0x3d406f86fd02ee 0xf7416a82cb03a2)) (q (w 0x2ef40d883df1f0e 0x5640c888cc80b3 0x271c1ee80790312 0x3045de8059025a) (w 0x4640d888950086 0x3f41ef8007023a 0x62202cc8e50087 0x26f41398ee10ae6)))))) (q (q (q (q (q (w 0x1a6202ec5a50d32 0x2ab402e407984e6 0x1e40c4819302ce 0x271c1eb83dd0e1e) (w 0x10c07e83df00b2 0xe3409681b106a6 0x2a1202ec383148a 0x24dc46640798596)) (q (w 0x11e460e40c1913e 0x125c50f40df882a 0x30613280c08233 0x220c1628bbb1489) (w 0x2ea2096c67310de 0x73c65083e10bda 0x10241c680f882cf 0x29140e883d70102))) (q (q (w 0x2534339841502ce 0x19cc2088aab025a 0x1e43398ae2825b 0x128c65d4079825a) (w 0x19cc1238e8f0cb6 0xf540e7867312be 0x2f8c06088d482cf 0x1a6416281668183)) (q (w 0x59e33983dd00f2 0x1962060c4150181 0x62406086011896 0x73c1ef8383064e) (w 0x10c790417787aa 0x180412380c10016 0x127c0bb8ba90cb6 0x1a4c0b385a7094e)))) (q (q (q (w 0x73c34c82c516de 0x27741ee83df00f2 0xa2a03cc673025a 0x1e45748625155e) (w 0x32c203cc415025a 0x232c6be80c19b6a 0x127c6a3412d8bde 0x4b44a884c10946)) (q (w 0xf7c00680f316ba 0x2572079c3d50bde 0x2354127826512da 0xf7c0118441005a) (w 0x3d408c412d8832 0x142457d8c590312 0x17bc20a841112a2 0x1ee03d800b07aa))) (q (q (w 0x8842858159056d 0x36d402182810a82 0x2c4658415014e 0x1ec6be85690f1a) (w 0x17bc0fc812d01e6 0xf7c4ee81d107aa 0x130c502856880f7 0x1ec30681d31986)) (q (w 0x33241ef85ef1196 0x1e41ef85ef187e 0xb5416882c5052e 0x28f4060407b8596) (w 0x16c4858b5d001a 0x29e4658193031a 0x29c19783211ba9 0x75c46c40a7852e))))) (q (q (q (q (w 0x254c50f40c192da 0x125c77084dd0182 0x58a079c0f50642 0x22a407286b70aee) (w 0x3cc0c9818d0662 0x11c418811881cb 0x63445485771e22 0x394358832f0326)) (q (w 0x104405386930c02 0x27741ef840103a2 0xb5416882c500f2 0x1ee03d83dd0596) (w 0x36d4053cccf0981 0x15a43c688e90112 0x338a072c8cb187e 0x129c4c18ddd0ae6))) (q (q (w 0x1a4431d807b0b4e 0x10542088b6701ca 0xb1416a82d1052e 0xf5465083dd00f2) (w 0x2e3c65840e587be 0xb1446582d5052e 0x17ac30083dd00f2 0x256c50f40f380f2)) (q (w 0x1ec254819301ea 0x30208cc3d513ba 0x13747c0819301ea 0x1ec08c8c870952) (w 0x17ac079840115e2 0x1e41ea83df13ba 0xef203dc0e51942 0x51442c87270772)))) (q (q (q (w 0x76c66282eb028e 0x4043f240c183aa 0x21f428b8e5e81cb 0x3ce56c8d25151a) (w 0x124208cc1050749 0x183c798412d976a 0x24940e984190bee 0x22741b280e51052)) (q (w 0x16a43fc85690f4e 0x23445f883f882cf 0x23547c6816682ef 0x2e6437941678dc2) (w 0x5540c641799c32 0x9546904181986e 0x245c63681d0830b 0x1b04621419192ea))) (q (q (w 0x3c20fcca870a1a 0x157c44e40f189ea 0x23644c289d28417 0xa641878736843b) (w 0x12e42868a8d06d6 0x69e0d3835d03de 0x1c9a0ccc19910d1 0x335a0f7c0930122)) (q (w 0x3752124c30f0632 0x217447142658d82 0xa2e2a8823084e7 0x17142c2844d153d) (w 0x27cc10c813a857b 0x32e20d9c0ef0366 0x1d041fc83f70406 0x20ac30f42198f8a))))))) (q (q (q (q (q (q (w 0xb6e58a89ac85a3 0xe72187c10d0a81 0x13e420b4327875e 0x37e61b857b01be) (w 0x21a2037c03100dd 0x13745ea432f8b1e 0x3921decd7d0663 0x1f473a40e583ba)) (q (w 0x2fd21e7c09f035e 0xf9412644a38a02 0x10e0058042849b 0x1e1a253c0611d09) (w 0x222446788b5054a 0x12a6465897911a2 0x222446782a50e95 0x23441f188cb0973))) (q (q (w 0x28425485a3149a 0x2c0038e870982 0x12042be83e307be 0x12a6218897a8143) (w 0x1302050c4a70141 0xa947ab44f58112 0x141e46588d11112 0x145e04480991631)) (q (w 0x22d228ec4f71175 0x2362290c8d1143a 0x237c2d489d115fa 0x157e4c2873e8a77) (w 0x36a410886f5140d 0x238a2b9c8d50832 0x237c44488db14fe 0x350c4c2896a8b1f)))) (q (q (q (w 0x23f22e2c8df11ba 0xdee1bd88c1193e 0x8443fb8a370b1d 0x238c46588d90a9e) (w 0x17dc165869a8bef 0x125c09f838d138e 0x23540ca86a1149a 0x36a420c80a1023a)) (q (w 0x111c00584dd08b2 0xb2e7428099000e 0x3ee0ca80fb1f5d 0x3ec40082cb0b01) (w 0x1204223841308b2 0x2c08e81950132 0x17cc74280a1000e 0xb2e0ca880081f7))) (q (q (w 0x12a635084a91549 0x30322fbc4810afa 0x3ec2fb8fa51966 0x3ee74280990902) (w 0x3e942be873d186d 0x120407d8e850132 0x17642d18bc681f7 0x3a1404c819501f6)) (q (w 0x1766240857c81f7 0x224254809908b9 0x28435088cb1d0a 0xcac458445d8bb2) (w 0x70c1f48a49075a 0x28b44ba86b7080a 0x115c22e8b850d36 0x120428485db0be6))))) (q (q (q (q (w 0x168c03180990d42 0x17642d0859f154a 0x284003800b023a 0x2aa424085811d0a) (w 0x47624085d9154a 0x14ec49385af0511 0x15a43c687c51532 0x5fc44442899196)) (q (w 0xf74071851706f6 0x3a1404c80890512 0x15a43c6811d01f6 0x17b4516853310d6) (w 0x120455086a11196 0xa5c43740e38142 0x5fe2b4878d11d2 0x73c1348b210759))) (q (q (w 0x2aac4378cdb05ae 0x1294071817f07ba 0x17cc2178c0d082e 0x160c1a685ed145a) (w 0x1a8446580a10afa 0x3a1403180990112 0x160427884811542 0x2fa422340e38902)) (q (w 0x238c25e8661173a 0x153c4c284d518d2 0x225c39f886b0a9a 0x1c46c88890a66) (w 0x47407d8e850132 0x38c0058bfb11aa 0x3ee240857d0b06 0x17fc41187f90ae5)))) (q (q (q (w 0x236c0ee84bd0832 0x1ac446588cd11b2 0x3ec5168c9b0bbe 0x38c2c08bfb09ba) (w 0x1c7428063023a 0x1a8405084810016 0x236459188b4800f 0x1e25380068143)) (q (w 0x38e00389450019 0x3aa07dcf810af5 0x2ff451440eb85c2 0x3f45598a28823b) (w 0x5fe4a985b10832 0xa263398597142d 0x14bc2e8867b1639 0x3e342dd42d78206))) (q (q (w 0x249457787b886f7 0x1eec4718f8d1852 0x11a4117442f8a66 0xe74029839e845f) (w 0x117674180e2873f 0x502234ce790019 0x30dc2bf4481871e 0x345a253c41302aa)) (q (w 0x37dc6e48f63032a 0x3202254c5c30ff6 0x3b6a284cb5b14c6 0x33c438d84c70d9e) (w 0x162445e8537076e 0x129c46788d711a2 0xd4c27684fb07ca 0x7ec31f8683043e)))))) (q (q (q (q (q (w 0x3dc24088e30a9e 0x3d8c1608dc9007a 0x27c4698df7032a 0x87e46a85c30ff6) (w 0x87a253c0f70281 0xf4253820d0436 0x170c3fd8dc91ec6 0x13b4277420d832a)) (q (w 0x16a43f487f912aa 0x32210dc54f117a 0x3d8c2e187fb007a 0xf6210fc2c1032a) (w 0x72c0e6818107ca 0x122410641cd8826 0x27c04b8df7039a 0x372401e8abd01ee))) (q (q (w 0x6547b187fb0582 0x3d1a0e6c21f0b86 0x27cc09c8df70222 0x3d8c01e80f7039a) (w 0x170c3fd82c11b92 0xf455e8ab7032a 0xb043fd8f631b92 0xe720e6c5c3032a)) (q (w 0x1cec3a08dfb07de 0x836175856b0ad2 0x16a210fc5c7144d 0x399a160c423114a) (w 0xfec580831508aa 0xf663dd880b07f2 0x2d6a1f2c5f50d55 0x22ca194cf0b0652)))) (q (q (q (w 0x1cfa209ca8b138a 0x1fa426384870926 0x162438944878b52 0x44401b824e8927) (w 0x129e3e388e2849f 0x2332254c2c70951 0x3b8228bc3df1a32 0x27d229dcf810b66)) (q (w 0x14ec5c6882f17d6 0x249440586c10c1e 0x170c24b853317be 0x238c4b2851706ca) (w 0x2a5a28bc3df119a 0x237a29dc4ff02aa 0x24942dd860f17d6 0x192434288ae8ae7))) (q (q (w 0x74c6c88dcb0456 0x32646c988df0bbe 0x20cc30788db17d6 0x16ac49285730f4e) (w 0x125c1ef88cd0ad2 0xd941ee89cb119e 0x233428b88e312ca 0x293a28bc5c307be)) (q (w 0x15fe0638af518e6 0x165e0ee834d11b5 0x15fc2cb88a71b21 0x2c2403e82c91396) (w 0xf7c46683530716 0xd022bfc195092e 0x4861758d910242 0x165e2cb85690f4e))))) (q (q (q (q (w 0xebc2cfcb8d18c5 0x102429d84750cb6 0x22e439c829711ba 0x1dc0448a4f048e) (w 0x236c13b8f73160e 0x15a43c6853310d6 0x744369889a848f 0x11d665086f90dfa)) (q (w 0x2ee05d86d51dc1 0x364c46d81dd048d 0xb3c0658d49041e 0x293c28080bb03a2) (w 0x165c23a807f160e 0x233c2bf8f731396 0x65424b819b07ba 0x145c2e183df119a))) (q (q (w 0x183c7b484908177 0x83e2d48c510fd2 0xa5c0e888811591 0x74c107424791be) (w 0x22e43c688db0506 0x27d4123869f0ad2 0x10244ad829711be 0xf7c4668bbd03a2)) (q (w 0x66c4e580bb11a6 0x145c58481950b86 0x1e9c0ee8120848f 0x23346e7856911b6) (w 0x1a14384453b87be 0x1bdc62286c111be 0x36c42ef85fb0c1e 0x1e2439c822111ba)))) (q (q (q (w 0x1e34299886b1172 0x7742b5881f0ad2 0x1bdc3608ad88aff 0x2ba43168dcb11be) (w 0x31c044857f11b6 0x170c24b807f032a 0xebc29d84750336 0x2c2412382cf0812)) (q (w 0xf7446783df119a 0x145c2e184971396 0x32447c44247832a 0x3844ed85eb1812) (w 0x3e64d480f9003e 0x77446d8c4115e9 0x15a407e87a70242 0x3dcc1a980f91982))) (q (q (w 0x72c1eb807d0592 0xf844e58247039e 0x125c0cd83dd119e 0x23340ca85170176) (w 0x102205dc5c307be 0x227207cc2cf0716 0x8a453240bb8176 0x2efc346419b8446)) (q (w 0x6dc05d88d8848f 0x2ec7578d0e8177 0x2ec70184968177 0xb3e021800c8177) (w 0xe245f98059027d 0xe2e0ca80bb007a 0x10240b181330191 0x145e014800c88eb))))))))) (q (q (q (q (q (q (q (q (w 0x2ef229dcc01031d 0xe2c0e8457f8716 0x6542bf84090706 0x145c64745978176) (w 0x32a28bc00d006e 0x145c0ac81890266 0x102405d859700fa 0x60228bc1950afe)) (q (w 0x145c08680ef1c26 0x6060ca80bb0afe 0x74403e88ab1c15 0x31228bc10d01de) (w 0x105c03f8e4917c2 0x15042a28b430a32 0x60c06540c582c6 0x11d45f0853a8a33))) (q (q (w 0x145c06281330a32 0x145c02c84090706 0x2ec70184090706 0x2ef40c0838b032a) (w 0x2c7a062c3dd0716 0x43409d41338222 0x10c09d418181ea 0x3d40998181001a)) (q (w 0x65405d81d10706 0x10e06282c90716 0x23943308a4300e9 0x172c2e3887f0262) (w 0x26f429b86ed126a 0xd4c0ca8ee10d82 0x14cc435885b1016 0x31655a8dfa80eb)))) (q (q (q (w 0x14da03ac34300e9 0x5fc46b41338b8e 0xf243e3417f8c9e 0x5fa0c0c5990e2e) (w 0x34946e588db03ba 0x5fe2cc81810782 0x77408e80fd067d 0x22d41a9817e823b)) (q (w 0xe3447183df119a 0xf8446582c90812 0x7440ca83dd119e 0x236402180bb178a) (w 0x151c34a41819c06 0x1984360897d00ea 0x327c38580e11f02 0x14cc327886b11ae))) (q (q (w 0x237c2cc83c11996 0x238c1ee88cf0302 0x10241c688d9116a 0x6545e281d10592) (w 0x10c70180bb07be 0x1aaa0c0c3fd00eb 0x238c535898b139e 0x180463a853c8593)) (q (w 0x17b41648c5d0df2 0x216446e86570bbe 0x16c2164c2eb1396 0x1b047708a91021a) (w 0x21ac46b870b1f02 0xd0e1d785330c9e 0x9c446785990592 0xf7c46683cd04c6))))) (q (q (q (q (w 0x236403a83af0176 0x60402188b51c06 0x10c1ee83da8303 0x1c3203ac18100ea) (w 0x24b434c86611a46 0x1c4a0c0cee11f02 0x236445a88e30b32 0x1be40c086990cc2)) (q (w 0x10c1d7832d063e 0xe0c16a84091c06 0x60603a81950176 0x238c2cc8ccb0685) (w 0xf7c46c88b5119e 0xcb437c8e030176 0xe0c02181950812 0x2efa164c0bb00ea))) (q (q (w 0x5fc024836309ae 0x1c3438588db0d9a 0x3494665886b1b96 0x16641e088e30a66) (w 0x1b042998d1a8093 0xf042cc80490df2 0xe0c18583df119a 0x233c70188d90176)) (q (w 0xa5c16188cb116a 0x60446f80750592 0x267446d40438086 0x10e1ee80428093) (w 0x1d67568ebd0d55 0x3343558309108d 0x1cbc40c87270bc6 0x7540ed8eb30e6e)))) (q (q (q (w 0xa0c11482231b96 0x1e344268281135a 0x233c46d85690ad6 0x5fe18588cd1172) (w 0x32740c0c10d059d 0x36d407a83830276 0x232c1ee817f1196 0x102414b80f507be)) (q (w 0x380c0218fa507aa 0xf840ca80bb0706 0x271c01c81d082ff 0x60405d40398222) (w 0x60670180431f4a 0x3c42161c8111f49 0x85420442c987ba 0x14fa09bc389026e))) (q (q (w 0x39c09b89f30fe6 0x16c1648181001a 0x2ec0ca818d0326 0x16e70180431f4a) (w 0x2ef409bc3890275 0x16c1eb80390302 0x5fc70180431f4a 0x3e9202dc1950176)) (q (w 0xb0c09d421593be 0x6541eb80390302 0x380c0218fa50176 0x291c20b42c382fe) (w 0x20409c803b0046 0x64c10a81110072 0x65402d82c3031a 0x380c0218fa50176)))))) (q (q (q (q (q (w 0x4446ef403b82fe 0x20622c854480b7 0x30dc02d81810272 0x10c7d280bb032a) (w 0x11a10ac03b1c06 0x2ec0ca8081026e 0x65409c81810086 0x622023c0bb0302)) (q (w 0xf5c10a826b0592 0x3e940ca817f0072 0x2ec0238e030086 0x216c6098a0c8103) (w 0x1b0c1a988df0a66 0xec10a817b003e 0x10241c688e30222 0x11c01c83d70102))) (q (q (w 0x2ec0ca8fa502fe 0x1b0c1208e030086 0xe34471817b003e 0xf5c040840906a6) (w 0x160c10a80470072 0x3e9405d81950076 0xe60bf8e030086 0x2914120813311b1)) (q (w 0x2e3201dce0302fe 0xf741818ee11f02 0x2ec01c80ef07be 0x5fc70180431f4a) (w 0x151433c8d7a808f 0xe2402e81d112fa 0x198438683af0812 0x14cc4358bb30d32)))) (q (q (q (w 0x29141ee830301ee 0xe407783df032a 0x380c0218fa50176 0x1b0c02386e102fe) (w 0x3dc36f803b008f 0x10c7d280bb0072 0xee0bf86e11c06 0xe407b86df008d)) (q (w 0x3e940bf86e10176 0x1baa023ce030086 0x1c242e3866116e2 0x216c43580470e16) (w 0xd4c20483af0a66 0x6540bf8a450076 0x102201dce0311b2 0x238c1c6806919fa))) (q (q (w 0x5fc0ca8a450076 0x380c0218fa50176 0x151401186448077 0xe3462e8059027e) (w 0x2ec01c80ef032a 0xe670180431f4a 0x11e05d81110301 0x1664498db501d1)) (q (w 0x1fa402c834d0b1d 0x106429985a9107e 0xec02380390a8a 0x380c02183e11196) (w 0x23f201cce0311b2 0x42201dc93b05b6 0x296a021c0050e9a 0x1f420b81d1086e))))) (q (q (q (q (w 0xa4061404780fe 0x1fea014c195006e 0x65401480598bb6 0x176c4fc40298072) (w 0xe40ca802900bb 0x1760ca805c8053 0x60c02d40818072 0x11a02dc5dd1a6e)) (q (w 0x93c09f813901ee 0x44402d87fb006e 0xe40ca80290102 0xa42ed89aa8053) (w 0x2322014c039032a 0x2952023c9f9036e 0x56446e818f075e 0x26ac0ca80731c02))) (q (q (w 0x5542bc405b8ff6 0x37fc00640bb89fe 0xe44d580290176 0x236c3138bee8177) (w 0x22414b828d1172 0x12a406180cb1196 0xa40068073032a 0x1fec4fc803f1356)) (q (w 0x2a22074c3330072 0xa5c248868f0832 0x133406180cb0112 0x20fc3f480e911be) (w 0x65446c85330b52 0x26ac014800d00e6 0x234c3fd89f9007e 0xec46540e98072)))) (q (q (q (w 0x25c14b865b06e2 0x9841368d050112 0x10d41c080c30196 0x31dc2a2813f03a2) (w 0x3a4466811303ee 0x30dc01f8073032a 0x2ec00387fb13f2 0xe44d58029001a)) (q (w 0x3bc5a18c368077 0x27e405d803b021a 0xee01c87fb1356 0x10cc0c780f519b1) (w 0x3c6c4ca409780e6 0x654039806508f6 0xe43fd89ab13f2 0x30dc01f89f28177))) (q (q (w 0x63418f826e81d3 0x3bc27f8bf501d2 0xa40ca80bb001a 0xe43fd89ab13f2) (w 0xe44d5803b13be 0x2ee165803b8052 0xec05d80390c55 0x2ee15387188077)) (q (w 0x238c46f8a5511b9 0x4267d988f481d3 0x44647a83ef1981 0x2342099c4f30a79) (w 0x65402c41378072 0x27c465417b8072 0x60612688ca82ff 0x31c519807f082d))))))) (q (q (q (q (q (q (w 0x6540358287001a 0x27c01c89ab0052 0x1dc006406b82f6 0x10e44f484170a02) (w 0x198432b88dd0bc2 0x1ac14a82970d16 0x2d2c0e985df07ce 0x93446f86111452)) (q (w 0xa404f84c30832 0x15ac40f8533107e 0x380c46d88e302f6 0x60e0af88d880d7) (w 0x1ac01c802907d2 0x32035ce0311c6 0x1ac01f8a0313e6 0xe40ca8e031356))) (q (q (w 0x5ec023817b0052 0x14e448740478072 0x35ba035c6c30926 0x2db423e800d1832) (w 0xd4c03586610caa 0xa40ca86111d42 0x235c4d585ed0102 0x236c01d853310b6)) (q (w 0x380c47186c3008e 0x2f9c555406b8072 0x1c241db890e82f7 0x237a10ac6c30926) (w 0x19842f6806b02f6 0x11c299886b042a 0x233c01d88d711c6 0x2332035c0391c06)))) (q (q (q (w 0xbac0bdc8cb07ce 0x17844b786ab0456 0x1145368a8f11ba 0x1ac01c88e30d86) (w 0x235c02388d311b6 0x2f0a035c8cf0076 0x2f8404b4215821a 0x1164120c0cb0186)) (q (w 0x654126c545088a 0x34039803b003e 0xa40238081042a 0xe43fd806b12f2) (w 0x22445c88ca849f 0x32c06182970572 0x98603980f50256 0x235c26e8b8d01b1))) (q (q (w 0x2f84061803f167a 0x2334130818b0286 0x34039824f0226 0xa40ca87fb11b6) (w 0xec00f803912f2 0x11c040806b042a 0x11c035801f0bba 0x241a023c03b032a)) (q (w 0x11c455d88df0d82 0x237401e803f03a2 0x65404c898f1406 0x160c3fd89ab13f2) (w 0x1ac10a800c80d7 0x27e4014801f1746 0x20601c81950bb6 0x28cc09d8eef16a5))))) (q (q (q (q (w 0x3bda04cc10d01de 0x1ac03b8cd50db2 0x378404c800d131e 0x26ac0148c710246) (w 0x6542ed89f90ff6 0x2332035c0810072 0x3f408983531982 0x27cc1788a410dfa)) (q (w 0x5cc38e803f17c6 0x26ac014808100d6 0x6542ed89f90ff6 0xc7437e406b8072) (w 0x233466083531702 0xa452080fd0226 0x15045a1850480ef 0x1dc08680ef1466))) (q (q (w 0xe44fc87fb1356 0x105c0738f1480ef 0x4340778a330a82 0x146c20c8da68103) (w 0x336204cc5410a8a 0x4ac37c8163065a 0x15ac40f80990262 0x280c06388dd0bc2)) (q (w 0x345268073131e 0xa403b8c710102 0x27e446d87fb1356 0x6542ed88cf00d6) (w 0x1de01d80470072 0x9b407b8f5b082d 0x25c0e8819301ba 0x31c01e803f19b2)))) (q (q (q (w 0x3452680731406 0x1fec4d589f9032a 0x33645f080c6812f 0x26603981630866) (w 0x65408982611199 0x25c0398099049a 0x1dc5d18215001a 0x26ac01d802900d6)) (q (w 0x27e446d88cf0ff6 0x11c01c81950bb6 0x1ae0398240808f 0x237432c86011955) (w 0x2ac1f3839315b6 0x74466c8263018e 0x13740738189064a 0x15042a2813b007a))) (q (q (w 0x11c014819513e6 0x235c077810d0016 0x7c01c88d30076 0x1fc252849f069a) (w 0x11c519803b082e 0x6545a180810b06 0x27ca03bc0ef021a 0x1fec0d985450fe6)) (q (w 0xa401c819500ee 0x1de01c8979021a 0x1b2c15382ad0ef5 0x3494628874304ae) (w 0x2334175871b0b6e 0x160c629860f0c06 0x315446f89f5076e 0xedc46c87c711c6)))))) (q (q (q (q (q (w 0x3402588d7119e 0x7c2c1802900ee 0x380c023803b069a 0x222a040c03911a2) (w 0x3dc28540978702 0xebc07e81930a82 0x2ae0ca88f50222 0x142c035812b0a81)) (q (w 0x2ac0a1843301ee 0x65404b88cd026e 0x3403988cf0076 0x1fec4d5802900ee) (w 0x11c01c8e030102 0x52c00b8042812f 0xd7c05589b91bf6 0x149c466813705d6))) (q (q (w 0x1cc02588cf023e 0x26ac0148077001a 0x15a43d380810ff6 0xe4701803b11ae) (w 0x58c19280988087 0x150428580f70276 0x26ac01d81950226 0x1dc701800d0ff6)) (q (w 0x12e04080390052 0x12c04b804311c5 0x12e3fe81328087 0x1ecc04bc2c71195) (w 0x105c25586611f22 0xcb4192813b0096 0x9a446e81d108ca 0x31c64d803d007e)))) (q (q (q (w 0x2f8403383af0186 0x62c08d81630286 0xec46b88cf032a 0x1cc023834d11a6) (w 0x26ac0148077001a 0x20401c8e030ff6 0x4ac03540438086 0x1dc006803b032a)) (q (w 0x10c04087fb0052 0x12e01c8e031356 0xf40658213027d 0x9c41bf80c680cf) (w 0x105c03381d119b2 0x6540258545086a 0x1dc0068073008e 0x3d404087fb0052))) (q (q (w 0x380c4d5804301ee 0x9b478c40478072 0xf401f81d1082e 0x2f945f080c3018e) (w 0x10c07a80f7008e 0x1fec00680730102 0xe40ca8e031356 0x17403b803b0052)) (q (w 0x194793403b8072 0xc3c61b800d007e 0x56c7c080fb1542 0x26ac4fc8029032a) (w 0x10e01d80390ff6 0x263c039801f031d 0x11e01d819502ae 0x26d40a980ef0945))))) (q (q (q (q (w 0x27e401d8029001a 0x30a025c0391356 0x19a035c7fb032a 0x326c033c8db04c2) (w 0x1cc0ca806b00ca 0x7c5ca83e3119a 0xf440e8803d131e 0x27e4021804707a6)) (q (w 0x91401c89ab0ff6 0x236a023c03b0096 0x105c45c899b086a 0x32c2558297042e) (w 0x232c1f188cd032a 0x2e5407b8089161a 0xf4c1e881d1007a 0x1b4526801f17ca))) (q (q (w 0x55c021800b0052 0xec4d5804b00e6 0x19f401c87fb13f2 0x7c5f283d3008e) (w 0x2c014806d149a 0x12c03981570086 0xe44d5803b0ff6 0x11c16980ca808f)) (q (w 0xf4c1e881d1007a 0x1b4526801f17ca 0x10c4fc8029032a 0x1cc01d81570016) (w 0xe43fd89ab0096 0x3d41e88188808f 0x1b601e80c280d7 0x1ac11d806303a2)))) (q (q (q (w 0x12c0ab87fb00e6 0xec01c89f91356 0x268423b4077832a 0x62415b801f01ee) (w 0x1b40e883d3031e 0x1ac03b804700ca 0x10c025815700e6 0x26ac4fc803b032a)) (q (w 0xeb2021c0390ff6 0x12e1f18047860a 0x2d1400681570476 0x6540e7807d07a6) (w 0x26ac4fc803b0052 0x19602180390ff6 0x65401d806b0095 0x1b61698abc8097))) (q (q (w 0x2e243308d230e11 0x1de3618a5511ba 0x10c03b8acd11c5 0x27e401e806d11be) (w 0x26ac3fd806503a2 0x31da036c039032a 0x1b7403640778226 0x2e52036c043082a)) (q (w 0x27e443a86dd01ee 0x160c253407d9356 0xf40ca8b950902 0x19a040c7fb13f2) (w 0x3dc20b88cd086a 0xebc03680770102 0x2c03281d10096 0x55c03587fb0086)))))))) (q (q (q (q (q (q (w 0x65401d89f91356 0x162449f40678072 0x16c3e388d7185e 0x237c02186e10d86) (w 0x18dc37d405b8072 0x216c02d88e3071e 0x105c03380410a66 0x1f404080f70656)) (q (w 0x12c1d7807700da 0x74400580430ff6 0x27e44d5815700d6 0x1940ca803b0072) (w 0x10403180c28083 0x55c03581d1007a 0x26ac4fc803b032a 0x10603280390ff6))) (q (q (w 0x1ac0e8803d0271 0x340a9810d01de 0xec01481950082 0xe43fd89ab13f2) (w 0xbdc078404180ca 0x2d0c01e841703a2 0x27cc0a9810d01de 0x104039807f001a)) (q (w 0x27e44d587fb00ca 0xec0148039032a 0xe642086ec8053 0x1bf2014ce030051) (w 0xc7c0c4403b86a6 0x172412c870c8083 0x1f3c6e2868b0392 0x10e3668c2d1a26)))) (q (q (q (w 0x135c4f186ff1b89 0xd8c1ac86eb0086 0x2494505883f10b6 0x10e2a7856d0a66) (w 0x1eac1df866f081d 0x1c2a025c3750f52 0x12e0258315062e 0x2c741d2844b0461)) (q (w 0x2c7202dc595057e 0x2bb449240638e6a 0x5c4545406586ca 0x1d443d8812702da) (w 0x19e6fd87a50f3e 0x4e00980150471 0x1ae02980550269 0x2daa036c20313ad))) (q (q (w 0xedc63340778bbe 0x20617086a680fb 0x2660ee8eed0682 0x225c29b87031519) (w 0x13dc65140ab86de 0x234c52f88d68187 0x2ba2065c8d511b6 0x1fb42e940dd852e)) (q (w 0x1f9c33d85910992 0x16ac44b87290fea 0x2e2c77740e78ad6 0x4361f68c5681e3) (w 0x205c3e78f4b117d 0x15b45368f410bc6 0x44e1c38f208223 0x341a08dc4d70e51))))) (q (q (q (q (w 0x119a091c8e312aa 0x4345e741278a2a 0x1ec429987bb0e96 0x4ae439810d8ada) (w 0x10a079c3b701e5 0xedc69241318c22 0x1ab2099c8d1171a 0xb1c34c4137971a)) (q (w 0x55e1db831a8273 0x306a0b1cc31186d 0x140c17f810b02aa 0x1dbc19e416d801a) (w 0x5ce14c821882e3 0xedc3a5822b0ad2 0x63e5c885e68313 0xa0a0c9c2e10675))) (q (q (w 0x34da0d9c2851782 0xdbc0cc42138c62 0x85e1318cba8333 0x74210cc34d11a9) (w 0x2c24180b717da 0x22439c40b78bd2 0x8c630684c303a6 0x183c49589670dd5)) (q (w 0x1b0c34c8693052e 0x24ac57786ea8477 0x21dc43887c512ae 0xedc11d86610e12) (w 0x5cc3a5423b8d86 0x153c10c41738ad2 0x13341ec868e8483 0x93e07a8432849b)))) (q (q (q (w 0x98626385950621 0xd9c39b8807182d 0x6bc238426384c2 0x9b61308b1c84d3) (w 0x160c61b83471265 0x74c7dc426f88ba 0xa166598aa484e3 0x262a143c47f08ba)) (q (w 0x27ea146c583076e 0x26ac2c18c370892 0xade61b845c852b 0x11b215cc47f1966) (w 0xb9c6eb42c3806e 0x216c36186ab1a2a 0xb1e2b5884d0a66 0x14cc4f1886b176d))) (q (q (w 0x102c20685950d86 0x15ec2b78a568593 0x155c60b42cb82b2 0xb3e1308b110fa6) (w 0x105c42c84f901d5 0x62c21883af00fe 0x1e341468231031a 0x232c299856910d6)) (q (w 0x6542f783e70216 0x27e407788dd119e 0x1fec73c800d02aa 0x32075c9ab000e) (w 0x177c6ea418b8916 0x284c33486c10c92 0xe6c1a0428d844e 0xb6e04f8af285a7)))))) (q (q (q (q (q (w 0x3602178c79702bd 0x156c5db42ef85de 0x162467287d10aae 0x192217bc53310d6) (w 0x192217fc2270cd2 0xfda113c22704b6 0xc2633083038f7a 0xe5c2bd85830f8d)) (q (w 0x1b0c3b686ab09ba 0xc7e0a1856b109a 0x160c1cb88e70af5 0x50c36187130e12) (w 0x90c2288bb6864b 0x45c00642438622 0x45e64180071f02 0x13f209cc1391195))) (q (q (w 0x1172188c9ed0b06 0x16d2195cbb10b06 0x30245968e8f0e3a 0xcb67c0800b192a) (w 0x23741258d890e19 0x154c26543439a4a 0xe21a3c02911aa 0x3201cc3690d9e)) (q (w 0x336c3c142c38586 0x1b541c386f686cf 0xab615683fa86e3 0x23e21bfcce511f5) (w 0x68c2e04387982a 0x1e6c3b4844d08aa 0xab61ad82ac8347 0xe2662a875b0af5)))) (q (q (q (w 0xe2e5ad8c750a81 0x2f3c1c9c3531e15 0xf365d7857c8793 0x2b0c607851d082d) (w 0x11e4242800d03e6 0x2d3c6418b51180e 0x5642b743d18bd2 0x1bf44d2831c87ab)) (q (w 0xf66648800c87af 0x4d21edc6d30df1 0x26421f3c22b1726 0x33221f6cc550eb6) (w 0x2b2a1fdc3df0bde 0xa021fecc370862 0x66e2b4878d0336 0xa5c13c83270811))) (q (q (w 0x89e2f28226864f 0x103634c8cf91705 0x103e151829d1581 0x77414b8e3b067d) (w 0x156c08d441590ca 0x77416987888237 0xa409888d48863 0xb9c1dd88588263)) (q (w 0x118c57580d885cf 0x198c57c85890152 0x16a44028533107e 0x107639a841c8777) (w 0x115c05282c50d35 0x2b2c22e8aa51d5e 0x10ce0038e83006a 0x13f411b8b9f0bb5))))) (q (q (q (q (w 0x140c2f68b16886b 0x2a5c01a8a4f013e 0x1c3221bc00708fe 0xe645c68bab0d0e) (w 0x14cc43588b90f12 0x44769443991b6 0x237c2cf8698888b 0x1e2421c82970732)) (q (w 0xf8446584451172 0x233c46d88d7029a 0x14cc43584ad019e 0x1cdc75c4399815a) (w 0x2674036829d081e 0xd0418682eb0736 0x232c21881dd067e 0x235c46f83e1029a))) (q (q (w 0x1e9c3c688cf11b6 0x1b62b5881f0ad2 0x77438683970681 0x1a644658661171a) (w 0x1b446d83e105aa 0x14cc43585690f4e 0x10dc1cc863f119e 0x177c35e406d8286)) (q (w 0xd426e809f0d5e 0x2ee47a0430d952e 0x347c1de4399820a 0x3f41cc88d515ee) (w 0x66a1cdc2eb0be2 0x178c04a86ab062e 0x1cd439688190e8e 0xd4c0ff81db064e)))) (q (q (q (w 0x232c1cd8dfb0682 0x235c0a5814d07c2 0x17c46e582eb061a 0x1e9c1ef863f00da) (w 0x15ac42685690e82 0x50c25680ad119e 0x134067844480db 0x105c01f889c8337)) (q (w 0x13742398ad70192 0x2dfc6b684c111aa 0xd0417082eb16f6 0x1e2414b80890336) (w 0x232c11581dd10ca 0x12b405688cf07c2 0xc362f588db11ba 0xe5c17582650b6d))) (q (w 0x1e240cd834105c2 0xf84465822b03ba 0x236c2f5830d11ae 0x1e9c3c685a90ff2) (w 0x12b405688cf0ad2 0x99603688dd11b2 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1252030384833749003),(1,7342531893376476957884493351698472),(2,220453289410566),(3,14698537099),(9,517972787932028935),(13,14161666199),(14,1121523315909451977),(15,995415378846400626),(18,1657452763560935472),(20,1761313),(21,15100780697),(24,673463562802440916150704545799),(25,46524764912514075155380629188968103953),(26,129207314800782),(28,940948080690393988921551192117),(29,16712007737),(32,54710497992602620552970380),(33,36574175475930884292927521),(34,3408064),(35,465521978768795551508016021619),(36,11142869278674655764522),(37,63140763916742299490722996257324072984),(44,105563854864417),(45,1010265470147006238399377178646),(46,12886147105),(47,91282754872015458261123216),(49,29319735037954828017942534),(50,8892123343588780597273),(51,19109538921396585914690949577579896854),(52,136905372401833),(53,58830448975883),(54,39050616148498635538577587324556935195),(55,3033010250484760710086934307056586841747759118),(58,4126059831970073725397927969633190445918314540),(59,1612416774937829446),(60,8892389102153331114141),(61,596749063505067003548540313714),(62,292766415063351321),(64,6644457523),(65,132506252452040),(66,544755279439118145865691332752),(67,36573585112554983955726376),(70,85771571175457),(71,29319845682389375690997777),(75,132503030603822),(76,7261870192064704909931283600498710),(77,6494042131851751071879),(80,123155771949088),(81,72542633564303475236790304),(83,1085496168627691662),(84,13577312604388663763017),(85,4464548963384440389657),(91,4766938251050645703121184612245618),(92,297140067983800868063471370289),(93,4169446081556575084591),(94,581900130853543210723604496545),(95,15100747804),(96,34760565182894980355907613),(97,1121520566727778418),(98,93699684065904603773206583),(101,8486484176286730051672),(108,50583642456090),(109,123709890822259),(110,136905372786737),(111,581898015048859899945064489075),(112,8338914727845095194738),(113,1058466873409659014),(114,93696215596118192817561625),(115,282279648729002655303472824352),(116,1117024664687632444),(117,2609501646357944096945974919668524074465239073),(118,126034796605192810220724249),(120,9187564043222757023858),(121,36271980955053267146465312),(124,9187347846800874930321),(125,990912328974418034),(132,8043483040905179914295),(134,34760528316430630261211168),(136,1282437145588709873867428248958618970114752518),(137,9187293788211378331798),(138,85766269542459),(139,8338914727846504489074),(140,12617969311017995788295),(141,544997683828957216),(142,7261870225915882372859095769604143),(144,93695994037013331371630617),(145,74960485185548574801010775),(147,289705475539051487867500118022),(148,1630365194696343594),(149,34760786755498545720516640),(150,826971452515142071626267508750),(151,128657490829387),(152,4464621029226963197985),(153,8265123235301346336827),(154,58830449360938),(155,67707889187795459717423136),(156,132506990026798),(158,136903090692231),(164,114860719424477891580616733),(167,2139948428184489377798),(171,1116992767508570144),(174,986399381619105906),(175,1035928528602734689),(176,8117553791813754781834),(177,8892384612849234436253),(178,12986944727089064566861),(179,117657945710647),(182,66195440839381188409868402),(184,6287799533827022899667315317899304),(185,282269976215510471314218762272),(186,4464630029826598035485),(187,11806997176647462387744),(188,75264524664632364552954030),(189,442414),(190,6973661979718022447240),(191,113809185431598),(192,132505043869742),(193,1035951071879544953),(194,32038784983802034270830602),(195,36574286124867380446691360),(196,34458333755015120319537184),(197,8634067138824708964486),(199,4206335084793312657414),(200,9187564045423726747762),(201,1396214294534086694),(203,63140195989465449921024832864002646063),(204,11806461178467112427545),(205,351295615885508623),(206,13892698183),(209,65305790046646237788968471150958600268),(210,436897547668365329),(211,240187873598638334005766987798),(217,747788327911460495553596801038),(219,15100780689),(222,15533194368767754649647),(227,18943669410322057190275958781503733807),(228,222104838832168),(230,72846451466283398330064929),(235,1117010361842286614),(236,13208413748962376736809),(239,34759827421229969580310534),(242,747804643539490373091471999016),(243,1121525514999603314),(244,1080899648656629792),(246,1044936275129999447),(247,1751943688910684175),(248,1040455773166362759),(251,55315034689386229911437448),(252,9186996507748172447766),(260,9187564043226314096814),(261,12987624843754615832608),(262,34759015656392788417978390),(263,69821590910728050070388750),(264,1540279456911474758),(265,9187564044325758935197),(266,118207768846450),(267,4462669910881929874801519177597066),(268,15503843414),(269,41209962542623041287127355519169855567),(270,72543814300113056727957536),(271,34760196392147388622708762),(275,896375582583990803753886687277),(279,13355924648407215857675),(280,747785607533313106172325617711),(281,777516413555760094553181634604),(283,8597196169775274377330),(284,517972787932479526),(285,72842245261809585509326880),(288,1040445321497026649),(289,7708187194238272985745134468104224),(291,911158024167857327539243843624),(292,517963990765641781),(293,1558296054712582170),(294,560846487607681651636061299331575784505376),(295,66497598507309101627875467),(302,269898132273184108093777444874),(303,128452353101016640017219596),(304,1585320400450592800),(305,7139648364731692623850642025480217),(306,38219848651133063118012707911881719835),(307,9187564045424532250829),(308,8892109852585470599310),(310,123323420545418165305860128),(311,319901816721020789734504877867581638901792),(312,11142698203465828917290),(313,1116946039740956704),(314,8892371075658583056529),(319,11142342363015744405542),(322,8523409193480704614602),(323,1058472921126363343),(324,1085496716705767610),(325,12986944724889504055321),(326,114861309107802550328320045),(327,1116998272919207993),(329,1558296054712647706),(330,4543806986911111031668623165317153),(342,11806425149669825126432),(344,508942496047562769),(345,33851841631294956146851856),(347,1058466322848481437),(348,1058472920723611805),(349,1121528813869998255),(350,117269752542751101043810383),(351,224306882388040),(352,463918595677175822),(353,527426233476203905599208038538),(355,2454456322407063994486083683835944),(356,36574249298940924623773773),(357,8117553798961519894667),(359,15054128497742792220704),(360,15053047625036465766440),(361,93693927983656080322551830),(363,6774564996098088503714114320130071),(364,1080969475833340078),(365,8523382166934332498065),(366,594269253827255157698803646600),(367,8634112159971199967296),(371,517972784979550255),(375,2332732137901609417499431710023690),(376,8486470661638013788257),(378,34155991682703462462791694),(379,36574286192429072042909728),(380,1558296054712647754),(381,1116998272918356000),(382,9187428909396083916950),(383,1630361895557357613),(384,481918149437284378),(385,4280131049598526881824),(386,819754100241612915),(387,837768498751094899),(388,8744279144233257336864),(390,255943102665144778326487557200325937320385146591305755),(391,118211594100883),(392,7139990078500473355283763900833824),(397,1116992767508578336),(398,1049465171444646094),(399,8080218903068191186971),(401,792352958149339777467081490464),(402,940946263575422265190857007131),(403,6369154516018279596021946153033767),(404,136905372786869),(405,871580820129416288927610495008),(406,40047760308797574811592452449227595890),(407,284745856257174233466464870422),(408,1666456670857748530),(414,767611684168065468537604784168),(417,940939008212687616749729185818),(418,1585320401323098192),(419,4464621016031213133857),(420,1121523866068074670),(421,1855546824661360700),(422,15503909071),(435,136905372786802),(437,292759817054060569),(440,1121523862712033394),(441,16175079624),(443,1008920128266493985),(444,9187564043223428407410),(445,74959009171303100767199288),(446,542281211494560396289652293646),(447,8043618138999738548256),(451,8855364999164914704442),(452,9187564043225844105331),(453,75264524642103917632733299),(456,9187523489386238115992),(457,136905372786745),(460,503637012845616319352831089184251855388682),(461,33799801381131603547298243000125356461175756439562),(463,1414163272303001611),(465,517946396431958042),(466,1540279456911376406),(467,12987377111140561461345),(468,12766200854575686836250),(477,2292177235514464762587265301037062),(484,96723253133213549485056032),(486,8855495625552529277082),(487,62569327544399744113778833),(488,9187537021628080119922),(490,986401031759044747),(491,75264524637600319750635704),(492,986406525693149298),(493,136903493353586),(498,111829918476949987696984103),(499,2312459644815036283742985773989894),(502,75264524660127114852950131),(506,1441187618913452080),(507,1441187618913452064),(508,1441187618913386528),(509,9187564044875917172851),(510,8671010167668145250461),(511,1053962173397303378),(518,8892384605701469159600),(521,299616248522722925113529073690),(522,422000317253775142589311178457241469968406),(526,454634856566646314070058218571981205356550),(530,103375480398456633684475911),(531,1540278906820018198),(533,47834259308566),(535,9150670511638856605755),(537,8892389113150192607425),(538,596758131629476891664410222706),(539,71032878391035500738855057),(542,55314997849942927288221841),(546,2877795668186798088202),(558,129207382008015),(564,1040445323175141514),(579,436892599731879950),(582,1067481769178652810),(584,1504246261309030414),(587,123155504037921),(588,297139765530791377438882824240),(592,3539127),(601,1504246261309063238),(602,32342566095827116572925966),(603,13577312604387119996975),(604,837748699890573344),(605,136905372541043),(610,9150666030035836985376),(630,66528171720760),(631,56831271426894235342291427456484769871),(634,13893189647),(635,120410819158130),(637,117112149532786),(641,120410684416114),(643,91282533321924393475112974),(644,9187564043225441599641),(646,30790016974870),(656,11806780984072058822688),(657,8486470643495065673878),(658,9003002017000365203609),(660,544983387359035417),(662,114859759901043834822811680),(664,960732746783178471124440047654),(665,413),(666,4464630029828141572125),(667,66528238829624),(673,3800385095994014294027),(677,15772475506),(687,1080943081916432416),(690,4464630029826665177143),(692,432),(693,420),(694,416),(696,11585257898659300106266),(697,7121096300925222060088),(698,990912328974876819),(706,1747449987975569480),(707,9187446934790850691186),(710,481935193746874447),(713,1837521980522823709),(724,428),(725,424),(726,35063091961364546388115530),(728,120410952876146),(731,63778184716348),(732,100949106403997718168330257),(734,124829228345221518832894039),(735,12765628834750780792858),(736,827043686533867342118183862342),(738,13577884630813323829295),(742,827042477460455760500823244872),(743,36574286205931623916429337),(745,846853145309220565352855535686),(756,129208120270962),(758,15436898419),(759,15705333875),(772,108202661326179745518772275),(784,36271648864101102147436584),(798,990912328974811250),(801,517973337956999210),(807,62678270173213),(814,1062978719843696715),(819,114860719424482289627127837),(824,33853944816841031007174696),(827,1058458625931321514),(836,1085496166949920910),(837,1657386792527921200),(838,1657386792527724592),(839,1657386792259289136),(846,11437373171306787553299),(849,12987052816778588848157),(850,1612345298024603689),(854,4169401060404111040544),(857,616566985978863333128791556303),(858,9187537010630480781426),(860,1932094823784398922),(861,9187577551273732784242),(862,8670987648569691291822),(863,1121528812595151024),(866,13872496542212319518776),(872,103367622153040725921095702),(873,136905641074802),(875,136905372278830),(882,940945655496914586780666634288),(884,4132543599405718667321),(885,1693419988130267224),(886,1693419988130267192),(887,1693419988130136120),(888,13577884625315765780527),(899,208914994790492),(900,208914994790460),(901,208914994659388),(902,208914457788476),(904,6774587278111916776881606179225670),(906,508939196841566234),(908,3947895998188907528239),(909,59379802447931),(911,72846488039983529633185824),(912,508960090113040416),(913,8634112156672665083962),(914,458071970269077539887304269856),(915,213856219643910),(916,53332220182560),(917,216055242899462),(918,218254266155014),(919,213308745809960),(920,34456525915544702910005266),(921,222652312666118),(922,224851335921670),(923,224853617901608),(924,11142315338119445266446),(925,3449143),(926,118211393167499),(927,53332488618016),(928,3547451),(929,35738087735338),(932,3514641),(933,35738087718944),(935,3318039),(936,3514649),(937,3186971),(939,155582103371782),(940,3318043),(944,3318049),(945,216057524879400),(946,218256548134952),(947,1035951623783432392),(949,131948576833616),(954,3350823),(955,3187043),(956,164380478373928),(957,32038452888361113923944458),(959,74962256289213461229142160),(960,3187015),(962,61149356163834651869991949892990918703),(964,463901001343385614),(965,255041945181199821217651351566),(966,3547439),(969,6774587279018832520536411041497158),(970,213310893555784),(972,36272091640008663909163026),(974,3383607),(976,127008022667399),(979,3547447),(983,3383611),(984,3416379),(986,2842939),(987,13872496542762679066649),(988,1441187618846343216),(991,508942495779250208),(992,981848498025357409),(993,34760565381070958293868591),(994,3547457),(995,66528171753532),(996,195168951697480),(997,3318091),(998,3318099),(999,222656742391880),(1000,53332421574688),(1001,224306009833544),(1002,2332704912893443004169322554933273),(1004,19109802627395240610011181250073182240),(1005,32039633624114613744893962),(1007,123709823656093),(1008,13893189703),(1011,3481935),(1012,3514703),(1013,297137346941367964621597106216),(1015,1085496716369961130),(1016,931039717331005828323848421448),(1018,3449175),(1020,3514711),(1021,123158188392481),(1023,1121531011081502901),(1025,32989308665882),(1026,3514715),(1027,1837521980254421017),(1028,3948067152569081397327),(1033,121510330515570),(1034,9150670556728431050952),(1037,9187564032777866510481),(1038,299615645646305169030603210792),(1039,3449191),(1043,33853797224871843798065196),(1046,1085497256930926624),(1048,6789217058629136621704),(1049,3481963),(1050,864757652599996448),(1052,1666456664482406450),(1053,33853944816845430664527916),(1054,1117015858796429344),(1057,1121528814138458288),(1058,544988887400448032),(1060,19647258394225192691040270),(1061,1666398390298755122),(1062,3449203),(1063,3473521),(1066,36272091640008665385730100),(1067,127006882013353),(1068,481918149437308975),(1070,544988887064903712),(1071,62129588273200),(1072,9187293788211378331784),(1074,91277847448039477437923375),(1075,126455515504777),(1076,11806208973589243494429),(1078,1121528812058190005),(1081,508942495980576800),(1084,508960090381549647),(1085,3383667),(1086,35738154827808),(1090,292764765259038737),(1091,436899197002973213),(1094,517972787932512298),(1095,11879669806),(1096,12322934001327489499206),(1099,53332488683552),(1104,7084391982655930638369),(1105,1058470167649075334),(1111,26391433527334),(1113,11806461178467179749408),(1115,71335294367430789385797746),(1116,463901001410535438),(1118,544988887333396560),(1119,436899196801646618),(1122,32989308600346),(1123,569517102945257196904988704902),(1136,1121525515335147634),(1141,7261682063566002567025611843829807),(1142,4464621008333423632416),(1144,12765664863547799822362),(1145,508942496047685664),(1146,517946946456313882),(1154,12323339334091253866566),(1155,63779258589276),(1156,8855365002463449587776),(1163,136905372393641),(1165,67706930240855147390500897),(1167,1080992567254687822),(1168,13651108588432176685106),(1169,11437819058456290058278),(1170,66527433523256),(1172,9150666047630171045977),(1173,1441187618846277664),(1176,53332219789341),(1177,36574249231379233027620896),(1185,105565331071033),(1186,1058466873409659027),(1187,1080993118353334442),(1189,109411956121219791879364655),(1190,136905372475561),(1192,8523413693231168536710),(1194,136352328237113),(1195,3449209),(1196,9150666030035837780000),(1197,72846045642424524179963937),(1200,1058459725644292241),(1201,1612416773058781282),(1202,136349643186265),(1204,277330306866150151540777033775),(1206,117659959230487),(1207,109412029908202684592807978),(1208,9150666050919712956463),(1209,8486340043500360687638),(1211,132506990272685),(1212,12886179873),(1215,15101288648),(1216,15100747921),(1218,131951059804241),(1219,3099395317540793450536),(1220,3481959),(1221,1711434386572542012),(1222,1711429987989159996),(1223,129206508986507),(1224,1058466873409683663),(1227,109411771653782901061181479),(1228,1121528813467689075),(1230,11142297321521979711530),(1233,11806425149669892284448),(1235,12618090910408166268950),(1237,123158188490785),(1238,11142315338119512449038),(1239,11142671148878353784846),(1240,11142671185715952746510),(1241,55616380669045303061651592),(1242,842271545871089778),(1243,34456378341592113233592338),(1244,11437526296992653131814),(1245,1121528813870129313),(1247,1711434386102509621),(1248,986399382491603083),(1249,12986944727088460570656),(1253,1581102),(1254,1585320400987529296),(1256,3514721),(1258,1441218405574549536),(1260,136905372786861),(1262,15101075613),(1264,9187564045425672847533),(1265,544988887400505424),(1266,158882920235048),(1267,707150362641645626),(1269,127008023109834),(1270,12987016787981905813536),(1271,8486488680436583743688),(1272,3481903),(1274,131955220553809),(1275,11806425149670160793647),(1276,123158188458017),(1277,4464621023177971605563),(1278,777500097263769101223275757627),(1279,26297162157928486757777430),(1284,3579060206902842753046),(1285,3416445),(1288,14430126151),(1289,1711431637256331309),(1290,19647258394225192422604814),(1292,481917599077490714),(1293,3416411),(1295,1117015867521171488),(1296,11806461178467112640544),(1297,932353986194964614),(1298,1035945575932559499),(1299,517964540790104090),(1301,128650578813027),(1303,131954348523569),(1306,104580717454789898616406075),(1307,3481969),(1308,3383659),(1309,113812741644303),(1311,11585037195888474431514),(1314,132504104632497),(1317,4280058992004488953888),(1318,67707483715237151939543073),(1319,113809252556943),(1320,1414190210337841178),(1321,544998783004925981),(1326,9187577553474702426318),(1328,1751915099662180358),(1329,136905372278937),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,16643956851),(1334,3416435),(1335,35737886392352),(1336,16108044397),(1337,11142887295272188502030),(1338,11142887365091176865806),(1339,103367400792108542871592982),(1340,292764765258981393),(1341,129207784136843),(1342,129207784038539),(1344,71032730763038616022532234),(1347,63779392602162),(1350,35738154893344),(1351,3416427),(1353,486447589735653418),(1354,16175136817),(1357,1035948325181448397),(1358,83568722632727),(1360,986406529451376754),(1361,1585320401255989280),(1367,136904768651379),(1368,13872496542762007986201),(1372,16711614569),(1373,1121530463741853896),(1375,1914056233065988110),(1376,17833685210871661313736710),(1379,856683826994317094600625569815),(1380,1121523863517569138),(1381,129207314800838),(1382,16712106153),(1383,14020966698481915174944),(1385,120410617782426),(1386,63145794518835847095676069033602940976),(1387,12618009843415447429145),(1388,63779258589244),(1390,53332421525578),(1391,1441187618644819997),(1392,1252047977019793419),(1394,1630365194696540234),(1395,9187564045425673248975),(1396,136905372786864),(1398,16174678121),(1399,16174096433),(1400,132506856521949),(1401,1040451924674601102),(1404,1558298803491651610),(1406,12987016787981905428497),(1407,34456525915544702910005271),(1408,12987016787981637378080),(1409,12618090910408166268998),(1410,12765583798203610259485),(1413,13577312604388730871887),(1415,6369444173129812637842476311650351),(1416,12987052816778052313120),(1417,1035925232752582790),(1418,303),(1419,8670987639222433071242),(1421,168776242905094),(1422,1837521980254511180),(1426,15101075609),(1427,463919145969901590),(1428,6936809416135599331503817682403334),(1429,1747449987371507729),(1431,1666398390298886194),(1432,14430126215),(1433,3506289),(1434,13893189767),(1435,12618608887587232473170),(1436,11806208973588639514641),(1437,136902688047273),(1439,1035945575932575944),(1440,111225344855148633803726895),(1444,508965588275159088),(1446,8634112159971267207218),(1447,1121523315976364201),(1448,1121520564311597170),(1449,1121498023584923801),(1450,13577884630817484636257),(1451,13577312603837364183087),(1452,130298302439483),(1453,136905574195431),(1454,8523413671236775043210),(1455,1058472370632253645),(1456,123708481183889),(1457,1657456619972001840),(1458,131954280636463),(1460,986403780672577675),(1465,616566985867583820107105132576),(1466,100949475365906288218857546),(1467,3506368),(1469,1017933926738837618),(1470,1499182),(1471,124259109585010),(1474,132506856521932),(1475,224854490456104),(1476,1062978718434410635),(1478,15034171485),(1485,6368825186185023938097789209231366),(1488,1116991675580694627),(1489,136901345615986),(1490,8670987648570161209459),(1491,7464223873909382567510261274902572),(1493,123159932698656),(1494,12618009843414642122777),(1495,1080993118353596618),(1496,12987052816778924843040),(1497,1117016964482875506),(1502,106115557032093),(1503,4169455099202062680104),(1508,1085496717980688557),(1509,75264524642109967228846195),(1510,14429634643),(1511,1441187618846343200),(1512,11806425149670160719904),(1513,986374640459923590),(1514,1666456664415027250),(1515,132503232192657),(1516,108203104088588605979025455),(1517,108202698242195238399959087),(1518,111829881547431942942285874),(1519,544999332492271641),(1522,67707963330606158870315041),(1525,132506721984657),(1528,131954281414705),(1531,1085496717980950733),(1532,12618036865563303231567),(1533,8080637785666051260531),(1535,1630361895557636173),(1537,198465338834984),(1538,8744553878654269480992),(1541,1058466873409495179),(1543,127008761258150),(1544,707149264137044102),(1547,15054128484548048707616),(1548,118207768879242),(1549,63475173277808086433841299),(1551,11806461204855794393129),(1552,106113677393936),(1553,869283246352506959),(1554,8707921672960638042284),(1555,6368939076971017257972522568499240),(1556,136349642924089),(1557,7896026202250874249295),(1560,132506856513737),(1561,1666466566462398514),(1562,12618554794363924963398),(1563,121510733349021),(1564,123151544098849),(1565,1441257446357532720),(1566,132506990420113),(1567,8560329705972183711912),(1570,132506923630797),(1571,1080993118353195178),(1572,1121528814004502732),(1574,71032730754029767500349595),(1575,1121523315976560841),(1576,62129386946608),(1577,136904768725107),(1578,1121528813870358643),(1581,1121498024121827481),(1582,136904768495769),(1583,9187564045425672831090),(1584,990912325082046578),(1586,1121528813870399662),(1587,292766964819165209),(1588,940870701837821535947617566792),(1589,118209782112370),(1590,136901480063090),(1591,1612416766616059942),(1596,9187239745015581425809),(1597,72544220164526320643596403),(1598,11806208973589042167833),(1599,129758144053347),(1601,1017933924591100018),(1602,9187564045973415370897),(1603,130306826453197),(1605,1121520564580032626),(1606,1121530459177943193),(1608,120410952753266),(1609,4206335084795594637352),(1611,1049459124130234482),(1615,1711427238203187229),(1617,1121520566325100658),(1618,136901614207129),(1619,986399382491603098),(1620,1666395090622799925),(1622,9187564044872695849074),(1623,13577884625315765780528),(1625,127007486197961),(1626,109416420787241579843117103),(1627,1842034374364004401),(1630,13892698187),(1631,13893156879),(1632,517946396499173398),(1634,4243233054552609906714),(1635,8670960626971792859293),(1637,544998783340470301),(1638,54408155911279365730738318),(1639,132506856521931),(1640,129206509478086),(1643,522480784801194034),(1645,16712081577),(1646,132506721845357),(1647,1121528811856715921),(1648,8302030246898272804978),(1650,53332421509152),(1651,1666430276136091730),(1652,136343804387383),(1653,118210788909194),(1654,1044962121035997319),(1655,1116998272918454304),(1656,35738154893360),(1657,4464548965584940425233),(1658,136904701190297),(1659,57181517660198),(1661,113812943519879),(1663,1058466323049701515),(1664,12987016787981905887309),(1665,36574249190831991028121632),(1666,8892109854235006476424),(1668,7121289984850552684678),(1670,747748125482682656079890096145),(1671,123155772538913),(1672,11437229051170372370439),(1676,544998782736457753),(1678,4243161012352003268634),(1682,62129588371516),(1683,10994750418568285085706),(1684,1062978719843885228),(1686,4464621032526035189812),(1688,118209782145048),(1690,1747432393037717551),(1691,123709890822301),(1694,1819489987075645487),(1695,120960977551507),(1696,16174678125),(1697,131951059410991),(1705,1117025214175707245),(1707,1531950),(1709,85771571437601),(1714,6125438744705404038538038238920710),(1715,8523413684433464967302),(1717,1360178899908419598),(1718,124258908258418),(1719,6789122481387425939603),(1721,1630427866859126826),(1722,131957301944492),(1723,1040455773166624934),(1724,1612398074918617126),(1727,1058470171944542378),(1731,111829918476942290041921591),(1733,126457662332999),(1736,11437499272096421175334),(1742,8671005662968670707912),(1745,1121528813870399654),(1746,1414162722278776874),(1748,1049465171377447046),(1751,136905372827849),(1752,129207784546474),(1753,79170139185167),(1754,113259361722383),(1755,123152886276175),(1759,14630527069),(1763,85768417058849),(1765,15503081578),(1766,164378196393990),(1767,136904701386921),(1769,213862662881379),(1776,136905372278929),(1779,517290349550164463064450039035320150122540),(1783,1121530463204679852),(1786,121510666248348),(1788,130304208887976),(1789,11437499272096421175318),(1790,1085496717980590253),(1792,1058466873409249419),(1793,1843233),(1798,75264524642109965081100456),(1799,1085466478122467473),(1804,1121528814205984944),(1810,990912328639144093),(1813,85768014356507),(1814,13355929156955920621615),(1825,16108069005),(1826,1819518574713471015),(1829,16711614581),(1831,13355951674954057474095),(1832,594269253716565678909459382412),(1833,11585046203638290464813),(1835,100949475365906288218857486),(1836,1067448230181216398),(1837,222657614946376),(1840,747805852612901954708832616486),(1841,12081004585),(1842,4464639043075850993704),(1845,1842038771873669164),(1846,1414224295198384181),(1851,6125540256393235927987932551790632),(1852,127007485730951),(1855,12987016787981838319633),(1856,122115527851568498404065320),(1857,129207314800775),(1861,1121530463808970936),(1863,1085496717511073962),(1867,3579087224650907090984),(1869,15053088153034193207368),(1870,12765583798204147130397),(1871,136905372541104),(1874,136905372786805),(1875,13356465085861937504303),(1876,1612416773058781222),(1877,891425031574052344718489354278),(1878,11437526291494759424041),(1879,15101075601),(1880,108211921663782136115421222),(1888,29319882544347378251866159),(1892,11585037196439035723823),(1893,544988887333396512),(1894,100615582834826),(1895,7416419864085382987921),(1897,2877773149089082458118),(1898,1121523314298642585),(1900,7261399777570449922909246547361830),(1904,134154512908402),(1905,132506654875817),(1908,1711431636585504828),(1910,108202661326189092844003375),(1911,1121528812594897041),(1915,136905573703833),(1916,12618469225971206258775),(1918,828720062306918487),(1925,136905372786872),(1927,3579087224651779645480),(1931,1121528812595151032),(1935,117581244339748101895807014),(1940,8892389092256384262289),(1942,26297014516404308202872842),(1949,113643491624268673533354039),(1950,7859141725703172726934),(1952,111829881506892948957519927),(1953,1053962166686457949),(1957,1824007880823758854),(1958,113813011087375),(1959,136905372786797),(1961,990912328102002771),(1962,13651707570481151828023),(1972,127558852329543),(1974,117654254460953),(1975,83572548182049),(1977,869295894763380881),(1984,120410953375858),(1986,7121271971551621939357),(1990,136349643120727),(2009,119857236893723),(2012,11142698173774585741350),(2015,1035941177348661382)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568379 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ccc15a80550251 0x36943b181c90f1e 0xce476482590253 0x26c439c81fd03b6) (w 0x12b41f580cf0336 0x2a3c2b487410f1a 0x232c11580ad0ada 0x14341a98326862f)) (q (w 0x4a2193c5690e82 0xb8406a82eb051a 0x1ce40fe81db064e 0x1d043c683eb1362) (w 0x2a3c299886b0ad2 0x4a6465822b0ada 0x76c3b187450129 0x3b241a083bf03aa))) (q (q (w 0x1d041158da50f4e 0xbac27b857a812b 0x13457985a5012a 0x232c2b481290112) (w 0x12b40568143119e 0x2b0440c82268253 0x76c19380c10e6a 0x1e344d8873903fa)) (q (w 0x232c2b68a8f0ad2 0x15ec28f8ee08183 0x25417082eb09ee 0x514060808915e6) (w 0xc5c09488b5028e 0x233c2b483e11196 0x50c46e84ad015a 0x35dc46a40958be2)))) (q (q (q (w 0x1cfa060c5ef0492 0x17942b38e2d0d0e 0xad40e480c107ce 0x3b2440b879104b2) (w 0x74c0ed83391e96 0x66c4d8873903fa 0x1d043c684ad07d6 0x23742b68a8f0ad2)) (q (w 0x232c0a6814b0be2 0xbac40b82268183 0x76c1938f4b1582 0x1e344d8873903fa) (w 0x5342b68a8f0ad2 0x114442a41299196 0x1c3437385150936 0x2e345518ce50b6e))) (q (q (w 0xcfc1cb82eb05c6 0x4a476981db0682 0x5341f088cb0182 0x17c404a88d70296) (w 0x274403688dd04ca 0x21ac2b487a70b52 0x12b405688cf0a66 0x3184234406d91b2)) (q (w 0x2ec43518583116a 0x317444e40c1800e 0x23541958bad11c6 0x29a446d843b0c02) (w 0x1fe446586bd0bbe 0x15ac40f85a913a2 0x2b2c1f081298832 0x8a43c4419b91b2))))) (q (q (q (q (w 0x143c26087db0112 0x2a8c06c845108be 0x236c5c68bab15f2 0x16a44e88805095a) (w 0x236445f88cf0c7e 0x232c036819b11ae 0x40c10c422787c2 0x13ac56e42498736)) (q (w 0x7243e5873308de 0x37ec0ed81ff062a 0x88c11482490682 0x372c47a82eb0746) (w 0xf7c1f088cb044e 0x21342b487a7095a 0x22fc467863f0ad6 0x1b40cd88d711b2))) (q (q (w 0x238c2a785728337 0x23544b68409071a 0x10540708297066e 0xf7c46d85eb10ca) (w 0x233c2b487a70f1a 0x2744060821883b7 0x5e453840c18b52 0x293c57941798cc2)) (q (w 0x177c6b68b7f0a06 0x30447181791c5a 0xc0417083af03b6 0x233c46c8cc51432) (w 0x2374036856d151e 0x3060cd83e11196 0x11142358b8d0495 0xba446b83390e72)))) (q (q (q (w 0x1cdc0ea873883ff 0x143c26087d30112 0xefc06c845f08a2 0x2e3457c8aa319ca) (w 0x22fc50c830105c6 0x201446788d911ae 0x15a43c685a913a2 0x1b406089cb11ba)) (q (w 0xf84052406d8336 0x29600380351d06 0x26141958c5511c5 0x160c1a6873f11aa) (w 0x17b435784dd1322 0xe8c110865f0bbe 0x21342d489d105d6 0x30623f88cf0ad6))) (q (q (w 0x236c65a85e11241 0x1c145d88ae081b3 0x26c439c864b064e 0x1d640a8808b00aa) (w 0x1edc0e480d70e9e 0x238c5358ead1096 0x1e9c3c685a913a2 0x15ac426853310b6)) (q (w 0x8ac13b856d151e 0x3b241df83c105ce 0x233c2b4874105d6 0xfec0bc86f08117) (w 0x9dc76480d90116 0x15a43a082eb1396 0x15ac4268533107e 0x233c2b1856d151e)))))) (q (q (q (q (q (w 0x22e46e888911b2 0x1cfc394854d057d 0xa8405988d50e6e 0x21943c480e10536) (w 0x1e341ef88db0bd6 0x1d04467822b1b4a 0x2ec410c419b8ad2 0x2612113c5a913a2)) (q (w 0x11cc42e84171862 0x3ec2be84f711aa 0x3ee11385830af6 0x177c22f8b5d0981) (w 0x238c0bc8e2d0c96 0x9dc115819b01f6 0x2a3c0a1808b1396 0x222446780070ada))) (q (q (w 0x1b446c80a511ba 0x92666289ca8117 0x3422f843f0979 0x3ec38281550c96) (w 0x1c2b68a8f044e 0x1bc207dc8cf0456 0x5e471685df0412 0x66c45a80fb11c6)) (q (w 0x272c13b8301147e 0x29446e808b0492 0xf7c46788d91112 0x14cc41f85690e82) (w 0x22e036856d151e 0x105c522845b0d35 0x4fc09d80f701ea 0x36441a98125113a)))) (q (q (q (w 0x236c4b981dd01fa 0x44207bc8cf07be 0x13940fc8549020a 0x89c1a688e311aa) (w 0x22d403c80f70be2 0x339433388df09b2 0x272c5c68e7f1546 0x16a44e8880505d6)) (q (w 0x21ac2b487410f4e 0x235c46c88cf0a66 0x18fc03688890116 0x1b8c78f8b2a80f3) (w 0x15ac40f82f70aae 0x16a44e88aa31cfe 0x21b4522884281f7 0xa2407d88e30223))) (q (q (w 0x7745c68bab0abe 0x1e42a588db1396 0x22c46b88d90c7e 0x238a03cc06d1112) (w 0x36411388df0412 0x9dc7648b8d1cfe 0xf7c2f782eb1396 0x15a43a085a913a2)) (q (w 0x15b4547856b109a 0x222446b88d9119e 0x2cc3c440fb91ba 0x238a059c22b10ca) (w 0x2cc46d822706ce 0x272c5c68ce50abe 0x222403c88dd01f6 0x1e3446788d911ae))))) (q (q (q (q (w 0x1b6045806d0ad2 0x237a03cc6c305ed 0x22e46b88891cfe 0x1b61ef806d1199) (w 0x13344f684230f25 0xdfa07dc54d0a92 0x8c7df413b870e 0x227446a813f0a8a)) (q (w 0x234c390812501f6 0x16a44e887e911b6 0x212a0aac35301fa 0xf5c4714249979a) (w 0x305a124c3530492 0x414307873503da 0x92446a869d17b6 0x158c0aa88df17ee))) (q (q (w 0x234c2a185ed0c7e 0x213440f85a913a2 0xbac1a080fd0ad6 0x15a43d38d9106a6) (w 0x55646d81dd119e 0x7b646c89f51755 0x25340898f7303a1 0x238c45a8889113a)) (q (w 0x1e433384cf024a 0x7b43418bab0fa2 0x3f41a9815511ae 0x1d0443583411b22) (w 0x14cc17588050f4e 0x236c0ee85a90ad2 0x272c46788d911a6 0x9ca03cc63f00da)))) (q (q (q (w 0x13fc187412593ea 0x13745ea8a7a82ab 0x3424285770afa 0x1e846df824982aa) (w 0xbac092896511aa 0x1c842b5884d119e 0x274446f89ed0b06 0x15d212cc8d30b52)) (q (w 0x2f54306426589fe 0x11045988ceb09ba 0x2847008265001a 0x92139c56b109a) (w 0x22741a08c5d064e 0x16a43f4855105ae 0x14cc41f85690f4e 0x23541398dbe804b))) (q (q (w 0x27b42c18259004a 0x1e446f89f50e42 0x274446782eb11b2 0x1b446989cb0b52) (w 0x1f3c2878896804b 0x1aac2f188171cb6 0x238c5888a6b1096 0x2744130856b109a)) (q (w 0x10044f042598b52 0x1aac3608e8b1bde 0x373c3128e0d0bbe 0x15ac426802504b2) (w 0x233c46c88d305d6 0x18fc03c85f107c2 0x1cda012c06d07be 0x2c2c3e986c70cca))))))) (q (q (q (q (q (q (w 0x7645ff86ab0a26 0x1c844f686110236 0x237c47182eb1456 0x274446788d311b6) (w 0x207c299883f0b52 0x15b4547856b109a 0x1e6012806d11ba 0x395c2a6801303bd)) (q (w 0x1b0426e8a5d11aa 0x8bc5ff86ab0d5e 0xbac39089ed1456 0x233c46988db11be) (w 0x21342d489d10fd2 0x9662b68a8f0ad6 0x9403688dd00f2 0x1e042e6407991b2))) (q (q (w 0x1fa446b812f057a 0x303c16542738b52 0x3bc1398d09001a 0x259408d88d50f42) (w 0x17c42f788e3024a 0x27b42c1872113ea 0x234c2d489d111be 0xd24307876a8237)) (q (w 0x5bc45a818d0236 0xe740a18583075e 0x8ac66282eb13da 0x233c46988df13ea) (w 0x17bc46e83e11396 0x15a43a085a913a2 0x236403c802500da 0xbac06c885880f3)))) (q (q (q (w 0x15b4547856b109a 0xefc39b82ce81b3 0xbac42c8ead05ce 0x15a43d385a913a2) (w 0x238c4a68e0c8237 0x236446980d90236 0x1e41f089cb119e 0xf7c01288dd0bde)) (q (w 0x3ec46a402580da 0x26421540798622 0x150c34e818f020a 0x18fc0ee84231dda) (w 0x15ac40f85690f4e 0x26fc50981c88237 0x198c30e86e31cb6 0x2d543908b1113da))) (q (q (w 0x233c46988df11c6 0x21ac41f85a913a2 0x274403c41258a66 0x16a43908ce50fd2) (w 0x236446f89f51756 0x152c46d863f11a6 0x177c5088a6880f3 0x46c46a80e11f02)) (q (w 0x234c467856b103e 0x272c2a588db07be 0x179c28a87c882df 0x183c33085fb0e0e) (w 0x222416a8beb0d32 0x36fc5518451099e 0x21ac40f89c31756 0x16a4299856b13a2))))) (q (q (q (q (w 0x77403c816f11ae 0x272c31f854b11b6 0x261a0b7c8d311b2 0x1154151829d1b4a) (w 0x2d243a085950a26 0x15a4390873f0ed6 0x233c139c8df0456 0x237446988d913ea)) (q (w 0x58c0a185708537 0x4d422f863d1542 0xf7c07085df0bd6 0x15a43a088cf0456) (w 0x205c2f281348543 0x39c72d84af0846 0x2c4442e854f1762 0x18a15ac5a913a2))) (q (q (w 0x1e24073869d0126 0x236c6c581dd0a86 0x274413085690f4e 0x3a9a031c8d30b52) (w 0x238c031820902f2 0x158c15088d5056a 0x8ac46983e107be 0x233c2b68a8f1396)) (q (w 0x23c61e888880c7 0x4bc54986611b7e 0x8ac14d806311ae 0x2364469816f11ba) (w 0x1b401289cb119e 0x18e3e880e6804b 0x961ef80251199 0x5840a181b50181)))) (q (q (q (w 0x1b623f80070afa 0x2224565809f0251 0x1b42c18afd006a 0x236401285a913a2) (w 0x27e1a68f6c811f 0x1f6a047c08f11bd 0x22fc26b805709c6 0x221c5828e9d0746)) (q (w 0x16a440288b51c56 0x15c0da808a80af 0x12b401285a913a2 0x237c46c88cf0c7e) (w 0x327a02bc08f11ae 0x28bc657408f8b32 0x29c404788b5036a 0x2364299883f10d6))) (q (q (w 0x15e02b8025119e 0x922060c663011d 0x178c35740e78f42 0xc445c842c8253) (w 0x1c444658d431b66 0x15442ae83e10fae 0x6d444e81a31112 0x2841d38ce50b2a)) (q (w 0x1fa43a480250c7e 0x14cc41f85a913a2 0x1c844fa873f0a26 0x15c46988d911be) (w 0x1dd41a9833c8063 0x227440386fd0be2 0x1654307820504b2 0x4941398b49074e)))))) (q (q (q (q (q (w 0x20fc01888dd16aa 0x14cc39f89d10f4e 0xbac39085a90ad2 0x236446988df13ea) (w 0xc602b8025119e 0x236c3bf83650ae5 0x152c4718965113a 0x2ccc4e883a707be)) (q (w 0x15e018802511be 0xf04092ce4b0e15 0x4be299886b0b32 0x160c23f863d11a9) (w 0x26142af808b0516 0x100c09788b5036a 0x237c03c83a7113a 0x27440188025119e))) (q (q (w 0x15e46c80570b52 0x22c14580e111a9 0x22d444e81b5130a 0x233c46f80c1074e) (w 0x393c4e5407987be 0x21ac54780790bbe 0x16a4299856d13a2 0xc401288df119e)) (q (w 0xc646c805711ba 0x6d445a8d41011d 0x14cc435805785aa 0x238c4b28d1880f3) (w 0x100c1eb408b913a 0x3061f08bf70d7a 0x1be420383851085 0x3046df82430d82)))) (q (q (q (w 0x274431f86830ab2 0x68e299886b0b52 0x235c2c1806d11a5 0x1b63e88897034a) (w 0x1b42a881a311a9 0x1e4444889d0116 0x17b40128031119e 0x36bc0608d9c80db)) (q (w 0x238c330810911a6 0x332c04783c1099e 0x1b40d888b50142 0x2224299886b0bda) (w 0x9401888cf00f2 0x160c22e88d280db 0x259450f820b034a 0x30644e85a913a2))) (q (q (w 0xa240d1c3db0d7d 0x304202840302de 0xc446780791112 0x2672036c06d004a) (w 0xb1441d88cb0446 0x1c2c34c8515052e 0x24c422884d50cc2 0x28404785990782)) (q (w 0x236c03681b1116a 0x15a43c6863f0d06 0x1e4444853310d6 0x1b60128031119e) (w 0x9401889bb0115 0x238a03cc06d0a96 0x22d4665808f1e9e 0x1b42a580790362))))) (q (q (q (q (w 0xc4012853310d6 0x3644e5406d919e 0x2ce05989ca80f3 0x306444819b1395) (w 0x222406080b31755 0x233c03c85690f1a 0x15c03688db11ba 0x94467853310d6)) (q (w 0x183c5f540578062 0x222426780a080f3 0x192050c1bb0362 0xb540dd889d12ca) (w 0x272c37f8e2c80cb 0x227404585e517be 0x22d459581b10eee 0x22242cc8591107a))) (q (q (w 0x238c03282270482 0x2a3c2f888dd004a 0x233c03680570ada 0x2914574408b8062) (w 0x2ce1fd86251592 0xc403680570116 0x25940d288888117 0x2cc44e88e300ca)) (q (w 0x9404588d30142 0x96018806d00ae 0x1b0c6c883e50dd9 0x9446c403185d6) (w 0x1e9c40f811c804b 0x15e4e585690ad6 0x15c46a85551249 0x22741b288db0c22)))) (q (q (q (w 0x238c46f85db037e 0x1c0b04057804a 0x36d445c406588fe 0x22d2036c9cb1a86) (w 0x22e46b89dd0c9e 0x233c46d8a2b1ea9 0x3062b5884d0143 0x47646b81090c9d)) (q (w 0x472052c1c10149 0x1b208ec8b50782 0x6e40e0811d014a 0x1b646788db0bb6) (w 0x3d4a052c6610cb9 0x2b94357814308be 0x213451582eb11ea 0x23742b68a8f0ad6))) (q (q (w 0x2b642c186c10d76 0x5241e08c9f11ae 0x29c42ed81b9116a 0x233c46f88db11ba) (w 0x16a440285eb07be 0x14cc43585690e82 0x9402b806d80da 0x22d40ba808a80af)) (q (w 0x10cc46b85db0372 0x238c4678057004a 0x10d432788d68117 0x30ac45a83650062) (w 0x176c0df81b9113a 0x15ac3d3885b109a 0x22c46985690a66 0xf7c46788db11c6)))))))) (q (q (q (q (q (q (q (w 0x2492018c057004a 0x23545c28f8d0c1e 0x52446b80e11536 0x6e444e88b506ca) (w 0x233c2f585db037e 0x23742d4880511c6 0x14cc43585690e82 0xf7c2b5884d0142)) (q (w 0x2c940708c2a8117 0x7c3ef40e187be 0x52445a802b1856 0x22c46980e111ae) (w 0x1d04435884d0142 0x15a4299856b100a 0x236c47188dd0b52 0xc42f583df119e))) (q (q (w 0x47200fc057004a 0x176c0dc88cf0866 0x22e25d87668063 0x2644e540e1886a) (w 0x23544b68d8b0856 0x4743d3881f01c2 0xc446985690ad6 0x236c2ed81bf0372)) (q (w 0x2bc2018c3df119e 0x235c4bf85d50c62 0x1d0443588b50292 0x15a429981b9100a) (w 0x233c46e85db0b52 0x15c00f80318062 0x34b4376401f804a 0x2134076859b064a)))) (q (q (q (w 0x294c38a885b10d6 0x29ac299856b0ada 0x233c2a582eb11be 0x22741b281b9116a) (w 0x15e47185db037e 0x25b47c680670fa9 0xd9446783df11aa 0x1ba033c8e3113a)) (q (w 0x1e9c1dc80ff1d5a 0x308c6a18db50e92 0x16a42b481090a1a 0x19c1a688d31396) (w 0xd9402b88d71f66 0x704610889d116a 0xbac2ed81bf0372 0x7c01285c30a96))) (q (q (w 0x15e47188df119e 0x19e1b28ab10431 0x8ac6a1807104bd 0x272c2ce8f8d0066) (w 0xd3464f88d512da 0x19c53883c10d9a 0x1d442d588dd119e 0x14cc435885b0b52)) (q (w 0x170c61081c107be 0x22741b281b9116a 0xce47185db037e 0x1e3401983e100bd) (w 0xce2ed81c10ad2 0x15e00f802500ae 0xfa2033c27703e9 0xa44465406f84ee))))) (q (q (q (q (w 0x38613b8a2280e3 0x30fa076c27718bd 0x9dc62640ff84ee 0x5be4b088ca82c3) (w 0x2c5a0bac27718c9 0x9dc6b3419b84ee 0x6c66fe88ca834b 0x38320dac2771ca1)) (q (w 0x9dc61241b984ee 0x6fe13b86bc8377 0x219a0fac2771625 0x9dc104420b84ee) (w 0x7c60f888ca8413 0xb6204dc09b1195 0x9dc16e421984ee 0x92613b85228487))) (q (q (w 0x232a12cc2771501 0x337c465425f8576 0xa2e1e788ca84e7 0x232a148c2770a0d) (w 0x734465429b92ee 0x5e613b8178839b 0x17a150c2db1195 0xa446a405f84ee)) (q (w 0x236c09888de84ef 0xad601288d911c6 0x34c27081050839 0x2a1c59385430fd2) (w 0x6fc46985a90592 0x17b41758a6b1396 0x153c31f88db119e 0xaee2b1868311c6)))) (q (q (q (w 0x10a433087331d01 0x8a453481d90cb6 0x1a742ef822104a6 0x7740df87891172) (w 0x15a43d3853310d6 0x272c23f856b103e 0x236c46780350112 0xaf6012827711c6)) (q (w 0x272c7768543031d 0x2cdc59380d3020a 0x1fd440f82bd11a6 0x18fc46d88cf0ad6) (w 0xad415d88e30a9e 0xaee012827711b2 0x33da15eca6b1b0d 0x6ac307875d1ba6))) (q (q (w 0xb161f580ad17d6 0x2c605a80b10505 0x77405882c51111 0x22f415e89cb0c9e) (w 0x15ac08f878d109a 0xaec46b81670ad2 0x9dc01488e3056a 0x236c46c88cf004a)) (q (w 0x2ae45ed41678c7e 0x6fc6c888d306a6 0xafc02542bb8bda 0x1a7430a86130e6a) (w 0x7745ed80931b22 0x2eb44e680511396 0x362c4fa8e5716ea 0xfac2f68c7b11a6)))))) (q (q (q (q (q (w 0x202c37088db0052 0x15a43d3853310d6 0x1fa42b5881f0fea 0x237c13b88d90b52) (w 0x29a420c8aca8097 0x46c46981bf0bbe 0x236c467804b1396 0x9413b856b103e)) (q (w 0x136c347404b82ce 0xdd40d58615055e 0x3d2c39687ad0ebe 0x7746c88341020a) (w 0x5340a586cb1396 0x139468e8d8715ae 0x5a413b83eb05d6 0x183c2ef8cf68297))) (q (q (w 0x2d7c3408c5d1a52 0xabe1c680291ee6 0x350c1a28efd0d1d 0x9dc1c682af130a) (w 0xabe4e588df11b6 0x1a9442a8bbf0e0d 0x107c26f808105c6 0x2b5c1a0833f1a02)) (q (w 0x227454e8551175a 0x77408d88d3055e 0x2e3408e814b1396 0x233c46f804b11ae) (w 0x20fc40586e111b6 0x15a43d3853310d6 0x15ac426881f0fea 0x59c012827711b2)))) (q (q (q (w 0x1e9c15d88ce8097 0x9dc2b5881f0ad2 0x940b389cb03ba 0xa24088408191b6) (w 0x9dc040811b11a6 0x12c4e588db119e 0x3da040c02502ce 0x2c4469834504ce)) (q (w 0x1c9c3ae81ab0b72 0x4841a0814d020a 0xa41f582eb1a3a 0x1fa43c685331016) (w 0x272c0ee869d0b52 0x15a43d388db032a 0x4740b48b8d11ae 0x12c46c88cf0102))) (q (q (w 0x3de012827702ce 0xe341ed8c4918b9 0x37841a98f848223 0x2a747b7833f05aa) (w 0x46c46982890222 0x774040811d01ee 0x15a43d3804b1396 0x9413b819502ce)) (q (w 0x12e46d88d9119e 0x2243448a9b1029 0xa44e581dd0e72 0x15a43c688dd11b6) (w 0xad401288cf0096 0xefc15f870c8103 0x1864532873504b6 0x2f6c2a18da50c2e))))) (q (q (q (q (w 0x4144e5822b10ca 0x234c59b86d101a6 0x21ac46e88db0102 0x15a43a0878d0a66) (w 0x12c2b5881f0fea 0x2364471854f119e 0x36a2040c02504ee 0x10345f580c90046)) (q (w 0xa5c04480af1112 0x272c0ee88650e72 0x237446d8029032a 0x233c02585690f1a) (w 0x8e04082b5004a 0x272c26480911651 0x59440482c1084a 0x8c4698d8b08ca))) (q (q (w 0x238c2a7808111ae 0x202c46e88db11b2 0x1fa42b587f50a66 0x12c01282770b52) (w 0xe841d781da8047 0x1e9c3c6830d1432 0x15ac3fa85690e82 0x237446780d90456)) (q (w 0x14422284148103 0x198c4c6864b075e 0x350c1548081171a 0x8ac43287390d3a) (w 0x65425689cb03ba 0x21ac46e88db11b2 0x15a43d3878d0a66 0x233c025856d151e)))) (q (q (q (w 0x36646f802504ee 0xa8c20483af1735 0x21940498297053a 0x22741c689cb0456) (w 0x395c5ba8bad00a2 0x237c06c88d31b16 0x237446d88d9032a 0x1fd42b487410f1a)) (q (w 0x9dc2d487e90ad6 0x8c467804b004a 0x289424684c08047 0x222434486990102) (w 0x1ce414b80af0112 0x6544e581dd10ca 0x237446d88d90052 0x233c02585690f1a))) (q (q (w 0x2f6a040c023004a 0x234c4e5886515de 0x1e3440f80230102 0x12c46e85690ad6) (w 0x9413b88cf11b6 0x12e27281f88047 0x2060df83311321 0x1d411183bf0739)) (q (w 0x1e9c3a0884d06b2 0xbac2b4856b09da 0x9dc471854f14d6 0x23644e585f1004a) (w 0x8c2a588cf0c7e 0x2061fe808080eb 0x1024307829718a1 0x91a057c38d18ba))))))) (q (q (q (q (q (q (w 0x106c0ea832706ae 0x2a745d681211982 0x20fc1758195113a 0x15ac3fa85690f4e) (w 0x9dc299880b139a 0x20446989f5015e 0x233c1758195177a 0x237c2a5856b109a)) (q (w 0xf041c681248103 0x236445a8d0f0b32 0x36655c868e815f 0x21ac057808111b1) (w 0x272c4678dcf0a66 0x2060118075004a 0x2a744ad83531981 0x2ef4040862518ba))) (q (q (w 0x1d44678dcf015e 0x8c2a5853310d6 0xe62040c02504ee 0x12c68e8103029a) (w 0x15ac426808111ae 0xbac31f85f104ee 0x8c467854b00ea 0x1344d6404b804a)) (q (w 0x1d542048151052e 0x13b43b284e906a6 0x29ac1738a131096 0x1e34299886b0ac6) (w 0x238c2b5884d0ad2 0x235a03ac859075e 0x3ab40b58075057a 0x6541758cc510b2)))) (q (q (q (w 0x21342b487a711ba 0x2364471854f0ad6 0x5ac42c407584ee 0xb8442c40819432) (w 0x972057c3bf051a 0x1934035870519e6 0x1ddc0d585e51c5a 0x3ab43b2872f0ebe)) (q (w 0x1e9c50c88590a52 0x1d046d2856d151e 0x3de11582770ad2 0x10241a980791249) (w 0x2e8409a407985aa 0x15f40c6845f01ea 0x38b438085368223 0x2ecc20485df06a6))) (q (q (w 0x238c2b68a8f148a 0x102403d80848243 0x4840e7838301ea 0x8ac08881430602) (w 0xb8403c849702c6 0xfac0b48bbd01ee 0x158c46c854f032a 0x2bc6f388df1dc6)) (q (w 0x238c2f8807510d6 0x2a3c299883f11ba 0x350203dc2770ada 0x356c2cc8c9f05aa) (w 0x379c46f807b116a 0x237446c85f1015e 0x2a3c299886b107e 0x12c03a88e30ada))))) (q (q (q (q (w 0x8c01289cb119e 0x28d43f083a480f7 0x2042df81ff08be 0x3ecc0cf8b050b16) (w 0x15a43c688dd116a 0x15b450d856b0fea 0x235c13b88d90a9e 0x379c1df898c8103)) (q (w 0x222405a8d0c810b 0x237c7718bbd00f2 0x2045c688bd010a 0x153c03a807b11ae) (w 0x8c2f8819511c6 0x20fc46e88d9119e 0x15a43c6853310d6 0x12c4e5856d151e))) (q (q (w 0x2d5203ac02504ee 0x373c04a80ff0c1e 0x177c104883f198a 0xf7c2b68a8f1c5a) (w 0x1e6467853302f2 0x7541b08101067d 0x20643b087370356 0x1e42f280af102e)) (q (w 0x177c10485c5015a 0x5e46d28e2d011e 0x17c40ca83df07d6 0x233c46e822b11b2) (w 0x1e9c299886b107e 0x15b454785690e82 0x9413b804b1396 0x227203cc02300ea)))) (q (q (q (w 0x102420c838d175a 0x183c5b18297097a 0x8242e280f901fe 0xebc2ef88d308be) (w 0x1c347168a930c96 0x1e446b8b8d02f2 0x21ac3fa8a8f00ea 0x14cc2b5856d107e)) (q (w 0x236402588dd0456 0x9dc0ca83df119e 0x8e4e58023004a 0x372c2f182eb165d) (w 0x29ac2f240258be2 0x26fc0e482ff1426 0x396c40b80250cc6 0x186c30e886b109a))) (q (q (w 0x10c299856b1066 0x17c44698879109e 0x9dc471854f11be 0x177c7a085e8804b) (w 0xf7c01188cc8087 0xa143ef80648047 0x25fa025c02308fe 0x12c0118033003a)) (q (w 0xce618897e803b 0x7c011804b003a 0x233c4ee811c803b 0x8a00ec01d0046) (w 0x740ca804b8bb6 0x8c7018056803b 0x8c701801e80af 0xd9406288d4803f)))))) (q (q (q (q (q (w 0x1374592889d0a52 0x7c2a582eb1096 0x15a42b587a7109a 0x196467802311c6) (w 0x362036c03100d9 0x308c4e58d430806 0x234c46f804b0382 0x194299883f003a)) (q (w 0x20e40dc404b8046 0x12c5ad89cb0d82 0x1b42a582eb1b9e 0x233c032856b109a) (w 0x15a025c02307be 0x7c02580230066 0x5243ef88b48067 0x21ac46e808311ae))) (q (q (w 0x1d042d488050a66 0x30c446780330ad2 0x7c011804b00ae 0x12c58a805e803f) (w 0x8c75789cb003a 0x740598030803b 0x233400f80230096 0x4c4546401d87be)) (q (w 0x7446888cf076e 0xedc2b288d6803f 0x23440ab88ce8047 0x3a0c5e94031803a) (w 0xc46e387fb086e 0x7446888d9000e 0x12e0ab88d08067 0x1b3430b849b1075)))) (q (q (q (w 0x22f4492871b04b6 0x153c1db8cf10b6e 0x235c5c6804b04ee 0x238c46c863f0066) (w 0x2344467895511b6 0x2d6434b4033803a 0x14dc288821b0b92 0x3cec2a78bf90c1e)) (q (w 0x216c3fc8277052e 0x14cc2d48a8d19e2 0x7c46f803311a6 0x236c4688955076e) (w 0xccc46788d911c6 0xedc546401f803a 0xf1414c8cf08067 0x15e2818c1a8097))) (q (q (w 0x380c018c3330061 0x30cc18e401f803e 0x234202fc6fd0df2 0x31e40e84065803a) (w 0x74037406d8226 0x13c0c240758666 0x1e647f88b9133a 0x95411a80d11b99)) (q (w 0xcec19f804f0022 0x77445c899d1b22 0x206608814080f7 0x216153807b13ed) (w 0x23cc156835500f1 0x23dc48180a3054e 0x1e3429987bb003a 0x43403240798ad2))))) (q (q (q (q (w 0x38a047c8cf0c7e 0x25623f8e83175e 0x1e4051c1e900c9 0x29203cc63f011e) (w 0x1d0c56e871b0442 0x139446888d9171a 0x296175827711ae 0x390c38d858317c9)) (q (w 0x50c32b89470cc2 0xedc3a188f50442 0x7446782eb11a2 0x4a2059c0790bda) (w 0x1cbc393881909d2 0x176c05940b58e6e 0xe7c39340b3832a 0x14c41a0869d020a))) (q (q (w 0x1e60598078818b 0x236c059cd791595 0x80c1aa8c27066a 0x177c1db874b179e) (w 0x14cc3dd863f012a 0x15ac40f85690e82 0x237c09b88d881b3 0x366467806501b2)) (q (w 0x1ab4188805b11a9 0x237c46c88d3196e 0x80c1aa8c27066e 0x18fc1db874b179e) (w 0x1d04299880b0f76 0x7b42d487f90ad2 0x233c032807901b2 0x28e05188ce81b3)))) (q (q (q (w 0x260444e40d981b2 0x3d61db807d02ee 0x1eec06c801d11a2 0x243206cc8cf0a66) (w 0xd207bc90919ca 0x3e600e87fb02fe 0x2aec566828b03a1 0x23645d185b70d82)) (q (w 0x27e446b8065076e 0x744bc88cf0ff6 0x1e406c80f9003e 0x1c6c335871081f3) (w 0x273427785c70a9a 0x9dc21188df13ea 0x18fc2b188d111b2 0x1fe43f485331016))) (q (q (w 0x40646988db0b52 0x153432d8e6d10a9 0x273422f84610cc2 0x16dc5ba871b10f2) (w 0x9dc46f8dbf13ea 0x15a43a085331016 0x23641db85a90fd2 0x234c08088d711a2)) (q (w 0x1b8400e88db119e 0x3e400f80d900f2 0x6fc2ef80b281f3 0x111416983428167) (w 0x9fc45c82210452 0x2b446f8dbf054e 0x9dc0ee869d0ff6 0x234446c83b711ae))))))))) (q (q (q (q (q (q (q (w 0x77408d88d30166 0x1e400e88db119e 0x14cc43580d904ee 0x20142b487a70f1a) (w 0x3e42b5881f0b52 0x1e470180d880f3 0x2ce31f810c80f3 0x16dc22886c9032d)) (q (w 0x23646df8bab0fa2 0x33c0b4875302a2 0x4241cf83410e5e 0xa6414f835511ea) (w 0x1d2c5e783b703ba 0xbac05981bf11b6 0x14cc43587bb119e 0x1942b487410f4e))) (q (q (w 0x162429640b38bda 0x33e299886b0f76 0x2f3c14b83530345 0x14cc3dd80650e96) (w 0x2cc00f80790512 0x19d414d40b3919e 0x20ec3d78e5281b3 0x4062a687da81f3)) (q (w 0x1fea084c3db1e2d 0x74059806f0302 0x3a7a059c0790666 0x176c36b897f017a) (w 0x20e6fa8082817b 0x34dc6d78c051d3d 0x65446788d10106 0x2f42ea85830bb6)))) (q (q (q (w 0x7c03c80b30bda 0x84c1c84083803a 0x3640e840bd8386 0x20c0c080bd1746) (w 0x7436b85db0baa 0x1e4059801f0666 0x20e199801d00de 0x2ce25d89ef082d)) (q (w 0x117c38d8c390965 0x88432b865f0cc2 0x16a43f488d10e86 0x233c469842305d6) (w 0x74047827711b6 0xf6205ec5ed0106 0x42206cc32d042a 0x79c0d88bf718b6))) (q (q (w 0x236c6c586088223 0x2f3c1ad8355184e 0x4442ef83b70e96 0x1eec31f80d911aa) (w 0x207c2b487410a66 0x19404188cf0ad6 0x36605e801f00f2 0x233c06c807d1139)) (q (w 0x33c46b40d980ca 0x19446788d90223 0x54206cc01f01b2 0xe7c08181050eae) (w 0x15a43a0850d1006 0x79c0d881d08237 0x42433a8b52823b 0x17e43078c450d2a))))) (q (q (q (q (w 0x25c0e6811d0bbe 0x108c2b5881f11b2 0x236c3fd89f911a6 0x7405e80d904ee) (w 0x1d4041801f00f2 0x13dc409852480f3 0x1d404740838da6 0x160c29688d080eb)) (q (w 0x21ac3dd801d0baa 0x7c03c88cf0a66 0x234200fc0791c06 0x18fc46f88cf0256) (w 0x7f40b84079803a 0x29bc6c883b30762 0xbac2b487a7151a 0x1d8c1d9839e817b))) (q (q (w 0x248c0f187710e56 0x414081861d0d8e 0x249429b87b10f4e 0x7402285690a1a) (w 0xff44a240d985d6 0x8e01188e2823b 0x364536852b1095 0x250c13b80450a1a)) (q (w 0xbac00e88d10666 0x17c447188df119e 0x39a06cc079003e 0x292c4b2887b0b06) (w 0x28841db8d030f76 0x238c4a18a6b0046 0x236417588d10666 0x39e2a78d028047)))) (q (q (q (w 0x250c073802311a9 0x2364468833311c6 0x39e2a784ec8047 0x250c46c802304ee) (w 0x3e2011c33311c6 0x1eec2898561093a 0xedc68183031496 0xac44e8a6b1442)) (q (w 0xbac47186830c7e 0xcf40e2823281f3 0x5c39987730efa 0x5143ce87af1372) (w 0xcbc20987bb028e 0x3e445a83b510d2 0xbac47185f10c7e 0x233c46880231c06))) (q (q (w 0x7c19988e31286 0x2fea00bc0d9003a 0x2c3c3dc402388fe 0xedc3e287a70e82) (w 0x3e60828d1081b3 0x2554090c0d90ad1 0x5c00e833300ca 0x5e00f854b119e)) (q (w 0xe72092c2a70d15 0x26c4a84129876e 0x65401487fb13f2 0x6ec038888f011e) (w 0x7404a8c470d02 0x9944514071803e 0x2f2c0178c550712 0x18946d183ed0c0a)))))) (q (q (q (q (q (w 0xbe00f801700e2 0x29ec0b081f10019 0x2e941e68baf1a7e 0x7c0178bf708f2) (w 0x1b0467a8c8c805f 0x23c17589f90d56 0xbc2ef801d119e 0x5c2b5884d003e)) (q (w 0xbe199801d00de 0x1be052804311ad 0xedc17c87b50739 0x139417588d1171a) (w 0x21445c686b880e3 0x1c411086570086 0x117c46788d709ca 0x235400f802f003a))) (q (q (w 0x23443a0812880e3 0xbac46b804310a6 0x195432d8221119e 0x741a688d500e2) (w 0x10e340802f003e 0x243a038c13b11f9 0x18fc00e810d01ee 0x10c017807180e2)) (q (w 0x213403782768087 0x1be00f801d0ad6 0x10e02188cf005e 0x10c0b7801d0439) (w 0x740b787fb005e 0x1bc46740438086 0xbc021807100df 0x10c03780a28087)))) (q (q (q (w 0x33d45a94043805e 0x2e345b940719e16 0xbc00e88d111b2 0xbe00f8043002e) (w 0x2aba047c25f15d1 0x233a04ac6250a12 0x2544fc402f805e 0x7c021801d005e)) (q (w 0x1eec1e4402f802e 0x11342e040438a66 0x1e204ac7e30fa6 0xbc00f801713b2) (w 0x1e608e800c802f 0x14c1aa835b0ef5 0xedc3a188030236 0x6842b182770c7e))) (q (q (w 0x3e41cf80b480a7 0x21341f7835506b6 0x15ac09087a70e82 0x9dc31f80530ad2) (w 0x19446788d905d6 0x5c01782510be2 0x1bc00b402f803e 0x74c7b44017805e)) (q (w 0x1d47018016805f 0x189462985d6802f 0x1be27d8ca280a7 0x5e00f80170a95) (w 0x2c0378259082d 0xbfc0548e968017 0x2d3453886ad0d96 0xab446d88d91456))))) (q (q (q (q (w 0x1eec46f88d1021a 0x15b45478533107e 0x5c00e88cf05d6 0x12641f9811a803f) (w 0x1b2c46888df076e 0x17843558f410d86 0x9dc175856b109a 0x236c46789ab02d2)) (q (w 0x5c00e801f11ba 0x14cc3dd80f4803f 0x233c00f801d11a2 0x1bc701801e80df) (w 0x21943428e2c803f 0x245448982df11d6 0x7447b83331222 0x15ac40f85690f1a))) (q (q (w 0x7c00b856d151e 0x22425f88f880df 0x6cc20c845f0962 0x240c0ee8a6915ca) (w 0x1e3447f87231202 0x2a3c2b5881f0ad2 0x1bc00f80170ada 0x5c439894880eb)) (q (w 0x29603a806f003e 0x2a6175822b0e85 0xedc0ee80c504ed 0x2a44a080a501b2) (w 0x7c037807505d6 0x15a43c687a70e82 0x744aa401f802e 0x1be2f880bd0666)))) (q (q (q (w 0x198c03ace4b0e11 0x14cc43588df076e 0x17c405e8353021a 0x7c467806500de) (w 0xedc00b80e8803f 0x158c099406f919e 0x1b2c24c83f30236 0x26ac0b4827715b2)) (q (w 0x1b8446f82eb076e 0x7446e806500de 0x1be00f88cf002e 0xedc4c685830bad) (w 0x19446e88df014b 0x7c0ca88cf00de 0x7e00b853310d6 0x754532406f8146))) (q (q (w 0x9fc1d883b30206 0x331442c804d041a 0x1e3446e8a730456 0x15a43d382eb01f2) (w 0x237c1538277002e 0x1bc00f8065119e 0xf1441f8ba6803f 0x1efc479853306aa)) (q (w 0x225a037c8ed054e 0xd6c4358f0f18d2 0x23cc29984d709a6 0x23b4153885f0f7e) (w 0x134c40e40b58cc6 0x236409188da817b 0x379a062c8df04ee 0x312057c919015e))))))) (q (q (q (q (q (q (w 0x31600e80310666 0xa5415084f713f9 0x1d0409987fb076e 0x153c37786c10ad2) (w 0x14cc42d88dd04ee 0x31403288e319d2 0x7c467801d0062 0x36646c88df002e)) (q (w 0x31406c802511b1 0x2452012c031119e 0x17c405d80af815e 0x21ac2b68a8f018a) (w 0x23740128533107e 0x7400f88cf002e 0x1ccc227811881b3 0xba4732882700d6))) (q (q (w 0xa6414f83011a7a 0x36943a18f3b0dde 0x253c4948719076e 0x8ac13b802901b2) (w 0x1d0442d8b770ff2 0x3142f880af19d2 0x20fc435856d151e 0x233c01888dd0a66)) (q (w 0x7400b8569003e 0x2ec49e406b804a 0x3142f880af00d6 0x15b441f886b151e) (w 0x7446e80250a66 0x9600b88cf003e 0x1b4c2d284f70a49 0x10842fe406b8542)))) (q (q (q (w 0x2efc342894103c2 0x3cc2c8877b1736 0x1d0435682ab0172 0x1d2c2b5881f0ad2) (w 0x2f3c1ad8355076e 0x3ac2057c5330f76 0x1a1440c8941066a 0x2e465b80f3073e)) (q (w 0x207c2b48741015e 0xd541db874b0ad6 0x237c29987bb179e 0x1b8400b88cf003e) (w 0x247a057c065004a 0x2264394806b012a 0x1a1c7a188c3115a 0x16642c885890b2a))) (q (q (w 0xac405c8cb701e6 0x1fa43a586e10d5a 0xd5446f83b70b52 0x9405783b7151a) (w 0x233c032807d003e 0x1ae05188d9002e 0xfcc05c82e30235 0x34942e4858910be)) (q (w 0x9dc1db81a10cc6 0x1b8446c88dd11be 0x5c00f88cf004a 0x452012c06b00ca) (w 0x744ac831b036e 0x941998065119e 0x1f6674803280d7 0x7c46f80f311b9))))) (q (q (q (q (w 0x1b8400b8065119e 0x29446e401f80d6 0x11450588df11a2 0x65401288cf003a) (w 0x188a00fc017003e 0xa644ce40259806 0x374537406b844a 0x29606b8150812b)) (q (w 0x1aba057c0170181 0x28ac067812f014a 0x7243ac88d911b6 0x1d0c47a839f04a6) (w 0xd541ad83b70e96 0x1d04468803306a6 0x15ac42682eb0ad2 0x2bc00b801d119e))) (q (q (w 0x39143ac8150814b 0xedc08d823911ea 0x2344274822f0846 0xbfc35586af11a6) (w 0x17845ee81690302 0x7446d89ab0ff6 0x29446e8277003e 0x15b4547856b109a)) (q (w 0x29646782eb002e 0x233c05280a911a1 0x29600b88dd003a 0x2d32050c0170141) (w 0x28401983531c96 0x233c1758065003a 0x28600b856b109a 0x2840ca85db0149)))) (q (q (q (w 0xf0c14f8afe8143 0xfdc537833b067e 0x15a43d385330f76 0x10646378cce814b) (w 0x1d2054c4c30982 0xa5c1a986990cc2 0x1f41db874b179e 0x14cc43587bb00ca)) (q (w 0x1c6a03ac01f119e 0xacc10d86690b92 0x81429b86cf0d9a 0x3cec2a787b911a6) (w 0x238c4aa8181015a 0xccc3fd88db11b2 0x14cc42d87bb0d06 0x5c00f88dd04ee))) (q (q (w 0x233c00e806500ea 0xcfc0088a6080fb 0x1e2418082e91a6a 0x1c643a18da503ba) (w 0xccc46d8955076e 0x8ac2b487410f4e 0x237400e88cf00fa 0x3203ec065002e)) (q (w 0x19fc64383d50a06 0x4e477782730136 0x27e44bc81950186 0x19fa04dc7fb012e) (w 0x22472c80c700fe 0x235c23282c10d32 0x60404b88d30136 0x17ac4bc87fb11b6)))))) (q (q (q (q (q (w 0x7446e8277032a 0x1d400b80a1003e 0x7bc222407d80fa 0xba469a804d067e) (w 0x7743c4830107e6 0xedc38c87431b4a 0x1e9c3fd88db015a 0x1f411585690e82)) (q (w 0x7446e8065119e 0x1d2026c075002e 0x1aca026c04d1c06 0x2bb479d40758186) (w 0xa5c13b853310b6 0x1f470188d880fb 0xccc4aa88e31876 0x7c29987bb003a))) (q (q (w 0x22ba018c0650062 0xd8c0ea8925040a 0x1f3422785d280fb 0x25e14c8d3d104e) (w 0x23a04dcb8705a1 0xc419985ef0412 0xd9c00f8017009a 0x5e00f804d0062)) (q (w 0x5c466401f82f6 0x136278853c8063 0x238c70183770305 0x286051801e811f) (w 0x2222051c031011e 0xac6148885036e 0x2222057c01d11a2 0xfe444e82a51302)))) (q (q (q (w 0x2bc45a83b50332 0x234446788e3003e 0x2be00e85330f76 0x23545d8832b1b7d) (w 0x16a44e888e305e2 0x2bc46c8017119a 0x117c6a9864a8173 0x1145478cfb166a)) (q (w 0x28c05788d902be 0x8ac00b88cd11c6 0x233c00f80b911ba 0x27414840a3803a) (w 0x57c05c80a30112 0x15a43c680af11b2 0x7c00b88cd11c6 0x23c46640a3803a))) (q (q (w 0x38a047c0170146 0x1f4449988d70b06 0x152c46c8241076e 0x23c47188cf11a2) (w 0x2fc7c640a3803a 0x235c272823b0a6a 0x237c1a6828711aa 0x233c468854b10e6)) (q (w 0x7400f808f11c6 0x189c1378dbe8173 0x90467683b71266 0x237c05c88d90146) (w 0x23c00f854b10e6 0x233446888cf11c6 0x35ca051c01d002e 0x10ec4f5823108be))))) (q (q (q (q (w 0x40a840b98456 0x1cdc3a7875900b6 0xa6414f8d3d01aa 0x2a8c49889d50602) (w 0xedc3a580ab0e86 0x1e3454780b911aa 0x89c3fc89d10f76 0x16a429985690ada)) (q (w 0x234405188dd0456 0x90400b801f119e 0x600e88e3011e 0x600080af11b1) (w 0x29ac1db85bd0695 0xae412088d71b7e 0x233c47189ab11b2 0x152c000827711a2))) (q (q (w 0x6542ed801d011e 0x1064118405b8002 0x3ac46b85ef1606 0x1fe413b88d1119e) (w 0x23742b4878d0b52 0x5c466801f00b6 0x23c46c82410002 0x15a047c01d11c6)) (q (w 0x15e003800d1d9a 0x26dc1b6829f1875 0x16dc38d83130cd2 0x23c02b88d71b7e) (w 0xc04170814301aa 0xddc46c83b70e86 0x234447189f91356 0x14cc3dd88cf0456)))) (q (q (q (w 0x400f805b11ba 0x176c00e8017119a 0x105a000c001032a 0x3cf401f88c719a2) (w 0x3408589b301de 0xa40ca813d131e 0x27e41c087fb1356 0x4f4003807880af)) (q (w 0x401880571356 0x15341a2405b803a 0x27440a687db09ae 0x16a451386c9092a) (w 0x36fc2db8add0e36 0x1941db88df11b2 0x9dc31f84ad09ca 0x28402d88d7119e))) (w 0xf3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16644694202),(1,7342531893376476957884493351698472),(2,220453289410566),(3,14698537099),(5,5050901891439676725387322205290543),(9,517972787932028935),(11,1523767),(13,14161666199),(14,1581242),(15,1523758),(17,71032472540147878844317811),(18,36271907132028932963270696),(20,1761313),(21,15100780697),(23,127558851551271),(24,1523894),(25,35738087784480),(26,129207314800782),(28,940948080690393988921551192117),(29,16712007737),(32,54710497992602620552970380),(33,9187564043215508561952),(34,3408064),(35,465521978768795551508016021619),(36,11142869278674655764522),(37,35737886384173),(38,120410953392326),(41,9187564043226246807667),(43,616565172442532930399042461729),(44,105563854864417),(45,8670978641370436550689),(46,12886147105),(47,916150893189923075179802419250),(49,34457964923731832398725152),(50,1523776),(51,819747502366441519),(52,136905372401833),(53,91277847448042775972798509),(54,75261978671634284522160273),(55,34156139360236095259664416),(56,1121528813869957273),(58,5050916749138848456519006734114930),(59,1612416774937829446),(60,8855495624452212211827),(61,51513710409124042249651836107134205999),(62,4464508412844644319273),(64,55616491367525792491831430),(65,75263712904279538611200114),(66,435612943369210359391100203294945976967215),(67,36573585112554983955726376),(69,75264524637605817912770675),(70,85771571175457),(74,9187564043215508537376),(75,31240868792888314689176574866795672119724833382447),(76,7261870192064704909931283600498710),(77,33853797224871844670578728),(79,1040445319886348313),(80,16107651104),(82,2312355644552888195237923017506848),(83,1085496168627691662),(84,108207753240108960928555046),(88,11142198237931459846161),(89,616566985831239838743653875827),(90,282284485059510932626704031776),(91,4766938251050645703121184612245618),(94,2454451369135306780012339681165352),(95,15100747804),(97,1121520566727778418),(101,8486484176286730051672),(103,9186915447903353266208),(109,123709890822259),(111,581898015048859899945064489075),(112,932353984181616687),(114,93696215596118192817561625),(115,544998783340699704),(118,9187564045425672339503),(120,9187564043222757023858),(125,479173070185680136428511368532915827367968),(127,8560329705972183662639),(128,2150175605256508026951318419103754),(132,1121528812058116210),(136,9187460386756799979552),(137,9187293788211378331798),(139,8338914727846504489074),(142,8671010166567827906707),(146,13577312604388730609711),(147,289705475539051487867500118022),(150,826971452515142071626267508750),(151,1121497468795052061),(153,8265123235301346336827),(154,58830449360938),(158,136903090692231),(167,2139948428184489377798),(170,120410952900755),(174,986399381619105906),(175,1035928528602734689),(182,66195440839381188409868402),(185,282269976215510471314218762272),(186,1121528813870399535),(190,6973661979718022447240),(195,36574286124867380446691360),(196,34458333755015120319537184),(197,8634067138824708964486),(199,4206335084793312657414),(200,9187564045423726747762),(201,1396214294534086694),(205,8670987639222432776239),(206,13892698183),(210,8523413684433464639535),(211,240187873598638334005766987798),(218,594269253642724651172554178607),(219,15100780689),(221,8707921672960638025775),(222,15533194368767754649647),(223,8670987648569691291695),(227,18943669410322057190275958781503733807),(228,222104838832168),(235,1117010361842286614),(236,13208413748962376736809),(239,34759827421229969580310534),(242,747804643539490373091471999016),(247,1751943688910684175),(250,1035925232282550319),(251,55315034689386229911437448),(260,9187564043226314096687),(261,126455045496879),(263,69821590910728050070388750),(264,1540279456911474758),(267,4462669910881929874801519177597066),(268,1080969475833339951),(271,34760196392147388622708762),(279,13355924648407215857675),(283,8597196169775274377330),(284,517972787932479526),(289,594269253827250646951142686767),(292,8486470640196463542319),(293,1558296054712582170),(294,560846487607681651636061299331575784505376),(295,66497598507309101627875467),(304,1585320400450592800),(305,7139648364731692623850642025480217),(306,120960977658003),(308,8892109852585470599310),(310,123323420545418165305860128),(312,11142698203465828917290),(314,8892371075658583056529),(315,704545),(319,11142342363015744405542),(323,1058472921126363343),(324,1085496716705767610),(327,1116998272919207993),(329,1558296054712647706),(342,11806425149669825126432),(347,1058466322848481437),(352,463918595677175822),(353,527426233476203905599208038538),(355,2454456322407063994486083683835944),(356,36574249298940924623773773),(371,517972784979550255),(375,2332732137901609417499431710023690),(378,34155991682703462462791694),(380,1558296054712647754),(381,1116998272918356000),(382,9187428909396083916950),(383,1630361895557357613),(384,481918149437284378),(385,4280131049598526881824),(386,819754100241612915),(387,837768498751094899),(388,8744279144233257336864),(399,8080218903068191186971),(401,792352958149339777467081490464),(404,136905372786869),(405,871580820129416288927610495008),(418,1585320401323098192),(419,4464621016031213133857),(422,15503909071),(437,292759817054060569),(440,1121523862712033394),(441,16175079624),(444,9187564043223428407410),(445,74959009171303100767199288),(446,542281211494560396289652293646),(452,9187564043225844105331),(453,75264524642103917632733299),(457,136905372786745),(468,12766200854575686836250),(477,2292177235514464762587265301037062),(488,9187537021628080119922),(490,986401031759044747),(493,136903493353586),(502,75264524660127114852950131),(506,1441187618913452080),(508,1441187618913386528),(511,1053962173397303378),(518,8892384605701469159600),(530,103375480398456633684475911),(531,1540278906820018198),(533,47834259308566),(535,9150670511638856605755),(542,55314997849942927288221841),(579,436892599731879950),(584,1504246261309030414),(592,3539127),(601,1504246261309063238),(602,32342566095827116572925966),(603,13577312604387119996975),(604,837748699890573344),(605,136905372541043),(610,9150666030035836985376),(630,66528171720760),(634,13893189647),(641,120410684416114),(646,30790016974870),(656,11806780984072058822688),(662,114859759901043834822811680),(665,413),(667,66528238829624),(677,15772475506),(692,432),(693,420),(706,1747449987975569480),(707,9187446934790850691186),(710,481935193746874447),(713,1837521980522823709),(724,428),(725,424),(726,35063091961364546388115530),(728,120410952876146),(732,100949106403997718168330257),(743,36574286205931623916429337),(756,129208120270962),(758,15436898419),(759,15705333875),(784,36271648864101102147436584),(801,517973337956999210),(819,114860719424482289627127837),(824,33853944816841031007174696),(827,1058458625931321514),(838,1657386792527724592),(857,616566985978863333128791556303),(858,9187537010630480781426),(866,13872496542212319518776),(882,940945655496914586780666634288),(884,4132543599405718667321),(885,1693419988130267224),(886,1693419988130267192),(887,1693419988130136120),(899,208914994790492),(900,208914994790460),(902,208914457788476),(911,72846488039983529633185824),(914,458071970269077539887304269856),(920,34456525915544702910005266),(921,222652312666118),(922,224851335921670),(923,224853617901608),(925,3449143),(926,118211393167499),(928,3547451),(929,35738087735338),(933,35738087718944),(947,1035951623783432392),(956,164380478373928),(962,61149356163834651869991949892990918703),(964,463901001343385614),(965,255041945181199821217651351566),(966,3547439),(970,213310893555784),(972,36272091640008663909163026),(991,508942495779250208),(992,981848498025357409),(993,34760565381070958293868591),(994,3547457),(995,66528171753532),(999,222656742391880),(1000,53332421574688),(1004,19109802627395240610011181250073182240),(1011,3481935),(1012,3514703),(1013,297137346941367964621597106216),(1015,1085496716369961130),(1016,931039717331005828323848421448),(1018,3449175),(1020,3514711),(1021,123158188392481),(1023,1121531011081502901),(1026,3514715),(1037,9187564032777866510481),(1039,3449191),(1046,1085497256930926624),(1048,6789217058629136621704),(1049,3481963),(1050,864757652599996448),(1054,1117015858796429344),(1057,1121528814138458288),(1058,544988887400448032),(1060,19647258394225192691040270),(1062,3449203),(1067,127006882013353),(1068,481918149437308975),(1072,9187293788211378331784),(1086,35738154827808),(1090,292764765259038737),(1094,517972787932512298),(1096,12322934001327489499206),(1099,53332488683552),(1104,7084391982655930638369),(1111,26391433527334),(1113,11806461178467179749408),(1115,71335294367430789385797746),(1116,463901001410535438),(1118,544988887333396560),(1122,32989308600346),(1136,1121525515335147634),(1142,4464621008333423632416),(1144,12765664863547799822362),(1145,508942496047685664),(1154,12323339334091253866566),(1155,63779258589276),(1163,136905372393641),(1165,67706930240855147390500897),(1170,66527433523256),(1173,1441187618846277664),(1177,36574249231379233027620896),(1185,105565331071033),(1189,109411956121219791879364655),(1192,8523413693231168536710),(1194,136352328237113),(1195,3449209),(1201,1612416773058781282),(1204,277330306866150151540777033775),(1206,117659959230487),(1207,109412029908202684592807978),(1208,9150666050919712956463),(1212,12886179873),(1216,15100747921),(1220,3481959),(1221,1711434386572542012),(1227,109411771653782901061181479),(1228,1121528813467689075),(1230,11142297321521979711530),(1233,11806425149669892284448),(1235,12618090910408166268950),(1237,123158188490785),(1239,11142671148878353784846),(1241,55616380669045303061651592),(1242,842271545871089778),(1243,34456378341592113233592338),(1244,11437526296992653131814),(1248,986399382491603083),(1254,1585320400987529296),(1256,3514721),(1258,1441218405574549536),(1260,136905372786861),(1264,9187564045425672847533),(1265,544988887400505424),(1266,158882920235048),(1267,707150362641645626),(1272,3481903),(1274,131955220553809),(1276,123158188458017),(1277,4464621023177971605563),(1279,26297162157928486757777430),(1284,3579060206902842753046),(1285,3416445),(1290,19647258394225192422604814),(1293,3416411),(1301,128650578813027),(1307,3481969),(1308,3383659),(1309,113812741644303),(1318,67707483715237151939543073),(1319,113809252556943),(1320,1414190210337841178),(1329,136905372278937),(1330,1918659564040838266886),(1331,32340684347767820887670790),(1332,13208332681418425950255),(1333,16643956851),(1335,35737886392352),(1336,16108044397),(1338,11142887365091176865806),(1339,103367400792108542871592982),(1340,292764765258981393),(1341,129207784136843),(1342,129207784038539),(1350,35738154893344),(1351,3416427),(1354,16175136817),(1358,83568722632727),(1375,1914056233065988110),(1379,856683826994317094600625569815),(1383,14020966698481915174944),(1385,120410617782426),(1386,63145794518835847095676069033602940976),(1390,53332421525578),(1391,1441187618644819997),(1394,1630365194696540234),(1395,9187564045425673248975),(1396,136905372786864),(1398,16174678121),(1399,16174096433),(1408,12987016787981637378080),(1416,12987052816778052313120),(1421,168776242905094),(1422,1837521980254511180),(1426,15101075609),(1427,463919145969901590),(1436,11806208973588639514641),(1437,136902688047273),(1439,1035945575932575944),(1440,111225344855148633803726895),(1444,508965588275159088),(1447,1121523315976364201),(1448,1121520564311597170),(1451,13577312603837364183087),(1453,136905574195431),(1456,123708481183889),(1457,1657456619972001840),(1458,131954280636463),(1460,986403780672577675),(1466,100949475365906288218857546),(1467,3506368),(1469,1017933926738837618),(1470,1499182),(1474,132506856521932),(1476,1062978718434410635),(1478,15034171485),(1489,136901345615986),(1490,8670987648570161209459),(1493,123159932698656),(1508,1085496717980688557),(1509,75264524642109967228846195),(1511,1441187618846343200),(1512,11806425149670160719904),(1515,132503232192657),(1516,108203104088588605979025455),(1517,108202698242195238399959087),(1522,67707963330606158870315041),(1528,131954281414705),(1531,1085496717980950733),(1532,12618036865563303231567),(1533,8080637785666051260531),(1541,1058466873409495179),(1547,15054128484548048707616),(1548,118207768879242),(1551,11806461204855794393129),(1556,136349642924089),(1562,12618554794363924963398),(1563,121510733349021),(1565,1441257446357532720),(1570,132506923630797),(1571,1080993118353195178),(1575,1121523315976560841),(1576,62129386946608),(1577,136904768725107),(1578,1121528813870358643),(1587,292766964819165209),(1588,940870701837821535947617566792),(1589,118209782112370),(1590,136901480063090),(1598,11806208973589042167833),(1599,129758144053347),(1601,1017933924591100018),(1602,9187564045973415370897),(1605,1121520564580032626),(1608,120410952753266),(1609,4206335084795594637352),(1611,1049459124130234482),(1618,136901614207129),(1619,986399382491603098),(1620,1666395090622799925),(1622,9187564044872695849074),(1625,127007486197961),(1630,13892698187),(1631,13893156879),(1635,8670960626971792859293),(1638,54408155911279365730738318),(1639,132506856521931),(1643,522480784801194034),(1645,16712081577),(1646,132506721845357),(1648,8302030246898272804978),(1651,1666430276136091730),(1655,1116998272918454304),(1656,35738154893360),(1663,1058466323049701515),(1666,8892109854235006476424),(1682,62129588371516),(1683,10994750418568285085706),(1688,118209782145048),(1690,1747432393037717551),(1694,1819489987075645487),(1707,1531950),(1714,6125438744705404038538038238920710),(1717,1360178899908419598),(1718,124258908258418),(1719,6789122481387425939603),(1722,131957301944492),(1727,1058470171944542378),(1733,126457662332999),(1751,136905372827849),(1752,129207784546474),(1753,79170139185167),(1754,113259361722383),(1755,123152886276175),(1759,14630527069),(1765,15503081578),(1776,136905372278929),(1788,130304208887976),(1792,1058466873409249419),(1793,1843233),(1799,1085466478122467473),(1804,1121528814205984944),(1810,990912328639144093),(1829,16711614581),(1831,13355951674954057474095),(1835,100949475365906288218857486),(1837,222657614946376),(1840,747805852612901954708832616486),(1841,12081004585),(1842,4464639043075850993704),(1845,1842038771873669164),(1851,6125540256393235927987932551790632),(1852,127007485730951),(1857,129207314800775),(1863,1085496717511073962),(1869,15053088153034193207368),(1871,136905372541104),(1874,136905372786805),(1876,1612416773058781222),(1877,891425031574052344718489354278),(1878,11437526291494759424041),(1888,29319882544347378251866159),(1893,544988887333396512),(1894,100615582834826),(1895,7416419864085382987921),(1897,2877773149089082458118),(1898,1121523314298642585),(1900,7261399777570449922909246547361830),(1904,134154512908402),(1908,1711431636585504828),(1910,108202661326189092844003375),(1911,1121528812594897041),(1915,136905573703833),(1916,12618469225971206258775),(1925,136905372786872),(1940,8892389092256384262289),(1942,26297014516404308202872842),(1950,7859141725703172726934),(1958,113813011087375),(1984,120410953375858),(2012,11142698173774585741350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2568379 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x313c00580b70019 0x16c03c85e9169e 0x4f400f801d00ae 0x28401480010062) (w 0x5b2005c0a11c06 0x223202dc9f9000e 0x237411588db197a 0x1e3453a8089119e)) (q (w 0x237c153800b0ad2 0x1e600f801d11a2 0x1e4303860f16c5 0x14cc457883f03a6) (w 0x234446f82a70bde 0x2c46e822b003a 0x237a03cc8cf003e 0x26ac02d88dd0266))) (q (q (w 0x40188079027a 0x233c005801d0142 0x642005c0a11c06 0x2c018800108fe) (w 0x31ac39e800c80b7 0x4018813d0b0e 0x17ac08b807480f3 0x23e17e854080eb)) (q (w 0xa5c66784f51091 0x442051c62515d2 0x233c00085ed037e 0x7c46c801d11a2) (w 0x2ac02d81108157 0x7446888cf0002 0x1984416405b91b2 0x74468800b0c86)))) (q (q (q (w 0x16c46e822b11b6 0x442055c8cf003e 0xc402d80ab00ea 0x234446780010016) (w 0x234202dc8d9003a 0x74467805b0086 0x38202dc00b0002 0x36bc34c8447059a)) (q (w 0x245c63681d10cea 0xc409e828900f2 0x1d60058001003e 0x222445a8e9f16c1) (w 0x2ce450d8667052e 0x21ac02287411256 0x14cc25088d70f76 0x5ca03cc8d11332))) (q (q (w 0x62446e40ab876e 0x7c00b807900ea 0x2c00e88d1119e 0x1d6000803100b6) (w 0x237411583b70145 0x233c468807515ce 0x7c000801d00b6 0x36bc59f405b8016)) (q (w 0x190c446866108be 0xf6c656881a80eb 0x15c46e822b00ea 0x27e41c0802911b6) (w 0xe0478587fb1bc2 0xc400e89f9119e 0x16c000800b003e 0x22ba000c05b1c06))))) (q (q (q (q (w 0xbc248400b83a6 0x30a41bd402f8506 0x2222018c98111c6 0x25c400f405785ea) (w 0x446888d913ea 0xc413b405b803a 0x28400e88db11a2 0x36d402b403180b6)) (q (w 0x7c153803111a6 0x9dc6c588db0c22 0x234400088e30142 0x177c1634031803a) (w 0x77c10884190c0a 0x187401780910126 0x2d04628849d0c1e 0x1f9c3fc801f054e))) (q (q (w 0xd1c4f1883f13e2 0x152c29985ab0b52 0x234c00e88d1119e 0x23642a7800113ea) (w 0x33c202bc0a104ee 0x187473b83690762 0x2d041158c510cca 0x28dc4f8801f054e)) (q (w 0x27d402b88dd0b56 0x233c471801711b2 0x400e88d311a2 0x279202bc0310be2) (w 0x1b942cd81ad0cda 0x307c01c8ad506de 0xa9c61d83b713f6 0x20fc42d886b003e)))) (q (q (q (w 0x238c29983470f76 0x234c46888cf0142 0x170c0568001003a 0x27c46b5403980ae) (w 0x7c6da85ab041e 0x22242688bf10062 0x400e88d30072 0x7d448d403191be)) (q (w 0x12142c040398416 0x29dc21588d709ba 0x9dc2d487f90846 0xc1c190804080af) (w 0xe402b80fd06a2 0x234c0ca8a7b14fa 0xe0446d89ab0002 0x17b400b88cd13f2))) (q (q (w 0x2fea01cc01d001a 0x223446b845f02b2 0xe446e822b12de 0x234c014800d00e6) (w 0x20cc46789ab0002 0xe600e88db0b56 0x1060878037027d 0x27e41c081950072)) (q (w 0x5c05088cd003a 0x18e437e40398062 0x3bc4d98ecf007a 0xe044d580390216) (w 0x284466801d13f2 0xe600f8031002e 0x2d0202bcb7511b1 0x236446e86590cc2)))))) (q (q (q (q (q (w 0x17fc110822b0bbe 0x234c21188cf1f72 0x16e13b801d0002 0x1d0c13e8e5711b1) (w 0x1d62d587e705c2 0x137437e80771ad9 0x108c1a880fd0856 0x9da03cc5ab1312)) (q (w 0x16c0e9807900ea 0xe4032805708be 0x27c43f38989003e 0x236c1c085ab146e) (w 0x7446989f9119e 0x5c05088cd04ee 0x6542ed80010062 0x7402c40398142))) (q (q (w 0x1660508057832a 0x25441a885df19cd 0x744030824e80b7 0x2e2433b8d75036a) (w 0x74c0f58fb90442 0xf5446b84e500b6 0x65479e841708fa 0x27c400f83810052)) (q (w 0x9dc2b5884d0b56 0x5c4668ed50002 0x27e401888df0072 0x7405089ab00e6) (w 0x36dc628405b80b2 0x19430582a70c1e 0x7c006805b069e 0x233476a844311a6)))) (q (q (q (w 0xc446f8039002e 0x400e89f900b2 0x35ba02dc0a10052 0x26ac0ca805b0216) (w 0xc400b88cd0702 0x16e050801d13f2 0xdc1a881f7060d 0x65400481f3021e)) (q (w 0x1832004c017119a 0x23742f7822b04e2 0x3b54004844300b6 0xe401485ab13e2) (w 0x446789ab00b2 0x744fc838111be 0xc400b80a1119a 0x8fc10b405b803e))) (q (q (w 0x2d3c6fc81d1116e 0xf442f488e11b62 0x5c46681950002 0x182c307878480c3) (w 0x1e3441f8fb903a6 0x446988371472 0x7446788dd0456 0x320c1ea800c80cb)) (q (w 0x393c4a585df11ae 0x2334014844300ca 0x26ac00088d3002e 0x28400e88dd119e) (w 0x105c03f80610082 0x7c02d8ed507b6 0x6544fc89ab0702 0x237c01c8017119a))))) (q (q (q (q (w 0x16400e80a10062 0xc605081950bb6 0x27541db8ec11315 0x341421e40398e96) (w 0x57c01b810f03ee 0x238c018802b11b2 0xe2020c017119a 0x27443dd886b1622)) (q (w 0x238c00f8b770a66 0x446988d1119e 0xe600e802b11b2 0x234446780170155) (w 0x372c5be822b003a 0x233402088cf0072 0xcc4674039802e 0xe4614801d11a2))) (q (q (w 0xca01cc01d11a2 0x233c01c81af1852 0x21a019c01d11a2 0x20f41b4836d0766) (w 0x238c442848710fa 0x234c46c84cf054a 0x233c00088891b6a 0x221201cc01d11a2)) (q (w 0x7c01c802b1852 0x74019888911a2 0xe64c088d88067 0x211444b84c71d35) (w 0x260446c8b110b26 0xa9414c88890e6e 0x21f44e8836906da 0xed44718b77151a)))) (q (q (q (w 0x7446988cf11a2 0xed45468c290002 0x233c4688033116a 0x2312019c01d003e) (w 0xa0416083f100aa 0x1d3400282290122 0x1e345fc80d3020e 0x2ddc2b48b270ff2)) (q (w 0x3c13b8017003a 0x238c46c815f0a9e 0x23444678017119a 0xcc13b800111a6) (w 0x47c00e88db003e 0xac4c0808c800b 0x7446880050083 0x233c018842f0066))) (q (q (w 0x74019827711a2 0x249457783f4800b 0x14cc3dd803111a2 0x16600e88e30a9e) (w 0x17bc115800b12a1 0x2e014800111ba 0x29440dd85df063d 0x2e34338866104a2)) (q (w 0x29ac3e382c90e12 0xdb4004800b0c7e 0x1641a983f306d2 0x234446788e30d06) (w 0x1d04299886b04ee 0x1fec46c89ab0ad2 0x39a004c031003a 0x2364468800907de))))))) (q (q (q (q (q (q (w 0x2600e88e304ee 0x35414c829f136d 0x216418081c70626 0x39dc10088ae8017) (w 0x2c1d983b107e2 0x15a43c68537124a 0x354399400b8456 0xc0404880930ee6)) (q (w 0xdb44d781e510b2 0x8ac00583f307de 0x23642a780091b96 0x234446788e3002e) (w 0x15a43c685f104ee 0x104000801d11a6 0x7c019801d11a2 0xcc13b842f000a))) (q (q (w 0xc400e88cf11a2 0x1a4124808e800b 0x18c462940098702 0x42ea876719c2) (w 0x34c4004400b8062 0xa641314009913a 0x27443dd874b179e 0x233c5bb853306d6)) (q (w 0x4469801d11a2 0x5c466801f0012 0xce46c8031000a 0x166000808b0061) (w 0x32141a986c10611 0xedc0e186fd0dea 0x1d9c005823703a2 0x1642ea8c6d0bb6)))) (q (q (q (w 0x2408f8033122e 0x233c0188001003e 0x5c466801d11a2 0x3b3479e4009800a) (w 0x12ec2c184171c02 0x2f3c1a98ba50a5a 0xce11782ee8017 0x28ac17388590472)) (q (w 0x22d40d7800b11ba 0xd4c131812f113a 0x2f3c46b8299053e 0x17b406783b70e96) (w 0x233446888cf0062 0x21ac40587bb002e 0x740228a8f0a66 0x362c00f85b91112))) (q (q (w 0x234c00285ab0fce 0x2446a88db0002 0x152437485fc8017 0x18c5e7826104f2) (w 0x7c005874b0156 0x233c0188683002e 0x362c46d88d311a2 0x14cc40587bb11aa)) (q (w 0x242d58989003a 0x36c2ea400b8002 0xc43a582971d3e 0x1400e88d1119e) (w 0x17fa02cc00b11b2 0x8ac13c8c7d1926 0x2ac44e8299053e 0x16425c89810e96))))) (q (q (q (q (w 0x262400588d9003e 0x362c29985ab0f76 0x234446d800911aa 0x400b801d119e) (w 0x2402180308013 0x7446888cf000a 0x66c25d89c08013 0x105a005c031000a)) (q (w 0x121425d8ecd1e7a 0x17b40ca8bf70016 0x23344fc8381003e 0x7400489ab002e) (w 0x3ba2005c031000a 0x14cc43588d71c96 0x23344fc838111b2 0x234446783b7002e))) (q (q (w 0xcc42c4043803a 0x28ac11c82e705fe 0xedc021800b11ba 0x236c46988d1119e) (w 0x40228a8f1b16 0x140048277003a 0x240ca85db003e 0x27e41c08f0a8017)) (q (w 0x5c00488cd003a 0x14c00280310016 0x2c0028009032a 0x9d40e8400b8062) (w 0x6ea00fc37901e2 0x19cc7778c4500ee 0xe041ed810916fa 0x234c2d589890846)))) (q (q (q (w 0x27e400f88db0002 0x2c2ed8017119a 0x654002801d00ae 0xce00482770062) (w 0x2f5c010802702f9 0x2d4403c8be5001a 0x9dc1ea85a71906 0x5c46689f90702)) (q (w 0xc44bc807f0822 0x7400088d300ae 0x3ba42c687988043 0xb8406a802111ae) (w 0x17ac18088590286 0xedc435803311ba 0x2df446888d90a66 0xe04084801f11b6))) (q (q (w 0x176c46989f9119e 0x9dc46680570016 0x143708009032a 0xc40008017003a) (w 0x2002c3950003 0x2e468800987ba 0x200bcd570001 0x914000401d847a)) (q (w 0x864da8000803f 0x2013c15b0001 0xeb4000403182a6 0x10e00282f28067) (w 0x2029c3e30001 0xf4c00040578756 0x16e00289e680b3 0x2030cc0b0001)))))) (q (q (q (q (q (w 0x2da4000406582ba 0x1d6645800080d3 0x203bce250001 0x14730407999fe) (w 0x21e794800080ff 0x2045c005029d 0x14398408d9142 0x2865e48000811f)) (q (w 0x2051c0051a4d 0x11c00040ab998e 0x1600280a48003 0x2c02023c8351199) (w 0x258c26140a581f6 0x22d2053c5e1014e 0x238c4a188d115be 0x2de59d81d0815f))) (q (q (w 0x12205cc1bd0ad5 0x27c411088d1054e 0x2446680170b56 0x24262404991be) (w 0x30617080328177 0x3346b240c5875e 0x1de403f40c78002 0x267415680cf84aa)) (q (w 0x18fc46d88cd03ba 0xc542d589f10f76 0x2c15388f30f7e 0x31a06ac0170a66) (w 0x22e415682210026 0x233446e81dd133a 0xebc18a80d511b6 0x2c47987bf054e)))) (q (q (q (w 0x14cc2d587bb13e2 0x1de405140c7802e 0x31c46f40a384ae 0x8840668000818f) (w 0x3d3446940019aca 0xb941aa833a81ab 0x172401c888881af 0x28c25b870d0162)) (q (w 0xfbc1ad804f113a 0x35c13f828306ba 0x23440ee8085054e 0x237c466863f11b6) (w 0x20fc3dd80451416 0x1cec2d589f10a66 0x362a01cc0170ad6 0x2b9414184191476))) (q (q (w 0x28ac0ee8239054e 0xe446d88dd11a2 0x1142d58a8f13e2 0x237c4668277002e) (w 0x30201cc009018e 0x115404d40858442 0x216c45986ed0dde 0x1bb2058c35f0f76)) (q (w 0x14cc14b885b15da 0x29ac4718943008e 0xcea060c0090072 0x2992063c2e506b2) (w 0x4d4009866900a2 0x22e2028c7890c86 0x1445338015152a 0x1aac063860f05da))))) (q (q (q (q (w 0x7745ec81d914d2 0x29ac47188dd1456 0x1cec2d5898911b6 0x5600b856b109a) (w 0x22e4028c2971085 0xebc00040c791b6 0x35c15283f9115e 0x16ac4f885330f76)) (q (w 0x2224005856b0e76 0x210a000c1fb1bc2 0x206ccdb517ae 0x77405081d10022) (w 0xe406088db018e 0xcfa000c0170bda 0x15ac39d80010076 0x236c0e881dd0c66))) (q (q (w 0x3042f680170142 0x89401240018072 0x4645c8789040a 0x236c2d589890151) (w 0x337432340258112 0x36d44698bd70962 0x113c6548011004a 0x7745ec8a690c1e)) (q (w 0x213446d88dd1456 0x16ac2b589891066 0x1b8434180170002 0x646680390182) (w 0x2274073804111b1 0x24072894311a2 0x1cec466827711c6 0x9600b88db0ad6)))) (q (q (q (w 0x176c0048a6313f1 0x17b405081d1004a 0x14bc2764025832a 0x15ac39d8943067e) (w 0x42020c1dd0472 0x234402080d7197e 0x113c46984190012 0x23745ec87c30472)) (q (w 0x15ac4c4873b004a 0x233446d81dd0b56 0x1a0c00b800104ee 0x73c62340018072) (w 0xd6c067827e804b 0xe615388f31346 0x236c46f88d103ba 0x1eec000830b0012))) (q (q (w 0x5c2d589f10a66 0x1aba020c8cd0c7e 0x299c176834101a6 0xa9c13f88b90026) (w 0x2f6430a800911a2 0x237c46e8a2b03ba 0x26244f8830b11b6 0x15ac426873b0b56)) (q (w 0x400b8041119a 0x1060ee88ae8027 0x1ffa050cabf0b55 0x2274054cef70976) (w 0x29bc110835d1b62 0x2e2060c0170082 0x22741ae8c67018a 0x17b400b8db10152)))))))) (q (q (q (q (q (q (q (w 0x1a6432984c08173 0xd4c02f88d4818b 0xbb41a0833b0206 0x22406288d303de) (w 0x34d405c82210f12 0xc2c2f680c1052e 0x1cec0ee80130002 0x5c46d856b109a)) (q (w 0x1bb202fc00911a2 0x255453582fb15de 0x24009805f11c6 0x1a6a02fc53310b6) (w 0x17c46640b99d52 0xee01d8a6e80bf 0x2f64307800911a2 0x236c2d5898911ba))) (q (q (w 0x4c02f8015002e 0xa7c14c8ed88183 0x3040048a2b11a2 0x418580150dc2) (w 0x16ac4c480130d06 0x5c46d81dd00be 0x2a44fc4013919a 0x33c200ac1950bb6)) (q (w 0x36c400a895500f6 0x15ac11089f10e76 0x236c46880410b56 0x18fc46685ed002e) (w 0x5600080130012 0x8e4044819d11a5 0x23740ee88b90f86 0x5400b827711b6)))) (q (q (q (w 0x238a00ac013119a 0x23644d580e70226 0xcfc07e896d1302 0xfcc2b588890e76) (w 0x236c46881dd054a 0x65400080170012 0x4c46682770052 0x1240124015802a)) (q (w 0x600a80010bda 0x1f0c5728cbd11a5 0x20cc46f88dd1456 0x22413b80150b56) (w 0x5c00088db1172 0x245b28013119a 0x2c2000c017002a 0x17545c640138d86))) (q (q (w 0x117c46b824b0b06 0x40a1865f1afe 0x22406240258bda 0x8840208789052e) (w 0x9646d8017004a 0x9c46a80b3015d 0x197c22f84890582 0x29ec3c482211b62)) (q (w 0x14cc3dd85ed0002 0x2ddc402802511a6 0x126004801711b6 0x305a02fc099084d) (w 0x260439a88d904da 0x17c03dca9d0206 0x26646988db1b16 0x36c432f80b30911))))) (q (q (q (q (w 0x2a62f68a7b00ae 0x34f419d82ed0e65 0x235405482fb12aa 0x36cc04880930132) (w 0x35c01288d30092 0x20144e889890e76 0x2ddc2d5856b0ff2 0x5c46d88d103ba)) (q (w 0x12646680090002 0x237c0ee80d70071 0x2431f88db11a2 0x16ac4f885330f76) (w 0x5c024856b0e76 0x27440524049919a 0xbb453340998fd2 0x4436181d90d56))) (q (q (w 0x15ac4268ca90f12 0x2f640ee8239089e 0xcfa052c5ab1312 0x4405289430032) (w 0x15ac4268ca90e76 0x2f640ee8239089e 0xbea008c5ab1312 0x12c4326827b0076)) (q (w 0x4404484c311a6 0x183c51588330d06 0x10642d5898917b2 0x236c0ee88dd0472) (w 0x12c406a401191a2 0xa9c57288b908be 0x24468801111be 0x28ac0ee82390832)))) (q (q (q (w 0x16ac41988db11ba 0x4646680170092 0x66242801f0cb5 0xcd41108c7f0d55) (w 0x198438080a10506 0x1bc15387bf11e6 0x15ac42685690f1a 0x5c46f800b003f)) (q (w 0xe2a01dc0110be2 0x9ac19140498652 0xd4c00e867513c2 0x1aa2050c6fd00e2) (w 0x4a052c4e51d4a 0x13420b4013853e 0x15c0068e8f0882 0x31541c4826500c2))) (q (q (w 0x6dc45a404d8976 0x69c56f888911b2 0x15a43e2835d14f2 0x18940504057802e) (w 0x15c07e804880c3 0x13446b8061113a 0x2446885690f8a 0x194401940498022)) (q (w 0x22d41708e19004e 0x2b7c28683af052e 0x1f141ae8c6714de 0x13600488d10ad2) (w 0x222445a808700e1 0x15a43e2888515be 0x15e1c9800911a2 0x13600b804d113a)))))) (q (q (q (q (q (w 0x213402680a511ad 0x1362ef88d50ad6 0x2f2c02680571539 0x4401d804911aa) (w 0xbea02bc01711a6 0x238c29988d10026 0x1a0c02b80138012 0x442f880170076)) (q (w 0xf1412688d88077 0x14845e882a7036e 0x17c4370800911a2 0x20fc00b88d31b6a) (w 0x15a43e288df0176 0x15e00880170a66 0x23545e5807b0099 0x24c0488db50092))) (q (q (w 0x5c46985a913a2 0x4c01d80570022 0x5c01d80570d06 0x2a01dc0110be2) (w 0x17c446f8a7100de 0xec00b80498022 0x1a0c1048012809b 0x442f8804d0027)) (q (w 0xee01d80170bde 0x17c446884f5003d 0xec23f8011002e 0x335a00fc8df0012) (w 0xf0c3808039066a 0x1f140378bd10f7e 0x235c00585690f1a 0x237c1a688d5003e)))) (q (q (q (w 0x4401d85f1002e 0x102c3f8400b8c7e 0x81c73586711056 0x1c1c37583150796) (w 0x282c4ab8933030e 0x22d4406880f0b32 0x238c15b854f0656 0x32cc46a88d914d6)) (q (w 0x11fc1a6828707da 0x18fc008803b0be2 0x4200fc00b0d06 0x1fba026c03b069a) (w 0x1b0400e85ad08be 0x2d6c44e80710bbe 0x1f64471809f02ea 0x5c46c8b8d1d96))) (q (q (w 0x4401d84ad0be2 0x2354272800b0c7e 0x15e00f88d7009a 0x1c7c33083c70605) (w 0x2c9447188d112aa 0x173c44e802b116a 0x15c5738a6b11c6 0x7c46b804d11aa)) (q (w 0x2e008803b0016 0x17bc00980170092 0x442f880170016 0x329a005c053119a) (w 0xb0a008c0271966 0x105c03b84f90036 0x1fec0038195186e 0x8a009c9f91356))))) (q (q (q (q (w 0x9c0058029023a 0x7402c80328037 0x7e4ec8070803b 0x37c0f784490f29) (w 0x742011c027019a 0xae064824310ae 0xc143f5801d1cc5 0xdc22f88611122)) (q (w 0xbc011800d17f6 0x9dc01481950dc2 0x183c01380170016 0x238c4aa80e68047) (w 0x19ac00c80230077 0x20fc4e68b410cc2 0x23743f489d10f1a 0x16a42b4853318a2))) (q (q (w 0x1fec46c82771692 0xa9c00589f91356 0x49a00cc01711a2 0x844259844905da) (w 0x106422186a90d5e 0x19c07f860b0bbe 0x16a43fc87e909ca 0x202011c56b109a)) (q (w 0x65400b81b500e6 0x8c0e5838f007a 0x27e44d587fb0052 0xbc049808911ae) (w 0x16a43f485690f1a 0xa9c13b8c510c1e 0x233446989f50032 0x2c46c801711be)))) (q (q (q (w 0xb4036402391a2 0x32410c82430056 0x1fec0ca8023006e 0xbc04489f91356) (w 0x16a43f485690f1a 0x27d40058c510c1e 0x234446f82a711b2 0x4b2011c01711a6)) (q (w 0x1b14081858503de 0x75c1a3854f13c6 0x216c01188e312aa 0x13942d485330fd2) (w 0xa4466801911ae 0x237c468800b04ee 0x23644fa88d3002e 0x87c065401980a6))) (q (q (w 0xa40a1802711ae 0x14c000402384ee 0x17bc62780128057 0x26ac008801b08e6) (w 0x19ac08040118016 0x4e34689cd068a 0x4c2e58ef90979 0x2b74149845f00aa)) (q (w 0xa9c46c863f171a 0x274440287f911a2 0x5c299883f0b52 0x4446b84e5095a) (w 0xbe2009c00b04ee 0x171c563808b08d6 0x109c61a8103020a 0x237473c81a50832))))))) (q (q (q (q (q (q (w 0x1fec46680130bde 0x1fe446888d90342 0x139400b85a9100a 0x2c13b801111ae) (w 0xec13b401180a6 0x4402988d90016 0xaa008c8df0032 0x4e4d588d90046)) (q (w 0x269a00cc0110016 0x23c476985c70206 0x23402788d7001e 0x22e40208143004e) (w 0x6a44d588cd0002 0x1fe446882a711b2 0x5c46f85a9100a 0x4446d800b04ee))) (q (q (w 0x60298019095a 0x44fc801f0075 0x14c46c800b04ee 0x4e00580130023) (w 0xc446e8a4f014d 0x14c4668015004a 0x207c2d488051356 0x4c00888db0ad6)) (q (w 0x380c00587fb0002 0x17a000c0090016 0x42a5400b8846 0x4e14c80048023) (w 0x660ee801594de 0x1200dc091031d 0x33c200fc3c503ba 0x1efc46f40238136)))) (q (q (q (w 0x234444e88cd06ba 0x252012c053002e 0x234444e88cd06ba 0x32012c053004a) (w 0x1c23f80651d06 0x7c633402b8002 0x5c44e88db06ba 0x9446888cd0002)) (q (w 0x39944cb401f80a6 0x2c454780050e02 0x14cc47680450532 0x238c17d8cef06d6) (w 0x17c444e88cd1b96 0x14c00f828f002e 0x11a002c8d10002 0x233400080170026))) (q (q (w 0x236c47181dd0027 0x234400288cd004b 0x14c00b801f051e 0x5a002c00900ba) (w 0x1e460c400b8016 0x40028f810b62 0xb604c8822803f 0x205c37e8e5b0e49)) (q (w 0x3bb45ed85e70c1e 0x236c4698a09005a 0x158c31f88d911a2 0x7c46a80170002) (w 0x6c776402f8022 0x27d4153802d0f16 0x41446888d911a6 0x401788db0206))))) (q (q (q (q (w 0x4400b85630c7e 0x2aa00dc01f11aa 0x6c46f401f8b4e 0x285200dc02b119a) (w 0x5c1e380d900a2 0xb600080051746 0x36d444484cf06f9 0x74400e80870d6a)) (q (w 0x9c00f8109071e 0x234c0ee802d116a 0x2e8c46888d911b6 0x6c01580050002) (w 0x23340088053002e 0xd5401c401b80a6 0x236a015c9f10f76 0x446889550032))) (q (q (w 0x2334008801b002e 0x774015401980a6 0x237c29985ab0f7e 0x4446888cd11b6) (w 0x46029863f002e 0x6e00080ed002d 0x123c128867118d1 0x2e8c66d810903a2)) (q (w 0x1144567835306b6 0x225c50587bb002a 0x36fc022853303ba 0x23345d588d911b6) (w 0x5c370801b11a2 0x6431f80050002 0x92008c0110d06 0x234446689550a96)))) (q (q (q (w 0x14c00080170022 0x237c31883728023 0x25541aa80390dfa 0x543dd89f106a6) (w 0x236c0ee85330b56 0x5c46888cd0a96 0x14c008863f0002 0x19404e8a4c8023)) (q (w 0x1fec000847f006a 0x20c405b40198022 0x20c00e8417007e 0x4002801f004e) (w 0x1f9c48285808037 0xd044ff87a309ba 0x74652801a803f 0x774002801f05c2))) (q (q (w 0x362c013801711b6 0x1fa00dc0010a96 0x3bb43be88250f1a 0x1b40c7873304a2) (w 0x24c00d80fd0206 0x27d4153878b0122 0x9dc0ca863f11be 0x152c46d81dd11a2)) (q (w 0x444bc8017119a 0x74200dc0050002 0x760438a631746 0x1400c88d30036) (w 0x443fd800112f2 0x40c0c7401991b2 0x5c0058eed0126 0x28c386401b8002)))))) (q (q (q (q (q (w 0x7e1ad835507de 0x6c00f8f2d067d 0xa9c13f88b9009e 0x6e00b81dd04ee) (w 0x27c400d801d11bd 0x282c39d87f5103e 0x2e34022856b0b56 0x25e431f80050032)) (q (w 0x4446687fb015a 0x42a588db11a2 0x344025808e8033 0x186436789b9067e) (w 0x15ac49285370e76 0x6447189550a9e 0x152c46c88db03ba 0x400b88cd11a2))) (q (q (w 0x14c701801104ee 0x127c2da40118022 0x2dec010818b00d2 0x146488f8102aa) (w 0x2e1200cc0010186 0x6402d8ad3192e 0x17ac2b18c911f02 0x3c470740198002)) (q (w 0x4312837115d2 0x2d446f401b800a 0x764688001002e 0x4446e88d9119a) (w 0xa941c98a6e803f 0x5c00f801b1112 0x7446c401f91a2 0x234a00ec01111ba)))) (q (q (q (w 0x1acc58e8d8b00c6 0x2364000801911aa 0x19042878adc8033 0x1f442288c690f9e) (w 0x6446b8dbf1756 0x1cdc247882b1d56 0x1ac08483db0392 0x27c41a9835b06aa)) (q (w 0x16ac00a8a0b103e 0x7434180450ad6 0x237400f88db03ba 0x1b8446888cd11b2) (w 0x560088001002e 0x2a3c05887010005 0x7540ee82790532 0x33bc02285330f7e))) (q (q (w 0x234400b8013008e 0x23744718955119a 0xe02980150022 0x8436085031dc1) (w 0x1c73c8907001a 0x237c5ab89f50b92 0x234400087fb0036 0x2374299883f11b2)) (q (w 0x1e00b80030022 0xebc1f781930065 0x9fc2e482211a4a 0x5c299883f16ae) (w 0x2241348ccc801b 0x1acc5eb88d3096a 0x30c0ee800d11be 0x1c2f588db00ea))))) (q (q (q (q (w 0xa40ca8005004e 0x1fec46e800112f2 0x15ac39d88d911a2 0x9dc46685ab13e2) (w 0x1e00880170006 0x39e40ea808d0019 0x27d426b83c50c42 0x2d5c69281250632)) (q (w 0x6c46f8a710f82 0x234437087fb0be2 0x1cec46e8533107e 0x5c2d589f10ad6) (w 0x23340038dbf0022 0xeea009c8d90006 0x50c046822d001e 0x1cec46e800d04fe))) (q (q (w 0x9dc2d589f10ad6 0x5c0ee80110006 0x1094048808a801b 0x2c25a84e70a56) (w 0x234c1ff83a908ca 0x286c4bc816911ba 0x207c3fa873b008a 0x9dc2d587e70ad6)) (q (w 0xc46b8011002e 0x1032005c8d91b7e 0x237c5eb800b0172 0x236c03a81dd001a) (w 0x1c46b80130bd6 0x234446c856b103e 0x4400b87fb0002 0x2f2003c003119a)))) (q (q (q (w 0x29c41538b570c3a 0x153c49288d111be 0x14cc41f827711b2 0x21403e400b91ba) (w 0x278c229809b1d5a 0x25c67883af0e06 0x400b8563004e 0x15ac3fa873b124a)) (q (w 0x153c29b86cf0d9a 0x8b40828b1a801b 0x1f419f80d10086 0x400b81d51d5a) (w 0x8a007c56b0e76 0x235c45e845312d2 0x24944688979001a 0x1b3c007800b0d06))) (q (q (w 0x255446c854f0a6e 0x5c466800711c6 0xc13b801111ba 0xcfc068808e8017) (w 0x2c0ee806b1372 0x1cec4f886cf001e 0x153c2b585ab0a6e 0x238c46888d912aa)) (q (w 0x9dc00088cd000e 0x4400b800311ba 0xf1c05f400180a6 0x260444482a510fa) (w 0x4002801711a2 0x480011c06 0x0 0x0))))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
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
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h15 h55 h59 h61 h79 h95 h104 h108 h126 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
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
  have u62 := (R (R (R Z3980 u15 15) u79 79) u126 126)
  have good : Claims4 f s2568379 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3737,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z974 18),(R u95 Z1637 95),Z2623⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,(R (R Z1153 u31 31) u55 55),Z1893,(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z522,Z4060,Z522,Z522⟩,Z1280,Z2106,(R u62 Z3195 62)⟩,⟨Z714,Z1430,(R (R Z2328 u111 111) u125 125),Z3531⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3789,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,Z1756,(R Z2671 u50 50)⟩,⟨⟨Z342,Z3924,Z342,Z342⟩,Z1188,(R u98 Z1937 98),Z2920⟩,⟨⟨Z571,Z4110,Z571,Z571⟩,(R u82 Z1322 82),(R u98 Z2161 98),(R u63 Z3272 63)⟩,⟨Z793,(R (R Z1471 u31 31) u61 61),Z2357,Z3575⟩⟩,⟨⟨⟨Z186,Z3827,Z186,Z186⟩,Z1064,Z1792,Z2706⟩,⟨⟨Z400,Z3952,Z400,Z400⟩,Z1215,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2965⟩,⟨⟨(R Z617 u108 108),Z4153,(R Z617 u108 108),(R Z617 u108 108)⟩,(R (R Z1367 u31 31) u59 59),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3339⟩,⟨Z823,(R u62 Z1510 62),(R u63 Z2399 63),Z3617⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z1854,Z2753⟩,⟨⟨(R u65 Z446 65),(R (R Z3978 u15 15) u79 79),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,Z2067,Z3071⟩,⟨(R Z665 u79 79),Z1402,Z2243,Z3473⟩,⟨Z937,(R u127 (R u95 Z1588 95) 127),Z2499,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z995,(R Z1658 u128 128),(R Z2644 u123 123)⟩,⟨⟨Z300,(R (R Z3897 u15 15) u79 79),Z300,Z300⟩,Z1158,(R Z1900 u97 97),(R Z2880 u55 55)⟩,⟨⟨(R Z534 u15 15),Z4067,(R Z534 u15 15),(R Z534 u15 15)⟩,(R Z1287 u81 81),(R Z2114 u97 97),(R u62 (R Z3199 u61 61) 62)⟩,⟨Z718,Z1437,(R u62 Z2332 62),Z3540⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1037,Z1766,Z2680⟩,⟨⟨(R Z351 u79 79),Z3931,(R Z351 u79 79),(R Z351 u79 79)⟩,Z1192,(R u98 Z1950 98),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z590,Z4120,Z590,Z590⟩,(R u82 Z1329 82),Z2171,Z3318⟩,⟨Z797,(R u95 Z1484 95),Z2368,Z3582⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3833,(R Z191 u66 66),(R Z191 u66 66)⟩,(R Z1071 u81 81),Z1799,(R (R Z2722 u55 55) u61 61)⟩,⟨⟨(R Z404 u104 104),Z3959,(R Z404 u104 104),(R Z404 u104 104)⟩,Z1222,Z2016,(R u62 Z2971 62)⟩,⟨⟨Z628,Z4158,Z628,Z628⟩,(R u95 Z1372 95),Z2224,Z3397⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u62 Z1519 62),Z2450,Z3632⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3868,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),Z1868,(R u62 Z2762 62)⟩,⟨⟨(R u65 Z452 65),Z4034,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1247,Z2080,Z3091⟩,⟨Z671,Z1407,(R Z2297 u61 61),Z3493⟩,⟨Z951,(R u95 (R Z1600 u79 79) 95),Z2525,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3762,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1000 82),(R u98 Z1735 98),Z2652⟩,⟨⟨Z316,Z3903,Z316,Z316⟩,(R u95 Z1166 95),(R u34 Z1906 34),Z2898⟩,⟨⟨Z547,Z4073,Z547,Z547⟩,(R u18 Z1296 18),(R u34 Z2125 34),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63)⟩,⟨Z722,Z1441,(R u62 Z2341 62),Z3550⟩⟩,⟨⟨⟨Z146,Z3805,Z146,Z146⟩,(R Z1044 u17 17),Z1778,Z2690⟩,⟨⟨Z362,Z3937,Z362,Z362⟩,Z1202,Z1971,Z2946⟩,⟨⟨Z599,Z4128,Z599,Z599⟩,Z1337,Z2183,Z3324⟩,⟨Z815,Z1501,(R Z2379 u126 126),Z3591⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3840,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1076,(R u34 Z1810 34),Z2733⟩,⟨⟨(R u1 Z420 1),(R (R Z3966 u15 15) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1226,Z2021,(R Z2989 u50 50)⟩,⟨⟨(R Z640 u15 15),Z4165,(R Z640 u15 15),(R Z640 u15 15)⟩,(R Z1391 u123 123),Z2230,Z3437⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1532,Z2459,Z3639⟩⟩,⟨⟨⟨Z261,Z3876,Z261,Z261⟩,(R u82 Z1120 82),(R Z1877 u33 33),(R Z2776 u50 50)⟩,⟨⟨Z489,Z4045,Z489,Z489⟩,(R Z1259 u17 17),Z2091,(R Z3096 u59 59)⟩,⟨Z690,Z1415,Z2307,Z3500⟩,⟨Z962,Z1620,Z2594,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3774,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1010 82),Z1746,Z2656⟩,⟨⟨Z330,Z3913,Z330,Z330⟩,Z1184,(R u34 Z1916 34),(R (R (R Z2909 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z559 u79 79),Z4077,(R Z559 u79 79),(R Z559 u79 79)⟩,(R u18 Z1306 18),(R u98 Z2148 98),(R u63 (R u62 Z3268 62) 63)⟩,⟨Z789,Z1455,(R u62 Z2345 62),Z3561⟩⟩,⟨⟨⟨Z175,Z3813,Z175,Z175⟩,Z1053,Z1782,(R Z2696 u114 114)⟩,⟨⟨Z378,Z3945,Z378,Z378⟩,Z1211,(R Z1984 u55 55),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R Z613 u108 108),Z4135,(R Z613 u108 108),(R Z613 u108 108)⟩,Z1355,(R Z2196 u59 59),Z3331⟩,⟨Z819,Z1506,(R u63 Z2388 63),Z3613⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3854,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1087 18),(R u98 Z1829 98),(R Z2749 u119 119)⟩,⟨⟨(R u65 Z437 65),(R (R Z3972 u15 15) u79 79),(R u65 Z437 65),(R u65 Z437 65)⟩,Z1230,Z2029,Z3007⟩,⟨Z653,Z1398,Z2236,Z3447⟩,⟨Z926,(R Z1548 u126 126),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3651⟩⟩,⟨⟨⟨Z281,Z3880,Z281,Z281⟩,Z1130,Z1886,Z2795⟩,⟨⟨(R Z509 u66 66),Z4053,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1268,Z2097,(R (R (R Z3120 u108 108) u123 123) u128 128)⟩,⟨Z707,Z1424,(R Z2324 u111 111),Z3517⟩,⟨(R Z967 u81 81),(R Z1630 u31 31),(R (R Z2615 u55 55) u59 59),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3738,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u18 Z981 18),(R u95 Z1638 95),Z2630⟩,⟨⟨(R Z295 u66 66),Z3885,(R Z295 u66 66),(R Z295 u66 66)⟩,(R (R Z1154 u31 31) u55 55),Z1894,Z2859⟩,⟨⟨Z528,Z4061,Z528,Z528⟩,(R Z1282 u81 81),Z2109,(R u62 Z3196 62)⟩,⟨Z715,Z1432,Z2329,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3791,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1025,Z1763,(R Z2673 u50 50)⟩,⟨⟨Z345,Z3925,Z345,Z345⟩,Z1189,(R u98 Z1938 98),Z2921⟩,⟨⟨Z574,Z4111,Z574,Z574⟩,(R u82 Z1323 82),(R u98 Z2163 98),(R u63 Z3273 63)⟩,⟨Z794,(R (R Z1473 u31 31) u61 61),Z2359,Z3577⟩⟩,⟨⟨⟨Z187,Z3829,Z187,Z187⟩,Z1065,(R Z1794 u97 97),Z2710⟩,⟨⟨(R Z401 u104 104),Z3956,(R Z401 u104 104),(R Z401 u104 104)⟩,Z1216,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u62 Z2966 62)⟩,⟨⟨Z618,Z4154,Z618,Z618⟩,(R u95 Z1368 95),(R (R Z2220 u108 108) u123 123),Z3341⟩,⟨(R Z824 u79 79),(R u62 Z1513 62),Z2435,Z3618⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3863,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z1860,(R u62 Z2755 62)⟩,⟨⟨(R u65 Z447 65),(R (R Z3979 u15 15) u79 79),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1236,Z2070,Z3085⟩,⟨(R Z667 u79 79),Z1403,Z2276,Z3488⟩,⟨(R Z940 u17 17),(R u127 (R u95 Z1592 95) 127),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3758,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z997 82),(R u34 Z1719 34),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z303,Z3900,Z303,Z303⟩,(R u95 Z1160 95),(R Z1901 u97 97),(R Z2881 u55 55)⟩,⟨⟨Z541,Z4068,Z541,Z541⟩,Z1288,(R Z2115 u97 97),(R u62 (R Z3200 u61 61) 62)⟩,⟨Z719,Z1438,Z2333,Z3542⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1038,(R Z1769 u33 33),Z2681⟩,⟨⟨(R Z352 u79 79),Z3934,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1197,(R Z1955 u104 104),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z593,Z4122,Z593,Z593⟩,(R u82 Z1331 82),Z2174,Z3319⟩,⟨(R Z798 u15 15),(R u95 Z1487 95),Z2370,Z3585⟩⟩,⟨⟨⟨Z194,Z3835,Z194,Z194⟩,(R Z1072 u81 81),(R u34 Z1800 34),(R (R Z2724 u55 55) u61 61)⟩,⟨⟨(R Z405 u104 104),(R (R Z3963 u15 15) u79 79),(R Z405 u104 104),(R Z405 u104 104)⟩,Z1223,Z2017,(R u62 Z2972 62)⟩,⟨⟨Z637,Z4160,Z637,Z637⟩,(R u95 Z1373 95),Z2226,Z3424⟩,⟨(R u82 Z906 82),(R u62 Z1520 62),Z2453,Z3633⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),Z1872,(R u62 Z2767 62)⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1248,Z2083,(R Z3092 u59 59)⟩,⟨Z674,Z1411,(R Z2299 u61 61),Z3495⟩,⟨Z952,Z1606,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3688⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3763,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1007 82),(R u98 Z1736 98),Z2653⟩,⟨⟨Z319,Z3906,Z319,Z319⟩,(R u95 Z1169 95),(R u34 Z1910 34),(R (R (R Z2906 u104 104) u119 119) u128 128)⟩,⟨⟨Z548,Z4074,Z548,Z548⟩,(R u18 Z1297 18),(R u34 Z2128 34),(R u63 (R u62 Z3265 62) 63)⟩,⟨Z723,Z1442,Z2342,Z3553⟩⟩,⟨⟨⟨Z158,Z3806,Z158,Z158⟩,(R Z1046 u17 17),Z1779,Z2691⟩,⟨⟨Z363,Z3938,Z363,Z363⟩,Z1205,(R Z1979 u55 55),Z2947⟩,⟨⟨Z605,Z4129,Z605,Z605⟩,Z1341,(R Z2191 u59 59),Z3325⟩,⟨Z816,Z1502,(R Z2380 u126 126),Z3594⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3841,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1077 18),(R u34 Z1811 34),Z2736⟩,⟨⟨(R u1 Z421 1),(R (R Z3969 u15 15) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1227,Z2025,Z2994⟩,⟨Z650,Z1394,Z2231,Z3441⟩,⟨Z917,Z1534,Z2460,Z3641⟩⟩,⟨⟨⟨Z275,Z3877,Z275,Z275⟩,(R u82 Z1121 82),Z1880,Z2782⟩,⟨⟨Z491,Z4046,Z491,Z491⟩,(R Z1260 u17 17),Z2093,Z3112⟩,⟨Z697,Z1418,Z2309,Z3505⟩,⟨Z963,Z1623,Z2597,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3784,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1011 82),Z1751,Z2664⟩,⟨⟨Z332,Z3914,Z332,Z332⟩,Z1185,(R u34 Z1917 34),(R (R (R Z2910 u104 104) u119 119) u128 128)⟩,⟨⟨(R Z560 u79 79),Z4105,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1311,(R u98 Z2151 98),(R u63 Z3269 63)⟩,⟨Z790,Z1464,(R u62 Z2348 62),Z3564⟩⟩,⟨⟨⟨Z176,Z3816,Z176,Z176⟩,Z1057,Z1789,(R Z2697 u114 114)⟩,⟨⟨Z384,Z3946,Z384,Z384⟩,Z1212,Z1997,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R Z614 u108 108),Z4136,(R Z614 u108 108),(R Z614 u108 108)⟩,(R (R Z1363 u31 31) u59 59),Z2211,Z3333⟩,⟨Z820,(R u62 Z1507 62),(R u63 Z2390 63),Z3614⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3858,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1089 18),(R u98 Z1841 98),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨(R u65 Z440 65),(R (R Z3975 u15 15) u79 79),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1231,Z2031,(R (R Z3012 u114 114) u126 126)⟩,⟨Z654,Z1399,Z2240,Z3458⟩,⟨Z934,(R Z1551 u126 126),(R (R (R (R Z2486 u104 104) u108 108) u111 111) u128 128),Z3661⟩⟩,⟨⟨⟨Z282,Z3881,Z282,Z282⟩,Z1132,Z1887,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨(R Z510 u66 66),Z4055,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1271,Z2100,(R (R Z3121 u108 108) u123 123)⟩,⟨Z710,Z1427,(R (R Z2325 u111 111) u125 125),Z3521⟩,⟨Z970,(R Z1631 u31 31),(R (R Z2616 u55 55) u59 59),Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3739,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z983 18),(R u95 Z1640 95),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨(R Z296 u66 66),Z3886,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1155 u31 31) u55 55),Z1898,Z2872⟩,⟨⟨Z532,Z4062,Z532,Z532⟩,(R Z1285 u81 81),(R Z2111 u97 97),(R u62 Z3197 62)⟩,⟨Z716,Z1433,Z2330,Z3538⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3792,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1027,Z1764,Z2678⟩,⟨⟨(R Z347 u79 79),Z3929,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1190,(R u98 Z1948 98),Z2922⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,(R u82 Z1325 82),(R Z2166 u108 108),(R u63 Z3274 63)⟩,⟨Z795,(R u95 Z1475 95),Z2362,Z3578⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3830,(R Z188 u66 66),(R Z188 u66 66)⟩,Z1069,(R Z1795 u97 97),Z2719⟩,⟨⟨(R Z402 u104 104),Z3957,(R Z402 u104 104),(R Z402 u104 104)⟩,Z1217,(R (R Z2010 u111 111) u119 119),Z2968⟩,⟨⟨Z624,Z4155,Z624,Z624⟩,Z1369,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3384⟩,⟨(R u18 Z890 18),(R u62 Z1515 62),Z2446,Z3619⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3864,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),Z1866,Z2757⟩,⟨⟨(R u65 Z449 65),Z4019,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1239,Z2076,Z3086⟩,⟨(R Z668 u79 79),Z1404,Z2283,Z3489⟩,⟨(R Z941 u17 17),(R u127 (R u95 Z1594 95) 127),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3759,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z998 82),(R u34 Z1723 34),(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z307,Z3901,Z307,Z307⟩,Z1161,(R Z1903 u97 97),(R Z2883 u55 55)⟩,⟨⟨Z542,Z4069,Z542,Z542⟩,(R u18 Z1290 18),Z2117,(R u62 (R Z3201 u61 61) 62)⟩,⟨Z720,Z1439,(R u62 Z2335 62),Z3543⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3801,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1039,(R Z1770 u33 33),Z2682⟩,⟨⟨Z353,Z3935,Z353,Z353⟩,Z1200,Z1958,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z594,Z4124,Z594,Z594⟩,(R u82 Z1332 82),Z2177,Z3321⟩,⟨(R Z799 u15 15),(R Z1498 u125 125),(R Z2376 u126 126),Z3586⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3837,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1074 u81 81),(R u34 Z1801 34),(R (R Z2726 u55 55) u61 61)⟩,⟨⟨Z406,(R (R Z3964 u15 15) u79 79),Z406,Z406⟩,Z1224,Z2019,(R u62 Z2977 62)⟩,⟨⟨Z638,Z4162,Z638,Z638⟩,(R u95 Z1379 95),Z2228,Z3427⟩,⟨(R u82 Z907 82),Z1528,Z2456,Z3635⟩⟩,⟨⟨⟨Z244,Z3874,Z244,Z244⟩,(R u82 Z1115 82),(R Z1874 u33 33),(R u62 Z2768 62)⟩,⟨⟨Z471,Z4038,Z471,Z471⟩,Z1251,(R Z2088 u33 33),(R Z3093 u59 59)⟩,⟨Z678,Z1412,(R Z2300 u61 61),Z3496⟩,⟨Z953,Z1617,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3697⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3765,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1008 82),(R u98 Z1739 98),Z2654⟩,⟨⟨(R Z322 u15 15),Z3909,(R Z322 u15 15),(R Z322 u15 15)⟩,(R Z1178 u119 119),(R u34 Z1911 34),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨Z554,Z4075,Z554,Z554⟩,(R u18 Z1299 18),(R u34 Z2131 34),(R u63 (R u62 Z3266 62) 63)⟩,⟨Z777,Z1447,(R u62 Z2343 62),Z3559⟩⟩,⟨⟨⟨Z159,Z3808,Z159,Z159⟩,(R Z1048 u17 17),Z1780,Z2692⟩,⟨⟨Z373,(R (R Z3940 u15 15) u79 79),Z373,Z373⟩,Z1208,(R Z1982 u55 55),Z2948⟩,⟨⟨Z608,Z4130,Z608,Z608⟩,Z1343,(R Z2193 u59 59),Z3327⟩,⟨Z817,Z1503,(R Z2381 u126 126),Z3595⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3848,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1081 18),(R u34 Z1813 34),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u1 Z423 1),(R (R Z3970 u15 15) u79 79),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1228,Z2026,Z2995⟩,⟨Z651,Z1395,Z2233,Z3445⟩,⟨Z922,Z1538,(R (R (R (R Z2482 u104 104) u108 108) u111 111) u128 128),Z3642⟩⟩,⟨⟨⟨Z276,Z3878,Z276,Z276⟩,Z1126,Z1881,Z2783⟩,⟨⟨Z497,Z4048,Z497,Z497⟩,Z1265,Z2094,(R (R (R Z3118 u108 108) u123 123) u128 128)⟩,⟨Z701,Z1420,Z2311,Z3506⟩,⟨(R Z964 u81 81),(R Z1628 u31 31),Z2598,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3786,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1012 82),Z1752,Z2665⟩,⟨⟨Z333,(R (R Z3919 u15 15) u79 79),Z333,Z333⟩,Z1186,(R u34 Z1922 34),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨(R Z564 u79 79),Z4108,(R Z564 u79 79),(R Z564 u79 79)⟩,(R u82 Z1316 82),(R u98 Z2152 98),(R u63 Z3270 63)⟩,⟨Z791,(R (R Z1469 u31 31) u61 61),(R u62 Z2349 62),Z3572⟩⟩,⟨⟨⟨Z184,Z3823,Z184,Z184⟩,Z1058,Z1790,(R Z2699 u114 114)⟩,⟨⟨Z387,Z3949,Z387,Z387⟩,Z1213,(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R Z615 u108 108),Z4137,(R Z615 u108 108),(R Z615 u108 108)⟩,(R (R Z1364 u31 31) u59 59),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3335⟩,⟨Z821,Z1508,(R u63 Z2394 63),Z3615⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3859,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),(R (R Z1850 u104 104) u108 108),(R Z2751 u125 125)⟩,⟨⟨(R u65 Z441 65),(R (R Z3976 u15 15) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1232,Z2064,(R (R Z3016 u114 114) u126 126)⟩,⟨Z663,Z1400,Z2241,Z3469⟩,⟨Z935,(R u127 (R u95 Z1583 95) 127),(R (R (R Z2487 u104 104) u108 108) u128 128),Z3663⟩⟩,⟨⟨⟨Z287,Z3882,Z287,Z287⟩,Z1141,Z1888,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z512,Z4056,Z512,Z512⟩,Z1274,Z2102,(R (R (R Z3122 u108 108) u123 123) u128 128)⟩,⟨Z711,Z1428,(R (R Z2326 u111 111) u125 125),Z3524⟩,⟨(R u18 Z971 18),(R u95 Z1633 95),(R (R Z2619 u55 55) u59 59),Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3741,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z985 18),Z1649,(R (R Z2642 u119 119) u123 123)⟩,⟨⟨(R Z298 u66 66),Z3896,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u95 Z1157 95),(R Z1899 u97 97),Z2875⟩,⟨⟨(R Z533 u15 15),Z4063,(R Z533 u15 15),(R Z533 u15 15)⟩,(R Z1286 u81 81),(R Z2112 u97 97),(R u62 (R Z3198 u61 61) 62)⟩,⟨Z717,Z1436,Z2331,Z3539⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3794,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1032,Z1765,Z2679⟩,⟨⟨(R Z350 u79 79),Z3930,(R Z350 u79 79),(R Z350 u79 79)⟩,Z1191,(R u98 Z1949 98),Z2932⟩,⟨⟨Z588,Z4115,Z588,Z588⟩,(R u82 Z1328 82),Z2170,Z3317⟩,⟨Z796,Z1478,Z2364,Z3579⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3832,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1070 u81 81),(R Z1796 u97 97),(R (R Z2721 u55 55) u61 61)⟩,⟨⟨(R Z403 u104 104),Z3958,(R Z403 u104 104),(R Z403 u104 104)⟩,Z1218,Z2013,Z2969⟩,⟨⟨Z626,Z4156,Z626,Z626⟩,Z1370,(R (R Z2222 u111 111) u123 123),Z3385⟩,⟨(R u18 Z891 18),(R u62 Z1516 62),Z2448,Z3620⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3866,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z1867,(R u62 Z2761 62)⟩,⟨⟨(R u65 Z450 65),Z4030,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1242,Z2077,Z3087⟩,⟨(R Z670 u79 79),Z1406,Z2285,Z3491⟩,⟨Z950,(R u127 (R u95 Z1597 95) 127),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3684⟩⟩⟩,⟨⟨⟨⟨Z88,Z3760,Z88,Z88⟩,(R u82 Z999 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2647⟩,⟨⟨Z310,Z3902,Z310,Z310⟩,(R u95 Z1163 95),Z1905,(R Z2884 u55 55)⟩,⟨⟨Z546,Z4070,Z546,Z546⟩,(R u18 Z1293 18),(R u34 Z2119 34),(R u63 Z3235 63)⟩,⟨Z721,Z1440,(R u62 Z2339 62),Z3546⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3803,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1043,Z1777,Z2683⟩,⟨⟨Z361,Z3936,Z361,Z361⟩,Z1201,Z1959,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z597,Z4127,Z597,Z597⟩,(R u82 Z1334 82),Z2179,Z3323⟩,⟨Z814,Z1500,(R Z2378 u126 126),Z3589⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3839,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1075 u81 81),(R u34 Z1802 34),Z2732⟩,⟨⟨(R u1 Z417 1),(R (R Z3965 u15 15) u79 79),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1225,Z2020,(R u62 Z2978 62)⟩,⟨⟨(R Z639 u15 15),Z4163,(R Z639 u15 15),(R Z639 u15 15)⟩,(R u95 Z1384 95),Z2229,Z3428⟩,⟨(R u82 Z910 82),Z1529,Z2458,Z3637⟩⟩,⟨⟨⟨Z249,Z3875,Z249,Z249⟩,(R u82 Z1119 82),(R Z1875 u33 33),(R u62 Z2773 62)⟩,⟨⟨Z486,Z4041,Z486,Z486⟩,Z1254,(R Z2089 u33 33),(R Z3094 u59 59)⟩,⟨Z681,Z1413,(R Z2302 u61 61),Z3498⟩,⟨Z961,Z1618,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3704⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3773,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2655⟩,⟨⟨Z329,Z3912,Z329,Z329⟩,Z1182,(R u34 Z1912 34),(R (R Z2908 u104 104) u119 119)⟩,⟨⟨Z558,Z4076,Z558,Z558⟩,(R u18 Z1303 18),(R u34 Z2134 34),(R u63 (R u62 Z3267 62) 63)⟩,⟨Z788,Z1453,Z2344,Z3560⟩⟩,⟨⟨⟨Z172,Z3809,Z172,Z172⟩,Z1052,Z1781,Z2693⟩,⟨⟨Z377,Z3944,Z377,Z377⟩,Z1210,(R Z1983 u55 55),Z2958⟩,⟨⟨Z612,Z4131,Z612,Z612⟩,Z1344,(R Z2195 u59 59),Z3328⟩,⟨Z818,(R u62 Z1504 62),(R u63 Z2385 63),Z3596⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3849,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1083 18),(R u98 Z1828 98),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u1 Z424 1),(R (R Z3971 u15 15) u79 79),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1229,Z2028,Z3001⟩,⟨Z652,Z1397,Z2235,Z3446⟩,⟨Z924,Z1540,(R (R (R Z2484 u108 108) u111 111) u128 128),Z3644⟩⟩,⟨⟨⟨Z277,Z3879,Z277,Z277⟩,Z1129,Z1882,Z2789⟩,⟨⟨Z498,Z4050,Z498,Z498⟩,Z1267,Z2096,(R (R Z3119 u123 123) u128 128)⟩,⟨Z704,Z1423,(R (R Z2323 u111 111) u125 125),Z3508⟩,⟨(R Z966 u81 81),(R Z1629 u31 31),Z2604,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3787,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1021,Z1754,(R Z2670 u50 50)⟩,⟨⟨Z336,Z3923,Z336,Z336⟩,Z1187,(R u98 Z1936 98),Z2912⟩,⟨⟨Z565,Z4109,Z565,Z565⟩,(R u82 Z1319 82),(R u98 Z2160 98),(R u63 Z3271 63)⟩,⟨Z792,(R (R Z1470 u31 31) u61 61),Z2356,Z3574⟩⟩,⟨⟨⟨Z185,Z3826,Z185,Z185⟩,Z1059,Z1791,Z2700⟩,⟨⟨Z391,Z3951,Z391,Z391⟩,Z1214,(R (R Z2006 u104 104) u111 111),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z616 u108 108),Z4139,(R Z616 u108 108),(R Z616 u108 108)⟩,(R (R Z1366 u31 31) u59 59),(R (R Z2218 u108 108) u111 111),Z3337⟩,⟨Z822,(R u62 Z1509 62),(R u63 Z2396 63),Z3616⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3860,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1100,Z1852,(R (R Z2752 u119 119) u125 125)⟩,⟨⟨(R u65 Z443 65),(R (R Z3977 u15 15) u79 79),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1233,Z2065,(R (R Z3017 u114 114) u126 126)⟩,⟨Z664,Z1401,Z2242,Z3471⟩,⟨Z936,(R u127 (R u95 Z1586 95) 127),Z2488,Z3665⟩⟩,⟨⟨⟨Z288,Z3883,Z288,Z288⟩,(R (R Z1151 u31 31) u55 55),Z1892,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z515,Z4059,Z515,Z515⟩,Z1277,Z2103,(R u62 Z3194 62)⟩,⟨Z713,Z1429,(R Z2327 u125 125),Z3525⟩,⟨(R u18 Z972 18),(R u95 Z1635 95),(R (R Z2620 u55 55) u59 59),Z3735⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
