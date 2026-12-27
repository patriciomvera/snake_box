import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1314445 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16241279054) (lf 155655) (lf 155655)) (lf 97318524510375) (lf 136903761928345) (lf 3195173)) (node (lf 783705509597364358) (lf 32439015923739) (lf 127008828350631) (lf 3342691)) (node (lf 50031738707979) (lf 1876169) (lf 8855504637150434525356) (lf 15369109520)) (node (lf 11342766215) (lf 1712209) (lf 113643749955258445950943320) (lf 737315))) (node (node (node (lf 11208302727) (lf 16241279072) (lf 11208302727) (lf 11208302727)) (lf 11879702697) (lf 68725987057749) (lf 3326257)) (node (lf 5570453523) (lf 68723570860077) (lf 108807751488355205353373736) (lf 3244397)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 1085497268139327664) (lf 10201284632)) (node (lf 15637815465) (lf 63227623530515) (lf 14020102025498824769596) (lf 13087653934))) (node (node (node (lf 1812062219) (lf 136354877866086) (lf 1812062219) (lf 1812062219)) (lf 11289920812058490978322) (lf 12987084341976316379168) (lf 3260741)) (node (lf 954862087519248530) (lf 16980091061) (lf 1630362445917470794) (lf 3309941)) (node (lf 53328528777241) (lf 50033081278475) (lf 134156727894194) (lf 10469720092)) (node (lf 129205167022219) (lf 14832804051) (lf 8658034801) (lf 12483035194))) (node (node (lf 9887797121270329483274) (lf 12148170901) (lf 1876195) (lf 3342675)) (node (lf 972865490711134356) (lf 1441952) (lf 68727060930637) (lf 3383707)) (node (lf 434217) (lf 14027432139) (lf 139104664576181) (lf 786462)) (node (lf 12684992683) (lf 1728663) (lf 3293453) (lf 15704342595)))) (node (node (node (node (lf 1335431) (lf 827482) (lf 1335431) (lf 1335431)) (lf 792729753094504590) (lf 51133398212635) (lf 3326245)) (node (lf 95667109314694) (lf 11584834533905444192282) (lf 127008761233574) (lf 3457383)) (node (lf 102265051635858) (lf 1026937276964864194) (lf 70926084186161) (lf 133050571571216)) (node (lf 15503581351) (lf 62128917192783) (lf 136905641238745) (lf 1876131))) (node (node (node (lf 13355835527) (lf 15704342629) (lf 13355835527) (lf 13355835527)) (lf 132503030849681) (lf 139103053717661) (lf 3391803)) (node (lf 12013723795) (lf 11658617006051033448476) (lf 136904835915977) (lf 3408241)) (node (lf 10551681742394114621454) (lf 14564270279) (lf 64329148555347) (lf 126454038577176)) (node (lf 58827831861259) (lf 16309199059) (lf 139104664395965) (lf 11677769774))) (node (node (node (lf 5033517067) (lf 136355146301546) (lf 5033517067) (lf 5033517067)) (lf 133603213615283) (lf 63229100089443) (lf 3342663)) (node (lf 10268893331) (lf 139100905971869) (lf 130307900334283) (lf 3424633)) (node (lf 10805813401) (lf 129206375243915) (lf 68727597867123) (lf 131951865233436)) (node (lf 8633913990596238000266) (lf 16443449557) (lf 3187075) (lf 131953878499386))) (node (node (lf 918828891648401546) (lf 16443154581) (lf 1892455) (lf 3490139)) (node (lf 32437673631771) (lf 811075) (lf 110016824881924623227781164) (lf 3506559)) (node (lf 1417385) (lf 14832771277) (lf 9298276040563618513076) (lf 15704342558)) (node (lf 15906250925) (lf 1777753) (lf 3522833) (lf 16241942642)))) (node (node (node (node (lf 1597579) (lf 16107044954) (lf 1597579) (lf 1597579)) (lf 96218677297294) (lf 1558296054712582170) (lf 3326251)) (node (lf 82209907429036952849072136) (lf 102816351084699) (lf 62129454243881) (lf 3342697)) (node (lf 85837127537679366701088780) (lf 56630151012359) (lf 13577380161131920359472) (lf 10200793112)) (node (lf 3288670247) (lf 62128917192777) (lf 16712007896) (lf 16107462768))) (node (node (node (lf 40133852209159) (lf 16242221170) (lf 40133852209159) (lf 40133852209159)) (lf 11879653521) (lf 138553297895580) (lf 3277117)) (node (lf 14161436819) (lf 12685107357) (lf 136905372803241) (lf 3506545)) (node (lf 10551816850382935736334) (lf 15638077641) (lf 13651122103080490647634) (lf 136349643374616)) (node (lf 96218878664843) (lf 5973385299) (lf 139104060407996) (lf 131953073193006))) (node (node (node (lf 13624254603) (lf 138554572243056) (lf 13624254603) (lf 13624254603)) (lf 133603213598867) (lf 133606435250403) (lf 3359055)) (node (lf 1237127) (lf 4228341791) (lf 1062978719843958954) (lf 3219847)) (node (lf 319523) (lf 5436448843) (lf 68727597867093) (lf 286750)) (node (lf 4094009387) (lf 9003002018649834406036) (lf 3293443) (lf 639043))) (node (node (lf 43432789811215) (lf 1458342) (lf 65427854876743) (lf 3408225)) (node (lf 32437539397643) (lf 1859779) (lf 139104127639757) (lf 9663922192)) (node (lf 1876141) (lf 15906480269) (lf 8121147507) (lf 16912449566)) (node (lf 1433647) (lf 53332287234073) (lf 3522845) (lf 16913031292)))) (node (node (node (node (lf 1543626759) (lf 1876064) (lf 1543626759) (lf 1543626759)) (lf 62125695639569) (lf 53332555817037) (lf 3506479)) (node (lf 1543675923) (lf 103366643761306) (lf 66528037642281) (lf 3457387)) (node (lf 121506840682651) (lf 15503777927) (lf 132506990739664) (lf 102264782405656)) (node (lf 7046897705) (lf 131955422757064) (lf 68727329366077) (lf 16912449571))) (node (node (node (lf 900812294652502150) (lf 16913309820) (lf 900812294652502150) (lf 900812294652502150)) (lf 8855234388183685070992) (lf 53332287299617) (lf 3547567)) (node (lf 46731190542357) (lf 103916399599773) (lf 9150634525732254580904) (lf 3473779)) (node (lf 53328528793629) (lf 1663051) (lf 134706483716275) (lf 95667980976156)) (node (lf 129204227498123) (lf 7852466261) (lf 210015311806526) (lf 12482797626))) (node (node (lf 11476885643) (lf 7852171315) (lf 827491) (lf 3539279)) (node (lf 119307817394327) (lf 12617908384) (lf 1941613) (lf 3473789)) (node (lf 1368227) (lf 6241787981) (lf 139104933028083) (lf 548894)) (node (lf 7315267629) (lf 1777863) (lf 3514795) (lf 786499))) (node (node (lf 43432789794823) (lf 66524279119897) (lf 13208400238163494748198) (lf 3514795)) (node (lf 32437673615371) (lf 1679555) (lf 139104396091565) (lf 13087408144)) (node (lf 10846892702916925472774) (lf 1504246261309063238) (lf 66528440393833) (lf 12483584058)) (node (lf 11142112670088899674150) (lf 16711885001) (lf 3473695) (lf 1876046))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16643981390) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510351) (lf 1117012018828214424) (lf 3227941)) (node (lf 79174434898054) (lf 11584834534455804051498) (lf 127558852821190) (lf 3359079)) (node (lf 102814874558611) (lf 1745101) (lf 9298226494919463764140) (lf 126453501706256)) (node (lf 15503532199) (lf 53331750412365) (lf 113643749955258445950943288) (lf 1335386))) (node (node (node (lf 13355786375) (lf 16643981408) (lf 13355786375) (lf 13355786375)) (lf 132503030849705) (lf 53332555767837) (lf 3162419)) (node (lf 10134659219) (lf 68723570860061) (lf 136905372803303) (lf 3309933)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 1990771) (lf 10201333784)) (node (lf 1400875) (lf 63228026183699) (lf 14020102025498287898684) (lf 11677581358))) (node (node (node (lf 2885804043) (lf 138553901154406) (lf 2885804043) (lf 2885804043)) (lf 12550840499) (lf 12987084341976047943712) (lf 3293509)) (node (lf 1237015) (lf 12684992669) (lf 1630362445917470762) (lf 3342709)) (node (lf 53328528777233) (lf 58829174300683) (lf 134156727763122) (lf 10469769244)) (node (lf 6862972516324592599178) (lf 16443416787) (lf 8658034785) (lf 15369453626))) (node (node (lf 9887797121271134789642) (lf 16443154611) (lf 1908965) (lf 3359067)) (node (lf 972861642219094152) (lf 581699) (lf 68727060930605) (lf 3408255)) (node (lf 10773348927599370633250) (lf 14832738507) (lf 134706483601589) (lf 827422)) (node (lf 11611234445) (lf 14161600663) (lf 3326221) (lf 15705071722)))) (node (node (node (node (lf 1597575) (lf 1876058) (lf 1597575) (lf 1597575)) (lf 96768768688294) (lf 50033349713947) (lf 3211559)) (node (lf 1187857) (lf 103916399648939) (lf 1908841) (lf 3506535)) (node (lf 102265051635850) (lf 1630279) (lf 13577380161132188991568) (lf 136349106503696)) (node (lf 15503515783) (lf 53331750412305) (lf 136905574121688) (lf 15436374118))) (node (node (node (lf 11208417415) (lf 15705350250) (lf 11208417415) (lf 11208417415)) (lf 11879686289) (lf 139103053652125) (lf 3473723)) (node (lf 14161207443) (lf 11658900734476825231388) (lf 136904835915945) (lf 3441009)) (node (lf 10551816850933027127318) (lf 15638012103) (lf 64329148424243) (lf 128653061865496)) (node (lf 90067113590792198824411146) (lf 16309182611) (lf 139104597410012) (lf 15369355310))) (node (node (node (lf 9597722763) (lf 138554169589866) (lf 9597722763) (lf 9597722763)) (lf 12550824083) (lf 106993846205060452603936802) (lf 3424585)) (node (lf 10268893319) (lf 139100905906333) (lf 130307900334251) (lf 3449251)) (node (lf 10805813393) (lf 128656552321218) (lf 66528306159669) (lf 133051376877596)) (node (lf 8633913991695749628042) (lf 14564368533) (lf 3195139) (lf 133053390143546))) (node (node (lf 918828892453732493) (lf 1098981675319574676) (lf 65427989127267) (lf 3539291)) (node (lf 50029859676187) (lf 1630403) (lf 139104396091627) (lf 3539327)) (node (lf 1482921) (lf 15906513101) (lf 9150688575524852891828) (lf 16107044894)) (node (lf 15906349229) (lf 66526963769429) (lf 3375389) (lf 16643981379)))) (node (node (node (node (lf 1335443) (lf 16241279066) (lf 1335443) (lf 1335443)) (lf 1450033) (lf 1558295504352788506) (lf 3359023)) (node (lf 114909770817679) (lf 846779546229620890) (lf 66527500755017) (lf 3359083)) (node (lf 85837127663781805736280084) (lf 12027736542807803314182) (lf 132507057856721) (lf 10200834072)) (node (lf 2751782921) (lf 62128917192721) (lf 136905574121688) (lf 16241680498))) (node (node (node (lf 92919001391241) (lf 16643981413) (lf 92919001391241) (lf 92919001391241)) (lf 16174686377) (lf 138553297830044) (lf 3326269)) (node (lf 1220629) (lf 16980091067) (lf 136904835670185) (lf 3539313)) (node (lf 1318945) (lf 15638143177) (lf 13651122103080490647602) (lf 138548666662936)) (node (lf 129204361732267) (lf 7852433491) (lf 1056887) (lf 133052584837166))) (node (node (node (lf 10403045515) (lf 136355683172466) (lf 10403045515) (lf 10403045515)) (lf 8929061900174174208146) (lf 8634112179769926238370) (lf 3408207)) (node (lf 1253401) (lf 4228243487) (lf 129758144315562) (lf 3375485)) (node (lf 352291) (lf 6241755211) (lf 68727597867061) (lf 1335326)) (node (lf 3020251149) (lf 1777875) (lf 3326211) (lf 1597518))) (node (node (lf 43433863553039) (lf 1458326) (lf 13208400238713586335814) (lf 3440993)) (node (lf 50031738724379) (lf 696393) (lf 139104127639725) (lf 10939924496)) (node (lf 1876149) (lf 44535523139655) (lf 8121147495) (lf 11677319203)) (node (lf 26941189349415) (lf 66526963769369) (lf 3359007) (lf 737358)))) (node (node (node (node (lf 2617368583) (lf 15435874400) (lf 2617368583) (lf 2617368583)) (lf 11215841098488869093392) (lf 68725987057755) (lf 3522863)) (node (lf 3422740499) (lf 102816283967642) (lf 62129453998121) (lf 3506539)) (node (lf 121506840682645) (lf 1035937878814244998) (lf 132506990739632) (lf 10201096216)) (node (lf 11879653543) (lf 114912656949392) (lf 68726792364093) (lf 16912769148))) (node (node (node (lf 1138699) (lf 128658296356966) (lf 1138699) (lf 1138699)) (lf 1466419) (lf 12987084341976316444752) (lf 3178821)) (node (lf 99516339658901) (lf 139100906021037) (lf 9150666052578913616040) (lf 3506547)) (node (lf 18144022437905) (lf 50033081294923) (lf 134706483585203) (lf 102265050841116)) (node (lf 102816082649227) (lf 7852499029) (lf 8658067577) (lf 13087752250))) (node (node (lf 13624369291) (lf 4094107701) (lf 860261) (lf 3162451)) (node (lf 119307817394325) (lf 1540272) (lf 68727060930667) (lf 3506557)) (node (lf 1400995) (lf 5436448781) (lf 136905641320661) (lf 1597470)) (node (lf 7315365933) (lf 1777815) (lf 3547567) (lf 1597536))) (node (node (lf 43433863667727) (lf 66524279021593) (lf 128108608643271) (lf 3539297)) (node (lf 50029859659787) (lf 1745091) (lf 132507057627309) (lf 9664315408)) (node (lf 10847144904496058220550) (lf 1504246261309063182) (lf 66528440393817) (lf 1597603)) (node (lf 11142112670088899674126) (lf 14564270233) (lf 3490079) (lf 15435874382))))) (node (node (node (node (node (lf 1138823) (lf 16912449614) (lf 1138823) (lf 1138823)) (lf 97318524477583) (lf 51133398278219) (lf 3260709)) (node (lf 95667176464522) (lf 11584834534455804051482) (lf 127558852821158) (lf 3408231)) (node (lf 102814874558603) (lf 1876173) (lf 9298240007367613317292) (lf 128652524994576)) (node (lf 127004935774343) (lf 62127843434573) (lf 113643749955258445950812216) (lf 786467))) (node (node (node (lf 10134610055) (lf 16912449632) (lf 10134610055) (lf 10134610055)) (lf 11879702673) (lf 68725987057741) (lf 3326259)) (node (lf 12013707411) (lf 68723570810909) (lf 132506789404873) (lf 3285391)) (node (lf 18144022454287) (lf 99135754527527676485877768) (lf 65428794531939) (lf 10201374744)) (node (lf 32438747504683) (lf 12470404363979179180050) (lf 139104664527069) (lf 11677679662))) (node (node (node (lf 5033287691) (lf 131957099724906) (lf 5033287691) (lf 5033287691)) (lf 12148170899) (lf 106390194929469984315408416) (lf 3342661)) (node (lf 17044108140563) (lf 16980091053) (lf 1630362445917274154) (lf 3252619)) (node (lf 53328528744465) (lf 99739700883462732043010058) (lf 133605831098546) (lf 15369207836)) (node (lf 8633913991695816810658) (lf 14295916693) (lf 8657969249) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 12685058197) (lf 1941733) (lf 3391835)) (node (lf 972865490711134344) (lf 614467) (lf 110016382146554406048989228) (lf 3441023)) (node (lf 1384611) (lf 15906480331) (lf 139104933028053) (lf 1875998)) (node (lf 15906218155) (lf 1630359) (lf 3457297) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 15435874394) (lf 1204363) (lf 1204363)) (lf 96768768688270) (lf 1558296054712647754) (lf 3244331)) (node (lf 26939175854089) (lf 103916399648923) (lf 66528037642343) (lf 3211625)) (node (lf 1286173) (lf 56630151028807) (lf 13577380161132188991536) (lf 138548129792016)) (node (lf 8486285992611741450374) (lf 62127843434513) (lf 16712106216) (lf 15704809578))) (node (node (node (lf 13355901063) (lf 16107044965) (lf 13355901063) (lf 13355901063)) (lf 16174686381) (lf 138553297895628) (lf 3506491)) (node (lf 12013756563) (lf 12685107381) (lf 128108608430249) (lf 3457393)) (node (lf 10551816850933027127310) (lf 13490512009) (lf 65428660183123) (lf 131951596797976)) (node (lf 90068884478223274941366282) (lf 1089987672217763986) (lf 139104597409980) (lf 126455514972206))) (node (node (node (lf 10403029131) (lf 133057014022256) (lf 10403029131) (lf 10403029131)) (lf 16308986035) (lf 106994141352965631956762658) (lf 3457353)) (node (lf 1253527) (lf 9298010295745849426076) (lf 129758144512202) (lf 3506553)) (node (lf 10805780625) (lf 112163810721930) (lf 68727329415253) (lf 136349911810076)) (node (lf 1417261) (lf 16443482325) (lf 3227907) (lf 136351925076026))) (node (node (lf 1171471) (lf 12013854871) (lf 57731273482311) (lf 3318163)) (node (lf 32437539397651) (lf 1663171) (lf 132507057873101) (lf 83572547584016)) (node (lf 1876137) (lf 15906611405) (lf 9298262528114529304756) (lf 16241279006)) (node (lf 15906218125) (lf 53332287332377) (lf 3391773) (lf 16644595832)))) (node (node (node (node (lf 1597587) (lf 16643981402) (lf 1597587) (lf 1597587)) (lf 62125695688721) (lf 1810525) (lf 3408175)) (node (lf 7674638247921714299016) (lf 103366643826858) (lf 66527500754985) (lf 3391851)) (node (lf 85837127663781805736280076) (lf 15503794375) (lf 132507057856689) (lf 10939990040)) (node (lf 3825606697) (lf 132505178579089) (lf 2072701) (lf 16643981347))) (node (node (node (lf 110512261243017) (lf 16644874360) (lf 110512261243017) (lf 110512261243017)) (lf 132503030800529) (lf 53332555800657) (lf 3211583)) (node (lf 15944596496403) (lf 103916399665309) (lf 9150666052579048063176) (lf 3359091)) (node (lf 18144022470681) (lf 14564270217) (lf 13651122102529593851954) (lf 10469228572)) (node (lf 102815948431499) (lf 5704933397) (lf 1056831) (lf 136351119769646))) (node (node (node (lf 11476787339) (lf 138554706460786) (lf 11476787339) (lf 11476787339)) (lf 1482805) (lf 8929260084949279064226) (lf 3457359)) (node (lf 88520954929301) (lf 1432179320012783646) (lf 1062978719843958954) (lf 3391869)) (node (lf 417827) (lf 7315497035) (lf 112434528969722038816768052) (lf 11677319198)) (node (lf 7315234859) (lf 14564352199) (lf 3350935) (lf 737347))) (node (node (lf 25840603750411) (lf 1360022) (lf 13208400238713586335782) (lf 3473761)) (node (lf 32437673615379) (lf 696397) (lf 130307900154029) (lf 95667175669776)) (node (lf 1026919682631073954) (lf 44535523139599) (lf 7986896999) (lf 11678277678)) (node (lf 34637904994343) (lf 16711885013) (lf 3408159) (lf 786510)))) (node (node (node (node (lf 4764852231) (lf 15704342624) (lf 4764852231) (lf 4764852231)) (lf 11879702701) (lf 53332555816989) (lf 3211569)) (node (lf 5570224147) (lf 1548349) (lf 108807456308923179341512744) (lf 3539307)) (node (lf 121508719763613) (lf 1646665) (lf 132506990543024) (lf 13087473688)) (node (lf 11342766217) (lf 1728595) (lf 14020102025498824900700) (lf 102266258800686))) (node (node (node (lf 1006739467) (lf 131956831289446) (lf 1006739467) (lf 1006739467)) (lf 63225878454323) (lf 12986944727638820388896) (lf 3195205)) (node (lf 117108525703317) (lf 139100906021021) (lf 1925227) (lf 3539315)) (node (lf 53328528793625) (lf 58829174317131) (lf 133605898215603) (lf 13087506460)) (node (lf 129205167055019) (lf 7852433429) (lf 8658067569) (lf 12482887738))) (node (node (lf 13624500363) (lf 7852204085) (lf 893029) (lf 3277139)) (node (lf 720660063086346376) (lf 1540256) (lf 68726792478797) (lf 3539325)) (node (lf 1466531) (lf 7315628109) (lf 136905641320629) (lf 639006)) (node (lf 7315234829) (lf 14564253847) (lf 3383707) (lf 1876163))) (node (node (lf 96216999387275) (lf 1531963) (lf 128108608643239) (lf 3162467)) (node (lf 50031738740763) (lf 1679561) (lf 139104127393965) (lf 9664413712)) (node (lf 11745435815) (lf 1504246261309030414) (lf 66528440295513) (lf 639011)) (node (lf 11142112670088899641358) (lf 16711884953) (lf 3522847) (lf 15704342606))))) (node (node (node (node (node (lf 1204359) (lf 786522) (lf 1204359) (lf 1204359)) (lf 96218744414351) (lf 51133398278171) (lf 3309861)) (node (lf 95667176464518) (lf 11584834534455803985946) (lf 127558852591782) (lf 3424615)) (node (lf 85772310036618) (lf 1876181) (lf 1974385) (lf 131951059927056)) (node (lf 11745419399) (lf 53331750412361) (lf 113643749955258445145505848) (lf 1335392))) (node (node (node (lf 11208351879) (lf 15436914790) (lf 11208351879) (lf 11208351879)) (lf 16174686383) (lf 68725987057693) (lf 3359035)) (node (lf 10403111059) (lf 68723570745373) (lf 132506789404841) (lf 3375473)) (node (lf 34636831121435) (lf 14027399367) (lf 65428794531923) (lf 15369175064)) (node (lf 58827831894059) (lf 12470512450370236071954) (lf 139104664527037) (lf 11677728814))) (node (node (node (lf 2885902347) (lf 133056611369066) (lf 2885902347) (lf 2885902347)) (lf 16308936883) (lf 1859683) (lf 3211591)) (node (lf 17044108140551) (lf 16980091037) (lf 1630361895557480490) (lf 3375481)) (node (lf 88521223381137) (lf 99740291233316286277107722) (lf 2007157) (lf 128653330300956)) (node (lf 8633859947400709554314) (lf 14832836821) (lf 3162371) (lf 128655343566906))) (node (node (lf 95118293049483) (lf 16443220149) (lf 2007269) (lf 3473755)) (node (lf 1269787) (lf 680003) (lf 110016824868412175078228012) (lf 3473791)) (node (lf 1482915) (lf 13758980237) (lf 139104933028021) (lf 15435874334)) (node (lf 12685025453) (lf 118761350283414) (lf 3490065) (lf 16107724912)))) (node (node (node (node (lf 1335435) (lf 15704342618) (lf 1335435) (lf 1335435)) (lf 96768768655502) (lf 1558296054712647706) (lf 3309867)) (node (lf 82209907429036952849072140) (lf 103916399583387) (lf 62129454243913) (lf 3309929)) (node (lf 33537051025421) (lf 43435608825863) (lf 13577380161132188794928) (lf 85772107743256)) (node (lf 1384489) (lf 62128917192781) (lf 16712106200) (lf 16107044899))) (node (node (node (lf 13356032135) (lf 16108003440) (lf 13356032135) (lf 13356032135)) (lf 132503030833297) (lf 121510263619740) (lf 3522875)) (node (lf 14161240211) (lf 12685107373) (lf 136905372803273) (lf 3482023)) (node (lf 10551816850933027094542) (lf 14564335817) (lf 65428660052019) (lf 133051108442136)) (node (lf 102816082665643) (lf 1744981) (lf 139104597278908) (lf 128654538260526))) (node (node (node (lf 11476770955) (lf 136355548954736) (lf 11476770955) (lf 11476770955)) (lf 16308920467) (lf 106994141370980030466244642) (lf 3162443)) (node (lf 1237139) (lf 4228341807) (lf 129758144512170) (lf 3187075)) (node (lf 88521156264080) (lf 1679437) (lf 68727329415221) (lf 138548935098396)) (node (lf 3288703019) (lf 16443416725) (lf 3260675) (lf 138550948364346))) (node (node (lf 25840603766799) (lf 11946737814) (lf 65427989127239) (lf 3375457)) (node (lf 50029725442067) (lf 1728707) (lf 132507057873069) (lf 85771570872336)) (node (lf 1482925) (lf 14832738445) (lf 9298276040562678857908) (lf 16643981342)) (node (lf 8707709976289488486540) (lf 66526963769417) (lf 3490077) (lf 16912449603)))) (node (node (node (node (lf 873787397950750854) (lf 16912449626) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695672337) (lf 53332555817045) (lf 3457327)) (node (lf 7674638256168252833928) (lf 103366643826842) (lf 66528037642313) (lf 3441003)) (node (lf 85837127663781805736230924) (lf 127007083520135) (lf 132507057660081) (lf 95667712540696)) (node (lf 7046832169) (lf 132505178546321) (lf 68727329366109) (lf 16644333688))) (node (node (node (lf 900812294115631238) (lf 16912449637) (lf 900812294115631238) (lf 900812294115631238)) (lf 16174686353) (lf 53332555800609) (lf 3350935)) (node (lf 29139004497941) (lf 139100906021045) (lf 8855486620552901755048) (lf 3424627)) (node (lf 18144022470673) (lf 15638012041) (lf 134706483716307) (lf 10940022812)) (node (lf 129205167038635) (lf 6241853525) (lf 974911) (lf 138550143057966))) (node (node (node (lf 13624270987) (lf 138555109113976) (lf 13624270987) (lf 13624270987)) (lf 4094074931) (lf 8929278099347788546210) (lf 3490127)) (node (lf 88520954929289) (lf 12685025441) (lf 129207784521898) (lf 3416479)) (node (lf 811043) (lf 5167996941) (lf 112434676543674628493180980) (lf 12482723870)) (node (lf 4094042157) (lf 14564352151) (lf 3482023) (lf 1597530))) (node (node (lf 25840603750407) (lf 11946737814) (lf 13208400238713586106406) (lf 3490145)) (node (lf 50029859659795) (lf 11953940565911115726914) (lf 139104396091597) (lf 102264245534736)) (node (lf 1368103) (lf 43435743043599) (lf 2039929) (lf 12482723875)) (node (lf 34637770743847) (lf 14564368537) (lf 3440927) (lf 827470)))) (node (node (node (node (lf 4764917767) (lf 16107044960) (lf 4764917767) (lf 4764917767)) (lf 132503030849709) (lf 68725718605853) (lf 3309873)) (node (lf 5570256915) (lf 68723570860085) (lf 108807751456828358694338600) (lf 3178861)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 132506722107568) (lf 10201186328)) (node (lf 15637749927) (lf 63228026200147) (lf 14020102025498824900668) (lf 11677491246))) (node (node (node (lf 2885787659) (lf 133056342933606) (lf 2885787659) (lf 2885787659)) (lf 11289668610479358230546) (lf 12987084341976316444704) (lf 3227973)) (node (lf 954862087250813074) (lf 12685058205) (lf 58830516477995) (lf 3277173)) (node (lf 53328528793617) (lf 58829979639883) (lf 134156727894226) (lf 10469621788)) (node (lf 129204361715851) (lf 14564368595) (lf 8658067553) (lf 12482986042))) (node (node (lf 7453250302387237781643) (lf 12685058227) (lf 958565) (lf 3293523)) (node (lf 7969714099905612644488) (lf 12617908384) (lf 68726792478765) (lf 3359103)) (node (lf 1859747) (lf 7315496973) (lf 139104664576213) (lf 737310)) (node (lf 11879686315) (lf 1728711) (lf 3244301) (lf 15436636262))) (node (node (lf 96216999387271) (lf 33539064422427) (lf 128108608413863) (lf 3309923)) (node (lf 50031738707987) (lf 1745097) (lf 9298240007368016167084) (lf 9664462864)) (node (lf 127005338443943) (lf 1504245711217672206) (lf 66528306077785) (lf 1335374)) (node (lf 11142112669538808283150) (lf 136903762026649) (lf 3178789) (lf 16107044942))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x216637f82150f4d 0xde242dc45d09cd 0xcbc184485d8712 0x21862b9847290bf) (w 0x17ca431c6e10d05 0x123441145f38dc2 0xfcc39448659036 0x207c1f9872c90cf)) (q (w 0x1540404869909e 0x2104433881a90d7 0x21b636586c890cf 0xc22437c4510905) (w 0x1b84309487187f6 0x1b2436586728c27 0x1602439c4430d93 0x19ba43ac48d0ae6))) (q (q (w 0x21e609788778be6 0x21ee2ee86df0b71 0x1b7a43ec6e10cdd 0x2206337887f8dc2) (w 0x221622188838b72 0x189a443c8630d8d 0x222e33788898dc2 0x223641e83930e05)) (q (w 0x1b1a447c5d70d11 0x22462dc887f90fe 0x217a449c19f0975 0x1b84353489586c2) (w 0x144444cc6df112f 0x176c2fe489b8b72 0x227e36286a0913b 0x18fa450c4e70c06)))) (q (q (q (w 0x139e17b84e7113e 0xa622f3c6790bcd 0x934139489f8346 0x32c0c382749147) (w 0x229e30986a6914b 0x1d22454c24d0529 0x16e2455c811083a 0x176c37548ad8dd2)) (q (w 0x17e2457c5fd0b72 0x9ca458c6170d5e 0xbc426648b38186 0x51422148b585da) (w 0x3f409648b78726 0x22ee0d381fa9173 0x5a45ec7550eae 0x188a45fc15d04a2))) (q (q (w 0x9042ff86238d9e 0x8401c48c182c6 0x1a0e44b86829187 0x2316106805709a5) (w 0x16b2463c8b10259 0x1462464c1e103ca 0x62424248cb89d6 0x233e1fe8590919b)) (q (w 0x19c2468c5590a85 0x1104469c6d50dae 0x17762ee86d291ab 0x19da46bc2c70ee1) (w 0x1abc32a48d98cf2 0x236e11982e08cab 0x186432bc6790cad 0x237e43b844091bb))))) (q (q (q (q (w 0x41400b41298252 0x1b8433148e18206 0x18b2472c66f11c7 0x1b5c31448e78bb2) (w 0x19a2475c5f511d3 0x1e0c00b48e791ce 0x238c36947838fae 0x1e6c3f8801691db)) (q (w 0x1e1c3ed801691df 0x1eec3bc80168f0f 0xb840f382cc8ef3 0x175432248f185ba) (w 0x16e2479c60905ee 0xfdc43848f58dca 0x23de0c4820a90e3 0x42230bc5d70c2d))) (q (q (w 0x5a084c10b001a 0x8ec142410b8f12 0x119423385aa8f13 0x14442ed86b291f3) (w 0x23f635786e691f7 0x83247fc5db0c35 0x87416f49018362 0x1b52482c2c51207)) (q (w 0x17642fd49078dae 0x242e1fe858e9213 0x1102486c19f02e9 0x5d2487c5d90cee) (w 0x1e6c3db8911843a 0x176430c49139072 0x1eda2ecc5fb03fa 0xbda489c9130442)))) (q (q (q (w 0x119c2d649158c76 0x1e6c0ba491788ca 0x1754304479b9072 0x14c10845d582c6) (w 0x24662ac858e8c13 0xa52488c2211221 0x246e15782db03be 0x1644233855d1219)) (q (w 0xa52486c1590b1e 0x134a48ec29700b2 0x89c16d491f837a 0x228645081629243) (w 0x83a491c451099d 0x1942492c2270312 0x24a633789278dc2 0x1b5c332492b86fa))) (q (q (w 0x24be32a85f8925b 0x16ec411493186fa 0x170c3b749338b7e 0x171441149358ec2) (w 0x6840ba49378b82 0x79c2c7859104ce 0x24ee11682de9273 0x24f60ac815d04e1)) (q (w 0x1e7249fc25f04e1 0x1d5a4a0c75505a2 0x250e4a082d3059e 0x24f40c4893f1221) (w 0x24f60c484869223 0x1d5a4a2c1890421 0xbc42444947849a 0x123423b494985d6)))))) (q (q (q (q (q (w 0x6ec304829888ef 0x1dd43d080168c13 0x1f4c3bf80169297 0x1db422487688eff) (w 0x253e224881c929b 0x201a4a8c2610181 0x14fa4a9c74301d6 0x4ba4aac46108ce)) (q (w 0x255e16981fd1162 0x12e20c6c1590319 0x256628e851b0662 0x256e0be8221041d) (w 0x17ee2fd86790dd1 0x213a4aec8af025d 0x257e49b881f0b86 0xab44b0c2430529))) (q (q (w 0x118c233858c92c7 0x324125827292cb 0xcbc199851e92cf 0x175e2eb86ac92d3) (w 0x4402d84d308ad 0x209420f880692d7 0x7ac269496d8e86 0xdac282496f83c2)) (q (w 0x1b84349497188ca 0xa8c0d3828692e7 0x25de453850c92eb 0x1a4a4bcc6cb0d6d) (w 0x1b8435a4693912e 0x142c34984c292f7 0x25f612582968d27 0x140a2eec5dd0d69)))) (q (q (q (w 0x1b3c2e346b588ca 0x26062a4876e92ff 0x260e299897b0d8d 0x1dc219ac335006d) (w 0x171c00149819302 0x77c16d45c78b92 0x72c0e382af0b93 0x26161f984448397)) (q (w 0x8424c3c9070d51 0x1b5c30a4989830e 0xb3416d46298c52 0x5a40b582331317) (w 0x1f340d387b4931b 0x176e2ed862e931f 0x11560af846108a9 0x135a317c8890da5))) (q (q (w 0xe6a4c8c05900b6 0x264e28d851d0662 0x265602a805709ad 0x16aa328c8970ca1) (w 0xf3421748978a8e 0x26661c98510932f 0x1daa4cdc4eb0b55 0x98c2d7499d844e)) (q (w 0x1d8403786fe933f 0x268e35786989343 0x26960f081e70419 0x1a524d3c1a70989) (w 0x151c2d646958dae 0xacc2d749a989b2 0x26b626c85b09357 0x1ade35b86cb0d2d))))) (q (q (q (q (w 0x7ea4d7c5db0505 0xacc14c48a7914e 0x26ce26c85189363 0x196a4dac3cd0b61) (w 0x26de31d865b8d9e 0x18ec327c6cf0c9d 0x168a1a2c2f7068a 0x8ec13949b989b6)) (q (w 0x26f626d850e9377 0x7f24dfc6cb0d0d 0x18a4144497792ee 0x270e1e383089383) (w 0x146428e81a10971 0x221e4438474938b 0x162a4e3c3c10611 0x16424e4c48b0a8e))) (q (q (w 0x6842c849cb8916 0x273e0df8210939b 0x5a30dc8fb0c35 0xb8238ac71d0e2a) (w 0x25fc31d48fb8426 0x15ba31dc2f70006 0x5a4bfc5a904ce 0x93413b416582ca)) (q (w 0x274e126829a93a3 0xa624eac1e705b9 0x23cc0b149d7855e 0x27564ea82e091e7) (w 0x114a4ecc3c90b55 0xc0c219445388c2 0xe4c22144318862 0x276e33c86b08867)))) (q (q (q (w 0x274a4eec3cd0a7d 0x16bc3db49d38382 0x2786112820c93bf 0x278e06780d1002d) (w 0x27960958877087d 0x9ca4f3c24d0a89 0x1b5c2fa49e9848a 0x27b6475812c93d7)) (q (w 0x21fe2dc887f0b09 0x10fa4f7c5710a92 0x24b437148839106 0x106c4f8c5b9081a) (w 0xd0431d49f38b7e 0xdb428149f58676 0x131c14085348a07 0x14d6119851a8503))) (q (q (w 0xe241bd89290875 0x27e626d84c093ef 0x27ee07e82d10255 0x19924fec14905b9) (w 0x10444fd89eb93d6 0x3ac20849ff81fa 0x7a42814a01867e 0x199a501c51f0a32)) (q (w 0x1a6634c8a058d5e 0x25a428d84fb0611 0x98c1338294940f 0x4b443b84429413) (w 0x4aa43bc0710716 0x161a505c2d101d2 0x21ce24683f310e6 0x10fa506c41b0821))))))) (q (q (q (q (q (q (w 0x4b2507c40f11ca 0x19da2fdc5b90bf6 0x9342a049db93b6 0x123c1c8850a9423) (w 0x284e279856e891f 0x5d450ac4ef0975 0x285250bc5630ab6 0xefc12381750b1e)) (q (w 0xc2450b853f0a82 0x28142094a15833e 0x1e7428580fd0d5a 0x1d543d388a30712) (w 0x28163d2839d07c2 0x15141318a1302e9 0x1ed42e08a050a7e 0xbfc25284a90f62))) (q (q (w 0x1224245819f142a 0x1e843d587750906 0x1e72502c4d908a2 0x198c50680fd1146) (w 0x106c2ce86d30dc2 0x157c3da87b70b86 0x1e9c18485470ab6 0xc541f287550a7e)) (q (w 0x1e8c3d28a0507be 0x133c19c834909b2 0x11443d087ab09ae 0x5d41608504940b) (w 0xb74170896f046e 0x1ec427587b69427 0x28662e085bb142b 0x28562e285bf1429)))) (q (q (q (w 0x156c50dc3f50b1d 0x287e1c4850a943b 0x17a510c13d0ea9 0x1bd4036873900ca) (w 0x220c43b812d083a 0x14fc07e88af0996 0x228c1e4879d1286 0x1e9c3d2875507ce)) (q (w 0xf9c1f487a30ae6 0x1e7407e812b0186 0x274c4a188af0eaa 0xf9a032c5730f4a) (w 0x288e38b80cd07ee 0x1eb418d8065027a 0x1ed43d387550f42 0x129c2424065943a))) (q (q (w 0x1414513c183144b 0x6e42b1855f02ea 0x1dd42288a050a7e 0x110a514c3030f56) (w 0x1b8417b866f070e 0x18dc36f84190c8a 0xc2e985b91106 0x93406380c51286)) (q (w 0xf241fb85430e2e 0x1e7c06183e707d2 0x1d541d787a90ee6 0xfde3d387a50f46) (w 0x15cc515c8af0255 0x19dc1f9843e945b 0x33436d86790e2e 0xa741f387b70b42))))) (q (q (q (q (w 0x10742a383c90abe 0x93439c8543052a 0xfdc516894311c2 0x1e943aa87a10eea) (w 0xfde07385730f4e 0x1641fb8a211445 0x28743da831b00ca 0x1eb401d87a10f4e)) (q (w 0x8c417040659452 0x23861c487b087ef 0x1edc33784eb0886 0x220c36f841b0dc2) (w 0x66c0c64a238b72 0x28be16382dc9453 0x19450aca150f4d 0x28b409e871680cb))) (q (q (w 0x1e9c06180cd01fa 0x28641f387551286 0x1ed44e98a2d8f3a 0x1eb418d83c90ab6) (w 0x13243d28a050a7e 0x1e84032805d00b6 0x281645789fa80cb 0x70a518c6e30b71)) (q (w 0x151426b88bf03ca 0x278c18d83e69467 0x28de0538272946b 0x93c2a183c91469) (w 0x19400b8a3308a2 0x5a519c7750f42 0x15143ba8a35849e 0x19451987a10992)))) (q (q (q (w 0xaf615e873880cb 0x132620d841d0f6e 0x41a4efc41b13be 0x132c14a829b0562) (w 0x1c00289e7049a 0x1b5436b8a309467 0x9d251dc59d1473 0x106c4414a3d8302)) (q (w 0x284e51e8a12947f 0x27f24efc41513bd 0x284c37a4a418562 0x1d543d58133027e) (w 0x1dd400289e30f4e 0x250c5114a138f42 0x1bd2511c7a51466 0x7b40388399012a))) (q (q (w 0x5d409684ef03d2 0x250c12380fd115e 0x28f44e882770f3a 0xf9c011802f0052) (w 0x278c5098a2307d2 0xc0c3d087ab0eea 0x1e8c2b98065000a 0x8e3d387a50eaa)) (q (w 0x9c2014c64505ed 0xb1c4fe43998056 0x287401187b49427 0x1e841a640238f5a) (w 0x1401183031447 0x614512402380ca 0x12120c2c1750a0a 0x5a450b8483005e)))))) (q (q (q (q (q (w 0x14fc2b1855f030a 0x8a0c2c30308a2 0x1dd40328185142a 0x23f434440238f56) (w 0x1ec424688610b72 0x6161c0844080cb 0x1a2636f887d0875 0xe24285868308e5)) (q (w 0x70445f4683891a 0x23f62ed86ea90fb 0xa1250ac5b90512 0x276c21d4a178546) (w 0x19442854a258a16 0x290e1c4885d1467 0x1212522c23305b5 0xfa42c84a478306))) (q (q (w 0x142c21d848b1493 0x9d2525c7a30712 0x278c1394a4d805a 0x12342c887b4949f) (w 0x10ec28583e90916 0x292a528c7a30712 0x1b5436b86710d52 0x14fc2a3856f0b3a)) (q (w 0x292e3d587b70b7a 0x16341f4848b1449 0xfa45164a538b1e 0x12343418a250616) (w 0xe2452987b50ae6 0x292c22385390f46 0x16f426c8247049a 0x106c27687ad0f62)))) (q (q (q (w 0x8c18484f10f6e 0x2942341c7ab0f42 0x1b5436b86710d52 0x1a0c2a185470b3a) (w 0x1ec42de84d90836 0x13c43db84ed0f5a 0x1eac3d080230612 0x1aa644888748d07)) (q (w 0x9c4139802b0319 0x250a516c16b1123 0x1a0c3d34a4b849a 0xe2451246838f4a) (w 0x291e2558a4694a3 0x151413181750ade 0x13d434184510a7e 0x1dd4011830909e2))) (q (q (w 0x1102011c7a10f56 0xa643ce468391ca 0x9d4017831a94a7 0x295e1d4830894ab) (w 0x9ca44cc8990b71 0xf4c2c78a598a76 0x8c2b987b507c2 0x49c2074a5b8f5a)) (q (w 0x198c093c5b90882 0x1b5c37086e30ce2 0x49a36ac6d50da6 0x1abc37386670cea) (w 0x1ed4246850b0d5a 0x1b542ce85470b1e 0xe2427887b70836 0x1d543d187a50612))))) (q (q (q (q (w 0x1e843d583a907a6 0x1eb4011839d09b2 0x49e3d885c514b6 0xb7a356c5470b1d) (w 0xacc4a146d58266 0x296e24688608dc7 0x163a093c1270f4d 0x8dc1704a5d877e)) (q (w 0x4cc09f86f514bf 0x295e2768a5694c3 0x8c3d587a1024e 0x298e2c787b4824f) (w 0x1642532c0ab04e5 0x13d40ba4a678956 0x163c1e1855d0612 0x122c52844f594ce))) (q (q (w 0x29461ef84830f46 0x29a62ae82470a81 0x13c42ac8a5d0611 0x13d61f484f494bb) (w 0x294231fc63f05ed 0x1ec4093845109b2 0x8c52e87b70836 0x49c27a87ab0f42)) (q (w 0x1dd43d587a10046 0x167227ac7a50f4e 0x15ec528c50b130e 0x224c2444a6b8afa) (w 0x122c28548938906 0x224c1ef802294db 0x1eac093845109ea 0x13d6251858a824f)))) (q (q (q (w 0x1e843d58a57024d 0x16fc3d341278046 0x28643da8a5d0f6e 0x8c3d087ab024e) (w 0x49e0178a4c8047 0x1e7250cc0d104e9 0x15642d54a5781fa 0x29be19c84d294bb)) (q (w 0x3f41444a718346 0x29d601783e694e7 0x1e7407e89bb0511 0x16dc3d287551146) (w 0x29541f34a778346 0x1b84337843b07d2 0x106c3d08a770c4e 0x9c2313c7a50f4e))) (q (q (w 0x163c0dc8539121a 0x134c31383db13c6 0x8c3d08775099a 0x1ec43d387a30712) (w 0xfa418583e694ab 0x19bc329843b10ba 0x198c33286e10dae 0x228c3ce80fd0822)) (q (w 0x295419c834913c6 0x1d543d087750836 0x1e9c3d183890f4a 0x222c14146638f62) (w 0x134c3ce843b0346 0xa7411d824d07d2 0x150c2c7841506c6 0x1edc2ac8a5d0b5a)))))))) (q (q (q (q (q (q (q (w 0xe2401185b70cc6 0x198e3d887a70f46 0x1ce44fe893905c1 0x4cc09e81390e2e) (w 0x19bc21d844107d2 0x106c2dc86df0dc2 0x2432332c7ab0eea 0x9cc138891b07b6)) (q (w 0x220a445c943049a 0x105439c83e90272 0x156452e842b0b1e 0x198c44586650f6e) (w 0x1d543d187a50712 0x1e8418480230f4e 0x1e9a331c7b10f56 0x67c25b48a38b8a))) (q (q (w 0x168252ac5911273 0x29e62c78a778a8e 0x29ee2ae82470a85 0x104253ec5470b19) (w 0x228c3314a7f81fa 0x70452746638f62 0xbda451c943049a 0x19b41868a4f8c86)) (q (w 0x58c223860710c2 0x15442a981950a7e 0x21d42c385110a8e 0x19e4366868b0d62) (w 0x289421d84e30cee 0xe2424685730b82 0x2a06223853e8d9b 0x14fc2a282630add)))) (q (q (q (w 0x21d420a88969507 0x170433786c70876 0x138c0c8821a912f 0x142c2888475027e) (w 0x19bc35386870882 0x1b7c37286e10d96 0x1b9606682728d0f 0x1a1c2dc8943049a)) (q (w 0xbdc321866d0c3e 0xfcc1f783eb0e2e 0x106c54186cd088e 0x1ea43b9879f0b2a) (w 0x12342b985c10f56 0x187e1c487550f6a 0xfbc1f581d909cd 0x1a9c44b850b0a22))) (q (q (w 0x12342e087a90f3e 0x1b242c044e78f6e 0x10542a3843b0c87 0x16e244bc5b10b5a) (w 0x1b8436f85730b82 0xd3c3d8838909ce 0x1c5a542c4bd0f5a 0xfcc1268a878dca)) (q (w 0x2a143718943112e 0x1e941c4861f0f6e 0x17041a787a70f46 0x1ec43da848d0ae6) (w 0x1b9c2dc461f8f5a 0x8c331861e8dcf 0x187e3d587a10612 0x16e2331c3950a39))))) (q (q (q (q (w 0x12c40ba46898d12 0xda412f896f0a32 0x29742a185ad06c6 0x3f452948978ab2) (w 0x1bd409f887701ce 0x5d411781e703be 0x1dd428c851d0962 0x17f40974a538f56)) (q (w 0x4fc03886390186 0x134c37a867b0c4e 0xe041b083950876 0x106c2df8a7b14a6) (w 0xc2430f88970f6e 0x1dd43d580230f42 0x220a529c7550f46 0x106c2df8a5314c2))) (q (q (w 0xc2430f88970f6e 0x1dd43d580230f42 0x24a42204a538eaa 0x2a160388a5d86f6) (w 0xce4544c38b027e 0x77c11784d30dea 0x146428e84b102ea 0x295a545c7ab0eea)) (q (w 0x30c4f181290382 0x1bd4313813f00e2 0xe041b0839509a6 0x106c2df8a7b1516) (w 0xc2430f88970f6e 0x1dd43d580230f42 0x163a094c7550f46 0xe0454586278aba)))) (q (q (q (w 0x294c1f481290cca 0x106c2df87551116 0xc2430f88970f6e 0x1dd43d580230f42) (w 0x30c13a41298f46 0x1bd244bc1771117 0x4a43d349e3846e 0x1ba445185b88253)) (q (w 0x106c22086770cf2 0x1ed42e187a10eea 0x3ac15e879c8dd3 0x1b8c2fd82bd81fa) (w 0x1c437487b70b62 0x1ed42e18755027e 0x228e16385b08dd3 0x1ba437a4a538e72))) (q (q (w 0xe543d184d30f4e 0x15cc1c0836106d2 0x8c09487b5138a 0x1eac3d083090f5a) (w 0x26dc17b41298c3e 0x1ba649584428c3f 0x278a094c1290f49 0x19e4334492b827e)) (q (w 0x23f647e85b88cd3 0x163a4dbca1d0251 0xf1c2c74a8b87d2 0x1aa635487b0951b) (w 0x1963d6857300c9 0x1aa63d685730d51 0xf42547c4e11449 0x1741a640bd817a)))))) (q (q (q (q (q (w 0xa121e8c4cf099a 0x296c3d848fd91fa 0xe245474a918f5a 0x1e9a366c48d0d9a) (w 0x16ac3db4a8f8b86 0xbda549c4150836 0x18dc285864509c2 0xc7c37086210d4e)) (q (w 0x19436686df0d0e 0x1dcc3cf841b0b72 0x1eb424685730f52 0xf9a310c7b10712) (w 0x2a44095830b0186 0x19e431c868b0bfa 0x4e422086770cf6 0xaf420a83c70e72))) (q (q (w 0x1edc2d685ab0852 0xebc3d883890c42 0x220422045fd951e 0x191620d86218b72) (w 0x1edc2d584150c41 0x27141c08a610c8a 0x1eac2a18a4b0bfa 0x1d543da8a8f0ae6)) (q (w 0xfcc54345fd8f5a 0x1dcc3cf87b10d9a 0x1a1e20d87ad0f52 0x1a2e2d0829d05b5) (w 0x19dc33c82370db6 0x29841c0839b0882 0x1edc20d8687138a 0x17f42a3855f0a72)))) (q (q (q (w 0x1e8c3d283d1088e 0x1ed454787a70eaa 0x1eac0948303136e 0x70a094c0230f42) (w 0x5d22fec28b03c2 0x288a2e4c4ab0b92 0x1334491830300ba 0x19de094802308a2)) (q (w 0x1722317c62f0b41 0x172613187ab0eea 0x120c242802f1469 0x14fc2d88a830b92) (w 0x248c2a2805d0bfa 0x19dc18483630eea 0x114426687ab0f42 0x1462094c1290046))) (q (q (w 0xf5c13945c98946 0x19de29e82728bfb 0x16c2343c0710259 0xe6413946cd8566) (w 0x1c4498812c8733 0x115617884548dbf 0x2542370c19d1185 0x57c2294775814a)) (q (w 0x94e0ae825288a7 0x15b22b5c4670ad5 0x57c22b456d88ce 0xeb617783ac88af) (w 0x7120e1c15b0385 0x56c0e441c582b6 0x71e0ad81c68393 0xc6a1a6c2ed0699))))) (q (q (q (q (w 0x119c2b4431b85d6 0x15be233856e8ad3 0xd2a280c4650a01 0xbb444a434b85da) (w 0x12d623184b49103 0x12ea25bc463096d 0x119428244bb88c6 0x13fe23284fe8a0b)) (q (w 0x25fa25cc4630971 0x54c0d64895879a 0x21d62e08874835b 0x155a24ec45b0939) (w 0xb8c189455788be 0xc4e172834685c7 0x12821a3c45b093d 0x117c2aa449f88b6))) (q (q (w 0x9060aa82408943 0x5e211fc155047d 0x1174274417982a2 0x139622e84e489d3) (w 0xe9a1d2c2e70749 0x54c0d543a785ce 0x5460a8817a8357 0x112a0bdc1570899)) (q (w 0x55c227444b82ae 0x11360658a3c82af 0x72a227c5c5116d 0x171421941cb82b6) (w 0x15560aa88c08867 0x290a45bc5c513ed 0x250c45e48c18b8a 0x230e0af896a917b)))) (q (q (q (w 0x2892498c2e513e9 0x170c43949518b8a 0x17462e8800290e7 0xa2e9c5d30005) (w 0x173400145cb8b96 0xe2e780028b9b 0x58a2e7c5ff02c5 0x180c0b145ff8c02)) (q (w 0x180e30281628c03 0xb520b1c60702c5 0x18f417b42d58c6a 0xbde32082f68c0b) (w 0xc92303c64d0649 0x1bac2dc43258c96 0x17b636b85ec8b73 0x1792192c6cb0649))) (q (q (w 0x1abc30345e58d5e 0x17be33c85ee8c0f 0x17c22f4c6390bd1 0x1b3c33e45f18c72) (w 0x172e36885ca8c6b 0x18122ffc6d10bfd 0x1b142e646058da2 0x180636286008b9b)) (q (w 0xa31cc6c50c7d 0x1a9430140038d4a 0xbde35282f68c07 0x197a2f0c66d0bc1) (w 0x19b42e8463d8cda 0x18fe3368a4e8ba3 0x18422f1c6370bc5 0x18dc31246118c6e))))))) (q (q (q (q (q (q (w 0x18ce31b86328c4b 0x5a2e9c6370ba5 0x59c00b415982b2 0x57e0af801682cf) (w 0x5a0adc15b002d 0x1d4c00b415d82ba 0x19063c580168c6f 0x5a325c793002d)) (q (w 0x1cdc00b464d8f22 0x19b63cb80168cbf 0x5a33cc78d002d 0x240ba40178de6) (w 0x3e00781748013 0x5d2009c01302e9 0xba40bd41758ef6 0x112e174844a82f7))) (q (q (w 0x5ea0abc2e902ad 0x1164225417b88b2 0x55e22c815685d3 0x114a085c7dd0215) (w 0x118422b444b85e2 0x19f6233889488af 0x5d20afc2f102bd 0x1d6c31b41758fba)) (q (w 0x19063ef86408c6f 0x1932325c7e90c95 0x1cf432f464d8fce 0x19b63f6866c8cbf) (w 0x5a33cc7e30cf1 0xb3c4ba40178df2 0x1abe02c88c28d4b 0x28fa362c13f10ed)))) (q (q (q (w 0x16fc32246cb8b7e 0x1b3e2b988728c8b 0x1222368c5c114d5 0x24b432946d78316) (w 0x1bce47482848dd7 0x57237cc0f3142d 0x147239bc00f0012 0xc8c479473d86da)) (q (w 0x124c24a88f28ea7 0x5bc02c81c68927 0x41a24ac297052a 0x17d23bdc29700b2) (w 0xf044ee46f38de6 0x15041e185448f17 0x1e46497812c8f1b 0x146428f81e90d69))) (q (q (w 0x27e44d186e68f27 0x14023cbc7af0f62 0x23b420847df83d6 0x107c07985a310e7) (w 0xc2c44948778546 0x13d62ad84f4912b 0x1302461c92d1461 0xa7416e492f888e)) (q (w 0x25d60c5827492d7 0x25fe0bd85d30d01 0x28424dbc29d0b45 0x27b414349dd8a8e) (w 0x27de2e9866093eb 0x3c00980091295 0x288e1ce8542942f 0x1e441bd4a258476))))) (q (q (q (q (w 0x280a3c8c071071a 0x1a542604a358946 0x33c068894a947b 0x290e18c894a947f) (w 0x103c20883a31261 0x1a164838684949f 0x194a535c96b0b41 0x136428e4a3d947a)) (q (w 0x19441bc4a878b46 0xac416e46518a16 0x1ce41e7811e951f 0x39c15e80eb0b5e) (w 0x2a460f28504823f 0x84c16d4a9589ae 0x16ac26c850a952f 0x2a6e01381589533))) (q (q (w 0x2a76272863f0d45 0x252a2fdc0710bf5 0x28ac3aa4a9f814e 0x2a8e2a487b69543) (w 0x2a9627184e111e5 0xb8416e81e70471 0x2aa644c850a954f 0x1be2555c4db0a15)) (q (w 0x107c29785270c5e 0x2ab62ed86f88c5f 0x2abe075841f081d 0x15aa558c2670b61) (w 0x2ace2d585b104ce 0x2a4c2d780230fbd 0x1eac184855f082a 0x744fb47df8f42)))) (q (q (q (w 0xdec0d4809f074e 0xde43ce840d0822 0x111c126833f098e 0x4a429f85430f5e) (w 0x249c47189730752 0x157c3ef843b0cde 0x1eac3d08309075e 0xe243d987730f3e)) (q (w 0x28bc39c47df8f62 0x2ad63d2841d13ef 0x198417182f3074d 0x10404f85d30c92) (w 0x21742068411003a 0x19bc49388e30cc3 0xcfc55a843b116e 0x1ec41c487730f3e))) (q (q (w 0x1ed435484690f4a 0x224c1a48a42956b 0x4a422883ab099a 0x1aa455a87af0046) (w 0x1f7c3d987b50f56 0x1ce2354c7a30f4a 0x105420e85af058e 0x22b446c843b156b)) (q (w 0x1d5255bc7b10712 0x2aee2088ab9857a 0x19bc26c88e30b5a 0xcfc55a843b12a2) (w 0x133255ec7b10712 0x8c22885ab06c6 0x15e43d68abd0f5e 0x1aa42a38ab70ae6)))))) (q (q (q (q (q (w 0x1e943d187b50fbe 0x107452946a98f66 0x70c26747df882a 0x1ce429b84c90596) (w 0x105420e8a930b62 0x13040ea84e894a7 0x13dc45144e9898e 0x2ade20e8739082a)) (q (w 0x2a4c29f84d9125d 0x2adc184855f0752 0x1482497c7ab0f42 0x157c29f4abd846e) (w 0x13dc2608309088e 0xe2c37a8abd09b2 0x103421d839d0702 0x23642c0848b125e))) (q (q (w 0x22b4436892d0d2a 0x1eac3d088f51462 0x1eac50b492f867e 0x157c16385ae942f) (w 0x1ce455b8abf8612 0x1eac3d08415083a 0x2b0e1608a169583 0x146428e84a703ce)) (q (w 0x13dc2d585ad06d2 0x19bc4718aba958b 0x79c50b4abb8876 0xe0428c851d094e) (w 0x8b450b4abb9576 0xda428c851d094e 0x2b142b08abb0b62 0x16b2563c33f09ee)))) (q (q (q (w 0x187c1d34ac99576 0x27c1c383830c3f 0x236420684110876 0x1364260869b0cd2) (w 0x111c1238ac91597 0x157c1d4853f0a86 0x2b045638309075e 0xcfc49785730f5a)) (q (w 0x1e7c3d487ab0f42 0xd24266492f8f66 0x294e5498a530a6e 0x14dc4e283691335) (w 0x158455d4ac788a2 0xd8c4e2899b0b62 0x2b1c266833906c2 0x4a41d4830914a6))) (q (q (w 0x1e8449787af0046 0x24be3d987b50f56 0x2712529c33f0819 0x13dc56285ab06d2) (w 0x97c56445ab8f56 0x114c19f8acb0b5a 0x14fc2a187af088e 0xc241d783a90252)) (q (w 0x24bc2a38ac10b56 0x1ea43d587a10d52 0x1edc3d287a30f3e 0x13242d845ab8f66) (w 0x290c44944c9882a 0x1eac49184510382 0x1aa609483ab0046 0xb8a497c33f13e1))))) (q (q (q (q (w 0xdec42e89f1803a 0x73c1434a438712 0x16bc0b1879d053a 0x1ea42a3854b13be) (w 0x14c22a5c4150ee6 0x1024174854b080a 0x191c33f8a43067e 0x126424b86050c7e)) (q (w 0x1ea4285850f091a 0xe2420b84190f3e 0x23d44bc85b90bb6 0x21ec35388ad0cae) (w 0x136445144058ae2 0x1ce420a87b5080a 0x1e431d454b883a 0xde41bf83870086))) (q (q (w 0x160424584830616 0x47c20983a30a52 0xc2422487ad0eaa 0x136427b84c1098a) (w 0x1dcc3cf87a90f56 0x12f422b833f0ae2 0x228a4efc7a10a46 0x1eba55dc739082a)) (q (w 0x1f7c563c4eb13be 0x21b449686950cae 0x15c447a8a31115a 0x105c20c84150f6a) (w 0x1e8c3d3854b0f62 0x1a261c486888a97 0x21fc2c081990939 0x23d443684490a52)))) (q (q (q (w 0x1a3435084e90ae2 0x24bc1cf86050c72 0x15c45188695067e 0x1a3611b851c893b) (w 0x1bd424e87af09d6 0xe041c383830716 0x1ea445688d90876 0x1a243d887b70f3e)) (q (w 0x147243fc7b50ae2 0x2b261c0838b13c6 0x1e8c3d3854b10fd 0x1124260454b8f6e) (w 0x136427587af067e 0x1e9c2a585aa90ff 0x11244f8454b8f4a 0xcfc260837b06f2))) (q (q (w 0x10143d884eb0f5e 0x1a5432b87df09b2 0x1ed42b88a31115a 0x106421a86050c8e) (w 0xfac1f7879f0f52 0x174c32444058f6a 0xe8c02385ab803a 0x104442e837b1486)) (q (w 0x24b419f892f098a 0x22b432b8a310d2a 0x1042d54acb8712 0x21741bd8a430746) (w 0x2b361c4840d0822 0x1e41be801f0261 0xe8c20589310eaa 0x18fc33f82e90a62))))))))) (q (q (q (q (q (q (q (q (w 0x12345658acd0676 0x1e7c3d4850b0afe 0x22741f583ef0ee6 0x24b447a89790b72) (w 0x1a9c45686571462 0x7e1c4857110f6 0x1e6214842b0611 0x1ce41638acb8b62)) (q (w 0x1d543d587a10272 0x110400f84d9159f 0x15c445688d90712 0x47c214873895a3) (w 0x10443aa811f9402 0x13ac18487af067e 0x10a63d587a109ee 0x2b3c569cac90881))) (q (q (w 0x2b443d8842915ab 0x2364518892d0f46 0x1ce2214c571115a 0x1e8407582bd1596) (w 0x10443aa8acb8f56 0x1e8c202842895a3 0x1d52214c7b50f4a 0xdec2208ad7824a)) (q (w 0x24b432b88d90822 0x2b6619f8a31115a 0x238c1f3839d0819 0x194406686a70616) (w 0xcfc56c857d0a16 0x1c5c26c80230f5e 0x1102328c38907e6 0x22b446c8adb959e)))) (q (q (q (w 0x133419c840c95bb 0x4a4228839d15bf 0x1ebc19f8ad095c3 0x19c456d4ae395c2) (w 0x1eb45718adb925a 0xe243288add0ae6 0x47c2084ae58f4a 0x1d54260869b0cd2)) (q (w 0x157c1d4853f088e 0x13dc3d78309067e 0x1eac3d084d90046 0x236421c8ad2823f) (w 0x1e8c08f88ad15ba 0x24b43388ad48873 0x10e42b987ad15c6 0x1e8c57287b1023e))) (q (q (w 0x10a43d987b50f4a 0x11b4285411f8f6e 0x1a9c2608a4310ba 0x22b443d86950cae) (w 0x28cc52144399462 0xcfc21c85730afa 0xfbc26c80230f5e 0x1ecc3d888a30873)) (q (w 0x107439c8435082a 0x1ea420c86050c8e 0x28ce1f783eb0f3e 0x2f62af83a90179) (w 0x28cc05e8ab70611 0x47c20a841d0e72 0xfcc38b84290f66 0x1e9c3d587a10a96))))) (q (q (q (q (w 0x1edc3d287a30f6a 0x47e2b888ac817b 0x74324809f0ba5 0x10342088429808e) (w 0x131445b8a4310ba 0x25443d78497067e 0x1dcc3cf84d90046 0x1eb4571854b8712)) (q (w 0x238c49386890ae6 0x47c3d9866f12e6 0xfa41c4843b11b2 0x19263da87b10f4e) (w 0x76412e81951141 0x12344a885870a22 0x19243db48a190ea 0x290c0bd8a3c8c93))) (q (q (w 0x181431f86470cfe 0x290e51787b6947b 0x1ce256ac18304e9 0x1e9c324841d1486) (w 0xe0c4ef46498f46 0x236443686950876 0x23d451886570cd2 0x1ebc1d783c7023e)) (q (w 0x1e8427b84eb0612 0x15c41f487b70f56 0x2b2421d49df8f6a 0x2762521c11f11b2) (w 0x277c52149d9878e 0x277e1f487b50f4e 0x28c434a8a810981 0xf642434a81867e)))) (q (q (q (w 0x97c50b84a70306 0x2a042b985430f5a 0x157c1e383bf0b5e 0x13dc27c87af0612) (w 0x1eac3d084d90046 0x2b844e243bf8f6a 0x2b3c4414a818f56 0x19bc4718ad0959f)) (q (w 0x8bc50b4ae58876 0xe2c28e86f5046a 0x1ebc19f8ae50702 0x2b142b083d30252) (w 0x1ed456785730f5a 0xefc4ec830907d2 0x277c3d987a10f56 0x19243db87a30f4e))) (q (q (w 0x2b1a1dfc7a5017a 0x195c334886d0d2a 0x15c408f88f51462 0x277c4ec8ab293bf) (w 0x277e1f487b50a46 0x1eac3d084f7157d 0x277c45187b70f66 0x106420b841d0e72)) (q (w 0x2f432483bf082a 0x1edc3d287a30f4e 0xa061408412817b 0xdec1bc864713e1) (w 0xefe1f784350c0a 0x10ec1c383830939 0x15c42a48a3a893b 0x192626c80230f66)))))) (q (q (q (q (q (w 0x126428881950b05 0x160c24682e893bf 0x58c12b825b0a66 0x138431f867f13be) (w 0xfac2ce85a109c6 0x21b448385d707de 0x28c4373868912f2 0xe242b8854911ea)) (q (w 0x5e60c88178957f 0x144403284750622 0x182c33f848d02ae 0x2b84302863f0f5a) (w 0x175c1f783eb0676 0x1a244f989bf125a 0xe2447a8a310dce 0x1ecc094839d0c92))) (q (q (w 0x1dcc20d87b1157e 0x19263d787a90f3e 0x1eb422883df1125 0x1ecc09486490ae6) (w 0x1ea43d587af157e 0x106c3da87730f3e 0x136c2ce46498f62 0x106c2a48abf1127)) (q (w 0x2afe2b88a31120e 0x1e7c3b987b5017a 0x52438b4ac58f52 0x110c20e83f30e72) (w 0x10ba563c1330882 0x148c567cab31426 0x1c5c17f82fd0f6e 0x2afc26c87b507e6)))) (q (q (q (w 0x2b143d4879f0ee6 0xe2408f88d9158e 0x1ed42b88689003e 0x101620287b6803f) (w 0x143c10982c705bd 0x175c2918ab309b2 0x2b1c56282ff0dce 0xe242b8811f11b2)) (q (w 0x7c20e8739082a 0x1dcc3da8abf0f6e 0x2b3a00fc7a90f3e 0x2f427582fd05fe) (w 0x1ed41f987170f6e 0x29ae2a48a6a957f 0x28c44838523157e 0x139255fc7b50ae2))) (q (q (w 0x76e2ce85a103b6 0x2afe3d78abf0f61 0x28ac0968019149d 0x51c39c875501d6) (w 0x4cc220838b0dea 0x1392527c7730f52 0x129424144e58d42 0x11242744ac5862a)) (q (w 0x1ec405e8ac50f5a 0x1ed42b88a310d2a 0x1e8429184bd08ae 0xcfc518890714d6) (w 0x18e435087b50ae2 0x293c55f8ad90706 0xfbc1f583f30e2e 0x7c2b8879f0f52))))) (q (q (q (q (w 0x47c46c86691212 0x13ac5214a4f8f6a 0x122c4d94a438f6e 0x290c2a485810b3a) (w 0x28c448388f510da 0x236421d83810ae2 0x137c0b149b3823e 0x16742d0825b0332)) (q (w 0x15244f7863f0b02 0x1ebc497849d073e 0x10ec1c383831366 0x23644368907149e) (w 0x1ea408f88f51462 0x1ed42b887730f3e 0x1d5224ec01f0f62 0x8dc16f44df94c2))) (q (q (w 0x1ce44f7c2c71367 0x4cc0a281410dea 0x106c3ef87b69487 0x127420d84048fbf) (w 0xe2c0a586f4880b 0x2b1405e81330886 0x13ac43f84570f5a 0x23643db85230f42)) (q (w 0x28ba43fc7b5023e 0x2aca517c7b70266 0x1bd40a380bd05fe 0x1edc51784430716) (w 0x290c5648442945f 0x148c43f8a2f0e2e 0x1ed408f88d90f6e 0x1ed42b88a310d2a)))) (q (q (q (w 0x106c20e8739082a 0x101400f87b1093a 0x114418a8482803f 0x122c24687ad080b) (w 0x2b642eb87af0a16 0x27da24ec3890dce 0x1d5443fc1330272 0x142c35888d90882)) (q (w 0x1364328849d0afa 0x1042328c38907d2 0x139c36a833b057a 0x123428882130eaa) (w 0x21ec3db84510f5a 0x1b9c2eb8a31125a 0x23642208ad90f5e 0xf443d88389115a))) (q (q (w 0x2b1c3d780bd05fa 0x1e844568ad911b2 0x1ec43db86510712 0xaf63da801f0f66) (w 0x2f457181330d05 0x139e00f87b30f6e 0x1ebc4fbc45107a1 0x19bc471840d067e)) (q (w 0xe743aa887f0882 0x139c17e831507ce 0xaf42b987ad019a 0xfa43d087b70ca2) (w 0xfcc38b801f0f66 0xaf63d883890f6a 0xc4423a81790a21 0x26fc3d68065091a))))))) (q (q (q (q (q (q (w 0x1ec437385d711ea 0x182c33f815713ee 0x136427086050c7e 0x1ebc32482fd093a) (w 0x1e7c3d487a115b2 0x7c3d983eb07de 0xaf43d883890f6a 0x5e617e83d080cb)) (q (w 0x136c3d784510c92 0x15cc36887ad09b2 0x1ed43d082bd00ca 0x1ec41c4801f0f66) (w 0xaf619f87ae80cb 0x1d5407b865d074d 0x24b41c1841105ee 0xcfc4978a3115b2))) (q (q (w 0x2b1224ec79f0f52 0x27c1d3464988a2 0xdcc4f98a0d0ca3 0x197433f815710c2) (w 0x11041c182f70c7e 0x23642ce857f09be 0x22b44df892d120e 0x1e7c3d488f51462)) (q (w 0x1eb427587b709b2 0x12743d780230c92 0x27ce3d983ef07d6 0xc9e19583270a31) (w 0xe5437a813f0ea9 0x4a454083a90612 0x146a4fbc7ab0f42 0x1d52517c51d0662)))) (q (q (q (w 0x2b4c4fb8a2f1256 0x28c4456892d11b2 0xfac24e87af0f66 0x7c03289f307de) (w 0x1924011449d8f6a 0xf9c240827493e7 0xc242af83a90a7e 0x3343d587a109ee)) (q (w 0xe9c31e867e8903 0x1034260809f02f6 0x1b4c4718973141a 0x19dc1f3463d8b3a) (w 0x1204562831513ef 0x1ebc19f863d0f6e 0x1eb43d984d913e6 0xc6436b4481819a))) (q (q (w 0x4a41a483ab1296 0x114432484cd07a2 0x2b2427346498f42 0x15cc2bd84810f5a) (w 0xfcc38b8065093a 0x7c1f487b507d6 0x2834328840c89cf 0xdec4f883788ca3)) (q (w 0x199c32a8ac90daf 0xbdc323865d0ca2 0x1ea431e84dd0c0a 0x2b1231ec33f0f3e) (w 0x18f4273832713ee 0x33424086490f5e 0x12742b9857b0f5a 0x1ecc1f583ef07d2))))) (q (q (q (q (w 0x1ed41f98717003e 0x10a436b406580ca 0x22dc206841110ba 0x21bc3d7833f098a) (w 0x254418e83150916 0x1dcc3cf84d90a96 0x2b82193c7ad0712 0x10a63d0845102f2)) (q (w 0x1ebc19f8661116d 0x238c4b983270852 0x15cc33787ad124e 0x1e7c1c486890876) (w 0x7c3d987b50ee6 0x8dc28f432780ca 0xdcc430848b0853 0x197433f865102ae))) (q (q (w 0xe2c17b863f0dea 0x10ec2a883810706 0x24b448388d90b3a 0x23d451888ad137e) (w 0x8c3db87ad063a 0x1ea425e84eb13e6 0x120626c87b30f3e 0xc242ce84f70f6d)) (q (w 0x1eac3d083af0766 0x2b5c1bf449d89b2 0x160456287ad08da 0xe0c30f83b3093a) (w 0x10ec04f8447070e 0x195c46c84110982 0x21b44968695120e 0x23d451888ad1106)))) (q (q (q (w 0x12043d7833f125e 0x12063cf87a909b2 0x236421d83811501 0x120451888ad125a) (w 0x7c3d987b500ca 0x28ba273c3270f62 0x10ec1c586f5046e 0x120427388ad11b2)) (q (w 0x7c03283270f62 0x122c55e44e78f6a 0x187c37a83b30b02 0xe041c383830716) (w 0x2364208843b013e 0x28c4456886d125a 0x1ebc19f892f11ea 0x1e7c3d4848109ce))) (q (q (w 0x1ec4032801f0f6a 0x27cc3244481864e 0x7404f897e89cf 0x104420684c10082) (w 0x238c4b9837906f6 0xcfc21d866f124e 0x13042238a828a97 0xc2436984f712e6)) (q (w 0xe7430f83af093a 0x1e84208840d013e 0x1ecc3cf87a90f56 0x15442ce449d89b2) (w 0x4cc33f80bd0c7e 0x1b4c260843f02f6 0x24b447189a30ce2 0x1e7c3d4849d0cce)))))) (q (q (q (q (q (w 0x1eb427387af0f6a 0x10fa24ec4d90f66 0x130434d88d909be 0xe0c24e8ac5088e) (w 0x1e7c26c854b070e 0x1ebc19f80650ee6 0x1ed42b987ad09ce 0x1ecc19387b10902)) (q (w 0xbcc36b449d803e 0x172c32e8647074e 0x10400e809f0006 0xde41bd8411081a) (w 0x10ec337892711c6 0xcfc24e8ac9003b 0x15cc3d684e70f5e 0x19419387b10902))) (q (q (w 0x1ecc3da87730f3e 0x21bc3d74041803e 0x1eb41df8315067e 0x175c285848b091a) (w 0x10e445686e70cae 0xfbc3028647086a 0x105c20c879f0f52 0x274550406589b2)) (q (w 0x3dc3aa42f3880e 0x10c2e982f30826 0xefc1bc837b0622 0x24b434a8657098a) (w 0x1ebc19f8a31115a 0x136403287b109d6 0x10dc20d87b70ee6 0x1ea41f78029086a)))) (q (q (q (w 0x10e20b84190f3e 0x1ebc032c4510999 0x1eb41df8339067e 0x105c20c879f0f52) (w 0x105402188a285e7 0x106c3db841d0e72 0x1043da801f0f66 0x285c05d80de8087)) (q (w 0x1bd42568337028e 0x1ebc34384f310de 0xefc3aa833f0812 0x1acc353889d124e) (w 0x136421c850b062a 0x107439c841b0f6e 0x1c5c21a843707d2 0xfbc302864707e6))) (q (q (w 0x105c20c879f0f52 0x28cc3db40bb8f5a 0x2ae42d840df8836 0xc541f3839d0826) (w 0x76442d833f01be 0x24b4353850b0a22 0x2ec1798653124e 0x106c3db84150f62)) (q (w 0x1a843d9843507d2 0x1e7c3d483ef0c72 0x2ee3d684170832 0xefc329869509d1) (w 0x141c27387af067e 0x1eb40bd80cd0176 0x19fc02185730afa 0x18e431f87170d42))))) (q (q (q (q (w 0x1e7c3d483ef07e6 0x106400f87b30f6a 0x10e02084170836 0xcfc3d784050045) (w 0x125c30286470dae 0x1ea426c850b0916 0x217205dc7ad0f3e 0xf4419c82fd112a)) (q (w 0x1b5c15e8451099a 0x1eac3d087ad0176 0x191c3d883890f6a 0x2ee3cf87a90c0a) (w 0x37e2c3825d0aad 0x1afc05d848d10ea 0x2b1c05e831d05ee 0x21b432b88d90bae))) (q (q (w 0xe2447a88ad0dce 0x1ed43cf87a90f62 0x10420d84170832 0x2ee021801f0f66) (w 0x2b020a3c3a90a7d 0xcfc2608447158a 0x1edc26c89f30f5e 0x60c243417b8836)) (q (w 0x5ec451425d862a 0x1ce420a8a310d2a 0x1ecc20d87b7083a 0xaf602080bb003e) (w 0x16020a3c55f028d 0x52c4f740df81be 0x11b41bc838b0dea 0xc7417b86bf01be)))) (q (q (q (w 0xcfc26081470612 0x13ac27b87af08a6 0x1ea43d587a109b2 0x105c20c87b30f3e) (w 0x106c3db841d0e72 0x28c434a88f510da 0x228c3d688ad0cae 0x10543da80bb057a)) (q (w 0x106c3db841d0e72 0x2ee021801f0082 0x1bd456084a50851 0x106c3db83810716) (w 0x10405d85730f5a 0xaf63da801f0f66 0x236415e84df0885 0x104021817b0d36))) (q (q (w 0x1ed405d85730f5a 0x9720bdc01f0f66 0x157c50b8309094e 0x16c454982cb0592) (w 0x1eac3d08ab702f6 0x1edc20e8739082a 0x7c3d980410836 0x1ed405d85730f5a)) (q (w 0x21bc3538a6c82f7 0x28f436b87af124e 0x191c1c487ad0f66 0x9763cf87a90c0a) (w 0xaf612385610a81 0x21bc27984ad142e 0x97419f87af08a2 0x1eb43d9831d062a)))))))) (q (q (q (q (q (q (q (w 0x4cc05e425d89b2 0x142c35888d90886 0x1ebc19f8a3d092e 0x1ea426c825d0046) (w 0x106400f87b30f3e 0x10420d87b7082e 0x1ed405d85730086 0x1f7c0bd87b10712)) (q (w 0x278c290401f8082 0x10e16085ae8083 0xe9205dc19b142d 0x2f629985310142) (w 0xc4a0bdc14b14bd 0x9761be8379008a 0xbce1ae83530981 0x10fa17bc5d50d21))) (q (q (w 0xc9e2d0831391a6 0x76a1a9c5790b39 0xb720edc63f0d46 0x1524449435d8266) (w 0x7e00f87a4874b 0x15021dfc77501c5 0xcac24244058a8e 0x9342a144078912)) (q (w 0x10de516856e8813 0xf4221cc2c10b59 0x11b6228806506c6 0x232a240c8df0255) (w 0xa6224ec32f0666 0x139e0e084ad820a 0x28e42d044e99296 0x152e1218a168a43)))) (q (q (q (w 0x135c26681b70a09 0xabc0db82988aaf 0x1816270850a8afb 0x7c3d34385870a) (w 0x18f61268270803f 0x1102202c4470809 0xdb45484649884e 0x168a328c4cd09ae)) (q (w 0xa8c220865391a6 0x8d437a4661884e 0x7c5248688846b 0x1a4625783088cff) (w 0x1a8e1fc83f50611 0x23ea35fc4a30b21 0xda442f47df8266 0x12bc2c8485f878e))) (q (q (w 0x225625485909127 0x16c245bc56d0b1d 0x142a47dc4f312de 0x14ca4bfc4d91396) (w 0x17540d5854f047a 0x8f63b987a90c22 0xa4210854d0b39 0x143c0e78491047a)) (q (w 0xcf424784c30a16 0x1e5c1c484db0686 0x11243cf87a90f62 0x25e443d86d30d4e) (w 0x15d4518869511ea 0x162454c41cf8f5e 0x159c2c6423d8916 0x13cc15d85b0867b))))) (q (q (q (q (w 0x12465338a168687 0x252a4f1c48b0905 0x1afc00f497d92fa 0xf0c23f83e693df) (w 0x3342c8858f04ea 0x16744e4850a8787 0x19c448386750bae 0x33c14e84e89393)) (q (w 0x149c1f385a101a2 0xc2c39c879d073a 0x104442e80eb01fa 0x238c493841b081a) (w 0x13a633889070cde 0x30c4f8c39d07cd 0xa5a4f9c12b081e 0x6dc50b82b50486))) (q (q (w 0x3ac07e87390f3a 0x133423d89f301ce 0x12ac274833909a6 0x238c4e484d90b22) (w 0x110433d866f113a 0x1ec41c486650836 0x1edc3d28755003e 0x99c2b642b58f66)) (q (w 0xf0c2c789fd09d3 0x4f409c87170e72 0x1e9c3aa89ef056a 0x1ab40ed42b5803e) (w 0x7c3cf87a9075e 0x76e43d86d3097a 0xc241e1c4ed0d19 0x106c3d587a103b6)))) (q (q (q (w 0x1ec41c183870702 0x19941c586f50712 0x1ec444987a5003e 0x1eb42ba86650712) (w 0x1ecc00f8755056a 0x76e3d387a50f6e 0xad627982cb0b61 0xad42c785670921)) (q (w 0x124620a841d0e72 0xc54566840b13e5 0x1642356c469063a 0x104419c84cd08f6) (w 0x1e7c3568acb13e6 0x249c33d889d0ee6 0x175c4bf866f11c6 0x1d5443f84410cea))) (q (q (w 0xe243d987a50922 0x76c4f787b10f4e 0x6dc50b447b803e 0x12a43ce84d3067a) (w 0x103456580fd0672 0x25fc533847b081e 0x19bc33a88e30bae 0x12443aa887f0882)) (q (w 0x1e944f787b10712 0x11ee0ed801f0f4e 0x1ec2248c4b10b21 0xe24451849112fe) (w 0x159c50b84910f62 0x107439c82b50b1e 0x76c00f87a7082a 0x1e942ba887b0d4e)))))) (q (q (q (q (q (w 0x1ab623d87ad0f66 0x77c449c567142d 0xd841b1851d1336 0x124426683d1099e) (w 0x2b721e8c7a109d6 0x16441c4801f0966 0x228e00f8567142e 0x19fc22a8179096d)) (q (w 0x25fc3d088a302d2 0x11541e887b10712 0x15d443d86a70d5a 0x76c23d87ad0f66) (w 0x7c2c7801f0f4e 0x12dc0b5856c82f3 0xf462b3858e83b7 0x7a23dc4b3142d))) (q (q (w 0x14a4528467f8b22 0x1ec43cb838909b6 0x1e9420d892f067e 0x18ea294c7af0f66) (w 0xc44186804709ba 0x112423984c70982 0x283429484a30f5a 0xe8c33489bf0d2a)) (q (w 0x22b447a8a31073e 0x1dcc3cf87a9125e 0x1ebc19f87b3003e 0x137624587a50836) (w 0x1494294c97313f1 0x136c2858a510d4e 0x1eb425187b10712 0x7c24584dd0aea)))) (q (q (q (w 0x106c3d7833f0f66 0xe0448744dd8f4a 0x137433f46ad8db6 0x1e5e0bc87a70f6e) (w 0xb2616482cb142d 0x105420e87390b62 0x1a2418f8acc9147 0x217428584d91146)) (q (w 0x128c25587b10712 0x7c3b9879f08d2 0x122c3cb87a7067e 0x19a432b887b0d4e) (w 0x1e940bc87af115a 0xe8c2e948a38f66 0xa43ce82810352 0x1ea420c84170992))) (q (q (w 0x136426387730f3e 0x3f40d541a98982 0x11c2e8860f0eaa 0x6a449784110746) (w 0x1304188830d03aa 0x1eb42248473098e 0x26fc4bc86951146 0x22b447a8a310cd2)) (q (w 0xcfc3d987730f3e 0x1e9c3d281790f5e 0x1d52023c48b0f2e 0x104c073829914ae) (w 0x1304262852d0346 0x142c35388e312e6 0x1ecc3d7833f09b2 0xb242d887b10712))))) (q (q (q (q (w 0x122c20a841d0e72 0x15d43d684ab0946 0x238c56641ab8f66 0x2544353831f124e) (w 0xe2419f88c10a16 0x136456d8ad083ab 0x1ec41c481ab03aa 0x15d43d684a30952)) (q (w 0x1dcc3cf848b008e 0x5e43d7833f0f66 0x7c3cb87a70f4a 0xe5421440478cfe) (w 0x1b2c0a286f502f3 0x128c35183fd0e2e 0x1eac3d086890f62 0x106c02383e9003e))) (q (q (w 0x149c34541ab8f4a 0x241c33788e3081a 0x106c1c4843b0ce2 0x11f413a41d58426) (w 0xce41ed84cd0503 0x13642eb851103aa 0xe2421d89510cea 0x122c26e84a30f62)) (q (w 0x6ac3d2841b07d2 0x756023801f0f66 0xe2c3d884290de9 0x25f218fc3810712) (w 0x1e742d0829d09ce 0x3f407385270e72 0x103422b818b01d6 0x120c2438755141a)))) (q (q (q (w 0x238c3d987a107b2 0x10ec33889070cde 0xc92209c3e90836 0x1804018830f0936) (w 0x6b430685cd0c72 0x168414484e3053e 0xe8c297840b0b3a 0x1e7c3d48527073e)) (q (w 0xc61a0833f0ee6 0x9d413981830a95 0xc3e0e081b7147e 0x134c14c84d9136d) (w 0x136418784d2864b 0x149c018859d0f3a 0xc619f87af0672 0x3f43ce830f0649))) (q (q (w 0x5e43d8432581ce 0x103c34380310dea 0x1ebc3aa813d064a 0x241c2098339067e) (w 0x19cc44e85db11c6 0x10ec33d866f0ce2 0xd3c38b81d5063e 0x106c0d586a307fa)) (q (w 0x1ecc3d287ab0f42 0xc600f804707d2 0x107439c82c90b5d 0xdb45724179882a) (w 0x19d42eb823d082a 0x128c3d883890886 0x1e843d586a307d2 0xad439c41ab87f2))))))) (q (w 0x10420eac415083a 0x75411ec43f11ca 0x60c2788a171596 0xcf4241848708ae) (w 0xf643aa887f0356 0xc43db83e90f4a 0x1e843d586a30f4e 0x6ae023801f07f2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,1427402878414900396795330397718638698546348066),(15,9150368757269146353710),(17,8966185102140568354862),(20,15052993570294320398402),(24,4908915104974850171004761988907054),(32,72846488539933673120972816),(33,139104597278901),(35,73147981863821616804773934),(50,1094504467595583690),(60,9335079443521531822237),(93,6641625099338538868782),(94,916177787656892921771339759700),(111,62481261175213735669985597362130321492),(132,12483526811),(133,125903880405126),(143,1927611017379864638),(147,1630343),(148,8966176081197418266670),(163,139104530219221),(168,1324114368224616454),(171,194621209395299),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(177,14905419600110310195234),(178,873791246241448070),(179,873797843311214726),(186,107214464712872),(188,626471410773622507199491956782),(189,16174522513),(194,12987449150588899262496),(198,1035923583082487942),(212,18582440449218798859430712906377073660819334600357228879134726),(213,599232800900250239724918652974),(214,10994736874783114616842),(225,837765199746654346),(226,1053944579064430763),(227,1053937981860438154),(228,1053944578930204810),(229,128654538793098),(231,326709955692433855182744848626414724300846),(237,623995835435588178280642674888),(282,8892127876330901848080),(286,316941969902793790643788578842),(287,1378133375302656018),(288,1378164161628233746),(297,1089973376486105234),(302,827043686533867342118183862342),(320,128108608643222),(350,139104530219189),(362,1765445692438200350),(369,1468229558448218118),(372,194620672491619),(377,1630361895557636173),(379,13318999609771288756258),(391,8671010148973427384366),(393,14056995498251470438432),(397,126457260597382),(399,8560072929868144828462),(403,316950433269001832383797231648),(410,977373487780929670),(414,139104932921525),(417,1139539913106481325),(418,2028463814962558657141726528421898),(419,13282196222757367775272),(421,15705145547),(422,13691871370),(425,940873120095347696467415212124),(430,1540129),(450,111225898334040836526432333),(460,1458311),(466,940873120095347694268727517276),(467,1522279351851835410),(470,133055135768722),(479,65289816484907333759189128),(481,1085496716772876433),(488,139104932790453),(507,11342708881),(514,133602609111139),(515,127008761258150),(516,134156727763131),(536,16913244316),(537,12987016787981636993041),(539,76171477324290564715593902),(540,139104597409973),(549,15705358563),(550,11342651527),(551,12987016787981636935697),(553,128658297348290),(554,16242229475),(555,133056612294850),(566,8966180598543021744322),(571,108203325499062034197168166),(573,75264229359071507602833454),(576,2596388617443280787467614304813078),(583,111225898279994892151955529),(584,136905372663977),(585,20106703344301110340738612848971055138),(586,8633923006042501169326),(590,1139543212648243401),(591,13282196226605859799080),(592,13724918087124272185396),(598,846779545692643467),(602,1117024664621465800),(603,1080992019110232232),(604,1117020816129196200),(605,1117024664621220008),(622,40213893533273610949289297857055539246),(623,1085463174217842721),(626,14610325769466728251436),(627,1058449279075721355),(628,1135041812513849533),(634,9187573055923462799573),(639,1135039063399415980),(640,1080994218401956012),(641,9298226494919463903404),(642,1135039063399170220),(656,38690238445175094857154620),(660,15237573616967099367498),(666,132506990739625),(682,34458075442046894512341010),(683,76171182131347189529133243),(692,1135043461982863540),(693,1117027414004367540),(694,1135041812513849524),(695,1135043461982617780),(702,129205167038618),(725,98832305488410670100766730),(732,237503102500926),(739,14351864145614343323654),(740,1121528814205984976),(741,14499438098204019736582),(742,14647012050793696149510),(743,14315123789751604543522),(744,14942159955973048975366),(745,15089733908562725388294),(746,15089887040847405711394),(747,3481969),(748,10588710347877613092878),(749,3547451),(750,3121523),(752,3318029),(753,3350797),(754,3481873),(755,3514641),(756,3547409),(758,3416349),(759,3514653),(760,3547421),(761,3383583),(765,316948316283600786352102391825),(766,14564352178),(767,14499591230488700059682),(768,14647165183078376472610),(769,14794739135668052885538),(770,111225898334040836526440525),(771,128452205653182433972502536),(772,846779546028261515),(776,3350827),(777,3383599),(779,3481903),(781,11179303431549678649392),(783,282280555201983913344918634514),(784,38689980096169275803811872),(785,3186995),(786,3350835),(787,136905506881717),(788,2580783),(791,21270183528423599750179586658758254621),(793,3350845),(794,3187043),(795,80273610948638),(797,2028448957264014187361744988487686),(798,16308986022),(799,14942313105852063088706),(800,1035908187906162790),(801,106692426492474328196382808),(802,37783285731457754166968352),(804,106390195055573522123587613),(805,1089951383434608754),(806,1080944184179867760),(807,3187019),(808,9298240006267967611082),(809,13023977845517972111420),(810,3481935),(811,3514703),(813,3187027),(815,702641815480746012),(816,316950432973853920605428252701),(817,1085497266327126161),(818,338950150758620981473882682992986205569055),(820,3514715),(822,1116972981198831736),(827,133605898215574),(828,1053922586415644778),(830,136355885326525),(831,70125667314785043868008494),(833,12802616901239220863008),(834,3121511),(835,86441110967250403264249873),(836,316948317538137042340484341822),(838,132506990542993),(840,75264524651118265860980930),(841,316946806196440125910935011370),(842,3416427),(844,2974043),(849,1121521666105114818),(850,94905289007684416478355482),(852,5030639293108927146986390901080110),(854,14057360306864053256224),(855,8929287106547042967691),(858,1135037413930401964),(859,3039595),(863,136905372786904),(866,316941969755165780562046828561),(868,3088737),(869,37783285731457754703839264),(870,139104060407995),(871,299615645461932312132019552281),(872,309521584218222466937884713040),(874,12617908257),(875,100957333674368742474727496),(879,198094285153421644000561152017),(880,109962371203209),(881,139100905914431),(882,1458329),(883,233105055989822),(884,316941969755170293510140329998),(885,2842959),(889,10588710354475488264218),(892,94905288935628472513347613),(906,684627416971264024),(923,68915929865480813025755282),(926,1085489020191482032),(937,16617155289764583561958767352223170594),(954,116560246309013),(956,837749804301860922),(957,6936818042713121456274),(959,80273610948686),(961,80273610948698),(963,80273610948704),(964,11585361456711785209882),(965,133605831188693),(966,133605831123122),(968,279798327893830694733579763729),(969,9298244509318241714380),(973,1135006073687965820),(1007,401441),(1068,783705507583754289),(1069,13429788191944845393964),(1070,12322934001327489499206),(1071,1026942225639678146),(1072,13208413749512468447302),(1073,3383655),(1074,1117019159009239136),(1075,1117019161626460249),(1076,1117024659184681049),(1077,783720353071489158),(1078,3449209),(1079,1094503917638443206),(1080,1026940025743884441),(1081,1715922041670549530),(1082,13872496542763753201752),(1083,38690238400125353480118301),(1084,13023680556810107011086),(1085,227057742037054),(1086,73450914385104509913620614),(1088,1026940026280878283),(1089,38689980096169276340682784),(1090,38689980096167076780556320),(1091,13909376513514549297190),(1092,3383611),(1093,1359895),(1094,8855473062466563088465),(1095,3481959),(1096,126455783997608),(1097,76473745672651580418359342),(1098,136904701575369),(1099,319511),(1100,202868486225982),(1101,38689980168233466911506480),(1102,3547423),(1103,103366643630123),(1104,18883777949271589617180642782630407532566314633088207333982242),(1106,11745304711),(1107,13613976375965979590670),(1108,133603280773290),(1109,1080949679992873053),(1110,235304079245374),(1111,157788509487166),(1112,2482463),(1113,1458199),(1114,15839617219),(1115,9298280542512233480372),(1116,86441553689123015767613454),(1117,91277847263391892245962766),(1118,91280762353385084899541006),(1119,8965991420966902775942),(1121,190773858320446),(1122,8707921645472109117579),(1123,11179006149439151882254),(1124,139104596893867),(1125,1139543212648366288),(1126,127558852821167),(1127,16712007833),(1128,1139547611231568050),(1129,3121505),(1130,14056995498251470372896),(1131,103914385932318),(1132,3514721),(1133,16174620832),(1134,2744623),(1135,10589007612394074669088),(1136,8855220835047497654318),(1137,3383643),(1138,2892123),(1139,2842939),(1140,3416379),(1141,2580767),(1142,3121499),(1143,1134987379708313724),(1144,1135009372759654556),(1145,2028448957264014187371642338213922),(1146,230906032734270),(1147,127005405601962),(1148,16980418780),(1149,1139539913106604205),(1150,38689979938525695250415642),(1151,3547439),(1152,792729753295634571),(1153,103365838479520),(1154,139099966382240),(1155,3416445),(1156,3514655),(1157,16712106137),(1158,1121529912374952103),(1160,1040456870933176495),(1161,1135006074023149614),(1162,14315123807345938333762),(1163,16980418748),(1164,139104933011672),(1165,12550815917),(1166,103366643826827),(1167,1062978718233223343),(1168,16174776495),(1169,1094504467595583658),(1170,132506654728334),(1171,3383631),(1172,2892111),(1173,72844311562863165521010719),(1174,3416411),(1175,316948317316753594907674402878),(1176,2028466290842674116885172300431366),(1177,16644055165),(1178,16644055070),(1179,16644055153),(1180,8855486620552901755047),(1181,132503769030816),(1182,127558852591791),(1183,12685058214),(1184,102266258841646),(1185,12483674175),(1186,127005338452110),(1187,133602675736606),(1188,15503745190),(1189,783706608773414958),(1190,1089999759597133854),(1191,1053905541636317280),(1192,34156139369260889183813712),(1193,85768349671451),(1194,16309330130),(1195,14508844000472858901004302),(1196,74962293209726508034556072),(1197,11745435790),(1198,38689979938510300208349198),(1199,16644964481),(1200,103366643851434),(1201,12550840490),(1202,2040037),(1203,12550611091),(1204,132505715417264),(1205,1310781),(1206,138548934869085),(1207,129206173802669),(1208,1135039063399211180),(1209,3383659),(1210,15503376519),(1211,2596428236361126641819263000952846),(1212,3449203),(1213,3383667),(1216,1135043453391888414),(1217,13909376520112424370226),(1218,871548477747684347247044329497),(1219,3121521),(1220,96218677100679),(1221,9297996781648163995804),(1222,1135039609732145308),(1223,9150422825756194070571),(1224,129207784136843),(1225,1085497266260017296),(1226,129207784038539),(1227,134705007132828),(1228,111225898279992692725645329),(1229,1139544862318485724),(1230,97318524026910),(1231,1139531664621740211),(1232,79171280035855),(1233,3481963),(1234,103915594293390),(1235,13355929156954310008879),(1236,139100838338669),(1237,139104597278907),(1238,139102986403949),(1239,15975159623998677336106),(1240,139100771664026),(1241,132503768924305),(1242,1139545411738575036),(1244,114852675792884724251983932),(1245,1228851),(1246,111225898334040836727767088),(1247,3449191),(1248,11179006164283834056730),(1249,8412710712439907877058),(1250,74962293209726508034818248),(1251,8412710709141372993730),(1252,7160307149515320967715207623966800),(1253,16711876713),(1254,136903694622889),(1255,1058442130840731787),(1256,133603213492374),(1257,1094503914617913483),(1258,1417376),(1259,102815948423322),(1260,139104060383445),(1261,3023201),(1262,133605830910069),(1263,7627097173532032990508998829146153),(1264,96218677125262),(1265,127008761233513),(1266,2596388617443575935372793657638934),(1267,133605831098555),(1268,12147933331),(1269,2842911),(1270,11621728007208181121038),(1272,118760544583763),(1274,153522700935586343001455280142),(1277,10551947470165694996502),(1278,12617752729),(1279,27808651491856696322809878),(1280,104576031414278396255133725),(1281,76171219020335037466517712),(1282,316948316726322658964605755414),(1283,596757225045783636285458874541),(1284,134702725243050),(1285,10551803340134145040406),(1286,12765709902292852490266),(1287,316941969902793790644325449754),(1288,134156727894203),(1289,16979828889),(1290,38689979938525144890556442),(1291,810743601982406702),(1292,1360007),(1293,16712106197),(1294,16712098005),(1295,111225898279994892219064399),(1296,783679664563691545),(1297,134156727500883),(1298,134156726722611),(1299,132506655146153),(1300,1035925232752582790),(1301,38689979938510300208381974),(1303,132506990485680),(1304,228707009478718),(1306,623997044324487282064988283088),(1307,11946647699),(1308,209465555992638),(1309,38690238445175095931142206),(1311,95667646185518),(1312,12550643865),(1313,76473450204948487867736089),(1314,16174776489),(1315,136904701657257),(1316,16712007769),(1317,133602676686911),(1318,13356023943),(1320,316950433269073898775002185808),(1321,12765628834750780817487),(1322,75264487744119319828168871),(1324,134706483585174),(1325,13208413754460270772294),(1326,316941969902744246100085178382),(1327,16174547089),(1329,1098997068012126254),(1330,14161428627),(1331,136904701575337),(1332,136905506963637),(1335,129758144053323),(1336,129758143275051),(1337,94904034426425421198606367),(1338,972892979441352839),(1339,14020628948305098539068),(1340,114857140314786375599358012),(1341,136905506832565),(1342,16712007797),(1343,12765561280205473407007),(1345,76171477315282266889027794),(1346,2596388617443280864051897781444625),(1347,940907275312159028905834676284),(1348,38689205310393034637303825),(1349,16712106073),(1350,136905574031573),(1351,12550668445),(1353,73753182643374838283722798),(1354,76171182140359338062610634),(1355,1540145),(1357,873790146729861258),(1358,2271899778577775247328590166507564),(1359,6420165078615556407342),(1361,9297942706013082640430),(1362,20771479616325677961960456857401491490),(1363,1080959579356135568),(1364,38689980168235667545522238),(1365,111225898334040836727963728),(1366,130870832069163690460856349),(1367,12765709898993713274909),(1368,1139545411738632373),(1370,76473560885412933279637550),(1373,9335115446472845672476),(1377,9334903777295661858862),(1381,626468993881240988070113959963),(1386,15503532182),(1387,783651626144718863),(1391,104580791318338377941213266)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314445,get4 s1314445 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314445 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x78c42f80890129 0x285c47d81df0372 0x121c37081830316 0x1b1437a8281067a) (w 0xf641ed87551596 0x1ebc27884cd09a6 0xff40d58339067e 0x1eac3d086a307f2)) (q (w 0x1edc02383e90f4a 0xc600f87a70062 0xe041c488cb0f61 0x1a8c1e186f48113) (w 0x10ec3d883810716 0x1eac3d0841b0d12 0x1e9c02383e9003e 0x15d43d2887b0cde))) (q (q (w 0x6ae3d980310f5a 0x10fc3448a430f61 0x13c438b8a9303ab 0x1eac3d086a307fa) (w 0x21ec33787a707d2 0xc43d685750f4a 0x6ac3db85890f66 0x7520f1c01f008e)) (q (w 0x11cc188830d0352 0x137419f84490f6e 0x1e9c24581e30f5e 0x26fc334887b0cde) (w 0x28c434a88f512f2 0x15d445683fd0e2e 0x1e941f480310f5a 0x78e023801f0f66)))) (q (q (q (w 0x110c21d81411575 0x6ac3db84f10112 0x1a8c43d866f0f4e 0xff438b87a10f56) (w 0xfa401887ad0aea 0x78c023801f0f66 0x5141c080408113 0x106c0e786cb0876)) (q (w 0x1c5c43d866f0f4e 0x11c00f83e907fa 0x112426084d903c6 0x1ecc2ba8a310d2a) (w 0x1ebc19f80310f5a 0x1e9a020c7a50112 0x1c5c43d866f03aa 0xc43d6857507fa))) (q (q (w 0x1edc02387b307d2 0x6a2023c01f0082 0xcfc2ba8311061a 0x6c0d441ab8892) (w 0xde41bf8479070e 0x1043db80470356 0x2243d7833f0892 0x19a44df89790d2a)) (q (w 0x22b447a8a310cae 0x1e9c01887ad0aea 0x4a200dc7b30f4a 0x106199803187a6) (w 0x21bc19483d50251 0x9cc29d858c808f 0x1041fc812907ae 0x11ea044c01b003e))))) (q (q (q (q (w 0x28fc0948a7b0372 0xcac1f341a987c2 0x6a433b81ab8252 0x1e744e98a3e8353) (w 0xe7407380fd0356 0x11020d5c40d0822 0x175c33885110fbe 0x1d540d58667125a)) (q (w 0x1bd20d5c3890916 0x1104038892b0cc6 0x6a426941cf86f6 0x6ac0d4c339099a) (w 0x147411786f48357 0x73a0eac3810716 0x199c49686550ce2 0x6a40f1c40d039f))) (q (q (w 0xea418481d50eaa 0x12bc50b8129073a 0x1e840d587b10962 0x11020d4c6270f56) (w 0x7ac1c489c90daa 0x12bc28287b103d2 0x6a426c802305fa 0x6c04487b70836)) (q (w 0x22400f8591003e 0x16320d4c7a70f4a 0x15642c785590082 0x10600f801b0352) (w 0x1eb400e84a311c1 0x25420d4c7730f3e 0x14fa0d5c38909b6 0x11a4140c45307a6)))) (q (q (q (w 0x148c3d081a9056b 0x106c2c4833f0036 0xb2600f87af07d2 0x1dcc3cf831f0039) (w 0x19ba00ec01b0a46 0x6ac21d846b0a52 0x8b4503431f8712 0x131a192c7ab0f42)) (q (w 0x10442d0847104fe 0x238c4b9890706f2 0x10ec3378671124e 0x147a195c41b067e) (w 0xcac1c0838b046a 0x1e742a38325142e 0xf4c53d89e70a7e 0xc7c3d883f50036))) (q (q (w 0xfa420d801f003a 0x742348453067e 0xfa43d7833f0f42 0x1043db82c90836) (w 0x12ac0bc42358f4e 0xad20d4c7ad0352 0x2ad400e42b58f42 0xcfc29182b50352)) (q (w 0x7c2ac83e90f5e 0x1e9c02082350036 0x6a62c7801e803b 0x238c1bd8ad70821) (w 0x142c22086a7124e 0xcfc1c484db1392 0x73c50642358836 0x279c3ce875501fa)))))) (q (q (q (q (q (w 0x78c3aa41cf8836 0x106c0ea81cf073a 0x6a42ad830909f6 0x12bc2298627142e) (w 0x8d43d884a30962 0x7c00d87ab0f42 0x73e24587af067e 0x19fa0eac9db0881)) (q (w 0x16b20e7c7b7039e 0x24640e741e389b2 0x1e9c00e801f0036 0x32c4ba401d8082) (w 0x73e12682968083 0x1b2a00ec01d0f49 0x7c1fe87171442 0x1e941f4801d0f4e))) (q (q (w 0xad61c48aaa846b 0x1a2211ac2350f6d 0x128c25587b102f2 0x15641f4801d0f4e) (w 0x163400d8235003e 0x6c11a801f0ab2 0x7c2ac87a10502 0x1e94044801b046a)) (q (w 0x1ec426f86ca8113 0x743d3841b0d12 0x6a604481a882f3 0x144422082130da9) (w 0x2b7a11ac29d0712 0x4a6094839d0a6e 0x187c1c386650ea9 0x24bc50683b1013e)))) (q (q (q (w 0xd3c09487af067e 0x8d43d884af0612 0x156c2ce85a109b2 0x1eac3d081a90a8e) (w 0x6c291879f0f52 0x19bc3d3841b003e 0x19a443d86d30d4e 0x5e4245801d115a)) (q (w 0x7c04485910f6e 0x13e42d6401d8f4a 0x22448c801c813f 0xb6a00dc01f0036) (w 0x934448401d855e 0x2260d084b6803f 0x70a094c4ed0611 0x128c0c6417983ca))) (q (q (w 0x159418441a98962 0xa0627985ac846b 0xb261c981430881 0x143a18fc23b04e1) (w 0x53c170432593b6 0xdfe2a485a08657 0x2b0a1e1c6c9087d 0xbfc21743d5858a)) (q (w 0x102e1ea85ae87b3 0xb6c24582130a19 0x52c16e44138b1a 0x10a61b189c2882f) (w 0x1042229c2b305b9 0x14fa235c8ad0cd2 0x285a238c3a90ab6 0x2764184447b8466))))) (q (q (q (q (w 0x14d224dc4eb093a 0x94414d449d894e 0x13261b189c684a3 0x110a26ec63f0d81) (w 0x110a26fc50b13b6 0xe4424b85278c86 0x14b6255858c8a53 0x1442297c3030a01)) (q (w 0xe4c219853793b6 0x152e45f82968a77 0x1e8a306c8e7050d 0x238c208401b8036) (w 0x12c42c4840a8c1f 0xf542b385ae8817 0x147c27c8233142e 0x16b2205c40b0a32))) (q (q (w 0x162418483d506da 0x1eac3d083330962 0x16942c64639878e 0x1ed420586390a32) (w 0x1edc2e287b10b86 0x13dc11a440b8b7e 0x12c41ea85b10b5e 0x8d63d587a1095e)) (q (w 0x8cc50b85670b25 0x18e628c851f09f2 0x14742d6822d1125 0x145416d464387aa) (w 0x12c41ea86430cc7 0x170c3da840b0c72 0x16fc3db85c50f62 0x16c429a83d48817)))) (q (q (q (w 0xc241e4858c8c73 0x217c11a863909ee 0x1ed43d587a1065e 0x1edc2e287b10b86) (w 0xc22197c40b0b7e 0xf541b485ad079a 0xcc428984b1046a 0x16b211ac7ab0f42)) (q (w 0x8b41ea8a170ace 0xb6a1eac51b0a6a 0xf5428b85930b4e 0x1ed4205832f046a) (w 0x1edc2e287b10b86 0x16b211ac7a70b7e 0x8b423d432f8ac2 0x102e2ed828687ab))) (q (q (w 0x9ca23dc3cd0b1d 0x8d400d451384a6 0x181c046821a8037 0x17fc186861d06fa) (w 0x1ea42a6854f154a 0x14440ec87730f3e 0x6c2da85d70a16 0x86e1588942811b)) (q (w 0x8d62138653087d 0x285c28bc2ad1285 0xb740d081e70a9b 0x285a303c01b05c2) (w 0x1eb230ec01d055a 0x18740c784ab011a 0x168433789271286 0x241c10d8739084e))))))) (q (q (q (q (q (q (w 0x84c16d829d0ce2 0x110c33a85d70a22 0x16d41c486070266 0x1eca046c01b0916) (w 0x1ebc199808d0062 0x110c33a85d7056a 0x16d43d183890266 0x6c1f486070916)) (q (w 0x23652587b28063 0x15243d786a90f65 0x241c2d185a109b6 0xb34213843f0ce2) (w 0x4cc14e821b0e72 0x5a40d082e105b6 0x1ed425a84bb02d6 0x1edc3d8801b0b6a))) (q (q (w 0xc419983e90f4e 0xc63d387b70f62 0x163425ac3c90ad9 0x250c525891a8c0f) (w 0xb562ff82d48c73 0x10ca321ca4b04e1 0x1632329c393064a 0x109c193466584ce)) (q (w 0x4cc10d87390cef 0x19fe14e801b0b6a 0x1a2e2138143064d 0x1aa650b819b0c85) (w 0x2ea360c2e103ce 0x9ca05dc6430c72 0xb6a364c26307b6 0x6c364856d0176)))) (q (q (q (w 0x15b205dc58d0792 0x2ec332867f0d82 0x151c1f487b70036 0xc43d3858d0792) (w 0x154415388f28177 0x168c1c783910932 0x241c287850d0b3a 0x10fc33a86710bae)) (q (w 0x1ce450b842704aa 0x1bd4118814b0456 0x1dcc3cf87a90ca6 0x4cc109801b0b6a) (w 0x1b0620d87a48ccb 0x18c421082a90b41 0x277c13c8603154a 0x175c483886d0b0a))) (q (q (w 0xb4433a86710ce6 0x1c5c3aa83930866 0x4340a581490dea 0x138c3b9879f0f52) (w 0x16dc09985490a52 0x8fa154c01b0b6a 0xba429885330742 0x17542e786810c46)) (q (w 0xa8c24c823f954a 0x16842c08875054a 0x19cc4bd890710da 0x109c21f866f0ce2) (w 0x152429482a90e72 0x16d43b9879f0f52 0x136c099801b0b6e 0x66c11c42a989c6))))) (q (q (q (q (w 0xba60a586390c86 0x1bd413d814d0e2d 0x15441c88393154a 0x21d42c385110aa6) (w 0x21b402387ad091a 0x10fc33a86730bae 0x1ecc1748739084e 0x199426d87af0552)) (q (w 0xb6c16e82130266 0x16d43b9879f0f52 0xfa43d8801b0b6e 0x1bd4118854c85d3) (w 0x86c2a487390d16 0xa7400d85b50f66 0x11442a043a183ce 0x6c28b86a88867))) (q (q (w 0xfa43da83a103ce 0x111c23a43a18f4e 0x190c28bc54102ee 0x1234294c5b71496) (w 0x136c3d780470f5a 0x19c443189070b46 0x109c3d9843f0cde 0x19fc39c85470a92)) (q (w 0xe8417081330436 0x6c2da82e9053a 0x1ed41f487a70f62 0xc63db80310176) (w 0x11e2a985511549 0xa8c24c8497047d 0x160443a82a7054a 0x15242d083a50b3a)))) (q (q (q (w 0x19bc4bd85b70b6a 0x19cc4368671120e 0x1524154859c8177 0x1eca11fc01b0b6a) (w 0x164c3da85490c86 0xab450b81a10336 0xb7417081e71286 0x1442154c5470036)) (q (w 0xba62da8391092e 0x19c448382a90b41 0x6c16e829d0b6a 0xe861c487a28553) (w 0x6c2da82a90876 0x15fc2a38a628553 0x175c48385110b42 0xe4c22086750ce2))) (q (q (w 0x1ce411881390dea 0x250c15682b1142e 0x79c10985b50eaa 0x1b04154829d05c2) (w 0xaa63d8801b05ba 0x122c2a6c3a10a21 0x10fc33a85d70b22 0x84c099801b0b6a)) (q (w 0xac0e08a9e8aa3 0x1ebc14a829704e6 0x1ecc26d8a4b0c86 0x15443da823f0cca) (w 0x10fc33889071286 0x6c16d81330b6a 0x1e9c01882a90f62 0x14a43d645518f6e)))))) (q (q (q (q (q (w 0x11c32184970306 0x1ea44a1861d031e 0x14a62a387730f3e 0x1eca2c9c0f3081d) (w 0x163c3da823f0a52 0xb5c33f85a30a8e 0x218c4838551053a 0x16d421f866f0ce2)) (q (w 0xaa409987b10036 0x8fe3db87a70062 0x16d433a85d70a99 0xe861d084408a53) (w 0x16d42c8848b0a52 0x14a610981330036 0x15fc55282a50b41 0x241c288850f0932))) (q (q (w 0x110433a86710bae 0x53439c86f50726 0xfbc1f9871713fa 0x84c29487b507d6) (w 0x1dcc3cf87a905b6 0x14a6099801b0b6a 0xe822a6c5b514f1 0x16d42a686db11b2)) (q (w 0x14a414e81330036 0x168402385a28743 0x11040c78671120e 0x1bd44a183930c3a) (w 0xfbc1f98717029a 0xa7416b83a10f6a 0x1e7c3d4823f0a52 0x1ec400d85b50ee6)))) (q (q (q (w 0x1e9c01882a90266 0x1e9c3db86c10f6e 0xac05581588063 0x8fe493837c8157) (w 0x83a154c45109ad 0x126455243a1844a 0x3ec2e84499892e 0x15d443d40f781ee)) (q (w 0x14a620e8a0e81f7 0x1b122a6c44713c5 0x24a41bd455181fa 0x37e26e80de8b9f) (w 0x2a5226ec2bf05b9 0x15022eac06508a2 0x1672301c2490aba 0x2b414a461d8afe))) (q (q (w 0x3ac09646238532 0x18e60a187348c63 0x7f2321c29d050d 0x76c2c7466582ee) (w 0x23fc33241db8b22 0x19fe26c850e8ccb 0x87e0b4821f12b1 0x1a060d188ff03f5)) (q (w 0x229a30dc61b03f9 0xe6a354c9bd034e 0x2a40ae46c186c2 0x1b5610b81628d93) (w 0x842370c18904e9 0xa1a3b9c15b02b2 0x18a414147978c52 0x135c0bc84cc8c53))))) (q (q (q (q (w 0x1e7618a830882f3 0x9d40c6816b0a25 0x26f44ed84448a27 0x1e7e1b6842e888b) (w 0x1bda3d0c5af0b5a 0x259441a47a9842a 0x1f7e13185ac8f5b 0x7f243fc22d0039)) (q (w 0x177c030489380e6 0x7ac28248a38b9a 0x18a631481fe914f 0xc7a460c5590b19) (w 0x7e4141831f82ee 0x16c2465c8ff0bb6 0x25a409448e189fa 0x3bc05a81128253))) (q (q (w 0x3be2248532816b 0x239e267836509ad 0x23ce039807b0de1 0x23cc3ae806f0df5) (w 0x243e1c6851091f7 0x137e2e2838909bd 0x110a495c07b12b9 0x25d62e283890b9e)) (q (w 0x1ef43ae80e90e7d 0x1dac074874892fb 0x109c21f497f8f92 0x270e27784ce936f) (w 0x287a4e3c38906f5 0x229c14c49d98b8a 0x16e2453c8e7099e 0x1a0c20849db935e)))) (q (q (q (w 0x232341c5b5083a 0x894384408d85a6 0x3c004864a93bf 0x1054366464b9062) (w 0x88410e800893c7 0x88410e864a93df 0x88410e873693e7 0x82c0f081c893ef)) (q (w 0x3c004877893f3 0x5641054a078f86 0x5d4007800902b6 0x82c0298a9a943f) (w 0x4c5034a21841a 0x28b63118a20940f 0xa6250fc013143d 0x1d9450f81af145a))) (q (q (w 0x3c31b4a2d8eb6 0x1d9400987650012 0x16b41e6856a9467 0x160a521c5b1147b) (w 0x21cc2d049839306 0x1ad2439c41f0a8e 0xdae28d851f06d6 0x3cc19f838b0d05)) (q (w 0xf0e1e185849497 0x16d41c5833f14b9 0x293e22884848b0b 0xaec2798a3d0685) (w 0x26d64da856a947b 0x15a22c2c41d0b09 0xe4c3ff4569936a 0x10743a749b58716)))))))) (q (q (q (q (q (q (q (w 0x7542884a578836 0x16d410a865283ab 0x1ce40a0871694bb 0x1d341f9870e94c3) (w 0x20541f9872094c7 0x16d41c586e894d7 0x5141c986ce94db 0x1f0420e873a9503)) (q (w 0x2a4e493837a9523 0xde254ac4eb0a35 0x61c13b4379867e 0x2a6e0da82989533) (w 0x295c3a08427102d 0x2a862ac85ac953f 0x1402555c2ad05b9 0x50c2c24ab386da))) (q (q (w 0x288e2a38a228b0b 0x1da24b6ca9f12d9 0x2acc2d74a9f89b6 0xac1074ab38b5a) (w 0x15cc43d4ab5804a 0x2ae655a86c8956f 0x10ba55dc27504e2 0xf3403c8abd86d2)) (q (w 0x5a40b78a2c957f 0x1d7a516c1eb03d2 0x1cd43b8854310e6 0xaec0738a21015e) (w 0xa6c14e81e70572 0x2be3ad824d052a 0x1dc42d1841b0ec1 0x163c199893890e7)))) (q (q (q (w 0xbfc52a4ac18b1a 0x2956560856d0792 0x65412d83590ea5 0x167c2ce850b03ae) (w 0x1d9a1acc5bd0a1a 0xc0c1cd475388ea 0x2b160c486089587 0x2b1e0f281e90415)) (q (w 0x1432564c3890881 0x14e422a4acb891a 0x2b3e15982da959b 0x2ac62758ab11335) (w 0x2afe2d68abf0b61 0x25ba568c4a30a35 0x13ac2d64ad38672 0x12441e88a3295af))) (q (q (w 0x10e2c4804295b3 0x2b6e4a182c11241 0xf1c18484f70871 0x12bc2c48a330086) (w 0x2b643b2875b0962 0x10e619f84108087 0x2aa2257c3970611 0x130a554c5bd09b6)) (q (w 0x106c3af4ad9834e 0xccc194886e95bb 0x2b860c18a3295bf 0x2b8e228853f0aba) (w 0x2b8c51984ab0909 0x7945138a3295c7 0x114403284d70baa 0x7ac091873495cb))))) (q (q (q (q (w 0x1364282887703da 0x93c31b4ae78ee2 0x93c093863695d3 0xeac31b412780ba) (w 0x49c2a283198632 0x251a093c45100ba 0x133c51989c315ce 0x239c184878d0f16)) (q (w 0x16ec228875b0eca 0x14124a3c76f0ee2 0xf3c4a38169144e 0xea40a3853f0ac6) (w 0xc243af834d00b6 0x49c26788e7062a 0x11443b2875b0672 0x14fc2b18ae4824f))) (q (q (w 0x114418183a9028e 0x251e12382728ac7 0xf8c4a38ad51465 0x158c18484f11506) (w 0x1940f287650eb6 0x49e228812709ae 0x7e447d82130129 0x147c3b543e383fe)) (q (w 0x1bc4479837d071a 0xc540934563812a 0x1940f28ae2824f 0x70a571c12708a2) (w 0x1214017817f10fa 0x11443ad8a330956 0xbc574417f824e 0x2ab432c487d890a)))) (q (q (q (w 0x1d84091885d0e6a 0xc2c31b80ad014a 0x11fc526823b0eba 0x6cc3ab894310fa) (w 0x1dac0bf81e1036e 0xd941b3875f0b92 0x2b8c19c836106c6 0x1d943ad830911ce)) (q (w 0x1514093855d0ab6 0xc5c57440ad88a2 0x114418c8545015a 0xc6429f40ad8ee2) (w 0x248a056c451015a 0x291c51984f31192 0x11442ac8541048e 0x11441ef853e82ff))) (q (q (w 0xc241948894862f 0x6e447383170ab6 0x1d6c1238a471466 0x49c0bf80ad0eca) (w 0x23741f1431788a2 0x250c0cd819d0ac6 0x13c51989710eaa 0x68c0f281bf0382)) (q (w 0x1e7218cc1770eba 0x1e343b2875b11ce 0xc621b2c451062e 0x17403289950616) (w 0x6e451984ab090a 0x15740bf80ad06ca 0x114409383170a82 0xc244b48a668633)))))) (q (q (q (q (q (w 0x12140cd831909da 0x6e40328a330956 0x1e342ae836500ba 0x5fc05683170a82) (w 0x11443b2875b024e 0x13b42528308815b 0x12ec17e85d4824f 0x1e342ae8561024e)) (q (w 0x19451982470a82 0x1d943ad805d0372 0x21bc2288489033e 0x2ac52c417f815a) (w 0x5fc22880ad0912 0x62c31b41b98eb6 0x19aa18cc0b1062f 0x6e42a0436591fe))) (q (q (w 0x1144244817f0632 0x93c18b41b9815a 0x6e42a243178912 0x2b4228817f062e) (w 0x13cc15e8a3282ff 0x2b44378489033e 0x6e6228817f099e 0x1bc447d821512ed)) (q (w 0xc5c4a18995012a 0x12240bb886f0916 0x5fc26784d9015a 0x624126875508a2) (w 0xcc419b856f0a82 0x12240cf84bb05fe 0x1dac2de80ad10de 0x7b40f4816f0ee2)))) (q (q (q (w 0x133c0dc88e70a0a 0xc220dcc45102fe 0x1d6c0dc84a908e2 0x239c056886f0eca) (w 0x1e320dcc45102fe 0x270c0938a33048e 0x67c3b2875b0372 0x133c056886f0912)) (q (w 0x832056c45102fe 0x49e0c38637132a 0x9d4138807f0d91 0x23542d0407f841e) (w 0x170c42b417f884e 0x9c20dcc933104a 0x3cc23541ed82b2 0x89c1704317859e))) (q (q (w 0x99c0f38a328633 0xd9e2c782dd05c2 0xf8e3b083f30e21 0xb441f483670ede) (w 0x11ae11082e086cf 0x98c138436786ce 0x11fe353850a88e3 0x167a2adc0cf0c6d)) (q (w 0x1a1423a45638bba 0x87416282da8b93 0x17764d282da8bab 0x894378839303a9) (w 0x248416d876b0426 0x1a16564875c83ab 0x12c428e81eb143d 0x11041c086850ed6))))) (q (q (q (q (w 0x99c2d086db11b2 0x106c0ea829d05ae 0x122c2a387650266 0x1a1602a820a83ab) (w 0x28cc0be895b00fe 0xb5c46b82c5029e 0x28ca03fc7710eb6 0x1fc16d8221043a)) (q (w 0x1d840ea87710ace 0xfcc3b7858f0b22 0x1d7c38883e90ec2 0x10c162892080ff) (w 0x9c405482528087 0x5f451941d584ea 0x16d403f479d83aa 0x9f44a182d106ce))) (q (q (w 0x99406680e080ff 0xb84110821d1466 0x49a1b3c3e905ba 0x1da451989f70366) (w 0xeb452582470a7a 0x9d4058875d0ebe 0xd419683e704e6 0x1d843b2875b05fe)) (q (w 0x534378813307d2 0xd9c06b81490e6a 0x1fc168827d1286 0x5f40c38036806b) (w 0x53406b803504ea 0x9f403f894306ce 0xc6c1f3403585a2 0x61c3ba82ff078a)))) (q (q (q (w 0x9d413980e30312 0x1ab428e40b187d2 0xb3421381eb0b42 0x10c14e82670ee2) (w 0x151c39a82271242 0x17540bf877081af 0x151c14e82671466 0xd406680b0824f)) (q (w 0xb4403f83670292 0x192201ac27d1286 0x52437887350726 0x28ca03fc133029a) (w 0x2312058c2c3057e 0x1a14107417f837e 0x1a61b880688367 0x7ec1bd8a710ed1))) (q (q (w 0x1d7447d838b117a 0xcb64a187550de2 0xd9e119822d1465 0x15c43b380ad0ed9) (w 0xf2409443718ae6 0x4a62c8836b0b1a 0x1b1a1d6c4b106d5 0x143a1e2c875156e)) (q (w 0x151c1354649935a 0xa142d080b30476 0x17b447489070226 0x1d42e940b38546) (w 0xbc422b45ed8052 0x2ae17780aa88af 0x24e2281c4650a05 0x52426e468588c6))))))) (q (q (q (q (q (q (w 0x21f60a683f690bb 0x1322214c2ed0851 0x16f44de44c985de 0x1cde0098736912b) (w 0x26e21bfc5bb06fd 0x34454c48c58b7a 0x1abe23086ae91af 0x2b2246ec5c31309)) (q (w 0x5bc51e49398b8a 0x25de4aa8a8292e3 0xad230fc2e70c3d 0x259456042b58b8a) (w 0xeb60b483ac930b 0x29421e2c5c10789 0x171434449958b7a 0x18be2d9862e8d13))) (q (q (w 0x194a4d6c45d1549 0x116c24c46538b8a 0x1a2e2df868a8933 0x124a023c45d008d) (w 0x16f4222449388b6 0x149e2e18526888b 0x272203fc5c500fd 0xb3c46549b98b7a)) (q (w 0x2140028086859f 0x133c02e834c810b 0x5d439b4087899a 0x123e2e2848e869b) (w 0x22e21c2c5bd0709 0x17041d2473785a2 0x87e0b8821e874b 0x1982317c2a30c5d)))) (q (q (q (w 0x6f418746618b7e 0x1aa62de86a8861f 0x22e641281390e9d 0x1502465c7c3140d) (w 0x285a2b7c78d0ade 0x147423181eb143e 0x236421f478d8a3e 0x8d62da8234937b)) (q (w 0x1c324e1c2c105b5 0x1cfa4e4c8050716 0x8d2503c6ef0716 0x7940e44a3d8546) (w 0x28f601a8a3c9497 0x292e10581b31495 0x2aea528c0b105b5 0x1d7200ac637002a))) (q (q (w 0x1cd40a586f10716 0x13641708133147a 0xb443b883810a3a 0x1ad617e86b494b3) (w 0x29661688a590ec1 0x2b6c525817d143d 0x147452c84f909d6 0xb4413e89430eca)) (q (w 0x97c1394a598702 0x2a0e50f82db14e3 0xc1454cc465010d 0x94c003818c954b) (w 0x118c232851a955b 0x78447b821e956f 0x5f44ac48f783d6 0x20c1074abb8312))))) (q (q (q (q (w 0x9413a4ac18366 0x83c0498ac11593 0x2b063b2851d1576 0x83c0d98ac90029) (w 0x9f41688943002b 0x1ad635a84b895c7 0x2b6c3b886610ec1 0x5f45288a1f0e6a)) (q (w 0x23dc56084d915c6 0x296417082db0266 0x9f44a182d10eca 0x253444084d08cc3) (w 0x122c2c7847507fe 0x146c3b38455024e 0x6240498735029e 0xb0c0f581e102ee))) (q (q (w 0x1e740ea81690bba 0x9f44a187650b6e 0x110c337886305b6 0x16d401a82d10ec2) (w 0x1984170813314b2 0x25340df855a87ff 0x1d9c0498475041a 0x122c2518177029e)) (q (w 0x1634138802b01b2 0x97c15f8a830b1e 0xffc0b5816f04ce 0x1d84221866f10c6) (w 0x296401a85b70b6a 0x9f44a182d10eca 0x1984170813305b6 0x1cd451e876087ff)))) (q (q (q (w 0x10c26c8a510ee2 0xb4428f851d0962 0xb84099827d1286 0xff40a740438cc2) (w 0x17742c780930ab7 0x12c40588a3301ae 0x250c16d80430ec2 0x4cc2da82d104fa)) (q (w 0x1dc206bc66105c2 0x13642a385590b3e 0x1e762da851b0b1a 0x99c12f851704e1) (w 0x122c25180d70ece 0x19c443189070f3a 0xffc3b084430cde 0xb6c099829d0086))) (q (q (w 0x16d452c866105c2 0x10e01a82d10b6e 0x1d8406bc5b50ced 0x151c0be80b10e6a) (w 0x250c00a8189130a 0xb6c14e804304fa 0xb4401a82e10266 0x6244c285590ee2)) (q (w 0xb4413e8943002a 0x6244c243ff8086 0x198626d84c28a2f 0x28ca33bc27d1285) (w 0x5f41338a55058a 0x19dc00a85170312 0xb441ff82db0f5a 0x14fa1ffc5770086)))))) (q (q (q (q (q (w 0x5d40ac43d787ae 0x145c13a479d801e 0x288602c8a209103 0x28f624284070975) (w 0x294601286c904e1 0x296610781b304ea 0xb4400a4ac19292 0x2b6e1c48760802b)) (q (w 0x28ca23bc5b708ed 0x1dc42ea82db0582 0x161c1868195008e 0x175c43684770a22) (w 0x19bc33a867310c6 0x16d4221852709be 0x5f40bb80350b6e 0x12343a887590266))) (q (q (w 0x6243b383ff0ede 0x1dac1708adb002a 0x1d743b082d10086 0x1740e1401585a2) (w 0x250a021c4cf099a 0xd1a00ac27d002a 0x128c2c6405d85ee 0x70e20e823c832b)) (q (w 0xb441c982250de1 0x1fd211ec677002a 0x1d8217bc6ff071a 0x9c211ec2d1047a) (w 0x98c1394347848a 0x2c416e43ff8b1a 0x1074099873508ef 0xd42da843b0886)))) (q (q (q (w 0xb4400a86770442 0x8041a484d089bf 0x136c22a82710ed2 0x1dc42ae82630d46) (w 0x1dbc19e858d0b22 0x122c49e8767091a 0x194c2eb84d90a22 0x4422781450cea)) (q (w 0x33c06686370e22 0x84c01a85b501a2 0x8943788765047a 0x19dc110821d1466) (w 0x1dba19ec2d1002a 0x1346245848d0b1a 0x1ac446c84df0ebd 0x1d9c13184d10a22))) (q (q (w 0x84c2da86e104e6 0x88410e8a33047a 0x134616880150cee 0x9c44e7824708ad) (w 0x12343b38189090a 0x144424585910ede 0x19d453685d700da 0xc2c1ee844f028a)) (q (w 0x33419e86370e22 0x16d426880d1019e 0x1bc411e8213006a 0x88410e8a33044a) (w 0x1d8416880150cee 0x141201ac2d10eba 0x1dca11ec4cf11ce 0x27bc007833d8026))))) (q (q (q (q (w 0x113e10e822102ea 0x190213cc2791501 0x8744f7800f0026 0x4c33644d18442) (w 0x137e41a8009001e 0x26720e1c5b50385 0xb4400a8677006a 0x82c1458270802b)) (q (w 0x3340a7403582fa 0x1774161878d0126 0x89c0f8816f02d2 0xe2168c3191242) (w 0x286c1844039866e 0x25419883950972 0x6fc027836b0072 0x2adc0a7807d041a))) (q (q (w 0x6240be8011156a 0xb0406682270366 0x5f44658267057e 0x2ad400a87790366) (w 0xc640678921044e 0xd450f403985a2 0x24841688039055a 0x287a01ac227156e)) (q (w 0x248401cc2af055a 0x89c55b820b02fa 0xe40be826e85a3 0x2adc16889210516) (w 0x2a0a168c035044e 0x5f401a8227156e 0x16842a3890a8663 0x109c2208671120e)))) (q (q (q (w 0xe0400a85b50f82 0x1f3c39d8093029e 0x175447b82c30f1a 0xa74198816f0bba) (w 0x89c0f880151242 0x5f416883190266 0x13a201ac03504ea 0xb6c2c8858d0792)) (q (w 0xd341198acf0962 0x21fc4b28243049a 0xcc601a894305a3 0x285a19bc3db0b21) (w 0xa5a25cc36705a6 0x6a419b44e9814e 0xcc413982710056 0xb4c31b4331806a))) (q (q (w 0x258c0e0830f0a0b 0xab424a430f9286 0x1416282894a892b 0x5ac0c6830f0929) (w 0x9cc27482710056 0xd44a18243055a 0xf561ea82da861f 0xf54169836705b5)) (q (w 0x250c158830f006a 0x28dc08343d5806a 0x8d22c3c1c10a4f 0x1dbc39a876107e6) (w 0x8c16987710e22 0x1364099814f072e 0x67c28d851f019a 0xb5c1398271003e))))))))) (q (q (q (q (q (q (q (q (w 0x11442c38295053a 0xc3c198824d0ade 0x7e1ea80351286 0xd411682330971) (w 0x4c2824023861e 0x9d211ac009001e 0x1c421cbc2d3147e 0x260406b83f3089a)) (q (w 0x1cd43b0863d0eda 0x6041cb87710ede 0x1c421cbc9430a0a 0x260406b83f3019a) (w 0x1dbc39a87610eda 0xfcc06b44b98ee2 0x3342a487170a0b 0x1ed439c87a70f6e))) (q (q (w 0x9c425c82d3011a 0x3ac341408d84ea 0xb4c3d287390f4e 0x1d8446a88728973) (w 0x135c19c84b90ebe 0x147c22a84d90702 0x2340cf81830a36 0x274a25cc96d0b6a)) (q (w 0xcc40e084b9003e 0xb6c14e83d50266 0x2adc4a1801d046a 0x7e01a830f0046) (w 0x92c25cc0cf04e5 0x8d400f83970b0f 0x250c16d801d053a 0x2adc1878331006a)))) (q (q (q (w 0x7e1ea81330046 0x8d628e855f1579 0x250c0118acf003d 0x7e01182e1006a) (w 0xb821cbc2d31465 0x1a6426343d58046 0x741cb8a16898f 0x8c18780351286)) (q (w 0x15bc0c1844a872f 0xdaa33bc24d0c7a 0x19dc0468169033e 0xb6c567829d0436) (w 0xd44a1801f072e 0x4cc011830f0662 0x15a404f401f87aa 0x17242cf402389f2))) (q (q (w 0x16dc2da84db0892 0x20c42a48838806b 0x1524325408d906a 0x3c009866d11de) (w 0x57a046c08d0012 0x1184004800f0026 0xc3e121834c8437 0x2132198c21d0039)) (q (w 0xb6a1cbc8510a92 0xab44b185698402 0x1a0e11082da8b93 0x188c14c805b020d) (w 0xbb417c85568d33 0x85416a455785e2 0xe4c285850f032e 0x125216ac0150b6a))))) (q (q (q (q (w 0x8ac5198773861e 0xb723bcc2250462 0xa9c16a86f1029a 0x241c462829d054a) (w 0x1d4433a86710bae 0x1de2152c4db0ec6 0x16d416442d58eca 0x8ac5558a328593)) (q (w 0x1fc3bcc2e10462 0xb2437880150eae 0x7a400e42a5854a 0x1152439c30f0f1b) (w 0x934187823d0306 0x16c35784cc91ab 0x235400e857d03d2 0x70412687650b2a))) (q (q (w 0x1da446ac0150eae 0x123429b48ef8a0e 0x743b7807f0426 0xc3c3b38a5501ca) (w 0x18dc226818b0042 0x16542da826d11de 0x259c1f485070eca 0x1d5c121824d0e22)) (q (w 0x33413a40e5802a 0x1d741c480e5089b 0x1b943b08711054a 0x1de437840e58e22) (w 0x35c345813311df 0x23ba345c0150eae 0x1c42477c1330286 0x62c52a48f78dca)))) (q (q (q (w 0x11324b3c0cb04ea 0x1dbc4b3863711aa 0x1db4477843f0176 0x23dc12682430496) (w 0x141c152876901ca 0x543ab85950b6a 0x1d8c3a887590eca 0x1daa072c7110ec2)) (q (w 0x39607282a5803e 0x235646289871129 0x1d5a114c2290419 0x1cd438880151482) (w 0x90c4fb40e581ca 0x1d7c5378a0c91ef 0x1da426c829901ce 0x238c2eb88950a1e))) (q (q (w 0x514220866f0cea 0x1d542da82150726 0x1d5c158801f0ed6 0x8c41874967802a) (w 0x52c16c89878456 0x1d9415889670de2 0x286216cc0150eae 0xabc187899d8302)) (q (w 0x1d5c3b2898705b6 0x29f43b74a0d802a 0x16d414e837f0b42 0x144424582dd1437) (w 0x19d433885d7120e 0x53c16482150726 0xb6439a8a0d0de2 0x39406987610b6a)))))) (q (q (q (q (q (w 0x1db400f876b0eaa 0xb6600a8757049a 0xb7c4b3814b0de1 0x240c0827092cf) (w 0x1d5c14a82ad055e 0xb6431b8765002a 0xac425642d98c6e 0x28de00a8757141b)) (q (w 0x136414c805b09a5 0x175c44a850f0ed2 0x1bc416483930cea 0x543ab85b5130e) (w 0x84c00f876b0eca 0x1cd400a8757052a 0x29b63b082d9146e 0x1db433889071435))) (q (q (w 0x684378863d0592 0xb5c51987790336 0x1cd453682ad055e 0x1d8400a8757146e) (w 0x1de616c801f0ed6 0x34e07280d30655 0x2b40fa84470ea5 0x125c174824d0a82)) (q (w 0x11c43185d70eda 0x19bc33a80bb0a8e 0x16d41f9843f01ae 0x1d8c3a887590b6e) (w 0x63c0a0829d0eaa 0x1da415782ad1466 0x1d5c00f876b09b6 0xd2435140ad802a)))) (q (q (q (w 0x12ac31e845509aa 0x442c7858d033e 0x178c03081168177 0x26b401485f1016e) (w 0x16841f883ed0dba 0x1dbc05d85470d16 0x13842718769015a 0x1d942da84d909b6)) (q (w 0x1dac3b187510eb2 0x28cc0c7803b003e 0x543ab82af055a 0x1d7201dc141053a) (w 0x168c36d88d91272 0xa74069808b0076 0xb6400f876b0b6a 0x1d8439a81410ef2))) (q (q (w 0xee3bc82db01ca 0x1de401d82b112cd 0x3943b080150eae 0x2b6053829a8077) (w 0xec05dc24b04e6 0x1d5a01dc0150eae 0xe9206bc0150b0e 0x45e2da83f30626)) (q (w 0x4cc0a08a8f0e69 0x2520fac0150eae 0xac406988c50d5a 0x15402782db053a) (w 0x28cc0e3819b033a 0x16d413884951236 0x7c3b580150eae 0x1d84072803b03ea))))) (q (q (q (q (w 0x292452e40558ed2 0x1dbc18786f10342 0xb6c08b81df05aa 0x1d5c126828b0eda) (w 0x1da426d8765002a 0x1d5402a801f0ed6 0x1d84072803b03ea 0x62c526848680ab)) (q (w 0x21d42c087670916 0x9ca04ac5b70b6a 0x34e126863d0056 0x604072c30f04e5) (w 0x7d650c81178056 0x1540e081b70c6e 0x35c3b280150eae 0x15c31b403b8076))) (q (q (w 0x11543708945004a 0x247c2678339015e 0x1d5c0de85b5145a 0xc3c1384055802a) (w 0x2b6c3b540af8eca 0x246c51940d7803e 0xb5600a8757092a 0x163c16cc3db04e9)) (q (w 0x14c41d8835885d3 0x1a9c36985810b06 0x1a5c4b9886d12f2 0x1d644a6848d0986) (w 0x16dc2da87630ea2 0xc4e3b6876909b6 0xcae2db85b51305 0xa52189c9810625)))) (q (q (q (w 0x14cc2cf823b053a 0x1a5c4b989790da6 0x15aa1a4c4490986 0x125e5598a430a5e) (w 0x135600580110c6d 0xb22270c5651519 0x8ac37883930a6e 0xc3c3b582db0426)) (q (w 0x16d43b28a670946 0x164424580150eae 0x10441b9875c8593 0x236433484730882) (w 0x14cc35c86bb111e 0x122c1648767129a 0x1db42db85b50b22 0x1d5c477823b1152))) (q (q (w 0xcfc3ae42c9802a 0xb241f481c309c7 0x16b42a384d30ed2 0x1a643af836d11de) (w 0x1d9403c83090e6a 0x188c26a80e7052a 0x543ab8299082a 0x46416e41c389c2)) (q (w 0x543ab8299085e 0x70e0e182fd09c2 0x1d82164c987029d 0x12cc43941c38386) (w 0x14c60d08ace8a5f 0x1d9434bc4fd061e 0xc22356c0150eae 0x1d942c886ad0a5e))))))) (q (q (q (q (q (q (w 0x159431184d5052a 0x1d5c0e185b10b5e 0x135c28046ad802a 0xb7416482da8ea7) (w 0x1d5c14a87650802 0x108c1a24401802a 0x10fc0248389083a 0x123c26084c30886)) (q (w 0x1aec2eb89a311b2 0x1da44a685330d72 0xd3c27b84f10ed6 0x1d9447784010612) (w 0x16dc2da87630eb2 0x135414a823b0eda 0x16bc2b285470c46 0x1d9c0e185b109b2))) (q (q (w 0x1cd400a87571152 0xd163b086ad07d2 0x1d5c3b284fd03e9 0x9c56441f5802a) (w 0xc242978590804f 0xa64082863703ea 0x1d9414a85b1068a 0x16bc2b2862309aa)) (q (w 0x1a8c00a87570386 0x18dc0fa84d50eca 0xd143118299020a 0x543ab81c30b62) (w 0x261c52e86f083eb 0xb7416d876b0266 0x1d8449e8755003e 0x12a42c883e90652)))) (q (q (q (w 0x543ab87650612 0xc3c22b8a46868b 0x7d41a284fd09e2 0x16bc2d8856509b2) (w 0xa5431184d50386 0x543ab87651152 0x70e00a87570566 0x18f413882430c0d)) (q (w 0x7d60e180150eae 0xec2138a0d0e69 0xee00a87570ec2 0x18dc0e183458ee2) (w 0x934121856c8803 0xa6c02989a48847 0x12d451988a90953 0x1d5c0e183c90846))) (q (q (w 0x18dc2c68a09002a 0x1d5c0fa840102fa 0x45c13841f5802a 0xf2425a842302de) (w 0x1d940fa80d30b1a 0x45e0e180150eae 0x28640c5801f1309 0xba20fac1170b12)) (q (w 0x1002174c1170b12 0x7c28b41f583ea 0xba408b81f50b12 0x82410e80ae822f) (w 0x543ab8027030e 0x7d62548294804f 0x2b14174c1e70365 0x108c17f84b70312))))) (q (q (q (q (w 0x70c00a875703ea 0x164400f80270c6e 0x9e08b858f022e 0x9c5198a090b1d) (w 0x9e08b80150eae 0x5f408b89cd0415 0x7dc1a44027804e 0x8f43b484db006a)) (q (w 0xb6c3b68455053a 0x67c0d087670c7a 0x16dc2da816914ce 0x70c3b880150eae) (w 0x151c00f876b0eaa 0x9c2c8848b0b1e 0x34431b41f7822e 0x275c1f284890d5e))) (q (q (w 0x740f4863d04ea 0x108c17f84b7015e 0x1d5c0e1858f04e2 0x7c08b8591002a) (w 0xec31b40af83ee 0x22a452a818b0077 0x2bc4b18a33055e 0x1dc400a87570eca)) (q (w 0x7dc013801f0386 0xab45708a54804f 0x1d5c3b2801f055e 0x94414980af802a) (w 0x92c1388273014e 0x543ab81c3004e 0x5405d8756804f 0x18dc3718344822f)))) (q (q (q (w 0x45c13882730056 0x7d41568a328387 0x45c139802b0c6e 0x70c0be80150eae) (w 0x26c43ab41c384e2 0x1d5c0e1828d002a 0x27dc10541f5802a 0x45c26a876503ef)) (q (w 0x70c00a87570486 0x123410f876a84a3 0x14cc35c888f08ea 0x1d9c02a81eb129a) (w 0x5dc0be8189061e 0x1d940fa898104a2 0x45c013876f0b6e 0x70c126876d0476))) (q (q (w 0xea02ac0150eae 0x7d63b881170302 0xdfc10fc4270ec1 0x111c299897b0da6) (w 0x543ab85b7114e 0x26043b8801f0ede 0x94639a80270eda 0x45c244802d0075)) (q (w 0x14cc4a6876704ea 0x136c2cf86d312f6 0x7d4128876908ae 0x1dc44c0876b061e) (w 0x1b8c00f82b1055e 0x934146876d00aa 0x16d43b281c30476 0x9c00a87570b6e)))))) (q (q (q (q (q (w 0x123401a402d853a 0x28cc0c18767006b 0x7c15782ad0ed6 0x5dc14e80150eae) (w 0x152401a403b8a92 0x1dbc24682a4806b 0xb44b04055804e 0xa520e1c0150eae)) (q (w 0x7d600a8757005a 0x136c1d283b706b1 0x125c0f48a4284a3 0x9443b88acf0527) (w 0x175c36386d310ea 0x14cc19586b912f6 0x1d443ac8769129a 0x9c3b785b70ec6))) (q (q (w 0x1d5c01688a90eda 0x7d411d81c3002a 0x94602a801f0ed6 0x21d413a80cd07c5) (w 0x66c28686ab10da 0x84c521830f09b2 0x16d43b28acf12e2 0xb445480270ede)) (q (w 0x7d40e180150eae 0x94402a801f0ed6 0x8f40f484ce80ab 0x22a4234845505b6) (w 0x7c00a8757005a 0x1bc202ac05504a2 0xb416d41c3842a 0x1d9c0c58a1883eb)))) (q (q (q (w 0x290c3b8425180aa 0x1042195c4d909b6 0x1b4c471834589c6 0xa4c3b8841f074a) (w 0x41439a875f03ea 0x90c07382510c6e 0x9c3b782950532 0x22a43b4876d022e)) (q (w 0x141c00a8757005a 0x94402d86368693 0xd2414c811709ae 0x543ab801f0ed6) (w 0xf8c04a4251805a 0xe343ae40958196 0x84c4c386f10a1e 0x543ab85b50eca))) (q (q (w 0xa6435784d903ea 0x111c29986b90bae 0x16dc454876d04a2 0x7c3b582950476) (w 0x32e00a8757005a 0x18dc0c5809504e9 0x14cc4bd86c70196 0xa5411d8251088e)) (q (w 0x1543b3801f0ed6 0x45c013876f0b6e 0x1d5c01688a90eda 0xf942434055802a) (w 0x135c22a809584ea 0x151c2d781190d32 0x1db402a89810532 0x1d5c013802d1152))))) (q (q (q (q (w 0xc3c0cd81a1002a 0x2b3c14982dd12e2 0x260414a82430eca 0x9c454876d00aa) (w 0x141c00a8757005a 0x29c31b4027854a 0xa4413882730056 0x9c00a875700b2)) (q (w 0xb634587608057 0x9c202ac6b506d5 0x221c43a40cb8312 0x24341f4802c822f) (w 0xb600a87570c7a 0x543ab802b052d 0x60425c86368057 0xac0f082ad1466))) (q (q (w 0x9c401380150eae 0x6bc2be81ca8057 0x9c1488765061e 0x72e00a87570056) (w 0x18da0fac28b05b5 0xac0e5824b133a 0xc3a015c0150eae 0x72e13982750306)) (q (w 0x9c2128c6a71129 0x1dc433b876d0076 0xa5c24a82b31466 0x1da402c81b50376) (w 0x543ab802b0382 0x93401dc577004e 0x1dc2149c0150eae 0x60c56787670626)))) (q (q (q (w 0x7c3b581a30336 0x543ab802b0382 0xa4c3b68577004e 0x12344a68692854b) (w 0x7c3b581a30b6a 0x1d5c01581c10ed2 0x1d7406b8027002a 0xf9424440d78526)) (q (w 0x9d406b87670627 0xa2c187832b054a 0x7c3b587650486 0x115c2bb8769036a) (w 0x1d5c01581c10526 0xee01d8027002a 0x6840cd82d90b21 0x35e14b82db061e))) (q (q (w 0x60c01685471309 0xb5439a8771015e 0xa2c15882b304e2 0xec3b780d7053a) (w 0x7040dd81b500b2 0x1d5c013801f0056 0xcda013c765002a 0x28cc139802b833e)) (q (w 0xdfa016c2af055a 0x45a01dc5bb1472 0x150c1f1848d0a8e 0x146c05580c90ed6) (w 0x111c26589d302ca 0x1db42b7867705e2 0x1dbc2b9821f0076 0x1cd414e8027005a)))))))) (q (q (q (q (q (q (w 0x5dc15987710562 0x1d9c0cf819b0302 0xab451982730306 0x1682016c28f055e) (w 0x1b4c055c40f1446 0x2be456887b0cd2 0x1cd420f829d004e 0x45e15987710562)) (q (w 0x15cc08b803b0ed9 0x1d9c14e80270b76 0x1d7c20f80e70306 0xa6c15782ad1466) (w 0x1dc41588735005a 0xcdc3b7402d8566 0x28cc0cf8273005a 0xdfa016c2af055a))) (q (q (w 0x9c208bc43f11a6 0x181c2c8402d805a 0xea0c0c4b102cb 0xfa453c403b8ae2) (w 0x16fc43d88830da6 0x12ac3038a66843f 0x1dbc10f85750ece 0x1db43b880270076)) (q (w 0xab4519829d11de 0x1dc4213824d055e 0x1d8415887350566 0x154c0b1402d805a) (w 0xa3e2b18532843f 0x1c52149c2b7052d 0x24393800f0026 0x2433c42a58e4e)))) (q (q (q (w 0xade4158013001e 0x243a16ac17d04e9 0x1b7c2eb88ad08de 0x1cdc07e85f91212) (w 0x56a195c071071a 0x15ba19bc0130012 0x243bf43498436 0xd663fc8013001e)) (q (w 0x146c28f84f70735 0xcfc2e7843c871b 0x250400d43a580e6 0xf260748740876f) (w 0x16321f1c12d0e6e 0x100616d85ad0a2a 0x112456c86b70a65 0x8b40ba81ec88d3))) (q (q (w 0xd34009800f0012 0x291420084670ace 0x22ea200c2db045a 0x240f644a991fe) (w 0x4c271c00f09ab 0x14be1a6817509fb 0x3c1a6801309a9 0xb140ba85770f5a)) (q (w 0x1d1a26ac4010582 0xa0c14281a701d2 0x158e1f185f511d2 0x12c42c685a70a69) (w 0xe92200c4d50802 0x1efc37b87bd083a 0xe963e3873b0f82 0x13563fa833f100d))))) (q (q (q (q (w 0x27fa1e4c0fd0791 0xacc14a456d867e 0x173e15985ac8afb 0x1e1a303c5c30c41) (w 0x19de00780130012 0x1cd233cc5c31109 0x1cea345c0f301fa 0x4f437f469381d6)) (q (w 0x22c439b413b8276 0x5a355c01503f6 0x206433b46ad801e 0x4c00486408cef) (w 0xb72357c827001e 0x4c32546b58582 0x1ade03786aa8c97 0x50c3de838b0749))) (q (q (w 0x16e20a1c73b0dee 0x15c42e1806f0952 0x1efc37e88150ebe 0x1ada1d2c80f1026) (w 0x1db4254c1a7027e 0x21e235cc8470e12 0x1b9a35dc93900f6 0x23f2371c0150b7a)) (q (w 0x79c1054727802a 0x255c03d87f48ef3 0x4cc061827102ee 0xb743b082db0426) (w 0x21ce131827304ce 0x1e9a43cc07b12ad 0xb4c013487390e6 0x128431286c2910b)))) (q (q (q (w 0x2a2a120c2590482 0x9662d0843f0a8e 0x128623384630b15 0x25da2c5c22505bd) (w 0x189617882ef05f6 0x1042361c22b05bd 0x624563460d8c1a 0x3f4037812c910f)) (q (w 0x234e0d386b6911f 0x1812477c4210c7d 0x10944774605871e 0x187630e843a884b) (w 0x23be1278a650a89 0x1102261c9a30985 0x180427248fd8836 0x136c26186e289cb))) (q (q (w 0x102e20585b88987 0x2aa4a0c1a313c1 0x23f2055c907125a 0x18ea47ec5bd0726) (w 0xef404c80190646 0x11042d0835b007a 0x44c096812b087e 0x242446c86d3022a)) (q (w 0xa1431688890bde 0x5415180e9084e 0x106c240403d8b7e 0x2662df801501fa) (w 0x1e21adc25f1241 0xef627c85b1145e 0x38406e80210669 0x27ac50040dd84ca)))))) (q (q (q (q (q (w 0x6160c2851c81c3 0x11d423c8321093d 0x25a41b6830884cb 0x10142cf43358a3a) (w 0xfbc21d440595b2 0x127e20d85a088f3 0x17be00a81a713b5 0xcd24a2c4eb0a39)) (q (w 0x3f40554335878e 0x5407e87890836 0x258619f8a7e8f13 0x259e0ef81e909a5) (w 0x147428f84fb0d21 0xe561ca84ae89f7 0x30c4fd44af89f6 0x9c40d98ab889f7))) (q (q (w 0x2952348c1890dc2 0x82a4b8c98504c6 0xccc044497b9576 0x1442044c9191182) (w 0xc3423949819396 0x260e03d873688e7 0x7524cec33f134d 0x225c09749a782fa)) (q (w 0x69c3cb88ba912f 0x5ac06e826e8f2f 0x4a428d40dd84be 0xfc0ee88a28253) (w 0x168c06280c706be 0x241c5058115050e 0x19c444e85f10bb6 0x3a415180150cf6)))) (q (q (q (w 0x128c1138890807f 0x1d2c2a4874e822b 0x1a6034812283bb 0x2e005818714b1) (w 0x7fa137c1bb0959 0x30c0d1812f1162 0x9c4139829b02ee 0x17d4483825886bf)) (q (w 0x147a12cc5f30cde 0x12c409444ad8962 0x22c621387349147 0x272e0f581e715a1) (w 0x228a4e9c96d0c41 0xe2438348a38466 0x275a4dac9b50df6 0x27924edc01d03be))) (q (q (w 0x46414b49e181d6 0xf3421149e5823a 0x28262de881e93ff 0x110c20d838b0fe5) (w 0x106c2904a0d887e 0x5d400783368a43 0x4c0078106866f 0x30606080e2820f)) (q (w 0xec41a880770bd9 0x103c20886310746 0x220c4968323113a 0x107451886210b72) (w 0x13ac42443a381d6 0x10744f045ed909e 0xe8e2b883a293c3 0x71e14a891d038d))))) (q (q (w 0x133a325c8310c95 0x30250dc21b066e 0x3061c682ff12d2 0xc14183842f11f1) (w 0xd7e03d835e91f3 0x14de1c485371271 0x288e386841b0df9 0x2042516cadd0ee1)) (w 0x38251bc74901d6 0x211403d812d083a 0x1d243b58a371022 0x146f))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(5,11812593799),(7,1026919682631073931),(9,1026919682631073939),(10,516155),(11,657604719695413264),(13,11677450286),(14,12550799533),(15,1974335),(17,76473708765689468830515373),(19,516126),(20,15052993570294320398402),(21,136900540424343),(22,12685107230),(24,138554572652590),(26,2535600816706752625042968336105510),(28,8412566580757278351528),(29,4612231017210392854588),(30,20771215915279992755492794126762762269),(31,3936255772883572084223112086754670646841778192),(32,15503401095),(33,8707921672960638042284),(35,2535600817311215543840439949131810),(42,5111781311226231937892171847663784),(46,2434149150677748454006948261855266),(50,1094504467595583690),(52,4807475826508591366795195292188810),(60,9335079443521531822237),(63,106391412666798571898282014),(66,11678122127),(67,129758144512204),(68,9335174031211019157681),(70,76171477310752275358351477),(74,15571148966),(76,309514329630138465305336471574),(79,1139544862318100653),(85,8458366497383761163934009743867930),(86,842270998262898835),(87,40378910957826702979554892195742318618),(88,103915124400158),(89,567622228553459391273257831869271528153114),(90,703177750965524787600633831443),(93,12550750355),(94,916177787656892921771339759700),(96,344405803023327485275428741491263584469128),(101,15503605935),(105,16308985991),(107,9187505472789040955546),(110,6973684499365963677840),(111,34346715893769085497495991580828807711499473190978),(112,86744375574962615928217629),(114,1026923530921771158),(119,111829992268435379989569586),(123,122407096840658888262115334),(125,1860057022566555710),(131,8412526040113757782171),(132,12483526811),(133,125903880405126),(138,9187564044322604458152),(139,2596457950851484390713205973286944),(143,1927611017379864638),(147,40711441179657932130499503907722739741),(148,623997044324478273214184030380),(157,79167052046361),(161,579412159192202771585355431983),(163,139104530219221),(168,1324114368224616454),(171,194621209395299),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,124804368777350),(177,14905419600110310195234),(178,1135044011537268916),(179,873797843311214726),(186,107214464712872),(188,8670987639222433071242),(189,16174522513),(191,1062978716488294539),(192,9298280542513910939817),(194,871582634145195401637339562016),(198,1035923583082487942),(202,136905574195431),(212,9187564044322335940742),(213,309519165923820841466545766479),(214,10994736874783114616842),(217,96768768655499),(220,16913465473),(225,648580472037040158),(226,1053944579064430763),(227,8633923006042299809964),(228,1053944578930204810),(229,1040456870798917782),(231,133603280773274),(234,133053390684326),(237,623997044361407791259610415304),(238,9298248970029465772060),(241,139104597016685),(246,873796194043773062),(250,102816351125675),(251,564559297458018821956389093522),(269,124806650757288),(271,1000293335139089261252850286626),(276,1085463728873414798),(282,626471715551056932226150563996),(286,9298240006267967209642),(287,1860030631871299598),(288,4427745561524495081490),(296,15200680128819680116784),(297,1089973376486105234),(300,710652842905008774613777743904),(302,827043686533867342118183862342),(306,7302553858654858209397898622599206),(311,846779546028187787),(316,36574175471427282383609873),(320,1139544861915447469),(327,2596457949944827000563971568140338),(329,1139513522210095258),(338,810742502202212376),(340,1094503917571096746),(346,111225787599529900205940815),(347,1053941280395296874),(350,139104530219189),(356,68915671606559081214738584),(359,15975150616248928559146),(360,136905372426419),(362,11745435798),(364,1777830),(369,1468229558448218118),(372,851276548451647627),(377,1630361895557636173),(379,79172421288017),(391,1026923531391565992),(393,127008760971415),(395,316948316763346759749367881757),(396,16174669984),(397,126457260597382),(399,417831),(402,13023977838920902246448),(403,316950433269001832383797231648),(405,174243349298274473371797157549224933711889),(406,6775072594736872621048468771045406),(407,1139544312226742453),(408,12550791341),(410,72846193342493847952310448),(411,1026919682631098536),(414,4624869764775942602002249773301894),(417,1139539913106481325),(418,12765628834750780391450),(419,12148064403),(420,76171477315255875388407976),(421,15705145547),(422,1026919683100868776),(425,940873120095347696467415212124),(428,98967590600782),(429,132503299317935),(430,1540129),(431,463043377573658066971665891359),(434,2842927),(435,132503232192542),(437,9298244509318241452204),(440,129200737411102),(444,12322906976431257542726),(447,14020088512500852293692),(450,13577366650333038239821),(454,9335137996364001443984),(458,8892357580805304238225),(459,9298249016208954138736),(460,1458311),(464,96218408689806),(465,11693362450278240549527602805174978317298167963677),(466,41210976791868634513529854887306068015),(467,1522279351851835410),(470,9298280541963685331113),(475,12483674158),(478,626470506071623299811903905949),(479,65289816484907333759189128),(481,2596448046424512636448182318333984),(482,4464634545523806371902),(484,85765866643483),(488,139104932790453),(490,16174547007),(491,1099011914909556887),(492,121509726724252),(497,86443951765852598009323534),(507,11342708881),(511,136904768397462),(512,16980582641),(514,517289350215702010939158209096960151347247),(515,127008761258150),(516,134156727763131),(517,38689979938525695250350106),(521,111230362982076263191945324),(523,12617752721),(529,1135041810500378803),(530,122408351372412926619615298),(532,1026942225639629000),(536,16913244316),(537,1099011915513651378),(539,76171477324290564715593902),(540,12765628834750780792858),(546,2535581007247682056356713288040480),(549,15705358563),(550,1360025),(551,1026919682966675598),(553,16980074656),(554,16242229475),(555,16242262243),(564,2393611570080613610831851221827631),(565,11745435808),(566,8966180598543021744322),(568,16443154598),(569,108203214755541699263062089),(571,92369715437598),(572,106390195037559124419805257),(573,136904030486741),(575,15200693639618629533776),(576,2596388617443280787467614304813078),(583,13577312604388663763017),(584,136905372663977),(585,2454431560583041301546289728946210),(586,1053945129290055854),(587,626472622208523650349258932396),(588,2535600816102142132265419658395682),(589,76473450479740094625972418),(590,132506990731433),(591,114852675792886372848328764),(592,16711983320),(596,264948488215770193770485899281),(598,1121528812326486185),(599,616566985757421325704538464401),(602,1135041812513890484),(603,1080992019110232232),(604,1458323),(605,1117024664621220008),(609,37783285803524145505853482),(611,1562807901146923050),(612,1026942225236975816),(616,8486529193589360418918),(618,7181434955),(622,12148015261),(623,1116991675178483832),(624,139104932831445),(625,68915929865480263269941394),(626,2271899778577775211286597128749090),(627,1058449279075721355),(628,846779546229465235),(634,9187573055923462799573),(637,10552217703737335218207),(638,8412589094907258699944),(639,1135039063399415980),(640,1080994218401956012),(641,1135037413930541228),(642,2535600817008393585954241739202585),(649,73148498426724169733521542),(651,1121530463741403303),(656,316950433342874379820535889980),(659,97867005124746),(660,316941969865886788396133883930),(662,136905574113449),(663,125356406571176),(664,139103858811049),(666,132506990739625),(667,316946806048821130726639796256),(669,316946806048821128525536034833),(677,73449401725068866288173190),(678,127006881423459),(680,2596388617141344557046824582766609),(682,34458075442046894512341010),(683,1135039063264878779),(685,1121515615032672400),(689,38883083086129659878644872329279299598),(692,103365838463143),(693,1117027414004367540),(694,264946977058585753522872246294),(695,9298276039463032750258),(702,139100771729578),(706,264948488215860274008162443278),(707,1532051),(709,103365838373009),(713,12765561280206010277917),(725,98832305488410670100766730),(732,237503102500926),(739,14351864145614343323654),(740,102816485335207),(741,14499438098204019736582),(742,14647012050793696149510),(743,139104597409979),(744,14942159955973048975366),(745,15089733908562725388294),(746,16979976365),(747,3481969),(748,10588710347877613092878),(749,3547451),(750,96768768712846),(752,3318029),(753,3350797),(754,3481873),(755,3514641),(756,3547409),(758,9335169524304802873450),(759,38689980141187678482087983),(760,3547421),(761,3383583),(765,316948316283600786352102391825),(766,14564352178),(767,14499591230488700059682),(768,14647165183078376472610),(769,1121529913046163637),(770,111225898334040836526579789),(771,36574359911843674748076064),(772,846779546028261515),(774,227808473021303582470382632986),(775,1860037229746405402),(776,3350827),(777,3383599),(779,3481903),(781,2596428235151315378489095767769102),(782,63145469524914422804438884659992690768),(783,34458075586179676921987090),(784,38689980096169275803811872),(785,103366643761299),(786,138555110088899),(787,136905506881717),(788,153522700935622380045549748238),(791,309520979607639614095909937181),(792,86441553689108172293513230),(793,3350845),(794,3187043),(795,80273610948638),(796,702614870398582801),(797,2028448957264014187361744988487686),(798,16308986022),(799,14942313105852063088706),(800,1035908187906162790),(801,11585406492707991666714),(802,37783285731457754166968352),(804,911200341589544647159532093488),(805,1089970077414260850),(806,1080944184179867760),(807,3187019),(808,9298240006267967611082),(809,34156139337730741036646417),(810,3481935),(811,3514703),(813,3187027),(815,702641815480746012),(816,13356005721448725102634),(817,132507057856700),(818,15975632503058324643854),(820,3514715),(822,1116972981198831736),(827,98967590600800),(828,36574359911841475724820512),(830,136355885326525),(831,13577871061738244931632),(832,15975650517456834125838),(833,12617900201),(834,1080992019110232231),(835,86441110967250403264249873),(836,35667481079691966308540478),(837,85768014356507),(838,132506990542993),(840,127006613569711),(841,6862891406993494630427),(842,3416427),(843,76473302896780304889372851),(844,914334090999971996),(849,1121521666105114818),(850,94905289007684416478355482),(852,2535581007247054731934273276076046),(853,225322920576877649162462814222),(854,564555065922452710034360025104),(855,1035926881885814886),(858,16980025504),(859,225322920576877649162462814225),(860,4908922523547625601238539262361647),(861,2292152473388468837628504520777750),(863,136905372786904),(864,114912589840528),(865,103365704155281),(866,316941969755165780562046828561),(868,873796744135131270),(869,37783285731457754703839264),(870,139104060407995),(871,299615645461932312132019552281),(872,309521584218222466937884713040),(874,1000289707586574404255930925073),(875,100957333674368742474727496),(879,198094285153421644000561152017),(880,15503581334),(881,1909594969401598011),(882,1458329),(883,233105055989822),(884,316941969755170293510140329998),(885,2842959),(889,10588710354475488264218),(892,94905288935628472513347613),(906,684627416971264024),(915,4722897940614983598106),(923,10551947470165694996494),(926,1085489020191482032),(937,72544293951494368339001514),(953,70730573005026066074796200),(954,116560246309013),(956,851276548451680422),(957,6936818042713121456274),(959,80273610948686),(961,80273610948698),(963,80273610948704),(964,69292378558581835830669461811630661663),(965,133605831188693),(966,15906332845),(968,279798327893830694733579763729),(969,9298244509318241714380),(971,264937908971150433195214979086),(973,1135006073687965820),(974,68915413320611904489668742),(975,130306960687260),(976,1139544860371943580),(980,6862837375892594237487),(982,1876088),(1007,1139540460714762419),(1068,783705507583754289),(1069,13429788191944845393964),(1070,12147990681),(1071,1026942225639678146),(1072,13208413749512468447302),(1073,3383655),(1074,1117019159009239136),(1075,1117019161626460249),(1076,1117024659184681049),(1077,783720353071489158),(1078,3449209),(1079,1094503917638443206),(1080,1026940025743884441),(1081,134702322532448),(1082,13872496542763753201752),(1083,38690238400125353480118301),(1084,23878056036510077672480790),(1085,227057742037054),(1086,11342651537),(1087,16174768301),(1088,1121530463741403286),(1089,38689980096169276340682784),(1090,516143),(1091,130307631472813),(1092,3383611),(1093,1359895),(1094,8855473062466563088465),(1095,708129207821295753414693871633),(1096,126455783997608),(1097,91276814245717717129936913),(1098,13577366650333239574576),(1099,10551816854781384974350),(1100,202868486225982),(1101,38689980168233466911506480),(1102,3547423),(1103,103366643630123),(1104,18883777949271589617180642782630407532566314633088207333982242),(1105,76171514199763212905578665),(1106,11745304711),(1107,76171182131347188388020378),(1108,133603280773290),(1109,1080949679992873053),(1110,235304079245374),(1111,157788509487166),(1112,702630267856855070),(1113,1458199),(1114,15839617219),(1115,9298280542512233480372),(1116,1134992876326101023),(1117,91277847263391892245962766),(1118,91280762353385084899541006),(1119,8965991420966902775942),(1120,139104933011688),(1121,190773858320446),(1122,14020088508102268911676),(1123,11179006149439151882254),(1124,139104596893867),(1125,837768498281513018),(1126,127558852821167),(1127,16712007833),(1128,1139547611231568050),(1129,264946673646399610962649014289),(1130,37783101309053563100954672),(1131,11946811527),(1132,3514721),(1133,16174620832),(1134,106389936675052951844421657),(1135,10589007612394074669088),(1136,1139531665762648237),(1137,3383643),(1138,2892123),(1139,129207784546474),(1140,3416379),(1141,2580767),(1142,3121499),(1143,16309305491),(1144,1135009372759654556),(1145,79170139185167),(1146,230906032734270),(1147,68915929897006010752950418),(1148,16980418716),(1149,9664061455),(1150,106390084321065885076029457),(1151,3547439),(1152,792729753295634571),(1153,103365838479520),(1154,139099966382240),(1155,3416445),(1156,3514655),(1157,16712106137),(1158,1121529912374952103),(1159,111225898279992691517685777),(1160,1040456870933176495),(1161,1135006074023149614),(1162,14315123807345938333762),(1163,16980418748),(1164,139104933011672),(1165,12550815917),(1166,103366643826827),(1167,1062978718233223343),(1168,16174776495),(1169,1094504467595583658),(1170,132506654728334),(1171,3383631),(1172,2892111),(1173,316948316283600794598506749974),(1174,3416411),(1175,316948317316753594907674402878),(1176,2028466290842674116885172300431366),(1177,16644055165),(1178,16644055070),(1179,16644055153),(1180,12987016787981905813536),(1181,132503769030816),(1182,127558852591791),(1183,12685058214),(1184,96216999378987),(1185,12483674175),(1186,1139543212648169648),(1187,16308936854),(1188,15503745190),(1189,783706608773414958),(1190,1089999759597133854),(1191,1053905541636317280),(1192,34156139369260889183813712),(1193,85768349671451),(1194,16309330130),(1195,14508844000472858901004302),(1196,74962293209726508034556072),(1197,11745435790),(1198,38689979938510300208349198),(1199,16644964481),(1200,104576031414278396255363103),(1201,12550840490),(1202,2040037),(1203,129206173704365),(1204,132505715417264),(1205,1310781),(1206,16912711773),(1207,129206173802669),(1208,623997044361407791260415451303),(1209,3383659),(1210,34155733468823776722681870),(1211,9298276039463033012434),(1212,3449203),(1213,74962293209725405033259178),(1214,102265051004955),(1215,1080966175620202523),(1216,111230362855942487269834800),(1217,86441553765684210439553055),(1218,1121530463741853863),(1219,1026923531391606929),(1220,96218677100679),(1221,9297996781648163995804),(1222,1135039609732145308),(1223,9150422825756194070571),(1224,129207784136843),(1225,1085497266260017296),(1226,37783212016548400826384464),(1227,134705007132828),(1228,111225898279992692725645329),(1229,1139544862318485724),(1230,109411771653779054783848495),(1231,1139531664621740211),(1232,79171280035855),(1233,3481963),(1234,103915594293390),(1235,1089973376486072489),(1236,139100838338669),(1237,139104597278907),(1238,2535581007851665260734022372622370),(1239,15975159623998677336106),(1240,139100771664026),(1241,132503768924305),(1242,131951059804241),(1243,106390195055573522660458525),(1244,874060931337305936670510252112),(1245,1228851),(1246,15827882929327587393568),(1247,3449191),(1248,11179006164283834056730),(1249,16980025520),(1250,74962293209726508034818248),(1251,12322934001327489499150),(1252,1134986279256858705),(1253,1121528813870096557),(1254,136903694622889),(1255,1058442130840731787),(1256,133603213492374),(1257,623968932629694590044330246176),(1258,1417376),(1259,102815948423322),(1260,13577312604388730871887),(1261,12550774938),(1262,133605830910069),(1263,1089968428347703312),(1264,2596388617141344480469136363986966),(1265,139104060137565),(1266,995398333932773533),(1267,133605831098555),(1268,12147933331),(1269,2842911),(1270,11621728007208181121038),(1271,1026919682966675591),(1272,118760544583763),(1273,8929034876926873976946),(1274,153522700935586343001455280142),(1275,68915929865480813361356946),(1276,70729134154481968390389898),(1277,10551947470165694996502),(1278,12617752729),(1279,1135041811104358579),(1280,104576031414278396255133725),(1281,76171219020335037466517712),(1282,316948316726322658964605755414),(1283,702640713217220636),(1284,131950053400672),(1285,10551803340134145040406),(1286,106390195055573522660458513),(1287,316941969902793790644325449754),(1288,134156727894203),(1289,16979828889),(1290,38689979938525144890556442),(1291,810743601982406702),(1292,1360007),(1293,8707921674059747000488),(1294,16712098005),(1295,8412526042313250930856),(1296,7158129430351393734795),(1297,1134986277444886544),(1298,134156726722611),(1299,132506655146153),(1300,1035925232752582790),(1301,38689979938510300208381974),(1302,138544975421470),(1303,132506990485680),(1304,228707009478718),(1305,98967590600734),(1306,623997044324487282064988283088),(1307,4868357707967025932251640577253408),(1309,38690238445175095931142206),(1310,9150666051479267508390),(1311,95667646185518),(1312,12550643865),(1313,9335169527061367193780),(1314,16174776489),(1317,8744810635517526139046),(1319,1094503917638443174),(1320,873789597309591690),(1321,12765628834750780817487),(1322,623997044361407791260415459495),(1323,1134992874514653275),(1324,106664440488102),(1325,13208413754460270772294),(1327,16174547089),(1328,6420169582762187407393),(1329,9150287705671201398812),(1331,136904701575337),(1332,136905506963637),(1333,1116976276981891161),(1336,12685058198),(1337,94904034426425421198606367),(1338,972892979441352839),(1339,14020628948305098539068),(1341,136905506832565),(1343,12765561280205473407007),(1346,2596388617443280864051897781444625),(1347,940907275312159028905834676284),(1348,38689205310393034637303825),(1352,837755298839748666),(1353,1860030631871332366),(1354,1139543212648366256),(1355,1540145),(1356,129207986045132),(1357,846779545893945483),(1358,2271899778577775247328590166507564),(1359,1053911039865626654),(1360,1139547611231781052),(1361,9297942706013082640430),(1362,15772459234),(1363,1080959579356135568),(1364,37783285803524145908678718),(1365,12550840480),(1366,599232499111751435999570624679),(1367,12765709898993713274909),(1368,1139543212648267957),(1369,9335151511563211866284),(1371,16175112368),(1373,74962293209725405033259175),(1375,76473265980763713637466300),(1376,127005405601958),(1377,117112015749264),(1379,130303873360038),(1381,111225898316026438285582384),(1382,134705611301043),(1383,16980074672),(1385,129205301256267),(1386,15503532182),(1387,1139544862318485692),(1388,13355929156955920621615),(1389,62127843434526),(1391,1094503917571219657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314445 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x38620e80e10c61 0x41e19b81070535 0xb9c3ea892f0fc1 0x28e620a84408fc3) (w 0x18c2332c66504e9 0x30c3324a47913a 0x282a332c95d0b72 0x292612c823b1166)) (q (w 0x752526c23b0e4d 0x116c2c04a5d8306 0x6a42c84a6588be 0x9cc138839901b2) (w 0x29be484863094db 0xbae17882eb0905 0x10d61f484351301 0xd4420849818d66))) (q (q (w 0x10645188621125a 0x29e6187889086a3 0xa4e007830f0525 0x2a6a083c34d020d) (w 0x26f430c42b98572 0x2400986ac937b 0x29f6131834c8d5b 0x2a0651786c10a39)) (q (w 0x2386165842b11c1 0x164448c819f03a9 0x138e1a684e29507 0x21220f6c15d03d9) (w 0x91c372498f931e 0x24741cc815a9517 0xc7c0ff4a8d852a 0x108c2c7431f8506)))) (q (q (q (w 0x8601081a8951f 0x6a639f833f0e8d 0x11e23efc7df1485 0x136c3ff4479870e) (w 0x4c32f4a9b8ffa 0x1d9a32fc00f0012 0x193255ac76f0ae6 0x2ae600780090026)) (q (w 0x10a55ecacd1309 0x5e2562c4cf03c2 0x5e6178801105da 0x2b1426683630b61) (w 0x12cc1844ac9810e 0x2b762ae858c95a3 0x2802539c1a714e5 0x131c53f4a01883a))) (q (q (w 0x23b42ce44c7834e 0x2b8e21c876895c3 0x4b2011c2c50045 0x2b9e09c8ae581d2) (w 0xb840f382311195 0x2ba60a4885d13fa 0x280409c8a470cd5 0x21142008848948f)) (q (w 0x3ac3c84aeb9096 0x223c3824aed867e 0x1bea577c7c70ed2 0x2b9a578c75d111e) (w 0x1ff43b4874700f6 0x4e41f14ae78f8e 0x1fcc3af874100f6 0xb0410d4af38f7e))))) (q (q (q (q (w 0x237c3184af5858a 0x4fc3774af7883a 0xb0426f4af98272 0xb045594afb858a) (w 0xd340e34afd82de 0x1daa57fc233045a 0x7f409681c38386 0x1a92580c8ff113a)) (q (w 0x215c3a6876f01d2 0x18c45794b038f9a 0x17142df8850960b 0x22e645c8770960f) (w 0x2c263e481a71089 0x1c1438686a90e0d 0x1cdc3b84b0b8dee 0xe6c3c94b0d8f9e))) (q (q (w 0x1e4e180830508c6 0x22521a4c34d0691 0x1cc3544b0f8d66 0x2c463fa86ff05ee) (w 0x1d12589c8f90699 0x32451984e301d2 0xa1c141823b04e6 0x1ec51944e382ea)) (q (w 0x138c315861703f6 0xd6415b88cb034e 0xb1414e86b51426 0x138e170821305ba) (w 0x138c315c19b0899 0x2bdc4074b1585c2 0x1c143a385c30716 0x2c5e3fe88490ed2)))) (q (q (q (w 0xefe06683bf0dc9 0x6741c682ff12d2 0x2c540a681d5033e 0xb042978a130036) (w 0xe3655b82db058a 0x93c0cf819d0181 0xe3406686e504ea 0xb042978a13029a)) (q (w 0x2c5455b82db058a 0x185c45e40c18036 0xe3600d86e70cca 0xf1c1e08a7502cd) (w 0xd2c217805f05f6 0x16bc2d6836d00d6 0x42413a824504c6 0x1b9458980cd0dca))) (q (q (w 0xb5c1168233038a 0x5340428a130182 0x24e202fc01b162a 0x1b142eb866f086a) (w 0x85407485f90be6 0x1d1c5738b170b8a 0x1ff442287690e0a 0x26ba035c8fb0f8e)) (q (w 0x110c0a1867b034e 0x2940a38252810b 0x2141f480e3077e 0x14bc0c1819d0896) (w 0x1b9447c82750476 0x17c03589b5019a 0x284c58a8133029a 0xb04162829d0036)))))) (q (q (q (q (q (w 0x25fc4fa876a814b 0x2942e287c91612 0x53402f88fb053a 0x6c5098b150266) (w 0x5ac0b78238814b 0x42651c85b08183 0x8e430c81e911b2 0x9d40bb819b03fa)) (q (w 0x26d447d8133019a 0x6c58a814d00be 0x50e05282db0426 0x1dac0e2c8c71175) (w 0x50c2e287c912fe 0x1ac05282db0426 0x4cc0a688fb00be 0x17e00d8a13162a))) (q (q (w 0x962035c14d14bd 0x1d1c5738b17084e 0x38a052c8fb1096 0x3341fe82750042) (w 0x28bc1cd83030eea 0x14bc0f5851d0a36 0x2adc53683ad04be 0x1ac170814905b6)) (q (w 0xfa41df402180be 0xe6c01b80850606 0x147451780410702 0xb340b481eb12b2) (w 0x84372823b04be 0x4cc55b805f014a 0xb8416d829d0292 0xa0a010c01b00d6)))) (q (q (q (w 0x69c074823b13da 0x1f3c3a7877114da 0x170c2df81b915d6 0x52414e88fb0042) (w 0x6c17082db0266 0x86035850700be 0xde57c86390de1 0x14bc16b80cd01b9)) (q (w 0x8b402f806b0f26 0x292020c0210466 0x1f1c42587470546 0x29b4131890a810b) (w 0x15c435c87ca814b 0x7f430a88e91606 0x2a2c13a83a502ee 0x2141c680a5019a))) (q (q (w 0x29600d88fb0266 0x22ec074823b1381 0x1d3c3b88a6d034e 0x16fc0dc8aeb0f9e) (w 0xb7447d80a50b86 0x1e4c297885d0082 0x84109822d0466 0x17c00d850700d6)) (q (w 0xb3c1c48b0e8043 0xadc3cd81a7105e 0x2174574852f06b2 0xb740f3829d07ee) (w 0x1060a682e10426 0x1da43a3813910f1 0x1ec3ab40a58ffa 0x22543b840dd8f7a))))) (q (q (q (q (w 0x25f44bf81250712 0x1acc30a88e9050e 0x3740d382cf03f2 0x25fc1c4889481c7) (w 0x4c43ab412592fa 0x1a9c45c81250f2e 0x7f430c86131212 0x1ec3b840e381c6)) (q (w 0x23a4143897d024a 0xb3c0fc86b30c2a 0x1e5a0a1c0dd034e 0x1d5c3b886a7024a) (w 0x50c0fe89570c26 0x29c406180a501c6 0x104166893f02ee 0xb8414e81e70426))) (q (q (w 0x17c00d814d05ba 0x1aa43b540418042 0x2a9a052c7570ee2 0x38e0a482e10c56) (w 0x17d447481a7063d 0x18a20a1c5f90c2e 0x1ea43e441f9834e 0x9d411d817703f2)) (q (w 0x94e47d80cd04e6 0x184c3e782510f91 0x8ec0bb81fd03f2 0x94c066827304ea) (w 0x1d3a128c8fb136a 0x23c0968125021e 0x184c2f389090d4e 0x9d40bb81fd0c32)))) (q (q (q (w 0x84c58580a5019a 0x214128829d05b6 0x26d407188fb006e 0x17c0108b070082) (w 0x90c0e340218036 0x2b3c48b822d15fe 0x67c22640418566 0xdac156852f00bf)) (q (w 0x1ac3c9801d05b6 0xc3c24a852e810b 0x1e4c042822d0466 0x216010806b0082) (w 0x10543ae89390ed5 0x236407386cd025a 0x18644ed81e91212 0x5dc0cd81fd061e))) (q (q (w 0x23ec066827304ea 0xb741098133029a 0x6c1598acf122e 0x2352052c0850042) (w 0x1d1441784270712 0x14bc3cd82b706b2 0xb8414e82af0426 0x5341fb8aab05ba)) (q (w 0x15d441d40e39482 0x43e41588470396 0x15d40e580e11019 0x85438487010dde) (w 0x9340878037146e 0x85437d410f84e6 0x43e47d810f0ffe 0x2364092c96d0881))))))) (q (q (q (q (q (q (w 0x5dc08781fd0c32 0xb44e980cd04ea 0x26d4583801d05b6 0x2904071803711f6) (w 0x4b44588770821f 0x242446c80e70882 0x7f411c861913b6 0x33413a81770336)) (q (w 0x23ec01b810f0426 0x29458380e3136a 0x6c0108a41010a 0xa7454b88ba8043) (w 0x2162fc81430c2e 0x1d0c3b080e90d0d 0x1d82052c1330292 0x19dc42e874301d2))) (q (q (w 0x79c10982330f2e 0x29416e82e1053a 0x1ac37f8073010a 0xab402f867681c7) (w 0x17e00e82db06d6 0x8b411987730ced 0x38c3e0804100be 0x10640e88190036)) (q (w 0x1bfc47d81430149 0xb8416d814d053a 0x1494410405f8fea 0x2b64202859f0b72) (w 0x136c2de869d0dba 0xa7412f8825059e 0x8ac16e867709c6 0x84c0d3814d07ee)))) (q (q (q (w 0x38e40e87c100be 0xb7447480e90c85 0x284c05286150e86 0x1d8441280851176) (w 0x38c37f8b1100e6 0x1f040d3805f0426 0x1fd4020881f103a 0x235202fc0210036)) (q (w 0xa7417b885912da 0xb8416d8825029a 0x19da052ca41159e 0x5341fb822b1556) (w 0x4dc576880681c7 0x1d8405280e30dfe 0x207c02f8a410e86 0x843fa881d0082))) (q (q (w 0xf5444280308043 0x1064a182dd0566 0x1bd403885850f49 0x1e9c3d187af0e72) (w 0x1040a68027110a 0x8601089431482 0x282a020c4651589 0x2a044b7405f8272)) (q (w 0x85448740a589de 0x2a441f1873481c7 0x18844848af3083a 0x2c1439d410f915a) (w 0x22aa128c3e30287 0x19bc22084150c92 0x94e2fc85f30bae 0x5c07483390f21))))) (q (q (q (q (w 0x3c32f84d70c9a 0x119419b80090026 0xd64519821b0086 0xd8c4cb40179196) (w 0x4fc37d42d78b5a 0x86c55281068607 0x2adc052852e820f 0x86c020834c814b)) (q (w 0x97c05281e70083 0xc7e09b8742814b 0x8403580a50dc9 0x1b9412f804080d7) (w 0x1fa020c02103ce 0x1dc43b5837b1252 0x1fe0a689b50eba 0x23a41bd82850f79))) (q (q (w 0x4b458085f50cb2 0x2a4c4be40a591f6 0x1fc22080a50cde 0x52409989b5160e) (w 0x1e4203fc14d11f6 0x1d8440f86ff12a6 0xce44b6807f0fea 0x5dc00b896f058a)) (q (w 0x1b9413a823b04be 0x4cc0a4814d019a 0xa74035804105c2 0x5e0108943076e) (w 0x13ac47c8a7d0b59 0x2c1437c87568083 0x2c342df8441140e 0x23a448488d915e6)))) (q (q (q (w 0x7f447d86150c32 0x1bcc1f1406b91f6 0x254c41287430546 0x25b403587c10ec2) (w 0x8b4020406b91f6 0x259c16b85b08083 0x1ac020823903d2 0x1b9413a823b02ee)) (q (w 0x844a183b7019a 0xb740a6813313fa 0x5e00b82db0426 0x10615682af020d) (w 0x41c0db869912cd 0x10416d86e50486 0x5e01080171482 0x1d9c3b78573021d))) (q (q (w 0x1bbc57b86fc8083 0x1d2457b881080d7 0xf8c548844080ff 0x186448488d915e6) (w 0x1ac03f821503fa 0x257c47d89b50082 0x1ae42c832a8083 0x207c37f88071036)) (q (w 0x1043fa87c10ec2 0x5241668a9512be 0x67c17088cf0266 0x9d456a81770336) (w 0x5a40b58021019a 0x250c1db801710fa 0x10431582da8083 0xbfc1df4041802e)))))) (q (q (q (q (q (w 0x147c17688710d82 0xa2c11e84d711ce 0x67422a8acf05b6 0x2b54126819b033e) (w 0x5a406686e504ea 0x104520887d02da 0x2aca00bc021002e 0x14ba010c16f0ac2)) (q (w 0x2922020c2c50582 0x1f2403fc03d0546 0x1e3c41687e50e92 0x1f5403f40a590a2) (w 0x1d0440b88090f02 0x8b416d407f8f7e 0x1c644c18710820f 0x1e0a087c71f0e42))) (q (q (w 0x4e009800f0012 0x60c25588c103a9 0x20544f0874c833b 0xb5e56a8040836f) (w 0xbd41da80610221 0xc2ef865d074e 0x149a001c0750b9a 0x53c4c38297123a)) (q (w 0x1c3a030c2db05ba 0x1cd2088c13d0272 0x44608887110282 0xb7416d8237029d) (w 0xcde48b852e85eb 0x200a1a5c82f1571 0x29aa1c6c71f07e6 0xe3403d838915ee)))) (q (q (q (w 0xa1d2ca6310d2 0x22742f88631111e 0x31c21f8a0f0cf6 0x278420e83a3018a) (w 0x25f41ac87f3039a 0x1df43e8873f1006 0xe44287bd0fee 0x2274579833f15cd)) (q (w 0xe244ba84430cf6 0x942062c885146e 0xc38f41cd910a 0x251a001c1f1002e) (w 0xe8c4f088010186 0x1f4439f88030fe6 0x10fa128c7f70efa 0x94c33783891156))) (q (q (w 0x94403d81cd0be6 0x8c429783a5110a 0x1840a782130456 0x5c17a82dd05b6) (w 0x94647c888503e2 0x30c2b982d70ff5 0x1fcc4f0841d1106 0x94e47c873f1006)) (q (w 0x75422583e10a7d 0x169c0cf84a704ea 0x8cc28e851f128a 0x110c1c083891156) (w 0x7342f9866f087e 0xacc442825300f6 0x23e412880410582 0x17b41f9872a839b))))) (q (q (q (q (w 0x21a4119851d128a 0x38457b83810712 0x298c1c68a6b00f6 0x5c1288041039a) (w 0x38647c888503e2 0x16bc2d683f50f3d 0x8c429785670b1e 0xb7416d814f0456)) (q (w 0x15d439341cd91f2 0x1ef44be87fb1002 0x94403d80c484a3 0x23042d38acd1592) (w 0x9d411d819f130a 0x6741f483db04e6 0xacc16080411506 0x38420081cd053a))) (q (q (w 0x3160f8801711f2 0x15843b685711105 0x13642d885ad082a 0x110c33a85d70a1e) (w 0x38600b871107e6 0x28cc07081cd0edd 0x84c56d822b0462 0xb7416d876b029e)) (q (w 0x2b8a070c01705ea 0x220c337837111c6 0x1d7c20e80f3087e 0x1d5c388876f07e6) (w 0x1d7439a80e1005a 0x7c400b80c5110a 0x9460cf82d8839b 0x19bc07d876d1182)))) (q (q (q (w 0xfa43b383890886 0x1004541819d0ed6 0xb41608041039a 0x3143b2875d01c2) (w 0x5c08881f1110a 0x52c361404183e2 0x1f244c18810818b 0x4e405801281c3)) (q (w 0x31427c822d1325 0x1f32062c2c711c2 0x43c4c181cd87e6 0x16c2129ca6b071a) (w 0x7a44ed82d78232 0xb6c16e89170a5e 0x225c0fe43a3858e 0x4221d2c8ff113a))) (q (q (w 0xb1c06281e9136a 0x4261638336818b 0x224422b83e50905 0x1454131856104e6) (w 0xcde2d885af1562 0xe2c38583f30dd9 0xe9e21f8441071a 0x4241d38415066d)) (q (w 0x7c400b82390802 0xb740a5867b018a 0x21a2084c2c705b6 0x10542c885b10cfe) (w 0x26d4221844107d2 0x1acc08482330342 0x84c47d83a50cf6 0x5c16e82db0296)))))))) (q (q (q (q (q (q (q (w 0x104163888503e2 0x42602082c706ba 0x19bc47f89270659 0xe8c0f480c50cf6) (w 0xb740a587650a5e 0x31616382db0426 0x1d9c1f9848d0a75 0xf942c884870ede)) (q (w 0x68419bc27507b6 0xd9c3b580c50336 0xb6c10980170e22 0xb1c16e814b0de2) (w 0x18c2f08162818b 0x1240e9819306ae 0x7ec048808f06f6 0x23fc2f4892703fa))) (q (q (w 0xfcc221867b0cde 0x95406084010ede 0x23ec378838b018a 0xb7416d814b0426) (w 0x104163810d110a 0x1d440f880170e22 0xd74084875d0ec6 0x16c2020c041058e)) (q (w 0x1c043564049846a 0xaa40f280648123 0x1ccc1f9885680cb 0x1dbc1b88ae6818b) (w 0x1a2c4c184390213 0x19bc471867b113a 0x1d5c06e81428327 0x64c001875c8287)))) (q (q (q (w 0x10fc33d889d0286 0x50a001c96d1106 0x64e33d8193113a 0x1b7444e82530211) (w 0xa8c43b85a3067e 0x1c62084c38d14c6 0x1a3443441cd839a 0x110449c84d90702)) (q (w 0xe340c98109074e 0x4260f88017039a 0xee40d28a9d0b45 0xe24172833f08be) (w 0x148420586d30646 0x21ec310831706a2 0x73434582a30212 0x5c53180c5071a))) (q (q (w 0x2bca084c96d03e2 0x10fc0d2c67b113a 0x7c400b8a6b12da 0x22f41b88aee83a7) (w 0x23cc43d83a50ede 0x227447f866f03e2 0x2bc43de42358cf6 0x8d633d889d046a)) (q (w 0x110c21f841b1391 0xe9a154c23504a7 0xaa406282350836 0x163a11ac1f1002e) (w 0x8e427685470d46 0x13640f48aef0b3a 0x1d6c3ab832d1176 0x23ec586841b074a))))) (q (q (q (q (w 0x84c11a896503e2 0x249c33d889d11fe 0xaa633889070cde 0x25941168a7d0229) (w 0x260208ac58f0b22 0x106c5168851074a 0xfa408a89b50882 0xb9610988fb04a6)) (q (w 0x29a412384511121 0x8d415482e4862f 0xe943af42a98426 0x84c33d88fb06af) (w 0x1fcc1c586fc8747 0x110c16e814b076b 0x4cc0f8801714d6 0x45440843b985ba))) (q (q (w 0x110c220843507d2 0x84c1ab83b50d66 0xe8c1dc835791f6 0xb74099814b0552) (w 0x22c449c42a985b6 0xe8e3b8875d0ed6 0x1f241a580b30e91 0x24e42fa885112fe)) (q (w 0xee64b68af30fe6 0xee203fc96d00fd 0x9644fd43b9834a 0x37439f88050546) (w 0x295c1d1895710f2 0x9c413981770186 0x12842c7852f04c6 0x295c21f83e90212)))) (q (q (q (w 0x20143be803e81bb 0x19ec44e89830e7e 0x1cd40598a32807f 0x103c173803f0ee2) (w 0x295c08781430d16 0x238c33d889d0ce2 0x8ac1dc80dd0cde 0xaa417a814f0116)) (q (w 0xb7416d81330426 0x29aa01fc1f1002e 0x5c1f48591046a 0x26d4221408b83e2) (w 0xcb426c86528167 0x23ec1d286f10ed6 0x249c06ec8ff03e2 0x22c059867b0cde))) (q (q (w 0x84c11882330342 0xfc16e82db0266 0xfa408a8a6a807f 0x29aa045c3b50886) (w 0x5c04580b306ae 0x25b421f408b83e2 0x18208ac2dd0296 0x4541f48a6b0942)) (q (w 0x7c400b808b0296 0x22e16d82dd007e 0x4561d3841b0189 0x7c400b825305ca) (w 0x1fe449c882e8553 0x52c11b8a5700c2 0x7c400b808b0552 0x22e16d82dd007e)))))) (q (q (q (q (q (w 0x18208ac11504a5 0x18616e814b002e 0x1d943fc807b0749 0xb6c10981f100c2) (w 0xaa6340896280c3 0xb9610983a506cd 0x1d6c0bb8a1902b9 0xe940fe824b020a)) (q (w 0xb9411c891b13b6 0x18447d814f0552 0xb7447f81f1002e 0x1d7a030c2db0426) (w 0x2002154c0e7025a 0x1fca172c803023e 0x19ea17ac12d00f6 0x18601f808b00c2))) (q (q (w 0x22740fd82a9113d 0x29ac221867b11fe 0x1daa045c1f1002e 0xe9438886f1066e) (w 0x26d404581150cf6 0x5940f8801711f6 0x8cc0cd81a10c7a 0x5ac16d82130462)) (q (w 0xfe1ae803f00c2 0x9cc030c3db0b1d 0xaa612f82670117 0x1dc41d188b10309) (w 0x79c16181a500fe 0x174a03fc03f03d6 0xa403a80770136 0xfb439b803d00be)))) (q (q (q (w 0x1f443de873f04b2 0x20143fb871f0efa 0xe8c0528939071e 0x11041c083230a3a) (w 0x295c0f88017087e 0xce44b78ae680bf 0x1a2c1438411034e 0x22742ed88e30286)) (q (w 0x295c02f867b0cde 0xb0c0f381eb00fe 0xa744b282a90a5e 0x42421f405f807e) (w 0x21ea03ac1d314ae 0x50c4fd875d0326 0x19bc0e9889d14ae 0x9cc06180750cf6))) (q (q (w 0x1d601f82bf04be 0xadc04287370025 0xd64232807b158a 0x14bc519821b1196) (w 0x424001407783e2 0x1d403b82c303a6 0x20c2001c03f00be 0x284421383f3022e)) (q (w 0x86c23387450f5a 0xabc297879b054a 0x5c00182ad0562 0xe01f829d03e2) (w 0x2c4161813d0549 0x5c0018111057e 0x12b2001c03f03e2 0x52c170405f8466))))) (q (q (q (q (w 0xe0402f40758462 0x203a03bc4430166 0x1a8c0d181a711ce 0x14e43df87d70506) (w 0x8ec2c8858d02ca 0x30c13a8273033e 0x5b40b5829d025e 0x1fe03a88fb0562)) (q (w 0x1d6c45181c301b9 0x22742ed892700fe 0x5a403b867b0cde 0x1d401f82b102da) (w 0x38c40840778006 0x1fe2eb87f30dfa 0x1fc2fc812f0ebd 0x67c25882750186))) (q (q (w 0x1dc1f485910916 0x1de001807511f6 0x1fe2c782510b19 0x2274483849f1619) (w 0xcaa04dc67b0ce2 0x20144288843042a 0x106c5168a230f9e 0x164425889b50882)) (q (w 0x26c12983e914ce 0x23ec03b807f0a8e 0xac4001829d00ea 0x60c4454077807e) (w 0x15cc44e880d025e 0xe2c50686790cf6 0x1d7c40a88170dfa 0x7c400b8a6b0fe6)))) (q (q (q (w 0xc03a88fb00ee 0x1f3407b821e814b 0x1cdc06387770f72 0x2ce22f812f025a) (w 0x154c19f833b09c9 0x1dbc10a838b06f6 0x2cc3a886f10eba 0x43c20d85a303b2)) (q (w 0x249c483845f161a 0x19bc338809b113a 0x29411a81150cf6 0x7c400b807711f6) (w 0xfc158818f053a 0x59203bc00300ea 0x5ac0cd81a10c7a 0x72c12689708137))) (q (q (w 0x1aec061827504e6 0x25b43eb88a31022 0xb34016816d0fe6 0xc0b4816b00ee) (w 0x280442540a5807e 0x964496874f100a 0x1cfa059ca570bea 0x4bc095807b01d6)) (q (w 0xa3456688a70166 0x9d413880c30516 0x299c2c8805f033e 0x10fc22083e90702) (w 0x5ac166802d053a 0x1dc52b803f02d2 0x17e00180a500fe 0x2014059c07b0c61))))))) (q (q (q (q (q (q (w 0x241c2d080dd8e9e 0x17c33d8671113a 0x29452b807f0a8e 0x1dc166802d053a) (w 0xfc001816902d6 0x3141c08a8680bf 0x241c337843f0882 0xd7a03fc5f50be6)) (q (w 0xdfc0738813049a 0x20543f9881705ea 0x6dc4f081dc814b 0x67c13a863d0186) (w 0x16842d184d90a6a 0x25b421f8671120e 0x19c448380a501ba 0x5ac166802d087e))) (q (q (w 0xc119807f02d2 0xa7402f807712da 0x38e0f88017007e 0x29ac1c680b314c5) (w 0x5c119807f01c6 0xb34016829d03e2 0xfc001816902d6 0x1fe03b896d00be)) (q (w 0xe34059c38910d1 0x2aa071c43f0882 0x1cfc17280eb049a 0x9cc12681dc81ef) (w 0x4bc31880c30e9a 0x3742d080f700f6 0x236444e8907014a 0x1fc071867b0ce2)))) (q (q (q (w 0xa740f8801712da 0x5ac03b82cd005a 0x17c01f800302d2 0x4fc0a28710807f) (w 0x1bc409e86ec80bf 0x44403a805f80be 0x7c400b8003007e 0xfe23e81648007)) (q (w 0x168a03bc93f03a9 0xa03fc8051536 0xd32001c041110a 0x52c4ea40418f5a) (w 0xb0c15f8012814b 0x1d44c540dd85ba 0x426163841681ef 0x8a0a1c3bb01bd))) (q (q (w 0x13ac021402382de 0x5ac52e8454830b 0x205c5358a0c8327 0x4561d381151446) (w 0x1e720d2cb0d102d 0x2940a582dd057e 0x70e1b4842c836f 0x74e3e285730f99)) (q (w 0x57e06780d102bd 0x20fa0eec2bf05b5 0x1c2a10ac5710ae6 0x15d4429421f8ae6) (w 0x9462518164846b 0x22143de8af10fe5 0x215c01e874c84a7 0x1f343f587951066))))) (q (q (q (q (w 0x9660b58a5c807b 0xa0e4b2887f14f1 0x8d610a82351081 0x22da152c2430929) (w 0x59425b82ff0666 0x602154c8910486 0xb1408342e582d6 0xbd635b870a820f)) (q (w 0x2462196c2c1133d 0xa0219bc55907ae 0x15644c24281858a 0x22440cd82da86af) (w 0x66c187435f84e2 0x245c567827304ea 0x165c23f43a38566 0x12341e2868910f6))) (q (q (w 0xdaa1d2c3890ae6 0xdae0b48233094e 0x1b1c1c783910285 0x21ec33c8883078a) (w 0x1ab20a1c48d0ae6 0x4fc57c870110ba 0x8e60f48238871f 0x27a21c8c2c305b9)) (q (w 0x99c16d40c98192 0x123444d43a78182 0x2ab40ea43b58ae6 0x136c56543b99122) (w 0xeee38687050e0e 0x2134422839701dd 0x282c4fd874081df 0xefe26d8a3a872f)))) (q (q (q (w 0xf560c181a10909 0x22521ebc7450cbd 0x15cc41343ed911a 0x1016462881087eb) (w 0x24ea205c5731091 0x41415c44178586 0xa1600a82848573 0xa22143c015050d)) (q (w 0x5445d4289802a 0x110e41384d0886b 0x18ba011c4010045 0x5407d445f802a) (w 0x2a605484e881f7 0x2b2a23ec5bd0c09 0x170c23c447f8b82 0xb9620082e488f3))) (q (q (w 0x172242cab712b1 0x15d4234405d88b6 0xf8e00a83e288b7 0x223a234c0150c19) (w 0x1174272449585a6 0x4de09b8aec893f 0x14ea256c0151429 0x5c425744d18b8a)) (q (w 0x138e4b28a54895f 0xef2272c96512e1 0x5458843bd82e2 0x3be2b980ee89d3) (w 0x1872094cab70251 0x299406f45158b86 0x147e00a856281bf 0x2a0a290c5c50a6d)))))) (q (q (q (q (q (w 0x5ac0ce452582d6 0x149e00a8a72833b 0x12ba19acab70669 0xb4c495422f845e) (w 0xb2e16583bc895f 0x1e22042c0150109 0x276c06b43bd8b7e 0x14de17f8ac281af)) (q (w 0x3be42780ef1079 0x1342294c0f30a51 0x51438c453b891a 0x30416d41458dee) (w 0xa122a9c2c10183 0xbbc29f45638bb6 0x20944b6803a8b0b 0xb8201dc8231042))) (q (q (w 0xab432545978456 0xafc26f459f855e 0x5d402084fc8b47 0x25942bb82ad0136) (w 0x6840b2409b83ce 0x136c23f417582d6 0xa54100827089fb 0x17360c48a3c8b83)) (q (w 0x1f1437b853b0f81 0x110a2efc0150f92 0xabc50b444389fa 0x121227ec3b7055a) (w 0x244416e405580aa 0x178611085cd08c2 0xdc37f831f0ec1 0xc6427e82dc863f)))) (q (q (q (w 0x110c15b431991b6 0x84c110821d057e 0x168a221c2e105ba 0xb8416e8221043a) (w 0x168e161890289fb 0x62416f81b313f1 0xa942b745e18bc2 0xa3a2b7c24d0896)) (q (w 0x822147c5490892 0x153c05e444980fa 0x2f648a81630cb6 0x208a0b1c2c30ced) (w 0x28942c9403d807a 0x153e44488e3050a 0xb6a2f3c16b134d 0x1aba2f4c2c3043a))) (q (q (w 0x3a414245ed8b46 0x13a440e46058546 0x88434844e98f82 0x184e00187608c1b) (w 0x185620b84dd0ced 0x54227dc89d09f5 0x17fc2aa860b0002 0x117456c400182aa)) (q (w 0x95c0c8800108b2 0x149c14381ff03ae 0x185c000c1a7086a 0x17d42fc88e90d2a) (w 0x9c1e2415181fa 0x75e3b5876f0ece 0x1f1212bc23b0a4d 0x10d63e687c90a76))))) (q (q (q (q (w 0x116610982250bbd 0x10e222ec5d50699 0x3cc20e893911ca 0x540a889828a4f) (w 0x29433b453b80f6 0x5460a883e28aab 0x170224ac9090929 0x92c47b430f861e)) (q (w 0x62413886910bbf 0x12344cc83ba8bff 0x210c1f6883a8777 0x51421a43bb8776) (w 0x1f1a0a2c6f7039a 0x5f40d943ed82fe 0x182e12784b8886b 0x187614c82bb0525))) (q (q (w 0xa4e30e81b50525 0x18763de8a050fe5 0xa6a1d4c3a90a85 0xde20dec1bd0496) (w 0xf3c09146298dd6 0x8a603e8228879f 0x54c0aa84ad0eed 0x556111843482a7)) (q (w 0x88c21ac17d0415 0xd161a287688447 0x10b2315c75f145a 0x157c1d4462f8f16) (w 0x113c480800e8753 0x118c23285188c73 0x140e281851c8c7b 0x1942321ca970a19)))) (q (q (q (w 0x13263c589770992 0x3b607680f10b8d 0x10e2078caa30f65 0x10e440b45c78c52) (w 0x203a314c84b100a 0x292c28e4405880a 0x16ec2de884e8c93 0x1ec1d083b68ca7)) (q (w 0x1c437e43a180da 0x1da232cca0512ba 0x196e3af875d125e 0x103a30ec6590c39) (w 0x1c4386465981fa 0x2ad432d465d86f6 0x200c2b987fa8cbf 0x27ec4f586588ccb))) (q (q (w 0x19fe29b81c28cf3 0x140e20b82370a05 0x1bea340c5370859 0x1d743fe87f30952) (w 0x4ec3b044a98fea 0x171a02fc05f0e46 0x25041db413b81fa 0x1cdc4c184c500da)) (q (w 0x1e4444e89a30dfe 0x29fc07e866b0cce 0x207426a876109b6 0x171e00a881f100e) (w 0x1a3619f868b08d1 0x11a607982a308d1 0x131421c827f1189 0x21ec4d186690da6))))))))) (q (q (q (q (q (q (q (q (w 0x16f400a86e3115a 0x25ac03f427f89b6 0x2c1c21f8671120e 0x13162df843e80ff) (w 0x26d42eb8a970a1d 0x10fc08e814b0cea 0x10c41f4841500fe 0x1ffc4028a9b160e)) (q (w 0xcc118809680ff 0x1c7c052885d06b2 0x4cc09f813d0df6 0xda4218875d00fe) (w 0xce1e3842d06de 0x1fe40889610ed5 0x52c4da8a971129 0x25e33a85d7023a))) (q (q (w 0x2be00a8a4d015d 0x2a621b7c1a70d19 0xbfc216468d88c2 0x27ac21c469d85fa) (w 0x11441b6862e8d53 0x237c343462f88da 0xdd453f46ad8716 0x191444e892d0e6e)) (q (w 0x191600a85b91462 0x230a35cc3690e79 0x3fc30f46bb8ae6 0xec41f783830c56) (w 0x196c3658621125a 0x1d743b180151462 0x19240a5868087df 0x2c40c482df0d72)))) (q (q (q (w 0xedc113843106d6 0x2ad413e87610006 0x1d84291841507de 0x217402f43ef8ede) (w 0x2c420b89b30692 0x4cc3b2843106d6 0x1e2c1ce89768c57 0xfbc315844b0cbe)) (q (w 0x70a1f7c015082a 0xd9a0e1ca3509ea 0x10b435c862b8c4e 0xfbc0e1844b0f16) (w 0x1b449243ef8eca 0x22744c18737076e 0x1fd440e84390cd6 0x1a4232fc0fd04fa))) (q (q (w 0x197c00183b7044e 0x232fc27d082a 0x199c47f85db1346 0xc62000c07b0cd6) (w 0x4cc30a86818006 0x197e218836b0cbe 0x1b0e1b4836d1389 0x112c3c5842d060a)) (q (w 0x140a32fc69d0cbe 0x227434386ff0296 0x1fd440e84390cd6 0x140e07e8015082a) (w 0x8dc11384a90035 0x1ae4254c0150426 0x6c03d81c48d97 0x84c11b82270e0a))))) (q (q (q (q (w 0x1b2c35686b9002a 0x10c400a84150a06 0x58a0e2c36901fa 0x1b2e16e88db0c4e) (w 0x8b411b838f00bd 0x1e2c21686b90466 0x71409986cb0896 0x70c225878b085a)) (q (w 0x10c41f7865f0942 0x6c03888ba838b 0x84c11b82270dfe 0xe3e3b087f5002a) (w 0xda4281813305c2 0x19ac3c588ff085a 0x1d840e18a7f0896 0x24cc40c881d09aa))) (q (q (w 0x10c420a81c50b7e 0xe2c0bd86f0838b 0xfbe00a8ab50c42 0x4cc1ae88db0161) (w 0x18bc218841507de 0x2c63ae8761038a 0x18ac35c847b0859 0x30c09840b18162)) (q (w 0x2184185837707ce 0x111c53f833b0926 0x24b44df829f0542 0xebc1e0878b113a) (w 0x16e451888f5015e 0x206c3618573085a 0x1f643c287f51046 0x1a7400a84151032)))) (q (q (q (w 0x47449043af81fa 0xfbe00183b70632 0x9f41d784938862 0x2c605881c50c5e) (w 0x19dc1b189670d71 0x16441e684b1085a 0x7141d7c58f0c4e 0x9f41f740b18162)) (q (w 0x2c621880b107df 0x2c42df83af1265 0x16fc24940b1838a 0x2c613e80b1100e) (w 0x2c441281b90925 0xfbc21841c584fa 0x19721d7c0b1104a 0x199c32a817b1392))) (q (q (w 0x10544258629067e 0x205c40288250862 0x23c0f9826487df 0xaac03181ad02c2) (w 0x55c144828503a2 0x18cc31a868f0142 0x18fc49885e30c22 0xcec1d88029122a)) (q (w 0x29fc32c843d0682 0x24b44df85e50cde 0x17dc2fc85f311d2 0x1a1c188830d0bea) (w 0x272438686df00e2 0x20dc3f78799002a 0x4fc031c0fd100a 0x18bc421817b0e1a)))))) (q (q (q (q (q (w 0xebc2d983ef097a 0x1dc407e81c50aee 0x4340588825102e 0x148c20a85070862) (w 0x2c619f827e811f 0x1dbc26d83890da1 0x2ba0b0c7690ed6 0x196a0e2c2a301e6)) (q (w 0x6240fb41d18cb2 0xedc0d18247049e 0x111c2258ad90986 0x19641ce853f0a86) (w 0x1ff451d85470eba 0x9f43fc8a9b0ffe 0x194c5188695125a 0x2c403f41f3802a))) (q (q (w 0x4c403d81ac8163 0x28404e8611095a 0xcec150861f0052 0x19641de83eb0682) (w 0x1a2423c80fd14fe 0x20a442288490ed2 0x7cc3f080b1103a 0x22742ed892d11b2)) (q (w 0x148c2dc8a31115a 0xd4a058c653002a 0xe343388951120e 0x52c0a489b5022a) (w 0xc1db85e10266 0x2a6c3ff88030cca 0x38a08ac6530fea 0x19bc2f081330292)))) (q (q (q (w 0x20f400188e3076e 0x6b613e881f00fe 0x199c00d89a31339 0x206c0998a7f0bc2) (w 0x9f400a85c70ec2 0x58421d41f3867e 0x1b6c47188d914fe 0x6aa0b0c6530da6)) (q (w 0x5842ce85790af6 0x6b426d81f30712 0x45419f86530ae6 0xc8402e41ab84fa) (w 0xad444a846f032e 0x23142eb829f0542 0x29fc09d81610cce 0x1dbc3ca884f0712))) (q (q (w 0x45419f81ab1046 0x1ab4382405d84fa 0x20ec2f081330296 0xc2b980fd076e) (w 0x17440e88490ed2 0x105421880b1022a 0x23c329827d002a 0xefc2bf8aa880bb)) (q (w 0x8fa058c3890d12 0x1bf4185866f00e2 0x4cc0a5893d1272 0x18342f0875f0976) (w 0x15cc001880d076e 0x1a7440383890162 0x204440a880f0862 0x5420a805d0fe6))))) (q (q (q (q (w 0x176047865304fa 0x2c640d88670d11 0x45616f8225002d 0x4f414e87070e5a) (w 0x19141de813f0266 0x28c440f87ff0ed6 0x4ee00a85b90bb6 0xa452d83110ba5)) (q (w 0x13241f5847d088e 0x1d941d28479091a 0x1d9c3ae87590ea2 0x3f407f87610ec6) (w 0x22b446c84150202 0x23d44df887b0d4e 0x38a014c0150ca6 0x1fd43ae871f027a))) (q (q (w 0x26b41f5876082c3 0x16640c8813103ae 0xf9c28585110186 0xc2c1b98377061a) (w 0x2c42468a5b08ea 0x27f4328844702c2 0xa7c1ce82e70672 0x2bc2078411053a)) (q (w 0x105409d802902a6 0x16e444e869d0862 0x22b446c8a31125a 0x23d44df887b0d4e) (w 0x23c329805d0c5e 0x1cc2014c01504fa 0x4f414e870b022a 0x4cc3b783bd027e)))) (q (q (q (w 0x208c401884f1272 0x22b42ed88d90052 0x5420a85b91462 0x1c0a014c08f0ca6) (w 0x2be099814b0d5a 0x2bc26e846b0bd9 0x5440d8003076e 0x1ab438540af84fa)) (q (w 0xd22058c1330296 0x2c426e846b0b46 0x208c41a8003076e 0x2ad407e80af0ae6) (w 0x10c431780290cca 0x194c13e8015082a 0x160a014c05d011e 0x11c4d685a104b6))) (q (q (w 0x18d40ab84750322 0x11e428883eb122a 0x201c1c483a513b2 0x1a9c36389bf070a) (w 0x21ec47a890711b2 0x148c20a8a31115a 0x20243ea84bd002a 0x203424687f30f02)) (q (w 0x2044329805d0c5e 0x15cc0148815011e 0xa440a862f101a 0xc2c2a6402980ba) (w 0x175c1bc84c1056a 0x1b4c36c892712e6 0xcfc46284db0712 0x136c5708438808f))))))) (q (q (q (q (q (q (w 0x2314476843880bb 0x176c12b85408163 0x10e4263866b088e 0x23f208ac0fd067e) (w 0x1b6c37d88d9027e 0x2a6c1ac859d014a 0x4ee3fa87ff0eba 0x1c120a9ca9f0ed5)) (q (w 0x54c07e86ad0872 0x19c447189070b3a 0x171c4da84410cde 0x9f400a81330296) (w 0xadc02e834a82af 0x55c23b80fd0722 0x163c2a3855d0276 0x105453384310c5e))) (q (q (w 0x23f202ec029011e 0x2a6c37d89b51372 0x1fd20b0c7f50ffe 0xc0c0b041918006) (w 0x1fd43ae813b00ea 0x5864e682e08277 0x65e0b084b70b21 0x163c2a3813b02ae)) (q (w 0xb0c4b382de8277 0xd7c2f4890c8357 0x286a0d6c11d04e2 0x14e40d681610356) (w 0xdb41b1813b099a 0x163c23d83090aba 0x105402e84310d3a 0x17601484a1011e)))) (q (q (q (w 0x17409dc5bf1411 0x299c06e405d811e 0x136c4dc89390266 0xa420a862f101e) (w 0x1fcc40383890862 0x376047805d1022 0x1c444e88b3025d 0x11043af86fd0cf6)) (q (w 0x203a0d5c1330296 0x110456680970ca2 0x16f420a81330356 0x65c40887f30712) (w 0x11ec2c7842d06c6 0x10c434e880701ba 0x23c00a802900ba 0x21f442e879a8053))) (q (q (w 0x1c3439985a300bb 0x1c4099813d076e 0x19bc1bd893900f6 0xcfc33388e30caa) (w 0xe2440b884b0c52 0x1ab438640dd900a 0x1e6a0cbc1330296 0x215c05281610c4e)) (q (w 0x188435685730e1a 0x29402e41ab832e 0x4fc09e870d0e66 0x37431788430356) (w 0x1dc4583838901fa 0x205c4288431104a 0x10540478029100a 0x20f2014c27d002a))))) (q (q (q (q (w 0x294c3b4405d8ae6 0xb6c2548032811f 0x19c42ed83bd053a 0x1d7409e843f0cf6) (w 0x16fc1f484150e3e 0x52c03586fe8067 0x86a035c0150266 0x52442e85a308d6)) (q (w 0x100c4bb8017027f 0xf1c34e83d30862 0x162429f41498052 0x255451a85190896) (w 0x1fd401987f28357 0x4cc4b580b08067 0x1d8440f85c701fa 0x2112058c27d103a))) (q (q (w 0x1b841db407f80fe 0x6b613e80b10006 0x241c16f829d0809 0x111433880970426) (w 0x204409e8389087e 0x1c84403880f0ebe 0x27dc1704097882a 0xc2a383b702ae)) (q (w 0x14fc13988ef14d2 0x25c05881ad0896 0xcc21883db04fa 0xf1c216836d0356) (w 0xfa41e9895510be 0xa40a483fd082a 0x255442f81ab0276 0xf1c216836d07a6)))) (q (q (q (w 0x1d82019c1490052 0x131404bc8071306 0x186448488d904a6 0x89c1db88fb03f6) (w 0x5ec19a805f0426 0xfa413e8015082a 0x9d455e82728163 0x134c0d180b10277)) (q (w 0xff4019862f099a 0x217c214836d0292 0x2554218869d085a 0xa41e383d307b6) (w 0x214407e80dc8067 0x10541e981ab0ee2 0x2c61b6881704fa 0x540cb86810275))) (q (q (w 0x37640b877101fa 0x2c1c2e2817b00c5 0x1dc409e80dd0b66 0x18bc42183db099a) (w 0xff439980b1097a 0x10a41b681490aee 0x1a74412842d021a 0x201440b885f0862)) (q (w 0xa41e380331072 0x20ea014c523082a 0x29fc3b040338816 0x742031c81d09aa) (w 0x196404740b1802a 0x187c04e8a0a811f 0x3763fb873f0eba 0x10e41ba83e30ed1)))))) (q (q (q (q (q (w 0xd4419183b101ba 0x2c42088441087e 0x24b448488d900c6 0x1a2c00a8a31115a) (w 0x23243bc85ac8163 0x86c13b8539110e 0x33416a81890b9a 0x18a086c0171516)) (q (w 0xf9a0a4c0151186 0x10fc1ce867b09f6 0x24f20abc0fd141e 0xe3400b810d094a) (w 0x199403c831502ae 0x10543fa87f90eba 0x9dc29e8488821b 0xedc18a83e70312))) (q (q (w 0x15b429d881b0186 0x20743b080790ae6 0x148c20a88191046 0xf7c241419784fa) (w 0x6ae230846312aa 0x7fa02ec05d109d 0x69c03d8a6b137a 0x121c1db801702ee)) (q (w 0x6b613e8015127a 0x10ba0e8c4eb145d 0x11b4228836d028e 0x67c15e867683af) (w 0xc54279840710de 0x7ce014846d08a2 0x1daa0fdc2fd07b1 0x20d20ffc75d0712)))) (q (q (q (w 0x158c33d423f87ea 0x110414e823b049f 0x10bc1c08abf0752 0x105427586c3138a) (w 0xf8c3b5425383f6 0xec406e83750712 0x24b4484840f0822 0x28c445683510646)) (q (w 0x1a2c12988830c42 0x75c00a8523082a 0x27c432c40dd8052 0x22b450286690186) (w 0x2cc0ab4253802a 0x30c1f280cd0902 0x86a059c0fd002a 0x1aec2c941578ac2))) (q (q (w 0x5441187431036 0x1fd408a876084af 0x2baa12dc81d100e 0x170c49a8803022a) (w 0x45612d85c3102a 0x96e12d82658006 0x9de3fa85c31005 0x4c15b8a470ced)) (q (w 0x8b41b388fb07ae 0x127435c82370952 0x170c40e427f802a 0x9f41db81a7131e) (w 0x52408880b0853f 0x158413f842e8543 0x287a13fc55f0b4a 0x1ad4482822510fa))))) (q (q (q (q (w 0xa840588133063e 0x44406e40b191f2 0x4cc2c5805e81bb 0xaae4af80e30543) (w 0x52443d866f13fa 0xaf64af82c7002a 0x16b4119822d02ad 0x55e27581d1010e)) (q (w 0xd345638abf0c91 0x112c306818915ea 0x1ae4217878b0752 0x7ec47c82271386) (w 0x9fc55f89c483a3 0x96c0fd85a50cfa 0x9f420a81d1076e 0x141c01488f90b2a))) (q (q (w 0x1dbc46e876083a3 0x242446c8397021e 0x1a2c142410f84fa 0x9fe2e1800284b7) (w 0x96c17ec815100e 0x30c1db810f0c5a 0x67c099827514b2 0x8ec54a88db10fa)) (q (w 0xea411b829d15ea 0x21c1c08537157e 0x1b0c27589c5085e 0x9f420a81d103ae) (w 0x43e0fd802911f2 0x22740c483a107c5 0x19ac40d86ff03a3 0x1d840318573026e)))) (q (q (q (w 0x20743fa8743103e 0x4de13e80151046 0x83c01781890635 0x30c03683e7089e) (w 0xe741a2839707c6 0x19bc44e88e3081e 0xa8409b80e30cf6 0x2c434588f90042)) (q (w 0x4da181c52312be 0x1d0c3b08723026a 0x153c0d48410826f 0x444071866f11c6) (w 0xc0c14e85a9026e 0x257c058868b03f6 0x9ca058c4150a46 0x33454582d508ba))) (q (q (w 0x20340e886fc826f 0xf240a186c50cf6 0x1d7c535811101c6 0x1fcc40a88071022) (w 0x4dc05887d51012 0x165400a8523082a 0x2c613e895f11f2 0x1ec09a857302a1)) (q (w 0x1d0c3b087230292 0x208c40e88070fea 0x2c41db80170006 0x9f400a8523082a) (w 0xbc1d040b192be 0x227418d86ff0c62 0x15cc2dc82530bf6 0x1d84391881b026a)))))))) (q (q (q (q (q (w 0x5441187f50e86 0x50e345895f04fa 0x235c107824713ed 0xf9c18d8007005e) (w 0xf8c207806d073a 0x19ec337889d11c6 0x38c3328ab50166 0x4dc0a180dd0222)) (q (w 0x257c0fd88f9082a 0xa408780b103ae 0xc0a140078d16 0x105400383b7002e) (w 0x75c4af81fb04fa 0x1e014810f0162 0x4e41c485730c41 0x1d04408875f101a))) (q (q (w 0x1c3f98815100e 0x43c4af80b103ae 0x1e0148015082a 0x270c55b82cb143d) (w 0xbe1638a45044e 0x5240cb81330c29 0x291420a80030fea 0xb1c13e802f076e)) (q (w 0x1aaa058c029000e 0x28bc109823700be 0x1ec23385a500f2 0x9dc49a829f022a) (w 0x27f42ca84150162 0x9f401783b70a0e 0x2c60148007058e 0x10ac346815700f1)))) (q (q (q (w 0x2c417e40dd858e 0x9f401783b701ba 0x1b5a017c0070052 0x40407f89c70b56) (w 0xd142b9833f06f2 0xb9c3b787510ed2 0xca058c389011e 0x2cc21c83e7062a)) (q (w 0x1e418e80b101fa 0x23c03f839d12aa 0xaac337892711c6 0xa8415e810d032e) (w 0xb1c4af89fd082a 0x1fe014802f000e 0x5242b980fd0001 0x20743fa876100c6))) (q (q (w 0x1fc1db80031046 0x9f400a8523082a 0x162a000c02f12be 0x15cc057407f8296) (w 0x1bfc07e81f30bf6 0x105441187f50ec2 0x1a3403c895f002a 0x1fc4fe82a10856)) (q (w 0x1732047c029058e 0x87a058c4510c1a 0x2ad407e80af0d5a 0x26d405886210cca) (w 0x1054150807f011e 0xa416389fd002a 0x1ac16e408f92be 0x1d8407e81f3015e))))) (q (q (q (q (w 0xedc00187f5103e 0x43468079011e 0xb1c215827d082a 0xbc4af8029000e) (w 0x148413d86d48003 0xb8c24686cf04f2 0x31c2e585d10c8e 0x4bc1be80f901ea)) (q (w 0x249c37e80710d0e 0x19ec337807f113a 0x10ec09e831d076e 0x1c8403c80030712) (w 0x201c408875f14d6 0x1e0440587f3102a 0x257c00087d51012 0x1c16389fd005e))) (q (q (w 0xa413e8015082a 0x1b0a000c0291232 0x126a003c1fb03ae 0x24f41db402f8d1a) (w 0x5242b9881b0a76 0x1fd4411827d103a 0xd941c7406b8ec2 0x2074184896900c6)) (q (w 0x1054087842b1032 0x18e0148001078e 0x100c057c137002d 0x440c83c703f6) (w 0xfdc2aa40b38052 0x84035813300be 0xb1c1fd83330652 0x257c40c80b300f2)))) (q (q (q (w 0x4291841500c6 0x10ac00340638052 0x111c23940078936 0x1b1c4df853f01be) (w 0x21ec47a85470766 0xd3c1ce8573078a 0x10bc12b881b10ca 0x54291841503ae)) (q (w 0x208c1e383e90b2a 0x1c40f895f0fb2 0x403187f51032 0x1364321406b8052) (w 0x21ec2a386a70b5a 0x206c4328573078a 0x1ac163807915be 0x208c003895f103e))) (q (q (w 0xfa400a80631032 0x2ba031c0290002 0x7ec2178403060a 0x1ae00083c70052) (w 0x89c2d28265076d 0x105428389690a32 0x217c031859504fa 0xb1c48b80790666)) (w 0x2be000806b0052 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1094496219983003707),(1,8590729263),(3,5132063721434494096578526498726082),(4,1026919682631073927),(5,11812593799),(7,1026919682631073931),(9,98967590600794),(10,516155),(11,1425561),(13,11677450286),(14,12550799533),(15,1974335),(16,9335147007963584495797),(17,139104463233197),(19,516126),(20,1135040711592788027),(21,136900540424343),(22,12685107230),(23,9335137998014409965762),(24,138554572652590),(25,1117021365884346474),(26,2535600816706752625042968336105510),(27,85771571437601),(28,8412566580757278351528),(29,76171477310739076117676092),(30,623996740063539188493866762271),(31,76171514204268464015048871),(32,810746350761476216),(33,8707921672960638042284),(35,4685546137609459657245335354990652),(36,626471715551056932223935971484),(42,623996742093032377854448730280),(46,1117024664419229808),(47,10201727009),(48,16712106135),(49,74962366929129008393838651),(50,1094503917571096749),(52,4807475826508591366795195292188810),(53,9150679556778443898939),(58,11342684305),(59,133053592060070),(60,9335079443521531822237),(63,103365838348433),(66,1292591920887226382),(67,129758144512204),(68,9335174031211019157681),(69,16712106162),(70,76171477310752275358351477),(71,41210997089148330819150604591482757179),(72,810742502202146832),(74,15571148966),(75,10551969999160760197152),(76,309514329630138465305336471574),(77,1135044007980130481),(79,1139544862318100653),(82,11611119761),(84,103366643605651),(85,8458366497383761163934009743867930),(86,842270998262898835),(87,614091710621474812422192324667),(88,74962367014719950362788015),(90,703177750965524787600633831443),(93,12550750355),(94,2476789672328749803516811778639248173102301690756346478626),(96,1080967276810059920),(98,9298275989428407902297),(100,12147957907),(101,15503605935),(105,16308985991),(107,1121521664158818458),(110,76473524293741835787452573),(112,708174244883107637004863799327),(114,1026923530921771158),(118,117570471193471488559898630),(119,7505115550093248009750285254524978),(120,9298248979925070422062),(123,76169189635261759453733009),(125,1860057022566555707),(131,16980517037),(132,16979828881),(133,125903880405126),(136,85772108308513),(139,2596457950851484390713205973286944),(143,1927611017379864638),(146,106394769987732434112348192),(147,40711441179657932130499503907722739741),(148,76171514199765411928866988),(155,1139544311689765017),(157,1121528264047485078),(159,124806315090073),(162,5030631862444568748933782104916016),(163,139104530219221),(169,1080992561818869790),(170,132502896582795),(172,873790146729820294),(173,873792345753075846),(174,873796743799586950),(175,15234949258),(176,136903694557344),(177,851279296895098976),(178,1135044011537268916),(179,873797843311214726),(186,1135044011536818345),(188,129205704016046),(189,16174522513),(191,1062978716488294539),(192,9298280542513910939817),(194,76473450479738993033724076),(198,1035923583082487942),(200,8590573615),(201,133056142196905),(202,136905574195431),(206,1139547610426065065),(210,10552672619530864033806),(213,16309346533),(214,22655862579525832808697727714101138082095167701023),(217,96768768655499),(219,68914970576230088600330374),(220,16913465473),(222,1058448728514576531),(225,5111783787710920992413179155554520),(226,601677549331139975501624860701),(227,8633923006042299809964),(228,1053944578930204810),(229,1040456870798917782),(230,9150422813660022513722),(231,133603280773274),(233,1117019163908300858),(234,133053390684326),(235,76473524266718038999974044),(237,623997044361407791259610415304),(238,12148146333),(241,139104597016685),(246,106662426919046),(250,102816351125675),(251,564559297458018821956389093522),(252,264937908971150434294726705166),(255,131947905556510),(266,133056342990967),(269,124806650757288),(273,132502896591017),(276,1085463728873414795),(279,9187564032778806075537),(282,136355684073591),(284,8855504605810728960144),(286,9298240006267967209642),(287,136354878759031),(288,4427745561524495081490),(295,1589803657770450970),(296,9298280542513911357620),(300,133056410632361),(301,11585257889863274291250),(302,827043686533867342118183862342),(311,846779546028187787),(315,16644055118),(319,8120967215),(320,139104597401773),(321,9187564042673940971688),(322,1414163272303001626),(323,1414163272302936090),(324,1414162721943142426),(327,21270183533376267487242149000875835442),(329,9335079424827686338699),(338,128655411290286),(340,623997044361407791257663946920),(341,871584749913007748865814437980),(346,111225787599529900205940815),(347,1053941280395296874),(348,102815948316811),(350,42041865998561617569345580775185801275),(356,68915671606559081214738584),(357,9335137975471669878941),(359,15975150616248928559146),(360,136905372426419),(362,11745435798),(363,9335115454173991379099),(364,1777830),(370,136905439977641),(372,851276548451647627),(373,15571148995),(377,1630361895557636173),(378,41208988833448432568378565383573209119),(379,79172421288017),(391,68915708536076026592460968),(393,127008760971415),(395,9187573052621572128936),(396,16174546990),(402,13023977838920902246448),(403,316950433269001832383797231648),(405,174243349298274473371797157549224933711889),(406,139102986346675),(407,1139544312226742453),(408,12550791341),(411,1139547611231699095),(414,4624869764775942602002249773301894),(417,1139539913106481325),(419,12148064403),(420,76171477315282263801692328),(421,1080962878159519856),(422,1026919683100868776),(424,316948316947814202135932043290),(427,9335174031211019157671),(428,98967590600782),(429,132503299317935),(430,1540129),(431,126456455119022),(437,1135039612953878697),(439,386269634417324117662334672943),(440,129200737411102),(447,14020088512500852293692),(454,1116976276981882958),(458,8892357580805304238225),(459,10552240204141474078742),(460,1458311),(465,139100771680406),(466,2596457950851410630761257678528574),(467,1103513862249234576),(470,9298280541963685331113),(474,38690090848697359413002288),(475,12483674158),(476,8929260061856380600488),(477,500937519657846373401418218439640974368816),(479,316950433342874388617702899774),(481,2596448046424512636448182318333984),(487,74054823978158554413744268),(488,139104932790453),(490,127008761061545),(497,10552240204141474078734),(502,71333486338788292274503738),(507,11342708881),(511,136904768397462),(512,16980582641),(516,134156727763131),(521,111230362982076263191945324),(523,132502762291357),(529,1135041810500378803),(530,122408351372412926619615298),(536,16913244316),(537,1099011915513651378),(538,96768768688297),(539,76171477324290564715593902),(540,12765628834750780792858),(545,7464506159601891982910477583720561),(548,6494042137350181625995),(549,15705358563),(550,1360025),(551,1026919682966675598),(553,16980074656),(554,16242229475),(555,16242262243),(556,4868347813516053724352604860309536),(557,287236849716500806075570077743),(559,37783322706010695080042525),(564,37782326473734976247775261),(565,11745435808),(568,16443154598),(573,136904030486741),(575,13577348635934797389872),(578,9150670557827942449320),(583,13577312604388663763017),(584,136905372663977),(585,9298244502168328470625),(586,129660651726828612811481105),(587,626472622208523650349258932396),(588,2535600816102142132265419658395682),(591,277331515939561726010775109666),(592,16711983320),(599,38689980015079740278038550),(602,1135041812513890484),(603,1080992019110232232),(604,1458323),(605,1117024664621220008),(612,5111781311830805532666432163913928),(616,34155991763778151360233489),(618,7181434955),(622,12148015261),(623,1116991675178483832),(624,139104932831445),(625,76171514204273412018700455),(626,76171514204273412018692263),(627,1058449279075721355),(628,579412158749395354220035964975),(634,9187573055923462799573),(638,1116988925594017912),(639,1135039063399415980),(640,1080994218401956012),(642,2535600817008393585954241739202585),(649,73148498426724169733521542),(650,7708187196958688130282974519984208),(651,1121530463741403303),(655,4746470102682812153075382714884110),(656,34155991763780352463994912),(658,1139547609419432105),(659,279806791223248854758038175773),(660,316941969865886788397945847837),(662,136905574113449),(663,125356406571176),(664,139103858811049),(666,132506990739625),(669,2312459644815663563120083462258719),(677,73449401725068866288173190),(679,8377239354492949303023205873852442),(680,2596388617141344557046824582766609),(681,1139542659268198544),(683,1135039063264878779),(685,1121515615032672400),(692,103365838463143),(693,1117027414004367540),(695,76171477315285565692141742),(702,139100771729578),(706,134156727894211),(707,1532051),(713,12765561280206010277917),(715,11611144337),(719,1089975026223218802),(721,96218878574749),(732,237503102500926),(736,846779546229678255),(740,102816485335207),(742,9150666051479267565736),(743,139104597409979),(746,16979976365),(747,3481969),(748,10588710347877613092878),(749,3547451),(750,96768768712846),(751,8412589098755616546991),(755,133053390643369),(756,11745468573),(759,38689980141187678482087983),(760,3547421),(761,3383583),(765,316948316283600786352102391825),(766,14564352178),(767,1040456871268802735),(768,14647165183078376472610),(769,1121529913046163637),(770,11585118260681968443421),(771,36574359911843674748076064),(772,846779546028261515),(773,1990803),(774,127006613561513),(775,1860037229746405402),(777,8590319646),(779,3481903),(781,2596428235151315378489095767769102),(782,3772884751700504826898503369482262),(783,34458075586179676921987090),(784,38689980096169275803811872),(785,103366643761299),(786,138555110088899),(787,136905506881717),(791,9298253517067185266882),(792,86441553689108172293513230),(795,80273610948638),(796,8412526041763025109131),(797,2028448957264014187361744988487686),(798,16175112400),(800,1035908187906162790),(805,1089970077414260850),(806,1080944184179867760),(807,3187019),(810,3481935),(811,3514703),(812,12765561280206010277919),(816,13356005721448725102634),(817,132507057856700),(818,136354877857870),(820,3514715),(822,1116972981198831736),(827,98967590600800),(828,27808651527885493341773846),(831,138553297870992),(832,132501889613921),(833,12617900201),(834,1080992019110232231),(837,85768014356507),(838,15772459212),(840,127006613569711),(841,6862891406993494630427),(843,76473302896780304889372851),(844,914334090999971996),(846,16913244361),(849,1121521666105114818),(850,94905289007684416478355482),(852,10588913034053053702170),(854,2596388617443243893979466885709841),(855,1035926881885814886),(858,16980025504),(859,225322920576877649162462814225),(860,132505983885488),(863,136905372786904),(864,114912589840528),(866,316941969755165780562046828561),(868,873796744135131270),(880,15503581334),(881,1909594969401598011),(882,1458329),(883,233105055989822),(884,316941969755170293510140329998),(906,684627416971264024),(915,4722897940614983598106),(923,10551947470165694996494),(937,72544293951494368339001514),(957,6936818042713121456274),(959,80273610948686),(963,80273610948704),(965,133605831188693),(966,15906332845),(968,279798327893830694733579763729),(973,1135006073687965820),(976,1139544860371943580),(982,1876088),(1007,9335169527061367193779),(1068,783705507583754289),(1069,13429788191944845393964),(1070,12147990681),(1073,3383655),(1074,1117019159009239136),(1075,1117019161626460249),(1077,783720353071489158),(1078,3449209),(1079,1094503917638443206),(1080,1026940025743884441),(1081,134702322532448),(1082,13872496542763753201752),(1085,227057742037054),(1087,16174768301),(1088,1121530463741403286),(1089,38689980096169276340682784),(1090,516143),(1091,130307631472813),(1094,8855473062466563088465),(1096,126455783997608),(1097,91276814245717717129936913),(1098,13577366650333239574576),(1100,202868486225982),(1102,3547423),(1104,18883777949271589617180642782630407532566314633088207333982242),(1106,11745304711),(1108,133603280773290),(1110,235304079245374),(1111,157788509487166),(1113,1458199),(1114,15839617219),(1119,8965991420966902775942),(1120,139104933011688),(1125,837768498281513018),(1126,127558852821167),(1128,1139547611231568050),(1129,264946673646399610962649014289),(1132,3514721),(1133,16174620832),(1135,10589007612394074669088),(1137,3383643),(1140,3416379),(1141,2580767),(1144,1135009372759654556),(1146,230906032734270),(1148,16980418716),(1149,9664061455),(1150,106390084321065885076029457),(1155,3416445),(1156,3514655),(1159,111225898279992691517685777),(1160,1040456870933176495),(1161,1135006074023149614),(1163,16980418748),(1164,139104933011672),(1165,12550815917),(1166,103366643826827),(1167,1062978718233223343),(1168,16174776495),(1169,1094504467595583658),(1171,3383631),(1174,3416411),(1178,16644055070),(1179,16644055153),(1180,12987016787981905813536),(1182,127558852591791),(1183,12685058214),(1185,12483674175),(1186,1139543212648169648),(1188,15503745190),(1189,783706608773414958),(1190,1089999759597133854),(1191,1053905541636317280),(1192,34156139369260889183813712),(1195,14508844000472858901004302),(1197,11745435790),(1198,38689979938510300208349198),(1199,16644964481),(1201,12550840490),(1202,2040037),(1203,129206173704365),(1206,16912711773),(1207,129206173802669),(1209,3383659),(1211,9298276039463033012434),(1212,3449203),(1213,74962293209725405033259178),(1217,86441553765684210439553055),(1218,1121530463741853863),(1219,1026923531391606929),(1220,96218677100679),(1222,1135039609732145308),(1223,9150639005139001606187),(1224,129207784136843),(1226,37783212016548400826384464),(1229,1139544862318485724),(1232,79171280035855),(1233,3481963),(1234,103915594293390),(1236,139100838338669),(1237,139104597278907),(1240,139100771664026),(1241,132503768924305),(1242,131951059804241),(1243,106390195055573522660458525),(1245,1228851),(1247,3449191),(1249,16980025520),(1253,1121528813870096557),(1255,1058442130840731787),(1256,133603213492374),(1258,1417376),(1259,102815948423322),(1260,13577312604388730871887),(1261,12550774938),(1262,133605830910069),(1263,1089968428347703312),(1265,139104060137565),(1266,995398333932773533),(1267,133605831098555),(1271,1026919682966675591),(1273,8929034876926873976946),(1275,68915929865480813361356946),(1277,10551947470165694996502),(1278,12617752729),(1279,1135041811104358579),(1280,104576031436796394391986205),(1281,76171219020335037466517712),(1284,131950053400672),(1285,10551803340134145040406),(1288,134156727894203),(1291,810743601982406702),(1293,8707921674059747000488),(1294,16712098005),(1296,7158129430351393734795),(1298,134156726722611),(1299,132506655146153),(1300,1035925232752582790),(1301,38689979938510300208381974),(1303,132506990485680),(1306,623997044324487282064988283088),(1311,95667646185518),(1312,12550643865),(1313,9335169527061367193780),(1314,16174776489),(1319,1094503917638443174),(1320,873789597309591690),(1324,106664440488102),(1328,6420169582762187407393),(1331,136904701575337),(1332,136905506963637),(1333,1116976276981891161),(1335,129660651740331165289259022),(1336,12685058198),(1339,14020628948305098539068),(1341,136905506832565),(1343,12765561280205473407007),(1346,2596388617443280864051897781444625),(1348,38689205310393034637303825),(1349,16308936857),(1350,873801694353703058),(1351,9298280528218313679027),(1354,1139543212648366256),(1355,1540145),(1360,1139547611231781052),(1363,1080959579356135568),(1367,12765709898993713274909),(1369,9335151511563211866284),(1370,136354877857822),(1371,16175112368),(1373,74962293209725405033259175),(1376,127005405601958),(1378,8707921672960839467182),(1383,16980074672),(1384,75264229480686291741327529),(1385,129205301256267),(1387,1139544862318485692),(1390,136905507012789),(1391,1094503917571219657),(1394,86440483764441098257408014),(1397,1053910490579599466),(1405,1139547057851531384),(1406,1139544862251368629),(1411,138554572284001)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314445 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc19f80fd0c1d 0x24f40198665156a 0xc1db82bd0556 0xccc19480af12be) (w 0xb1c48b807910e2 0x9f420a806b0856 0xce03180290002 0x257c001808f076d)) (q (w 0xcc035842b005e 0x4014827d00c6 0x15cc0d6880c805f 0x1c843af813d1106) (w 0x1e443883330652 0x1054407806b0856 0x170c3f983e9002a 0xa4000880b100e))) (q (q (w 0x2282019c02f102a 0x10bc406834f0ae6 0x1e04404859503ae 0x21b433a85d7097a) (w 0x1fcc1c4843b0ce6 0x18e40385c3082a 0x123443a89a912a1 0xb1c03c8adf101a)) (q (w 0x10ec339886d00c6 0xcc00388110712 0x1fcc40a88070b86 0xa420a802f1016) (w 0x1e00083c707d2 0x1a2c12d8a25081d 0x19bc471867b0bb6 0xce079854e805f)))) (q (q (q (w 0x14fc1a6852d0895 0x2bf416283d311a2 0x1e8421783050802 0x1c0148559078e) (w 0xb1c48b40638002 0xa4031806b80f2 0x18e000800707f2 0x24b412d8a250cb1)) (q (w 0x4d404b85f511d2 0x1fd413e83b70ec2 0x2241ab8a590e86 0x23e2ac84010e46) (w 0x1d24057c5c50005 0x187c32c40338066 0x2d42fa80b9125a 0x1cb407083870226))) (q (q (w 0x7fc3ff882d0e92 0x1a2c21f843d0b8a 0xcc2f5866f0222 0x1d22019c27d0a46) (w 0x7fc036862d14de 0xd5c10782870b8a 0x8840d1843f087a 0x134c088868b005e)) (q (w 0x23c01983b71436 0x5420082810582 0xff42ac83e904fa 0x3b40894033853a) (w 0x180412e80b70622 0x216c34f86a10c9e 0x122c4ec852103b2 0x23042f889270bae))))) (q (q (q (q (w 0x63c33d866f0cea 0x204400983891272 0x50420082810582 0x201c3908741101a) (w 0x1f5440487810fe6 0xdb41b1829d0066 0x10bc3d08305069e 0xf1c2ca841503ae)) (q (w 0x1c1fe80290ab2 0x1ac03184bd0002 0xa4000800707f2 0xbe417d842e8003) (w 0xbe417d842c800f 0xaac113897a8053 0x27f414483b70346 0x170c2ed866f0006))) (q (q (w 0x1f8c21c866b11c6 0x15643f687db099a 0x1c01485a50b52 0x14fc11d875b01fa) (w 0xbb43eb87d30a8a 0x417882ef0fba 0x10da000c41504fa 0x28d2003ca11049a)) (q (w 0xf1c201842d060a 0x6bc1a640298d3a 0x4744f282990492 0xe2c54240338232) (w 0x1d5c37b87c1067e 0x129c01987bd0f8e 0x105433f863d1406 0x9bc2a540638266)))) (q (q (q (w 0x23e25081c280d7 0x2742059c6a90259 0x56a05ac18b01a2 0x22a40e780590206) (w 0x10b41b4802880b3 0xa604783c707fa 0xd2405280630b45 0x13d41ad836b0372)) (q (w 0x1e2c1e385430896 0x1ae421683c1079a 0x18e0008227156e 0x23e1db80030f81) (w 0x1f3c2dd843100c6 0x2de00087cd0002 0x2e60e382490691 0x2e420b8119039d))) (q (q (w 0x2e6158836b0356 0x10c403180b70ade 0x31e2df8002816f 0x37e3e783b70f82) (w 0x3863fa85bf1009 0x37c1588a450505 0x403180b70052 0xcc16f40638862)) (q (w 0xdac05c82270067 0x1ae421640b78562 0x1e2c2b780b9844e 0x1efc40580b70896) (w 0x2de218800100c6 0x2e440380c70f49 0x2dc014844b0f16 0xad2014c063102e)))))) (q (q (q (q (q (w 0x236435386d30a2a 0xe2426d869b12e6 0x40c0ad829480c7 0x1ae137806b117e) (w 0x1bda02cc0b500b1 0xa743ab807f1512 0x11e2de833f008e 0x16f402380030061)) (q (w 0x1f1c3e787c90f82 0xac402c40478f7a 0x11e20a804700b3 0x402380590f7d) (w 0x1f02023c0290862 0x103433385d7056a 0x1f343e2833f091a 0x1ef43e387cf0f92))) (q (q (w 0x34c0354059882a 0x402c80070562 0x25dc1ce80290862 0x1e023844b0f16) (w 0x201c1c489dd1329 0x205440684db091a 0x205c3df880f1022 0x420a80070fe6)) (q (w 0x1e023844b0052 0x232c341811d08d5 0x29a400183b70bd2 0x1f3c3e485bd0f82) (w 0x27bc01940598896 0xce158806b0d06 0xac4019824d06bd 0x164301842d060a)))) (q (q (q (w 0x1e2c01484310002 0x1e00380470896 0x1f342dd84930f81 0x7b2014c0010f9e) (w 0x11640bf860b0016 0xe944a8813d09b2 0x1d5c09f81cd0e32 0x13243e28389091a)) (q (w 0x1f2434e862f0f82 0x1c21884150052 0x1f342dd87bd0f86 0x16ec04780010f9e) (w 0xa600087cf0f9a 0xce1b68363123d 0x11e1e083cd0811 0xa40038033085a))) (q (q (w 0xc14183842c8067 0x1ae1588a8c80b3 0x11c21b84090756 0xa4019862f049a) (w 0x2092014c0070862 0x11ea019cb071412 0x11e02c842d0d46 0x166490811d0d01)) (q (w 0x134c09d81bf02bd 0x11c1b68363099a 0x16fc00183b700b2 0x1aa023c7cf0f82) (w 0x18bc3058047049a 0x1c21880010052 0xa62468520800f 0x11e159877b0af9))))) (q (q (q (q (w 0x10bc1b1836d0999 0xb1c03f4059828e 0x19bc4718a010e76 0x1c640e6813d087e) (w 0x2a241db86f7026e 0x1f043ab85c30006 0x1ef43e18415067e 0x2aec52c406b8f9a)) (q (w 0x2d62758227011f 0x11d4109817714b1 0x1f241c4848d0a22 0x111c3e281d3016a) (w 0x218c3de805903ae 0x10fc33a85d70cde 0x4dc38c813d039a 0x1f342e18003076e))) (q (q (w 0x1f1c3e087570f86 0x400387bf00d6 0x2a5c0a24059882a 0x37416380b100fe) (w 0xc1db813700b2 0x1ac3e387c10b86 0x43e187bf0f9a 0x161c0234059800e)) (q (w 0x27942294047849a 0x1641268007008e 0x10242fe8918808f 0x112a02cc559049a) (w 0x88419b815f02fe 0xedc46588810c1a 0x2a8400182c1058a 0x1a8c3e0836d0b8a)))) (q (q (q (w 0x1f0c200858f0f92 0x1c023855900b2 0x279c3dd40078002 0x400382f105de) (w 0x1e01e876e8003 0x262201ec2d501c9 0xba43044047804a 0x1ae178858480b3)) (q (w 0x11a203fc2470081 0x7ac16d40b1883e 0x118c0b240b58a3a 0x224412f83b8816f) (w 0x98c1dc40b98506 0x31e35f858f1122 0x34e09589fb0d25 0x204a06ec071025d))) (q (q (w 0x30c06e40df883a 0x3b6238858e81c7 0x5dc44e80e304e9 0x1ec487861b0d66) (w 0x3d612284b881c7 0x110207cc3b10c3d 0x53a07fc3830832 0x113439741018dca)) (q (w 0x8d4429818907e6 0x175432541039042 0x1b84086c4e504c6 0x6c06686e504ea) (w 0x16dc41085b30006 0x1b840868272821f 0x16cc001801b04ea 0x2002086c5b71042))))))) (q (q (q (q (q (q (w 0x17e42eb85110712 0x4f408680c3025e 0x20842d9810f0e5e 0x122c2c785070b6e) (w 0x122c268410f8b22 0xb7413181330b1a 0x84c4ef891103aa 0x62434885ff04e2)) (q (w 0xc00d87e91062 0x4462db88210b66 0x12dc2c683db0219 0x141c1f4811107f2) (w 0x2b3c2f3864a8223 0x16cc001801b0baa 0x2962089c5b71042 0x33c4f9811309c6))) (q (q (w 0x16cc001801b0fd2 0x432089c5b71042 0xc00d827502fa 0x4362db88210b66) (w 0x1fa408989f30d21 0x20842d980030036 0x163c08680cf0b6e 0x43c0388800821b)) (q (w 0x99c16d821313be 0x6c3b6810d02d6 0x16dc41085b30006 0x53a086c58f0a0e) (w 0x344364828b0892 0x9d413880d90562 0x88417085e70d06 0x1fa4086811102fa)))) (q (q (q (w 0x20842d980030036 0x40c2a8410d8b6e 0x1a442ff89df0f96 0xc00d82351062) (w 0x20043f485b71042 0x40e2d9876d1026 0xd6c045410d821a 0xb940f0864b04ce)) (q (w 0x434426822705b6 0x20842d980030036 0x562045c1030b6e 0x1b9425c814f0452) (w 0x89c17082bf06b6 0x156c2c7410f830e 0x19c448385a10a8e 0x37c1c080930882))) (q (q (w 0x17a40f5874b0a3a 0x22c106810f0c96 0xa742cf813300ee 0xb9416d82e110aa) (w 0x213411381030802 0x1fa4001801b021a 0x22e41085b70b66 0x146c09484f70d45)) (q (w 0x37e0b484b10922 0x2fa081c00d1441 0x4841e5826101b6 0xa6414b804f0246) (w 0x1ba2086c105001a 0x1a64269410f8712 0x2b612580ac8223 0x2600780090679))))) (q (q (q (q (w 0x1bfc40e88d30ec1 0x44e25182ea801f 0x34e1cb80d30f7d 0x21e2668361010d) (w 0x1c9a08ac17d14b1 0x107c0e2411d9376 0x4de227820e8253 0x150a08ac2210229)) (q (w 0xb6a09dc26704be 0x4fe1988683061e 0x256c0be81b30105 0x5cc156813e8283) (w 0x51619f8a888287 0x1dac3af85270ed1 0x1cd43ae87570ec2 0x5261c98440828f))) (q (q (w 0x5460b785671565 0x2741d880450c75 0x19a41a8859314fe 0x22b4484812d0032) (w 0x220c19180e91456 0x5443d40198c42 0x26e04d82e0808b 0x5f4417833101c9)) (q (w 0x3962b48622813b 0xd2a04ec09d04e9 0x9c40be82ad1236 0x90c13681f6825b) (w 0x2b441787e7025a 0x27dc104412d813a 0xa5441787e700a6 0x27bc10441578532)))) (q (q (q (w 0x9b40ab86c9004a 0x2b409682950486 0x2b604e882f0fce 0x1f9c156895b0011) (w 0x2605681af105e 0x24103820314b1 0x2942004c0ad0fce 0x2743f381bb040e)) (q (w 0x83c2ef8270813b 0x2b404e87e7105e 0x61c072864c813b 0x2b40dd8009013a) (w 0x33c068864c8013 0x6e4011895e813b 0x26e04d82dc8047 0x22b2056c8eb0c09))) (q (q (w 0x23ac09840e58b7a 0x184a096c60501d2 0x85c05e415792ba 0xbcc21084250432) (w 0xe4c24788fd112a 0x54c3b4894d0292 0x1d9c3b087710eda 0x1d8c3a886f10ed6)) (q (w 0x175c47a89790eb2 0x21ec33786e71346 0x15d404540bd8066 0x56e192844082a7) (w 0x29620afc06f12ad 0x54c40d417f85f6 0xc4169800312ba 0x65e019818f805a)))))) (q (q (q (q (q (w 0x5fc099806d0186 0x12cc56782db03b6 0xb9453381610342 0x5fe2c8826d049a) (w 0x261c04080530531 0x7419882af03be 0x90c0bf81a9869a 0x6a20bfc965004a)) (q (w 0x6a64b280250486 0x6ae25583dd090d 0x21ac04080531361 0xb6a040cacf130e) (w 0x26c0ba8133032e 0x259403680c30102 0x5fc0d481ab05ca 0x96126826d004a))) (q (q (w 0x884341828b0415 0x9613681a9004a 0x12dc17f8333151d 0x206121824d02ca) (w 0x12bc2e284010fcd 0x5c38a813d0efe 0xf6c2c784230f0e 0x18dc17d80c31296)) (q (w 0x2524126864102a6 0x4dc125826d02ba 0x92c085826d0486 0x26840ab410b804a) (w 0x261c56741578006 0x8e416b814e82bb 0x10044ed8acf154e 0x5760ae81758576)))) (q (q (q (w 0x4cc02f898705c1 0x65e4a7881a82ff 0x5764b2815d0061 0xa085c0d10215) (w 0x7d410441a98066 0xf3c21141ab93ee 0x26c40d441ad93fe 0x90c12581aa8353)) (q (w 0x42c4b2801104da 0xb4401841af804a 0x35c082814e837f 0xacc56782dd130e) (w 0x259408581af037e 0x148411c89e281af 0x3642c8848b0342 0x4e416e8213130e))) (q (q (w 0x1e8c3aa82b3159e 0x1e9c01887390f62 0x92c0128a410356 0x42c008826d0486) (w 0x9606b896505a2 0x1e40918017017d 0x1e64b285910966 0x1e4351842b0219)) (q (w 0x5a40278ab30aca 0x139c08282930532 0x1a5a027c9650022 0x140203cc59112ca) (w 0xb441ed80790f1a 0x13c4568834c80f3 0x442d880790686 0xf6c2c785650b22))))) (q (q (q (q (w 0x4608589650486 0x164203cc1c10221 0x2cc40840d78a62 0x201a06cc76b108a) (w 0x14843b0881d0166 0x14843b040b381b2 0x2214059807b0ed6 0x1ffc05787f48167)) (q (w 0xd340f782130166 0xa64073804d01ae 0x10542c8848b06ba 0xf6c2c785a500f2) (w 0x7c4027801112ca 0x92c12182d1004a 0x14c414940118216 0xf6c2c880110522))) (q (q (w 0x182008c9650216 0x2fa026c01113fe 0x4842c780db0796 0x90c12581ad0246) (w 0x1e60d082da809f 0x934008824302ca 0x2ce54b80b2817f 0x25b405980330321)) (q (w 0x6d4245829901ce 0x19c02740b382ca 0x2fc1a680b3020a 0x42c121824d009a) (w 0xd74012896505a2 0x259c16d404d8022 0x13e4b284ab069a 0x16c02780790101)))) (q (q (q (w 0x59402681c10532 0x42c121824d0022 0x12ac0c7401185a2 0x1fd4099834d00f6) (w 0x6a404d89d7005a 0x259406181650066 0x7c4008828d0516 0x93412182d1004a)) (q (w 0x632008c0110566 0x14008827504a2 0x9612682430302 0xc04182839b0c79) (w 0x13443f803c809b 0x4401281bb0452 0x1640c484e2804b 0x13405b803c809b))) (q (q (w 0xf60088243049a 0x1392026c01104e9 0x1344b2804f8396 0xb2202cc011049a) (w 0x5c404d801d002e 0x9401e80590572 0x6040278274804b 0x44121824d069a)) (q (w 0x13e53087a6807b 0xcc0c580030f0d 0xaa4012827502ba 0x92c126801110fe) (w 0x96198801702d2 0x166018801f0035 0x7a44c381751485 0x5a4121824d003a)))))))) (q (q (q (q (q (q (q (w 0xcc400b82af02e2 0x15c42fd87f480b7 0x208c3b088210dfe 0x4cc4428003004a) (w 0xcc018898701ce 0x21fc00e89db05ba 0xabc1988171049a 0x22140ab401d80b6)) (q (w 0x16e06886c8804b 0x28fa033c56b05f6 0x132c1ea8235004a 0x19c4d581191362) (w 0x1f7c24b895f09ce 0x261c0618011029e 0x5fc16e82db0746 0xd343418a45002e))) (q (q (w 0x90c12682b3122e 0x30c4ae4011803a 0x22143b0827500de 0x15c44c3819b0dfe) (w 0x208c41088190cee 0x74121824d0006 0x4cc16d80110372 0x23f4405402585ba)) (q (w 0x123428886b111b2 0x2442e68393104e 0x2423088351032 0x244c09f82250442) (w 0x7412180250062 0xb7409980110372 0x285a012c2db0426 0x291411386770006)))) (q (q (q (w 0x7412182db004a 0xea012c0110372 0x934033c003110a 0xac414e80110372) (w 0x1ed4078850480f3 0x1e9c38b804f0e72 0x5c03c801b0f6e 0xac414e8011049a)) (q (w 0x88c55b8038809f 0xe6145804f044e 0x209c15b84db051d 0x1042e6823d0ae2) (w 0xd343cd864b0436 0x88421a40418476 0x90c12680090082 0x2403380308013))) (q (q (w 0xa7414582b10072 0x6e400e824d004a 0x1eb401e40098022 0x7400880090aee) (w 0x50c0be852e8013 0x59c08985568023 0xab415281c10152 0x44297818d12c6)) (q (w 0xe6401585770f5a 0x24138891b04e6 0x1e1c057894a803b 0x100448e80a90c9a) (w 0xe64008801d0566 0x9c43d6891b04e6 0x19b200ec0090aee 0x2a43c3894b04fe))))) (q (q (q (q (w 0xe64139801d123a 0x12bc3fa40258012 0x208c40d85730186 0x4cc02c802d0006) (w 0x14bc0c1819b05c2 0x9415982ad0372 0x9c448d801d0022 0xefa008c00904e6)) (q (w 0x15415b882f006a 0x29c05d81bd0402 0x15c441c808d02ee 0x119c2308a110c96) (w 0x209c41a816d02e6 0x20bc47e8090804b 0x89c112880b0272 0x6ec14d81030eca))) (q (q (w 0x1b6c46c802502b2 0xac43a2842706fe 0xe641398271053a 0x1184508864b0fba) (w 0x20e40b6891b02e6 0x32c23384650b9e 0x20d42e180030f56 0x942e082da804b)) (q (w 0x20642e180030f56 0x740048011106a 0x761138ab68023 0x32c22c86e50399) (w 0x98c012c0150022 0x1ad44e181331242 0x4400a85d51196 0x181a015c5ad0d06)))) (q (q (q (w 0x89410a802d936a 0x98c09980cb1242 0x16b42b086b51386 0x14ba01ac5b1082a) (w 0x1a0c01580350baa 0x22d40e4402b922e 0x5f40d9820b14b2 0x23e429740358442)) (q (w 0xb1416382c1006a 0x2962015c0110056 0x8840be85e700d6 0xb142d382c10a5e) (w 0x26d40ad403988ca 0x4cc26c85c3007b 0x1ad44e182250426 0x4401580391242))) (q (q (w 0x106138832d082a 0x1b44da88df025d 0x1dac00a809d139e 0x4cc2e180410f92) (w 0x9d406189c3044a 0x24841318afd0d6a 0x1054008802b0072 0x1d4a020c271065a)) (q (w 0x13e17882ed05f2 0x28c13585a500d1 0x324139814f014e 0x226202ac1ed048a) (w 0x26d42878215004a 0x13c41b68021065a 0x84c35a81330b86 0x270c0208189044a)))))) (q (q (q (q (q (w 0x1364341852f1242 0xac008803908ca 0x14409181008043 0x9a422a84d71322) (w 0x53a012c5af0ac2 0x1694135811b01aa 0xf2012c273004a 0x1404012832d082a)) (q (w 0x84c09985c30042 0x80402780550312 0x89402081871242 0x1a0c29786b51386) (w 0x4401c846509b2 0x26d431040218056 0x4cc012832d082a 0x3743b54025802a))) (q (q (w 0x16e406187ff113a 0x9457e826304e6 0x1f24383805d002a 0x80402780550042) (w 0x89402081870312 0x1ad44e181331242 0x1a0c23285c30a5e 0x1754008802b0072)) (q (w 0x30c095876e8043 0x3ec42940258266 0x9cc370807f1082 0x19ec337889d004a) (w 0x257c427870b0292 0x270c0998921044a 0x5434184df0d6a 0x175400880210f9a)))) (q (q (q (w 0x2bec01c80348057 0x9411a88ae807b 0x16bc13980cb0ac2 0x540158415065a) (w 0x24844af86b50f9a 0x175401e868309be 0x1dba012c0210022 0x443e6802501fa)) (q (w 0x8601088150042 0x1dbc07e86ad1005 0x13f4099814b0e16 0x1f3440a841b002a) (w 0x8442b81b90022 0xecc2958240804b 0x106c29483270142 0x19c407f402b8546))) (q (q (w 0x117c42980f90156 0xa8c20d88330142 0x19e201ec23b01e6 0xf400c40419166) (w 0x1b9439883f11006 0x1dbc003823b0082 0x1e543f588330372 0x1d3442b841b002a)) (q (w 0x93a003c0110f9a 0x6e400389b70056 0x1d3407988570546 0x1dba003c0110f9a) (w 0x943a680070272 0xda003c021102a 0x9609982e1044a 0x14bc22183050d19))))) (q (q (q (q (w 0x4cc23584dd0b46 0x1e6c46586e30bae 0xd2c2e686af0ae6 0x13742d183190436) (w 0xedc099846b004a 0x181c1c483588057 0x17343578573006f 0x86c00a841b0696)) (q (w 0x168c465879b0632 0xac1db846b09ba 0x179c3128a58807b 0xda020c22102fa) (w 0x7441788cd047e 0x5420d852f08c6 0x104465879b0436 0x15c4545808a803b))) (q (q (w 0xb6c112802c806f 0xb6372835b04be 0x13e00a8007006e 0x1b8412382151105) (w 0x544fd80c304e6 0x14621f867b113a 0x2ad404582470195 0x23640288883023e)) (q (w 0x62028c015087e 0x52c433870f0ae6 0x1bb411282e10d22 0x1c9407e838d0d5a) (w 0x1c7438d87130e22 0x1c0dc805107e6 0x7402780150042 0xedc01080070056)))) (q (q (q (w 0x1b1440240198022 0x3143b8870d01fa 0x25b401e885d0296 0x7400a80190836) (w 0x840dc80070056 0x24f200cc011076e 0x123408787c50616 0x1ef448780710916)) (q (w 0x248437b82130f92 0xf415f814b05b6 0x10fc33a85d7003a 0x6e400c87cf0836) (w 0xedc01080070056 0x1164069403d8022 0x32c16d89210186 0x44123813b04e6))) (q (q (w 0x126421c849e809f 0xa9c3de819906aa 0xe7c1e185810b3a 0x1f2c2a48571022e) (w 0x3ac1ce8411009e 0x95401e873b155e 0x22743bb87b9003a 0x241c33788e30cf6)) (q (w 0x10fc339886d0ce2 0x6e400c87cf0836 0xedc01080070056 0x4400c87570022) (w 0x1f141098028807b 0x97c37087c905b6 0xb437280cd003e 0xf40e687bd006e))))))) (q (q (q (q (q (q (w 0x7400c87cf0836 0xedc01080070056 0x5141f640198022 0x7ac4d286f70106) (w 0xb8416d8757029a 0x6e40e687bd114a 0x443e7841b043a 0x2b4c3e3401d8042)) (q (w 0x1cec0758a010822 0x1ef410e85e905b6 0x10fc33788e30eae 0x643e7841b003a) (w 0x840dc80070056 0x177200ec011076e 0x1cdc0ff4029843a 0x5445686071212))) (q (q (w 0xe0405a402d80da 0x1c0dc802d0c0e 0x54014821d0042 0x8743488ab4805b) (w 0x221c2ce8842806f 0xe042bd851d09b2 0x241c3378441087e 0xdc39b85f50be6)) (q (w 0x22c3128573043a 0x53439440378ae2 0x68c330403d911a 0xfcc348803c809f) (w 0x17cc3378441087e 0x18942b9821d0e6e 0xb401b85710116 0x6e4003802900da)))) (q (q (q (w 0x18c027403d8042 0x1da410584470eba 0x1dac1b881890b9a 0xdc01e8771156a) (w 0x10400381b9005a 0x1b410e80210022 0x17a44b640298052 0x7417080210052)) (q (w 0x840158019043a 0x6600883b7000e 0x1a4400ec5731019 0x8742b8808b0c4a) (w 0x1f5c10e86908053 0x204448480e48057 0x1d7c242806d07c6 0xb6c01281eb134a))) (q (q (w 0x1efc00a802b0bd2 0xa410e8041102e 0x4cc2d180248053 0x840148006804b) (w 0x62456040298022 0x74456402b843a 0x6401081b90056 0x2142016c00703e2)) (q (w 0x168422088050712 0xde28b854712da 0x7ac28e83810249 0x19bc2fa8907006e) (w 0x9414e85e90be6 0xb6c0f0820b0baa 0xb6484802d043a 0x25bc14384bf1095))))) (q (q (q (q (w 0x1b04074847506f6 0x210c24583810126 0x14743e7874f0ee2 0x3842df8a2f0a36) (w 0x62401685b30066 0x2694105806d02ee 0xb8414e81e103d6 0x195416d85d50bd2)) (q (w 0x17dc2fc88e9137e 0xb610e80110bea 0x1f3c3a78ae50ee1 0xe0428e81fe806f) (w 0x54c017875e807b 0xf42208621024e 0x8740b48ae50ece 0x1b40f5829d0bd2))) (q (q (w 0xbe21385bf134a 0xbc3ab86310f7d 0x17a44d2806d006e 0xf8c39a402f8baa) (w 0x2694036802f0e76 0x9410581890bd2 0x87400882db03c2 0x79455d402d805a)) (q (w 0xa2017c137041a 0x1ef2014c1f10032 0x168436d88d91272 0x109c28b87c90a8e) (w 0x943e7873b003e 0x17542f48a59053a 0x16d43dd802905b6 0x874008802d002a)))) (q (q (q (w 0x145c0198a76803f 0xa60498100804b 0xa428e896d0049 0x23a448386050476) (w 0x1d840368ae50bea 0x269441287430266 0xb8452c829d03d6 0x87416d85d50bd2)) (q (w 0x7c3e080150fb6 0x15cc45740258022 0x1d8440d806d15ca 0x1a443a18133134a) (w 0x8742f482e105b6 0x443e080150fb6 0x7c012895f1046 0x5c40b7802e8053))) (q (q (w 0x12404f402d843a 0x8c16282cb09f2 0x5c404740238372 0x9401487db043a) (w 0x22bc39b402f803e 0xbc0f582df0266 0x1b400887c1002a 0xa40118807005a)) (q (w 0x87400f87db004a 0x206a014c01f0ec2 0x208c01485730056 0xea00fc01f004a) (w 0x6e42b98129002a 0x206c40380611046 0x20943a180cb04e6 0xb0415f825f04ce)))))) (q (q (q (q (q (w 0xd433b87c1053a 0x1fd2012c01f0022 0xa640380150656 0x1d84014832f0065) (w 0x207c12380cb1036 0xa43b0402b8266 0x16b42b389370053 0x4cc014402d8266)) (q (w 0x206c01680330053 0x201a016c213103e 0x134c22b402f93f6 0x11c36480570626) (w 0x3f414481a30422 0xbc2fa88e9100e 0x1b8411d80c30ec2 0xac01681890196))) (q (q (w 0x84c11281330dfe 0x9449082db05ba 0x1f6c00f80350cee 0x206a012c0110f82) (w 0x142c245846f127a 0x1c417b85fb06fa 0x19da015c6ff0fea 0x7c113815503ba)) (q (w 0x14941e8852e805b 0x207c015803312be 0x3440a78787005a 0x33c1f283db019a) (w 0x136400a8819003e 0x17e432a85d7004a 0x3f409980c3005e 0x443e08761100e)))) (q (q (q (w 0x91c22b85cc8057 0x62406580ed139e 0x1f407a8166805b 0x23a414381a3041a) (w 0xa740748a0b0bea 0x52c00582db0e86 0x4cc3b0802b044a 0x45433b80110f82)) (q (w 0xae061801f0fb6 0x15cc23f85d70dc5 0x24444c2881b1046 0x207c109893f04ce) (w 0xc6417082dd104a 0x443e081f10d6a 0x19dc01284d91032 0xbe00f87db022a))) (q (q (w 0x84c02286a708fd 0xb6c0a98823126e 0x91c40d881f1102 0x1b841ad826304be) (w 0x19dc017802b04e6 0x1f0401284d9022a 0x9600f80110fb6 0x175c4bc83bb01dd)) (q (w 0xae11a86e711ea 0xac017c0150f7d 0x84c1128201047a 0x84003801912be) (w 0x91c44082db08aa 0x8ec1ad826304be 0x4413a82730dc2 0xae012801f03e2))))) (q (q (q (q (w 0x204424689b50a21 0x203400e86e70bae 0x1c00c895f005e 0x84c01281f10022) (w 0x2f200ec225044e 0xbe01980150c3a 0x1ef43e3841b0289 0x1f3c3df86f70eae)) (q (w 0x54c100823d005e 0xf6c53d80ed08aa 0x7c008803307c2 0x741128227004a) (w 0xbe099802b0186 0x203201bc3db07a1 0x210c44687670132 0x7401b802f0f8a))) (q (q (w 0x940088227044a 0xbe099802b0186 0x205c4098a6b022d 0x163c00380190372) (w 0xf6c066896d0276 0xa7415f826707c2 0x7c401789c305b6 0x1e099802b004a)) (q (w 0x48a017c0cd0055 0xb4029869d0096 0x3b40b380210976 0xf941ed80d1127a) (w 0x894130802f029e 0x32c4888347044e 0x1c0c489490d22 0x5cc0b580250056)))) (q (q (q (w 0x24444c2801c800f 0xb8416e893f04ce 0x7c40b980070632 0x2c03a8140800f) (w 0x88401a8039059a 0x15dc3d6852f0d06 0x6402080128017 0x7c4008800b0042)) (q (w 0x1e0038025003e 0x1bfc3b0806f03f1 0x2b14001881d0f82 0x14d40b285390066) (w 0x8ec0bb819f0b1a 0x1c1db827304ea 0x1bfa005c29d0022 0x206c03a88590052))) (q (q (w 0xc16687c1103e 0x299c0d0803305b6 0xedc1ed85910922 0x15dc3d6852f000e) (w 0x216435b40138022 0x207c40386ff0346 0xc309823d0f82 0x1c1db803309fe)) (q (w 0x5e406f40198022 0x1d40058019075a 0x59416d8539059a 0x9d40cf819b0b1a) (w 0x4cc4a1801304e6 0x1eb42978011000e 0x66c16c400b8aee 0x14bc005816105c2))))))))) (q (q (q (q (q (q (q (w 0x752005c5770f5a 0x4e0ce819b0112 0x1eb429782d90a49 0x6600580110aee) (w 0x17bc28482cf0d79 0x116c0cb8533034e 0x207c40d8821103a 0x4400383b70f82)) (q (w 0x1ffc03d851e803b 0x54c00e401f8f92 0x8ec00f80af1036 0x2b141ed8273028e) (w 0xd5c2a385a70326 0xa741638019130a 0x4c17082db0266 0x2c2008525033a))) (q (q (w 0x4400383b70a5e 0x1fd2005c5770f5a 0x165c02f40139306 0x18b448480130266) (w 0x201c3b080fd050a 0x1c1db87c1002e 0x166c20940198022 0x75441280330a72)) (q (w 0x10540bb85b104e2 0x175c30b8a7f03fa 0x17d42fc8339125a 0x3c0098967099e) (w 0x7a41098133002a 0xb743b0806f03be 0x1c1db87c1103e 0xb6c11586ff0022)))) (q (q (q (w 0x76403800b053a 0x1bfc42c805f02bd 0x2b14491803e803f 0x17d447486a5103a) (w 0x7ac0748a0b104a 0x1d0c09982c503c2 0x8ac05282e105b6 0x1f0400b83b7003e)) (q (w 0x5a4448881f0022 0x30c1388177000e 0x7400c823b04e6 0x2b9200cc7610016) (w 0x1fd4316807b1212 0x224411d87610c0a 0x4cc16189cb0e86 0x41c17082db104a))) (q (q (w 0x1f0400a8019045a 0x5a40038011076e 0x287411740198016 0xb0c4e5814f0772) (w 0x8b408382db0fe2 0x27542df8169002e 0x1c1db80190006 0x186200ec00b0022)) (q (w 0x5dc0fe8811092a 0x2a8438381d500de 0xb6c10981e90456 0x7401987c9058a) (w 0x275409985b5015e 0x1c1db80190006 0x1daa005c00b0022 0x4400383b7015e))))) (q (q (q (q (w 0x2e00c800b003a 0x663b089350005 0x25b416284f30b61 0x2074032833914fe) (w 0x15cc000881b0a76 0x201c08f88ad1042 0x2b942fa8909125a 0x1c8c3e08743026a)) (q (w 0x763fa807b1046 0x47c19c80651041 0x3c07e89090f22 0x206c37f8807012e) (w 0x216402f82f7076a 0x250c3fa801d014a 0xedc41180170f82 0x4cc1fb805e803b))) (q (q (w 0x7c4a18a2a803f 0x6440f801d0cee 0xedc005895f0006 0x8600380170022) (w 0xa7401080c30239 0x1d0c074823105b6 0x207c00e867700ea 0x257c00187c10032)) (q (w 0x4400383b70016 0x23a411d825a8043 0x25c0c185f504e2 0x15cc40d87f5100e) (w 0x1d416d829d0042 0x7c41187c10462 0x6440f801d0cee 0xedc005895f0006)))) (q (q (q (w 0x8600380170022 0x38c007848b149d 0x1fd417b88070306 0x15cc2b8881b1042) (w 0x4a012c6ff1046 0x944038029915e 0x19dc00f802110b2 0xc3e0881f003a)) (q (w 0x644a1801712be 0x4400383b70016 0x9642288a26803b 0x26cc0b187428043) (w 0x4cc02f8135003e 0x441db800b0032 0x1c00b8723003a 0x9601188ac803f))) (q (q (w 0x2a52015c2370fb6 0x69c138881d033e 0xa7414282870476 0x19dc0bd82db131a) (w 0x744a182370056 0x17d4474890901fa 0x2c00c88070026 0x1c1db87c1003e)) (q (w 0x6e4456402b8022 0x236c522814f058e 0x242400e89430cee 0x5c00f88070026) (w 0x2c00c802b0f82 0xae0088007076e 0x2424015822d0049 0x644a188070026)))))) (q (q (q (q (q (w 0x1f6c00e83b70016 0x7c00380110f82 0x13bc043851c804b 0x842288677045a) (w 0x1fd4403853b103a 0x15cc2b8881b1042 0x1f04411801f004a 0x1c1db800b0032)) (q (w 0x8a00fc01d0022 0x44cd4021845a 0x6141ca81930abe 0xb1c0a78233128a) (w 0x236c00b81b9148a 0x1fb441a80210a5e 0xedc00f80030b86 0x7400580070022))) (q (q (w 0x21241b782768003 0x1d3440a841d0002 0x14bc522829d058e 0x1fb441a87cd0042) (w 0x7c00185c30372 0x441db800b003a 0x263c17a4001800e 0xc2e187cd102a)) (q (w 0x3c403401d876e 0x8dc00c801d0f82 0x270c20081330426 0x692007c3b70d6a) (w 0x1ccc03d813d010a 0x38457587710f9e 0xedc00185c30b7e 0x7600380170022)))) (q (q (q (w 0x1d0c009813309b9 0x135403d80b1010a 0x207441287f5034e 0x743e08761100e) (w 0x40038011076e 0x1c008800f0a0e 0x23ec4ab400f8002 0x9cc0bb80c30032)) (q (w 0x84c11b826304e2 0x270c200813315ae 0x41db86b50582 0x10a009c011000e) (w 0xffc27684a308aa 0x5ac06383db0d46 0x760bc817302de 0x7400fc16b062d))) (q (q (w 0x41db80030372 0x44003800f0026 0x2e43318042803b 0x7c0ca858d08aa) (w 0xa200fc16f02d6 0x1f041db82dd0266 0x208c2b880070022 0xa7415f803a8043)) (q (w 0x1d844a188210042 0x21cc00f81b9100e 0x440038001003a 0x2242009c00f0026) (w 0x21cc00982470866 0x40b58007003a 0x1384217400f801e 0x16b42d7810909e2))))) (q (q (q (q (w 0xb042b381510aa6 0x4003895f0066 0xacc04d4013801e 0x17241ac401d85ba) (w 0xb4c3d1817d0662 0x260048271004e 0x2600480071285 0xb8403b81e700fd)) (q (w 0x9c42bb83f705ba 0x860568a0a803f 0x2b7413883330d09 0xb72011c2470c4e) (w 0x52c0604025927e 0x6a013c2bf09ba 0x2400380130322 0x6e02682708013))) (q (q (w 0x7a014c01515c9 0x54096401d803a 0x16bc0018872803f 0x2ac2fa83e28057) (w 0xec03d8135048e 0x3cc15180150032 0x1c8c41287c1100e 0x5c001896d0e86)) (q (w 0x40038031004e 0x240dc800f0022 0xb0401583b6802f 0x660088001000e) (w 0x5c00c800f12bd 0x21940bb8094802f 0x185c28681fd0916 0x1ec01485f90bae)))) (q (q (q (w 0x4cc10984d90ec2 0xb0435a89c30b5a 0x207c01387430012 0x1f0400a800110e6) (w 0x4400383b70006 0x1c013843112be 0x5e00780170002 0x163a00cc5d90261)) (q (w 0x2164449402b84ce 0x78c209402d8dfe 0x4cc04b85f90bae 0x5c2b386b50582) (w 0xc3e0881f0012 0x2c0098007076e 0x2a017c011002e 0x1392019c01702de))) (q (q (w 0x5c2bb889100fe 0x5ac0054035805e 0xce00b8033006a 0xcc138805b04e9) (w 0x4c01880030fb6 0x9c0054033805e 0x1d8403d801f0e86 0x9d411d87c10186)) (q (w 0x5c00482710036 0x4c0188003104a 0x914005401b805e 0x62c3c384b9002e) (w 0xc400180330036 0x7e003802f0026 0x8c1d380610a25 0x1400b8001000e))))))) (q (q (q (q (w 0x8e008801f001a 0x5f4013c2670c71 0x1f42bb87ad130a 0x5c11282db003e) (w 0x6c416640338046 0x52c019893f0412 0x89403e82db05c2 0x44011801f005e)) (q (w 0x1d8401087428067 0x7411d80c30296 0x1f0400b827104ea 0x5ac0b480f6803b) (w 0x209400e818d1452 0x4401980310006 0x1401780130046 0x66c013401d803e))) (q (q (w 0x1eb44c28a29040a 0x2a010c0050aee 0xb741708021004a 0x7c00b801d0266) (w 0x1e003801a8017 0xc2c1d3886f0969 0x122c1be858d0b22 0x1cc30c861b0cae)) (q (w 0x1bfc17b84e9005a 0x240bb801710b2 0x1f0400a8825103e 0x1c0c480310006) (w 0x6e009802f0016 0x1d8403d85d90051 0x6200ec0150266 0x1d8400a807b01d2)))) (q (q (q (w 0x7416e8a710186 0x140c181b70e86 0x15dc3d6801f001a 0x4c00187c10036) (w 0xbc00581890062 0x5c004800702ee 0x5dc004801d11e2 0x6c0db87430f82)) (q (w 0x7c00680050306 0xc00b85770f5a 0x2c00381890062 0xaa00ac013005e) (w 0x8ec139800107b6 0xa42fa88e90c0a 0xb843b0813300f6 0x2400a821305b6))) (q (w 0x6dc3a187c1104a 0x3400281830036 0x5c2bb87ad003e 0x1c0c480310006) (w 0x44009802f0016 0x1e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h55 h61 h91 h92 h96 h107 h111 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u95 := (R u127 (R u111 Z3262 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have u79 := (R u127 (R u111 (R u107 Z2427 107) 111) 127)
  have good : Claims4 f s1314445 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4111 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1156,Z2269,Z3489⟩,⟨(R Z347 u79 79),Z1464,Z2636,Z3774⟩,⟨Z638,(R u98 Z1737 98),Z2802,Z3911⟩,⟨(R u91 Z951 91),Z2011,Z3092,(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4138 u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u96 Z1213 96),Z2341,Z3551⟩,⟨(R u1 Z426 1),Z1509,Z2673,Z3813⟩,⟨Z721,(R u34 Z1802 34),(R Z2911 u128 128),(R Z3930 u109 109)⟩,⟨(R u82 Z1009 82),Z2074,(R Z3200 u61 61),Z4021⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4156,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1259 u27 27),(R Z2459 u47 47),Z3637⟩,⟨(R Z510 u66 66),(R u96 Z1539 96),(R (R Z2721 u55 55) u61 61),Z3848⟩,⟨Z790,Z1867,(R (R Z2960 u123 123) u125 125),(R Z3951 u109 109)⟩,⟨Z1069,(R u98 Z2148 98),(R u63 Z3269 63),(R Z4056 u112 112)⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),Z3706⟩,⟨(R Z614 u92 92),(R (R u96 (R (R Z1657 u92 92) u95 95) 96) u128 128),Z2767,Z3881⟩,⟨(R u18 Z891 18),(R u98 Z1932 98),Z2998,(R (R Z3972 u79 79) u112 112)⟩,⟨(R u82 Z1107 82),(R u111 (R u107 Z2209 107) 111),Z3378,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4125 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1176 u95 95),Z2285,Z3496⟩,⟨(R (R Z352 u79 79) u103 103),(R Z1473 u61 61),(R (R Z2646 u119 119) u123 123),Z3789⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 (R Z1745 u66 66) 98),Z2874,Z3915⟩,⟨(R u91 Z961 91),Z2019,Z3111,Z4004⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4143,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1218,Z2374,Z3591⟩,⟨(R u65 Z446 65),(R Z1521 u32 32),Z2681,Z3827⟩,⟨(R Z746 u47 47),(R u98 Z1827 98),Z2920,Z3934⟩,⟨Z1043,(R u107 Z2093 107),Z3222,Z4026⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4160,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1268,Z2499,Z3651⟩,⟨(R u91 Z541 91),Z1545,Z2732,Z3860⟩,⟨(R u96 Z815 96),Z1888,Z2966,Z3957⟩,⟨Z1074,(R u98 Z2157 98),Z3318,Z4061⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1334 82),Z2594,Z3739⟩,⟨Z621,(R u34 (R u1 Z1669 1) 34),Z2779,Z3885⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3013,(R Z3976 u79 79)⟩,⟨(R u82 Z1115 82),Z2223,Z3399,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4129 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3525⟩,⟨Z378,Z1490,Z2654,Z3800⟩,⟨Z693,Z1765,(R Z2884 u55 55),(R Z3919 u79 79)⟩,⟨(R u18 Z971 18),Z2028,(R (R (R Z3122 u92 92) u123 123) u128 128),Z4010⟩⟩,⟨⟨⟨Z150,Z4148,Z150,Z150⟩,(R u96 Z1225 96),(R (R Z2378 u109 109) u112 112),Z3602⟩,⟨(R u65 Z452 65),(R u96 Z1529 96),Z2691,Z3831⟩,⟨(R Z750 u47 47),(R u98 Z1837 98),(R Z2933 u61 61),Z3938⟩,⟨Z1052,(R u34 Z2119 34),(R (R Z3227 u125 125) u128 128),Z4030⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4164,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1280,Z2525,Z3680⟩,⟨(R u107 (R u91 Z558 91) 107),(R u63 Z1569 63),(R Z2749 u119 119),Z3868⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1906 34),Z2977,(R Z3961 u79 79)⟩,⟨(R u18 Z1081 18),Z2166,Z3325,(R Z4079 u103 103)⟩⟩,⟨⟨Z309,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),Z2608,Z3759⟩,⟨Z626,(R u98 (R u65 Z1695 65) 98),Z2787,(R Z3897 u79 79)⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),(R u63 Z3019 63),(R Z3980 u79 79)⟩,⟨Z1129,Z2241,Z3458,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4134 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1201,Z2331,Z3542⟩,⟨(R u1 Z408 1),(R (R Z1497 u95 95) u125 125),Z2665,Z3806⟩,⟨Z701,(R u107 Z1792 107),(R (R Z2906 u119 119) u128 128),Z3924⟩,⟨(R u18 Z985 18),(R (R Z2058 u103 103) u112 112),Z3195,Z4015⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4152,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1231,Z2453,Z3620⟩,⟨Z472,Z1534,Z2697,Z3839⟩,⟨Z781,Z1852,Z2947,Z3943⟩,⟨Z1059,(R u34 Z2131 34),(R u63 (R (R (R Z3247 u47 47) u55 55) u61 61) 63),Z4051⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1297 18),(R u34 (R u18 Z2551 18) 34),Z3688⟩,⟨Z598,(R u96 (R (R Z1653 u92 92) u95 95) 96),Z2753,Z3877⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1916 34),Z2992,(R Z3967 u79 79)⟩,⟨(R u18 Z1089 18),(R u111 (R u107 Z2201 107) 111),Z3337,(R Z4085 u112 112)⟩⟩,⟨⟨Z318,Z1410,(R Z2620 u55 55),Z3763⟩,⟨Z632,(R u98 Z1731 98),Z2794,Z3905⟩,⟨(R Z938 u27 27),(R (R Z1979 u47 47) u55 55),Z3073,Z3986⟩,⟨(R Z1151 u55 55),(R u107 Z2257 107),Z3464,(R Z4107 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4112 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1158,(R Z2275 u112 112),Z3491⟩,⟨(R (R Z348 u79 79) u103 103),(R Z1469 u61 61),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨Z650,(R u98 Z1739 98),Z2804,Z3912⟩,⟨(R u91 Z952 91),Z2013,Z3093,(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4139 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1215,Z2342,Z3553⟩,⟨(R u65 Z434 65),Z1510,Z2678,Z3816⟩,⟨Z722,(R u34 Z1810 34),Z2912,(R Z3931 u112 112)⟩,⟨Z1023,Z2083,(R Z3201 u61 61),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4157,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u91 Z1262 91),(R Z2460 u47 47),Z3639⟩,⟨Z512,(R u96 Z1540 96),(R (R Z2722 u55 55) u61 61),Z3849⟩,⟨Z792,Z1868,(R (R Z2961 u123 123) u125 125),(R Z3952 u112 112)⟩,⟨Z1070,(R u98 Z2151 98),(R u63 Z3270 63),Z4058⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3733⟩,⟨(R Z615 u92 92),(R u34 (R u1 Z1663 1) 34),Z2768,Z3882⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1936 98),Z3001,(R Z3973 u79 79)⟩,⟨(R u82 Z1108 82),(R u107 Z2211 107),Z3380,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4126 u109 109),(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1177 u95 95) u119 119),Z2294,Z3500⟩,⟨Z353,Z1478,Z2647,Z3791⟩,⟨(R (R Z668 u79 79) u109 109),Z1746,(R Z2880 u55 55),Z3916⟩,⟨(R u91 Z963 91),Z2020,(R (R Z3118 u123 123) u128 128),Z4006⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4144,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u96 Z1222 96),Z2375,Z3594⟩,⟨(R u65 Z447 65),(R Z1526 u32 32),Z2682,Z3828⟩,⟨(R Z747 u47 47),(R u98 Z1828 98),Z2922,Z3935⟩,⟨Z1044,(R u107 Z2106 107),(R (R Z3224 u125 125) u128 128),Z4027⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4161,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u91 Z1273 91),Z2511,Z3654⟩,⟨(R u91 Z546 91),Z1546,Z2733,Z3861⟩,⟨(R u96 Z817 96),(R (R Z1899 u103 103) u109 109),Z2969,Z3958⟩,⟨Z1075,(R u98 Z2158 98),Z3319,Z4062⟩⟩,⟨⟨(R Z299 u66 66),(R Z1337 u92 92),Z2596,Z3741⟩,⟨Z622,(R u98 (R u65 Z1689 65) 98),Z2781,Z3886⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3015,(R Z3977 u79 79)⟩,⟨(R u82 Z1120 82),Z2235,Z3451,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4130 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1182,(R (R Z2302 u47 47) u61 61),Z3536⟩,⟨Z388,(R Z1494 u95 95),Z2655,Z3801⟩,⟨Z694,(R Z1770 u43 43),Z2897,Z3920⟩,⟨(R u18 Z973 18),Z2031,(R (R Z3123 u92 92) u128 128),Z4012⟩⟩,⟨⟨⟨Z184,Z4149,Z184,Z184⟩,(R u96 Z1226 96),(R (R Z2379 u109 109) u112 112),Z3604⟩,⟨Z459,(R u96 Z1530 96),Z2693,Z3832⟩,⟨Z777,(R u98 Z1839 98),(R Z2934 u61 61),Z3939⟩,⟨Z1053,(R u34 Z2125 34),(R u63 Z3233 63),Z4031⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4165,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1286,Z2537,Z3682⟩,⟨Z565,(R u63 Z1573 63),(R (R Z2750 u119 119) u125 125),Z3873⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1910 34),Z2978,(R Z3962 u79 79)⟩,⟨(R u18 Z1082 18),(R u111 (R u107 Z2197 107) 111),Z3327,(R Z4080 u103 103)⟩⟩,⟨⟨Z310,(R (R (R (R u91 Z1390 91) u92 92) u95 95) u123 123),(R Z2615 u55 55),Z3760⟩,⟨Z628,(R u34 Z1720 34),Z2788,Z3899⟩,⟨(R u82 Z914 82),Z1959,(R u63 Z3023 63),Z3981⟩,⟨Z1130,Z2242,Z3460,(R (R Z4104 u103 103) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4135 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1203 u32 32),Z2332,Z3543⟩,⟨(R u1 Z420 1),(R (R Z1499 u95 95) u125 125),Z2666,Z3808⟩,⟨Z710,(R Z1795 u103 103),(R (R Z2907 u119 119) u128 128),Z3926⟩,⟨(R u82 Z997 82),(R (R Z2059 u103 103) u112 112),Z3197,Z4016⟩⟩,⟨⟨⟨Z194,Z4153,Z194,Z194⟩,Z1235,(R Z2456 u47 47),Z3632⟩,⟨Z497,Z1535,Z2699,Z3840⟩,⟨Z782,Z1854,Z2948,Z3945⟩,⟨Z1063,(R u34 Z2134 34),(R u63 Z3265 63),Z4052⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1299 18),(R u34 (R u18 Z2557 18) 34),Z3697⟩,⟨Z604,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),Z2755,Z3878⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1918 34),Z2994,(R Z3968 u79 79)⟩,⟨(R u18 Z1094 18),(R u111 (R u107 Z2203 107) 111),Z3339,(R Z4086 u112 112)⟩⟩,⟨⟨Z320,Z1414,Z2623,Z3764⟩,⟨Z633,(R u98 Z1732 98),Z2795,(R Z3906 u103 103)⟩,⟨(R Z941 u27 27),(R (R Z1982 u47 47) u55 55),Z3074,Z3992⟩,⟨(R Z1153 u55 55),(R u107 Z2258 107),Z3465,(R Z4108 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4113 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1161,Z2281,Z3493⟩,⟨(R (R Z350 u79 79) u103 103),(R Z1470 u61 61),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨Z652,(R u98 Z1740 98),Z2805,Z3913⟩,⟨Z953,Z2014,Z3094,(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4140 u112 112),(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1216 96),Z2343,Z3561⟩,⟨(R u65 Z440 65),Z1519,Z2679,Z3823⟩,⟨Z726,Z1824,Z2914,Z3932⟩,⟨Z1025,(R Z2086 u43 43),Z3220,(R Z4024 u109 109)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4158,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u91 Z1264 91),Z2461,Z3641⟩,⟨Z513,(R u96 Z1541 96),(R (R Z2724 u55 55) u61 61),Z3854⟩,⟨Z795,Z1874,(R (R Z2964 u123 123) u125 125),Z3954⟩,⟨Z1071,(R u98 Z2152 98),(R u63 Z3272 63),Z4059⟩⟩,⟨⟨Z275,(R u82 Z1331 82),(R u98 (R u82 Z2586 82) 98),Z3735⟩,⟨(R Z616 u92 92),(R u34 (R u1 Z1666 1) 34),Z2776,Z3883⟩,⟨(R u82 Z901 82),(R u98 Z1937 98),Z3003,(R Z3974 u79 79)⟩,⟨(R u82 Z1109 82),(R u111 (R u107 Z2214 107) 111),Z3395,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4127 u109 109),(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3521⟩,⟨Z359,Z1479,Z2652,Z3794⟩,⟨Z671,Z1752,(R Z2881 u55 55),Z3917⟩,⟨Z966,Z2021,(R (R (R Z3119 u92 92) u123 123) u128 128),Z4008⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4145,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 Z1223 96),(R (R Z2376 u109 109) u112 112),Z3595⟩,⟨(R u65 Z449 65),(R u96 Z1527 96),Z2683,Z3829⟩,⟨(R Z748 u47 47),(R u98 Z1829 98),Z2926,Z3936⟩,⟨Z1046,(R Z2115 u109 109),(R (R Z3225 u125 125) u128 128),Z4028⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4162,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u91 Z1274 91),Z2512,Z3656⟩,⟨(R u107 (R u91 Z548 91) 107),Z1551,(R (R Z2747 u119 119) u125 125),Z3863⟩,⟨(R u96 Z820 96),(R (R Z1900 u103 103) u109 109),Z2971,Z3959⟩,⟨Z1076,(R u98 Z2160 98),Z3321,Z4063⟩⟩,⟨⟨Z300,(R u91 Z1381 91),Z2597,Z3756⟩,⟨Z624,(R u98 (R u65 Z1692 65) 98),Z2782,Z3895⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3016,(R Z3978 u79 79)⟩,⟨(R u82 Z1121 82),Z2236,Z3452,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4131 u109 109),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1192,Z2329,Z3538⟩,⟨Z402,(R (R Z1495 u95 95) u125 125),Z2656,Z3803⟩,⟨Z695,(R u107 Z1780 107),Z2898,Z3921⟩,⟨(R u18 Z981 18),Z2053,Z3177,Z4013⟩⟩,⟨⟨⟨Z187,Z4150,Z187,Z187⟩,Z1227,Z2446,Z3608⟩,⟨Z460,Z1532,Z2694,Z3833⟩,⟨Z778,(R u98 Z1840 98),(R Z2938 u61 61),(R Z3940 u79 79)⟩,⟨Z1057,(R u34 Z2126 34),(R u63 Z3236 63),Z4032⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4166,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1288,Z2538,Z3684⟩,⟨Z592,(R (R Z1574 u27 27) u32 32),(R Z2751 u125 125),Z3874⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1911 34),Z2989,(R Z3963 u79 79)⟩,⟨(R u18 Z1083 18),(R u107 Z2198 107),Z3328,(R Z4083 u109 109)⟩⟩,⟨⟨Z314,(R (R (R (R u91 Z1392 91) u92 92) u95 95) u123 123),(R Z2616 u55 55),Z3761⟩,⟨Z630,(R u34 Z1723 34),Z2789,Z3900⟩,⟨(R u82 (R Z916 u66 66) 82),Z1962,(R u63 Z3029 63),Z3982⟩,⟨Z1134,(R u107 Z2252 107),Z3462,(R (R Z4105 u103 103) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4136 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1210 96),Z2333,Z3546⟩,⟨(R u1 Z421 1),Z1500,Z2670,Z3809⟩,⟨Z713,Z1799,(R (R Z2909 u119 119) u128 128),Z3927⟩,⟨(R u82 Z999 82),Z2064,(R Z3198 u61 61),Z4018⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4154,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1242,(R Z2457 u47 47),Z3633⟩,⟨Z498,Z1536,Z2700,Z3841⟩,⟨Z784,Z1855,Z2958,Z3948⟩,⟨Z1064,(R u34 Z2137 34),(R u63 Z3266 63),(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1303 18),(R u34 (R u18 Z2560 18) 34),Z3703⟩,⟨(R Z612 u92 92),(R (R u96 (R (R Z1655 u92 92) u95 95) 96) u128 128),Z2761,Z3879⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1922 34),Z2995,(R (R Z3969 u79 79) u103 103)⟩,⟨(R u18 Z1095 18),(R u107 Z2205 107),Z3341,Z4090⟩⟩,⟨⟨Z329,Z1447,Z2624,Z3765⟩,⟨Z634,(R u98 Z1735 98),Z2799,(R Z3908 u109 109)⟩,⟨(R u91 Z948 91),(R (R Z1983 u47 47) u55 55),Z3079,(R Z3993 u103 103)⟩,⟨(R Z1154 u55 55),(R u107 Z2259 107),Z3467,(R Z4109 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4124 u109 109) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1167,Z2283,Z3495⟩,⟨(R (R Z351 u79 79) u103 103),(R Z1471 u61 61),(R (R Z2645 u119 119) u123 123),Z3787⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1742 98),Z2859,Z3914⟩,⟨(R u91 Z960 91),Z2016,Z3096,(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4142,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 Z1217 96),Z2345,Z3589⟩,⟨(R u65 Z443 65),Z1520,Z2680,Z3826⟩,⟨Z727,(R u98 Z1826 98),Z2915,Z3933⟩,⟨Z1038,(R Z2088 u43 43),Z3221,(R Z4025 u112 112)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4159,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u91 Z1265 91),Z2488,Z3644⟩,⟨Z517,(R u96 Z1542 96),(R (R Z2726 u55 55) u61 61),Z3858⟩,⟨Z814,Z1877,Z2965,Z3956⟩,⟨Z1072,(R u98 Z2154 98),Z3317,Z4060⟩⟩,⟨⟨Z281,(R u82 Z1332 82),(R u98 (R u82 Z2587 82) 98),Z3738⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2778,Z3884⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3004,(R Z3975 u79 79)⟩,⟨(R u82 Z1113 82),(R (R u107 Z2220 107) u123 123),Z3397,Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4128 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3524⟩,⟨Z377,Z1481,Z2653,Z3799⟩,⟨Z679,Z1753,(R Z2883 u55 55),Z3918⟩,⟨Z970,Z2025,(R (R (R Z3120 u92 92) u123 123) u128 128),Z4009⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4146,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1224,(R (R Z2377 u109 109) u112 112),Z3596⟩,⟨(R u65 Z450 65),(R u96 Z1528 96),Z2690,Z3830⟩,⟨(R Z749 u47 47),(R u98 Z1836 98),Z2928,Z3937⟩,⟨Z1051,Z2117,(R (R Z3226 u125 125) u128 128),Z4029⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4163,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u91 Z1277 91),Z2513,Z3661⟩,⟨(R u107 (R u91 Z554 91) 107),(R u63 Z1568 63),(R (R Z2748 u119 119) u125 125),Z3866⟩,⟨(R (R Z825 u79 79) u112 112),Z1905,Z2972,Z3960⟩,⟨(R u18 Z1077 18),(R u98 Z2163 98),Z3323,Z4064⟩⟩,⟨⟨Z308,(R (R (R u91 Z1388 91) u92 92) u95 95),Z2602,Z3758⟩,⟨Z625,(R u98 (R u65 Z1694 65) 98),Z2783,Z3896⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3017,(R Z3979 u79 79)⟩,⟨Z1126,Z2240,Z3456,Z4101⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4132 u109 109),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1198,Z2330,Z3540⟩,⟨Z405,(R (R Z1496 u95 95) u125 125),Z2664,Z3805⟩,⟨Z697,Z1782,Z2901,Z3922⟩,⟨(R u18 Z983 18),Z2056,Z3194,Z4014⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4151,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u96 Z1228 96),Z2448,Z3613⟩,⟨Z471,Z1533,Z2696,Z3837⟩,⟨Z779,(R u98 Z1841 98),Z2946,Z3942⟩,⟨Z1058,(R u34 Z2128 34),(R u63 Z3243 63),Z4033⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4167,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1293 18),Z2539,Z3686⟩,⟨Z596,(R u96 Z1646 96),(R (R Z2752 u119 119) u125 125),Z3875⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1912 34),Z2990,(R Z3965 u79 79)⟩,⟨(R u18 Z1087 18),(R u107 Z2200 107),Z3335,(R Z4084 u109 109)⟩⟩,⟨⟨Z317,(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z2619 u55 55),Z3762⟩,⟨Z631,(R u34 (R Z1729 u2 2) 34),Z2793,Z3902⟩,⟨Z917,Z1971,Z3071,Z3985⟩,⟨Z1140,(R u107 Z2253 107),Z3463,(R Z4106 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4137 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1212,Z2339,Z3550⟩,⟨(R u1 Z424 1),Z1507,Z2671,Z3810⟩,⟨Z720,(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),(R Z3928 u103 103)⟩,⟨(R u82 Z1000 82),Z2070,(R Z3199 u61 61),Z4020⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4155,(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1256 u27 27),(R Z2458 u47 47),Z3635⟩,⟨(R Z509 u66 66),(R u96 Z1538 96),Z2719,Z3847⟩,⟨Z786,Z1866,(R (R Z2959 u123 123) u125 125),(R Z3949 u103 103)⟩,⟨Z1065,(R u98 Z2145 98),(R u63 Z3267 63),(R Z4055 u109 109)⟩⟩,⟨⟨Z244,(R u82 Z1319 82),(R u34 (R u18 Z2561 18) 34),Z3704⟩,⟨Z613,(R (R u96 (R Z1656 u95 95) 96) u128 128),Z2762,Z3880⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1924 34),Z2997,(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 Z1103 82),(R u111 (R u107 Z2207 107) 111),Z3375,Z4092⟩⟩,⟨⟨Z332,Z1455,Z2630,Z3773⟩,⟨Z637,(R u98 Z1736 98),Z2801,(R Z3909 u112 112)⟩,⟨Z950,(R (R Z1984 u47 47) u55 55),Z3085,(R Z3994 u103 103)⟩,⟨(R Z1155 u55 55),Z2265,Z3488,(R Z4110 u103 103)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
