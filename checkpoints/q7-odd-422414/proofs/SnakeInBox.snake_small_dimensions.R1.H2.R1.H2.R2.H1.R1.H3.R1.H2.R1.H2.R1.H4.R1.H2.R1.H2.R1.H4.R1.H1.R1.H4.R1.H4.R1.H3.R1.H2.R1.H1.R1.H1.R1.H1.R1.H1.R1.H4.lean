import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2082778 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136354877866086) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 97318524510375) (lf 1089988771796639938) (lf 3227973)) (node (lf 114908697059469) (lf 12282388631) (lf 53332555817037) (lf 136349643374616)) (node (lf 121506840682651) (lf 7084401006900703232156) (lf 127558852821158) (lf 100067235512366)) (node (lf 1482925) (lf 15638012041) (lf 133605831098546) (lf 1597530))) (node (node (lf 11208351879) (lf 106114751783085) (lf 14832803989) (lf 3285391)) (node (lf 14161191059) (lf 12953395353) (lf 139103053652125) (lf 128653330300956)) (node (lf 35736342749213) (lf 680003) (lf 7181262891) (lf 138550143057966)) (node (lf 8486285992611741450374) (lf 14027432139) (lf 139104933028021) (lf 123159127523406))) (node (node (lf 900812294115631238) (lf 133602945179827) (lf 53332287348821) (lf 13087408144)) (node (lf 47830836387863) (lf 846779546229620890) (lf 15101305049) (lf 15033171998)) (node (lf 53330676293657) (lf 1026937276964864194) (lf 130307900154029) (lf 138550679928886)) (node (lf 102816082665643) (lf 13893198023) (lf 136905574121688) (lf 136353804124246))) (node (node (lf 95118293082253) (lf 4094074901) (lf 136904298930389) (lf 95667712540696)) (node (lf 10268893333) (lf 106115557187765) (lf 893029) (lf 14362001443)) (node (lf 1008911880453030032) (lf 8486466157489704943750) (lf 7584194609) (lf 113262583201856)) (node (lf 4094042157) (lf 123709085573265) (lf 3285391) (lf 133055940280416)))) (node (node (node (node (lf 1597575) (lf 136355146301546) (lf 1597575) (lf 1597575)) (lf 96768768688270) (lf 6241820755) (lf 3162439)) (node (lf 114910844690577) (lf 12953510069) (lf 68725718605853) (lf 95667980976156)) (node (lf 121506572181645) (lf 1581121) (lf 1908841) (lf 13087653934)) (node (lf 1368103) (lf 58829979639883) (lf 68727597867093) (lf 15435874371))) (node (node (lf 13356032135) (lf 106114751783057) (lf 48384350765126) (lf 3342709)) (node (lf 12013756563) (lf 864791196094234776) (lf 1135030266232406172) (lf 138548935098396)) (node (lf 53328528793625) (lf 1728707) (lf 129207851638955) (lf 13087719478)) (node (lf 3288670217) (lf 14832771277) (lf 9298262528114529304756) (lf 13825343566))) (node (node (lf 9597722763) (lf 102816619585683) (lf 53332287348761) (lf 123154966773776)) (node (lf 100615582834823) (lf 102816283967642) (lf 15101272225) (lf 15704342558)) (node (lf 123705863938201) (lf 47834057990151) (lf 925803) (lf 113262180548666)) (node (lf 129205167038635) (lf 936862535504150670) (lf 68727262117948) (lf 1876058))) (node (node (lf 96216999387275) (lf 12148170901) (lf 123709622395033) (lf 10201096216)) (node (lf 32437673631771) (lf 103916399665309) (lf 1941733) (lf 15033172003)) (node (lf 1368227) (lf 5973352521) (lf 1990771) (lf 15369502784)) (node (lf 11611234445) (lf 941365585509941392) (lf 3277077) (lf 15705350250)))) (node (node (node (node (lf 1335443) (lf 16912449648) (lf 1335443) (lf 1335443)) (lf 35737416622097) (lf 7852433429) (lf 3211601)) (node (lf 7674638256168252850316) (lf 12953510041) (lf 105181121517887267174711324) (lf 10469531676)) (node (lf 8117414157133615939732) (lf 4362469408) (lf 136904835915977) (lf 123156980039726)) (node (lf 127005338443943) (lf 129206375243915) (lf 112434676557187076642734132) (lf 1597552))) (node (node (lf 9740205152083120300038) (lf 864788446912544912) (lf 14564384979) (lf 83572547584016)) (node (lf 10182981059645553156114) (lf 1531963) (lf 1761487) (lf 12214255646)) (node (lf 18143888220177) (lf 1679555) (lf 1062978719843958954) (lf 123157516910646)) (node (lf 15637749927) (lf 14832738445) (lf 8121122920) (lf 14362034262))) (node (node (lf 11476787339) (lf 6863008549520194945170) (lf 66526963769369) (lf 9664593936)) (node (lf 819738705199775878) (lf 35738222026781) (lf 63229100089443) (lf 16912449566)) (node (lf 106113677861009) (lf 127008023060679) (lf 876647) (lf 15369453626)) (node (lf 129204361715851) (lf 62128917192781) (lf 139104664395965) (lf 16241279066))) (node (node (lf 113811198713999) (lf 2007221) (lf 8265118743802991411352) (lf 10201284632)) (node (lf 50031738740763) (lf 139100906021021) (lf 57731273252903) (lf 15704809578)) (node (lf 434221) (lf 14027399367) (lf 63779392602162) (lf 133053792796736)) (node (lf 15906250925) (lf 1728595) (lf 3326245) (lf 16242221170)))) (node (node (node (lf 4764803079) (lf 35737416572945) (lf 14295916693) (lf 3309923)) (node (lf 5570207763) (lf 16711606425) (lf 139103322218701) (lf 10469720092)) (node (lf 18144022454295) (lf 106115489988768) (lf 1049465172316979368) (lf 128654538260526)) (node (lf 127005875364007) (lf 5436448843) (lf 139104664576213) (lf 16912449603))) (node (node (lf 92919001391241) (lf 63225878470707) (lf 118211661586583) (lf 95667175669776)) (node (lf 954862087250813074) (lf 32438948806682) (lf 53332488683600) (lf 1597470)) (node (lf 53328528777233) (lf 1876169) (lf 68727060930637) (lf 128655075131446)) (node (lf 1908905) (lf 5302214727) (lf 66528238960728) (lf 126458199326806))) (node (node (lf 13624500363) (lf 8929061901273685835922) (lf 123709622509721) (lf 85772107743256)) (node (lf 963870385950048390) (lf 68723570860061) (lf 8929260084949279064226) (lf 12886237248)) (node (lf 864779649611399312) (lf 127008023044231) (lf 843823) (lf 133053390143546)) (node (lf 8633913990596238000266) (lf 62128917192721) (lf 139104597278908) (lf 15369764960))) (node (node (lf 927837190414786698) (lf 3691397142) (lf 50583642390554) (lf 126454038577176)) (node (lf 102265051635858) (lf 139101174472877) (lf 128108608643239) (lf 16241680498)) (node (lf 1482915) (lf 15638077641) (lf 133605898215603) (lf 13826023502)) (node (lf 8707709976289488486540) (lf 50033618214931) (lf 3326259) (lf 16913309820))))) (node (node (node (node (node (lf 1138823) (lf 138553901154406) (lf 1138823) (lf 1138823)) (lf 97318524510351) (lf 963886882651390098) (lf 3260741)) (node (lf 114908697059465) (lf 12282290327) (lf 68725987057755) (lf 138548666662936)) (node (lf 121506572230805) (lf 9298023808194401697964) (lf 1044962122311188646) (lf 102266258800686)) (node (lf 1876141) (lf 8560262142083443769480) (lf 2007157) (lf 15033172035))) (node (node (lf 13355835527) (lf 97318524526737) (lf 16443416725) (lf 3309935)) (node (lf 10403111059) (lf 16711688361) (lf 1135030266232471756) (lf 10469900316)) (node (lf 53328528793629) (lf 811075) (lf 130307900334283) (lf 102266795671606)) (node (lf 8486322021408760414342) (lf 14832738507) (lf 139104664330421) (lf 15369617486))) (node (node (lf 900812294652502150) (lf 102816485367955) (lf 48934106603545) (lf 113259361976336)) (node (lf 47832447000599) (lf 103366643826858) (lf 15101305041) (lf 827422)) (node (lf 53330676293649) (lf 1630279) (lf 139104127393965) (lf 105565599039546)) (node (lf 96218878664843) (lf 113813078204559) (lf 2072701) (lf 138552827412566))) (node (node (lf 112710479126669) (lf 7852236853) (lf 123709622493337) (lf 100065759117336)) (node (lf 14563877001) (lf 106115557187757) (lf 958565) (lf 14362632278)) (node (lf 352291) (lf 1646665) (lf 7584161873) (lf 117660629778496)) (node (lf 7315365933) (lf 123709085556881) (lf 3350935) (lf 136354475212896)))) (node (node (node (node (lf 1204363) (lf 138554169589866) (lf 1204363) (lf 1204363)) (lf 96768768655502) (lf 7852433491) (lf 3162443)) (node (lf 6493974569610265067656) (lf 12282405017) (lf 68725987057749) (lf 100066027552796)) (node (lf 121508719730829) (lf 4362567728) (lf 66528037642343) (lf 113261375242286)) (node (lf 56628540203047) (lf 50033081278475) (lf 68727597867061) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 106114751766673) (lf 48384350765078) (lf 3252619)) (node (lf 14161240211) (lf 1116998272919437480) (lf 1135028616360984732) (lf 286750)) (node (lf 35736342749201) (lf 1859779) (lf 129758144512202) (lf 113261912113206)) (node (lf 7046832169) (lf 15906513101) (lf 9298276040562678857908) (lf 133054732320846))) (node (node (lf 10403029131) (lf 133603213631667) (lf 48934106505241) (lf 15369109520)) (node (lf 118209782161559) (lf 1548349) (lf 15101206689) (lf 917534)) (node (lf 106113677893777) (lf 98531217785703672605851654) (lf 925799) (lf 117660227125306)) (node (lf 129204227498123) (lf 1712209) (lf 68726725247036) (lf 15435874394))) (node (node (lf 113809185431691) (lf 16443154611) (lf 136904298930329) (lf 13087473688)) (node (lf 50029859676187) (lf 139100906021045) (lf 2007269) (lf 15033720928)) (node (lf 1400995) (lf 7047094345) (lf 64329148424243) (lf 126456722931776)) (node (lf 15906218155) (lf 1008921229322190992) (lf 3195173) (lf 917605)))) (node (node (node (node (lf 1597587) (lf 136355683172466) (lf 1597587) (lf 1597587)) (lf 62126769446959) (lf 14564368595) (lf 3244381)) (node (lf 7674638256168252850312) (lf 16711688375) (lf 105181121531399715324264476) (lf 13087506460)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 136904835915945) (lf 11677769774)) (node (lf 100616656707719) (lf 129206509461643) (lf 139104933028083) (lf 16241942642))) (node (node (lf 84122371432583) (lf 864788446912512144) (lf 14564384967) (lf 85771570872336)) (node (lf 86321931657363) (lf 33539064487963) (lf 15034138830) (lf 12482723870)) (node (lf 35736342732825) (lf 1745091) (lf 129207784521898) (lf 12214640694)) (node (lf 1450153) (lf 15906480269) (lf 8121122904) (lf 123159664394326))) (node (node (lf 13624270987) (lf 8929061901273753084066) (lf 136903762043093) (lf 133050571571216)) (node (lf 963853893275631750) (lf 68723839311931) (lf 106993846205060452603936802) (lf 11678277678)) (node (lf 123705863905425) (lf 118210990497927) (lf 876623) (lf 126456320278586)) (node (lf 129205167022219) (lf 53331750395921) (lf 139104127525053) (lf 16643981402))) (node (node (lf 113811198697611) (lf 16443220149) (lf 9150593986187708924056) (lf 123155503644696)) (node (lf 102814874558611) (lf 106115557138589) (lf 6913024071) (lf 917539)) (node (lf 10773348927599370633250) (lf 14564270279) (lf 63228495937586) (lf 136352327729216)) (node (lf 12684992653) (lf 50033618231379) (lf 3309867) (lf 16643981413)))) (node (node (node (lf 4764917767) (lf 62126769446953) (lf 14832836821) (lf 3211625)) (node (lf 5570453523) (lf 12953493657) (lf 123709890863261) (lf 123155772080156)) (node (lf 1318945) (lf 1597507) (lf 1117020815994978472) (lf 11677859886)) (node (lf 127005338427527) (lf 6241755211) (lf 139104664576181) (lf 16913031292))) (node (node (lf 110511187435657) (lf 92487031301390908245950482) (lf 14430036119) (lf 100065222246416)) (node (lf 954862087519248530) (lf 103916399648939) (lf 53332488683552) (lf 13825064990)) (node (lf 53330676293661) (lf 1745101) (lf 110016382146554406048989228) (lf 12214730806)) (node (lf 15637749897) (lf 14027448523) (lf 136905641238745) (lf 128657222615126))) (node (node (lf 7453250302387237781643) (lf 4094074931) (lf 136903762043081) (lf 10200793112)) (node (lf 1253401) (lf 68723839311925) (lf 8929278099347788546210) (lf 1335363)) (node (lf 1008894837687255184) (lf 7896134315035445444742) (lf 647215) (lf 136351925076026)) (node (lf 8633913991695749628042) (lf 101553901283135817486237712) (lf 139104060407996) (lf 126458870415456))) (node (node (lf 927837190414786694) (lf 3691298838) (lf 50033282596890) (lf 128653061865496)) (node (lf 102265051635850) (lf 139101174472861) (lf 128108608413863) (lf 16644333688)) (node (lf 1417385) (lf 14027399305) (lf 134156727894226) (lf 14362001475)) (node (lf 1433647) (lf 133605092925651) (lf 3350935) (lf 128658296356966))))) (node (node (node (node (node (lf 1204359) (lf 15704391786) (lf 1204359) (lf 1204359)) (lf 97318524477583) (lf 1089988771729391762) (lf 3293509)) (node (lf 114908697043081) (lf 100617327796375) (lf 53332555816989) (lf 10469228572)) (node (lf 121506572230797) (lf 9298010295745849426076) (lf 127558852591782) (lf 105564793733166)) (node (lf 1876149) (lf 1663051) (lf 68727597867123) (lf 15033983072))) (node (node (lf 11208417415) (lf 106114751783081) (lf 9003002018649834406036) (lf 3277173)) (node (lf 12013723795) (lf 16711688345) (lf 1008927826794610844) (lf 133051376877596)) (node (lf 18144022437905) (lf 1630403) (lf 130307900334251) (lf 105565330604086)) (node (lf 1384489) (lf 15906480331) (lf 9298276040563618513076) (lf 126457662455886))) (node (node (lf 5033385995) (lf 133603213615283) (lf 53332287348809) (lf 117657408552976)) (node (lf 47832447049751) (lf 103366643826842) (lf 15101304993) (lf 1875998)) (node (lf 88521223381137) (lf 47834058006599) (lf 1067481769849749676) (lf 12482797626)) (node (lf 129204361732267) (lf 13893197967) (lf 68727262249052) (lf 15033172058))) (node (node (lf 918828891648401546) (lf 1482931) (lf 136903762026649) (lf 102264782405656)) (node (lf 7969714099905612644488) (lf 106115557187741) (lf 1876195) (lf 737315)) (node (lf 417827) (lf 5436416071) (lf 7584161841) (lf 12885639232)) (node (lf 11879686315) (lf 123709085524113) (lf 3260681) (lf 138553498501216)))) (node (node (node (node (lf 1335435) (lf 16241279088) (lf 1335435) (lf 1335435)) (lf 96218677297294) (lf 5704933397) (lf 3195211)) (node (lf 7674566190327676371080) (lf 16711606453) (lf 68725987057741) (lf 102265050841116)) (node (lf 6936696433977169445004) (lf 4362567712) (lf 66528037642313) (lf 117659421818926)) (node (lf 100617059377319) (lf 99740291179273090748661770) (lf 112434528969722038816768052) (lf 15705071722))) (node (node (lf 22541666230281) (lf 106114751733905) (lf 48384350666774) (lf 3187075)) (node (lf 14161436819) (lf 1116992775226982552) (lf 1843415) (lf 1335326)) (node (lf 53328528793617) (lf 11953940565911115726914) (lf 129758144512170) (lf 117659958689846)) (node (lf 11879653543) (lf 14027432077) (lf 2039929) (lf 136353267253326))) (node (node (lf 13624254603) (lf 133602945163411) (lf 66526426882073) (lf 126453501706256)) (node (lf 118209782145171) (lf 35738222026805) (lf 1013430876934635680) (lf 16241279006)) (node (lf 123705863938193) (lf 127007486189767) (lf 925775) (lf 12482986042)) (node (lf 102816082649227) (lf 62128917192783) (lf 139104664527069) (lf 15704342618))) (node (node (lf 96216999387271) (lf 1548469) (lf 136903761928345) (lf 113259898847256)) (node (lf 50031738724379) (lf 103916399599773) (lf 1892455) (lf 15435874339)) (node (lf 1466531) (lf 5436416009) (lf 63779392733266) (lf 128655746220096)) (node (lf 12685025453) (lf 1008921229322158224) (lf 3260709) (lf 1876080)))) (node (node (node (node (lf 873787397950750854) (lf 138554706460786) (lf 873787397950750854) (lf 873787397950750854)) (lf 62125695688721) (lf 14832804051) (lf 3318163)) (node (lf 7674638256168252833928) (lf 12282306713) (lf 139103322218709) (lf 113260167282716)) (node (lf 8117414155484147122316) (lf 12953559201) (lf 128108608430249) (lf 15369355310)) (node (lf 127005875314855) (lf 927853687049044106) (lf 136905641320661) (lf 16643981379))) (node (node (lf 110511187370119) (lf 864788446778294416) (lf 14430134471) (lf 9663922192)) (node (lf 99516339658901) (lf 32989308665882) (lf 1843297) (lf 12885426206)) (node (lf 53328528777241) (lf 1679561) (lf 1941613) (lf 15369420854)) (node (lf 15637815465) (lf 1695823) (lf 66528238960728) (lf 14362124374))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 119311441764505) (lf 136349106503696)) (node (lf 963870386017198226) (lf 68723570860085) (lf 133606435250403) (lf 12215148598)) (node (lf 123708011454617) (lf 127008023109831) (lf 876591) (lf 128655343566906)) (node (lf 6862972516324592599178) (lf 62128917192777) (lf 139104597410012) (lf 16912449626))) (node (node (lf 113811198697607) (lf 1499191) (lf 50583642456138) (lf 10201374744)) (node (lf 102814874558603) (lf 139101174472885) (lf 6912794663) (lf 1335408)) (node (lf 1384611) (lf 15638012103) (lf 134706483716275) (lf 138551351017536)) (node (lf 15906349229) (lf 63228026200147) (lf 3211569) (lf 16644874360)))) (node (node (node (lf 9597689991) (lf 62126769446929) (lf 16443449557) (lf 3309933)) (node (lf 10403094675) (lf 16711688373) (lf 139103322218653) (lf 15369207836)) (node (lf 18144022470681) (lf 581699) (lf 1925227) (lf 133052584837166)) (node (lf 127005875298439) (lf 6241787981) (lf 134706483601589) (lf 117661569302606))) (node (node (lf 110512261177481) (lf 92487031319405306755432466) (lf 972895731106496662) (lf 102264245534736)) (node (lf 1237015) (lf 103916399583387) (lf 53332488618016) (lf 14362001438)) (node (lf 35736342700049) (lf 1876173) (lf 139104127639757) (lf 133053121708086)) (node (lf 1400875) (lf 114912858300559) (lf 16712114409) (lf 14362214486))) (node (node (lf 86321394720907) (lf 3557187605) (lf 119311441666201) (lf 10200834072)) (node (lf 396334361072549908) (lf 68723839311917) (lf 827491) (lf 1597603)) (node (lf 1008911880453062808) (lf 8486430125394151096454) (lf 13503521123394619293742) (lf 12885450816)) (node (lf 1417261) (lf 114912858316945) (lf 1139544861982818492) (lf 128657893703776))) (node (node (lf 927837190347636870) (lf 30239925518358) (lf 1810525) (lf 10201464856)) (node (lf 102264984453258) (lf 139100905971869) (lf 127008828350631) (lf 16912449571)) (node (lf 1482921) (lf 15638143177) (lf 134156727894194) (lf 14362894422)) (node (lf 3288719403) (lf 133604958691475) (lf 3178821) (lf 15435956326))))) (node (node (node (node (node (lf 1335431) (lf 133056611369066) (lf 1335431) (lf 1335431)) (lf 96768768688294) (lf 5973385299) (lf 3342661)) (node (lf 114910844559501) (lf 100617260679318) (lf 68725718605901) (lf 10940022812)) (node (lf 121508719763613) (lf 9298023808193998979228) (lf 127008761233574) (lf 11677491246)) (node (lf 1026919682631073954) (lf 50033081294923) (lf 68727329415253) (lf 1876163))) (node (node (lf 13355901063) (lf 97318524493969) (lf 1761367) (lf 3309941)) (node (lf 14161207443) (lf 16711491737) (lf 1135030266232471708) (lf 136349911810076)) (node (lf 35736342749209) (lf 1663171) (lf 130307900137643) (lf 12214362166)) (node (lf 3288670247) (lf 13758980237) (lf 9150688575524852891828) (lf 128656685744206))) (node (node (lf 5033517067) (lf 133602810945683) (lf 66526963769431) (lf 9664413712)) (node (lf 100615582834835) (lf 103366643761306) (lf 15101272273) (lf 15435874334)) (node (lf 106113677893785) (lf 56630687948871) (lf 1135037413527748780) (lf 13087752250)) (node (lf 102815948431499) (lf 13893165199) (lf 68727262249020) (lf 827482))) (node (node (lf 918828892453707914) (lf 12685058227) (lf 136904298930377) (lf 105563317338136)) (node (lf 1269787) (lf 139101174472891) (lf 1908965) (lf 1335386)) (node (lf 811043) (lf 7047028807) (lf 7583965233) (lf 123158187999296)) (node (lf 12684992683) (lf 1008921229322191048) (lf 3178773) (lf 15436914790)))) (node (node (node (node (lf 1597579) (lf 16643981424) (lf 1597579) (lf 1597579)) (lf 1450033) (lf 7852466261) (lf 3244363)) (node (lf 7674638247921714299016) (lf 12953510057) (lf 68725987057693) (lf 105563585773596)) (node (lf 8117288054694580748428) (lf 35738154827808) (lf 108807456308923179341512744) (lf 11677679662)) (node (lf 96218610196615) (lf 129206509478091) (lf 112434676543674628493180980) (lf 917571))) (node (node (lf 40133852274697) (lf 864788446912544936) (lf 47834259308566) (lf 3219847)) (node (lf 7748434236364146507923) (lf 1116998272785121432) (lf 1843407) (lf 11677319198)) (node (lf 53330676293663) (lf 1646787) (lf 129758144315562) (lf 12214550582)) (node (lf 1384615) (lf 15906611405) (lf 66528238960728) (lf 138552290541646))) (node (node (lf 10403045515) (lf 133603213598867) (lf 53332287332377) (lf 128652524994576)) (node (lf 118209782145159) (lf 35738222026797) (lf 1859683) (lf 16643981342)) (node (lf 123708011454621) (lf 113812943986823) (lf 925743) (lf 123157785346106)) (node (lf 129205167055019) (lf 53331750412305) (lf 139104664527037) (lf 917594))) (node (node (lf 113809185431687) (lf 1482901) (lf 9150593986187843240136) (lf 117657945423896)) (node (lf 50029859659787) (lf 139100906021037) (lf 7047274567) (lf 15436374118)) (node (lf 1859747) (lf 7047028745) (lf 63779392733234) (lf 12885819456)) (node (lf 11879686285) (lf 1008921229187940496) (lf 3309861) (lf 16241279077)))) (node (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 62126769446957) (lf 16443416787) (lf 3228003)) (node (lf 1204243) (lf 16711606441) (lf 123709890928797) (lf 117658213859356)) (node (lf 8117414157133615890572) (lf 12953460897) (lf 136904835670185) (lf 126455514972206)) (node (lf 100617059360903) (lf 1053954476615417994) (lf 136905641320629) (lf 16644595832))) (node (node (lf 110512261111943) (lf 1466419) (lf 14430134423) (lf 10939924496)) (node (lf 117108525703317) (lf 32989308600346) (lf 53332555800609) (lf 548894)) (node (lf 35736342732817) (lf 1745097) (lf 68727060930667) (lf 126456051843126)) (node (lf 1384585) (lf 5436465227) (lf 8121024600) (lf 15369683030))) (node (node (lf 13624369291) (lf 8929061900174174208146) (lf 136904298930391) (lf 138548129792016)) (node (lf 963870386017198214) (lf 68723570860077) (lf 8634112179769926238370) (lf 12483584058)) (node (lf 123708011454609) (lf 127007486173319) (lf 843855) (lf 12483166266)) (node (lf 8633859947400709554314) (lf 53331750363153) (lf 139104597409980) (lf 15033213024))) (node (node (lf 927820697673220230) (lf 3691397158) (lf 50583642456090) (lf 15369175064)) (node (lf 85772310036618) (lf 106115557073053) (lf 128108608643271) (lf 16241279011)) (node (lf 1417379) (lf 14564335817) (lf 134706483585203) (lf 13825065027)) (node (lf 15906218125) (lf 63228026216531) (lf 3277107) (lf 16912449637)))) (node (node (node (lf 10134610055) (lf 91882494582086001678942224) (lf 16443482325) (lf 3211631)) (node (lf 12013707411) (lf 16711590041) (lf 139103053717661) (lf 126454307012636)) (node (lf 18144022470673) (lf 614467) (lf 7315742795) (lf 136351119769646)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 139104933028053) (lf 13825163342))) (node (node (lf 110512261243017) (lf 102816619602099) (lf 1777753) (lf 105562780467216)) (node (lf 30238650343447) (lf 102816351084699) (lf 53332220182560) (lf 737310)) (node (lf 53328528744465) (lf 1876181) (lf 139104127639725) (lf 136351656640566)) (node (lf 90068884478223274941366282) (lf 14027448519) (lf 16712114393) (lf 133055269191766))) (node (node (lf 95117487743115) (lf 7852171315) (lf 136903762043033) (lf 10939990040)) (node (lf 396334361072549896) (lf 68723839311901) (lf 860261) (lf 13825761358)) (node (lf 1008911880453062800) (lf 8486466154191170060422) (lf 7584194641) (lf 13087801408)) (node (lf 7315234859) (lf 114912858284177) (lf 3162371) (lf 15033303136))) (node (node (lf 97316511015053) (lf 12282388647) (lf 53332555817045) (lf 133051108442136)) (node (lf 1286173) (lf 139100905906333) (lf 127558852821190) (lf 16912769148)) (node (lf 1876137) (lf 14564270217) (lf 134156727763122) (lf 737347)) (node (lf 3288719399) (lf 133605092909203) (lf 3195205) (lf 133056342933606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x85610a821d0e09 0x85431c82130c7d 0x152c2a687a4842b 0x206e1bb83409033) (w 0x20763fe854f0e2d 0x207e2a585590e35 0x844188481d903a 0x1f7c228867c9043)) (q (w 0x39c1624823901e 0x209e26a84fe904b 0x14aa22ec45d0681 0x146a414c3270656) (w 0xf7c1a0482b8362 0x73c10643df87ba 0x20be12582c2905b 0x1a8a418c2130621))) (q (q (w 0x1a8a419c7cf090a 0x73c359483585a2 0x4fc25f48378d5e 0x15443fe483987b2) (w 0x4ac324483b8a92 0x93c00a483d825e 0x9c42d5483f82da 0x210e28585b69083)) (q (w 0x211610480530a5d 0x942412c2cb1049 0x7ac2eb484784ca 0xb4c186484983ce) (w 0x21360cc85009097 0x61a427c5930afd 0x1b8c00a48518536 0x1b9c00a48538efa)))) (q (q (q (w 0x3cc07a86e78f02 0x1e6c00a48558e9a 0x1b6400a479b8dfe 0x1e1400a46d98ebe) (w 0x1b5c00a46eb8dd6 0x178c30346d78e8e 0xd0242bc5f1065a 0xc6242cc499092a)) (q (w 0x216e17c85db03e2 0x1172428c2a110a1 0x664103445588aa 0x3ec00580f888bb) (w 0x3ee11b82b481f3 0x217627484eb0ba9 0x36242fc23904f9 0x1b5400a48618146))) (q (q (w 0x88418c46d58e52 0xa1a432c2f910c7 0x111c39f48678332 0x2142434c7310e5a) (w 0xb8c17387f90dfe 0x1c84110818690d7 0x17da436c7f90dfe 0x8f62f6823d0bc2)) (q (w 0x178643682250e41 0x17de3db86e3030d 0xb0a371c5fd0659 0x175a436c16b02da) (w 0x2144437c4e909d6 0x1bfc0c3485190da 0xa8442886ff8ff2 0x153c408486d8536))))) (q (q (q (q (w 0x153435d45e18bc2 0x15343b048718d96 0x5cc2f185f090e7 0x17c6027820c8bc7) (w 0xb0c054827f002a 0x15f243ac1c1058e 0x21e6272887789d6 0xb0a43dc2e70589)) (q (w 0x21fe162887d80aa 0x14ba440c1cf040d 0x164c2be4883839e 0x221e26a852c910b) (w 0x11da444c4d50b01 0x164c2e0488b87ee 0x223e192835e911b 0x224636585490d91))) (q (q (w 0x1aea449c1990419 0x1b2244ac6c70aae 0x1d6244bc6bb0aa6 0x1d8244cc6a505a2) (w 0x2276382889b8ab6 0x227e192832b0a0d 0x17c60e685f1058d 0x228636987090029)) (q (w 0x27421081030175 0x1e742ab87b88207 0x1de436f80148843 0x9a613480ba8dbf) (w 0x228e27284eb0af5 0x20120d0c1690341 0x1c6a452c5510a96 0x1c62453c8050aaa)))) (q (q (q (w 0x229e453854f0a92 0x22a638684470e3d 0x22ae38885550fb9 0x1a6c3f284890f89) (w 0x79c0fa852e915b 0x13a41d58546915f 0xcdc19d83ee9163 0x22ce2c285b287df)) (q (w 0xc3245ac0c304f5 0x60415648b785be 0x11342d948b982f6 0x22f611c82b49177) (w 0x22fe0bd81810555 0xc12460c4510b65 0x9b4162430584da 0x79c0eb48c384ca))) (q (q (w 0x177a462c2c50592 0x161436745df8c5a 0x232605f827a918f 0x9f2463c8c70da1) (w 0x14dc2e548cb846e 0x233e2c185c6919b 0xc3a468c1e503b1 0x8dc13c48d3841e)) (q (w 0x235e165830c91ab 0xc4246cc18904f5 0x139426c48db841e 0x15c29944d982de) (w 0x14c29948dd80aa 0xb4418648df80a2 0x238e11c827691c3 0x23962c182cb0bb1)))))) (q (q (q (q (q (w 0x9e2473c41d0b4d 0x8e413c48e9817e 0x11f42c185d891d7 0x176c13985d491db) (w 0x79c0f6820891df 0x23ce0d6820891e3 0x176a47ac23704ed 0x160c2d948f7883e)) (q (w 0x182e316860a91f3 0x16da47dc5850f5d 0x5ac46248fd8a12 0xb9c2ec48c58592) (w 0x1c6c108865091ff 0x240e22685b69203 0x24160fd82131201 0x682480c2151201))) (q (q (w 0x106c1a041a1835e 0x24260c08234920f 0xd02485c1ed0601 0x16142b6490d88ce) (w 0x24460bd82ae921f 0x16a2489c52f0ed9 0x8c248ac5c104e2 0x15c2118c23302f6)) (q (w 0x99415442338472 0x17040dc8518922f 0x246e0cf85009233 0x5248ec1a1050d) (w 0xc6232fc66b0cbe 0x177c2fe491f84da 0x16aa000c32d0002 0x12aa2efc5d104e6)))) (q (q (q (w 0x522fec2e705ca 0x6cc156417582ea 0x13ac48a49218632 0x92c14349238b82) (w 0x249e12582c8924b 0x5ca494c2e3058d 0x10742ea485790ae 0x24b62c985d49257)) (q (w 0x24be3d880ed0d2d 0x135a498c4890b95 0xf41a044d789ca 0xdcc1ad403d82fe) (w 0x129c19d84a89267 0x12a61ec84be894f 0xc3a49ac41f0af5 0x116c2e0493785a2))) (q (q (w 0x6e42e049398a2e 0x8f611e81729277 0x160249ec47d0975 0xb406f493f8496) (w 0xde41b88504805b 0x250e26a857a9283 0x175413681f5030d 0x160c2d749459276)) (q (w 0x3c423c49478a12 0xfe41f980009293 0x11a423183408003 0x2436230890c9297) (w 0x25361c480eb08f1 0x253e13582730585 0x10b24a8c3cf097d 0x19624a9c0c10892))))) (q (q (q (q (w 0x10a4aac631023e 0x7604a8091003a 0x8324abc48308f1 0x92c2be48f391e6) (w 0x256e2ca851a92b3 0x17124aec54d0e35 0x2574385495f8906 0x1354299839312c3)) (q (w 0x2596061842c92c7 0x10b24b3c44d0859 0x121425d4969818a 0x25b62ab870a92d7) (w 0x15ec0e585990a8d 0xcec38a84d512c6 0x25c622884ba92df 0x20724b9c4830975))) (q (q (w 0xd1c216496f92de 0x1c3c4af871092eb 0x123c25d4977895e 0x20fc0f581d492f3) (w 0x25b24bdc5810a66 0x135440e496d895e 0x1b4c384896f12f6 0x1c844bb839492f7)) (q (w 0x148c2bd85830b32 0x14d4384896f12f6 0x181c196496f8676 0x25de01485008c0f) (w 0x151c0bd895b09fe 0xcec26a857b0b32 0x256e38a896f103a 0x1c842c1853512bd)))) (q (q (q (w 0x25be0a0830c92bf 0x20fa4bdc3cb0979 0x2c0ea497d83a6 0x50425d497f84a2) (w 0x12c41af83c89303 0x260e21f84ba86bf 0x25fa4c2c0c10859 0x1404014819512fa)) (q (w 0x61c2d5851309fe 0x15ec2c0853304d6 0x14f42a0881d09aa 0x1b4c4ad8341074a) (w 0x11da4adc7090e2a 0xc64382497f81e2 0x189a4c3c11b025e 0xcb42c786050c2a))) (q (q (w 0x262e45484ba9313 0x11d40f583850a65 0x2636201833b0a8e 0x263e2838027050d) (w 0x144c4c8c1af0a01 0xd042a081869327 0x14024cac4170b2e 0x26662898997832a)) (q (w 0x266e2cb82410af9 0x104c20a89450bb1 0x251629e85930682 0x257a300c6010659) (w 0x1c54384895b128a 0x1534385495f8da6 0x15f4056898d0962 0x207426a83f112be))))))) (q (q (q (q (q (q (w 0x251439084830e36 0x1b4c38a870912b6 0x13fc289899492bf 0x14056835b0afa) (w 0x258c1ca498d89aa 0xcec2a381eb0a66 0x12bc256898d0806 0x207426a895f0e22)) (q (w 0x1c54384895b128a 0xd6a4a2c70f0da6 0x257e27f85010052 0x141a4b1c3570a0d) (w 0xada415c4ff1056 0x22a4214498d81e2 0x256c1f884350e1a 0x13544a2882b0686))) (q (q (w 0x256a4cac715103a 0x6e428d495b886a 0x1c244ad84af12be 0x207426a89451056) (w 0x25164ca87110e2a 0x11da4adc48308e9 0x120c25e499581ce 0x165c120857e933b)) (q (w 0x1816302832c933f 0x16aa4d0c4830e1d 0x268e2bd858104d6 0x9e24d2c1290975) (w 0x3b423c49a7818a 0x14ac02c83949353 0x121c2e249ab8a5a 0x11f425e45398a72)))) (q (q (q (w 0x26be42c85d4935b 0x9340bd851b1235 0xd5c41f801503aa 0xaec0f381d49237) (w 0x20ac48d89609363 0x16438487150da6 0x15ec2c088870b2a 0x20744a284d50a56)) (q (w 0x264c126819e9237 0x13fc2808029002a 0x15ec2ed89a30b7a 0x221c2c080591362) (w 0x246c1a083a30da6 0x135429587150e12 0x11da369c81d128a 0xcac26c491b81d6))) (q (q (w 0x9a604f826889b3 0x95a26bc16f09ad 0x5a40cf425782da 0x100e1948402833f) (w 0x16a22d3c4eb0b4d 0x5bc26d45a989d6 0xd86192836089b7 0x9521adc32506b5)) (q (w 0x5ac0ea425582da 0x7660b581d883ab 0xe520ebc16b03ad 0xca42004395864e) (w 0x101619484048803 0x9620d1c1690345 0xc941ae425982da 0x169627585a486bb))))) (q (q (q (q (w 0x942129c16d04a5 0x13ac420425182da 0x16ae27585aa9083 0xe5a0edc16b03b5) (w 0x13a42a24397864e 0x146627385188a8b 0x151a28dc4e70a35 0x5b4423454789d2)) (q (w 0x24061848900908f 0x2342473c4eb11cd 0xc9449948d182d6 0x177e20f85de9267) (w 0x143a0b1c163037d 0x138c2c741bf89be 0xe3618f838c8a1f 0x16322c7c4e30b21))) (q (q (w 0x59411d458d89c6 0x8ee270853a82cb 0x134a1a5c31d0695 0x21ac436416782ce) (w 0x6190800089a7 0x259229dc17710e9 0x17ac0b945918892 0x17b62f681728bd7)) (q (w 0xcb20b9c5ef02e5 0x180c19645ef8bfe 0x17fe30f855c865b 0x18222aec6230ab9) (w 0x18bc30646038c5a 0x17ae31785ea8c13 0x185a2f7c62f0bdd 0x18ac300460d8c56)))) (q (q (q (w 0x179631085e48c03 0xcb22f6c6210bd9 0x1854302432d8c42 0x17e62fd85f88c0b) (w 0x520b4c1690029 0x5bc00a417982f2 0x5ae0b5801482df 0x520b6c16d0029)) (q (w 0x1b6c00a417782ee 0x185635680148bf7 0x5230bc6ef0029 0x1bd400a461f8df2) (w 0x188e34380148c43 0x52315c6fb0029 0x18dc00a462d8de2 0x1e0038186802b))) (q (q (w 0x61a006c00d030d 0x1b740c340118022 0x13741918166830f 0x135e19584d682cf) (w 0x177a26dc4e509b5 0xcac0b744dd89d6 0xc6e18d85fa82df 0x18520c3c787030d)) (q (w 0x1e2c30b45df8d72 0x18563c9861e8bf7 0x188a30bc7910c41 0x1e5c315461f8d26) (w 0x188e3c6862c8c43 0x214200ac6410029 0x4b44a8462b85ce 0x18be4b687168c5b)))))) (q (q (q (q (q (w 0x94231bc0c5085d 0xd642014641833a 0x42343c0ad02da 0x210413885db03ce) (w 0x15f428381b10b7a 0x100c00280ad06b6 0x257c1ca833b0746 0x14ac02c84ad095e)) (q (w 0x1b4c31784d5110e 0x18be38a8709128a 0x15f2356c281108d 0x1c0b646db815a) (w 0x1b6c20146dd801a 0x1540eb46db8af6 0x1bc602a80f68ddf 0x2ac46246f5858a))) (q (q (w 0x209423b46f98016 0xb4c18746fb8b92 0x1c5e07882b48e13 0x24d2412c0c30855) (w 0x105c2c04841882a 0x7d42a248518afa 0xb742f1486b8bb2 0x21b616c893085bb)) (q (w 0x1c2a43ac2f70631 0x18bc38c84af0aa6 0x4400388a08c5f 0xfc42bf48a1801a) (w 0xaba49ac2371263 0x15b24a8c925032a 0x133c2b6496189a2 0x26c6076847692db)))) (q (q (q (w 0x1bec4d9c2370ae1 0x1134060842a8df7 0x26de16f85c8936b 0x151a4dcc2f10bb1) (w 0x26f629989bb83d6 0x15b24dfc02102d1 0x181430e49c18b06 0x27160f189c38476)) (q (w 0x6fe2f5861b037d 0x17522e3c5370b8d 0x11da30dc59f10d6 0x169a435c0eb0912) (w 0x27405c49c784e6 0x176a4e4c1170226 0x22824e3c5d5138e 0x4ec25d48a18e2a))) (q (q (w 0x127c25083409397 0x24ae20d892a939b 0x11da4e7c26b0589 0xbec38249d187e2) (w 0x27561a884fe93a7 0x268a4ebc29b1141 0x135429549d989aa 0x16641fd857a93b7)) (q (w 0x277e2cd857c93bb 0x124630086130921 0x1b4a4f0c12f0619 0x278e38a89d9066e) (w 0x25140f583350a8d 0x279626a89db0a66 0x279e28383750a01 0x26aa4f4c2e7058d))))) (q (q (q (q (w 0x26ae26a89db0746 0x9524f5c5750bad 0xb2416389ed84ce 0x166c122857c93df) (w 0x27ce07a82c693e3 0xacc2e449f583a6 0x1be2159c57108ee 0x7242a346f9815a)) (q (w 0x16141fb86fa93ef 0x14cc4fb852a8df7 0x2406480831093ef 0x14ac29983af1375) (w 0x27e61e684bc9377 0x140427f8029033d 0xa1c132825693f7 0x116c229834093fb))) (q (q (w 0x27fe28884fe88a7 0xd024eac51113a9 0x206a232c46d08ca 0x176a236c41b0752) (w 0x176a40dc53f115e 0x1762500c53f05de 0x28162d08a0385d6 0xb0c16380a904a9)) (q (w 0xcdc1bc891484ab 0x161e2c3856c922b 0xb12503c249050d 0x176a504c2e9047e) (w 0x2282505c53f05fe 0xbfc4504a0d8b42 0x150c2ed4a0f85fa 0x121450586888a87)))) (q (q (q (w 0x7241614a1188fa 0x264c4fd4a138496 0x17645078688942b 0x176250bc47d090a) (w 0x92c1624a1983ea 0x165c122857e9437 0x287e030808a943b 0x1292510c1ed0585)) (q (w 0x164c49685d705e2 0x275626a89d49447 0x10a2512c35509fd 0x7ac0ea4a2787ee) (w 0x87c2f585f49453 0xcdc2cf8918843f 0x1b8c305838c8b3f 0x15cc12f858e8bd7))) (q (q (w 0x161c300458f8ada 0x18342ff816707aa 0x1141c6860f0c12 0x1c4c23a84770732) (w 0x14fc2eb40458e0e 0x18640b3858e871b 0x59e19686050c4a 0x28522c3c4491049)) (q (w 0x186c1a0458f8532 0x11602284bc8beb 0x10ac214801b0695 0xd0429e89c68037) (w 0x182619b84a48bff 0x85e10b821b0bc5 0x171210dc2e70585 0x274c344460b8abe)))))))) (q (q (q (q (q (q (q (w 0x183e1fe83408c1b 0x186630286270b19 0x186230dc3a3120d 0x15ea207c263081e) (w 0x103c2e246258b2a 0xe1423a440f8b96 0xcd419d846e904b 0x241e12782c888df)) (q (w 0x11250ac3430859 0x1c3438783f709da 0x14744ae870b0962 0x3be07785ea808b) (w 0x1c8438880451039 0xacc38140458e3a 0xfdc38f85850df6 0x11445342b38e1a))) (q (q (w 0x19841528704808b 0xacc0228129025e 0x1c3c35784b10e22 0x1c74390895d0e16) (w 0x11d41f886d2808b 0x27942c783850a22 0x1124330881d09aa 0x1c3c258870d0976)) (q (w 0x262c453895d0e16 0xace4ae870b0962 0x11d423b839901dd 0x1c44159804481df) (w 0xfc44f1881c8567 0x10ac08c84768b1f 0x8ac4eb41198b1e 0x4a43308987045a)))) (q (q (q (w 0x4bc382812d0c72 0x22a408c88a68b1f 0x4bc3308705054a 0x1c4402282b30252) (w 0x1c3c35784b10e1a 0x12f2022c95d0e16 0x12ec222844101de 0x257438387130a3a)) (q (w 0x3be38688a707ee 0x1c7208cc2370ae5 0x1c3c35784b101de 0x1292077c95d0e16) (w 0x221c507838f0b3e 0x21242eb892d0a5e 0x24ec14f88a10a7e 0x22a422485930cc2))) (q (q (w 0x1c3438a84bb087e 0x3bc4ae870b0962 0x3be4538711008a 0x4bc091860d0b1d) (w 0x1c44357804501de 0x6741ab8504808b 0x1c444d0872081df 0x12c438642b3808a)) (q (w 0x6a28ec95d0e16 0x1c4c00dc6e30c06 0x167e1fb895d0e0e 0x12042cf83d5097d) (w 0x147438d84ed08fe 0x1c44022871d0e1e 0x12fc1ea801a8b3f 0xf562cf881c8037))))) (q (q (q (q (w 0x229c5088a0d142d 0x19843888045054e 0x109c1ea88a90892 0xacc388870f0a3a) (w 0x14761a689fe87ab 0x9ac27f81b11141 0x16042bd834d13ce 0x6a2cfc4d50da6)) (q (w 0x1c4c276859f07e2 0x284423f84810e0e 0x11415983d50e36 0x20744ae870b0e22) (w 0x1c2c38784b10e1a 0x285a00dc8a712ba 0x22a22cfc5931276 0x1c3c21f859f0962))) (q (q (w 0x6c02282b307aa 0x6e4ae870b0e22 0x10aa1eac33b0a89 0x274c2c7459f87ee) (w 0x121434486af025e 0x1c4400d82b3008a 0x257438584af0e1e 0x11641f82c48037)) (q (w 0x17fa159c0c10b3d 0x16842ec458f90b2 0x1836076888a8bff 0x176231cc23911d1) (w 0x7c42eb46898b36 0x1bee1ec84bc8da7 0x1a2a381c4d51055 0x120c242874105e2)))) (q (q (q (w 0x1c4e0e682c68e1f 0x14ca38ac1cf0591 0x120c397471b89aa 0x1c8622484be8e3f) (w 0xc3a454c8d30411 0x1c410448d38426 0x1c9417d868a930f 0xd024c5c12f0246)) (q (w 0xc324d0c49b092e 0x48418749d3859a 0xb1c13382c893af 0x4400686d493c7) (w 0x153439d49e58e6a 0x18ec09684a893ff 0x1cac03886b1141b 0x59a507c54f0e02))) (q (q (w 0xfdc23f84810b5a 0x148c396872f138e 0x1c9c50783c90962 0x152c23e872b0e66) (w 0x1cf43a085490e72 0x1cdc39c882709fe 0x1c7c39d854b0a92 0xdf41b18337087e)) (q (w 0x59e4ff837706e6 0x1c431d83d90971 0x1cac39d854f0e02 0x1c0411480928e3f) (w 0x4bc2a7863b0e4a 0x12ec39d811b025a 0xddc21f871f0d62 0x59e0b389ff06fe)))))) (q (q (q (q (q (w 0x1c7e39c85490e75 0x1cc2399c54b0e75 0x27fc3958167095e 0x271e00389e482cf) (w 0x279620e84130af5 0x1c43588a0d0e61 0x1c041c783c9095e 0x283e2a6872b0a9e)) (q (w 0x153c38080711419 0x1cac25787310d62 0x23cc4e34a118a9a 0x1764505852705fa) (w 0x12143a0868b1256 0x107420d87350906 0x38c0494a178e5e 0x1c9431d86630452))) (q (q (w 0x46c097812d0252 0x28441e48a170976 0x1c0425786b10e62 0x10fc50783410a9e) (w 0x1c7c394873502ce 0x283e39d854d0e56 0xb1a508c06d0415 0x12bc3954a17839e)) (q (w 0x13544f24a2b93fe 0x17644c584be945b 0x1cd423683cb087e 0x120c3a0841d0e52) (w 0x28ac39883cb0972 0x107621f8a0f0d62 0xd041ee8a0d0e75 0x59c21f87350e52)))) (q (q (q (w 0x1ac44ff872b141e 0x1cbc5158731083a 0x1076209840287bb 0x12e647981a30419) (w 0x262e29984fd0419 0x1cec2a4873903a2 0x59c39483bf06be 0xd7e039800307ba)) (q (w 0xd7a1dfc2670bb1 0x1cba1afc3dd0782 0x283e39e8a0d944e 0x28be380854f0e75) (w 0x10fc513435f86be 0x28c639683dd0686 0x283a519c7330e6d 0xd54396834313b6))) (q (q (w 0x1cf4506872c941f 0x28361aa834309aa 0x165c28081910021 0x289c39e86db0b76) (w 0x1cd4257872f08de 0x1cb419d8343087e 0xf741ab86d506aa 0x283c2a08a0d06be)) (q (w 0x1cec2a78701071e 0xd7e1ee843f1466 0x12c439e8a310e5d 0xf745168a3287bb) (w 0x1ca439a81670682 0x2344106416786be 0xbf42ec435f8416 0x59e0b3871e87bb))))) (q (q (q (q (w 0x1caa237c1910a01 0x59e0b385bb93fe 0xb0a468c96b0d15 0xe941ca49ff848a) (w 0x271a506c5330a5a 0x8ac43a49c78e6a 0x283e12782c490eb 0x289e17880f30221)) (q (w 0x45a518c0710415 0x7251ac113013a 0x7604a81bb0702 0x28de0f681f10bb5) (w 0x26f251cc1b10345 0x15f24dec9db09aa 0x81a51dc2450b2e 0x2a41614a3d8322))) (q (q (w 0x7cc0324a3f858e 0x11e2520c10f0222 0x4e43424a438712 0x27064e085c0948b) (w 0x5b246cc8d90a0d 0x9ac1284a47814a 0x27ba524c5810af6 0x8743844a4b839a)) (q (w 0x293e0c4827c949b 0x29460b581690419 0x13fc28381b1033d 0x24de09b893694a7) (w 0x28a62998a290a55 0x191252ac37d0a09 0xebc2524a5787b2 0x1f9a52cc5d90bae)))) (q (q (q (w 0x289627284e7144a 0x24ec13683150551 0x840118506862b 0x29762bf87e094b7) (w 0x2562108c211061d 0xaec1284a5f8b26 0x175c1d182670a62 0x1b6a298c53d0baa)) (q (w 0x2b4298832908a6 0x27942c9857d0af6 0x288c22c82a894c3 0x9442eb82e70db6) (w 0x29840c2817f09d2 0x15ec056853113ca 0x175a22cc5930afa 0x139c36e853f05de))) (q (q (w 0x24ec2e0884704ca 0x15ec19480ad08b2 0x14ca22cc5930afa 0x1b6a1d2c52d074a) (w 0x14c64f2857b0862 0x18fa530c0c50855 0x298e3b386b5025a 0x1cea532c54f0edd)) (q (w 0x25140c4854f04ee 0x296c1ab82090a0e 0xb1c02b816d072a 0x7c40fa8533046e) (w 0x7241d289190a5a 0x211c49d82650dba 0x139c194857d015a 0x25162bd85310b82))))))) (q (q (q (q (q (q (w 0xe54001835b14a5 0x12c402b839494cf 0x251419b86db058e 0xe94299852d03ea) (w 0x99436e88470392 0x14c42e084e71276 0x15f42bd8329015a 0x194c11487708a63)) (q (w 0x340038614928b 0x8840034a698fe2 0x88436e4a6b844a 0x79c0ec4a6d844a) (w 0x1b140084a6f840e 0x3400386d694e3 0x1c3734a738ea2 0x5a410346e7801a))) (q (q (w 0x61c006800702d6 0x177c362800c94eb 0x29dc362800694ef 0x13c4df4a7194e2) (w 0x29ca4dfc209040e 0xcfc36d4a738022 0x26fa53bc4e509d6 0x4453a4a79947e)) (q (w 0x29e653c82c694eb 0x1b1453a8a7b8382 0x107c2d34a7d8d72 0x2a062ed8a7f8bae) (w 0x1c00680110db1 0x3241434a838ed2 0x12242e24a85832e 0x2a261fb856c950f)))) (q (q (q (w 0xb12545c3cf0979 0xaaa546c2c903ce 0x2a3e0d7826504fe 0xd6a548c3570055) (w 0x13542834a9393ce 0x1dac1a38762952b 0x2a6626a8500952f 0x81a54dc26d0585)) (q (w 0x280254ec1b3035e 0x29fe177853f14fe 0x95254fc3430a0d 0x10542014aa185de) (w 0x169a552c57f1547 0xebc2a248f791ee 0x2aa62ec85d7154f 0x7ac2a24aab9092))) (q (q (w 0x286650c85d4955b 0x2abe10681c506bd 0x714558c53f0a59 0x70447882c69567) (w 0x2a6e1328a9a956b 0x1ea22d2c8f70b49 0x1aa247bc3cf07b2 0xa1a354c483090a)) (q (w 0x11443384ab782d2 0x12143464ab98fa6 0x114441c4abb8e9e 0x2af60cb82869073) (w 0x1f5255fc1c7058d 0x123e3548699091e 0x12ea47dc8fb0f55 0x164c2eb4ac1891e))))) (q (q (q (q (w 0xe2c1c380009587 0x175c0e78aa68003 0x90c16043878bb2 0x884112801105c2) (w 0x73c506438b8406 0x2b160e78532954f 0x22b2498c5831261 0x73c54e48ad891e)) (q (w 0x283c055857e958f 0x2b261388aa8941f 0x82a565c4ad0805 0x2b3e52d8acd8336) (w 0x29c4568c18f1421 0x1ae40e081cd02d6 0x1b4034816895a7 0x1ae45698209040e))) (q (q (w 0x2b5624486be95a7 0x2b5e1f183e50681 0x2b6600f80250415 0x7c40bd818114f9) (w 0xcd41f64a7d83ea 0x7c410343eb87d6 0x1440ec43ed83d6 0x5ec54e8adb8416)) (q (w 0x39256ec1b3035e 0x30c4754adf8076 0x2b8e1fb857295c3 0xb1402a8a0f01ed) (w 0x152c3654ae58586 0x2ba6258887095cf 0xdf61be8373104d 0x644128800b1451)))) (q (q (q (w 0x165c4be8a71032a 0x135435c857b0b02 0x165c4c98a7092fb 0xcec36d4aeb89aa) (w 0x26645384aed89aa 0x2bb44de84590482 0x15f405685df0726 0xd5c1aa84d515d6)) (q (w 0x177c1c7860e9333 0x26640f581cb13b6 0xd341ab86c50d72 0xd041fe85de8c1f) (w 0x183c29983a50726 0xd5c26a86c50d72 0x144c280460f869a 0x15044be8a711333))) (q (q (w 0xd041d2838f13b6 0x183c2bd85950b2e 0xd5c26a86c50d72 0x2a1c342460f869a) (w 0x9cc05586bf022a 0x28436d85830b56 0x14f436889a30806 0x276c29a83af0766)) (q (w 0x1354362833b071e 0x1abc2a786ca92fb 0xe4c29981d1150f 0x2bae26a83fd0bbe) (w 0x7dc0fa81150d09 0x1b4429a854710da 0x2bb628d89fa90db 0x82a577c17b038a)))))) (q (q (q (q (q (w 0x644578c501036a 0x221c5778a7103aa 0x93405486b310da 0xf0c1c985df107e) (w 0x108c2cc86bf137a 0x2144575857b0b3a 0x183c4be83411082 0x1ae41aa8357069a)) (q (w 0x100a1aac4d50d8a 0x21c2307c35b000a 0xcd44de435586aa 0x15f42cb859b0a36) (w 0x72c5298a710482 0x6c4001805903a2 0xd5441384d50a0e 0x177c0cd81d492fb))) (q (q (w 0x15ec2be80ad048a 0x1354283818104e2 0x177a4bec97d06aa 0x93452946418c82) (w 0x19062838641000a 0x2a1a575c47d0bb5 0x6c44be8a71038a 0xd5441384d50a0e)) (q (w 0x166c132857c92fb 0x141c0d8853f14e2 0x25f42968355104e 0x29f41284aef89aa) (w 0x1aba53ec1810332 0x16ac2be8a7d0a9e 0x141c0d8851b066e 0x6043658355104e)))) (q (q (q (w 0x14b457783a50a8e 0x14c2579c4d512fa 0x209c28883410b2a 0x13544be83a506aa) (w 0x21b257ac6b90d8a 0x92c359864100ae 0x29f420c86bf15ea 0x165442088510af6)) (q (w 0x60457985110682 0x209c36286b90a8e 0xe9429683550a0e 0x2bbc26a897d0a66) (w 0xcdc2ca87028c83 0x268c288834090db 0x15ec538853f10da 0x1b1435c80ad048e))) (q (q (w 0xd5441385070362 0x13544be83a50a5a 0x14fc2d546418c82 0x166c2a3486d94e2) (w 0xd04288886d0302 0xe94320857d10a2 0x141c0d8897d0a5a 0x1ae426a8355104e)) (q (w 0xbfc2ee43558d8a 0x11343314641939a 0xde428d486d8e7e 0x197c226862092fb) (w 0x111c226867294fb 0x1a0422487e295df 0x11443374af395de 0x2b412b4af58f66))))) (q (q (q (q (w 0xfa212bc26b0aee 0x1f0257bc3370676 0x26c2579caf315ea 0x11243ce4af9890a) (w 0x112433d4afb8cda 0x11243f04afd8fba 0x1441034aff8cfe 0xbdc1798a709603)) (q (w 0x21160e888449607 0x192580cb010415 0x176c0258b058766 0x29c2583c111022e) (w 0x82a584c2a3053a 0x29d2585c1b50362 0x2c3627284d70322 0xcfc27384710b81))) (q (q (w 0x291a587c33909d6 0x2c4616282c7039a 0x20f431a81430d81 0x2c4e0e7894e907b) (w 0xad258ac12312d5 0x2c6616c8b1781d2 0x2c6e19a833b08e1 0x257226dc32b09b5)) (q (w 0x20f4531495d8ab6 0x2bbe5778af494c7 0x1b7230dc3270c35 0x33c55e46dd8022) (w 0x1a1e1948686957b 0x268a53fc18114fd 0x138c30c49a39146 0x17ae18f85ea8c33)))) (q (q (q (w 0x190257ac13b12f1 0xc03d46418306 0x1406b407980f2 0x1641ca407b81aa) (w 0x1b7206ac52b0a5a 0x93c50740d7830e 0x283e0058a4a8dbb 0x15f2525c75114e5)) (q (w 0x27f2539c8510b56 0x25dc1ad4b1d832e 0x28e24bbc82709aa 0x76227dc02909f6) (w 0x7661038b0103d6 0x1b6251cc28914e9 0xe5258fc00f0026 0x13a406a4b218742))) (q (q (w 0x1394592c33d1647 0xa3c14488a0964f 0x2cae05585809653 0x93454181c302ed) (w 0x146a58fcb1f0482 0x1b6a596c50113ce 0x1640ea4b2f9082 0x2e20eac52d0a56)) (q (w 0x23e42eb4b318846 0x2cd61fb847a9667 0x2cde29683a50a8d 0x2ce623e860d0ec9) (w 0x34528c01114a1 0x884112818714d6 0x34008862094d7 0x141a59dc7f5000e))))))))) (q (q (q (q (q (q (q (q (w 0x13642964a939526 0xe141c48912967b 0x1f142cf87b29227 0x3da5a0c7e1167f) (w 0xe5c1e44b438146 0xecc0334b45866a 0xb8c1708a74968f 0x2d2e05182c49693)) (q (w 0xb0a377c6ef0589 0x12244454b4d83d6 0x1fc42c287f8969f 0x161453447f98fea) (w 0x3400886210f36 0x3da3fcc7f9000e 0x440b74b51800a 0x2d4e2728007001a))) (q (q (w 0x5a25aac23f01ad 0x13442b94b578022 0x20442c2880c96b3 0xb1c02b80f696b7) (w 0x21b43964b5d947e 0x2d860e78a7896bf 0xcac193833113ed 0x22c427e83c893ef)) (q (w 0x2d961c9853296c7 0xb245aa82ed058d 0x2da6036820c96cf 0x12ea5b5c14b0631) (w 0x85c3034b6d95e6 0x2b260c08ac896df 0x29c25b8c44d0b3d 0x169a5b9c26d05de)))) (q (q (q (w 0xf565548a8107aa 0x2dd626b83590a09 0x23c21a7c34f0791 0x8325bbc2c9009e) (w 0x2ddc1614b79832e 0x2dee0f68b0096ef 0x15fa5bec0a30591 0x237c4164b7f93a2)) (q (w 0xf540f88a809703 0x2cdc0f8852c9707 0x2e1e22688b2970b 0x1afa5c4c1951525) (w 0x24c42e44b8b92e6 0x89451e493188ee 0x2e3e2a586c6971b 0x2e325c8c4470975))) (q (q (w 0x2a745a94b8d839e 0xa5c5a94b939536 0x16144db4b95851a 0x34008865e8b0b) (w 0x2e5e33b80070cee 0x4400680070c45 0x70451f4b998fd2 0x44003816a9737)) (q (w 0x9b40d78187173b 0x1c36f4b9f850e 0x2e863d18011001a 0x2e8e2ac85550ff5) (w 0x1f12074c0e90d31 0x3a25d2c7a10712 0xe244a440e981e2 0x2ea617385d6974f))))) (q (q (q (q (w 0x2eae0c481bd040d 0x2eb606280bf0cdd 0x3400880070dd5 0x4e409a8630975f) (w 0x44402580648273 0x3c43424bb1822e 0x30439640ed81da 0x19225d9cbad0cc6)) (q (w 0x525dac1250252 0x1f645d74bb7801a 0x4400385fa975f 0x29a25dcc7e7001a) (w 0x11341594a698022 0x3c00980fc9777 0x2efe062827a977b 0x2ac25e0c2130615))) (q (q (w 0x7b41034ab18392 0x2f1646987de9787 0x151a5e3c1270619 0x153c3ef4bc98766) (w 0x128a388c7111797 0x2f36088810d00c6 0x1f7a119c3f70465 0x15243ef4bcf8a96)) (q (w 0x17e43144bd18fba 0x59612f81650b1a 0x17e627584e70b81 0x85648282150edd) (w 0x24162ad85550f4d 0x942117c1b3045d 0x49c3634bd38016 0x8a418c4bd58cf2)))) (q (q (q (w 0xb0c13f820697af 0xca419989a297b3 0xa9c5d04bdb8656 0x92c2bf4bdd853e) (w 0x2f86115831897bf 0x37a488c1811221 0x49c4e94be38032 0x181428687bc97cb)) (q (w 0x160c2dc81ab02e6 0x11f4240847f0bb2 0x16e637087b50ef6 0xc442dc81270975) (w 0xb2c16982cf0f86 0x1ecc3d8830d024e 0x2f9406d8aef024e 0x1ba41e984be8b73))) (q (q (w 0x17942f6832d0062 0xb4416780b10bd2 0xdbc00c80990642 0xc4426f81ab0822) (w 0x374215842d061a 0x3042db85b301be 0x36c5778be50b72 0x2ecc4754019824e)) (q (w 0x1ef204cc72d0063 0xf4e3dd836f8a92 0x6641f645b99416 0x17b60c48b2c8bcb) (w 0xb720c7c18f0415 0x85c31442db85b6 0x1234245860685bb 0x18a624187b08917)))))) (q (q (q (q (q (w 0x181a374c19b12c5 0x2c2c596450d8a1a 0x7345bb4be58a02 0x2f9e079885296ef) (w 0xd025f4c3851291 0x13543dc4beb93ce 0x2fbe0e2888697db 0x237c5f8c1d10411)) (q (w 0x2fd6039820897e7 0xd7a5fbca5b1525 0xb4c4c64bf980ea 0x6444cc498d8f62) (w 0x19ba5fdc4d51333 0x152c3de4bfd978e 0x1af44c6876297ff 0x12bc210498d837a))) (q (q (w 0x13545fd8a729803 0x26364c6874a9807 0x135429a88cf0af9 0x1eca29ac2d3110e) (w 0x1af429a89e11802 0x1ee229ac76305a6 0x25cc3d848cf97fe 0x14d629a87ba97ff)) (q (w 0xb4c38bc7170f61 0x1eca600c7bf0472 0x30043b14c05895e 0x14d629a86bd0e5a) (w 0x14d2526c12b1499 0xdbe3a5898d06de 0x14d62c088510805 0x1e744c6c54d0f79)))) (q (q (q (w 0x27464e885809803 0x120c4e884d507a5 0x12bc60043d381e2 0xf4c603c7b313a3) (w 0x1d2c35e87b1119e 0x302617b85f687a7 0xbdc605c2a10bed 0x30360a3829b0632)) (q (w 0x81a56dcadb1479 0x2eac13d4c0f8312 0xda42f54c11856e 0x14841db839907ea) (w 0x11dc25d84bd008e 0x1ed424182b912ae 0xfd6078872d0472 0xc6460688f10609))) (q (q (w 0x3c445e872c8a43 0xa6c04c4c138e96 0xc6411282210bee 0xb2c16c8697029e) (w 0x1d2c1fa87b31826 0x17da1fac7bf0f62 0x303414d82250442 0xfd61fa86bc9827)) (q (w 0x2b74604c2f31811 0x303a60ac14f0632 0xc64182827703ce 0xdbc1e983f4981f) (w 0x4b4602879c87a7 0x8a43de86450a9a 0x1a5c609866e980b 0x1eea60bc1230252))))) (q (q (q (q (w 0x68c3ce88870aa6 0x1914103807100da 0xc1408f81e703ea 0x303415085210d2e) (w 0x1082182c11b0632 0x6bc10580711806 0x191434b8c09182a 0xc143378125023a)) (q (w 0x46c6028319123e 0x303a182cc170f66 0x304c01844218b86 0xc143df82390842) (w 0x30143a585c30e5a 0xdbc1e9811b0d7a 0xc1657985b28063 0xb4c01882370e2d))) (q (q (w 0x9da1b7c74b0ec6 0xdbc35e43d38312 0x181428f855c86df 0x2bbc27683d9081e) (w 0x12f41cc8369089e 0x25244b988cf076a 0x1dec3d884b30906 0x305c25a81fb0f6a)) (q (w 0x108635e8c130cde 0x1914227c22916d5 0x1a5c38b82cb0842 0x8dc2b486bd1632) (w 0xfd41b7874b0062 0xfd635e836f182e 0x89411082650bed 0xb2c38b44218632)))) (q (q (q (w 0x8dc3a5814f0842 0x1ecc35e836f0062 0x2c6434b436f87ea 0xc411b874b06de) (w 0x2a643dc40318d7a 0x1ef42a4854b0f76 0x17da1b7c1b5035a 0x2fba1fac2fd05fe)) (q (w 0x152c3dd87b90a7e 0x141a290c7bd0a92 0x13542aec20b078e 0x1e743dd87b90322) (w 0x1ef42a685490a96 0x1ef410e831096d7 0x2fbe3b181450c8a 0x17dc05981ef0219))) (q (q (w 0x16044ef85350156 0x152c3dd87b909aa 0xdbc1fa87bd0a92 0x1ee426a89de86df) (w 0x12843de85450a96 0x17dc2cd85d90bae 0xdbc5b583f50a42 0x2dfa1b7c0310f86)) (q (w 0x2fbc1b743f581e2 0x2dfe186876286df 0xfd623e83f50f61 0x1a5c3b182d116fd) (w 0x1d8a1b7c74b06de 0x23043e04bef91ae 0x1ecc33785830b26 0x300c1fa85d89807))))))) (q (q (q (q (q (q (w 0xc43e1874b17de 0x2dac29085f687eb 0x127446b85d90b36 0x1af446d87c307ea) (w 0xfd6018876306de 0xfd434b82d1178d 0x1d8c3a5836f0cde 0x644467436f8d7a)) (q (w 0x152c5f687ba87eb 0xa9c2fb45218a92 0x2dae2a887b8919f 0x1f0418885650b61) (w 0x168446745658ec6 0x1f0c2dc87bd0aca 0x1f0c2ec85830062 0x15965bf82cb0062))) (q (q (w 0x159434b82d1162d 0x1efc11c86bd0ec6 0x15963a5872d06de 0x4542ee81451609) (w 0x27c0c0826b0222 0x964129800b0152 0x9660fb8b0484a7 0x27c0888115028a)) (q (w 0x95c524800b0152 0x94c2ec85db0aea 0x2dfc16582d10d2e 0xc43e1874b0aca) (w 0xdbc3df42538ec6 0x1cb43a582370472 0x16c65fe86bc8acb 0x9622dcc8eb0f7d)))) (q (q (q (w 0x44408a8c03029a 0x292400580a9013e 0x17642ed857504ae 0x1a5c16587c306de) (w 0x94c3b185b105a2 0x2ecc2dc874b0062 0x1af4396874b04a6 0x95e38b86bc84a7)) (q (w 0x58c10c838907b5 0x17cc0b982170c22 0xe6430286070bde 0x12ec25e8047080e) (w 0xc4415c894908ee 0x1ec41b187b301e2 0xb3434b89cd093a 0x1dec12b82cf05a2))) (q (q (w 0x1df437087b70f6a 0x11f435e876303f6 0x1f0c3a5856504a6 0x2b5c26641638062) (w 0x58c0978c0682e7 0xc020b1c7630d7a 0x164c2ec421983ce 0x95e04c87be84a7)) (q (w 0x96617a82710bb1 0x1eea1b1ca570979 0x17dc29f836f8a92 0xf6c150830487b7) (w 0x17642ed85830f7a 0xc43e182590f82 0x11f45b6430582c6 0x1ef2203c7b307b7))))) (q (q (q (q (w 0x54432285658df6 0x89412c85f68b63 0x12142b242598442 0xbe417a8c0a8acb) (w 0x7622eec7c30b73 0x6243dc857d09aa 0x9ec3de850b046e 0x160c2ea85b704f2)) (q (w 0x2ecc04c85b30f7e 0x1cb418285dd15e6 0xc43e1816304b2 0x76635e87c10e96) (w 0x17dc1508bb31821 0x1cb416582f505f2 0x7664e881d884b3 0xf6423e8c050979))) (q (q (w 0x8a432287bd0f66 0x15343ce43058d7a 0x142e3de8305095e 0x101c2dc85b10631) (w 0x764285847d182e 0x1ecc01887c302c6 0x96418c44078d7a 0x127426286bd125e)) (q (w 0x1d2c0ec850b080e 0x7660b180310f86 0x28c212cc5650f65 0x12cc12c864507ea) (w 0xbec2fb86970f62 0x95a12cc2f505f2 0x17da12bc253054a 0xfd617a82f90546)))) (q (q (q (w 0x58c01887c303b2 0x1f0c0ec86bd04ae 0x95e0b1874b0062 0x1af43d98c1704b1) (w 0x1f0c0b18257060a 0x52c1b142598062 0x21244c3436388fa 0x1efc1e685930f3a)) (q (w 0xd8c0ad8099097a 0xa8c14e82a50bee 0x305c18282590632 0x7643de874b0f66) (w 0x95c35e847d02c6 0xc6204cc0310f86 0xa742fb8221098a 0x1f0c04c83f50546))) (q (q (w 0x95c0ec81630062 0x2662a787bc8063 0xc601881638e1a 0x11620ecc12f0d79) (w 0x2b4128425789aa 0x13542cc8bea84b3 0xd8e5d986bc860b 0xfd624180f11261)) (q (w 0xfd2203c4d51525 0x17da07dc0f101f6 0x14ba1fac28d052e 0x1f0a285c1e503e2) (w 0x172a2b2c74b0e12 0x1ecc2b285610c52 0x1ef43a587c305a6 0x1ecc3b181d90ec6)))))) (q (q (q (q (q (w 0x9c413685d68acb 0x6600c866e8b63 0x9b414583db0bb1 0xf6e3d9803104e2) (w 0x622dcc54b0f71 0x7141ed85f7052a 0x1d2c2dc8199040e 0x1af401887c111b6)) (q (w 0xf6e06388528033 0x15943b1801906dd 0xe5200cc70d0f7a 0x23c41d18845078a) (w 0x14bc561892d03da 0x81a2eec53f038a 0x13640cc85ef91b6 0x14fc0e2852d0bba))) (q (q (w 0x26b21fac03107ea 0xfd41b745dd87b2 0x1d8c38687bd0032 0x6e44cb40198aca) (w 0xc1629e830487eb 0x221a00cc0990031 0x76400c456583ce 0x664e887630f66)) (q (w 0x17da2f9c0530a15 0xa241478c0917c2 0x1fea308c0310032 0x1eaa314c83b114a) (w 0x1f4a370c8070aa6 0x232a37dc8170906 0x25cc3b247178312 0x229625488108f6b)))) (q (q (q (w 0x12ea467c1cd13e5 0x3455b492f915a 0x2d540c38011000e 0x265e03884b2930f) (w 0xb1a4bcc44712f1 0x27ce0fa89ad83d6 0x10ba518c1991525 0x2b3252bc31d0642)) (q (w 0x7244534ab780ea 0x12fc1eb848a959b 0xd545c743d78976 0x6a245c8910d96) (w 0x10fc5304b058aaa 0x2dfe03988f2962f 0xe925f5c4830b91 0x15042974bed89aa))) (q (q (w 0x225c1aa88948a83 0x2256113818e86ab 0x14c25b4c1cf16d1 0x21c22bcc5770af2) (w 0x15344084bef80e2 0x1502601c7af17fb 0x15243b74c058392 0x302603a820c980f)) (q (w 0x81a605c9a70d81 0x1f3a38bc2c90e2e 0x15243d44c0d8a92 0x153c3e74c0f8aa6) (w 0x190c1e686509823 0x15643d2464391ee 0x155c3f348f78ab6 0x139c3c387a312be))))) (q (q (q (q (w 0x22aa3c3c4e50672 0x141260ac1c10392 0x153c4074c178a26 0x306e22387d29833) (w 0x307608381010589 0x70460fc2230411 0x2ecc061865a9843 0x6341054c23884e)) (q (w 0x6cc1054c25844e 0x345ce4c27831a 0x25ec0474b9d830e 0x30a62c986da92f7) (w 0x30ae008800d01ed 0x282a616c0c50b3d 0x30be25d88a708fa 0x30c643f82ef0019))) (q (q (w 0x30ce17782eb175d 0x194261ac4b10131 0x12ea61bc54f1042 0x2342476c5b311da) (w 0x111c4b548d190d2 0x23b261cc6cf0d0a 0x14ba476cc19088e 0x25ac3514c198726)) (q (w 0x294a61dc80f088e 0xa2c4c34c3d800a 0xbbc5a64c3f852a 0x30660e98c18969b) (w 0x310617582710bad 0x1f7a451c8a30fe1 0x1bbc1614c439062 0x29a63f88a688ddf)))) (q (q (q (w 0x1ea24d6c2ef1359 0x12f2622c55b0a9e 0x154c3ee4c478c86 0x92c4d68a809893) (w 0x26b643782c501ae 0xcf419f84a510b9 0x31361868a829897 0x1e8434d894d0fb9)) (q (w 0x191a627c6c10f8a 0x1dba32bc6570906 0xb7c4084c5193f2 0x13c07b4c538d46) (w 0x1a8c07587ce98ab 0x273e17489ce98af 0x316606b8b9d0591 0x6a1aec35d0879))) (q (q (w 0x7245ce4c5b988a 0x2e7461582c898bb 0x207412b88a698bf 0xadc0fe830e98c3) (w 0x2e2a631c0f103fb 0x2e2e36786d1088e 0x7fe18881ff177d 0x6a632c8e10d65)) (q (w 0xb4c5e24c6794ca 0xb4c6314bc58fca 0x138c26f85ae98c7 0x6c2588c4489bf) (w 0x31a64fc87568b5f 0x194409788210035 0x1cba635c01b0a9e 0x2712636c7b1018a)))))))) (q (q (q (q (q (q (q (w 0xe7e2e285c9073e 0x27161618b4d1739 0x2d36195832509fd 0x153c39d812f03fd) (w 0x72412a41ff8036 0x6c0ff809898df 0x74c1c9805a83ff 0x16e453861700ba)) (q (w 0x2e8a638c29903fd 0xa1c176819d1426 0xa5414580c9000e 0x3cc29a84e502de) (w 0x2d4a639c24b01ea 0xba41768a73052a 0x31d61258c73058a 0x188263bcb911001))) (q (q (w 0x6745484c799722 0x2a4601980c900de 0x1e6a63bcc7718f2 0x31dc24188031522) (w 0x3d40798c1118ef 0x1ac02d4c798ab2 0x31745b3405b8006 0x2d9e50487c90f9a)) (q (w 0xa545b3805b18ed 0xbb419f8b9e80b7 0x2bc16282c90802 0x2c12480b3018e) (w 0x15642a78c7900b6 0x2f9a02dcc750aaa 0x16c3de40af81ea 0x29fc453405b8a9e)))) (q (q (q (w 0xa2c59989c516aa 0xbc44378c73052a 0xa544d6433f888e 0x30d4407833f1412) (w 0x16e2a7805b05e2 0x6a19fc44712e5 0x2d4202dc12f00b6 0x72429644018006)) (q (w 0x30ec60849ad93e6 0x4bc00d854f186a 0x35c62f405b80b6 0x31ac638805a938b) (w 0x2afa02dc4b303fe 0x445db41ff85da 0xbbc62c49f3800e 0x9ac06b4a7f85d6))) (q (q (w 0x207426a88a6957f 0x1d5c63188109667 0x6c2a7812f1822 0x1d025b3c05b16a3) (w 0x8e44d34b9f92e6 0x318439d880d176f 0x153c00c87570a9e 0x2d9e5b3805b0036)) (q (w 0x43a5f3c063021d 0x12842a14c35816e 0xbf4088454385fe 0xa645b34c59816a) (w 0x7f609781fc96cf 0x3c40fe82cb11d9 0x153c5a887571822 0x2d9c00c812f0036))))) (q (q (q (q (w 0x284a02dc5af00b6 0xb4431941fd85de 0x14fc17f8ac28b5f 0x16e02d871091db) (w 0x1baa5a8c43f0b3d 0x14ba5b3c0f501e6 0x150c0e4853f072a 0x6e44c84c5d8962)) (q (w 0x16e02d8a869323 0x29c262fca13187d 0x187a630c2ed05d2 0x187e00680070022) (w 0x31ae17f82fd1495 0x3400380110c2d 0x31ce11c8ae298e3 0x1e3c42b4c75899e))) (q (q (w 0x1f3242bc6f30fd6 0x75263bc80b0906 0x211a63cc52d03ce 0x2b62bd857d015a) (w 0x211e2bd82590af9 0x2d624f5c9eb0585 0x1dba5acc3f70472 0x2ac1624c7b8a9a)) (q (w 0x1d8263ec5810a6a 0x232c1614c7f98f6 0x15562aa876c9197 0xcd43814c818e0a) (w 0x2a7e0c48a9e9907 0x1d9202dc05b18cd 0x155c3b54c678b3e 0x1a3a643c761190b)))) (q (q (q (w 0x13445714c898246 0x323607a86d89917 0x1a32647c1e51739 0x15343ef4c918246) (w 0x14d264ac7a11927 0x2d4a64bc0d70022 0x67a64cc2f905ea 0x18ca64dcb2d000e)) (q (w 0xc6264ec123025a 0x35c29a415182a2 0x99c139857c993f 0x3274522863484cf) (w 0x2cdc2748b9c84e7 0x185a522cb5318f2 0x51c18c4c9d8a9a 0x2c945ce4ca185ca))) (q (q (w 0xb22592cb53141a 0x1a6a651cb370aea 0x153c30b4ca5823e 0x312c00680070022) (w 0x6c17c82f505f6 0x2d4c64d4ca780b6 0x7c44438a809937 0x20743f68c9b03ca)) (q (w 0x51c18c82a50a9e 0x229c02d801b0536 0x48c61d4ca7994e 0x2f2c60886a30d96) (w 0x329c654c2a50a9e 0x12c4018805b0036 0xbdc5224ca798b6 0x222c443880c948b)))))) (q (q (q (q (q (w 0x120c07881e503e2 0x1d5c3f686cb1936 0x20742f08c110fbe 0x291418c82a50a9e) (w 0x16c00d829b028e 0x229c62d84b10062 0xa9461d45e1994e 0x17846544a458246)) (q (w 0x6c62d84b10062 0x166c55445e180b6 0xb8c5f04c3b8302 0x7244438254994f) (w 0xa946508c9b03e2 0x29143514c9b85ca 0x1b2c3de829b1936 0x153c40e8c110fda))) (q (q (w 0x6c62d84b1114e 0x6c5e585e100b6 0x3da2f0c05b0542 0x1782522c2c510fe) (w 0x1af202dc05b0522 0x199a2f0c4b11716 0x196a5c5c12f0252 0x2cea64dc12f0282)) (q (w 0x8ac1168ca18512 0x327a654c14b0632 0x1b9a64fc01116a6 0x8ac5cb46e78022) (w 0x32ae09681290c62 0x32b609481230cb1 0x32b432d81350d09 0x1a8c4b58c10995b)))) (q (q (q (w 0x26433e84490a9e 0x153c25881fb00b6 0x7ec02d8cad096a 0x1fb4638496b896a) (w 0x153c0fd8c2f18e3 0x16c5798289051e 0x25ac25884b503f6 0x32ac3654c2f8526)) (q (w 0x46c18c8289051e 0x153c4b582fb185e 0x12d40fd805b14ca 0x19b422887ac92d7) (w 0x32be4fc8822985f 0x1b9a5f0c14b17c1 0x11443ad46e78f92 0x195422886308f93))) (q (q (w 0x12ec25e8c2f079e 0x18d425486ca879f 0x25ae4b58c449963 0x2d54659cb9d0435) (w 0x192c4f94cb590de 0x196409f8632996f 0x27c05c41398272 0x1c6c0f589da9973)) (q (w 0x29c45f086349977 0x1d2c2588748997b 0x153c2418810997f 0x114440b4cc18976) (w 0x11445cb4cc38d06 0xa4c1448be11952 0x12c46618483079e 0x7ec02d8cc115e6))))) (q (q (q (q (w 0x1992654c293096a 0x32bc61747c98f92 0x16c57984b1195f 0x12d445684b503f6) (w 0x32a44568cc18976 0x191a654c293096a 0x190a662c6e717c2 0x12fc2ad8ba117c2)) (q (w 0x162c2f146438512 0x7742d9802d07ae 0x1f4c66287b10182 0x19c43bf87c70dce) (w 0x12c42f087d50dca 0x12d40fd805b0c86 0x2b0465482930512 0x7ec02d8ca91572))) (q (q (w 0x1a12016c293096a 0x196c09a813f197a 0xb408d83191956 0x12d40fd805b0512) (w 0xf5e4528656805b 0xb21a7c397069d 0x11243e1402d851e 0x2ae456045e18d06)) (q (w 0x178e25a81fb00b6 0x178e2f186a91981 0x2cec22889730dcd 0x16c17b86ff172e) (w 0xa4c2f184b503f6 0x2e5a2f1c02d0512 0xbcc58182f70252 0x7ec02d85e3195a)))) (q (q (q (w 0x1f3a016c02d096a 0x1f3a2f1c79f0a9a 0x32bc25d464393f2 0x4fc32d46a9896a) (w 0x4a4318413f825a 0xb209fc13f0c6a 0x112433c402d851e 0x2e2c3da87748dcb)) (q (w 0x16c4b5802d0d6a 0x31423dac4b503f6 0x12c43b287610906 0x1dd43da84490ec6) (w 0xb435a8b8b0cce 0x12d40fd805b12d6 0x1ed606b8884805b 0x1842452c2e31425))) (q (q (w 0x52c43a46118296 0x334067816e90eb 0x205c58c86a692d7 0x2bcc5ff4a138eb6) (w 0x35c003891c9583 0x61c0038b56923b 0x1b4c5544b03801a 0xe3617c838c8da7)) (q (w 0x2c6617c853f0b4a 0x247255dcabb0e99 0xc24016491d851e 0x192c14d89f296af) (w 0x153c33e464b825a 0x197e079865e93e7 0x187a5f0c1b50a01 0x11243de461f8d3a))))))) (q (q (q (q (q (q (w 0x2bf43dd4bff8cfa 0x1994224874a9953 0x196422486969957 0x2441bd8042995f) (w 0x7dc5a3408b8116 0x2d1e0fb8bc886f7 0x308a10ac1fb0429 0x3d40ff4bc984ea)) (q (w 0x308e1788c6a83ff 0x2b22308c6110031 0x60458c4ac984da 0x2d2e0528b4a9633) (w 0x245262ec1ff18b9 0x13844e149158672 0xc16275830489c3 0x2082108c12b0421))) (q (q (w 0xddc48a48218256 0x7ae0f58b9c922b 0x75a4e1c0d71965 0x21bc48e4c6b83ca) (w 0xca42bd491d85ce 0x32f609286329967 0x203433e8bbb0f9d 0x255432d4cc18f7a)) (q (w 0xb8c1708b3a92ab 0x255408e8cbc998b 0x19cc0608b40997b 0x2d063d986c115e6) (w 0x2cda52bca570ef5 0x5a45494cc783ea 0x61c003800d0022 0x79465a4cc996a6)))) (q (q (q (w 0xa24173882f0632 0x22060c68880996b 0x2cb2665c24902d9 0x111c3a74ccd8332) (w 0x155c3d4474b8e96 0x29e2667c8190ffa 0x1b3a668c1cf13ee 0x15443ff4a139426)) (q (w 0x2dac3dd4cd3900e 0x1f6c2ab87a096d7 0x335e2ab87ae99ab 0x2d4a66cc54b18e1) (w 0x8841128ccd0512 0x192465286c099b7 0x111c3e14ca584e6 0xbdc4314cdd8fca))) (q (q (w 0xc645808a6e90c7 0x1a82537ccdb0332 0x1f3266dc69f0aa2 0x1a6a66fc7cb0aa2) (w 0xf6432b4ce1823a 0x338e16582b68caf 0x1e92672c5490fb9 0x335c4014ce78aa6)) (q (w 0x13a406b857c99af 0x33a61c685d716a6 0x255434281310c69 0x152c3a94131997a) (w 0x152c3ed49558eae 0x1f7a675c7df197b 0x33b640787bd088e 0x1d6a677c28f14e9))))) (q (q (q (q (w 0x3a435f4cf18e96 0xa3c65a4cf381da 0xa2417383191706 0x4c0518b109707) (w 0x2e72588cad901a6 0x152c4004cb58382 0x25fa67bc80f19eb 0x33ee2418cf987ee)) (q (w 0x2ee25f8c06917e1 0x7a40454cd999b2 0x326c35a4cfd8412 0xb4c5f54cff9716) (w 0x6860d089249a03 0x340e30b854b0bf5 0x30aa682c12f0d95 0xbac177804f11e6))) (q (q (w 0x92c0e6882f0592 0x1a3c58a87649857 0x1a3c0798c8c9a0f 0x5aa646c6b50246) (w 0x342616382c50492 0x1ad21edc0cb07b5 0x2d946674c899912 0xfec2bf4b658c52)) (q (w 0x342e0668a0687f7 0x34360e782490591 0x343e25f85670621 0x322409d812f0d09) (w 0x322609785de8277 0x34463b0812f0d75 0x344e3b5812f0d8d 0x342268acc890db1)))) (q (q (q (w 0x3cc6444d1785e2 0x1db2644c13b191a 0x392646c76b0aa2 0x1c4c6844d1982be) (w 0x1d4c2ab87488e27 0xefe13583be8ea7 0x1e9a673cce70ff5 0x339e67385510aae)) (q (w 0x342636385510d91 0x2caa68dc1611761 0xef41ca4b2b8152 0x34760978a82877b) (w 0x322609d80f51911 0x1da268fc8410945 0x3ea690c6c5025e 0x6744b14d2385a6))) (q (q (w 0x34960cb8bf892c7 0x32d2693c1270cd9 0x34a6105820d0366 0x26ba695c1d71535) (w 0xfea4d7c3350a7a 0xffc2c043fb8b32 0x16bc31e4599849a 0xc9441545af861a)) (q (w 0x2f241b14d2d865e 0x2f265ae853286c7 0x34be1d183af0a55 0x15f2698c1ef00cd) (w 0x94a48bc93b122e 0x12e218ac593062a 0x1e441a044b9839a 0x4c5244d338fda)))))) (q (q (q (q (q (w 0x233269ac32b0652 0x9bc05d4d3785a6 0x153440240bb81ca 0x290c3504d39981e) (w 0x1d544a6868c9a77 0x1acc69ec74d0e92 0x4ac09086329a7f 0x35061f8897e8c67)) (q (w 0x1f745d289490d81 0x350e38486b4974b 0x4fc3398bb50d81 0x2ed668887a0827f) (w 0x34463ee812f0ed9 0x19ca6a2c12f0ec9 0x2e943e24d47824e 0x2e9e5d386ca974b))) (q (q (w 0x1b226a2cd450d7d 0x48434c4d499a22 0x47435a4d4b8d7e 0x19626a6c68f0cce) (w 0x4bc4fc4d4f824e 0x354e093875e9aa3 0x13541d788410955 0x139459144ab9356)) (q (w 0x1d842a9876c9647 0x1f342a9879e9aab 0x35166a287c49aaf 0x26ac26a83af1a3d) (w 0x303c69c87a69a3f 0x26ec1f888248f4f 0x333c26a88411346 0x942412c7a708fa)))) (q (q (q (w 0x20942f14c0f87fe 0x347c27489a0904b 0x1e9c4d589d50956 0x1ab2255cccf104a) (w 0x87432646ad814a 0x24662fc8918904b 0x761d483b10039 0x347e2e084f70af5)) (q (w 0x303a4fcc12913f1 0xa4c2bd857d053a 0x353e0908d4e981f 0x1aea421c8430fd9) (w 0x2d4a6acc66d134a 0x51c14d88630542 0x2e9e5d388049ab7 0x1d9c34d81210d81))) (q (q (w 0x2f0c2eb413b8276 0xa1c2ba85e51092 0xa540cc8ccd16a6 0x12b402d828b0196) (w 0xebc4ee84a49787 0x250a6aec9ab09aa 0x11f44d585cd1a82 0x12b43608cd50956)) (q (w 0x12b43e24cd58f4e 0xcd43044cd599aa 0x35066ae8cce8c13 0x15f26afc4ab096a) (w 0x13542e689e7151e 0x2c8c24f83411356 0x1e9c66a8d5f0942 0x209a547cccf0956))))) (q (q (q (q (w 0x17340564cd586e2 0x1d9447086989abf 0x358e470869a9ac3 0x213a6b2c13b0ece) (w 0x16a356c4370d5a 0xaa40f68849040e 0x105452c826d0602 0x2b427c84f7087a)) (q (w 0x347c21e4d67895a 0x7b400e8c469a3f 0x10542528a590602 0xa3414c815d1a3e) (w 0x170423e8d651ace 0xac435685931276 0x182448c84ad0276 0x1ea200ec4ad0b26))) (q (q (w 0x20c25d3c7cf174e 0x2e940168ba719fe 0x212436982070036 0x99406b829905fe) (w 0x135c2be80ad04fe 0x11f400e89cd0a22 0x170449d85f90562 0x12b42558a8f0b26)) (q (w 0x18246ae8918803b 0x333a5d2c4ad0b26 0x745d289cd0a22 0x2a3c2c985f90b82) (w 0x35043d3401d8956 0x4fa5d2c4ab095a 0x1aa45d3c11b17ae 0x3526a0c47d192a)))) (q (q (q (w 0xac46a08d5b1abe 0x12ac25082fb095a 0x2e943d38d4198b6 0x3b415a4d5f803a) (w 0x13541478ccc9acb 0x1e9c62d8d67999e 0x10f26afc01d1abe 0x13dc1a084150d5a)) (q (w 0x2b0c26b83af0a22 0xa745a98c99071a 0x17e42e0893b181e 0xac400e8d5f0b26) (w 0x154c3f4401d8956 0x1ab641a876e871b 0x6a41ac4ad1929 0x2e946a0802d1ace))) (q (q (w 0x2a3c18488350f4e 0x359449a897e8613 0x12ea41ac5930d82 0x115c21f8835195a) (w 0x190a41ac2cb08be 0x1f143388699026a 0x11f452c88350f3e 0x12ac2c984570836)) (q (w 0x4d600e830908be 0x21bc17d89810ed1 0x4d44e687d90cee 0xc2422b845f08b6) (w 0x11f4255801d087e 0xccc25684a2803b 0x290c3c641358662 0x4d42e6852b0613)))))))))) (q (q (q (q (q (w 0x1de42bd86b901e2 0xcac19483270f02 0x1aca00ec47d003a 0x4cc3424457929a) (w 0x116e6a68d4f0cb6 0x1d243a6847d08ad 0x115e00e868d0eaa 0x35a251c5370b89)) (q (w 0x1122e2c2450382 0x17141624045919e 0x66c50845c5858e 0x3cc0b589be8c87) (w 0x20fc462483581ea 0x6740678924918b 0x154079816a926b 0x1aca4a6c82f1436))) (q (q (w 0x26063a1874f025e 0x2d9a508c0f302dd 0x10dc4924a8f9912 0x305a5d2cbdf032a) (w 0x66c2834c0f8322 0x5ac1614c1786b2 0x233c022883f01e6 0x19b40a08830808b)) (q (w 0x32263d087610f52 0x2532508c0f51421 0x7fc0064d41926a 0x353e6a886b29a9b) (w 0x1d5c3a4847d0e86 0x152c3d24d518e9e 0x40418c47a58f52 0x359e2a687569abf)))) (q (q (q (w 0xb2c53c4d698e92 0x220a6b5c30d041e 0x2f7a6b6c3af0746 0x6a6b7c415083e) (w 0x35643d04d7191ee 0x287449d82a89ab3 0x1d5a6b9c415083e 0x353e3a1874f1a9e)) (q (w 0x35424fcc9f90cc9 0x31a26a8c01d095a 0x11f434686b30246 0x74256874f0e92) (w 0x35d60968a8a98d3 0x18f4227805b13f1 0xbec35987571aea 0x12ac23e8d5118d2))) (q (q (w 0x74256874f0e92 0x12ac2568d5c8c7b 0x1a1409b863493f3 0x73c2f741378c66) (w 0x73c6b583108c67 0x1b2c4118b1498d3 0x20c43e786a30fbe 0x18f4634801b00b6)) (q (w 0x12b409d84ad0f4e 0x1d8423e8c509ad7 0x12b46b5813b0ece 0x1cc409786b098a3) (w 0x7041f689ea9ad7 0x2dd428a8c3b000e 0x21bc022819b182e 0x1aa462149eb85e2))))) (q (q (q (q (w 0x339c4f5801b00b6 0x1274178886f139a 0x11f431e8c510956 0x27c444a800696eb) (w 0x27ac03684d71842 0x2256178886f008a 0x16c64d8d470d81 0x12745ba8a63112a)) (q (w 0x18f4178886f139a 0xc4244ac4ab18a2 0x91406b822714c6 0x73c53c82c3041e) (w 0x145459249eb85e2 0xd4426a882713e2 0x31744f58c5a8a2b 0xbc4437849d112a))) (q (q (w 0x22562558c510c7a 0x35c1138d750c7d 0x73c53c82c3048a 0x62c464866693d7) (w 0x1dac4f5801b00b6 0x35544fa8c5d0a2a 0x1d8439287670d6a 0x11f443789cd112a)) (q (w 0x18f462882f1093a 0x1bd410d418b8956 0xffc2bb851585ce 0x1e846178d588aef) (w 0x1bd41e78c488deb 0x313c08d86a8879f 0xb9c23e8c3b1242 0x12b4255863d0316)))) (q (q (q (w 0x1bd653d862a8d53 0x225611082251389 0x1aa402d8c3b0dea 0x18f40c582e710de) (w 0xf3a354c4ad0956 0x30ec490811b0296 0xb9c35484ad08fa 0xf3e255863d0316)) (q (w 0x51c02d88630c55 0x62c31e86a9079e 0x22521e7c4ad0956 0x73c10d8a79048a) (w 0xd72354c2e710de 0x11cc20083ff1696 0xb9c1fd82c50a2a 0x8b411589c486bb))) (w 0x7f7 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516073564784185065478),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,117660630597718),(13,1425454),(14,1094496219915993147),(22,100611824025647),(24,117660227911766),(30,7822338328240803946633),(34,73449401725068867697614982),(45,15033811097),(60,113261375783055),(61,117659959230615),(69,435805674616520401644369838214),(76,14362001455),(86,1099011914909302966),(87,7896048723000072126550),(93,534854175943384603354314457224),(106,1062978719843991756),(107,1026919683100868776),(116,85765866643483),(118,85768014356507),(119,1044962121035997319),(124,12483526811),(125,73446855664506345412321311),(129,121508115734677),(140,98414009008210),(152,85772108693537),(154,138553297920195),(155,85771571175457),(156,702645114417979425),(157,123158188490785),(159,123155504037921),(168,869298093987930257),(177,14362722390),(178,36272091640008663909163026),(179,14564114486),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,564568668109027014758045581457),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(197,614091709883519472834553839798),(199,792729753027199111),(207,819750800968704134),(208,73450729886136376067539078),(209,1035927981128999046),(223,2271889873848535090615370251567138),(234,8707921672960638042284),(235,1053937981860438154),(236,963823652343128097),(237,1053944579064422538),(245,1067478468093370536),(254,9335147005211651268781),(255,102815948316811),(264,292766964282286097),(266,105562780344367),(267,123616834470152191827386402),(268,7084401006900703223964),(269,1139516821147631786),(271,2271877479334687806636249575604240),(279,105564995961004),(280,105564995960976),(281,4280162589091381600311),(285,13429734148749316948012),(286,2312442300355490579888528234397714),(296,837769598330101906),(297,1139547611231649980),(298,8929070911221921120426),(299,9335174031210683621558),(300,950361788171845811),(307,133605830926517),(308,116560246309013),(313,85771571437601),(345,4243161012903637934105),(365,123617277192009961460531234),(366,112736502093620529255030818),(386,626471715551038917278556504230),(388,8633954479007049834522),(394,626472924476781960265416843416),(397,80273610948675),(406,14794739153262386675778),(415,4612231007314721300512),(421,12027736546106405347334),(423,579418810166048820720061988999),(426,16309141534),(429,963883583378350214),(430,23112760263492200687188447366064302084619532206232),(431,8633913992245169733770),(432,1035945575865442438),(433,963870386016411671),(439,128657222672470),(445,130302598029450),(446,1094503917571219657),(451,76473560948512811589664939),(453,564558995484809328130700501135),(454,15705350223),(458,113263389532298),(459,128656552321162),(463,20771540470983943131799324541116284994),(466,129207784546474),(478,941364485930737802),(479,139102986346675),(487,614091710363161845297374052534),(489,11207630898),(490,76473708765685620539818156),(491,76167639856514552707088416),(493,6752197464743073595478),(494,1139544860908757149),(495,8412670175645416308881),(501,123159329751184),(502,130303873360038),(503,123159598211216),(506,127008761110697),(509,68915893003518413089505425),(512,10470252679),(513,117661972979858),(514,133055269986450),(515,73450914551752541345202310),(519,20771621605574722358532351492748804162),(526,119311374639250),(528,64684652639370260715405398),(551,869298093920854161),(553,9187505488733838868674),(554,8412692696941886718105),(555,73450877613228947408371868),(556,9335174031210683580598),(557,105563586494497),(558,1040432131049119914),(562,9187505488733100589209),(566,1026942225639678146),(567,1044962122311000233),(581,1990686),(583,138548934877277),(584,2515266406971510306941989988876316),(593,563013732679901276),(595,138553499295900),(596,508960090112655377),(597,9298253509369530007746),(604,69520134529876093897367686),(617,869297543963680892),(619,15705358563),(620,16242229475),(621,16242262243),(622,136355885326525),(623,8121000024),(624,277331515939597768003812868140),(637,128106460790951),(645,129206173704365),(646,1010195646232350740450671951938),(647,13724936101522781667380),(650,9334921798841399476370),(652,128108541313192),(653,136355079848104),(654,1121523315976560841),(656,1094499518383005782),(664,9187577560622870315190),(666,1094498968627724434),(668,563013732679770189),(669,58639839069354977142349958),(672,1058458625931321514),(673,139101979648157),(674,130307833036972),(675,138554371571884),(682,128655745876015),(686,8523413689380864647334),(690,8966180598543021482157),(699,626471715550939824890064625820),(700,9187573052623585460403),(706,4612231017210392879133),(707,436896998114123801),(710,13724918087124272185396),(711,5132063721132041249219137427275970),(712,436896997308817433),(716,1094498968694874259),(719,517963990832963606),(722,9150688575525389566132),(723,1117027414004367540),(724,1135041812513849524),(725,1135043461982617780),(727,6862891436131022536720),(728,16980476085),(732,126458199416918),(733,13825916982),(738,73450656103665879947215002),(739,563013732679901244),(750,995357646565670929),(751,80273610948638),(752,9298122867041077305433),(753,1687642),(754,1067480117562171565),(757,262473514573395310948597170186),(758,1117019716348870695),(759,788223404418801696),(760,846779546028261515),(761,1058443230822129803),(762,626472924144776597936163848386),(763,963869287847886934),(764,16711983320),(765,1035908187906162790),(766,8154415755863763951803),(767,1139547609687883957),(768,14647165200672710262850),(769,3187015),(770,14942313105852063088706),(771,15052993570294320398402),(772,123160135016604),(773,563013732679778385),(774,4243165518152532975645),(775,7896161342680993431751),(776,963872585375948886),(778,1089951383434608754),(779,80273610948720),(780,297140974714950986839901093940),(781,1026942225639629000),(783,810742502202245148),(784,1116972981198831736),(785,1053922586415644778),(786,1121529913046376658),(788,1917158),(789,1139516821147582617),(790,436897547668414481),(791,1094498417932353582),(793,8670811983992215576608),(795,391858252256043039),(796,517946396431867929),(798,8966113033551816966330),(800,76473561164692741804105885),(801,1040428282691068039),(805,477896845173195353846318374943),(811,9297807593624872656977),(815,56523075042764573104979992),(835,8523350641186648252554),(836,1139544311153000629),(852,626471110792787526907942264988),(854,864776897878794299),(873,1139544861848338609),(874,819735405792378934),(875,837749804301860922),(876,864771402066083904),(877,1099011914909532372),(878,1099011912359174291),(879,927821796849270862),(880,133056612122738),(881,14315123807345938333762),(882,8486186877131357364311),(883,98967590600794),(884,1040455772629491847),(885,1008886590141939808),(887,8633923006042299809964),(888,94018714427538),(892,1053958323832209555),(893,1135043453593067613),(895,1135006073687965820),(897,74962366992199753001402566),(900,562985691509030944),(903,57128644878783260614418486),(904,15033811040),(905,58639839069354977142194310),(906,1058448728716075162),(907,56523776109121263293095958),(909,1094503917571096746),(911,15704965174),(912,436896997979717657),(921,12214657078),(933,8265105217604838694970),(937,126457663143994),(963,15369683150),(973,1134987379708313724),(978,15436726350),(979,1917134),(986,626472924476817994559859818664),(996,9150422813660022513722),(1020,76171477310752275358351477),(1036,15436726385),(1037,1139539913106604205),(1038,1884334),(1039,1425511),(1040,35737282273297),(1041,1117015863091658841),(1042,8486150854381987700785),(1043,1094503917638443206),(1044,15839617219),(1045,9150625517433353994438),(1046,1058448728514674830),(1047,1094478076094898346),(1048,62126769430560),(1049,85769423954013),(1050,58639802126322834567553158),(1051,1058439924568932382),(1052,544997683828563985),(1053,1884267),(1054,123154966519841),(1055,8965991420966902775942),(1056,133605831188693),(1057,125902202396760),(1058,1062978716488294539),(1059,9003105606937009897652),(1060,139104596893867),(1061,68723839295520),(1062,1044962122311065775),(1063,1139547611231568050),(1064,133605831123122),(1065,963850593868234838),(1066,707150362641645626),(1067,33853022344527157685223464),(1068,9335079445721964413122),(1069,1139531664957218976),(1070,16980418780),(1071,517946396431925270),(1072,963870386218524806),(1073,869290946961080477),(1074,1139516820342284448),(1075,1040432131183337622),(1076,9150593984536427307062),(1077,562999986703556637),(1078,9150404799260976144438),(1079,16980418748),(1080,1687582),(1081,113262583488576),(1082,106114483200145),(1083,133606032556210),(1084,16309330098),(1085,1139516821147631770),(1086,846779546229497995),(1087,103366643826827),(1088,8670811988390934077609),(1089,1062978718233223343),(1090,1139547611231699122),(1091,1094504467595583658),(1092,1094503917571162290),(1093,517964540790104090),(1094,1139547611231748312),(1095,1035945575462789254),(1096,1916958),(1097,1040432130981970062),(1099,15705161758),(1100,8929061886975671803965),(1101,113262583087151),(1102,113262583988288),(1103,15503745190),(1104,810743601982406702),(1105,15369650290),(1106,8966176071850697089197),(1107,1917102),(1108,6457126115804684189728),(1109,128657894260832),(1110,138553498763357),(1111,129206173802669),(1112,138554371612844),(1113,68727597850712),(1114,47832447107097),(1115,68723839074333),(1116,136351657074840),(1117,66528238821401),(1118,517946946456313882),(1119,136352328237229),(1120,66528238903321),(1121,12550840474),(1122,601709588411321238805166506118),(1123,1135043453391888414),(1125,6936818038307289350166),(1126,563012083009683516),(1127,846779546028187787),(1128,5030592243527460782342438541246496),(1129,508942496047685664),(1130,12012937238),(1131,12684107808),(1132,1040455772024528918),(1133,11878801440),(1134,129207784136843),(1135,129207784038539),(1136,35738087587869),(1137,63225878470694),(1138,139102985822269),(1139,1117027414004408500),(1140,30239925461017),(1141,63225878470678),(1142,9335174031210683146397),(1143,139104060407989),(1144,103915594293390),(1145,96218677321870),(1146,12012937254),(1147,15436726319),(1148,16442663000),(1149,9298248997517256466510),(1150,15637356632),(1151,1139544860908855483),(1152,95667175825440),(1153,66527433515033),(1154,15705161775),(1155,1094477525197996179),(1156,864790646137094288),(1157,7084401006900703273116),(1158,9187505493132019597506),(1159,563016481593114706),(1160,136352328163480),(1161,71333707672649395509747776),(1162,1135044011537080521),(1163,616567893005251421378190950552),(1164,1121530463070650568),(1165,414381199000330269),(1166,5132019140479514595132232758034582),(1167,106115020226720),(1168,74960522106096258303393944),(1169,9298280542513307254996),(1170,1094477526070509718),(1171,1094477526070542490),(1172,869297544030929050),(1173,139104060383445),(1174,1139547611231781084),(1175,9298167905234562252832),(1176,73448811145479500027363354),(1177,977398780709625990),(1178,8966158069546815512711),(1179,292766414593564689),(1180,1121530462063894697),(1181,136905573990569),(1182,121502545149984),(1183,1094498968359362743),(1184,127007620407462),(1185,1099011915513651410),(1186,8929021365024385925136),(1187,134705811759192),(1188,414381198463688735),(1189,8412728726838417309849),(1190,73449401725068868234485894),(1191,134702725243050),(1192,5030639290387257434695406313472150),(1193,436896997308620825),(1194,15436562490),(1195,563003285842771994),(1196,1099011914909311159),(1197,563003285842837578),(1198,1425487),(1199,70126220951341723301773506),(1200,522480785875066962),(1201,1040455772629557383),(1202,396364600662482969),(1203,544983388365463574),(1204,396364600662482975),(1205,1022435325195247754),(1206,124802355322962),(1207,53330676514841),(1208,544988887400054809),(1209,563003285842886688),(1210,463919145969901590),(1211,73450914556265487358607560),(1212,4612231007314452414493),(1213,435798722628920782726720356384),(1214,136355079921832),(1215,414381199000559647),(1216,1008911882129981473),(1217,119303521927200),(1218,396364600662286361),(1219,68915671624575129729958038),(1220,2515308503280075497729613917339700),(1221,71032915207958055708082318),(1222,14362001487),(1223,8523413676186859257991),(1224,15503999145),(1225,136904701657257),(1226,85218325913682),(1227,1008923976020402319),(1228,1121523315976298665),(1229,1121529913046130869),(1230,563003285842821152),(1231,1121529911972389045),(1232,8412728729037172129949),(1233,9298276039463033012434),(1234,436899747295649817),(1235,47832447205407),(1236,414381198463688733),(1237,73450951463264434129584322),(1238,1058470169796780186),(1239,76473561160204537420161218),(1240,414381199000559645),(1241,98414076256338),(1242,544983389170819097),(1243,563013731270271005),(1244,1139544860908806301),(1245,1135036313882042570),(1246,9298253517067185127626),(1247,7158129430352400441490),(1248,9187523502575880781906),(1249,76472970675220451356410024),(1250,8412557569709464420508),(1251,819754099772031030),(1252,544757697290793403921059741836),(1253,436899747295928349),(1254,9335079443521531822237),(1255,1103484725190959258),(1256,15101247574),(1257,35738087759904),(1258,9187573052624927908041),(1259,292766964349394973),(1260,623996742166823858302160109778),(1261,1094504467595583690),(1262,1139544311555875029),(1263,1139544311555596466),(1264,53330676514847),(1265,102816485294234),(1266,133605831155925),(1267,127008761258150),(1268,1139516821147566234),(1270,1089975025887764626),(1271,8929066404872709161106),(1272,1139544311555645621),(1273,10200932376),(1274,1058449279075721355),(1275,138554237280443),(1276,601709892007988348847776088220),(1277,8560329705972183711912),(1278,8929061901822569136274),(1279,1094478076094881962),(1280,1139539913106481325),(1281,1139544860908806325),(1282,1139547609687875765),(1283,842273746773524627),(1284,842273747780214938),(1285,1139539913106366621),(1286,1058470171071824010),(1287,8929066404873044705419),(1288,1022419930287661190),(1289,9298276008122253246514),(1290,109407313256470),(1291,1058449279075868826),(1292,139104597278893),(1293,1094478076094898330),(1294,1121529911972421813),(1295,53199119357155448965939336),(1296,842270998732841130),(1297,626472924476854022259514900667),(1298,125908511481958),(1299,76472675500278829288685715),(1300,8670987639222433071242),(1301,15100985398),(1302,1094503917571219669),(1303,12215238710),(1304,69823804974949733793915014),(1305,15436529718),(1306,8117414157133615882380),(1307,139102986313901),(1308,68915892985501815422681256),(1309,1121529913046163637),(1310,1040428282691272873),(1311,103366643761299),(1312,544755278406032920444406988938),(1313,481935743771074586),(1314,846779546229506194),(1315,873796744135131270),(1316,8966135548799832473746),(1317,837768498281513018),(1318,4612194960923368349713),(1319,91812912316438),(1320,4624869764775942602002249773301894),(1321,8523413684433464967302),(1322,1040450824424702118),(1323,14361845782),(1324,9335151502765642449052),(1325,127008760782983),(1326,9003020029747459407968),(1327,9335174031210079281335),(1328,396364601467789343),(1329,123158188392481),(1330,12885426223),(1331,4685796232026425186603036470329518),(1332,1089970077414260850),(1333,8412584591307564245134),(1334,564559297937638673671957897362),(1335,614088990169261131205445017760),(1336,98967590600734),(1337,9298276039463032750258),(1338,8412526042313250930856),(1339,16309330134),(1340,7158183480145401471146),(1341,7158183480145401471149),(1342,74959009283906837427200087),(1343,9335079425928473149594),(1344,9335169527061367193780),(1345,864790096045736000),(1346,824256600088977543),(1347,1425438),(1348,522480785270988887),(1349,436899746691678225),(1350,102816283992218),(1351,67706930290402990635401249),(1352,8523328107792261324935),(1353,8523413693231168536710),(1354,1094503917571063974),(1355,8486466149785069477952),(1356,1094503917638443174),(1357,12550840490),(1358,11745444009),(1359,127008760193063),(1360,76473487157030168680571050),(1361,121510397894802),(1362,9003105604190109843602),(1363,8670987641421523443850),(1364,1139544861848338604),(1365,1139544861848338603),(1366,130307833036971),(1367,6862977020473640075402),(1368,1139539913509134509),(1369,1139539913509036205),(1370,842269349196808334),(1371,1040445325188653191),(1372,1116976276981891161),(1373,1008908581582118970),(1374,968374537145409671),(1375,1103507265045233832),(1376,614085967227338115000784568352),(1377,1139547611231781052),(1378,1058470170803527855),(1379,129205167055017),(1380,16980459701),(1381,123709286932626),(1382,102816015556779),(1383,1040455770549117063),(1384,792729753027223687),(1385,56523923687580200839815198),(1386,68725718106141),(1387,8412728724089973784721),(1388,96768768532615),(1389,579425760714622238660811366566),(1390,128655344132265),(1391,65289410570967669760229521),(1392,517961789863288857),(1393,517967839324987442),(1394,9003105586046356045980),(1395,843806),(1396,1761310),(1397,139104060145757),(1398,74961924229792541808378024),(1399,1008923974476701785),(1400,8523413671788208767118),(1401,1117015867252736089),(1402,563003285641371677),(1403,117112015798416),(1404,436899197137412125),(1405,7896134288640320413774),(1406,8634085116382599127127),(1407,8929233021562488823895),(1408,96768768655499),(1409,1026919682631073959),(1410,1425515),(1411,626464157735231702525732356240),(1412,136902151077918),(1413,128104850071694),(1414,70730536080009972552138919),(1415,1121522216330772632),(1416,64684468167424274725011607),(1417,1103511113872875695),(1418,436899197539835933),(1419,977328953398583327),(1420,9335169527061300125869),(1421,1008925627905581208),(1422,73146875099735434166681735),(1423,4929100957977402469016370397888576),(1424,114912791191690),(1425,129207985881292),(1426,8670897555134318182538),(1427,15772459214),(1428,869295345074798638),(1429,133605830647955),(1430,1117019716348870822),(1431,1099011914909589718),(1432,1103480874954039442),(1433,16309313710),(1434,517963990765748250),(1435,1135036313881641130),(1436,66800235601394356569202717),(1437,1116991675178483832),(1438,1090000867968204970),(1439,8265105178570498179094),(1440,9150675054829426114656),(1441,85772310077578),(1442,70729835225346106966786186),(1443,16913375373),(1444,68915893012529460567990440),(1445,103366643605651),(1446,15571148995),(1447,4612203982418153283610),(1448,977344347165614102),(1449,124806650757288),(1450,8412557571359201657000),(1451,106115153797167),(1452,34760565381073157854027831),(1453,1135040155125457008),(1454,914334090999971996),(1455,9150548930945954291766),(1456,8670843516337842946223),(1457,5111754073522684053995493568864398),(1458,126459005190283),(1459,8264983604474263158880),(1460,8670811983992216232071),(1461,128658297241686),(1462,74961665921305920362217504),(1463,18777373889419200718953653516160606242),(1464,4464630029828476837910),(1465,1139514622124294174),(1467,842270998598623371),(1468,824254950485901447),(1469,851276548451647627),(1470,842270998262898835),(1471,932341341543014539),(1472,8670987630975357599883),(1473,76473708729634283465400480),(1474,1135036313881682090),(1475,563016481593024537),(1476,69823804974949733793865862),(1477,864774697848676383),(1478,8671010152272834715817),(1479,15435964446),(1480,544988887400505376),(1481,1022419931495760042),(1482,136904432869548),(1483,810742502202212376),(1484,1053941280395296874),(1485,846779546028318867),(1486,1026919682631098536),(1487,76169041687463665823301664),(1488,927840490828922958),(1489,15705358383),(1490,73753441154561926472589481),(1491,8265010643115799937057),(1492,1139544861982597307),(1493,96768767647783),(1494,963853886832238615),(1495,1008905284121591904),(1496,544755279439118145865691332752),(1497,963870386016215063),(1498,1008919579114192929),(1499,517961789863288863),(1500,1035926881885814886),(1501,4464630029828476887065),(1502,13087752347),(1503,47832447107103),(1504,62126769537071),(1505,76473708770187572711710873),(1506,76170591209447962200891424),(1507,35738154688537),(1508,8670987631525918752924),(1509,15033172015),(1510,5111721881337825933207185560600721),(1511,15033229408),(1512,15705309280),(1513,837769598330101899),(1514,1035911484024561697),(1515,869298093920878737),(1516,6936818045462236225706),(1517,138555110088899),(1518,1121509568456892494),(1519,1099011913835569335),(1520,1040455770616176806),(1521,3246946730140288335879),(1522,9150625516330419536014),(1523,66498483964537087903039633),(1524,914281307998478367),(1525,563013731606028348),(1526,1094503917571121322),(1527,96216999387166),(1528,1058442681200550027),(1529,1058470169058599051),(1530,932341891634380939),(1531,8523413693231168536719),(1532,70729798237268071574225031),(1533,9187573052624927580329),(1534,16912449615),(1535,963853890657984601),(1536,14362984534),(1537,16913121404),(1538,1058458625931436205),(1539,12885778496),(1540,932341341542989959),(1541,1008859098928046130),(1542,876634),(1543,1121523314097250473),(1544,737327),(1545,7896075754493575372886),(1546,1008909132479422560),(1547,1040455773166362759),(1548,1062978718568767627),(1549,1116946039942357079),(1550,995398333932773533),(1551,788225053955334286),(1552,842269349196734606),(1553,1139514620849135674),(1554,824254950418817166),(1555,100617059377294),(1556,9335174031210079502548),(1557,626471110534501579180253347979),(1558,4243161012903638130719),(1559,9150512885652569923662),(1560,76472970648195005167239307),(1561,9335061411529963667552),(1562,66498779112442267255906444),(1563,79169199661088),(1564,74959156637157203684622366),(1565,1139544312092524725),(1566,8523413684433464967315),(1567,8412557571358731739286),(1568,139104060137653),(1569,1008859097451585568),(1570,1687599),(1571,927820694585835552),(1573,139103590678684),(1574,7084360466806669279264),(1577,1134992875521056829),(1578,85772310036623),(1579,85769423413275),(1580,76472675473257231524511897),(1581,1687726),(1582,9335110965419515945117),(1583,601709891897159250223108923542),(1584,851283145185796126),(1585,37782289463144991374442527),(1586,837705266966544413),(1587,7084067686645966045206),(1588,8670843515787280916512),(1589,1053939631262097546),(1590,963870381855465495),(1591,73148682903179255057121453),(1592,98967590600816),(1593,4243192539750297198647),(1594,8375339773454902059063),(1595,1135035756072149085),(1596,8707921672960839467182),(1597,12885549120),(1598,8966135550998989988018),(1599,13825998912),(1600,128655746777152),(1601,74962366992199753001443526),(1602,126456722743360),(1603,126457663193152),(1604,8265069192108434898991),(1605,4243233078744281964594),(1606,128658297061440),(1607,1026919682966642856),(1608,6862891410292029530143),(1609,15033172047),(1610,15034073184),(1611,73450656274817509529845928),(1612,1139535513248047272),(1613,83569393803297),(1614,80273610948687),(1615,8966144558197707735208),(1616,9150454355904878149752),(1617,623995835472459123137264828570),(1618,123155772473377),(1619,869297544030847121),(1620,8634085150470546735193),(1621,7896044216647773003834),(1622,85772108308513),(1623,7895909108658951888924),(1624,648571678561140766),(1625,134156727894211),(1626,8412557569709665771688),(1627,810742502202146832),(1628,954862089062776981),(1629,1094503917571096749),(1630,126458870505568),(1631,102260353384506),(1632,8929187985566685069343),(1633,9298275989428407902297),(1634,9150454359204419666040),(1635,9298226495469085237418),(1636,69823878761926028430770344),(1637,7158178974346951868550),(1638,9150625516330956480680),(1639,1884366),(1640,9298217462428689891503),(1641,133056612319346),(1642,8966176093294126833865),(1643,138553901826172),(1644,126455918198952),(1645,128658296766492),(1646,9298167937122211668057),(1647,15705358426),(1648,8264843959342521901081),(1649,103907808591898),(1650,128657893761120),(1651,15705358542),(1652,626471413319574983329378107560),(1653,15436873824),(1654,1117015867252408409),(1655,68915892985504014513070252),(1656,9150593984536695742522),(1657,10469466139),(1658,136354877866097),(1659,16644882552),(1660,4243165518152532975647),(1661,37783175050993312379396127),(1662,3570137421548684402711922130141318),(1663,105563317608481),(1664,4612208489316584267835),(1665,126453636219014),(1666,61579161247777),(1667,7084252339178557669407),(1668,15705358366),(1669,968376736504135827),(1670,8670811988390866796691),(1671,508960090112925728),(1672,8634085138372831223839),(1673,1035933474257379361),(1674,7084207325725359611937),(1675,626456299680560257235109888134),(1676,4543794599349140874029354768793736),(1677,37222846517228019213326997614924824720),(1678,58035080944080237218766879),(1679,616567893005273939377871536278),(1680,125906967076897),(1681,73446855664506345747865631),(1682,70729798237272470224715911),(1683,7600743148397011410975),(1684,8412557569709665730702),(1685,8633918499143869104266),(1686,1117019716483563715),(1687,129207784677581),(1688,918831641232777354),(1689,116561924391024),(1690,133603750527158),(1691,4612194984015327404091),(1692,15705161807),(1693,70727916245988002899394586),(1694,70729761343769473827946527),(1695,8634004070284359598138),(1696,601708682491751311825274593437),(1697,7084112706696703639582),(1698,123158187950113),(1700,1053965470992777249),(1701,85767947296801),(1702,8412557569709195894923),(1703,8265006138411090305082),(1704,8966113033551816949946),(1705,878307482668359705),(1707,15705161818),(1709,1022423230030520473),(1710,42041764574133294031844150251710070940),(1711,8154330178673609777307),(1712,864776896402382880),(1713,8264843959344669614112),(1714,702611573675876402),(1715,12482895930),(1716,13825949754),(1717,1008906376451637281),(1718,1058467422225785007),(1719,1094496219781619895),(1720,15436726446),(1721,5050921696969480116896857270435992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082778,get4 s2082778 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082778 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13c1d783e7011d 0x2d7407b804b0a5e 0x23e30482e713d2 0xf9e2ba85251751) (w 0x1bd64ee8d2f0949 0x33a41fd81b7011d 0x24842ba83e702b6 0x21bc1ae8245049e)) (q (w 0x12b437a860905ce 0x62c4fc86a900b6 0xf3c25684ab0c7a 0x91411280d6811f) (w 0x21bc0e7821b14f2 0x14942d8424f85ce 0x3074490835d93e2 0xaa1fdc2e70436))) (q (q (w 0x10c421b83830362 0xf9c06a85cd0af6 0x52c4f483eb00f2 0x24841a980370202) (w 0xfec122883f01ae 0x21bc4e684a1095a 0x317412782e713ea 0x18f40c583cf011e)) (q (w 0x3174127805b0956 0x12ac25683cf011e 0x35ca01bc18b0c7a 0x4e4623408f8836) (w 0x6dc64480951926 0x4e60ae801b045e 0x4e20c5cb530f69 0x10cc2bd84d7181e)))) (q (q (q (w 0xec44e2893b0862 0x129417582ef0752 0x164c23e808f14b2 0x29e2047c4ad1896) (w 0xbbc0e08ac303e2 0xa7c02d893b138a 0x12b4625808f08be 0x12ac01b85930c7a)) (q (w 0x24ec218884e811f 0xe8c29789c50576 0x12942e982eb05de 0x4e6256859314b2) (w 0x182409c841b1231 0x27e422c84e5095a 0xdc2c9863d011e 0x1004068408f8956))) (q (q (w 0x296448c84151a3e 0x27a451f84ad0c12 0x24ec14e82a503d6 0x2ea443783af08a6) (w 0x164c31e808f05ce 0x16a047c4ab006e 0x2ab426b891714f2 0x114c2e085110da6)) (q (w 0x3462c982f110de 0x14fc2928a9b16a5 0x127449c80d108b2 0x21bc4e685930942) (w 0x357c4f440d185e2 0xa7467481eb0da6 0x21bc4e6893901a2 0x127c24e82f11446))))) (q (q (q (q (w 0xdc2c9808f0942 0x353a01bc4ab0c7a 0x11f43a48457093a 0x1d82047c4ab003a) (w 0x1bc441740d18622 0x16644ac84dd1436 0x286c02a882e8273 0x10ec4b5882a849f)) (q (w 0xd4e0cc8c2b124a 0x21fc61885d11749 0x33407b43a98496 0x31041d488c512a2) (w 0x312c49a8bc306a6 0x12b425283af0c12 0x135c09c43539ade 0xdc04784ab06a6))) (q (q (w 0x75c02d89108273 0x2534417824f157a 0x92c09c849d05e2 0x4e601b84ab011e) (w 0x25ac49281930341 0x14bc62081d3138a 0x12941d783a31ada 0x35bc62586f51aba)) (q (w 0x12b4255803703fa 0x64c1ae82ae8343 0x20bc067892518be 0x12841788b23129a) (w 0x12ac09c8d510342 0x1f244d24139806e 0x1d3c35982910cca 0x7401b8139095a)))) (q (q (q (w 0x11cc21e419388fa 0x281c14884d709fa 0x14542bb80cd0b32 0x35bc1258a590c12) (w 0x30745c141d785ce 0x12ac09c84ad03ae 0x75e01b81930496 0x253414480cf1239)) (q (w 0x22940e781a11a82 0x92c173821b03ae 0xdc25581390326 0x24e41468a4a819f) (w 0x1d442c988ed139a 0x22bc4cf83008273 0x106c30d843114b2 0x12b43048d5d1232))) (q (q (w 0x743a8808f0272 0x12ac0678593006e 0x93c1778b94803b 0xffc52f893502de) (w 0x2e52047c59317be 0x297c04784d703fa 0x23c149801c811f 0x762558037019e)) (q (w 0x17342a9852b0f19 0xc9c3bc81350af6 0x7600e832b0652 0x12f201bc8fb0f59) (w 0x5aa047c479076e 0x33e1438abd019a 0x2a7409aca9b130d 0x64e00f8b788273)))))) (q (q (q (q (q (w 0x32ca0d0cb7b0be1 0xd8c35841d78656 0xfc4215421b9766 0x1b6c2cb8c9686a7) (w 0xd8e13c86b086bb 0x68a1d4c9a70d71 0x3a415b43af8042 0x1afc07682b68763)) (q (w 0xa7453a43b18762 0xa7412a43b78546 0x21bc65a43cf85ce 0xb9c15183cf053a) (w 0xf9e0e78bc8879f 0x136a1f5c4830fa1 0x190c1038a93038a 0x71410343fb8446))) (q (q (w 0x34a219c2210863 0x29a221bc0030016 0x23221dc2a10536 0x21c08b4105820a) (w 0x114e2978806887b 0x14ba22bc54d0f55 0xa2c534445f8756 0x127e4a584cc88e7)) (q (w 0xb7c46944a182a6 0xef61d083bc894b 0x204a255c54f1019 0x1f8457f8447053e) (w 0x14560cb882c89bb 0x1dba2bbc2711a51 0x1cc0b645998952 0x9245be45d39812)))) (q (q (q (w 0x68413f8b768c37 0x1aa606089668c7b 0x1d94378c4891261 0x10ba37ac68f0eea) (w 0x166431f47b58686 0xb601687668b33 0x12bc55388cf07cd 0x21fe0ce898e8f93)) (q (w 0x225613e8a9f085d 0x22961f883f714b9 0x1daa462c3f715f1 0x9b42ec48c992c2) (w 0x25247dc5a111a7 0x2cd248bc1ed03e6 0xe8c1ca491d8712 0x340038a509263))) (q (q (w 0x24e654d8254926b 0x1b2a4a8c2330ead 0x8e43ab4961934e 0x25ae075847a92cf) (w 0x77e0f181df056d 0x257a0f1c8bd0e75 0x3c423d498f969a 0x1d9c6b1874e933f)) (q (w 0x1d9c5e38672934b 0x27a62a887dc93bb 0x27ae29583a101a9 0x1caa4fcc3111139) (w 0x333c511c199177e 0xdc427f4a518312 0x8c416495f92be 0x8e27e837106b6))))) (q (q (q (q (w 0x13321b8c1891445 0x25401d80e31342 0x48418840e380c2 0x12542e686da9447) (w 0x135425684af1356 0x1d844eb86949357 0x275e16582e705e2 0x23c413381910019)) (q (w 0x28343e480531702 0x73c25784d50e36 0x15b44eb80368f93 0x133c57182370586) (w 0x20b41038bf7041e 0x1e740e787ab07ee 0x1e7c3d187c914a2 0x1e9c25686bb0f3a))) (q (q (w 0x12bc622870b199e 0x133c5fb820c93af 0xae42b98189037a 0x3c41fb823904fa) (w 0x12b43ce80c50f3e 0x2bc2528c4af0d76 0x1e7252ecb2d17ee 0x12bc35d84ad06e2)) (q (w 0x29443d584d514ba 0x333c3d384ad0e56 0x275c3a48c450e16 0x2a745d04371895e) (w 0x175440d826d0a4a 0x11ec23e83850bb2 0x160c01b80f112fe 0xfdc26786bb0ada)))) (q (q (q (w 0x12b43ce84d50f56 0x66452e84af0f3e 0x1c2c4eb874906e2 0x12b462287a7199e) (w 0x64c03b4371895e 0x7141fd8437041a 0x136c1438b950532 0x275c11c872a93af)) (q (w 0xfdc2678573046e 0x1caa4ebc79d0f56 0x1401389fd14a2 0x1e7c4eb85071526) (w 0x12b43d5874906e2 0x31442f49d7895e 0x6240cc872b10bf 0x1eac35d874913ae))) (q (q (w 0x206425784ad0f3a 0x12bc62d84af0f52 0x1e9c26a8cce9033 0x79c29687a693af) (w 0x88462d4a5183ea 0x275c528831894bf 0xb643784a5194be 0xc5434a82370f5e)) (q (w 0x1314264814f134e 0xa4c152872b14a2 0x3c41b884ad0f3a 0x12bc3cf86bb0e92) (w 0x94c3d743159032 0x1326186884b0596 0xb443d7849d0d29 0x1326186884b0992))))))) (q (q (q (q (q (q (w 0x1c2c0e283ed110d 0x31143d38ccf0312 0x71460f4a51977e 0xa64528872a94bf) (w 0x1d8426481270cda 0xdc4256879d062a 0x206425786bb0e92 0x132609384c8862b)) (q (w 0x1d84151829d1741 0xc545ee866d0992 0x12bc35d874906e2 0x29ac10543159032) (w 0x1e9625787a48993 0x11ac2cf80c10cd9 0x133c4e04819887e 0x1cac06287b509fe))) (q (q (w 0xfdc35d846b0532 0x1e7c256879d0f56 0x1ed427f4a6b895e 0x1eac2c1896d0f3a) (w 0x13fc40c85c089ff 0xfdc535866d0182 0x12b43ce879f0f56 0x1e941b884af0d76)) (q (w 0x119c4bb87a689ff 0xdc43d284af095a 0x13543d3481989fe 0x12bc27f87a512db) (w 0x12b4528879c94d7 0x29ac4c88ba10d76 0x20642e085970f4a 0x294625784ff06e2)))) (q (q (q (w 0x14d405589ad0df1 0x1cac125884d127e 0x29ac4c88ba114a2 0x13fc40c85c10b2e) (w 0xc541b884ad095e 0x12bc3d344ff8f4a 0x1e960e78c5a8df3 0x6c109812713f1)) (q (w 0xa7c0e787610cda 0x1aec3d48a9b053a 0x49c10780d08427 0x6643b0866d040e) (w 0x206635d82930532 0x22bc34a838512d5 0xfdc40c825505da 0x333c38587c90f56))) (q (q (w 0x84c5d081c9188a 0x12b43ce879f0f46 0x6e418a84af0d76 0x12bc3d384ff06e2) (w 0xc5623e84768427 0x2cdc1b8c5530c45 0x2e74008800d000e 0xe3227fcb530b86)) (q (w 0xe3627f833d1646 0x2d2227fc2e5089d 0x47435e470b8542 0x206634b82a10cde) (w 0x19ba0ecc1d90f65 0x1a5c018811d0522 0x1c32308c6110d7a 0x247c11489f98a9e))))) (q (q (q (q (w 0x2062528c11b0f7a 0x17dc116831905ca 0x46c3088ca714a2 0x184624d8be6845b) (w 0x8b43b189d103b1 0x8b664782c683b3 0x1a5c3378c1302c5 0x191435e811f024a)) (q (w 0x4ac35e416383b2 0x76432281630ec6 0xb8c1108a7882c7 0xb8c2fb41d98382) (w 0x148451d464585c2 0x7d42b248198062 0xdbc26a89930bee 0x266400d45659032))) (q (q (w 0xdba290c54f0a42 0x7044df81f1110e 0x17dc4fc85c51736 0x1df440c85650a42) (w 0x17da290c0310f6e 0x135455889f11322 0x15c5f683948acb 0x17dc65d81c9135a)) (q (w 0x8dc474866f0542 0x1ede2b284d514e6 0x31f240cc0ab0805 0x2b024d6c24504ce) (w 0x1edc25787b300b6 0x26b40b185650f86 0x20c43b1456589aa 0x1cb40b186bd0aca)))) (q (q (q (w 0x1c34018836f0a42 0x2ac40f88cd08a43 0x2f8451e456583ea 0x15942fb870d8322) (w 0x26b429081cf110e 0x16e4018836f09aa 0x8241d782068a43 0x16e60b18310875f)) (q (w 0x7940f88ac31271 0x23c41e288ae8e5b 0x1df4634836e8f6f 0xc44fc876302c6) (w 0x29460cd8c0893a3 0x191459b8b8d09b1 0x1df40ec81cf05ce 0x17c45b18c188c8b))) (q (q (w 0x2bc4298b5d00e6 0x28fc2a6879d14a2 0x7640e78b37142e 0x76459b84d90efa) (w 0x148432281cf0efa 0x274401889f906de 0x29641f783c88be3 0x20b427e84c50966)) (q (w 0x4043be8a790452 0x73c50b82c30842 0x2d742998ba90a46 0x285c0808a3f18aa) (w 0x13f60e782c30842 0x40427e84d91791 0x108413585f1077e 0x191450b82c304aa)))))) (q (q (q (q (q (w 0x27441b781cf0a42 0x2a02018c03113f2 0x2bbc25d436f8b62 0x6ae0d581be8843) (w 0x23fc2bf86dd1545 0x1b741228aa4837f 0x148620a881889fb 0x148e16181cf09ad)) (q (w 0x29d2018c0310f79 0x1ce22f8c2ed05d2 0x1cf4397872b123a 0x110422286068c8b) (w 0xc640d98c8e8c0f 0x206616982b68f3b 0x283247fcb710e7d 0x13fc02d491d89aa))) (q (q (w 0x1944351867d0ede 0x4b40918129025e 0x48447044ff8fbe 0x160c3698a7893a3) (w 0x14cc40284d10ade 0x8dc40684d900ae 0x28fc161882f0c2e 0x1e4438981990ffa)) (q (w 0x73c31444d1832e 0x31c2268c19909a2 0x63426882eb05de 0x6341368c7089a3) (w 0x1b2c09088b68adf 0xb8c3b784d11022 0x15be2b782ed0d46 0x15bc0cb87910e25)))) (q (q (q (w 0x2a45b286168e27 0x66426c81970e26 0x185a4fcc56f105e 0x27e252cc0f301ea) (w 0x15bc0e082c30382 0x203c5ad89b693f3 0x9c4146876f0dba 0x122435188110512)) (q (w 0x31c443e86170f9e 0x6343f689f916aa 0x1a8c2b784d11022 0x12260cb871314b2) (w 0x81c54e81ed18e1 0x4ac18844d184da 0x83c53686510ede 0x1e44106820700d2))) (q (q (w 0x8fc365800b0fda 0x15be24481cd050e 0x92453681d919dd 0x1b763c887ed047e) (w 0x1944365812b0bdd 0x8fc2448d2900da 0x15bc12486170fda 0x1e9a2f7c6dd0ede)) (q (w 0x1d42f786dd839e 0x185c11f87ed1a52 0x15be244856f0492 0x17be145829518e1) (w 0xa1a389cac907a9 0xb22244c4890ade 0x15be0e688f3009e 0x33c1a186a90f79))))) (q (q (q (q (w 0x15bc3148a9d0a0a 0x6cc0dc88810d96 0xa04141879118e2 0x203c2f7867d0912) (w 0x49c46d8b108adf 0x8d2354c67d0d96 0x21f6580820d00d2 0x33c35449b7839a)) (q (w 0xa041418791041a 0x342c35449f98912 0x26dc4fc801f0c2e 0x5f42f784890506) (w 0x15bc144876f04da 0xa3414b8c708adf 0x1344161456f8ade 0xa0c140856f0382))) (q (q (w 0x167c3e744898912 0x1aa66a587648adf 0x1a324fcc0eb0d41 0x29ae34286991292) (w 0x1aa63a686a91ac1 0x39411780c7117d 0x1f3c0788756845f 0x29b65c58766917f)) (q (w 0x269c2d9856b0855 0x2f62540c44d017e 0x2a7e11081c105c6 0x14124b2c44d12c9) (w 0x744299419f833e 0x113c3294aa58726 0x2b0620c8114955b 0x20b2564c14515bd)))) (q (q (q (w 0x2b7e0e78209035a 0x2bc62ec894f04a9 0x2a9a1edc0c907b5 0x1c40348a3d09b2) (w 0x2c4656f81cf044e 0xef2591c0a918a9 0x11a42c743bd80a6 0x404082446388c6)) (q (w 0x10f6044843c820b 0x200a234c4af00b5 0x25741094b638a96 0x2dd645889ea96cb) (w 0x1b1c3ed81290cf1 0x1b040938a6c96f3 0x1c82536ccff0ce6 0x319c3b147218796))) (q (q (w 0x117a5bec77116f7 0x17843f2445f8742 0x2e0e2b787bc9703 0x1f3a5c5cbff0fbd) (w 0x1d825d2c8051486 0x1ea434a87af094a 0xe461c8852e894b 0x1f625d4c55b0425)) (q (w 0x8443264bc39a42 0x2f2a108c76b0d8e 0xc42326c01b16ae 0x17c0454bc9842a) (w 0x2f225ecc00300bf 0x17a5e4c4af0276 0xb446d8bc900d6 0x353400d813b02ba)))))))) (q (q (q (q (q (q (q (w 0x2c3c149829701ae 0x12c4001823f00b6 0x9fc106405f895e 0x17e02f81cd00e6) (w 0x5fc149827f136d 0xa040e6863d0272 0x1da409388308273 0x31c406b8a711142)) (q (w 0xa6414b8293172e 0x156c252415d847e 0xa64149801b08b6 0x17c09c815d03fe) (w 0x4e614c8b0e80bf 0x6c02d8b571681 0x57654f824b0526 0x1f7c258854d0f41))) (q (q (w 0x6c5ab815d03ff 0xa3c06b415d953e 0x57411f82e710de 0x18f60e7852c894b) (w 0x2cec3fc88c1172d 0x92c148828f175e 0xa4c252815d047e 0x213442187e682bb)) (q (w 0x19dc5ab84511652 0x60c27387f50fb2 0x1296148829309ca 0x28e45ce83130585) (w 0x19de1478289153e 0xa245d78b571651 0x2d5c45547d9851e 0x1f6417182c30392)))) (q (q (q (w 0x6c0ae84a50cee 0x5760ae84a50cee 0x12ea00ec4b10039 0xa4400e8af3174e) (w 0x176c23e85b10b4a 0xc4c53a44a58bae 0xbec17a828f1896 0x2e5a189c4a505f2)) (q (w 0xa446388cb71072 0xa3c1448a750452 0x18a2252c31309d2 0x1f662f286778a7e) (w 0x12ea189c313094a 0x11f443284a58236 0x175c2d2801d15e6 0xbe43ec85db0302))) (q (q (w 0xa3c65045a58522 0x2cea189c3130b4a 0x1696144828f10c6 0x2a2c3d684b116d9) (w 0x46c0a581470caa 0x205c3e984830b4a 0x15ac0b2414b8626 0x2be42e4809b0816)) (q (w 0x9d450982d90906 0x205c3e9814b0d4e 0x52e0ae875b0626 0x29c20aec2911959) (w 0xa445cb41658252 0xa3c144886302ca 0x57600d815d0236 0x120c1488971172d))))) (q (q (q (q (w 0x574144828f0dfe 0x59600d83130296 0x10821ebccc307ad 0x333c205c4b10522) (w 0x102c3d344218332 0x8842108207038a 0x51c1eb414b8296 0x52c24188ad10ea)) (q (w 0x123c0a543d78626 0x5740b283d710c6 0xc620a5c01b0626 0x81c55c81e7094a) (w 0x57611081990522 0xf5e3e5854b0f9d 0x303463b415d82ba 0x6641108207038a))) (q (q (w 0xc4c0a5815d07ae 0xf3457d414b83f6 0xa4c0a5415d9716 0x81c0e28ce48297) (w 0x8843ef8cbd0332 0xa245d7414b8296 0x333a189c14b051e 0xa4c0b243cd8962)) (q (w 0x52c0fd828f0dce 0x6a0a5c2890626 0x52c32641658a9e 0x6bc4618b9c8297) (w 0xc52d8aae8627 0x1b4a205c1991526 0x6f467144218b26 0x25fc2b58bea891f)))) (q (q (q (w 0x129624180f1056a 0x1f0a2d2c2130295 0x20c400d464d9776 0x186c0f38b4a8da7) (w 0x1f6669386ba8c37 0x79c1898b5310ed 0x9b40d7824b124e 0x1bd618686f483cf)) (q (w 0x5ac0b78329127d 0x1fe64178b4b0fcf 0x92c14381e71435 0x1dc4645876483cf) (w 0x20e63b6876b0ec6 0x1fe2421c1811541 0x13a40f5424f849e 0x1fe622385b283d7))) (q (q (w 0x104428782dd0355 0xc4406e81e104c6 0x47c31f41ab861a 0x4de09b868f0d6a) (w 0x15ea131c3b51a71 0x7459742dd8b26 0x143e0a686108823 0x18f219ec33d135d)) (q (w 0x5ec5ec45658aca 0x21de5a6895e8c23 0x1cb2450c1871269 0x11ac231472d83da) (w 0x23060bd8cfc88c7 0x822071c18301c5 0xcc419e4927839e 0xcf611188c08663)))))) (q (q (q (q (q (w 0x63a071c14501c5 0xb9c0df418f80ea 0xbbc1758b52837f 0x311249ac5d91183) (w 0x21c24afc5a5076a 0x1a0a4b8c5a5076a 0x1d6a326c8170c9a 0x153440749af99f2)) (q (w 0x1692509c5a5136f 0x5546604a1b8a9a 0x284c0a584ad12e2 0x251c4134a399436) (w 0xfc41a187fd1286 0x3044da898512ea 0x1ef40aa867d089a 0x16945098a1b1472))) (q (q (w 0x1ff60a584ad12e2 0x98a17ac2f50d11 0x1b2a344c5a50ffa 0x23c418c47fd971e) (w 0x34c14349478442 0x44581800701ae 0xb9c43789c292e3 0x2c94593800c92eb)) (q (w 0x25d41c686fe9387 0x257237fc5a5076a 0x169417183190442 0xa3c37f4a138d12) (w 0x333a37fc2891426 0x10cc1c64a13876a 0x284c53781990512 0xed44af801b051e)))) (q (q (q (w 0xe3637f86890b4a 0x26c2219cb191385 0x193237fc3f708fa 0x1f5436888150522) (w 0xa461c6814b095a 0xed4148843304c5 0xa46144828f0b4a 0x2ff44328a77193d)) (q (w 0x6c14782910512 0x12b434485a512be 0x98a0a5c38d0296 0xa4c0a542899386) (w 0xa3e02b8b208297 0x25ca148c1611481 0x338433942938892 0x3ac047438d995a))) (q (q (w 0x270c0e283a48867 0x275426a8bfb0682 0x165c2588b270f22 0x237c56f45a58b2a) (w 0x1a260cc85068c9b 0x2e141dfc3bf01ad 0x237c443820903e2 0x141c0b6819103a2)) (q (w 0xffc21a857d182e 0x2c9c00e894309aa 0x2a9a0b6c1d70962 0x5b466744358c9a) (w 0x19362ad801b0962 0xffc0bc81d1166d 0x16742cd89d917b6 0x305c2588b270302))))) (q (q (q (q (w 0x2f4c539495f89aa 0x7142b28ab3123a 0x26c626a89c3199a 0xf3426a895f1322) (w 0x156c00d84b10c9a 0x333c2d2816c879b 0x6c2a684b1079a 0xf3625887a70ab6)) (q (w 0x1e9a2d2c9951185 0x151c06a464d8962 0x2fec4d1833b13ab 0x1b7c0e28b9d07fe) (w 0x305c1e687a3123a 0x19342588ccf09aa 0x237c5c282089347 0x13544d181d111bf))) (q (q (w 0x268e32684b1199e 0x3c42ed848f110d 0x10d40c88749060a 0x744d18ab31386) (w 0xf343cf877906aa 0x12c4667816d09aa 0x165c4af401d8c9a 0x12c4667816d003a)) (q (w 0x762588c5b0c9a 0x5b650688dd058d 0x3f407c804b022d 0x3e60a388628097) (w 0x1b420a3c2f10089 0x1d221e6c6b31a86 0x123e35d879f01e2 0x52c433805b055d)))) (q (q (q (w 0x24760e2891c92bf 0x14aa4d1c1c5075d 0x3f21d3c3b3074e 0x237c50643b391ba) (w 0xd7c0e1820c91bf 0x1400580769437 0x13fe27f86ca9473 0xaba537c05b027d)) (q (w 0xc443b74a8b8296 0xb8c3ce82c2953f 0x21d44318a6e8f3b 0x7d44964a6f8236) (w 0xb4c5e3492d84a6 0x2ae61118bf09543 0x1ad4365821d0c69 0x89c568421d879a))) (q (q (w 0x2b460d98880879b 0x2b6a57cc4830f5d 0x2b6e0bd84d7161a 0x2a843b34b0d844a) (w 0x9141708ae49543 0x9c41368ae4961f 0x166c1ee4ae5848a 0x12e025811087bb)) (q (w 0x83257ccaf90f3d 0xa6c09f45d38ba6 0x14ac0f585329633 0x14ac1d180d49653) (w 0x152c3b543a3899a 0x2d8c408452b8ede 0x1cdc06286c68ed7 0x640a580308d8f))))))) (q (q (q (q (q (q (w 0x13544c98b288033 0x165c4cd8530965f 0x1cea5abcb291683 0x74443e496192c2) (w 0x88c1138a7090fb 0xb9c178845a96db 0xb142118cb8971f 0x3cc5694bc78222)) (q (w 0x116c24e89b9178e 0x46c5c78bd714da 0xdec2ed4bc796da 0x131c54e8095057a) (w 0x28c04e80e50982 0x276005803901e6 0x2f2635c8b61112d 0x225a15dc2bb1539))) (q (q (w 0x2f2415d8bd38e2a 0x2db42578ad3013a 0x2f260388896813b 0x289c072846d0126) (w 0x2d8436280b31696 0x4ec56986b905e2 0x2f1c04e803916da 0x5ec5e3862b0236)) (q (w 0x85c28685b6813b 0x2334185848d096e 0x1b242e3858b0b12 0x1ad436186ab0d6e) (w 0x20dc10342178d96 0xa9c0d786cf042e 0xb2c36882b103f6 0x2db404e82a10d82)))) (q (q (q (w 0x1ae45b08890842f 0x2db40d7820a88db 0x2db410b846c891b 0x2d845e4848c842f) (w 0x2f4a236cb6d0d72 0xc1c15d84af01e6 0x2b4c150817b08da 0x27604e821716da)) (q (w 0x233210bc4af112d 0x1b2c36886c915aa 0xaec41b8a9c8577 0xb94171868514e2) (w 0xb2c15881fb05c2 0x62447a87148577 0x1b410386b1106a 0x7ec49388371102))) (q (q (w 0x3422236c2b10d72 0x2db42368c610322 0x82a246cc6105d2 0x2db4236848d1792) (w 0xaec22d82e918c2 0xc6453642bb971e 0x85e15d811b042e 0x29b4236c5530425)) (q (w 0x85e36482170452 0x8fc5b483d30d61 0x3cc16185df046e 0x2d8450b89f516da) (w 0x1ae40fd8217106e 0x116a10bc2bb0562 0x46c15d821717ae 0xb841718a70842f))))) (q (q (q (q (w 0xaee11482a10632 0x27610b817d0139 0x4ec246c4af10e1 0xaee08d82170576) (w 0x2a6a25bc5830945 0x224415881fb106e 0x1b40198a1e8a1b 0x29c45cd85df00db)) (q (w 0x3184467850d16da 0x46c10b809d0576 0xaee2a58824842f 0x1d52286c4af199d) (w 0x1e322c4c7570a92 0x144469983410a92 0x28dc24c84950306 0x144459e458b8a1a))) (q (q (w 0x162c297832710b2 0x7c456181e50306 0x114a2c5ca3703da 0x952229c3850712) (w 0x4cc18845c784ea 0x171c39e82990cfe 0x52c42145c78ee2 0x60410785c703ca)) (q (w 0x7b40f88ac303ca 0x171c4d487588b8f 0x1a9425787ab08a6 0x127423e81e50fa2) (w 0x7b40f88ac3146e 0x1cbc570867088a7 0x8cc34545c78c1a 0x160c2e3860d8d32)))) (q (q (q (w 0x127423e82a50b82 0x162e0a5858b146e 0x171e3978bb70d7d 0xc2a2c5c58b08a5) (w 0x28dc59c82d1041e 0x160c51b849d0c1a 0x18360f681f10bae 0x1a641fb897f0d09)) (q (w 0x1aae51b849d08fa 0x1d94361c13311c1 0xa6435586ff0ce2 0x28dc229858b0c1a) (w 0x4cc18887648b17 0xa6410786710eca 0xb1c35941338296 0xfdc23b80e701d6))) (q (q (w 0x28dc23e81e50266 0xfdc4d9413383da 0x4cc34686990586 0x175c2c1849d03ca) (w 0x4ce0f681f1146e 0x1aca306c8430d19 0xfdc396847d1236 0x12740f88ac30c1a)) (q (w 0x4cc0f681e5146e 0x1834421874c8c1b 0x794229858b0266 0x4ce0f681f11586) (w 0xc40a585b90ec5 0x4ce256820f0266 0x178a229c15510b5 0x9bc072458b895e)))))) (q (q (q (q (q (w 0x18362a686a28b73 0x12bc24e86ab8d2a 0x20962a986a08dff 0x1c6241acb4b1489) (w 0x2e9469e883114f6 0x1c6609089d11486 0x34ea440c91308f1 0x1a3238cc8810e32)) (q (w 0x39c07580ed058e 0x7a4109852f0e32 0x24c4033837b122e 0x11f4257804900fe) (w 0x13142618499093a 0x230c53f822c80cf 0x39c07580ed0d1a 0x2c8c161407f8366))) (q (q (w 0x15fc352422d858e 0x11dc2e683f107ee 0xe141c486a10a5e 0x1f22e6c47d1292) (w 0x187c002800b0446 0x29aa03ec5b90176 0x187c116850b070a 0x80c2e6461f991e)) (q (w 0x2184162822f0d1a 0xa7c145826501b2 0x7c52186a10c3e 0xc2c165807d01c2) (w 0x11f434b86950d1e 0x1f603f81b3041e 0xfdc070c54d1019 0x29c2bf821308ee)))) (q (q (q (w 0x9c400f803101b2 0x12b42dc828b04ca 0x162c26084c508fa 0x8be02989308407) (w 0x1d8454181f11101 0x1f41018c8f1446 0x25410781b300fe 0x11f425684af00ce)) (q (w 0x13142618495093a 0xcbc246858b0982 0xa2c06c42038672 0xc005800d0176) (w 0x24c0d981ef1a62 0x12742568203011a 0x13142618499092a 0x1d7a101c3390982))) (q (q (w 0x12bc42c807d1446 0x131424a849d095a 0x80c246858b0982 0x288c3b4407d841e) (w 0x1274107807d0d3a 0x3ac184407d891a 0x84c1bd86931052 0x1f404a804900ce)) (q (w 0x1314261849d08fa 0x2162024c48d0b16 0x24c698800f0f0e 0x12bc1018049011a) (w 0x130c24c849d095a 0x60c11a4049898a 0x83c511406782fe 0x12bc355821318f6))))) (q (q (q (q (w 0x24dc359407d893a 0xaaa101c6b50d0a 0x9941408a710e5a 0x6cc5b988350366) (w 0x2ec6478a3e8613 0x6cc5b983090b72 0x19c03e86350406 0x131424a849d041e)) (q (w 0xb12033c0490982 0x3942dc82690206 0x8dc140836280fb 0x235c03e80bd106a) (w 0x1ad463286b5026e 0x130426284950d0a 0x40e24e8049026e 0x6bc58181c50f4d))) (q (q (w 0x9bc257820b0412 0x6c104821910de 0x80e24e826f1752 0x1a2c39288e10e45) (w 0x8660c48283177e 0x6c44d88210b5d 0x80c07282190416 0x131425684af0032)) (q (w 0x127402481370982 0x2272081c10300ce 0x4dc61b4203895e 0x80e24e82030036) (w 0x21bc03e8b430625 0xb2c1368c4c80fb 0x6bc0e081cd00fa 0x40c101820b0412)))) (q (q (q (w 0x1304262849500ce 0x19e24e8049026e 0x2e8203ec2810591 0x40e4e18b990aa6) (w 0x220210cc28b052a 0x84c69f80ed0622 0x81c0f8820f0a16 0x14403e82830432)) (q (w 0x7c06c8077009e 0x1e451c822f0176 0x12bc024813700ce 0x125424e847d095a) (w 0x1262c584c1098a 0x1463428c650d69 0x127425788e10d55 0x3ac076868c80cf))) (q (q (w 0x1d7c3b4885880f3 0x1a74349885880fb 0x86647080ed893a 0x8be3a8874710b1) (w 0x3b411781210431 0x31fa10cc48d00fa 0x12bc24e813700ce 0x12bc10c803b1ad2)) (q (w 0x48407640678092 0x4dc01d848d00fa 0x12bc3c3407d893a 0x285c00d40ed895a) (w 0x29fc2a9855b0f1a 0x3c009877901ee 0x12bc01c80ed10b2 0x8660248067093a))))))))) (q (q (q (q (q (q (q (q (w 0x6ec5a685570f15 0x12bc00487790082 0x6ec07688588377 0x2712076c0490432) (w 0x80a0ddc17902ee 0xec4e282ef1736 0xce401f80350376 0x12403380ed065e)) (q (w 0x31a45554219893a 0xbac51f82710406 0x19c24e81bb0432 0xfc19c832f00fa) (w 0x12407680350076 0xbac1328a4480fb 0xcbc29d82028377 0x271417780350076))) (q (q (w 0x3b419c849d007e 0xaaa01ac04900ce 0x71c01a8843111a 0x1f400581bb138a) (w 0xce403384c1093a 0x1240768381007e 0x257201ac4af18fe 0x12bc4e1821310ca)) (q (w 0xd426282a10536 0x1d3201ac4af0f4e 0x248201fc0e900f2 0x60417c83190266) (w 0xd1400040498296 0x11344b4834908f2 0x1fbc37b873d0cfe 0x11f418a83f70f56)))) (q (q (q (w 0xd4438814b0062 0x204a000c4af095a 0xc423e80011116 0x61403f829d0296) (w 0x247c25784ad10e2 0xc52033c49d098a 0x1fc033857f07e2 0x614257849d10e2)) (q (w 0x13141388265123e 0x15fc1f889b480cf 0x1f4203ec14b0062 0x1f4c338807d1502) (w 0x99413880670e5e 0x21c40a58031053a 0x19e25784ad006a 0x269c3e8823700f9))) (q (q (w 0x17442fe874d0b8e 0x19c415189210fa6 0x52c018872f0dce 0x35944d3872280ff) (w 0x52c018807d046e 0x3a62a6867c80fb 0x17f410989b700fa 0xa8c49082cb0ba2)) (q (w 0x1fc0a58a77193e 0x124257887100ce 0x126426284c1006a 0x1f6256849d092a) (w 0x1e400089af1025 0x11f415189210bfa 0x19c03f814b0062 0xd402484af10e2))))) (q (q (q (q (w 0x125424c84c50982 0x603e84ad093a 0x25d45348cf91495 0x19c03f807d0002) (w 0x52c018804910e2 0x125423e84ad095e 0xd426084c50932 0x1ef4445880c8003)) (q (w 0x1bfc10980eb0a9a 0x1262c5847d095a 0xd52033c4af10e2 0x144442c4079895e) (w 0x1fe26a850c80fb 0x12bc37c853f0746 0x327c26084c50986 0x3b6256806714ee))) (q (q (w 0x227a099c5931275 0x3b403389ab032a 0x14320ddc50d0df2 0x1be469a81c79356) (w 0x6aa101c0670376 0xd1c54b83450dda 0x137c45d842d0b6e 0x31a436941ab889a)) (q (w 0x1e5c3b9880f0433 0x19f20d5c0310356 0x86633586670432 0x29dc4d584d51a59) (w 0x13040338133095a 0x862117c0ed0df2 0x80c11785c30356 0x1be410981bb0436)))) (q (q (q (w 0x19c2b480ed0266 0x422d84c1095a 0x2582033c49d006a 0x73c16182370a9a) (w 0xbac109855b0036 0x3b6256803100ce 0x3b411f87a50585 0x3b603382eb095e)) (q (w 0x11dc07588250d29 0x355c44b86e107ee 0x219c28641ab8062 0x6ac11f88350dde) (w 0x127423e84ad095e 0x3b403382eb0302 0x3b42cd84fc81db 0x3b603384ad05d6))) (q (q (w 0x166c0eb81c70df1 0x142024c04900ce 0x4076804908b6 0x1d6a000c49d006a) (w 0x160c45d86a713a2 0xb2c44c85d904a6 0x12b400c8001061a 0xee4109403588b6)) (q (w 0x1261fb847b085e 0x6406080350d52 0x12201ac03f095a 0x14625680190182) (w 0xd6257803518fd 0xd4033c0e90cd9 0xa5439d4035895e 0x31c43e7880d0466)))))) (q (q (q (q (q (w 0x160c25680190a9a 0x9c410980010bb2 0x35a401a80010bb2 0x14fc3d34035895e) (w 0x12bc2ed803501d3 0x71426840358002 0x78c0cc826d0602 0x6c3d38ccf101a)) (q (w 0x12bc109855b0a9a 0x35a401a82cb007e 0x2acc1804035895e 0x333c00d84d504ce) (w 0x84c01a84af0ab6 0x1282076c4af0f4e 0x12bc07441ab95ae 0x3a600080ed0bb6))) (q (q (w 0x333c00d81910609 0x12bc2a281bb8ab6 0x21742568c9f0426 0x1e9a0e3c59b0002) (w 0x71e25781c70a7a 0x4c69a8b891a05 0x71c1958009001e 0x3a464f85db095e)) (q (w 0x17642cd885d095a 0x123401a800101da 0x52c22988b8806b 0x6ec3d340e98002) (w 0x52c69a84af0426 0x164c0748c9f0bb6 0xd417a885d095a 0x64452e40e98002)))) (q (q (q (w 0x1e9c26a81d501db 0xbe42e78c9f199e 0x2174257859301d2 0x401a82f5095a) (w 0x1354586895c81d3 0x4ca0ddc14b108e 0x71e000885d121a 0x327c25781bb199d)) (q (w 0x217425680e91432 0x84c000803505ea 0x23ac47f872e81d3 0x1443ac41bb8296) (w 0x123401f86650e9a 0x14601a82a101d2 0x86c00c82a30375 0x6ee256814b0542))) (q (q (w 0x3840dd88eb0cc5 0xa8410d821300a2 0x12b407480350296 0x2a4c5ac85fa80a3) (w 0x271c52586e71732 0x270c0068011000e 0x114c5348b0316a6 0x442e84af0536)) (q (w 0xd40a584ad0032 0x1fea0ddc05101d2 0xfdc44a842f068e 0x11b440387cd0472) (w 0xd40a5821b0032 0x136c0dd8213095a 0x64257864501d2 0xfc01a814b095a))))) (q (q (q (q (w 0x270a0eac0e9091a 0xe14436881b11f6 0x1cbc1fb847b0856 0x239411941e38e7a) (w 0x8660708203917a 0x78c10c88eb0fa1 0x6400084af03aa 0x84c02880e9007e)) (q (w 0x6ec256814b0436 0x1d520eac035091a 0xe141c48a4b1036 0xfdc3ad896b11f6) (w 0x1d343ac868d16e2 0x6400081d50cca 0x86c02880e9091a 0x84c25680350296))) (q (q (w 0x3843d540358376 0x14402485e280a3 0x1262568019095e 0x124247854d117d) (w 0xee42174049895e 0x124060806681c3 0x21c42568019095e 0xcc43d34049895e)) (q (w 0x164c0c581d7038e 0x442e84af125a 0x6c26a80ec81d3 0x3a4076cc45199e) (w 0x12b4000803507ba 0x3a625787a7095e 0x327c0ddca0b0f4d 0x12bc02483dd01d2)))) (q (q (q (w 0xd4000885d095a 0x71e25781ba8093 0x42074c0e9193d 0x7dc03280e50072) (w 0x44408b800b0146 0x239c19d80b70096 0x18c0d5404b8b4e 0x442e8117160e)) (q (w 0x6ae01a80490292 0x3a400081c70069 0x21742ed85d90096 0x1240a484ad0002) (w 0x2174074404b806a 0x12c17f84ad0002 0x6e428240e9806a 0x2bdc1e6835b038f))) (q (q (w 0x64426689410b1e 0x31143c8801b08c6 0x15343d38103199e 0x442e84ad095e) (w 0x12c17f80490292 0x12e10980e9006a 0x17645de85a30355 0x60417e8c59016a)) (q (w 0xd402481490002 0x6ae15389c281d3 0x176c1d584af0a8a 0x1240a4846b099a) (w 0x3a40258001006a 0xd400084af0376 0x12bc0d587a68377 0xbfc02480e90096))))))) (q (q (q (q (q (q (w 0x62a01ac0350376 0x308c16140498266 0x21744e283bf173a 0xa5c12a404b8562) (w 0x6ae2898cce81d3 0x84c2ad86dd0035 0xbc40748035095e 0x2814025885d0092)) (q (w 0x6aa074c001006a 0x2c4400d41ab895e 0x12bc0ac87a7188a 0x1414011801a82b3) (w 0x1e9c6678c451326 0x13340d784ad095e 0x12c15381ab02b2 0x217401a8a050092))) (q (q (w 0x34ca011c0e90002 0x84c2a687a70a7a 0x425785bf0baa 0xa8c011846708c2) (w 0xd40008a050096 0x25ac1dc86368047 0x1cec57882f10d46 0x203424481cf07ee)) (q (w 0x1e9c43887bd0f9e 0x84c2a6855b0036 0xd400084ad095e 0x3a60ca81c68093) (w 0xcd4109855b0c5d 0x274090860c82b3 0x12446b813702b2 0xb9c175804b05e2)))) (q (q (q (w 0x31ec0008213006a 0x276109803505ce 0x48636581210d45 0x12b425780ed0a89) (w 0xbac02580490046 0x8e04e80350002 0x8c37c807f01a9 0x8e04e8049095e)) (q (w 0x2d92025c0c50e7d 0x5b203fc035039e 0x1fc04ec2c30aea 0x8c2ec8035095e) (w 0x12bc3d380490002 0x8c50087a68047 0x62578001006a 0x8e0f7808d0461))) (q (q (w 0x2c41a586030bcd 0x37c206825d005e 0x11344da809b01ba 0x113405f88e917c6) (w 0xd63ec8760805f 0x1260f981e9105d 0x14ca03fc27111a5 0x26e0e7832b064e)) (q (w 0x9b40c540ed98d2 0x4de12981330bf2 0x1cc20acc4d51655 0xebc02d416d9816) (w 0x6ee41f87148357 0x27fa09bc92d026d 0xa8c06b41c785c2 0x7562c981bf038e))))) (q (q (q (q (w 0x1dbc328812b0d95 0xd020f4c54f03c7 0xf220f9ca2d06fa 0xd5c28385290e42) (w 0x29b42a4852b0eda 0x323c3b7828b0cce 0x65c604820b184a 0x12bc01687670036)) (q (w 0x1b64037814b0ed2 0x8660a587630296 0x267a117c14b14d9 0xb2118c76507ee) (w 0x155212ec14b095e 0x349400d42698296 0x9a60a586d904d2 0x82c0d9814b0469))) (q (q (w 0x65c60481c500ea 0x9a6134814b0db2 0x9a400d814b14c9 0x97612e801a84d3) (w 0x974140c0750a29 0x52c10c82690db2 0xa0e0a58c8104bb 0x52c26d89631919)) (q (w 0x9b419d8d1a85eb 0x100c20a841915ca 0x2f7c54284af1a52 0x1da411b82f505f3) (w 0x30240e080750296 0xbe217ac583032e 0x70403a814b0496 0x20e217cc1971812)))) (q (q (q (w 0xbd417c84db12c6 0xbd60a587690b06 0x1dc426d89631191 0xbe2182c14b0eda) (w 0xbe60cb80750aee 0x1dc41fb82f50609 0x1d8c3b4876505f2 0x9a412e82830296)) (q (w 0x8660a586d90432 0xcc0db823f055d 0x6de0a5802b050e 0xd3a11fc41301c9) (w 0x976001833506f2 0x298a134c4470851 0x2e8c00d42838296 0x82c0e08234855f))) (q (q (w 0x52c03a81971812 0x2d0c176811685eb 0x2a3420185210832 0x2f7c1258049124a) (w 0x258c2de84db172a 0x584157819d01de 0x52c14b82f500b6 0x1262578003000a)) (q (w 0x3a44888d2b1515 0x16c001814b06ae 0x6c5d180e9895e 0x236c10540498092) (w 0x8640248075032e 0x12bc1418003000a 0x58625f87e08093 0xc00289010431)))))) (q (q (q (q (q (w 0x12bc02482810506 0x1a0415986ce8093 0xa063e088130fa6 0x2a542a78b831019) (w 0x2f425780e915e6 0x6741ab8a91036e 0x124037801b103a 0x6de12e851a81d3)) (q (w 0x30940db80ef0c51 0x1bc074819716d2 0x3be14c80e98092 0x2d0c1768acd0585) (w 0x6de0018287151a 0x1ef43658b8b0565 0x153c3e7867d101a 0x2e5425781b70496))) (q (q (w 0x3a440e819d12c6 0xc42074c01b01de 0x82c257820f045e 0x1bc07780e9032e) (w 0xc00282190092 0x2abc09c80068093 0x1d40cb80030092 0x1d40cb820b0366)) (q (w 0x3be02d80e9851a 0x2cca09ccbc50e9d 0x12bc258896301d2 0x12c40748164836f) (w 0x1b2c159867c8433 0x8645c5880d0f9e 0x12400c81b701de 0x2032077c4af0962)))) (q (q (q (w 0x19f20dbc7ff0a96 0x2c7210cc6790a96 0x12c4074425d800a 0x3a6077881d095e) (w 0x2dc072841b0879 0x1840f6808d07be 0xa54003408d943e 0x4ec5e1828b011a)) (q (w 0x46c141806f0066 0x1be064814b0012 0x8fa046c5990ecd 0xc69240ef8832) (w 0x1be037822e847f 0x14d405580a703cd 0x12e2117c24b127e 0x2422141c00300e6))) (q (q (w 0x66c5f242af82fa 0x6e459642f594b6 0x160c3fc42f98a02 0xc26064825c860b) (w 0x84a185ccc70a59 0x159459b43158a9a 0xf141044331839e 0xce626a871b170a)) (q (w 0x421a2c5610b95 0x1f6a1a3c2f305ee 0x73444943498dca 0xd561208534869f) (w 0x20021b1c70b0631 0xdee2a882070332 0x18521bec0730c41 0x12ac38e438186ae))))) (q (q (q (q (w 0xe8e2288d0e8713 0xee6012801f1059 0xefe40385491019 0x115a206c389039e) (w 0x1dc2209c80d095e 0xf6455644159032 0xb6435284bd0712 0x104c3f082b70596)) (q (w 0x203420987e107d6 0x12c43df42d9882a 0x3e421d43eb888e 0x48c33f87710d4a) (w 0x104e1c48129025e 0x1f4220ac29508e5 0x1d6221dc75901e2 0x3ac07886a50be2))) (q (q (w 0x10ea21ec3890fe2 0x39c0f281ed058e 0x10f453d87588877 0x5ec21d87d101e2) (w 0xb1a21dc3890f26 0x2b146694453881a 0x82451e83c509b2 0xe24229843d081a)) (q (w 0x1036078875901ce 0x73c3ff8a3d0879 0x1eac3708557142e 0xe240788759081a) (w 0x1cf2206c7d101ce 0x304062867f082a 0x1b841c08506882b 0x285c100824309b6)))) (q (q (q (w 0x282416382c5141e 0x3c4352875905d2 0x1034073838901d6 0x6d41e385048403) (w 0x1d645348adf035a 0x201c3e880f10402 0x20342a685490f56 0x6dc206843b0712)) (q (w 0x8241e285328403 0x66413d873c8487 0x6dc0e284150312 0xb161c484b10f7e) (w 0x149432985dd0bb5 0xb14105855d00e2 0x203440a82b70596 0x6f40e7875905b2))) (q (q (w 0x104c0db82010712 0x1cf2100c4af0fc2 0x81c0c48199177e 0x1efc0db83890402) (w 0x14602883bf0962 0x12c43df84dd0951 0x84c3f084130f56 0x2512100c80d0a9a)) (q (w 0x104c1c482010622 0x20342a682130fc2 0x29a2100c051041e 0xb161c48223044e) (w 0x83439e8189177d 0x323c28583c51126 0x2bfc40982a714d2 0x194c1ec816107d6)))))))) (q (q (q (q (q (q (w 0x1efc2098201058a 0x84c40384b10fc2 0x20342a685490f56 0xe243f881b700a2) (w 0x586132886680a3 0x2d82028c0510d99 0x66450341b785e2 0x66425880d88403)) (q (w 0xb1655b800b1602 0x6b60da81ad0a09 0x2e4a16cc19b16d1 0x66410382c303da) (w 0x9242e988728703 0x73c3b781990ebe 0x237436c43898296 0x1c541c080a30326))) (q (q (w 0x52c0e7838910ce 0x52c28582348327 0x1a454e8199040e 0x52c36c889300a6) (w 0x221c118805080a7 0x1ad428581f1070a 0x8c62268b7c80d3 0xa3413887730afe)) (q (w 0x1d8c33380691506 0x14c05380cd018e 0x1d0c0cc8207153a 0x219c05e814b0326) (w 0x12bc5ca8bf680a7 0x112422687670ee6 0x1a60a587630332 0x2f4034888916f9)))) (q (q (q (w 0x29c0cc80cf038a 0x1b6406386670ebe 0x52c433805303a2 0x1d8c118866680d3) (w 0xa3413887731286 0x1a410581b3173a 0x33c36c80a7018e 0x1d7c02981c503a2)) (q (w 0x2f40a581990ed2 0x240c3b9405390ce 0x199c3b18509172a 0x2af455785050a0e) (w 0xc013801f0192 0x6640a5886700a6 0x3045be40538326 0x1a60a587630d6a))) (q (q (w 0x64e2a684af0ec1 0x11243b382318ede 0x1a60a5876300d2 0xbe42678ae30ec9) (w 0x14c11b81990532 0x1d8c0a5870500a2 0x1a60a580690cce 0x81c56781b9163d)) (q (w 0x221a1c4c1990296 0x6d46478a8303e2 0x2a6426a82410712 0x14c0cc814b0ed2) (w 0x1dbc258887280a7 0x52c382805300d2 0x1a6603876c80a7 0x14ac029c14b00a6))))) (q (q (q (q (w 0x7402843898a9e 0x4dc03e888c877f 0xfae54a805080fb 0x1982206cc9b0ce5) (w 0x104e5eb867d0a9e 0xa8c43a829d172d 0x3ee07d8050882b 0x1f8c32a84a9101d)) (q (w 0x160c0008af31176 0xedc0188b611552 0xc6408d886f03b2 0x1e9a21dc14b05ce) (w 0xb9c5b0843b00e2 0x19f42a4867a8877 0xb9c5b0843b087b 0x4398443b803a))) (q (q (w 0x25d42cd81be88a7 0x21bc18981af057e 0x10ec105431385ce 0x76453c801d0626) (w 0x170c0ec84d305ce 0x9ec27885b48877 0x1e2c2c186b912d2 0xc4c15f8507037e)) (q (w 0x3c53e8797064a 0xcac19482dd0012 0x134c33580c30026 0x10ec39480310b86) (w 0x71c06b42bf8296 0x1ae216ec2c3153a 0xafc43d823711d2 0x170c269866b05ba)))) (q (q (q (w 0x52c39482e710de 0x8dc1d442bf8876 0x52c39481c10586 0x52c018843b057e) (w 0x166c1c342bf85ce 0x8941108975038e 0x1c4a0e3c2e7057e 0x52c1e78939039e)) (q (w 0x210a15fc1c705ce 0x52c0e382bf0382 0x52c5668842838f 0x164c45c42bf838e) (w 0x248216ec14b1092 0xb9c0a583190e5a 0x71c02d43138302 0x10c4bd43878002))) (q (q (w 0xc5c30484011646 0x56c56181f708fa 0x60415682530202 0x46c000892902f6) (w 0xe1c16e82c30626 0x5b40a582e7057e 0xe1c16e82c3046e 0x52c01882bf0002)) (q (w 0x14940ea404385ce 0x164c5618aa908b2 0x10c173886f0296 0xa7415189748203) (w 0x71c40e41d58086 0x166c12281be83ef 0xbe0178984837f 0x1bbc1ea826b1551)))))) (q (q (q (q (q (w 0x52c0e38a2e855b 0xb7646a86ee857f 0xdbc2928a150a05 0x6e416e8a991272) (w 0xb760a582e7035e 0x149413d818905f1 0xab44ba8a9b0b62 0xb744ba82e7037e)) (q (w 0x7dc15f8af30436 0x52c01881c703aa 0x191a0abc1570086 0x1f4a017c2b3005e) (w 0x19c2017c02f0566 0x156c01742ad8b3e 0x167c3e9402f855a 0x46c65886c0855b))) (q (q (w 0x7540008af302ae 0x25d426a899085bb 0x1420dfc043037e 0xc445381bf005e) (w 0x2bcc08d81f709da 0x6c0a58bb303aa 0x56c07f81c7057e 0xbe0ab800105ba)) (q (w 0x7dc10d85ed04f5 0x31ac29281b3057e 0x230c02a8319038e 0x52c49085b11536) (w 0x18ac173802f03aa 0x13ac55f402f8086 0x1562c080508087 0x1e2a0abc42100a1)))) (q (q (q (w 0x13545c2415b969a 0x71e26a8518837f 0x756101847d12fd 0x2eb20fbc84f00a1) (w 0x86c2cf4203895a 0xb761198030857f 0x142189c84700a1 0x2144028431794e6)) (q (w 0x8dc52785d286df 0x2e3466282c3147e 0xe1e0a5873f0f2e 0xea64048549101d) (w 0x73c1d44387870e 0x15244044387870e 0xf562a5880e879f 0x1a9c09184af0fc5))) (q (q (w 0xe1c18687728803 0x2004433873f018a 0x100405480a307aa 0xb2c25887c10d9e) (w 0x22a2051c0f3147e 0x2a666287730596 0x28c187820f0e2d 0x2a403980750c42)) (q (w 0x33143b982cb0e7e 0x83c1bd88088153 0x1884051830f1a1a 0x2a4454807300ea) (w 0x2a61658cc50ee6 0xb021bdc89319ed 0x1d431080a30492 0xb06054837b00e6))))) (q (q (w 0x232a1c3c0a9058d 0x624160873f0152 0x30241be820c8153 0x2a61c380a30152) (w 0x83c18782cb147d 0x81c1c587730256 0x1d431087f50146 0x1c432a86cf16fe)) (q (w 0x12c43e042c191e6 0xb2411b827d018a 0x188405181890d9e 0x1cfc5bf88f300ea) (w 0xc6c2c1031a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2072801),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,14362820694),(13,1425454),(14,1990871),(17,515041091312990820105259696264),(22,1008911881928704047),(23,139102583791803),(24,14362787926),(26,927847086555775009),(27,9298276038911934242894),(30,7822338328240803946633),(31,102265050619931),(33,134702188298408),(34,73449401725068867697614982),(36,963884132261617799),(37,9150404781668655423511),(40,1982578),(41,127005874454574),(42,124258908258418),(45,15033811097),(47,9298280512273448853643),(51,13825671192),(52,15705047104),(54,435807790716356108556700885127),(55,1008920128266493985),(60,16309297182),(61,117659959230615),(62,626472924476831506461273817282),(63,16980345013),(69,435805674616520401644369838214),(70,8265006115321077563424),(71,3579082731498452025370),(76,14362001455),(77,129205704024239),(78,74055672627475034540564650),(81,614080828296584180380810240120),(84,5030550145405617605686742499983382),(86,1099011914909302966),(87,7896048723000072126550),(93,534854175943384603354314457224),(103,532372856547274895651708911754),(104,927847081589473312),(106,1062978719843991756),(107,1026919683100868776),(112,391858252860186646),(113,557135888979170513673707004049),(116,136903090692231),(118,1058448728513847328),(119,7859263322892843270280),(124,869290946961055897),(125,37783138157505163148353567),(128,9335174031209274024123),(129,113261778665640),(130,66800826086393288456257672),(140,98414009008210),(144,85769423691809),(152,85772108693537),(153,1139547611231617193),(154,68915671624570731549229206),(155,1139547611231650008),(156,76170591614788971497119776),(157,123158188490785),(159,123155504037921),(163,76473524082046261934661766),(165,1581239),(168,869298093987930257),(171,9335174026259726737522),(172,1094503917570711699),(173,15570853990),(174,67707742032707874103959633),(176,1040432131384664214),(177,14362001441),(178,1425521),(179,14564114486),(180,873790146729820294),(181,873792345753075846),(182,1008906378532282418),(183,124804368777350),(185,564568668109027014758045581457),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(197,76473745663674068514472104),(198,74961038610422873581756536),(199,932341891634372743),(201,123707943952448),(207,70126220825223339401609350),(208,842269349196906635),(209,1035927981128999046),(213,69521499588938100039286937),(214,127006882013353),(219,76473228934141082649092253),(221,601709890642776143012215996550),(223,9298253517067184906410),(227,8966176093843614138536),(234,5131734383439180753751129289121818),(235,16376553667),(236,873804443132747949),(237,1053944579064422538),(239,59927343505434),(241,105562780860449),(243,1094477526070411414),(244,105562780327969),(245,130304208887976),(249,73450914551760238665105602),(251,1139547609016713330),(254,9335147005211651268781),(255,15034146912),(256,8523238035801190350995),(257,1013393482733314071),(264,8486367044206531674159),(265,1843278),(266,105562780344367),(267,842269347316768798),(268,15436283928),(269,117659959230487),(270,9298023806542314471454),(271,2271877479334687806636249575604240),(278,846779545692635279),(279,1094498968627798199),(280,15101067328),(281,4280162589091381600311),(285,13429734148749316948012),(286,2312442300355490579888528234397714),(287,8634008573885799587975),(289,8670987641970541060266),(295,8965964399369407094918),(296,837769598330101906),(297,1139547611231649980),(298,8929070911221921120426),(299,9335174031210683621558),(300,950361788171845811),(302,8929061901823173116039),(305,1917007),(307,133605830926517),(308,544988887064920134),(313,85771571437601),(320,9150675049327706964056),(321,8486434621845811880075),(324,927840490828922959),(327,114912791191707),(328,37222846517228018069547797502592417930),(329,4612122917624860639257),(342,9150125555743046950934),(343,105565264421008),(345,4243161012903637934105),(349,1035907086716248113),(351,64684246648835862510108759),(354,8523328103945447071883),(364,8671010148973494280327),(365,123617277192009961460531234),(366,64684246486706275924533303),(378,1117019716348928135),(380,136354945843366),(386,134698295369815),(388,8929061901823173140615),(389,1135036313881780394),(393,9003029023752843591794),(394,1843313),(395,9298276030114096889970),(397,80273610948675),(406,14794739153262386675778),(408,1135036313881764015),(412,76171292811814380766617770),(414,52896887902249042893193350),(415,4612231007314721300512),(418,563012082002788401),(419,8412584596254762442899),(420,8486511163792654278743),(421,12027736546106405347334),(423,8523238035801190285451),(425,116004383023126),(426,8966135550998654394514),(429,963883583378350214),(430,616567590220394194411441193128),(431,8633913992245169733770),(432,1035945575865442438),(433,68915893003516213932064921),(439,124259109585010),(440,1053922586415644751),(445,9150409315510423502968),(448,69823841746828046554751146),(452,105565398114368),(454,1008892088638775327),(456,1062978718434410635),(458,113263389532298),(459,128656552321162),(463,20771540470983943131799324541116284994),(465,4464621025926280642585),(466,129207784546474),(467,129207784546445),(468,16644915320),(471,8486322025807343861928),(472,85765933981738),(473,1058470169729523858),(475,9187505475537081852076),(476,1058448728514551943),(478,14027415695),(479,1761394),(486,96218610016391),(487,136355146301553),(489,11207630898),(491,1884250),(493,824242854582894678),(494,1139544311152943261),(495,8412670175645416308881),(499,8670987631525918793884),(501,1058472919313989746),(502,130303873360038),(503,123159598211216),(506,127008761110697),(509,599232802376341099175820443793),(512,9150517391452763594783),(513,117661972979858),(514,133055269986450),(515,73450914551752541345202310),(517,571996610354788220889556443309),(518,1008889883777048600),(519,20771621605574722358532351492748804162),(520,134156727894237),(521,7121289977152964534296),(522,9187347829757303726104),(526,119311374639250),(536,1058442681200779430),(537,29319845736435318991872029),(538,8670987641421523443881),(539,117657945956491),(542,15704719384),(551,869298093920854161),(553,139100435513398),(554,8412692696941886718105),(556,9335174031210683580598),(558,1040432131049119914),(559,129206643695786),(562,9187505488733100589209),(564,13892960409),(567,1044962122311000233),(580,102816619552880),(581,1990686),(582,1843230),(584,2515266406971510306941989988876316),(591,564568668108990981562980106393),(592,564568668108990981562980049041),(593,563013732679901276),(594,37783175050993310567456799),(595,138553499295900),(603,1103450635766685788),(612,8412584591307429953678),(619,15705358563),(620,16242229475),(621,16242262243),(623,8121000024),(624,277331515939597768003812868140),(637,128106460790951),(639,123157852586017),(645,129206173704365),(646,1884385),(647,8301958157414907936913),(653,136355079848104),(654,1121523315976560841),(656,121510397894811),(657,8486524694388450672815),(661,15436611648),(664,9187577560622870315190),(666,1094498968627724434),(668,563013732679770189),(669,58639839069354977142349958),(672,1058458625931321514),(673,139101979648157),(675,138554371571884),(686,8523413689380864647334),(690,1058470169796796589),(695,517975535705055254),(700,9187573052623585460403),(706,4612231017210392879133),(707,436896998114123801),(708,15704997946),(710,13724918087124272185396),(712,436896997308817433),(719,517963990832963606),(722,842272642295357522),(723,1117027414004367540),(724,1135041812513849524),(725,1135043461982617780),(728,16980476085),(733,13825916982),(738,73450656103665879947215002),(745,62569069307998211073687698),(751,80273610948638),(752,9298122867041077305433),(753,1687642),(754,1067480117562171565),(757,262473514573395310948597170186),(759,100616857919600),(760,68915745429563624255717533),(761,1058443230822129803),(762,626472924144776597936163848386),(763,963869287847886934),(764,16711983320),(767,1139547609687883957),(768,14647165200672710262850),(769,3187015),(770,14942313105852063088706),(771,123314123386405015691821122),(773,563013732679778385),(775,7896161342680993431751),(776,53199119357152700186869899),(779,80273610948720),(780,297140974714950986839901093940),(781,842273747243294867),(785,1053922586415644778),(786,1121529913046376658),(788,1917158),(790,436897547668414481),(793,8670811983992215576608),(795,391858252256043039),(796,517946396431867929),(798,1062978719843836079),(800,76473561164692741804105885),(801,1040428282691068039),(805,477896845173195353846318374943),(806,1917143),(811,9297807593624872656977),(815,56523075042764573104979992),(827,139104127598765),(835,8523350641186648252554),(836,1040455772025577647),(852,105565599793242),(853,13825703964),(854,864776897878794299),(865,35738087563289),(867,1035927976699158551),(874,819735405792378934),(875,837749804301860922),(877,1099011914909532372),(878,113262248452267),(879,927821796849270862),(881,14315123807345938333762),(883,98967590600794),(884,1040455772629491847),(885,1008886590141939808),(888,73448811145478948190920730),(890,623995229127724698075595538458),(892,1917153),(893,1135043453593067613),(897,74962366992199753001402566),(900,562985691509030944),(902,1040455770481967273),(903,57128644878783260614418486),(904,15033811040),(906,1058448728716075162),(909,1094503917571096746),(911,15704965174),(921,12214657078),(933,8265105217604838694970),(937,126457663143994),(949,16913318012),(973,1134987379708313724),(974,68915893003518413156753568),(979,1917134),(986,109407246106646),(987,1058459724570550445),(996,73450914551760239201837231),(1011,73449143448125039587704966),(1022,1884190),(1038,1884334),(1039,1425511),(1040,35737282273297),(1041,1117015863091658841),(1043,1094503917638443206),(1044,15839617219),(1045,9150625517433353994438),(1046,1058448728514674830),(1047,1094478076094898346),(1048,62126769430560),(1049,85769423954013),(1051,1058439924568932382),(1053,1884267),(1054,123154966519841),(1055,8965991420966902775942),(1056,133605831188693),(1057,9335142475223409205418),(1058,1062978716488294539),(1060,139104596893867),(1061,68723839295520),(1062,1044962122311065775),(1064,133605831123122),(1065,963850593868234838),(1066,707150362641645626),(1067,33853022344527157685223464),(1069,1139531664957218976),(1071,4243142982560062423071),(1072,963870386218524806),(1073,869290946961080477),(1075,1040432131183337622),(1076,9150593984536427307062),(1077,562999986703556637),(1080,1687582),(1081,113262583488576),(1082,106114483200145),(1083,8560329705974331482318),(1084,16309330098),(1086,71031476240308272547283083),(1087,1040455771018903687),(1089,1062978718233223343),(1090,1139547611231699122),(1091,1094504467595583658),(1094,1139547611231748312),(1095,1035945575462789254),(1096,1916958),(1097,1040432130981970062),(1098,69823804402924402805981206),(1103,15503745190),(1104,8412526041763293757582),(1105,15369650290),(1106,73752739939530917873901651),(1107,1917102),(1109,128657894260832),(1110,138553498763357),(1111,129206173802669),(1112,138554371612844),(1113,68727597850712),(1114,47832447107097),(1115,68723839074333),(1117,66528238821401),(1118,517946946456313882),(1119,102262097829915),(1120,1139535512979595432),(1121,12550840474),(1122,4243188036150669828125),(1123,1135043453391888414),(1127,846779546028187787),(1128,5030592243527460782342438541246496),(1132,1040455772024528918),(1133,11878801440),(1134,129207784136843),(1135,9298217483320685879466),(1136,35738087587869),(1137,63225878470694),(1140,30239925461017),(1141,63225878470678),(1142,9335174031210683146397),(1143,139104060407989),(1144,103915594293390),(1145,96218677321870),(1146,12012937254),(1147,15436726319),(1148,16442663000),(1149,139104932823221),(1150,15637356632),(1152,95667175825440),(1154,15705161775),(1155,1094477525197996179),(1157,7084401006900703273116),(1159,563016481593114706),(1160,136352328163480),(1162,1135044011537080521),(1164,1121530463070650568),(1166,73450914551748141218373770),(1167,106115020226720),(1169,9298280542513307254996),(1170,1094477526070509718),(1173,139104060383445),(1174,1139547611231649965),(1175,9298167905234562252832),(1176,121509860958346),(1177,977398780709625990),(1178,9335151504415446753448),(1180,1089974476467519658),(1181,136905573990569),(1182,121502545149984),(1185,1099011915513651410),(1187,869290946961080462),(1188,414381198463688735),(1189,8412728726838417309849),(1190,73449401725068868234485894),(1191,134702725243050),(1192,56219330774680893146193975),(1193,436896997308620825),(1194,15436562490),(1195,563003285842771994),(1196,1099011914909311159),(1197,563003285842837578),(1198,1425487),(1199,614088083216596963906486075542),(1202,544983388365709337),(1203,837732760126152755),(1204,396364600662482975),(1206,133606166782158),(1207,53330676514841),(1208,68916667748755110045745304),(1209,563003285842886688),(1211,73450914556265487358607560),(1212,4612231007314452414493),(1214,136355079921832),(1215,414381199000559647),(1216,1008911882129981473),(1217,119303521927200),(1219,68915671624575129729958038),(1220,2515308503280075497729613917339700),(1221,71032915207958055708082318),(1222,14362001487),(1223,8560329705974331457736),(1224,15503999145),(1225,136904701657257),(1226,85218325913682),(1227,1008923976020402319),(1228,1121523315976298665),(1229,1121529913046130869),(1230,563003285842821152),(1231,409872651033993247),(1232,8412728729037172129949),(1233,71032878224385271357874344),(1234,8265006138415385411616),(1235,47832447205407),(1238,1094498968627798197),(1240,614091710400100364491519549608),(1242,544983389170819097),(1243,16643981391),(1244,1139544860908806301),(1245,1135036313882042570),(1246,9298253517067185127626),(1247,7158129430352400441490),(1248,9187523502575880781906),(1249,1058459174210732200),(1250,8412557569709464420508),(1251,819754099772031030),(1252,544757697290793403921059741836),(1253,436899747295928349),(1254,9335079443521531822237),(1255,1103484725190959258),(1256,35738087579677),(1257,35738087759904),(1258,9298217483320686117036),(1259,16309313742),(1260,623996742166823858302160109778),(1261,1094504467595583690),(1262,8265006119719660912671),(1263,1139544311555596466),(1264,53330676514847),(1265,102816485294234),(1266,133605831155925),(1267,127008761258150),(1268,128657893679200),(1269,1062978719844016334),(1270,1089975025887764626),(1271,8929066404872709161106),(1272,1139544311555645621),(1273,10200932376),(1275,138554237280443),(1276,8633778846318163386395),(1277,8560329705972183711912),(1278,8929061901822569136274),(1281,1139544860908806325),(1285,1139539913106366621),(1286,1058470171071824010),(1287,8929066404873044705419),(1288,1022419930287661190),(1289,1884239),(1291,1058449279075868826),(1292,139104597278893),(1293,8633913992245639692430),(1294,1121529911972421813),(1296,842270998732841130),(1298,125908511481958),(1300,8670987639222433071242),(1301,15100985398),(1303,12215238710),(1304,69823804974949733793915014),(1305,15436529718),(1306,8117414157133615882380),(1307,139102986313901),(1308,113259563843727),(1309,1121529913046163637),(1310,1040428282691272873),(1311,103366643761299),(1312,544755278406032920444406988938),(1315,873796744135131270),(1316,8966135548799832473746),(1317,837768498281513018),(1318,4612194960923368349713),(1320,1040445325121503367),(1321,8523413684433464967302),(1322,1040450824424702118),(1323,14361845782),(1324,842259452384034928),(1326,74961924229800240000393382),(1327,1058442131310518414),(1328,396364601467789343),(1329,123158188392481),(1330,12885426223),(1331,4685796232026425186603036470329518),(1334,123158188458017),(1335,1008912431014191137),(1336,98967590600734),(1338,8412526042313250930856),(1341,7158183480145401471149),(1345,864790096045736000),(1347,1425438),(1348,522480785270988887),(1350,102816283992218),(1351,67706930290402990635401249),(1356,1094503917638443174),(1357,12550840490),(1358,11745444009),(1359,105560632852512),(1360,67706930011146272190488601),(1361,121510397894802),(1362,1058470171138973835),(1363,8670987641421523443850),(1364,1139544861848338604),(1367,6862977020473640075402),(1368,1139539913509134509),(1369,1139539913509036205),(1370,842269349196808334),(1371,1040445325188653191),(1372,1058442131310518411),(1373,1008908581582118970),(1374,968374537145409671),(1376,66498779342142890883367052),(1377,1139547611231781052),(1378,1058470170803527855),(1379,129205167055017),(1380,65289410557456870878118033),(1381,123709286932626),(1383,1040455770549117063),(1384,1058448729051619497),(1387,8412728724089973784721),(1388,96768768532615),(1389,70730536107033769406750889),(1390,128655344132265),(1391,1058448728514699406),(1395,843806),(1396,1761310),(1397,139104060145757),(1398,74961924229792541808378024),(1399,1008923974476701785),(1400,76473487305652255388516522),(1401,1117015867252736089),(1402,563003285641371677),(1403,117112015798416),(1404,1135020362305347662),(1405,7896134288640320413774),(1406,8634085116382599127127),(1408,96768768655499),(1409,1026919682631073959),(1410,1425515),(1412,136902151077918),(1413,128104850071694),(1415,9003105588795135139996),(1416,8929282580403937681553),(1417,1103511113872875695),(1418,436899197539835933),(1419,977328953398583327),(1420,1008912431550955553),(1421,1008925627905581208),(1424,114912791191690),(1426,8670897555134318182538),(1427,15772459214),(1428,1058470170803470504),(1429,133605830647955),(1430,1117019716348870822),(1431,9187573052624927801524),(1432,1103480874954039442),(1433,16309313710),(1434,517963990765748250),(1435,1135036313881641130),(1437,1116991675178483832),(1439,8265105178570498179094),(1440,1121529913650462901),(1441,85772310077578),(1442,70729835225346106966786186),(1443,16913375373),(1444,68915893012529460567990440),(1446,15571148995),(1447,4612203982418153283610),(1448,977344347165614102),(1449,124806650757288),(1450,8412557571359201657000),(1451,9187573052624592257192),(1453,1135040155125457008),(1454,914334090999971996),(1455,9150548930945954291766),(1456,8670843516337842946223),(1457,138553901154417),(1458,1843374),(1459,8264983604474263158880),(1461,128658297241686),(1462,810745251450986526),(1463,18777373889419200718953653516160606242),(1464,4464630029828476837910),(1466,9298217483320887460012),(1467,842270998598623371),(1468,1035951069798907937),(1469,7896071217903967928342),(1472,9298167937124090740825),(1474,1135036313881682090),(1475,563016481593024537),(1477,1008923974476628057),(1478,8671010152272834715817),(1480,544988887400505376),(1482,136904432869548),(1483,810742502202212376),(1484,1053941280395296874),(1485,846779546028318867),(1486,1026919682631098536),(1487,76169041687463665823301664),(1491,8265010643115799937057),(1492,1843247),(1493,96768767647783),(1495,1008905284121591904),(1496,544755279439118145865691332752),(1497,963870386016215063),(1498,1008919579114192929),(1499,517961789863288863),(1500,1035926881885814886),(1501,4464630029828476887065),(1503,47832447107103),(1504,62126769537071),(1509,15033172015),(1510,5111721881337825933207185560600721),(1511,15033229408),(1512,15705309280),(1514,1035911484024561697),(1515,869298093920878737),(1517,138555110088899),(1519,1099011913835569335),(1522,9150625516330419536014),(1524,914281307998478367),(1525,563013731606028348),(1527,96216999387166),(1528,1058442681200550027),(1529,1058470169058599051),(1530,932341891634380939),(1531,8523413693231168536719),(1532,70729798237268071574225031),(1533,9187573052624927580329),(1534,16912449615),(1535,963853890657984601),(1536,14362984534),(1537,16913121404),(1538,1058458625931436205),(1539,12885778496),(1540,932341341542989959),(1542,876634),(1543,1121523314097250473),(1544,737327),(1546,1008909132479422560),(1548,1062978718568767627),(1549,1116946039942357079),(1552,842269349196734606),(1554,824254950418817166),(1555,100617059377294),(1556,9335174031210079502548),(1558,4243161012903638130719),(1559,9150512885652569923662),(1561,9335061411529963667552),(1562,66498779112442267255906444),(1564,74959156637157203684622366),(1565,1139544312092524725),(1566,8523413684433464967315),(1567,8412557571358731739286),(1569,1008859097451585568),(1570,1687599),(1571,927820694585835552),(1577,1134992875521056829),(1579,85769423413275),(1581,1687726),(1585,37782289463144991374442527),(1587,7084067686645966045206),(1588,8670843515787280916512),(1590,963870381855465495),(1591,73148682903179255057121453),(1592,98967590600816),(1593,4243192539750297198647),(1594,8375339773454902059063),(1595,1135035756072149085),(1596,8707921672960839467182),(1601,74962366992199753001443526),(1602,126456722743360),(1603,126457663193152),(1607,1026919682966642856),(1608,6862891410292029530143),(1610,15034073184),(1612,1139535513248047272),(1614,80273610948687),(1615,8966144558197707735208),(1617,623995835472459123137264828570),(1618,123155772473377),(1620,8634085150470546735193),(1621,7896044216647773003834),(1622,85772108308513),(1623,7895909108658951888924),(1627,810742502202146832),(1629,1094503917571096749),(1631,102260353384506),(1636,69823878761926028430770344),(1637,7158178974346951868550),(1638,9150625516330956480680),(1639,1884366),(1642,8966176093294126833865),(1643,138553901826172),(1644,126455918198952),(1645,128658296766492),(1646,9298167937122211668057),(1647,15705358426),(1650,128657893761120),(1651,15705358542),(1652,626471413319574983329378107560),(1653,15436873824),(1654,1117015867252408409),(1656,9150593984536695742522),(1657,10469466139),(1658,136354877866097),(1661,37783175050993312379396127),(1663,105563317608481),(1664,4612208489316584267835),(1665,126453636219014),(1666,61579161247777),(1667,7084252339178557669407),(1671,508960090112925728),(1672,8634085138372831223839),(1673,1035933474257379361),(1674,7084207325725359611937),(1675,626456299680560257235109888134),(1676,4543794599349140874029354768793736),(1678,58035080944080237218766879),(1681,73446855664506345747865631),(1690,133603750527158),(1691,4612194984015327404091),(1698,123158187950113),(1700,1053965470992777249),(1702,8412557569709195894923),(1705,878307482668359705),(1709,1022423230030520473),(1713,8264843959344669614112),(1715,12482895930),(1717,1008906376451637281),(1720,15436726446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082778 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c405480c50f81 0xbb436784010583 0x278c1248b3b0e7e 0x6340518a3f0592) (w 0x2fd403a81768147 0xb1c59d81ed11e2 0x28c0c6879713c6 0x4d402587c0861f)) (q (w 0x100405480bd0962 0x1fd40f68b3b05d2 0x1e5c05189bf031a 0x2a60c682c08097) (w 0xb0c0c682651675 0x1cfa09ac30f0096 0x195409580a906f6 0x4d40ec82230ee6))) (q (q (w 0x12c16185d3040a 0x1e5c051830f137e 0x26dc3d6404b8d9e 0x12c2a687ac8147) (w 0x142054c80f039e 0x64c09d4135920e 0x1534090418d8ede 0x6360c6813b0426)) (q (w 0x7143b7833910e5 0x2d0415384591506 0x111c22487730cce 0x14ac26a801d0ec6) (w 0x341c224866700b6 0x64e00e87670ec6 0x1a40c983890edd 0x6a034c2310d6a)))) (q (q (q (w 0x318c3a441938e2a 0x8162ad87af0f3e 0x2c2c64f824110fd 0x2134205840717ee) (w 0x8bc102801b0332 0x4034801d031a 0x135403c84af164e 0xbd2118c6f90a1a)) (q (w 0x1429a8a490af2 0x20aa160c4d5003a 0x26c413586db066e 0x13ec0c884d5164e) (w 0x237a17ac01d080e 0x14c4021830f838a 0x101c0c884d505ea 0x7ac46f4339803a))) (q (q (w 0xcdc06a86db04d6 0x135419c8977066a 0xce600e84070322 0x744bb833513a9) (w 0xdee26a84af0002 0x13545938c8313a9 0xd741bd84fb06fb 0x214429a800b123a)) (q (w 0xb0420381910672 0x400e82050036 0x81626a84af164e 0x12bc59387c918b5) (w 0x1e42868231040a 0x1e6034818d0df2 0x7c453d805b0551 0xcac5a988c10bae))))) (q (q (q (q (w 0x76000801d0202 0x2c0a080c40d0ccd 0x81626489470546 0x29bc20a81291611) (w 0x8c625a8cad027e 0x34745b642c199fe 0x344219cc223044e 0x12d4245812f180e)) (q (w 0x16a160c2c1054a 0x5ec5ba435d932e 0x165456b832b16ae 0x42578b2f1232) (w 0x30d21bdc3e50bf2 0xe540268ad700ae 0x228202bc3e3064e 0x2bda1c3c2270446))) (q (q (w 0xa3c2854389895e 0x7bc0f681130df2 0xa7c03c82a7193e 0x42578923054a) (w 0x17e426584c3095a 0x1e9a0f7c389098e 0x17e414f8c8f0a5e 0xe841d581b5098e)) (q (w 0x12bc0f7837907d2 0x8541888a6483df 0x136a0f4c01b03d2 0x7a4567819b0862) (w 0x7bc15285f9000e 0x7a626382a7053e 0x12bc0e183910f4d 0x2efc0e086b2842b)))) (q (q (q (w 0x6242dd82770472 0x85403b820b0412 0xc402884af14ea 0xeac0f4895d095a) (w 0x12bc48a821307d2 0x7bc26385f90002 0x1de153829f0532 0x12bc2de896d0db5)) (q (w 0x25b443b41e9895a 0xe24257807703d2 0x67a03bc50d095a 0x20c0198a5f06b6) (w 0x67e1f284ad095e 0x1442b683f70d51 0x291c040810f0592 0x2b645f88a5f10c2))) (q (q (w 0x311400d8223038a 0x136c5a9819f01ca 0x160c2de8877099e 0x1dc26584c3095e) (w 0xa7c263850d054e 0x12b414c8031054a 0x316c52f87a6833f 0x29c00880e50106)) (q (w 0xccc0cf8425080a 0x17e426584c3095e 0xa7c26382a700ee 0x2ca41b84083895a) (w 0x240078013064e 0x7c45f8419f8656 0x2ca44f58b2114ce 0x270c1f183e5095a)))))) (q (q (q (q (q (w 0xfec62d41e9895e 0x1be44e181e909f2 0xd0404184230b82 0x12bc14c829f033e) (w 0xf8c1f285f9095a 0x143415380770426 0xdec37c4083898e 0xa7c152807900ae)) (q (w 0x130c25780770106 0x15e26385f90996 0x24ec48c81bf0115 0xd0400180590b2a) (w 0xc9c59083bd009a 0xf941f186f906f6 0x17e42658001095e 0x3f203bc057098e))) (q (q (w 0x28d40fc81130396 0x22e03b83888107 0xde404581c70db5 0x131c25685c11276) (w 0x20c18c80788117 0xeb4602850b115e 0x132c26183ab0742 0xbb417180788107)) (q (w 0x27625781c9013a 0x20c1f48cd50a19 0x2c05c4083895e 0x27241d68bb100ca) (w 0x6c2ab821080cb 0x12bc51c882d0426 0x14ba0cfc1af1532 0x290415e81bf9162)))) (q (q (q (w 0x130c00084af1642 0x3d465141c78996 0x71a0e5c00103a6 0x72c165819f0172) (w 0x130c02b80650606 0x132c15180790002 0x1dc04184ad193e 0x17e404585950b7a)) (q (w 0x220c62d40b9898e 0x72c59080b90756 0xa8c03c80650606 0x16542de8083193e) (w 0x425684af0116 0x131c2fc84cb0986 0x19637c807700ae 0x1de25684af1991))) (q (q (w 0x20e25789eb0f4d 0x136c2a081c518b5 0xeac1d080770106 0x16a40dc891907d2) (w 0x131c2fc84af1246 0x20e0328001122a 0x22e25689710551 0x20e2578af70105)) (q (w 0x81205cc4af0511 0x156c457801b077a 0x17e426584af0f4e 0x18420cfc213098e) (w 0xc620e3cb21077a 0xa8c05c822b033e 0x67e04182130996 0x72e257822318b5))))) (q (q (q (q (w 0x13645b281c508b9 0x1be40e581c71652 0x132c257817b0552 0x67c041806500ae) (w 0xd6c321895c838f 0x12b425784d90a0a 0x72c4ea87a68397 0x22c0dc81af0366)) (q (w 0xf8c109819f038e 0x12bc03289150106 0x15c26385f90002 0x20e2a9880480cb) (w 0x214055802b02dd 0x13e427b805d0102 0x15f42bf81170222 0xae26584c300f2))) (q (q (w 0x20443e7886b0d45 0x4442a6805d8d96 0x10941f884050156 0xac37c882915ae) (w 0x410988b11232 0x6042fc84cb0986 0x9b41378265053a 0x15c256828d00f6)) (q (w 0x19413885c106f2 0x212c3ab402b898e 0x153440880818ede 0x311422f801b039e) (w 0xeb408b81310df2 0x4257821307d2 0x9bc14e84cb0986 0x17041bc805704da)))) (q (q (q (w 0xac263806504e2 0x18d409386308057 0x4f4095865a80af 0xb4c45e405780ae) (w 0x22e0708b3480cb 0x3860c088af18dd 0x44610984ad1319 0x1e9c00d830f16e9)) (q (w 0x84c00084af0ab6 0x4ae1fb890e822f 0x203c0288b5b1511 0x15344eb87bd0f9e) (w 0xac1098117099e 0xae00084ad095e 0x45e4ec859d1285 0x2d02098c88700a1))) (q (q (w 0x904028413d89aa 0x6e61228050833f 0x1420e3c24700a1 0x166c02841cb8b2e) (w 0x7a62bd805083a7 0x1420f7c57f00a1 0x15a42d341f989aa 0x8462b485a8840b)) (q (w 0x136a10ac83f00a1 0x15d402842418ad2 0x91e2c98050848b 0x1012137c3fd00a1) (w 0xffc02842898ad2 0x92e1258050851f 0x14215ec59500a1 0x15a426c424d849a))))))) (q (q (q (q (q (q (w 0xc3e2b489228593 0x1421adc92500a1 0x209c028437193b2 0xdee420805086f3) (w 0x1421c4c9db00a1 0x1c0c028438b8db6 0xe864f280508723 0x1421d5c56913f9)) (q (w 0x26f402843ad8a62 0xf5651d8050877b 0x1421f2c569141d 0x25dc02843e9910a) (w 0xff62b48b5a87f7 0x1421ffc95900a1 0x2b0c0284401905e 0x101e4ef8050880b))) (q (q (w 0x142205cbdb00a1 0x2874028441597be 0x109652480508843 0x142218c9f100a1) (w 0x266c028425384a6 0x115e29a80508877 0x14212bc25700a1 0x2fec02844598e36)) (q (w 0x117e245805088b7 0x952230cb3300a1 0x2b402842558ad2 0x99e1338050815b) (w 0x142231ccbb00a1 0x250c02844679876 0x11ce674805088db 0x14223ccb2b00a1)))) (q (q (q (w 0x25340284045808a 0x123e2e280508917 0x14224ac8ed00a1 0x15a44f641fd83fa) (w 0x12a669a80508933 0xda255c57900a1 0x327c02840378ad2 0x130e2b489388973)) (q (w 0x142262cc2900a1 0x223402841d783ae 0x13264d68050898f 0x2c42265c7c900a1) (w 0x15a457844d18ad2 0x1046208805089a7 0x14226ac6f100a1 0x79c02844d98fce))) (q (q (w 0x93e127805083cf 0x14226dc56913dd 0x21e402844dd8dea 0x13de2b4884289d7) (w 0x14227dc62500a1 0x247402844fd925a 0x51e0a380508a07 0x1420c5c18b00a1)) (q (w 0x2c3c02843dd87ba 0x4ce09980508a13 0x14228acd2300a1 0x564028435586aa) (w 0x7ce0f9805082b3 0x972140c5690501 0x15a4184425d8ad2 0x4de09b80508613))))) (q (q (q (q (w 0x1420ddc1bb00a1 0x1f4028422f845e 0x1a6034805080fb 0x14217ac2f500a1) (w 0x1e4028437d86fa 0x7600e805080f3 0x142160c2c100a1 0x15a4070409d813a)) (q (w 0x45e08b805081c3 0x1d5a028c13d00a1 0x4e43b3413d8d5a 0x89c111800c8273) (w 0x146660d87c4844f 0x44a296cc0d0f99 0x1032298ca3501fa 0x2aec25d41418282))) (q (q (w 0x48c36445358e9e 0x48c35845418d42 0x155609486b08a8b 0x1586358812308a5) (w 0x1c9417d844f00b5 0x1a2a2b4c0011ad6 0x114a2b0c5690ac2 0x158433186b10252)) (q (w 0x1ac409684528ac3 0x1332229c5610c76 0x47c31d83e302ce 0xf8e345811b0d62) (w 0x1a2c1f185450e61 0x128601584a087c7 0x47c33187310c76 0xf8c358811d0246)))) (q (q (q (w 0x47634587290e6a 0x28ac08e8453094d 0x47e287894a823b 0x42605b810902e5) (w 0x26840318085093d 0x8ac0a8403b8076 0x54615089c6810b 0x1c940b9c29b10c6)) (q (w 0x46c23484af1ad6 0x46c0b9422b823a 0x8ac2dd4173823a 0x252c08480e487c7) (w 0x7e4208406380c6 0x16ac39b87390213 0x125c2cf85570a92 0x1334397803116be))) (q (q (w 0xac25682130436 0xf8c08e84530236 0xa8c4e3445382ce 0x494392863b10ea) (w 0x1cec22986b1024e 0x114e1f18663023a 0x198c22985550e61 0x113c517445387c6)) (q (w 0x494392863b05e6 0x198c22986b1024e 0x1d0208ec11d07c6 0xcc44fd43e38e12) (w 0xcc40fc873688a7 0x153c38f854b0e02 0x7e419844698e76 0x1d2c58a86b2892f)))))) (q (q (q (q (q (w 0x127e346874d0e9e 0x129e3ad874b0a69 0x1f6a287c1c317e9 0x167c3e545359a26) (w 0x155617e85fe8a8b 0x1e122b0cb1914c5 0x26004800f1a2a 0x56375812d0029)) (q (w 0x29c2263c511098d 0x218c5d385698542 0x1abc5eb85610236 0x1b2c2a782fb0236) (w 0xdce1b98a548adb 0x2f2a2bac0010719 0xbec5d3801b0252 0x27cc2ba849d14da))) (q (q (w 0x29b417d8ba70036 0x15b42bac575093a 0x127624e8a6d093a 0x1b022b6c5750919) (w 0x12742b68577995a 0x28402a449d8aea 0x2865cf873080ab 0x56e197851b02b5)) (q (w 0x264451e81cf0481 0x2aec23b456d8366 0x15e657d87a08aeb 0x2a9a016c02d00a5) (w 0x2e022bdc2d902de 0x15f66548b8b0946 0xc3a2bfc09b16c1 0x1fb2187c3370a22)))) (q (q (q (w 0x6140bf8bb90a96 0x153c3f645818306 0x1604426858b8036 0x228a2c7c4e709ca) (w 0x9660c284eb04b2 0x13ae13e80c50d89 0x17da2c9c4471a1d 0x15343d18a2509d6)) (q (w 0x162c42687350472 0x139c27285010312 0x60c0bf87510fda 0x5fe2c084ed030a) (w 0x9620c1c5490fd1 0x60a0bfc17f0b1e 0x1fb427484e50c7a 0x5fe3f6816502fe))) (q (q (w 0x1b3a0c1cd150dd5 0x27a43ed41858746 0x64579842a84b3 0x34c0748049095e) (w 0x12c405383f1017a 0x5bc52384568747 0xca414483a30192 0x89a064c4b1014e)) (q (w 0xd52113c17f0516 0x2fc41628b9d09ae 0x30941138bf50a1e 0x12bc21b805b00e6) (w 0xa2420183ef02fe 0x32425784b1014e 0xa1426b8456844f 0x1cc11383c8850b))))) (q (q (q (q (w 0x12bc258843700b6 0xa1410642278192 0x89c1c980591126 0x10dc257805b00e6) (w 0x29c25882890192 0x89e1a7805a8193 0xa160bf80190942 0x1332113c4af044d)) (q (w 0x1ed2162c3e102a6 0x223c035828507e2 0x2a8c201833b066e 0x2b7411a406b8652) (w 0x66410581c303a2 0x52c02d83c71126 0x70c1e382268387 0xcdc447806b095e))) (q (q (w 0x9c06980bd0806 0x1ae0648439014e 0xd0c1f8842f10a5 0x32421c802700d6) (w 0x205a035c0bd014e 0x12bc1f740c999ba 0x14a405641c38792 0x12bc02d8c090772)) (q (w 0xc03d81c3072e 0x36400f8027004a 0x105c19d828900d6 0x1bea0e1c0a70806) (w 0x89e21584bd088e 0xc5fc84d70991 0x89c087818c850b 0x17541e580870112)))) (q (q (q (w 0x2b429485250792 0x16c1c3829f0452 0x3f4675817f058a 0x146c28282850772) (w 0xf346048387053e 0x70c162805b15b2 0xa2419b8419082e 0x7c20e8aa30806)) (q (w 0x1ec0018025004e 0xfc405e80d90062 0x1ae0bf806b014e 0x1aa00ac0150bbd) (w 0x23ac3a6406b8962 0x21e0bf834080f7 0x20aa044c17f08a9 0x5fc1b840a782fe))) (q (q (w 0x460bf801081fb 0x1a006c17f0019 0x5fc2fa400782fe 0x70e0bf8464821f) (w 0x2732113c17f0721 0x5fc06b428582fe 0xa260bf8a7481af 0x2d22162c17f16a9)) (q (w 0x5fc4c3432982fe 0xd3e0bf8c3e8683 0x2e721b8c17f1389 0x5fc247439182fe) (w 0xe8e0bf8d4c872f 0x22821dcc17f1341 0x5fc25c43cb82fe 0xede0bf83b687c3)))))))) (q (q (q (q (q (q (q (w 0x132a1f7c17f0be1 0x5fc647441782fe 0xf7e0bf83de883b 0x1e7221bc17f1605) (w 0x5fc0c5443982fe 0x7ce0bf81f28317 0xd1a1b1c17f06c5 0x5fc03e434782fe)) (q (w 0x1de0bf807680fb 0x45a1c3c17f070d 0x5fc08f411782fe 0xee0bf803a823f) (w 0x2b2031c17f00c5 0xa6c2b440ad89ae 0x764584417f81f2 0x20f222ac6b30d72))) (q (q (w 0x31452b4217842e 0xfbc2bf44658ef6 0x123e241897e87df 0x1286190831f133d) (w 0x12e6190831f12b5 0x9a6190831d04d1 0x21a250c4a10d6d 0x152c3c444cb857a)) (q (w 0x139e2a6878e89cb 0x1ddc35b84b108c9 0x1396272878e88cb 0x2ac438684371659) (w 0x125c0e782570862 0x1534232443183f2 0xa6433444378f1e 0x10dc393844908cb)))) (q (q (q (w 0x13ae1d0838a89d3 0x12ec14b847d1269 0x8bc3bd824709d2 0x1d7435b812f077e) (w 0x1e0c21b87270296 0x1e62274c4e70426 0x84c3c184e912b6 0x1dfc190831f09ce)) (q (w 0x12e418a878289d3 0x12e63cc877f0f1e 0x93c58a82f10d21 0x1adc3bd8049088e) (w 0x1ddc10984b10f06 0x1e543bf84370e4e 0x93e27384b909d2 0x93c0f380e708f5))) (q (q (w 0x10dc3938321063e 0x12843a2424f8efe 0x2aba127c77f049e 0x2ca455283e10786) (w 0x7e422d86890876 0x11943ca431f8332 0x1dec21482690892 0x10dc3938321063a)) (q (w 0x16c4a9866884d3 0x7ec35b8783063a 0x156c3bb84b10ef6 0xc841918118863b) (w 0x236c5804119849e 0x9a455e80cd0636 0x1adc097811910ce 0x6643c1814b0eba))))) (q (q (q (q (w 0xc7438384370e4e 0x1dda066c4af09ca 0x942066c0cd09ce 0x10e1358043013a) (w 0x10c1c58337044d 0x6c40fc83bf08ae 0x141f5819d06f2 0x12b40218456813b)) (q (w 0x6c40fc809d075a 0xfac0ce800506f2 0x115c25582f48087 0xdf204ec1f9084a) (w 0x2c28189c300a2 0x12bc0008417013a 0x6c40fc8a53077e 0x27602183eb06f2))) (q (q (w 0x93423c80550229 0x149c0b583a718f2 0x283419383951262 0x1561df822f1452) (w 0x4665658aa31581 0x44c08a81491661 0xee428885aa8227 0x4640f4811306f6)) (q (w 0x2ca402680590616 0x3c00588dd06aa 0x12bc000807900aa 0xde40d881f9077e) (w 0x2740cc814b0086 0x9340b4400f87d6 0x279a021c33306de 0x7e41d2808704fe)))) (q (q (q (w 0x3f44c98452809b 0x100c02684250002 0xd441ca800b08ae 0x1164043834d06ea) (w 0x3c19281f9074a 0xecc08a8078809b 0x10641ff8b470296 0x1f4185826f0956)) (q (w 0x7cc09884fb057a 0xdbc0078325074a 0x1560fc804d06f6 0xa40b4839307f5) (w 0x151c0bd8b2d0a36 0x4c41df832503f2 0xcdc00783a508b2 0xa602a81f9009a))) (q (q (w 0x2e14104817b15d9 0x9341ca83c30a8e 0x116409880290016 0xdbc19b800f074a) (w 0x402a81f9009a 0xd341c780868053 0x16f41fd404d864a 0x1560fc84ad0716)) (q (w 0xc5c1ac828f02f1 0x15407e86870c1e 0x7e402680d5066a 0x164000800f064a) (w 0x352026c0290712 0x7e4026833b095e 0x419d83bc809b 0x166014804d0a4e)))))) (q (q (q (q (q (w 0x15407e83bf0c1d 0x3e02c8001001e 0x149c00083350779 0x3a014c029009a) (w 0x12ca007c029095e 0x12243ab4029877e 0x7ec3198052809b 0x2b7c0d140558332)) (q (w 0x278c1e54059905a 0x1f60e78adf156a 0x14412181c50511 0x268a04ec45b03f2) (w 0x116c00d40d582f6 0x152c608852d0f96 0x49c35f40fd8f9e 0x1ad2089c7650ce2))) (q (q (w 0x15c333863f024a 0x12bc2ad803480af 0xa8c53682a30036 0x1ae46a9866a822b) (w 0x32142ab8bd48233 0xd41e68933181e 0xefc53684af00ae 0x2b6a01ac1150546)) (q (w 0x42c22d8999008a 0x145c1c1809506c2 0x126c1dc83cd007a 0x13340d980570232) (w 0xefc01584af00f2 0x24ec15e817d0236 0xa8c08a803514da 0x4c0044035854e)))) (q (q (q (w 0x1f7c526874e8013 0x1d9c36086490fca 0x1be40078cce807b 0x43a03cc4af00af) (w 0x2c6c1b984710836 0x6bc12381d70266 0x43e1df82a700f2 0x4561df83a10989)) (q (w 0x4cc08a810f09ad 0x149454e8460821f 0x4cc08a810f1256 0x4960fd84608233) (w 0x41c04a830d0119 0x175416583010216 0x2a7456385250bae 0xddc1bf81250036))) (q (q (w 0x43c0d9811908e2 0x4cc123843f022a 0xd40bd817d077e 0x2361518079054e) (w 0x204204ac3bf09d5 0x25cc63b81078a92 0x23421f8bd10976 0x42e07e803500f2)) (q (w 0xdb41308b6f1021 0x120423f80df01ba 0x12fc061896f0622 0x1f9434187750976) (w 0x43e06686fd0fee 0x212c3a78ac7103d 0x43c4b987670fb6 0x1e4153803501fa))))) (q (q (q (q (w 0xa8c04683bf0062 0x75c08581f30142 0x23401a80fd0b7e 0xa9c03c8b1b087e) (w 0x202a050c297077e 0x152c2a4880308b6 0x20443ba88310036 0x1f7422d87da8217)) (q (w 0x43e00d85490a96 0x46608589730272 0x32ac2248d010ccd 0x20c408741258062) (w 0x42c08c81250ece 0x34043ab410f877e 0x42c08787df0ede 0x202a085c93b0b06))) (q (q (w 0x152c2a48803092e 0x1dd440888310036 0x23405082970216 0xd415380790546) (w 0xa4c018410f81fa 0x14e43034119877e 0x19f425d8beb05b6 0x46433a865d0cce)) (q (w 0xc449d8583034a 0xa5c0668483077e 0xd415382a30142 0x2f42087c0fd021e) (w 0x1f7c418801b158e 0xa5c085810f0ece 0x1e4151808d0142 0xd607e8035054e)))) (q (q (q (w 0x1f940648d0f0ee9 0xc422389731022 0xc42046c035077e 0x2863b786510286) (w 0x334240847f1311 0x2b7c1e284348193 0x1324562856507c2 0x16341cf40fd877e)) (q (w 0x12f44b983690882 0x31c2085c0cd0906 0x43e2d885d705fe 0x45e08b81d308d9) (w 0x2740e281f10261 0xba417683e0813b 0x103a08cc3bf0916 0x14dc1e884a309c6))) (q (q (w 0x32a457783691716 0xb40a084bb097a 0x120c25a814b077e 0x152c5ff4125819a) (w 0x4e61a487b88263 0x4c625a83bf0262 0x50655388dd07c9 0xed42ad8ce70036)) (q (w 0xbb459241438592 0x134416383e513c6 0x12c40e782d914b2 0x72412a41698912) (w 0x22dc40841af85da 0x219c00d41b18d46 0x98c2ad819283d3 0x7ce1fe880e8327))))))) (q (q (q (q (q (q (w 0x7a66678c4503d1 0x31c201dc03b00c5 0x1d5a031c2a10536 0x1416582d30916) (w 0x89e0a5876f0026 0x84a040c14b0101 0x20407982490326 0x140798d168103)) (q (w 0x2042079c00b0026 0x20604082498002 0x93e2668ac90771 0x296418181ed01c5) (w 0x93c260811f146a 0x401d802b0516 0x49c33e80b3018e 0x1dbc040811b03c6))) (q (q (w 0x1b2c00980050296 0x1cec58b86ca8077 0x1f3c03c83f70076 0xc3c095880e8103) (w 0x24c44dd84cf0592 0x20c04084cd0772 0x84c01584af0f7a 0x1e43e7800b095a)) (q (w 0x4c00088110292 0x47e25687bc81c7 0x26ec407830f0591 0x20441dc8931170e) (w 0xac0008083099a 0x4c04084af0f52 0x38c33e80790016 0x23ac3ab4081823e)))) (q (q (q (w 0xd0c12085068107 0x10bc63486290312 0x6c0098149977e 0x19441fb80831042) (w 0x46c0a7876f029a 0xec39d82030102 0x38c3e786cb00f2 0x92201dc4ad0f7a)) (q (w 0x315c35187cf169e 0x1e408f86cb0076 0x52c4f0876e8077 0x20601d87df0d96) (w 0x1dbc408822718a5 0x118423c40e38296 0x24040a28061021a 0x1b2c0a5876f025e))) (q (q (w 0xb2c059803b0fbe 0x43a059c5ef0102 0x2cc4338677060a 0xec3ef824d0f7a) (w 0x204071880f018e 0xefc2f782950532 0x4f4244805a8167 0x52c01d80810166)) (q (w 0x1f7c5c58b148103 0x1b2c3e786a3077e 0x322059c0810076 0x22ec4a985b706ce) (w 0x25cc25d87eb101e 0xfa2071c12f0f7a 0x274c07184fd172a 0x11f440880f30eae))))) (q (q (q (q (w 0xefc5c584bb12e6 0x4bc040867d0166 0x1f3c0a5824d0ede 0x20601d87df0d96) (w 0x298411b83f103ed 0xb2c21f8757056a 0x91c12981371372 0x11f441984831022)) (q (w 0x25fc11e40b38f9e 0x7dc12d81a707e2 0x77411b830d0622 0x31c45df89a70ede) (w 0x1bcc099829f054a 0x5c408540e38fd6 0x147c30e86270476 0x255c1cc840f0c0a))) (q (q (w 0x111422080e31022 0x12ec25e843f1716 0x1f7c3e787eb0166 0x38e06685ad0f7a) (w 0x4a43b782a50cf9 0x1f7c04b80e3025e 0x1b2c040873b0076 0x25cc12f80c8812f)) (q (w 0x269c1b285b30976 0x1942079c969097e 0xd1c079812d010a 0x203c3f582a100c6) (w 0x25c6768b150d46 0x1cec3e7803b0fbe 0x18e36587bd0102 0x1fac3b7812f01e5)))) (q (q (q (w 0x3ca085c80f0e76 0x42c031867d0252 0x1ef404b880f19da 0x1f7c36587cf0fd6) (w 0x18e040873b0076 0x25cc12f836b0191 0x9e42d985b70976 0xefc0314097897e)) (q (w 0x326066849080c7 0xcb2079c0cd0c01 0x334371410d819a 0x47e066840e821f) (w 0x1382099c0cd0c31 0x272c3b740cd819a 0xbc417386a31066 0x4f449e8252827b))) (q (q (w 0x11da09ec9731022 0x1dba0a6ca591066 0x5c63ef814f9a0a 0x620d3c2b10031) (w 0xefc26440af815e 0xb60a5802c83bb 0x10ca101c38d0aed 0x6040d741238246)) (q (w 0x89e0ce83aa835f 0x8ee44880c50e3d 0x3a11ec5490d41 0x39c26e42498b3e) (w 0x41c405424f8596 0x16cc2b58278820f 0x841d5807884a3 0x8a00fc005003e)))))) (q (q (q (q (q (w 0x54c04980070446 0x52c01982950516 0x311402940238056 0x19f2029c50d095e) (w 0x89c18480bd16e2 0x153402b801b101e 0x642578005188a 0x24e2868213095a)) (q (w 0xd7c267812b001d 0x12b400c84af14ba 0xc3401181128257 0x1f3c1698a4d0c8e) (w 0x52c04987d50e9a 0x8e029801f0002 0xb4c0958bc10035 0x1acc36786bf0d96))) (q (q (w 0x67402980230da2 0x7c00080030a1a 0x14e2578d708047 0x974143819f0795) (w 0xc0cb8aaf184e 0x89c00789048127 0x14049801b00a6 0x2e52002c01f095e)) (q (w 0xc2838b65155e 0x940138023003e 0xa340114027800a 0x8c0d980068047) (w 0x7c0018aaf15b2 0x140138053004a 0x84c2a6804c8007 0x161588ba90036)))) (q (q (q (w 0xa9c63840038006 0x8141df401f853e 0xaac01c80e5016e 0x7c05e814500fe) (w 0x6405f867d0bb2 0x7e365873b018a 0x6cc0c881d1040d 0x62447a82c28047)) (q (w 0x4840d8882d1182 0x136c07a804f11ba 0x2c244873b0862 0x2e011876f03a2) (w 0x172a012c0bf0105 0x215a013c2d703be 0x7840d4848108fe 0xdb413083110976))) (q (q (w 0x37c06e84bf061a 0x1dbc22886cb0252 0x247c14440398296 0x8a45f7820a809f) (w 0x64419e804e80a7 0x21c403880db0336 0x2b9c5bc404f8452 0x29b409f8053009e)) (q (w 0x4a406d84b50236 0x1b7a027c129150e 0x4b43654053993a 0xa8465b40938ca2) (w 0x46c096829b10c6 0x153c00d84b5027e 0x153c00d817f0126 0x9cc25a813f0126))))) (q (q (q (q (w 0x1092049c4b514c6 0x15340a740b783f2 0x4bc3ba40bd976a 0x73c52940bf8da2) (w 0x37e254816a81b7 0x62413e80c50d71 0x141a072c16b0472 0x31413e40f5864a)) (q (w 0x5bc07280f48227 0x1b5c36a80df02d6 0x28a40ed40df84ea 0x64258805281cb) (w 0x1a2407240df81be 0xc940b780df0e52 0x188a06fc16b064e 0x1a2406f81c9160a))) (q (q (w 0x3960b7816b064a 0x6540c3828d014d 0xcbc0b780e50a0e 0x1e42053c16b064a) (w 0x5bc06d86230a92 0x29c06f816b064a 0x15340f940a79a06 0x259c39d4037806e)) (q (w 0x8e4067872a81b7 0x12b42588029046e 0x2af400980a681cb 0x7441328013819e) (w 0x1d82053c45d0332 0x33e16980f1011e 0x22fa07acd67197d 0x23c40886a3036e)))) (q (q (q (w 0x23a2095c54d0246 0x4ac395866d01ca 0x2b1c19581d101ea 0x26441538a3d0322) (w 0x2ba46678427052e 0x311400d85e30f4e 0x18e4336412b8962 0x3c4047812d8e56)) (q (w 0x9b414f857f01ea 0x311400d87a7051a 0x5140958102828b 0x12b40148ae90bc6) (w 0x3d2095c4270962 0x14bc1c284f71292 0x71422e8c030a7e 0x2ba466784270256))) (q (q (w 0x178c3d384ad0052 0x4ae2588c450036 0x23c35183ef117d 0xc420a9c54d0246) (w 0x7641658761068a 0x238c07a416b96c2 0x54c3d4872b02d6 0x117446f81890656)) (q (w 0x1e9c0bd81c5040e 0x170c622801b0bc6 0x3d406784a482d7 0x5ac1db8103158e) (w 0x178c00d81450256 0x109c66787a7188a 0x2ba425684b10052 0x36c2a680e4819f))))))))) (q (q (q (q (q (q (q (q (w 0x6f40e882970572 0x144c51e8191169a 0x1e9c66784ad0052 0x178c21380f501e2) (w 0x2be2072cae90962 0x4ae23e84b100fe 0x4ac2a6807f1021 0x12c42f1848308fa)) (q (w 0x28f40e780e480ff 0x333c3d3807f0206 0x2be2072c0cf0962 0x4ae2f1848317fa) (w 0x12140958a0b0d55 0x6c07287a70bc6 0x12c4067847d188a 0x4ac51b8102819f))) (q (q (w 0x12c40d9847d00fe 0x6c1118c4680ff 0x73c54d40e5988a 0x39408187a7028b) (w 0x311400d81b300fe 0x4b20b5c0cf0962 0x3c4047828d053e 0x4b40b580f4825b)) (q (w 0x6cc03f80e50206 0x12c401484270bc6 0x1fe0678ae9095a 0x33e0f281ed058d) (w 0x12b4258807f1929 0x39625681fe80ff 0x194414d88230c59 0x22400f412d8a9a)))) (q (q (q (w 0x9e4477867d0a7a 0x11f409582fd004a 0x23c419873b01b6 0xa411480d10a9a) (w 0x3c43d3820f0562 0x5f40ad81810bc6 0x1fc0728ccf09da 0x7e25884ad15d2)) (q (w 0x8e4474829b0cd9 0x7c157812d0e56 0x39403f84ad0052 0x40a00fcae90962) (w 0x2a7a012c2250442 0x7c01280d10a9a 0xb200fc4b1041e 0x12c4667801f11b6))) (q (q (w 0x18e4395401f895a 0x23dc3368311005a 0x7c00d805b0ab6 0x12b42588029041e) (w 0x343c3d4401f95d2 0x960a58761185e 0x11740b081c501ad 0xa5466787a703d2)) (q (w 0x316c01280898196 0x12c403f80e5003e 0x7c0448c5a804b 0x18b410f40898962) (w 0x1fac37982cd059e 0x69418683111046 0xb405389110722 0x98c0448ccf08ba))))) (q (q (q (q (w 0x316c0fd80250a9a 0x2ba403f80e5003e 0x960a584b1095a 0xae2044c0f10bc5) (w 0x29e11c82771756 0x2ba400f8c5b0112 0x1cec25884ad0052 0x1caa065c0250a9a)) (q (w 0x9404480cb014e 0x12c4014801f18b6 0x1e9a00fcae9095a 0x32fc25680290282) (w 0x12c42138275003e 0xca41868760804b 0x94120857f0596 0x32fc25884ad0052))) (q (q (w 0x28f2012c427003e 0x94044cccf0dba 0x12c4213801f197e 0x7341628012804b) (w 0x4e22e81990382 0x339c1648bf3154d 0x943958013014f 0x12b425880290112)) (q (w 0x316c213801f197e 0x54c00d40258962 0x16143ea40cb8ab6 0x22b406586990eca) (w 0xfbc0a083291182 0x6c044857f0152 0x2ba400982630ab6 0x6c04480e500fe)))) (q (q (q (w 0x12b401480250ab6 0x12c401480a70962 0x942ad801b095a 0x4e00f842701ea) (w 0x285c0b48a390931 0x1e9c351819300fa 0x3d425680291426 0x153421384b1003e)) (q (w 0x39c2ad801b0246 0x1340728ae9011e 0x7c2a6855b0036 0x6c1148c46804b) (w 0x12c40728013188a 0x94009820f01a2 0x4e25885e30962 0x1340e782f109a5))) (q (q (w 0x6c3d3812b1066 0x12b4014854d0ab6 0x12c4072801f01ea 0x96009847d084e) (w 0x1e9c0e7805509a5 0xbc4622801b199e 0x12140128af90d2a 0x3d4009847d0bc6)) (q (w 0xa421380e5003e 0x242a009c4ad0962 0x19042eb845d05de 0x6641f6814b1092) (w 0x961c3820a803f 0x1fe111822114c5 0xce41e6806d000d 0x46c09d8a631a2a)))))) (q (q (q (q (q (w 0x192c0bf408980b6 0x1fe114807f04e6 0x23e08d82a10632 0x16c04784b10179) (w 0x29e00980e5095a 0x22f2054cc910d65 0xa2417b80a919e6 0xa841658363123e)) (q (w 0x1fc0a581730236 0x2f403fc05b0542 0x12c401480e5014e 0x19a053c013095a) (w 0x29c07284b10252 0x13c32d40a98026 0x4c07280a70152 0x9c413281ee8027))) (q (q (w 0x2a60388a5e814f 0x1e003800d0029 0x82c10681b30839 0x5605f87e4801b) (w 0x14e2a6803b00a5 0x352205ec54902e1 0xa845cc40bf896a 0x32e05f82f305ee)) (q (w 0xa8414d80851731 0x19ea042c0bf0196 0x15040498085009e 0x176447c8808810b) (w 0x11f463b82fb04a6 0x21458a86a10976 0x2672049c7cd0d92 0xa9440440bf8c16)))) (q (q (q (w 0x1eec04980cb888e 0x32c2cf40938026 0x1b240a58739018a 0x4c3dd87cd0126) (w 0x32e0ec83b68127 0x113c32783d91009 0x202c24286a105f6 0x2144b984bb097e)) (q (w 0x193465440858f9a 0x21604984b5010a 0x24e009828d0061 0x12d4068c54f1715) (w 0x310c3b340d78026 0x2bcc14e8a6d01ae 0x32a206bc01b0026 0x153c2a4801b0152))) (q (q (w 0x4c1ec815d0c62 0x12f433940db8ce6 0x11f424e84bc81cb 0x40207ac0db0ce6) (w 0x2bf2081c11b10b6 0x121432c8a0b0a92 0x19bc339867101ca 0x3d4081801301b6)) (q (w 0x2e2c00986730bc2 0x8cc33740f58026 0x285c65441038026 0x2e2c2a785490036) (w 0x40c655847701ce 0x4c337867107ee 0x19c2091c6630ce6 0x3ac65741038206))))) (q (q (q (q (w 0x48c32d82f108ee 0x198c33981031956 0x19c41fb8af3052e 0x32a2081c0130cde) (w 0x153c2a4801b039e 0x32ac17882551716 0x40c24286590466 0x198c33786730ce2)) (q (w 0x2e5c0098af3052e 0x160c12385a101ea 0x19cc00985e115e6 0x19c44bf865a81eb) (w 0xaa400f8b968207 0x4e40e785111536 0x15242a5801b1952 0x32ac5c5802f0a9e))) (q (q (w 0x19cc2f0866b0206 0x2bcc07a893b0b82 0x19bc33883f7087e 0x28645cb401f8026) (w 0x7a091c93b11f6 0x178407a812308fa 0x10fc0098af30ce6 0xc642398156803f)) (q (w 0x46c080829d1932 0x4a609184111276 0x4ae14681eb0801 0x7446185210841) (w 0x4c46085d70256 0xfb42eb412b8822 0x7dc165846104fe 0x11f408183f1061a)))) (q (q (q (w 0x4a449d812b0cca 0x48c00f8411172a 0x2bcc07a86730bc2 0x52c333843f0026) (w 0x9e411b81f68253 0x11f410d810307e2 0x24ec091812b0cca 0x19cc2f080f5003e)) (q (w 0x198c21f801315e6 0x17c665401f8252 0x2e5c4ca8a8c80bf 0x17c338893b051a) (w 0x19ac00984b301d2 0xe8c32f8a8c81eb 0x19641388297172e 0x32ac02f80f510d6))) (q (q (w 0x2bcc21f80e912fe 0x19cc24185c30cd6 0x19c433783f7003e 0x3d600984b30cb6) (w 0x6bc0ec8b0515f9 0x24ec4618b970552 0x19bc3358af3087e 0x36c5c541038026)) (q (w 0x40c4e780e5172e 0x19644bf8cab01ce 0x19bc1fb847701d6 0x3d400f86730906) (w 0x36e32d86710026 0x306400d84d10521 0x2e2c2be85470a9e 0x108c19d85830966))))))) (q (q (q (q (q (q (w 0x40c4e78211083e 0x11dc07380eb0cb2 0x120c4bf8cab0b86 0x19c433783f7003e) (w 0x3d400986730cb6 0x36c15180db02f6 0x40206dc01315e6 0x2bcc06d80e58462)) (q (w 0x6a06dc6730026 0x157c06640f5813a 0xe6408f80270a3e 0x196c0788949133a) (w 0x19bc22284410cea 0x19c43398aef0906 0x9e00980db003e 0x8bc09881f90249))) (q (q (w 0xfc42d240cd8026 0x33415481038842 0x19cc24180271956 0x2bcc01a8671003e) (w 0x6a066c0db0026 0x3340ec80d181a2 0x120c335810307c2 0x9c6558af3006a)) (q (w 0x7c33880db0026 0x4c57980e50ce6 0x394339401f8ce6 0x6429d8030804f) (w 0x4aa066c0130efa 0x17dc27e80db848e 0xc400c8297051a 0xb7c26a40e58026)))) (q (q (q (w 0x12cc0748119195e 0x39c0a587630efa 0xa5c14685f7151a 0x178400c80310496) (w 0x4c3d88af301ca 0x4da072c01f0892 0x12545e840db81b6 0xa8c5378bae823f)) (q (w 0xbbc066801a8247 0x300407480190132 0x2daa04cc0130062 0x8041e282c91652) (w 0xb0c07b8b4311e2 0x300401881c116ee 0x4c00c85f7151a 0x17c54680af01a2))) (q (q (w 0x17dc60080e90132 0x643be8093052e 0x4c57984490062 0x152c5c54093803e) (w 0x4c1468af2819b 0x212c36184928253 0x25fc1cd80f30c26 0x1f5c3b38a6d133e)) (q (w 0x5b43d940f38d82 0x52c39882390026 0xfdc221844b01e6 0x24c3d9801f0f8a) (w 0x14ec00d412b8026 0x1e1461987df0a9e 0x4b60098af3052e 0x39c5b388ad08ed))))) (q (q (q (q (w 0x2ebc096805f151a 0x2bcc14b812901d2 0x12cc3e283f70f0a 0x4ac3a780130f66) (w 0x51438841298126 0x5f461985a11552 0x3341a5412d8302 0x5c243810f0c06)) (q (w 0x39c5b384770c6e 0x1f94435869b1186 0x112c3eb8af3025a 0xed43e283f70886) (w 0x1ecc00f86c10966 0x1cc4095874f0026 0x2772066c0930252 0x305412a82cb05c6))) (q (q (w 0x52400d412d8d82 0x1ecc3c287df0a9e 0x1b0406087c507ee 0x1cc400987b3003e) (w 0x24c095874f0252 0x4c415187668263 0x2bcc066812d175e 0x24c095874f0026)) (q (w 0xa7409140cd8252 0x33453681238406 0x24e0098af30126 0x4c2bc854d1715) (w 0x3cc13288a4819b 0x4c3d9829d0396 0x47e08f89a481e7 0x1d9c08f884b0fc9)))) (q (q (q (w 0xd407983e10296 0x4a63a787c50026 0x1d3c08f8aa10fc9 0x88404e80d4823f) (w 0x47c068812b97a2 0x3cc1f086c10252 0x1ecc22584430e9e 0xd400f80e50f8a)) (q (w 0x334049801315e6 0x29b4537820281a3 0x1d3c07983e101a2 0x112c3e28af3006a) (w 0x24c07287b30886 0xd2a068c01f0026 0x180c57e80170aa2 0x230c08781cf16ce))) (q (q (w 0x121c21780d71536 0x108408183f1115a 0x112c3e287d7076a 0x7c36080c10886) (w 0x34406d87e50f66 0x10fc0098af3006a 0x5e066809301ca 0x6c654809d0271)) (q (w 0x2bcc2a785490a96 0x2e2c06680930026 0x24c01a801707c2 0x28a00bc01315e6) (w 0x1134033401f895e 0x5c08884af003e 0x24e0888016803f 0x3042a688bf0115)))))) (q (q (q (q (q (w 0x12bc2f1821307ee 0x5c24680050117 0x51462d40a38126 0x6bc02e40cd8f4e) (w 0x43d385131386 0x884065405d895e 0x263c2b682a916a6 0x1e4418783f700ba)) (q (w 0x156c0a1801b0bc6 0x22c06680130a9a 0x7c04980a310e2 0x10fc00b8001095e) (w 0x12bc03380170426 0x1e400b401f802e 0xe740644017803e 0x1d8c68787bc803f))) (q (q (w 0x17600987b30296 0x19e00b80130501 0x167a045cd0f0add 0xb42954093802e) (w 0x1ad40c286ca8147 0x28c00b808a8193 0x22e00b805d0296 0x322065cb870fa9)) (q (w 0x1740a5808b0182 0x2eec360408b802e 0x174033808b0f8a 0x15bc018405d802e) (w 0x86c00b8d0f0026 0x1ec397408b8026 0x32a064c59f00f7 0x324633802f16e2)))) (q (q (q (w 0xc400b821b0116 0x19e033801300ba 0x1f143608bbb0fc5 0x4c02e803100ce) (w 0x1b040608b3e80bb 0x4c02e8163009e 0xbc4245405d802e 0x17a405880dc80cf)) (q (w 0xfcc1fc839d021a 0xd9421589d30976 0x1fcc3ad8953097e 0x30458a814b0ee6) (w 0x1052045c6cf0fa6 0xb2c2e4806b0b06 0x122c40b86fb03ce 0x8bc02480671422))) (q (q (w 0x1b3c58a86a70116 0x1e5c00987c10052 0x52c05140678fa6 0x1b2c06080388117) (w 0x5c68780130032 0x22c00b8d0f0f9e 0xe602e801700ce 0x22e2c183f10829)) (q (w 0x121407585b308ee 0x122c165896e8147 0x1ec435e80a30d2e 0x8bc195814b0ec6) (w 0x26d404588ba8147 0xa402480a308be 0x17403380390026 0x23f41bc4039802e))))) (q (q (q (q (w 0x19e060842d0686 0x1f8c00987b30d82 0x28e27785b68117 0x1f6c36080c1085a) (w 0x2f42058c0130f66 0x17400b80b10116 0x29b401c808b8fc6 0x7e446c40398296)) (q (w 0x13d41f588008163 0x25a413d83430312 0x33608586ca8193 0x1cfc06180c90d9d) (w 0x1cda064c0130062 0x1ac403389530146 0x25e26f809680cf 0x19a051c4f51169))) (q (q (w 0x1f2a068c031012e 0x16441a180b10146 0x5c10d806701a2 0x5c06480130062) (w 0x1c7a033c03900ba 0x86c1d4852d012e 0x4c01c805d002e 0x7e407e406780ce)) (q (w 0x9ec27885b68147 0x25941a180b10fb6 0x1cc400980310186 0x5c03387e317a2) (w 0xe5a01cc03900ba 0x13c01c405d85da 0x167c06540398116 0xe408882810002)))) (q (q (q (w 0x1b42027c013002e 0xa0402780c1170e 0xe408880010026 0xe601c8079002e) (w 0x19f2027c59f0cdd 0x1a0425f85b70ac6 0x103401c8067802e 0x22e01c86670ce6)) (q (w 0x2c62ab82490cf1 0x1a0c34080171165 0x155c33c40c38072 0x12bc33680c3001e) (w 0x3e01c808b0002 0x12ca045c2510855 0x19c33940c38026 0x104a033c0390002))) (q (q (w 0x46c101813f05f6 0xe4007800100ce 0x86c05884b280cf 0x52c009866f002e) (w 0xe433883b5001e 0x19bc00b82be8163 0x3c0a586710026 0x3ec33240c98072)) (q (w 0x4fc20982cb05ca 0x196406489730236 0x19cc338865b162a 0x1a0c058866d095e) (w 0xe400b800f00ce 0x1a5a007c039087a 0x17c54680af15ea 0x5c25780e90f66)))))))) (q (q (q (q (q (q (w 0x1df400c8031001e 0x2f4201cc0130f86 0x104425d87db03f2 0x5c12384fd08fa) (w 0x10c1f5405f801e 0xe3c1c983c1010e 0x7e4231851d064e 0x167c3a6406781d2)) (q (w 0x2be2cf8cde810f 0x12fc18885670f9d 0x5c2cf8b3f0163 0x326060802d0026) (w 0xf5a065c0130032 0x30400b80cb0b3e 0x178a065c0130032 0x32c25780170b3e))) (q (q (w 0x32e00980190182 0xfc412685bd03dd 0xf1c21581770a0a 0x66444f800d00e6) (w 0x34600780e9002e 0x22ac3e681251015 0x19c02f80d1160a 0xa341f0801909da)) (q (w 0x4c259800f006a 0x11f427e876a80bf 0x3c00b89730976 0xa341f08ceb07ae) (w 0x30402f800f006a 0x32c03c80130032 0x304159807a80bf 0x1ee028858880cf)))) (q (q (q (w 0x5c21583f1014d 0x19c00980190182 0x5c009801900be 0x1d5c04e8164814f) (w 0xe3c26540c18b12 0x29c15440cb8a3a 0x6402f8067006a 0x17e00780170026)) (q (w 0xd02033c28d001d 0x19c14b801101a6 0x3c074801300cf 0x34630d80d2814f) (w 0xe600780990071 0x12cc01680a70192 0x3a403340998026 0x19e00780130966))) (q (q (w 0x29e00d85590a89 0xe600980390ec5 0x19c01c82b307ad 0x5c00984b30132) (w 0x1602f800500be 0x17a01cc0ed16f5 0x167c2964067828a 0x2ecc018801700ce)) (q (w 0xcc204cc013000a 0x3265a9837105e2 0x32460783c711e5 0x1b9a064c1cf04aa) (w 0x32412089990566 0x17c00780170132 0x4c25980050062 0xc41598c108133))))) (q (q (q (q (w 0x5c04c801b0026 0x19c0574099800a 0x145d98031002e 0x2b7c1e540678026) (w 0x337a057cac5078a 0x5c03380af0566 0x12cc002803100be 0x29c04c82c90026)) (q (w 0x2ecc01880170132 0xaa2033c013000a 0x14033818102f6 0x5c15985e280cf) (w 0x4c00280998062 0xf82002c067095e 0xa34074886701a2 0x3c01a80130496))) (q (q (w 0x5c1a9842080cf 0x4c5d98031001e 0x81c10a8a20814f 0xaa2068c1c10342) (w 0xd402f8067014e 0x4c259800f000a 0x304409e87de80cf 0x5c033801b0a9e)) (q (w 0x19e007800500be 0x4640fe892f19d5 0x3a419584d707c2 0xd400b822f051a) (w 0x29e00984b3001e 0xaa41ea814509ad 0x1401a805f014e 0x19c40e8067001e)))) (q (q (q (w 0x1ac2002c00500f2 0x1b04146805f8b0e 0x14ba033c6bd07ee 0xf1444880a7838a) (w 0x2a1c0cc85e5001a 0x17c007829714e2 0x1afc36083f700ce 0x4c35e8871095e)) (q (w 0x143fe8005001e 0x29b4002c00508be 0x1dbc093848c80bf 0x16002805f062a) (w 0x13f423e84bb17a1 0xeb202fc14b04ae 0xc2033c4630196 0x4c0a5821b0126))) (q (q (w 0x32e14e800e8127 0x12049c0930009 0x23ac04340d38196 0x1b9c608801b03b2) (w 0x24c3c0872f01a6 0xc400780170546 0x4c002814b0436 0x1524031816e8127)) (q (w 0x88455b850f01e2 0x16241f0812b010a 0x32c22f8313114e 0x52c123802f04ae) (w 0x3c01a80130966 0x27461e80b681af 0x152407140b783f2 0x229c38f812b010a)))))) (q (q (q (q (w 0x10ac1f883f9016e 0x304078842d0686 0x86c018800f002e 0x2de00984b30296) (w 0x19e0fc89f700cd 0x4ac04285490279 0x3c00b8067114e 0x2dc22f40678296)) (q (w 0x35c06983e100ce 0xd400984b3000a 0x14b2033c00f0126 0x304407a405180a2) (w 0x19c02883e10a5a 0x4c2598093006a 0x23ac3974051801e 0x5c05789550b3e))) (q (q (w 0x52c10d82c90062 0x207431480130966 0x19c11080d480cf 0x34c0a58629103a) (w 0xeba033c051000a 0x18a440e81c50442 0xd406583e10296 0x144002800f0026)) (q (w 0x52c04c405180ce 0x12342578013000a 0x144257805700a2 0x3c118812280a3) (w 0x1e2002c051000a 0x1962002c0050126 0x120c24286830aaa 0x14600784bb08fa)))) (q (q (q (w 0x15e00b80050ce2 0x282c5cb8297057d 0x120c24286830cb2 0x152433d84bb08fa) (w 0x5c33880570cfa 0x19bc0808673001e 0x14202bc0050026 0x19c40808673002e)) (q (w 0x27433d4051800a 0x2e5c2a785490036 0x15c01a802900a2 0x864002867d001e) (w 0x13c3384051800a 0x5c028814b0436 0x62a027c0050026 0x25cc34180cb00be))) (w 0x19c40288673002e 0x3c0278035000a 0x3c01380050432 0xf800a))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2072801),(1,15100993671),(2,1245209),(3,67706487500997273905659937),(4,123158390112289),(5,71032915162915462364356720),(6,98967791911054),(7,1835160),(8,98967590600851),(9,215),(10,1135030264285593633),(12,14362820694),(13,1425454),(14,5132066197616287397210596090118258),(15,307039356319764441765715181596),(17,1058472917770510475),(18,810744151335379086),(20,15034073202),(21,1843409),(22,127008626892864),(23,139102583791803),(24,14362787926),(26,16711491698),(27,1135043459364593779),(28,4766896153230295904364191249858582),(29,15100698736),(30,9298167925031744700512),(31,102265050619931),(33,68312167945452498931728498),(34,58639839069350577887559794),(36,963884132261617799),(37,9150517408498885935224),(38,100617058910266),(41,1013423175118143567),(42,8671010148974031396896),(44,71032878246906568029356166),(45,15033811097),(46,56523739206624817309761650),(49,80821755969562),(50,4612203968122623287322),(52,105563586183232),(53,14161666199),(54,435807790716356108556700885127),(55,1008920128266493985),(59,1040455221061714088),(60,1843314),(61,9187518982488008310842),(62,1058448728514576526),(63,67706967192896135601332257),(64,100615179878512),(65,837732760126152726),(67,6862706757761451376662),(68,554655172680708862907230461985),(69,4464630028179209642006),(70,41875225602400055416567872919245119520),(71,67706967188404633152004129),(74,134155586969714),(75,299615947471999269705013788694),(77,129205704024239),(78,75264303281170634736246898),(80,864770300809322544),(81,1058472918575865970),(83,1062978718233125037),(84,1058459723631009937),(86,9003065076739386818674),(87,71032730763028720015237292),(88,436898647784300576),(89,5050602275491725038708056907833370),(92,1013408883748962383),(93,534854175943384603354314457224),(94,123158188089377),(95,37783212016542352707117088),(96,75264155599120108996149306),(97,1835214),(100,41376988307053231647593404085810069619),(102,5030513005691031005735403496603735),(103,102816216883354),(104,58639802121818136032362610),(106,8671005642625155195053),(109,9335174016364054904946),(111,8523233525602546958470),(112,8670879544584770527347),(118,1058448728513847328),(119,7859263322892843270280),(124,869290946961055897),(125,37783138157505163148353567),(126,1058470169796796530),(130,66800826086393288456257672),(131,16913350780),(132,1099007517198622834),(133,41209962542620925998984425444177797151),(136,1843286),(137,391843407506751519),(138,1139547610090774642),(139,9150643533480057020530),(142,12214255649),(144,85769423691809),(153,36272091640008665385730100),(154,842266599142613106),(157,123158188490785),(160,71032730758525120522084467),(162,129205167104175),(163,76471716269595242729095282),(165,1581239),(166,463036425512474157937639178266),(167,105560633253921),(168,7121262966551658831926),(172,1058472916428152946),(173,136352529449062),(177,14362001441),(179,14564114486),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(191,869290945887281182),(193,8265006116423945207841),(198,12886179873),(199,932341891634372743),(209,1035927981128999046),(211,14362001467),(213,69521499588938100039286937),(214,127006882013353),(220,102816485367922),(221,581890458266250536891381235826),(223,9298217473974568583338),(225,1121515617918664857),(227,99517816004722),(229,136905640812658),(233,139104664068210),(234,5131734383439180753751129289121818),(235,16376160370),(236,873804443132747949),(238,124257364779122),(241,105562780860449),(247,134154512908402),(252,129208120270962),(265,1843278),(266,7158178972145177116786),(267,8264983614363827183646),(270,9298023806542314471454),(277,932345188691918881),(278,846779545692635279),(279,1017931176080760946),(285,128655074975767),(286,128653330358300),(287,8634008573885799587975),(288,15705333875),(289,8670987641970541060266),(290,134705409581170),(291,139104933027954),(293,102816619585650),(294,100617327632498),(295,623979815212844147117736738848),(298,6936818044912748806259),(300,128658297323616),(307,124257498996850),(311,117112149532786),(321,8486434621845811880075),(322,1139532215182966941),(324,810744701695393960),(342,9150125555743046950934),(349,1035907086716248113),(352,1121524957726908449),(356,15436898419),(364,8671010148973494280327),(366,64684246486706275924533303),(380,136354945843366),(391,9298280536464919437427),(394,1843313),(399,5050901892951092285847840415408242),(408,1135036313881764015),(415,4612231007314721300512),(423,842273747176202390),(429,842273746773524594),(430,1008923974544007311),(440,842272097908883612),(448,69823841746828046554751146),(451,810745251450986638),(456,98967590625448),(459,6936818041063652671602),(465,842272097640358027),(468,16644915320),(471,8486322025807343861928),(472,85765933981738),(476,1013431425616593053),(485,810744151738220686),(487,136355146301553),(489,11207630898),(491,1884250),(493,824242854582894678),(494,1139531664151781490),(495,954878033860771985),(496,963869287847886962),(497,76169041543330883279650848),(498,6899902034917157068915),(499,8670987631525918793884),(506,127008761110697),(512,846779546565165170),(514,1139547610761625714),(515,1139534962686836850),(517,138555109695602),(526,98967926169768),(536,8671010148973964288114),(540,7121285484550198501536),(554,1121502421831860254),(558,1040432131049119914),(559,933918),(563,1139539361203134578),(564,1135009922649309238),(567,1044962122311000233),(572,124255217016946),(583,4612122917624525316127),(586,9335174026808475754610),(591,8265105217607187767354),(595,74961665921324616019034144),(596,107214867447922),(603,1103450635766685788),(609,846779546498056307),(611,9335174024612338540658),(617,76472675504797274000932979),(619,15705358563),(620,56524034345510701504708722),(635,9334894774494520754291),(637,1121520566325100658),(638,1139547609687761010),(639,123157852586017),(644,9002880405514828873842),(645,129206173704365),(647,932341891634405515),(650,37783138157505163483897887),(652,1117015858930720855),(653,136355079848104),(654,1121523315976560841),(657,8486524694388450672815),(661,15436611648),(662,1917018),(664,66497856892333821558620298),(666,1035951072483262497),(673,139101979648157),(686,8523413689380864647334),(688,123157450194977),(698,67706708789826228889010202),(701,581901641531112301753147728010),(708,15704997946),(713,4464621025927757307936),(719,517963990832963606),(722,842272642295357522),(753,1687642),(754,1067480117562171565),(757,262473514573395310948597170186),(761,1058443230822129803),(779,80273610948720),(785,1053922586415644778),(788,1917158),(795,391858252256043039),(811,9297807593624872656977),(836,1040455772025577647),(867,1035927976699158551),(884,1040455772629491847),(892,1917153),(893,1135043453593067613),(903,57128644878783260614418486),(906,1058448728716075162),(911,15704965174),(921,12214657078),(937,126457663143994),(973,1134987379708313724),(979,1917134),(987,1058459724570550445),(1022,1884190),(1051,1058439924568932382),(1053,1884267),(1058,1062978716488294539),(1061,68723839295520),(1062,1044962122311065775),(1066,707150362641645626),(1071,4243142982560062423071),(1076,9150593984536427307062),(1080,1687582),(1086,71031476240308272547283083),(1089,1062978718233223343),(1096,1916958),(1097,1040432130981970062),(1098,69823804402924402805981206),(1103,15503745190),(1110,138553498763357),(1121,12550840474),(1122,4243188036150669828125),(1123,1135043453391888414),(1127,846779546028187787),(1128,5030592243527460782342438541246496),(1133,11878801440),(1136,35738087587869),(1141,63225878470678),(1144,103915594293390),(1147,15436726319),(1154,15705161775),(1157,7084401006900703273116),(1167,106115020226720),(1181,136905573990569),(1187,869290946961080462),(1188,414381198463688735),(1191,134702725243050),(1192,56219330774680893146193975),(1194,15436562490),(1195,563003285842771994),(1199,614088083216596963906486075542),(1209,563003285842886688),(1212,4612231007314452414493),(1214,136355079921832),(1215,414381199000559647),(1216,1008911882129981473),(1217,119303521927200),(1221,71032915207958055708082318),(1228,1121523315976298665),(1230,563003285842821152),(1235,47832447205407),(1248,9187523502575880781906),(1251,819754099772031030),(1256,35738087579677),(1265,102816485294234),(1276,8633778846318163386395),(1281,1139544860908806325),(1288,1022419930287661190),(1293,8633913992245639692430),(1304,69823804974949733793915014),(1305,15436529718),(1317,837768498281513018),(1320,1040445325121503367),(1324,842259452384034928),(1327,1058442131310518414),(1328,396364601467789343),(1329,123158188392481),(1336,98967590600734),(1350,102816283992218),(1351,67706930290402990635401249),(1362,1058470171138973835),(1369,1139539913509036205),(1370,842269349196808334),(1371,1040445325188653191),(1372,1058442131310518411),(1373,1008908581582118970),(1378,1058470170803527855),(1384,1058448729051619497),(1391,1058448728514699406),(1397,139104060145757),(1417,1103511113872875695),(1418,436899197539835933),(1428,1058470170803470504),(1435,1135036313881641130),(1442,70729835225346106966786186),(1448,977344347165614102),(1449,124806650757288),(1454,914334090999971996),(1457,138553901154417),(1458,1843374),(1459,8264983604474263158880),(1474,1135036313881682090),(1478,8671010152272834715817),(1480,544988887400505376),(1484,1053941280395296874),(1485,846779546028318867),(1492,1843247),(1495,1008905284121591904),(1498,1008919579114192929),(1499,517961789863288863),(1510,5111721881337825933207185560600721),(1511,15033229408),(1512,15705309280),(1522,9150625516330419536014),(1524,914281307998478367),(1540,932341341542989959),(1552,842269349196734606),(1554,824254950418817166),(1558,4243161012903638130719),(1564,74959156637157203684622366),(1570,1687599),(1581,1687726),(1590,963870381855465495),(1592,98967590600816),(1593,4243192539750297198647),(1594,8375339773454902059063),(1595,1135035756072149085),(1603,126457663193152),(1618,123155772473377),(1638,9150625516330956480680),(1639,1884366),(1643,138553901826172),(1644,126455918198952),(1645,128658296766492),(1650,128657893761120),(1651,15705358542),(1653,15436873824),(1654,1117015867252408409),(1656,9150593984536695742522),(1658,136354877866097),(1661,37783175050993312379396127),(1665,126453636219014),(1671,508960090112925728),(1672,8634085138372831223839),(1673,1035933474257379361),(1676,4543794599349140874029354768793736),(1691,4612194984015327404091),(1698,123158187950113),(1700,1053965470992777249),(1709,1022423230030520473),(1713,8264843959344669614112)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082778 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x1400783150cf9 0x230c55a83ca800b 0x5e145841c801f 0x6644498c250416) (w 0xd3a013c071000a 0x14009801907b6 0x4c6788d0e809f 0x16c016804d00aa)) (q (w 0x5c449402d800a 0x1a242ae81b5078e 0x6640168241109a 0x1c8a00bc00500b6) (w 0xc43a68cf1185a 0x314045402d8026 0x1c3c2698740809b 0x1cbc25d897308fa))) (q (q (w 0x73c0258447009a 0xc4002805b005a 0xb600980c3002e 0x13639180c5010d) (w 0xf3a028c08b0559 0x14402acced088e 0xc4016871f0476 0x5e0618013002e)) (q (w 0x2d4c1e285e5014d 0xa2c14a82f9001a 0x3332016c199000a 0x16c016824107ea) (w 0xfdc44a4051800a 0x146406280578472 0x31d400981a710d2 0x4c0d388690a32)))) (q (q (q (w 0x1c94687873a80bf 0x2162c987ce80cf 0x167c3e980878eca 0x69c02f8067018a) (w 0x30c00b80510026 0x14016805a802f 0x17c2cf402d97a2 0x1402d80ed0e9e)) (q (w 0x1ecc39880c50f8a 0x1d9c0168bd10026 0x1200bc0c3002e 0xa7c002402d8532) (w 0x133c27c89c080a3 0x8341e2850a80bf 0x90a033c1c5040e 0x17c045cab3170a))) (q (q (w 0x14452581c500ce 0x4c018874d07ee 0x17e002843f054e 0x322049c3c511e1) (w 0x73c0a282550f6e 0x95202fc05f0133 0x1cbc0a284bb0e1e 0x31401c40a7839e)) (q (w 0xc402f804d014e 0x38201cc013005a 0x1d3a026c2550126 0x5c01680390132) (w 0xe6002805b0186 0xf1423a88f115d5 0x71429f852f070a 0x17c247874080bf))))) (q (q (q (q (w 0x1cbc1fb8051138e 0xa9c009802d0062 0x133c44a4093800a 0x8e406283f70ae6) (w 0xc45db80928133 0x1cc2049c013005a 0xe404987c50132 0x30c00b802d0062)) (q (w 0xe6009800500b6 0x31dc17689f908ed 0x2e640e084f704aa 0x4c01883f700a2) (w 0x29e073814c8127 0xbb4052809f1a31 0x1c45cd8a8d0082 0x230c007861718e2))) (q (q (w 0x24c2a480a707ca 0x2664374851d0b12 0xc41fb80390482 0x16c0618017005a) (w 0x3145a88013000a 0xb401880390e3e 0xe42968013002e 0x14b2007c03917a2)) (q (w 0xc438f823b00ae 0x3c02bc2410026 0x3e00b802d0072 0x5e35a8d0f0d95) (w 0x1b0400986bd088e 0xe600786cf001e 0xa9c0a2804d14e1 0x1acc14c81fb106e)))) (q (q (q (w 0x136002805b000a 0x29c402f80a90439 0x1afc1fb82a700a2 0x1402d80130d7a) (w 0x3c01c804d0562 0x3e00788910186 0x30c0388a8f00f9 0x4ec002805b05b2)) (q (w 0x8aa01cc00f14c6 0x30c0138d450132 0x1402d80391302 0x3c531801302c6) (w 0x260411c88948073 0x8ac1fb80c509fe 0x15245da80271a8a 0xe46a482410aa6))) (q (q (w 0x4c0b1800500b6 0x2f9201cc00f14c6 0x8e463984cf07a6 0x85c4c080270456) (w 0x1402d80710d6a 0xe406186bf14c6 0x9e009800f02c6 0x8ac0098c7302c5)) (q (w 0xf2a026c005005a 0x1342678999053e 0x1c435f8a5f004e 0x85c4c08a630186) (w 0x1402d80390d6a 0x3e01c8891001e 0x9e009804f0061 0x8e431b84f30ae5)))))) (q (q (q (q (q (w 0x33ec1fb88030e82 0xa540024039801e 0x13e0e2808a809b 0x13459483c50795) (w 0x33b202fc0050516 0x1cca03ec44719ea 0x5c2cf86c7018a 0x1464058401780fa)) (q (w 0x9c00980170eca 0x30c027805f154a 0x1402d800f0592 0xe40ea8a32802f) (w 0x9c1fb805f01e2 0xb240618aa5009e 0xe6002805b001e 0x160c49d829f14e1))) (q (q (w 0xe435882390ae2 0x13c01383f700be 0x3c16480c3154a 0x1ff201cc00500b6) (w 0xe421f8167185a 0x17c552802712aa 0x3c16480c3009e 0xf5c00b800500b6)) (q (w 0x5e0078ceb001e 0x280c1f380330209 0x253c175823500b2 0xf141dd817d13c6) (w 0x2b1405783310486 0x13c02f8017039e 0xb24002805b0186 0x5e0078629001e)))) (q (q (q (w 0x3c689854b029d 0x3e0078ceb002e 0x11ac18783b90999 0x5e000802b000a) (w 0x21f2013c111001d 0x664449845d0be6 0x14c00d81d10046 0x12bc0018213188a)) (q (w 0x3b40414023801e 0x12bc622801b0ede 0x3c18a873b018a 0x28c2011c023004e) (w 0xae25780130006 0x3c25780230f4d 0x8e00784af199e 0x14c55c804d10f9))) (q (q (w 0x12bc0cc821303c6 0x3c0018023062a 0xe00784af18b6 0x904482802b0035) (w 0x333c00784af0006 0x15ea001c00f095e 0x5c01b89510016 0xec0f1876f0242)) (q (w 0xc5425780010f22 0xc08e811b004e 0x3a005c00f0046 0x2c3d340179752) (w 0x3c25780170036 0x1d4c07880648017 0x335c643801b0282 0x2c16488f719ce))))) (q (q (q (q (w 0x47400784af0002 0x12bc2f180230006 0x3c2578871001e 0x4c46280308007) (w 0x2e001814b0e62 0x1a2c14d80f902a1 0x52c00287230016 0xfc2ba400b8006)) (q (w 0x3e41508a4a801f 0x2c04c800f0536 0x52c01883f7000a 0xf22005c0130006) (w 0x8b45ae898b037e 0x2e346ad837105c2 0x26c19881cf03b2 0xc0028013005e))) (q (q (w 0x4c63688ea801f 0xc0a5872f0e9a 0x4c259800f0016 0x3e400880068017) (w 0x141508561194a 0x3e14d8004800f 0x211402940118006 0x81c18c802103ea)) (q (w 0x1dc0e28221128e 0x55415084af0022 0x2c0018213000a 0x52c02b85888017) (w 0x1692008c00b0006 0x4c0a5803107ee 0xbc456852d0006 0x130a00bc0130006)))) (q (q (q (w 0xc0a582e30382 0x5e00b83708037 0xa6c17283910985 0xc0a58005002e) (w 0x644112855c802f 0x12cc008801b002e 0xc00582410026 0x5e03f808e8023)) (q (w 0x2e00586f90021 0x140058b6500b5 0xf1429986288017 0x217c0de8189041a) (w 0x255451982390572 0xc0a58031007e 0x1402d800b0592 0x3362008c0130966))) (q (q (w 0x4414d80f90542 0x1402d800b0006 0xbc19886288023 0x44002805b0592) (w 0x4600980030016 0x44257800b199d 0x1acc46286848017 0xc436086bf02fe)) (q (w 0x2c00980030296 0x1b02008c00500b6 0x16c0058003002e 0x25e43674017800a) (w 0x5fc34284550da2 0x2c0a580310d82 0xbc158800500b6 0x5c00980030022))))))) (q (q (q (q (q (q (w 0x1415288c68023 0x44000800b0006 0x1afc00982dc8003 0x2c001814b0d62) (w 0xa8405c40178002 0xa6c2b882370872 0xfdc00080170d66 0x12bc0aa86bf0d76)) (q (w 0x52c018800b0022 0x600280130006 0x1d6a001c28b0009 0x4c002849f053e) (w 0x4600988d08017 0x3143538447012d 0x64000801113a2 0x274434c40118026))) (q (q (w 0x444e8869a802f 0x2c14f8011802e 0x403480050006 0x645c8875a8017) (w 0x162200bc74f0026 0x4c55d8017063e 0x5e002805b0002 0x6435185930d4d)) (q (w 0x6e00080690026 0x6a010c7f30bd5 0xa400b8d6311c2 0x1414c800100d2) (w 0x4424f875a802f 0x403480130023 0x40604017802e 0x8e11e86a28037)))) (q (q (q (w 0xf8404e801b13a2 0x16c0058017006a 0x1a40148013000a 0x4c25340178002) (w 0x1a7c2a586a28037 0x111c0238020804f 0xadc1b4839907e6 0x12f423b8b151292)) (q (w 0xb440098019090a 0xfc013883b07ae 0xb41da801b19d6 0x1a400b80110037) (w 0x4600980010052 0x6f466d82d10761 0x1402d81ab01aa 0x14bc4568be88043))) (q (q (w 0x10740f88629080a 0xf5c4aa80211216 0x2c008803507c2 0xa400980170036) (w 0x257a005c00100d2 0x1cc0bb824d018e 0xf84033823f1436 0x227c00180010026)) (q (w 0x46002805b0332 0x1414c8005052a 0x20415d8310802f 0x143c1048d0300e2) (w 0x65c0e2800111b6 0x1402d862900ce 0xc009804d07c2 0x14ac0008029002e))))) (q (q (q (q (w 0x5e0008029002e 0x1d6c67885930199 0x4c00c874f0e86 0x205a00dc001002e) (w 0x1bea010c0010a2a 0x5e44bf81c7080e 0x45c55286e907e2 0x4c02a844703f2)) (q (w 0xae002805b0002 0xbf40e9810908cd 0x82016c00107ba 0x64015810b0b26) (w 0x8600084a90026 0x843ba833f0ee5 0x860098019005a 0x1d9c425802d0fc9))) (q (q (w 0x6d42ae40218042 0x13c1f0819108de 0xae000801303f2 0x152440485930ed9) (w 0x16c01580550216 0x40098019000a 0xac67240338042 0x6c01080330fbe)) (q (w 0x2c00b800500b6 0x1f4a00dc0010052 0x6c3b287c5010a 0x200200dc0130032) (w 0x42c295854b0b26 0x4c00c800100fa 0x6c67580170036 0xd94204801e8037)))) (q (q (q (w 0x10b453084bf1722 0x1d343e985191096 0x1f1c3e2872f18da 0x4c00c801b0eca) (w 0x6e00b800b01fe 0xf8200fc00100f5 0x401a801f0182 0x131a00fc9550026)) (q (w 0x13f42a182850386 0x1dba010c001000a 0xb4c16a8133017e 0x3ec1b484410732) (w 0x120c4ce897312ae 0x3c42d68001020e 0x845e8852d0067 0x16c02883e10056))) (q (q (w 0x12a40098019000a 0x5c00d801f006a 0xde00080290016 0x412384950159) (w 0xee1f187248073 0x2524059848316c5 0x83c28583850076 0x3c4000803301aa)) (q (w 0xf411180d48067 0xee002805b17a2 0xe401d803307ad 0x7c01b805107c2) (w 0x2c00b801b006a 0x4c00c800500b6 0xf7a005c0010052 0x5e04884d70086)))))) (q (q (q (q (q (w 0x18452f850f0416 0x4400183e1070e 0xa402d806f184a 0x24000818d0236) (w 0x140098a6306ba 0x5641378bcc8023 0x99c59b8aa501be 0x40fc81170dd2)) (q (w 0x1405a818100b6 0x2f4688401b805a 0x63408d80290036 0x6e0058a630002) (w 0xe1c10581910555 0x298c1ae805b0036 0x2c00880050026 0x2f3c097852a8023))) (q (q (w 0x4600580110a6a 0x18c3b3847d1a6d 0x60c00a82c10a62 0x8403088f10a1e) (w 0xe1c1f08d11156e 0xa402d80510056 0xd74004818d0236 0x3c4002801314c6)) (q (w 0xd400589811a8a 0x68a00ac0010022 0x18452f850f002e 0xe1c1f0820b00da) (w 0x4401a801500a2 0x634531800906ba 0x16c009800b0236 0x260008029000a)))) (q (q (q (w 0x26004800108bd 0x2c54296400b801e 0x64007c02300aa 0x2c0158bd10026) (w 0x1402d80010052 0x3e415083e08023 0x4c0058011002b 0x24002805b0002)) (q (w 0x247c4a382888023 0x1c150822906ba 0x1402d80130236 0x1f458a8026800f) (w 0x4400c83d70026 0x540088ceb0026 0x16c00080130016 0x30e2005c009000a))) (q (q (w 0x2c36086bf02fe 0x4c00c800500b6 0x241528009000e 0x3e41f04007800a) (w 0x400280130536 0x31c03984d88013 0x1241ad800d0702 0x664001822f0496)) (q (w 0xe00080050026 0x4c018800f08bd 0x1c01480030862 0x2e002805b0002) (w 0x16c009835d0049 0x3c018400d800a 0x1c00184310026 0x117c002805b0002))))) (q (q (q (q (w 0x25f45a2851a801f 0xd5c03a819b0a0a 0xba40ad88cf008a 0xc21884ed02fa) (w 0x294402240118002 0x56c1f081c105da 0x4427680010026 0xd5c0d6818e802b)) (q (w 0xea40468086802f 0x345318017028e 0x4400a8191113e 0xc018800b0862) (w 0x16c00080130052 0xa7c006c007000a 0x7408a4011800a 0x401a80db048e))) (q (q (w 0x2a3412782c2802b 0x40c685c1048a 0x34427c89830382 0x704528818d0656) (w 0xa401a801307c2 0x4400a88ad0002 0x34002805b0532 0x3bc27d4017800e)) (q (w 0x1400980d90176 0x11e409a40198002 0x16fc04a401b8002 0x6c0af80410032) (w 0x401a83e10382 0x4c003800500b6 0x641ae8c208033 0x70452880170a3a)))) (q (q (q (w 0x4c014801107c2 0x14003805b0532 0x46000800d006a 0x188c0eb8483096d) (w 0x11452c88550f36 0xac4014843114a2 0x70414c80150746 0x16c1768b9b072e)) (q (w 0x4402883e1000a 0x3401a8013000e 0xd3c141400d8002 0x7bc055806b01ee) (w 0x6e426b8b130e2a 0x4002818103ba 0x10043db84d68023 0x7040008013045e))) (q (q (w 0x7b45cd80f6802f 0x5c14183af019e 0x400983e10382 0x2b4426b40198022) (w 0x6e0008013045e 0xc1c05585cf03dd 0x5d40dd82151106 0x2b7c03a83c5045a)) (q (w 0x419584d7039e 0x6c141817b0022 0x3f431440118032 0x40148011003b) (w 0x34003800500b6 0x400c8028803f 0x66003800500b6 0x7740dc82e90a45)))))))) (q (q (q (q (w 0x195c05040218002 0x9142eb84bf0976 0x7c17682c30002 0xc40e0804b088e) (w 0x16c003800d002e 0x22400e8013000a 0x83c1d182ed1736 0x5c1d781f10446)) (q (w 0x4c1f081c10052 0x1c006801f0042 0x8e000800500b6 0xc422f89a708d1) (w 0x70417682c3046e 0xf8400b8023002a 0xa400f80210026 0x1402d800d0002))) (q (q (w 0x28440dd4015800e 0xcac26b8adf00ea 0x6c141801d0047 0x3400f8029002a) (w 0x1402d8001000e 0x4c02e83e0801b 0x10c45e840158002 0x1c002805b0006)) (q (w 0xe0008029001a 0x4400ec0fd04b1 0xa4003800500b6 0x4600680030002) (w 0x1cc40c482370225 0xbb400b8c090586 0x545d78b670382 0x1ecc36080010052)))) (q (q (q (w 0x16c00380210026 0x8c00e4015800a 0x4400a801b0506 0x16c00080290006) (w 0xe0068007000a 0x428481cb0015 0x102a005c003000e 0x400281d9054a)) (q (w 0x3a006c013005e 0x3400583e1006a 0x4014800500b6 0x2e00980070006) (w 0x22006c0010145 0x2f42004c0050542 0xc004800d0016 0x1e002805b000e))) (w 0x2400382a10031 0x1e4002805b0006 0x2 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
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
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h79 h92 h95 h109 h120 h123 h125 h128 h143
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u59 := (R u63 (R u55 Z3241 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3432 u206 206)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2082778 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4156,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1156,(R Z2111 u109 109),Z3635⟩,⟨Z383,(R u92 Z1370 92),Z2331,Z3938⟩,⟨Z701,Z1547,(R (R Z2642 u119 119) u123 123),Z4017⟩,⟨(R u82 Z910 82),(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z126 65),Z1210,(R u98 Z2161 98),Z3823⟩,⟨(R u65 Z441 65),(R u92 Z1437 92),Z2375,Z3956⟩,⟨Z780,(R u34 (R u1 Z1668 1) 34),(R u55 Z2716 55),Z4033⟩,⟨Z966,(R u98 Z1932 98),Z3004,Z4105⟩⟩,⟨⟨(R Z190 u66 66),Z1265,Z2224,Z3905⟩,⟨Z519,(R Z1494 u95 95),(R u111 Z2462 111),(R Z3972 u79 79)⟩,⟨Z796,(R u98 (R Z1745 u66 66) 98),Z2789,Z4049⟩,⟨Z1051,(R u111 Z1995 111),(R (R Z3118 u123 123) u128 128),Z4122⟩⟩,⟨⟨Z287,(R u18 Z1305 18),Z2261,Z3922⟩,⟨(R u92 Z594 92),Z1527,(R u34 (R u18 Z2560 18) 34),Z3995⟩,⟨(R Z828 u79 79),Z1798,(R u55 Z2863 55),Z4067⟩,⟨(R u18 Z1087 18),Z2046,Z3324,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4160,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1179 u95 95) u119 119),(R u34 Z2122 34),Z3642⟩,⟨Z399,(R u92 Z1421 92),Z2339,Z3943⟩,⟨Z715,Z1606,Z2647,Z4021⟩,⟨Z917,Z1866,Z2977,Z4091⟩⟩,⟨⟨(R u65 Z130 65),Z1216,(R (R (R Z2191 u47 47) u59 59) u171 171),Z3849⟩,⟨(R u65 Z449 65),(R u92 Z1441 92),(R Z2379 u109 109),Z3960⟩,⟨Z784,(R u98 (R u65 Z1694 65) 98),Z2745,Z4037⟩,⟨(R u18 Z982 18),(R u98 Z1942 98),Z3016,(R Z4110 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z1273,Z2230,Z3909⟩,⟨Z546,(R (R Z1499 u95 95) u125 125),(R u111 Z2468 111),(R Z3976 u79 79)⟩,⟨Z816,Z1764,(R u63 (R u55 Z2808 55) 63),Z4053⟩,⟨Z1058,(R Z2007 u119 119),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z4126 u109 109)⟩⟩,⟨⟨Z329,(R u82 Z1322 82),Z2267,Z3926⟩,⟨Z621,Z1532,(R u98 (R u82 Z2586 82) 98),Z3999⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1810 34),Z2912,Z4072⟩,⟨(R u82 Z1108 82),(R Z2060 u120 120),Z3417,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4164 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1190,(R u34 Z2137 34),Z3690⟩,⟨Z403,(R u92 Z1426 92),Z2354,Z3947⟩,⟨Z720,(R (R (R (R Z1631 u28 28) u31 31) u64 64) u160 160),Z2681,Z4025⟩,⟨Z950,Z1888,Z2991,(R Z4096 u120 120)⟩⟩,⟨⟨(R Z164 u2 2),(R Z1232 u120 120),(R u111 Z2197 111),Z3895⟩,⟨(R Z484 u2 2),Z1447,(R u127 (R u111 Z2425 111) 127),(R Z3964 u79 79)⟩,⟨Z788,(R u98 Z1731 98),(R Z2751 u125 125),Z4041⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),(R (R (R (R Z3093 u28 28) u59 59) u64 64) u188 188),(R Z4114 u109 109)⟩⟩,⟨⟨(R u65 Z232 65),Z1282,Z2242,(R Z3914 u120 120)⟩,⟨(R Z559 u79 79),Z1503,Z2499,(R Z3980 u79 79)⟩,⟨Z820,Z1780,(R u63 (R u55 Z2817 55) 63),Z4058⟩,⟨Z1065,Z2025,Z3222,(R Z4130 u109 109)⟩⟩,⟨⟨Z336,(R u92 (R u82 Z1329 82) 92),Z2271,(R Z3930 u109 109)⟩,⟨Z634,Z1536,Z2604,Z4008⟩,⟨(R u18 Z894 18),(R u98 Z1826 98),(R (R (R Z2935 u59 59) u61 61) u185 185),Z4076⟩,⟨(R u82 Z1115 82),Z2064,Z3496,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z1199,(R u98 Z2152 98),Z3773⟩,⟨(R u1 Z415 1),(R u92 Z1430 92),Z2369,(R Z3951 u109 109)⟩,⟨Z725,(R (R Z1656 u95 95) u128 128),(R Z2696 u120 120),Z4029⟩,⟨Z961,(R u34 Z1906 34),Z2997,Z4101⟩⟩,⟨⟨Z184,Z1248,Z2211,Z3900⟩,⟨(R Z509 u66 66),(R (R (R Z1473 u31 31) u61 61) u157 157),(R (R (R Z2456 u47 47) u64 64) u176 176),(R Z3968 u79 79)⟩,⟨Z792,(R u98 Z1737 98),Z2767,Z4045⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u55 Z1970 55),(R (R (R Z3097 u28 28) u64 64) u188 188),Z4118⟩⟩,⟨⟨(R u65 Z239 65),Z1287,Z2256,Z3918⟩,⟨(R Z564 u79 79),Z1510,Z2538,Z3988⟩,⟨(R Z824 u79 79),Z1792,(R u63 (R u55 Z2824 55) 63),Z4062⟩,⟨Z1074,Z2031,(R (R Z3226 u125 125) u128 128),Z4134⟩⟩,⟨⟨(R Z350 u79 79),(R (R (R (R Z1364 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2300 u47 47) u61 61) u173 173),Z3934⟩,⟨(R (R Z667 u79 79) u109 109),Z1541,Z2624,Z4012⟩,⟨(R u82 Z903 82),(R u98 Z1837 98),Z2958,Z4080⟩,⟨Z1126,Z2077,Z3561,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4157,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1158,(R Z2112 u109 109),Z3637⟩,⟨Z386,(R u92 Z1375 92),Z2332,Z3939⟩,⟨Z704,Z1548,(R Z2643 u119 119),Z4018⟩,⟨(R u82 Z912 82),Z1850,Z2965,Z4085⟩⟩,⟨⟨(R u65 Z127 65),Z1211,(R u98 Z2163 98),Z3824⟩,⟨(R u65 Z443 65),(R u92 Z1438 92),(R Z2376 u109 109),(R Z3957 u120 120)⟩,⟨Z781,(R u34 (R u1 Z1669 1) 34),Z2732,Z4034⟩,⟨Z967,(R u98 Z1936 98),Z3010,Z4107⟩⟩,⟨⟨(R Z191 u66 66),Z1267,Z2227,Z3906⟩,⟨Z522,(R (R Z1495 u95 95) u125 125),(R u111 Z2463 111),(R Z3973 u79 79)⟩,⟨Z797,Z1746,Z2799,Z4050⟩,⟨Z1052,Z1997,Z3177,Z4123⟩⟩,⟨⟨Z288,(R u18 Z1306 18),Z2262,Z3923⟩,⟨(R u92 Z611 92),Z1528,(R u34 (R u18 Z2561 18) 34),Z3996⟩,⟨(R u18 (R u1 Z836 1) 18),Z1799,(R u55 Z2865 55),Z4068⟩,⟨(R u18 Z1094 18),Z2052,Z3328,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4161,(R u65 Z28 65),(R u65 Z28 65)⟩,(R (R Z1180 u95 95) u119 119),(R u34 Z2125 34),Z3661⟩,⟨Z400,(R u92 Z1423 92),Z2341,Z3944⟩,⟨Z717,(R (R (R (R Z1628 u28 28) u31 31) u64 64) u160 160),Z2652,Z4022⟩,⟨Z935,Z1867,Z2978,Z4092⟩⟩,⟨⟨Z139,Z1222,(R (R (R Z2193 u47 47) u59 59) u171 171),Z3854⟩,⟨(R u65 Z450 65),(R u92 Z1442 92),(R Z2380 u109 109),(R Z3961 u79 79)⟩,⟨Z785,(R u98 (R u65 Z1695 65) 98),(R (R Z2747 u119 119) u125 125),Z4038⟩,⟨(R u18 Z983 18),(R u98 Z1943 98),Z3017,Z4111⟩⟩,⟨⟨(R u65 Z225 65),Z1274,Z2232,Z3911⟩,⟨Z548,Z1500,(R u111 Z2470 111),(R (R Z3977 u79 79) u120 120)⟩,⟨Z817,Z1769,(R u63 (R u55 Z2811 55) 63),Z4054⟩,⟨Z1059,Z2011,(R (R (R Z3201 u61 61) u64 64) u190 190),(R Z4127 u109 109)⟩⟩,⟨⟨Z330,(R u82 Z1323 82),Z2268,Z3927⟩,⟨Z622,Z1533,(R u98 (R u82 Z2587 82) 98),Z4000⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1811 34),Z2922,Z4073⟩,⟨(R u82 Z1109 82),(R Z2061 u120 120),Z3489,(R Z4145 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4165,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1191,(R u98 Z2145 98),Z3745⟩,⟨Z404,(R u92 Z1427 92),Z2355,Z3948⟩,⟨Z721,(R u92 Z1643 92),Z2682,Z4026⟩,⟨Z951,Z1894,Z2992,Z4098⟩⟩,⟨⟨Z172,(R Z1233 u120 120),(R u111 Z2201 111),Z3896⟩,⟨Z486,Z1453,(R u111 (R (R Z2430 u79 79) u109 109) 111),(R Z3965 u79 79)⟩,⟨Z789,(R u98 Z1732 98),(R (R Z2752 u119 119) u125 125),Z4042⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1950 98),(R (R (R (R Z3094 u28 28) u59 59) u64 64) u188 188),Z4115⟩⟩,⟨⟨(R u65 Z233 65),Z1283,Z2252,Z3915⟩,⟨(R Z560 u79 79),Z1504,Z2511,Z3982⟩,⟨Z821,Z1781,(R u63 (R u55 Z2820 55) 63),Z4059⟩,⟨Z1069,Z2026,Z3223,(R Z4131 u109 109)⟩⟩,⟨⟨Z342,(R u82 Z1332 82),Z2275,Z3931⟩,⟨Z650,Z1538,(R u55 Z2606 55),(R Z4009 u120 120)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1827 98),(R (R (R Z2938 u59 59) u61 61) u185 185),Z4077⟩,⟨(R u82 Z1119 82),Z2065,Z3524,Z4149⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1200,(R u98 Z2154 98),Z3794⟩,⟨(R u1 Z426 1),(R u92 Z1432 92),Z2370,Z3952⟩,⟨Z777,Z1659,(R Z2699 u120 120),(R Z4030 u120 120)⟩,⟨Z962,(R u34 Z1910 34),Z2998,Z4102⟩⟩,⟨⟨Z185,Z1259,(R u111 Z2214 111),Z3901⟩,⟨(R Z510 u66 66),Z1478,(R (R (R Z2458 u47 47) u64 64) u176 176),(R Z3969 u79 79)⟩,⟨Z793,(R u98 Z1739 98),Z2776,(R Z4046 u120 120)⟩,⟨(R u82 Z1012 82),(R u111 Z1986 111),Z3111,Z4119⟩⟩,⟨⟨Z244,(R u18 Z1293 18),Z2257,(R Z3919 u79 79)⟩,⟨Z565,Z1513,Z2539,Z3991⟩,⟨(R Z825 u79 79),Z1794,(R u63 (R u55 Z2826 55) 63),Z4063⟩,⟨Z1075,Z2034,(R (R Z3227 u125 125) u128 128),Z4135⟩⟩,⟨⟨(R Z351 u79 79),(R (R (R (R Z1366 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2302 u47 47) u61 61) u173 173),Z3935⟩,⟨(R (R Z668 u79 79) u109 109),Z1542,Z2630,Z4014⟩,⟨(R u82 Z906 82),(R u98 Z1838 98),(R (R Z2959 u123 123) u125 125),Z4081⟩,⟨Z1129,Z2093,Z3613,Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4158 u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1161,(R Z2116 u109 109),Z3639⟩,⟨Z392,Z1381,Z2333,(R Z3940 u79 79)⟩,⟨Z706,Z1551,(R (R Z2645 u119 119) u123 123),Z4019⟩,⟨(R u82 Z914 82),Z1852,Z2966,Z4086⟩⟩,⟨⟨(R u65 Z128 65),Z1213,Z2166,Z3847⟩,⟨(R u65 Z446 65),(R u92 Z1439 92),(R Z2377 u109 109),Z3958⟩,⟨Z782,(R u98 (R u65 Z1689 65) 98),Z2733,Z4035⟩,⟨Z970,(R u98 Z1937 98),Z3013,Z4108⟩⟩,⟨⟨(R u1 Z212 1),Z1268,Z2228,Z3907⟩,⟨Z531,(R (R Z1496 u95 95) u125 125),(R u111 Z2465 111),(R Z3974 u79 79)⟩,⟨Z814,Z1751,(R Z2802 u120 120),Z4051⟩,⟨Z1053,(R u111 Z1999 111),(R (R (R Z3198 u61 61) u64 64) u190 190),(R Z4124 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),(R u92 (R u82 Z1316 82) 92),Z2265,Z3924⟩,⟨Z613,Z1529,(R u98 (R u82 Z2577 82) 98),(R Z3997 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1800 34),(R u55 Z2866 55),(R Z4069 u109 109)⟩,⟨(R u82 Z1103 82),Z2055,Z3355,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4162 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R Z1181 u95 95) u119 119),(R u34 Z2126 34),Z3663⟩,⟨Z401,(R u92 Z1424 92),Z2343,Z3945⟩,⟨Z718,(R (R (R (R Z1629 u28 28) u31 31) u64 64) u160 160),Z2664,Z4023⟩,⟨Z948,Z1875,Z2989,Z4094⟩⟩,⟨⟨Z158,Z1225,(R (R (R Z2195 u47 47) u59 59) u171 171),Z3866⟩,⟨(R u65 Z452 65),(R u92 Z1444 92),(R u127 (R u111 Z2414 111) 127),(R Z3962 u79 79)⟩,⟨Z786,(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z4039⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z3071,Z4112⟩⟩,⟨⟨(R u65 Z227 65),Z1277,Z2233,Z3912⟩,⟨Z554,Z1501,(R Z2487 u128 128),(R Z3978 u79 79)⟩,⟨Z818,Z1778,(R u63 (R u55 Z2814 55) 63),(R Z4055 u109 109)⟩,⟨Z1063,Z2019,Z3220,(R Z4128 u109 109)⟩⟩,⟨⟨Z332,(R u92 (R u82 Z1325 82) 92),Z2269,Z3928⟩,⟨Z628,Z1534,Z2594,Z4005⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1812 34),(R (R (R Z2933 u59 59) u61 61) u185 185),Z4074⟩,⟨(R u82 Z1113 82),(R Z2062 u120 120),Z3493,(R Z4146 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4166,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1192,(R u98 Z2148 98),Z3756⟩,⟨Z405,(R u92 Z1428 92),Z2367,Z3949⟩,⟨Z722,(R u92 Z1644 92),Z2683,Z4027⟩,⟨Z952,(R Z1900 u109 109),Z2994,Z4099⟩⟩,⟨⟨Z176,(R Z1234 u120 120),(R u111 Z2207 111),(R Z3897 u79 79)⟩,⟨Z497,(R (R (R Z1470 u31 31) u61 61) u157 157),Z2435,(R Z3966 u79 79)⟩,⟨Z790,(R u98 Z1735 98),Z2753,Z4043⟩,⟨(R u82 Z1009 82),Z1958,(R (R (R Z3095 u28 28) u59 59) u188 188),Z4116⟩⟩,⟨⟨(R u65 Z237 65),Z1285,Z2253,Z3916⟩,⟨(R Z561 u79 79),Z1507,Z2525,Z3984⟩,⟨Z822,Z1789,(R u63 (R u55 Z2821 55) 63),Z4060⟩,⟨Z1070,Z2028,(R (R Z3224 u125 125) u128 128),(R Z4132 u109 109)⟩⟩,⟨⟨Z345,Z1341,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3932⟩,⟨Z652,Z1539,(R u55 Z2613 55),(R Z4010 u120 120)⟩,⟨(R u82 Z901 82),(R u98 Z1828 98),Z2947,Z4078⟩,⟨(R u82 Z1120 82),Z2070,Z3546,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1202,(R u98 Z2157 98),Z3816⟩,⟨(R u65 Z437 65),(R u92 Z1433 92),Z2371,Z3954⟩,⟨Z778,(R u34 (R u1 Z1663 1) 34),Z2700,Z4031⟩,⟨Z963,(R u34 Z1916 34),Z3001,Z4103⟩⟩,⟨⟨Z186,Z1260,(R Z2220 u123 123),Z3902⟩,⟨Z512,Z1481,(R (R (R Z2459 u47 47) u64 64) u176 176),(R Z3970 u79 79)⟩,⟨Z794,(R u98 Z1740 98),Z2787,Z4047⟩,⟨Z1023,Z1988,(R u92 Z3112 92),(R Z4120 u120 120)⟩⟩,⟨⟨Z275,(R u18 Z1296 18),Z2258,Z3920⟩,⟨(R (R Z588 u28 28) u140 140),Z1515,(R u34 (R u18 Z2551 18) 34),Z3992⟩,⟨(R Z826 u79 79),Z1795,(R u55 Z2829 55),Z4065⟩,⟨Z1076,Z2041,(R Z3229 u128 128),Z4136⟩⟩,⟨⟨(R Z352 u79 79),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2329,(R Z3936 u120 120)⟩,⟨(R (R Z670 u79 79) u109 109),Z1545,Z2636,Z4015⟩,⟨(R u82 Z907 82),(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z4082⟩,⟨(R u55 Z1133 55),Z2100,Z3632,(R Z4154 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4159,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R Z1177 u95 95) u119 119),(R u34 Z2119 34),Z3641⟩,⟨Z395,(R (R Z1393 u95 95) u123 123),Z2337,Z3942⟩,⟨Z713,Z1552,(R (R Z2646 u119 119) u123 123),Z4020⟩,⟨(R u82 (R Z916 u66 66) 82),Z1854,Z2971,Z4090⟩⟩,⟨⟨(R u65 Z129 65),Z1214,Z2170,Z3848⟩,⟨(R u65 Z447 65),(R u92 Z1440 92),(R Z2378 u109 109),Z3959⟩,⟨Z783,(R u98 (R u65 Z1692 65) 98),Z2736,Z4036⟩,⟨(R u18 Z971 18),(R u98 Z1938 98),Z3015,Z4109⟩⟩,⟨⟨(R u1 Z213 1),Z1271,Z2229,(R Z3908 u109 109)⟩,⟨Z541,(R (R Z1497 u95 95) u125 125),(R u111 Z2466 111),(R Z3975 u79 79)⟩,⟨Z815,Z1763,(R Z2805 u120 120),Z4052⟩,⟨Z1057,(R u111 Z2002 111),(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z4125 u109 109)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1319 82),Z2266,Z3925⟩,⟨Z618,Z1530,(R u98 (R u82 Z2583 82) 98),(R Z3998 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1802 34),(R u55 Z2869 55),Z4070⟩,⟨(R u82 Z1107 82),(R Z2058 u120 120),Z3412,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4163 u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1182,(R u34 Z2131 34),Z3665⟩,⟨Z402,(R u92 Z1425 92),Z2345,Z3946⟩,⟨Z719,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2670,(R Z4024 u109 109)⟩,⟨Z949,Z1881,Z2990,(R Z4095 u120 120)⟩⟩,⟨⟨Z159,(R Z1230 u120 120),(R (R (R Z2196 u47 47) u59 59) u171 171),Z3868⟩,⟨Z455,(R u92 Z1446 92),(R u127 (R u111 Z2416 111) 127),(R Z3963 u79 79)⟩,⟨Z787,(R u98 Z1730 98),(R (R Z2750 u119 119) u125 125),(R Z4040 u109 109)⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1948 98),(R (R (R Z3092 u59 59) u64 64) u188 188),Z4113⟩⟩,⟨⟨(R u65 Z231 65),Z1280,Z2236,Z3913⟩,⟨Z558,Z1502,Z2488,(R Z3979 u79 79)⟩,⟨Z819,Z1779,(R u63 (R u55 Z2815 55) 63),Z4056⟩,⟨Z1064,Z2020,Z3221,(R (R Z4129 u109 109) u120 120)⟩⟩,⟨⟨Z333,(R u92 (R u82 Z1328 82) 92),Z2270,Z3929⟩,⟨Z633,Z1535,(R u55 Z2600 55),Z4006⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1815 34),(R (R (R Z2934 u59 59) u61 61) u185 185),(R Z4075 u120 120)⟩,⟨(R u82 Z1114 82),(R Z2063 u120 120),Z3495,Z4147⟩⟩⟩,⟨⟨⟨⟨Z88,Z4167,Z88,Z88⟩,Z1197,(R u98 Z2151 98),Z3769⟩,⟨Z406,(R u92 Z1429 92),Z2368,Z3950⟩,⟨Z723,(R u92 Z1649 92),Z2693,Z4028⟩,⟨Z960,(R Z1903 u109 109),Z2995,Z4100⟩⟩,⟨⟨Z177,Z1235,(R u111 Z2209 111),Z3899⟩,⟨Z498,(R (R (R Z1471 u31 31) u61 61) u157 157),Z2448,(R Z3967 u79 79)⟩,⟨Z791,(R u98 Z1736 98),Z2755,Z4044⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u55 Z1961 55),(R (R (R (R Z3096 u28 28) u59 59) u64 64) u188 188),Z4117⟩⟩,⟨⟨(R u65 Z238 65),Z1286,Z2255,Z3917⟩,⟨(R Z563 u79 79),Z1509,Z2537,Z3986⟩,⟨Z823,Z1791,(R u63 (R u55 Z2823 55) 63),(R Z4061 u120 120)⟩,⟨Z1072,Z2029,(R (R Z3225 u125 125) u128 128),Z4133⟩⟩,⟨⟨(R Z348 u79 79),(R (R (R (R Z1363 u28 28) u31 31) u59 59) u155 155),(R (R (R Z2299 u47 47) u61 61) u173 173),Z3933⟩,⟨(R (R Z666 u79 79) u109 109),Z1540,Z2623,Z4011⟩,⟨(R u82 Z902 82),(R u98 Z1836 98),Z2948,Z4079⟩,⟨(R u82 Z1121 82),Z2076,Z3559,Z4151⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1205,(R u98 Z2160 98),Z3820⟩,⟨(R u65 Z440 65),(R u92 Z1436 92),Z2374,Z3955⟩,⟨Z779,(R u34 (R u1 Z1666 1) 34),(R u55 Z2703 55),Z4032⟩,⟨Z964,(R u34 Z1917 34),Z3003,(R Z4104 u109 109)⟩⟩,⟨⟨Z187,Z1262,Z2223,Z3903⟩,⟨Z518,Z1490,(R (R (R Z2460 u47 47) u64 64) u176 176),(R (R Z3971 u79 79) u109 109)⟩,⟨Z795,(R u98 Z1742 98),Z2788,Z4048⟩,⟨Z1046,(R u111 Z1989 111),(R u92 Z3113 92),Z4121⟩⟩,⟨⟨Z276,(R u18 Z1297 18),Z2259,Z3921⟩,⟨(R (R Z590 u28 28) u140 140),Z1516,(R u34 (R u18 Z2557 18) 34),Z3994⟩,⟨(R Z827 u79 79),Z1796,(R u55 Z2862 55),Z4066⟩,⟨(R u18 Z1083 18),Z2044,Z3317,(R Z4137 u120 120)⟩⟩,⟨⟨Z382,(R u92 Z1369 92),Z2330,Z3937⟩,⟨Z671,Z1546,(R (R Z2641 u119 119) u123 123),Z4016⟩,⟨(R u82 Z909 82),(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),(R Z4083 u109 109)⟩,⟨(R u55 Z1136 55),Z2106,Z3633,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
