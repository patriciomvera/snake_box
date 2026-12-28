import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2576214 : Store4 := (node (node (node (node (node (lf 155655) (lf 131403519221903) (lf 1540279456911474710) (lf 3522863)) (node (lf 29139004497941) (lf 1515577) (lf 1810589) (lf 3449251)) (node (lf 10671579275) (lf 12685107357) (lf 136904835915945) (lf 15033720928)) (node (lf 1482925) (lf 12175328511995280900106) (lf 16443416757) (lf 13825065027))) (node (node (lf 10134610055) (lf 864788446912544936) (lf 66526426882073) (lf 3522881)) (node (lf 47832447049751) (lf 106115288719529) (lf 14967038111) (lf 117657945423896)) (node (lf 8117414155484147122316) (lf 106115288670369) (lf 16175177933) (lf 113261375242286)) (node (lf 127005338427527) (lf 113813078204559) (lf 136904768684216) (lf 16644595832))) (node (node (lf 13624270987) (lf 6863008549520194945170) (lf 123709622395033) (lf 3277139)) (node (lf 118209782210711) (lf 9150418326558640242840) (lf 958565) (lf 10469851164)) (node (lf 999887088878043278) (lf 1679555) (lf 132507124990184) (lf 12214640694)) (node (lf 58827026571307) (lf 794701) (lf 3162371) (lf 133055269191766))) (node (node (lf 927837190347636870) (lf 16443154581) (lf 14161633435) (lf 3506535)) (node (lf 972878684850667668) (lf 103366643761306) (lf 131407143526599) (lf 10604068894)) (node (lf 1008911880453062808) (lf 118210990497927) (lf 134156727894194) (lf 12483117114)) (node (lf 11879686285) (lf 5704933397) (lf 3522841) (lf 16644874360)))) (node (node (node (lf 1335431) (lf 792729753094504590) (lf 122610110881943) (lf 3424567)) (node (lf 954848893111279762) (lf 35737953558553) (lf 123709890863261) (lf 3416479)) (node (lf 6862900449933387776138) (lf 12684992669) (lf 132506789159081) (lf 1335402)) (node (lf 1368103) (lf 13893197963) (lf 1693419988130267224) (lf 15033172035))) (node (node (lf 13355901063) (lf 1080969475564863656) (lf 136903762043093) (lf 3260741)) (node (lf 118207768879251) (lf 136901614297257) (lf 123710025212065) (lf 10201415704)) (node (lf 157232243359766) (lf 106115221553312) (lf 16175194343) (lf 126455514972206)) (node (lf 8486322021408760414342) (lf 1071978770998051014) (lf 876603) (lf 15369617486))) (node (node (lf 112711552835723) (lf 7852171315) (lf 8265118743802991411352) (lf 3490135)) (node (lf 7896026205551489900690) (lf 4094124083) (lf 2007269) (lf 95668115193886)) (node (lf 106113677910173) (lf 1876169) (lf 132506990739632) (lf 131953610063926)) (node (lf 102815948431499) (lf 63227757748243) (lf 3326211) (lf 15033253984))) (node (node (lf 1812127763) (lf 1396146674501828630) (lf 120960373571738) (lf 3342697)) (node (lf 17044376608787) (lf 35738222026805) (lf 1071984270166999206) (lf 11678277678)) (node (lf 1368227) (lf 127007486173319) (lf 2007157) (lf 12885450816)) (node (lf 8707709976289488486540) (lf 14564368595) (lf 3473695) (lf 136354877866086)))) (node (node (node (lf 1597579) (lf 1071952929991475342) (lf 8191327264458147414166) (lf 3211577)) (node (lf 30238650343447) (lf 35737953542169) (lf 1843423) (lf 10939990040)) (node (lf 51131384569877) (lf 175926223011896) (lf 8855486620552901755048) (lf 16241680498)) (node (lf 100617059377319) (lf 14832738507) (lf 1693419987324829752) (lf 15436636262))) (node (node (lf 1138699) (lf 102816619602099) (lf 123709622509721) (lf 3342663)) (node (lf 100615582834823) (lf 136901614280857) (lf 1013431976714764448) (lf 86871887822876)) (node (lf 88521357615247) (lf 680003) (lf 16040911023) (lf 136351119769646)) (node (lf 11879653543) (lf 1071978770998018190) (lf 15906611389) (lf 133054732320846))) (node (node (lf 96217938911371) (lf 12685058227) (lf 9150593986187708924056) (lf 3375457)) (node (lf 1253401) (lf 3959775259) (lf 1612345848116297766) (lf 10603749406)) (node (lf 123708011454623) (lf 1630279) (lf 7852679219) (lf 12482797626)) (node (lf 837764100167843978) (lf 16309199059) (lf 3514795) (lf 15436914790))) (node (node (lf 10403094675) (lf 101717107957911) (lf 53332555702301) (lf 3482023)) (node (lf 10671595675) (lf 11658617006051033448476) (lf 1908841) (lf 12483584058)) (node (lf 434211) (lf 8486430125394151096454) (lf 13724904574675183108148) (lf 123158187999296)) (node (lf 20267261994) (lf 16443449557) (lf 3195173) (lf 133057014022256)))) (node (node (node (lf 1105927) (lf 132503030849705) (lf 1777753) (lf 3408193)) (node (lf 47830836371475) (lf 94300641405253634983526424) (lf 1827031) (lf 105563317338136)) (node (lf 103914386186389) (lf 175926223011896) (lf 7181459531) (lf 102266258800686)) (node (lf 127005875314855) (lf 1062970472097464460) (lf 136904835801273) (lf 16107724912))) (node (node (lf 11476770955) (lf 102816619585683) (lf 136904298930389) (lf 3457359)) (node (lf 118208171532435) (lf 136901614182553) (lf 1859683) (lf 113260167282716)) (node (lf 122606352326799) (lf 1728707) (lf 202317723697256) (lf 13087719478)) (node (lf 15637815465) (lf 7584096335) (lf 15839494332) (lf 15369683030))) (node (node (lf 113810124955783) (lf 12416622741) (lf 14832787611) (lf 3539297)) (node (lf 119307817394325) (lf 102816351084699) (lf 128108608643271) (lf 123155906297886)) (node (lf 123708011454617) (lf 118211393167559) (lf 134706483716275) (lf 123157785346106)) (node (lf 11879686315) (lf 133605092909203) (lf 3178773) (lf 16108003440))) (node (node (lf 14161207443) (lf 101167352135846) (lf 1843421) (lf 3342709)) (node (lf 12550643867) (lf 12953559227) (lf 136905372803303) (lf 13825064995)) (node (lf 1482915) (lf 15638012103) (lf 16443662549) (lf 12885770304)) (node (lf 97318524510351) (lf 16443416725) (lf 3359023) (lf 97318524510351))))) (node (node (node (node (lf 9518817198302440800262) (lf 96218744414351) (lf 1540279456911376406) (lf 3277107)) (node (lf 46731190542357) (lf 35737953558581) (lf 15101305045) (lf 3539321)) (node (lf 12550660251) (lf 12953559221) (lf 128108608430249) (lf 1876131)) (node (lf 1876141) (lf 13893214411) (lf 9150688575524852891828) (lf 13826023502))) (node (node (lf 11208351879) (lf 1080961229026328744) (lf 66526963769429) (lf 3547567)) (node (lf 47832446984199) (lf 106115288719513) (lf 14966972575) (lf 123155503644696)) (node (lf 1302559) (lf 106115490054320) (lf 16175177901) (lf 117659421818926)) (node (lf 127005875298439) (lf 131405532717199) (lf 1121530463204868280) (lf 117661569302606))) (node (node (lf 11476885643) (lf 8929043885775664726162) (lf 136904298930329) (lf 3359063)) (node (lf 118209782145159) (lf 9150449853405433495704) (lf 1876195) (lf 131951865233436)) (node (lf 999887088878010510) (lf 1745091) (lf 1085498367919587504) (lf 15369420854)) (node (lf 58827831894059) (lf 925793) (lf 3187075) (lf 136353804124246))) (node (node (lf 927837191354310794) (lf 9002857885867424759956) (lf 122060556353738) (lf 3539303)) (node (lf 972878685320454294) (lf 846779546229620890) (lf 131407143526567) (lf 131951999451166)) (node (lf 319523) (lf 127007083520135) (lf 134156727763122) (lf 131953878499386)) (node (lf 15906250925) (lf 7852499029) (lf 3391773) (lf 15435907174)))) (node (node (node (lf 1597575) (lf 1071953480082866342) (lf 119311441649815) (lf 3473719)) (node (lf 954862087250813074) (lf 66524816023607) (lf 15101304989) (lf 3383707)) (node (lf 1286173) (lf 7084401006900703232156) (lf 136904835670185) (lf 16107044899)) (node (lf 30239724216359) (lf 927853687049044106) (lf 1693419988130267192) (lf 15033983072))) (node (node (lf 13356032135) (lf 1466419) (lf 119311441764505) (lf 3293509)) (node (lf 87421443301511) (lf 136901614297241) (lf 123710025179297) (lf 131951596797976)) (node (lf 19193389082) (lf 1597507) (lf 16175194319) (lf 11677810734)) (node (lf 3825541159) (lf 999912930287337614) (lf 16443613405) (lf 126457662455886))) (node (node (lf 94568470126730) (lf 4094107701) (lf 9150593986187843240088) (lf 3539287)) (node (lf 7896026202252887867526) (lf 4094124075) (lf 1892455) (lf 100066161770526)) (node (lf 123705863954589) (lf 1745101) (lf 1990771) (lf 133053121708086)) (node (lf 102816082649227) (lf 12470512450370236071954) (lf 3350935) (lf 131956428636256))) (node (node (lf 5570224147) (lf 1396146674501730326) (lf 122059885199514) (lf 3285391)) (node (lf 17044376608779) (lf 35738222026781) (lf 1044962122311188646) (lf 12214255651)) (node (lf 1400995) (lf 127008023044231) (lf 66528306159701) (lf 13087801408)) (node (lf 1433647) (lf 14832804051) (lf 3490079) (lf 16107044970)))) (node (node (node (lf 1335443) (lf 106114751783085) (lf 999917878962176150) (lf 3277117)) (node (lf 47830836387863) (lf 35737953443865) (lf 15101321431) (lf 95667712540696)) (node (lf 1279055281468424212) (lf 175926223011896) (lf 9150634525732254580904) (lf 16643981347)) (node (lf 96218610196615) (lf 15906480331) (lf 136905641238745) (lf 868419))) (node (node (lf 2885902347) (lf 133602945179827) (lf 136903762043081) (lf 3342667)) (node (lf 118207768879239) (lf 106115288604825) (lf 123709958095008) (lf 100066027552796)) (node (lf 122606352326811) (lf 811075) (lf 16040714415) (lf 102266795671606)) (node (lf 12416524455) (lf 8781650092016033906830) (lf 16376496348) (lf 136353267253326))) (node (node (lf 113810124955787) (lf 12148170901) (lf 14967087315) (lf 3440993)) (node (lf 10330573028832560988180) (lf 103916399648939) (lf 1612345848116068390) (lf 13087522846)) (node (lf 106113677893785) (lf 56630687948871) (lf 64329148424243) (lf 13087752250)) (node (lf 837765199679471754) (lf 14295916691) (lf 3547567) (lf 868453))) (node (node (lf 12013707411) (lf 101717107859607) (lf 1567303803253391388) (lf 3539313)) (node (lf 10537361555) (lf 106115557187765) (lf 66528037642343) (lf 12885426211)) (node (lf 10773348927599370633250) (lf 8486466154191170060422) (lf 16712114419) (lf 12885729344)) (node (lf 20267261990) (lf 14564368533) (lf 3260709) (lf 136355548954736)))) (node (node (node (lf 581639) (lf 132504104607919) (lf 53332287348821) (lf 3440961)) (node (lf 47832446984211) (lf 106115288719541) (lf 1827023) (lf 10201096216)) (node (lf 121508719763613) (lf 106115557171377) (lf 7181459499) (lf 105564793733166)) (node (lf 127004935774343) (lf 1695823) (lf 136905574121688) (lf 16241279043))) (node (node (lf 13624254603) (lf 133603213631667) (lf 123709622493337) (lf 3490127)) (node (lf 118209782145171) (lf 7084382990303170461848) (lf 1035953273856082082) (lf 117658213859356)) (node (lf 87421577519247) (lf 1859779) (lf 132507192107241) (lf 113261912113206)) (node (lf 15637881001) (lf 794703) (lf 134156258083004) (lf 126458199326806))) (node (node (lf 113811198697607) (lf 16443187381) (lf 14832722075) (lf 3359079)) (node (lf 119309428072601) (lf 846779546229620890) (lf 128108608643239) (lf 10604027934)) (node (lf 864779649745649816) (lf 127007486189767) (lf 134706483585203) (lf 12483076154)) (node (lf 12684992683) (lf 16309182611) (lf 3326229) (lf 16241279077))) (node (node (lf 12013756563) (lf 101167352135830) (lf 15101304989) (lf 3252619)) (node (lf 102815008776339) (lf 12685107381) (lf 132506789404873) (lf 13825761358)) (node (lf 1417385) (lf 15638143177) (lf 16443662517) (lf 131954281152576)) (node (lf 131403519221931) (lf 1761367) (lf 3440943) (lf 131403519221931))))) (node (node (node (node (lf 1138823) (lf 131403384971431) (lf 1540278906820018198) (lf 3326259)) (node (lf 10182981059645284720658) (lf 66524279136309) (lf 123709890928797) (lf 3187075)) (node (lf 12550627475) (lf 12953559213) (lf 136905372803273) (lf 15436374118)) (node (lf 1876149) (lf 113813212455051) (lf 2039929) (lf 14362001475))) (node (node (lf 13355835527) (lf 1080969475564880044) (lf 66526963769369) (lf 3178821)) (node (lf 87421443301523) (lf 136902151184567) (lf 1843297) (lf 15369175064)) (node (lf 157232243359766) (lf 106115490054304) (lf 15906480301) (lf 123156980039726)) (node (lf 6715398561535624495238) (lf 122609439662223) (lf 942187) (lf 123159127523406))) (node (node (lf 13624369291) (lf 8929061900174174208146) (lf 136903761928345) (lf 3424599)) (node (lf 6715326495144419672198) (lf 9150449853405299277976) (lf 1908965) (lf 136349911810076)) (node (lf 999886538786652302) (lf 1679561) (lf 132507124990128) (lf 126456051843126)) (node (lf 58827026554891) (lf 1728595) (lf 3195139) (lf 15369764960))) (node (node (lf 927837191354310790) (lf 1499191) (lf 122060556353690) (lf 3211625)) (node (lf 972878685320454292) (lf 102816283967642) (lf 131407143297191) (lf 133051511095326)) (node (lf 352291) (lf 127008023109831) (lf 1099011914909499570) (lf 133053390143546)) (node (lf 15906349229) (lf 6241820693) (lf 3359007) (lf 131956831289446)))) (node (node (node (lf 1204363) (lf 1071953480082866318) (lf 118211661586583) (lf 3506487)) (node (lf 954862087519248530) (lf 66524279136297) (lf 14832803997) (lf 85772107743256)) (node (lf 33537051025429) (lf 1581121) (lf 9150666052579048063176) (lf 16107462768)) (node (lf 30239724199943) (lf 1679437) (lf 1693419988130136120) (lf 1876163))) (node (node (lf 891803995751956615) (lf 63225878470707) (lf 123709622509769) (lf 3342661)) (node (lf 100615985504407) (lf 106115288703129) (lf 123709890961569) (lf 133051108442136)) (node (lf 19193389078) (lf 581699) (lf 16175194287) (lf 131953073193006)) (node (lf 466985) (lf 1071970524325265550) (lf 16443613373) (lf 13825294414))) (node (node (lf 112160656171146) (lf 7852171285) (lf 9150562459341049888920) (lf 3244381)) (node (lf 7896026205551489900678) (lf 4094124059) (lf 57731273252903) (lf 102265185058846)) (node (lf 106113677910169) (lf 1876181) (lf 7852679267) (lf 136351656640566)) (node (lf 837765199746654370) (lf 14430150867) (lf 3449251) (lf 133055940280416))) (node (node (lf 5570453523) (lf 1396146124410372118) (lf 1810525) (lf 3375473)) (node (lf 32437673631771) (lf 35738221977629) (lf 1071984270166769830) (lf 12215148598)) (node (lf 1466531) (lf 8486466157489772093634) (lf 66528306159669) (lf 113262583201856)) (node (lf 166029410254886) (lf 16443416787) (lf 3522847) (lf 16241279082)))) (node (node (node (lf 1597587) (lf 132503030849709) (lf 999917878962077846) (lf 3350935)) (node (lf 47832447000599) (lf 66524816023593) (lf 15101321423) (lf 100065759117336)) (node (lf 103914654638235) (lf 21475369020) (lf 9150666052578913616040) (lf 16644333688)) (node (lf 127005338443943) (lf 13758980237) (lf 136905641238713) (lf 1597546))) (node (node (lf 5033517067) (lf 102816485367955) (lf 119311441666201) (lf 3359055)) (node (lf 118209782161559) (lf 136902151184553) (lf 123709958062240) (lf 102265050841116)) (node (lf 88521357582479) (lf 1630403) (lf 1080995317645164718) (lf 105565330604086)) (node (lf 15637749927) (lf 6510207053) (lf 16376496316) (lf 123159664394326))) (node (node (lf 113811198697611) (lf 16443154611) (lf 14967087259) (lf 3490145)) (node (lf 101715631349911) (lf 103916399648923) (lf 1612345298024710182) (lf 113260301500446)) (node (lf 123705863938201) (lf 47834057990151) (lf 7718199347) (lf 113262180548666)) (node (lf 1417261) (lf 16309215443) (lf 3383707) (lf 1876074))) (node (node (lf 10403111059) (lf 100617327796375) (lf 15101305045) (lf 3277173)) (node (lf 102814874558603) (lf 106115557187757) (lf 13282160193960349040680) (lf 12886237248)) (node (lf 1384611) (lf 8486466157489704943750) (lf 136905641320661) (lf 15369502784)) (node (lf 166029410254886) (lf 16443482325) (lf 3309861) (lf 136355683172466)))) (node (node (node (lf 2617434119) (lf 132504104607917) (lf 66526963769431) (lf 3473729)) (node (lf 30238650327047) (lf 101717107974297) (lf 1826975) (lf 13087473688)) (node (lf 121508719730837) (lf 106115557171361) (lf 7181262891) (lf 11677491246)) (node (lf 100617059360903) (lf 183623744045126) (lf 136905574121656) (lf 16241942642))) (node (node (lf 10403045515) (lf 133602945163411) (lf 136903762026649) (lf 3539279)) (node (lf 100615985488007) (lf 9150449853405433594024) (lf 1089996469384528034) (lf 123155772080156)) (node (lf 8191075032088930599054) (lf 1459221260487196738) (lf 132507192107185) (lf 117659958689846)) (node (lf 1044936280432255142) (lf 925775) (lf 1958111) (lf 14362165334))) (node (node (lf 113811198828687) (lf 12685058197) (lf 14967005387) (lf 3424615)) (node (lf 828750302635278484) (lf 103366643826858) (lf 131407277777095) (lf 15369224222)) (node (lf 1008894837821505688) (lf 113812943986823) (lf 133605898215603) (lf 15369453626)) (node (lf 15906218155) (lf 8929188018558074372242) (lf 3424537) (lf 16242221170))) (node (node (lf 14161240211) (lf 101167352037526) (lf 1810645) (lf 3375481)) (node (lf 10671579283) (lf 103916399599773) (lf 132506789404841) (lf 14362001443)) (node (lf 1482921) (lf 127557845983430) (lf 16712114389) (lf 133053792796736)) (node (lf 97318524477583) (lf 48934106488855) (lf 3457327) (lf 97318524477583))))) (node (node (node (node (lf 1204359) (lf 131403384971407) (lf 119311441748119) (lf 3359031)) (node (lf 10182981059645553156114) (lf 35737953558569) (lf 15101305037) (lf 3219847)) (node (lf 12550627467) (lf 12953559197) (lf 136905372803241) (lf 868387)) (node (lf 1026919682631073954) (lf 13758980235) (lf 66527500640313) (lf 14362894422))) (node (node (lf 11208417415) (lf 1080969475564880040) (lf 123709622509781) (lf 3227973)) (node (lf 100615582834835) (lf 101717107875993) (lf 193520556802136) (lf 126454038577176)) (node (lf 157232243359766) (lf 106115489988768) (lf 1080994217999302828) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 131405532684431) (lf 942139) (lf 13825253454))) (node (node (lf 13624500363) (lf 3557187605) (lf 9150593986187843240136) (lf 3473751)) (node (lf 7895918115861830975622) (lf 1531963) (lf 1941733) (lf 10940039198)) (node (lf 88521357631641) (lf 1745097) (lf 132507124957360) (lf 12214681654)) (node (lf 102816082665643) (lf 63227757764691) (lf 3293443) (lf 126458870415456))) (node (node (lf 3422724115) (lf 1396146674501828646) (lf 122060556288154) (lf 3309929)) (node (lf 1269787) (lf 1548349) (lf 1071984270166999238) (lf 136350046027806)) (node (lf 417827) (lf 118211393151111) (lf 133605831098546) (lf 136351925076026)) (node (lf 15906218125) (lf 7852433429) (lf 3440927) (lf 133056342933606)))) (node (node (node (lf 1335435) (lf 1071953480082833550) (lf 999917878962176198) (lf 3522871)) (node (lf 1237015) (lf 66524279136281) (lf 14832738461) (lf 86871619387416)) (node (lf 51129237069845) (lf 175926223011896) (lf 9150666052579048063144) (lf 16241279011)) (node (lf 56628540203047) (lf 761933) (lf 13872496542763149099064) (lf 15435874371))) (node (node (lf 145138219417606) (lf 92487031319405306755432466) (lf 136904298930391) (lf 3162439)) (node (lf 118208171548823) (lf 136902151184565) (lf 123709958095064) (lf 136349643374616)) (node (lf 88521357615255) (lf 614467) (lf 16040911055) (lf 133052584837166)) (node (lf 7046897705) (lf 1071978770998050958) (lf 16443482301) (lf 131955220676686))) (node (node (lf 112161729912970) (lf 12416622771) (lf 9150593986187843141784) (lf 3318163)) (node (lf 7896026205551422750854) (lf 3959840795) (lf 1612345848116297798) (lf 105563719991326)) (node (lf 123705863954585) (lf 1026937276964864194) (lf 7852679251) (lf 105565599039546)) (node (lf 783720904639398026) (lf 133605092925651) (lf 3482023) (lf 136354475212896))) (node (node (lf 10134659219) (lf 101717107957927) (lf 53332555767837) (lf 3457393)) (node (lf 102815008792731) (lf 35738221912093) (lf 1071983720075411622) (lf 12482723875)) (node (lf 1859747) (lf 7896134315035445444742) (lf 66528305913909) (lf 117660629778496)) (node (lf 166029410254886) (lf 14832836821) (lf 3178789) (lf 16643981418)))) (node (node (node (lf 873787397950750854) (lf 106114751783081) (lf 999917328870719638) (lf 3375425)) (node (lf 30238650327059) (lf 66524816023577) (lf 15101321375) (lf 102264782405656)) (node (lf 121506840682651) (lf 21475369016) (lf 7315742763) (lf 100067235512366)) (node (lf 100616656707719) (lf 15906611405) (lf 136905641107641) (lf 16107044931))) (node (node (lf 9597722763) (lf 133603213615283) (lf 136903762043033) (lf 3440975)) (node (lf 100615985488019) (lf 136902151184537) (lf 123709823844512) (lf 105563585773596)) (node (lf 122606352326807) (lf 1663171) (lf 1974385) (lf 12214362166)) (node (lf 12416589993) (lf 7583948877) (lf 16376365244) (lf 14362124374))) (node (node (lf 96217938911367) (lf 12685090997) (lf 14832787659) (lf 3514795)) (node (lf 119307817394327) (lf 103916399583387) (lf 131407277777123) (lf 117658348077086)) (node (lf 123708011454621) (lf 12027736546106338197510) (lf 134706483716307) (lf 117660227125306)) (node (lf 4094009387) (lf 14430134419) (lf 3211529) (lf 16107044965))) (node (node (lf 12013723795) (lf 828762948696850582) (lf 15101305037) (lf 3309941)) (node (lf 10537361547) (lf 106115557187741) (lf 13282196222757368004648) (lf 1597603)) (node (lf 1417379) (lf 14564270279) (lf 136905641320629) (lf 126456722931776)) (node (lf 97318524510375) (lf 14832803989) (lf 3326245) (lf 97318524510375)))) (node (node (node (lf 4764917767) (lf 132504104607913) (lf 53332287348761) (lf 3506497)) (node (lf 47830836371463) (lf 136901614297269) (lf 14967038159) (lf 113259898847256)) (node (lf 8117414157133615939724) (lf 106115557105825) (lf 1941613) (lf 13087653934)) (node (lf 127005875364007) (lf 131405532717255) (lf 136905573990584) (lf 16643981379))) (node (node (lf 11476787339) (lf 133603213598867) (lf 136904298930377) (lf 3162451)) (node (lf 118208171532423) (lf 9150449853405433594008) (lf 860261) (lf 126454307012636)) (node (lf 999887088878043286) (lf 1646787) (lf 132507057856689) (lf 123157516910646)) (node (lf 1400875) (lf 7584096333) (lf 1949918) (lf 131955757547606))) (node (node (lf 927828394254614662) (lf 16443220149) (lf 14967005339) (lf 3457383)) (node (lf 972865490711134356) (lf 103366643826842) (lf 131407277777063) (lf 126454441230366)) (node (lf 1008911880453079196) (lf 127008023060679) (lf 134156727894226) (lf 126456320278586)) (node (lf 12685025453) (lf 6241820755) (lf 3490073) (lf 16643981413))) (node (node (lf 14161436819) (lf 100617260679318) (lf 1810637) (lf 3424633)) (node (lf 102815008776331) (lf 12685107373) (lf 136904835915977) (lf 14362632278)) (node (lf 1876137) (lf 1663051) (lf 16712114357) (lf 136352327729216)) (node (lf 131403519221927) (lf 1540279456911474758) (lf 3506479) (lf 131403519221927))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196a3fbc3b90f65 0x1a2c2f2465b8d16 0x4a43fdc6170ff3 0x17ee34085fa8ffb) (w 0x1f3a3ffc03f075d 0x185a400c7c709e6 0x1fec18a48038d16 0x18862e98620900b)) (q (w 0x20263318807862e 0x17ac18b85d10c3d 0x203607382de9017 0x186c407c6810cfd) (w 0x204e18b858b1023 0x17e240ac435069d 0x1fe433e48178d16 0x194a40dc12d1033))) (q (q (w 0x162240ec67f0d02 0x1fe4328481f89e6 0x19f2411c12d1043 0x19fc2c648258d16) (w 0x1a2c32848278b9a 0x20ae32d867c9053 0x20b6279881f099e 0xc5a417c3c30dc5)) (q (w 0x19fc2e688318c36 0x1a0430d48338b1a 0x197e2e7865e906b 0x181a41bc8030bf1) (w 0xa0413d4825904a 0x20ee0da85149073 0xeba41ec3c30fd5 0xe24233883f807a)))) (q (q (q (w 0x17b62e985ec9083 0xb82421c18f03dd 0x7c40738845837e 0x17542f285f90256) (w 0x17e640b866c8bcb 0xb72423c0230761 0x19c42f448498476 0xf0c3b1484b8bfa)) (q (w 0x213e0c781f2909b 0x1052428c08f04f5 0x89c0f448538166 0x61c01f8055006e) (w 0x70c0f84855801e 0x5b411f801690af 0x216e060814490b3 0x4aa42ec28b04cd))) (q (q (w 0xb9c406485f9096 0x2186048812c901b 0x16d2431c24f0481 0x1dc2432c1db03ba) (w 0x1244259486788f2 0x21ae0cf84e890d3 0x158a436c4370b41 0x1fec096486f8ae6)) (q (w 0x61a439c31510e3 0x110425a4875855a 0x1e1c37f801690ef 0x21ee15380dc90f3) (w 0x187c32ac6570ca9 0x18e6338863890fb 0x1f8415b84430b45 0xca2338c4c50992))))) (q (q (q (q (w 0x195c31d487f843e 0x17362e686088c77 0x1bd63b586f5002d 0x1c06380878b002d) (w 0x1bc63a986f1002d 0x17dc19e85cb0c59 0xd3c24384b28ea7 0x12d4440c4410876)) (q (w 0xd3a442c4951107 0xc9a241c4870906 0x221e18285b903c6 0x119a43ac2b310e9) (w 0x2052444c47f0706 0xf54207442b8856 0x222e23c8868902b 0x7cc2fec5cf0bf9))) (q (q (w 0xc2c2da488d8c3a 0x60c0c284c70992 0x1db4299871a911f 0x4400a81089123) (w 0xd3c38180169127 0xcdc19c84628e07 0x225e3458606912b 0x185a44cc8110b19)) (q (w 0x1744306489b912e 0x227e2f5826b113b 0x228626384c90b65 0x1912451c4790965) (w 0x229e2f388a58d02 0x1a2c32148a98806 0x179a456c67d1157 0x227413648af8b9a)))) (q (q (q (w 0x1bb400b48b18bd6 0x174c30046ed8e72 0xc1410983268ba7 0x1cf414587c28c03) (w 0x67c13f48b38ede 0x22de23f834e916b 0x1cfc39e841d0e99 0x17462e885ea9173)) (q (w 0x190a2f5c4370b3d 0xa2c3e748039006 0x17c245dc73f0ee2 0x18460b986110d0e) (w 0x49a45ec213030d 0x1bfc0c348bf9152 0x189419e46ff8f72 0x5ac0b682dc9183))) (q (q (w 0x131c26485b49187 0x21d64618875118b 0x172e0b985cb0bed 0x100a2fbc03d0421) (w 0x29409f46438c86 0x15cc2cf48c381f6 0x232624985be918f 0x22f2465c10705c1)) (q (w 0x76416e48bd842e 0x1582466c2f50646 0x234626188cf8992 0xb72469c2f905bd) (w 0xc5246ac2df0086 0x40c0a248d790fa 0x1c940e5870091b3 0x5a40b6827e91b7)))))) (q (q (q (q (q (w 0xcd419c841691bb 0x174251814491bf 0x238e29985be91c3 0x1582472c21b0645) (w 0x223418a48e78ae6 0x23ae24a85be91d3 0x49231ac68b0c69 0x120c25748ed915e)) (q (w 0xec2477c5a10a0a 0x15cc2cd48f186b2 0x23d624184b291e7 0x13b247bc6390bd1) (w 0x191a47cc19509fa 0x17ec30448fb8cbe 0x61a2fdc26b03e6 0x167c2d0825f0372))) (q (q (w 0x874193460983be 0x5b413c48fd860a 0x19c430488ff82d2 0xc9419485850886) (w 0x232304c2a302b2 0x47612e83f7023a 0x9e212ec33506e5 0x22a4096467184a2)) (q (w 0x476037811c9203 0x23fc0cf86711179 0x22f61c484628ce3 0x23fe0cf853109d9) (w 0x13ba481c19f0421 0x134a482c3350676 0x202c096490789e6 0xa6630882989213)))) (q (q (q (w 0x16f40e585f705c1 0x1ba438f80168bef 0x237c46e80168c23 0x1e0c37d80168dd3) (w 0x2376129808c8df7 0x242e26184c90abd 0x24360f9884b0259 0x1afa0d3c169034d)) (q (w 0x1afe3af86df01da 0x243e179823105b9 0x244626284c90b39 0x244e053823904f5) (w 0x19ba48ac37b0a8d 0xda41d845cf8b9e 0xb0c0be82be8cdf 0x5ec0c082c0857f))) (q (q (w 0x245e44683168587 0x175448cc617062d 0x17e62fc85389237 0x151a48ec0f902b9) (w 0x16c1d8491f8376 0x4fa491c3671243 0xd9c0164925828e 0xcd419b83a8924f)) (q (w 0x24ae21584109253 0x1efa496c3cd069d 0x15143f5492f8786 0xa41d849318786) (w 0x93c12b82de9267 0x24de30b8312926b 0xb7c17281db039d 0x24ee34285c09273))))) (q (q (q (q (w 0x24f60b980030bde 0x162a0e2c1c1038a 0x10942c6493f89e2 0x250e17382de9283) (w 0x2320e1c1c303e9 0xa2c3bc494587e6 0x20dc18a49478fde 0x1704001494983e2)) (q (w 0x20942c845c18b86 0x175449b45c384d6 0x246c30345d58c0e 0xc4a49bc2691237) (w 0xb7c30b894b85ce 0x253e08d8160929b 0x2546144828b0d5d 0x254e38b828b0e35))) (q (q (w 0x21124aac10308c9 0xa3c2c6484585ce 0x2506147894092af 0x1f2a4acc18f09a9) (w 0xa2c18b495b877a 0x257e1e187ae92bb 0x38a4b0c4f30b21 0xb9c2db49638856)) (q (w 0xf0c35549658ad2 0x25a614586ce92cf 0x1e824b5c44501c1 0x22da4b6c76b0516) (w 0x25be23188b788fa 0x7c24b8c95f0f49 0xd641d445f98bf2 0x25d61f8858292e7)))) (q (q (q (w 0xc4c4bbc89b04d1 0x23b6476826892f3 0x11924bdc2550b6d 0x77c106497d820a) (w 0x6c4106497f83b6 0x16cc12f85829303 0xfb41ee49838b72 0x261e1508322930b)) (q (w 0x2626173851f0b71 0xc4a4c5c4fb0a81 0x40c1724835906a 0x263e1e187f0931b) (w 0x11aa4c8c3f50b71 0x18fa4c9c3370672 0x2656312863f8d0a 0x133a4cbc5690b19))) (q (q (w 0x254351499989e2 0x16402e86109337 0x267e4a582de933b 0xb9449cc16b1271) (w 0x268e17c85b69343 0x1dfa4d2c3e9095d 0xe8c2df49a7851e 0xd64213834e9353)) (q (w 0x10524d5c4170826 0x12ba4d6c42d06b2 0x1dea4d7c3e907d6 0xf5423549b1877a) (w 0x1976340865c9367 0x12ba4dac533075d 0x11dc1a749b788ee 0x9c01584169373))))))) (q (q (q (q (q (q (w 0x26f61f7834e9377 0x26fe011802b0755 0x12ba4e0c0fd0289 0x6e428949c388ae) (w 0xd3a4e2c5410a8a 0x16fa213c427085a 0xd9c20b49c78a56 0x272e0a584b29393)) (q (w 0xb124e6c43f069d 0xe4423249cf82f6 0x274e210858c93a3 0x896113817b0449) (w 0x12ba113c22b05c9 0x6dc15d49d5884e 0x276612782ba93af 0x166c2cf81bb0a21))) (q (q (w 0x27762b4858a93b7 0x7c24efc52b0751 0x6cc0d349e18bfa 0x279613f89e384f6) (w 0x1a4634e8691002d 0x279e1948257064d 0x27a60be81810446 0xcf4001893b0c49)) (q (w 0x90412883248c4b 0x14c425d493b90c6 0x5d60ba801693d7 0xc9c19281b70581) (w 0x27be25c856093db 0x27c614084f10b39 0xb824f9c23b05c9 0x1d4c0b949f585ea)))) (q (q (q (w 0x27de1f885b28ea7 0x12ea4fcc50b0b35 0xddc1b744bb8986 0x235e46b84a693f7) (w 0x104a4fec23b04fd 0xef439649ff87aa 0x214a501c7211403 0xfd42af48538856)) (q (w 0x281e1e88465140b 0x230e24b814f1185 0x16da504c41f094d 0x6ec2cf4a0b88f2) (w 0xddc2094a0d8b36 0x229c2004a0f882e 0x20842534a118252 0x39c23681291427))) (q (q (w 0x27442354a1588c6 0x1ec16a810893a3 0x28660498128942f 0xe2a50dc23b0acd) (w 0x28762328463008a 0x287e13488af0259 0x288612a855b0b05 0xb7a44cc8990625)) (q (w 0x13e42a34a238206 0x289e0a98324944b 0xd3a514c5bd0965 0xc5a515c4410876) (w 0x10e44e64a2d852e 0x95412f82dc939b 0x24c20f88a8945f 0xd9420b48a99432))))) (q (q (q (q (w 0x26041084a31893e 0x11441f49818a66 0x28ce11d8560907f 0x192251ac3b90e49) (w 0xe7244ec269113a 0x191632286810c6e 0x9a251bc3bb0e49 0x22bc1344a398456)) (q (w 0x1004453812c9477 0x127c1b983ac947b 0x290605088be947f 0xcf2521c4910e49) (w 0xeec390462d8c5a 0x291e0d881a6948b 0x190a1d6c5bd0759 0xa9c13e46438d16))) (q (q (w 0x289a524c1970d17 0x11b425342f785ee 0x126c5228a42944f 0x20a43034a458b7e) (w 0x14c0a24607894e 0x292e0ac88849053 0x1922526c3c30e59 0xfd425746498cae)) (q (w 0x188c3074a4f87e2 0x2946516871a8c1f 0x294e20780290825 0x29561d780250751) (w 0x19fe2c888350cfd 0x12ba41ac4830b6d 0x87c1914a578832 0x296e307826c94b3)))) (q (q (q (w 0x29765298371081d 0xdce1d48a5506e5 0x129a410c8210255 0x16f451f4a5f8832) (w 0x298621784ae947f 0x9e413d8027034d 0x2996050812894c7 0x19da533c397095d)) (q (w 0xcf42b8862b0c9e 0x133e27984ce94d3 0x1002535c1b704f9 0x9e2536c653114a) (w 0x6cc2d04a6f8542 0xcf2538c50109d2 0xac1b746278c4e 0x13ba539c4e709d2))) (q (q (w 0x20ec2774a7586d2 0x97c16f483b89ce 0x29e627c859a94ef 0x254c14781590d25) (w 0x15cc2d949538e2e 0x29f60da851094f7 0x28d63908a350e59 0x114253fc0930d25)) (q (w 0x2a062078417016a 0xcf2315c62b0679 0x11aa4cac3cb132a 0x2841344a83820e) (w 0x2a1e23e85b2950b 0x16ca544c077027d 0x12442574a8b8906 0x2a3e24a84ae951b)))))) (q (q (q (q (q (w 0x2262548c4f90a81 0xa2418b4a93852e 0x9ec0138278952b 0x237603988dc952f) (w 0x91225dc16f0975 0x5a40d2424582da 0x160e2648582834b 0xdd225ec16f0979)) (q (w 0xcd41b64375866a 0xdbe19a836e86db 0x732121c16d0485 0x5ac0e841cd82d6) (w 0x73e0b581ce83a3 0x6a21eec33907b9 0xcd41b841a982d2 0x9060b6824086e3))) (q (q (w 0x149a0e9c16b03a5 0xcdc1c54527898e 0x143e262850e8717 0x1442286c4c50a19) (w 0x131428a4511898a 0x144e26285128a2b 0x218a444c49b1111 0x12644d9486382da)) (q (w 0x2676029899c9367 0x25d24c2c3391309 0x5bc4f549758992 0x27ee19a89fa93d7) (w 0x2982510c4c91441 0x12fc27a4a998926 0x15c6260857089eb 0x13da1c0c32f0701)))) (q (q (q (w 0x59c11744f7897e 0x8be19883ca82cf 0x22f21abc32d06ad 0x127c4e443cb8936) (w 0x26b624989ac917b 0x21d24e4c0b11491 0x125425a487585f2 0x24ee0b6893a9493)) (q (w 0x26aa338c31b0ce1 0x5940e249ab91be 0x23be48888ee838b 0xa2e3c5c70005) (w 0x171400145c98b92 0x17162f781728007 0x5ca2f7c5f102e5 0x17d40b945f18be6))) (q (q (w 0xcf6314833c82e7 0x17722f1c6890bc5 0x195c2ef45dd8d02 0x178631185e08bbf) (w 0xa2f9c6850c5d 0x1a1c2f740038d0e 0x17d633d86268bdf 0xcf22f8c66b0be1)) (q (w 0x193c2e3433d8cd6 0x188e327862a8b8f 0x18122edc6150bb5 0x18542e446058c2a) (w 0x5a60b480168b93 0x5a0bcc179002d 0x5ac00b416f82de 0x5b60b6801682d7))))) (q (q (q (q (w 0x5a0bbc177002d 0x1c1400b46158d8e 0x18a638880168c4f 0x5a315c70d002d) (w 0x1c2400b462f8e2a 0x260048186802f 0x61a007c00f030d 0x1bdc0c340138026)) (q (w 0x193e19d84ba830f 0x27aa25ec4c30979 0xfb451046578986 0x5be19d816e8cd7) (w 0x18520c3c78d030d 0x1e4431346158da6 0x18a63ce86288c4f 0x18ba315c7990c55))) (q (q (w 0x1e5400b462f8f42 0x19ee24989aa802f 0xc52340c4910b7d 0x12ec2af46858c42) (w 0x1c9c1a78a4f0e3e 0x1c9c1a789af0e3e 0x240b646878e3e 0xbac1894689801e)) (q (w 0x1bde0488a1e8d8f 0x2682382c043039d 0x1a4a384c00d00fa 0x5440a7871b1526) (w 0xb9c16a81150212 0x159c03d87310b72 0x10642b9855f0ad2 0xe1c1c984b3095e)))) (q (q (q (w 0x12ec4e8855f08c6 0x119a386c4770e3e 0x22742004711870e 0x11340a786c90142) (w 0x12cc25789530832 0xd2c115823b0e2e 0x1c8c1e2868708ee 0x100238ac73107aa)) (q (w 0x2843c6c58d115a 0x1b2413d871712a6 0x113406d814f01ae 0x15a425984af0832) (w 0x1c7c25d87150ac2 0x1c8c1e284770696 0x1cc4343870d07aa 0x22762d487188e2b))) (q (q (w 0x282a38ac72b0e2a 0x9a4144871b05f2 0x254200864b0c1e 0x254e115823b0e2e) (w 0x16a438c85730ac2 0x26dc20c84430d26 0xf141ea87230e2a 0x1c7c25d872b0e1a)) (q (w 0x24c09646878d0e 0xdce1c183728e1b 0x271238ac60f04d1 0xfac50249ab8a42) (w 0x15841f68566935f 0x27ae0508a1e936f 0x28161ce88f70255 0x16fa343c4910d0d)))))))) (q (q (q (q (q (q (q (w 0x7942934a218a5e 0x2642e44a4f8b6e 0x280a54dc12d013e 0x280e2df852f0a52) (w 0x4aa54ec03f039d 0x2a8630b8a9f8ff2 0x204618b88110b21 0x2a962a08aa389e2)) (q (w 0x1842553c5290b7d 0x2aa600780130012 0x9ea4f7c22b13dd 0x9e2555c23d016e) (w 0x124450144db89b6 0xbe42dc46878d0e 0x2ab605089089407 0x882557c3930b71))) (q (q (w 0x15142dc84fd03be 0x88629485210a82 0x1192558c1b104f1 0x286420080e7078a) (w 0x8ec49c89f29567 0x2ad60498a109273 0xc5a3c6c0950f19 0xfb42db48039006)) (q (w 0x2ae604a8400956f 0x1e3255dc02302d1 0x18844a5478d851e 0x2afe0498a3c957b) (w 0x25942c64ac18842 0x2b1633e8ac38626 0x2b1e32588ab0c42 0x22fa564c493095d)))) (q (q (q (w 0x153c41348bf86a6 0x2b2e50c8ab50bce 0x28b2566c5a50e55 0x1cba516c7f90c2e) (w 0x2b36343872f959a 0x88a567c0ed0255 0x2b46194832503be 0x2b4e10e82f5064d)) (q (w 0x15f4527ca4f0b65 0xdfc073846695ab 0x2b662be85b295af 0x2b6e1e2837f08c5) (w 0x160a56ec2a10445 0x9420b4adf84be 0x16cc56f85b895c3 0x2b8e2bc855e95bf))) (q (q (w 0xd3a393c7271551 0x27da246c48d091e 0x195425349f787de 0x27de4fb8ade9553) (w 0xd7c29484fb09cd 0xd561aa839c89f7 0x2b962bc83cf0abd 0x8ba573c57b0ac1)) (q (w 0x1ae1ff840300d6 0x11ca574c3930715 0x105a239c5f50c9a 0x19a22fac36b0166) (w 0x21f4253464d8b96 0x4b2575c3130cd3 0x23740704aed811e 0x2bc653286c895df))))) (q (q (q (q (w 0x2bce277837909d1 0xb7a57ac2f905c1 0x129a57bc5b70ab6 0x11c1c54af99046) (w 0x158c2d782de95f7 0x2bfe050812c95fb 0xb7a536ca6d094d 0x14242a04b0181f2)) (q (w 0x10524e2c9c51607 0x9441214b0586d6 0x2c2617282e1160f 0x2c2e233807d07b9) (w 0xffa586c07b04f5 0x1fc3844b0f86a6 0x392588c3dd0e13 0x47619280e3023a))) (q (q (w 0x1c92589c52115bd 0x119a566c3bb159a 0x3403e8b158716 0x1c7c58bca1d07ba) (w 0x2b341a383450736 0x2c6421684ae9633 0x11e41dd8725159a 0x1002566c3bb0e4a)) (q (w 0x29fe20c844114fe 0xeec39284911599 0x2c6611d8278959b 0x2c6e27982971021) (w 0x38c072806f0119 0x3961dd8a4280df 0x254a4b2c9650625 0xb924a9c3c50ab6)))) (q (q (q (w 0x40c2338a4395f6 0xb8c17c8a5095f7 0x119c310838b008e 0x2ad453f80e70c96) (w 0xf144a98afb0d92 0x1cac2d48719143a 0x10b422087230d26 0x1c7c07284af0832)) (q (w 0x1a1c1a287310736 0x11e41dd8725159a 0x1052349c3bb0e4a 0xa94191495386c2) (w 0x2b3601581a494a3 0x139a57dc5210b65 0x912566c4e9159a 0x2c7613f827d049e))) (q (q (w 0xc5a58fc0bd0346 0x10a41a74b218502 0x13fc27344298866 0x2c960618b049647) (w 0x29ce273837714e5 0x2c9e222843d069d 0x118a594c2b70651 0x3cc2324b0b9616)) (q (w 0x15fc14f859c81e7 0x2cb617f85b89657 0x2cbe2bf82fb0b6d 0x2cc6170807b0485) (w 0x21c41894b3385ba 0x11e4257487185ce 0x2cde0db8546966b 0x168259cc23904fd)))))) (q (q (q (q (q (w 0x2cf62808b3b8552 0x29ea59fc3db0acd 0x7942db4b41916e 0x2d1640386589687) (w 0x118a5a3c0910251 0x29ea5a4c3970726 0x2d142534b4b88fe 0x2d3e1c58468969b)) (q (w 0xf5424c8b490851 0x2d4e11d82de96a3 0x2d2e2148b511695 0x16d25a8c10305c1) (w 0x148453d4b558a46 0x2d5e1e888b7069e 0x298a5acc2f50645 0x140624b5b8476))) (q (q (w 0x1a1c21f8b3496bb 0x1a4e51b86930e5e 0x1a4a51bc5350b7d 0x6e428840e581ca) (w 0x14bc1b284e68d27 0x2d861c18b0a96bf 0x2d8e1a3857d13b5 0x2ae25b2c3ed069d)) (q (w 0x2b541a74ab9883e 0x2d9e1a58b6095ab 0xd3a526c52b1499 0x16fa56cc8b715b2) (w 0x1c940728721149a 0x4ac0758a9a8e4b 0x2a6e2468466949b 0x10041ff801f06ad)))) (q (q (q (w 0x2da61ad83a8803f 0xca25b5c66b0b75 0x20842534b6d82ba 0x207640e84a69043) (w 0x4aa5b7c2f905b9 0xbe41924b7181ce 0x2dd6152832496e7 0x11925bbc3911379)) (q (w 0x2ec2094b7980f6 0x15d42af4b7b87b2 0xd141a584468aeb 0x2dfe128824096fb) (w 0x11925c0c23f05c9 0xf442db856505aa 0x126c3924b838af2 0x29d2392c0e50e42))) (q (q (w 0xf6c0794a758346 0x68c1b484ec81e7 0x1f403a8a30970b 0x139c1bd883a970f) (w 0x2c4e1a58b129077 0x2e2628082b90b41 0x2c8e297835b1645 0x149a5c5c49b1441)) (q (w 0xd2c2934b8d82f6 0x2e461ae83b0971f 0x149c44482d51139 0x16cc2db856103ca) (w 0x227639580e50e42 0x39c0818af10e2d 0x4b2578c4651436 0x4fa516c093145a))))) (q (q (q (q (w 0x11dc5b04b93816e 0x2e5604a826a96c3 0x273421784771615 0xf541ac840e972f) (w 0x2e6e2418b129733 0x1b24047899d11b1 0xf141ed8a7f0802 0x1c642f688ab15e2)) (q (w 0x207c2d486830cfa 0x12ec396889d0ad2 0x2914297852b0e52 0x10fc21687310e46) (w 0x1064395872f0d0e 0x1c9424a8479095e 0x39638f80e50e42 0x120a343c57f0b3d))) (q (q (w 0x1c6625a84b3087e 0x1192392c07f07b9 0x11e454747298212 0x16cc2c985408e57) (w 0x78c2da472d8a42 0x5f40c082228e5f 0x13e1ca804e8e63 0xe56013807902d1)) (q (w 0x12ee10781a10975 0x1cea44ec0bf0289 0x291639f899d8776 0x1cfa53fc3670829) (w 0xf0c3a44a8f8786 0x2e760e582e095e3 0x7c25cfc3bd0e91 0xef439d4ba1837e)))) (q (q (q (w 0x2e961dd873e9747 0x1d225d3ca8f0e91 0xe842354ba98772 0x1d321d0c3d7082e) (w 0x10c0b54bab852e 0x109414b8aea975b 0x20de41b81f0975f 0xc525d8c8050255)) (q (w 0x2ed61708bb385ce 0x12162448485069d 0x40c2354bb7895e 0xb8412882e49773) (w 0x4c00786ec9777 0x3e41704bbd8e86 0x2ef60048bbc977f 0x157a5e0ca2b02b5))) (q (q (w 0xb825e1c3f107d2 0x1541d94bc58602 0x2f2624d83ae978f 0x2f2e4c081a90421) (w 0x16fa342c6850c95 0xfbc4dc4bcd893e 0x119c03e84629373 0x24060498900979f)) (q (w 0xb725e8c05d0761 0xd1c2274bd3846e 0x1d0c5de444b8896 0x2ef611f82de889f) (w 0x134a408c4f31021 0x13cc415c5911056 0x6a60da81a897ab 0x2cfa5ebc80f103d))))))) (q (q (q (q (q (q (w 0x2f6639c86ed10b2 0x2f6e11b85770ac1 0x2f76170807b05b9 0xd3a5efc5d303e1) (w 0x15c25f0c88906b6 0xec25f1c2490cee 0xf0c36c4be58a66 0x22dc2324be78dc6)) (q (w 0x2fae0c481f297d3 0x24825f6c2550485 0x840b649218a66 0x8542a24bef80ee) (w 0x2fce0df8bde97e3 0x119a4e0c0b91381 0x9d41724bf5808e 0x2fe603b816c97ef))) (q (q (w 0x159c2af82550481 0xdc61bb837097f7 0xf5c5fec4170826 0x30061de87a497ff) (w 0xf542b34c038f96 0x157c12a8566980b 0x75c49e4c0787aa 0x301c1208566927b)) (q (w 0x72c5844c0987aa 0x303629685be9817 0x842607c19f04f9 0x692608c16b02d2) (w 0x69627384ef036a 0xd9c45e83e90829 0x19be297866e9827 0x47a60ac36509dd)))) (q (q (q (w 0xd7c1a74c178902 0x306e1b281a49833 0x5f40d9824504f5 0x89a60ecb1d034e) (w 0x89e0f7826d037e 0x1f4260fc9110fc1 0x2d7e26184c516be 0x2d62610c2550b69)) (q (w 0xde420a4c23843a 0xc7415d4c2586f6 0x309e2cf8a0d04ae 0x105c209802506e1) (w 0x30740118b1c86e3 0x8c01284ee963b 0x2b7c2c985b2983b 0xd3c45b84670726))) (q (q (w 0x237c25e84eb184a 0x30a658280250046 0x1962615c3c30c55 0x1e40a24c2d97e6) (w 0x12042334c2f81fa 0x2dc43c4c3181e2 0xfac2334c33817a 0x32a61aca8307ba)) (q (w 0x149a61bc005001a 0x2f45fc4c3983c6 0x158261dc27d04f2 0xf742d78c3d8c9e) (w 0xebc23383eb0a5e 0x73c00683891506 0x30fe08182e503b6 0x2e42620c18f0f8d))))) (q (q (q (q (w 0xf445f44c438a56 0x2adc5f44c45869e 0x2ade4c9834708fa 0x19ba623c4f909d1) (w 0x14942dc4c4980b2 0x31361bc825c9897 0x972627c52f075d 0x15cc5194c5186ee)) (q (w 0x3156282854098a7 0xef43aa4c578a56 0x1dc41dc876c98b3 0x31761dd87ca98b7) (w 0x1cfa62fc3b90ef5 0x2444844c419882 0x318e050887298c3 0x31960c780a11219))) (q (q (w 0x1002633c3531201 0x19141ff4c698142 0xee43da4c6b86a6 0x3b435c4c6d8f7e) (w 0x1b0a637c7550daa 0x31c63b186e301da 0x1b62639c1b70b39 0x1b8c36a8c758772)) (q (w 0x316e62d877a98ef 0x1dec63cc3c30ee1 0x31f61ea855e98f7 0x31fe37183b90da9) (w 0x18a2640c9eb0db1 0x320e3ee800f0012 0x321610b82130011 0x321e10b82130d11)))) (q (q (q (w 0x1d7400780090de1 0x5ac0b4820a9913 0x322e0c3800f0012 0x2872646c3b90fb1) (w 0x2aea647c5bd0a66 0x2aee106820b007a 0x1d52648cba90e75 0x4c6444c938776)) (q (w 0x2aee5ee8aba9913 0xb82645c0131915 0x32560e38abb9576 0x185264bc3bd0da9) (w 0x4c36e8009001e 0xfd42c14c998dba 0x1b8a64dc5b90b6a 0x4c37a4c97992e))) (q (q (w 0x71c0e58009193b 0x3c64e4c9f8eea 0x9fa64ec7750012 0x2fc2650c19d0162) (w 0x15c37a4bf18a5a 0x3296296820a9947 0x512653c3bb0ee1 0x328a654c0a501f6)) (q (w 0xeec3b6405180a2 0x1632655c7711947 0x1fc2354cad903a 0x32c6579836e995f) (w 0x32ce3bb83530edd 0x82a65ac25705b9 0xb7265bc1b70366 0xbfc5994cb98486)))))) (q (q (q (q (q (w 0x274402e838a9977 0x26442c14cbd88d6 0x32fe43281dd1323 0x73c1cb852d0a4d) (w 0x330643285b70b6a 0x9fa5a1cb430b65 0x324c3ac4cc380f6 0x331e1e187d8998b)) (q (w 0x1fca664c3bb0f61 0x148c5f84ccb877a 0x71c4bf82e097e3 0x32d61278cb492ff) (w 0x33360db81b30411 0x50a4afc3bb12bd 0x1582667c497029e 0x30942894cd18cae))) (q (q (w 0x316662c87628a27 0x151a669c5310b7d 0x14a448a4cd58a56 0x336621688f499af) (w 0x336e23589d10715 0x2fc66ec0570289 0x32f44e04cdf8942 0x264c66f816b07ae)) (q (w 0x27060e584a10206 0x1f2265eccc90f99 0x20f43e44cc98776 0x5441dd878a99bf) (w 0x67413f4ce18f06 0xabc15a800899c7 0x25c44af895a99cb 0x339e1c9842692b7)))) (q (q (q (w 0x512674c5950a91 0x1eca675cbf900c2 0xf0c3f94ced8776 0x33c60ee8a0299df) (w 0x3fc0a0803f05c1 0x33d6294864e99e7 0xb7a67bc24305c9 0x16d25f7c14117de)) (q (w 0xd4c39d4cf98ae6 0x2fbe6798bee99f7 0x2ac071894501b9 0x33f61798324928b) (w 0x16dc2da83970a4d 0x1a8c1dd869e99ff 0x340e17d82dc9a03 0x1e8a682c3bd0fd5))) (q (q (w 0xeec3d64d078776 0x342e1d2805e9a13 0x2ef65de807d0ac5 0x3162098a530189) (w 0x34360108027041d 0x9e45fc8d0f8b7a 0xdec53e4d1184fa 0x82a53ec59d0b3e)) (q (w 0x344e2de81dd03c6 0x3456107803f03a1 0x2efa68bc4f30a71 0xbe41914bbf8602) (w 0x262e294898a9a33 0x287268dc5050a91 0x1140844d1d8922 0x15fc17d85b49a3f))))) (q (q (q (q (w 0x32d438289349a43 0x151c296859d1a47 0x349e28288b69a4b 0x15fc36e86d31a4a) (w 0x16943724d25965e 0xabc5a686ce9a53 0x166c2ce84190502 0x166a695c46d0afe)) (q (w 0x34ac36c8483087e 0x2cbc6908d250a7e 0x349636e86d30afe 0x16842d581b70a91) (w 0x120c21f89f91a57 0x34b628386dd0da6 0x34ae2838d2b1419 0x1b5c0c7860f1729))) (q (q (w 0x10a436486df0cb2 0x14842968529094e 0x1a3c36585490a8e 0xa0415c82a9036e) (w 0x34b436c846d0a0e 0x1b2636986dd0832 0x14ac5cac3bb0da9 0x1b242ce85ab0a82)) (q (w 0x34b436c85071a56 0x34ae2d286e08d93 0x56a696c2b51a31 0x34ac3724d2f8602) (w 0x16f42958a1c9a57 0x22ac55c83c50a8e 0x1b2c36b83130c2e 0xb9c21486cf0d1e)))) (q (q (q (w 0xad415c82a9036e 0x16742db85210502 0x141c36e86d30b66 0x2ece5d985b89a63) (w 0x34c4699c5731a55 0x8642a34d318d92 0x34de10f8d189a6b 0x16f4180815b0e31)) (q (w 0x148439685b91406 0x34c436c89cd0886 0x1b2636486dd0da6 0x34c625785bd0a8d) (w 0x32643648d331419 0x169c37246c99a4a 0x34ce45b85b69a4b 0x16a43704d3984ae))) (q (q (w 0x1b263648d3b8d9a 0x282269ec3210969 0x3e42324d3f968a 0x350e1bd85149a83) (w 0x83a2ccc5990376 0x1b8a6a2c4e90372 0x10843c64d47877a 0x2bcc13785a08f1b)) (q (w 0xd1428a4d4989fe 0xeae1d683aa9a97 0x9e21d6c2a516b1 0x14bc2884d4d854a) (w 0x108434b4d4f8a56 0x108434a4d518ece 0x125c25a4d538e9a 0x1a44210862e9aab))))))))) (q (q (q (q (q (q (q (q (w 0x356615285a09aaf 0x356e20e84210d45 0x356c357841f0f9d 0x1ed421286a09ab7) (w 0x85c15083289abb 0x2dc6618b929abf 0x358603f82449987 0x151a6b1c2550ab6)) (q (w 0x4040b44d65842a 0x35743e14d6781fa 0x33b43e74d5d9ab6 0x1a7c20f87a29ad3) (w 0x35b637488789ad7 0x2972481c5311205 0x1aa252ec40f06f2 0x1f326b7c7c9083e))) (q (q (w 0xc8a6b8c6ad083e 0x82a6b9c213060a 0x1dc1224d75807e 0x83a6bbc27d04f2) (w 0x87464c4d759aea 0x14cc5e84d79843e 0x4c00b4bd18946 0xabc3ea8ce5001e)) (q (w 0x11242cd4ce5856a 0xd24264834d098a 0xb840e58bf89af7 0x11b42324d7d85be) (w 0x360623d88689aff 0x26e260bc0f1182d 0xd2c22449b9885a 0xcec25e4d83868a)))) (q (q (q (w 0x195e19d8656897b 0x13a1cac3390729 0x126440a403b8076 0x20562948a90809f) (w 0x216a548c0c11865 0x1274618485b8942 0x30ce2518c489863 0x2a1a5bbc33716ed)) (q (w 0x14a447c4a878af2 0x25ce24f897291f3 0x2f8a344c0130d11 0x12746174be38aa2) (w 0x304e24f8c12985f 0x338a60ac52f1829 0x127c5cc4c498186 0x214e00588529733))) (q (q (w 0x2d8a50ec8951439 0x1c58f4b63869a 0x2d5e19c8b56963f 0x306a5e5c5331795) (w 0xcd45f04c1b8a5e 0x2ade1a68ab697c3 0x251253ec91114f9 0xd141b9494582fa)) (q (w 0x12ee32b84ba86e7 0xe825c1c47d1705 0x225458b43a18936 0x2e5e21c8b96962f) (w 0x30fa614c0211851 0x140324c3f8936 0x1c066406380c6 0x14ac4b940658192))))) (q (q (q (q (w 0x3360c386888193 0x302a344c23f1779 0x1c4a24973801a 0xdce24d8372928b) (w 0x2e5a25dc00b0975 0x12646144b978922 0x302e0ee8526977b 0x3222614c2c316b1)) (q (w 0x845704c898eba 0x14003810895c3 0x3616161832299c7 0x361e14d83030645) (w 0x322c6c4c29b0645 0xa8414d87269b17 0x91400381a69b1b 0x131426385429b1f))) (q (q (w 0x364e010827c9b23 0x9fa6cac19f14f9 0x14602880b7047a 0x9f26cbc047075d) (w 0x2bcc28a4d959b2a 0x2c345c94af389d2 0x12742df4b0d816e 0x311445b87109727)) (q (w 0x193427b47118022 0x1936271856089ef 0x5a26ccc0591885 0x18526cdcc3b033a) (w 0x24ca6cec05b00aa 0x16da6cfc53300b6 0x4c6084da18616 0x61c642800f1823)))) (q (q (q (w 0x18ba6d1c213042e 0x1f84004800f0026 0x32c665884ee9b4b 0x21e454884a111bd) (w 0x14b448f4da78016 0x36a62918544923f 0x119a6d5c3ed0825 0x45c0ae4dad8922)) (q (w 0xbd41798c8a9b5f 0x36ce03a82de9b63 0x243c6dac70505bd 0x280a6dbc2f30302) (w 0x87c4c34db988f2 0x36ee05a827a930f 0x16fa6dec5230b71 0x14242a34dbf8932))) (q (q (w 0x148c4c88b549b83 0x370e0ee82dc9323 0x16e26e2c4f10a91 0x6c458c4dc788f2) (w 0x7e46d14b5b96b6 0x13602681e89b93 0x7a6104826f05b9 0x372e3f883bd0f61)) (q (w 0x24007801302dd 0x8c40664dcd8986 0x374600981689b9f 0x2d626e9c187001e) (w 0x7dc1914dd58426 0x184a6ebc2f3121e 0x85c19146138be2 0x1cf26edc2b51bb3)))))) (q (q (q (q (q (w 0x32bc16f4ddd9aa6 0x14cc4754caf820a 0x378624d846a9bbf 0x17226f1c3d514a5) (w 0x119a6f2c0eb01d2 0x65c13b4de781f2 0xb8417e8dce9bd3 0xa413e42fd85ca)) (q (w 0x2c64013827a9bd7 0x373c13d4ded8476 0x1b626f7c027032e 0x11642db4df18776) (w 0xddc4de4df38cd6 0x26f6209841711be 0xb926fac52f1439 0x2e3c2c14df7820a))) (q (q (w 0x149a5c7ccff1936 0x5741924df99692 0x364e0118d929bf7 0xde02080370731) (w 0x10bc6fec443018d 0x380603a82e49bff 0x380e5c781e31935 0x35fa702c19f04f1)) (q (w 0x6646e74d7f878a 0x32c2703c27b04fa 0xd4c36a4e098332 0x56408e84b09c17) (w 0x108404a85c2823b 0x14bc47545c3851e 0x383615a859c91d7 0x167470682af1b99)))) (q (q (q (w 0xa7c1548dcc9c1b 0x77429881ce9c1f 0x384e17d82de9c23 0x26ca53bca771465) (w 0xc4270ac043008e 0x4c348488d911a 0x1a9400486a5001e 0x386638485629c2f)) (q (w 0x4c0078009002d 0x240b54e1b8faa 0x2437d4e1d8026 0x387e3d48013001e) (w 0x38863d5818f0e75 0x388e2da853f0b39 0x386a712c5fd10ad 0x1f32713cc890b52))) (q (q (w 0xc8a714c5a5094e 0x169470d4e239c46 0x15cc2bf80131906 0x87452c8e230992) (w 0x169c6444a598646 0x239c64182f91c47 0x307c0098dcd019a 0x296418183050b0a)) (q (w 0x131426385409c57 0x38be2d685489c5b 0x87c52c85070b3a 0x15cc2ce4a599c56) (w 0x38c61a988a89c57 0x13142ca85051515 0xc1418d81870a92 0x38ce52c82b5055e))))) (q (q (q (q (w 0x34f271ac5950b69 0x165c2a085490b7a 0x29647198e350b6a 0x34c419084b69a7b) (w 0x14844e6859b0b56 0x34f42918187098e 0x34c652c82af056a 0x20d4241831d096d)) (q (w 0x273469885950a0a 0x131c2918521030e 0x296415a82af1a7a 0x20d62948acc896f) (w 0x5ac2d48b6f1911 0x33400980091c36 0x131c2918187001e 0x2b3652c82b5055e))) (q (q (w 0x99c30585fd0385 0x33940e1c18f045a 0x320c5b78c89045b 0x5b40b5862711ce) (w 0x3734152844f0502 0x296415782b5030e 0x239c1168c828c4f 0xa04163822d90c6)) (q (w 0xad46e682a5089e 0x16d2672ca59055e 0x33943ae8d3185f2 0x189c00484c90fa2) (w 0x2b3452c82b5055e 0x34c41168c888c4f 0x189c00784c90fa2 0xa942278acd0502)))) (q (q (q (w 0x296415782b51b9a 0x70c63e87dc845b 0xa9422782811c36 0xd3422487d11b9a) (w 0x12dc1a484c50b36 0x13246988c89056e 0xad4566822d0026 0x20d20e1ca59055e)) (q (w 0xa940f581c309f2 0x296415782b51b9a 0x8b66c88c8a8387 0x70c393821b0a5a) (w 0x70e52c82b5055e 0x1321a6c07f19b5 0x16943b041d383a6 0x24435044b78b4e))) (q (q (w 0x33a42da46278142 0x70c182821d14b2 0x2438041c3959a 0x1d5a393c00f0026) (w 0x1d7634b86cd0126 0x189c34a80930e79 0x1c9e3e287268c4f 0x320a3e8c3030649)) (q (w 0x63c48648358026 0x1d340c787e8959b 0x13a629484e89907 0xf544e889bd08c9) (w 0xdec0274ce58932 0xe2452e4ce986f2 0x158c26c807702da 0xfd44d78de3009e))))))) (q (q (q (q (q (q (w 0x26cc674834f16ee 0x11944e8899319ca 0x9aa1fac3d50932 0x153426844d98142) (w 0x13442b489ee8a9b 0x173432e858b10ba 0x8dc57344d1901e 0xc543fd8a64935f)) (q (w 0x27be14483128ff7 0x5aa69ecdef04f9 0x1e92054c0a90166 0x243436c4e338936) (w 0x38e64f085e89c6f 0x1ed271dc5fd1741 0x127424c86d90142 0x181630286789c7b))) (q (q (w 0x19e626484c50b35 0x38fe16e826f0415 0x390615882b91c3d 0x2a52721c23b0ac5) (w 0x104a722c28912ee 0x195c0e74e4780ee 0x392e0a788769c93 0x28624e7c181139d)) (q (w 0x64c1074e4d9016 0x125c0a881409c9f 0x394e1e187b49ca3 0x9f25f7cbef027d) (w 0xa142e54e558162 0x23c4fe4e57851a 0x396e42787ba9cb3 0x25f272ec1bf1291)))) (q (q (q (w 0x4ac36b4e5f87b6 0x307660e8cb09cc3 0x16720f6c18903d9 0x110c2cf4cb189f2) (w 0x86410a86fe9cc7 0x399e47587b49ccb 0x1a82734c3bb0f69 0x55c4344e6b90c2)) (q (w 0xd2c5b04e6d88f6 0xef43d14b618922 0x94412788e49cdf 0x1d5c2d487bc9ce3) (w 0x39d62d885449ce7 0x6a273bc4230c59 0x114c2b141a98046 0xc3e3fe830e9cf3))) (q (q (w 0x39ee2908dc1069d 0x39f624581550965 0x168a73fca571131 0x25ea740c2b90a0e) (w 0x1244232497b84a2 0x3a162b985b69d07 0x1642743c25b0b6d 0x17b40954e8994ae)) (q (w 0x3a3618286fe9d17 0xc92747c80f127d 0x273425a4e91855e 0x3a32244c4b30912) (w 0x19d42b84e8d8606 0x3a4e2808e0c8ceb 0x1b5a74ac07f0481 0x292c3d14e978c4e))))) (q (q (q (q (w 0x157c1ed82409497 0x3a6e25e84ea9d33 0x23c5f5cbeb04f9 0x205c5f54e9d825a) (w 0xc544398617011e 0x3a7e047887297d7 0x9e46ba8d0d17f1 0x16d2607c19f181e)) (q (w 0x3442750c25b04ae 0xdec3494d119aea 0x167a349c8c71c56 0x2cac2bf851106f6) (w 0x3a961198ae69d47 0x16ca753c08f01c1 0x95c13c4ea988da 0x8f459f425184a2))) (q (q (w 0x3aae4c285b2967f 0x3472756c1911aed 0x25d42574eaf87da 0xa2c1894eb19416) (w 0x3ad662f876c9d67 0x33b275bc28b0d65 0xb9c46b4ced883a 0x18342e88afe9d73)) (q (w 0x126c3d94ebb89b2 0x21140f84ebd8776 0x126c4ce4845862a 0x9f40df81ec9d7f) (w 0xb9c073808f05c2 0x17b418a812b025a 0x129a0f6c6210ba6 0x212c0fa4ced99da)))) (q (q (q (w 0x3b060df884b825a 0x9ec1728189011e 0xf147214ec384f2 0x3b1e0ee82e09d8b) (w 0x83a764c5a50fdd 0x202c5324ecb80b6 0x2432766c0e71017 0xc5a767c08f0312)) (q (w 0xcc42024aa19542 0x25240724ed1865a 0x3b5671c8afe9da7 0xc5a76bc3c10c59) (w 0x28ec5324ed9850e 0x184c1784edb8142 0x184e173887285e3 0x299276ec0551301))) (q (q (w 0xd4c4ac4edf8bda 0x38e671c812c9dc3 0x2bfa771c22b13d5 0x16c1084a139426) (w 0x3b9e01289fa9dcb 0x1d22509c41d1425 0x1eaa774c74509f2 0x7644fa4eeb8776)) (q (w 0x3bbe6e78eed96b2 0x129c1e1841d0fe5 0x3bce28084ec9de3 0xb7a676c49b19d9) (w 0x167a08dc11b022e 0x2544bc4ef58b5e 0xdec2244ef78512 0x3be62cf859d07de)))))) (q (q (q (q (q (w 0x1faa77dc011039d 0x3bfe3d68efd8772 0x2eae4a88bab0d29 0x269e4a889a70d31) (w 0xfec31380950d1d 0x61c0078e1c9e03 0x3c0e26385b49c3b 0xac62bf82b10b3d)) (q (w 0x382782c00d039d 0xbec3934f078572 0x2c840f64f0985fe 0xbfc6e141ed8c42) (w 0x3c2e48587dc9b87 0x16e42b4846d1959 0x2e8416e4f0d8b6a 0x2d0c22a82e09e1f))) (q (q (w 0x2bfa788c2ff03ba 0x7745984f13914e 0x1fc2344b318302 0x1eb42d287b09e2b) (w 0x36d66da82dc9e2f 0x3c662dc845505bd 0x3b1a41ac7dd1069 0xb9c72e4ec785fe)) (q (w 0x36f272ec2df05ca 0x111445b4dbd85fe 0x73a78dcb2f0562 0x19ac7638469008e) (w 0x3e42db82df0b72 0x3c765df84810602 0x11a4574c04715d1 0x16dc74285b9130a)))) (q (q (q (w 0x2efc240830101f2 0x3c862d287f09e3f 0x3c791c16904f1 0x3b1c64d4f258012) (w 0x231416f80cd0476 0x5a793c2ff1d8f 0x286c794c6290b4a 0x41c16a8a9702de)) (q (w 0x16943ea4f2b88be 0x3b2676487f48fab 0x3cb63e685a50f91 0x3cbe3f885a50fd5) (w 0x1db2793c17b1e4d 0xfe40464f319362 0xfe446e4f3380e2 0x3cd624c8d0687f3))) (q (q (w 0x3cde0668e1d05c9 0x179618b85e50c2d 0x15121dac3b51ced 0x11bc3164e778b7a) (w 0xa042f24f3988e2 0x17a416589e09e77 0x28457f887313c3 0x12745ca4f3d8e7e)) (q (w 0x3d0624e86d89e7f 0xa627a1c28b1211 0x7cc17682ef0356 0x17fc30f8315062e) (w 0x3d160cc8d768533 0x252430b82d1153d 0x23c57c4a9f862a 0x6242e5827d1e72))))) (q (q (q (q (w 0xbb41778281052a 0x3d1e18a831703e6 0x27864f082cd0255 0x126c6498a9f953e) (w 0x12fc2c44f4981ca 0x217c0f84f4b8982 0x3d3624e86d490bf 0x9f279fc49b1e7d)) (q (w 0x7cc18b81890502 0x17a43fc85fd0c2e 0x3d460cc8b189e9f 0xb9c2fe8ba105c1) (w 0x28457f88730bd2 0x244c78f4ba18e76 0x3e45d08f1d0556 0x2e86072849b0f46))) (q (q (w 0x3ce4311841b094d 0xa1c2e581730782 0x242432882ed05de 0x2bfc05087f910e6) (w 0x1be43d386b90e76 0x2e8424d87a30f02 0x175c0d6802e850f 0x3a4075809f0006)) (q (w 0xb9c095812d0bca 0xe14c8beb0ba2 0x1fe42fe86171e8d 0x107479c8a4d0bd2) (w 0xaac001402f99da 0x1e8c13280d10b0a 0x3943d386f90f02 0xc01787b28007)))) (q (q (q (w 0x1e9c35c81ed0cb2 0x126c3d187810df2 0xe0728ba1050e 0xbe16e8dc31c39) (w 0x23140178b310199 0xcec19a84e6835b 0xa1e44d84d883db 0x171214cc2371b69)) (q (w 0xa1c18b441b85de 0x13666e78a62850f 0x17160078dcf1c25 0x175e08381050df5) (w 0x3cda001c3bb0005 0x3322f2c2fb05fe 0x141c2d046f984aa 0x2cc601e8a3e9137))) (q (q (w 0x3c8a5d0c0cd1e49 0x16a400b4beb82da 0x16f46d44ced8de2 0x1be637c85b69b87) (w 0x3d2278fca9f01c9 0x151a001c4990006 0xee43f84f2389fa 0x2524168812a9e4b)) (q (w 0x17f47874f379e9e 0x3c3e50f85e90456 0x5aa7a3c0a115fe 0x3d2616e88d5152e) (w 0x32e27a7cc630e7d 0x115408281bf1d0a 0x1f1478d884503e2 0x25743e748458f16)))))))) (q (q (q (q (q (q (q (w 0x17a42fe80e5108a 0x1cfc57f87f90c2e 0x8ec79648458006 0x1e2c4898f491973) (w 0x39400188451e76 0x3c6e1738f4e908b 0x244c7958cb91d85 0x211478d8f09054e)) (q (w 0x211600187b501ca 0x3cf44f08e9f1e6d 0x3943da88450eb2 0x3d32001c4990006) (w 0xc79f48458936 0x30762de8c1c93c3 0x1ec274fcc211935 0x2cbc1214ec39e4a))) (q (q (w 0x3c6e1dc87629e13 0x5ba795c1a302ed 0x226a79bc64f0346 0x10742c8489b8572) (w 0x3adc3624f3b8516 0x1cec14587b28d8b 0x3cf61dc86c29d6f 0x2400988e71e51)) (q (w 0x3d366e680cd001e 0xae47a7c5010b39 0x3d5624085b89ea7 0x3c00480130c55) (w 0x1f5c3cb87529eaf 0x77c6d4470b8e16 0x157c74a85608ea7 0x27840018f409eb3)))) (q (q (q (w 0x27862838e2a8007 0xe24d80031955 0x16727a0c22b04d9 0x3d0416e4f5b8aee) (w 0xf1e1e386249e83 0x17a2312c5590b39 0x70c4af4e259c4a 0x3d7e0ec8e1c9ebb)) (q (w 0xa7b0c21f12bd 0x16a43f64f5d9eba 0x2bd225bc4b70eca 0x11b422a84a7185a) (w 0x2e3c10f80cc8ecb 0x1ef27b1c2f9118a 0x3d8a7b2c7c10b4a 0x16dc0f18db504aa))) (q (q (w 0x3b2420e87651406 0x126417c8d191eca 0x3940018f5d096e 0x6b464d47659e5a) (w 0xc144c841ad85f2 0xab40d684b69ebb 0xc3b282b70566 0xb9417a8e1c835b)) (q (w 0x70c3f7476585be 0x16a43d64f678fd6 0x3dae1dd8f698eaa 0x3c6e77e85a91e35) (w 0x3db618283031b99 0x3dbe18283031c4d 0x3dc63b385a90fdd 0x3dce18283031b49))))) (q (q (q (q (w 0x3dd60c0830319fd 0x87c10e80cd1b69 0xa6610e82991eef 0xa6468c8da910e9) (w 0xa6617c88c50b7a 0xbe462802f1e31 0x3dac0d6829912bd 0x97c2b04f798006)) (q (w 0x1d5442b87ac9ef7 0x1ccc2d4874690af 0x3dfe2d487589efb 0x3e0e7bc8f818f92) (w 0x3e0c0d682991805 0x2e820d6c0031ef2 0x36ea14cc1870026 0x9f25d0c0b515de))) (q (q (w 0x8c46da4dbb8362 0x3464462821d1eee 0x6b41518f7785f2 0x3de64af8f6b0006) (w 0xa8c2d48f770eb1 0x6b460187c90006 0x29c0b440039ef2 0x6b613d8279152e)) (q (w 0x3c3629182811e19 0xa7bcc57b19fd 0x35c13e40038936 0x3e1610e83229f07) (w 0x1be27c3cef90b6d 0x3d3a37cc8c51b7a 0x231414c4f4f8552 0x3d5e3ec8f569f13)))) (q (q (q (w 0x3e2e1dc85a90ea9 0x1d8a34bc5a90d2d 0x3bfe77f8f8b0b52 0xc77f821f16d9) (w 0x3e2e17c84a503d6 0x385c70d8e250e19 0xc0c7c58e8d1912 0x7ac00182f9060a)) (q (w 0x7ac0018dfb094a 0xc147134e17894a 0x1faa746c2f91c4b 0x370a7c5c7630b52) (w 0x3bfc7138dc3843a 0x3e361dc8f169dff 0x115411d86f91e5e 0x3a3477f8ec7005e))) (q (q (w 0x385c14d82a50542 0x1a7c21287b28df3 0x37ea746c3bb1c2f 0x126437c4ec78006) (w 0xbc11d8d2a8df3 0xa8414d8c99060a 0x12947634eff9a76 0x31fc6bc8b6c9d8f)) (q (w 0x1be477f8ec70606 0x1be625281eb0006 0x16e44af85231c4d 0xc1c0f584811e3a) (w 0x370e6e1895e96db 0xa6c15282a116d9 0x17b474e4b6d8df2 0xc1c7c44e9d8ba6)))))) (q (q (q (q (q (w 0x3a3674684a69d8f 0x16dc2bd8f77096d 0x70c7638e8d08da 0x12940f580030446) (w 0xc1c19186591b86 0x2db41918e9d1ec2 0x328c5ca86f9060e 0xa7c34346f98936)) (q (w 0x328e52c895e96db 0x373c6e1ce1d16dd 0x4dc6dd4e8d918a 0x4de15083250646) (w 0x8ba37cc49d0df1 0xa8443f40018002 0x36ee1288d7690ff 0x257a74ecaa712bd))) (q (q (w 0x307c0664ec7843a 0x2be62368af89dff 0x3db47b0c0cd11cd 0x15cc7428b430606) (w 0x231c1bd8d4e9eef 0x11226a7c5bf1c56 0x38ac4638bc30a16 0x3403a89389f13)) (q (w 0x8ec6f6827b018e 0x11247b68bc29f1f 0x231c77c837b1d0a 0x328a7b6c5731c56) (w 0x1be46a74ca3854a 0x12dc65182a5061a 0xc3437c8e9c9947 0x3dbc7c28e269a9f)))) (q (q (q (w 0x298c119895f1d3b 0x20727c8c1eb1a9e 0x15a42dc89d308da 0x3dbc7138b550a46) (w 0x353c29a841f1ee2 0x7ac7c882810536 0xc3437c85bf1946 0x78c7aa815c903b)) (q (w 0x2aca6a7c3250646 0x1a0c33e85ed1156 0x24c2db856913a6 0x31c427986be9567) (w 0x17b44078a190b22 0x120425386590ca6 0x353c1408ab308da 0x12947b88f6f1c4e))) (q (q (w 0x193c752841f01a2 0x16fc40e89c70a5e 0x1afe651830d0df2 0x12da40ec1811eb9) (w 0x844fe46bf8d7e 0x39242368cf09567 0xf143288a1b094e 0x10c50c8ab50ff2)) (q (w 0x16fc42482df01ce 0x31c617c841f0476 0x387407c829b1bf5 0x20746e782dd05be) (w 0x328e17c88c50386 0xc3437c8c7112be 0x33c625280d10d7e 0xa945288d4f0445))))) (q (q (q (q (w 0x353c26c4dfb85f2 0x5727aac2f9118a 0x14946058327177e 0xa6c64d8b8f1c06) (w 0x328c17c8dfb1eaa 0x33c451084a501a2 0x1be435f8c7103d6 0x36dc70e46bf861a)) (q (w 0x70c40e8dcf05ba 0x31a651c2f9118a 0x9ec2b3819707b6 0x1f8a678c2a114de) (w 0xd4c6fdc75f0b52 0x257c2948f691202 0xc3437c85bf083e 0x12046fc85b89eab))) (q (q (w 0xc9467f8d6302ba 0x3aa42534d6382f6 0x222432885271bf3 0x284420080e71156) (w 0x1ca2754c3c50cd6 0x3aa42af85af0796 0x8f47c48d63060e 0x14bc295864f19e2)) (q (w 0xfec06884a51eaa 0xa840bd8093083e 0xc3437c85bf0d7e 0x2adc3924729896e) (w 0x3e42408d4105be 0x31c4192815d0e4b 0x1afc150872905f2 0xc3437c84a507f6)))) (q (q (q (w 0xac5fe46bf81a2 0x159a394c27d082e 0x1892638cd4d09c6 0x1374027462589ae) (w 0x139420b44dd9ab2 0x9d420584ea89cb 0x189463e84dd0b26 0x2fe226ec3d518e2)) (q (w 0x20ec20a46258796 0x28c41b28b5f0aba 0xd2c22844158996 0x20ee271864e8abb) (w 0x28c605d80c302dd 0x28564e883871429 0x2d7e18686f9154d 0x36da638c17d1e89))) (q (q (w 0x28844af4cf18462 0x3aa618686f91b6f 0x2c142ccc59909d5 0x9bc0e48d6d06d6) (w 0x9be16f82e10472 0x39ca582c3051f09 0x3a741388f45980a 0x1be42df8cf51d4a)) (q (w 0x8742a44f55861a 0x36942898f5d8a46 0x3c327c2c1c30f86 0x3a7674e8e271ede) (w 0x2792786c56916a9 0x3d747c8c0cd0012 0x70c2898cf51d4a 0x3e12289c5bf0a52))))))) (q (q (q (q (q (q (w 0x3a942948f551d3a 0xc3437c85bf19ea 0x5b450a8a1c9d3b 0x30c05d83d5180a) (w 0x129c23688951ce6 0x23c09687f90ca2 0x39cc1ea8728942b 0x14a474e82a1142a)) (q (w 0x1be42df8cf50a56 0x11645014a15861a 0x10c0e785231d3b 0xbe450d8b6f05be) (w 0x16fc67a8a150476 0x285618686f903d6 0x3c0c380091ba1 0x1afc50a84b69ba3))) (q (q (w 0x328c1508d369eab 0x7ac50a8f551947 0x70c7b84a158d7e 0x8ec67a8c049a6f) (w 0x357469b8ca30b7e 0x7ac0e18a15084a 0x34418686f9094a 0x3db426e827c942b)) (q (w 0x1376715850109be 0xddc2708ae508a1 0x3aa269bc413082e 0xc146a74f55942a) (w 0x16bc44a86249f0b 0x242c7c280cd1ac6 0x18961ea8c0518fa 0x1892397c72f19fd)))) (q (q (q (w 0x193c7528e730186 0xc3437c84a512be 0x358e0f585348c4b 0x1894138864f1e89) (w 0x3d5450a86bf01a2 0x105c1bb84508c4b 0x2b942b98f458826 0x193c7398c7d07aa)) (q (w 0x3e4e2b98a7c9f0b 0x1afc06884a51f09 0x18947aa830d0df2 0x3d5650a895e8c4b) (w 0x2b947c2c3d51e89 0x3e5e1f68a1c9f2b 0x16dc2dc85830a4a 0x25d46d585829f33))) (q (q (w 0x189631284b69b57 0x3844501846d1041 0x39c18686f90b7e 0x212411d82df0086) (w 0x2c94317482185f2 0x10642128d5d16f6 0x14d4708882119f2 0x16fc06884a503d6)) (q (w 0xb7c021830d0df2 0x208617c88490476 0x286c74ec1dd1d39 0x2084297864f039e) (w 0x8ec42482df0086 0xc3437c81eb0b7e 0x208631282f9142a 0x36ac7cdc9bd0b6d))))) (q (q (q (q (w 0xbf408b8a029f3b 0x373c0ae81d903c6 0x9f40d88dce85fb 0xbe44628d1904f6) (w 0x3e861508f909f3f 0xa9446282fd14c5 0xbf617c8b7514a2 0x45c2468efb15e9)) (q (w 0x101c6a082f9118a 0x6e40ae8d590866 0x288425282fd02f6 0xbf617c8a5116ea) (w 0x24bc17e8d4f1f3d 0xbf617c84a5054a 0x9c46f98f9d1ec9 0x14940ee82dd15ea))) (q (q (w 0x380c5c78c9b1a32 0xbe44628cf105fa 0x20840f5830d0df2 0x189435f80d1142a) (w 0x87c79142fd9eaa 0xa9426e85be891b 0x1afe553882e8c4b 0x2eb2410c2fd1a75)) (q (w 0xb7c16e827b00ea 0x1b4c11d8ded05f2 0x24bc651882e925f 0x24be17e81eb1042) (w 0x212450d8e9d05bd 0x34a450ac2f90476 0x326437086bf0c9e 0x2084497829b0542)))) (q (q (q (w 0xbf618686f905fa 0x1afe014840b13f5 0x3d5a410c1e30445 0x2d7c754492f8786) (w 0x2eb601581a696bf 0x34a65318d8f1aed 0x1a4c7c98f831651 0x3dda594c2a3118e)) (q (w 0x135c2af8339116e 0x15cc594850109fe 0x3daa594c2a31c56 0x1be46a7c5bf0a56) (w 0x16a441e4d8f861a 0x363c4268d8f1d3b 0x296459485be9b1f 0x34943664a598546))) (q (q (w 0x6fc073885e9653 0x3872754c2df1a4b 0x2d6c2718ae7119a 0x16fc11d8b191092) (w 0x3bee68c82f9118a 0x764501811715e9 0x3bec65182231042 0xbe4192815d1a32)) (q (w 0x3bec10f89669df7 0xc3437c84a503d6 0x3bee6c78d1905fa 0xbe44628c2309b1) (w 0x3d560588c2a89b3 0x3d5413e89bf034d 0x16fc22d8535020e 0x764501823915ea)))))) (q (q (q (q (q (w 0x13641118821119a 0xc3437c81eb16be 0x2d7e6c78efb1a32 0x3e7c06b8d591c05) (w 0x5ec0be82f9064a 0x3bec0d88b190372 0x363c68c8b5f043e 0x8ec754884896bf)) (q (w 0x328c4b34ea985f2 0xa8c6c781eb1d52 0x13624b3c2fd16be 0x2d7e68c8aa7043e) (w 0xc946ac80d71f3d 0x20ba651c2a305f2 0x259c34782a316be 0x1be40f582fd1b1e))) (q (q (w 0xe245f542fd861a 0x107c3df4967866e 0x35bc3de4b5f8d56 0x3aa63268b929b1f) (w 0xf54080890b19c9 0x1845c386e89df7 0x69c6614061807a 0x2c740a14b87800e)) (q (w 0x3cca7aac0c1170e 0x1746ce426184c2 0x378e24c8de29b3b 0xfd26ccc4a31b31) (w 0x124471e43f5898a 0x3c061328f009c7b 0x21aa6d3c0111b4d 0x125c725486b8a62)))) (q (q (q (w 0x3b962998ee49c97 0x2072799c2f91edd 0xd041b9481d8386 0x36ce03b8db286e7) (w 0x29da08ec2b30239 0x14c46074a778462 0x34462de8d10981f 0x13da793c1811e4d)) (q (w 0x6044c844bf897e 0x264611f8e1889ef 0x1c9254dc9931535 0x116c17047258602) (w 0x12862508f549c33 0x375a6d3c0151b4d 0x127c20a4dd78536 0x3d560208c34882b))) (q (q (w 0x3dbe05e80b702d5 0xf741f5834b1629 0x16429a4b1599b6 0xfc11c826f0dd2) (w 0xb842df82df153a 0x9be42d80c107f6 0xb7c0ec82311ec5 0xb727c1c2f915ea)) (q (w 0x326c0f181cf1ec6 0x3e0a7d1c2f919e2 0x3e0e68c82fd0206 0xcfc61d804708d5) (w 0x16844c2857d0892 0x8e40d881b90b3a 0x2bd416f8eed1c3a 0x34640a682f9118a))))) (q (q (q (q (w 0x3e0c0e187310206 0x1be425281eb1a32 0x387261dc2fd061a 0x326c5a88f8383ba) (w 0x30ec150829b054a 0x30ee17c88c505fa 0x3e8a6e1c0cd1b85 0x30ec679832716ea)) (q (w 0xc3437c81eb05f2 0x1cc47014c3b85fa 0x30ee61d84b699e7 0x322664485a71069) (w 0x3e8e18187311b11 0xbe47d2c23b1445 0x3ea64b384669f4f 0x3e9c426ce9d1099))) (q (q (w 0x353a74ec2fd1876 0x30ec18686f91f4e 0x1eba61dce9d05fa 0x193c7c44d4f8776) (w 0x73a7b6cf6d1d3b 0xa6c3e84fab83b2 0x3eb622c89bc8fa3 0x16dc191839704de)) (q (w 0x36ac6798c9b097a 0xbe44628fa30182 0x30ec25b82f91f4a 0x7ac18686f905fa) (w 0x3043278f9484df 0x9bc25282fd029a 0x36dc61d830d0df2 0x3e7a137c30d0df2)))) (q (q (q (w 0x33ce17c88c51f42 0x33cc0bd851309ed 0xbe44628cf1154e 0x9ec6b0872899e7) (w 0xc747818f908e53 0x1ca66d587290542 0x362413d853d1841 0x2074394829b0606)) (q (w 0x3e5467985bf138e 0x9bc0a684a50c9e 0x1be461d82fd0182 0x9bc55381eb061a) (w 0x3bb2137c30d0df2 0x1ca60608f9f0206 0x33ac20b83a70b7d 0x3403d807f10b6))) (q (q (w 0x369c3948245000e 0x304152827b07f6 0x3e4a1d3c1c31f46 0x9f41d385bf09ba) (w 0x53413782a50386 0xc3437c84a503d6 0x9be17e8c3b0182 0xc9419381e315b9)) (q (w 0xe9e3e882f91936 0x128458e82a11619 0x18226ec0c10286 0x50c1d384dd163e) (w 0x1ba2030c0c1027e 0x50c01e8b0d1b26 0x2b821d3c0c1027e 0xf437484dd87aa)))))))))) (q (q (q (q (q (q (w 0x50e060813f0286 0x50c1ec8d37170d 0xa8406080610b7e 0x1282030c3a70546) (w 0x12861d382a1154e 0x128428984c918f9 0x18447e8cf31b9a 0xe9c15080c10fa2)) (q (w 0x30ec13783a7054a 0x7ac25286f905fa 0x169c3ac4061861a 0x12861508d1884df) (w 0x144e03081511e59 0x3e02394c5a90f91 0x1840a885131f4e 0x9ec76782788a27))) (q (q (w 0x2c3670586de95bb 0x1a0a58ec5131a55 0x233414089d317be 0x10c66081cf0ad2) (w 0x8ec42482df037e 0x1b5c69d81eb05f2 0x1b640ac868f0dce 0x144c58e85bf00c2)) (q (w 0x2c7e0308f2c963b 0x3e0c0ee8f630941 0x326c4628af505be 0x11e475844a185f2) (w 0x7ac5c3ccf105f2 0x5725efc4b7163e 0x206450c4c218e4a 0xa8c6ae86a30b1a)))) (q (q (q (w 0x73c2b488cd0502 0xb7c0218cc101ce 0x1f3c17c823b1092 0x7ac3e48f7f0f6a) (w 0x1845ef85bf163a 0x73c0ee8db89877 0x8ec42482df0086 0x1a5c3544ceb85f2)) (q (w 0x118c11e8d1e8d2f 0x9fa679c56708ca 0x138c0b7807b00ea 0x33cc67180450c9e) (w 0x2b041e2846508c6 0x39cc7b884790d2e 0x5642df81eb19d6 0x2c745ef8c3b02ae))) (q (q (w 0x18947b645138a26 0xa944888b1f14b2 0x1406346258a26 0x3bb40e782391f3e) (w 0x296617c8af505be 0x11e45b08c391405 0x34640f58535163b 0xa9431281c30b7e)) (q (w 0x280a58fc4b70a26 0x11e458b89851692 0x325c42f81bf17ba 0x23ac39780e70afa) (w 0x7ac17c8d1914b2 0x18940a88609054a 0x12dc2898b1f0386 0x2c7e1528f8e94b3))))) (q (q (q (q (w 0x119c1e280e71569 0x34ec34b8e731692 0x157a5efc5270726 0x7945ef4c3b8672) (w 0x106425685b31d0a 0x2c7c0e188c70ae6 0x182415281eb14b2 0x144e31281510a26)) (q (w 0x1d5a312c29b19f9 0x28643724a599aa2 0x476440811c963f 0x184137c26f0f99) (w 0x144c19282f91146 0x1f4470183269103 0xc146444bdf8a26 0x22041508bdf05f2))) (q (q (w 0x1c9a440c5130fa2 0x21fc47e80611146 0x220628988810fa2 0xc146bb81b11ba1) (w 0x24445ba832905f2 0x144c3e88881054a 0x2f7e76887849103 0x1ef63de84210d51)) (q (w 0xc9417c88a31f01 0x322603085130542 0x212419381d91d19 0x221a67ec7d105f2) (w 0x3e047138d3788f2 0x322467e87d100c2 0x2282289c8810a26 0x263c3e6488188f2)))) (q (q (q (w 0x2d4448e82e09913 0x10743ac4d51838e 0x241460747578eae 0x392482c19f0a62) (w 0x279c1164c0f8a26 0x21fc072821b0a5a 0xcd41a18a80845b 0x279e0be8eac8687)) (q (w 0x118a540c2a118e1 0x37cc7ce4c7187aa 0x14947c18b6f04e2 0x326c701817b16b2) (w 0x231467884a1171e 0x35866078cf185f2 0x189619386251c05 0x10c3278a15039d))) (q (q (w 0x369e11d884905be 0x13626b0c2f91ac2 0x261c27b8e8d0536 0xbe46b08da705f2) (w 0x380c0fd890e89b3 0x4c40f44d6185f2 0xa8464d84a11f06 0xbe44628d191b12)) (q (w 0x375c09782769b4f 0x85c7018dcf1c26 0x23146d383210426 0x30ac46d4da785f2) (w 0x369c0f58c210162 0x9dc03a890f0396 0x380c70983211bae 0x136410b82131b9e)))))) (q (q (q (q (q (w 0x16e246dc2f9118a 0x11e458b890f9692 0x1d44c288db163a 0x384c6eb858104ee) (w 0x85c701872f1b9e 0xbe446283210426 0x11e47cc432189b2 0x3a342df85331aa2)) (q (w 0x34646c482a30542 0xc8626c82f90642 0x7a41388df306e1 0x326c2508f8316de) (w 0x358468c8d890542 0xbe446285bf0a66 0x7a4190862483d3 0x362a0f4c4d905f2))) (q (q (w 0x261c10d852d17e2 0x71c5378e8c8643 0x21243278ae7040a 0xc840f485bf0476) (w 0x7a617c88c509b2 0x11e46794205896e 0x8147c0864f0643 0xdc60f480e500c2)) (q (w 0xdc2250cab114c5 0x55c0a884a10ab6 0x184191872f1f02 0xdc610281e901ca) (w 0x2b9406081511f09 0x26b424144d98c9e 0x16dc19c82710306 0x16062af856119fe)))) (q (q (q (w 0x193c190c3d50641 0x149402483988c4b 0x19ec24186e9073e 0x237c4d688bd082e) (w 0x9c411e855b019a 0x55c31240498992 0xdc415184d91f02 0x7a4072851300c2)) (q (w 0x5447c04371840a 0xc847c0439f80c2 0x184327839f09b3 0xdc418380e50a26) (w 0x13621b8c20503d2 0x1841d38325060e 0x193c0f480e50a26 0xce466c8a48873f))) (q (q (w 0x16fc26480490ace 0x12471285808093 0x14d41cf82a11f02 0x39428980610c9e) (w 0x1f4410285bf03d2 0x122c259404986e2 0xe7e4af8f8086e3 0x16fc29981e902a2)) (q (w 0x4046cd43a78092 0x85c10081870282 0x193c75283a70652 0x35cc10285bf1556) (w 0x180471342018092 0x80414d82a1074e 0x82a100c04903d2 0x10743e5420b9a2a))))) (q (q (q (q (w 0x1f221d3c7f30f7e 0x1d5c3b344d98772 0x33cc1e28ac08b03 0x39cc69d869708f2) (w 0x193c0ac81571ee2 0x8142df8533073e 0x8060f480490402 0x29647b885a90f79)) (q (w 0x1f446af8e268c4b 0x7a4100867b8c02 0x7a41cf42018092 0xe7e02485bf0a66) (w 0x193c0f483210409 0xe7c0ab81510402 0x12602481e90cf6 0x394100c0611f01))) (q (q (w 0x12da1cfc1e9040b 0x193c0a881570642 0xe7c0f480e50a26 0x1f4447e8e26873f) (w 0x1240f4839f10fe 0x28d2024c049181a 0x1245108cf10a26 0x28c42ab841683d3)) (q (w 0x33046078a1509c2 0x212416f8043039e 0xbe42df81e90476 0x33f20f4c2050092) (w 0xc9c1928e030542 0x2e1a1cfc7d105f2 0x12dc33dc1e919d6 0x11451884168eaf)))) (q (q (w 0xc84232846309c2 0x16fc190c3d508f2 0x19ec07285130eae 0x7a4024815102ae) (w 0xf642728cc28cf7 0x16fc19080c10286 0x19ec1cf80e50a26 0xdc43ab81e90092)) (w 0x12466981e90cf6 0x24c049154e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1522279351851835399),(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,80273610948714),(15,103375185313602399407587406),(23,8228094636420823924904),(27,1062970472096981131),(29,13624508557),(36,136354341593271),(38,584369360696268336208670851210),(39,133605160050886),(40,601696894284332867983982583872),(48,106115153797167),(49,113261375897743),(50,963870386419859607),(53,103375628089503363965288518),(55,65289816507438526505386137),(84,7932973744041330139274),(98,549710667370013839713662861458),(100,1085485721589465289),(102,1026919683100868776),(114,1425454),(121,1094496770006950035),(141,995398333932773533),(142,564568668182714901414043451545),(155,8228117154968917844127),(179,11289920815357093109778),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,14905419600110310195234),(186,873791246241448070),(187,873793445264703622),(188,873797843311214726),(195,107214464712872),(210,71939609680754869359984774),(211,1035923583082487942),(212,1049465169229701263),(214,7158165463548002771082),(225,16712081601),(226,2170465435547780508135207559380998),(230,102266259734699),(231,95669055742090),(232,102266125508746),(233,4787153802824199158615904850509962),(246,130857454854339),(256,1008912431886819375),(258,1008912431886819502),(261,8781487945385206186150),(272,8892371096001964409006),(274,131954281685166),(275,767614105156092543089858887702),(278,8892199938872944361518),(279,1522279351851835410),(288,837769598330101906),(289,1089971177462849682),(290,1089973376486105234),(296,103916131229862),(302,1035945575462789254),(304,134700644655253),(311,133055940870240),(323,3210026233591257939999),(332,8412544060560386654376),(344,136903694655641),(351,1116998273120780440),(353,1116994424628682904),(376,247606446115881701997610811420),(379,869297544769020057),(382,869295344000442415),(391,2398346976348290105366),(414,1805998431794724930),(417,614085967522769793692819022007),(422,8191282208666905895050),(426,1504250109599760391),(427,1468229558850871302),(438,1035945575865450695),(439,963883583378350214),(441,1071983169514365133),(442,1035945575865442438),(448,1486246156249423882),(453,113263389532298),(458,116009685147786),(463,9150666030585929457824),(464,7933032281490435760271),(467,9150666047630171045977),(469,113813011087502),(470,9187347846252058771629),(474,123314898163171308555853890),(483,19109680895795185690650148076645335046),(485,120960373612683),(494,1089988771796639890),(506,133606300901530),(508,134702188167317),(522,5030639293109037827459080837816470),(525,960671696029296936800586317853),(531,8412728726839155589314),(532,9187505488733838868674),(533,8412692696941886718105),(549,1117015867454570648),(551,819754099772031030),(569,3689767695691844960284),(577,1026944424931295426),(578,8412728729037172129949),(580,75264044999740252650471581),(582,1085498367583723689),(592,8486331036855090684078),(603,1982650),(605,1022413884181561479),(606,1982691),(607,36271648864090106494255138),(615,13208413754460270772294),(616,8539496118570289373311757392994342),(620,123152886480975),(621,8597223194669492920498),(622,1094496769671291015),(628,1085495069049110694),(634,1621357445551800360),(635,1117025764669620397),(637,1085494518957662409),(646,1117024664621465800),(647,1117024664621465768),(648,1080992019110232232),(650,1117024664621220008),(659,131957301805228),(678,13208395741161340067878),(686,9150593986187239162008),(696,1675403390463148084),(698,1121529913046376658),(704,9150593984536695742522),(705,1117027414004367540),(716,72544072590572630381633702),(736,14351864145614343323654),(737,4464580488031405129753),(738,68915671624570731414896779),(739,14942159955973048975366),(740,15089733908562725388294),(741,15089887040847405711394),(742,3449143),(743,3481969),(744,3514655),(745,3547439),(746,170978420686904),(747,927844337978490958),(749,3350805),(750,3449113),(751,3514649),(752,3547417),(753,3416349),(754,1026924631440031898),(757,1121530462063755417),(758,3547423),(759,14499591230488700059682),(760,14794739135668052885538),(761,3187015),(762,8523395679382683197575),(763,8228094636420488282251),(764,508966138500472874),(765,252231818856939542),(766,3481903),(768,106114617548960),(770,3055923),(771,170980568432728),(772,1121520015226888345),(775,3547447),(776,783706608773414958),(777,103908211154966),(778,711649014735487006),(784,3547457),(785,1824012830304206914),(786,1117010367815549017),(787,963870386016215063),(788,1089951383434608754),(789,1080944184179867760),(790,1837523629186318402),(791,1116972981198831736),(794,3383631),(796,3481935),(797,3514703),(799,3187027),(801,1860035030454681622),(802,188571546370118),(804,3514711),(806,9003105614086855344295),(807,1884387),(810,3514721),(811,16040878255),(813,3383655),(814,3449191),(815,3481959),(820,176478126571608),(821,136355885244595),(823,1040453573605965959),(824,69823878667341090608521391),(826,1801504180029521972),(828,16711983320),(831,4464580488581832212536),(832,1949921),(834,23018872892),(835,136903694680245),(836,1099011912359174291),(837,824251651682672790),(840,684627416971264024),(841,9187573055373639614641),(843,12483493912),(863,119310837670039),(866,9150404801458388541468),(867,1441187618846343197),(868,1121528809910419486),(884,67103315912804819283296390),(886,819735405792378934),(888,837749804301860922),(890,864771402066083904),(891,252231819058208793),(892,1004403328727646255),(893,927821796849270862),(895,963869287847886934),(896,1008886590141939808),(897,64080595611984007657504902),(898,95669055742107),(900,116011027513491),(901,72539681625894415052931112),(902,157236001497113),(904,8966144562597096276107),(906,1950089428668399638),(908,9187505493132355059872),(914,1089993169977172125),(915,1008905284121591904),(916,15033172027),(917,15101264079),(918,9187564047074202427597),(919,134156526256305),(920,131953543487662),(937,132507124605101),(942,7896044219949998620695),(946,68915893003518413156712602),(966,4464634531228745654297),(990,963853891262038105),(1000,106115154485408),(1002,1876083),(1019,1117005965339533409),(1020,3383583),(1021,3210026235790281138202),(1022,176473696845846),(1023,8781650092016033685643),(1024,9150621011627119288416),(1025,23018872888),(1026,19260776508),(1027,29058670648),(1028,24092614712),(1029,3210026233591257882650),(1030,102816283074587),(1031,3449209),(1032,4464621029226359300152),(1033,544999333566095416),(1034,136905372827879),(1035,3383599),(1036,3088671),(1037,25300295702),(1038,133057081778349),(1039,13872496542763753201752),(1040,1080994214576505000),(1041,23689682966),(1042,3088695),(1043,1896081971361808440),(1044,8191286701271417012363),(1045,36573843430029008950460454),(1046,36574286196931022469922886),(1047,131951999328286),(1048,28186255416),(1049,544999332492353592),(1050,1089970077414260850),(1051,21542330410),(1052,100617260548153),(1053,16040878247),(1054,16106995809),(1055,1071978770997665931),(1056,1071978771870507147),(1057,1360143716006092842),(1058,14965915678),(1059,8781650092015765217415),(1060,1094478076094898346),(1061,211692274780987414),(1062,16107651169),(1063,166033168457775),(1064,101167352135703),(1065,68916963040788673358667911),(1066,39881627086777164891029225775240962187),(1067,1360200349646438447),(1068,8965991420966902775942),(1069,968374535870169230),(1070,11437526296992653131814),(1071,25841342079002),(1072,157233854013465),(1073,837771247731761298),(1074,16375980203),(1075,121508920557632),(1076,15101296800),(1077,1044962122311065775),(1078,1121523864993988761),(1079,136905506832562),(1080,851216067459276822),(1081,35738154688534),(1082,869297544836251801),(1083,1013431975439237273),(1084,963850593868234838),(1085,6752269527285920612500),(1086,2892097),(1087,1085473625350676640),(1088,1876193),(1089,8412728729586525012121),(1090,8412728721340187803801),(1091,120959232483488),(1092,13893214362),(1093,1843360),(1094,292766964886396966),(1095,125906967806108),(1096,1076465869292830766),(1097,878304192523108507),(1098,14899970243),(1099,3383607),(1100,4464634531777360658488),(1101,1121528812863299737),(1102,8191322730068435910791),(1103,1292563883072208918),(1104,1876188),(1105,15101313184),(1106,3449175),(1107,2810143),(1108,3579060201952221806617),(1109,3383639),(1110,3088727),(1111,2547999),(1112,1292563332980850710),(1113,9150548936445525671993),(1114,1040432131183337622),(1115,125359158264002),(1116,9150593984536427307062),(1117,9150593972441799458873),(1118,968389382498336903),(1119,31133086873890274500886550),(1120,1747451636638908482),(1121,1013412731167121555),(1122,1876156),(1123,136905506881720),(1124,15973753047),(1125,103366643761291),(1126,869297544769192109),(1127,133606032556210),(1128,16309330098),(1129,106115422896282),(1130,103366643826827),(1131,436899747295928380),(1132,999901932284985486),(1134,116560246309013),(1135,122060220686486),(1136,932341340804694166),(1137,14899863727),(1138,1085473625686343855),(1139,136905506963634),(1140,35738154819622),(1141,15503990991),(1142,2066283061724846440470),(1143,75264524615086170575487160),(1144,8781650096414415986830),(1145,136905507012824),(1146,8412728729586927943840),(1147,2744607),(1148,1085494517078286505),(1149,2941271),(1150,132504104575136),(1151,1044962120432017583),(1152,396364600662286361),(1153,1040432130981970062),(1154,1040432681274704047),(1155,13208413754460270542886),(1156,35737886253078),(1157,16309330130),(1158,25841073643542),(1159,999920077649846460),(1160,16711983288),(1161,842274297670213779),(1162,1085498366644265136),(1163,35737886384166),(1164,27649384504),(1165,20871389240),(1166,8264983606673487913112),(1167,1085469226834452649),(1168,999912930018713735),(1169,8781650096414415773831),(1170,8191070527389791625366),(1171,7933032288087505485959),(1172,130856783569091),(1173,4624939099997534921142493311606934),(1174,8412683687543608770754),(1175,1080962878159519841),(1176,1071986465498284129),(1177,8781650092012610896007),(1178,102816753819802),(1179,292764765796057110),(1180,8965959893570152513674),(1181,7121280982050149761170),(1182,16616688737389691836617105506075492358),(1183,1693481561117065272),(1184,13872496542762679066649),(1185,102816283836477),(1186,55616823422433217888854151),(1187,1116998267818156087),(1188,35738154819626),(1189,175934544551992),(1190,15200959387733858983992),(1191,8265136746105329164440),(1192,1116976274834137143),(1193,8191327264457543041159),(1194,999920077649698975),(1195,13872496542762075086873),(1196,13208332681418425950255),(1197,16107962574),(1198,175929981149239),(1199,16107815009),(1200,13872496541113814548536),(1201,564565645204083073239156465814),(1202,1441272834889883704),(1203,7637866378407462453382),(1204,7084261359569871495198),(1205,9187383873397796814996),(1206,1116999922856960055),(1207,8412715212191110332610),(1208,131956429406286),(1209,8929066404873044705419),(1210,1117027414004408500),(1211,1445686270402904086),(1212,2398346976349900914710),(1213,14765433011),(1214,999920077649698963),(1215,8781492448434943377550),(1216,932341341543014542),(1217,9150675061427435962580),(1218,1103514963975757970),(1220,14764843069),(1221,132506990731465),(1222,102816283967647),(1223,133057014022241),(1224,1099011912291958931),(1225,14899765402),(1226,34458075586179676921937938),(1227,1693488158186602552),(1228,1612416766616289350),(1229,8264825944947636494359),(1230,113261912268854),(1231,11806758478171301486648),(1232,842270998531358858),(1233,134155184119995),(1234,1013431976714739923),(1235,1116998270905163831),(1236,122059683881103),(1237,74962293218733707289534664),(1239,133605830910133),(1240,131954280882240),(1241,133605092835482),(1242,999912930287149198),(1243,133605831123122),(1244,8412728729038313152706),(1245,999917328870465671),(1246,68916963067816319242567830),(1247,999912930287083655),(1248,968376735967305887),(1249,1013431976446288075),(1250,74962293218737005958824105),(1251,16175055055),(1252,100616656593031),(1253,1013431976714297501),(1254,9187505493132019597506),(1255,1116998273120706712),(1256,122059885224090),(1257,13872496542762007986201),(1258,68917073752787110241861826),(1259,7084382990303170535576),(1260,7084382990303103352984),(1261,75264635363109006095352008),(1262,1693488158186733624),(1263,1085489569880162502),(1264,1121529914052772009),(1265,69519986937908557633470598),(1266,8486326530506415587462),(1267,8929061902373466005673),(1268,1080970025589129376),(1269,391843957598208031),(1270,74960522106096258303393944),(1271,1441187618913443865),(1272,136905573081145),(1273,1094477526070542490),(1274,869297544030929050),(1275,1117025764334338265),(1276,1121530462131003561),(1277,977398780709625990),(1278,1094477526070509718),(1279,1094496769738989718),(1280,131953072922670),(1281,129757137608891),(1282,355825057190371354),(1283,1094498969164882074),(1284,1585320401323089945),(1285,16376406204),(1286,136905573990569),(1287,999917328870744214),(1288,3247018815222519644182),(1289,4464548965584940228639),(1291,6973675491067398676618),(1292,1288077324264357913),(1293,1094498968359362743),(1294,999920077649854668),(1295,252231819058208790),(1296,15503966415),(1297,103366643826847),(1298,1121528814340202672),(1299,193528878342232),(1300,131406740816032),(1301,8412728726838417309849),(1302,544983388029968409),(1303,134702725243050),(1305,1099011914909311159),(1307,1080990369305968814),(1308,1396214294534086678),(1309,1292563883072307222),(1310,396364601467592726),(1311,569519823323580325634753282182),(1312,3247018808627060531226),(1313,7600977404305299882138),(1314,123159128227894),(1315,1035925232752582790),(1317,564568667887566996233616277582),(1318,123623216985055448724135965),(1319,134156526518476),(1320,1121502422705299632),(1321,999917878962176135),(1322,1071978770998050951),(1323,123709958094937),(1325,1950088878576943126),(1326,576949579732942313738684973250),(1327,193528609906780),(1328,1121520017173348567),(1329,8486331036855090659496),(1330,1288077325875011610),(1331,1067476821644869837),(1332,35365286531782856464154676),(1333,824256049930616982),(1334,3579082729849721864214),(1336,9187550532427432263849),(1337,589329584920792354225089265858),(1338,8781690634858376126599),(1339,8966135536155247419546),(1340,1121530463808970968),(1341,136905507045596),(1342,9187577558973266985127),(1343,8191327264457945694343),(1344,8929264569304701395113),(1345,999914579554689163),(1346,11437373169657520209951),(1347,16309387477),(1348,8191160601031942029459),(1349,9003074082841747325122),(1350,15101296856),(1351,123157517049910),(1352,824246153117778006),(1353,4464634531777360658457),(1354,175926222970905),(1355,101167352135815),(1356,136904298954967),(1357,8412715207792929251482),(1358,95669055742095),(1359,35738087710751),(1360,35737886253082),(1361,1049405239536918584),(1362,72846562344876531941646392),(1363,16175128798),(1364,235851754471512),(1366,391848905467682847),(1367,120960038035644),(1369,8965959893569615552647),(1370,3247018815222519644185),(1371,122060086411418),(1372,12618009843415447429145),(1373,71938244450550581296488618),(1374,238056951521336),(1375,396364601467592729),(1376,544983389170819097),(1377,113650833950840760916516920),(1378,124531166327372423488872504),(1379,12655457293009133510712),(1380,123709823844567),(1381,299616249371394748043229347865),(1382,463901001343295510),(1383,157234122448925),(1384,8855306451275415355552),(1385,1085473625619144864),(1386,75264487735107721721610434),(1387,122060555247643),(1388,9187541523577433555138),(1389,122060555313227),(1390,828762948695875615),(1391,1117025764334338260),(1392,999917328870269063),(1393,133605831123154),(1394,133605831139541),(1395,133605830860978),(1396,130305953980587),(1397,3579082729848245289016),(1398,19194372127),(1399,65289816507437976481112214),(1400,131953609941046),(1401,74962256325246109491724454),(1402,106115422830746),(1403,8966108527751958323354),(1404,995348849868660758),(1405,134156593627341),(1406,8966113030801762697370),(1407,157236001693727),(1408,103366643826845),(1409,1085498367919333545),(1410,132504104665261),(1411,1089975025887764626),(1412,8929066404872709161106),(1413,8929224051753341321418),(1414,8486430102296889712670),(1415,12618036865563303231567),(1416,8929188018558074314926),(1417,1117025764669882573),(1418,73148203404937372401549450),(1419,73148203431963372105089228),(1420,1094477526137757862),(1421,4464621029226359300121),(1423,86447125038209080540479513),(1424,21476352065),(1425,1121523315976560841),(1426,8523395679932774801543),(1427,9187505488733100589209),(1428,133053390503966),(1429,136904768413877),(1430,129757137559725),(1431,136903963140277),(1432,4665506392666770027599899760091270),(1433,8929070911221921120426),(1434,15101313240),(1435,1085498367650767017),(1436,842273746773524627),(1437,1121523865061089449),(1438,1121523315305275561),(1439,133605830877331),(1440,9187573053174482272450),(1441,16376365229),(1442,23689961528),(1443,1288059732078313497),(1444,130307027779789),(1445,9187573048775697686722),(1446,436899747295928376),(1447,8117513261617339646090),(1448,103366643761311),(1449,1094478076094898330),(1450,134156593365165),(1451,9187573055923261432008),(1452,869297544769175725),(1453,73450729886136926427553966),(1454,6715326495144419672203),(1455,8855401009271242760281),(1456,1089994819244777677),(1457,1121528264047395029),(1458,9039931532844889342146),(1459,8929224051753341280461),(1460,8781690632659353026761),(1461,9150648031032437604531),(1462,136903694672053),(1463,106115422896298),(1464,19194404895),(1465,106115422945440),(1466,1121502422705299616),(1467,1026942225639629000),(1468,999920077649633427),(1469,8966117537701804040339),(1470,1117015867454570701),(1471,851282596369686674),(1472,1094477525197996179),(1473,1094498969164882107),(1474,8781695141206782566535),(1476,1121523315305160857),(1477,1892559),(1478,131957301805225),(1479,9150675063623774535852),(1480,8781650092015966339207),(1481,1949855),(1482,113260301656094),(1483,75264561522086766211317954),(1484,1094493471136932041),(1485,614091408389992889366896771266),(1486,846779546028163211),(1487,131953609793590),(1488,65289927314005958895829145),(1489,113261912399926),(1490,123157516771382),(1491,131956429209654),(1492,1080963972637253686),(1493,1116992773347090489),(1494,1035937327380496551),(1495,4464548965583463874585),(1496,35738154688538),(1497,175937699938369),(1498,1441254696505524289),(1499,68917073752784910211891357),(1500,999914579554689183),(1501,102816485294234),(1502,599232802892890485976024080519),(1503,12550750365),(1504,4624946528242012137263275755946140),(1505,133605831155925),(1506,102815746990234),(1507,71939277553795349765021835),(1508,130855776895118),(1509,69520872399639044158505094),(1510,15973671119),(1511,122060556288147),(1512,113812742463647),(1513,1094478076094881962),(1514,36574175471422335722389542),(1515,15532703509397612847192),(1516,73450582312183234219262006),(1517,1121529913046163637),(1518,103366643761299),(1519,188030850195478),(1520,8523422699330979029146),(1521,222109201236019),(1522,999912930018713742),(1523,131956429013022),(1524,8412715212190976065690),(1525,7158165463545855164550),(1526,1103514961828012178),(1527,67102541172092063523791002),(1528,16174669997),(1529,29059538991),(1530,999920075032182923),(1531,6899906535768877908119),(1532,873796744135131270),(1533,8966135548799832473746),(1534,69521425950599287017750662),(1535,69521425950597084236374150),(1536,123159127662688),(1537,131956429406304),(1538,133605831139506),(1539,133605831139509),(1540,8966135551548611543186),(1541,131957301805227),(1542,16175055023),(1544,39549157744366023161490262293113553030),(1545,968391031765778567),(1546,1040455773166624934),(1547,846764701547470988),(1548,69823878766432928203858114),(1549,69823804979453883109982342),(1550,69823805015486530030190735),(1551,15369437304),(1553,1085473625619234989),(1554,1049460773398061206),(1555,75264635255000071962632344),(1556,74960522101592658407694488),(1558,23690829871),(1559,116009148244110),(1560,13557293213),(1561,127007485845639),(1562,599230082293228958457462407307),(1563,963870386017198219),(1564,131957301805233),(1565,134156727894211),(1566,134156727926962),(1567,529900905699019345577358123150),(1568,8486511180284925698087),(1569,8892330556458223648903),(1570,73450656256797614804582554),(1571,9187564047074940698790),(1572,968374537145409671),(1573,120960037912749),(1574,1049465171377447046),(1575,1040453573606457486),(1576,1035947225669755014),(1577,1121529913046163639),(1578,1121528814340243657),(1579,1121528814205788361),(1580,131955221282874),(1581,1080987069697228864),(1582,131956428636239),(1583,1080969470195392576),(1584,292764765795901465),(1585,391848905736118303),(1586,463918594066341919),(1587,3800425643785433899033),(1588,12617969311018801094687),(1589,3800425643785635618890),(1590,1080987070233231439),(1591,7600896314770914394139),(1592,1094496770007425226),(1593,1121530463204548777),(1594,1008893185533534238),(1595,1080987069696950302),(1596,123158188138560),(1597,131956429291584),(1598,134156727894231),(1599,1080977170870575134),(1600,67705675501939922743779378),(1601,9150620988537844391975),(1602,8412584591307564245127),(1603,564559297937638673671957897362),(1604,133057014923378),(1605,71939498793112749145948328),(1606,131956764057679),(1607,8818534574613599895727),(1608,1080977172481187894),(1609,113262180704314),(1610,71938244450550581296488621),(1611,131955221053470),(1612,810742502202261534),(1613,1117025764334076084),(1614,864790096045736000),(1615,58035339234529919429312576),(1616,824256600088977543),(1617,75264192429558412059443353),(1618,1085464278964977830),(1619,123158187860032),(1620,8191196629278802469006),(1621,123159128309824),(1622,4464634536726975152184),(1623,999910180568653971),(1624,1121530463808970936),(1625,8486466149785069477952),(1626,102816753819818),(1627,1071958427885191337),(1628,1008909133150576736),(1629,8929066404873380405418),(1630,133055941034098),(1631,9150675035035935285419),(1632,1099009713335787658),(1634,123159128260666),(1635,16108003425),(1636,15033253967),(1637,136355548954703),(1638,833262149740863630),(1639,1013397337601654926),(1640,9003105614084372316335),(1641,15503966383),(1642,132506722099376),(1643,1085494518353567920),(1645,999914579822854282),(1646,8191142586083341156487),(1647,16107962474),(1648,927848738575360159),(1649,837756402579759239),(1650,1094500068206264470),(1651,71637267540893617756922050),(1652,133606300901577),(1654,102264380407942),(1655,136355548954721),(1658,16175194339),(1659,73146911988722732079726738),(1660,136905507045564),(1661,7600878270131204579382),(1663,134156526256300),(1664,123159127982104),(1665,102816485359786),(1666,16106995791),(1667,117661569392726),(1668,13825294433),(1669,8228144160071323041926),(1670,1071953480082710663),(1671,1004399485672153223),(1672,67404772608979124358602918),(1673,1067475718978773158),(1675,1657391190910009447),(1676,106115422945456),(1677,1121528814205739184),(1678,8302025740549866750146),(1679,7490215850328657715346),(1680,136905036882101),(1681,842274847291981996),(1682,94018646433823),(1683,9187564044325960261826),(1684,599232499111769452597506064552),(1685,16241639454),(1686,1121502422638133417),(1687,7084401007449183862936),(1688,134156257861819),(1689,1099003666827329724),(1690,1085498367650685097),(1691,123708011552928),(1692,9003038038649485074613),(1693,12483543070),(1694,68915671629080378624622727),(1695,3579082729298489442329),(1696,999920077649698973),(1697,1117024664621359272),(1698,71939609680742224103784590),(1699,131951999180830),(1700,616566079173800141666003640499),(1701,1117024664621260968),(1702,1121502422369714342),(1703,131955220676705),(1705,9150404799260976144438),(1706,123709554950303),(1707,74959009283906837427200087),(1708,1121523865061171383),(1709,1117015863091470423),(1710,1117015867252736089),(1713,1080995317645164591),(1714,1085498367650685101),(1715,873790147602374790),(1716,136354475917432),(1717,7896134288640320413774),(1718,67102135172563114608607318),(1719,1008889886528970839),(1720,8929233021562488823895),(1721,106115221545133),(1722,1071953480082833547),(1723,8929061902373466046630),(1724,8892199937224012447774),(1725,1121522216330772632),(1726,58639839069350577686372486),(1727,122056126210131),(1728,15100805277),(1729,1008925627905581208),(1730,74960522106096258035064984),(1731,106115154485424),(1733,4827778044664619290737872855204008),(1734,7121276478999942758446),(1735,1008923974476578905),(1736,132507124932784),(1737,101167351849095),(1738,75264635363083714307678358),(1739,8781650092013953073291),(1740,1085481323139948679),(1742,932341339932188702),(1743,999912928475013255),(1744,73752592428678206977310876),(1745,71939498851661743459262606),(1746,1116991675178483832),(1748,132507124498605),(1749,74962440810696296556298390),(1750,123709823729818),(1751,8265136729060818509976),(1752,589328374592853540312551121064),(1753,103366643605651),(1754,846779546229653676),(1756,129757473153211),(1757,8929075414271926919334),(1758,132505916629165),(1759,1949911),(1760,1085498365570318505),(1761,8412584595156056244392),(1762,132506990280809),(1763,15839535292),(1764,71939498851661743459262635),(1765,133057014775922),(1766,124806650757288),(1767,8412557571359201657000),(1768,1026919682631073959),(1769,8412526040113757872262),(1770,869297544769167533),(1771,7121285486199667286183),(1772,869298094524981417),(1773,1121502422705234089),(1774,9150548930945954291766),(1775,15101190319),(1776,115462614106266),(1777,133605160050823),(1778,123615100178952994481725446),(1779,999920077112828061),(1780,6789226075724801294471),(1781,896317493198766215),(1782,1094477526137757831),(1783,68915671629080378624761991),(1784,123155906158622),(1785,1117008718682546331),(1786,8818584120807644610764),(1787,102816283967635),(1788,1585401225091489880),(1789,15436562534),(1790,616562149648323484972597002374),(1791,75263934283211826116313222),(1792,842270998262898835),(1794,1040432681274720431),(1795,69823878640316744065187990),(1796,589329282504815960585776996486),(1798,9187577554575019221164),(1799,1121521114201645228),(1800,1076490618572988554),(1801,102816485359770),(1802,133605092581515),(1803,9150512885652569923662),(1804,995407130697097386),(1805,98967590600810),(1806,1026919682631098536),(1807,927840490828922958),(1808,8486430115490425069607),(1809,837768498281513075),(1811,102266662387880),(1812,12987597822153831710808),(1813,136905507012792),(1814,16175186149),(1815,1103514415427723440),(1816,31133418915283601272815641),(1817,123160268374094),(1818,1121526065225236665),(1819,8264852966542716223510),(1820,25841342078998),(1821,28522668079),(1822,122601989398551),(1823,589316285113278448538756702378),(1824,9187406391946964574286),(1825,1099011913835569335),(1826,292764215704494102),(1827,8191327264458147258515),(1828,1076485117055426698),(1829,123708548309145),(1830,3210026233589647228953),(1831,8781442908838773768327),(1832,1013416029702013070),(1833,123159664533590),(1834,828762947891437703),(1835,123617129618052973334986786),(1836,1094477526070509591),(1837,11142869366088380375087),(1838,842270997188452399),(1839,1094496770007195795),(1840,1288147151776038938),(1841,1121530462734844057),(1842,8892294512816187367510),(1843,1040449175559077974),(1844,123159664312399),(1845,10552501464050776334367),(1846,15101075613),(1847,117661569523798),(1848,1085473625216540847),(1849,14362820694),(1850,1085498366912602288),(1851,132506990665904),(1852,1099011914708263090),(1853,596759038766603991151893938345),(1854,123709957578905),(1855,557140121178522127386953613368),(1856,9187577559522083152025),(1857,123709823795354),(1858,136905506914492),(1859,120958897037493),(1860,113647329078528383396937784),(1861,29058392090),(1863,1896143544348737592),(1864,1121502422705283232),(1865,75264635322574957832405161),(1866,950361788171845811),(1867,7896026205551489368087),(1868,73753441132027985081565363),(1869,1089998668676251814),(1870,616567590294172163505145585816),(1871,1117025764334076083),(1872,15839207605),(1873,75264487744095128357609640),(1874,133605830877365),(1875,972878684850651159),(1876,9003105609685251973279),(1877,8929287102148124500114),(1879,74055008477138236084945090),(1881,1441218405574606903),(1882,1080977173152276544),(1883,9150512902143969075257),(1884,851233662061707329),(1885,391843957598109727),(1886,136354408104033),(1887,122607761104950),(1888,770141377353998358),(1889,1090003065044353121),(1890,1099011912292032595),(1891,927847637990088801),(1892,16644980856),(1893,8781582520977380917383),(1894,5718882511755428683807),(1896,188022327369750),(1897,95661874184234),(1898,391843407305457695),(1899,1837523630058799170),(1900,175926222970921),(1901,3209985700644520189978),(1902,932341341543014539),(1903,1950106471098474522),(1904,108202661326189092844003375),(1905,806192165813674015),(1906,932341341542989959),(1907,977398780709625999),(1908,9187527987483609186358),(1909,126457662455905),(1910,869297544769151130),(1911,564558995484840857727816499354),(1912,12987624852547017867351),(1913,9187550532425552830630),(1914,1121517817747185848),(1915,3210026235790281293849),(1916,75264635291046463315312792),(1917,1094492917622554763),(1918,131948509667407),(1919,6789212565475876470904),(1920,711652309847171095),(1922,95669055742099),(1923,9187451419145870164116),(1924,75264561486037076122427538),(1925,15369650290),(1926,132503769030773),(1927,710634408962664680749537681430),(1928,1099008616173101229),(1929,188572083085343),(1930,990902980709662867),(1931,16242032718),(1932,1062972120223932594),(1933,131953878376527),(1934,136351992627357),(1935,95661874176031),(1936,133057014005867),(1937,1085498367583584425),(1938,1090003058870198351),(1939,1116995524207419546),(1940,133050705985670),(1941,69822624243699284918288522),(1942,16242180192),(1943,16242311280),(1944,131955221332032),(1945,12953559208),(1946,122609371717718),(1947,1022417731935420554),(1948,15052993577442286780445),(1949,113643491624268673533354039),(1950,1080949678986092572),(1951,14966071326),(1952,93698687838172068329078806),(1953,544971292730974230),(1954,614085967522769794793001386134),(1955,56826412996015096181678111),(1956,58639839069355527435075730),(1957,206716307021912),(1958,1121521663621824680),(1959,1121530463137489065),(1960,8966158054153451397289),(1961,1121530463137374361),(1962,599230082293161386320573096075),(1963,1080962878159519856),(1964,9003105606937009897652),(1965,1121529913448792245),(1966,132506721984685),(1967,1026919682966642856),(1968,75264598415575460902961320),(1970,16242098262),(1971,106110926061674),(1972,13825949774),(1973,13825949793),(1975,7158160953350030549130),(1976,16644522104),(1977,1116998823144915064),(1978,134156526297269),(1979,9187573048775898833064),(1980,1094506663464313004),(1981,1094498966950027442),(1982,12483739702),(1984,15033909344),(1985,1067478468093370536),(1987,75264635291042613279785112),(1988,616567590146598210915469172888),(1989,16107651184),(1990,133054732312673),(1993,9187573055373639614631),(1995,9039904516195531473100),(1997,604183656134306366123069112470),(1999,7121285486749557293206),(2004,549711876000568456122660438150),(2005,97318457401482),(2006,68916963067816318839513238)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576214,get4 s2576214 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576214 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31c00a80751af9 0x9e40fb82dc8287 0x7de0e38e1c83d3 0xc8619f83390685) (w 0x35d20f4cdcf03d1 0x278c4fe43438322 0x2d46b643718476 0x144e07b8a9a89cb)) (q (w 0x11c51985af08cd 0x19ee16f82e50c9e 0x1d5e17082ff0b89 0x236e0e5810705c9) (w 0x171233dc23b0cf5 0x5822e2c7570392 0x51409f803f178a 0xb7c11c816a8eaf))) (q (q (w 0x1f543ee498785c2 0x26b61538ba08fab 0x278e1e1867b1e5d 0x18ac50ac2391341) (w 0x18aa4f1c3c313c6 0x28d60838a31820a 0x29b24f1c3c313c6 0x11ac23383c508da)) (q (w 0x10742098e729493 0x2a443744a598832 0x278c7c54a6d81fa 0x14cc1d949e38786) (w 0xf3e1e785628767 0x2ce2537c3b91ed1 0x13943484a918176 0x5b40b582e489cb)))) (q (q (q (w 0x34416246919326 0x13945f5817502f2 0x3872272c3fb0642 0x1e42648b390322) (w 0x1df254dca1b1466 0x1ab2555c7790b4a 0x12da558c6a90b4a 0x284258ec64f167e)) (q (w 0xce41e281691cb2 0x119259cc16f1436 0x8ec7974b3f8902 0x3e2c0e582e5170f) (w 0x1fac54d8f209743 0xbec17f82e50c9e 0x18ac00a89870472 0xf0c4f18ba11f16))) (q (q (w 0x278c51a8f8a93c7 0x11b446b49e38786 0x2f160af80de9743 0xc5a3ffc0470ffd) (w 0x26ac1a74c0f852a 0xd0e10c83429357 0x30d2610c34b1355 0x261c615c047001a)) (q (w 0x261a661c99316a2 0x30ac1704b9d973a 0x26824c3c993130e 0xddc0704c2b82da) (w 0x32ce659876c99b3 0x33ae11d867b1341 0x11c678ceb905c1 0x8e43484cf388da))))) (q (q (q (q (w 0x2d455846919342 0x10742128f650826 0x2aac3488cf30832 0x33ce024846508d6) (w 0x33f63f385a50fc5 0xe2468ac3bb1e2d 0x33c26a8c4670d22 0x11b4253865917e6)) (q (w 0x26b45584bf39556 0x17145f98419084a 0x1f543488709186a 0x11f424080e50092) (w 0x12dc6798d5108ae 0x3daa348c9e3181a 0x159c0b689ad8712 0x2c74327899308d6))) (q (q (w 0x277c7b44bf399d6 0x22ac1ff835106a6 0x119c23684a70ca2 0xf141ea8e73135a) (w 0x26b64f18ceb1bf6 0x33c60bb81751c4d 0xf54739841d135a 0x264c6758b1d17e6)) (q (w 0x303432786911d4a 0x139443c469193c6 0x4140838f2889cb 0x40453649ad8d22) (w 0x26b425b4a6d87f6 0x1ec03e8566935b 0x185420e8b3880fb 0x124081810709ca)))) (q (q (q (w 0x26b434880e7094a 0xf14236846289cb 0x229432883ff094e 0x34ec09585e70ff2) (w 0x33b407380450202 0x14ac6fd8f6906a6 0x16fc20e869113c6 0x34ea272c4e51ce6)) (q (w 0x129c32c85ed0252 0x2ce421286969673 0x11fc4de808f016a 0x5b4022846308da) (w 0x30145368a1b1216 0x1294272832107aa 0x26b4327807d01ce 0xfa41a743218d22))) (q (q (w 0xf1e1e483c689cb 0xeaa1e4cb431b41 0xe0c4e646918052 0x8440db81f69217) (w 0x11841d549ad841e 0x2fce20c88109673 0xb92414c1011051 0x15e41e74ceb8396)) (q (w 0x28560828a14879f 0x30d2679c985149d 0x118a61ac00d020e 0x23c0924d51870e) (w 0xce419a840e824b 0xd2c1c98b0a9abf 0xf5c02086e89617 0x29b45fe814508ce)))))) (q (q (q (q (q (w 0x2ec5ff4a6d8182 0xe1c083846697fb 0x242e19b890a97ff 0x28726b0c3d712f9) (w 0xe0c2134d519aa2 0xe2461a4d89866e 0x36866c484ae9b37 0x38726d3cf011d2d)) (q (w 0x2e8c3a44db7843a 0x2fbe0818bee9c07 0x2872705c9c105c9 0x512712c34b07a2) (w 0x30cc0b74e59986e 0x357c60c4e8d8c9e 0x27642b04c19809e 0x24424ecc59f141a))) (q (q (w 0x3a5e0c2817f0576 0x3a12756c4f914e5 0x18aa613c573184e 0x2f2a07dc0fb01fe) (w 0x545fd4bcb8396 0x232758c33b0672 0x38e06f80e304b2 0x1cd212cc9a70e69)) (q (w 0x269e3678777159a 0x3ae604882891211 0x1ff2767c52d01c9 0x29e23fec9ef0122) (w 0x141c59d4f038aee 0x276e33c89da9ec7 0x1f3a5d0c4191741 0xd844294f6d8772)))) (q (q (q (w 0x3e165d583169eff 0x254a7c7c89f0251 0x71c06649538186 0x391c0624f91846e) (w 0x3c8e2948f229c8f 0x3e461708f9105bd 0x22327cac8591341 0x6547794f999756)) (q (w 0x19a454a4ef38a62 0x1e943b6873b0d3e 0x3e760aa84888cd3 0x13427d0c1cb02d5) (w 0x63c3a444d18516 0x227c0964fa38fca 0x3e962ee861a913f 0x1aa40c78091113d))) (q (q (w 0x30a2370c6e10fc6 0x1f8e17c8cff0e5e 0x21d24f4c9e913d9 0xbe4472821b192a) (w 0x36de10f8db69853 0x3d827d3c1b70d25 0xbfc5aa4f619b9a 0x2d4c02188489f5f)) (q (w 0x312405d816a9f63 0x6dc41a4fb384fe 0x16dc12b88349f6b 0xd3c2be8a0d0b3e) (w 0x1e743ee85210a46 0x30ee19d8c3a9f6f 0x29ec2b98521069e 0x369c3654fb99142))))) (q (q (q (q (w 0x18c0164da78c4e 0x37ae0158dea80c7 0x10127ddc5ed0259 0x27ac36a4fbd86a6) (w 0x1d127dfc7a30e76 0x3f063dd86df13d6 0x3f0e34789eb0d29 0x1b52449c8931325)) (q (w 0x63c44f4fc5921a 0x12ae255859e913f 0x3f1e15a82af1915 0x6a665281a90419) (w 0x1eea652cef5095d 0x2b3636b873d159a 0x346417c82af1665 0xabc46281f69deb))) (q (q (w 0x346417c8d2d1dea 0x3bd612d82ba83ef 0x2a627e4c3bd0fe1 0xa4c2e54a9988f2) (w 0x2cf44fd84ea9f97 0x12f427749fb8a02 0x3f3e04789089f9b 0x1f327e8c393069d)) (q (w 0x30c53f4fd38786 0x14145b24a7f893e 0x18a25b2c5a10b3e 0x2fdc1044fd58176) (w 0x3f525fbc1cb020e 0xee43e64fd58186 0x2ff624c8bfc9faf 0x31a7dac1d91f69)))) (q (q (q (w 0x34a7ecc005001a 0x24f27d2c3171f4a 0x1a4019801d0356 0x4b409581f303e2) (w 0x6ae12585ed0ba6 0x172249ec5291449 0x7c4034801d0066 0x205c096812b03e6)) (q (w 0x15f453c401d8ff2 0x20540f1893c8067 0x1d5e07f8756927b 0xc5225fc1af097d) (w 0x6ae31083170356 0x122512c4f11e75 0x25944e94f3b9ab2 0x179c3fc880f0c2e))) (q (q (w 0x185c5614965852e 0x2b0e2f387f9101e 0x22a562c6171589 0x47c1f9825301b2) (w 0xb8416f80390242 0x29a201cc0f5001a 0x129c1f1824d077e 0x187c40786550b1a)) (q (w 0xa5c18b8fa50c36 0xee425787cc8117 0x18140b340d987d2 0x14dc52740f58ae2) (w 0x4861f883ef0696 0x2fa44aa80e7163d 0x1f7456184b70922 0x1fd435682970f3a))))))) (q (q (q (q (q (q (w 0x109c21c843b0f82 0xd1c20c879d0fba 0x9361f783e90696 0x126450e852b1b7d) (w 0xfa41a580d10896 0x9341f781210fe2 0x2b0c09542538b0a 0x1d2c0588de8877f)) (q (w 0x18a41df82810516 0x20d41e580e705aa 0xbec4be8a1d17d2 0xfa41a38419096e) (w 0xfbc2db85b303ca 0x7ac126800307e2 0x1f741a582530d5a 0x255425b43f38f3a))) (q (q (w 0x1ab400183f30dca 0xfbc0f583e904a6 0x24c439424d849a 0x1d2a129c9550dca) (w 0xaa43f38093113e 0x167475686e50502 0x94c2de849d0936 0x12dc17d88350a0e)) (q (w 0x16cc0f284bd07d2 0x4843f885b705ce 0x10a43e083f107de 0x1ab43ce834b0fba) (w 0x48612687f5087a 0x340a126c4791fad 0x94e3ee88351b9e 0xfce24d84911979)))) (q (q (q (w 0x26b221dc10308cd 0x286c721865704b6 0x22ac200444b9bda 0x227e33e83c50c0b) (w 0x2c5258fc2391c01 0x336a681c23905b2 0x5a26f4c10500f2 0x9f413d819d0472)) (q (w 0x22b645689d29c03 0x299a321c6430cf9 0x14c42774a67889a 0x11e46798d5089df) (w 0x3ab62b48ec499e7 0xaa413d4ec58802 0x3f6e0cc89fa9f4b 0x1dc27eeccd30eed))) (q (q (w 0x116c1d546f98df2 0x3f864708cda9fbf 0x31ce2838c730a8d 0x2c9c44d4fe38b7a) (w 0x2cde59b85a09137 0x1b9a7f2cf130809 0x6e42a24fe78d92 0x246084fe98a82)) (q (w 0x2a746cb4c11801e 0x32d45994d97839e 0x141c0db8cd49fd7 0x3fb66d3812899ab) (w 0x3fbe0e780471869 0x3fc634c80950e69 0x2c5a12ccbab04b1 0x121c5894ff388f2))))) (q (q (q (q (w 0x3fde08a830a9feb 0x119c1e280e71421 0x35da7fcc3931692 0x29742cd4ffb8b2a) (w 0x11e45464ffd94f2 0x40062908a1c9fff 0xbfc5a8804719b5 0x33da801c10308d6)) (q (w 0x73267bc00d008e 0x2b6c1ce41cd9fde 0x17a44528639080a 0x2b6e57f80a10bce) (w 0x2fa41bf80e71409 0x29c27f7c89508c6 0x141c4798529097a 0x4b447b839c94e3))) (q (q (w 0x29c449e8e1e91ef 0x1c0a802ca790afe 0x3c00485211646 0x24f440a8dcd0026) (w 0x29c4264857f200a 0xcc27c852903da 0x169441a401394f2 0x148c66a857f1c36)) (q (w 0x23cc2a085a10b36 0x148c7a640338a56 0xcc283852b1c5a 0x141c7168f4c8e07) (w 0x1712538c52b0066 0x16545aa4cd581fe 0x2224598883e8b2b 0x2cc62be834f070a)))) (q (q (q (w 0x5dc59885950b3d 0xcc2828a710ea6 0x16d20bbc52b1c5a 0x291c5ee8cf91ff6) (w 0x12da2cac52b0a8a 0x1c0c538875319f2 0x5dc2ca8cbb0a56 0x151410a81d90066)) (q (w 0x14ac538875319f2 0x2ccc25b41778e06 0x1d4c67c854503b2 0x1656381852b14e2) (w 0x14ac3a98e35152d 0x16e422a85be9663 0x1654598824505c2 0x76467c8177000e))) (q (q (w 0x1c0c2a28a710ea6 0x167a0bbc0330a56 0x14140bb857f1a72 0x4c2958e2d0066) (w 0xcc24d89288067 0x1b1c35e40338a56 0x16ca0bbc7710eb2 0x1ea43c1859b1a4e)) (q (w 0x3d8c5b68e1f0a46 0x14b410a8c94848b 0x9142b98f168b2b 0x40042d942458066) (w 0x2d5417f82408d8f 0x15841588e4100fe 0x231c2b989d90abe 0x193c78b8033048a)))))) (q (q (q (q (q (w 0x2922009c0130066 0x2cbc70f4245883e 0x140427f88b71686 0x3c5c7b488f30ae6) (w 0x3442158c7a90f06 0x1db2381c2a90322 0x24c20047539d6e 0x30746a249298842)) (q (w 0x83a4ecc5bd15e6 0x2862538c5bd1b46 0x18842f68313101a 0x2bce17f8c4a901b) (w 0x3762598c5bd1a91 0x7a41914c1d8542 0x6141798dd5183a 0x31b623c8c6c83d3))) (q (q (w 0x12ce43b84850965 0x396243bc0b110f5 0x2aea43dc1cf153a 0x32560e382f50426) (w 0x1122693c2af1eb5 0x3bd42d04d398006 0x399c3d14d458b36 0x2d1a6a4c3bd0786)) (q (w 0x1cf436b8da71476 0x5447294a3b8d42 0x37660ac80029b47 0x8ac2f48e3b16dd) (w 0x369c14786f7025a 0x39cc3e1873d0d42 0xc5a716c6d70e46 0x183c1134837906e)))) (q (q (q (w 0x2c9c46342278ba6 0x38ee0a788849c6b 0x2b42720c4970005 0x1ed471e8159023a) (w 0x245a08ec7b90f0e 0x3b6417781730506 0x1bf43db876f11d2 0x4740f988170c2e)) (q (w 0x1bf407585c70786 0x398403485370f0a 0x63c0f985ff0ba2 0x1c8c566809d1b4e) (w 0x1a636b873d0996 0x1e8c3da84951f39 0x245c45983bd0786 0x1a435d82f70ede))) (q (q (w 0x1e1c7398acd1b4e 0x1cf40c784cb0f72 0x5445b940698e46 0x38ec3508a950ede) (w 0xef43d187b90f0e 0x185c03483c30f6a 0x39cc0c781f3102e 0x1eea034c7230e7a)) (q (w 0x2b52034c0691a92 0x47623e834b068e 0x396a0b9c07f0485 0x185c40b873d1a92) (w 0x1c8c0348281062e 0x48c6a48acc85ef 0x32fc7f545c78e46 0xef452587b48dfb))))) (q (q (q (q (w 0x292e3dc87870786 0x1dbc5258da70b8d 0x2fba2e3c12305ee 0xbe43c38e41029a) (w 0x1b5c73982f70ede 0x96c7ba4a4b8b8e 0xbe429b8da313da 0x368c1934a959ce6)) (q (w 0x292c54a8068959b 0xbdc3b785c70dae 0x78c67c8fea9497 0x1bfc5668a9583b2) (w 0x1b5c52582b5055e 0xbdc3b782f90b8e 0x2d9a034c0691ce6 0x377c73742f78936))) (q (q (w 0x34c2034c0691ca6 0x376c70e451f8a3e 0x71c67f8255171e 0x6042bf8cfe8b8f) (w 0xbec51785b49497 0x2d9e7508c9a959b 0x204a259c1550965 0x3982409c54109e2)) (q (w 0x3a3c30d4b7381ce 0x10ec5b98466997f 0x10c24e887a96e7 0xacc0e18e2d039e) (w 0x87c73982f90646 0xc8a6a4c0690f7e 0x247e17c821f123e 0xb840738b511475)))) (q (q (q (w 0x39cc17c82dd0456 0xa04159891f1a92 0xbe437f821f0646 0x247e03487bf1ce6) (w 0x1ed42a2852b1a0d 0x87458282c302b2 0x70c739852315a6 0x158a51dc0690f7e)) (q (w 0x341e4d18ad388b2 0x8dc6a4c57b1c26 0x3d9451d891f1b47 0x2b4c7c8491f9ce6) (w 0x39a251dc17d046e 0x393c02d87a31416 0x399455d81cb10f2 0x16dc3448a3b0dfe))) (q (q (w 0x1a2629687b90f0e 0x39ea43ccaf708d1 0x15ec73285790f72 0x39942a287870a5a) (w 0x3d94344857b0dfe 0x1a43df852d1ce6 0x4b404e8de48d13 0xb4c4db4ad38256)) (q (w 0x14240d4864f069e 0x1e1c29685471e46 0xbec7328f650f72 0x2bec03487bf1ce6) (w 0x14b473a80690f7e 0x1efc73982fb1cca 0x32fc18941a980d2 0x16b43e188b30a86)))))))) (q (q (q (q (q (q (q (w 0x39940d485690ae6 0x1a2417382fb0dfe 0x1a43df8e730a5a 0x6a648f876f1eca) (w 0x16fc24880031ab9 0x15a430d880f0b1a 0x22cc4ae85730f86 0x3d9439e85730f86)) (q (w 0x1a260d4891f0ede 0x357465fc0030b7d 0x195450587b5094e 0x16dc236895d0c3e) (w 0x31cc3e14e2d8b0a 0x1a82716ce2d18e7 0x38ee3da8003175e 0x2712581cb031515))) (q (q (w 0x16c45818e3b154e 0xb9c3dc878708da 0x6dc07049c58b0a 0x1a8420c8b038a8e) (w 0x1a862848baf094e 0x163420c8b031ab9 0x11c4237862317c6 0x1e143db87b50d42)) (q (w 0x187c32a861b101e 0x1a8628483130b0a 0x1a842578a2b1f31 0x9ac1a7808d011e) (w 0x193c0c78b8310ba 0x1e1c5538e5f0f76 0x1a43df87b90e7a 0x225c35d8e731eca)))) (q (q (q (w 0x1dbc18986170b0a 0xc73546a1923e 0x1a8424e84910dae 0xc0439189c515f6) (w 0xb9c18986170ff2 0x1cf403487bf1c5a 0x31cc48f876f1ce6 0x22ca350c0690f7e)) (q (w 0x1a843dbc28113c2 0x1a43df86ff0d12 0x1a260d4891f1eca 0xbec709870505b9) (w 0x39cc7b28689046e 0x1edc3df46898352 0x1a8648f8f6500d2 0x8ac382c91b04cd))) (q (q (w 0x39cc39e8db50f6f 0x11845b947b98ede 0xb945fa89a0938b 0x15842b385af138a) (w 0x1fe444b82670456 0x1ee417383130c2e 0x26bc0c786ff0d42 0x16f42948cf50f76)) (q (w 0x1cf40d487230d12 0x39cc7b280690f7e 0x159a0d4c91f0ede 0x1edc344c2df08b2) (w 0x14a467a87bb031e 0x1c8c3e188b31026 0x165467c85b90ad2 0x6a417f852316aa))))) (q (q (q (q (w 0x1a43df873d0f0e 0x247c3b78e731eca 0x33d47bd8db480d3 0x1b2a0d4c2370302) (w 0x14bc1d44595825a 0x26e44fb43a98936 0xe2c1c98ade8d43 0x11e466d8467079a)) (q (w 0x25843a247238922 0xf54121473d8e9a 0x6dc7af43d787ae 0x192a3dbc327064a) (w 0x52c6c047b9957a 0xf061e088c08f77 0xebc1d8837716ed 0x118c68f84648f87))) (q (q (w 0x22ce083862a9027 0x6743cc8b9d17ba 0x247c0e58a30923f 0x247e0ce8799173a) (w 0x247c17d82ff1ead 0x27f4797491f8322 0x39c550491f923e 0xa741538f5692c3)) (q (w 0x18ac07d8cea938b 0x278648f80b7017a 0x72c666803d05c9 0x1efc456892893ef) (w 0x158460283c50ad2 0x195c2d287f10ace 0x1b8c3f587f30502 0x22b648f827113c2)))) (q (q (q (w 0x34347d988710285 0x23c3cc88ad196e 0x6dc4f086e30502 0x27dc150877b0d56) (w 0x3d5c48f827304e2 0x2dc0a14871938a 0x22b648f80211522 0x5e40e5803d05b5)) (q (w 0x9cc3cc8021115a 0x5e612b891f04e2 0x2ad216dc1cb1969 0x1fc4073844b078a) (w 0x10842d289350286 0x3ecc7b787bf0dc6 0x5e43f582db196a 0x1e643f9887104ae))) (q (q (w 0x247c13882730fb2 0x3d5a0a1c9c50d56 0x50e0a1829f0552 0x50c0e382ff05b9) (w 0x9e40a1c91f04e2 0x5e40ce88b282f3 0x2e1c48f8b1f05ca 0xe543278a1a82f3)) (q (w 0x3c840e58b19033e 0x5e43f5891f0286 0x1d2c57f86e48287 0x1df44ae87f482f3) (w 0x2a1436c42db8e96 0x17562ea885c8897 0x22942c685530801 0x3b6c5a385e7101e)))))) (q (q (q (q (q (w 0x362a2a9c4210122 0x7a23dfc5bd1b62 0xbd471f41e98536 0x16f46ea8213038e) (w 0x14461bd85108fb3 0x25220f3c1e70b71 0x22b642f8871859a 0x22ce16582d11761)) (q (w 0x22b409582cb1009 0x1e743ee89d4900b 0x3fd47e447dd88f2 0x1f743d88b35085e) (w 0x336a3eecfd70f63 0x247e00681050e12 0x3eac0e783ad0485 0x3821d6c2e105be))) (q (q (w 0xd147bf49c58166 0x34c40308bec93c3 0x16dc5178b329463 0xa2c48d885c945f) (w 0xc0407782e09237 0x2af614486f681df 0x2c0e72e8d2505b9 0x2c0c07382e71761)) (q (w 0x153c2004b039cba 0x2e1e2b48cac96e7 0xe025fac8ab1571 0xedc41b8633006a) (w 0x9aa00ec01d073a 0x18d400e40358512 0x3f9200ec3170c2e 0x398c06343818142)))) (q (q (q (w 0x85406643b7885e 0x10246fe8d388c67 0xc24c80c6906f 0x8e411d8f2898e7) (w 0x347e24e8bb899d7 0x319a692cc671561 0x1b9435687c11ae2 0x24745ba47c18fce)) (q (w 0x8e411d82f9075a 0x35bc63343ad8462 0x34ac67e8f651562 0x2c424887c10b4a) (w 0x8ec67580c3017a 0x247624d8f168fcf 0x16f47e687e70476 0x33ac01482750476))) (q (q (w 0x2ac47188f168fcf 0x39c6958cfd1eca 0x16fc2958aa7162a 0xa441e1870a9a73) (w 0x149c0ea83170526 0xe3c23282d50b72 0x28241c1846d07be 0x1fe430b86510756)) (q (w 0x107c5558129156a 0x386461684a68e17 0x37842368ef90b5e 0x107c38580e708ca) (w 0x7ac29a8f651562 0x476488811d07ba 0xb5456a8b0b0b71 0x14bc27f8b15116e))))) (q (q (q (q (w 0x34aa385c4bd09d6 0x34e41d6870b023a 0x8e411d89110b7e 0x364c0058275011e) (w 0xa406180b104e2 0x33ac05e81eb0fce 0x22a4796411d9972 0x3d945588f1706a6)) (q (w 0x2c5469580e719fa 0x8ec2df85330a62 0x1f9c06180b10472 0x33ac08e80bd01ca) (w 0x118c1c98c38823b 0x9c468c43ad8b72 0x11e44c283ac8e17 0x70c3f382391416))) (q (q (w 0x33ac061823b023a 0x27321d6c70b05f2 0x14d423c84af16c2 0x2bcc56a470b9222) (w 0x140427f80090906 0x2bca5b0c00b1d36 0x121c4874af3890e 0x243c16a8cda921f)) (q (w 0x3fca487c34b07ba 0x377c48789cd16c6 0x8ec2df8b610e16 0x2c13a82310472) (w 0x24443f380290186 0x1c2e6758271023a 0x2c52487c9cd1669 0x34bc2dc4b6181ce)))) (q (q (q (w 0x273424185210e32 0x1c2c48888ef087e 0x2c43f3811d075a 0x9c4675800b017a) (w 0xeb608385c4823b 0x474364870b82f6 0x1c2a3f3c2711222 0x41c5da470b9222)) (q (w 0x1fe455581bf0c2e 0x70c477c12d1c72 0x141c0de821901ca 0x8c411d870b019a) (w 0x244408e8275011e 0x311a385c7e704e2 0x2c9c06347e78a52 0x12744aa4bb58852))) (q (q (w 0xb84616c5af12ab 0x311e24e8cc29873 0x16744c28c3905a6 0x30407f8cd50a0e) (w 0x8e411d89110e16 0x1c2e08e800504e2 0x5025afcb5f0f95 0x9c47774c3982c2)) (q (w 0x14d265cc11d01fe 0x442df82f91afa 0x32e47ed80ff0e16 0x8ec25e811d000a) (w 0xbe409b4cc38182 0x58265cccb91986 0x244465c4cc381de 0x30424e8d9b04e2))))))) (q (q (q (q (q (q (w 0x330a65cc11d0476 0x366c1c38cb919e6 0xb4c7aa8c350282 0x2b407f8c47093a) (w 0x1411c823b0182 0x27e2623c70b023a 0x171445b85af080e 0x126402084671506)) (q (w 0x41c0028011173a 0x16bc5ff4cb9823a 0x6e42d0859d176a 0x32e45fb81df019a) (w 0x8e40838499173a 0x47400880050462 0x31c1388911188e 0x8e4623811d000a))) (q (q (w 0x1c843858a0097ef 0x41c5ce472197ee 0x39408e8011000a 0x8442de89d09403) (w 0x9d408e82d50396 0x26142d785ad006e 0x6e42d0859d176a 0x4400282390476)) (q (w 0xb542e28721016a 0x280408e82711222 0x82201bcc4701ca 0x171401b87031eaa) (w 0x8e411d8a0105aa 0x9c4488801104ea 0x4740e58721016a 0x123c01c403781ca)))) (q (q (q (w 0x164c74d85348073 0x20dc2df847f0b6e 0x2ed435f83450696 0x16fa108c011000a) (w 0x33459e853518e6 0x1411882390a4a 0x311c0f58911023a 0x123e138870b006e)) (q (w 0x8442478c0b1195 0x311c488803703d6 0x8e413a811d0e16 0x123e2dc82710476) (w 0x22da2c9c8cb0239 0x164c16c85c50a16 0x8ec10885a1091e 0x47400882750472))) (q (q (w 0x311c0f582711222 0x2a0a108c70b006e 0x11c6d6448f880e 0x232c08e821105b2) (w 0x8461088479023a 0xe4441b848f1869 0x16745da83ef06f6 0x4400285af0b3e)) (q (w 0x2cf42e243919222 0x16fc5ff8535176a 0x2444008800518e6 0x7ac10882d50722) (w 0x4743858c47006e 0xe46138823b0472 0x1a021dbc3b70b3d 0x17146ff8b3d0a6a))))) (q (q (q (q (w 0x7ac10882d50722 0x9c411c8911006e 0x311c385811d000a 0xc5409686ce806f) (w 0xeb2108c6210bda 0xe40ae43919222 0x6e46ac8ca3176a 0x44002839102f6)) (q (w 0xbe41928d191222 0x12546ff8b348073 0x47400282390072 0xe61388037188e) (w 0xde42e288551fbd 0x12bc2d584830a16 0xedc6ff85a1194a 0x24440088005092a))) (q (q (w 0xde47ef85c48723 0x4445b89110a16 0x31a1d6c5a11222 0x17dc1f7c003093e) (w 0x41c7d4448f800a 0x123c1d68593800a 0x9c438580390722 0x47462380370462)) (q (w 0x9721d6c23904ea 0xd141c283ab0816 0x28841d6825d976a 0x440028275091e) (w 0xdc01c83911222 0x9c408e870b188e 0x9721c2c2390462 0x164a12ec011000a)))) (q (q (q (w 0x9742cf83ad8b5e 0x3b741f789111442 0xe1416982d50b8a 0xe41c88911000a) (w 0x4743858c47006e 0x97611c823104e2 0x15407288ef1a55 0x474047823b04ba)) (q (w 0x4766238039006e 0x97648882ab1af5 0x3cb21c2c1331dd9 0x8ec3ec80e505fa) (w 0x3c9c099839e85fb 0xe145ba4391903a 0xbd417e8391054a 0x3c740ae42fd8476))) (q (q (w 0xc947cf8039070b 0x307409b82a10006 0x8c417c88c5019a 0x64414c403985fa) (w 0x184308413783d2 0x9ec46a8db30e02 0x4dc17c8039152e 0x4de01c8279119a)) (q (w 0x4dc26484c71a61 0x16f410d8d90826f 0x1846c68cc703d3 0xbf609b81830f8a) (w 0x1efc70e831b05b9 0xe46150829b0fb2 0xa6c39380611b19 0x46c0ae439f8542)))))) (q (q (q (q (q (w 0x4cc15181dd0b72 0xa8414d87650f6e 0xe441cf82f505ba 0xe609b803905fa) (w 0x46e2da857b096d 0x36fa09bcd730531 0xa045c342f58b7a 0xa8c17a8d5d026e)) (q (w 0x16e4236811b026e 0xe44628c1d0b6a 0x4de229855e8237 0x16f410b81910415) (w 0x322c18d82988417 0x7a464642f58b7a 0x1ea4182830305ea 0xc0c10582f50936))) (q (q (w 0x46e01c811b060a 0xa844f38c3b1a21 0xc0c17a82170322 0x7a626383050b5a) (w 0x16f4645821b125d 0xbd602a895e8543 0x239417ec2551ee9 0x9e401c811b03d2)) (q (w 0xd04293431b8536 0xe4c51f895e8723 0x7f40cf819d068a 0x23946c3831b0722) (w 0x131c60e82a10536 0x149c08d803903d2 0x3074150829b11ca 0x46c01c81e9098e)))) (q (q (q (w 0x83429182f483d3 0x7f62de821303ba 0x4e40fe849b00bd 0x16f410981dd041a) (w 0x7a4689819d0c02 0x148c677411b8236 0x126c3fb41398236 0x4e473b811b0fe6)) (q (w 0x239467741398426 0x46c60e8da50536 0x82c7b941e98272 0x46c01c813903d2) (w 0x46c1528d728237 0x16da09cc0391f02 0x1c9c2bd82331cf2 0xe41378139183a))) (q (q (w 0xc0c105872683d3 0x7a601c813903d2 0x39c412a8d950235 0x7f614d81e904f6) (w 0x3e1a08dc11b03d1 0x2db42bf840901ae 0x7f414d831f0236 0x29f408d41e99b0e)) (q (w 0xc94128825f0ce2 0xa6c0f4822d0652 0x7a609c81eb030a 0x4e4152825d0531) (w 0x126408d820b03d2 0x81208dc0390272 0x35da09cc11b0072 0x3d420f4c1b11f4e))))) (q (q (q (q (w 0x1fe409241fd8552 0x82e0d580e4840b 0x8360d989351c39 0x107c116c0950805) (w 0x9be17c8b7484bb 0x14cc6ef811b0b7d 0x37540c88dce8533 0x3f7a14dc27d04f6)) (q (w 0x291c5d68a031b26 0x2d640bd8a2113ea 0xa647b442a1854a 0x54458e8dfe85eb) (w 0xca40da8f3b1f02 0xa942978a4714c6 0x9c07280610092 0x1cba13ac5bf04ea))) (q (q (w 0x1cc46bb83038ae6 0x9d402482a514a2 0x242c67184668637 0x15cc46383b7095a) (w 0xa94488815702a2 0x36ec10080770092 0x1246a682a50636 0x38aa100c0e504ea)) (q (w 0xca45688dbb0372 0xa9413a820116ea 0x1d7448642018092 0x1c3435d42758d9a) (w 0x3e4a18dc6b10d1a 0xe4615284b71442 0xe7e0ab830716e9 0xa94100839104f9)))) (q (q (q (w 0x80617a8f690092 0xbd63d281511f89 0x35cc70f857f1ee9 0x2b3c18d4391854a) (w 0xc6e0f985ff0ba2 0x215a1f7c9c70401 0x1b5456785e90bfa 0x3940ab81510d72)) (q (w 0x387a204c3ef0eaa 0x102443f88fd0fa2 0x1e92204c3ef0402 0x3941f7840900c2) (w 0x4e2100c201181a 0x18471943ef8922 0x46e248811b01ca 0x376c1c842018402))) (q (q (w 0xbe401c82990092 0x2d6c79642998402 0xa9452887a51442 0xe417c804900c2) (w 0xa6614c80e50402 0x6440ce8dd71ba5 0x375414d811d04f2 0x80402482a51222)) (q (w 0x371a14dc2990922 0x1244024439183ba 0x47413e44098532 0x17de1528d4d091f) (w 0x24c22c89bd0f45 0xa8417a86d50d3e 0x78c0ec8eed0b72 0xbe47cf8d1915e6))))))))) (q (q (q (q (q (q (q (q (w 0x39424884a5023a 0x182415289110536 0x62414c826f02a2 0xa6610084090bee) (w 0x2334150c2f91b69 0x1024152829b0532 0x1240e182018402 0xa6e24880388533)) (q (w 0x212208dc11b0531 0x38ba14cc2ff0722 0xbd62b081b70376 0x2c6425081b51c5d) (w 0xa646da8e1f05ea 0x15846068aa70352 0x16fc295823b19ea 0x148c34485b88533))) (q (q (w 0x16fc67a823b05fe 0x314c54987b285eb 0x1e940688c051ad6 0x15a408d876d0532) (w 0xbd46da82e70ac2 0x16fc2958cf5181a 0x21cc36a42998476 0x9ec04780ad0723)) (q (w 0xb9c14c869f054e 0x1db417a8db51c3e 0x16fc606852b0352 0x27f214cc23b0236) (w 0x2aca015c02b0052 0x76c6d940238046 0x108444c42f5963e 0x12866e688ce8813)))) (q (q (q (w 0x8ec4f981db041a 0x286a300c2570366 0x18460b5816f0672 0x1a62338c8491b66) (w 0x185c189877f13a6 0x1a362f387f9101e 0x1e417a8e491435 0x2d4a35cc00d163e)) (q (w 0x8ec13d827f0c02 0x195c27183708c03 0x1ae413f860100fa 0x16fa1b8c23b000e) (w 0x8ec13f86b99076 0x1c0659c8a1a8d77 0x14d4381c0230056 0x9fc30085bf0346))) (q (q (w 0x41c0b4470b8476 0x16fc1b882990e16 0x286c19c827f0c02 0x175a35dc23b0d76) (w 0x180435d819d0a66 0x175e2df823b04fe 0x69a35dc64f0e05 0x94461d8cd10c9a)) (q (w 0x1e920d3c17d04be 0x11c045846708f2 0x3fc3d989f30842 0x1bec3d1869f03fa) (w 0x1e043d7876d1c3e 0x152c08d852f0f4e 0xa6417f808f06e2 0x2f40d380ad0182))))) (q (q (q (q (w 0x22e11d85bf0bae 0x40c4f9867b0c21 0x175c1b880bd0116 0x21cc30a408b8b7e) (w 0xdc4047811b0dea 0x9461c8876c83fb 0x175c173810703f9 0xeaa0fec5bf0116)) (q (w 0x31e0638391881a 0x387406382a70759 0x14d450d85610992 0xfc02381cb0c9e) (w 0xdc40fe89f30c22 0x22c14c85d705fe 0x31e11d85bf034e 0x46c063852f04a1))) (q (q (w 0x16fc2eb82e7011e 0x3ab449440c78116 0x10844558899034f 0xaa418887b30c2e) (w 0x387c36a869f0f46 0x7f6140811b0eda 0x14bc32787011271 0x8c015800503fa)) (q (w 0x10243d941fd9bda 0x1a7c3d185690552 0x14cc66888911c3e 0xa0412b81fd03d6) (w 0x2c6f680b10186 0xb9c17f808b018e 0x175c2df823b0236 0x31e29786ba8117)))) (q (q (q (w 0x1b5434f8e4d0f45 0x2f414080c70eda 0x19c46f680b10186 0x22c5a98fb101ce) (w 0x22e08d85bf0bae 0x31e4f280751e51 0x17b440381290d9d 0x34ac4848aaa83fb)) (q (w 0x2aaa128c08f017a 0x94413f8189122e 0x14bc5318281018e 0xb7c16e80431e2e) (w 0x5ec072808b0236 0x16e423c8cde818f 0x14ac17088891816 0x17146b642518f5a))) (q (q (w 0x10a461289531676 0xa661fd85bd069e 0x16f423f8aaf08cd 0x8e408e82988623) (w 0x3b241908f2c8533 0x282c60580050a52 0xb842c18c9b1982 0x16f455b82df0462)) (q (w 0x32221d6cb530622 0xe6c29582510b4a 0x142328d0308f2 0xeb414c898707ba) (w 0x8e44c98ab70622 0xb845a982df0faa 0x16f448742518b7a 0x38214cc7d51912)))))) (q (q (q (q (q (w 0xa621d6c2ab164e 0x3c5c48e85bf0a56 0x124448744098f82 0x2c9c3928aee8baf) (w 0x193608e80030556 0x16fc1c583a30289 0x12745dc81030eae 0x394030864d0812)) (q (w 0x4743ea85d70f9a 0x102625b823907ba 0xfcc60682990b7d 0x16fc55382988cf7) (w 0x2cc214cc67b0812 0x13fc14c85bd14e6 0x12f433d84091716 0x3c9214cc7d5069e))) (q (q (w 0x2e2c78b83f3154e 0x10263ea85d70f9a 0x20d42d782a90b39 0x22a4558467b9b6a) (w 0x94469582ab01ce 0x5ec17f900314c6 0x3b0c2968b110cf6 0xd4c25b85bf1656)) (q (w 0x19ee7b28cfd1e2e 0x2c5c33d85051d85 0x1f542eb87cd069e 0x34aa204c4090532) (w 0x268455581031606 0x14cc6cd811b01ca 0x12dc2df84090736 0xbda14cc3f30532)))) (q (q (q (w 0x12bc7e9440988fe 0x10243f88a4f07e2 0x2c5a33dc49b07f6 0xfb65898a1d07da) (w 0x2d1a35dc4791979 0x141c69a46fb9586 0xfcc60647018a5a 0x1c2e10c8f228e07)) (q (w 0x2992390c1031c15 0x1c9e20e828b1586 0xa9c32e89990379 0x4ac35685190bce) (w 0x40c6958c67140a 0x3c5c58a835301ce 0x1c00287ed096e 0xfce1f985be8a33))) (q (q (w 0x90a398c47914ad 0x11c4d0875792f6 0x10ec3848b090ebb 0x1d723b2c9550206) (w 0x1d7623284670e12 0x41c16b84f7039d 0x60465d47a38eba 0x36d412a8b328f53)) (q (w 0x12ba3dfc7a90b6e 0x1e8c3df47c18242 0x2c9c21b84088fa3 0x70c3ea8f170026) (w 0x1fe43288e288027 0x5e63e68179083a 0x11e4714841d0f99 0x11c584440988da))))) (q (q (q (q (w 0x1d923ecc91f0716 0x16f4381852b0d76 0x27523fbc4b707e6 0x1f3441bc4791fea) (w 0x3fca41dc79d0776 0xe1c3e684790f82 0x2c540028c350642 0x3943ea87f51076)) (q (w 0x14ac48f8f170a52 0xbe455585bd0e06 0x40c1f987f704a2 0x364c53647c1896e) (w 0x16bc4aa8b1110b6 0x3d8c15481210b3a 0x2aac41a87c10a0e 0x94417c82fb05fe))) (q (q (w 0x39425b81030fee 0x14ac29485bd0e06 0x37bc31447c187e6 0x10a42038bff04fa) (w 0xbfc41a8f630552 0x247c3ce87d504a2 0x12dc59787030a56 0x1fde1f985bd08ca)) (q (w 0x247c3fb875d1611 0x12dc2de87030a56 0x213c3a547f787e6 0x20d47db8b2c9077) (w 0x21565978f6312a6 0xbfc16a8def04ed 0x148457d85b90b2e 0x20ec7ea88550852)))) (q (q (q (w 0x4ac31485e90bfa 0x1f543fb80e7020e 0x247c2948cfd0f3a 0x1f0469584b70b7a) (w 0x1c0c07283f30a56 0x20ee08386288fef 0x14ac48f825112a6 0xfcc25b85bd0e06)) (q (w 0x2ccc7da854890ab 0x15fc2d785ab10aa 0x10a4282859b0b42 0x1f543fb847f116e) (w 0x3fba3fbc79d096e 0x1e7445b8fb71d56 0xa040c78eba90ab 0x141414c85a10e96))) (q (q (w 0x1f5442a8345068e 0x12dc2de891f0f3a 0x1c0c07287c11a56 0x3c5c3fb8f6506a6) (w 0xfcc2948cfd0a56 0x111423f8fee90ab 0x319c58886ad164e 0xd4c42a84190242)) (q (w 0x70c55587f71eca 0x16f43ce84b70faa 0x1f04695852919fa 0x3941f9852b1e2e) (w 0x13947f747f78e06 0x4aa272c8b71626 0xc842f6800516c2 0x11b420481790cb2))))))) (q (q (q (q (q (q (w 0x110442acb170f9a 0x1ab42728345068e 0x1e743ea841918ce 0x12dc2de891f0fda) (w 0x1fd438187c11a56 0x3c5c7b283530fee 0xfcc2948cfd0a56 0xd1c7f9885489cb)) (q (w 0x247c29487ed068a 0x1f0469584b70b7a 0x1fd438183f30a56 0x146242acf650fee) (w 0x1f3420e8321032e 0xbfc29e8835095e 0x16dc2d9874b05f6 0x215445b83ed15b6))) (q (q (w 0x1f547b2835309ca 0x33f42de879d096e 0x3c5c3e08d2b0a52 0x1fdc3fa83f30a56) (w 0x2c4c4968a1c89cb 0x65c0314519916e 0x148c0e7825290ab 0x1429588550a92)) (q (w 0x11b420c8e2884a7 0x14f40d589830cb2 0x254c213837b04a6 0x1c3c25b80c306c2) (w 0x34ac3f687db0f36 0xd1438180e50f82 0x14ac2728519068e 0x12455587d50f3a)))) (q (q (q (w 0x94e1f985bd0fee 0xc8242ac47913a9 0x1f343fa852904a6 0x1fdc28c834510aa) (w 0xfcc2de84e50a56 0x1ab2129c7d50f3a 0x41c3fe86291efe 0xbe45848aab01ce)) (q (w 0x247c3e887a305ce 0x1f0469584b70e06 0x1fdc2728519068a 0x1e741f985bd0a56) (w 0x1e8e129874b0faa 0x19542e483b5094d 0x212c2ff809d012e 0x41c58481bf03ea))) (q (q (w 0x1f6c3cd870f0062 0x24448643b58e96 0x18a41b088531562 0x63c3d1846d076a) (w 0x21543e682530e96 0x1fd42728519068a 0x247c3e08d2b0fee 0x14a42958cfd1e2e)) (q (w 0x1c0c07283f30b7a 0x94e3ce84b70faa 0x1ab41dacf7f00d1 0x9941a280910142) (w 0x2b7c60587be87e7 0xed2272c347068a 0x2c8c15843b5868a 0x1f343fa84190772))))) (q (q (q (q (w 0x11b423c84091c52 0x94c3f887ed097a 0xb6c17c84e48563 0xfec1588b171646) (w 0xd1412984b7097a 0x1f8a158c1eb068e 0x1fd416d828f13ba 0x13ac55884f109fe)) (q (w 0x12dc3ea84bd076a 0x33f41b1826504a6 0x185c3288cfd0562 0x1fe40c4818f101e) (w 0x994096890d0bce 0xc8a158c7d507e6 0x7de17c81f716ce 0x14cc1dac7dd1e2d))) (q (q (w 0x39412987f10b7e 0x94c4c743f38562 0x302c2d682dc89cb 0xd145278adf17da) (w 0x1ea42934519868e 0x13943e647039816 0x1a23d1c47909cb 0x3f5a1f9c26507e6)) (q (w 0x1fc42998f171fe6 0xac4072834504a6 0x1ea61a383f307f6 0xee478b805b1721) (w 0x175c3e687a90fe2 0xac407287d50f3a 0x5e2158c253068a 0x1fd428c846d08f2)))) (q (q (q (w 0x12dc13283f30562 0x48c00382530fda 0xd74490820a82f3 0x1c3c20486590d76) (w 0x3d943f687db0f36 0xa640248aab0fea 0x1d2c1a3879d068a 0x145c68b420b82f2)) (q (w 0x6240d181ef19fa 0x173c12987f10fda 0x395435642b18bfa 0x2a843fa8281052e) (w 0xac42f4812a87e7 0x392158c7f507e6 0xd7407382b11242 0x2aac1058b1708ca))) (q (q (w 0x1e741ee82990092 0x1d2c1a38345000e 0x109c272420b82f2 0x5e43a5820b12a6) (w 0x5e61a2879d0faa 0x15c58a8bbd146d 0x1405e814500b2 0x90a105c103000e)) (q (w 0x144d081cf0302 0x367c58a4299800e 0xa6402b89c1028a 0x1b94081820b1612) (w 0x12dc3ea834702f2 0x5e6003800504a6 0x22dc0038eab17d1 0x82e3ce87d502f2)))))) (q (q (q (q (q (w 0x39c081880b1a55 0x280c555828b0416 0x94c56a87030fea 0x1e743ea8179116e) (w 0x82e25b8f650e96 0xbdc158c3bd1e2d 0x22dc12987f10416 0x82e3ce87d502f2)) (q (w 0x1c08182991611 0x185c10284108533 0x2aac16d83670242 0x1c0c1e68a03143a) (w 0x22dc129834f15aa 0x82c3ce87d502f2 0x12dc14c8d2b01ca 0x2c0c58385b88243))) (q (q (w 0x81625b8a031556 0x2aac16d8f091605 0xbe43df43f3896e 0x185c29281cf07e6) (w 0x48409587f9040a 0x5e445b8007000a 0x34ac072879d0faa 0x48607384b70532)) (q (w 0xf341a783930409 0x34ac0908be908ce 0x1c25b80e50532 0x1e743ea8179116e) (w 0xe0c1d941218416 0xed4102c05b06ce 0x48410582530fe2 0x287464789228767)))) (q (q (q (w 0x4841d9834f079a 0x1f540bc88b70416 0x30c60941218f3a 0x82c33d8f648417) (w 0x22dc129834f0417 0xbda1d9c79d0faa 0x5e445b83b3040a 0xece090879d0faa)) (q (w 0xecc78b82531f91 0x36606c8a1c8767 0xe6c3e687b11615 0x94c10080611406) (w 0x1e743ea8179116e 0xecc07284b70242 0xdac2cc827c80c3 0x16fc29a8b250346))) (q (q (w 0xb5458142018186 0x2c2c08185b91a56 0x94c25e8201162a 0x5e445b8007000a) (w 0x12dc090879d0faa 0x18455583b301ca 0x165c2928d3c8403 0xb542db85b91be6)) (q (w 0x25bc53f8d2b1606 0x22241c180c30206 0x5e445b820105ee 0x12dc090879d0faa) (w 0x18455583b301ca 0x1fc406c8f1680c3 0x5e445b8061069e 0x82c12987d50f3a))))) (q (q (q (q (w 0x22dc0308121069e 0x94c3ea879d02f2 0x36650a862880c3 0x11c527866b05c9) (w 0x11e47418dad17fe 0x14bc7c64121820e 0x16fc09087cd13c6 0x7ac06c82530fe2)) (q (w 0x3a6a0bcc4b700c2 0x6644fd8e070816 0x5ec59e852f0a02 0x16bc50642018552) (w 0x366c44485930852 0x16fc12882010a6a 0x41c2e281790552 0x1f5425e80d9001a))) (q (q (w 0x184129879d096e 0x16bc4fc417983d6 0x348412188351b6a 0x11fc45b87030852) (w 0x2c240e481cd0eba 0x25aa100c79d001a 0x2af414386ad0502 0x63c7b281451a56)) (q (w 0x11ac67e89bd0746 0x2224297897d17d2 0x1cc03b87090456 0x80431489a1123e) (w 0x1843ce84b70faa 0x5e43a5825303d6 0x82e082883a8403 0x12dc10582010b7d)))) (q (q (q (w 0x2ffc56a420180c2 0x60467f4287916e 0xbde5838bed0486 0xece68b85171085) (w 0xbdc030820b1cb9 0x12dc1298179001a 0xed6297891e85ef 0x247c384835b17d1)) (q (w 0xbdc31483b5034a 0x205c2e783b319fa 0x1fd416d86170c3a 0xc340bc874b0402) (w 0x1fb43ce87d5097a 0x18410582530fe2 0x5720bcc1eb096e 0xadc2df83a3028a))) (q (q (w 0xc9c59f84790dfa 0x1c2411a875d16b2 0x3eac5fc8caf123e 0x1e7431480d9039e) (w 0xbe416f8af503d6 0x18410581790efa 0x28c43e640d9896e 0x119c67f84790b56)) (q (w 0x36400680470392 0x1df417c8af505be 0x184105825302f2 0x9343f840d9896e) (w 0xdc3358a4e82f3 0x119c0208ccd04fa 0x3c5c0bc8d5117fe 0x171417281911dba)))))))) (q (q (q (q (q (q (w 0x94c3ea89730396 0x36407280610416 0x318c6954037896e 0x16fc1038c2f02f3) (w 0xb9c1728d611eca 0x20d403c8fa50e96 0x39416f82ff1c26 0x18a4232807f01b2)) (q (w 0x12dc030820b006e 0x1fc70983d30b06 0x82c01b862908ca 0x16ca0d2c4b700c2) (w 0x94c0d28a4f1616 0xdc31484b71ac2 0xd4c67e403780c2 0x2aac3d18036834b))) (q (q (w 0x2bd42e382de806f 0x39401b820185f2 0x1f54030820b01b2 0x3f5a01bc253096e) (w 0x1fc401b891d0922 0x3ac1e3403784a6 0xd540498a190802 0x110c1c6837f1562)) (q (w 0x3ffc20c89cd172e 0x185c3fc83b90f92 0xb9c18083150d82 0x1c1c3e984b70faa) (w 0xdc2d287950f26 0x175a030c64b0c7a 0x124423c85b91616 0x1fac03084d901b3)))) (q (q (q (w 0xdc2d287950faa 0x139c67e406187f6 0x24c201835106a6 0x16f444d8ab11b1e) (w 0x16dc290857d162e 0x1e543ea84bd0b72 0xe6c1fd80370b4a 0x110c0ad420b8a0e)) (q (w 0xc42126c719095e 0x2734396830101f2 0x124423c84af049a 0x1f5403083bb0f92) (w 0xdc2d28795096e 0x34ca030c123061a 0x129a126c3470afa 0x1f242368253883a))) (q (q (w 0xdc2d28a0b0b6e 0xfb4585852685b7 0x1f2424884790b72 0xe6c1fd82db0776) (w 0xdc2d287ef0cb2 0x1f241a58eae85ef 0x1e542d783bb0b06 0xbec1cd80370b4a)) (q (w 0x269468e4311896e 0x11e42d98b0b1fe6 0xdc2d287950922 0x3ce21aac39b07f6) (w 0x1f2420e84a7149a 0x185c3fc831106aa 0xb9c18083150d82 0x1e4c38387d3096e))))) (q (q (q (q (w 0x169403087ef0cb2 0x2bcc7cb4311806e 0x1f242c1849108f2 0xb6c17b83bb0302) (w 0x12dc03087ef0622 0x19641cd80370b4a 0x282c1f68d0480c3 0xeec3e4849108f2)) (q (w 0xe6c1fd80370b4a 0x184310831505ce 0xc46247827880c3 0x164a1aac00d1429) (w 0x10a44c2438d8936 0x34aa1d9cd5117fe 0x12440018f651a4a 0x3c5c1d98499093a))) (q (q (w 0x16bc1aa8beb071a 0x33f42d0859d0832 0x6440cc8def036a 0x1e543ea82a90622) (w 0xdc2d282ff1c36 0x33f21d9c4b705f6 0x2ac43de83c798ce 0xc7b28e091a56)) (q (w 0x16f424c849d0922 0xbec17f8e1b097a 0x16941d987ef096e 0x3a0a1e9cf17006e) (w 0x41c23c8ff3134a 0x3bf21f6cc35070e 0x1f241f9c321154e 0x141d987ef07da)))) (q (q (q (w 0x12dc01b85a51e2e 0xecc1f987ee87db 0xfce01b85a5000a 0xfcc3e488370241) (w 0x1f5478b83d307da 0xecc01b85a50f2a 0x278a090c4b7000a 0x11e406487c91442)) (q (w 0x259c6cd838d116e 0x1f5400281210936 0xd5401b85a50f2a 0x22ac5b940c9896e) (w 0x3d943de86171132 0xa5c04780c30626 0x27240cb8ab104fa 0xb9c3ca80c902ea))) (q (q (w 0xbfc70d82f91556 0x16941d987ef05f6 0x32625b8355006e 0x34aa090c0590289) (w 0x366c1f6438d80c2 0xf345f443ed896e 0x2ebc3e443f3868e 0x1f22204c46d08f2)) (q (w 0xdf427584270642 0xe2478b839d06a2 0x2ffc233834f06fe 0x1f5425e83ed07e6) (w 0x18d40d981bb0f2a 0x102414083130c2e 0x386c06482a71562 0xecc3f782fb05fe)))))) (q (q (q (q (w 0x169417382f91556 0x12dc0838005006e 0x102c24d83d28817 0x1c3469543d3800a) (w 0x126424e840b9eca 0x40c0908b14891f 0x24a42008d2b011e 0x3d943de89d30a9e)) (q (w 0x2ac401b85a5096e 0x1f245898efc89b3 0x169478b87230716 0x26a449344e5806e) (w 0x9fc16a846709ca 0x5d424784d90186 0x22ac407840907a6 0xc4c30b861b0ff2))) (q (q (w 0xa0415381b31562 0xb9c3ca83550192 0xbfc70d82f91556 0xecc3f784b705f6) (w 0xac2064c0370b4a 0x64462482d31dca 0x169417f8e1b0192 0xf4e25b82fb006e)) (q (w 0x2ffc1f985271305 0x10241e98017020e 0x2aac17387950faa 0x2a441d987ef05f2) (w 0xbec17f8e1b0322 0x32460687eb096e 0x1a2a1e9c0370b4a 0x6441e986a9016a)))) (q (q (w 0x169417f8e1b0192 0x2d625b82fb006e 0xfb44e4891302e9 0x386c15380b50f2a) (w 0xbec01b85a505fe 0x69478b43d3896e 0x13c408188e110d6 0x24a42c8808f1a56)) (q (w 0x22ac40783ff0802 0xc4c2a786170c36 0x2ac43de82971132 0x12f405a8f6507a6) (w 0x12dc17c8aab05ce 0xdc2d283b30fde 0xb58192 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1522279351851835399),(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,9187568552321351884878),(11,80273610948714),(14,18777495571495608626027535074635038751),(15,103375185313602399407587406),(17,1094477526070321287),(21,1094484123408851079),(23,8228094636420823924904),(25,1121528812863610958),(26,11437274089914821189654),(27,1982578),(28,1008928925031030967),(29,13624508557),(36,136354341593271),(38,584369360696268336208670851210),(39,133605160050886),(40,601696894284332867983982583872),(48,9150674979503819202591),(49,62266985404524196711809159),(50,963870386419859607),(52,14362787926),(53,103375628089503363965288518),(55,65289816507438526505386137),(62,133605830647955),(69,1094496767792570446),(84,7932973744041330139274),(90,133055806677175),(98,549710667370013839713662861458),(99,4848045597476605368593186874040398),(102,1026919683100868776),(108,75264561522086766009925820),(113,65289816399338940839149714),(114,1425454),(119,102815747006621),(121,1094496770006950035),(122,35365286459710967164330002),(125,8855279415932480438384),(141,12953509966),(142,1121499123834839191),(144,8191286701271417012359),(146,157240296464410),(155,1099011914909606109),(156,123160269168823),(161,1080966727188471920),(179,11289920815357093109778),(180,873790146729820294),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(185,1089987120515678387),(186,873791246241448070),(187,96722330575308749361905720),(188,8928935748249665896503),(195,107214464712872),(211,6937185779831998100118334708375577),(212,8966203118737228734638),(213,130869909619371662761017375),(214,7158165463548002771082),(225,16712081601),(226,2170465435547780508135207559380998),(230,8929224048452121755819),(231,95669055742090),(232,102266125508746),(233,4787153802824199158615904850509962),(243,120958896939149),(244,5050914272048220563494363479810217),(246,130857454854339),(251,73148719819185400613044399),(254,15975745145826103738390),(256,73148867550767276117844122),(258,8191322756460137799815),(261,465547655078152502415043702430456831664159),(262,68915671633577930871070874),(264,1950164202371383318),(272,8892371096001964409006),(274,131954281685166),(275,130873119749151757873496086),(278,12617969311017995788313),(279,1522279351851835410),(288,837769598330101906),(289,1089971177462849682),(290,67102836166825372622725142),(294,1121521665836597436),(296,1076463677585416346),(297,1585333595798208599),(300,1116998272919207993),(302,12618009843414642122777),(304,134700644655253),(311,1121502422638190752),(314,64684394249830388700930086),(323,616566683526011461343261450379),(332,8929066404872977637511),(333,122608500039863),(336,869297544366506156),(344,16242032753),(351,1116998273120780440),(353,1116994424628682904),(365,12987606839254127157335),(376,247606446115881701997610811420),(378,842273747243294867),(379,130573139193414986265976911),(382,131954348826803),(385,1121529913985695921),(391,2398346976348290105366),(392,1121499123901980838),(397,529886095140086266088713928735),(400,74961887318280646809296993),(414,1805998431794724930),(417,8892402600856377434251),(422,8191282208666905895050),(426,102816619544723),(427,1468229558850871302),(438,1035945575865450695),(439,963883583378350214),(440,1094506113641406611),(441,1071983169514365133),(442,1035945575865442438),(448,391858252256043039),(450,74961665799720829346627736),(453,113263389532298),(454,9150675018537018974273),(456,7933050325029493072014),(458,116009685147786),(463,1121520015226888349),(464,7933032281490435760271),(467,9150666047630171045977),(468,127007486197958),(469,113813011087502),(470,616563055862982791779511877780),(473,136905439551671),(474,8818584120805429723283),(475,616567892340979451651708567686),(479,66495384587222947415187482),(480,1747451637511389250),(483,73148497985323572729733145),(484,9003002005453882687644),(485,120960373612683),(487,133605092925618),(491,968389930576674995),(494,1089988771796639890),(503,14966857911),(506,133606300901530),(508,134702188167317),(516,8154005874413012484121),(517,1288162548697514009),(522,5030639293109037827459080837816470),(525,960671696029296936800586317853),(531,8412728726839155589314),(532,9187505488733838868674),(533,8412692696941886718105),(541,999920077112828063),(549,767590530032437710360200798258),(551,819754099772031030),(569,3689767695691844960284),(577,1026944424931295426),(578,8412728729037172129949),(580,75264044999740252650471581),(582,1085498367583723689),(583,157246404943897),(592,8966149043105503215784),(597,9187577550726460014753),(601,8412728729586524987545),(603,1982650),(605,1022413884181561479),(606,1982691),(607,36271648864092855810228258),(615,13208413754460270772294),(616,1042418959786412277015595376678),(620,511841509254804088346768815948985906700344),(621,8597223194669492920498),(622,1094496769671291015),(628,1085495069049110694),(631,1040455772025512102),(634,1621357445551800360),(635,1117025764669620397),(637,1085494518957662409),(646,1117024664621465800),(647,1117024664621465768),(648,1080992019110371496),(649,8412715207792929251467),(650,1117024664621220008),(655,134153372131437),(659,131957301805228),(678,13208395741161340067878),(681,299616249334361647757605945369),(686,9150593986187239162008),(696,1675403390463148084),(698,1121529913046376658),(704,9150593984536695742522),(705,1117027414004367540),(714,1288129559589732374),(736,14351864145614343323654),(737,4464580488031405129753),(740,15089733908562725388294),(741,15089887040847405711394),(742,3449143),(743,3481969),(744,3514655),(745,3547439),(746,36572404390318882435776550),(749,3350805),(750,3449113),(751,3514649),(752,3547417),(753,3416349),(754,1026924631440031898),(757,1121530462063755417),(758,3547423),(759,14499591230488700059682),(760,14794739135668052885538),(761,3187015),(762,8523395679382683197575),(763,1121502422638190758),(764,508966138500472874),(765,252231818856939542),(766,3481903),(768,1094477526070411414),(770,1860035030454779926),(771,170980568432728),(772,1121520015226888345),(775,3547447),(776,73449143448125039587704966),(777,103908211154966),(778,711649014735487006),(784,3547457),(785,1824012830304206914),(786,1117010367815549017),(787,963870386016215063),(789,1080944184179867760),(790,1837523629186318402),(791,1116972981198831736),(793,72846193157825370428661928),(796,3481935),(797,3514703),(799,3187027),(801,1697905443869343766),(802,188571546370118),(804,3514711),(806,22747317931505940226683430774586544802301998383257),(807,1884387),(810,3514721),(811,16040878255),(813,3383655),(814,3449191),(815,3481959),(820,554659404363929979563012718670),(821,136355885244595),(823,1040453573605965959),(824,73449180359634182921601158),(826,1801504180029521972),(828,16711983320),(831,4464580488581832212536),(832,1949921),(834,23018872892),(835,136903694680245),(836,8966135554847280685234),(838,710652543034858720026270597176),(840,932356183674699911),(841,9187573055373639614641),(843,12483493912),(848,614091408205525448630606684354),(860,15235530919),(863,119310837670039),(866,9150404801458388541468),(867,9003096597541013831886),(868,1121528809910419486),(880,69519064483573890999050287),(884,67103315912804819283296390),(886,819735405792378934),(888,837749804301860922),(890,864771402066083904),(891,252231819058208793),(892,8265145753304180457519),(893,4462429720891640915778162739331097),(895,963869287847886934),(896,136905372328105),(897,8929305125891811532982),(898,292764765796057126),(900,116011027513491),(901,132506654728361),(904,8966144562597096276107),(906,1950089428668399638),(912,968376736168665247),(914,1089993169977172125),(915,544730190870670862693202911258),(916,15033172027),(917,15101264079),(919,134156526256305),(920,15101313113),(926,931005871429744064899861381174),(937,9150512907648506642489),(939,1089992068317995154),(946,73148203431948526684586143),(966,4464634531228745654297),(987,8412584595705812050080),(988,188578928271416),(989,15100797085),(990,963853891262038105),(993,71939498982288675325993102),(1002,1982693),(1004,4908892831728353847506306925445274),(1009,74962403908185005084819608),(1011,1121528813870399654),(1020,3383583),(1021,3210026235790281138202),(1022,2398346975798534291481),(1023,1071978770997797003),(1024,9150621011627119288416),(1025,23018872888),(1026,292766414526472218),(1027,29058670648),(1028,24092614712),(1030,1072112597870639041122626953241),(1031,3449209),(1032,4464621029226359300152),(1033,67103500501862538332569746),(1034,136905372827879),(1036,3088671),(1037,25300295702),(1038,133057081778349),(1039,13872496542763753201752),(1040,1080994214576505000),(1041,23689682966),(1042,3088695),(1043,1896081971361808440),(1044,999912927401263243),(1045,36573843430029008950460454),(1046,36574286196931022469922886),(1047,131951999328286),(1048,28186255416),(1049,544999332492353592),(1052,100617260548153),(1054,16106995809),(1055,1071978770997665931),(1056,1071978771870507147),(1057,1360143716006092842),(1058,14965915678),(1059,8781650092015765217415),(1060,1094478076094898346),(1061,211692274780987414),(1062,16107651169),(1063,166033168457775),(1064,101167352135703),(1068,8965991420966902775942),(1070,11437526296992653131814),(1071,25841342079002),(1072,157233854013465),(1073,837771247731761298),(1074,16375980203),(1075,121508920557632),(1076,15101296800),(1078,1121523864993988761),(1079,136905506832562),(1080,292766414526562331),(1081,35738154688534),(1082,869297544836251801),(1083,6752269527285920596103),(1084,8966108522804155998362),(1085,4503224825360030010990379807228056),(1086,2892097),(1088,1876193),(1089,8412728729586525012121),(1090,8412728721340187803801),(1091,120959232483488),(1092,13893214362),(1093,1843360),(1094,292766964886396966),(1095,125906967806108),(1097,999906332143501468),(1098,14899970243),(1099,3383607),(1100,4464634531777360658488),(1102,8191322730068435910791),(1103,1697973063901700118),(1104,1876188),(1105,15101313184),(1106,3449175),(1107,2810143),(1109,3383639),(1110,292766414526562335),(1111,2547999),(1112,1292563332980850710),(1113,35738087677983),(1114,1040432131183337622),(1115,125359158264002),(1116,9150593984536427307062),(1117,9150593972441799458873),(1118,968389382498336903),(1119,31133086873890274500886550),(1120,1747451636638908482),(1121,1013412731167121555),(1122,1876156),(1123,136905506881720),(1124,15973753047),(1126,869297544769192109),(1128,16309330098),(1129,106115422896282),(1130,103366643826827),(1131,436899747295928380),(1132,999901932284985486),(1133,102816284008587),(1134,116560246309013),(1135,122060220686486),(1136,932341340804694166),(1137,14899863727),(1138,1085473625686343855),(1139,136905506963634),(1140,35738154819622),(1141,15503990991),(1142,2066283061724846440470),(1144,8781650096414415986830),(1145,136905507012824),(1146,8412728729586927943840),(1147,355825057190371350),(1148,1085494517078286505),(1149,2941271),(1150,132504104575136),(1151,1044962120432017583),(1152,396364600662286361),(1153,1040432130981970062),(1154,1040432681274704047),(1155,13208413754460270542886),(1156,35737886253078),(1157,9187505493132019622091),(1158,25841073643542),(1162,1085498366644265136),(1163,35737886384166),(1164,27649384504),(1165,544971292731129894),(1166,16242171982),(1167,999912379524694163),(1170,8191070527389791625366),(1172,12618117929806504124441),(1173,4624939099997534921142493311606934),(1176,1071986465498284129),(1177,8781650092012610896007),(1178,102816753819802),(1179,292764765796057110),(1181,7121280982050149761170),(1182,136905372786861),(1183,1693481561117065272),(1184,13872496542762679066649),(1185,102816283836477),(1186,55616823422433217888854151),(1187,1116998267818156087),(1188,35738154819626),(1189,175934544551992),(1190,15200959387733858983992),(1191,8265136746105329164440),(1192,1116976274834137143),(1193,8191327264457543311495),(1194,120960373448863),(1195,13872496542762075086873),(1196,13208332681418425950255),(1197,16107962574),(1198,175929981149239),(1199,16107815009),(1200,85216513687583),(1201,564565645204083073239156465814),(1202,10589421956753596620825),(1203,7637866378407462453382),(1204,7084261359569871495198),(1206,1116999922856960055),(1207,8412715212191110332610),(1208,131956429406286),(1209,8929066404873044705419),(1210,1117027414004408500),(1211,1445686270402904086),(1212,2398346976349900914710),(1213,14765433011),(1215,8781492448434943377550),(1216,932341341543014542),(1218,1103514963975757970),(1220,14764843069),(1221,132506990731465),(1222,102816283967647),(1224,1099011912291958931),(1225,14899765402),(1226,34458075586179676921937938),(1227,1693488158186602552),(1229,8264825944947636494359),(1230,113261912268854),(1231,11806758478171301486648),(1232,842270998531358858),(1233,134155184119995),(1235,69520318997307479908802582),(1237,614091106047866530116337729730),(1238,589328374371474593181169139854),(1239,133605830910133),(1240,131954280882240),(1241,133605092835482),(1242,999912930287149198),(1243,133605831123122),(1244,8412728729038313152706),(1245,999917328870465671),(1246,68916963067816319242567830),(1247,999912930287083655),(1248,968376735967305887),(1249,1013431976446288075),(1250,7969961814927749578887),(1251,16175055055),(1252,100616656593031),(1253,1013431976714297501),(1254,9187505493132019597506),(1255,1116998273120706712),(1256,122059885224090),(1257,13872496542762007986201),(1259,7084382990303170535576),(1260,5030631862748276263157399928823974),(1261,9187577558973267247304),(1263,1085489569880162502),(1264,8412715214939821908103),(1268,614090802156015483349516943512),(1269,391843957598208031),(1270,74960522106096258303393944),(1271,1441187618913443865),(1272,136905573081145),(1273,1094477526070542490),(1274,869297544030929050),(1275,6899915547366716153995),(1278,1094477526070509718),(1279,1094496769738989718),(1281,129757137608891),(1282,355825057190371354),(1283,1094498969164882074),(1284,1585320401323089945),(1285,16376406204),(1286,136905573990569),(1287,999917328870744214),(1288,3247018815222519644182),(1289,4464548965584940228639),(1291,6973675491067398676618),(1292,1288077324264357913),(1293,1094498968359362743),(1294,999920077649854668),(1295,252231819058208790),(1296,15503966415),(1297,103366643826847),(1298,113647623771502378138214455),(1299,193528878342232),(1300,131406740816032),(1301,8412728726838417309849),(1302,544983388029968409),(1303,8929215026960088350890),(1305,1099011914909311159),(1306,1080966725309087856),(1308,1396214294534086678),(1309,604188189827517859368984289455),(1310,396364601467592726),(1312,3247018808627060531226),(1313,7600977404305299882138),(1314,123159128227894),(1316,67102836166825372690341910),(1317,136905305325749),(1318,123623216985055448724135965),(1319,134156526518476),(1320,1121502422705299632),(1321,999917878962176135),(1322,1071978770998050951),(1323,123709958094937),(1324,67103131458874879391834201),(1325,1950088878576943126),(1326,576949579732942313738684973250),(1327,193528609906780),(1328,1121520017173348567),(1330,1288077325875011610),(1331,5030624433294504206967720870740120),(1332,35365286531782856464154676),(1333,824256049930616982),(1335,113262180835425),(1336,68916999835184433292689550),(1337,589329584920792354225089265858),(1338,8781690634858376126599),(1339,8966135536155247419546),(1340,1121530463808970968),(1341,136905507045596),(1342,9187577558973266985127),(1343,972895730905047175),(1344,8929264569304701395113),(1345,999914579554689163),(1346,11437373169657520209951),(1347,16309387477),(1348,8191160601031942029459),(1349,9003074082841747325122),(1350,15101296856),(1351,123157517049910),(1354,75262569089057228275982509),(1356,16711950551),(1357,4929185139109147290962479818301587),(1358,95669055742095),(1359,35738087710751),(1361,1049405239536918584),(1362,72846562344876531941646392),(1363,16175128798),(1364,235851754471512),(1365,16241918016),(1366,391848905467682847),(1367,120960038035644),(1368,16241590296),(1370,3247018815222519644185),(1371,122060086411418),(1372,12618009843415447429145),(1373,71938244450550581296488618),(1374,292764215704543257),(1375,396364601467592729),(1376,544983389170819097),(1377,10589421956753663729720),(1378,15201107975181051633720),(1379,12655457293009133510712),(1380,123709823844567),(1381,299616249371394748043229347865),(1382,129754922918058),(1384,8855306451275415355552),(1385,123623216890473809235402781),(1386,75264487735107721721610434),(1387,122060555247643),(1388,9187541523577433555138),(1390,828762948695875615),(1392,999917328870269063),(1393,133605831123154),(1394,133605831139541),(1395,133605830860978),(1396,130305953980587),(1397,3579082729848245289016),(1398,19194372127),(1400,131953609941046),(1401,123708816973997),(1402,106115422830746),(1403,8966108527751958323354),(1404,995348849868660758),(1405,134156593627341),(1406,8966113030801762697370),(1407,157236001693727),(1408,103366643826845),(1409,842270991215616031),(1410,132504104665261),(1413,8929291606847666176205),(1414,8486430102296889712670),(1415,12618036865563303231567),(1420,1094477526137757862),(1421,4464621029226359300121),(1423,842273747041968275),(1424,21476352065),(1425,1121523315976560841),(1427,9187505488733100589209),(1428,133053390503966),(1431,136903963140277),(1433,8929070911221921120426),(1434,15101313240),(1435,9187564047075007725737),(1437,1121523865061089449),(1439,122059884830874),(1440,9187573053174482272450),(1441,16376365229),(1442,23689961528),(1443,1288059732078313497),(1444,130307027779789),(1445,9187573048775697686722),(1446,436899747295928376),(1447,8117513261617339646090),(1448,103366643761311),(1449,1094478076094898330),(1450,134156593365165),(1451,9187573055923261432008),(1452,869297544769175725),(1454,6715326495144419672203),(1455,8855446079355061403737),(1457,1121528264047395029),(1458,616566985757439349450776002744),(1459,1117025764334076089),(1460,8781690632659353026761),(1461,9150648031032437604531),(1462,136903694672053),(1463,106115422896298),(1464,19194404895),(1467,1026942225639629000),(1468,999920077649633427),(1469,8966117537701804040339),(1470,1117015867454570701),(1471,851282596369686674),(1472,1094477525197996179),(1473,1094498969164882107),(1474,8781695141206782566535),(1475,9039449585005080805432),(1476,1121523315305160857),(1477,1892559),(1478,131957301805225),(1479,9150675063623774535852),(1481,1949855),(1482,113260301656094),(1484,1094493471136932041),(1485,614091408389992889366896771266),(1487,131953609793590),(1488,995414821170585660),(1489,113261912399926),(1490,123157516771382),(1491,131956429209654),(1492,1080963972637253686),(1493,1116992773347090489),(1495,4464548965583463874585),(1496,35738154688538),(1497,175937699938369),(1499,68917073752784910211891357),(1501,102816485294234),(1502,599232802892890485976024080519),(1503,12550750365),(1504,4624946528242012137263275755946140),(1505,133605831155925),(1506,554662426678370931948009996436),(1507,71939277553795349765021835),(1508,130855776895118),(1509,569514986882342018429739950214),(1510,15973671119),(1511,122060556288147),(1512,113812742463647),(1513,1094478076094881962),(1514,36574175471422335722389542),(1515,15532703509397612847192),(1516,73450582312183234219262006),(1517,1121529913046163637),(1518,103366643761299),(1519,188030850195478),(1520,8523422699330979029146),(1521,222109201236019),(1522,999912930018713742),(1523,131956429013022),(1524,8412715212190976065690),(1525,7158165463545855164550),(1526,1103514961828012178),(1527,8191228170421394473119),(1528,16174669997),(1529,8006431925674176946232),(1530,15237447501882203758617),(1532,873796744135131270),(1533,8966135548799832473746),(1534,8486470661088258187398),(1535,999920077314154635),(1536,123159127662688),(1537,131956429406304),(1538,133605831139506),(1539,133605831139509),(1540,8966135551548611543186),(1541,131957301805227),(1542,16175055023),(1543,175929981149225),(1544,589328374629706489465985630350),(1546,1040455773166624934),(1547,846764701547470988),(1548,601708682971492773926331384012),(1549,69823804979453883109982342),(1551,15369437304),(1552,614091106047866530115867967682),(1553,1085473625619234989),(1555,75264598379541166459986072),(1556,72846562155764936655364249),(1557,58639802117304089702383750),(1558,1103497370111795359),(1560,13557293213),(1561,127007485845639),(1562,8929224048454000926859),(1563,963870386017198219),(1564,554664240067104857491466551438),(1565,16376553667),(1566,134156727926962),(1567,529900905699019345577358123150),(1568,8486511180284925698087),(1569,8892330556458223648903),(1570,73450656256797614804582554),(1572,968374537145409671),(1573,120960037912749),(1574,1049465171377447046),(1575,1040453573606457486),(1576,1035947225669755014),(1578,1121528814340243657),(1579,1121528814205788361),(1580,131955221282874),(1581,1080987069697228864),(1582,131956428636239),(1583,1080969470195392576),(1584,292764765795901465),(1585,391848905736118303),(1586,463918594066341919),(1587,3800425643785433899033),(1588,12617969311018801094687),(1589,3800425643785635618890),(1590,1080985420965789775),(1591,7600896314770914394139),(1592,1094496770007425226),(1593,67708073929989314959261830),(1594,1008893185533534238),(1595,1080987069696950302),(1596,123158188138560),(1597,131956429291584),(1598,134156727894231),(1599,1080977170870575134),(1600,67705675501939922743779378),(1601,9150620988537844391975),(1602,8412584591307564245127),(1603,564559297937638673671957897362),(1605,71939498793112749145948328),(1608,1080977172481187894),(1609,113262180704314),(1610,8781523983528879317165),(1611,131955221053470),(1612,810742502202261534),(1613,1117025764334076084),(1614,864790096045736000),(1615,58035339234529919429312576),(1616,824256600088977543),(1619,123158187860032),(1620,8191196629278802469006),(1621,123159128309824),(1622,4464634536726975152184),(1623,999910180568653971),(1624,1121530463808970936),(1625,8486466157489234174016),(1626,102816753819818),(1627,1071958427885191337),(1631,130856917516441),(1632,1099009713335787658),(1634,123159128260666),(1636,15033253967),(1637,136355548954703),(1639,1013397337601654926),(1640,9003105614084372316335),(1641,15503966383),(1643,1085494518353567920),(1644,7416487435122425118868),(1645,999914579822854282),(1646,8191142586083341156487),(1648,927848738575360159),(1650,1094500068206264470),(1651,71637267540893617756922050),(1652,133606300901577),(1654,102264380407942),(1656,7158174469095842463878),(1658,16175194339),(1659,73147502307052189104947339),(1660,136905507045564),(1661,7600878270131204579382),(1662,16242229350),(1663,134156526256300),(1664,123159127982104),(1667,9003105588795135115419),(1668,13825294433),(1669,8228144160071323041926),(1670,1071953480082710663),(1671,1004399485672153223),(1674,16242032737),(1675,1657391190910009447),(1676,106115422945456),(1677,1121528814205739184),(1678,8302025740549866750146),(1679,115462278439071),(1681,842274847291981996),(1683,1121529913448865973),(1684,599232499111769452597506064552),(1685,16241639454),(1686,1121502422638133417),(1688,134156257861819),(1689,1099003666827329724),(1691,123708011552928),(1693,12483543070),(1695,3579082729298489442329),(1696,999920077649698973),(1697,1117024664621359272),(1698,75264192533143952200892568),(1699,131951999180830),(1700,1094480824873951410),(1701,1117024664621260968),(1702,1121502422369714342),(1703,131955220676705),(1704,999920077649854603),(1705,9150404799260976144438),(1706,123709554950303),(1707,74959009283906837427200087),(1709,1117015863091470423),(1710,1117015867252736089),(1711,122060287959235),(1712,999920077985243283),(1713,1080995317645164591),(1714,1085498367650685101),(1715,873790147602374790),(1716,136354475917432),(1717,7896134288640320413774),(1721,106115221545133),(1722,1071953480082833547),(1723,8929061902373466046630),(1724,8892199937224012447774),(1726,58639839069350577686372486),(1727,122056126210131),(1728,15100805277),(1729,1008925627905581208),(1730,74960522106096258035064984),(1731,106115154485424),(1732,8412728726839155613899),(1735,1008923974476578905),(1736,132507124932784),(1737,101167351849095),(1739,8781650092014154645675),(1740,1085481323139948679),(1741,8929224048454336471179),(1742,932341339932188702),(1744,68917073752787110241886411),(1745,133603616317621),(1746,1116991675178483832),(1747,963870386419859479),(1748,132507124498605),(1749,74962440810696296556298390),(1750,123709823729818),(1751,8265136729060818509976),(1753,103366643605651),(1754,846779546229653676),(1755,8892357570357997478059),(1756,129757473153211),(1758,132505916629165),(1759,1949911),(1760,1085498365570318505),(1761,8412584595156056244392),(1762,132506990280809),(1763,15839535292),(1764,71939498851661743459262635),(1765,133057014775922),(1766,124806650757288),(1768,1026919682631073959),(1769,8412526040113757872262),(1772,1004408831453962393),(1773,1121502422705234089),(1774,9150548930945954291766),(1775,15101190319),(1777,133605160050823),(1778,123615100178952994481725446),(1779,999920077112828061),(1780,8191282213064751079562),(1781,109413756493959),(1782,1094477526137757831),(1784,123155906158622),(1785,1117008718682546331),(1786,8818584120807644610764),(1787,102816283967635),(1788,1585401225091489880),(1789,15436562534),(1792,58639802162356030840946826),(1793,131955221250102),(1794,1040432681274720431),(1798,9187577554575019221164),(1799,1121521114201645228),(1800,1076490618572988554),(1801,102816485359770),(1802,133605092581515),(1803,9150512885652569923662),(1805,98967590600810),(1806,1026919682631098536),(1808,8486430115490425069607),(1809,837768498281513075),(1810,1094496770007408846),(1811,102266662387880),(1813,136905507012792),(1818,75264598415563367214678169),(1819,8264852966542716223510),(1820,25841342078998),(1822,122601989398551),(1825,1099011913835569335),(1826,292764215704494102),(1827,549710667370013839715072196760),(1828,1076485117055426698),(1829,123708548309145),(1831,8781442908838773768327),(1832,1013416029702013070),(1835,123617129618052973334986786),(1839,1094496770007195795),(1841,1121530462734844057),(1846,15101075613),(1849,14362820694),(1852,1099011914708263090),(1854,123709957578905),(1855,557140121178522127386953613368),(1856,9187577559522083152025),(1857,123709823795354),(1858,136905506914492),(1859,120958897037493),(1860,113647329078528383396937784),(1861,29058392090),(1862,1022430925538082954),(1864,1121502422705283232),(1865,75264635322574957832405161),(1866,950361788171845811),(1867,1121522214183026840),(1868,73753441132027985081565363),(1869,1089998668676251814),(1870,616567590294172163505145585816),(1871,1117025764334076083),(1873,75264487744095128357609640),(1874,133605830877365),(1875,972878684850651159),(1876,9003105609685251973279),(1880,133603750527158),(1881,1441218405574606903),(1882,1080977173152276544),(1883,9150512902143969075257),(1884,35737819144217),(1885,391843957598109727),(1886,136354408104033),(1887,122607761104950),(1888,770141377353998358),(1890,846824436014648203379881992214),(1891,927847637990088801),(1893,8781582520977380917383),(1894,5718882511755428683807),(1895,16175194158),(1896,188022327369750),(1897,95661874184234),(1898,391843407305457695),(1899,1837523630058799170),(1900,175926222970921),(1901,3209985700644520189978),(1903,1950106471098474522),(1904,108202661326189092844003375),(1905,806192165813674015),(1907,977398780709625999),(1908,9187527987483609186358),(1909,126457662455905),(1912,12987624852547017867351),(1913,1121523314097250473),(1915,3210026235790281293849),(1916,75264635291046463315312792),(1917,1094492917622554763),(1918,131948509667407),(1919,6789212565475876470904),(1920,711652309847171095),(1921,9187573055923462799541),(1922,95669055742099),(1923,9187451419145870164116),(1925,15369650290),(1926,132503769030773),(1927,710634408962664680749537681430),(1928,1099008616173101229),(1929,188572083085343),(1930,990902980709662867),(1931,16242032718),(1932,1062972120223932594),(1933,131953878376527),(1935,95661874176031),(1941,69822624243699284918288522),(1944,131955221332032),(1945,12953559208),(1946,122609371717718),(1947,1022417731935420554),(1948,15052993577442286780445),(1950,1080949678986092572),(1951,14966071326),(1952,93698687838172068329078806),(1953,544971292730974230),(1954,614085967522769794793001386134),(1955,56826412996015096181678111),(1956,58639839069355527435075730),(1957,206716307021912),(1959,1121530463137489065),(1961,1121530463137374361),(1964,9003105606937009897652),(1966,132506721984685),(1967,1026919682966642856),(1968,9187573048773214306472),(1969,1121528812863414441),(1970,16242098262),(1971,106110926061674),(1972,13825949774),(1973,13825949793),(1974,1117015860944183375),(1975,7158160953350030549130),(1976,16644522104),(1978,134156526297269),(1979,9187573048775898833064),(1980,1094506663464313004),(1982,12483739702),(1983,68916963040788673559994503),(1984,15033909344),(1985,1067478468093370536),(1986,1441288232415461441),(1988,616567590146598210915469172888),(1989,16107651184),(1990,133054732312673),(1991,2066283055127776673814),(1992,73450656103665879947215002),(1993,9187573055373639614631),(1994,73449401720558119835222150),(1997,604183656134306366123069112470),(2000,7158178969948368552070),(2001,8855473083357954695207),(2002,1121496924475957398),(2005,97318457401482),(2006,68916963067816318839513238),(2007,134156593356973),(2008,1094478076094898315),(2009,532372856547274895651708911754),(2012,9187573055922724569288),(2013,29058392086),(2014,12618036865013211848726),(2015,64685132227683028017020978),(2016,69521130654046725679284274),(2017,55011954648187895542071320),(2019,616566079062971041391935086764),(2021,1012665177679264893948108488729),(2022,1090001967211135142),(2023,83017490432031),(2024,8744783628215225221314),(2028,963857191877664907),(2030,999904682137403456),(2032,67103131409340233508110474),(2033,1121530463808905385),(2035,1085462078800461854),(2036,132507124990121),(2038,86446092128651537480409114),(2039,564567761414635275583612305439),(2040,7084369463005371957271),(2043,58035413048530560877863067),(2044,586850682121749540961545084950),(2046,5050924178894409160182882266366146),(2047,1843416),(2048,8892398118700247040206)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576214 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x126424e838d1ec9 0x2aac1d980b5123a 0x363a05ac4b705f2 0x155420084191ffe) (w 0x3447b28ef7012a 0xa2418986171156 0xdc2d280b50e8e 0x12dc17c8aab05ce)) (q (w 0xee454c87c88193 0x303429987eb1e2e 0x126401b85a50b7e 0x218469541a58192) (w 0x10246b082430e42 0x32424c81a50fde 0xc4c30b87f905f6 0x169405a87470512))) (q (q (w 0xbe455582e7006e 0x12bc3e440c9896e 0x1fe42478409084a 0x1d1c14483130c2e) (w 0xbe455582e7016a 0x106401b85a5096e 0x1d946308d2a834b 0x6943f78a0d0b5e)) (q (w 0xbec17f8e1b0832 0x185c3fc80c9091e 0x2d43a382890626 0x12dc17c8aab05ce) (w 0x34a0d2c0370b4a 0x34ac3fe8091021e 0x186c2ee846d0eca 0x185c3fc80c9091e)))) (q (q (q (w 0x2d43a382890626 0x1b0417c8aab05ce 0xdc2d284b70602 0x10bc205410f834a) (w 0x1f2423c8b350eca 0x187c32a810f094e 0x185c3fc80c9091e 0x2d43a382890626)) (q (w 0x12dc17c8aab05ce 0x43e0d280370b4a 0x25e404887651a55 0x1fbc20488990aa2) (w 0x32424781a5021e 0xa2418986170ff2 0x12dc17c8aab05ce 0xdc2d280b50e8e))) (q (q (w 0x1c2467b8c2a8193 0x40c14c89550876 0x1fac1a8801c821f 0x30542748e9b1e2e) (w 0x6240c784f119fa 0x28442e859100d2 0x186c4bc8897101e 0x226418985510c2e)) (q (w 0xb9c3c98707097a 0x169405a87470516 0x12dc17c8aab006e 0x11e457587c8803b) (w 0xbe455582e708da 0x69601b85a5096e 0x74695849d021d 0x69417d879501ca))))) (q (q (q (q (w 0x169405a87470516 0x12dc17c8aab006e 0x53c6648f16803b 0x25e4047813f11c2) (w 0x1aa417388990aa2 0x1274081801d0192 0x169405a87470516 0x12dc17c8aab006e)) (q (w 0x126421884ae803b 0x37940428112871b 0x1f242538f390bb6 0x25c0508069071a) (w 0x25e42f18655013a 0x15ac30c861f1a56 0xc4c00e85510ada 0x1fbc14581a51132))) (q (q (w 0xb9c3c987070fa6 0xc0436082f91556 0x1aa405a8747096e 0x7601b85a50192) (w 0x358400b808d1389 0x2d8c28585af050e 0x21b466985eb181a 0xc043ca8499086e)) (q (w 0xbec17f8e1b0572 0xdc2d2883c810b 0xbec17f8e1b0e02 0x7401b85a5096e) (w 0x16bc0878178812f 0xbe455582e70b3a 0x3d943ca80b50e8e 0x386c15c850710da)))) (q (q (q (w 0x1aa425b82fb05fe 0x27601b85a50192 0x43c6958ad31e71 0x235c30b846d0ff2) (w 0x129404b8003062a 0x1e543c987070fa6 0xbe455582fb05ce 0x1d1c25b83010d82)) (q (w 0x169406486a9016a 0x110c2574097806e 0x25c3e4849108f2 0x169406486a9003a) (w 0x10647ff401d806e 0x2b4c76b4097803a 0x108c18986170ff2 0x318c7b241138516))) (q (q (w 0x1f2408987ef010a 0x1c1c3e987d5012e 0xbe455582e70f26 0x1d1c25b83010d82) (w 0x169406486a9016a 0x5d2042c01d006e 0x5e60a28ca90156 0x5c78b88c31991)) (q (w 0x25cc0bc805700ba 0x214695849d0206 0xbec17f8e1b0f2a 0x169406486a9016a) (w 0x33f2042c4b7006e 0x1fac446898b031e 0x1d9445b85b10786 0x1c1c3e981131a56)))))) (q (q (q (q (q (w 0x39436087950f26 0x25c3e480850006 0x7405a87470516 0x169418080c90d52) (w 0x2aac17387d5006e 0x57a089c4b705f2 0x1be2d7806f021e 0x1e542f5809d16c6)) (q (w 0x21404b8003016a 0x2e2415c830105f2 0xbfc70d81130fde 0x32435484b705f6) (w 0x7420c80370b4a 0x23446e8df6813b 0x15f47408ad482f3 0x6961a3834b08fa))) (q (q (w 0x22dc08788731a55 0x5e4783808f05ce 0xc04e81cd034a 0x21404b81130fde) (w 0x1aa400e84191556 0xbfc70d80b50192 0x1e5417c830105f6 0x1f5425b80370b4a)) (q (w 0x142c03785a2813b 0x1fbc15c81a5013a 0x1e5404b80030226 0x7420c8085016a) (w 0xbfc70d80c90d52 0x12dc18082f905f6 0x763ea80370b4a 0x274a037c2051f19)))) (q (q (q (w 0x179c14b8085901e 0x23c05881291562 0x1fbc2b4825b04ee 0x34ac0738a4b19fe) (w 0x31247b2819d0206 0x41400b81811b6a 0x12dc00e82df020e 0x179a04bc0370b4a)) (q (w 0xa5c5654085810a 0xdc2d28ab10f7a 0x12dc0818d2b01ce 0x303404b409d9eca) (w 0x12dc00e81811b6a 0x65c1538276812f 0x11fc1d640b58162 0x21942dc8c9b04c2))) (q (q (w 0x2c405a8e1b1f06 0x5c07c82dd0f2a 0x2d616f8107020a 0x31c6c781a3078d) (w 0x26f42df827f1eca 0x16e423f847908b2 0xb7470d8f83038e 0x34ac0838105002e)) (q (w 0x2d455882df0206 0x12dc01b85a5003a 0x2743f740c78faa 0x65c7d28db51f66) (w 0xb743ca80c702f6 0xb7c0838105002e 0x169400e8097016a 0x31e3ea84b7006e))))) (q (q (q (q (w 0x32606981110625 0x363c140810f9412 0x194406c83110f92 0x1fe43f785dd0c2e) (w 0x4a47b2809d0bce 0x31c04780c3004e 0x1b0404b80b51562 0x3e408380171a56)) (q (w 0xb7c07381050206 0xdc2d287950faa 0x94204bc4b7003a 0x4743f785bf013a) (w 0xdc2d284b70186 0x16fa05ac097003a 0x7425b80c784a2 0x36ac5a48f9a8227))) (q (q (w 0x326c089809d1be6 0xdc2d287d50fde 0x12dc04b8231003a 0x11fc7d6409d816a) (w 0xd3c2148952823b 0x65c154831082f3 0x4746258178834b 0xa447e54179849a)) (q (w 0x194450480c91e72 0x179c3fc85dd0c2e 0x24c50c87c91b1e 0x7540bc8f6501b2) (w 0x34ac36081a51c36 0x944073810301f2 0x2ac405a809d0b7e 0x1e4c38387d30faa)))) (q (q (q (w 0x7401b85a50f2a 0x27625b80970462 0x386c326847f1895 0x1e5412681a51c02) (w 0x2d605880050462 0x1fac40f84f30a99 0x6240d184f719fa 0x744e4827d1c36)) (q (w 0xdc2d287ef0162 0xa0405a865d101e 0x1f5401b85a5013a 0x7425b80970462) (w 0xfe44ba80e084ef 0x1fbc13b865305b6 0x16943ea8281016a 0x25c118801d006e))) (q (q (w 0x1c947b2809d0162 0x2d1416d4277896e 0x20c4407858d0ad2 0x7401b85a50fde) (w 0x2d615580b4850f 0x16943ea8277050e 0x25c04e801d006e 0x347213bc4b71eca)) (q (w 0x2c2c33589750e56 0x11e42dc8a0b01b2 0x16943ca87d504ee 0x25c118801d006e) (w 0xa1e3988277896e 0x1f2420e80b50fdd 0x12dc3ea8277050e 0x25c00e80370b4a))))))) (q (q (q (q (q (q (w 0x36aa05acf65013a 0x27242db8e1b02f2 0x2c408980b5023a 0x16943ca87d5013a) (w 0x25c118801d006e 0x41c063409d896e 0x25c11c809d002e 0x7401b85a5096e)) (q (w 0x386c0838f2a812f 0x6c412883550a6a 0x29442df8a4b03fe 0x1242fb839b0386) (w 0x16943ca84b70236 0x2aaa04ec01d006e 0x1fba04bc09d012e 0x27655882590df6))) (q (q (w 0x1d1c20c8431085e 0x1694073830d012e 0x12dc0818d2b006e 0xa2c48c40b5895e) (w 0x29943f780c78ff2 0x1f5405a8f6501b2 0x39c04b87470f2a 0x40c69580370b4a)) (q (w 0x12da05ac01d096e 0xa2408740d98e06 0x3640098ab11b1e 0xe6c2ee86170ca2) (w 0x28743f785e70ff2 0x2c2c39380a114ca 0x1d1c3ca8f65130a 0x1b0408280e7012e)))) (q (q (q (w 0x16e40818d2b01f2 0x1f2400e85b7096e 0x4e01b85a5016a 0x3661cd84290065) (w 0x12dc08189611a55 0x169404b87470516 0x1f5406c87ef006e 0x4c01b85a50f2a)) (q (w 0x10cc215809c81b3 0x1d1c3ca87d50832 0x1694073830d012e 0x12dc0818d2b006e) (w 0x2714354409d8026 0x1fbc2c1894104b6 0x1b84072410f8ad2 0x3dfc5b28c0d0502))) (q (q (w 0xd3c27d80970e8e 0xdc2d28795079a 0x1aa2089c4bd0faa 0x17b45a381291d4e) (w 0x160c087825b0d06 0xf341a7809d0226 0x1e543ea80d92002 0x5c07380970e8e)) (q (w 0x40c6958105020e 0x742db82610b72 0x2d43e484b701f2 0x20f400980370b4a) (w 0xdc2d280b50f92 0x1fac0378db4813b 0x4c04e85250a42 0x16dc5f680b50f92))))) (q (q (q (q (w 0x5c04b801d0b72 0xdc2d28105020e 0x277c41e4013896e 0xeec3d6835d00df) (w 0x12dc0828107002e 0x116c3ca87d5116e 0x169400984790f92 0xd844954013806e)) (q (w 0x24405086a900d2 0x2763a38795011e 0xdc2d284791991 0x27045a840b59e2e) (w 0x2fb42da40d98532 0x310c087c2df0e06 0x22dc003847f0227 0xa044b186a8823b))) (q (q (w 0x33f40c789171d72 0x845de80e502be 0x364695811d00b6 0x1d1c3ca84b70faa) (w 0x4c55b830d012e 0x120423c847f003a 0x36605a80370b4a 0x1aa417188dd01b9)) (q (w 0x242475c81bf0502 0x34ac0af80a11c72 0x16c010805901ca 0x11e4186801d096e) (w 0x44c01b85a50902 0x1c05a80d91eca 0x2adc04b8747096e 0x22dc23f801d0026)))) (q (q (q (w 0xdc2d287950faa 0x34ac6328cfc816b 0x1aa43f78ca91646 0x1d1c25e82890516) (w 0x1e543ea88b7012e 0x12dc6cd80171eca 0x39401b85a5016a 0x1d1c5568d2a81b3)) (q (w 0xdc2d28f65012e 0x36cc0a240d981b2 0x44c47180d88227 0x7425b8d9b002e) (w 0x2d401b85a50026 0x26f4384810e81b3 0x22dc23f88f10a56 0x14ac6d9810e8227))) (q (q (w 0xd645f281130762 0x4c04b84b701b2 0x1f5445b847f003a 0x36601b85a50f2a) (w 0x2e41718ec11a55 0x23c00e84b700ee 0x14c4868d2a8227 0x33f40c78113002e)) (q (w 0x23c6be80e51836 0x25c3a384b7097a 0x36405a801d0026 0x44e01b85a50f2a) (w 0x11e43e4838900dd 0x5a037c0370b4a 0x2d4009806f0742 0x1f5445b835901b2)))))) (q (q (q (q (q (w 0x44c01b85a50f2a 0xa0406e86a880df 0x8ac03989eb157a 0x17416f8d2b02be) (w 0x743ca84b71afa 0x16942408479061a 0xe8c4984073806e 0x32bc7d581cf03ba)) (q (w 0x11e43e4801d05c2 0x12dc6cd801700e6 0x2d406c806f1eca 0x169404b87470026) (w 0xd3400b406f806e 0x247c039c97305be 0x25c00980b500de 0x12dc01b85a5003a))) (q (q (w 0x7400982de81b3 0x8ac48d4113896e 0x30d427d8cfd031e 0x22dc00b847f0fb2) (w 0x2fb467f87950faa 0x36408982430302 0x1bc03980e5097a 0x12dc00e8013016a)) (q (w 0xdc2d280970e8e 0x1fbc2148b64823b 0x1f6461a8a83023a 0x2fb40c0824f19fe) (w 0x36400b81130486 0x11fc05a806f00e6 0x16943ca84b70faa 0x4c04b801d006e)))) (q (q (q (w 0xb7c03f875680df 0x12dc009806f08ca 0x1192009c097003a 0x572037c2df02e6) (w 0xc8c4ba82b3166a 0x5c0e78c851bb6 0x41408180f9020e 0x1edc0ee8f8300de)) (q (w 0x1be4d18a031666 0x5c58582050561 0x41408387eb0e06 0x96c16f8db511ca) (w 0x268c037818104aa 0x25c00e87d51406 0xdc2d280130ef2 0xde4208406f896e))) (q (q (w 0x34347b3828109b2 0x2394614821b0a8e 0x16ac3818cc10a6e 0x203c0098779003a) (w 0x129c20c85e7114a 0x27409487f90ca2 0x11fc3ca88b708b2 0x25c0828107002e)) (q (w 0x40c69580e70faa 0x11e43e4846d096e 0x1ce01b85a500de 0x7e40fd83af12bd) (w 0x36d403981f70436 0x4c3bc801d16de 0x1f2425b809708b6 0xdc2d2806f08f2))))) (q (q (q (q (w 0x14f452a8d1480e7 0x93c6988f751a32 0x116c00b807317da 0x25c25b8105020e) (w 0x11e43e480130ef2 0x60401b85a500de 0x34c429e85be802f 0x8d412a8d19021e)) (q (w 0x7400b82df126a 0x12dc0098779012e 0xdc2d2806f08fe 0x33046db8dc0802f) (w 0x2762d587031f06 0x18347b286551411 0xadc1338ab1137a 0x3eac0c78b590502))) (q (q (w 0x80467e80e5039e 0x27464d8c571646 0x34657807f0716 0xb7c115824300ee) (w 0x11fc2368747097a 0x11e43e48795116e 0x1f5404b8b3300de 0x4c3bc801d002e)) (q (w 0x27625b80370b4a 0x7745b382b702b9 0x40c16c8073119a 0x5c59987b7013a) (w 0x1de403784790902 0x12dc3ea80970026 0x4e00e80370b4a 0x3a7c2c283b91ecd)))) (q (q (q (w 0x247400e84b71e32 0x169400984910f92 0xb6478a4017806e 0x2472037c97b0486) (w 0x169424887c91dfa 0x2ac2039c013006e 0x30a407382810aa6 0x12dc6da82df11ca)) (q (w 0x3d942de801d0f2a 0x4c24e8d2b0932 0x169429b8f67103a 0x341c54097806e) (w 0x28bc4bd824300de 0x208c16d406f8936 0x3d9c04b806f0b56 0x5c03985370a42))) (q (q (w 0x1d1c050801d096e 0x127469580370b4a 0x5e00984991eca 0x1614145871505ed) (w 0x1d1c050891d003a 0x5c55584991eca 0x127469580370b4a 0x93c2ce40978026)) (q (w 0x1fbc7f185051c36 0x1bc45b85ab012e 0x1e5425b87d50456 0x4c00e80370b4a) (w 0x1be03985230a42 0x2294597820b1c35 0x299439385e70fde 0x1bc16f80e708aa)))))))) (q (q (q (q (q (q (q (w 0x7425b80730a46 0x1f2424c8f65123a 0x124400b8aab0e8e 0x127469580370b4a) (w 0x16f462a40178026 0x3c6445b8e9f1dfa 0x1f5400b806f8b72 0x247400e8795096e)) (q (w 0x169400984910f92 0x1f540374017806e 0x1f2448e801d0f2a 0xdc2d28491096e) (w 0x18448e406f8026 0xe455584991eca 0x34ac24884b7002e 0x245201cc013093a))) (q (q (w 0x3d8c1a783110362 0x386c01c824d0552 0x1f5403985210a46 0xdc2d28795096e) (w 0x5c00985bd003a 0x3a1c7a4403980de 0x8c416f810508aa 0x7400980170072)) (q (w 0x12dc01b85a50f2a 0x119c24e8c728027 0x3ec433840179b5a 0x2c7c17a81ce803b) (w 0x286c327816f033e 0x16fa01bc013072a 0x97c721801708a6 0xb5c0068dcd09c6)))) (q (q (q (w 0x11c009801d03b6 0xe60cc80370396 0x158453b84c91c39 0xb5c58c81990072) (w 0x37b413d801d03b6 0x16bc00b40398026 0xe432780618ac2 0x7416b81cb008e)) (q (w 0x2c6413d8037001a 0x27ca01cc0131bda 0x9ec01b8039020e 0xde0098ded1632) (w 0x185417c830f0de9 0x39c1738103020e 0x1a340d3877e8073 0x327434c876f0552))) (q (q (w 0x1fe445286170626 0x1be14081290bce 0x22ac4078ec50b19 0x1b9c30b861b0842) (w 0x1b5c36782a90626 0xbfc037868f1932 0x4c173828105f2 0x30c05880bd006e)) (q (w 0x32d458f80e70072 0xa04009884913e6 0x12201cc08f006e 0x149a037c2a50536) (w 0x23fc2dd853f1a96 0x73c3278a3b0976 0x6142bd8ae7053e 0x1401b817d0302))))) (q (q (q (q (w 0xae00980230056 0x7ec0db84a11359 0x22c1de814280e7 0x1cc1078d0f0a5a) (w 0x1401b8273039e 0xb5c01580130046 0x1bc4e740978072 0x1be0588037012e)) (q (w 0x33e404bc4c71f05 0xb5c015806f034a 0x1f3a015c0390026 0x35741dc87711132) (w 0xe2c1a2844d095e 0x15a42d784670286 0x239c299852d0116 0x343c17c8561136e))) (q (q (w 0x76c03984bb041e 0x2d4c49a89a105ce 0x8c06180b10056 0x9cc1408013000a) (w 0x16fa011c039006e 0xae0e5861106e2 0xe941b78345169d 0x2bf44d681bb11fe)) (q (w 0x2ec261864f1b9a 0x18442de8a9b00f2 0x95c13981cb0056 0x740ed82d7006e) (w 0xae01c80130046 0xac4d08e151fb1 0x8c00e803905ae 0x128470e402b8026)))) (q (q (q (w 0x4c2ab8c2c80df 0x22ac2008c6c80e7 0x29243b8409d8c2e 0x357404e83130ede) (w 0x5c0458aa708f2 0x1cc72183c5093a 0x27dc02380610c9e 0xac06080b70c22)) (q (w 0xb9c047828105f2 0x1bc15382a905ae 0x8c00e825703b6 0x7601b80130072) (w 0xbfc4248f830b71 0x116426481690012 0x286c2b089af0672 0x180408381051e6e))) (q (q (w 0x4c00e89fd0366 0x137c288401d806e 0x231c71581c3036a 0x2e4c02482a51a9a) (w 0x1ae44734023893a 0x1de2015c49d0026 0x274a01bc74f0b52 0xe62b48567113e)) (q (w 0x23c5c98ea909c6 0xa5c06086251ce6 0x2b434b8023006e 0x9e40158f7104f6) (w 0x1582030c01d0026 0x18432780398072 0xac7b88625052e 0x3040568e730d2e)))))) (q (q (q (q (q (w 0xdc13c827b011e 0x18600e80130046 0x6cc16286b915cd 0x1840098023093a) (w 0xda037c0d10b0a 0x1ce3258621062e 0x11ac23c80411871 0x10041e28b3f08ca)) (q (w 0x12740b7810100e6 0x2f406880610502 0x9fc0608e73016e 0x74009802300de) (w 0x9fc0608e730072 0xa04009801d00de 0x30c40b0403980c2 0x359c0a2813f0082))) (q (q (w 0x282c1ed81a31e6e 0x95c61d85630c9e 0x6cc162857b15ce 0x4c011849d04fe) (w 0x189401c406f80c2 0x344037808f0182 0x160201cc585003a 0x11e4258406f8e52)) (q (w 0x1ba039c49d029e 0x1be2c28e73083a 0xf545bd8a530dd1 0x1064039806f1df6) (w 0x2d6056849d0026 0xa040cf891701c9 0x2de056827f0312 0x158405dc5691065)))) (q (q (q (w 0x1a5c05a80b70c9e 0x4c01180370072 0xe60308281003a 0x22ac3288a0902ed) (w 0x39cc20c809d0802 0x12040478f6911e6 0xf141ea846d08f2 0x9fc297852909ae)) (q (w 0x16fc32785631686 0x15cc0158e270d2e 0xaa414f82ab11ce 0x18414080391ee2) (w 0x74009849d0046 0xae40d858c8047 0x158c2b485731ee2 0x4c0498abf078a))) (q (q (w 0xe600e80231a76 0x1a0c2f68aed04fd 0xb147b881b30b1a 0x158c2b4825b0ae6) (w 0x4c01c8e7307aa 0x7434b80231a76 0xfbc02440618502 0x354204ec2a50127)) (q (w 0x5bc1b2835f116e 0x13c6af84c30c9e 0xf5424c8b7b1bc6 0x22da05ac013180a) (w 0xcec3278b4309fe 0x15cc70788f30cf2 0x106405a862511ce 0x74009809d00c2))))) (q (q (q (q (w 0x239c26d864e80c3 0x184009809d9c56 0x189414b803880c3 0xdc7b886971ce6) (w 0xe600e80610126 0x2de2b184190175 0xa5c01c83d5016a 0x1847b88093006e)) (q (w 0xe600e86970026 0xe400982ab0139 0x15e41e8856280c3 0x2f622084ae813b) (w 0x740118add1a75 0x3063278e0501ca 0x2f624884790179 0x2a2c17385691cfd))) (q (q (w 0xcec1a785250b72 0x2f424884790986 0x226403a8a58817b 0xb9c1848be91026) (w 0x16cc2dc85690aae 0xcec45b834f0a4a 0x2d403740d18986 0xa7471380bd0832)) (q (w 0xa041518037054e 0x3dc4009809d0182 0x2d600e803900c2 0x15a4527846d1699) (w 0xd143278aa7016a 0x389c05e8f8101a2 0xa8c01b82a7053a 0x27406082810072)))) (q (q (q (w 0x7401180611ee2 0x2dc423240d98026 0x11b45278ac30aae 0x3441a280d9195a) (w 0xa8c01b80bd1f02 0x34ec0308f710502 0x389c55380b50046 0x30401c82a7053a)) (q (w 0x4c00e809d0c9e 0xc7e788b4816b 0xdc71380bd016a 0xa0415182a7053a) (w 0x8c69d864f0182 0x2740308f710072 0x374a05ac013003a 0x3e2c27883431aca))) (q (q (w 0xee42c481ad04f2 0x22ac563867d0502 0xce42b084c90ad2 0x3e042b384530b7a) (w 0x30140308f7100de 0x3da401c80031942 0x124409c80370936 0x7400980b51d4a)) (q (w 0xd4c45a8dfa8183 0x30420083ff011e 0xc24d806f1ed2 0x1847b880390922) (w 0x30147398567078a 0x30600e8013016a 0x3da432d8353120d 0x3e042c58ddf0cfa))))))) (q (q (q (q (q (q (w 0xc84140818909e6 0x9ec13f8f8b1bf6 0xe46068ca1116a 0x15842b480611ee2) (w 0x4c05a8c051ce6 0x2b5c1ce40d1803a 0x191c2f686390256 0x3e0206cc3ff0c96)) (q (w 0x44e00e810f8776 0x1a0c52b88390b19 0x1bbc3a8875b0356 0x34ec0898479153e) (w 0x15842b48f710046 0x12401b8013016a 0x344072801d00c2 0x44e060808f01a3))) (q (q (w 0x221425780db04f5 0x148c7c5411d88f2 0x214414088328273 0x47403780370ad2) (w 0xce404781131ed2 0xe42b084c90ace 0x4c05a8c051ee2 0x7403080c10092)) (q (w 0x34606080d08093 0x474089c06f1479 0x8c69d80d11ed2 0x15842648f710072) (w 0x39cc2b383c50672 0x7400980b5180a 0x34602480610182 0x11e425780d71145)))) (q (q (q (w 0x39cc7b88113023b 0x34ec060804901a2 0x301403080390046 0x2d42b383c5003a) (w 0x274009401d8026 0x1ad42d486c08047 0x1261808b008073 0x31c2030c52d0685)) (q (w 0x15cc2af409d8932 0x30624e843a816b 0x3582068c52d0351 0x14a424641138932) (w 0x50e2998bc6827f 0x2ff20b9c49b1051 0x12745f74177800e 0x486251812082f3))) (q (q (w 0x210208ec4910239 0xf2c6a841998936 0x6960068de88347 0x29720d3c1ed14e5) (w 0x14bc20a41a99abe 0x61e0c38c10835b 0x2a520f6c1811a45 0x14ac61041f783be)) (q (w 0x7fe1cb8ff883f3 0xc82100cc3f1445 0xd244f042058b0a 0x8c614f8ea28417) (w 0x30620fcc34103f1 0x10c46f142358932 0x90e1b5864e8473 0xf54602824d882e))))) (q (q (q (q (w 0x4a4034808f0932 0x94600e801314ca 0x378c2b18419132d 0xee41ab425b87aa) (w 0x1b413684cd09ea 0x199c32085f3045e 0xf7c311833d1182 0x22117c4a708e2)) (q (w 0xe0212fc2b3055a 0x2ac66e426186a6 0x1dec2798fdc84e7 0x327c3bf82190b22) (w 0x22ac310867d0626 0x357213bc4010c96 0x83c13b8419166a 0x384c1fd801319a2))) (q (q (w 0x7412c82e705ca 0x143213bc2df05f2 0x7ec1c581bd068a 0x30340608b930a66) (w 0x13242d78e1d19a6 0x9da0fdc1cb05fe 0xafc0fd8563078a 0xb94709801d0026)) (q (w 0x2c04782df05f2 0x2e4a0fdc145004e 0x4c0fd88e71c92 0xb940e582df05fe) (w 0x51400e83fb0196 0x158c2d7846483f7 0x4c0a281fb00f2 0xf6c0b541fb85be)))) (q (q (q (w 0x17402b899319b6 0xb940e5801303f6 0x19c07a405d893a 0x34c134824907ce) (w 0x108404a828f12ae 0x19f4325860f0bc2 0x40c02e40f59156 0xb9417f887a80bb)) (q (w 0x17424e81031446 0x292202ec3fb003a 0x1dfc43381fb883a 0x354463894904ef) (w 0x50400b808f01ae 0x140068047028a 0x4c07289a1153a 0xbfc173849d00ba))) (q (q (w 0xb940df8a2305f2 0xf6c7f040178206 0x72c139816b014a 0x40c4c982e5002e) (w 0x5e02e8013093a 0x249202ec5010c9d 0x3e02052c49d01e2 0x9ce50585b7144e)) (q (w 0x47a13dc58d0ad2 0x12040a38c310076 0x3dac7c0403b81e2 0x4f44348059023f) (w 0xc2c0788481028e 0x5ec055830d093a 0xee0bd803a850f 0xddc01680591ed5)))))) (q (q (q (q (q (w 0x2ac4458f81088e 0x2ac06f89450366 0x195413d42998046 0x257430d861f101e) (w 0x23414c814f00de 0x8c00382870076 0x747be8f710516 0x74c1e181388077)) (q (w 0x3e0404680e116fa 0x1c002814f028e 0x305a09cc1eb0156 0x374046848103ce) (w 0x4e605580070272 0x16347c085691bf1 0x203c32a814f0832 0x186c30f80dd01c2))) (q (q (w 0xc240f28313011a 0x2f547c540dd85ce 0x3da46fd8bf106a6 0xb45e881890342) (w 0x1bc070844719b2 0x15c0528ccf011a 0x3dc4055800707f6 0x894786858c814b)) (q (w 0x305a0e9c0e10832 0x203c0e9808d028e 0x4e40f083170c36 0x389c06e80a501ca) (w 0xc341fd803b057a 0xa2c01180ab000e 0x7400b8f7d1ee2 0x2964268f808077)))) (q (q (q (w 0x37620c807300dd 0x3da209cc14f1115 0x20441dc8dfb1866 0x2bec7c581391f02) (w 0xa2c00588b7069e 0x15ec0c2801d1efa 0x2a9c6fd41d38026 0x127456383ff06a6)) (q (w 0x9ca0f0c3fb01ba 0x3da40f085b1168a 0xfec06e85271b32 0xd14009857b0302) (w 0x11e45a68f8083c3 0x4c2bd85b308da 0x9ee3118be283cf 0xf140e981e103cd))) (q (q (w 0x37401d857b0ac6 0x4c7b880230516 0x5c00e8f7d07f6 0xee47468f688077) (w 0x29e206ec007000a 0x74e2b98b57088a 0x193c0e980dd1f15 0x23442b9856311ce)) (q (w 0x110c03941d38026 0x7840e98f8083c3 0x275a01dc0170076 0x29e466b827304ae) (w 0x3e2c3288b571962 0x107c55c80dd1156 0x3a5c2b98f7d0d2e 0x4c32783c5061a))))) (q (q (q (q (w 0x185c20c860481bb 0x11e41738313095e 0xf1406e8f811416 0x4c47385730ac6) (w 0x1a5c1448095093a 0x7400b8f7d0076 0x180c76c85f081bb 0x1a0c3ad81670c42)) (q (w 0x226417682ef05d6 0x3c42b4803913a6 0x11942b1816300da 0x225c1e2826b04d2) (w 0x11e45638ac50802 0x25424e80130a96 0x747be86970512 0x5c06e86251ee2))) (q (q (w 0xe20b3c3fb0076 0x178423280c901e2 0x1a0c1e2846d0c42 0x12744e9878d195a) (w 0x9a20e9c289012a 0x188430783130592 0xf14200864b01ea 0x3e040e985690ac6)) (q (w 0x3747b8862502ce 0xec34b80950512 0x3df41fd80130a96 0x4f201dc01d002e) (w 0x3dc0a38c310082 0xba417686f10072 0x16a43ad40dd893a 0x200c200413d8fa6)))) (q (q (q (w 0x1d420a3c41d0516 0x74e3c981678b52 0x129c1c783e314d1 0x187c40786550b1a) (w 0x152c18b841d0c36 0x7860e9813d0026 0x13ac2e4803102dd 0x13c41c78dfb0c5a)) (q (w 0x129c0c484cd06a2 0x195413383ff0b22 0x92444b88ab101e 0x185c30d861f0ade) (w 0x5c406e83131132 0x26c051869703c2 0xf6c0a3808f012a 0x74c09e8013078a))) (q (q (w 0x1bc2018c41d0516 0x3c407e803905d6 0x32b423681a308ca 0xc42b185691132) (w 0xec24e8013083a 0x5c7be8f710516 0x3f46784031803a 0x158c74181a30af6)) (q (w 0x127423c88950026 0x28e56384008137 0x4e434b8625012a 0x3e0423c809b078a) (w 0xfec7b8828b0062 0xec00b801d1efa 0x18844a58e848063 0x2ae4524864b08ae))))))))) (q (q (q (q (q (q (q (w 0xa047c08697012a 0x38ac20c843f164e 0x1c441a284ff11e6 0xf141ed816f0202) (w 0x3ac446885630c9e 0xec01888e70ae6 0x127400e8f7d0026 0x2d0c7494031802e)) (q (w 0x239c2b98f770c9e 0x9ea01dc8a10026 0xa3c3c6826907c6 0x11b41c7803b1ee2) (w 0x22ac3078651094e 0x74c09e8ab90c96 0x3df404a8031006e 0x26e20f801d002e))) (q (q (w 0x34c13480671329 0xf7c34185e10c1e 0x15a4656858d071e 0x152c7b88563051e) (w 0x2540e9813d0026 0xf1420f801d1efa 0x26c1e2886f00cf 0x38d204dc0170026)) (q (w 0xec75888d108fe 0x37600e8013056e 0x3c615982ad1c4d 0xca4799821f1099) (w 0x23f44264139864a 0x1a5c0a6813901e2 0x5c01880370136 0x3e040a8888a8137)))) (q (q (q (w 0x5c01880370136 0xc627985c2802f 0x183c542409b831e 0x2ad432580f5059e) (w 0x4c2a5806718d2 0x5c69d801d1efa 0x2e1c39740678b0a 0x221c47e832708da)) (q (w 0x1a5c15980f11e66 0xa044458f8100ce 0x3ccc181832681e3 0x5c600981c3056a) (w 0x5c47b8841d01e1 0x2922078c88b1f02 0x158c2db845908ae 0x3be20b8c41d0026))) (q (q (w 0x4c2b9803b01ba 0x7867898c6881bb 0x4e2033c28f00cd 0x3c64458f8101e2) (w 0x36d42bd821b1ee9 0x231419381d90f6e 0x4c07882f916de 0xbe468382de81e3)) (q (w 0x79e20e8cac8273 0xb0c06d837d116d 0x16fc6da84d709c2 0x7468c845519a6) (w 0xcec2b982df01e2 0x231400981390c9e 0x39246e440db85f2 0x342a13dc1d91f56))))) (q (q (q (q (w 0x16fc53884ed004a 0x38446da81b30376 0x36c50181dd012e 0x5c327827b1a32) (w 0xbe416f8043118a 0x4c09c857b16de 0xdb4032802c81b7 0x149c68c834504be)) (q (w 0x14cc64282070326 0x25c7088db50a5a 0x280c0b585bf03ba 0x1a2403e833908be) (w 0x5c00e80db0ace 0xbe416f8043118a 0xfec09c857b16de 0x39e40b840438026))) (q (q (w 0x4c7b881e70ad2 0x3df400b8d3b0142 0x11e47c0846d003a 0x3c418e82810086) (w 0x115c2298244812f 0xadc2b1869708b2 0x28400980970ae6 0x747be80171a76)) (q (w 0x25e02184791f02 0x25c06e8a131ee1 0xfec23684791f02 0x10c7be80171a76) (w 0x41174097803a 0xf0431f858d035e 0x31a420184a708de 0x173445286510b12)))) (q (q (q (w 0x2bfc2f387f9101e 0x4c2a581530072 0x107405081d3027a 0x740338f7c8003) (w 0x25c01d8f71083a 0x3c4c20040678086 0x158c2b4800081b7 0x19c34b81e1078a)) (q (w 0x3df40788013083a 0x3dc400b8d3b003a 0x602180970076 0x158c57f85690109) (w 0xa3c00b8d3b0026 0x47c081590d2e 0x25c01d8f7101e2 0x19e00e80431efa))) (q (q (w 0x284420080ed01e9 0x189401c8067078a 0x3e040ac81570d2e 0x25c01d8f710002) (w 0x10c7be8d3b0142 0x4c2a5801d01e2 0x28a000c01707f6 0x3e04248847914ae)) (q (w 0x34ec05083c5028e 0x747be828b002e 0x1ba01dc001006e 0x20cc1fd84191ffe) (w 0xa2c01d85630ad2 0x3df400080370026 0x2224537403b803a 0x32c471a8f811f16)))))) (q (q (q (q (q (w 0x27bc14086971cc6 0x194413982e70626 0x39c32588ab0c42 0x15cc0508a110802) (w 0x79471340438026 0x13fc6998b4104ae 0x106446388f3141a 0x158c32783c50086)) (q (w 0x239c2b98eb111a2 0x34ec01b803b1ee2 0x5c00e80131efa 0xbec6e6403b8002) (w 0x302c171404385fe 0x16dc67c8459072e 0x283432784f90086 0x4c473857311e6))) (q (q (w 0x116416f40678076 0xec30980858b6e 0x1b9c05080010efe 0x1064033874d002e) (w 0x1c2c4ec4097803a 0x17940c982610fd2 0x114c22e845f10f2 0x1f841e283fb0b7e)) (q (w 0x9843f440dd8736 0x18bc1e280dd0a62 0x238a06ec3db11b6 0x155c06e87b30936) (w 0x37458180e481bb 0x743a680010efe 0x19c01d80170dce 0x25e00980970832)))) (q (q (q (w 0x7437381e10e99 0x37604b83c5002e 0x284431080e7133d 0x3c663480a10c96) (w 0x51e58181e10e69 0xee478084430db1 0xc5c30b88ab0802 0x1b2c36786d50dc6)) (q (w 0x3947158281028e 0x195c67a84d70a5e 0x10c699417191ce 0x6be22282b90327) (w 0x28241738a0b0db1 0x178432883130192 0x100432588ab0c42 0xa040d78da70d1e))) (q (q (w 0x13fc0c940c987f6 0x1ac40648e2b0a02 0x5c00e86cf0092 0xf1419c803b0002) (w 0x23440338573012e 0x4c06e88e70c9e 0x16dc1cb8cf88193 0x140427f8043069e)) (q (w 0x15cc04241af8ae6 0x36b2042c0130076 0x39c2438a8b0726 0xddc508834f0892) (w 0x6cc15c84ed1b4e 0x6bc71580850086 0x193c1f481710192 0x239c2b9806711a2))))) (q (q (q (q (w 0xce41e2809701ba 0x5c1fd801d0026 0x37d2033c03b0002 0x211c0b440858b7a) (w 0xd140d18e5f143a 0x6540e7409786ee 0xbc46a82dd02f6 0x193c04284ed012e)) (q (w 0xdec1a280130ace 0x6ac32c409786ee 0x334c25380e50193 0x16ac23c8f190f9e) (w 0x1e843cf809708da 0x15ec43787df0e26 0x106400985670c9e 0x1fe430b8bb281bb))) (q (q (w 0x11945a480e714ca 0x743a680170dce 0x15e41a780010efe 0x1f843d088b70ac6) (w 0x5a6009806710de 0x5c617380e70ff5 0x28400086130efd 0x5c373801d0e9a)) (q (w 0x6be009806710de 0x6bc2dc85211995 0x22dc0b4849b0f66 0x15e43d087e1069e) (w 0x4c033886f0ac6 0xbc5c68f1882d3 0x9165218468835f 0xec0d785af02e2)))) (q (q (q (w 0x743a680170dce 0x158c2bd80010efe 0x6be009806710de 0x6bc50e84791ed9) (w 0x4c033886f0fe6 0x6be1cd8169068a 0xd1450e85ab1315 0x115457e425f8736)) (q (w 0x36d41b188f884c3 0x41c082817102de 0x9846de8da5048a 0xec1cd81af04be) (w 0x743a680010efe 0x158c2bd80170dce 0x19c2b3864f10de 0x5a60b483450026))) (q (q (w 0x4c2b38b8b0c9d 0x19c43781690f66 0x320c48640678026 0x11e40f386d882d3) (w 0x474031417188da 0x66c27084af089a 0xd146e6816f0b7e 0x2bcc6698107020a)) (q (w 0xcec7418d1d0922 0x30041d340638c9e 0x7f4341858d12be 0x6f406f8281011e) (w 0x163206fc39b0b0a 0x356c12c82110d06 0x57c11280df1b4e 0xb9c021858507f6))))))) (q (q (q (q (q (q (w 0x2d2404680e70b72 0x135c1da89d11a82 0x16f432b8cf509c6 0x193c2b48001003a) (w 0xe6c2bd8063088e 0x15e41a780170076 0x16141fd85630992 0x4c2b3833b00ce)) (q (w 0x13f410c854281bf 0x4762908dbd1b9a 0xa2c65f83b90e92 0x37c19d834f0c9e) (w 0x18c00088bb04b2 0x13242bd85790ace 0x5c01d839b0ac6 0x161400e801307f6))) (q (q (w 0x47462f419b80ce 0xd3c327819b197e 0x22ec12c80df0676 0x15e42b380630002) (w 0xe6c2b184c90af6 0x4c1fd80170076 0x4760338585003a 0xaa0cdc9690d95)) (q (w 0x1cd43b880a1083a 0x6be2908aa48057 0x22e439f83b90e92 0x16141fd802b155a) (w 0x10740d78c7e8057 0x47401586cf0db2 0x400e834f01be 0x159c031833b0ad2)))) (q (q (q (w 0x158c264857b0af2 0xec03385850736 0xae00983fb002e 0xefa06fc0171be1) (w 0xd1406f824501ce 0x15ec2bc80630056 0x159c00b803b0736 0x161400983fb0ac6)) (q (w 0x24fc276411d80ce 0xc2f381a1101e 0xfec45c8d5d14ca 0x3b7c39a41fd8b0a) (w 0x7f42c6811d0d06 0x15a4000801d01be 0x158c2bd857900c6 0xfec00b80670b0a))) (q (q (w 0x5bc1b180e7010a 0x28741228107020a 0x193c01d83450736 0x37e01580130ace) (w 0x13b42818043005d 0x37c12c80030342 0x41c082816f06c6 0xd1450e8085048a)) (q (w 0x5c00e80630056 0x15ec1cd803b0002 0x16141fd85630af2 0x4c2b3864f00ce) (w 0x1bac0d587348057 0x203c57f8f4b0e6e 0x94c32c86530bda 0x161445d819b083a))))) (q (q (q (q (w 0x18e5568770805f 0xbc0b881e70e7e 0x11e41308cd301ca 0x159c327802b08da) (w 0x7400985630ad2 0x19c01d8001002e 0x79c556873e8057 0x1cfc0648252805f)) (q (w 0xbc26087370dd6 0x28413b402f955a 0x161401780c98e6a 0x94a017c47908da) (w 0xbc36786d9168a 0x392017c47908da 0x94a017c02f19a6 0x1b6418980df90fa))) (q (q (w 0x2847de411d8d9e 0x1954129873f0f8e 0x5c630b861f1156 0x4740b883130191) (w 0xbc4a1846d0b0a 0xec0008017003a 0x11e422c83c500ce 0xbe015845308ae)) (q (w 0x188439a89430629 0x94c52486590142 0xbc45d819b083a 0xec0008017003a) (w 0x116423680670b0a 0xac229845708f2 0x10745468770805f 0x2ab405080db0832)))) (q (q (q (w 0xac1e280670002 0x2a3445c40c9805e 0x4761fd80db8832 0x161408e8ac707fd) (w 0x1d2429481ae82e3 0x3920d0c7350772 0x12440a3ccd3028e 0x24220d0c1a10e7e)) (q (w 0x1d1439a81a107fa 0x1cd41a7817106a6 0x400e80c90e86 0xf1419c80670076) (w 0xbc009802b07a2 0xee447c87488193 0xc43c873f0bca 0x51c22e849108be))) (q (q (w 0xffc1a883530e8a 0x4c0518ac70c4e 0xf14033803b07f6 0x3241a4802f0056) (w 0x36c000801d0e6a 0x19c2c283fb003a 0x107403140c9805e 0x19c0008419151a)) (q (w 0x3240f080c9005e 0x28aa031c02b078a 0x3265468c0d0442 0x10c2db40db8922) (w 0x351c06d8df0828f 0x2b1445583ff161a 0xce41cd80a31e02 0x36e36786dd078a)))))) (q (q (q (q (q (w 0x106420e8a8d0db1 0x7403186cb01b6 0xac0338001002e 0xa2c08e4063805e) (w 0x3243a440db8b0a 0xd4c3a28743077a 0xeec39f849101b2 0xa2c2c2825901b6)) (q (w 0xbc01583c50672 0x403380630336 0x22ea064c01d002e 0x31a420c841d151a) (w 0x28409685e7114a 0x18c0cd80c90e6a 0x7401583c5005e 0x19c2c28001002e))) (q (q (w 0x1a644448a2a8057 0x31a450880f501ce 0x1064050876b0eea 0xe0c5e0888a805f) (w 0x12bc01783c508c6 0x4c2a584790092 0x19c01d82c7002e 0x1dac3ba801d0e6a)) (q (w 0x4015876d0936 0x1624146822e805f 0x203c2e686510b1a 0x290400c85e70ff2) (w 0x1adc07386f514ca 0x350423281a30ad2 0x1da42a583c50ac6 0x7439a80a10ee6)))) (q (q (q (w 0xec72f8067083a 0x4015876d0936 0x7439a81e10026 0x40178771083a) (w 0x11b4509406380ce 0x19c017877100c6 0xbe000801d0e6a 0x161400e8aff1171)) (q (w 0x2532031c3fb00ce 0xec01780630ff2 0x126c20c84af1176 0x161400e841d0002) (w 0x22e445d8ecd00ce 0x41fd801d095e 0x107420c802f0b0a 0x1e92031c49b00ce))) (q (q (w 0x106420e8063151a 0x2bfa031c02b00ce 0x3adc064c0671586 0x19c2c2801d0e76) (w 0x366031802f0056 0x39c2c6881914c9 0xf142b184650ad2 0x19c01d801301e2)) (q (w 0x36424d8063005e 0xbc1458af081b7 0x2ec2078c01d00ce 0x3ce42e58de505de) (w 0x14bc61e411d8032 0x20ca0b8c01314aa 0x5c42b4806301e2 0x222407387270dda))))) (q (q (q (w 0x397c5ff8067005e 0xe0c00e80130076 0x29520d0c0d90936 0x1c9c37681a10a56) (w 0xe0c5ff888901ce 0x397c0178067003a 0x4c01d80d90936 0x92c14a811c8343)) (q (w 0x37945268bb11586 0x6ac32c82531e72 0x64621805b01ca 0x126c29581990dda) (w 0x4763a086eb0e6e 0x47407880bb149d 0xbc033801d0d66 0x1240098e5f00c6))) (q (q (w 0x8c0d0834f0076 0x36424d88951142 0x8c14580c88047 0x8e031802f00ce) (w 0xbc033828b01b5 0x39c5158fec8177 0x225423184650706 0x2dc444440c98936)) (w 0xf1420086271456 0xfec5638ac30192 0x64c49b112a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,12953469015),(1,123160269013145),(4,1026919682631073927),(7,1026919682631073931),(9,242),(11,11946680407),(14,1499314),(15,103375185313602399407587406),(17,990889781066653727),(21,11946090575),(23,97862373867551),(24,36574175471421784959795225),(25,1121528812863610958),(26,11437274089914821189654),(27,12886425664),(28,12483526684),(29,12483706967),(33,124807254859944),(36,12550815901),(38,584369360696268336208670851210),(39,133605160050886),(40,601696894284332867983982583872),(46,136904835883177),(48,1085468127255666827),(49,990889780529782815),(50,963870386419859607),(51,11946360919),(52,14362787926),(53,103375628089503363965288518),(55,1008923976758403161),(57,123709554942105),(62,133605830647955),(66,1076487319300227276),(69,1094496767792570446),(73,16644579511),(75,4462667442256439342995058768380082),(77,36574175471421784959868953),(78,133605428486346),(81,544730190538629478712951111702),(82,16107962554),(84,7932973744041330139274),(90,136905506963666),(91,73450250374370498712182840),(93,990889780395302943),(94,562092787735114661804424831032),(96,120959836577951),(98,549710667370013839713662861458),(99,157788039290935),(100,20828907465284743678226891212564915662667328716831),(102,1026919683100868776),(104,1094507216642728117),(108,990905179665260575),(110,40712009173792612979274481057973936159),(111,1445722007349723223),(113,65289816399338940839149714),(114,1425454),(119,102815747006621),(121,1094496770006950035),(122,103669853657478479611355161),(125,8855279415932480438384),(135,15033909327),(137,120960708993171),(141,12953509966),(143,15034073274),(144,932332544376094855),(146,157240296464410),(155,1099011914909606109),(156,1099011912694718642),(158,1523813),(159,132506654875817),(161,8191286724913870004363),(163,1099003118413635752),(179,12483125315),(180,74961887138102021258993686),(181,873792345753075846),(182,873796743799586950),(183,124804368777350),(184,9003011020900548362375),(185,113810125013131),(186,873791246241448070),(187,1035946125621125267),(188,873801694353555615),(195,71939498793112199188775054),(201,73752887734217070809145512),(205,7084369466306188484638),(209,122060556353675),(210,999912379524505747),(211,71939646596776410427867342),(212,70428415494743934782554318),(213,130869909619371662761017375),(214,614091710584567810178229362838),(225,16712081601),(226,2170465435547780508135207559380998),(230,8929224048452121755819),(231,95669055742090),(232,102266125508746),(233,1523779),(243,4464634536726975143992),(244,5050914272048220563494363479810217),(246,102816753819822),(251,9187320823554715820205),(252,74962293182703809349656776),(253,67102836166838567433854998),(255,71637046089821813603557398),(256,64685169143700175132549262),(258,8486502173637977514081),(261,999917328266371207),(262,68915671633577930871070874),(275,130873119749151757873496086),(278,12617969311017995788313),(280,9187559539074045223080),(282,73450766964290252902662348),(284,1094498418938814599),(288,837769598330101906),(289,124808999788679),(294,8375821726793006760071),(296,10552339325116261589018),(297,1585333595798208599),(300,1116998272919207993),(301,113647993129766750744682552),(302,12618009843414642122777),(311,1121502422638190752),(314,64684394249830388700930086),(336,869297544366506156),(353,1116994424628682904),(376,247606446115881701997610811420),(382,131954348826803),(392,1121499123901980838),(397,529886095140086266088713928735),(414,1805998431794724930),(427,1468229558850871302),(438,1035945575865450695),(441,1071983169514365133),(442,1035945575865442438),(448,391858252256043039),(450,74961665799720829346627736),(453,113263389532298),(454,123709823836313),(456,7933050325029493072014),(463,1121520015226888349),(468,127007486197958),(469,113813011087502),(475,616567892340979451651708567686),(484,9003002005453882687644),(487,133605092925618),(491,968389930576674995),(494,1089988771796639890),(506,133606300901530),(525,960671696029296936800586317853),(531,8412728726839155589314),(532,9187505488733838868674),(533,8412692696941886718105),(549,767590530032437710360200798258),(551,819754099772031030),(569,3689767695691844960284),(577,1026944424931295426),(578,8412728729037172129949),(580,75264044999740252650471581),(597,9187577550726460014753),(601,8412728729586524987545),(607,36271648864092855810228258),(615,13208413754460270772294),(616,1042418959786412277015595376678),(622,1094496769671291015),(631,1040455772025512102),(634,1621357445551800360),(637,1085494518957662409),(647,1117024664621465768),(649,8412715207792929251467),(650,1117024664621220008),(655,134153372131437),(659,131957301805228),(686,9150593986187239162008),(696,1675403390463148084),(698,1121529913046376658),(704,9150593984536695742522),(714,1288129559589732374),(736,14351864145614343323654),(737,4464580488031405129753),(742,3449143),(743,3481969),(744,3514655),(745,3547439),(746,36572404390318882435776550),(750,3449113),(751,3514649),(752,3547417),(758,3547423),(759,14499591230488700059682),(761,3187015),(762,8523395679382683197575),(763,1121502422638190758),(764,508966138500472874),(765,252231818856939542),(766,3481903),(768,1094477526070411414),(771,170980568432728),(772,1121520015226888345),(775,3547447),(776,73449143448125039587704966),(778,711649014735487006),(784,3547457),(785,1824012830304206914),(786,1117010367815549017),(789,1080944184179867760),(790,1837523629186318402),(793,72846193157825370428661928),(796,3481935),(797,3514703),(799,3187027),(801,1697905443869343766),(802,188571546370118),(804,3514711),(807,1884387),(810,3514721),(811,16040878255),(813,3383655),(814,3449191),(815,3481959),(820,554659404363929979563012718670),(821,136355885244595),(823,1040453573605965959),(826,1801504180029521972),(828,16711983320),(831,4464580488581832212536),(832,1949921),(834,23018872892),(835,136903694680245),(836,8966135554847280685234),(840,932356183674699911),(841,9187573055373639614641),(843,12483493912),(848,614091408205525448630606684354),(863,119310837670039),(866,9150404801458388541468),(867,9003096597541013831886),(868,1121528809910419486),(886,819735405792378934),(890,864771402066083904),(891,252231819058208793),(892,8265145753304180457519),(895,963869287847886934),(898,292764765796057126),(901,132506654728361),(926,931005871429744064899861381174),(937,9150512907648506642489),(987,8412584595705812050080),(988,188578928271416),(989,15100797085),(993,71939498982288675325993102),(1009,74962403908185005084819608),(1011,1121528813870399654),(1020,3383583),(1022,2398346975798534291481),(1023,1071978770997797003),(1024,9150621011627119288416),(1026,292766414526472218),(1027,29058670648),(1028,24092614712),(1030,1072112597870639041122626953241),(1031,3449209),(1032,4464621029226359300152),(1033,67103500501862538332569746),(1034,136905372827879),(1037,25300295702),(1039,13872496542763753201752),(1040,1080994214576505000),(1042,3088695),(1043,1896081971361808440),(1045,36573843430029008950460454),(1046,36574286196931022469922886),(1047,131951999328286),(1054,16106995809),(1055,1071978770997665931),(1057,1360143716006092842),(1058,14965915678),(1061,211692274780987414),(1062,16107651169),(1063,166033168457775),(1068,8965991420966902775942),(1070,11437526296992653131814),(1071,25841342079002),(1072,157233854013465),(1073,837771247731761298),(1074,16375980203),(1076,15101296800),(1079,136905506832562),(1080,292766414526562331),(1081,35738154688534),(1082,869297544836251801),(1083,6752269527285920596103),(1088,1876193),(1089,8412728729586525012121),(1092,13893214362),(1093,1843360),(1095,125906967806108),(1097,999906332143501468),(1098,14899970243),(1099,3383607),(1100,4464634531777360658488),(1102,8191322730068435910791),(1104,1876188),(1106,3449175),(1107,2810143),(1109,3383639),(1110,292766414526562335),(1111,2547999),(1112,1292563332980850710),(1113,35738087677983),(1114,1040432131183337622),(1115,125359158264002),(1116,9150593984536427307062),(1117,9150593972441799458873),(1118,968389382498336903),(1119,31133086873890274500886550),(1120,1747451636638908482),(1122,1876156),(1123,136905506881720),(1124,15973753047),(1126,869297544769192109),(1128,16309330098),(1129,106115422896282),(1131,436899747295928380),(1132,999901932284985486),(1133,102816284008587),(1134,116560246309013),(1135,122060220686486),(1136,932341340804694166),(1137,14899863727),(1139,136905506963634),(1140,35738154819622),(1141,15503990991),(1142,2066283061724846440470),(1145,136905507012824),(1146,8412728729586927943840),(1147,355825057190371350),(1148,1085494517078286505),(1149,2941271),(1150,132504104575136),(1151,1044962120432017583),(1152,396364600662286361),(1153,1040432130981970062),(1154,1040432681274704047),(1156,35737886253078),(1157,9187505493132019622091),(1158,25841073643542),(1165,544971292731129894),(1172,12618117929806504124441),(1177,8781650092012610896007),(1179,292764765796057110),(1181,7121280982050149761170),(1182,136905372786861),(1184,13872496542762679066649),(1187,1116998267818156087),(1188,35738154819626),(1189,175934544551992),(1191,8265136746105329164440),(1192,1116976274834137143),(1194,120960373448863),(1195,13872496542762075086873),(1196,13208332681418425950255),(1197,16107962574),(1198,175929981149239),(1202,10589421956753596620825),(1203,7637866378407462453382),(1206,1116999922856960055),(1207,8412715212191110332610),(1208,131956429406286),(1211,1445686270402904086),(1212,2398346976349900914710),(1213,14765433011),(1215,8781492448434943377550),(1216,932341341543014542),(1220,14764843069),(1221,132506990731465),(1222,102816283967647),(1224,1099011912291958931),(1225,14899765402),(1229,8264825944947636494359),(1230,113261912268854),(1232,842270998531358858),(1233,134155184119995),(1235,69520318997307479908802582),(1237,614091106047866530116337729730),(1238,589328374371474593181169139854),(1239,133605830910133),(1240,131954280882240),(1241,133605092835482),(1242,999912930287149198),(1244,8412728729038313152706),(1245,999917328870465671),(1246,68916963067816319242567830),(1247,999912930287083655),(1249,1013431976446288075),(1251,16175055055),(1252,100616656593031),(1253,1013431976714297501),(1254,9187505493132019597506),(1256,122059885224090),(1257,13872496542762007986201),(1261,9187577558973267247304),(1263,1085489569880162502),(1268,614090802156015483349516943512),(1269,391843957598208031),(1270,74960522106096258303393944),(1272,136905573081145),(1273,1094477526070542490),(1274,869297544030929050),(1278,1094477526070509718),(1279,1094496769738989718),(1281,129757137608891),(1282,355825057190371354),(1283,1094498969164882074),(1285,16376406204),(1286,136905573990569),(1287,999917328870744214),(1291,6973675491067398676618),(1293,1094498968359362743),(1294,999920077649854668),(1295,252231819058208790),(1296,15503966415),(1297,103366643826847),(1298,113647623771502378138214455),(1300,131406740816032),(1301,8412728726838417309849),(1302,544983388029968409),(1305,1099011914909311159),(1306,1080966725309087856),(1308,1396214294534086678),(1310,396364601467592726),(1312,3247018808627060531226),(1314,123159128227894),(1316,67102836166825372690341910),(1317,136905305325749),(1319,134156526518476),(1320,1121502422705299632),(1322,1071978770998050951),(1325,1950088878576943126),(1327,193528609906780),(1328,1121520017173348567),(1330,1288077325875011610),(1331,5030624433294504206967720870740120),(1333,824256049930616982),(1338,8781690634858376126599),(1341,136905507045596),(1342,9187577558973266985127),(1343,972895730905047175),(1344,8929264569304701395113),(1347,16309387477),(1348,8191160601031942029459),(1350,15101296856),(1351,123157517049910),(1358,95669055742095),(1361,1049405239536918584),(1363,16175128798),(1364,235851754471512),(1367,120960038035644),(1373,71938244450550581296488618),(1376,544983389170819097),(1378,15201107975181051633720),(1380,123709823844567),(1382,129754922918058),(1384,8855306451275415355552),(1386,75264487735107721721610434),(1388,9187541523577433555138),(1392,999917328870269063),(1393,133605831123154),(1394,133605831139541),(1396,130305953980587),(1400,131953609941046),(1401,123708816973997),(1402,106115422830746),(1403,8966108527751958323354),(1404,995348849868660758),(1405,134156593627341),(1407,157236001693727),(1409,842270991215616031),(1410,132504104665261),(1414,8486430102296889712670),(1415,12618036865563303231567),(1421,4464621029226359300121),(1424,21476352065),(1427,9187505488733100589209),(1428,133053390503966),(1431,136903963140277),(1433,8929070911221921120426),(1435,9187564047075007725737),(1437,1121523865061089449),(1439,122059884830874),(1441,16376365229),(1443,1288059732078313497),(1444,130307027779789),(1445,9187573048775697686722),(1448,103366643761311),(1450,134156593365165),(1451,9187573055923261432008),(1452,869297544769175725),(1454,6715326495144419672203),(1455,8855446079355061403737),(1460,8781690632659353026761),(1461,9150648031032437604531),(1462,136903694672053),(1463,106115422896298),(1467,1026942225639629000),(1468,999920077649633427),(1471,851282596369686674),(1472,1094477525197996179),(1473,1094498969164882107),(1474,8781695141206782566535),(1477,1892559),(1479,9150675063623774535852),(1481,1949855),(1482,113260301656094),(1484,1094493471136932041),(1485,614091408389992889366896771266),(1487,131953609793590),(1488,995414821170585660),(1489,113261912399926),(1490,123157516771382),(1491,131956429209654),(1492,1080963972637253686),(1493,1116992773347090489),(1495,4464548965583463874585),(1499,68917073752784910211891357),(1501,102816485294234),(1503,12550750365),(1504,4624946528242012137263275755946140),(1505,133605831155925),(1506,554662426678370931948009996436),(1508,130855776895118),(1509,569514986882342018429739950214),(1510,15973671119),(1511,122060556288147),(1513,1094478076094881962),(1515,15532703509397612847192),(1516,73450582312183234219262006),(1517,1121529913046163637),(1518,103366643761299),(1519,188030850195478),(1520,8523422699330979029146),(1523,131956429013022),(1524,8412715212190976065690),(1525,7158165463545855164550),(1526,1103514961828012178),(1529,8006431925674176946232),(1530,15237447501882203758617),(1532,873796744135131270),(1533,8966135548799832473746),(1535,999920077314154635),(1537,131956429406304),(1538,133605831139506),(1539,133605831139509),(1540,8966135551548611543186),(1542,16175055023),(1543,175929981149225),(1551,15369437304),(1553,1085473625619234989),(1555,75264598379541166459986072),(1557,58639802117304089702383750),(1563,963870386017198219),(1565,16376553667),(1568,8486511180284925698087),(1569,8892330556458223648903),(1570,73450656256797614804582554),(1574,1049465171377447046),(1575,1040453573606457486),(1576,1035947225669755014),(1580,131955221282874),(1581,1080987069697228864),(1582,131956428636239),(1584,292764765795901465),(1587,3800425643785433899033),(1588,12617969311018801094687),(1589,3800425643785635618890),(1591,7600896314770914394139),(1594,1008893185533534238),(1595,1080987069696950302),(1596,123158188138560),(1597,131956429291584),(1598,134156727894231),(1600,67705675501939922743779378),(1601,9150620988537844391975),(1603,564559297937638673671957897362),(1605,71939498793112749145948328),(1608,1080977172481187894),(1609,113262180704314),(1610,8781523983528879317165),(1611,131955221053470),(1614,864790096045736000),(1616,824256600088977543),(1619,123158187860032),(1621,123159128309824),(1622,4464634536726975152184),(1624,1121530463808970936),(1625,8486466157489234174016),(1627,1071958427885191337),(1632,1099009713335787658),(1634,123159128260666),(1641,15503966383),(1645,999914579822854282),(1648,927848738575360159),(1650,1094500068206264470),(1651,71637267540893617756922050),(1652,133606300901577),(1654,102264380407942),(1658,16175194339),(1660,136905507045564),(1661,7600878270131204579382),(1663,134156526256300),(1664,123159127982104),(1668,13825294433),(1675,1657391190910009447),(1676,106115422945456),(1677,1121528814205739184),(1678,8302025740549866750146),(1679,115462278439071),(1683,1121529913448865973),(1684,599232499111769452597506064552),(1686,1121502422638133417),(1688,134156257861819),(1689,1099003666827329724),(1691,123708011552928),(1693,12483543070),(1695,3579082729298489442329),(1696,999920077649698973),(1697,1117024664621359272),(1698,75264192533143952200892568),(1700,1094480824873951410),(1702,1121502422369714342),(1703,131955220676705),(1705,9150404799260976144438),(1706,123709554950303),(1707,74959009283906837427200087),(1709,1117015863091470423),(1710,1117015867252736089),(1711,122060287959235),(1713,1080995317645164591),(1716,136354475917432),(1717,7896134288640320413774),(1721,106115221545133),(1722,1071953480082833547),(1723,8929061902373466046630),(1724,8892199937224012447774),(1727,122056126210131),(1728,15100805277),(1729,1008925627905581208),(1730,74960522106096258035064984),(1731,106115154485424),(1732,8412728726839155613899),(1736,132507124932784),(1737,101167351849095),(1739,8781650092014154645675),(1742,932341339932188702),(1744,68917073752787110241886411),(1745,133603616317621),(1747,963870386419859479),(1748,132507124498605),(1750,123709823729818),(1751,8265136729060818509976),(1754,846779546229653676),(1755,8892357570357997478059),(1756,129757473153211),(1758,132505916629165),(1759,1949911),(1761,8412584595156056244392),(1762,132506990280809),(1763,15839535292),(1765,133057014775922),(1766,124806650757288),(1768,1026919682631073959),(1772,1004408831453962393),(1774,9150548930945954291766),(1775,15101190319),(1777,133605160050823),(1778,123615100178952994481725446),(1779,999920077112828061),(1781,109413756493959),(1789,15436562534),(1793,131955221250102),(1794,1040432681274720431),(1798,9187577554575019221164),(1802,133605092581515),(1803,9150512885652569923662),(1806,1026919682631098536),(1808,8486430115490425069607),(1809,837768498281513075),(1810,1094496770007408846),(1811,102266662387880),(1813,136905507012792),(1818,75264598415563367214678169),(1819,8264852966542716223510),(1820,25841342078998),(1822,122601989398551),(1825,1099011913835569335),(1826,292764215704494102),(1827,549710667370013839715072196760),(1829,123708548309145),(1831,8781442908838773768327),(1832,1013416029702013070),(1835,123617129618052973334986786),(1839,1094496770007195795),(1846,15101075613),(1849,14362820694),(1854,123709957578905),(1857,123709823795354),(1858,136905506914492),(1860,113647329078528383396937784),(1861,29058392090),(1864,1121502422705283232),(1866,950361788171845811),(1868,73753441132027985081565363),(1870,616567590294172163505145585816),(1874,133605830877365),(1880,133603750527158),(1881,1441218405574606903),(1882,1080977173152276544),(1884,35737819144217),(1885,391843957598109727),(1886,136354408104033),(1887,122607761104950),(1891,927847637990088801),(1893,8781582520977380917383),(1895,16175194158),(1896,188022327369750),(1897,95661874184234),(1898,391843407305457695),(1901,3209985700644520189978),(1904,108202661326189092844003375),(1905,806192165813674015),(1907,977398780709625999),(1908,9187527987483609186358),(1909,126457662455905),(1912,12987624852547017867351),(1913,1121523314097250473),(1915,3210026235790281293849),(1916,75264635291046463315312792),(1919,6789212565475876470904),(1921,9187573055923462799541),(1922,95669055742099),(1925,15369650290),(1927,710634408962664680749537681430),(1928,1099008616173101229),(1933,131953878376527),(1935,95661874176031),(1944,131955221332032),(1946,122609371717718),(1950,1080949678986092572),(1951,14966071326),(1952,93698687838172068329078806),(1953,544971292730974230),(1954,614085967522769794793001386134),(1955,56826412996015096181678111),(1959,1121530463137489065),(1961,1121530463137374361),(1964,9003105606937009897652),(1966,132506721984685),(1967,1026919682966642856),(1968,9187573048773214306472),(1972,13825949774),(1975,7158160953350030549130),(1976,16644522104),(1980,1094506663464313004),(1982,12483739702),(1984,15033909344),(1986,1441288232415461441),(1988,616567590146598210915469172888),(1989,16107651184),(1991,2066283055127776673814),(1992,73450656103665879947215002),(1993,9187573055373639614631),(1994,73449401720558119835222150),(2000,7158178969948368552070),(2001,8855473083357954695207),(2005,97318457401482),(2007,134156593356973),(2012,9187573055922724569288),(2013,29058392086),(2015,64685132227683028017020978),(2016,69521130654046725679284274),(2017,55011954648187895542071320),(2019,616566079062971041391935086764),(2022,1090001967211135142),(2024,8744783628215225221314),(2028,963857191877664907),(2035,1085462078800461854),(2036,132507124990121),(2039,564567761414635275583612305439),(2040,7084369463005371957271),(2043,58035413048530560877863067),(2046,5050924178894409160182882266366146)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576214 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe6429985ad1b69 0x1bb40258a5502e2 0x28ac1c18bff15e6 0x12bc02480c904b2) (w 0x8c45080bb0e7e 0x36424d88951cbe 0x5c00e801300c6 0x19c2c2803b0002)) (q (w 0xbb420d4023805e 0x3ac60785c1062a 0x4b4095809f0132 0x17b43a086eb0e6e) (w 0x1acc12986590c42 0xbc033801d0e7e 0x8c240847908da 0x8c0638aff0047))) (q (q (w 0x1752011c067005e 0x7c1768249099a 0x19dc1e2806b0ae2 0x11cc2b185f30c7e) (w 0xf8c2b488c10c46 0x94c2c8858d071e 0x152c32586590d06 0x1b3c365802b0026)) (q (w 0x8c0cd86db0da2 0x107400e80170002 0x66c367880700ce 0x5c00080670046) (w 0xdcc5e0401f803a 0x1b8a017c6d30dba 0x1b7c017852b1022 0x12bc20c888b11d6)))) (q (q (q (w 0x12400f86d908f2 0x1b3c0cd86d5108a 0xfec00e802b0046 0x19c01d8001002e) (w 0xe1c03a816e8003 0xd7c11a8be912de 0x13c6af84130c9e 0x12641ea8c051bc6)) (q (w 0x403488d1079e 0x5ba00bc013003a 0x22dc5ff81130bea 0x5c32784350856) (w 0x1ce424c83d5180a 0x234412c828b1efa 0x4c00e800100d2 0x5a00fc30d0b0a))) (q (q (w 0x403483d5016e 0x7e00f8013003a 0x268a011c5331799 0xb0c466402b8ad2) (w 0x36d43db841701ae 0xbe46698b6f09c2 0x5c24c88d10b7e 0x158c2bd8c050c9e)) (q (w 0x74000806907aa 0x96412d402f8026 0x179c20b880f0152 0x41437a825106d6) (w 0xb7c16e86cf020e 0xcec1ea84991446 0x40348c050c9e 0x161401787350026))))) (q (q (q (q (w 0x209a01dc01f003a 0x94405985e704b2 0x138436786f5082e 0x36fc4aa81a30226) (w 0x193c24c803b0b5e 0x15a400b8419180a 0x403483d50ac6 0x161401787350026)) (q (w 0x16e201dc01f003a 0xf3c04e80971fa2 0x301419d801711a2 0x1a41ea85630af6) (w 0x12e009801d0002 0x1d408480bf02dd 0xc1c2d781a308ca 0x2abc04240638932))) (q (q (w 0x32b2033c3d5013a 0x3e0434b806b851e 0x11b423f84790856 0x138420b806300ce) (w 0xec7be80370b7e 0xcec32784190ad2 0xf5460280170ac6 0x1a4468801f0932)) (q (w 0x7e009801d0002 0x1b9c06e88b70095 0x158c00b88d11446 0xbc3bf8c050676) (w 0x1a41ea886f1ee2 0xee009801d0002 0x25540728b030dcd 0x1dfc01d85af19a6)))) (q (q (q (w 0x158c3278f71005e 0x12641ea8c0510de 0x4c00e800100d2 0xc4a00fc01f0077) (w 0xbc0698771021a 0x1af435186210bc2 0x163465686831f02 0x106459f886f0076)) (q (w 0x11e42368ce5011e 0x23444c9842b08ca 0x7c073849913a2 0xf542b18569002e) (w 0x4c00e800100d2 0x3df41478696805f 0x10ac017825911a6 0xec4e8899310de))) (q (q (w 0x39c24c83d5002e 0x403488d1003e 0x36b200bc013003a 0x7623c86a119ce) (w 0x46a00fc3bb0235 0x23146e1402f877a 0xa940f4403b85f2 0x2a02025c17d0126)) (q (w 0x24c15285011c56 0x3bfc6e8827880c7 0x24c1528585183e 0x12e031804a810b) (w 0x35cc69484df0b7d 0x231c0dc8d77010a 0x124c21785a116da 0x14d204bc093054a)))))) (q (q (q (q (q (w 0x364c2df81d10412 0x15cc1db84ab000a 0x353413e8d7700ee 0x544152811b0736) (w 0xc146c3808500c6 0x1f2a04cc09314a2 0x33e200fc02f003e 0x35cc6bb83231042)) (q (w 0xa940c0817b060a 0x3f32017c0930bee 0x8c411986bf0a62 0x46c1cd817d0d0e) (w 0x24c152827d1a9a 0x9d42d38dca813f 0x62407281510c12 0x6d459d8f93085e))) (q (q (w 0x294418280850322 0x346419480991b0e 0x46c1cd8093054a 0x2146b98d288133) (w 0xa94349804b0462 0x78c6e340a98126 0x29f40d8857f010a 0x264054831105f2)) (q (w 0x168204cc093054a 0x12a425685bf09be 0x6c40cf88210b72 0xa94188826f05f2) (w 0x2ca2054c0990126 0x9d418d882119f2 0xe7c3048151063e 0x39404b804b0126)))) (q (q (q (w 0xa940c48ad10152 0x25e054804b0126 0x12c04b802f0445 0x27c042402f8152) (w 0x12c0178d73033e 0x26404982a50152 0xc140318084805f 0xbc5288d871a32)) (q (w 0x7c04982a50132 0x159a00fc0930386 0x29aa017c3d9047e 0x3b1c601404b8362) (w 0x794066406396b2 0x2164738e8514f6 0x1fca049c19b0dcd 0x25e3a4877b0516))) (q (q (w 0x1b3c39a86f70d31 0x3a140f28a7a8133 0x1cfc75c86a2813f 0x1ecc70b8b1a8153) (w 0x2de3d587af0d3e 0x39205dc2190c65 0x225c56240c78a66 0x36642e828b0193)) (q (w 0x1b7a06dc3890a25 0x39ca06ec7450142 0xdc7c086971a7e 0x23cc14084450866) (w 0x4c71581c308f2 0x22da075c50508da 0x70c61d8481111e 0x3ae00980eb0ae6))))) (q (q (q (q (w 0x10043a280950d4d 0x3ac42640f1961e 0x3a62075c4791f02 0x42600980170c9e) (w 0xda086c97b002d 0x3d642808ef71c1a 0xb9c2b981091efa 0x3d8424c8e731d0a)) (q (w 0x3ac450809f021a 0x44e00b822b0026 0x44c1548f4f1d39 0x3d8424c85730d2e) (w 0x3ac450809f021a 0x3c6a089c4910026 0x44c222843d1f72 0x126c2488f691f02))) (q (q (w 0x27c0868f61141a 0x3ac00988a10ae6 0x46443b8bea821b 0x3da418580db022a) (w 0x2f3c12083b9003e 0x3e041c98f8b08ce 0x110c59382b91f72 0x29ec7428445087a)) (q (w 0x25ec0668a0d021a 0x3ac450809f002e 0x36e00985731876 0x7c2338ff71115) (w 0x193c08483931f12 0xdec283850115aa 0x4347428a7b1c56 0x25ec0668a0d1696)))) (q (q (q (w 0x3ac450809f002e 0x36c00985731876 0x218c079830a81b7 0x33406d82b50552) (w 0x3a1404f801712f6 0x43407588a10026 0x31a467d80dc81b7 0xffc586840107fe)) (q (w 0x10746f18e7281bb 0x81c17040eb8832 0xc941798d788213 0xa3c34781590652) (w 0x1b9c36582810126 0x44e6ee873c821b 0x1de43a3895d0fdd 0x108407a8402822b))) (q (q (w 0x1b2c6d3868f0dae 0x46e27f84828233 0x5a08ec5731419 0x4747b041718456) (w 0x6661408a1e8323 0x21c1ab85f30bb1 0x177406983e1048e 0x4b456085e700da)) (q (w 0x24437b801b0842 0x8dc3db401b851e 0x5a036c2df05c2 0x3d82043c013046e) (w 0x231c08e867904ae 0x14a46df419b9d0a 0x1cfc76d86d88343 0x6d624289ca835f))))))) (q (q (q (q (q (q (w 0x329a0e8c49909b9 0x78624d876d0922 0x2f4a0cdc09f0335 0x273477c41e585e6) (w 0x7a62b98e35118e 0x16fa0fec52f1709 0x14bc53a42118936 0x22e04580128443)) (q (w 0x9f2111c39b0936 0xeac0148225937e 0x8bc0108224845f 0x8be0108932844b) (w 0x88c06d42318a56 0x8de1c183aa846b 0x5943ad87510355 0x174c46b81f1059a))) (q (q (w 0x129c32c85ed0256 0x1bc4088dfa848b 0x1b9a123cf8b1ee2 0x19541298767115a) (w 0x1b9a0f8c1f10bfe 0x1b32124c7671166 0x107446b82450596 0x389a0f8c1f10492)) (q (w 0x842122c17f0306 0x14ac7f442498a56 0xd3c2308ae28497 0x27247134251988a) (w 0x4c00b82330476 0x106453f862484af 0x186c407859104b7 0x95c34b8297062e)))) (q (q (q (w 0x3dc400f803709e2 0x4c00b823b046a 0x8ec11a825a84af 0x204412dc013002e) (w 0x7c01b8697052e 0x8ec7c582351ee2 0x97e1248013002e 0x37ec12f82a70379)) (q (w 0x389c0cb825703fa 0x4c00b82330476 0x6f64c080e4832f 0x7f46fd89c904bd) (w 0x8cc71381970372 0x65e00980170476 0x97c6fd8aa303f9 0xdc34b825b052e))) (q (q (w 0x8ec11a8f71003e 0x23212bc013002e 0x1c0708b430902 0x3e0212dc3470162) (w 0xa0405e825f8786 0x350c2ac834704b6 0x8cc0fe82210a2a 0x65c0bd82351ee2)) (q (w 0x8ec7c5801f006e 0x95c1248013002e 0x7f61ae837c817b 0x7f445b8a8d048d) (w 0x7c01b800b14fe 0x4c00b823b0306 0x65c0bd80bd0a1e 0x2fca110c2350492))))) (q (q (q (q (w 0xdc14082210502 0x3dc405e8dfb003e 0x5c11d8f8b046a 0x942110c2490026) (w 0x2c0fe82250706 0x5ec287864f0936 0x8841248235017a 0x2f600981970306)) (q (w 0x8941c18a2b04bd 0x9247c5849b0016 0x65c0c182570442 0x4c05e80170476) (w 0x33b411e8016817b 0x94a0cbc0bd0446 0x65c00941fd8caa 0x8cc33583c8832f))) (q (q (w 0x118c23380f7002e 0x126c11180db003e 0x7c473940f78712 0x50c02981ad01ca) (w 0x14bc1ad83af13be 0x22dc23c8f81040a 0x7c00b80371ee2 0x4411180db017a)) (q (w 0x3dc23683890936 0x9120a1c1970026 0x50e1118143030a 0x3e04102852f16d1) (w 0x126c07b88b708f2 0x259c11180db1ee2 0x8f405e814304e2 0x33b40088013002e)))) (q (q (q (w 0x5c11e8233048a 0x2f605e82230026 0x3de00280551795 0xb820a1c41918d1) (w 0x11945fd8c7d0b5e 0x1f9a0cbc3d50932 0x2cda0d6cdd11b9a 0x170c3e741f18a0e)) (q (w 0xa110c73f0d46 0x37642df42238922 0x8d674887b6844b 0x379a11ec4911105) (w 0x62c0f942478902 0xd4c20e84028317 0x95e147826a84a3 0x812116c4210459))) (q (q (w 0x3f620cec19d033e 0x854007829d1b7e 0x843ba805f1aea 0x7c028425b803e) (w 0x96c4fe803680a3 0x14405e85310376 0x7c38d819f0026 0x22d44d98fd884b7)) (q (w 0x8540078233053a 0x1846ba8041007a 0x96c47f802500be 0x4c02885310eea) (w 0x7c05e871b033e 0x241411980ba801f 0x1c6c3ba800f1c0a 0x36b2007c01f0026)))))) (q (q (q (q (q (w 0x3c4d8405188f2 0x3e00f80bd0eda 0x1ffa02fc01f18f1 0xef43b6805f0922) (w 0x23fc7028deb17f2 0x8a402581b9036e 0x240c0ec876b0ef6 0x14c40cf800f041e)) (q (w 0x5a025c01f0e36 0x12c10c8c9d0466 0x3c107890303b2 0x1c6c0098531033e) (w 0x7c3f1400f803e 0x120c6c4809c8097 0x1a7c216869d0d4a 0x2fa202fc3bd0026))) (q (q (w 0x10bc249801d07aa 0x17c355401d885a 0x18616a85b880bf 0x8ec1eb801d1692) (w 0x124c00b8697010e 0x1a9434e8483084e 0x109c2168b9b085a 0x1a9434e805f085e)) (q (w 0x7423c8ac8803b 0x17e70a8012803b 0x46e0cd811b11e5 0x234a0cfcc050025) (w 0x15e098805710b2 0x866293834514cd 0xbe455d82d9002d 0x8ce00f8b9e8453)))) (q (q (q (w 0x23e448083531f81 0x3f1c37b8d530466 0x1a41158fc3118a 0xbe419182811b7e) (w 0x13b45864233803e 0x9a430686490806 0x8cc37386cb0842 0x3b2c0128fbf1f86)) (q (w 0x3e4411588590376 0xa04101822911a6 0x3f1c0348abb0396 0xbe419188c5192a) (w 0x966df801f1b4e 0x6cc16c8d490075 0x6ee17c88c5041a 0x6ec10780570049))) (q (q (w 0xc8c64a8abb0396 0x1b9a012c2f9064e 0x1a41a980578232 0x1bdc6a988be8233) (w 0x3f0c7e08fbf0232 0x39c098822b1b4e 0x1a4103810905ba 0x14c4299854b058e)) (q (w 0x149c1a2836c8213 0x1a240ba8a03005a 0xec17c82d900fa 0x354c4804119935e) (w 0x7c0348fc30dee 0x2164016835100ae 0x19408c88d30456 0x7c140854b058e))))) (q (q (q (q (w 0x6cc67f857310ea 0xbe419189af0076 0x15c0a8895a80af 0x6cc08482090396) (w 0x21d467f803b0ae6 0xbe419383230502 0x195c4d7852d0a66 0x2d202bc01f0a62)) (q (w 0x268a032ce8508b2 0x2872084c4590ab6 0x13208cca030a4a 0x41c08c85ab08fe) (w 0xb0c0a981090abe 0x71c4fa82dd00ca 0x16f4299865700ae 0xbe41938323003e))) (q (q (w 0x325443a8024809b 0x9617c8323009a 0x179c266880f0b1d 0x1b4c0938a411f1e) (w 0x4e409887910ad2 0x6ec16c820f09de 0x1e8419a83270502 0x2d400580111aae)) (q (w 0x25400a833b0672 0xbe419188750d3a 0x7c012873900d2 0x794066404d81ce) (w 0x338202bc2dd196e 0x8ac37b86d31b3a 0x6ec026820f11a6 0x231443a869d00ae)))) (q (q (q (w 0xbe419383230502 0x9400f8739002a 0x8ac76d86d2809b 0x3e4416e814d01ce) (w 0xa040bd81c70586 0x207a02bc01f0e72 0x1e642b483530c86 0x25461d87910f06)) (q (w 0x355c29885330a5a 0x15c43a804d0d3a 0x5439c80b50f42 0xcec00583390022) (w 0x1a41918327004a 0x9617c88c5003e 0x85c1098f790075 0x9617c80250436))) (q (q (w 0x4a026c2f919fd 0x15cc6c24025804a 0xbe400f886503b2 0xc9c0fb89ec80af) (w 0x60417c801f064a 0x3a144108d8480cb 0x5ec17c801f1406 0x4c01284790233)) (q (w 0x5d60ac8d3682a7 0x54c0e182c31845 0x1b20a9c01f02ea 0xbe4462814d0206) (w 0x3b6c373406d8026 0x5d60d781e70e9a 0x36f44178e8b0d05 0x5d420e846d0b1a)))))))) (q (q (q (q (q (q (q (w 0x54c0348171035e 0x7c15b828100da 0x79c640873e82eb 0x7741158a0308da) (w 0x5d40738af511a6 0xa04036815300d2 0x4ac4174175803e 0x6bc12986590bda)) (q (w 0x11b411589f501ce 0x268c5aa813910ca 0xbe403481750ad2 0x1b400f81530026) (w 0x3c3c09641398502 0x1d347a386e682eb 0x1a414082b70272 0x9400f80e505f2))) (q (q (w 0x3bc43e7413980da 0x31042978062835f 0x94c39f80a104da 0x1fe42e68651035e) (w 0x394095801f0bce 0x39c23685bf17ce 0x78c4fa8a0319f2 0x3464582822b03b2)) (q (w 0xc0368139119a 0x9417c801f00d2 0x572031c1530026 0x2c1408c811716a2) (w 0x27d40328153004a 0xbe4009806300ae 0x1384271802c80db 0x4c409785bf02de)))) (q (q (q (w 0x27d45ee813301fe 0x42405a864f1b5e 0x5ec0c082c11d0a 0x194036815313ea) (w 0x4c031805705ba 0x33fa016c01f05f2 0x70c01682f90ae6 0x11e4240815c80af)) (q (w 0x15c00f8b330f6e 0x15fc031c2f9118a 0x93c4108d1880cb 0x34c4012806302fa) (w 0x222031c1c300ca 0x98a036c3f700e2 0x12b40ae4071855e 0x34b40db81b90b46))) (q (q (w 0x45c03680710076 0x18c16f82dd046a 0xb417c88c500ca 0x1360e1804c80c7) (w 0x288c032cf0517d9 0x18c026857f1666 0xb401282f9003e 0x946da404d80ae)) (q (w 0x2ccc032802d05f2 0x15c02689a3165e 0xb401282f9003e 0x18e00f89e8809b) (w 0x320c0c7828f0d4d 0x1b7a032c90d02ea 0x1b2c37186e70136 0x7c032806d8d1e))))) (q (q (q (q (w 0x14e42b4851e80cb 0x17a440785cf0b12 0x1d1409684f30bce 0x1946a9874d0e92) (w 0x5440728da700da 0x9417c806900c6 0x1cea031c01f009a 0x1d144808353138e)) (q (w 0x1340348d530d2a 0x1c600f80630922 0x179c0df85cd1e81 0x2260c7812d1096) (w 0x1bdc07fc22b1b69 0x2243f486a7051e 0x13401682f900e2 0x5446d3802501ca))) (q (q (w 0x271c5864071803e 0x9ac30686490806 0x1b7c0868421031e 0x1c434786cb1fce) (w 0x1a40a880e51b4e 0x7c026802d004a 0x27b2031c0630922 0x18c038c32503da)) (q (w 0x13401282f9003e 0xbe400f807080c7 0xc2038c04d004a 0x1eac3d9869f1c42) (w 0x149a018c7af0e76 0x94c2368a0303fe 0x1fe46208c830ca2 0x3574016812d121a)))) (q (q (q (w 0x3940368da700c6 0x7c034804d004a 0x1f2c279822080db 0x4263e78c410f8e) (w 0x1d241dc849b0061 0x42417c806d00ca 0x940728da700c6 0xc600f8069009a)) (q (w 0x2d445248389039d 0x357401682f90206 0x18c01280e50212 0x128c00f8069009a) (w 0x5cc0e740318062 0x2543a4406596a2 0xc41e1806d8d56 0x18c01280e50212))) (q (q (w 0x256c00f8069009a 0x19434f403180c6 0x23c012802d0776 0x43600f8da705f2) (w 0xb41dd80650e75 0x254012801f05f2 0x369c0478069021a 0x266c39f4065803e)) (q (w 0x18c00f806900ca 0x43625189c680cb 0x1e9408680890db1 0x1834324840306a6) (w 0x1cfc351828f04d6 0xbe43e78c410f8e 0x1346ae803101ca 0x9400f806900c6)))))) (q (q (q (q (q (w 0xa3c2fd411780ca 0x4660c780891fce 0x1b7c3f4801b1201 0xbe40ae810b0232) (w 0x1c401880e5005a 0x1a4031804d1aba 0x6e0328025003e 0x1fa414780ff143d)) (q (w 0x3f9a038c2f90dbe 0x183c430826b051e 0xd4c201864b0bda 0xb400d8071031e) (w 0x1346ae803101ca 0x9400f806900c6 0x4343d9401b80ca 0x11b40154071851e))) (q (q (w 0x4343d984a70b1a 0x183444b86550cfa 0x63c1dd807104d6 0x1346ae803101ca) (w 0x45c032802500c6 0x434775402b8036 0x45c018801b0056 0xeec086869e8037)) (q (w 0xae018801b022e 0x1a9c01580890d1d 0x9407282f90036 0x924018401b80ca) (w 0xac633873a8057 0x18c0348d5d0d96 0x6c3a28695009a 0x43439d402b803e)))) (q (q (q (w 0x45c00d802b0776 0x33fa00dc01f0062 0xae6da8b8f04aa 0xc602680250709) (w 0xc45a8849d0399 0xb401282f91b46 0xc409f803a8063 0x2a9a018c01b005a)) (q (w 0xc600d80310922 0xac2bc82191b71 0x13401682f919fe 0xae01284910062) (w 0x6c031cb8b12b5 0x7b200dc0310056 0x13400f89ed004a 0x6e17c801b064a))) (q (q (w 0xb443a82250649 0xae00d802505f2 0x1cfc62080a11c6d 0x1361e18fa28063) (w 0x4ac2f485fd03e6 0x39400f8be70062 0x194297895a80cb 0x5340ac801f00d2)) (q (w 0xbe4192802b01ce 0xb400d8875004a 0x36d416c8acc80cb 0xbe410f853d0076) (w 0x21d468c802b00ca 0xae00d8025005a 0x7c1e18ed50e91 0x19657a81bf01ca))))) (q (q (q (q (w 0x2f9c0328ed50e7d 0x2bd40df80e5003e 0x36dc6d181cc80cb 0x37640158af500ca) (w 0x34641928159029a 0x94016801b10ea 0x7c03482f9118a 0x1ec03f8e828037)) (q (w 0x5c23c897b0482 0x17a42fe818a804b 0x369c048801c8057 0xb623c8e82803b) (w 0x2252032c5670025 0x192038c49108f2 0x1b4203fc3c50972 0x3fe19683310702))) (q (q (w 0x4b2086cb810025 0x127466d41179162 0x4be42c80128233 0x4c60068007002e) (w 0x4ce49e8f030359 0x66c0428501034d 0x16f42b981371142 0x36c043849b0932)) (q (w 0x100c3dc8d328273 0x264276835106ee 0xc6d382bb0366 0x124424e80690b7a) (w 0x2662ce82810832 0x6547798ee71359 0x10c78885b4827f 0x15c04c813f1b9a)))) (q (q (q (w 0x21c24c85bd0b3a 0xcec06d823b0456 0x5c09c85590986 0xcec0c940438936) (w 0x140404cc4ff0986 0x4e42ac80db0086 0x283404c4043802e 0x156406d80430b36)) (q (w 0x372021c0170272 0xb9c20c81e10d0a 0x4dc1e285b70336 0x1a402b8573016a) (w 0x126c24e84990476 0x5c06d80430c9e 0x15e20c84008087 0x4a04cc3d50025))) (q (q (w 0x157c00940dd8aee 0x4e62b18012826f 0x4a09fc5650025 0x15e400941518ae6) (w 0x5d61e8801282a7 0x4a0bec54b07b9 0x156c009418b87b6 0x65611d80128327)) (q (w 0x4a0d3c23f0025 0x286c00941ad9366 0x6de50380128367 0x4a0dcca7b0025) (w 0x2a1c00941bb95ca 0x13e0278012837f 0x4a0e3cb4b0025 0x2bdc00941cd96ae))))))) (q (q (q (q (q (q (w 0x7765e1801283b3 0x4a0f0cb990025 0x3cc00941e39706 0x796604801281e7) (w 0x4a0f6cc070025 0x311400941f397b6 0x80e5ec801283ef 0x4a103c8e70025)) (q (w 0x31f400942099bc6 0x83e5198012841b 0x4a109ccf90025 0x38ac00942179c86) (w 0x86e5fd80128433 0x4a110c3f50025 0x26bc009422599ca 0x8ce4c880128453))) (q (q (w 0x4a11acce90025 0x231c009423b9d0a 0x93e7528012847f 0x4a12acf890025) (w 0x3894009407d80fa 0x27604e801284b7 0x4a12fc4d10025 0x3ac40094261984e)) (q (w 0x9be7ca801284c7 0x4a138c9f30025 0x30ec00940b5816a 0x9d6479801284e7) (w 0x4a13bcfb90025 0x34400942799a4e 0x19e033801281a3 0x4a13dc6110025)))) (q (q (q (w 0x152c00942878c02 0xa664688012852b 0x4a14dc5750025 0x644009409f813e) (w 0x21604280128323 0x4a08ec11d0025 0xbc00940eb81d6 0x7a60f48012805f)) (q (w 0x4a11cc2390025 0x27fc009419b8336 0x65e0cb8012853b 0x4a0e8c1d10025) (w 0x4cc009411b8236 0x4e02180128267 0x14e2021c09919b5 0x2054648429f897e))) (q (q (w 0xa961a2855c8547 0x1ce43a184410369 0x369c05141b5892e 0x1cd412c8d810296) (w 0x946a08e6d078a 0x1d340348ddd08f6 0x11ec6d08de68147 0x12540518743004a)) (q (w 0x1cd412c894a8147 0x2646a08f7c854f 0xf1468e42a988f6 0x1a42268ac1068a) (w 0x1a5439c825b0552 0x1eec365847b0e9a 0x355212dc0a30922 0x6d412d42a98296))))) (q (q (q (q (w 0x125c0a584890552 0x24220a5c7390e86 0x369c65887350502 0x113c22180dd04f2) (w 0x13b42a381b10266 0x1d147748529127a 0x1b2c3a1835106a6 0x12ba06ec0690a6e)) (q (w 0x4ce249842f08f6 0x2edc0f885051a89 0x12cc05141b18966 0x28e24a87390e86) (w 0x36040aa825b095d 0x36c0dac48b0922 0x96e2488e7c83e3 0xdfc23d84911bcd))) (q (q (w 0x17a431c81f1073a 0x4cc06e8da7025a 0x5540a586cb0e76 0x9da06ec1b51b02) (w 0x6c421f8439095a 0x6d406e84950a56 0x36040ab87390e86 0x4ce24a8a6081bb)) (q (w 0xa4c14881d705e1 0x369c4848e3910e6 0x377c38b847b0266 0x42c37587410146) (w 0x7c4163814b0d96 0x55434a81570e6a 0x3743a48ba31b02 0x37611a85408147)))) (q (q (q (w 0x22dc291898b0c9d 0x2d4422541338306 0x47c088970456 0x1dc445d83170c2e) (w 0x213c27a414b84ca 0x1bcc2f785890cca 0xa142e9880f0ee6 0x1964329828b051a)) (q (w 0x52c20e825303ce 0x320a0a5c0e503aa 0x1b9c050890d1316 0x1fbc2d4876716a2) (w 0x3942da85690296 0x87410a8f5f03be 0x5ec0c082650a6e 0x11e423685230306))) (q (q (w 0x15142958d688297 0x79c7c041578a46 0x2c142da82810ad2 0x1a4291801b060a) (w 0x371426941b184ca 0x8ac133860b0cbe 0x31043e383530002 0x6d613288bb0f4a)) (q (w 0x7561458dc51055 0x3b840fa851b0ef1 0x196432885d30cb6 0x107423681d504a6) (w 0x151429680e5031e 0x3da20eac3530a46 0x1d4c0f385691f5e 0x15a47d78dfa83e3)))))) (q (q (q (q (q (w 0x7543bb828b03ce 0x6c407281b503e2 0x14ac296852902ae 0x994034814b0a8a) (w 0x22dc23c846d0a46 0x25dc7c2414b8306 0x269c0b6820b12a2 0x3d7c1708b51020e)) (q (w 0x16bc115821b01ca 0x1dc7ae85490a5a 0x8340cf84fb011e 0x2644de823501ba) (w 0x22dc099814b0932 0x60c0bd818104ca 0x3e3a06ec47f0a46 0x1c7c369818f12da))) (q (q (w 0x347c073879111fa 0x11440d080d7181a 0x357c0f281ad011e 0x60c1328499137a) (w 0x11fc23c8523037e 0x5419c833f0676 0x2dfa099c0dd066e 0xcec5aa813f05fe)) (q (w 0x79a09fc0150672 0x15a4131801b12da 0x1e2c0998069027e 0x11b423c80dd0f42) (w 0x1f423240dd84ca 0x403441338436 0x4cc335809904ca 0x2d0c6d485bd19ea)))) (q (q (q (w 0x16e40ef82651b7a 0x2b6206ec52301ba 0x11fc13981df1a36 0x37404f81510426) (w 0x103a04fc5230306 0x1dc11240dd8932 0x1de0f2819f00fa 0xb84643805f1f55)) (q (w 0x32b414082591a32 0x109c3a685af0e7e 0x1ce420c842b0852 0x69c106856903da) (w 0x193c3a18077033e 0x264232846d13a2 0x11e439f407d8932 0x1f40f0873b0776))) (q (q (w 0x6dc23289d1069e 0x193c04c84990e72 0x1844e8407d8e86 0x126421384771692) (w 0x1d22030c19f0132 0x4a429585e717ae 0x13ac3a285bf143a 0x1d341528451046a)) (q (w 0x10640478569016a 0x1ce4027806103ba 0x255436580e7041a 0x41c10180b3004e) (w 0x105c3a1807708ca 0x492013c0990932 0x11fc32c89bd0bda 0x1064030873f094e))))) (q (q (q (q (w 0x40c10186cb0412 0x26424c8739020e 0x496236874300ee 0x26ec01484eb00f9) (w 0x1d0c11282210932 0x17c0cb407d8132 0x67c0d3807d0dda 0x49203ec74300ee)) (q (w 0x291203ec07d01ce 0x80c104836700c2 0x1f42328027020e 0x12643a1873900ee) (w 0x20545d440278132 0x16e203ec4a508a2 0x1fe430b8a03054e 0x1f439f842f0252))) (q (q (w 0xdac20b808f0166 0x2d241c1873b0c9e 0x27401383450696 0x1264104846501ce) (w 0x1f604c89550d96 0x193c092c66f1439 0x26424c81d1004e 0x281439d407d80fa)) (q (w 0x26424c824c8253 0xa8c1524133804e 0x193c092866f1692 0x2fc40980a30e7e) (w 0x82403e81330166 0x264013800703a2 0xe0c094407d8932 0xd441bb83f1069e)))) (q (q (q (w 0x1b2c20b829d0272 0x1bb407e807500f6 0xdfc073804500fa 0x1d0c39c809d08ca) (w 0x2e9203ac0990932 0x1d439c87431372 0x2e42ca407d8e76 0xe24112816f011e)) (q (w 0x19642f6802708b6 0x1d0c4dc873f094e 0x1d423684190e72 0x1b2a051c1d100fa) (w 0x20fc095816f01fa 0x74405181ad01ce 0x17b401384990f86 0x26e439f84a70cb2))) (q (q (w 0x11b420c87390e86 0x193a051c07d00ea 0x9c03e80a30a5e 0x193c1af88b680fb) (w 0x1d0c03e804f004e 0x1e92013c73900ea 0x1be400740759ad6 0x36443858c8a801f)) (q (w 0x28e06f8eb280fb 0x236205cc8e301c9 0xb9c5d040df893a 0x131410982750372) (w 0x60c0bf8c9d098e 0x4960c288810f8a 0xb9c051846d1141 0x1f843a186ff0f8a))))))))) (q (q (q (q (q (q (q (q (w 0x494122820f193a 0x130c264820d030a 0x2314440817f0306 0xa6474a8f0a824b) (w 0x7c01d8e23030a 0x5fc0c28183024a 0x4960b88a1e8077 0x2fe40b582e519d9)) (q (w 0x1e419c802100a6 0x33c24d822e8253 0x293a099c0bd00f2 0xe0c09fc0170326) (w 0x8401483ab08ae 0x4cc2958079019e 0x5a010c099017a 0x270c1d5413397f2))) (q (q (w 0x23d20abc49f0297 0xce4065814f1c96 0x55a0b5c03b00f2 0x101c20684b5026a) (w 0x1dfa09ac0210946 0x16a434c873501ea 0x394431081151f0a 0x1004230817d0c96)) (q (w 0x52c20c83e91216 0x16401480ab0756 0x23c09a806902d6 0x842518079078a) (w 0x32a02cc0bd0076 0x842518079045e 0x13a08ac52b017a 0x45608a8407081a)))) (q (q (q (w 0xe0c08a8457027d 0xe2419c8132822b 0x45601081150156 0x454348807919d9) (w 0x4cc348826e8267 0xce408a8bc90a66 0x6bc11386588267 0x292445c841d1906)) (q (w 0x4d6034846708da 0x310445d87050ee1 0x64c2cf81350e7e 0x53406b80d50456) (w 0x1e404780cb0402 0x84251814100b2 0x14bc29980e50a56 0x1405e81151792))) (q (q (w 0x32e08a83910266 0x3dc206ac1150721 0x1a47c080db03f6 0x16404780cb01aa) (w 0x842518115017a 0x90202cc0210252 0xeaa065c01712f6 0x164010813b022a)) (q (w 0x3540148cec81ab 0x1e402c81030202 0x10a406240218042 0xec1a740298076) (w 0x1e601d88b680b3 0x28aa06ac03b1399 0xec00441018076 0x45601d84288013))))) (q (q (q (q (w 0x71a094c03b15a9 0xec0e641338076 0x4ee01d8b26826b 0x7da066c03b0199) (w 0xec4b7413f8076 0x55e01d8be08297 0x8920b5c03b16ed 0xec70e417d8076)) (q (w 0x60e01d89aa82ff 0x36220c2c03b03f1 0xec24141978076 0x6c601d8fee8343) (w 0x6420c3c03b030d 0xec04241918076 0x2ee01d80ba810b 0x8f20dac03b03d1))) (q (q (w 0xec08d41b78076 0x1de01d80768237 0x26e2030c03b00c1 0x25412b403b8076) (w 0x71e2b48940837f 0x7363c280a117bd 0x74c55384990035 0x2ec04f807c83ab)) (q (w 0x14a40e98017010e 0x9646d38a1e80fb 0x4c24e82230da2 0x5c1158aa70932) (w 0x1f60ea826500fa 0xcb4050864517bd 0xe720eac785065e 0x1354330863b065e)))) (q (q (q (w 0xcb4199871d031e 0xe720eec07d0f1e 0x1b420efc32f065a 0x7566df81d51726) (w 0x393c00441e58a5a 0x4bc05d809f00b6 0x14b41958017010e 0x7943c0826501ee)) (q (w 0x1da2004c1d300fa 0x86410f879f0516 0x148402c85090a8e 0x14ac24d824b03c6) (w 0x33414081dd0f02 0x21c115809f04ce 0x1354331860f002e 0x2438e8167031e))) (q (q (w 0x1f43c787930c9e 0x26199832b065a 0x1e0203ec4cf0f3d 0x1a043c483b90422) (w 0x246a05dc0090f2e 0xcb44ac40cd831e 0x202426740f78666 0x243cb8333065a)) (q (w 0x27c413341dd8516 0x145c115853902a2 0x183c3368843002e 0x198c32d879f0ba6) (w 0x1e5c0c780f703ba 0x1e5a0eec7930012 0x14bc3c08009077a 0x1c743b481dd0f1e)))))) (q (q (q (q (q (w 0xee43c440bb8176 0x3dc3c7806708f2 0x1e5c0ef86370cba 0x106414e41dd8012) (w 0x15a4047879f105a 0x264106826d016a 0x198c30780170456 0x1e3c327818f01ee)) (q (w 0xbe40ee87810a5e 0xccc19685bd0036 0x6a07bc0090f2e 0x3dc2df41dd9b7e) (w 0x2ee05d871d0936 0x2ec07bc3bd0f01 0x1e2205dc0090f2e 0x1074368869b00e6))) (q (q (w 0xffc0e6822d0832 0x1ce3c28331065a 0x8c05dc0bb03a5 0x197c05a807c8047) (w 0x843278ed10c8e 0xccc19688e1011e 0x1e1400487970f1e 0x1ca03ec0bb0046)) (q (w 0x36c3cf84cf11f6 0x243cb8333065a 0x8c3c7807d0206 0x3dc011878501fe) (w 0x1e02004c0090f2e 0x2ec5c5853103aa 0x65400b40098012 0x1e4c004873702ce)))) (q (q (q (w 0x8e23e81288013 0x482039c1031139 0x17410c407d817e 0x5c4134405d84aa) (w 0x1140a540bb8b9a 0x105c03d836b02da 0x5c04c817d141e 0x3e02022c49911be)) (q (w 0x126c7b483bb0922 0x3fe24d811e81ef 0x59e00b81951f15 0x1f2a03dc07b002d) (w 0x10cc01d87f300d6 0x2682035c46d0832 0x4bc032864f19a6 0x62c7c58015000e))) (q (q (w 0x353a03dc00d00f6 0x1ec24887cb0936 0x1f2c5af84a680f7 0x6fe0c781be839b) (w 0x71204bc0971211 0x2423941c58012 0x756004833c83a7 0x37920efc0090c59)) (q (w 0x240d541e38012 0x16fc17c80668013 0x19e24c879900f2 0x2bd20d5c07b0c55) (w 0x6ae0d58a3500be 0x31720f2ca3502f9 0x26445e87af0472 0x16dc0a98f4483d3))))) (q (q (q (q (w 0x129c23682f90266 0x26424c8799094a 0x7b60d582090832 0x7b43e5864f00c1) (w 0x1aac5a387f90ca2 0x1e6420b836b03d2 0x26400f87490932 0x193a0f4c1ab0412)) (q (w 0x1e64216806100ce 0x1fca033c1ab0412 0xbe409985b7038e 0x19c3e584a708da) (w 0x179c3fc880f0ca2 0x23c05981270d56 0x1e64104841903d2 0x39c0d5801f0e92))) (q (q (w 0x19c08186e280cf 0x4e43078a3880cf 0x129c09cc5690cb2 0x1f2c3f9828f00d6) (w 0x5ac01d80290d56 0x23c05980bf08da 0x5f423289d10832 0x19c04c820908d6)) (q (w 0x7c3a481ab000e 0x2be2003c4990f32 0x12640be8465011e 0xa610484190132) (w 0x19440698111094d 0x2d1c2f387f90bba 0x19e14480910ffa 0x1ae0ca80c304fd)))) (q (q (q (w 0x1aac05988bd1a9d 0x39c07c86c300ce 0x1f2c003877b0052 0x1ac3a482090832) (w 0xa624c80991376 0x74401480730dc5 0xe246a740298932 0xa451a862b08d6)) (q (w 0x1ec04c84990f96 0xd4447b87ae8053 0xec0d080dd03c2 0x1e64235846506fe) (w 0xee04c80290932 0x10bc3a489510175 0x82411c80c30bce 0xec0738a35024e))) (q (q (w 0x23c01480070ef6 0x2fc07d802c800f 0xa404c80070dc6 0x105c1218060800f) (w 0xa400381e5053a 0x1e24c87990132 0x27b2007c01f001d 0x7c49d4029803e)) (q (w 0x76091801c8077 0x10a030c41f18cd 0x1544da40438932 0x119a02ac3890936) (w 0x19e1c4849b08f2 0x1b62035cc510755 0x1ce07280318062 0xeac4ed83790b35))))))) (q (q (q (q (q (q (w 0x1b9a03dc253035e 0x166c45c841d0142 0xd4462683ff080a 0x194445583ab00d2) (w 0x1cc000819300f6 0x1404c806900d6 0x11b41e2852b00aa 0x2f45e4852f08ce)) (q (w 0x126c235802102e6 0x126c23384790712 0xe240d6406b8712 0xe041a889de80f7) (w 0x14c7be8d3b014a 0x1ec034806700d6 0x126c23583c5017a 0x28f436c40bb8712))) (q (q (w 0x38c6d38d5b1492 0x55c6268c5104ea 0x14067806900ce 0x340358053017a) (w 0x11ac1f583c500f6 0x126c1c484670902 0x284026890c817f 0xea4039882f15e2)) (q (w 0x6c0af80bf13be 0x14c02a80e50902 0x2f4034806700d6 0xe2424d846700f6) (w 0x1164065404d8176 0x41c05e800d0436 0xf4627864f009a 0x3624d8389009a)))) (q (q (q (w 0x129a01ec14f036d 0x22ac32a84011afe 0x224a026c6170c3e 0x1632029c8950902) (w 0x16202ac80f0832 0x19e24c88df141e 0xee01d80fd1511 0x112035c0f30195)) (q (w 0x4e40f34073811e 0x14ac41e407b894e 0x19d205dcd090422 0x20c040838f03aa) (w 0x19f406984a712ae 0x183444b85df0caa 0x5c14a822b04d2 0x3402040c425051e))) (q (q (w 0x4c6ae40838936 0x13fc03c40bf8932 0x392065c19b04ea 0x8ac03f40cf92fe) (w 0x1fe0c78ee104da 0x74a05fc491017d 0xf1410b40dd871e 0x1a0c49489d30ad2)) (q (w 0xa5c0ca880d0c96 0x3ce24d8f3481c7 0x3ee3678cb31201 0x5c0ca8a2d1a75) (w 0x3c07d40fd893a 0x126475e80f301fa 0x127424d801f017e 0x3ce24086bc801f))))) (q (q (q (q (w 0x127436c80e31f01 0x1dc43e784990f6a 0x2fd2007c01f001e 0x129c03d8651078a) (w 0x38e0078ebe80f7 0xa3c69d8ee3002d 0x127403480e31ee2 0x27aa07dc00f0932)) (q (w 0x5c00d822b04b2 0xa3c09240fd80d2 0x3c24c80fc824f 0x1b3a07ec0e301f6) (w 0x8ac00d82690192 0xa3c03d801708da 0x3ec07180fd0dce 0x12746d38069017e))) (q (q (w 0x1b6203dc00f0932 0x1cfc3e7849d024e 0x3c24e8da700f6 0x20a007c4910932) (w 0x3e009800f0922 0x267203dc1750535 0x58c0f740838142 0x117c13840bf82ca)) (q (w 0x3260b7827b0366 0x3240538105050d 0xc0ca88db1942 0x11b45624003801e) (w 0x9a432c8897094e 0x1cec3a9841d100e 0x126c1dd876d0f66 0x8ac001849900d2)))) (q (q (q (w 0x126c04180ff002e 0x3fc24c800300d2 0x38f4092400f9e7e 0x3c36c873f1176) (w 0x4c07f8003093a 0xc00d80f68007 0x2a9c001c4910932 0xe74004863c801f)) (q (w 0x20e11686988027 0x1d62053c0030b7d 0x334a064c76704a6 0x11b406440e38006) (w 0x1fe41e286511026 0xc091812d147a 0x33140718f1e81ef 0x38e07180e481f7))) (q (q (w 0x3ea07ec17d1ce5 0xc02940fb9716 0x3ee07d803680a7 0x3c7b483bd02cd) (w 0x4040ad40ff817a 0x3fc01280fa820b 0x2760cb809c81f7 0xc6430d880f1d11)) (q (w 0x303207fc00309e6 0xc1d841258006 0x3ce23c80f2824f 0x4e6001819d04f9) (w 0x53e00180c30409 0x1d640a7864f00ed 0x39c04c817d005a 0x11b4328825282af)))))) (q (q (q (q (q (w 0x64c58783c91156 0x5c66d824f078a 0x1d543af80e70c9e 0x55c739841d017a) (w 0x56e0018205000a 0xf141bf8645161d 0x56c2408b3f08ce 0x1d541a980e7083a)) (q (w 0x1d7c0ab8e73017a 0xdfc009415b8006 0x56c3ac847908ce 0x1d6c073812501ca) (w 0x2f43aa83530dde 0x1d7c3b381571ce6 0x293a009c00301f6 0x64c2d9815b8726))) (q (q (w 0xb423c8467002e 0x4c3b183b90eb2 0xc07380bd0eaa 0x1074026895c8027) (w 0x1d62026c0030142 0x39cc3b3804d004a 0x1d9c0ab80130e66 0x5f2009c0e701f6)) (q (w 0xb44438404d829e 0x31ba0abc12501ca 0x1f920afc1231e7a 0x1a7a0b1c3b918d6) (w 0xa0414b81390162 0x1eac279867f1da6 0xf141bf81630f5e 0x57c2408b3f08ce)))) (q (q (q (w 0x81402680eb1ce6 0x13600180ed01ce 0x3fc0aa82970d2d 0x3e2c2df8f811452) (w 0x3cc01c8dfb0006 0xb340768f71009a 0x3ec0ab80bd05a2 0x28407e404d8026)) (q (w 0x1b143598979011e 0xc240806a8163 0xb3402680b100d7 0x39c00980ed059e) (w 0x54c62181828027 0x14ac032813702da 0x68c0b6404d8006 0x1d62058c00300ca))) (q (q (w 0x30c0a780b108f2 0x6c2058c64f0132 0x283c20b807906a2 0x1d9c09180530162) (w 0x1d540bb80030132 0x147442f4053817a 0x4940728a050ec2 0x1d540298e7306a6)) (q (w 0x2f462c875f017a 0x49440280e480a7 0x14e07d801300a6 0x2f4058c3bd1ed1) (w 0x39ca029c05302ce 0x1dc115828b1db6 0x193c7b880171efa 0xdc07d801300a6))))) (q (q (q (q (w 0x174c05f80088027 0x25244c485f880a7 0x30e09980ca817f 0x2640a881331ff9) (w 0x6a42cd40eb8006 0xc04c81510266 0x3ce00f802481db 0x3e0207dc159036d)) (q (w 0x43a05dc5a90176 0x3f65108f6901e6 0x31a406483df01b9 0x179c3fc88a50ca2) (w 0x1294739810b15fe 0x2de400b40ff8eb6 0x32407b83c508da 0x1fe4452865118d2))) (q (q (w 0xc25280a10bce 0x3de00180fc8193 0x4b207ec46d1551 0x16043ac80ff0192) (w 0x1dc73980a101b6 0x2ec39980f70c9e 0x2ee00f8025003e 0xec00b40c99a76)) (q (w 0x6fa01dc0c90006 0x2e207bc64b0c1e 0xc23540b98006 0x42e001814481ff) (w 0x1192087c0030281 0xc44a41238006 0x4e60018a1c826f 0x4fa0a0c0031691)))) (q (q (q (w 0xc0a5413f8006 0x31600180c4828b 0x2b820a5c00319b5 0xc7a2414f8006) (w 0x5560018a4882a7 0x2ffa0abc003167d 0xc72341598006 0x58e0018d9682bf)) (q (w 0x6920b2c0030d8d 0xc0ff41678006 0x22e001808a82d7 0x91a0b7c0030461) (w 0xc50741738006 0x1dc04a8e728007 0x3dc401c86970102 0x29400f81c3027a))) (q (q (w 0x3240a4814d0c9e 0x2e4c69d403b8076 0x29401d85290176 0xf14078403b9f02) (w 0x16e02d80e48177 0x392064c1eb039d 0x195c07241498396 0x5de0f589a0829b)) (q (w 0x2a720c1c1eb0465 0x7ac615419783d6 0x49609280e4833b 0x58a0d1c1eb04dd) (w 0x61c072416383d6 0x6960f582a0830f 0x1d1a072cfa101c9 0x1ccc2d4803b003e)))))))) (q (q (q (q (q (q (w 0xee079801f0076 0x8ea041ccb30105 0x8a079c46d05ce 0x22240944023868e) (w 0x994012412980f2 0x6ae01d80368353 0x34ea052c1a90149 0x292009c03b0026)) (q (w 0x99403540a5824a 0x183423681fc80d7 0x1a4037885d01b2 0x193c6fd8077031e) (w 0x3e0405281ab04ca 0xf2203bc0170456 0x28c2b4846d12f6 0x6ac145803b1132))) (q (q (w 0x2965c580768147 0x23c05780810d2d 0xe409e8013008a 0x29464940af80d6) (w 0x1bc05182eb1f02 0xe403b80af00d2 0x99400b8f8100d6 0x9940128f710356)) (q (w 0xd2c011402581b6 0x960128f7c8047 0xee405b4039817a 0x1be221819a80d7) (w 0x1de7c580390161 0x33b2051cd63014d 0x2e00580150022 0x47a008c0db0025)))) (q (q (q (w 0x15a402a40138072 0xc5c1e4861b151a 0x3dc414b8479049e 0x2e4c67a8697006e) (w 0x9401d87bb007a 0x4603b80130022 0x4e18c80f3094d 0x2e00580db0021)) (q (w 0x7740054011858e 0x55c5748b6a802b 0xc040b980490902 0x2a012c00b01f2) (w 0x4bc005403785f6 0xee083800a8073 0x2a024c0f90015 0xb5400540558206))) (q (q (w 0x296180800a80ef 0x2a057c2e50015 0x52400540b1832a 0x2f617c800a816f) (w 0x2a06dc1a70015 0x72400540f385a6 0x40e0ec800a81f3 0x2a083c10d0015)) (q (w 0x2bd4005410d83e6 0x4be0bb800a823f 0x2a09ecb510015 0x2efc00540cf819e) (w 0x55e114800a8293 0x2a0b9c1830015 0x5640054177833a 0x12e025800a82b3))))) (q (q (q (q (w 0x2a0c1c1a30015 0x59c005419592aa 0x306060800a82cf 0x2a0bcc1790015) (w 0x34400540ef81de 0x22e045800a81a3 0x2a0cec2870015 0x4407a41a39446)) (q (w 0x21e043800a8023 0x2a07ac1470015 0x6c005402f805e 0x4c6098800a8037) (w 0x2a0a3cbbb0015 0x69400541a7931a 0x226044800a834b 0x2a072c0e50015))) (q (q (w 0x1c00540df81be 0x31c0de8186800f 0xd74093400b819e 0xe40c58064819f) (w 0x2e44ad406581ca 0x1e455781448173 0x8ea001c00300ce 0x5a033c07708b2)) (q (w 0x49405c40e58162 0x5b402d800a8173 0x31c0838147015e 0x46008822c8017) (w 0x3a0a02cc0cf00b1 0x162067c47502ea 0x2324032837300b6 0x31c006800b0c9e)))) (q (q (q (w 0xb2005c0b9019e 0x2dc03240598132 0x19ac7678a4e80b7 0x11e4016868102b2) (w 0x16c08380af02da 0x5a02dc64f0172 0x52c23c810301e6 0x2c02d80050172)) (q (w 0x16cc0ad8dac80cb 0x3ce23c8125016f 0x52c03280af0cd6 0x2e4005805b000a) (w 0x222c0828a8c8017 0x16e063801508f2 0x16a032c0a11161 0x2e402488c906e6))) (q (q (w 0x4e202dc0c70016 0x282c2dc81930282 0x11e401d8049142e 0x2c02d80170093) (w 0x19c05a400b8172 0x544079805b840e 0x2e400580a7029a 0xb40c980f28017)) (q (w 0x2c02a80b9002e 0x19e08987488017 0x48a041c0830efd 0x38c00540af8342) (w 0x2e60478a1e8017 0x692032c06515fd 0x1012063c18105fa 0x940a4407f80fe)))))) (q (q (q (q (q (w 0xde01b8a4a804b 0x38e09688a704a1 0xd671080350d3d 0x3ce0058bf9025d) (w 0x1a5203fc35300fd 0x287c7e0873f00c2 0x1a7c144873a8207 0x1a6404889a6820b)) (q (w 0x1a9a083c6cf0e6a 0x1734005828900fe 0x1d1203fc65d114a 0x1fc39f869500c2) (w 0x20a030c12d0bce 0x1fe34c877701ee 0x9a4062813304b1 0x21c098822b07ae))) (q (q (w 0x3c62d4083802e 0x2a207bc00b020e 0x2a607580070772 0x11411580b9004d) (w 0x2e60548259002e 0x3182083c1711c89 0x2e434f873b020a 0x21607a80848173)) (q (w 0x1760a8805d1df2 0x96448440f59642 0x21c3fc861701ea 0x3dc05c8da7025a) (w 0x10c0b38b5c8173 0x22bc04140f582fa 0x2640a94083825a 0x193c0dd8083011e)))) (q (q (q (w 0x9c07b80a90172 0x3e3c07380f48153 0x1cec71081050122 0x3dc00580a90d3e) (w 0x8ac08140a98172 0x369c03480610002 0x38840828eba80c3 0x2a403480610e76)) (q (w 0x18607b800b0172 0x1b540078c75000d 0x41c34740a980c2 0xf5c07681528173) (w 0x193c0ab81bb002e 0x2a405c808f01db 0x2a603080f70d96 0x2a405ccda7020d))) (q (q (w 0x3dc030868f0d96 0x9c00e808280c3 0x50c130401d80c2 0x3a0c4348259078a) (w 0x11e402488a5143e 0x218400085e70456 0x1a403087350d32 0x352041c01d1b4e)) (q (w 0x8fc0dc841902d6 0x287c1408bab08f2 0x982054c0010456 0x21a43a683c500ae) (w 0x11e402489651d06 0x179c45280a90d2a 0x184041812d0002 0x7600e8da700d2))))) (w 0x15e00b804901e9 0x1b3c365868f0172 0x760728061003a 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1458263),(1,7933054830277851316374),(3,16107888752),(4,15975330763532491046943),(5,1589294),(6,1695883),(7,1974503),(8,4464625524028685606937),(9,106397279163744180922490936),(10,1949889),(11,178),(13,1753281),(14,927848188752412824),(15,1581239),(16,14161666199),(17,136905305530562),(18,16644685981),(19,14429896758),(20,9150454358654194024600),(21,157783609958441),(22,15101214874),(23,15168364691),(24,69521499588928199467917359),(25,1121528812863610958),(26,51512250300960637877750685256005312534),(27,16712073397),(28,106664641511558),(29,1269899),(30,123708078547097),(33,118211325673610),(34,15503909014),(36,1013423177869803675),(37,1117026864114180248),(38,41210956499567602241238205901522976906),(39,14497276102),(40,15101149338),(41,1950113618595274783),(42,1302683),(43,8302003220351095652504),(44,15101255834),(45,16711958683),(46,9187487472683981373592),(47,14429806731),(49,16108019936),(50,391843407506751519),(51,7626800101776549271042559341690934),(52,14362787926),(53,614090803521155593100547858497),(54,8855256894083166822423),(55,136904298954905),(56,1843395),(57,15503908887),(58,8265105228602035347534),(59,12685041819),(60,14832697538),(61,16711958741),(62,968387730009702535),(63,337598327631395516598704339107263392702511),(64,36573695829036676816248854),(66,1121530462399266984),(67,181),(68,6936439672716134703126),(69,1499214),(73,9150449851754554531870),(75,614090802119094935114110722070),(76,1761491),(77,36574175471421784959868953),(78,1013430877001801935),(79,16174653495),(81,131956832059439),(82,1548445),(83,238),(87,1013425378302640282),(88,1499315),(90,16711958738),(91,1099010265575030938),(93,846820507891173687014948790351),(94,1581245),(95,8117076356369062682666),(96,14765605023),(97,136904701567170),(98,65289927304997658451706002),(99,131954348826671),(100,94569476735023),(101,136904701575362),(102,4464575972337149952047),(103,15101239450),(104,16175194293),(106,1121520016837673154),(108,66495384587222947348234278),(109,1466515),(110,54981823201308),(111,10671538318),(113,36573806509518714615095318),(114,183),(117,1121528812796494018),(118,569520125850201145570569158806),(119,11409809565),(120,846820506821127387566534443087),(121,873783000239784070),(124,11611234443),(125,123708078825625),(126,235860076011608),(127,14094516378),(128,1013429226861772953),(130,7600878297068635430969),(131,35737819095062),(132,5030631862445970836595770831593519),(133,87421510402190),(134,16711958709),(135,87971601793166),(138,1121515618656944322),(139,247725469846462486),(140,945869182117036170),(141,1121523315909525698),(142,16711876777),(143,12953403546),(144,932332544376094855),(148,9187559526430802460826),(152,1589395),(153,136903762043074),(154,136905372623048),(155,1802435),(157,1121515617918664857),(158,12617859231),(159,112163609395354),(167,118211594018951),(168,2040053),(169,74961665925842512922214550),(170,7453178213453494149142),(175,65289927304997659861041304),(177,1071970522311778351),(178,1099010814995218638),(180,74961887138102021258993686),(183,132505043918983),(185,16375767087),(187,7158030335215532032047),(188,106665245671583),(190,14429667478),(191,98967590625448),(193,873782999367335983),(194,9150670554527864299720),(200,136903694647468),(201,16443400371),(202,14765670559),(203,94569476775983),(204,833196170989002774),(205,16711909592),(206,12282183830),(207,15168364722),(209,12617924767),(211,11946770591),(218,9187473961886441554104),(221,15168364757),(225,16712081601),(226,264949393471234821048244518918),(230,106394327572166722435547228),(232,14429577351),(233,450411095665508380),(239,224307083640908),(241,15089589791726120427526),(259,16711958706),(262,16376414423),(283,113813212414094),(285,16711909564),(292,1974479),(297,1585333595798208599),(300,1116998272919207993),(301,15100780697),(302,12618009843414642122777),(303,127243907094936548807204902),(314,16712007896),(330,115),(335,7464223873909382567510261274869794),(427,1468229558850871302),(442,1035945575865442438),(453,113263389532298),(454,123709823836313),(491,968389930576674995),(743,3481969),(744,3514655),(751,3514649),(771,170980568432728),(778,711649014735487006),(784,3547457),(804,3514711),(807,1884387),(810,3514721),(820,554659404363929979563012718670),(832,1949921),(868,1121528809910419486),(890,864771402066083904),(898,292764765796057126),(937,9150512907648506642489),(1020,3383583),(1024,9150621011627119288416),(1031,3449209),(1032,4464621029226359300152),(1037,25300295702),(1039,13872496542763753201752),(1042,3088695),(1081,35738154688534),(1092,13893214362),(1099,3383607),(1100,4464634531777360658488),(1109,3383639),(1116,9150593984536427307062),(1117,9150593972441799458873),(1131,436899747295928380),(1134,116560246309013),(1140,35738154819622),(1141,15503990991),(1142,2066283061724846440470),(1156,35737886253078),(1158,25841073643542),(1165,544971292731129894),(1179,292764765796057110),(1187,1116998267818156087),(1191,8265136746105329164440),(1195,13872496542762075086873),(1197,16107962574),(1206,1116999922856960055),(1208,131956429406286),(1269,391843957598208031),(1295,252231819058208790),(1298,113647623771502378138214455),(1312,3247018808627060531226),(1314,123159128227894),(1319,134156526518476),(1325,1950088878576943126),(1327,193528609906780),(1330,1288077325875011610),(1350,15101296856),(1351,123157517049910),(1400,131953609941046),(1405,134156593627341),(1407,157236001693727),(1477,1892559),(1482,113260301656094),(1491,131956429209654),(1495,4464548965583463874585),(1506,554662426678370931948009996436),(1563,963870386017198219),(1568,8486511180284925698087),(1581,1080987069697228864),(1588,12617969311018801094687),(1595,1080987069696950302),(1597,131956429291584),(1601,9150620988537844391975),(1611,131955221053470),(1621,123159128309824),(1625,8486466157489234174016),(1632,1099009713335787658),(1658,16175194339),(1663,134156526256300),(1675,1657391190910009447),(1710,1117015867252736089),(1713,1080995317645164591),(1729,1008925627905581208),(1747,963870386419859479),(1759,1949911),(1774,9150548930945954291766),(1793,131955221250102),(1820,25841342078998),(1835,123617129618052973334986786),(1882,1080977173152276544),(1915,3210026235790281293849),(1944,131955221332032),(1953,544971292730974230),(1961,1121530463137374361),(1975,7158160953350030549130),(2013,29058392086),(2040,7084369463005371957271)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576214 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x1ada030c0eb1d69 0x3b4012808f0102 0x1843bf8c5b001e 0x1dc439a86990ee6) (w 0x192c1158a5a80c3 0x32cc0c7825d0002 0x2c75a800f0eee 0x1840348ff10e6a)) (q (w 0x66a030c6990ee2 0x54423c8afb01aa 0x2a60308f310107 0x16203fc07f00d1) (w 0x3c03f805980aa 0x184054877f1e62 0x18600e800b0e6a 0x1540d38f6f0339))) (q (q (w 0x394030407f8162 0x1f3c400825e80c3 0x2c39f8c410f8e 0xef4003406b80d6) (w 0x25408340a992e2 0x356351873f0173 0x19a432a81cd0772 0x293c18c846d0c3e)) (q (w 0x33fc20c8d8305ce 0xa0415d817b023a 0x1840a8803700ba 0x41a054c0a900d2) (w 0x1a8c39f807380e6 0x1a7c039873a81db 0x1c03080ed0772 0x1c18b861b00d6)))) (q (q (q (w 0x1ae054825900c2 0xee434f80b90e75 0x204361407381aa 0x1b43f987d7004a) (w 0x1cc3a487cb0d56 0x184054806b00d2 0x1884328801280d7 0x1064078864b1156)) (q (w 0xa0415d83c5023a 0x33d4034805d016a 0x18407580a701a2 0x372009c06b001e) (w 0x129c189811107ca 0x177c32a861701a6 0x25401a860d112e 0x1a7c39d810500ea))) (q (q (w 0x1a400580130f4e 0x1ac007806101d6 0x10141e280b48027 0xd4c135860d0c92) (w 0x31043e380950512 0x4c35187a50e7e 0x3c67a80eb00d2 0x1ac030800b014e)) (q (w 0x4f402f80428027 0x3c035403580aa 0xd42d781948087 0x5c04383d7041a) (w 0x74021805d8c9e 0x4f402380c88087 0x25477b815505ce 0x411580550016))))) (q (q (q (q (w 0x99c236860680db 0x1abc353818f01b2 0x4115800b00da 0x1f1c1a980108003) (w 0x435187a50f9e 0x5840bc4001852a 0x27c000401185ce 0x10c0078d5d00d2)) (q (w 0x184035801304b2 0x2ec0b24001803a 0x185c2b4846d1156 0x4418c8899175e) (w 0x1cfc3a6800f004a 0x184000873b0d2a 0x3574034825900d6 0x600e80430026))) (q (q (w 0x1540a88479016d 0x40418001003a 0x30dc02080de8023 0x2a3422683450716) (w 0x33c02c847900a2 0x400e801100aa 0x3044a7810e8003 0x68c0ed8047032e)) (q (w 0x2c02a807f034e 0x4600080b1003a 0x1fc0d3804700a1 0x400e80b100aa) (w 0x26c3bf40018022 0x1a6439a877b0eee 0x63c48486de8023 0x225c407806704d6)))) (q (q (q (w 0x369c18b86170c36 0x4e03482590022 0x83200ecb8b0001 0x10e00e864f02a2) (w 0x13cc21286830b21 0x1ddc3bf80911f76 0x1b3c34c87350ee2 0x41cd808b04b2)) (q (w 0x54c0478268808f 0x8ac0138099112e 0x11c18b80170c2e 0x41cd808b04b2) (w 0x11e404e815e808f 0x10c02380170132 0x1c00e864f0376 0x10e000839b0116))) (q (q (w 0xce1cd81330065 0x67c026814f0071 0xbc019800d0132 0x4021801d0c9e) (w 0x10640aa80308067 0x6d422b82bb023a 0x16c4448a4f08f2 0x2c01b8151016a)) (q (w 0x743278da700d2 0xcc000839b0116 0xcc005801d0026 0x4e000839b0116) (w 0x4c018c2490001 0xd9c0e882368027 0x67c0628039022a 0xe6c0458099005e)))))) (q (q (q (q (q (w 0x4840bb4033801a 0x10e0058055001a 0x54405a81730042 0x4c00e864f0016) (w 0x1f401c40478002 0x13600b8055001a 0x22c009801100d2 0x7402380010736)) (q (w 0x1a043b840118016 0x3fc407786b70102 0x36fc04f806902c6 0x4c00580110a56) (w 0x22c39a86990ee6 0x11c3bf80010736 0x357407e81088023 0x9a401681950c1a))) (q (q (w 0x154021808f0042 0x1a400b81310456 0x964009800b009a 0xe6c045801d008e) (w 0x5bc0c1402d8002 0x4c402a800d0086 0xc401640438016 0x1346ee8810805b)) (q (w 0x4412c80130e92 0xb43a6801d0e8a 0x41cd808b008e 0x600080130086) (w 0x46014802502b9 0x2f4061800b018e 0x400a85290036 0x2f40e180108027)))) (q (q (q (w 0x358c000801501a2 0x400a800b0026 0x7c02b801a8023 0x325a008c0110002) (w 0x42009c0a70a52 0x193c019401d9716 0x1fa2012c0010036 0xa605e800b0112)) (q (w 0xa3c4ab882504d1 0x1a9c40d881e805b 0x23c1158029005a 0x6ec05e80990006) (w 0x5c000801b0c9e 0x1a3c01686e68053 0x31404784190052 0x5c04c822b0006))) (q (q (w 0xbc0dd8007017a 0x15a400f801b0c9e 0x14ac00e80250096 0x9c0008011002a) (w 0x46000801f0036 0x8ac0c981990b3d 0x13405e8034802b 0x400d80010022)) (q (w 0x46007895a8003 0x1db43bf80e30eed 0x2840b4800a803b 0x320a00fc0a11e86) (w 0x11fc04240258516 0x32c0a8813b1ea6 0x52013c001006e 0x4d200ac129088a))))) (q (q (q (q (w 0x27c05a8191088a 0x1a2014c10d0002 0xb604780a102fa 0x75c28b8673053d) (w 0x21cc71c80530506 0x9a017c0a113d6 0x28c0054027801e 0xc400a80008063)) (q (w 0x81c05a805b005a 0x193c01480270c9e 0x3c5784015804e 0x842228bc4804f) (w 0xee446e873b0252 0x410380b500b6 0x1d24327807b0e7e 0x294240823a8053))) (q (q (w 0x9d2014c0290063 0x2d409a84450a0a 0x193c01480338002 0x5600a873f004e) (w 0x3c00a8b8b18ed 0x3841408704804f 0x840468129088a 0xc402d822b01b6)) (q (w 0x31dc10380b50046 0x193c08686cf0002 0x8600586df031e 0x9c010809f0d91) (w 0x1d4a00ac0150d96 0xee449b8039001a 0x1c022808f0166 0xba003c22b0002)))) (q (q (q (w 0x251c14587df0e26 0x28400b822b126e 0x28400584cb012e 0x5c00380690043) (w 0x2840228068800f 0x1c45d8937011e 0x5463d80170456 0xa003c00f174e)) (q (w 0x8e047802d00ee 0x63c1158099022e 0x287a013c00b0eee 0x8ac0058117004a) (w 0x264011864f033e 0x9c327819f0376 0x5432781bb033e 0x78c5324023800e))) (q (q (w 0x18340e981df0ba2 0x9b400c83df071e 0x8ac37a8c6904a6 0x4c4006864b0cb2) (w 0x10740c78fbb002e 0x1dc43bf8777003a 0x28400586f30ee6 0x1c0118069003e)) (q (w 0x665228007802a 0x1c54782490e91 0x23c49b40078032 0x13b200cc6cb008a) (w 0x186c0c4880f144a 0x18541b483170e0a 0x1a45ca852f001a 0x6611586cb0032))))))) (q (q (q (q (q (w 0x8ac00c80cd0dbd 0x1b2c00580170262 0x1b6437380930d9e 0x1e0728015000e) (w 0x5600084430235 0x11e400cc38d0001 0x18c41ab8a40803b 0x14e472b80e90b0e)) (q (w 0x7042e783bd038a 0xac142818d0a2e 0x27ac4868e390bd2 0x7403480a115fe) (w 0x1adc3bf800f0ef6 0x1bcc3b987350ef2 0x132c00b822b0016 0x380a011c007002a))) (q (q (w 0x1a4475800f0042 0x8c0038015003a 0x7612d8000802b 0x63c00c806500d1) (w 0x2c39a877708f2 0x7400a80170456 0x1bc0004021800e 0x1a400f80208047)) (q (w 0x8c00e80150032 0x2fa00cc00708f2 0x2c2798d170a2e 0x64c02480ae803f) (w 0x4042208afb030a 0x19cc00f8749151a 0x1d1c3a687450012 0x8c00c86eb0e82)))) (q (q (q (w 0x400b800b08f2 0x84003801d002a 0x1b7c47580128013 0x8c373891b031e) (w 0x2436786cb08f2 0x1c00580170456 0x2ac090400781ca 0x256c004c00d0306)) (q (w 0x36000800b00aa 0x400580550011 0x3e00780628013 0xca006c00d000d) (w 0x4e007800d0c9e 0x56003800f00b9 0x43c08580d706f9 0xe2c002804106ea))) (q (q (w 0x16cc57d853b027e 0x40ca80c10326 0x9b2002c055002e 0x22e420e88971906) (w 0x1a418a88d70c2e 0x5fc284837c8033 0x5e409e80d701f2 0x3cc1ba801905ce)) (q (w 0x4005808f0156 0x15400b822b010e 0x66002807908da 0x235c474841d1905) (w 0x33040c98118803b 0x74173813d007e 0x1a4005801901be 0x142368055002e))))) (q (q (q (w 0x1f3c620891a800b 0x1c05380050e7e 0x4c00a8cab001a 0x5c115800b001e) (w 0x1c01e80070012 0x1540ce40058002 0x40038005015a 0xec02f811e800b)) (q (w 0xe2003c0050036 0x1c0cf80030166 0x6ec05e80010132 0xe32780050036) (w 0x2e2c00140078022 0x3ec0004003800e 0xcec000c0050006 0x1619c80008007))) (q (q (w 0x2003c3350001 0x297c0274009866e 0x11b409587f90ca2 0x1e2c07f813701ce) (w 0x2400080070f0e 0x6c4b64007800a 0x1c1fd80a111da 0x8ac0728739016a)) (q (w 0x1b4c07f80e7002e 0xc00480050002 0x3fc02a800100e2 0x50012) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h61 h95 h109 h117 h123 h125 h126 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u45 := (R u109 Z2276 109)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2576214 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1165,(R (R Z2193 u47 47) u59 59),Z3543⟩,⟨Z471,Z1394,(R u126 (R u109 Z2365 109) 126),Z3861⟩,⟨(R u109 Z659 109),(R u126 Z1536 126),Z2682,Z4000⟩,⟨(R u82 Z910 82),(R Z1877 u45 45),(R u126 Z3010 126),Z4079⟩⟩,⟨⟨(R u65 Z125 65),(R Z1229 u72 72),Z2233,Z3619⟩,⟨Z531,Z1425,(R u127 Z2427 127),Z3929⟩,⟨Z722,Z1649,(R u126 Z2793 126),Z4022⟩,⟨Z962,Z1997,(R (R Z3122 u123 123) u128 128),Z4100⟩⟩,⟨⟨(R u65 Z233 65),Z1282,Z2267,Z3703⟩,⟨Z557,Z1444,(R u34 (R u18 Z2561 18) 34),(R Z3956 u117 117)⟩,⟨(R Z774 u95 95),(R u98 Z1731 98),(R (R Z2906 u104 104) u128 128),Z4042⟩,⟨Z1027,(R u40 (R u8 Z2026 8) 40),Z3317,Z4121⟩⟩,⟨⟨(R Z349 u72 72),(R u82 Z1334 82),(R u109 Z2320 109),Z3791⟩,⟨(R Z615 u68 68),(R (R Z1497 u95 95) u125 125),Z2632,(R Z3976 u117 117)⟩,⟨(R Z829 u72 72),Z1781,(R (R Z2960 u123 123) u125 125),(R Z4060 u117 117)⟩,⟨(R u82 Z1114 82),(R u34 Z2126 34),Z3439,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1176 u95 95),Z2203,Z3575⟩,⟨(R Z507 u66 66),Z1400,Z2370,Z3875⟩,⟨Z665,(R u126 Z1546 126),Z2692,(R Z4008 u117 117)⟩,⟨Z917,(R u109 Z1893 109),(R (R Z3092 u59 59) u64 64),Z4085⟩⟩,⟨⟨(R u65 Z129 65),(R Z1234 u72 72),Z2252,Z3637⟩,⟨Z542,Z1429,Z2465,(R Z3935 u117 117)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R (R Z1657 u95 95) u128 128),(R u127 Z2837 127),Z4028⟩,⟨Z967,(R Z2005 u104 104),(R u63 (R u61 Z3139 61) 63),Z4107⟩⟩,⟨⟨Z283,(R u18 Z1297 18),Z2271,Z3722⟩,⟨Z561,(R u61 Z1454 61),(R u98 (R u82 Z2587 82) 98),Z3963⟩,⟨Z806,(R u98 Z1737 98),(R (R Z2911 u104 104) u128 128),Z4046⟩,⟨Z1057,Z2080,Z3327,(R Z4136 u117 117)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1364 u31 31) u59 59),(R (R u109 Z2327 109) u125 125),Z3800⟩,⟨Z619,Z1501,(R Z2642 u123 123),Z3982⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,Z2965,Z4065⟩,⟨Z1126,(R u98 Z2145 98),Z3464,Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z1181 u95 95),Z2218,Z3582⟩,⟨Z518,Z1406,(R u127 (R u109 Z2411 109) 127),Z3921⟩,⟨Z690,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2696,Z4012⟩,⟨Z948,(R u98 Z1936 98),(R (R Z3096 u59 59) u64 64),Z4092⟩⟩,⟨⟨Z194,Z1262,Z2256,Z3651⟩,⟨Z546,Z1436,(R Z2484 u128 128),Z3940⟩,⟨Z752,(R u34 (R u1 Z1668 1) 34),(R u127 Z2850 127),Z4032⟩,⟨(R u82 Z997 82),(R Z2009 u104 104),(R u126 Z3223 126),Z4111⟩⟩,⟨⟨Z340,(R u82 Z1319 82),Z2275,Z3758⟩,⟨Z565,(R u61 Z1467 61),(R (R Z2616 u55 55) u59 59),Z3967⟩,⟨Z813,Z1746,(R u61 Z2919 61),Z4051⟩,⟨(R Z1074 u117 117),(R u109 Z2096 109),Z3337,Z4142⟩⟩,⟨⟨(R u65 Z437 65),Z1370,Z2344,Z3830⟩,⟨(R u109 Z648 109),(R Z1525 u62 62),Z2647,Z3986⟩,⟨(R u18 Z887 18),Z1795,(R Z2990 u62 62),Z4070⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 Z2157 98),Z3489,Z4162⟩⟩⟩,⟨⟨⟨Z88,Z1215,Z2223,Z3615⟩,⟨Z525,Z1418,(R u127 (R u109 Z2420 109) 127),Z3925⟩,⟨Z703,(R (R (R Z1632 u16 16) u24 24) u64 64),(R u61 Z2717 61),Z4018⟩,⟨Z952,(R Z1955 u104 104),Z3117,Z4096⟩⟩,⟨⟨(R u65 Z226 65),Z1273,Z2261,Z3684⟩,⟨Z551,Z1440,Z2488,Z3949⟩,⟨Z759,(R u98 (R u65 Z1694 65) 98),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4037⟩,⟨(R u82 Z1009 82),(R u40 Z2019 40),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z4117⟩⟩,⟨⟨Z344,(R u82 Z1328 82),(R u109 Z2309 109),Z3764⟩,⟨Z604,Z1490,Z2623,Z3972⟩,⟨Z822,Z1777,Z2947,Z4056⟩,⟨(R u82 Z1103 82),Z2106,Z3412,Z4146⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),(R u126 (R u109 Z2358 109) 126),Z3849⟩,⟨(R u109 Z654 109),(R u126 Z1530 126),Z2678,Z3993⟩,⟨(R u82 Z903 82),(R u98 Z1828 98),(R u126 Z2997 126),(R Z4074 u117 117)⟩,⟨Z1158,(R u98 Z2163 98),Z3536,Z1158⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1167,(R (R Z2195 u47 47) u59 59),Z3559⟩,⟨Z472,Z1395,(R u126 Z2367 126),Z3864⟩,⟨(R u109 Z660 109),(R u126 Z1539 126),Z2683,Z4004⟩,⟨(R u82 Z912 82),(R u109 Z1880 109),Z3015,Z4080⟩⟩,⟨⟨(R u65 Z126 65),(R Z1231 u72 72),Z2235,Z3620⟩,⟨Z532,Z1426,(R u127 Z2428 127),Z3931⟩,⟨Z724,(R (R Z1654 u95 95) u128 128),(R u126 Z2794 126),Z4023⟩,⟨Z963,Z2000,(R Z3123 u128 128),Z4103⟩⟩,⟨⟨(R u65 Z237 65),Z1285,Z2268,Z3716⟩,⟨Z558,Z1445,(R u98 (R u82 Z2577 82) 98),Z3957⟩,⟨(R Z775 u95 95),(R u98 Z1732 98),(R Z2907 u128 128),Z4043⟩,⟨Z1038,(R u40 (R u8 Z2031 8) 40),Z3318,Z4122⟩⟩,⟨⟨(R Z350 u72 72),Z1337,(R (R u109 Z2323 109) u125 125),Z3792⟩,⟨(R Z616 u68 68),(R Z1498 u125 125),Z2633,Z3977⟩,⟨(R u18 (R u1 Z833 1) 18),Z1782,(R (R Z2961 u123 123) u125 125),Z4061⟩,⟨(R u82 Z1115 82),(R u34 Z2134 34),Z3452,(R Z4153 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1177 u95 95),Z2205,Z3577⟩,⟨(R Z509 u66 66),Z1401,(R u126 Z2371 126),Z3881⟩,⟨Z671,Z1547,Z2693,Z4009⟩,⟨Z922,(R Z1901 u117 117),(R (R Z3093 u59 59) u64 64),Z4086⟩⟩,⟨⟨(R u65 Z130 65),Z1235,Z2253,Z3639⟩,⟨Z543,Z1430,Z2468,Z3936⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1659,(R u127 Z2840 127),(R Z4029 u117 117)⟩,⟨(R u18 Z972 18),(R Z2006 u104 104),(R u126 Z3220 126),Z4108⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),(R u18 Z1299 18),Z2272,Z3724⟩,⟨Z562,(R u61 Z1456 61),Z2594,Z3964⟩,⟨Z807,(R u98 Z1739 98),Z2912,Z4047⟩,⟨Z1063,(R Z2089 u45 45),Z3328,Z4137⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1366 u31 31) u59 59),(R (R u109 Z2328 109) u125 125),Z3823⟩,⟨Z620,Z1503,(R Z2644 u123 123),Z3983⟩,⟨(R u82 (R u65 Z862 65) 82),Z1792,Z2968,Z4066⟩,⟨Z1129,(R u98 Z2148 98),Z3465,(R Z4158 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1210,(R Z2219 u123 123),Z3602⟩,⟨Z519,Z1411,(R u127 Z2414 127),Z3922⟩,⟨(R (R Z692 u6 6) u16 16),(R (R (R Z1629 u16 16) u31 31) u64 64),Z2697,Z4013⟩,⟨Z949,(R u98 Z1937 98),Z3111,(R Z4093 u117 117)⟩⟩,⟨⟨(R u1 Z211 1),Z1265,Z2257,Z3670⟩,⟨Z547,Z1437,(R (R Z2485 u104 104) u128 128),Z3944⟩,⟨Z754,(R u34 (R u1 Z1669 1) 34),(R u127 Z2852 127),Z4034⟩,⟨(R u82 Z998 82),Z2010,(R (R u126 (R Z3224 u125 125) 126) u128 128),Z4112⟩⟩,⟨⟨Z341,(R u82 Z1322 82),(R u109 Z2303 109),Z3760⟩,⟨(R Z588 u16 16),Z1478,(R (R Z2619 u55 55) u59 59),Z3968⟩,⟨Z815,Z1763,Z2922,Z4052⟩,⟨(R Z1075 u117 117),(R u109 Z2097 109),Z3339,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z440 65),Z1375,(R (R Z2354 u45 45) u62 62),Z3832⟩,⟨(R u109 Z651 109),Z1527,Z2652,Z3987⟩,⟨(R u18 (R Z900 u2 2) 18),Z1796,(R u126 Z2992 126),Z4071⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 Z2158 98),Z3493,Z4163⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z1217,Z2224,Z3616⟩,⟨Z528,Z1421,(R u127 (R u109 Z2422 109) 127),Z3926⟩,⟨Z713,Z1643,(R u61 Z2718 61),Z4019⟩,⟨Z953,Z1958,(R (R Z3118 u123 123) u128 128),Z4097⟩⟩,⟨⟨(R u65 Z227 65),Z1274,Z2262,Z3686⟩,⟨Z554,Z1441,(R Z2537 u117 117),Z3950⟩,⟨Z761,(R u98 (R u65 Z1695 65) 98),Z2886,Z4038⟩,⟨(R u82 Z1011 82),(R u40 (R u8 Z2020 8) 40),(R u126 (R Z3228 u125 125) 126),Z4118⟩⟩,⟨⟨Z345,(R u82 Z1329 82),(R u109 Z2311 109),Z3784⟩,⟨Z610,(R Z1494 u95 95),Z2624,Z3973⟩,⟨(R Z824 u72 72),Z1778,Z2948,Z4057⟩,⟨(R u82 Z1107 82),(R u109 Z2109 109),Z3420,Z4147⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),(R u109 Z2359 109),Z3854⟩,⟨Z656,(R u126 Z1533 126),Z2679,Z3994⟩,⟨(R u82 Z906 82),(R u98 Z1839 98),(R u126 Z2998 126),Z4075⟩,⟨Z1159,Z2170,Z3539,Z1159⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1168,(R (R Z2196 u47 47) u59 59),Z3561⟩,⟨(R Z483 u2 2),Z1398,Z2368,Z3866⟩,⟨(R u109 Z663 109),(R u126 Z1541 126),Z2690,Z4006⟩,⟨(R u82 Z914 82),Z1882,Z3071,Z4081⟩⟩,⟨⟨(R u65 Z127 65),(R Z1232 u72 72),Z2242,Z3632⟩,⟨Z539,Z1427,Z2435,Z3933⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R (R Z1655 u95 95) u128 128),(R u126 Z2799 126),Z4025⟩,⟨Z964,Z2002,(R u63 (R u61 Z3135 61) 63),Z4105⟩⟩,⟨⟨(R u65 Z238 65),Z1286,Z2269,Z3719⟩,⟨Z559,Z1446,(R u98 (R u82 Z2583 82) 98),Z3959⟩,⟨(R Z776 u95 95),(R u98 Z1735 98),(R (R Z2909 u104 104) u128 128),Z4044⟩,⟨Z1039,Z2064,Z3319,Z4134⟩⟩,⟨⟨(R Z351 u72 72),Z1341,(R (R u109 Z2325 109) u125 125),Z3794⟩,⟨(R Z617 u68 68),(R (R Z1499 u95 95) u125 125),Z2639,Z3978⟩,⟨(R u18 (R u1 Z836 1) 18),Z1789,(R Z2963 u125 125),Z4062⟩,⟨(R u82 Z1120 82),(R u34 Z2135 34),Z3460,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1179 u95 95),Z2211,Z3578⟩,⟨(R Z510 u66 66),Z1403,(R u126 Z2374 126),Z3918⟩,⟨Z677,Z1606,Z2694,Z4010⟩,⟨Z934,Z1905,(R (R Z3094 u59 59) u64 64),Z4090⟩⟩,⟨⟨(R Z139 u68 68),Z1248,Z2254,Z3641⟩,⟨Z544,Z1432,Z2474,Z3937⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),(R u127 Z2841 127),Z4030⟩,⟨(R u18 (R u4 Z984 4) 18),(R Z2007 u104 104),(R u126 Z3221 126),(R Z4109 u117 117)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),(R u18 Z1308 18),Z2273,Z3745⟩,⟨Z563,(R u61 Z1457 61),Z2604,Z3965⟩,⟨Z809,(R u98 Z1742 98),(R u61 Z2917 61),Z4048⟩,⟨(R Z1071 u117 117),(R u109 Z2091 109),Z3333,Z4138⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1367 u31 31) u59 59),Z2329,Z3826⟩,⟨Z621,Z1512,(R Z2645 u123 123),Z3984⟩,⟨(R u82 (R u65 Z864 65) 82),Z1793,Z2969,Z4067⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u98 Z2151 98),Z3467,(R Z4159 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1212,(R Z2221 u123 123),Z3613⟩,⟨Z522,Z1412,(R u127 Z2416 127),Z3923⟩,⟨Z700,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2699,Z4014⟩,⟨Z950,(R u98 Z1938 98),Z3112,(R Z4094 u117 117)⟩⟩,⟨⟨(R u1 Z213 1),Z1267,Z2258,Z3680⟩,⟨Z548,Z1438,(R (R Z2486 u104 104) u128 128),Z3945⟩,⟨Z755,(R u98 (R u65 Z1689 65) 98),(R Z2855 u117 117),Z4035⟩,⟨(R u82 Z1000 82),(R u40 Z2013 40),(R (R u126 (R Z3225 u125 125) 126) u128 128),Z4115⟩⟩,⟨⟨Z342,(R u82 Z1323 82),(R u109 Z2306 109),Z3762⟩,⟨Z597,Z1479,(R (R Z2620 u55 55) u59 59),Z3969⟩,⟨Z816,Z1764,(R u61 Z2931 61),Z4053⟩,⟨Z1076,(R u109 Z2102 109),Z3341,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z443 65),Z1381,(R u109 Z2356 109),Z3847⟩,⟨Z652,Z1528,(R Z2670 u36 36),Z3988⟩,⟨(R u82 Z901 82),Z1798,Z2994,Z4072⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 Z2160 98),Z3495,Z4165⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1223,Z2229,Z3617⟩,⟨Z529,Z1423,(R u127 (R u109 Z2424 109) 127),Z3927⟩,⟨Z716,Z1644,(R u61 Z2720 61),Z4020⟩,⟨Z960,(R (R (R Z1984 u7 7) u47 47) u55 55),(R (R Z3119 u123 123) u128 128),Z4098⟩⟩,⟨⟨(R u65 Z231 65),Z1277,Z2265,Z3688⟩,⟨Z555,Z1442,(R Z2539 u117 117),Z3952⟩,⟨Z772,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2889,Z4039⟩,⟨(R Z1021 u68 68),(R u40 (R u8 Z2021 8) 40),(R u127 Z3260 127),(R Z4119 u117 117)⟩⟩,⟨⟨Z346,(R u82 Z1331 82),(R u109 Z2313 109),Z3787⟩,⟨(R Z612 u68 68),(R (R Z1495 u95 95) u125 125),Z2626,Z3974⟩,⟨(R Z825 u72 72),Z1779,Z2958,Z4058⟩,⟨(R u82 Z1109 82),Z2114,Z3434,Z4148⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),(R u126 (R u109 Z2361 109) 126),Z3858⟩,⟨(R u109 Z657 109),Z1534,Z2680,Z3995⟩,⟨(R u82 Z907 82),(R (R Z1850 u68 68) u104 104),(R u126 Z3003 126),Z4076⟩,⟨Z1161,Z2179,Z3540,Z1161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1171,Z2200,Z3572⟩,⟨(R Z484 u2 2),Z1399,(R u126 Z2369 126),Z3868⟩,⟨(R u109 Z664 109),(R u126 Z1542 126),Z2691,(R Z4007 u117 117)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u109 Z1887 109),Z3091,Z4082⟩⟩,⟨⟨(R u65 Z128 65),(R Z1233 u72 72),Z2250,Z3635⟩,⟨Z541,Z1428,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3934⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R (R Z1656 u95 95) u128 128),(R Z2802 u117 117),Z4027⟩,⟨Z966,Z2003,(R u63 (R u61 Z3137 61) 63),Z4106⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1296 18),Z2270,Z3721⟩,⟨Z560,Z1447,(R u98 (R u82 Z2586 82) 98),Z3962⟩,⟨Z804,(R u98 Z1736 98),(R (R Z2910 u104 104) u128 128),(R Z4045 u117 117)⟩,⟨Z1051,Z2067,Z3325,Z4135⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1363 u31 31) u59 59),(R (R u109 Z2326 109) u125 125),Z3799⟩,⟨Z618,Z1500,(R Z2641 u123 123),Z3979⟩,⟨(R u18 (R u1 Z838 1) 18),Z1790,(R (R Z2964 u123 123) u125 125),Z4063⟩,⟨(R u82 Z1121 82),(R u34 Z2137 34),Z3463,Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1180 u95 95),(R Z2217 u123 123),Z3579⟩,⟨Z512,Z1404,(R u126 Z2375 126),Z3919⟩,⟨Z678,(R (R (R Z1627 u16 16) u24 24) u31 31),Z2695,Z4011⟩,⟨Z935,(R u40 (R u34 Z1916 34) 40),(R Z3095 u59 59),Z4091⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1260,Z2255,Z3642⟩,⟨Z545,Z1433,(R (R Z2482 u104 104) u128 128),Z3938⟩,⟨Z751,(R u34 (R u1 Z1666 1) 34),(R u127 Z2849 127),Z4031⟩,⟨(R u18 Z985 18),(R Z2008 u104 104),(R u126 Z3222 126),Z4110⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R u82 Z1316 82),Z2274,Z3756⟩,⟨Z564,(R u61 Z1466 61),(R (R Z2615 u55 55) u59 59),Z3966⟩,⟨Z810,(R u98 (R Z1745 u66 66) 98),(R u61 Z2918 61),Z4050⟩,⟨(R Z1072 u117 117),Z2093,Z3335,Z4139⟩⟩,⟨⟨(R u65 Z434 65),Z1369,Z2342,Z3829⟩,⟨Z647,Z1514,(R Z2646 u123 123),Z3985⟩,⟨(R u82 (R u65 Z866 65) 82),Z1794,Z2981,Z4068⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 Z2154 98),Z3488,(R Z4160 u117 117)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1213,(R Z2222 u123 123),Z3614⟩,⟨Z524,Z1413,(R u127 Z2418 127),Z3924⟩,⟨Z701,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R u61 Z2709 61),Z4017⟩,⟨Z951,(R u98 Z1948 98),Z3113,Z4095⟩⟩,⟨⟨(R u65 Z221 65),Z1268,Z2259,Z3683⟩,⟨Z550,Z1439,(R (R Z2487 u104 104) u128 128),Z3946⟩,⟨Z757,(R u98 (R u65 Z1692 65) 98),Z2859,Z4036⟩,⟨(R u82 Z1007 82),(R u40 Z2014 40),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z4116⟩⟩,⟨⟨Z343,(R u82 Z1325 82),(R u109 Z2307 109),Z3763⟩,⟨Z598,Z1481,Z2621,Z3970⟩,⟨Z819,(R Z1769 u36 36),Z2946,Z4054⟩,⟨(R u18 Z1081 18),(R u109 Z2103 109),Z3352,Z4145⟩⟩,⟨⟨(R u65 Z446 65),(R Z1388 u95 95),(R u109 Z2357 109),Z3848⟩,⟨(R u109 Z653 109),Z1529,(R Z2671 u36 36),Z3992⟩,⟨(R u82 Z902 82),(R u98 Z1827 98),Z2995,Z4073⟩,⟨Z1156,(R u98 Z2161 98),Z3496,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1226,Z2230,Z3618⟩,⟨Z530,Z1424,(R u127 Z2425 127),Z3928⟩,⟨Z721,Z1646,Z2753,Z4021⟩,⟨Z961,Z1996,(R (R Z3120 u123 123) u128 128),Z4099⟩⟩,⟨⟨(R u65 Z232 65),Z1280,Z2266,Z3697⟩,⟨Z556,Z1443,(R u34 (R u18 Z2557 18) 34),Z3955⟩,⟨(R Z773 u95 95),(R u98 Z1730 98),Z2898,Z4041⟩,⟨Z1023,(R u40 Z2025 40),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4120⟩⟩,⟨⟨(R Z348 u72 72),(R u82 Z1332 82),(R u109 Z2315 109),Z3789⟩,⟨(R Z613 u68 68),(R (R Z1496 u95 95) u125 125),Z2627,Z3975⟩,⟨(R Z827 u72 72),Z1780,(R (R Z2959 u123 123) u125 125),Z4059⟩,⟨(R u82 Z1113 82),(R u34 Z2122 34),Z3437,Z4149⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),(R u126 (R u109 Z2363 109) 126),Z3860⟩,⟨Z658,(R u126 Z1535 126),Z2681,Z3996⟩,⟨(R u82 Z909 82),Z1852,(R u126 Z3004 126),Z4077⟩,⟨Z1162,(R (R Z2191 u47 47) u59 59),Z3542,Z1162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
