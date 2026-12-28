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
private def s2082594 : Store4 := (node (node (node (node (node (lf 90119) (lf 1548349) (lf 139104597410012) (lf 90119)) (node (lf 119307817394325) (lf 15638143177) (lf 3375473) (lf 119307817394325)) (node (lf 15637881001) (lf 1663131) (lf 16107044899) (lf 15637881001)) (node (lf 12416622771) (lf 139104396091597) (lf 16241279054) (lf 12416622771))) (node (node (lf 13355835527) (lf 139101174472885) (lf 3440927) (lf 13355835527)) (node (lf 8117414155484147122316) (lf 647245) (lf 102264782405656) (lf 8117414155484147122316)) (node (lf 11879686315) (lf 16309346531) (lf 13087719478) (lf 11879686315)) (node (lf 101167352135846) (lf 134706483716275) (lf 16912449632) (lf 101167352135846))) (node (node (lf 9597698182) (lf 106115557171361) (lf 3473719) (lf 9597698182)) (node (lf 1384611) (lf 14832804051) (lf 13087506460) (lf 1384611)) (node (lf 96768768655502) (lf 127558852821158) (lf 133053390143546) (lf 96768768655502)) (node (lf 101717107974297) (lf 139104933028053) (lf 138554706460786) (lf 101717107974297))) (node (node (lf 1237015) (lf 1745091) (lf 3457359) (lf 1237015)) (node (lf 127005875314855) (lf 66526426882073) (lf 15435874334) (lf 127005875314855)) (node (lf 102816619602099) (lf 15906660555) (lf 1597526) (lf 102816619602099)) (node (lf 9150418326558640242840) (lf 136905574121656) (lf 9150418326558640242840) (lf 9150418326558640242840)))) (node (node (node (lf 1335431) (lf 35738221912093) (lf 3162371) (lf 1335431)) (node (lf 1269787) (lf 1679563) (lf 3342709) (lf 1269787)) (node (lf 96218878664843) (lf 68725987057749) (lf 16644333688) (lf 96218878664843)) (node (lf 12685090997) (lf 202317723697256) (lf 1876054) (lf 12685090997))) (node (node (lf 145138219417606) (lf 139100905971869) (lf 3178789) (lf 145138219417606)) (node (lf 19193389082) (lf 7584096333) (lf 10201251864) (lf 19193389082)) (node (lf 12685025453) (lf 1876195) (lf 15369420854) (lf 12685025453)) (node (lf 1515577) (lf 134156727894194) (lf 16242221170) (lf 1515577))) (node (node (lf 3422724115) (lf 106115490054304) (lf 3350935) (lf 3422724115)) (node (lf 1876137) (lf 16443449557) (lf 126454307012636) (lf 1876137)) (node (lf 106114751783081) (lf 66528037642343) (lf 12885540928) (lf 106114751783081)) (node (lf 136902151184567) (lf 9150688575524852891828) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 47830836371475) (lf 1745101) (lf 3490135) (lf 47830836371475)) (node (lf 127005338427527) (lf 136903761928345) (lf 16912449566) (lf 127005338427527)) (node (lf 133603213615283) (lf 15839543498) (lf 15436636262) (lf 133603213615283)) (node (lf 4094124059) (lf 1024115) (lf 4094124059) (lf 4094124059)))) (node (node (node (lf 1597579) (lf 106115557187741) (lf 3449251) (lf 1597579)) (node (lf 32437673615371) (lf 15906480331) (lf 3539321) (lf 32437673615371)) (node (lf 11611234443) (lf 68725987057693) (lf 13087653934) (lf 11611234443)) (node (lf 1396146674501828646) (lf 16175169712) (lf 16643981398) (lf 1396146674501828646))) (node (node (lf 10403045515) (lf 9298023808193998979228) (lf 3162407) (lf 10403045515)) (node (lf 12886220956) (lf 16309199059) (lf 131951596797976) (lf 12886220956)) (node (lf 166029410254886) (lf 1892455) (lf 105565599039546) (lf 166029410254886)) (node (lf 66524816023607) (lf 68727597867123) (lf 131956831289446) (lf 66524816023607))) (node (node (lf 12013723795) (lf 680003) (lf 3506497) (lf 12013723795)) (node (lf 1026919682631073954) (lf 16443416725) (lf 12214255646) (lf 1026919682631073954)) (node (lf 132504104607913) (lf 136904835915977) (lf 15369502784) (lf 132504104607913)) (node (lf 106115288703129) (lf 1693419988130267224) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 100615582834823) (lf 1630279) (lf 3375457) (lf 100615582834823)) (node (lf 8486322021408760414342) (lf 1810643) (lf 12885426211) (lf 8486322021408760414342)) (node (lf 133602945163411) (lf 15168258218) (lf 16644595832) (lf 133602945163411)) (node (lf 103916399648923) (lf 8389566557) (lf 103916399648923) (lf 103916399648923)))) (node (node (node (lf 319495) (lf 103916399599773) (lf 3383707) (lf 319495)) (node (lf 12550627467) (lf 1062970472097464460) (lf 85772107743256) (lf 12550627467)) (node (lf 12550758539) (lf 14832738461) (lf 131953073193006) (lf 12550758539)) (node (lf 101717107957927) (lf 7852679251) (lf 15435874400) (lf 101717107957927))) (node (node (lf 13624500363) (lf 175926223011896) (lf 3522863) (lf 13624500363)) (node (lf 1400995) (lf 6241820755) (lf 10469228572) (lf 1400995)) (node (lf 166029410254886) (lf 1612345298024710182) (lf 12483035194) (lf 166029410254886)) (node (lf 66524816023593) (lf 136905641320629) (lf 133057014022256) (lf 66524816023593))) (node (node (lf 86321931657363) (lf 1859779) (lf 3195205) (lf 86321931657363)) (node (lf 100617059377319) (lf 1777753) (lf 639006) (lf 100617059377319)) (node (lf 1080969475564880040) (lf 136904835670185) (lf 136352327729216) (lf 1080969475564880040)) (node (lf 136902151184553) (lf 1693419987324829752) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 10330573028832560988180) (lf 109964519030918) (lf 3514795) (lf 10330573028832560988180)) (node (lf 12416524455) (lf 14832787611) (lf 1335374) (lf 12416524455)) (node (lf 8929061900174174208146) (lf 16175177901) (lf 827470) (lf 8929061900174174208146)) (node (lf 103366643826858) (lf 139104664527069) (lf 103366643826858) (lf 103366643826858))))) (node (node (node (node (lf 9518817198302440800262) (lf 35738222026781) (lf 139104597409980) (lf 9518817198302440800262)) (node (lf 828750302635278484) (lf 127557845983430) (lf 3457393) (lf 828750302635278484)) (node (lf 1044936280432255142) (lf 14161633435) (lf 16107462768) (lf 1044936280432255142)) (node (lf 12685058227) (lf 139104396091565) (lf 16643981390) (lf 12685058227))) (node (node (lf 11208417415) (lf 106115557073053) (lf 3473695) (lf 11208417415)) (node (lf 157232243359766) (lf 7584096335) (lf 105563317338136) (lf 157232243359766)) (node (lf 12684992683) (lf 8929260084949279064226) (lf 12214452278) (lf 12684992683)) (node (lf 101167352135830) (lf 134706483585203) (lf 15436914790) (lf 101167352135830))) (node (node (lf 11678113930) (lf 106115557105825) (lf 3506487) (lf 11678113930)) (node (lf 1417379) (lf 16443416787) (lf 10469621788) (lf 1417379)) (node (lf 96218677297294) (lf 127558852591782) (lf 136351925076026) (lf 96218677297294)) (node (lf 136901614297269) (lf 139104933028021) (lf 138555109113976) (lf 136901614297269))) (node (node (lf 30238650343447) (lf 1679561) (lf 3490127) (lf 30238650343447)) (node (lf 127004935774343) (lf 66526963769369) (lf 16107044894) (lf 127004935774343)) (node (lf 100617462112403) (lf 15906660523) (lf 786499) (lf 100617462112403)) (node (lf 9150449853405299277976) (lf 136905573990584) (lf 9150449853405299277976) (lf 9150449853405299277976)))) (node (node (node (lf 1597575) (lf 68723839311901) (lf 3195139) (lf 1597575)) (node (lf 17044376608787) (lf 1663115) (lf 3375481) (lf 17044376608787)) (node (lf 11745468587) (lf 53332555767837) (lf 16912449571) (lf 11745468587)) (node (lf 16443187381) (lf 132507057856689) (lf 15435874390) (lf 16443187381))) (node (node (lf 9597722763) (lf 139100905906333) (lf 3195173) (lf 9597722763)) (node (lf 19193389078) (lf 794701) (lf 10201333784) (lf 19193389078)) (node (lf 15906250925) (lf 1908965) (lf 126456051843126) (lf 15906250925)) (node (lf 35737953558581) (lf 134156727763122) (lf 16644874360) (lf 35737953558581))) (node (node (lf 5570256915) (lf 106115489988768) (lf 3375425) (lf 5570256915)) (node (lf 1482925) (lf 14564368533) (lf 131951865233436) (lf 1482925)) (node (lf 132503030849705) (lf 136905372803303) (lf 12885606464) (lf 132503030849705)) (node (lf 101717107875993) (lf 9298262528114529304756) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 47830836371463) (lf 1876173) (lf 3539287) (lf 47830836371463)) (node (lf 127005875298439) (lf 119311240331416) (lf 11678277678) (lf 127005875298439)) (node (lf 133602810945683) (lf 15839543466) (lf 16107724912) (lf 133602810945683)) (node (lf 3959840795) (lf 1024059) (lf 3959840795) (lf 3959840795)))) (node (node (node (lf 1335443) (lf 139101174472891) (lf 3482023) (lf 1335443)) (node (lf 102814874558603) (lf 13758980237) (lf 3187075) (lf 102814874558603)) (node (lf 102816082649227) (lf 16980353237) (lf 11677581358) (lf 102816082649227)) (node (lf 1396146674501828630) (lf 16175136944) (lf 16912449622) (lf 1396146674501828630))) (node (node (lf 11476787339) (lf 1581121) (lf 3359023) (lf 11476787339)) (node (lf 319523) (lf 16309182611) (lf 133051108442136) (lf 319523)) (node (lf 166029410254886) (lf 57731273252903) (lf 13087752250) (lf 166029410254886)) (node (lf 66524279136281) (lf 112434676543674628493180980) (lf 133056342933606) (lf 66524279136281))) (node (node (lf 14161207443) (lf 1630403) (lf 3522881) (lf 14161207443)) (node (lf 1368103) (lf 1540279456911474710) (lf 12482723870) (lf 1368103)) (node (lf 864788446912544936) (lf 136904835915945) (lf 126456722931776) (lf 864788446912544936)) (node (lf 136902151184565) (lf 1693419988130267192) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 83573018345606) (lf 56630687948871) (lf 3440993) (lf 83573018345606)) (node (lf 3825541159) (lf 1810635) (lf 12886237248) (lf 3825541159)) (node (lf 133603213598867) (lf 1941613) (lf 16913031292) (lf 133603213598867)) (node (lf 103916399583387) (lf 8389566525) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 4765048839) (lf 139100906021037) (lf 3211529) (lf 4765048839)) (node (lf 103914654638235) (lf 5302214727) (lf 10200793112) (lf 103914654638235)) (node (lf 6862972516324592599178) (lf 16980353181) (lf 133052584837166) (lf 6862972516324592599178)) (node (lf 101717107957911) (lf 7852679219) (lf 16107044960) (lf 101717107957911))) (node (node (lf 7453250302387237781643) (lf 21475369020) (lf 3326259) (lf 7453250302387237781643)) (node (lf 1466531) (lf 6241820693) (lf 10940022812) (lf 1466531)) (node (lf 97318524510375) (lf 128108608643239) (lf 15369453626) (lf 97318524510375)) (node (lf 66524816023577) (lf 139104664576213) (lf 136355548954736) (lf 66524816023577))) (node (node (lf 99516339658901) (lf 1459221260487196738) (lf 3293509) (lf 99516339658901)) (node (lf 96218610196615) (lf 53332287348821) (lf 704542) (lf 96218610196615)) (node (lf 1080969475564863656) (lf 9150666052579048063144) (lf 138551351017536) (lf 1080969475564863656)) (node (lf 136902151184537) (lf 136905641238745) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 101715631349911) (lf 126457193447558) (lf 3539297) (lf 101715631349911)) (node (lf 15637749927) (lf 14832722075) (lf 1335382) (lf 15637749927)) (node (lf 7852171315) (lf 16980484301) (lf 1876046) (lf 7852171315)) (node (lf 103366643826842) (lf 139104664527037) (lf 103366643826842) (lf 103366643826842))))) (node (node (node (node (lf 1138823) (lf 68723839311931) (lf 139104597278908) (lf 1138823)) (node (lf 972878684850667668) (lf 1663051) (lf 3482023) (lf 972878684850667668)) (node (lf 1400875) (lf 120960373571738) (lf 16241279011) (lf 1400875)) (node (lf 12148170901) (lf 139104127393965) (lf 16912449614) (lf 12148170901))) (node (node (lf 13355901063) (lf 139101174472877) (lf 3490079) (lf 13355901063)) (node (lf 157232243359766) (lf 794703) (lf 13087473688) (lf 157232243359766)) (node (lf 11611234445) (lf 860261) (lf 12214517814) (lf 11611234445)) (node (lf 101167352037526) (lf 133605898215603) (lf 16108003440) (lf 101167352037526))) (node (node (lf 11678113926) (lf 106115288670369) (lf 3522871) (lf 11678113926)) (node (lf 1417385) (lf 14295916693) (lf 10469687324) (lf 1417385)) (node (lf 106114751783085) (lf 127008761233574) (lf 138550948364346) (lf 106114751783085)) (node (lf 106115288719529) (lf 139104664330421) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 47830836387863) (lf 1745097) (lf 3359063) (lf 47830836387863)) (node (lf 100617059360903) (lf 12691900407449987481624) (lf 16241279006) (lf 100617059360903)) (node (lf 133602945179827) (lf 15906463915) (lf 1597536) (lf 133602945179827)) (node (lf 1531963) (lf 136904768684216) (lf 1531963) (lf 1531963)))) (node (node (node (lf 1204363) (lf 106115557187765) (lf 3326211) (lf 1204363)) (node (lf 17044376608779) (lf 761933) (lf 3424633) (lf 17044376608779)) (node (lf 102815948431499) (lf 68725987057741) (lf 16912769148) (lf 102815948431499)) (node (lf 16443220149) (lf 16175169768) (lf 16107044950) (lf 16443220149))) (node (node (lf 11476770955) (lf 7084401006900703232156) (lf 3309861) (lf 11476770955)) (node (lf 106113677893785) (lf 925793) (lf 15369175064) (lf 106113677893785)) (node (lf 15906349229) (lf 1941733) (lf 131953610063926) (lf 15906349229)) (node (lf 35737953558569) (lf 133605831098546) (lf 16912449637) (lf 35737953558569))) (node (node (lf 12013707411) (lf 106115221553312) (lf 3440961) (lf 12013707411)) (node (lf 1876141) (lf 16443482325) (lf 1335326) (lf 1876141)) (node (lf 132504104607919) (lf 132506789404873) (lf 12885688384) (lf 132504104607919)) (node (lf 136901614297257) (lf 9298276040562678857908) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 47832447049751) (lf 1876181) (lf 3211609) (lf 47832447049751)) (node (lf 6715398561535624495238) (lf 136354006204568) (lf 12215148598) (lf 6715398561535624495238)) (node (lf 102816619585683) (lf 15839346858) (lf 16241279043) (lf 102816619585683)) (node (lf 3959775259) (lf 942139) (lf 3959775259) (lf 3959775259)))) (node (node (node (lf 1597587) (lf 103916399665309) (lf 3514795) (lf 1597587)) (node (lf 12550643867) (lf 15906611405) (lf 3219847) (lf 12550643867)) (node (lf 12550791339) (lf 14832803997) (lf 11677728814) (lf 12550791339)) (node (lf 1396146674501730326) (lf 132506990739632) (lf 827488) (lf 1396146674501730326))) (node (node (lf 13624270987) (lf 175926223011896) (lf 3457327) (lf 13624270987)) (node (lf 417827) (lf 1089987672217763986) (lf 136349643374616) (lf 417827)) (node (lf 20267261994) (lf 1612345848116297766) (lf 12482887738) (lf 20267261994)) (node (lf 35737953542169) (lf 139104933028083) (lf 136354877866086) (lf 35737953542169))) (node (node (lf 12013756563) (lf 1663171) (lf 3547567) (lf 12013756563)) (node (lf 56628540203047) (lf 1540279456911376406) (lf 12885426206) (lf 56628540203047)) (node (lf 1080961229026328744) (lf 136905372803273) (lf 131954281152576) (lf 1080961229026328744)) (node (lf 136901614280857) (lf 1693419988130136120) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 100065692762246) (lf 47834057990151) (lf 3473761) (lf 100065692762246)) (node (lf 466985) (lf 1810587) (lf 1597603) (lf 466985)) (node (lf 6863008549520194945170) (lf 16980517101) (lf 704590) (lf 6863008549520194945170)) (node (lf 102816351084699) (lf 8389369917) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 10134610055) (lf 139100906021021) (lf 3522841) (lf 10134610055)) (node (lf 121506840682651) (lf 183623744045126) (lf 10939990040) (lf 121506840682651)) (node (lf 1417261) (lf 193520556802136) (lf 102266795671606) (lf 1417261)) (node (lf 101717107859607) (lf 64329148424243) (lf 16241279072) (lf 101717107859607))) (node (node (lf 95118293049483) (lf 21475369016) (lf 3359031) (lf 95118293049483)) (node (lf 1859747) (lf 7852433429) (lf 100066027552796) (lf 1859747)) (node (lf 96768768688294) (lf 128108608413863) (lf 126456320278586) (lf 96768768688294)) (node (lf 94300641405253634983526424) (lf 139104664576181) (lf 138554572243056) (lf 94300641405253634983526424))) (node (node (lf 117108525703317) (lf 1646787) (lf 3342661) (lf 117108525703317)) (node (lf 127005338443943) (lf 66526963769431) (lf 786462) (lf 127005338443943)) (node (lf 1466419) (lf 8855486620552901755048) (lf 639043) (lf 1466419)) (node (lf 136901614182553) (lf 136905641238713) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 119307817394327) (lf 14564270279) (lf 3359079) (lf 119307817394327)) (node (lf 12416589993) (lf 1728715) (lf 1335392) (lf 12416589993)) (node (lf 4094107701) (lf 16980484269) (lf 15435874382) (lf 4094107701)) (node (lf 103366643761306) (lf 139104664395965) (lf 103366643761306) (lf 103366643761306))))) (node (node (node (node (lf 1204359) (lf 35738221977629) (lf 139104060407996) (lf 1204359)) (node (lf 972878685320454294) (lf 1486229663507824650) (lf 3309941) (lf 972878685320454294)) (node (lf 102816082665643) (lf 1810525) (lf 16241680498) (lf 102816082665643)) (node (lf 16443154611) (lf 9298240007367613317292) (lf 786518) (lf 16443154611))) (node (node (lf 13356032135) (lf 139101174472861) (lf 3522847) (lf 13356032135)) (node (lf 157232243359766) (lf 925775) (lf 10201186328) (lf 157232243359766)) (node (lf 15906218155) (lf 958565) (lf 12214599734) (lf 15906218155)) (node (lf 100617260679318) (lf 134156727894226) (lf 16241279077) (lf 100617260679318))) (node (node (lf 1812111379) (lf 106115490054320) (lf 3211577) (lf 1812111379)) (node (lf 1482921) (lf 14832836821) (lf 10469769244) (lf 1482921)) (node (lf 132503030849709) (lf 1908841) (lf 13087801408) (lf 132503030849709)) (node (lf 106115288719513) (lf 9298276040563618513076) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 47832447000599) (lf 1876169) (lf 3424599) (lf 47832447000599)) (node (lf 127005875364007) (lf 136903762026649) (lf 16643981342) (lf 127005875364007)) (node (lf 102816485367955) (lf 15235375275) (lf 1876163) (lf 102816485367955)) (node (lf 4094124075) (lf 1121530463204868280) (lf 4094124075) (lf 4094124075)))) (node (node (node (lf 1335435) (lf 106115557187757) (lf 3350935) (lf 1335435)) (node (lf 32437673631771) (lf 14832738507) (lf 3449251) (lf 32437673631771)) (node (lf 12550774955) (lf 53332555702301) (lf 105564793733166) (lf 12550774955)) (node (lf 1499191) (lf 132506990739632) (lf 16241279062) (lf 1499191))) (node (node (lf 13624254603) (lf 9298010295745849426076) (lf 3326245) (lf 13624254603)) (node (lf 10805805208) (lf 1728595) (lf 126454038577176) (lf 10805805208)) (node (lf 1433647) (lf 2007269) (lf 136351656640566) (lf 1433647)) (node (lf 35737953558553) (lf 2007157) (lf 16913309820) (lf 35737953558553))) (node (node (lf 10403111059) (lf 614467) (lf 3473729) (lf 10403111059)) (node (lf 1876149) (lf 14832803989) (lf 11677319198) (lf 1876149)) (node (lf 132504104607917) (lf 132506789404841) (lf 12885729344) (lf 132504104607917)) (node (lf 136901614297241) (lf 2039929) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 100615582834835) (lf 1026937276964864194) (lf 3318163) (lf 100615582834835)) (node (lf 8486285992611741450374) (lf 136354006106264) (lf 12483584058) (lf 8486285992611741450374)) (node (lf 133603213631667) (lf 129757540335786) (lf 16241942642) (lf 133603213631667)) (node (lf 103916399648939) (lf 2072701) (lf 103916399648939) (lf 103916399648939)))) (node (node (node (lf 873787397950750854) (lf 139100906021045) (lf 3547567) (lf 873787397950750854)) (node (lf 12550627475) (lf 15906480269) (lf 3383707) (lf 12550627475)) (node (lf 11745452171) (lf 16980353229) (lf 15369355310) (lf 11745452171)) (node (lf 1396146124410372118) (lf 1990771) (lf 1876064) (lf 1396146124410372118))) (node (node (lf 11476885643) (lf 175926223011896) (lf 3506479) (lf 11476885643)) (node (lf 1368227) (lf 5973385299) (lf 138548666662936) (lf 1368227)) (node (lf 20267261990) (lf 1612345848116068390) (lf 12482953274) (lf 20267261990)) (node (lf 35737953443865) (lf 136905641320661) (lf 138553901154406) (lf 35737953443865))) (node (node (lf 14161436819) (lf 1728707) (lf 3178821) (lf 14161436819)) (node (lf 88859811120682653817520134) (lf 1540278906820018198) (lf 1597470) (lf 88859811120682653817520134)) (node (lf 1080969475564880044) (lf 136905372803241) (lf 133053792796736) (lf 1080969475564880044)) (node (lf 106115288604825) (lf 13872496542763149099064) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 1253401) (lf 127007083520135) (lf 3490145) (lf 1253401)) (node (lf 11879653543) (lf 14832787659) (lf 639011) (lf 11879653543)) (node (lf 8929043885775664726162) (lf 16175177933) (lf 786510) (lf 8929043885775664726162)) (node (lf 846779546229620890) (lf 68727329235005) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 11208351879) (lf 106115557138589) (lf 3359007) (lf 11208351879)) (node (lf 121508719763613) (lf 7583948877) (lf 100065759117336) (lf 121508719763613)) (node (lf 4094009387) (lf 1859683) (lf 105565330604086) (lf 4094009387)) (node (lf 100617327796375) (lf 7718199347) (lf 16643981408) (lf 100617327796375))) (node (node (lf 112161729912970) (lf 106115557171377) (lf 3424567) (lf 112161729912970)) (node (lf 10773348927599370633250) (lf 14564368595) (lf 102265050841116) (lf 10773348927599370633250)) (node (lf 96768768688270) (lf 127558852821190) (lf 131953878499386) (lf 96768768688270)) (node (lf 106115288719541) (lf 134706483601589) (lf 136355683172466) (lf 106115288719541))) (node (node (lf 954862087519248530) (lf 1679555) (lf 3342667) (lf 954862087519248530)) (node (lf 100616656707719) (lf 53332287348761) (lf 1875998) (lf 100616656707719)) (node (lf 92487031319405306755432466) (lf 9150666052578913616040) (lf 1597518) (lf 92487031319405306755432466)) (node (lf 7084382990303170461848) (lf 136905574121688) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 101715631349909) (lf 15638012103) (lf 3424615) (lf 101715631349909)) (node (lf 15637815465) (lf 1728667) (lf 15436374118) (lf 15637815465)) (node (lf 7852204085) (lf 15906480301) (lf 16107044942) (lf 7852204085)) (node (lf 102816283967642) (lf 139104127525053) (lf 102816283967642) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x107a23ec49708f9 0x171e22585c5892e 0xd242cf45c9814e 0x125c22545cb8b32) (w 0x173e2e3823a8b9b 0x8f4229c41708a5 0x8f420a84508ba3 0x2240fd45d3884a)) (q (w 0x175e247848c8bab 0x8f41e985d9889a 0x1776190833e8bb7 0x122a2efc4970865) (w 0x11ca2f0c0ab0b8a 0x123624685e3891e 0x2ac2f2c5c508e1 0x17a624b848a8bcf))) (q (q (w 0x8f22f5c2ad09c5 0x173421945ed889a 0x17be09c823d0b9b 0xda22f4c5e90879) (w 0xd7a2f8c25504b2 0x105c21345f381f6 0x17d608a8142884f 0x2242fbc10503f9)) (q (w 0x107c21980a9026a 0x3940d2441f8832 0x177c240443380e2 0x17ee04481fc8bf3) (w 0x108a2fec16f03f1 0x134a2ffc435090a 0x14fa300c4cf022a 0xab42aa4603855a)))) (q (q (q (w 0x16c4070852c8c0b 0x2ec0b980168c0f 0x182e10282368c13 0xdb2306c18b0799) (w 0x2a2307c13f006a 0x8042ea46118bfe 0x184e03180aa8bab 0x100a30ac18102e9)) (q (w 0xe3230bc123024e 0xed41d5461986ea 0x8ec2e380aa8c37 0x18760e880d08b8f) (w 0x15862b084fb002d 0x114423bc47908ed 0x118624284608c3f 0x118a242c1510499))) (q (q (w 0x10fa231c43708f2 0x8742d044118822 0x15cc00b443f8a72 0x13cc00b44798a1a) (w 0x159400b44f38a8e 0x13bc00b44fd89fa 0x75c30e44ef8a66 0x10d620984348a8f)) (q (w 0xf5230ec4970879 0x187422546218bb2 0x1162312c1950c47 0x116612d846d092a) (w 0x654236c4150885 0x123c2334627884a 0xb54315c4210c53 0x119624b84648c5b))))) (q (q (q (q (w 0x104421044978916 0x109423681968c5f 0x148427680168c63 0x105e20b843889db) (w 0x69a21cc1450495 0xc5c137463381ce 0x149416e852e8c6b 0x105421246378a4e)) (q (w 0x109607d80d0882b 0x149c2a681b10b3d 0x111c24a842a8c73 0x14342a3442b817e) (w 0x111e10782130b5e 0x29231dc14501a1 0x13ec068463d8c5a 0x2ec0fc44fb8b12))) (q (q (w 0xcbc20145898172 0x16242a3863f865a 0x16bc28680d08a8f 0x7440eb85470a1b) (w 0x2fc207842e8a8f 0x10be1da83e2881f 0x18ea2c4c09903f9 0x4840fc463b8292)) (q (w 0x1092320c20f048e 0xf8c1f2832f0772 0xcbc1d44425816e 0x191610981fa8c87) (w 0x7ec323c03703f1 0x192e30f823a8c93 0x193628a811309f9 0xdb2327c1150279)))) (q (q (q (w 0x5341234651822a 0x19561da83a88ca7 0x28a32bc32106d5 0xed41ef40a38c5e) (w 0x16341a5858a8cb3 0x19760a7824a8cb7 0x2ec0d0465f844a 0x60c0d04661816e)) (q (w 0x199631680aa8cc7 0x198407386630c75 0x198607381428c77 0xfac272816f09a5) (w 0xd12331c4e907d2 0x2aa333c25304b2 0x10ac0de46698ba6 0x13ac2888016837b))) (q (q (w 0x157c27c80168857 0x13e60c2805e89d7 0x1446194832f074d 0x19ae09b85ff0155) (w 0xf82077c0b701dd 0x68a336c32b065e 0xe4a337c06f02da 0x104c24146718502)) (q (w 0x48c096836c8ce7 0x19de1a383928ceb 0x19e606280cb03c1 0x7ea2fcc5f90711) (w 0x102233dc1810312 0xd1c1e944098926 0x4d42e6823a87a7 0x106421e81928cfb)))))) (q (q (q (q (q (w 0x10f60a683928833 0x17a60ca85e907b1 0x19fe0d781b10969 0xf522fbc2010bed) (w 0xca419146818366 0xa9c2cd4323817a 0x1a160d8823c8d07 0xf62343c2ad0afd)) (q (w 0xdd41b546898692 0x120c209844e8d17 0xebc10084048827 0x120e1ba8400889f) (w 0x18d2346c1b109a9 0x1a1c2bb46358626 0x1a462fc81348d1f 0x64a311c6230325))) (q (q (w 0x4a409f40a38146 0xb0c15a46938246 0x1a5e0e282468d2b 0x101a34cc34d0719) (w 0xec42c2469b859a 0x1a7e10984048d3b 0x1562350c39309c5 0x123c23f46a38366)) (q (w 0x123e2fc813688ff 0x55a2fcc2e107a9 0xf920abc159018a 0x4041ae4159868e) (w 0x4d2352c3df07c6 0x3e407746a7886a 0x127400b46a98346 0x624125449d894a)))) (q (q (q (w 0x102422b46ab849a 0xf32204c25b0006 0x5a22bc3fd031a 0x3f40f040c18182) (w 0x7fa356c24b0492 0x83c0fe46af82de 0x1ace16484008d63 0x9e235ac35907bd)) (q (w 0x192c18e46b784fa 0x1ae60b781a68c97 0xc7235dc2cd074d 0x4041f146bd85be) (w 0x18ac16946bf87be 0x19405346c1814e 0x1b160b783ac8d87 0xe9a0b1c1630345))) (q (q (w 0x18bc05546c78642 0x82c11c46c98326 0x61c1d183c88d97 0x188631082388747) (w 0x922366c34b0725 0x6ec11e46cf815a 0x61c0c681f88da3 0x1b5604780a68da7)) (q (w 0x1b0c03282df0c59 0x1b661bd83688daf 0x145236dc16f0751 0xa2c1b846dd8546) (w 0x64c23684688dbf 0x11b610081fc88d3 0xc72317c62f0325 0x119e16a84670bc6))))) (q (q (q (q (w 0x178e169862b0155 0x1aba370c06d0c79 0xd3c1a046e38232 0x96a373c0e10dcb) (w 0xa94289445d88ba 0x37c0e581a48dd3 0x1bb610886ce8dd7 0x1b92374c6e90a29)) (q (w 0x38e068838701c6 0x1822372c31f06e1 0x115422246ef8232 0x1b7636e8512888b) (w 0x3ba378c151048d 0x3be0d081a30046 0x29a28cc6dd0a31 0xac413746dd80da))) (q (q (w 0x1bd607e81a48de7 0xd4c1a080f907c9 0xd4c07083408def 0xee40b283a88df3) (w 0xd0401382788df7 0x17cc1a246fd867e 0xd2c1ef45f3867e 0x1c061da84008dff)) (q (w 0xeaa381c0fb06b9 0x96a382c3b902ca 0x61c1e6425b88b6 0x100222dc3a7075a) (w 0x8440fd43138626 0x7bc091811a8e0f 0x1c2e144826e8e13 0x7fa386c34b0719)))) (q (q (q (w 0x6bc11e470f8112 0x68c01181a08e23 0x1c560e483e28e27 0x13e2191c2590645) (w 0x2ec0bc404d809a 0x3b605b80ec82f3 0xf2a1e4c32f0791 0x94c13d43cb865e)) (q (w 0x9e6129827884f7 0x46a0bbc0bb02ed 0x95c15a411b8172 0x3c605b80f0856b) (w 0x5d21e3c32f078d 0xcbc30641758176 0xf3619783cc89f3 0xd721adc32b06b5))) (q (q (w 0xcac1af435d8656 0xe1e196838686bf 0x1a52306c0bb0c29 0x94c35b461584ae) (w 0xe8e19783a28d2b 0x1c2222bc2cd08ad 0xc9c1d946b78176 0x93e12782868767)) (q (w 0x35a05ac0b502bd 0x1c437540b38166 0x57e223854681af 0x38a143c23f0c75) (w 0x103400140e38012 0xe2058002881b 0x2fa205c429017d 0x115420e40bf885a))))))) (q (q (q (q (q (q (w 0x10a62498430883b 0x96a001c4950005 0x112421d425b88de 0x1036224840c885b) (w 0x5a05bc0b7002d 0x2e400b40bd817a 0x2ee05d80168173 0x5a061c0c3002d)) (q (w 0x13fc00b4431899a 0x112628380168877 0x5a22ac503002d 0x142400b446f8976) (w 0x2600480d0802f 0x342007c00f01a1 0x13d406840138026 0xe8e16183a281a3))) (q (q (w 0x2f222bc32f08ad 0x159c06840bd84b2 0x10c626b843081a3 0x112221dc5690875) (w 0x15ac22a44498ade 0x11be260846e88ab 0x38a00bc571002d 0xa241b440e3865a)) (q (w 0x125633983888927 0x12ee00780090175 0xb4a260c0630d91 0x2aa24bc3d5092e) (w 0xb0435d44cd80ca 0xea416183ac8583 0x13d603686c88587 0x2ac03580690819)))) (q (q (q (w 0x10362e280a880d3 0x17641ec44ff8896 0x140e1c68347047a 0x3c00980090855) (w 0x142615783aa8a0f 0x151e1f0833b0341 0x19a22b3c213080d 0x194360456f80da)) (q (w 0x125e03384968bb3 0xe1a31dc3790721 0x2da35dc371024e 0x6cc24b46c1803e) (w 0xb8403285e2892f 0x8e422783d48dd7 0x11ac23284530916 0x1c26139863c889f))) (q (q (w 0xe760c9839d07a9 0x1b462e2844b0da1 0x55238bc08f0151 0x1c6612682490252) (w 0x101a38dc3c10801 0x6341e4471d831a 0x141a38fc401080e 0xb1c35945078a2e)) (q (w 0x1ace1a6833e8a2f 0x116a390c27f0719 0xc841b447238642 0xf640bf83b28e4b) (w 0xef41d4417f87a2 0x124e1bb84928e4f 0x8e4394c61f0639 0x26414583048e57))))) (q (q (q (q (w 0x3ac13b83448e5b 0xd1413f83408e5f 0x1cce2f3831c8e63 0x192a39ac06d0155) (w 0xc4418e464b8406 0x1ce60c181768e6f 0x186239dc1ff03fa 0xdcc1c4473d8502)) (q (w 0xda408783868e7f 0x43c0fe474186e2 0x1c7a3a2c20f0e87 0x5bc0d043818702) (w 0xc6418a826e8e3f 0x1d1e0e48246862b 0xd0419f802701d9 0x1d2e0d4823c8e93))) (q (q (w 0x1bf23a6c2730539 0x9ba3a7c33f04fa 0xf923a8c2e905ce 0x70c1f0475383b6) (w 0xa2436c47558786 0xdf410d84068db3 0xf0c10b84048eaf 0x7f402a81768eb3)) (q (w 0x70c1f1475b83f2 0x8540b081fa8ebb 0x1d860c683ca8ebf 0x8ae1be822b080d) (w 0xd4c3b1c1cd07c9 0xe3c07e83e48ecb 0x1a523b3c37506ae 0xee43ae4695804a)))) (q (q (q (w 0x1da637b87488ebb 0x1c023b5c2b30759 0x4b4202476d8c6a 0xc742e8847a8edf) (w 0x1dc60b781fa8ba3 0x1dce1dc81690755 0x91a3bac3830805 0x3fc1ae4777841e)) (q (w 0x1dee093811a8ef3 0x1a9613283c10d49 0x9ba3bec37d0805 0x1a238dc6350e36) (w 0x932034c0a9011a 0x123418e477f815e 0x1e0e10981f88f03 0xe9a3c2c0990dc5))) (q (q (w 0x145c13747878562 0x121a28bc3750e7a 0xa042f9448784b6 0x9a41c0473d867e) (w 0xd4c0ee83e48703 0x19436880aa8f13 0x1e2e1e183e28da3 0xfa3c6c2c90795)) (q (w 0xc842f942938526 0x1e3e15285228be7 0x44c0fe47918a4e 0x1e5608281348f27) (w 0x7fa3cbc1bb0a5d 0xc841b84799822a 0xb8c0dd872a8f37 0x1e762e780a88e57)))))) (q (q (q (q (q (w 0x1e7e0fe818303fd 0x14a4009800f09d9 0x1e8604a81fc89db 0xe9a276c00909d9) (w 0xc843d1c2c9057e 0x8a611484048f4b 0xd023d3c0650cc9 0x5a40fc47a981ba)) (q (w 0xbb413282ee8f57 0x5fe243817e85db 0x922177c52909d9 0x1aea243c21f03a2) (w 0x9ba276c7250642 0x1e943a785298502 0xee41d446bb8642 0x37409e47a582d2))) (q (q (w 0x83c10682ee8f5b 0x7f402a81f88f5f 0x7440eb82ee8f63 0x14e40b7859c8f67) (w 0x13723dac3eb07d2 0x4da3dbc4e3055a 0x61c0bb47b981a6 0xd1c06985e88f77)) (q (w 0xe422f4c33f068a 0x189411e47bd828e 0x1efe02880ba8c4b 0x15da312c1af0c49) (w 0x1f0e2cd87c1854e 0x69221ec34b0879 0x2dc0a147c581ce 0x3ec07647c78172)))) (q (q (q (w 0xe1a076c33f068a 0x1dec1b447c9852a 0x19b42d5477b86e2 0x17362e681328f97) (w 0xd121fec3fd0ec1 0x16623b0c01f0042 0xeac2ce47cd81aa 0x1f461a583408f9f)) (q (w 0xf823e9c3550719 0x5d430680cf0a52 0xdbc0f781748a53 0x1004201828f0306) (w 0x7bc1b747d586f6 0x1f5e200840305ee 0xdc40f782f10809 0xa041f0860d05fa))) (q (q (w 0x15c3ea825704de 0x1e8c1da83a9074e 0xcb43eb81748fab 0xe9c02b87d5019e) (w 0x100a3eac3b50752 0xcac25d837d0436 0x1afc1ef860d0302 0x95c02b87d507c6)) (q (w 0x1f561da83a9074e 0xa461b5829106e1 0x1f5e2a682a30a91 0x1f662bf82a50b35) (w 0xda41b986e90d22 0x41408a8289068e 0xcac12b87a304de 0xa041ae80c702ea))))) (q (q (q (q (w 0x1a461d483a700ae 0x9ba3e6c7cd0a4d 0x95c3d182810522 0x171a3edc32b074e) (w 0x9cc3d347dd80da 0x16c4258858d0fbf 0x1b416947e189c6 0x1a4634887da8fc7)) (q (w 0xdba3edc20b098d 0x77425d837f021e 0x98c135828905d6 0xa8c2bd47e58302) (w 0xa8c29347e78b2e 0xbf43a047e98a5a 0x1e8c12b87d50fca 0x15c34883e10c1a))) (q (q (w 0x148a348c3a9074e 0x125423a47e58fd2 0x136404784c288eb 0x23c26547e98a6a) (w 0x131a3f5c53f09c6 0xa8c29c84dd011e 0x16823f6c7e90fd6 0x1fc629c87ef87d6)) (q (w 0x161426184750e6d 0x18ac36e44758546 0x11d432d84e30fc6 0x1f941a387ed0fe2) (w 0x60c0b481850142 0xa5c1bf83530976 0x13b43a7832d06e6 0xbf417f82f10e4a)))) (q (q (q (w 0xabc12b87d50662 0xb641d483a700ae 0x3f41f044758d22 0x12ec13783590ce2) (w 0xdc43d2810f065a 0x124c17e852906d2 0x15c12b87a308ea 0xdaa23ac3a9074e)) (q (w 0x1f5c2aa452986f2 0xdc417e83a68c57 0x60425d860d021e 0xf7c19586bf07c6) (w 0xe9c12b805708ea 0x1d342d844758752 0xa8c2ba460d8afe 0x13d426e465b8b1a))) (q (q (w 0x3c00484488d23 0x51400447a38b52 0x51425d47d78292 0x2427747e58292) (w 0x4f2277c53b001e 0x3c00480b9016e 0xa8c2d247ed81a2 0x4f401886c08fe7)) (q (w 0xa9429a46c1827e 0x13be00984ee8feb 0x1b023fbc0d10171 0x4c3f647f98f62) (w 0x1fe63fc81fc8fdb 0x137c3f687fb820e 0x3c21847fd89ae 0x137c00984df0012)))))))) (q (q (q (q (q (q (q (w 0x100c16683c88fff 0x13ca401c4071003 0x1544004800f0026 0x39403881a6900b) (w 0xea416184f8900f 0x2026152854889f3 0x1e041ea480b8a9a 0x7fc09181fa8f03)) (q (w 0x203e3988278901b 0x152a408c3210689 0xd02409c55304e6 0x6240fc48158642) (w 0x3f407c813c902f 0xdf440087569033 0x5dc0fc48018436 0x207610d875a9037))) (q (q (w 0x10021e4c69b0791 0x42c0a1469b8ede 0x207e15685a48edf 0x1602410c2a50b09) (w 0xa9c2dd4823854a 0x209e1c187bc904b 0x7f2414c37d06d5 0x205a415c1070d26)) (q (w 0xf241e348178302 0xf261528686878f 0x1672343c375071d 0xf24341482d9046) (w 0xf741ca482f8d1e 0x20ce15184a69063 0x160241ac2a50b05 0xab42dd469d8d3a)))) (q (q (q (w 0x20e61da8402906f 0x20ee25582a5094d 0x15d241ec11506e1 0x45440c483f854a) (w 0x1d8407481409083 0x7401181409087 0x211e09387fe908b 0x684422c8450f7d)) (q (w 0x51c3ff4849834a 0x43c269484b8296 0x32c3fe484d87d6 0x1ff6096812b018a) (w 0xf841f182810e05 0x99438183e4909f 0xb2642783cb0592 0x634369803703f5))) (q (q (w 0x4ac09e4703830e 0x8743d04851824e 0x214e10982468f43 0x124c0b482c304dd) (w 0xfa41f584e509a6 0x120a42ac4df09ae 0x13a438ec3750e3a 0xd541ca485590aa)) (q (w 0xf0c10b840290af 0x216e1aa863490b3 0x214a42ec2a509b1 0xd5c1c9485f83b2) (w 0x218e1ab861890c3 0x100a432c6350809 0x1bdc3ff486786ea 0xd0407f814090d3))))) (q (q (q (q (w 0x46c06e880e90d7 0x21b601c83210ffe 0x42c3a4827f04f1 0x5ac0b8886d018a) (w 0x5d2436c321000e 0xe9c1df83bb0cc6 0x9dc144826f0562 0x137c26b886d0862)) (q (w 0x1eda436c0390642 0x9dc3ff86fd069e 0x21b40b48609021e 0x21b601c832109ae) (w 0x1c2c13b82b30861 0xe443683ad0586 0x21b619084df09ae 0x21be159828b0861))) (q (q (w 0xa1414e8463026d 0xdf43ff80dd099e 0xe9c1d6845b030e 0x9dc39880d310de) (w 0x136413884df04ca 0x118e190886d06d6 0xd7a438c00704f1 0x38c37e80c50a52)) (q (w 0xefc1dd88710862 0xdac14582b1074e 0x21b4148846304de 0x118e19084d709be) (w 0xe9c1df83bb01c5 0x138a071c2690562 0x38c1378493054e 0x136426f84d704f2)))) (q (q (q (w 0x118c1b88725024e 0xa9c35040e38642 0x1a861f584e8854f 0x1d240b283a9077a) (w 0x134c15380f70ffe 0x49c26c81170232 0x9fc23183710e4a 0x9fe19080e30e62)) (q (w 0x116c02a83f90609 0x15615983a7075a 0x10c224bc2e1092d 0x99413b827f00aa) (w 0x137c231872501c6 0x49c43440558642 0x9dc437872506e2 0x1541dc832104fa))) (q (q (w 0x1c941a9884681c7 0x9bc38586fd0522 0xc8426f84d701c6 0x38e02a83b9076e) (w 0x9c06e86ef0235 0x135c3ff83530682 0x10c213fc0550642 0xd043a4802702e2)) (q (w 0x940d2817488c7 0xcf41ee8279000e 0x314087810b08c6 0x135c137829104fe) (w 0x1541dc83b709be 0x134a13cc321075a 0x9e413b860907d6 0xc8426b80e3075a)))))) (q (q (q (q (q (w 0x59423a40e389d2 0x1dea13cc3210752 0xc841d3876f05fa 0x9fc0b7847484ff) (w 0x1bf41a982790ffe 0x10c413b8761004e 0x38c1d383a900ae 0x9e02a832109ae)) (q (w 0x1ffc1be86170cad 0x1f541d481650df2 0x1b7a071c321076a 0x15407180270222) (w 0x59437c87ff0642 0x1ffa13bc32100aa 0xd4437b87690ffa 0xdac148826f04fa))) (q (q (w 0xedc1dc81750dde 0x1419084df09ae 0x1540718027001a 0xc8413b847504ee) (w 0x3dc153427780aa 0x9e626c81270ffe 0x9c002886f06e1 0x9dc1d6805501c6)) (q (w 0x9e4392427d8642 0x1ffc1a983410072 0x38c013827d0222 0x15413b83a90772) (w 0xd3413740278642 0x98c276405586ee 0x9de1de805506be 0x5941d482c30772)))) (q (q (q (w 0x44439280ed0ffe 0x135c0028039022e 0xc841a280fb09be 0x10c213cc0270bba) (w 0xea408d805701d2 0x9f61dc87a5074e 0x5a421880e90235 0x9fe1d383a900ae)) (q (w 0x9f413f83bf04ed 0x135c09383650ffe 0xc841a280fb09be 0x9de13c80270bba) (w 0x1c9408d830303f5 0xefc22d818d04ee 0x9fc0c383bd09be 0xd1413c80cb04fa))) (q (q (w 0x180213ec321004e 0x13a413e812f07d6 0xd14065827f077a 0x9e613c80270642) (w 0x1ffc09083910f6d 0xd1407d827704f2 0x9de01385dd0642 0x6cc0c884950881)) (q (w 0x3b401180850936 0x13441a280d3025e 0x133c074886e81db 0x5940c0818501da) (w 0xef41d383a902ba 0x139c271873d0ffe 0x137c071837506fa 0x17741a280fb068e))))) (q (q (q (q (w 0xdac1b98371004e 0x5d2071c32104ee 0x3b606580e70ffa 0x34c2ee8347091d) (w 0xdac1b98027068a 0x3b4267832104ee 0xd7c13283cd0752 0x9c2ee834501f6)) (q (w 0xa441c380cb09c6 0xc8413b836b01c6 0x9bc1db878681c7 0x137c26b80e306a2) (w 0x9dc14880270bba 0xb0442a40e38642 0xd3429480550ffe 0x3ec26f84d701c6))) (q (q (w 0xdac01385dd068a 0xb0a071c32104ee 0x14a402a87ff02d6 0xd1407d84df09ae) (w 0x9dc1b580270bba 0x17ca02ac0e30642 0x9ba076c265076e 0xdf4076845b06a2)) (q (w 0x15c0b583a70ffe 0xd1407d84df09ae 0xa441b580270bba 0x154071832104ee) (w 0x1ffc1be83cc81c7 0x32c1de838681db 0xb0c137835101da 0xa4402a80e30752)))) (q (q (q (w 0xd1407d827706d6 0x135c19080270bba 0x1a84269402789be 0x38e106822100ab) (w 0x3b624e82e1002d 0xf920b5c12d0721 0xb8425541758392 0xb7c2cf418585ba)) (q (w 0x12a20c8c185096a 0x93213bc58705c6 0x164213cc149038a 0x167a0c8c19104ee) (w 0xb7c2ce427d906a 0x894123427f8966 0xcc09e42a7828a 0x68402881788067))) (q (q (w 0x45c3074179834a 0xce01981408583 0xbf60a8814f0ffd 0xf7a013c02709c9) (w 0xcbc136832b05d6 0x44c3df430384ce 0x1b4a19ec1fb03fa 0x9a4175434d822a)) (q (w 0xb341fe437784c6 0xbe0178292876f 0x121a149c1c70f65 0x61413b43bf815a) (w 0x9de1dd8312830b 0x2002189c0130975 0x144422d43dd8196 0x9b613686a487fb))))))) (q (q (q (q (q (q (w 0x112220c66d109d 0xc4a021c043000a 0x8341e6404581a2 0x14ec27743138426) (w 0xb0c1e683a888b7 0x118e33c8246879b 0xcac09687ed0a0d 0x91a243c3930722)) (q (w 0x130a247c1bf0442 0x6fc1234495854a 0x5427944b58fda 0x9cc19b44bb8022) (w 0x7140df8506899f 0xcac196838e89db 0x161413985b6871f 0x144600e81a489df))) (q (q (w 0x30a2dbc0e70881 0x5940b888050212 0x16dc0d241098976 0x16de01b86c08977) (w 0xd7e1a0873106bd 0xdac1b480390235 0x17ce11f84028073 0xa461b58291070d)) (q (w 0x3c300c0130f8d 0x5140a480d10fae 0x3c00980168c13 0xd12307c5ab0012) (w 0xe0c1c84679901e 0x1a96085813c8d43 0x1be6097820d090d 0x1c2e107820d0fd9)))) (q (q (q (w 0x1372398c04f03f5 0x54434b473d90ba 0x1d261ba83908d2f 0x1dd227cc16f09f1) (w 0x7e21e3c383078e 0x4c05e4769824e 0x1dd61948009001e 0x2da3c3c1610089)) (q (w 0x5143bb47b38026 0xf9e1a383e68f6f 0x1fe23e3c149048d 0x97c3a047fd822a) (w 0x1e1a12fc25904aa 0x1d060ff81fd0432 0x7de10a816103ed 0x5bc38f80230345))) (q (q (w 0x37c3c381a29003 0xa9426e480f8046 0x43c2fe83dc908f 0x2bc124484f841e) (w 0x144600f851090ab 0xae01a802b0531 0xa660b781610795 0x7da1e5c0e50285)) (q (w 0x13c0ff41f78126 0x21b60b681a310d3 0x21be148812b06d5 0x1e1a438c0e70341) (w 0x21ce0d181a501c2 0xcd243ac0e10cf1 0x25c36043358692 0x21e613984d890ef))))) (q (q (q (q (w 0xf9243dc3e9004d 0x1dd243ec3e10f1a 0x1dd243fc8171032 0x7ea440c1c3039a) (w 0x4c24e4883842e 0x12b400484ad001e 0x72c06c81a4893b 0x4c00480b8895b)) (q (w 0x62407c80d1110b 0xf32443c1a70346 0x2427548898eea 0x222e2bd8013001e) (w 0x22362be80d50a45 0x223e201838b07c1 0x22460d28071015d 0x1a2a447c88f048d))) (q (q (w 0x3c00488938172 0xf0c3ba80d10026 0x53c378888f065e 0xfb422d46f1848e) (w 0x11432a87a30426 0xf3c3e580130eea 0x223e3788221044a 0x2256195832d0719)) (q (w 0xd5c1f083fb0729 0xe5644781510de2 0x224a378c3b507c1 0x74c0ec80d10eea) (w 0x46c345488f872a 0x74c0ec877503ca 0x100a08dc12f072a 0x46c29d88938426)))) (q (q (q (w 0x74c4478009065e 0x46e1ba839503b2 0xcbc19585f30d0d 0x7641ba811b001e) (w 0x1a1a08dc39503a6 0x46c009832b047e 0x100c1ca81d303b2 0xdd408d8013065e)) (q (w 0x46e1ca81d903a6 0x53429dc38f0fd9 0x7640e9811b0a0e 0x18c254411b872a) (w 0x20c420144a980da 0x46c112814f072a 0x2427e411b86ea 0x14da2f9c00f0026))) (q (q (w 0x20c625084d300ca 0x12a424f80650a49 0x14962cb85f28953 0x3c00980090875) (w 0x4c3d1443b8b46 0x17ce11d854c8b47 0x20a2447c1690e4d 0x43c2fe4829821e)) (q (w 0xa5e14b8386912f 0xfb42d083bd0b39 0x2da44cc53907d6 0x8c0c687030e62) (w 0x61c0c581a10346 0x226e2b288990047 0x226244ec6a70845 0x10d409a810503f2)))))) (q (q (q (q (q (w 0x161c03680ab0846 0x149c28a818709ba 0x167244cc18d1136 0x227e2d0889b87d2) (w 0x228626e806d0b0d 0xf7a216c42d0911 0x4f2244c32f0656 0xff2451c1f90332)) (q (w 0xff612c825704c2 0x1c42452c16f0755 0x2142311c1af0c46 0xc2412d48a781ce) (w 0x22ae08a87a09153 0xc26186830908b9 0x692454c30d1151 0x5e2075c0eb00e2))) (q (q (w 0x4642c448ad872e 0x22be082867c8b13 0x13123b0c7610cf1 0x34c09848b18622) (w 0xace15983aa8263 0x1312459c34b07c1 0xde43de44c5811e 0x15d4152858686f3)) (q (w 0x60c0c086528f7b 0xf4e1d783d2916b 0x1e721ffc3ff0721 0xeaa45bc08f0406) (w 0x172411a48b985e2 0x17140f580a6846b 0x22ee1f6858e8b93 0x9ba45ec3b50809)))) (q (q (q (w 0x19c61c88671052a 0x22fe29b83eb0b25 0x1f52460c1d30491 0xd4443248c38642) (w 0x231e25484da918b 0x19e2338c2c70ce1 0x1ee40d248c98642 0x232e05580610f73)) (q (w 0x2336090812b06d9 0x112c03085df0f71 0x171a3dcc23b0b8e 0xcc42248cf80c2) (w 0x211607387c50342 0xb2622081870591 0x23460c581890805 0x1c6a424c0331091))) (q (q (w 0xa043bc48d38926 0xf8a3bcc42f0de2 0x1d541e1835d0502 0x235607f86188eab) (w 0x1c9e19081650e4d 0x68246bc1290e91 0x1daa46cc1830312 0x3640bc417182e2)) (q (w 0x236e0d882388ed7 0x1cd246ec2dd1069 0x1882221c443082a 0xfdc1ea462187e2) (w 0x4d21fbc48b0472 0x21722fbc23b0bee 0x237e22585c50e6a 0x1e3c46f86851011))))) (q (q (q (q (w 0x109c39a48df906a 0x694082813091c3 0x804044806103fa 0x109c11d80a90156) (w 0xf42098c453082e 0x238e1c9834707e2 0x3943a0811309d5 0x15ec2af884901b2)) (q (w 0x239604a866f054a 0x124418e88e30791 0x2394374813108f6 0x238e41a880910ba) (w 0x239600580e51091 0x222a471c8e31041 0x51c0a5811303ee 0xab4152857f09d6))) (q (q (w 0x1d020fbc4330cde 0x16020a9c1530242 0x3dc38f84eb87d2 0xa9404a857b02a6) (w 0x7de41088e303ee 0x2c4471c8df11ba 0x23a6152888a91cf 0x11dc1ea83f10639)) (q (w 0x8f422684510bae 0x86445148eb8352 0x69a476c7ed020e 0x4c004800f016e) (w 0x16f2477c78701a2 0x23b40a388f1855a 0x54c1c948ed8b5e 0xab404483470b7a)))) (q (q (q (w 0x17142eb80a907b2 0x23b411e844b089a 0x23ac2d784e911de 0x16be05881a905ba) (w 0x1d04475c1250141 0x171405480890e83 0x183c10c823d0896 0x6a42d785ab09ce)) (q (w 0x8643a048ed8162 0x154440280950e83 0xc72476c0b111da 0x1ec47648dd91ba) (w 0x237c0e081cb00fe 0x48c11848e791ce 0x4e2476c1fb03fe 0x4142ffc0ab0bfe))) (q (q (w 0x7fc069806111e7 0x7f247ac1a10346 0x23e609688f7824e 0x1cd247dc67b11d9) (w 0x8e447ec44b0b8a 0x57426e81fb0402 0x174c36e46918d22 0x149c31c86910112)) (q (w 0x19aa2e9c54d09ba 0x684326806101a6 0x72c06b866f0346 0x7ec10a82190a4a) (w 0x13743da869183fe 0x240627f823c91ff 0x16842e9809511fd 0x19322e9c0b111ce))))))))) (q (q (q (q (q (q (q (q (w 0x68c038864d91ea 0x16843da866f03fe 0x7043da88ec91cf 0x13f2473c5a111ce) (w 0x19bc0d180710132 0x240e2d087b511ff 0x24162e787350f1d 0xc12483c1fb0402)) (q (w 0xf8c01782e7056a 0x5a40c381670142 0xbe065821500b6 0xb641f283570791) (w 0x1cd42e28471063a 0x227439a405b8f1e 0x16c087804485cf 0x241410083f503fa))) (q (q (w 0x174c483866d005e 0x1b72017c85d012a 0x1062317c06d0c5e 0x8e4177844b00da) (w 0xfa20cc2010432 0x494016804504d6 0x57420c81fd0142 0x8e447e82ee824b)) (q (w 0x4940fd82010432 0x23ac0fe4125812a 0x4943ff8219012a 0x6a40ea81dd00fe) (w 0x171a017c5d3005e 0xbc410407f8402 0x3ec3a08786805f 0xf8403e8081034a)))) (q (q (q (w 0x2060e7866d07c6 0x49606b87410011 0xb60fe802d0141 0x1e1c07d88cf0349) (w 0x2ec01682010432 0x98402e83e5024a 0x58404082990f1a 0x73c337866d02de)) (q (w 0x3ec00787f6805b 0x86403e807107ca 0x7ec0d181a1042a 0x19b404a802d03fe) (w 0xbc2e981cf0cde 0x1ffc07d83e4805b 0x68410a821900fa 0x25433181fb0346))) (q (q (w 0x174c01781cf005a 0xdb40968230805b 0x2274055402f83f2 0x41408a86e900bb) (w 0x13d2040c20103fa 0xd641f2412582ba 0xb601680b08463 0x2022130c1a909e9)) (q (w 0x2042e3402d805a 0x228426e80b1012a 0x20601685270a9a 0x68c049807109f9) (w 0x1374058866f0d22 0x73c01685a10f6a 0xd02016c5d30102 0x11ea040c8b30742))))) (q (q (q (q (w 0xc44410409391c2 0xe8646e826b892a 0xe84049c0930f1d 0x174e0a888608833) (w 0xf241a582a50af9 0x1a4618e82d90ea6 0x1a443a0c3110929 0x1044238819701aa)) (q (w 0x1b439a84210b8a 0x1123c6c15d0f1e 0xb6445a875306ae 0x24c3a0831d0792) (w 0x1f2c3c686e90f6e 0x24e41081db079e 0xcdc36982731115 0x4e41a38357020a))) (q (q (w 0xb6406a875307c6 0x11c418e86910792 0x108c2e2847f086a 0x1e3c0ed87350842) (w 0x121a19bc1db0c82 0x194c3a9820d06ae 0xc741e482d9029a 0x454387448783b6)) (q (w 0x121c23d84270152 0x9ac19bc3370dd2 0x24e42e80ad0126 0x2b4049841910b9) (w 0x1ddc09086b08127 0x1066381800e84d7 0x20840b783e91045 0xb4348c093090f)))) (q (q (q (w 0x11e41f484488da7 0x1c5421280fb0832 0x190403e80710ea6 0x19b436981a30342) (w 0xb404981c70cde 0x1842f383a08833 0x106424384498346 0xb404981c7015a)) (q (w 0xd2c04044198e7a 0x11e63f2864e8103 0x3542cc80810d05 0x5cc23c80d30a2a) (w 0x34c2b2859702d2 0x7bc09e40819136 0x65a23cc14d0ca6 0x1cd421084110102))) (q (q (w 0x149c03685a10aee 0xe9a040c15d09ba 0xabc042872305a2 0x9416a82d705b2) (w 0xc8433c834504e2 0x1f0423c859a85a3 0x11e606980d50dd2 0x166444d859705a1)) (q (w 0x18a40cb80d308f2 0x20439a84210822 0x1374293806d0b42 0x13740ae826102ba) (w 0xd4c29240818a4e 0x98619087a50682 0xce414281050dc9 0x354139874d0272)))))) (q (q (q (q (q (w 0x10941ed874e8273 0x1594190826108ea 0xadc22c82e484c3 0x9cc15082d505ae) (w 0x1664130859c8543 0x108431482a107d2 0x1dc1e785770e6a 0x1b42d085630b2a)) (q (w 0xc12130c6410a4e 0xabc08a814d10ee 0xb5c374859b050a 0x9cc09c87c1053a) (w 0x4e62bb806d0aca 0xb0c17f831303f5 0x166419083ad0752 0x11fc21a84610272))) (q (q (w 0x1cd421084230c52 0x149c2d082611136 0xb420c808109ba 0x7e408785248273) (w 0x4e40eb824103a2 0x4e601684190102 0x7fa142c7b50b41 0x68c03888ff0c9a)) (q (w 0x4e414281c70cde 0xb6016841909ba 0x16e336805b0089 0xfa402d81691045) (w 0x7f44108307021e 0xb4058809f013a 0x1d44118405b91be 0xc6418a81690012)))) (q (q (q (w 0xfa442684e50dde 0x2c404f809d03fa 0xb426f84d709d2 0x6c42e8413980b6) (w 0x4e4118c4e705ba 0xc1c02d84d509a2 0x2740fd405b805a 0xa860588139813e)) (q (w 0xbba02dc02d00b6 0x2740fe8125021e 0x6a401680b1013e 0x49602d81dd03aa) (w 0x49409c82f511d9 0x49602d802d03aa 0x13d428f86370ba1 0x5740d4802d060e))) (q (q (w 0x23ea092c05b024a 0x8c209cc13905ea 0x7f442687ff03ba 0x13a4183809f013a) (w 0x49426880b109aa 0xb402d81390302 0x496166829880b7 0x69407d810f0f0d)) (q (w 0x1f2c1f183e100fa 0x16c09283cf039e 0xb404e809f03fa 0x4e61f485be824b) (w 0x1ec0b085af02de 0x16c09288e30396 0x8c408788048463 0x27404f81fd02c2))))) (q (q (q (q (w 0x49447181cb005a 0x16bc2e1423180b6 0x1ec0e582310ab6 0x16c0b0812511c6) (w 0x16e01682a10162 0x16a03dc3e909c9 0xedc1f141258d22 0x1f439e8449084a)) (q (w 0x4940d181a103f6 0x24c0e382f504d6 0x16e016805b015a 0x41408a82e70a29) (w 0x137404f809d03fa 0x24e058802d00b6 0x168404987b50a4d 0x24e01682a100b6))) (q (q (w 0x1f3a040c2850101 0x1684130845707d2 0xbd40fd84dd05e2 0x19bc06b864c813f) (w 0x83c1208525013e 0x2040ff81fb041a 0x16c26e809305ea 0xa04175402d805a)) (q (w 0xf8c1f082c700b7 0x19fc3cb849e8103 0x19fc35184a28127 0x12a4033849a813f) (w 0x8c60878528824b 0x2212120c0650bcd 0xf8a130c0d1001e 0xfa150c3c303aa)))) (q (q (q (w 0x3402c80a106f6 0x22f42038177024e 0x16608282e6807f 0xade10d82170a49) (w 0x4c2161c4130711 0x23ba098c4530e96 0x1da2163c1cb0382 0x8c20142cd8436)) (q (w 0xb1c0d142d1842e 0xebc1838780858f 0x15ba172c403080e 0x1e540fc42e78c72) (w 0x1d6401f81fa85df 0x1e8418d821d012a 0xbd40fd403f8162 0x16a42d14313880e))) (q (q (w 0x1dd4130836a862b 0xf6e10d87428633 0x23da01fc03f0059 0xe441e444138436) (w 0x7fc10088ae8833 0xba431a444983f6 0xc12150c7590542 0x101c1d1836586ca)) (q (w 0x87404a840503f6 0x16ea1d1c7a10636 0xe8c05844578546 0xfe016803f08b3) (w 0x22f4203861506c9 0xc6c10e8095080a 0xa2c1b6421d8f42 0x11e605b81a088eb))))))) (q (q (q (q (q (q (w 0x2c2243c009001e 0x73c337802d043a 0x104c401403f807e 0x18fc0fd804502de) (w 0x1c4c05e83708163 0x26418081f303e2 0x21cc19186de8827 0xfc22c449f8b2e)) (q (w 0x9840ff403f805a 0xfa42c74459808a 0x8f420f844a8a2b 0xc3c185845c883f) (w 0xfe01f87bc861f 0xb1a22ec1a9083d 0x79c35342c78f0e 0x1cd42e381e78846))) (q (q (w 0x6f22cac52700da 0x4dc103820901e6 0x10dc228823b047a 0x168e0708178837b) (w 0x19f422581ed0819 0x184399440d8476 0x34c20781a5061e 0x81c10481a90372)) (q (w 0x6e611d823d026e 0x79e0f381e90151 0x1ba43fa81e9881a 0xf422d7c03f081b) (w 0x4d2192c327064a 0x7a429c43278c22 0xfe01f86e90b5e 0x202c01f84dd10ba)))) (q (q (q (w 0x34c0d481a4807f 0x173a0f4c137047a 0x112c0f442038406 0x7a621185c5086a) (w 0x7f22d7c34b07c9 0x108c10084350f2a 0x148c03687350b8e 0x23d40b784ea8b9f)) (q (w 0x73c337821d0b0a 0x19da275c6e9012a 0x72c2bf83d902a6 0xb740fb82ad0352) (w 0x124427585830746 0x15ec04a85cf0262 0xc720a9c6e90aea 0xaac187825b05b6))) (q (q (w 0x8240d6840f017e 0x171c3348471040e 0x148c39a806d0b8a 0x157427b85790986) (w 0xa20fbc1530aea 0x1ac001841b01ea 0x2ac20f808b011a 0x1ee420a82010152)) (q (w 0x112c0dc4003837a 0x1a421185c5086a 0xa646e82dd061e 0x1dc1e781cf0005) (w 0x13dc2ae8575031e 0x160a001c6e90af2 0x4c423d80030052 0x157427b85790986))))) (q (q (q (q (w 0x1ba40a981f70aea 0x7e416682608007 0x964129833e8053 0x1ae1fa862080d3) (w 0x1de47c810f06d5 0x21c04182cb0099 0x3c3c38882809b 0xe15280028107)) (q (w 0x21e10b821b08b1 0x136038804d0e25 0x22e29a83eb0b09 0xf92046c3ed0b01) (w 0x3ec0bc40f586ae 0x121a098c3e5085e 0x2ec23c4153808a 0x6f62ee857c8373))) (q (q (w 0xe4a001c0030819 0x23e43c341f7869e 0xa8c2dc42078722 0x19f40f680a88413) (w 0x10d417741e983d2 0x1cd4364842302ba 0x8741d141ed80da 0x149c3da816d0b42)) (q (w 0x1ba40fd81fd00b2 0x149a02cc0950b0e 0x72c47a421d8fba 0x854292821d0f6a) (w 0x164100843f0432 0xc0f28587012a 0x22f440d40598dd2 0x4d417a8097020a)))) (q (q (q (w 0x15942cb82a10bee 0x854342859e842b 0x112c21184350dd2 0xc29387350b8a) (w 0x168410585f2842b 0x1cd42e2844b042a 0x82e00184c70a4e 0x13410ac58909f9)) (q (w 0xfc105845d0cde 0x87201fc6e90006 0x704017404d8402 0xc040f881f31206) (w 0x233c24f402f91ce 0x104c47a81ef02de 0x72c06b866f09fa 0x134017821b056e))) (q (q (w 0x1ba402c803f0402 0x7a2017c0030b0e 0x21d201fc1e7119e 0xfc2ca404d8642) (w 0x1ba42c3802f0a72 0xa641f140038006 0x40407c8340805f 0x166001885c807f)) (q (w 0xf8a07ac1dd01e9 0x133a0f3c1d50772 0x6c42c141e981aa 0x4c237420b8a46) (w 0x115210ec00f0012 0x96e00780090026 0xa861b581230071 0x96400882550ef5)))))) (q (q (q (q (q (w 0x16400184dc8557 0x16621b81368007 0x65a001c0031015 0xee41f042cb82ba) (w 0xb2e16581f8859b 0xa8416dc2f3080d 0xc040ff42ef86d2 0xcfe1f68530861f)) (q (w 0x9821a0c3eb0a61 0x8843ba434f8242 0x104e0a8840d844a 0x1dd220dc249049a) (w 0x75c0e8840d0cba 0x884307441b8836 0xa4189441f844a 0x6341d440298c7e))) (q (q (w 0x5ac123443f8306 0x114444416b829e 0x1176016883e88b3 0x54e068801302a5) (w 0x2b4263871709b9 0xa8619682a088df 0x106e1ba841b05dd 0x11e622d83eb0a19)) (q (w 0x106c243c2a50115 0xc20d87f10006 0x106c3e183c90837 0xef434c83228837) (w 0x100c24fc7750c6a 0x90c0a8814f080e 0xbbc19482ab0e92 0xfac41044cf86ea)))) (q (q (q (w 0x106c267848689d7 0x1fba2c4c3c90006 0x16243e18539099e 0x170220dc0030836) (w 0x1502267c3ed07d6 0x1506267854507d2 0x161c3a4845d0499 0x11763a4824d005a)) (q (w 0x116400983e90f45 0x75c0ed820f088e 0x18ec27d444783a2 0x744223824b005a) (w 0xe3c3a4845d03ae 0x14341888336888f 0x11429284fb043a 0x19b4376820d0e7a))) (q (q (w 0x8760a8814f0236 0xcde124802d0f79 0x876223811b043a 0x18fc18c81870625) (w 0x53c10983750806 0xc20d844702a2 0x1cd42f283a08627 0x1cf43d7852509f6)) (q (w 0x8741898337041a 0x111c0a8814f0dda 0x13ea10ec0030836 0x8fc14987ff03da) (w 0x53c10e81a903a2 0xc374844702a2 0xbba0e8c82f0836 0x54a0f6c375081a))))) (q (q (q (q (w 0x11210ec38f0c76 0x87409487750542 0x21ec274421d8306 0x3bc03080d30cd6) (w 0x874149c1a30342 0x74437481c703da 0xcb40a9421d8006 0x894110840d05de)) (q (w 0x1c4c03780b68627 0x1efa19bc1a30342 0xf22206c1a51122 0x87610e87c3043a) (w 0x101c2018329093d 0x53c155837505de 0x1ba414982ef848e 0xc0e881c7043a))) (q (q (w 0xe8426785368527 0x1dd41c5816502ea 0x4d4082837108ea 0x10d4238828b029e) (w 0x217405584230b8a 0x1034030807d0fe2 0x124a0bac1c7034a 0x22cc38a87510646)) (q (w 0x131429b438b838e 0x61c0b2838a888f 0xe2e0e3866d008a 0x11dc05483a1088d) (w 0x1fc442e8059082a 0xa4c0ba80d30716 0x1b3c155814f05de 0x71c10e8249048e)))) (q (q (q (w 0x166374800303a2 0x10541e4846f0a71 0x10340698137086e 0x233423a8255066e) (w 0x1640aa81210256 0x87412486cf048e 0xc0e881c70dd2 0xdac0f780ee80b3)) (q (w 0x99c195832d0dfa 0x83c0a9877501a2 0x19ac2184137841a 0x192403080d30856) (w 0x5d60d181a10e26 0x1e1c27d863f0059 0xc04466421d82c2 0x91c0ba821d0e8a))) (q (q (w 0x16433781370492 0x16600181d1038e 0x4de12a828b0181 0x158404c86e30a29) (w 0x544126802d0b26 0x84c0e3866f01ae 0x11d414b803a805b 0x97c06080990232)) (q (w 0x4dc0628213005a 0xb606b81c70cde 0x91c0a883c90429 0x10c20d866f005a) (w 0x7440e3805901ae 0x8840a940038006 0x53c123402d844a 0x10e04084048077)))))))) (q (q (q (q (q (q (q (w 0x3841a986f102f1 0x3062d2825a80b3 0x4de307837505c9 0x4de09b814f0d41) (w 0x5fc1a383490379 0x11c42c086bd0616 0xaa41f682710bae 0x1b5436b84210b8a)) (q (w 0x157426185830fd2 0x19415185350af2 0x181c40885b082eb 0xfb413882730b72) (w 0x15fc29f87eb0dae 0x20cc258417f82ea 0x6f40c7817e837b 0x196c09780030322))) (q (q (w 0x74622380a882ff 0x5fc10ac1510efd 0x84c097800307de 0x215409782130626) (w 0x1c020bfc12f0006 0x1bc418383470e7e 0x19cc2388581063a 0x1b5421185c507da)) (q (w 0x19429a857f0986 0x8760978003037a 0x1e9c12dc2730b61 0xc0de821d0546) (w 0x16416c865b025e 0x84c110802d0262 0xc0bf8303072a 0x4bc0018855025e)))) (q (q (q (w 0xa8c0f680c0805b 0x4bc10982251116 0x5d60ba857e82ff 0x16e42d883af0d8d) (w 0xfb415782730bf2 0x10842ec86d70bae 0x13342dd853f0fd6 0xc0de81750546)) (q (w 0x4de09b83ef025e 0xa417a87570f0d 0x6a409b863f0162 0x5fc09780030322) (w 0xb40df81c9038a 0x5d642784fa826f 0xa8c20383830b19 0x1714238831d060e))) (q (q (w 0x13ec0ba84470152 0x6440bf81370aea 0xb40df81c9038a 0x160a016c12f0006) (w 0x4de15284a705c6 0x17e20bac00310a9 0xc1c1d7831d091a 0x136c1be84070806)) (q (w 0x6fc3ff82250352 0x72427382e3038a 0xbf43bf417f8936 0x5fc0ba82210bd6) (w 0xb60978003005a 0xc6c20383750791 0x101a016c02d044e 0x109c4654175813a))))) (q (q (q (q (w 0x4dc18e417f882e 0xb60168808826f 0x1e0a0dec1c30f15 0x49c39241ed84c2) (w 0x1334274421d8f36 0x904250428b896e 0x109c14583eb09a6 0x74426d424188f6)) (q (w 0xa4e458859283a3 0xc7423d842703a1 0x1fa436141d18526 0x9040e84297894e) (w 0xaa609780030322 0x136a155c4cd0931 0x90623d824102fe 0x53c04a875f11d1))) (q (q (w 0x55404a826a85cb 0x4bc00180af05ca 0xb961238249090e 0xbbe25b82df0b25) (w 0x23a2103c38f040d 0x2540fd8207029e 0x6fc1e4883f0742 0x81e17284870392)) (q (w 0x254135875f02a5 0xc057817f09be 0x13ea0bfc249025e 0xb963ff849d099a) (w 0xc17280950e89 0x5fc0df8427025e 0xbf6243820708f6 0x224054807b09d1)))) (q (q (q (w 0xb9409085fd03fa 0x2bc125812f0006 0x109c097800305fa 0x81c23d817f037e) (w 0x5441e4407b890e 0x1ee03d81c5048e 0xbac13483870071 0xf8419d88b306a2)) (q (w 0x63446c80ef0e2a 0x1dfa077c0cb0306 0x4a4111812f0006 0x19b4077815300f6) (w 0x3be03d812f0006 0x133c2a28311097d 0xc7403980530756 0xaa409780030322))) (q (q (w 0x60c0c681a30e26 0xa820bfc07b043e 0x60e09781530eea 0x60c11181290efd) (w 0x4bc00180ef02fe 0xfa42d440ef80f6 0x14343ba832f0db6 0x834107815302ff)) (q (w 0x11e2077c07b01de 0xe840e841838446 0x4bc00181910552 0xfa418a41838306) (w 0x14343ba84f903a3 0x6fc0e48183041e 0xf22077c07b01de 0x150a0c1c0ef0ba6)))))) (q (q (q (q (q (w 0xebc1e8820787d6 0xabc1828361074e 0x10842eb862905a6 0x20fc41080610156) (w 0x3ec04d81a502f2 0xe441c9824d068e 0x3bc0e280c702a2 0xc74183807b0422)) (q (w 0x4bc00181830322 0x4bc00182410792 0x3bc0e2807b0422 0xa2c2c9409b90ba) (w 0xc741d0829282a3 0xc0c181910136 0x71410a4211825e 0x4bc00180ef0136))) (q (q (w 0x15f418f8334842b 0x5bc06980e1079a 0x160c2bf85810e3e 0x5bc1044241818e) (w 0x8541f4824111ea 0x11f405481510112 0x84423d8471084e 0x1cf40e2812f0006)) (q (w 0x314063809b045e 0x1ee0c1807b01de 0x12ba04dc1c50909 0x1ec40440ef85be) (w 0x11432a402d805a 0x546119802c80f7 0x28201cc3750071 0x143201ec223007a)))) (q (q (q (w 0x14542c940a183a2 0x16f41f485b88307 0x82606385a283a3 0x1eca01dc2250075) (w 0x84600780d10012 0x16fa10ac2250ef9 0x3dc3c3423387da 0x18fc42981a3034a)) (q (w 0x4ac0aa42418426 0x9a615680c082ab 0x23c20b1c06f02c5 0x15f2145c60307d6) (w 0x8cc2a142938546 0x4e609c85c28467 0xa860828089064d 0x1cc2092c18f0249))) (q (q (w 0x32c1e3405180a2 0xab609188868553 0x162098c1cd0261 0xbec0fe4059839a) (w 0xb2633682c885cb 0x162098c0c70261 0xe3c3384059818e 0x49e093826085fb)) (q (w 0x14e20f6c04503d9 0x54444f430b87da 0x12dc27787a68623 0xc5604a87068627) (w 0x14d2193c87909c1 0x134a19ac53d04e6 0x95c1d3433787da 0xd86185859c8677))))) (q (q (q (q (w 0x19e2148c12d0521 0x240078013016e 0x364327401381a2 0xe2e0b680ba870f) (w 0xe4e29b82dd0a71 0x97e08a825f0ff1 0xe5607386671089 0x14ea1e3c1c50141)) (q (w 0x26c374814d0d56 0x168416e85928137 0x88e111843887a3 0x822206c0c70ed5) (w 0xa5c26c4209838a 0x10561f6853c852f 0x8cc16e88bb0725 0x7143f6423386c2))) (q (q (w 0xe4e1c98542882f 0xcf220dc1490499 0x10ae0398015009e 0x1e1c0d0813b03f1) (w 0x10de06c80328863 0x10e60b786a90d71 0x111e0fe821b0105 0x1166089809903fd)) (q (w 0x20e223810d0105 0x7f40fd816d0171 0x11762e6823a888f 0x14d2237c09708a9) (w 0x192c265408d811a 0x121608b86de88f3 0x454243c16d03fd 0x12661f68534891b)))) (q (q (q (w 0x7fc1b882550175 0x10da246c48d022a 0x36409e44378296 0x111a24ec14b0937) (w 0x204c2a444478f26 0x13bc1f58334893f 0x12c61ac8762866b 0x231a1f3c1a907cd)) (q (w 0x27c28f4125824a 0x18c0d78668813f 0x131615185bc897f 0x1492267c1b30bd1) (w 0x182a269c88b054a 0x75c20d44db8362 0xefc11187750837 0x189c05344df815a))) (q (q (w 0xb0e161823c89df 0x7ec0b481070089 0x1ca438844fb83fa 0x15dc2a48523094e) (w 0x14ee07f813c8a2b 0xa3e14a828f0ca1 0x129c14ac0630c49 0x162607e87788ac3)) (q (w 0x17f203dc77500f5 0x160a01bc771006e 0x205c0d1458d8d3a 0x6922cac8ef0f0e) (w 0x16562ca80d91032 0x67c05d801d0285 0x741e545a382da 0xcee12c833a8797))))))) (q (q (q (q (q (q (w 0x496254812509a1 0x15d429184f509b1 0x138427a852a8953 0x7c07844f58b16) (w 0xa7414f824e81e3 0x10a4059800104ea 0x47c207840b08be 0x5f421a8461026a)) (q (w 0x171c334842301e6 0x603284cd0cd6 0x19842d180350ca1 0x6840bc81210256) (w 0x2ce07387c5108a 0x3ce002800d00e5 0x12e15c804b0811 0x11e15d80470811))) (q (q (w 0x2fc2e3811f00b9 0x1b3202ec1b5036e 0x16da05fc70d0256 0x109c309411f801a) (w 0x5f61ea8491026b 0x2d20dac3c50801 0x140a05ac3b3085a 0x17411c41b786ea)) (q (w 0x11c435e83f51152 0x133403285c50896 0x146c001802d0966 0x1394282856d0b4e) (w 0xbd41ed405d8b3a 0x233409482da849f 0x51c1e4427586fa 0xa7e0b68868853b)))) (q (q (q (w 0x68a15cc02d0a99 0x62420242bb8382 0xece1e183e305b7 0xf1600780090c01) (w 0x1afc1f1818904c1 0x102640b875a87eb 0x27a205c28107c1 0x1a437e409f8126)) (q (w 0x10b61ba88d28853 0xf0c3b380bf1115 0x216c20044358dfe 0x157c216440187be) (w 0x117e1ba87d30af6 0x117c19183b50801 0x10d42bd855f06ea 0xb0e1b982c28803))) (q (q (w 0x185c34d82f706dd 0x70c080888b06fa 0x19641da83a70faa 0x22342f742f7885e) (w 0x14d408281150a26 0x16040d4836b07da 0x222c1ac876307ca 0x157c38d88590a92)) (q (w 0xfb429a86d90af6 0xdba21ac2f70b02 0x43c3ab821b05ca 0x16041f68535086a) (w 0x205c44542e585ee 0xfe431a86b507c6 0xdbe1be857b0abe 0x1eec44584b104dd))))) (q (q (q (q (w 0xdbc20287590782 0x15ec2af81f90f62 0xfb429a837d0db2 0x222a1b7c2f70b02) (w 0xdbc1fd82170d7e 0xbdc2c083ed0a6a 0xfd21b7c2e506fa 0xc2b043f587f6)) (q (w 0x1d8c291888d09b2 0xf04093826f06b2 0x15ec2af84050eb2 0x144c2c083ed0a6a) (w 0x8f41f38388886b 0x49a1c4c44b0902 0x4cc44681bd0d7e 0x10d41fc83890bbe))) (q (q (w 0x41408a851307ea 0xb941b9837d06de 0x16041f685350db2 0x15fc2bd854905ee) (w 0xbcc33a41338802 0x20e438088d10eea 0x6a42a482c30202 0xc8c2178659068e)) (q (w 0x4ce200857f0266 0xf8a161c32105ed 0x23141ef42e5902e 0xdb217bc3c3042e) (w 0xdf4087875705e6 0xb0c2c083ed0a6a 0xb7c2bb436f8266 0xdce25383070a2a)))) (q (q (q (w 0xe2620383630eb5 0x1194311839f05ad 0xe2410082370896 0x15242ba806706e6) (w 0x148c2c083ed0a6a 0x3e41a18271094e 0x1bdc3c483e50352 0xdbc44583530eca)) (q (w 0x16041f6853505ee 0x15ec2af81330586 0x73406c88488267 0x82e1058548846f) (w 0xb0e170806505a5 0xb5e1af876110d5 0x1b0a0a0c6090281 0x114c21382390baa))) (q (q (w 0xbde0e287c68473 0x1edc17b8431048d 0xdce067820d06df 0xe260d2869507c9) (w 0x17a0ebc1d70dd9 0x5143fc405f859e 0xb32167c107041e 0xbfc1d641d383a6)) (q (w 0xb360b4843f03f6 0x4b4414812b04bd 0x4fc078813c875b 0xf7e3a8842e81e3) (w 0x102202bc05702ed 0x5de090812b1072 0xf9e1bd82890ca1 0x176a1fac1150d15)))))) (q (q (q (q (q (w 0x2ba1c6c38d068e 0x25418243f98006 0x1a7c17c83aa8863 0x10fe1de8883086b) (w 0x92c12480fd069d 0x12061f6851c88bf 0x1ec422ac09908a9 0x12c6072856b088e)) (q (w 0x111c258811308dd 0x302258c0e50ad6 0x36425882170436 0x3040c481a28963) (w 0x140e06c85a50f0e 0x68c0d484ff0d95 0x16f404481f109c6 0x132c10785550962))) (q (q (w 0x742265c5030432 0x140c09184cb0d5e 0x15ac22344cb8962 0x74227fc4cb01ca) (w 0x41c25884cb0bfa 0x1e1c323846e8963 0x132c06c85a50962 0x694237c0e509fe)) (q (w 0x206409480c08963 0x105a265c189027a 0x5b43f28849059e 0x15ac2d2846f02c2) (w 0x17142fd80a8882f 0x6a4265823d0896 0x1554258846f09c6 0x11bc0d38115082e)))) (q (q (q (w 0x7040e580c0882f 0x30407e838688df 0x105c00e842a8963 0x67425885f50312) (w 0x7e2215c46f082e 0x66c21581070996 0x6760d08417033a 0x7fc0ce80e508a9)) (q (w 0x138a0cec417053e 0x4f43f285550b8e 0x8040ce8161033e 0xa7c03085a50ad6) (w 0xc42d1419d882e 0x7f414fc19f0286 0x105c2b5819d03f2 0xc6c057419d822a))) (q (q (w 0x10ae0a587ac882f 0xdca22ac70b0969 0x83c4514373837e 0x11be3db8145020e) (w 0x1d22200c5170801 0xa941b044b191aa 0x4fc07b85f4896b 0xa840fc44cb822a)) (q (w 0x8043ce42a18892 0xa8622482a10112 0x17e41ccc39905a5 0x13fe1d787808893) (w 0xe6e1cd839f092d 0x125e43e80ff070d 0x1464142c1510509 0x5840cd84968a07))))) (q (q (q (q (w 0xa04017449782de 0x5bc43e835d04ca 0x51c022402f82c2 0x58424e813d06bb) (w 0x114059802e8a0b 0x1414008816102de 0x67c089819b0cda 0xc039402f892e)) (q (w 0x2f441e816d0167 0x125e0b680bb04aa 0x125c288819f0be9 0x1f7c25545118336) (w 0x144e2cc84dd0b0e 0x144c30c815102ad 0x10040ab451b8dd2 0x1ba428d857702a2))) (q (q (w 0x98c336800b0206 0x2ba081c28105b2 0x214c38c815502ea 0x55e10d811b04d6) (w 0xc8c08188290011 0x5bc140834310fa 0x14443368025033e 0x58424b80710336)) (q (w 0x2419188288207 0xf9414c835906a2 0x19b40b7810307c6 0x58424b82650336) (w 0x163c13f87de8207 0x5d62d984e50966 0x144c13782d904d9 0x1f82132c5a10db2)))) (q (q (q (w 0x9bc13682d90546 0x99613284c50db2 0x13a417783130b25 0x10b4132426b8b42) (w 0x2c0ba83e904d6 0x66c038866d0206 0x5d60b784970646 0xf04432807f0059)) (q (w 0xfa42c286d904de 0x18426c85770b02 0x66c33681030016 0x125c0ba816f0646) (w 0x1d5a0bac5110dd2 0x425b42658c6a 0x62c285ad0a16 0x60c00083e900b9))) (q (w 0xb40c781d10cc6 0xd2c28c8265113e 0xd141a183530eea 0x144408181750662) (w 0x66c0b0816f0cda 0x94038800b033e 0x1892e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9187320822455002652810),(1,1425561),(4,1026919682631073927),(7,1026919682631073931),(9,8523422707025748263080),(11,1116972981198831736),(17,1103488573884522677),(19,15503081502),(20,9334899280843397021864),(21,1062970472096981131),(23,623997042332009209932501147787),(25,96768768655499),(27,1094478076094898315),(28,9335137993064527020204),(29,1139543209829400749),(30,66498041301226114029617291),(31,127008761127081),(33,9335174031757284933784),(34,1026919683100868776),(35,2028471240184499819158772492877830),(37,2028471242300489082484884508852230),(38,1094501715326345350),(40,103366643605651),(42,16912957470),(43,1089987120515678387),(44,9335174024610325127337),(45,128107668996248),(47,995394484165582994),(52,15571148995),(53,4612231005115496538168),(59,124257364713626),(61,76473745663674068514472104),(63,103908211154966),(64,1121530462466408600),(65,76472970648196653763477643),(67,9335079425928473149594),(69,16912957518),(70,16241868878),(73,1116992773347090489),(77,8892199938872944361518),(79,1116998272919207993),(80,1135040159085330600),(81,2066283061724846440470),(88,626472620216036571570293244058),(89,95667646251142),(90,307044495029234019142147137554),(91,873790146729820294),(92,873792345753075846),(93,873796743799586950),(94,124804368777350),(95,136905372786861),(96,1080962878159519856),(97,873793445264703622),(104,107214464712872),(107,100616656593031),(113,106115557138462),(117,1040432681274515591),(118,74959009283906837427200087),(119,8486186877131357364311),(120,8486322025807343861928),(121,10201784459),(122,1121528812863299737),(132,4929100957977402469016370397888576),(141,139104932995265),(143,873795096478441611),(146,12215058455),(147,1067478468093370536),(152,9335174016363987919017),(153,1139547609419481166),(154,238047958655001),(155,1585403418477600860),(156,138555110080632),(160,8412584591307429953678),(168,106115153797167),(169,8412544060560386654376),(170,1080994214576505000),(171,5132066182201007444082979950100632),(172,136903694680169),(175,7121285487298574753916),(177,828762948898070675),(181,132504104665261),(184,133605830877331),(187,626472922447491476327232839853),(188,8929061902373466046630),(190,36574286084315190376259609),(191,76170776086781144694358184),(194,10201538649),(200,16644243545),(206,1080966727188471920),(218,1139540462862508213),(219,9335137935333589000248),(220,7158165463545855164550),(222,1139547609419407541),(233,1121529913448865973),(235,869297543762387097),(243,1121529912375025817),(244,108202698242195238399959087),(246,76472970675220451356410024),(251,132506654736553),(257,157784281145373),(259,136351925117048),(260,8929264569304701395113),(261,1116998272918601785),(264,1026919682631073959),(266,139104597057709),(270,133606166577325),(273,869290946961080477),(276,1139544860908757149),(277,139102986281117),(280,132506319282349),(281,136355683713113),(282,2398346976348290105366),(283,9187352347652193116329),(284,1072112597870639041122626953241),(288,76471679376112044857458838),(295,139103053504685),(301,8855473044873370263623),(303,9298239980426826743983),(304,1026919682631098536),(308,1080962878159519841),(314,16979992749),(315,139104530301141),(316,869295345141883040),(317,15436669062),(318,2031736),(322,1135013221251833903),(323,69823878667341090608521391),(325,138554572750945),(327,121509793718447),(328,9298240007367478976682),(329,126451421331553),(330,292764214899236889),(331,10552375365464662663246),(334,97318524526689),(335,480377259277109102104450130071),(336,842270991215616031),(339,1139516820946280621),(340,9335169527061702738093),(341,10552240255272455757852),(342,68915745411550324989280394),(345,134156727500947),(346,133055135768722),(347,1139514622124294240),(348,105565397712943),(349,824258249557745814),(352,129754184671371),(353,12618117929806504124441),(355,68915671624570731414888598),(356,623997044361407791257462661287),(357,93698687838172068329078806),(358,133605830910133),(359,873804443132747949),(360,9335115457474271305909),(363,9150666051479267565734),(365,1139544860908789941),(370,9187577545776241746090),(371,614076294639937354777974202399),(374,16644776088),(379,869298094457872553),(382,1085489020795371696),(385,16711983256),(388,15053106169082507141186),(389,12483190880),(391,111612981035178),(392,1135040159957835823),(394,106115422896285),(396,1062974868466008232),(401,16242229475),(402,206716307021912),(403,126449676247070),(410,1135033562417520711),(411,12483190814),(413,16376553667),(414,58639839069350577686372486),(415,105565599457344),(416,105565599539264),(422,134702725243055),(423,1026919682966642856),(429,1117024664621465768),(430,72846193157825370428661928),(431,9150666051479267508390),(432,16241868896),(434,1067474072060125338),(439,68915893008025861477556399),(441,869297544702107823),(443,14564303000),(444,16174669997),(448,9335169527061703000269),(451,842273747444818089),(452,9187523493234663153830),(453,7158178974346951868550),(454,8892393559568301957176),(455,16175112368),(457,136351924822074),(458,1040432681274704047),(460,12618099930801560543254),(461,4464630027627306311705),(462,7626953570371634206016490371997718),(464,12987642871347533324375),(465,139104865443997),(470,8855504632749636313261),(473,1139547609688113333),(475,134706416558269),(479,106115020071065),(482,68915929865478614002499726),(483,76171255729149758619943084),(484,1966177),(485,824254950485975175),(486,9298276039463032750258),(488,138546787590233),(489,1693488165703065656),(493,139100771688602),(494,1139547061408456877),(495,626472924476817982466171535513),(499,139101979762863),(506,1139543212044017839),(507,1020159311048953521966351392824),(508,11678261404),(510,138555110088899),(511,1139543211708489904),(516,8929070911222122463402),(517,1121530462198112440),(518,8929061902373466005673),(519,15089887040847405711394),(520,3449143),(521,9335137993614752719025),(522,126456320385126),(523,139103053291672),(524,15839133793),(525,869290946692645017),(526,3547417),(527,9335169500120178032760),(530,9187573042176412975271),(531,3547423),(532,127558852821192),(533,1085494515534741673),(535,1139547611231617208),(536,990907380299948189),(537,828762948495417479),(538,76473561196214090435281051),(539,1085468127255666827),(540,73450729886136376067539078),(541,1035926881885814886),(542,1121528813870129327),(543,9335146982121907069106),(544,9187577558973266985127),(545,170979897040927),(546,3547447),(547,58639839069354977142194310),(548,7627032798534148470356282938957846),(551,103674724075314193145274424),(553,3547457),(554,564558995484836350279630028968),(555,1117024657037074511),(556,102816284008587),(557,837768498281513018),(558,292766964282376230),(559,8412584595705812050080),(560,3481935),(561,74960522106096258035064984),(562,3383639),(563,3579082729849721765910),(564,1544765462205054998),(566,102815746965565),(567,869297544702058669),(570,15839084683),(571,3514721),(572,594258371096455074747628658747),(574,3383655),(575,3449191),(576,102266796138550),(577,139104597450972),(578,15168037003),(579,842273747041992851),(580,16711983320),(582,68311208714765065155330182),(583,1139516820879220912),(585,16175087821),(586,10469777436),(588,12483190862),(589,824255500577489065),(590,1085468127255675049),(591,126456722677824),(596,100060793077810),(598,824254950418882710),(600,16980517033),(602,16241868879),(605,75264635363083714307678358),(607,35737819144217),(608,252231819058208793),(613,102816082632846),(614,157236001497113),(615,571996609764109550677863374870),(617,12081004712),(621,11806479223652350386231),(623,1022423230030520473),(629,16912228411),(630,7121276478999942758446),(631,2066283055127776673814),(633,864771402066083904),(634,1035927976698904626),(636,76171477315281164759933111),(637,73450656103665879947215002),(638,80273610948704),(639,9039449585005080805432),(641,9298239983175337402542),(642,596756014607177867081553363110),(643,810743601982406702),(644,134156727500883),(646,1135006073687965820),(649,1035911483622096975),(650,7084369463005707698254),(651,9335137994166119268546),(652,16107552814),(658,98967590600800),(660,132506319167658),(669,1049434931854647462),(672,16913416378),(675,75264635322574957228515506),(691,1139540462862344379),(695,391848905467682847),(708,76473745663680668939722921),(710,1135043461780512846),(714,68915671624572380950904982),(727,1121528813870317752),(738,3383583),(740,1860019085119840278),(741,1117019159009239136),(745,136905372475561),(747,3449209),(752,25300295702),(753,396364601467592726),(755,23689682966),(756,571996609764109550677930729494),(757,16106922014),(758,28186255416),(760,1933507),(762,102816082608270),(764,13872496542762007986201),(766,1094478076094898346),(767,211692274780987414),(769,131953878376506),(770,131954281029696),(772,8412584591307564245134),(774,12323506031599903498314),(775,1116991675178483832),(779,139104596893867),(780,16980517096),(781,1139547611231568050),(782,3383607),(783,2892097),(788,3449175),(789,16107700288),(790,1292581477405999126),(791,3209985700644520189978),(792,1292563332980850710),(793,1040432131183337622),(794,1139536064882999490),(795,136351656386614),(796,1116998272918749241),(798,3247018808625449877526),(799,16980418748),(800,869297544769192109),(801,133606032556210),(802,1139516821147631770),(807,102816149790886),(809,1085473625686343855),(811,133606502359210),(812,1139547611231748312),(815,1139543209829310624),(816,1040432130981970062),(818,396364600662286358),(819,15503745190),(820,35737886253078),(821,25841073643542),(822,16711983288),(826,13557538989),(828,127008760971398),(829,102816753819802),(832,13872496542762075086873),(833,16106913871),(835,139104396050608),(836,13872496541113814548536),(837,139104396001450),(838,864757652734271518),(839,1966158),(841,103915594293390),(843,1085473625686335657),(844,132506990731465),(847,1139544860908855483),(848,139104395591853),(850,96768768712870),(854,74960522106096258303393944),(855,1094477526070542490),(856,869297544030929050),(857,1085494518957547718),(859,851278747542053002),(861,8966158076695654531266),(862,1585320401323089945),(863,136905573990569),(864,7158129430352400441490),(866,1094498968359362743),(867,134156727935186),(869,1441220604597829661),(870,136905372786864),(872,544983388029968409),(875,3579060201952221806617),(876,16980394189),(878,1288077325875011610),(880,3247018808627060531226),(883,1085494518957400233),(884,1425454),(885,544983389170819097),(889,8966144556550051135682),(890,824256049930616982),(891,1121523315976634537),(892,72844901926277005385785512),(893,1121529913046130869),(895,1121530463808970968),(896,1139547611231781084),(898,1121529911972389045),(900,31133086873890274500886550),(902,136905372827879),(904,175926222970905),(905,101167352135815),(906,1121530462130938039),(907,157234122448925),(909,76473745632148872733720770),(910,139104395952309),(911,1094477526137757862),(912,132506990485703),(915,1139544311891157173),(917,4464548965583463874585),(918,120960373448843),(919,1040455772226904199),(922,157236001693727),(923,1585335794821431325),(924,1089975025887764626),(925,8929066404872709161106),(926,30),(929,103366643785882),(930,106115422855322),(931,1121502422705299632),(932,16980517040),(935,1044962122311344322),(936,9187505488733100589209),(938,626472924366146514227314466984),(939,139102986395821),(940,1139547609687875765),(941,8929070911221921120426),(942,1121529912375042229),(944,127008760971407),(945,1121523865061089449),(950,76473745663678469782438082),(951,96218878623886),(952,1094478076094898330),(953,1121529911972421813),(954,124806650757288),(955,869297544769175725),(960,4464634536726975152184),(962,133603213631627),(963,8412557571359201657000),(964,1121523315305160857),(965,1139547609419415733),(967,12214607926),(968,1490998),(972,102816284008602),(973,133606166577322),(974,35738154688538),(975,102816485294234),(979,396364600662286361),(980,1044962122311000233),(981,1094478076094881962),(982,1040428282691272873),(987,869297544769167533),(990,86),(993,1966176),(996,1135039063399309484),(997,15369437304),(998,1035927976296177703),(1000,1121528813870399654),(1002,1139547611231699126),(1003,8412584591307564245127),(1004,1966192),(1005,702630267789516861),(1007,3800425643785433899033),(1009,12617969311018801094687),(1011,1876081),(1012,102265051004955),(1013,1080966175620202523),(1014,8412526042313250930856),(1015,16912220219),(1016,16912957536),(1017,131956764057679),(1018,12483043386),(1021,7158183480145401471149),(1022,873801694353686703),(1024,1094477526137757831),(1025,9335169527061367193780),(1026,864790096045736000),(1027,824256600088977543),(1029,1572928),(1030,102816283992218),(1031,68915671629080378624761991),(1032,133606166544550),(1034,133606233923750),(1035,102816753819818),(1036,101716571013289),(1038,76473487157030168680571050),(1039,16108003425),(1040,16912449633),(1042,136355548954703),(1043,139104395583661),(1044,139103389049005),(1045,842269349196808334),(1046,1982578),(1047,240),(1048,102264782405655),(1050,16643981409),(1051,136355548954721),(1052,1139547611231781052),(1053,1245208),(1054,124258371461295),(1055,794710),(1056,102816753770665),(1057,1040455770549117063),(1059,647198),(1060,7158165463547868733606),(1061,1085466478122491934),(1064,130303873360038),(1065,1139516821147680944),(1067,1121528814205739184),(1068,1139547610761617589),(1070,794654),(1071,9335174003719671251113),(1073,139104932995241),(1075,139104597450940),(1078,842274297670353043),(1079,1135039062660751530),(1080,1040432681274720431),(1081,69823878640316744065187990),(1083,7158178970498392998043),(1086,9298280542513306992820),(1087,8375664084311025746090),(1088,1121521114201645228),(1089,1139513522210095258),(1093,98967590600782),(1095,1139544311555645621),(1097,1139544861982597307),(1098,1974501),(1099,1094478076094898349),(1100,134702322532448),(1104,6442901527),(1106,1099011913835569335),(1107,1067480117562171565),(1109,139100771704989),(1110,6863017558368784269427),(1114,1085473625216540847),(1115,35738087579677),(1116,134156727853234),(1118,1139547611231649980),(1119,16912957526),(1120,1121502422705283232),(1121,1139547611231740086),(1124,133606166282374),(1126,13557440685),(1127,83017490464799),(1128,139104060121269),(1131,139104395698349),(1132,103916131229862),(1133,1441218405574606903),(1138,828762948562706567),(1142,76169411027718040785748122),(1145,770141377353998358),(1148,130304678666394),(1150,176477455179807),(1152,35737886253082)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082594,get4 s2082594 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082594 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14a2016c75100e5 0x264223405d8646 0x1ba40008011000a 0xbe01780008207) (w 0x67c00081130285 0xb41db83fb0056 0x5bc07f83e507c2 0x20c008800502da)) (q (w 0x40cd866d03e2 0x8dc374802f0206 0x4408181f10106 0xbc000819b0cda) (w 0x14059402b8dd2 0x5b4000802b025e 0xae3ed854c8003 0xb60e6835710f9))) (q (q (w 0x11408680bf00b9 0x5bc0b0802d112a 0x6940e680a0805b 0xbe000816102de) (w 0x66433688730591 0xbe000816f005e 0x43404c88f908e9 0xc0a016c02d005e)) (q (w 0x1ba2017c66d039e 0x176237816f0622 0x2fe0b781c907b9 0x1ddc09581571005) (w 0x3140b0816f017e 0x1742378003041e 0x2fe1d180ae80bb 0xc12482410002)))) (q (q (q (w 0x18fc02282f7038a 0x40e02e81610426 0x1f9c0ce410d850a 0x44e086851906de) (w 0x53429281510a0d 0x58412381130d2e 0x434374411380ba 0x53424e86f8821b)) (q (w 0x126a086c1ef021a 0x5840b780a10292 0x44c0f7810d0a06 0xdaa050c10300ba) (w 0xf1c050410d822a 0x40c02e816102de 0xdcc06c815280bb 0x2cc479886c8143))) (q (q (w 0x190405086e90e7a 0x1840d080d30e26 0x5fa050c05d0346 0x224c32080c9019e) (w 0x174050832f065a 0x2ce0a6838e8143 0x165c0a884ed103e 0x7e2064c0a1019a)) (q (w 0x11bc22a8261047e 0x13b2081c1c5037e 0x7140df852502a2 0x83c08781f88227) (w 0x17406481030226 0xc8c1b5405d8142 0x61c0d088710276 0x100c1de88d1091e))))) (q (q (q (q (w 0x32615381528143 0x64406481a909fd 0xc1c05080c9038e 0x18fc17b8403080e) (w 0x32617883a68143 0x52406c81c51091 0x7142f888488207 0x54a089c14901b2)) (q (w 0x1fca09dc7ed047e 0x88409d80b38166 0x44c09d857b044a 0x28605082250442) (w 0x714206833b1091 0x88409d814901b2 0x4ee196822507f6 0x50e3f6814d04d1))) (q (q (w 0x28409d86530791 0xbdc0a181bf00ba 0x28402e813b065a 0x50c1c183c88287) (w 0xe0c41b40a18142 0x28441b41438142 0x50e0a281430722 0x183c0df8653106d)) (q (w 0x50e0a180a105ee 0x50c20f813b0225 0x81a050c0a100ba 0x50e05085c300ba) (w 0x71420683fd1091 0xaea0abc14901b2 0xe44145416182ca 0x1740508247025a)))) (q (q (q (w 0x9cc2334175828a 0x14f429b85351062 0x20b418f83cc82ff 0x11f413983ed0672) (w 0x13820c1c31d08e2 0x109c0c184af099a 0x60e065831d08f6 0x129c2c685090585)) (q (w 0x1e040c183af09b2 0x5d40d48199038e 0x11c423286a501a6 0x50c0a282dd063a) (w 0x5d20c1c83f0142 0x60c1c9817f038e 0x84020417580ba 0x175c1ec83470686))) (q (q (w 0x71c0c8831d08e6 0x50401988490352 0x50c0ba80e70cce 0x860a280cd0196) (w 0x5060a288a70831 0xa0c1bf86f30609 0x10408f82c1006a 0x96418382ed019a)) (q (w 0x55c1bc835b0646 0x42c09e80e504f6 0x2840108141028a 0xb04020414180ba) (w 0x71c123812d0287 0x42c09e80e50282 0x4b420c4141828a 0x5d60a281c7048e)))))) (q (q (q (q (q (w 0xf3401e82c50569 0x91c1258199015e 0xd41828419025a 0x440068033023e) (w 0x5d418381450196 0x214420c40338142 0x514019804101ca 0x42c09f80210282)) (q (w 0x23940a14021828a 0x1d1c34981c9025a 0x860108033828a 0x17429c82a70fdd) (w 0x6141ec403d8042 0x14e208fc4210bae 0xc6c11541418e2e 0x50426383eb0b42))) (q (q (w 0x14e42e5811f09ba 0x39c352411f8b3e 0xf40d481c7023e 0x17401081450b36) (w 0x1a842d040338066 0x8429c803307d6 0x1012010c05d028a 0x14941de81651172)) (q (w 0x16841b0802105ee 0xce02e853907d6 0x88409d81130a49 0x841f585a10066) (w 0x1502019c05d0a72 0x61c0b284bb0142 0xcc02e81a3116a 0x284145403d837e)))) (q (q (q (w 0x47e0a6803300ba 0x74c158807d00b5 0x1742a087050eba 0x10a02dc03d023e) (w 0x16c0de83c300fa 0xf40df8243023e 0x11c41d088be80b7 0x17407180ab0b8a)) (q (w 0x123c123821f0066 0x6fc01e806100b6 0x1c5403e80ae81c7 0x63410f803d01c6) (w 0xf60df805b048e 0x6341438441023d 0x26c126824911b2 0x4bc06781bf007a))) (q (q (w 0xbc0a9403d8042 0xbe01e80210392 0x9e4097809b04d1 0x16e0198021007a) (w 0x2cc0a982450fd9 0x17405081571116 0x16c01e80330042 0x5405680728067)) (q (w 0x4ec11788e5034a 0x52406c81130206 0xcc0e4802f05ee 0x174010803d00b6) (w 0x1ba40a887f08043 0x5e2017c02100ba 0xce02c80f70b12 0x89c126802107f1))))) (q (q (q (q (w 0x54c08d8033048e 0x72402e83cf0f96 0x5ac3e1402f805e 0x1ba40a8802f0392) (w 0xbcc10e402f8042 0x1684112837d080e 0x644289836107d6 0x1f0a019c5770a72)) (q (w 0xf601086e902a2 0x16e10483210dcd 0xf402d80330a49 0x84001805d005e) (w 0x15dc00181910a26 0x1ba40a88021005e 0x54444c402f8042 0xbc374822110ce))) (q (q (w 0x54429c87ef0042 0x86010805d0dd2 0xbe07c867b04c1 0xb7c019c06705a9) (w 0x600081a480b7 0x48c01787750c85 0x62407c816f0d5e 0x2f412b86c480bb)) (q (w 0x17f4028807d8172 0x69c02e877080a3 0x30a02ec16f0346 0x7cc43b409b8132) (w 0x2ce0a581f68143 0xe02061c0cb1039 0x18c33540e3862e 0x40e16e831c80c7)))) (q (q (q (w 0xe62000c0010341 0x734000411388ca 0xdc02840df81be 0x1461968126806f) (w 0xe9a08fc5e107a9 0x7040b14123876a 0x4361d6810c824f 0xf12034c0690e9d)) (q (w 0x7d414f40d181a2 0x50609481768277 0x4fa025c2510095 0x8c40864143822a) (w 0x5460e18754821b 0x5ec15e80490169 0x6cc34080790326 0x111420e82e100ce))) (q (q (w 0x126232848b08d6 0x2d6109843503f5 0x1dd20abc2dd0f01 0xb5a0b1c21b042e) (w 0x1a34268416b8166 0x5de30f810282eb 0x7b20bcc1630809 0xf20bdc2130c7e)) (q (w 0x21bc09f40218042 0x4fe07b81f6807b 0x5fe25081bb0a85 0x1eb20c1c0ad0445) (w 0x3c20c2c7a901fe 0x3dc37a40f18216 0x36006804081ef 0x5d42734187800e))))))) (q (q (q (q (q (q (w 0x147c26084a282eb 0x4b4380418d89aa 0x3f438f412d917a 0x8a207ec0d9070e) (w 0x52c1ae4199877a 0x5ce0b982b28337 0x67e1b4805106e1 0x70409384330371)) (q (w 0x69e12d857e824f 0xb4a046c4b50119 0xfb42ab41bd873e 0x145c32c41bf8a62) (w 0x99c131825d011a 0x76c11641c586aa 0x334181863f0f96 0xf3c18d8635019e))) (q (q (w 0x1dd2067c3b50676 0x71e091861b0302 0x22e04582a50fe1 0x7261be86751071) (w 0x33c29c81c50c05 0x71a0e7c08d0116 0x7461da842f0d7e 0x63428982a308f1)) (q (w 0x71c0ec88810a2a 0xb643a880810352 0xc1c19081c903a2 0x324194833b039e) (w 0xbcc18b831b076a 0x186c0ae80cf038a 0x73a067c08d05e2 0x33e06787f109d6)))) (q (q (q (w 0x20ba0c6c06d0cc9 0x22c067870106ea 0xed435f408d811a 0x7160708000819f) (w 0xb6a0e3c1b30981 0x12b416341c98316 0x153445b8538839f 0x1ea0e8c4c709ba)) (q (w 0x10bc06784890312 0xec40be407b917a 0x181417186190ab6 0x4d424883d9068e) (w 0x27c28f855905c6 0x4b403d40cf8946 0x4d610687aa80f7 0x4d4022858910bd))) (q (q (w 0x2020bec3b5016a 0x121a040c3b507be 0x74e1b880bd012e 0xfda0f6c27100b5) (w 0x7be235846508a6 0x1f420f9c29106d5 0x16620fbc2110eea 0x4d419140ef81de)) (q (w 0x50c0a68609007a 0x21bc12f403d822a 0x1cda0a1c11503e6 0x230422f41f385ba) (w 0x9cc16e82d4840f 0x85e2f381028413 0xca10ec1b30329 0xffc241403385c2))))) (q (q (q (q (w 0x31c106815a843f 0x205c402415b8252 0x1414215814710e2 0x39c09e80210aa2) (w 0x83601081150c56 0x233440281c101e5 0x39c09e86330042 0x198401a88711032)) (q (w 0x1984006802109e6 0xc1c10b854c801b 0x22041b38559060a 0x42c03088710cf2) (w 0x13c02980e70a96 0x3408b84d509e6 0xf62006c0210c66 0x22042ac82e10bc2))) (q (q (w 0x1354251854b068e 0x1c43b78343068a 0x6a40068025003a 0x84319887100c2) (w 0x404084400d81ce 0x841ca813d1086 0x4ac32b401d81ce 0x7407f834f100a)) (q (w 0x154440a832102ca 0x6fc00680e70042 0x36010850f041a 0x7619084930d75) (w 0x9613888111059 0x5ea029c2130ff9 0xbc07c81f5087e 0xf5a017c2130c7e)))) (q (q (q (w 0x13bc21083330bae 0xebc26b80a50dc2 0x7d41a280b50ad2 0x15c412981a9005e) (w 0x48c005801101da 0x19c00a825904ae 0x91c1f7815f094a 0x14c29087bd0426)) (q (w 0x112005c0890042 0xbe0fc8819026a 0x19140ae84c109ad 0x57c252802f0016) (w 0x91c0d4863f07de 0x14c01085210426 0x57431784d68017 0x41c27d81f90112))) (q (q (w 0x8429081a9018a 0x1ef412380530016 0x4d2005c2130c7e 0x5240a2817b022a) (w 0x95441e400b8016 0x534417402f84b2 0x8408a840880a7 0x84c0058053048e)) (q (w 0x8408780c28017 0x4841da846280e3 0x29610980210c2e 0x92412581410d59) (w 0x2d606582130042 0x159c45e815508c5 0x3b606282130042 0x2ba079c00b0005)))))) (q (q (q (q (q (w 0xec076809d813a 0x29435880b50016 0x85201dc07101e6 0x31406581e1076a) (w 0x8403880f30076 0x1f541b1817c8077 0x18fc01088391186 0xee08d803b0426)) (q (w 0x843ad841708bd 0x1c6109863f0076 0x55442940a58786 0x2c03880c70302) (w 0x2e08d80a51126 0x7ec0fc809d040d 0x2e109863f0016 0x117c0fd8095015d))) (q (q (w 0xec010875b0c7e 0x1c600587590426 0x1c402b81f506c9 0x2c2b387590eb6) (w 0x2e10980210076 0x108408284110595 0x15e06a80ab0bfe 0x62c33d82f50d3d)) (q (w 0xa8c0d340718d5a 0x29600580be813b 0x924005802100e1 0x2e0798213014a) (w 0x2092038c42b1049 0x7fc2c1813d0336 0x2aa052c5ab0f3e 0x1b42c840b58c62)))) (q (q (q (w 0x139c0ff815d016a 0x29435780d30a5e 0x3942828824814b 0x2942c185ab0e72) (w 0x132a003c1fd000e 0x4e4061860f0082 0x5c0b68167014a 0x2941918485000e)) (q (w 0x1c42c1400783fe 0x10200bc115000e 0x4a4349813d003e 0x4543cf81fd0c1e) (w 0x20ac3074017802e 0x7e08a879f0996 0x183c33a8035002d 0x7c08a879f03fa))) (q (q (w 0x5c0388006802f 0x4e2003c1150b06 0x66c1a6816910ce 0x1c0f887fd0b56) (w 0x5e2c188250ae2 0x1f5c00fc79d0ab1 0x1040c386c102b6 0x2242b885ab09ce)) (q (w 0x7e410080070062 0x7a018c115002e 0xc40c386c1029a 0x7e410080890ae2) (w 0x1c2738115002e 0x20400181de802f 0x100c09583850ff6 0x9643ba816302f2))))) (q (q (q (q (w 0x1a9200fc03b0652 0x195c4164031828e 0xee0b2882c806b 0x20b2038c1691059) (w 0xea441640818772 0x2d61d5882c814b 0x20b205fc3211059 0xed441640c3874a)) (q (w 0x3ce1dd882c81db 0x20b207cc2b11059 0x109441640ff82de 0x41e1cb83228203) (w 0x20b2084c6c51059 0x9dc416410b8e0a 0x4863ae882c8237 0x20b2091c39707b9))) (q (q (w 0xf34416412b89f2 0x4e61cb82a8826b 0x20b20a0c8011059 0x20e441641458bfa) (w 0x56e1fe882c82ab 0x20b20afc3971005 0x1dcc4164165914a 0x5a63b6882c82cf)) (q (w 0x20b20b7c8971059 0x10bc4164179911e 0x5f6393882c82f7 0x20b20c0c6fb1059) (w 0x1e6c416419b9186 0x7061cb875a837f 0x20b2026c04d1059 0x10e441641e18d8e)))) (q (q (q (w 0x5c60b8882c83e3 0x8ca071c39701c5 0x1abc41641f5872e 0x7fe19d882c83f7) (w 0x20b2103c2cd1059 0x324416420d902a 0x1f603e882c8193 0x20b202ec05d1059)) (q (w 0xe5c39d4037806e 0x4b6096882c8427 0x20b20ccc1991059 0x3f4416417382e6) (w 0x1ee03d882c81fb 0x20b210ac7851059 0x7441642179192 0x79e0f3882c803b))) (q (q (w 0x20b20b0c1611059 0x31c0a8401f803e 0x50e05f8142818f 0x5460ab82a50415) (w 0x5442a686390719 0x100c1d787bd04fa 0x63c1c8814f0252 0x101a0a7c3070706)) (q (w 0x53e1c1814f11ae 0x7fc09488570e35 0x4b40768155062e 0x3361c180cd029e) (w 0x33408382310119 0x4e2096c3830e1a 0x336066812d11ae 0xe2096c7210d65)))))))) (q (q (q (q (q (q (q (w 0xe634388670826 0xdd408d812d04dd 0x10a208dc0bf0926 0x4b619482670656) (w 0x7da09cc2b90019 0x51c2d786ff0316 0x2204009414b8296 0x4e09681cd0386)) (q (w 0x236a096c895103d 0x4b42cb414f82ee 0x5461e885c2825b 0x18d20aac12d04dd) (w 0x4b40074177825a 0x260968008801f 0x1d420c5c12d0a2d 0x4b4022418f825a))) (q (q (w 0x8860968786808b 0xab2111c12d101d 0x4b44394225825a 0x5a60968168844f) (w 0x21a114c12d0631 0x4b41304087825a 0x54e0968152845b 0x1652041c12d0105)) (q (w 0x4b4068422f825a 0x846096821081a3 0x7da0e7c12d039d 0x4b401e41f7825a) (w 0x76096801c807b 0x52a08dc12d0235 0x19c10e412d825a 0x13743e682948297)))) (q (q (q (w 0x87629384ab0a9a 0x11e146804700f1 0xc1c38e884b0e91 0x7cc18e84e90bd6) (w 0x88c000407985ba 0xfa111c0cb0386 0xa942ae403f86c6 0x4fc10642318ac6)) (q (w 0x614108835e827f 0x4540cd81791052 0x4aa0a1c0bf0286 0x25c05b412b90fe) (w 0x394242802f091a 0x1684005854c81cb 0x147c03184a282f3 0x18e06986e90572))) (q (q (w 0x14fa0c2c0df0011 0x4ec236419b833a 0x112c0d081a50476 0x2a448085c50352) (w 0x199c097800d022a 0x6d4114400d81ce 0x1a64059815502ee 0x199c018837501c6)) (q (w 0x1084055403181ce 0x20ac3cf80d08153 0x3c2059c1150996 0xd5c09f40e3818a) (w 0x3841c4834281e3 0x1172070c353039a 0x2fc37b4105820a 0x40429d83e4825f))))) (q (q (q (q (w 0x4060628841022a 0x29209ac0bf0269 0x34c05f820d07a6 0x175c0c9819502ba) (w 0x46434540a58822 0x4ee11181848233 0x4fe001829d01c5 0x344004800f0081)) (q (w 0x4fc046800f8202 0x4fe16c800303ce 0x742077c0ef0b15 0x20ba029c00300a6) (w 0x14e3f880530e92 0x5844454177854a 0x148c256849906f2 0xc3de806100da))) (q (q (w 0x1c74445416189b2 0xc1c41381858962 0x171423883a10206 0x20bc0018161014e) (w 0x5dc2c187e909b2 0x14e04687bd00a6 0x20c2053c2ab0971 0x29c42380ab0e2e)) (q (w 0xc2c08d40a7852e 0x23c38485990fe2 0x15dc2b28539098e 0x2ae41787bd00ca) (w 0x80c2a4865f0309 0x125429a8297060e 0x2ac15281370742 0x2bc3de873d105e)))) (q (q (q (w 0x2ae029808d0322 0x1ef423d8427014d 0x2ac41d40a780a6 0x2053c053014e) (w 0x2ae0e6876301f6 0xdb2057c301037d 0x1d5c087837d05f6 0x37e06f82230012)) (q (w 0x1b5a07dc10f0381 0x3540a54103834e 0x4de118830881ab 0xae2023c231008d) (w 0x8409c41618042 0x21e04380b08273 0x13a2058c2df0fbd 0x16820bbc55b0f3a))) (q (q (w 0x6cc02341859042 0x6760e6850c808f 0x842ad80ff0541 0x4a405041a18a8a) (w 0x4540fc87990256 0x3fc2b981a10dd2 0x5da050c4e90a8a 0x32c10c88ed0112)) (q (w 0x32e100802101fe 0x4a605081890339 0x32c09488cf0345 0x842ad80ff0402) (w 0xdc0d140cb83ca 0x143201bc0ff0282 0x2840e181cd02de 0x13a4065803703ca)))))) (q (q (q (q (q (w 0x32e0d8839c8143 0x2e2094c12d0d99 0x2e627e82a50abe 0x71208bc11708e9) (w 0x4c202cc059039a 0xfc4340412b8156 0x4c62388736825b 0x8e0e1802307c5)) (q (w 0x5120bbc7570119 0x59a028c1c300a2 0x14400f867b05f2 0x7e06481630806) (w 0x5ba016c02d0715 0x3fc40683010cea 0xbfc33d83e280a3 0x1d0a064c1670102))) (q (q (w 0x20a0a2c0950432 0x37c1ed40838132 0x20ec16f87bc81bf 0x203404b809a82c7) (w 0x2340c8402d805a 0x5b406f80ba8137 0x149415b80830052 0x6442b2809b0046)) (q (w 0x612011c16305b2 0x8e011802987d2 0xecc3c582f50cf5 0x2ec07d85248177) (w 0xfa416c85a1056e 0x58c0c88023011a 0x2ee22587108047 0x13340bc85270b8a)))) (q (q (q (w 0x137404683e90156 0xb640b185870046 0x7a011c83b0322 0x7e03d817b01da) (w 0x2540d4802b0469 0x153440681410112 0x159401080ff005a 0x1b2a015c18509ba)) (q (w 0x3ba016c1af11fa 0x83c37480af00ae 0xb42a682cf0d62 0x149c0a284c7021e) (w 0x7c29281850056 0x20ec26e80650aca 0x26c06481630b0e 0x7e16c81910046))) (q (q (w 0x8740f481d902b1 0x108423f812f01de 0x149c08084cd0dd2 0x137404d801f0156) (w 0x20ec0c882d90aee 0x7e0b185870046 0x8e08a834d05c9 0x21c201803f03f9)) (q (w 0x1e0433d8201075e 0x6ec18382f50e56 0xb635b82248057 0x1af40ab811308e1) (w 0x175c3148448807f 0x1ee0dd85ed00af 0x21e00f813904fa 0x16d426682730c59))))) (q (q (q (q (w 0x113a04ac58309ce 0x5fc104803f060e 0xc2c24c833f082a 0x25201fc3ed003e) (w 0x181203dc01f00f6 0x15340b086e907ea 0x41c04a803f00f6 0x614010801f010e)) (q (w 0x1d242f5403f87d2 0xac0e481e301ee 0x1354273801f044e 0x57a015c1230042) (w 0xfd434582d1005a 0xa8c27183750232 0x137426c802b020e 0x184032883109ae))) (q (q (w 0xfa41f68185007e 0x6f40c9402b8f7a 0x27c016c4110c52 0x14bc266800b0842) (w 0x4943de84e70a86 0xe6c0e3403f87da 0x135203dc481066e 0x113411e854d019e)) (q (w 0x1ec005809f00ae 0x4941f48185007e 0xae00f802b0f7a 0x8441be81110069) (w 0x140be8217009a 0xebc1578164800b 0x11ac24882c30bf2 0xd60dd80ff0472)))) (q (q (q (w 0x47a01fc11b08ad 0x1bac15781e1075e 0x9c026c0650376 0x113a02bc01f0272) (w 0x40c3f582d50636 0x1ee03281bb034e 0x17ac41a86d1107d 0x20d400f81bb036e)) (q (w 0x26e24f87a6810f 0x8400f808709aa 0xac41a883f00ae 0x1cac1f9815680af) (w 0xd04035c1bb00d6 0x8400f8057030a 0x138a02bc83f106a 0x28426c82a3036e))) (q (q (w 0x202c0dd806b006a 0x84015801f00ae 0x55202bc83f106a 0x1b6407984fd0e5e) (w 0x2fc00281e102e2 0xc6c26340058aca 0xb5431e844f011e 0x1662043c4dd0b0e)) (q (w 0xabc0438273000a 0xd429c87f10dd6 0x7c2bb84dd00ca 0x167c0dd85870056) (w 0x1601080570a9a 0x1b7402d81eb08d1 0x294267842104e2 0xd60d98067017e))))))) (q (q (q (q (q (q (w 0x122c22285c90325 0x53401c40578922 0x2fc2f44039819a 0xc7400c804680cf) (w 0x10742228471032a 0x1b8423584650122 0x143c7401980b6 0x15f402b8688808f)) (q (w 0x13403d82a30a6a 0x7c0358185036e 0x1ac0c281b70bd6 0xac00f8093106a) (w 0x11c00281250f7a 0x19c02481ec809b 0x6201ac1b3006a 0x13c42a78531093e))) (q (q (w 0x82429e406b8366 0x87a03dc5350092 0x6201cc8670072 0x660d981a70a02) (w 0xe400c83490525 0xc941ec83af068e 0x1ac03d80570d02 0x21741f781b3006a)) (q (w 0x19c13887a68033 0xcd43d340398366 0x20d400c80550072 0x4943de801f009a) (w 0x6602380050056 0xd42b8803f0b05 0x24c2b7403587de 0xe602380050f7a)))) (q (q (q (w 0x1ef4015801f0069 0xd60238005024a 0x65c02d80d30049 0x57421084110c52) (w 0x81c01a8135099a 0x4943de802b017e 0x960238019000a 0x2c024849f00b5)) (q (w 0x154a01ac1e507de 0x10440a5403f8fbe 0x1cd409e842101a6 0x1322026c115029a) (w 0x574238831503e6 0x133405884f50b8a 0x6140d9803f0f7a 0x35201ac7bd006a))) (q (q (w 0x1a2201fc57d0886 0x134210857f0bae 0x15f401f86e90e6a 0x2540d980350a92) (w 0xac00f8039004a 0x6400281250f7a 0x4b418e4025808e 0x119402484710916)) (q (w 0x139c013832700b6 0x1ef4015801f004a 0x66023801903ca 0x52c01983330b31) (w 0x104431480a507b2 0x137405481b30bae 0x49400c85270b3e 0x143de802b003e))))) (q (q (q (q (w 0x45443f82d6800b 0x66091803101ce 0x104431480cb05a5 0x1cd421080258bae) (w 0x16002883a804f 0x13c441402b811a 0x54c11082270372 0xce02c813b0026)) (q (w 0xca01ac24f02ed 0x8a2019c0590106 0x2c421d403990b2 0xe601c8375018e) (w 0x1084314809d05a9 0xe409584cd0316 0x7c01981070db2 0x74a01cc065000a))) (q (q (w 0x4400a82550172 0x1401a813b0072 0xddc0c5868e8023 0x14008855f0266) (w 0x1662008c02b0f7a 0x15dc01a80330fbe 0x7c01580110aca 0x4601487bd000a)) (q (w 0xa8c18387590181 0xc1c3ac81f70d7a 0x12c43ec40158d7a 0x11c41518035002a) (w 0x5600284cd0b8a 0x9cc30688630875 0xc1c14d8759002a 0x11c416a86bd0546)))) (q (q (q (w 0x108c2e2862908c2 0x19400f84cd0842 0x178a00ac005006a 0x148c0d784a9073e) (w 0x19400f80150a92 0x6bc0168420802b 0x540bc8527099a 0x194008802b07de)) (q (w 0x46014801f0f7a 0x2040c0803b0a8d 0x552009c01302a6 0xddc1f080f90502) (w 0x484040810b0386 0x14009843b0ad2 0x6040b980bc8027 0x149200ac2150102))) (q (q (w 0x4ec00a888b0162 0x4e0028013011a 0x18c039810510d9 0x1ba40f8820101a6) (w 0x3f409d80370002 0x4c07081cd011a 0x600887bd000a 0x4400080510055)) (q (w 0x3b410d80428003 0x19ec2054013800a 0x59c15f82ff05d6 0x5600280810192) (w 0x114116830f033d 0x14aa015c0150eea 0xa8c139852d01e2 0x1334210862905aa)))))) (q (q (q (q (q (w 0x194002801f0a46 0x2fc034812e805b 0x12fc016403386a6 0x23401580330136) (w 0x443de80050002 0x9cc0c6402d803e 0x15dc2938599006f 0x440158033005a)) (q (w 0x143de8001011a 0x4c425e402d803e 0x7c26681450b8a 0x171405d880a8073) (w 0x61401c803b899a 0x5406281df0026 0x1ef4000808d005a 0x149a008c011000a))) (q (q (w 0x1ef400080110076 0xfa401a81848003 0x6000873c8023 0x232009c14701c5) (w 0xa400ac0050016 0x1da016c0010053 0x2fc015810f015e 0x14016808d0066)) (q (w 0xfa40058184805b 0x42e9882e8067 0x6a40514035800a 0x7e4466815d0eee) (w 0x83c08780890602 0xd401587450072 0x4940148005011a 0x540c280210f7a)))) (q (q (q (w 0x15da002c85d0002 0x149c26e8599006e 0x1ef400f802d000a 0x641d80010042) (w 0x3ac030807f0679 0x3400c822f0112 0xc08a802f0272 0x2da002c1230002)) (q (w 0x17d404b809901d2 0x1e0178017000e 0x7d400282e70c6d 0x13742a683e902a2) (w 0x7d43de800705ba 0x1e3a003c0010006 0xa8c24c400d80da 0xc4002819b0616))) (q (q (w 0x6141f680010006 0x9c291400587d2 0x3415285830a92 0x1b4012844c801b) (w 0x153431c8527047a 0x1c002800d0b3e 0xc42f540058f7a 0x1e2003c3e9030a)) (q (w 0x5d411e845108ee 0xcdc45584b9000e 0x1427384d509ba 0xc1f481850f7a) (w 0x8443b040058002 0x1e2401180d10eea 0x440c283e7031e 0x1404683e9005e))))) (q (q (q (q (w 0x84a002c0010006 0x10c2003c0b3030e 0x1cdc16984c3055e 0x17140c2862908e2) (w 0xf9c14782890842 0x72c22d400d8e6a 0x116c06c8001115a 0xf2c02085f48023)) (q (w 0x4408a80e5039e 0x462428001024e 0x45441e8301000d 0x5608387f5000f) (w 0x46008802f0a65 0xde41f68107002a 0x20bc0008003000a 0x14e40088006802b))) (q (q (w 0xde41f680010006 0x5408380010006 0x542bb8683000a 0x241088678800b) (w 0x2b426f841b000f 0x2600083bf0306 0x60c056841b09a5 0x140538011877e)) (q (w 0x1401980010006 0x127403780b8800b 0x425680d7086e 0x65400d804a802b) (w 0x24430e82d50fc6 0x8d422581ef061a 0x6c410284db029e 0xb3c0ed815a802f)))) (q (q (q (w 0x2c00280010f6e 0x5600a882e8033 0x37400280bf02d5 0x134a00dc0010006) (w 0x29c18d81990456 0x40018015000a 0x12c426940158116 0x29c18d81990456)) (q (w 0x1b43c8401f800a 0x7e00f882e8047 0x4001827501c5 0x160c16e8016804b) (w 0xa942bc84f70a6a 0x15401183410f1e 0x7c0c280150f7a 0x5a200ac01f0fe2))) (q (q (w 0x7fc174818f06f6 0x1400080ed02f6 0x7740ea84d2802f 0x5e0008025002e) (w 0xc07a801309a5 0x4e000800503ce 0x7ea00ac08d0029 0x2f403e810905fe)) (q (w 0x25c02e401f800a 0x1164403801f00de 0x4001800501fe 0x4341038006803f) (w 0xc00280bf0036 0x6e00a80078002 0xbc0a1801d0251 0x7c0008003000a))))))))) (q (q (q (q (w 0x2d200dc0150036 0x1c41a6879f05fe 0x40018115000a 0x148c105856e803b) (w 0x7c3de82a50a92 0x19a2011c85d002a 0x137429386391142 0x5400f80230a9a)) (q (w 0x1409f80008047 0x8c00d8015003e 0x103c08e800e804b 0xc740068137031e) (w 0x6b40d58471004a 0x742b781850b8a 0xc00280170e6a 0x15242af80230002))) (q (q (w 0x1b400d84f70af2 0x7c3de82a50a46 0x1a0a006c85d002a 0x9cc0c682d90026) (w 0x13742cc85770a4e 0x1ef400d8023001a 0x29a006c015003e 0x40018009000e)) (q (w 0x10f44174007801a 0x340008003000e 0x40088002800f 0x260008053001a) (w 0x17c3e482fd0109 0x121408b80c30e5a 0x36c3cc804100ea 0x5240c3864f10ee)))) (q (w 0x134c01e881903ae 0x84002801d022a 0x3400c800b000e 0xbc00480010006) (w 0x480010006 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h59 h61 h95 h109 h117 h119 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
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
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2082594 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1500,(R (R Z3224 u125 125) u128 128),(R u1 Z8 1)⟩,⟨Z604,(R u98 Z1839 98),Z3826,Z604⟩,⟨(R u82 Z1011 82),(R u111 (R u109 Z2317 109) 111),Z4009,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),Z2793,(R Z4111 u103 103),(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1539,Z3463,(R u65 Z127 65)⟩,⟨Z722,(R u40 (R u8 Z2015 8) 40),Z3924,Z722⟩,⟨(R u82 Z1103 82),(R u117 Z2525 117),Z4037,(R u82 Z1103 82)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2947,(R Z4140 u112 112),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z1644,Z3577,(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨(R u82 Z901 82),(R u98 Z2148 98),Z3948,(R u82 Z901 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2642 u119 119) u123 123),Z4062,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1423,Z3003,Z4166,Z1423⟩⟩,⟨⟨Z512,(R u98 Z1732 98),Z3684,Z512⟩,⟨Z952,Z2233,(R Z3975 u79 79),Z952⟩,⟨Z1262,(R u117 Z2732 117),(R Z4082 u107 107),Z1262⟩,⟨Z1444,(R (R Z3119 u123 123) u128 128),Z1444,Z1444⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1514,Z3317,(R u65 Z26 65)⟩,⟨Z618,(R u117 (R u109 Z1886 109) 117),Z3849,Z618⟩,⟨Z1052,Z2341,Z4014,Z1052⟩,⟨(R u82 Z1325 82),(R (R (R Z2881 u24 24) u55 55) u64 64),(R Z4117 u107 107),(R u82 Z1325 82)⟩⟩,⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1545,Z3488,(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u40 Z2025 40),(R Z3929 u107 107),(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2577 82) 98),Z4043,(R u82 Z1113 82)⟩,⟨Z1394,(R (R Z2960 u123 123) u125 125),Z4148,Z1394⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1655 u95 95) u128 128),Z3613,(R u1 Z414 1)⟩,⟨(R u82 Z909 82),(R u98 Z2157 98),Z3955,(R u82 Z909 82)⟩,⟨Z1213,Z2652,(R Z4067 u103 103),Z1213⟩,⟨Z1427,Z3015,Z1427,Z1427⟩⟩,⟨⟨Z525,(R u98 Z1739 98),Z3722,Z525⟩,⟨Z962,Z2269,(R Z3980 u79 79),Z962⟩,⟨Z1268,(R (R (R u117 Z2747 117) u119 119) u125 125),Z4092,Z1268⟩,⟨(R u61 Z1457 61),(R u63 (R u61 Z3125 61) 63),(R u61 Z1457 61),(R u61 Z1457 61)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1529,Z3333,(R u65 Z30 65)⟩,⟨Z632,(R u98 Z1937 98),Z3864,Z632⟩,⟨(R u117 Z1059 117),Z2345,Z4021,(R u117 Z1059 117)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4122 u107 107),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1552,Z3498,(R u65 Z231 65)⟩,⟨(R (R (R Z827 u72 72) u79 79) u112 112),(R u109 Z2096 109),Z3936,(R (R (R Z827 u72 72) u79 79) u112 112)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2594,Z4050,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩,⟨Z1401,Z2966,Z4154,Z1401⟩⟩,⟨⟨(R u65 Z446 65),(R u34 (R u1 Z1668 1) 34),Z3618,(R u65 Z446 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2163 98),(R Z3964 u79 79),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1226,Z2681,Z4072,Z1226⟩,⟨Z1432,(R (R Z3092 u59 59) u64 64),Z1432,Z1432⟩⟩,⟨⟨Z546,Z1746,Z3758,Z546⟩,⟨Z967,(R u111 (R u109 Z2303 109) 111),Z3987,Z967⟩,⟨Z1277,(R (R (R u117 Z2752 117) u119 119) u125 125),Z4100,Z1277⟩,⟨Z1479,(R u61 Z3183 61),Z1479,Z1479⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z1534,Z3341,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u109 Z664 109),(R Z1955 u104 104),Z3918,(R u109 Z664 109)⟩,⟨(R u117 Z1069 117),(R u109 Z2364 109),Z4030,(R u117 Z1069 117)⟩,⟨Z1369,(R u61 Z2918 61),(R Z4135 u112 112),Z1369⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3543,(R u65 Z239 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z2122 34),(R Z3940 u79 79),(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R (R Z2620 u55 55) u59 59),(R Z4056 u112 112),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨Z1412,Z2995,Z4162,Z1412⟩⟩,⟨⟨Z486,(R u98 (R u65 Z1695 65) 98),Z3633,Z486⟩,⟨Z948,Z2223,(R (R Z3969 u79 79) u103 103),Z948⟩,⟨(R Z1233 u72 72),Z2693,Z4077,(R Z1233 u72 72)⟩,⟨Z1438,(R (R Z3096 u59 59) u64 64),Z1438,Z1438⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z1794 u103 103) u107 107),Z3763,(R Z588 u16 16)⟩,⟨(R u82 Z998 82),(R u109 Z2309 109),(R Z3994 u103 103),(R u82 Z998 82)⟩,⟨Z1286,(R u117 Z2783 117),(R Z4106 u103 103),Z1286⟩,⟨(R (R Z1495 u95 95) u125 125),Z3220,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1503,(R (R Z3225 u125 125) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z612 u68 68),(R (R Z1850 u68 68) u104 104),Z3829,(R Z612 u68 68)⟩,⟨(R Z1021 u68 68),(R u109 Z2320 109),Z4010,(R Z1021 u68 68)⟩,⟨(R u82 Z1319 82),Z2794,(R Z4112 u103 103),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1540,Z3464,(R u65 Z128 65)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u40 Z2019 40),Z3925,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R u82 Z1107 82),Z2538,(R Z4038 u103 103),(R u82 Z1107 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2948,Z4142,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z1646,Z3578,(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨(R u82 Z902 82),(R u98 Z2151 98),(R Z3949 u103 103),(R u82 Z902 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2645 u119 119) u123 123),Z4063,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1424,Z3004,Z4167,Z1424⟩⟩,⟨⟨Z518,(R u98 Z1735 98),Z3686,Z518⟩,⟨Z953,Z2242,(R Z3977 u79 79),Z953⟩,⟨Z1264,(R u117 Z2733 117),(R Z4085 u112 112),Z1264⟩,⟨Z1446,(R (R Z3120 u123 123) u128 128),Z1446,Z1446⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1516,Z3319,(R u65 Z27 65)⟩,⟨Z619,(R u117 (R u109 Z1898 109) 117),Z3858,Z619⟩,⟨(R u117 Z1053 117),Z2342,Z4015,(R u117 Z1053 117)⟩,⟨(R u82 Z1329 82),Z2898,(R Z4118 u107 107),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z221 65),Z1546,Z3489,(R u65 Z221 65)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u40 (R u8 Z2026 8) 40),(R Z3931 u112 112),(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2583 82) 98),Z4044,(R u82 Z1115 82)⟩,⟨Z1395,(R (R Z2961 u123 123) u125 125),Z4150,Z1395⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1656 u95 95) u128 128),Z3614,(R u1 Z424 1)⟩,⟨(R u82 Z910 82),(R u98 Z2158 98),Z3957,(R u82 Z910 82)⟩,⟨Z1215,Z2678,(R Z4068 u107 107),Z1215⟩,⟨Z1428,Z3016,Z1428,Z1428⟩⟩,⟨⟨Z530,(R u98 Z1740 98),Z3724,Z530⟩,⟨Z963,(R (R Z2271 u107 107) u112 112),Z3982,Z963⟩,⟨Z1271,(R (R (R u117 Z2748 117) u119 119) u125 125),Z4096,Z1271⟩,⟨(R u61 Z1466 61),(R u63 (R u61 Z3128 61) 63),(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1530,Z3335,(R u65 Z31 65)⟩,⟨Z652,(R u98 Z1938 98),Z3866,Z652⟩,⟨Z1063,(R u109 Z2361 109),(R Z4022 u103 103),Z1063⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4123 u107 107),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z232 65),Z1606,Z3536,(R u65 Z232 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u109 Z2109 109),Z3937,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),Z2604,Z4052,(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1404,Z2990,Z4155,Z1404⟩⟩,⟨⟨(R u65 Z447 65),(R u98 (R u65 Z1689 65) 98),Z3619,(R u65 Z447 65)⟩,⟨Z917,(R (R Z2193 u47 47) u59 59),(R Z3965 u79 79),Z917⟩,⟨(R Z1229 u72 72),Z2682,Z4073,(R Z1229 u72 72)⟩,⟨Z1433,(R (R Z3093 u59 59) u64 64),Z1433,Z1433⟩⟩,⟨⟨(R (R Z560 u79 79) u107 107),Z1763,Z3760,(R (R Z560 u79 79) u107 107)⟩,⟨(R u18 Z972 18),(R u111 (R u109 Z2304 109) 111),Z3988,(R u18 Z972 18)⟩,⟨Z1280,Z2753,Z4102,Z1280⟩,⟨Z1481,(R u61 Z3184 61),Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1535,Z3352,(R u1 Z104 1)⟩,⟨Z700,(R u40 Z1959 40),(R Z3919 u79 79),Z700⟩,⟨Z1070,(R u109 Z2365 109),Z4031,Z1070⟩,⟨Z1370,(R u61 Z2919 61),(R Z4137 u112 112),Z1370⟩⟩,⟨⟨Z244,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3561,Z244⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z2135 34),Z3942,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1156,Z2624,Z4058,Z1156⟩,⟨Z1413,Z2997,Z4163,Z1413⟩⟩,⟨⟨Z497,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3639,Z497⟩,⟨Z949,Z2224,(R (R Z3970 u79 79) u107 107),Z949⟩,⟨(R Z1234 u72 72),Z2695,Z4078,(R Z1234 u72 72)⟩,⟨Z1439,Z3111,Z1439,Z1439⟩⟩,⟨⟨Z597,(R (R Z1798 u103 103) u107 107),Z3764,Z597⟩,⟨(R u82 Z1000 82),(R u109 Z2311 109),(R Z3996 u107 107),(R u82 Z1000 82)⟩,⟨(R u18 Z1297 18),(R u117 Z2787 117),(R Z4107 u103 103),(R u18 Z1297 18)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3221,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1504,(R (R Z3226 u125 125) u128 128),(R u65 Z24 65)⟩,⟨(R Z615 u68 68),Z1852,Z3830,(R Z615 u68 68)⟩,⟨Z1023,(R (R u109 Z2327 109) u125 125),Z4011,Z1023⟩,⟨(R u82 Z1322 82),Z2799,(R Z4113 u103 103),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1541,Z3465,(R u65 Z129 65)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u40 (R u8 Z2020 8) 40),Z3927,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨(R u82 Z1108 82),(R u34 (R u18 Z2557 18) 34),(R Z4039 u107 107),(R u82 Z1108 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2958,Z4146,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z1649,Z3579,(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨(R u82 Z906 82),(R u98 Z2152 98),(R Z3950 u107 107),(R u82 Z906 82)⟩,⟨Z1210,(R (R Z2646 u119 119) u123 123),Z4064,Z1210⟩,⟨Z1425,Z3010,Z1425,Z1425⟩⟩,⟨⟨Z519,(R u98 Z1736 98),Z3716,Z519⟩,⟨Z960,(R Z2249 u36 36),(R Z3978 u79 79),Z960⟩,⟨Z1265,(R u117 Z2736 117),(R Z4086 u112 112),Z1265⟩,⟨Z1447,(R (R Z3122 u123 123) u128 128),Z1447,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1527,Z3327,(R u65 Z28 65)⟩,⟨Z620,(R u40 (R u34 Z1916 34) 40),Z3860,Z620⟩,⟨Z1057,Z2343,Z4016,Z1057⟩,⟨(R u82 Z1332 82),(R (R (R Z2906 u104 104) u119 119) u128 128),(R Z4120 u107 107),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z226 65),Z1547,Z3495,(R u65 Z226 65)⟩,⟨Z815,(R u40 (R u8 Z2031 8) 40),Z3933,Z815⟩,⟨(R u82 Z1120 82),(R u98 (R u82 Z2586 82) 98),Z4046,(R u82 Z1120 82)⟩,⟨Z1399,(R (R Z2964 u123 123) u125 125),Z4151,Z1399⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1657 u95 95) u128 128),Z3616,(R u65 Z440 65)⟩,⟨(R u82 Z912 82),(R u98 Z2160 98),(R Z3962 u79 79),(R u82 Z912 82)⟩,⟨Z1217,Z2679,(R Z4070 u112 112),Z1217⟩,⟨Z1429,Z3017,Z1429,Z1429⟩⟩,⟨⟨Z531,(R u98 Z1742 98),Z3726,Z531⟩,⟨Z964,(R (R Z2272 u107 107) u112 112),Z3984,Z964⟩,⟨Z1273,(R (R (R u117 Z2750 117) u119 119) u125 125),Z4097,Z1273⟩,⟨(R u61 Z1467 61),(R u63 (R u61 Z3137 61) 63),(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1532,Z3337,(R u65 Z32 65)⟩,⟨(R u109 Z654 109),(R u98 Z1948 98),Z3868,(R u109 Z654 109)⟩,⟨(R u117 Z1064 117),(R u109 Z2362 109),(R Z4025 u112 112),(R u117 Z1064 117)⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R Z2911 u104 104) u128 128),(R Z4133 u112 112),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1627 u16 16) u24 24) u31 31),Z3540,(R u65 Z233 65)⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2114 u107 107),Z3938,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R (R Z2616 u55 55) u59 59),(R Z4053 u103 103),(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1406,Z2992,Z4156,Z1406⟩⟩,⟨⟨(R u65 Z449 65),(R u98 (R u65 Z1692 65) 98),Z3620,(R u65 Z449 65)⟩,⟨Z935,(R (R Z2195 u47 47) u59 59),(R Z3966 u79 79),Z935⟩,⟨(R Z1231 u72 72),Z2690,Z4075,(R Z1231 u72 72)⟩,⟨Z1436,(R (R Z3094 u59 59) u64 64),Z1436,Z1436⟩⟩,⟨⟨(R (R Z564 u79 79) u107 107),Z1764,Z3761,(R (R Z564 u79 79) u107 107)⟩,⟨(R u18 (R u4 Z984 4) 18),(R u111 (R u109 Z2306 109) 111),Z3992,(R u18 (R u4 Z984 4) 18)⟩,⟨Z1282,(R u117 Z2781 117),(R (R Z4103 u103 103) u107 107),Z1282⟩,⟨Z1490,(R u61 Z3187 61),Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1536,Z3439,(R u65 Z125 65)⟩,⟨Z701,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3921,Z701⟩,⟨Z1076,(R (R (R Z2458 u16 16) u47 47) u64 64),Z4034,Z1076⟩,⟨Z1375,Z2922,(R Z4138 u112 112),Z1375⟩⟩,⟨⟨Z281,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3572,Z281⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2137 34),Z3944,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2630,Z4059,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1418,Z2998,Z4164,Z1418⟩⟩,⟨⟨Z498,(R u98 Z1730 98),Z3641,Z498⟩,⟨Z950,Z2229,(R (R Z3972 u79 79) u112 112),Z950⟩,⟨Z1235,Z2696,(R Z4079 u103 103),Z1235⟩,⟨Z1440,Z3112,Z1440,Z1440⟩⟩,⟨⟨Z598,(R u98 Z1827 98),Z3784,Z598⟩,⟨(R u82 Z1007 82),(R u111 (R u109 Z2313 109) 111),(R Z4000 u112 112),(R u82 Z1007 82)⟩,⟨(R u18 Z1299 18),(R u117 Z2788 117),(R Z4108 u103 103),(R u18 Z1299 18)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3222,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1512,(R (R Z3227 u125 125) u128 128),(R u65 Z25 65)⟩,⟨(R Z616 u68 68),(R (R Z1877 u45 45) u53 53),Z3848,(R Z616 u68 68)⟩,⟨Z1051,Z2329,Z4012,Z1051⟩,⟨(R u82 Z1323 82),Z2805,(R (R Z4115 u107 107) u112 112),(R u82 Z1323 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1542,Z3467,(R u65 Z130 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u40 (R u8 Z2021 8) 40),(R Z3928 u103 103),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1109 82),(R u34 (R u18 Z2561 18) 34),(R Z4041 u112 112),(R u82 Z1109 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),Z4147,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1654 u95 95) u128 128),Z3582,(R u1 Z411 1)⟩,⟨(R u82 Z907 82),(R u98 Z2154 98),(R Z3952 u112 112),(R u82 Z907 82)⟩,⟨Z1212,Z2647,Z4066,Z1212⟩,⟨Z1426,Z3013,Z1426,Z1426⟩⟩,⟨⟨Z522,(R u98 Z1737 98),Z3719,Z522⟩,⟨Z961,Z2265,(R Z3979 u79 79),Z961⟩,⟨Z1267,(R u117 Z2745 117),Z4090,Z1267⟩,⟨(R u61 Z1456 61),(R Z3123 u128 128),(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1528,Z3328,(R u65 Z29 65)⟩,⟨Z621,(R u98 Z1936 98),Z3861,Z621⟩,⟨(R u117 Z1058 117),Z2344,Z4019,(R u117 Z1058 117)⟩,⟨Z1341,(R (R Z2907 u119 119) u128 128),(R Z4121 u107 107),Z1341⟩⟩,⟨⟨(R u65 Z227 65),Z1551,Z3496,(R u65 Z227 65)⟩,⟨(R (R (R Z825 u72 72) u79 79) u112 112),Z2064,Z3934,(R (R (R Z825 u72 72) u79 79) u112 112)⟩,⟨Z1129,(R u98 (R u82 Z2587 82) 98),Z4048,Z1129⟩,⟨Z1400,Z2965,Z4152,Z1400⟩⟩,⟨⟨(R u65 Z443 65),(R u34 (R u1 Z1666 1) 34),Z3617,(R u65 Z443 65)⟩,⟨(R u82 Z914 82),(R u98 Z2161 98),(R Z3963 u79 79),(R u82 Z914 82)⟩,⟨Z1223,Z2680,Z4071,Z1223⟩,⟨Z1430,Z3071,Z1430,Z1430⟩⟩,⟨⟨Z541,(R u98 (R Z1745 u66 66) 98),Z3756,Z541⟩,⟨Z966,(R (R Z2274 u107 107) u112 112),Z3986,Z966⟩,⟨Z1274,(R (R u117 Z2751 117) u125 125),Z4098,Z1274⟩,⟨Z1478,Z3177,Z1478,Z1478⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1533,Z3339,(R (R u65 Z34 65) u66 66)⟩,⟨(R u109 Z663 109),(R u98 Z1950 98),Z3881,(R u109 Z663 109)⟩,⟨(R u117 Z1065 117),(R u109 Z2363 109),Z4027,(R u117 Z1065 117)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2912,(R Z4134 u112 112),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z237 65),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3542,(R u65 Z237 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z2119 34),Z3939,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R (R Z2619 u55 55) u59 59),(R Z4054 u107 107),(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1411,Z2994,Z4157,Z1411⟩⟩,⟨⟨(R u65 Z452 65),(R u98 (R u65 Z1694 65) 98),Z3632,(R u65 Z452 65)⟩,⟨Z941,(R (R Z2196 u47 47) u59 59),(R Z3968 u79 79),Z941⟩,⟨(R Z1232 u72 72),Z2691,Z4076,(R Z1232 u72 72)⟩,⟨Z1437,(R Z3095 u59 59),Z1437,Z1437⟩⟩,⟨⟨Z565,Z1782,Z3762,Z565⟩,⟨(R u82 Z997 82),(R u109 Z2307 109),(R Z3993 u103 103),(R u82 Z997 82)⟩,⟨Z1285,(R u117 Z2782 117),(R (R Z4105 u103 103) u112 112),Z1285⟩,⟨(R Z1494 u95 95),Z3196,(R Z1494 u95 95),(R Z1494 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1538,Z3460,(R u65 Z126 65)⟩,⟨Z713,(R u40 Z2014 40),Z3923,Z713⟩,⟨(R u18 Z1081 18),Z2488,Z4035,(R u18 Z1081 18)⟩,⟨Z1381,(R u61 Z2931 61),(R Z4139 u112 112),Z1381⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),Z1643,Z3575,(R (R Z296 u66 66) u72 72)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2145 98),Z3945,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2641 u119 119) u123 123),Z4061,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1421,Z3001,Z4165,Z1421⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1731 98),Z3670,(R Z510 u66 66)⟩,⟨Z951,Z2230,(R Z3974 u79 79),Z951⟩,⟨Z1260,Z2699,(R Z4080 u103 103),Z1260⟩,⟨Z1441,(R (R Z3118 u123 123) u128 128),Z1441,Z1441⟩⟩,⟨⟨Z603,(R u98 Z1828 98),Z3787,Z603⟩,⟨(R u82 Z1009 82),(R u111 (R u109 Z2315 109) 111),Z4006,(R u82 Z1009 82)⟩,⟨(R u18 Z1303 18),(R u117 Z2789 117),(R Z4110 u103 103),(R u18 Z1303 18)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3223,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
