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
private def s2575103 : Store4 := (node (node (node (node (node (lf 155659) (lf 106115557187757) (lf 3514795) (lf 155659)) (node (lf 100615985488007) (lf 6510207053) (lf 86871619387416) (lf 100615985488007)) (node (lf 1384611) (lf 14832787611) (lf 13087752250) (lf 1384611)) (node (lf 12685058197) (lf 16980484269) (lf 136355683172466) (lf 12685058197))) (node (node (lf 13355835527) (lf 175926223011896) (lf 3359031) (lf 13355835527)) (node (lf 10671595675) (lf 1744981) (lf 123155772080156) (lf 10671595675)) (node (lf 1384489) (lf 16980353229) (lf 12885737536) (lf 1384489)) (node (lf 35737953558553) (lf 66528306159701) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 5570453523) (lf 1630403) (lf 3457359) (lf 5570453523)) (node (lf 103914386186389) (lf 119311441748167) (lf 136350046027806) (lf 103914386186389)) (node (lf 11879686315) (lf 1859683) (lf 15033172046) (lf 11879686315)) (node (lf 136901614280857) (lf 1693419988130136120) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 47830836387863) (lf 56630687948871) (lf 3539303) (lf 47830836387863)) (node (lf 123705863954585) (lf 123709622509769) (lf 639022) (lf 123705863954585)) (node (lf 133602945179827) (lf 128108407095464) (lf 133055940280416) (lf 133602945179827)) (node (lf 103916399583387) (lf 139104664527037) (lf 103916399583387) (lf 103916399583387)))) (node (node (node (lf 1335431) (lf 103916399599773) (lf 3473695) (lf 1335431)) (node (lf 6715326495144419672198) (lf 925775) (lf 10201186328) (lf 6715326495144419672198)) (node (lf 1876137) (lf 14765670554) (lf 12483076154) (lf 1876137)) (node (lf 1499191) (lf 1990771) (lf 1499191) (lf 1499191))) (node (node (lf 891803995751956615) (lf 175926223011896) (lf 3350935) (lf 891803995751956615)) (node (lf 12550643867) (lf 16443416787) (lf 10940039198) (lf 12550643867)) (node (lf 15637749927) (lf 123709890928797) (lf 639043) (lf 15637749927)) (node (lf 66524279021593) (lf 136905641320629) (lf 66524279021593) (lf 66524279021593))) (node (node (lf 10403111059) (lf 1459221260487196738) (lf 3359063) (lf 10403111059)) (node (lf 1302559) (lf 972895731106496662) (lf 12483584058) (lf 1302559)) (node (lf 15906250925) (lf 893029) (lf 917582) (lf 15906250925)) (node (lf 136901614182553) (lf 136905573990584) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 47830836371463) (lf 15638012103) (lf 3482023) (lf 47830836371463)) (node (lf 123708011454617) (lf 119311441666201) (lf 13087719478) (lf 123708011454617)) (node (lf 133602945163411) (lf 15906660555) (lf 917605) (lf 133602945163411)) (node (lf 103366643761306) (lf 139104597409980) (lf 103366643761306) (lf 103366643761306)))) (node (node (node (lf 1597579) (lf 139101174472877) (lf 3260709) (lf 1597579)) (node (lf 972865490711134356) (lf 12470512450370236071954) (lf 10201464856) (lf 972865490711134356)) (node (lf 1026919682631073954) (lf 68725987057693) (lf 133053390143546) (lf 1026919682631073954)) (node (lf 101717107957911) (lf 63228563054643) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 13624270987) (lf 106115288670369) (lf 3506497) (lf 13624270987)) (node (lf 10671579275) (lf 16443482325) (lf 13087522846) (lf 10671579275)) (node (lf 1400875) (lf 9298167940976408625308) (lf 1876163) (lf 1400875)) (node (lf 106115288719529) (lf 139104933028021) (lf 106115288719529) (lf 106115288719529))) (node (node (lf 14161240211) (lf 1679561) (lf 3375457) (lf 14161240211)) (node (lf 19193389082) (lf 66526426882133) (lf 14362632278) (lf 19193389082)) (node (lf 20267261990) (lf 1941733) (lf 123159664394326) (lf 20267261990)) (node (lf 1531963) (lf 1024059) (lf 1531963) (lf 1531963))) (node (node (lf 87421443301511) (lf 1679563) (lf 3424633) (lf 87421443301511)) (node (lf 352291) (lf 136903762026649) (lf 12214640694) (lf 352291)) (node (lf 8929061900174174208146) (lf 1859755) (lf 16912449637) (lf 8929061900174174208146)) (node (lf 35738222026781) (lf 3162371) (lf 35738222026781) (lf 35738222026781)))) (node (node (node (lf 1105927) (lf 7084401006900703232156) (lf 3457327) (lf 1105927)) (node (lf 1269787) (lf 14430134419) (lf 86871887822876) (lf 1269787)) (node (lf 30239724199943) (lf 16980386013) (lf 12885540928) (lf 30239724199943)) (node (lf 101167352037526) (lf 134156727894194) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 9597698182) (lf 106115221553312) (lf 3342661) (lf 9597698182)) (node (lf 6862900449933387776138) (lf 1540279456911474758) (lf 15369224222) (lf 6862900449933387776138)) (node (lf 12550774955) (lf 15101296856) (lf 16241279043) (lf 12550774955)) (node (lf 136901614297257) (lf 9298276040562678857908) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 954862087519248530) (lf 1876173) (lf 3539297) (lf 954862087519248530)) (node (lf 87971601760398) (lf 66526963769369) (lf 1335408) (lf 87971601760398)) (node (lf 32439284441139) (lf 1612345298024710182) (lf 138552827412566) (lf 32439284441139)) (node (lf 3959840795) (lf 8389566557) (lf 3959840795) (lf 3959840795))) (node (node (lf 118209782161559) (lf 14832738507) (lf 3244411) (lf 118209782161559)) (node (lf 1400995) (lf 136903761928345) (lf 136351656640566) (lf 1400995)) (node (lf 12685058227) (lf 1941613) (lf 16912449638) (lf 12685058227)) (node (lf 68723839311917) (lf 3326211) (lf 68723839311917) (lf 68723839311917))))) (node (node (node (node (lf 9518817198302440800262) (lf 106115557187741) (lf 3547567) (lf 9518817198302440800262)) (node (lf 118208171532423) (lf 7583948877) (lf 100065759117336) (lf 118208171532423)) (node (lf 1482915) (lf 14832722075) (lf 12482887738) (lf 1482915)) (node (lf 16443220149) (lf 139104127393965) (lf 138554706460786) (lf 16443220149))) (node (node (lf 11208417415) (lf 175926223011896) (lf 3424567) (lf 11208417415)) (node (lf 10537361555) (lf 5973385299) (lf 10469818396) (lf 10537361555)) (node (lf 3825541159) (lf 14832738461) (lf 12885819456) (lf 3825541159)) (node (lf 66524816023607) (lf 68727597867093) (lf 66524816023607) (lf 66524816023607))) (node (node (lf 10134659219) (lf 1663171) (lf 3490127) (lf 10134659219)) (node (lf 103914654638229) (lf 119311441748119) (lf 138549069316126) (lf 103914654638229)) (node (lf 12684992683) (lf 13060808269526108487714) (lf 827470) (lf 12684992683)) (node (lf 106115288604825) (lf 1693419987324829752) (lf 106115288604825) (lf 106115288604825))) (node (node (lf 47832447000599) (lf 118210990497927) (lf 3285391) (lf 47832447000599)) (node (lf 123708011454623) (lf 136904298930391) (lf 917550) (lf 123708011454623)) (node (lf 133603213615283) (lf 1941731) (lf 136354475212896) (lf 133603213615283)) (node (lf 102816351084699) (lf 139104664395965) (lf 102816351084699) (lf 102816351084699)))) (node (node (node (lf 1597575) (lf 139100906021037) (lf 3490079) (lf 1597575)) (node (lf 7895918115861830975622) (lf 925793) (lf 117657945423896) (lf 7895918115861830975622)) (node (lf 1482925) (lf 14765605018) (lf 15369453626) (lf 1482925)) (node (lf 1396146674501828630) (lf 7852679251) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 2885902347) (lf 106115557171377) (lf 3375425) (lf 2885902347)) (node (lf 102815008776339) (lf 14832836821) (lf 100066161770526) (lf 102815008776339)) (node (lf 12416589993) (lf 139103322218701) (lf 1597518) (lf 12416589993)) (node (lf 106115288719541) (lf 139104664576213) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 12013723795) (lf 1646787) (lf 3424599) (lf 12013723795)) (node (lf 157232243359766) (lf 118761685827734) (lf 12886237248) (lf 157232243359766)) (node (lf 15906349229) (lf 958565) (lf 16241279054) (lf 15906349229)) (node (lf 7084382990303170461848) (lf 136904768684216) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 47832447049751) (lf 15638143177) (lf 3539313) (lf 47832447049751)) (node (lf 864779649745649816) (lf 136903762043033) (lf 12214452278) (lf 864779649745649816)) (node (lf 133603213598867) (lf 15906660523) (lf 1876080) (lf 133603213598867)) (node (lf 846779546229620890) (lf 139104597278908) (lf 846779546229620890) (lf 846779546229620890)))) (node (node (node (lf 1335443) (lf 139101174472861) (lf 3326245) (lf 1335443)) (node (lf 972878684850667668) (lf 14430150867) (lf 133051108442136) (lf 972878684850667668)) (node (lf 1368103) (lf 12839492372788570325020) (lf 136351925076026) (lf 1368103)) (node (lf 100617327796375) (lf 134706483716275) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 11476885643) (lf 106115490054320) (lf 3522881) (lf 11476885643)) (node (lf 12550660251) (lf 14832803989) (lf 10603839518) (lf 12550660251)) (node (lf 32438747504683) (lf 1843297) (lf 1597542) (lf 32438747504683)) (node (lf 106115288719513) (lf 9298276040563618513076) (lf 106115288719513) (lf 106115288719513))) (node (node (lf 14161436819) (lf 1745097) (lf 3440993) (lf 14161436819)) (node (lf 19193389078) (lf 66526963769431) (lf 15033720928) (lf 19193389078)) (node (lf 166029410254886) (lf 2007269) (lf 14362214486) (lf 166029410254886)) (node (lf 4094124075) (lf 942139) (lf 4094124075) (lf 4094124075))) (node (node (lf 100615985504407) (lf 1663115) (lf 3449251) (lf 100615985504407)) (node (lf 417827) (lf 136904298930377) (lf 15369420854) (lf 417827)) (node (lf 7852171315) (lf 1663147) (lf 917606) (lf 7852171315)) (node (lf 68723839311931) (lf 3187075) (lf 68723839311931) (lf 68723839311931)))) (node (node (node (lf 2617434119) (lf 9298023808193998979228) (lf 3506479) (lf 2617434119)) (node (lf 17044376608787) (lf 133605092909203) (lf 102265050841116) (lf 17044376608787)) (node (lf 56628540203047) (lf 15101304989) (lf 117660629778496) (lf 56628540203047)) (node (lf 100617260679318) (lf 134156727763122) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 10604372106) (lf 614467) (lf 3162443) (lf 10604372106)) (node (lf 1286173) (lf 1540279456911474710) (lf 10604036126) (lf 1286173)) (node (lf 12550758539) (lf 123709823844512) (lf 16241942642) (lf 12550758539)) (node (lf 136901614297241) (lf 2039929) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 954862087519273109) (lf 1876181) (lf 3228003) (lf 954862087519273109)) (node (lf 87421510402190) (lf 123709622509781) (lf 16241279011) (lf 87421510402190)) (node (lf 32439284424723) (lf 1908841) (lf 15369764960) (lf 32439284424723)) (node (lf 3959775259) (lf 8389566525) (lf 3959775259) (lf 3959775259))) (node (node (lf 100615985488019) (lf 15906480331) (lf 3342715) (lf 100615985488019)) (node (lf 1466531) (lf 8265118743802991411352) (lf 138550679928886) (lf 1466531)) (node (lf 16443154611) (lf 68727060930637) (lf 16241279088) (lf 16443154611)) (node (lf 68723839311901) (lf 3350935) (lf 68723839311901) (lf 68723839311901))))) (node (node (node (node (lf 1138823) (lf 139101174472891) (lf 3359007) (lf 1138823)) (node (lf 118209782210711) (lf 7584096335) (lf 102264782405656) (lf 118209782210711)) (node (lf 1417385) (lf 14161633435) (lf 117660227125306) (lf 1417385)) (node (lf 16443154581) (lf 1135037413527748780) (lf 138555109113976) (lf 16443154581))) (node (node (lf 13355901063) (lf 21475369020) (lf 3506487) (lf 13355901063)) (node (lf 102814874558603) (lf 14564368595) (lf 10469900316) (lf 102814874558603)) (node (lf 11879653543) (lf 16980353181) (lf 136352327729216) (lf 11879653543)) (node (lf 66524279136281) (lf 68727597867061) (lf 66524279136281) (lf 66524279136281))) (node (node (lf 10403094675) (lf 1728707) (lf 3539279) (lf 10403094675)) (node (lf 121508719730837) (lf 118761685926086) (lf 12215148598) (lf 121508719730837)) (node (lf 15906218155) (lf 1089996469384528034) (lf 1876046) (lf 15906218155)) (node (lf 136902151184553) (lf 136905574121688) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 47830836371475) (lf 109964519030918) (lf 3375473) (lf 47830836371475)) (node (lf 123705863938201) (lf 123709622509721) (lf 102266795671606) (lf 123705863938201)) (node (lf 102816619585683) (lf 1941707) (lf 138553498501216) (lf 102816619585683)) (node (lf 103366643826858) (lf 139104127525053) (lf 103366643826858) (lf 103366643826858)))) (node (node (node (lf 1204363) (lf 139100906021021) (lf 3522847) (lf 1204363)) (node (lf 7896026202252887867526) (lf 1728595) (lf 123155503644696) (lf 7896026202252887867526)) (node (lf 1876141) (lf 14094516378) (lf 12483084346) (lf 1876141)) (node (lf 1396146674501730326) (lf 7852679219) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 5033385995) (lf 106115557171361) (lf 3440961) (lf 5033385995)) (node (lf 10671579283) (lf 16443449557) (lf 102265185058846) (lf 10671579283)) (node (lf 15637815465) (lf 123709890863261) (lf 14362894422) (lf 15637815465)) (node (lf 101717107974297) (lf 139104664576181) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 14161207443) (lf 1679555) (lf 3539287) (lf 14161207443)) (node (lf 157232243359766) (lf 118211594469526) (lf 1597603) (lf 157232243359766)) (node (lf 166029410254886) (lf 1876195) (lf 16643981390) (lf 166029410254886)) (node (lf 9150418326558640242840) (lf 1121530463204868280) (lf 9150418326558640242840) (lf 9150418326558640242840))) (node (node (lf 87421443301523) (lf 1663051) (lf 3252619) (lf 87421443301523)) (node (lf 1008894837821505688) (lf 136904298930389) (lf 117659958689846) (lf 1008894837821505688)) (node (lf 6863008549520194945170) (lf 15906463915) (lf 16242221170) (lf 6863008549520194945170)) (node (lf 102816283967642) (lf 139104060407996) (lf 102816283967642) (lf 102816283967642)))) (node (node (node (lf 1597587) (lf 139100905971869) (lf 3359023) (lf 1597587)) (node (lf 972878685320454294) (lf 133605092925651) (lf 136349643374616) (lf 972878685320454294)) (node (lf 30239724216359) (lf 15101305045) (lf 138550948364346) (lf 30239724216359)) (node (lf 101167352135846) (lf 134706483585203) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 13624369291) (lf 106115490054304) (lf 3178821) (lf 13624369291)) (node (lf 12550627475) (lf 9003002018649834406036) (lf 117658348077086) (lf 12550627475)) (node (lf 32438747488267) (lf 193520556802136) (lf 917571) (lf 32438747488267)) (node (lf 136902151184567) (lf 9150688575524852891828) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 7748434236364146507923) (lf 1876169) (lf 3490145) (lf 7748434236364146507923)) (node (lf 87971601793174) (lf 53332287348761) (lf 835619) (lf 87971601793174)) (node (lf 11879678120) (lf 1612345848116297798) (lf 133055269191766) (lf 11879678120)) (node (lf 4094124059) (lf 207816020082746) (lf 4094124059) (lf 4094124059))) (node (node (lf 100615582834823) (lf 630859) (lf 3539321) (lf 100615582834823)) (node (lf 811043) (lf 123709622395033) (lf 12214648886) (lf 811043)) (node (lf 4094107701) (lf 15235375275) (lf 16241279078) (lf 4094107701)) (node (lf 68723570860061) (lf 3227907) (lf 68723570860061) (lf 68723570860061)))) (node (node (node (lf 10134610055) (lf 1581121) (lf 3522863) (lf 10134610055)) (node (lf 17044376608779) (lf 16309182611) (lf 105563585773596) (lf 17044376608779)) (node (lf 100616656707719) (lf 16980353237) (lf 123158187999296) (lf 100616656707719)) (node (lf 1515577) (lf 133605831098546) (lf 1515577) (lf 1515577))) (node (node (lf 10604372102) (lf 680003) (lf 3244363) (lf 10604372102)) (node (lf 103914654638235) (lf 1540279456911376406) (lf 10604118046) (lf 103914654638235)) (node (lf 837764100167843978) (lf 15101296800) (lf 16913031292) (lf 837764100167843978)) (node (lf 106115288703129) (lf 1693419988130267224) (lf 106115288703129) (lf 106115288703129))) (node (node (lf 1237015) (lf 1026937276964864194) (lf 3359079) (lf 1237015)) (node (lf 123705863954589) (lf 136903762043093) (lf 16241680498) (lf 123705863954589)) (node (lf 92487031319405306755432466) (lf 66528037642343) (lf 15033221216) (lf 92487031319405306755432466)) (node (lf 103916399648939) (lf 8389369917) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 118208171532435) (lf 15906611405) (lf 3383707) (lf 118208171532435)) (node (lf 1859747) (lf 9150593986187708924056) (lf 105565599039546) (lf 1859747)) (node (lf 12685090997) (lf 68727060930605) (lf 16643981424) (lf 12685090997)) (node (lf 95509714816837451367415836) (lf 3449251) (lf 95509714816837451367415836) (lf 95509714816837451367415836))))) (node (node (node (node (lf 1204359) (lf 139100906021045) (lf 3440927) (lf 1204359)) (node (lf 118209782145159) (lf 794703) (lf 105563317338136) (lf 118209782145159)) (node (lf 1482921) (lf 14765670602) (lf 123157785346106) (lf 1482921)) (node (lf 9002857885867424759956) (lf 202317723697256) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 13356032135) (lf 21475369016) (lf 3277117) (lf 13356032135)) (node (lf 10537361547) (lf 14832804051) (lf 138548935098396) (lf 10537361547)) (node (lf 12416524455) (lf 139103322218709) (lf 138551351017536) (lf 12416524455)) (node (lf 66524816023577) (lf 139104933028083) (lf 66524816023577) (lf 66524816023577))) (node (node (lf 14161191059) (lf 1859779) (lf 3162451) (lf 14161191059)) (node (lf 8117414155484147122316) (lf 118761685926038) (lf 12482723875) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 827491) (lf 835662) (lf 12685025453)) (node (lf 136902151184537) (lf 136905574121656) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 30238650327047) (lf 14564270279) (lf 3457393) (lf 30238650327047)) (node (lf 123708011454621) (lf 136903762043081) (lf 105565330604086) (lf 123708011454621)) (node (lf 133603213631667) (lf 1941675) (lf 835685) (lf 133603213631667)) (node (lf 103366643826842) (lf 139104597410012) (lf 103366643826842) (lf 103366643826842)))) (node (node (node (lf 1335435) (lf 139101174472885) (lf 3178789) (lf 1335435)) (node (lf 119307817394325) (lf 63227757748243) (lf 10201382936) (lf 119307817394325)) (node (lf 1876149) (lf 1810525) (lf 12483166266) (lf 1876149)) (node (lf 1396146124410372118) (lf 7718199347) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 10403045515) (lf 106115557105825) (lf 3473729) (lf 10403045515)) (node (lf 102815008776331) (lf 14564368533) (lf 105563719991326) (lf 102815008776331)) (node (lf 15637881001) (lf 139103322218653) (lf 15033983072) (lf 15637881001)) (node (lf 136901614297269) (lf 139104933028053) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 12013756563) (lf 1745091) (lf 3244381) (lf 12013756563)) (node (lf 157232243359766) (lf 1777753) (lf 1335374) (lf 157232243359766)) (node (lf 20267261994) (lf 1908965) (lf 16912449614) (lf 20267261994)) (node (lf 9150449853405299277976) (lf 1024115) (lf 9150449853405299277976) (lf 9150449853405299277976))) (node (node (lf 118207768879251) (lf 1486229663507824650) (lf 3375481) (lf 118207768879251)) (node (lf 319523) (lf 123709622493337) (lf 123157516910646) (lf 319523)) (node (lf 8929043885775664726162) (lf 1859787) (lf 16644874360) (lf 8929043885775664726162)) (node (lf 1548349) (lf 1139544861982818492) (lf 1548349) (lf 1548349)))) (node (node (node (lf 873787397950750854) (lf 139100905906333) (lf 3440943) (lf 873787397950750854)) (node (lf 972878685320454292) (lf 16309215443) (lf 138548666662936) (lf 972878685320454292)) (node (lf 56628540153895) (lf 15101305037) (lf 13087801408) (lf 56628540153895)) (node (lf 101167352135830) (lf 134156727894226) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 112161729912970) (lf 106115489988768) (lf 3227973) (lf 112161729912970)) (node (lf 12550627467) (lf 1761367) (lf 123155906297886) (lf 12550627467)) (node (lf 102815948431499) (lf 123709890961569) (lf 1597552) (lf 102815948431499)) (node (lf 101717107875993) (lf 9298262528114529304756) (lf 101717107875993) (lf 101717107875993))) (node (node (lf 954848893111279762) (lf 1745101) (lf 3514795) (lf 954848893111279762)) (node (lf 87971601793166) (lf 66526426882073) (lf 917539) (lf 87971601793166)) (node (lf 1466419) (lf 1612345848116068390) (lf 136353804124246) (lf 1466419)) (node (lf 3959840811) (lf 2072701) (lf 3959840811) (lf 3959840811))) (node (node (lf 118207768879239) (lf 761933) (lf 3187075) (lf 118207768879239)) (node (lf 1368227) (lf 136904298930329) (lf 12214730806) (lf 1368227)) (node (lf 12416622771) (lf 129757540335786) (lf 16643981414) (lf 12416622771)) (node (lf 35738221912093) (lf 3285391) (lf 35738221912093) (lf 35738221912093)))) (node (node (node (lf 11208351879) (lf 175926223011896) (lf 3277107) (lf 11208351879)) (node (lf 32437673631771) (lf 8929188018558074372242) (lf 10469621788) (lf 32437673631771)) (node (lf 92370185240710) (lf 14832803997) (lf 15369502784) (lf 92370185240710)) (node (lf 35737953558581) (lf 2007157) (lf 35737953558581) (lf 35737953558581))) (node (node (lf 1812127763) (lf 811075) (lf 3342667) (lf 1812127763)) (node (lf 121506840682651) (lf 1540278906820018198) (lf 133051511095326) (lf 121506840682651)) (node (lf 4094009387) (lf 15101264032) (lf 14362001486) (lf 4094009387)) (node (lf 136902151184565) (lf 1693419988130267192) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 30238650343447) (lf 1630279) (lf 3424615) (lf 30238650343447)) (node (lf 106113677910169) (lf 119311441764505) (lf 16912449571) (lf 106113677910169)) (node (lf 102816619602099) (lf 136904835670185) (lf 15033303136) (lf 102816619602099)) (node (lf 103916399648923) (lf 139104664527069) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 118209782145171) (lf 183623744045126) (lf 85772107743256) (lf 118209782145171)) (node (lf 10773348927599370633250) (lf 14832787659) (lf 12482797626) (lf 10773348927599370633250)) (node (lf 16443187381) (lf 16980484301) (lf 16912449648) (lf 16443187381)) (node (lf 106115557187765) (lf 3482023) (lf 106115557187765) (lf 106115557187765))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x101222ec47d08b9 0x161e215840588fa 0x11cc20b4589819e 0x15741ae85628b17) (w 0x163e23e842a8b1b 0x12422c8c5870449 0x164e2be855f05b2 0x10c2219c4030865)) (q (w 0x165620582270802 0x10b42cbc47308e1 0x166e174825c8b33 0x114a2cec47d0829) (w 0xef2229c47108e6 0x11f4237459f86ba 0x168e14584bc8b43 0x11c41fe842d044d))) (q (q (w 0x163c20a44718782 0x16862d08420882b 0x532206c4030819 0x59c0f245a58236) (w 0x106423484088b4f 0x16ae0f884a48b53 0xb2a2d6c28b0a1d 0x5ac00b45af80ee)) (q (w 0x16a406845b181f6 0x16d602f80d28b67 0xfa22dbc17702d9 0xf2a2dcc143028a) (w 0x161c06945bb85d6 0x14522dec2250b0f 0x442101c5270406 0xbd419f41bd837a)))) (q (q (q (w 0x84c10684fc8b7f 0x134400b42038406 0x115c22a44d18a5a 0x1102296c43108ab) (w 0xbdc1e6444188d2 0xd3c1a9856f038e 0x110e22b844288d3 0x5a1fec3fd0845)) (q (w 0x5a22bc5170996 0x5a265c4d30a5e 0x10e2264c5010992 0xfee209824907f6) (w 0xc9e195832704b9 0x8441f68149046d 0x6f60e181bc8827 0xcf216fc2df0b35))) (q (q (w 0xffc20c44398632 0x10be21781510833 0x134e00880150171 0x145e1218245060d) (w 0xf02210c47d0841 0x1084215459b8b32 0x10922e1c18d0b83 0x1716205818d0802)) (q (w 0x171e1a8835307cd 0x101c225c4730895 0x11222e5c2bd0b93 0xff4203447d88fa) (w 0x13a426280168b9b 0x100e201841c898b 0x102a20ec32104b9 0x163c22444018802))))) (q (q (q (q (w 0x14740d185628817 0x172c066444989de 0x5741fb841e8b1f 0x10d4124415d8822) (w 0x3e407d81e487ef 0xd441a983e8883f 0x6f620f81bd086b 0x1b6055806d01a9)) (q (w 0x7a220fc3a70791 0x5040f245cf816e 0xe622e8c2010466 0x8140f345d386a6) (w 0x175e05980da8bab 0x66a2ecc299058d 0xb322edc0f701f6 0xe622eec241048a))) (q (q (w 0x10bc11245df874e 0x178e05680d48bc3 0x1022065c5cd0195 0x162c21145e58882) (w 0x60c09681108847 0x162e0a383c90796 0x162c07b80fb0329 0x8e41dd82f708d2)) (q (w 0x11a60d980e9046a 0x60415980c500b1 0x3162e580d280b3 0x12b2021c04300b1) (w 0xf3c1e884bf02ce 0x7c425340598986 0x7c425141f383e6 0xd741ab458b8a1a)))) (q (q (q (w 0x172e2ca80d286af 0x176e2ee85db002d 0x133e29584cf002d 0x179e1a68353072d) (w 0x17a60a885a901a5 0x128a08fc0f7023d 0x17ae28684bb013e 0x17b61a78353078d)) (q (w 0x7321ffc3ff08cd 0x89a233c1050216 0xa3418645ef885e 0x5dc0be81e68be3) (w 0x108e21181528be7 0xc207847707e1 0xe841e045f581fe 0x53c20a82248743))) (q (q (w 0xfcc1f880028bef 0x6342d083c287e3 0x16860f7822287e7 0x17e60d081a30929) (w 0xd622fdc0b30611 0xd341a243598236 0xa242af434581fa 0x17fe0d182268bfb)) (q (w 0xf0a300c28b0a91 0xe7c1f3460386ba 0xe7c0f783ea8c0b 0x18260d184ae8c0f) (w 0xc1c20ec31d0839 0x183630085408c17 0x62a307c2ad0769 0x184e11186118b82)))))) (q (q (q (q (q (w 0x181230ac17b07d5 0xc040f4460586f2 0x186605a83088c2f 0xa7a302c30f0c09) (w 0x2cc0f6461b8552 0x187e145857a8c3b 0xc32310c2b107d9 0x111a311c243048a)) (q (w 0x11dc21d444788ee 0x11de07180d48877 0x1492312c20507d5 0xa9c19c4627834a) (w 0xa242914629854a 0x18b614b830c8c57 0x97222fc47308bd 0x7d424e4473862e))) (q (q (w 0x8c01382cc83eb 0x18be155825c893b 0x972318c317060d 0xcf2319c2db05c2) (w 0xbcc12e463581ba 0x18e608281ce8c6f 0xeda31dc2790611 0x18f61e283cb02fe)) (q (w 0xf0218ac31508e5 0xb0c19c463f85ae 0xf2409783608c83 0x10640a74643878a) (w 0x65c093811e8c8b 0x8da324c19b0c8f 0x42c0aa823902fa 0x56c2fa464b820e)))) (q (q (q (w 0x40400b415982b2 0x8d409581cc8203 0x59c0f6415b846e 0x193610081e8839b) (w 0xf9a1fdc3fb01fd 0xa94183464f855a 0x108e211818e8ca3 0xb1a329c1670335)) (q (w 0xa242714655852e 0x9c418544e189c2 0xb7c2d744e38642 0x1b6070806c8b5f) (w 0xf1232bc31907d5 0xf2232cc35f05ce 0xb1a097c3c5025e 0x3fa32dc2cd04ce))) (q (q (w 0x5760b9838d02ba 0x5ce1e982970af5 0xe3606785c90575 0x2e231dc63b0619) (w 0x33a32ec04f03be 0x59c1ce465f80c2 0x62c2e680d28cc3 0x19960fd82228cc7)) (q (w 0x199e0bd83950769 0x79a2cdc59b0445 0xdd40f646698166 0xbd4177825c86eb) (w 0xbb617686368cd7 0x34a2e6c5cd0315 0x73231bc2bb0b92 0x6dc0cc466d8276))))) (q (q (q (q (w 0x10cc33241b7823a 0x94163466588b2 0xab419c466f858a 0x19ce16783388ce3) (w 0x19d633782650589 0x6540cb8023023d 0x9f413d83068cef 0x19ee03580ce8cf3)) (q (w 0x9221aac35d06a9 0xe9c1f34249886e 0x18c61388630886f 0xc1a33ec12906c1) (w 0x5ec1dc467f84e2 0xc1a340c397073a 0x2dc18646838556 0x1a1e01b80c68d0b))) (q (q (w 0xf9a332c6650669 0x6841134689864e 0x1a360da83c88d17 0x5c21a2c2470689) (w 0xd4c1da417181f6 0xede1a983b6876b 0x4f20b7c0fb02dd 0x91414f413d81f2)) (q (w 0x9961208264853f 0x5b21d9c3530765 0xd4c1dc416d81f6 0xd861a783608773) (w 0x16da1c2c3510709 0x91430d45b781f6 0x183e1a9860e8c37 0x9ba333c3530ccd)))) (q (q (q (w 0x8f4148423b8476 0x3d607a8342847b 0xce20dbc075036d 0xd2c0ae426f8652) (w 0xa461fc800282bb 0x3fa001c3f50005 0x104407f4343881e 0xd2e23c83d481ff)) (q (w 0x116a1eac47b07a9 0x11b400143f588da 0x92623682488007 0xa4207fc46301fd) (w 0x3dc00b42918852 0x40e081801681ef 0x5a07ec0fd002d 0x3ec00b40f981f2))) (q (q (w 0xfe6254801681f7 0x5a207c4dd002d 0x24088401789b2 0x3e00781108013) (w 0x442009c0130221 0x8fc07a4111899a 0xaa433340f5868e 0x3f612380fc847f)) (q (w 0xfe2088c5310221 0x14ec20743478962 0x5e29b801687f3 0x5720dec2050379) (w 0x2407d415d81e6 0x134324440f801e 0x1840694411800e 0xe64154839c8853))))))) (q (q (q (q (q (q (w 0x118e035866288b7 0x11b613f85e501a1 0x10ac23cc40501a1 0x89c2cc83c288f7) (w 0x12c610283ec8953 0xe32266c1250329 0xaa41f544d980c2 0x14c603182ba89bb)) (q (w 0x166616b80610c6d 0x11bc11186070781 0x18de226847d0866 0xdee1be837b07f5) (w 0x8e411a814702a9 0xfee1d783e686fb 0x199e146826d060d 0xed2208c0530821))) (q (q (w 0x84166468f8306 0xf9c34783ec8d23 0x1a3c155864e8d1f 0xeb61d683988c9f) (w 0x1a4e124844f0625 0x1a56111852d0669 0x18b234bc1430279 0x9cc1854699814e)) (q (w 0x167a34ec0b70d37 0x8140f4469f8716 0x1a8e03580d28d43 0x1a960f4817902dd) (w 0x2940f446a783da 0x14414f40a58276 0x9c431886a98616 0x65a355c257062e)))) (q (q (q (w 0x98415c46ad809e 0x25402180968d5f 0xdfc3474043846a 0x25e1708338812b) (w 0x12a2358c1670329 0x88a359c35d034e 0xc7c12e46078c0e 0x98c165431f8646)) (q (w 0x1ade0da82328d6b 0x1961478065057d 0x972147c26104fd 0x4f216ec2e705ba) (w 0xbc412e46b98066 0xedc1e442f185f2 0x1aa6354830685f3 0x1aee1f6837f04b9))) (q (q (w 0xf1a35ec21307d9 0xfb235fc3b1035e 0xfaa360c3810416 0xdda361c3b1040e) (w 0x138c1bf83ed03c2 0x13c0b746c584e2 0x1b12363c1e503d2 0xc6419c46c9868a)) (q (w 0x1b360c183b68d97 0x1b3e1c0821707d9 0xeda368c1b90795 0xfaa369c361020e) (w 0xc8421b46d58296 0xa5c33c82dc8daf 0x1b660b381e68cf3 0xea61d481630735))))) (q (q (q (q (w 0x19e616e86790dad 0x8ca36bc0b303d1 0x59c33b46db8402 0x1b7e09683608dbb) (w 0x1b8612983af0c85 0x14c2371c38107d1 0xfec12e453185aa 0x25412e43fb883a)) (q (w 0x114e2298334812b 0xe1a372c20503c9 0x6d411a46e786b6 0x1bae05b866c8dd3) (w 0x352376c16b03d9 0xc9c04a46ef80f6 0xc9e16b84a8812b 0xa7a378c3b10791))) (q (q (w 0xab41db46f380a6 0x55237bc3c70deb 0x3da37cc1070216 0x13aa37dc023009a) (w 0x1bfe27786fd850e 0x13aa380c131029d 0xc4433247038512 0x19960d384f88623)) (q (w 0x1a52382c13b03d9 0x53a34ac2d9034e 0x16440684707882a 0xcb4194825c8b23) (w 0xcb6059830c8653 0x1c260f4817903d9 0x1c2e15682a5072d 0x312239c2ab08e5)))) (q (q (q (w 0x58c0f240c580c2 0x1c3e0b581e68e1b 0x1582254c35d0951 0xf441e7850702ce) (w 0x1124175848c8e23 0xa2c25b47138342 0xc2238bc4bd0e2b 0x1b4c3214719883a)) (q (w 0x5ec0b7463d8c7a 0xb1437d82ca8da7 0x64e0c981ec8df7 0x3ea2e1c5c3044d) (w 0x6842e1471b8096 0x178e03e85e28b87 0xb1c38ec26704c9 0x1c8614c871f859a))) (q (q (w 0x157c391c2890a81 0x1c9e14b839c8e4b 0xa5c1cb817b0739 0x17d609f85f48e53) (w 0xa5c394816d0739 0x1c4e38984ee8e57 0x3521c2c27d0709 0x17b42b7472d80fa)) (q (w 0x1cbe08d85c28adf 0x1a0a20ac4150299 0xf8c366468386de 0xb1c010871c8d9b) (w 0xa2c00b471d859a 0x13406d47318996 0xc941854733815a 0xa9c18547358142)))))) (q (q (q (q (q (w 0x23239bc685053e 0x1c6a046c005001a 0x1ce60cc81950102 0x157239dc2a7053d) (w 0x137438c473d8236 0xc763118253063a 0x5b21c1c38307d9 0x9e40bc837703ba)) (q (w 0x13761bf83e707d2 0xfa417f81dd06ed 0xf9430b41dd87ce 0xfac0ef830a85ff) (w 0x7741b2836705fe 0x97413583c70b6e 0xe5c02984dd048a 0xbfe38583a70732))) (q (q (w 0x43c1a881dd02d9 0xe641cb805305fe 0x82c1f4416d874e 0x5dc1a7840f0702) (w 0xf2409783c50b6e 0xe5c122805302da 0x140a0b6c3a70732 0xa1428c41dd8512)) (q (w 0x157a26ec51d05ff 0x185e2a485b7850e 0x13ba28ec2850a39 0x1cfe142873d8e7a) (w 0x46c3a0c06b0bd1 0x1d1613080c48e87 0xc5e13883170615 0x127a3a3c28509dd)))) (q (q (q (w 0x1d2628184b3013e 0x143c25e809f0949 0x141c1e885648e97 0x1d3e14284b68e9b) (w 0x12ca3a8c4dd0a45 0xa3c2b94753850a 0x118c25b47558a92 0x3c00483f888c7)) (q (w 0x2426447578ada 0x1d66009850b001e 0x12ca3adc2850a05 0x3c1a3475d8512) (w 0x12e400984b90012 0xfa415883b48973 0x12f23b0c3ed0ebf 0x4c22b475d8eba))) (q (q (w 0x147e28f8009001e 0xc32229c4530781 0x98428d476380a6 0x5f40f247658a42) (w 0xe043af86c08ecf 0x82c363475f8416 0x188631083b48ed3 0x66a36ac6d507cd)) (q (w 0xa1c2a7476b809e 0x1d9e0bb87668edb 0x18021d9c6210765 0xa2400b4601850e) (w 0x1dbe0ee850e8c43 0x1cb23b8c29b0e3d 0x2142ed40ab8156 0x183430085fc8e5b))))) (q (q (q (q (w 0x1dce01080da8bfb 0x1c6c3bac03901b5 0x1dce04187728eef 0x1de616c82850911) (w 0x164c3bc82870a99 0x1de61d383e88b27 0x12223bdc1ff0469 0xa242a2477d8512)) (q (w 0xb1c33780888eff 0xf24135867c8f03 0x19f41e54783878e 0x1e0c1db82ad04a6) (w 0x9cc053830a8f0b 0x1e1e1ae8386814f 0x2e23c4c2050465 0x81c1f44035806a))) (q (q (w 0x7143c4478b8762 0x1e3e1e984be8f1b 0x12f23c8c0a90611 0x6d436d47938512) (w 0x1e5e0da81948f2b 0x1e6628982d70909 0x1e6e27c82d70905 0x12323cec1b50795)) (q (w 0x158a3cfc2d305ae 0x12563cf849505aa 0x15462a882d90915 0x1dae03d876b0ddd) (w 0x155a3cfc05302e1 0x14fa24ac4950aa2 0x13422a8c48905aa 0x9a433a44d18bb6)))) (q (q (q (w 0x12c0b84557858a 0xc223d0c199032a 0xc6c19e47a3861e 0x1e9e17084728f4b) (w 0x19f2366c2b10d99 0x4c207467d869e 0x87610e8712881f 0x16ba389c10b0ebd)) (q (w 0x179c34045af8016 0x1a0612d86e08bcf 0x1e0a18ec25b0639 0xd241bd46e18bda) (w 0xec002803c8693 0xf6088840e8077 0x1b221bdc3210d89 0x142c3ac440f8642))) (q (q (w 0x116c1dc83988d8b 0x116e00e86908773 0x2e600280070171 0x8ca233c4670465) (w 0x8ca348c1ab041e 0xbb434646c98356 0x5c4003811e8d1b 0x153c13085788eb3)) (q (w 0x1e0e00e81988ebf 0x15323d4c2890a8d 0xa142ae47ab8512 0x1ab437747ad8a8e) (w 0x1cc06a46ad80f6 0x1ebe0c183c680e7 0x15d62ba835d0b01 0xb1a3d8c21907d5)))))))) (q (q (q (q (q (q (q (w 0x12404447b38552 0x1ed602481e68113 0x1ac23dbc31907d9 0x152a3dcc6dd024a) (w 0x1ef62bd87bb8512 0x3f23dfc2890a9d 0xd34004800f0026 0x1f060af803c869b)) (q (w 0xeda3e1c01301ed 0x3fc21342a98552 0x109e3cd84ec81ff 0xefa31ec2b10c79) (w 0x1d8c0f347c586ba 0xa5c3374763816a 0x1f26054830a8f8f 0xdda3e5c2730d09))) (q (q (w 0x8c0cb47cd868a 0x65a3e7c1670d62 0x8e011811d0f82 0xfaa3e8c17f0731) (w 0x18ba11fc23f0602 0xb1c16685dd04ce 0xebc15583c88c5f 0x7e00f87828fa7)) (q (w 0x1e0e17182f70115 0xede0b3815f076d 0x1e8a3eac07f032d 0x1bdc3ce47a3851a) (w 0x1f5e04381988def 0xf2a3ecc2610965 0xcea37ac3c70dea 0xfca021c0e90086)))) (q (q (q (w 0xfce0d282d700c6 0x8823edc20703cd 0x2407c47dd885e 0xd341dc47df8026) (w 0x133a3f0c1b50362 0x1514009800f0012 0x151c08d84ea8a8b 0x1f961d383c68fc7)) (q (w 0x122a3f3c20507d1 0x132a245c06b00be 0x1fa600780130012 0x121425680610a09) (w 0x120c03084ec8fd7 0x156c3f4448b8916 0x156e107823489db 0x17a23abc0130ead))) (q (q (w 0x1fb602f87e98236 0x1fbe27c811b0aed 0xa5c31d862f0611 0x1fce035818c8fe3) (w 0x88a3fac1390b4d 0x17a425b47f78342 0x1fee32284088ff3 0x1ff62b283cf0ac1)) (q (w 0xd3e1a9834f0789 0x91c122824f0bcd 0xddc1bd86b88fff 0x1ae60b3839a86f7) (w 0x18460d086110d15 0x35a31cc10b0c71 0x4ec2e7480181c6 0x200e09885f68b9f))))) (q (q (q (q (w 0x201618d80e70679 0x1642403c2890a7d 0x162410f480983e2 0x1626072833c843f) (w 0x1414405c3d30aa9 0x5e60bc8614901b 0xf0a30ac3a707d5 0x103406846738ce6)) (q (w 0x14141e88558901f 0x46408a81589023 0x8d208ac133026a 0x7401c4119837e) (w 0x4d61bc86e68267 0x1e120acc48b0969 0x1b7a373c6e102f6 0x1b7e20f87e504d6))) (q (q (w 0xec41b0826b0791 0x5841d646bf8d7e 0x195c3078338875b 0x201e40385529027) (w 0xebe1d783650d51 0x1a8a40ac1a30445 0x10963f984250802 0x86a1ecc3d90b35)) (q (w 0x1fce0f381ed0286 0x34c0a9c5a902a5 0x1ae614686b88b53 0x205e21584050d45) (w 0x206602e81130bd1 0x1a8a23dc47b044d 0x173433d47fb8ff6 0x3fc0fe45cd80d6)))) (q (q (q (w 0x7f60f785bc81ff 0xf2a40dc26106b1 0x193240ec25d06be 0x15f236dc6db0282) (w 0x207e19a828b05a6 0x1602158c2b1076d 0x18c3094821879e 0x9ac17d46138342)) (q (w 0x208e1e483c70556 0x19962fc86650905 0x17e62fc8627090d 0xadc24580630901) (w 0x20961e784968c4f 0x209e24b83cf0925 0x1f7e088800f0fbd 0xf221a8c35107d1))) (q (q (w 0x792414c3b10382 0x1724351482b8e02 0x1d5e2b687568b93 0x7b4401c1ef1005) (w 0x3dc0ca482d83ce 0x18ae3158518905f 0x3fa2aac3cf0aa9 0x3fe0ba813f0246)) (q (w 0x4fe20481d30c89 0x572322c1a30b95 0x76c23c40418082 0x57611285f70856) (w 0x57409f81d501a1 0x5762d9814e827f 0x89c089819d0331 0xf741ec447982a2)))))) (q (q (q (q (q (w 0x3c3e087da87b3 0x2dc05a84ce87bb 0x1f6e1e8857e8b67 0x20c62bf83d10a1d) (w 0x140c419c3d10a9d 0x20de1e9854a906b 0x1fd2417c0fb105d 0x106441548398416)) (q (w 0x198e331840902ae 0xf22415c06b0d46 0xa1428743b7876e 0x20f6142854e9077) (w 0x20fe27581a30a99 0x85610b82150d89 0x3c0048013002d 0x2076340881c9083))) (q (q (w 0x1f7a28ec51d0a45 0x1f1428948438282 0xd323e2c50d0a1e 0x20d2422c211041e) (w 0xf442c14835850e 0xf3c288484787a6 0x15fa288c8470a2a 0xf44423c54f0512)) (q (w 0x90c13981009093 0x90e41183ea8203 0x15ca420c56b1081 0xb642a6484b84c2) (w 0xb64289484d8912 0x213e3ef86e485b3 0x1212428c4350f82 0x1ac437b42d985b2)))) (q (q (q (w 0x6c40838125025a 0xccc2c9833490a7 0x21562b7803c8b27 0xbea2efc03d0bbd) (w 0x1f9420f870b06be 0x1bb41b8866085f7 0x22c376c4110092 0x1f960b387cf032e)) (q (w 0x1fd242bc3d30b59 0x215c30f48598402 0x79c18e86f28c3f 0x1bce05483250f22) (w 0x66416680270e3d 0x215e38585e68f23 0x1f8242dc36f060d 0x15542ac47e18356))) (q (q (w 0x144c1e885848aab 0x15fc1e7857a90bb 0x94c13582f890bf 0x19dc0af86f706c2) (w 0xf3c2ac42f9836a 0xf4004864890c3 0x219614b879090c7 0x3c08880090f85)) (q (w 0x21141b183ec8f87 0x1b8e10886e2908b 0xbf20b9c1730a1d 0x99e16382cd04ce) (w 0x8ca17ec3a70dc1 0x219e0ca8677024a 0x8441c083b30dc5 0x19dc00381708767))))) (q (q (q (q (w 0xec43d08129023e 0xed20b8c79d0792 0x1602307c60f0f66 0x1f3c07c458187a6) (w 0x1f7c12284110362 0x21641b883ad0cc2 0x59c0f38033086a 0x1f021d6c2050b4e)) (q (w 0x1e240cb8199024a 0x552208c205086a 0x60c35b479d8292 0xf4424b41838df2) (w 0x1d643d047b3890a 0xa142a347598cee 0x16062c0851290d3 0x16123c7c78f0959))) (q (q (w 0x1cec3e548219042 0x2640ae486b8d3a 0xc0c3e6486d8262 0x2196042886490df) (w 0x60e37b8183078d 0x1f1c13386830e15 0x47c3b543c7852e 0x624313411f800e)) (q (w 0x85610682148313 0x1ed21d9c10b0765 0x70c02146278096 0x70e006886a8087) (w 0x1bda079c0f30229 0x8343794115836a 0x1bce18181e88d07 0x1b9a37bc5ed0f09)))) (q (q (q (w 0x70c28846e78bda 0xdee1bf837a8387 0x3e2018c0310e6d 0x7b203dc08100f6) (w 0x74018807b01f6 0x188c06b80d50dde 0x5143ef40318166 0x1bbe01e884e81af)) (q (w 0x1b1636283d30ead 0x1dae10786f90d91 0x1c7a2adc1ab0ab5 0x1e421e3c297078e) (w 0x218a3c2c1970f3e 0x1e140d8822d06a2 0x2cc36d43518c1e 0x176a307c0850822))) (q (q (w 0x36401786ad003e 0x116a00fc08501aa 0x36401785db052e 0x1c8a017c08501aa) (w 0x18042af80e30c02 0x6a41a440d981c6 0xf0c1c383a50746 0xf4c28341a9877a)) (q (w 0xe8e30087fc8693 0x130c24b875f0189 0x15d40d443a5879e 0x101c204859707fe) (w 0x124c2bd806101a6 0x12fc29c858309b6 0x6a64108555074a 0x6a42aa82d7104d))))))) (q (q (q (q (q (q (w 0xe8c07481a99042 0x1f843f243a581b2 0x1c44283845b90b2 0xe9406c856507a2) (w 0x20640ca44bf8c02 0x12fc0d98711032e 0x36430084b70aca 0x136e3ec84ba897f)) (q (w 0xf4402c845b0959 0x59c22d40598986 0x1434130850288b7 0x1d7c1e8845b0a73) (w 0x34c203844b057a 0xf4422d87ea8aab 0x125a2bac061092e 0x1e641e8858505ae))) (q (q (w 0x1642ba855508b6 0x3641d284bf01d2 0xf4422d850480b3 0xe9406c80590ab2) (w 0x1d7202cc4bf01d2 0xc6440943a581b2 0x12fe34180ec88b7 0x34409880990d41)) (q (w 0x11ac201840d029e 0x1d842c68379070e 0x6cc3c486f90abe 0x81406c8601097e) (w 0x15841a483a500b2 0x1dac22d44bf8c02 0x155625f8059040a 0x143c286869f0575)))) (q (q (q (w 0x1ef41e987990a26 0x34c20385970896 0xf4c242455980c2 0x20342ac84938926) (w 0xe9425f80e90aaa 0xc1c0b48034897f 0xdbc2aac39d0612 0x15661468319060e)) (q (w 0xafc2bb82610a99 0x101c22585590b32 0x12422acc06101a6 0x201c2ac85838efa) (w 0x17f407380e9075a 0x16406c83a5097e 0x1a34158833880b3 0x22c00586ab05da))) (q (q (w 0x4a43cb819902ca 0x6d42f6818305f2 0x17f4071805908d2 0xebc25841838a22) (w 0x60c10283190cae 0xfea158c0590bfa 0x1adc1f086ab0a2e 0x1b841798337024a)) (q (w 0xac43d081710eb2 0x1643b581b50bda 0x1f920b8c1830bfa 0x21240ee4183836a) (w 0xc34136875503bb 0x2e418b868d072a 0x6640b4808b0016 0x17b42f481130f2e))))) (q (q (q (q (w 0x11040c180e7036a 0x11a42ba80d30812 0x20442fe80e300b2 0x38c0b881830eba) (w 0x5a602c85fd08d2 0xbb40c1c245072d 0xcdc1f3837f06c6 0x5c40b4841f074e)) (q (w 0x17f402c81b50bda 0x5a60d5877a80b3 0x6a428880590061 0x11cc1e7853c8063) (w 0x42402182f5067a 0xcf20b8c1b306fa 0x1d5c02182f508e6 0x7fc0b8856d0a76))) (q (q (w 0xc40d982350402 0xc628880590746 0x3c00980f70f2d 0x214c08888550012) (w 0x6d42f683bb03fe 0x4b408a400f828e 0x8e41be8013820e 0xc60188059036a)) (q (w 0x1804021c3490ac1 0x16411a82050872 0x193c19d41118062 0x1f0437241718632) (w 0x10d43b0838101ae 0x8dc1d9815481af 0xc402c81110362 0x81410886c482ab)))) (q (q (q (w 0x156c08881b102aa 0x1f0a088c0590062 0x81410887a1024a 0x6d42f686e90472) (w 0x164018855b0222 0x169c0a087e08063 0xf443df411182ce 0x6a6424876e82ab)) (q (w 0x16411b82350222 0x1ee40ee41118062 0x1f6c01881110456 0x44411587b90ede) (w 0x8043f041dd8062 0x1c2c19f422b82ce 0xd5414683410bce 0x11bc23e845d0572))) (q (q (w 0x140c1ae82610786 0x141c28987990a1a 0x67430081550a0a 0x77411c822b0366) (w 0x20c4018811100b2 0x1640ee82390456 0x104a018c1110062 0x10e439241118632)) (q (w 0xc601880590c02 0x141a02cc16501f5 0x13820aac50505a6 0xf3c3df41dd8062) (w 0xf3c2bf422b8f76 0xbe61e785848563 0x1c92115c22b10bd 0x1bac07b434981c6)))))) (q (q (q (q (q (w 0x1f843e786b10faa 0x8ac0b387ff10b2 0x4943ac422b83ba 0xdf637c83558f42) (w 0x211c11583d10edd 0x18c431986748457 0xa5c1834395852e 0x3b40528730872f)) (q (w 0x21c03f876b08b6 0x8c4307841100f2 0x8ac0ee83b3040a 0x1b240d88850814b) (w 0x8141d980a50f12 0x6c406b40a58456 0x8140528169046a 0x29611583ad0456))) (q (q (w 0xdf206bc285099d 0x6c436241698462 0x5a411986c903bb 0x5a611580a50766) (w 0x5a42ad81dd0469 0x5a611583b3014a 0xc640808641060d 0x1d64043807f0086)) (q (w 0xecc300822d06a2 0x83c05284e10062 0x8e2080c22b02d2 0x83c08081dd06aa) (w 0x29411583b302d2 0x5a618c85548203 0x5a20eec4cd0ced 0x1ea42b94169852e)))) (q (q (q (w 0x195c1c98168841f 0x77443285fd01ce 0x1384018822b0466 0xf1a0eec101014a) (w 0x11d420680d300ba 0x1634371839f077e 0x157c2b184b709da 0xc6442281688463)) (q (w 0x6c41a4823101ce 0x7740ce81ab0366 0x29427080310c02 0x3b20d5c22b0202) (w 0x77614b879100f2 0xa5c18c885b02d1 0x8b406c81dd02d3 0x138401881ab0426))) (q (q (w 0x3661158101014a 0x1c92017c11f005d 0x180411a821302d2 0x8ac06c8101003e) (w 0x7e05284e10062 0x47e27081690061 0x8c408f832f0679 0x6cc0ce855b0c02)) (q (w 0x36400f81b1005e 0x29427080310202 0xf4c286401f8456 0xc61e9850e805f) (w 0xb4c2af40a58af6 0x55206cc57d0aa6 0x10c2c082d31016 0x47e0aa85128203))))) (q (q (q (q (w 0x194a0aac07f0bb1 0xf720b4c1670c8e 0xf720d5c1e90416 0x1cda09bc1ab026e) (w 0x105411241ab84e6 0x2dc05a80168363 0x77641b85028367 0xc22109c2950735)) (q (w 0x340d5422b864a 0x8b605d82188357 0x14e2118c7650a31 0xe7214ac75f07a2) (w 0x1ec2027c04f00a2 0xdfc34440518daa 0xeac109434984a2 0x3405b87368427))) (q (q (w 0x91412082c486a3 0x95c13d86a88483 0xd5603f872084f7 0x1862132c26904c9) (w 0x6240ac42698532 0x62631e864282b3 0x18c21bec70309ed 0x171c04a8633052e)) (q (w 0xb5c244439385b6 0xe9614485728747 0x1f321d5c0b10d35 0x139a1bdc37b0286) (w 0x1fa427343ad8bf2 0xb2a1d9c4af0a42 0x172a010c021003a 0x12141dfc05f0342)))) (q (q (q (w 0xf0e07380e509fa 0x1c6a1e3c76d0ac9 0x98c2d743dd8106 0x105633282268827) (w 0x1ad222dc5c5019d 0x1be4119446f810e 0x12fe2d5852288e7 0xcfa266c1fb0449)) (q (w 0xaac33a433f85ca 0x46c27b42a7854e 0x17c2e142ab8ae6 0x46c21785fe899f) (w 0x13b62e280d2885f 0x56a282c11b00be 0x4ac36f45398c96 0x15661a685de8aab))) (q (q (w 0x156e36c80330b4d 0x12aa0c1c2470305 0x108a0acc48b02b2 0x134c31142478236) (w 0x122e2f484b28847 0xa0e13f82830475 0x17d22b0c205001d 0xfc015801b0246)) (q (w 0x34c0688151029e 0x48e0ba840d0806 0xfc00d802b0521 0x34c0688151029e) (w 0x89200dc4050b3a 0x48e21982270246 0x5d6219840308f1 0x18fa148c0af0e09))))))))) (q (q (q (q (q (q (q (q (w 0x10142cb842b0c0e 0x89223cc1a7080e 0x10ac0a8822701fe 0x57420484050832) (w 0xdec1f640ff81a2 0xc2c149825d06fe 0x15b429d841d060e 0x102e205822286f7)) (q (w 0x1ae22b6c0b30615 0x5f41f54575873e 0x16362e482be8b0b 0x16ae0e481c10fbd) (w 0xeb22d7c7670d8d 0x37419d43ad8cca 0x199c13f432f865e 0x10242258441057e))) (q (q (w 0x1106351806b080e 0x1716136809908d9 0x172606985e504fd 0x177e16b80610575) (w 0xe0a065c0cb031d 0xca419e43838416 0x5f43d743298b7e 0x179e38382268bcb)) (q (w 0x16ba2fac05302dd 0x16be0a081490ef2 0xf322fcc3790fcd 0x39419445ff85e2) (w 0x1894180839a81cb 0x79c180839c8653 0x181e13887c88737 0x8dc11a812b1085)))) (q (q (q (w 0x18661e984e48c1f 0xe4a31ec0dd0f49 0xd4184439385c2 0x26423d4035860e) (w 0x190e04c821e8c83 0x191e03f8087002d 0x192e28981a309f9 0xa46148813b0d49)) (q (w 0x6d4374800f0471 0xafc151823c801f 0xc64288423d857a 0x5740ea85f68547) (w 0x197e23c865e83ab 0x187c02186710cad 0x145c35d4665864a 0xf4c332850b064a))) (q (q (w 0x1d6c02146658f7a 0x8ac152826f0ce3 0x197c249426f8a1e 0xbb4335880d0b02) (w 0xad42d680430c66 0x142c1928517060a 0x2843c7809904ae 0x17404842b584de)) (q (w 0x40426c838d0926 0xa4c19d812f101a 0xad4183828d054a 0x28406080bd0f1e) (w 0xc941f0826f0132 0x24610a83d70406 0x2f42d681710085 0xc9428b809107f6))))) (q (q (q (q (w 0x199413782570a16 0x1f32048c7bd07a6 0x9741bf8271027a 0x145c33282170122) (w 0x1ef41e9850b064a 0x14241eb80fe8123 0x2643c784e1098e 0xf5c10180bb0142)) (q (w 0x24a05ec7bd07a6 0x16ec14f804d008e 0x94c12882f10392 0x17c2c3404786be) (w 0x20ec021404d8fee 0x1394368809385e6 0xd7c0238493009a 0x94c1e9850b0d1e))) (q (q (w 0x3061428042809b 0x7bc04885170099 0x8ac10a83d70406 0xf4c19280bd0a06) (w 0x11c347404d8f7a 0xa207fc2530a16 0xb7437d80210106 0x142c264829f04c6)) (q (w 0x14c2080c25304a2 0x10c272819d0816 0x24c19786d10796 0xa64406835f0926) (w 0x7bc129868f0202 0x140c14683d70406 0x8ac026878f01fe 0xf4c0488215017a)))) (q (q (q (w 0x13619285170f7a 0xfb2049c0a10d0d 0x19c2026c325009a 0xf4c28783250b12) (w 0x69c32040a18f7a 0x39c01b84fd018e 0x124c30f8043067a 0x614049878f0142)) (q (w 0x1b3c1288581076a 0xf4c192809104a6 0xde02683e10f7a 0x1b443c783c309c9) (w 0x145c19e82ed01ba 0xd7c128850b064a 0xdc1d886c50ce2 0x143c19280910d9e))) (q (q (w 0x104a01bc7bd07a6 0x9dc349404d84a2 0x142416c86950742 0x10b42cb83d309fe) (w 0x124c2c081a70446 0x24c04b80428127 0x16f2049c0bb0cb2 0x80c10a80930fd6)) (q (w 0x24419283d703de 0x32401b87bd07a6 0xdc19283eb0142 0x140c31a80c0806f) (w 0xf4c28780370f1e 0x184201bc3250f7a 0x21b40f2409180c6 0x7bc2c84093905a)))))) (q (q (q (q (q (w 0x24e41680930132 0x25e17782f50129 0x1e2c1d8837f0bfd 0x9b414740a18382) (w 0x2f6035858c8177 0xd84129826b076d 0x31e0af81670dea 0x145c29e83190e61)) (q (w 0x59c1fc80dd879e 0xf22073c16501f6 0x3fe154829f054a 0xc2c30d836507cd) (w 0xdcc18641018612 0x208c1f1829f03d2 0x21ba080c1010fa6 0xfaa09ec82307be))) (q (q (w 0x78c09e83ed075e 0x1ff2080c10103be 0x594080860102ce 0x21c0b380750322) (w 0xd94183410181ce 0xc54184413d87da 0x45407f81df06be 0x1e543c4823310aa)) (q (w 0x2c2f680870776 0x4040b2815f0322 0x31a07fc16701ce 0x644009c1670026) (w 0x186c09e411581fe 0x59408a86570632 0x39c04381670202 0xe0a07fc0ff0ac2)))) (q (q (q (w 0xbb436541158656 0xcf209ec5ed0016 0xdfc1f6820d01d6 0x1aaa075c13d0656) (w 0x4040b380e7010e 0xbb40c48338827b 0x1bd4063835f027a 0x2c0af816701d6)) (q (w 0x64408085ed00ea 0x31e073808101fe 0x39e16e82f10115 0x59c04280af0355) (w 0xb0c34240af818e 0x3fe2e780c681d7 0x39c13c80eb06a1 0x4400286cd0792))) (q (q (w 0x2bc07f869d0bda 0x6440b38165018e 0x31e1e78526815f 0xf40dc86e70331) (w 0x39e057815f02ce 0x15e2075c13903c9 0x1e8207fc50d07a2 0x1f7a080c1250aaa)) (q (w 0xaf209ec1270be6 0x5c616a816580c6 0x3e3748205001d 0x61625687eb0bd1) (w 0xe9c0c4c3490d19 0xf4c1e8854b0a9e 0x6d42f685030a56 0x6463008541003e))))) (q (q (q (q (w 0x6ae2a080e30915 0x219a0e0c0e30f05 0x4e0da86b70026 0x1e5c0e4c0af0331) (w 0x6d437341df836a 0xc04317853e8407 0x6ac259848900c2 0x4540a486db07da)) (q (w 0x80c10284110f12 0x17b42708333015e 0x3c0718469036a 0x7c0ef81130c1a) (w 0x1740d540618322 0xccc0308115832e 0x183400781b509c2 0x64400f81df0226))) (q (q (w 0x1840b3811480c3 0x6d400781df0226 0x183419984e1003e 0xe6c1f640618322) (w 0x9c0128652822b 0x4f41a685d2804b 0x49c0b381cd0286 0x914330413d82fa)) (q (w 0x189c0a1c0f901fa 0x4f436c41918b4e 0x4f60b381970336 0x6ae00386ed02d1) (w 0x14642d381ef0fb9 0x44c03084e106e2 0x59c0cd8197033a 0x52c182837683bf)))) (q (q (q (w 0x24330813d03c2 0x49c1cc817f06a6 0x1fd40b3819b032e 0xd4c0cd81270012) (w 0x59c0cb839902fe 0x49c05b80f6824f 0x9140cd813d0356 0x3de0b381df0cc2)) (q (w 0x16842d9819d0f9d 0x12cc06784050856 0x8243f980990a32 0x184085820b02ce) (w 0x8243f980b300ba 0x59c030810b0416 0x7343368142824f 0x6ac04080b30287))) (q (q (w 0x16f41a341df81ee 0x6ac02e806108ae 0x77c07b81ef016e 0x177a0a1c1ab0286) (w 0xb5c23e859b0aea 0x6e4110854d0856 0x151425984890a7e 0x7860ce80610a32)) (q (w 0x12bc24384d90a35 0x5f40f087ce8407 0x50c3e78075010e 0x3dc0f7812703be) (w 0xee41b38114824f 0x59c08381b906e2 0xdc43e841158b4e 0x1fd42a24143839e))))))) (q (q (q (q (q (q (w 0x1d408a8143035e 0x156c2d381910f9e 0x1840b380f7024e 0x456085876881ef) (w 0xcd2093c2d30b3d 0x7240ca414385a6 0x94c14987188393 0x77e1308440839f)) (q (w 0x78612e82dd08dd 0x82608e81b90391 0xce20c8c55b0321 0xd5210ac31905ea) (w 0x9641a44217800e 0x88e13e827a8443 0x155a0e7c25b039d 0x94c153422b8482))) (q (q (w 0x51e0a385ae8467 0x282023c109008d 0xbdc04b40a1821e 0x9060068290812f) (w 0x132110c24d0441 0x93c119404d84aa 0x11e12580468467 0xe4a125c1af0d7d)) (q (w 0xb943e3424d85c6 0x94617587c6849f 0xf02129c7e909c1 0xaea020c2bb0082) (w 0x38c21c42558c6e 0x46c1ae83f284b3 0x81419481e684b7 0x9be169845284c7)))) (q (q (q (w 0x9de10582070699 0x12aa13cc7ef0bd1 0x14b40a1427b8c12 0xa460d2845284fb) (w 0x182143c28700c1 0x136c1ab40618512 0x12d426084bd0976 0x81421a86ee854f)) (q (w 0x7c0da81008553 0x1f0c0ca4101820e 0x6d41dd856f10aa 0x60c0c44195803e) (w 0xeec2b787a1074e 0x62600f8691036a 0xa1e03082870abd 0x3c030c0611061))) (q (q (w 0x7fc0ca400f803e 0xad600f87950d6e 0x4e0308013003d 0x1b440cb81ab0381) (w 0x8c07386f70252 0x8bc10081ff056a 0x3c03081c90026 0x7c0da83bb0ade)) (q (w 0x6141e987bc801f 0x44c27080e308d2 0x4a436882fd05c6 0x1a4435b8211032a) (w 0x3c3c482390312 0x1d62009c01f036a 0x6d436f81010496 0x5243db4061803e))))) (q (q (q (q (w 0x1b8409283b1032a 0x4c03081c9040a 0xa1c00f800f036a 0x4e13085c8801f) (w 0x7e24281a70a25 0x18614d816b0739 0x39e28083d10a79 0x1392080c27b0981)) (q (w 0x16d424441258c96 0x52c21b412989d6 0x213435941858c2a 0x151c2a484890a9a) (w 0x126c0fd85148313 0x1cec186419583e6 0x212c2a441b58616 0x42408686c48383))) (q (q (w 0xbb40604109821e 0x302086c53b0212 0x30615b810d0d56 0xb9c1a2827106f5) (w 0x15ea086c53b05ba 0x1444086880d0182 0x29c01b40c18212 0xb7201bc511064a)) (q (w 0xcc35487cd06fe 0x9cc183830b054a 0xfb434b87cc8067 0x20ea053c27106fe) (w 0x29a086c0c107a6 0x10a019c3210066 0x144401982ed021a 0x3041e985010212)))) (q (q (q (w 0xa140ee403383ba 0xcc1518338814f 0xcc05380428067 0xf442934033814a) (w 0x41c1b085e48087 0x29e18c85fc814b 0x6a2060c26b083d 0x17c415f40a7814e)) (q (w 0x43613986988213 0xe720eec8350e99 0xc2438d804901fa 0xa5c3378273058e) (w 0xf4425341f3872e 0x102c10141fb8936 0x56404c828d0576 0xda439a830b060e))) (q (q (w 0x7140dc821902da 0x18540f78185033a 0x201c17882cf020e 0x10dc1bf812f05ba) (w 0x171c01983a70306 0xbea0e2c1a9014e 0xb7417681c506c6 0x60c2e3812f05e2)) (q (w 0x6a421b837f074e 0x2920c1c0a70066 0x15640be85e50182 0x61430a85c70306) (w 0xce01980a70352 0xa142a387870a99 0x12040d384c0814b 0x3063e78168814f)))))) (q (q (q (q (q (w 0x1462097c3a7025d 0x1b020c1c49f03e2 0xb5c24041c58632 0x5fc2c241f18982) (w 0x806003877082ff 0x79c0f481630c1d 0xd3c0be85588407 0x5f630a841f025e)) (q (w 0x84627785cd096d 0x139a021c04309f9 0x6140be40bd817a 0x6160ff870c82fb) (w 0x61401e85550f19 0x12320c2c3a704c6 0x69c19341ff8d66 0x8be42b866e8433))) (q (q (w 0x158a039c0e100e5 0x8e6277848d07e6 0xcf208cc1190c1d 0x1f22135c5bf062a) (w 0xb94355427b864a 0xdb41f642878cd6 0xad60d2818c8547 0x65a0b2c2d702c9)) (q (w 0x8401c42bd8376 0xbbe0b687bc8587 0x452179c7270f79 0x119a17ac00f0272) (w 0x3c2dc8141074e 0x51c0ad42f7840a 0x8140078235046e 0x1e7423341478216)))) (q (q (q (w 0x81400784b10c2a 0xbd418c815b820a 0x8dc0748110846f 0x37c05982028223) (w 0x80e17a8205086a 0xf042d1880f08e9 0x3aa11bc21105a6 0x814403823702ae)) (q (w 0x3c0ce82030222 0x9bc23184ee81d7 0x5140ab84b1061e 0x3ac04c86a10baa) (w 0x6741018111100e 0x3442d140eb801e 0x8440a18459081a 0xc3c0ab864d0132))) (q (q (w 0xe7c31282630b72 0x44417a880701d6 0x3ae0ce8203001e 0x13020a2c66301a5) (w 0x71c07584f91056 0x13841028807033a 0x158a075c203001e 0x1cf40c741c7903e)) (q (w 0x71c0a184ef00d6 0x101c20283fd08a2 0x1c5c27080d1001e 0x12c43bc8099061e) (w 0x55c0a081490c9a 0x80c07585d10f12 0x44417a8205100e 0x2fc36b80ec81d7))))) (q (q (q (q (w 0x19340a3811102b6 0x81417a80eb05ee 0x5b41b5818481d7 0x81421a800f0ef2) (w 0xc94076411181d6 0x3c363860f0632 0x50610284350222 0x1e743c441478762)) (q (w 0x5040a4c10702ee 0x15a0a0c1470fce 0x61a022c2b3008a 0xcdc0764057837e) (w 0x1e34095812d079a 0x2fc02280570552 0x5040f381e50232 0x3ac1028435028e))) (q (q (w 0x15e1028668808b 0x1b1c2fa836d0659 0x52410287e7001e 0x1dda02bc7e700ae) (w 0x78c0038015001a 0xec436386690da6 0x814007804500ae 0xd9c25840458222)) (q (w 0x3c02286c30d8e 0x14e2022c2050222 0x6942474057801e 0x17a40a287ef0236) (w 0x130412d84ba817f 0x3b624084ab097a 0x17e205fc00f017e 0xffc1de8387073e)))) (q (q (q (w 0xd7420384090b2e 0x13e427b84f501a6 0x56407680bf0f36 0x201c02b80e309c2) (w 0x1160078045040a 0x15742af835d0471 0x70202bc5630e7a 0x18c27b40bf850a)) (q (w 0x1142fe40ed8922 0x1cf403587f8808b 0xa2c155411189de 0x102420c81510233) (w 0x3c38b811101a2 0x37c074880709c2 0x6f410282350132 0x13da088c0eb008a))) (q (q (w 0x1384007828b0ff6 0x13ba095c6a10262 0x3c38b812b0ff6 0x444350813109c2) (w 0x6f411a80e901be 0x201c10280eb008a 0x20040468132808b 0x160a046c00f08ee)) (q (w 0x1fa42bc40df80be 0x446351880681d7 0x1ef2095c3190611 0xc6428b412d873a) (w 0xd041c8812c8267 0xb7440e4141851a 0xb7437841458bda 0x52610087bc828f)))))))) (q (q (q (q (q (q (q (w 0x1e2c022837f028d 0x1ef2087c1bf021e 0x5843de415b852e 0x58e0b187bc82c3) (w 0x5ba0b6c5b10f79 0xe9c3de416f8712 0x6161c4829e82ef 0x1ef20c3c29d0f79)) (q (w 0x59c3de41bd8536 0x5ae0b587bc82cf 0x1ef20dfc62d0f79 0x194c3de41c18cda) (w 0x7961c4868e838f 0x1aa2100c6790f79 0xe2420742038712 0x84636e87bc840b))) (q (q (w 0x25211ac3890d55 0xe2432740958712 0x8e638587bc846f 0x1ef212dc72b0f79) (w 0x1c3c3de42638e52 0xa2e1c4871284df 0x1ef214bc3b90f79 0x1f3c3de429b8f8e)) (q (w 0xa7e2d387bc853b 0x1ef2154c6b10f79 0xe243b042b38ffe 0xbde1d487bc85eb) (w 0x1ef217dc7f50f79 0xe243e642fd8fe2 0xc5620f87bc860b 0x1b1a193c3890dcd)))) (q (q (q (w 0xe543de43298712 0x70e1c481c28657 0x1ef20b4c1690f79 0xe2411142138426) (w 0x13e02787bc8447 0x1ef2196c3970f79 0x20e43de432f8ab6 0x7360e687bc866f)) (q (w 0x11a120c3890481 0x3dc3de40478712 0x4f609e87bc81ef 0x1a9a0c8c1910f79) (w 0xe2404b433b8712 0x94612887bc812f 0x1ef20d5c1ab0f79 0xe2408a4025804a))) (q (q (w 0x6d61c481b4822b 0x1ef20f9c1f30f79 0xe2401b412f825e 0x43608687bc806f) (w 0x1ef2030c0610f79 0x93c3de40c18182 0xa1e1c48286849f 0x1ef20bec17d0f79)) (q (w 0x19543de433d8dd6 0xd1e1c485f4868b 0x143a117c22f0f79 0xb040144349897e) (w 0x60402d402984ce 0x15404782af0186 0x5ac13781bd058e 0x123202ac07d0156))))) (q (q (q (q (w 0x37a02dc491050a 0x41c125408f81d2 0x30e1e784fa8157 0x13cc274820505b9) (w 0x254061416b8186 0x13a427982e105b6 0x25630c86ff02d6 0x80a0b5c6510405)) (q (w 0x60612b82710642 0x614029836d0c39 0xbb42fd8237054a 0x1864143823502b2) (w 0xc640b584e909e6 0x5ae04a86fd09de 0x17ec04c80cf0955 0x11e412a828d0612))) (q (q (w 0x186402284e7075a 0x120c27c8319100e 0x13cc11b82230cd6 0x13bc18c82cf09d2) (w 0x33e0b580950dfa 0x13bc067818105d9 0x25427484f30dfa 0x1dc26540958186)) (q (w 0x13c02582fc8187 0x1502027c25b05e6 0x7d429340cf8aa2 0x9f440a416b832a) (w 0x6f63bf856a8303 0x7d6269831b0a2d 0x5ae0b5819509f9 0x9720cac73d0bd1)))) (q (q (q (w 0x6f416f4223837a 0x92e0de841c846f 0xbb212ac1bd0c65 0x6f40044257837a) (w 0x96e0de82dc8013 0xc7a100c1bd0401 0x6f4178425d837a 0xf60de803c84cf)) (q (w 0x1c62137c1bd0c15 0x6f43e0427d837a 0x8e0de8022850f 0xbf2152c1bd0c5d) (w 0x6f43ef42af837a 0xb6e0de832a8583 0x16aa09bc1bd026d 0x6f407242dd837a))) (q (q (w 0x25e0de809681cb 0x9aa0f0c1bd03c1 0x6f40a3426b837a 0x13e0de804e828f) (w 0xad20dec1bd0f4d 0x205c40a42b580c6 0x6bc01181c885bf 0xa2429440238216)) (q (w 0x18a40c2410b8a6a 0x6be1048008830b 0xf3c2a782890561 0xbc60ba845885db) (w 0x8ce14982330611 0xbf62b2883d0561 0x7f20bcc17902dd 0x18c412a41fd80ba)))))) (q (q (q (q (q (w 0x6ba0f9c15b03e6 0xdb40f241af8046 0x1bc17585d883cb 0xe041818304863f) (w 0x8c00486c10272 0x50c2af40238412 0x64a0a1c30f0632 0x64e01880b70276)) (q (w 0x43401a83190abd 0xcf441881730c02 0x21403f86470326 0xd243a5821e806b) (w 0xcc2be810d034e 0x190a03fc523097a 0xaa40e081ef033a 0x191c02e807f065e))) (q (q (w 0x3c2918085097a 0x7a203fc0790922 0x1a7409d830507ca 0xac401880b704e6) (w 0x43401a807e821b 0x56c24e40358c8e 0xd40b381c70c92 0x18e4116831280ff)) (q (w 0x9240cc8695089e 0x5841f7828103de 0xab4109849106d2 0x88c11b82a10472) (w 0x9bc013855f04e2 0xb3438f824b05b6 0x15f41e883450cb6 0xcc287883102e6)))) (q (q (q (w 0x148c29b856900fe 0x42c01a8549001e 0x97c2e284bc804f 0xb342eb827d04de) (w 0x152429b871d0cb6 0x11bc170861680ff 0x14dc02c82710446 0x5860138031021a)) (q (w 0xc2c32e8023047d 0x1640b0827b0ada 0x1fc149810d0a6e 0x9c01a82b10062) (w 0xb9c17885928047 0x92c2af846f009a 0x148c29b830f0632 0xd401184e1001e))) (q (q (w 0x43429b80590562 0x148a011c0270062 0x44c270800f0bde 0x8c0cb819d0336) (w 0x20242914023806a 0x2b425e8099001e 0x28c25280b50a1e 0xd605a8030804f)) (q (w 0x1360a181df0a91 0x15f402681490aa5 0x101422888310066 0x2d4024809901a2) (w 0x13dc2b980ad097a 0x185a013c035004e 0x9c18488310632 0xdd40964035830e))))) (q (q (q (q (w 0xd400a800702da 0x340138187061a 0xac409585b6806b 0x9c02980498a92) (w 0x9c024404d806a 0x20b42704049806a 0xa640228523009a 0xd415880270092)) (q (w 0xb1a013c0350062 0x42c001403580de 0x12608583f68007 0x3ca026c10b07e1) (w 0x42c09140538216 0x6e085801a80ff 0xb6a051c0a90399 0x17242a440a985c2))) (q (q (w 0x9b40de82c504be 0x185c29b830d0612 0x2a414d40ad82b6 0x185c29b80ad0366) (w 0x1f2c00b40ad80ba 0x56c05684bd0106 0x2a41a24017804e 0x14dc30b80170153)) (q (w 0x2b60de824c802f 0x1262079c2d50e89 0x42e25784c3099a 0x13a086c15b0611) (w 0x6440cb412380c2 0x9aa0b0c167053a 0x1e8c19a416d81c2 0x10c423e84550576)))) (q (q (q (w 0x69424441738856 0x1341a141878a9a 0x4b40f18622809b 0x37407c824501fa) (w 0x4cc29740dd81f2 0x13241e8853d0c02 0x188a06ec0f901ba 0x4cc073412d83ea)) (q (w 0x145c192842281cf 0xb6414884848267 0x1bc06141918a26 0x64e31183dc8187) (w 0x65e07e80fb052d 0x1872037c06f0291 0x40c0cb41498326 0x3f401b804e8207))) (q (q (w 0xc21e823a806f 0x4de05b81368007 0x206c0c781570281 0xc9425041418236) (w 0x3c4077814c8327 0x666035837c81e3 0x1e620cdc07f0889 0x5ac16f41a581ca)) (q (w 0x3ec07e82f28367 0x19e03380d281f7 0xaca07ec2af100d 0x165c33941338266) (w 0x6f61ae8229085a 0xf4c28182890061 0x64e18c81928063 0x140c270819b051d))))))) (q (q (q (q (q (q (w 0x13820f1c4c70a12 0x16b4283413f827e 0x2640ad812b03eb 0x9b40f142098a2a) (w 0xa1428383190616 0x145404c85030a1e 0xc410488070a1a 0x1ac07e413f827e)) (q (w 0xc640f940fd80ba 0x7540e9822483c7 0x344202842b09c2 0x132209fc13f0ede) (w 0x6fc10b808704e6 0x112c08441d3855e 0x34c009840704da 0x201c14a85030a1a))) (q (q (w 0x4e1eb809903a6 0x9fc13a802d0005 0x1a4270819b0007 0x201c14a8013007e) (w 0x14241eb809903a6 0x87a009c503098e 0x17403c816b003e 0x7cc31882a50636)) (q (w 0xf5c0ad86010e9a 0x4fc00980c90266 0x411e401f8062 0x12421d84470476) (w 0x101c225846d04ea 0x14242c782d1019a 0x61eb82950a06 0xf5c072816b0b21)))) (q (q (q (w 0x201c0ee80010fd6 0xf5c2898013003e 0x3240188133027e 0xda000c13f07a2) (w 0x1a52009c07700de 0x4c3d9819107b6 0x144c1eb85070662 0x2052009c30f09ca)) (q (w 0x4c18d816b0b0e 0x18ec02e82730466 0x56c15781bf021a 0x144c018813f07ae) (w 0x4e04c800109ca 0xf6422983db0301 0x201c2898507023e 0x16642c487b2803f))) (q (q (w 0x6cc18d8309051a 0x2640098807003e 0x1394289813f07ae 0x1f12009c001024a) (w 0x87c20383db0b2e 0x4c092813f019a 0xc8c24d402d8002 0x141c1388311065a)) (q (w 0x121416782e5046e 0xb402e805f068a 0x1394280813f0062 0x102016c001024a) (w 0x45c2cb844b034a 0x116c203816b03f2 0x1ac33d85cd043e 0x4c0168807003e))))) (q (q (q (q (w 0x144c28684e5024a 0x409f83d70a02 0x312000c13f07a2 0x4315401385ae) (w 0x100c078807e8003 0x80411583c4803f 0x9aa016c15b02ee 0xe8c2a6403781d2)) (q (w 0x3340eb8152807f 0xc9435e40418196 0x1a604c80fc8093 0x76412388690ae5) (w 0x1e61e981db00d2 0x1a403c82470ab9 0x1a61e981d903b6 0xda411b8049092d))) (q (q (w 0x56c12e832d0cfe 0x12405c871e8093 0x13c0ad83450cb6 0x17c064800f01fa) (w 0x1ac403805d0bba 0x102024c3d107a6 0x102027c4e10232 0x1a4024804f0e7a)) (q (w 0x3c37f84e1001e 0xcfc403404183ea 0x10403580df011e 0x1394129800f09ca) (w 0x201a024c00f0a1a 0x32409681990152 0x13e020800f00ba 0xf440f180eb09c1)))) (q (q (q (w 0x4b402483d3009e 0x102034c0c90082 0x64c0ef4079900a 0x27c3a485eb03f6) (w 0x1e406480410666 0x104096803680f3 0xfc301408f8192 0x15242a3854d030e)) (q (w 0xc640ef83a4807f 0x3342038597007e 0xa540b287b2807f 0x112c047803f10ba) (w 0x201c03c80cd080e 0xf4c027803300d2 0x3c1be80410092 0x2c413981b4807f))) (q (q (w 0xa6401a400d801a 0x96401f875c806b 0x53a01fc1a90bfa 0x97c1ab404180a6) (w 0x97c02e82cc8093 0x10e01f8042809f 0x11740c6804f06b1 0x1d72027c11b0842)) (q (w 0x18aa000c03f0002 0x1a62178053807e 0x123c15a80410c25 0x1674210843901c2) (w 0x18f421588070b16 0x14cc017822703c6 0x68c034850d0ace 0x17f400084e100a6)))))) (q (q (q (q (q (w 0x13842178042805f 0x15f2017c02f01fe 0x147a017c02f0f56 0xcc0174041828a) (w 0x10e0708488805f 0x157c2ae849503fd 0xbe017837c80d3 0x10a000c0330001)) (q (w 0x60c0de8439034e 0x151c41983190c7a 0x14c3b7803f0a9a 0x2a2021c5fd0002) (w 0xa240214079810a 0x1441cf863e8087 0x3840ce817f0922 0xeac21c85970e72))) (q (q (w 0x178418c842d0226 0x15f41a4857f044a 0x1e4403863d0086 0x14c018876f07a2) (w 0x427085fd007e 0x17f40738033005e 0x1122017c1d10003 0x57c0004031850a)) (q (w 0xfe0b180008067 0x2021c2070001 0x4ec00040518272 0x1e605b800080a7) (w 0x2047c0b50001 0x7a4000409f8166 0x2ce0f580008163 0x205ac1e70001)))) (q (q (q (w 0x7b400040b7841a 0x3160b380008173 0x2064c20b0001 0x1b400040cb8be6) (w 0x3360e0800080db 0x2072c1c70001 0xbc1a540e78d3a 0xbe01783d481d3)) (q (w 0x2075c2110001 0x1b0c00040fd8d82 0x426145800081ff 0x2086c78b0001) (w 0x1f2c0004117850e 0x47e14f80008233 0x2092c2a90001 0x1f9c000412d8ec6))) (q (q (w 0x4e617b80008267 0x209dc2fb0001 0x1bcc000413f8dca 0x57e0b4800082a7) (w 0x20b1c1cd0001 0x90400041658652 0x5a6134800082cf 0x207bc0f70001)) (q (w 0x724000416b84ee 0x2be057800082ff 0x209ec13d0001 0x28400041818676) (w 0x24e04980008143 0x2012c0250001 0x7140004115822a 0x18603080008307))))) (q (q (q (q (w 0x2060c0c10001 0xcf400041878baa 0x1160228000831b 0x20c8c7090001) (w 0xcdc000410f821e 0x66630e80008327 0x20cdc29d0001 0x15400041a5840a)) (q (w 0x6a6303800080ab 0x202cc0590001 0x28c00041af835e 0x6ce13d80008147) (w 0x20d5c1ab0001 0x5840004017802e 0x4de09b800082c3 0xa8a000c1490001))) (q (q (w 0x2de05b81b3064a 0x48c131822f032d 0x794185412382b6 0xc9c0bf41498632) (w 0x6ce0f780b0832f 0xf2026c0670099 0x19e05c81150322 0x9b418386290405)) (q (w 0x12c003871e822b 0x61c022816f068e 0x17dc3a8404b85da 0x646270813103de) (w 0x64418c83730615 0x4b41b682f48323 0x12c0c880b502de 0x8c405e84ae825b)))) (q (q (q (w 0x4b417640bd900e 0x646025862a825b 0x68c2f782890fc5 0x7bc0b241b589c2) (w 0x13840da87ef0bc2 0x13ba0b2c191025a 0x25437e81918d96 0x9c0c0416582ca)) (q (w 0x4b6176812d02ca 0x59640382dd0289 0x16a402f806b090e 0x4b409880510a3e) (w 0x148408d84af09c6 0x6f6270804b09ce 0x88c06480470a3d 0x99c0e782c70162))) (q (q (w 0x17c0358487100e 0x70627384e300ba 0x2cc05e80c90081 0xff40c78157071e) (w 0x34c2768407033a 0x139c08d81bd0382 0x12c27084af0a42 0x442020c4e3025a)) (q (w 0x10ac113819d028a 0x169420d859d0802 0x13205ec4e109c6 0x67c0fb809b013a) (w 0x128c20085f702ba 0x53c05b841b0bce 0x48405e84d50ace 0x4b409880510582)))))))))) (q (q (q (q (q (w 0x1782026c4e10082 0x60204dc4e10366 0x1cf204ec807063e 0xc741428223042a) (w 0x27403585bd03de 0x1f8c08d83bf091e 0x138c096804d0136 0xa0a026c4e10082)) (q (w 0x6c165843f04be 0x11ec215805d0056 0x642015c2270b96 0x13404a84eb050a) (w 0xc3405d84b2809b 0x12040a28047100e 0x89c3458223033a 0x7bc221842b063a))) (q (q (w 0x6c425c841b0b3a 0x4b409880510b4a 0x12ec08d804109c6 0x26c270804d0956) (w 0x13425d84ab0236 0x592020c4e10082 0x133c2d4849100d6 0x4b409880511082)) (q (w 0x148c15584f7097a 0x10427084e30096 0xbb402080270302 0x123c1ad80a0804f) (w 0x7c1df846b070e 0x43c086852106f2 0x1062b9856709c2 0x11e02180cb08e5)))) (q (q (q (w 0x15dc02381b50a41 0x15e425d85730082 0xb2c02485248083 0x148c24382371052) (w 0x20fc0a480308093 0xc408380668063 0x6740d181470afa 0x201c0e78049044e)) (q (w 0x17c035845f0856 0x11c20b859d00ba 0xbb427181510bd2 0x4ca018c4e10236) (w 0x13040bd878706f2 0x12625e810f030e 0x120408681350141 0x12bc2f7868b0202))) (q (q (w 0x167421584650092 0x12f4270811b02a2 0xf3c02080310986 0xc643a34031804e) (w 0x1edc277404181fe 0x13e43c383790dfa 0x13dc02184eb0082 0x106278801f08d6)) (q (w 0x13ec270804709ce 0xc427a84ab079e 0x50415f4027804e 0x54408d820e8063) (w 0x138406884090832 0x10e3ae80270132 0x4fc0bc83010cdd 0x10643808045011e))))) (q (q (q (q (w 0x25404c80d10812 0x1e404784c509c2 0x1040b78092808b 0x11427384e109ea) (w 0xbb402184ab011e 0x14c1824027804e 0x52c1c2404184e6 0x1e402980410162)) (q (w 0x3c3a8404381ce 0x4da023c027008b 0x78413285db0da2 0x96c05786810596) (w 0x138410b81a50126 0x11e1768027008e 0xa2024c00f09b9 0x3bc01581cf0076))) (q (q (w 0x11ec2f785e70132 0x5d43eb8445033a 0x1cc4043811d036e 0x2c2014c4e1042e) (w 0x39c03c804107ca 0x6242a0402b80a6 0x24c08b8029036e 0xac39881090092)) (q (w 0x9c02384e1042e 0x8e17680270046 0x1b440bf835f0cf9 0x2b436540298372) (w 0x8e17680230077 0xe0407e81530609 0x1382020c0510192 0x9c0d780590126)))) (w 0x9c01580450082 0x20c3cf078e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,7932865651053270589578),(1,100948220838655849622814726),(4,98967590600839),(6,117658415620211),(7,1581239),(9,544983388365512729),(11,14429339760),(13,1860211499386290207),(15,1950113618595274783),(16,118761685377159),(17,968380583116693535),(18,109413688991858),(19,106664843001971),(20,136903694672041),(21,16979681395),(22,1139547609352388722),(23,27381432434),(24,59489890163013391590610494728813535254),(25,12282405043),(26,118761685459091),(27,123708078825625),(29,139103322169538),(30,98968060395688),(31,12148170866),(32,9187487461687119732767),(33,16912572531),(39,1022603459960624828984276213807),(42,968361341395034226),(43,74961665777190732219211823),(44,873798945037435014),(45,123155503505432),(48,124259243548786),(50,12618090908207934595091),(52,74961665921305921972863041),(54,123705729687699),(55,118207768846450),(57,1013410532143874201),(61,7158160953350030549130),(63,15975330763532491046943),(68,6715326496793754263686),(70,8301998709603099164824),(72,391848905400533017),(73,97860897333279),(75,9335065930523223466099),(79,1302683),(81,100616723734642),(82,1657461009898373217),(83,9150296712868308394014),(84,1013428126678696050),(85,139104932520117),(89,103366039781530),(90,12617924762),(92,11946770586),(95,53332153065543),(96,101167351906418),(97,8265109703064537874528),(98,12282388594),(99,138551350943808),(102,100615649845362),(103,1008923974476439630),(107,657601420891922529),(108,1117015867252408409),(110,94018043199622),(111,83566574952471),(114,100616455241842),(115,1802379),(116,26576126066),(117,101167352053874),(118,819738702582046743),(120,20267261987),(121,3800466176182080233497),(122,23757471843),(123,12281856078),(124,873792345753075846),(125,7932973730296428019826),(129,76171477094560799264915570),(132,139104865329267),(133,11807051219843931144222),(138,1013430876799656011),(140,1720459),(143,103366375325810),(145,623996741539544467459435217010),(146,101167352037490),(147,113643491678320666228826199),(148,1288129559187275807),(149,139103322128538),(151,1139547609419292786),(156,136903292002418),(157,103366375350386),(158,100615649935474),(161,12987647360101405032535),(164,76473708689112331105550451),(170,118761685704851),(172,963870386419859479),(173,14430134386),(175,100615381368946),(176,103366442541170),(177,100616723710066),(179,819742553691742323),(180,14765711507),(181,139103456174248),(182,123708078547097),(184,12618009843414642122777),(185,11843503302996367433750),(187,139104933027954),(190,1139547609688113266),(192,819748601005752435),(193,16980385965),(194,1013427578063700083),(196,1116976276981792833),(198,12282060914),(201,139100503253106),(202,8264961052933773058070),(203,9298280510624181411955),(204,11946770591),(205,101167351783538),(212,14765629597),(213,12282126450),(215,136901479989383),(219,100616656593031),(223,118211057238130),(225,138552827535475),(241,1139534415212855410),(248,9150296712869919252510),(254,103913982795807),(263,102),(268,544992735355478041),(270,67707852753721205614714937),(272,139104597319885),(280,117660629655616),(282,123709421101171),(283,977399330331181209),(289,626472924513693461712236642456),(295,1013428123927109746),(296,1121514514984001650),(298,1013429227600052418),(299,1121520016837673154),(311,1139526168003281090),(316,9150404781665971068950),(327,1504258906229694538),(333,118761685311602),(339,13208985767141974523934),(341,100063074705447),(343,118207835979890),(350,1121496924475826326),(353,118761685377162),(365,1013428127081709682),(374,2064499),(375,1139547610090487922),(380,138555109081203),(382,138553498501235),(383,105560700362816),(394,1139547609419415666),(395,15101173914),(399,136903627317395),(418,118761685434482),(428,13208332681418425950255),(446,1490998),(466,835663),(470,1116998272919207993),(473,7084369466302363197462),(506,3252579),(510,3449143),(514,3383583),(518,3547423),(522,1441288232415461441),(524,3481903),(528,3383607),(530,391843957598109727),(531,9150548930945954291766),(532,157236001497113),(537,3547457),(549,3449175),(558,3383655),(559,3449191),(568,544999332492353592),(571,1013416029702013078),(573,35737886253082),(574,3383639),(596,4464621029226359300152),(614,175930249584669),(616,6752183951195412414550),(622,123158188138560),(624,46),(642,3800281511003024515097),(654,123158187860032),(655,864790096045736000),(705,1245208),(714,19260776504),(718,3383599),(734,35738154688534),(736,2629943),(737,292764214899187734),(741,35737886253078),(753,118208238706835),(755,35737886384170),(756,25841073643542),(759,35737886384166),(763,35738154819626),(766,224),(770,139096073543773),(774,1835086),(784,80273610948687),(789,1572928),(797,14094540954),(798,15100797085),(802,544971292730974230),(819,14764630091),(837,175926222970905),(849,157236001693727),(855,12618036865563303231567),(895,15033876534),(899,21542330410),(906,123155906437150),(907,15033679902),(918,7932924197847889428614),(919,3800322043399670800406),(920,123155101335686),(921,116009148244110),(927,8264961062281769508903),(928,391843407305424927),(929,463918594066341919),(935,1008893185533534238),(936,15033958464),(937,86869002690590),(942,1294366),(943,138546787311687),(953,968383331963191431),(954,716157013214707846),(955,7158142932354115649670),(958,10201473048),(960,65289927304997658451706002),(969,10603847710),(982,15033311334),(1009,100060793004071),(1012,463901001343295510),(1014,463901001343295513),(1024,1013416029702013070),(1025,103915324973103),(1027,1753174),(1042,138548666589208),(1047,7158165463545855164550),(1072,138552827338838)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2575103,get4 s2575103 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2575103 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x6dc14280690ac5 0x24c0198059007a 0xce270802b0212 0xcd40528605024d) (w 0xb4c22c846b08ea 0x15042a6853f003e 0x138401985470a86 0x199a019c00f0ea2)) (q (w 0x116414786af0286 0x15cc03f8445089a 0x15242be855301b2 0x1d44019856909ae) (w 0x8c013800f09c2 0xf3c17e40338082 0x24c28f40338066 0xac12b80590052))) (q (q (w 0x2ac00784e1046a 0x8c0138183035e 0xc23d40298066 0x113400c819d00ca) (w 0x1fc02c8197088a 0x153c293875f0126 0x21840e184df0ae2 0xa4270800f079e)) (q (w 0xa3a001c023004e 0x25c19c4019822a 0x103421484870053 0x146428d8019088a) (w 0xc64013800f0a42 0x86401484888057 0x151c2a6853f06ba 0xc011802b0512)))) (q (q (q (w 0x1112001c0330632 0x154c2b98019003e 0xc2b485490a46 0x1384013800f0632) (w 0x1d7417680330046 0x6607c81808007 0x7e0cc88030169 0xe400c807d01b5)) (q (w 0x11fa011c00302ce 0x89c0d08497099a 0xc0b38018804f 0xa613080308033) (w 0x5a4073872d0031 0x10c268402b8006 0xc64011808502aa 0xc15b82550056))) (q (q (w 0x1cca011c5fd062e 0x17dc293402b8072 0x2e40f78131079e 0xac0958777016a) (w 0x342fe84e10032 0x1dd2015c0030046 0xac02c80b900f6 0x360018023001a)) (q (w 0x82011c02706f9 0x524176402185c6 0xc5c12a82c90526 0x8400381810ee6) (w 0x17f4001808301b6 0x1c1c3454021801a 0x31c1e7882509f6 0xae0c2812a804f))))) (q (q (q (q (w 0x17f400680070042 0x60409884e1004e 0xbb2010c00d000e 0x952013c1af0306) (w 0x36c2fe82c3062e 0x1d7c15c40318006 0x11c4215838b08fa 0x149c0d382d7044e)) (q (w 0xf3c17c8861104a 0x1c00280310056 0x3401080270102 0x62002c0030bfa) (w 0x38403680d500e2 0x1400185fd00e6 0x642f1808c800b 0x200400e80e3001e))) (q (q (w 0x1e2fe800308ee 0x74003806d0031 0xc00784771002 0xc04f80050bfa) (w 0x6740f782428007 0x1c5c0bb85cb0b7a 0xb40ac87510006 0x22c0af40058006)) (q (w 0x64c0d5802d035e 0xc0405940078006 0xfa401f813906d6 0x4bc0be816b0396) (w 0x361778177062a 0x95a002c0070009 0x1c00680050442 0x12ea002c00302ee)))) (q (q (q (w 0xfd407a804f0036 0x56c1be80e9005e 0x1674078800309c2 0xf5c3a882270856) (w 0x1e2708005075a 0x12f427b82ab0849 0x1d4402b8189050a 0x13840038807075a)) (q (w 0x14142904007800a 0x1a00cc4af09ce 0x6424340078076 0x6e2e581f08033) (w 0x12f425d84a90981 0xeb400c801b0b96 0x1384003880702b2 0x2640b14007800a))) (q (q (w 0x1d3c2f3847b0262 0x6e270800301ee 0x29c06081fd02c1 0x6e001801b033a) (w 0x12442a980f30ae5 0x6c00b84bd0abe 0x6e00180f70ea2 0x34402e80990279)) (q (w 0x6a00ec00301a6 0x14003800303c6 0x1494009851a8037 0x4e25784870462) (w 0x138400180c50125 0x130405384a88043 0x12f425d84b503e2 0x1c00d80130042)))))) (q (q (q (q (q (w 0x6842754005800a 0x1cfc2f740078912 0x89c21584050252 0x5c27080190e2e) (w 0x137400b40138006 0x1cfc2f440198006 0xa1410e401b89c2 0xc00d805d068a)) (q (w 0x6e0038003002e 0x8624081a10955 0x4e00980190036 0x139c243805f0765) (w 0x1cbc25d4019895e 0x13842e584810956 0x684014848e8037 0x117c22583fd09c2))) (q (q (w 0x120c07984f4804f 0x101c013802b89de 0x6c003802101a6 0x64009880702b2) (w 0x64270400789c2 0x172c06f837c8027 0x2a40ac40198026 0x12ec08d85c300ba)) (q (w 0xc00c84810956 0x1e003801309c2 0xdf400cc1a10b05 0x72003c013000e) (w 0x4c405140138b2a 0x414089821b029a 0x3ac0928161020e 0x4a00dc4e10006)))) (q (q (q (w 0x102420c801b033a 0xa2407b4013803a 0x18ac0098003097a 0x4f2002c007000a) (w 0x31404f819900f6 0x37400040078006 0x15415781190106 0x2e2000c09f02b6)) (q (w 0x4e27080b51006 0x6e00180010009 0x13ba010c2ab0b85 0x55c142848d0122) (w 0x4e04f88070026 0x13dc24880ed0041 0x201c31584e10026 0x5cc3454013800a))) (q (q (w 0x122427580cf00c6 0x18ac04f80130a82 0x4e002801b100e 0x13840c58157003d) (w 0x18c3be401b813e 0x6400d401f81da 0x10ac210837d003e 0x95c403800d0046)) (q (w 0x27c18b863d0002 0x1400180130c56 0x10542e0801a801b 0x141d6862b003e) (w 0x340018001100e 0x12a427b4013800a 0x13d427c8001084e 0x341d680130006))))) (q (q (q (q (w 0x1a006c62b000a 0x34002809f019a 0x16c24440058006 0x6fc1b78060800f) (w 0xd1414d87810112 0xc0ad8005001e 0x4e3f684e0801b 0x660018715002d)) (q (w 0x1eb400c80130b05 0x3c37f8003002e 0x2fc0b84013800a 0x6621484070896) (w 0x117c00c80290ab9 0x10a420383fd0896 0x1c403860d09c2 0x1c01584ea800f))) (q (q (w 0x4c0ac88070e2e 0x32003c005001e 0x1c00182db05c2 0x3601484e0800f) (w 0xff4225845f074a 0x17a2009c429080e 0x6e00780198fc6 0xff4225845f0019)) (q (w 0x1a8c0098407091e 0x56440384e10036 0x1d74002800f000e 0x1e002800f06fa) (w 0x232000c0030001 0x17f40008005013e 0x35c0614001800e 0xc7c00b8119000b)))) (q (q (q (w 0x944175815b068a 0x12da003c0030002 0x1ac38b400d832a 0x13841428018801f) (w 0x3c270800d0ea6 0x1d02007c007100e 0x4e27084bd0556 0x4a00cc3230351)) (q (w 0x1bfc0038807001e 0x6ac03a882e800f 0x31415e81bb031a 0x3ea007c0030002) (w 0x9440ad831f0232 0x1a00dc0030002 0xa6c0024007801e 0x56c08c8001068a))) (q (q (w 0x34408540058006 0xd642308433081a 0xd0403b82cd04be 0x9bc04c81230206) (w 0xba413880190c76 0x4643d68005046e 0xc0ad801700de 0x1627080070002)) (q (w 0xbfc2e581a304f1 0x201c270806b001a 0x1440380130e2e 0x1472002c6ff000e) (w 0xb32006c42b0452 0x117400e82a702b6 0x4ec0f7800d080a 0x6b407280090226))))))) (q (q (q (w 0x66c03a81b7033a 0x6340d58731004a 0xc003800501ee 0x9e427040058002) (w 0x1e035864500d6 0x138403587e9041d 0x2600d880706fa 0x138427387430a41)) (q (w 0x1e003837c801b 0xc0f18807001a 0x40a006c009000a 0xb940ad80350232) (w 0x3e0008003049e 0x18ac0078007100d 0x1d740048005001a 0x1742de862a800b))) (q (q (w 0x44c08f80e503de 0x10640a781510262 0x1384001801d0812 0xc00280f70f26) (w 0xc0b685fc8007 0xdc00040038002 0x2c000c0030bfa 0x1600880008007)) (w 0x14aa003c0150001 0x400180070c42 0xa 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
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
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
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
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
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
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2575103 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1528,Z3337,(R u1 Z12 1)⟩,⟨Z555,(R u40 Z2013 40),Z3919,Z555⟩,⟨(R u82 Z901 82),(R u109 Z2309 109),Z4052,(R u82 Z901 82)⟩,⟨(R u82 Z1331 82),(R u117 Z2788 117),Z4165,(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1628 u24 24) u31 31) u64 64),Z3572,(R u65 Z127 65)⟩,⟨(R u109 Z648 109),Z2117,Z3952,(R u109 Z648 109)⟩,⟨Z970,(R u109 Z2363 109),(R Z4073 u115 115),Z970⟩,⟨Z1400,Z2968,Z1400,Z1400⟩⟩,⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1689 65) 98),Z3684,(R u1 Z426 1)⟩,⟨Z703,Z2198,Z3979,Z703⟩,⟨(R u82 Z1103 82),Z2488,(R Z4105 u103 103),(R u82 Z1103 82)⟩,⟨Z1436,(R (R Z3094 u59 59) u64 64),Z1436,Z1436⟩⟩,⟨⟨Z519,Z1763,Z3792,Z519⟩,⟨Z810,Z2254,(R (R Z4022 u87 87) u103 103),Z810⟩,⟨Z1265,(R (R Z2696 u115 115) u120 120),Z4138,Z1265⟩,⟨Z1481,Z3221,Z1481,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1534,Z3464,(R u65 Z26 65)⟩,⟨Z559,(R u40 (R u8 Z2021 8) 40),(R Z3928 u103 103),Z559⟩,⟨(R u82 Z909 82),(R (R (R u109 Z2325 109) u111 111) u125 125),Z4057,(R u82 Z909 82)⟩,⟨Z1341,Z2912,Z1341,Z1341⟩⟩,⟨⟨(R Z139 u68 68),(R (R (R Z1632 u16 16) u24 24) u64 64),Z3613,(R Z139 u68 68)⟩,⟨(R u109 Z654 109),(R u98 Z2151 98),Z3962,(R u109 Z654 109)⟩,⟨(R u82 Z1000 82),Z2368,(R Z4079 u103 103),(R u82 Z1000 82)⟩,⟨Z1414,Z2995,Z1414,Z1414⟩⟩,⟨⟨(R u65 Z443 65),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3716,(R u65 Z443 65)⟩,⟨Z724,(R Z2220 u123 123),Z3986,Z724⟩,⟨(R u82 Z1115 82),(R u34 (R u18 Z2560 18) 34),(R (R Z4110 u103 103) u120 120),(R u82 Z1115 82)⟩,⟨Z1440,(R (R Z3120 u123 123) u128 128),Z1440,Z1440⟩⟩,⟨⟨Z530,(R u98 Z1828 98),Z3830,Z530⟩,⟨Z822,Z2258,Z4037,Z822⟩,⟨Z1277,(R u117 Z2732 117),(R Z4145 u120 120),Z1277⟩,⟨(R (R Z1497 u95 95) u125 125),(R (R Z3225 u125 125) u128 128),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1541,Z3493,(R u65 Z30 65)⟩,⟨(R Z613 u68 68),(R Z2089 u45 45),(R Z3936 u120 120),(R Z613 u68 68)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2345,Z4062,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1370,Z2932,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z233 65),Z1649,Z3618,(R u65 Z233 65)⟩,⟨(R u109 Z659 109),(R u98 Z2160 98),Z3968,(R u109 Z659 109)⟩,⟨Z1023,Z2381,Z4090,Z1023⟩,⟨Z1425,Z3004,Z1425,Z1425⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1735 98),Z3758,(R u65 Z450 65)⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z2226,Z3996,(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u98 (R u82 Z2586 82) 98),Z4115,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1447,(R u63 (R u61 Z3128 61) 63),Z1447,Z1447⟩⟩,⟨⟨Z543,(R u117 (R u109 Z1886 109) 117),Z3860,Z543⟩,⟨(R u18 (R u1 Z836 1) 18),Z2265,Z4042,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1286,(R u119 (R u117 Z2739 117) 119),Z4151,Z1286⟩,⟨Z1503,Z3317,Z1503,Z1503⟩⟩⟩,⟨⟨⟨Z88,Z1547,Z3540,Z88⟩,⟨Z618,(R u109 Z2103 109),Z3940,Z618⟩,⟨Z934,(R u109 Z2358 109),(R Z4067 u103 103),Z934⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2960 u123 123) u125 125),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z349 u72 72) u87 87) u103 103),(R (R Z1657 u95 95) u128 128),Z3641,(R (R (R Z349 u72 72) u87 87) u103 103)⟩,⟨Z665,(R (R Z2191 u47 47) u59 59),Z3974,Z665⟩,⟨(R u117 Z1058 117),(R (R (R Z2482 u104 104) u111 111) u128 128),Z4097,(R u117 Z1058 117)⟩,⟨Z1429,Z3017,Z1429,Z1429⟩⟩,⟨⟨(R Z510 u66 66),(R u98 Z1740 98),Z3764,(R Z510 u66 66)⟩,⟨(R (R Z775 u95 95) u111 111),Z2242,(R Z4010 u120 120),(R (R Z775 u95 95) u111 111)⟩,⟨Z1236,(R (R Z2620 u55 55) u59 59),Z4123,Z1236⟩,⟨(R u61 Z1466 61),(R u61 Z3183 61),(R u61 Z1466 61),(R u61 Z1466 61)⟩⟩,⟨⟨Z548,(R u98 Z1936 98),Z3869,Z548⟩,⟨(R u82 (R u65 Z862 65) 82),Z2269,Z4048,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1319 82),Z2753,(R Z4157 u115 115),(R u82 Z1319 82)⟩,⟨Z1515,Z3327,Z1515,Z1515⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1529,Z3339,(R (R u1 Z18 1) u2 2)⟩,⟨Z556,(R u40 Z2014 40),Z3923,Z556⟩,⟨(R u82 Z903 82),(R u109 Z2311 109),(R Z4053 u103 103),(R u82 Z903 82)⟩,⟨(R u82 Z1332 82),Z2799,Z4166,(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1629 u16 16) u31 31) u64 64),Z3575,(R u65 Z128 65)⟩,⟨(R u109 Z651 109),(R u34 Z2119 34),(R Z3955 u115 115),(R u109 Z651 109)⟩,⟨(R u18 Z972 18),(R u109 Z2364 109),(R Z4075 u120 120),(R u18 Z972 18)⟩,⟨Z1401,Z2977,Z1401,Z1401⟩⟩,⟨⟨(R u65 Z434 65),(R u98 (R u65 Z1692 65) 98),Z3686,(R u65 Z434 65)⟩,⟨Z709,Z2200,Z3980,Z709⟩,⟨(R u82 Z1107 82),(R Z2513 u53 53),(R Z4106 u103 103),(R u82 Z1107 82)⟩,⟨Z1437,(R (R Z3096 u59 59) u64 64),Z1437,Z1437⟩⟩,⟨⟨Z522,Z1781,Z3823,Z522⟩,⟨Z813,Z2255,(R (R Z4030 u87 87) u120 120),Z813⟩,⟨Z1268,(R u119 (R u117 Z2727 117) 119),Z4139,Z1268⟩,⟨Z1490,Z3222,Z1490,Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1535,Z3465,(R u65 Z27 65)⟩,⟨Z560,(R u40 (R u8 Z2031 8) 40),Z3929,Z560⟩,⟨(R u82 Z910 82),(R (R (R u109 Z2326 109) u111 111) u125 125),Z4058,(R u82 Z910 82)⟩,⟨(R (R Z1364 u31 31) u59 59),(R u61 Z2918 61),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z211 1),Z1643,Z3614,(R u1 Z211 1)⟩,⟨Z656,(R u98 Z2154 98),Z3964,Z656⟩,⟨(R u82 Z1007 82),Z2369,(R Z4080 u103 103),(R u82 Z1007 82)⟩,⟨Z1421,Z2997,Z1421,Z1421⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1730 98),Z3719,(R u65 Z446 65)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R (R Z2221 u111 111) u123 123),Z3988,(R (R (R Z745 u7 7) u16 16) u31 31)⟩,⟨(R u82 Z1120 82),(R u34 (R u18 Z2561 18) 34),(R Z4111 u103 103),(R u82 Z1120 82)⟩,⟨Z1441,(R (R Z3122 u123 123) u128 128),Z1441,Z1441⟩⟩,⟨⟨Z531,(R u98 Z1839 98),Z3832,Z531⟩,⟨(R Z824 u72 72),Z2259,(R Z4038 u103 103),(R Z824 u72 72)⟩,⟨Z1280,(R u117 Z2733 117),(R Z4146 u120 120),Z1280⟩,⟨(R Z1498 u125 125),(R (R Z3226 u125 125) u128 128),(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1542,Z3496,(R u65 Z31 65)⟩,⟨(R Z615 u68 68),(R u109 Z2091 109),Z3937,(R Z615 u68 68)⟩,⟨Z917,(R Z2354 u45 45),Z4063,Z917⟩,⟨Z1381,Z2947,Z1381,Z1381⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1654 u95 95) u128 128),Z3619,(R u65 Z237 65)⟩,⟨(R u109 Z660 109),(R u98 Z2161 98),(R Z3969 u103 103),(R u109 Z660 109)⟩,⟨Z1025,Z2435,(R Z4092 u115 115),Z1025⟩,⟨Z1426,Z3013,Z1426,Z1426⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1736 98),Z3760,(R u65 Z452 65)⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z2229,Z4000,(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47)⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R u98 (R u82 Z2587 82) 98),(R Z4120 u120 120),(R (R (R Z1155 u7 7) u31 31) u55 55)⟩,⟨(R u61 Z1456 61),(R u63 (R u61 Z3137 61) 63),(R u61 Z1456 61),(R u61 Z1456 61)⟩⟩,⟨⟨Z544,(R u117 (R u109 Z1898 109) 117),Z3861,Z544⟩,⟨(R u18 (R u1 Z838 1) 18),Z2266,Z4043,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u18 Z1297 18),(R u119 (R u117 Z2742 117) 119),(R (R Z4154 u115 115) u120 120),(R u18 Z1297 18)⟩,⟨Z1504,Z3318,Z1504,Z1504⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1552,Z3542,(R u1 Z102 1)⟩,⟨Z619,Z2106,Z3945,Z619⟩,⟨Z935,(R u109 Z2359 109),Z4068,Z935⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2961 u123 123) u125 125),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z350 u72 72) u87 87) u103 103),(R u34 (R u1 Z1666 1) 34),Z3661,(R (R (R Z350 u72 72) u87 87) u103 103)⟩,⟨Z671,(R (R Z2193 u47 47) u59 59),(R Z3975 u115 115),Z671⟩,⟨(R u117 Z1069 117),(R (R Z2484 u111 111) u128 128),Z4098,(R u117 Z1069 117)⟩,⟨Z1430,Z3071,Z1430,Z1430⟩⟩,⟨⟨(R Z511 u66 66),(R u98 Z1742 98),Z3769,(R Z511 u66 66)⟩,⟨(R (R Z776 u95 95) u111 111),Z2250,Z4011,(R (R Z776 u95 95) u111 111)⟩,⟨Z1247,Z2647,Z4134,Z1247⟩,⟨(R u61 Z1467 61),(R u61 Z3184 61),(R u61 Z1467 61),(R u61 Z1467 61)⟩⟩,⟨⟨Z550,(R u98 Z1937 98),Z3872,Z550⟩,⟨(R u82 (R u65 Z864 65) 82),Z2271,Z4049,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1323 82),Z2767,(R Z4162 u120 120),(R u82 Z1323 82)⟩,⟨Z1516,Z3328,Z1516,Z1516⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1530,Z3460,(R u65 Z24 65)⟩,⟨Z557,(R u40 Z2019 40),Z3924,Z557⟩,⟨(R u82 Z906 82),(R u109 Z2320 109),Z4054,(R u82 Z906 82)⟩,⟨(R u82 Z1334 82),(R Z2805 u120 120),Z4167,(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z3578,(R u65 Z129 65)⟩,⟨Z652,(R u98 Z2145 98),(R Z3957 u120 120),Z652⟩,⟨(R u82 Z997 82),(R u109 Z2365 109),Z4077,(R u82 Z997 82)⟩,⟨Z1404,Z2978,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1694 65) 98),Z3688,(R u65 Z437 65)⟩,⟨Z716,(R (R Z2217 u111 111) u123 123),Z3984,Z716⟩,⟨(R u82 Z1109 82),(R Z2538 u115 115),(R Z4107 u103 103),(R u82 Z1109 82)⟩,⟨Z1438,(R (R Z3118 u123 123) u128 128),Z1438,Z1438⟩⟩,⟨⟨Z525,(R (R Z1795 u103 103) u115 115),Z3826,Z525⟩,⟨Z816,Z2256,Z4034,Z816⟩,⟨Z1273,(R u119 (R u117 Z2729 117) 119),Z4140,Z1273⟩,⟨(R (R Z1495 u95 95) u125 125),Z3223,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1536,Z3467,(R u65 Z28 65)⟩,⟨Z562,Z2064,Z3931,Z562⟩,⟨(R u82 Z912 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R Z4059 u115 115),(R u82 Z912 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R u61 Z2919 61),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z212 1),Z1644,Z3616,(R u1 Z212 1)⟩,⟨(R u109 Z657 109),(R u98 Z2157 98),Z3965,(R u109 Z657 109)⟩,⟨(R u82 Z1009 82),Z2370,Z4082,(R u82 Z1009 82)⟩,⟨Z1423,Z2998,Z1423,Z1423⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1731 98),Z3724,(R u65 Z447 65)⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R (R Z2222 u111 111) u123 123),Z3992,(R (R (R Z746 u7 7) u16 16) u47 47)⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u98 (R u82 Z2577 82) 98),(R Z4112 u103 103),(R (R (R Z1151 u24 24) u31 31) u55 55)⟩,⟨Z1444,(R Z3123 u128 128),Z1444,Z1444⟩⟩,⟨⟨Z539,Z1852,Z3854,Z539⟩,⟨(R Z825 u72 72),Z2261,Z4039,(R Z825 u72 72)⟩,⟨Z1282,(R u117 Z2736 117),Z4148,Z1282⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z3227 u125 125) u128 128),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1545,Z3536,(R u65 Z32 65)⟩,⟨(R Z616 u68 68),Z2093,Z3938,(R Z616 u68 68)⟩,⟨Z922,(R u109 Z2356 109),Z4064,Z922⟩,⟨(R (R Z1389 u95 95) u123 123),Z2948,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1655 u95 95) u128 128),Z3632,(R u65 Z238 65)⟩,⟨(R u109 Z663 109),Z2166,Z3970,(R u109 Z663 109)⟩,⟨Z1037,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z4095 u120 120),Z1037⟩,⟨Z1427,Z3015,Z1427,Z1427⟩⟩,⟨⟨Z455,(R u98 Z1737 98),Z3762,Z455⟩,⟨(R (R Z773 u95 95) u111 111),Z2230,(R Z4005 u115 115),(R (R Z773 u95 95) u111 111)⟩,⟨(R (R (R Z1231 u72 72) u87 87) u120 120),(R (R Z2615 u55 55) u59 59),Z4121,(R (R (R Z1231 u72 72) u87 87) u120 120)⟩,⟨(R u61 Z1457 61),(R u61 (R (R Z3149 u45 45) u53 53) 61),(R u61 Z1457 61),(R u61 Z1457 61)⟩⟩,⟨⟨Z546,(R u40 (R u34 Z1906 34) 40),Z3864,Z546⟩,⟨(R u18 (R u1 Z840 1) 18),Z2267,(R Z4044 u115 115),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u18 Z1299 18),(R u117 Z2745 117),(R Z4155 u115 115),(R u18 Z1299 18)⟩,⟨Z1510,Z3321,Z1510,Z1510⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1606,Z3543,(R u65 Z125 65)⟩,⟨Z620,(R u109 Z2109 109),Z3946,Z620⟩,⟨Z951,(R u109 Z2361 109),Z4070,Z951⟩,⟨Z1394,(R (R Z2964 u123 123) u125 125),Z1394,Z1394⟩⟩,⟨⟨(R (R (R Z351 u72 72) u87 87) u103 103),(R u34 (R u1 Z1668 1) 34),Z3665,(R (R (R Z351 u72 72) u87 87) u103 103)⟩,⟨Z700,(R (R Z2195 u47 47) u59 59),(R Z3977 u120 120),Z700⟩,⟨(R Z1070 u87 87),(R (R (R Z2485 u104 104) u111 111) u128 128),Z4102,(R Z1070 u87 87)⟩,⟨Z1432,(R (R Z3092 u59 59) u64 64),Z1432,Z1432⟩⟩,⟨⟨Z512,(R u98 (R Z1745 u66 66) 98),Z3784,Z512⟩,⟨Z807,Z2252,Z4012,Z807⟩,⟨Z1260,Z2652,(R Z4135 u115 115),Z1260⟩,⟨Z1478,(R u61 Z3187 61),Z1478,Z1478⟩⟩,⟨⟨Z551,(R u98 Z1948 98),Z3881,Z551⟩,⟨(R u82 (R u65 Z866 65) 82),Z2275,Z4050,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1325 82),Z2768,(R Z4163 u120 120),(R u82 Z1325 82)⟩,⟨Z1525,Z3333,Z1525,Z1525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1533,Z3463,(R u65 Z25 65)⟩,⟨Z558,(R u40 (R u8 Z2020 8) 40),Z3925,Z558⟩,⟨(R u82 Z907 82),(R (R (R u109 Z2323 109) u111 111) u125 125),Z4056,(R u82 Z907 82)⟩,⟨Z1337,(R (R (R Z2881 u24 24) u55 55) u64 64),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z3602,(R u65 Z130 65)⟩,⟨(R u109 Z653 109),(R u98 Z2148 98),Z3960,(R u109 Z653 109)⟩,⟨(R u82 Z998 82),Z2367,Z4078,(R u82 Z998 82)⟩,⟨Z1413,Z2992,Z1413,Z1413⟩⟩,⟨⟨(R u65 Z441 65),(R u98 (R u65 Z1695 65) 98),Z3697,(R u65 Z441 65)⟩,⟨Z722,(R (R Z2219 u111 111) u123 123),Z3985,Z722⟩,⟨(R u82 Z1113 82),(R u34 (R u18 Z2551 18) 34),(R (R Z4108 u103 103) u115 115),(R u82 Z1113 82)⟩,⟨Z1439,(R (R Z3119 u123 123) u128 128),Z1439,Z1439⟩⟩,⟨⟨Z529,(R u98 Z1827 98),Z3829,Z529⟩,⟨Z819,Z2257,Z4035,Z819⟩,⟨Z1274,(R u119 (R u117 Z2730 117) 119),(R Z4141 u115 115),Z1274⟩,⟨(R (R Z1496 u95 95) u125 125),(R (R Z3224 u125 125) u128 128),(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1539,Z3488,(R u65 Z29 65)⟩,⟨Z604,Z2080,(R Z3934 u115 115),Z604⟩,⟨(R u82 Z914 82),Z2329,(R Z4061 u120 120),(R u82 Z914 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u61 Z2931 61),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z231 65),Z1646,Z3617,(R u65 Z231 65)⟩,⟨Z658,(R u98 Z2158 98),Z3966,Z658⟩,⟨(R u82 Z1011 82),Z2371,Z4086,(R u82 Z1011 82)⟩,⟨Z1424,Z3003,Z1424,Z1424⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1732 98),Z3745,(R u65 Z449 65)⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z2223,(R Z3994 u103 103),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u98 (R u82 Z2583 82) 98),(R Z4113 u103 103),(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55)⟩,⟨Z1446,(R u63 (R u61 Z3125 61) 63),Z1446,Z1446⟩⟩,⟨⟨Z542,(R (R Z1877 u45 45) u53 53),Z3858,Z542⟩,⟨(R u18 (R u1 Z833 1) 18),Z2262,Z4041,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1285,(R u119 (R u117 Z2738 117) 119),Z4150,Z1285⟩,⟨Z1500,(R Z3228 u125 125),Z1500,Z1500⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1546,Z3539,(R (R u65 Z34 65) u66 66)⟩,⟨(R Z617 u68 68),(R u109 Z2102 109),Z3939,(R Z617 u68 68)⟩,⟨Z926,(R u109 Z2357 109),Z4066,Z926⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z2959 u123 123) u125 125),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1656 u95 95) u128 128),Z3635,(R (R Z296 u66 66) u72 72)⟩,⟨(R u109 Z664 109),Z2170,Z3972,(R u109 Z664 109)⟩,⟨Z1057,Z2474,(R Z4096 u120 120),Z1057⟩,⟨Z1428,Z3016,Z1428,Z1428⟩⟩,⟨⟨(R Z507 u66 66),(R u98 Z1739 98),Z3763,(R Z507 u66 66)⟩,⟨(R (R Z774 u95 95) u111 111),Z2233,(R Z4009 u120 120),(R (R Z774 u95 95) u111 111)⟩,⟨Z1235,(R (R Z2619 u55 55) u59 59),Z4122,Z1235⟩,⟨(R u61 Z1465 61),Z3177,(R u61 Z1465 61),(R u61 Z1465 61)⟩⟩,⟨⟨Z547,(R u40 (R u34 Z1916 34) 40),Z3866,Z547⟩,⟨(R u82 (R u65 Z859 65) 82),Z2268,(R Z4046 u120 120),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1316 82),(R (R u117 Z2751 117) u125 125),(R Z4156 u115 115),(R u82 Z1316 82)⟩,⟨Z1514,Z3324,Z1514,Z1514⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1627 u16 16) u24 24) u31 31),Z3559,(R u65 Z126 65)⟩,⟨Z621,Z2114,(R Z3949 u103 103),Z621⟩,⟨(R (R Z966 u87 87) u115 115),(R u109 Z2362 109),Z4072,(R (R Z966 u87 87) u115 115)⟩,⟨Z1395,Z2965,Z1395,Z1395⟩⟩,⟨⟨(R u1 Z417 1),(R u34 (R u1 Z1669 1) 34),Z3670,(R u1 Z417 1)⟩,⟨Z701,(R (R Z2196 u47 47) u59 59),Z3978,Z701⟩,⟨(R u18 Z1081 18),(R (R (R Z2486 u104 104) u111 111) u128 128),(R Z4103 u103 103),(R u18 Z1081 18)⟩,⟨Z1433,(R (R Z3093 u59 59) u64 64),Z1433,Z1433⟩⟩,⟨⟨Z518,Z1746,Z3787,Z518⟩,⟨Z809,Z2253,Z4015,Z809⟩,⟨Z1262,Z2693,(R Z4137 u120 120),Z1262⟩,⟨Z1479,Z3220,Z1479,Z1479⟩⟩,⟨⟨Z554,(R (R (R Z1984 u7 7) u47 47) u55 55),Z3918,Z554⟩,⟨(R u18 (R Z900 u2 2) 18),(R u109 Z2307 109),Z4051,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1329 82),(R u117 Z2787 117),(R Z4164 u120 120),(R u82 Z1329 82)⟩,⟨Z1527,Z3335,Z1527,Z1527⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
