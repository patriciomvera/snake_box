import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2546950 : Store4 := (node (node (node (node (node (lf 155659) (lf 1433647) (lf 66526963769369) (lf 3473751)) (node (lf 113811198697611) (lf 101717107859607) (lf 827491) (lf 15435874328)) (node (lf 10537361547) (lf 113812943986823) (lf 16040943791) (lf 12214829110)) (node (lf 1859747) (lf 62128917192721) (lf 3260675) (lf 1859747))) (node (node (lf 11208351879) (lf 62126769446959) (lf 6107586635) (lf 3457383)) (node (lf 1812111379) (lf 136901614297269) (lf 131407143526567) (lf 136349911810076)) (node (lf 122606352326807) (lf 14564335817) (lf 1085498367919390896) (lf 13825163342)) (node (lf 96218610196615) (lf 132506252353681) (lf 3359007) (lf 96218610196615))) (node (node (lf 10403029131) (lf 132504104607913) (lf 123160135106716) (lf 3449251)) (node (lf 30238247673875) (lf 1581213) (lf 136904835670185) (lf 12215148598)) (node (lf 35736342749201) (lf 15906480331) (lf 136905641320661) (lf 827482)) (node (lf 12416524455) (lf 7852433429) (lf 3506479) (lf 12416524455))) (node (node (lf 25840603750411) (lf 3825639475) (lf 123710025179345) (lf 123154966773776)) (node (lf 963870385950048390) (lf 680003) (lf 1071985919098699946) (lf 1335420)) (node (lf 106113677910161) (lf 122609573945543) (lf 136905574121656) (lf 16107044965)) (node (lf 15772016811) (lf 119311441649815) (lf 3522881) (lf 15772016811)))) (node (node (node (lf 1335431) (lf 1360113478899384334) (lf 123709622509769) (lf 3391835)) (node (lf 7600770206283894702214) (lf 101167352037526) (lf 1876195) (lf 16643981336)) (node (lf 10805813403) (lf 127008023044231) (lf 8855513644349823500462) (lf 123158187999296)) (node (lf 1482915) (lf 123709085573321) (lf 3350935) (lf 1482915))) (node (node (lf 13356032135) (lf 106114751783085) (lf 1810525) (lf 3285391)) (node (lf 3422773267) (lf 136902151184565) (lf 1044962122311188646) (lf 105563719991326)) (node (lf 999887088878043286) (lf 14564270217) (lf 7852679219) (lf 128656685744206)) (node (lf 127004935774343) (lf 1728595) (lf 3490079) (lf 127004935774343))) (node (node (lf 13624270987) (lf 8855301943827497320616) (lf 15101321423) (lf 3416479)) (node (lf 47832447000599) (lf 12953428125) (lf 9150666052578913616040) (lf 13825761358)) (node (lf 35736342732825) (lf 15906611405) (lf 1117027413064843444) (lf 16107044954)) (node (lf 11879653513) (lf 14832836821) (lf 3309875) (lf 11879653513))) (node (node (lf 43432789794823) (lf 1482931) (lf 123709622460577) (lf 136349106503696)) (node (lf 84628054252200188107210760) (lf 1679561) (lf 110016824868412175078228012) (lf 15369355310)) (node (lf 123705863938193) (lf 8191291231262545068174) (lf 1024107) (lf 131956831289446)) (node (lf 3288703019) (lf 999917878962176198) (lf 3293509) (lf 3288703019)))) (node (node (node (lf 89070240874630) (lf 1071953480082866342) (lf 136904298930377) (lf 3473761)) (node (lf 7600842271574514024582) (lf 35737953558553) (lf 1892455) (lf 100066027552796)) (node (lf 1302559) (lf 1035945575865442438) (lf 1657386792527921200) (lf 128655746220096)) (node (lf 1482925) (lf 123709085573265) (lf 3547567) (lf 1482925))) (node (node (lf 110512261177481) (lf 97318524493969) (lf 53332555816989) (lf 3482023)) (node (lf 12013723795) (lf 1116998273120780456) (lf 66528037642343) (lf 123155906297886)) (node (lf 1318945) (lf 129206509478091) (lf 133605898215603) (lf 14362034262)) (node (lf 127005875298439) (lf 102158438020455122562727954) (lf 3260709) (lf 127005875298439))) (node (node (lf 86321394720907) (lf 12282405043) (lf 14966972575) (lf 86871082516496)) (node (lf 118209782145171) (lf 175926222979104) (lf 130307900334251) (lf 15033720928)) (node (lf 53330676293661) (lf 44535523139655) (lf 1693419988130267192) (lf 15369764960)) (node (lf 15637749897) (lf 1540279456911474758) (lf 3473719) (lf 15637749897))) (node (node (lf 87420906365063) (lf 2007221) (lf 1013431976446263456) (lf 1335320)) (node (lf 50029859676187) (lf 1876173) (lf 1067481769849749676) (lf 113261912113206)) (node (lf 1008911880453079196) (lf 1712209) (lf 876635) (lf 133056611369066)) (node (lf 11611234445) (lf 999917328870719638) (lf 3440975) (lf 11611234445)))) (node (node (node (lf 9597689991) (lf 1450033) (lf 6241869907) (lf 3260771)) (node (lf 7674638247921714299016) (lf 35737953542169) (lf 1612345848116068390) (lf 10469720092)) (node (lf 1288047087694561294) (lf 14027399367) (lf 132507057856721) (lf 13825065027)) (node (lf 1368103) (lf 132505178579089) (lf 3490073) (lf 1368103))) (node (node (lf 1812062219) (lf 106114751766673) (lf 68725987057693) (lf 3342709)) (node (lf 14161436819) (lf 1400987) (lf 136904835915945) (lf 131951999451166)) (node (lf 53328528793629) (lf 7315497035) (lf 133605831098546) (lf 131955757547606)) (node (lf 8486322021408760414342) (lf 117661972979858) (lf 3244331) (lf 8486322021408760414342))) (node (node (lf 1171471) (lf 16308953267) (lf 1585320401323098144) (lf 105562780467216)) (node (lf 118209782145159) (lf 12953526433) (lf 1071986469458690250) (lf 16107462768)) (node (lf 53330676293649) (lf 1504245711217672206) (lf 136905641238713) (lf 133055940280416)) (node (lf 11745468587) (lf 122610110882003) (lf 3375425) (lf 11745468587))) (node (node (lf 113810124972175) (lf 1396146674501828630) (lf 133606435250403) (lf 14362001432)) (node (lf 87421711769747) (lf 56630687899719) (lf 16175194319) (lf 126456051843126)) (node (lf 811043) (lf 62128917192783) (lf 1958111) (lf 16241361010)) (node (lf 15906250925) (lf 66526426882121) (lf 3162451) (lf 15906250925))))) (node (node (node (node (lf 9518817198302440800262) (lf 26941189316623) (lf 103972048137830297449857048) (lf 3490135)) (node (lf 96217938911367) (lf 100617327796375) (lf 860261) (lf 15704342552)) (node (lf 10671579283) (lf 127008023060679) (lf 16040911055) (lf 113262583201856)) (node (lf 10773348927599370633250) (lf 123709085573325) (lf 3285391) (lf 10773348927599370633250))) (node (node (lf 13355835527) (lf 62125695688721) (lf 6107586587) (lf 3506535)) (node (lf 3422724115) (lf 106115288719529) (lf 127008828350631) (lf 10469998620)) (node (lf 122606352326799) (lf 15638077641) (lf 1085498367650955440) (lf 123159127523406)) (node (lf 127005338443943) (lf 8855446076609906966728) (lf 3408159) (lf 127005338443943))) (node (node (lf 13624254603) (lf 132503030800529) (lf 123160135041180) (lf 3539321)) (node (lf 30238650343447) (lf 1482909) (lf 9150666052579048063144) (lf 12885426211)) (node (lf 53328528793617) (lf 13758980237) (lf 136905641320629) (lf 1876058)) (node (lf 11342766217) (lf 14564368595) (lf 3522863) (lf 11342766217))) (node (node (lf 43432789794827) (lf 7852171315) (lf 123710025179297) (lf 15369109520)) (node (lf 963870386419851398) (lf 811075) (lf 1941613) (lf 105564793733166)) (node (lf 123705863954577) (lf 122609439695047) (lf 136905573990584) (lf 16242221170)) (node (lf 129204361715851) (lf 122609976631495) (lf 3547567) (lf 129204361715851)))) (node (node (node (lf 1204363) (lf 1360112928808026126) (lf 136904298930391) (lf 3318163)) (node (lf 7600842263877932630150) (lf 100617260679318) (lf 1908965) (lf 1015832)) (node (lf 10537361549) (lf 963883583378350214) (lf 1974385) (lf 12885729344)) (node (lf 1417385) (lf 132505178595529) (lf 3449251) (lf 1417385))) (node (node (lf 7305658333200028598407) (lf 97318524526737) (lf 53332555817045) (lf 3375473)) (node (lf 5570256915) (lf 136902151184553) (lf 1071984270166769830) (lf 113260301500446)) (node (lf 999887088878043278) (lf 8560262142083443769480) (lf 134706483716307) (lf 131955220676686)) (node (lf 100617059360903) (lf 50033618231379) (lf 3522847) (lf 100617059360903))) (node (node (lf 11476885643) (lf 8855234388183685070992) (lf 15101321375) (lf 3383707)) (node (lf 47832447049751) (lf 105565197271196) (lf 1925227) (lf 14362632278)) (node (lf 53328528777241) (lf 14832738445) (lf 2039929) (lf 16241279066)) (node (lf 15637815465) (lf 16443449557) (lf 3326259) (lf 15637815465))) (node (node (lf 43433863667727) (lf 16443154611) (lf 1013431976714764496) (lf 9664692240)) (node (lf 1269787) (lf 1745097) (lf 132507057873101) (lf 131953073193006)) (node (lf 123708011454621) (lf 8781587041621250719886) (lf 1024091) (lf 136354877866086)) (node (lf 7315234859) (lf 999917878962176150) (lf 3342661) (lf 7315234859)))) (node (node (node (lf 1006706695) (lf 1071953480082866318) (lf 1008925627905638600) (lf 3490145)) (node (lf 1187857) (lf 66524816023607) (lf 57731273252903) (lf 105563585773596)) (node (lf 10551681742394114621454) (lf 5973352521) (lf 1657386792527724592) (lf 131954281152576)) (node (lf 1876141) (lf 132505178595473) (lf 3383707) (lf 1876141))) (node (node (lf 92368641532038) (lf 132503030849705) (lf 68725718605853) (lf 3506545)) (node (lf 14161207443) (lf 1116998273120764072) (lf 136905372803303) (lf 15369224222)) (node (lf 18144022470681) (lf 129206375243915) (lf 134156727894226) (lf 123159664394326)) (node (lf 6715398561535624495238) (lf 133605092925651) (lf 3326245) (lf 6715398561535624495238))) (node (node (lf 112710479126669) (lf 133602945179827) (lf 1008928926440472734) (lf 10939924496)) (node (lf 100615985488007) (lf 175926222913568) (lf 130307900137643) (lf 15436374118)) (node (lf 35736342700049) (lf 1504246261309063238) (lf 1693419988130136120) (lf 126458870415456)) (node (lf 8560118009301034123400) (lf 1540279456911474710) (lf 3506487) (lf 8560118009301034123400))) (node (node (lf 96216999387271) (lf 1499191) (lf 1013430876934635680) (lf 12214255640)) (node (lf 50029859659795) (lf 1876181) (lf 1080994217999302828) (lf 117659958689846)) (node (lf 319523) (lf 53331750412365) (lf 8389566573) (lf 15704490090)) (node (lf 15906218155) (lf 1777753) (lf 3457359) (lf 15906218155)))) (node (node (node (lf 10134560903) (lf 35737416622125) (lf 6241869899) (lf 3342691)) (node (lf 7674638256168252850316) (lf 35737953443865) (lf 1612345298024710182) (lf 123155772080156)) (node (lf 1288046537603203086) (lf 14564270279) (lf 132507057660081) (lf 737347)) (node (lf 56628540203047) (lf 132506252353737) (lf 3522841) (lf 56628540203047))) (node (node (lf 2885804043) (lf 132504104607917) (lf 123709890928797) (lf 3252619)) (node (lf 116560313360530) (lf 11946770586) (lf 136905372803273) (lf 136350046027806)) (node (lf 18144022437905) (lf 7315628109) (lf 2007157) (lf 136353804124246)) (node (lf 8486322024707295297670) (lf 1744981) (lf 3359023) (lf 8486322024707295297670))) (node (node (lf 25840603766799) (lf 133602945163411) (lf 1585320401323032608) (lf 113259361976336)) (node (lf 819742003734659206) (lf 12953460897) (lf 1071986469458690218) (lf 16241680498)) (node (lf 88521357631633) (lf 114912858300615) (lf 136905641107641) (lf 136354475212896)) (node (lf 129204361732267) (lf 119311441748167) (lf 3440961) (lf 129204361732267))) (node (node (lf 113811198713999) (lf 1396146674501730326) (lf 1053968771944571042) (lf 737304)) (node (lf 87421711769739) (lf 56630687948871) (lf 16175194287) (lf 128655075131446)) (node (lf 1368227) (lf 53331750412305) (lf 1949918) (lf 16644014200)) (node (lf 1417357) (lf 66526426882073) (lf 3342675) (lf 1417357))))) (node (node (node (node (lf 1138823) (lf 1360113478899417126) (lf 123709622509781) (lf 3539287)) (node (lf 113810124955783) (lf 101167352135846) (lf 893029) (lf 16107044888)) (node (lf 10671579275) (lf 118210990497927) (lf 16040911023) (lf 117660629778496)) (node (lf 1384611) (lf 132505178595533) (lf 3293443) (lf 1384611))) (node (node (lf 11208417415) (lf 62126769446929) (lf 6107521051) (lf 3539303)) (node (lf 3422740499) (lf 136902151184567) (lf 1071984270166999238) (lf 10940039198)) (node (lf 122606218076311) (lf 14027399305) (lf 1085497268139327664) (lf 15369617486)) (node (lf 100616656707719) (lf 8265082710607389065360) (lf 3440927) (lf 100616656707719))) (node (node (lf 10403045515) (lf 132504104607889) (lf 121510263619740) (lf 3187075)) (node (lf 47830836387863) (lf 1417373) (lf 8855486620552901755048) (lf 12886237248)) (node (lf 53330676293663) (lf 14832771277) (lf 134706483601589) (lf 15435874394)) (node (lf 15637749927) (lf 14832804051) (lf 3178801) (lf 15637749927))) (node (node (lf 43433863536651) (lf 7852171285) (lf 123710025113761) (lf 126453501706256)) (node (lf 84628054144109948558278664) (lf 696393) (lf 68727060930667) (lf 11677679662)) (node (lf 123708011454623) (lf 113813078204559) (lf 136904768684216) (lf 16644874360)) (node (lf 15771984011) (lf 122609976631447) (lf 3178821) (lf 15771984011)))) (node (node (node (lf 1335435) (lf 97318524510375) (lf 136903762043081) (lf 3375457)) (node (lf 7600842271574581174410) (lf 1515577) (lf 1941733) (lf 86871887822876)) (node (lf 14832345243) (lf 1035941177416278150) (lf 62129454063665) (lf 15369502784)) (node (lf 1482921) (lf 114912858284177) (lf 3482023) (lf 1482921))) (node (node (lf 9740205152083120300038) (lf 132503030849709) (lf 53332555817037) (lf 3441009)) (node (lf 5570453523) (lf 864792845495992488) (lf 1071983720075411622) (lf 117658348077086)) (node (lf 999887088878010510) (lf 1663051) (lf 134706483716275) (lf 136353267253326)) (node (lf 127005875364007) (lf 63228026216531) (lf 3178789) (lf 127005875364007))) (node (node (lf 13624369291) (lf 1466419) (lf 14967038159) (lf 9663873040)) (node (lf 100615985488019) (lf 1581121) (lf 59930564976683) (lf 737315)) (node (lf 35736342732817) (lf 15906480269) (lf 66527500640313) (lf 16643981402)) (node (lf 12416524425) (lf 16443482325) (lf 3359031) (lf 12416524425))) (node (node (lf 87420906365067) (lf 1515701) (lf 1013431976714764448) (lf 10469212184)) (node (lf 17044376608787) (lf 1876169) (lf 132507057873069) (lf 11677958190)) (node (lf 123708011454609) (lf 8781650092566125297806) (lf 942187) (lf 15436054630)) (node (lf 11879686315) (lf 972895731106496662) (lf 3162443) (lf 11879686315)))) (node (node (node (lf 1543626759) (lf 1071953480082833550) (lf 1117012018962530504) (lf 3514795)) (node (lf 6493974569610265067656) (lf 31339772715033) (lf 1612345848116297798) (lf 113260167282716)) (node (lf 1288047087694594070) (lf 5436416009) (lf 1657386792259289136) (lf 136352327729216)) (node (lf 1876149) (lf 132506252353741) (lf 3211529) (lf 1876149))) (node (node (lf 109962438189190) (lf 106114751783057) (lf 68725987057749) (lf 3539313)) (node (lf 12013756563) (lf 1466539) (lf 132506789404841) (lf 126454441230366)) (node (lf 18144022470673) (lf 129206509461643) (lf 134156727894194) (lf 15369683030)) (node (lf 8486322024707362447522) (lf 133604958691475) (lf 3309863) (lf 8486322024707362447522))) (node (node (lf 918828891648401546) (lf 16308936883) (lf 1843297) (lf 95667175669776)) (node (lf 118208171532423) (lf 1441187618644951072) (lf 131407411962027) (lf 15704809578)) (node (lf 53328528744465) (lf 1504246261309063182) (lf 1693419987324829752) (lf 128657893703776)) (node (lf 1400875) (lf 1540279456911376406) (lf 3522871) (lf 1400875))) (node (node (lf 113809185431687) (lf 11437233557518980268054) (lf 1859683) (lf 12885426200)) (node (lf 50029859659787) (lf 125358554317000) (lf 16175194347) (lf 12214550582)) (node (lf 352291) (lf 62127843434573) (lf 8389566557) (lf 136355548954736)) (node (lf 1450157) (lf 66526963769431) (lf 3490127) (lf 1450157)))) (node (node (node (lf 11208302727) (lf 35737416622121) (lf 51133398212635) (lf 3359079)) (node (lf 7674638256168252850312) (lf 66524816023577) (lf 128108608643239) (lf 15369207836)) (node (lf 88521357615255) (lf 15638012103) (lf 1085498367919587536) (lf 1015875)) (node (lf 88859811120682653817520134) (lf 123709085524113) (lf 3244315) (lf 88859811120682653817520134))) (node (node (lf 5033287691) (lf 132503030833297) (lf 123709890863261) (lf 3375481)) (node (lf 1237015) (lf 1581237) (lf 136905372803241) (lf 10604216350)) (node (lf 35736342749209) (lf 14027432139) (lf 68727597867061) (lf 14362312790)) (node (lf 1384489) (lf 5704933397) (lf 3440943) (lf 1384489))) (node (node (lf 43432789811215) (lf 16308920467) (lf 1585320401054597152) (lf 117657408552976)) (node (lf 963857191810515078) (lf 106115221553312) (lf 1071986469458493610) (lf 16644333688)) (node (lf 106113677910173) (lf 122609573945547) (lf 136904835801273) (lf 15033401440)) (node (lf 15772000427) (lf 119311441748119) (lf 3473729) (lf 15772000427))) (node (node (lf 96217938911371) (lf 1396146124410372118) (lf 1089997568963535010) (lf 15033171992)) (node (lf 10671595675) (lf 56630687883271) (lf 16040943847) (lf 131953610063926)) (node (lf 1400995) (lf 62127843434513) (lf 3195139) (lf 1400995)) (node (lf 1941677) (lf 53332287332377) (lf 3359063) (lf 1941677))))) (node (node (node (node (lf 1204359) (lf 1360113478899417102) (lf 136903762043093) (lf 3277145)) (node (lf 113811198697607) (lf 101167352135830) (lf 958565) (lf 16241279000)) (node (lf 711654513434574986) (lf 127007486173319) (lf 16040714415) (lf 12885639232)) (node (lf 1417379) (lf 114912858316945) (lf 3326211) (lf 1417379))) (node (node (lf 13355901063) (lf 91882494649641645356941328) (lf 12765561280206010400794) (lf 3244397)) (node (lf 5570224147) (lf 136901614297257) (lf 1071984270166999206) (lf 100066161770526)) (node (lf 122606218076303) (lf 15638143177) (lf 1990771) (lf 126457662455886)) (node (lf 127005875314855) (lf 8855378520966094717072) (lf 3473695) (lf 127005875314855))) (node (node (lf 11476787339) (lf 7084346957107568115856) (lf 15101321431) (lf 3219847)) (node (lf 30238247673863) (lf 12953493661) (lf 9150634525732254580904) (lf 13825064995)) (node (lf 18143888220177) (lf 15906513101) (lf 1103514964915290292) (lf 15704342618)) (node (lf 12416589993) (lf 16443416787) (lf 3277107) (lf 12416589993))) (node (node (lf 25840603750407) (lf 12416622771) (lf 123709890961569) (lf 131951059927056)) (node (lf 84628054252200188107210772) (lf 11953940565911115726914) (lf 68727060930605) (lf 123156980039726)) (node (lf 106113677893777) (lf 122609439694991) (lf 1024115) (lf 1876092)) (node (lf 8633859947400709554314) (lf 118211661586583) (lf 3227973) (lf 8633859947400709554314)))) (node (node (node (lf 1335443) (lf 792729753094504590) (lf 136904298930389) (lf 3440993)) (node (lf 7600842271574581174406) (lf 31339772813337) (lf 2007269) (lf 10940022812)) (node (lf 8117288054694580748428) (lf 1035945575462789254) (lf 1657386792527921232) (lf 126456722931776)) (node (lf 1876137) (lf 132506252353743) (lf 3514795) (lf 1876137))) (node (node (lf 110512261111943) (lf 106114751783081) (lf 68725987057755) (lf 3457393)) (node (lf 10403111059) (lf 1116998273120780468) (lf 1908841) (lf 10603937822)) (node (lf 999886538786652302) (lf 99740291233316286277107722) (lf 134706483585203) (lf 13825441870)) (node (lf 127005338427527) (lf 50033618214931) (lf 3227941) (lf 127005338427527))) (node (node (lf 13624500363) (lf 11289920812058490978322) (lf 14967038111) (lf 85771570872336)) (node (lf 118208171532435) (lf 175926222979120) (lf 130307900334283) (lf 1335386)) (node (lf 53328528777233) (lf 1695823) (lf 1693419988130267224) (lf 1015898)) (node (lf 15637881001) (lf 1761367) (lf 3424567) (lf 15637881001))) (node (node (lf 96216999387275) (lf 16443187381) (lf 1013431976714698912) (lf 10603446296)) (node (lf 17044376608779) (lf 1745101) (lf 130307900154029) (lf 105565330604086)) (node (lf 1008894837821505680) (lf 8781650092566125265038) (lf 942171) (lf 131957099724906)) (node (lf 1417387) (lf 999917878962077846) (lf 3359055) (lf 1417387)))) (node (node (node (lf 2617368583) (lf 1071952929991475342) (lf 1117015867454554312) (lf 3539297)) (node (lf 7674566190327676371080) (lf 66524279136281) (lf 1612345848116297766) (lf 117658213859356)) (node (lf 1288047087694594062) (lf 7047159881) (lf 132507192074449) (lf 12885917760)) (node (lf 1026919682631073954) (lf 123709085556881) (lf 3424537) (lf 1026919682631073954))) (node (node (lf 1138699) (lf 132504104607919) (lf 68725987057741) (lf 3309941)) (node (lf 14161240211) (lf 1466523) (lf 136904835915977) (lf 128653464518686)) (node (lf 35736342749213) (lf 113263389532298) (lf 134156727763122) (lf 126458199326806)) (node (lf 8486285992611741450374) (lf 133605092909203) (lf 3162411) (lf 8486285992611741450374))) (node (node (lf 918828892453707914) (lf 12282388627) (lf 1585320401323098192) (lf 100065222246416)) (node (lf 118209782210711) (lf 12953526449) (lf 129207851638955) (lf 16107044899)) (node (lf 53330676293657) (lf 1504246261309030414) (lf 136905641238745) (lf 131956428636256)) (node (lf 10994736873683535806474) (lf 1540278906820018198) (lf 3350935) (lf 10994736873683535806474))) (node (node (lf 96217938927759) (lf 1396146674501828646) (lf 106994141370980030466244642) (lf 13825064984)) (node (lf 10404368996933625331722) (lf 1630279) (lf 16175194343) (lf 123157516910646)) (node (lf 417827) (lf 53331750412361) (lf 8389501021) (lf 16107143280)) (node (lf 11879686285) (lf 53332287348761) (lf 3539279) (lf 11879686285)))) (node (node (node (lf 10134610055) (lf 35737416622097) (lf 6241869851) (lf 3424615)) (node (lf 7674638256168252833928) (lf 106115288719541) (lf 131407277777063) (lf 131951865233436)) (node (lf 88521357582479) (lf 13490512009) (lf 1085498367919587504) (lf 117661569302606)) (node (lf 100617059377319) (lf 132505178546321) (lf 3326235) (lf 100617059377319))) (node (node (lf 5033385995) (lf 106114751733905) (lf 123160135106764) (lf 3424633)) (node (lf 17044108140563) (lf 1581229) (lf 132506789159081) (lf 11678277678)) (node (lf 53328528793625) (lf 14832738507) (lf 112434676543674628493180980) (lf 15033172058)) (node (lf 11879653543) (lf 6241853525) (lf 3457327) (lf 11879653543))) (node (node (lf 43433863553039) (lf 8929043885775664726162) (lf 123710025212113) (lf 9664413712)) (node (lf 963870386419851410) (lf 614467) (lf 1062978719843958954) (lf 1015843)) (node (lf 123705863954589) (lf 114912858300559) (lf 136905574121688) (lf 15705350250)) (node (lf 11745452171) (lf 122610110881943) (lf 3506497) (lf 11745452171))) (node (node (lf 113810124955787) (lf 101717107957927) (lf 1089999767986790562) (lf 1875992)) (node (lf 10537361555) (lf 127007486189767) (lf 16040943823) (lf 136351656640566)) (node (lf 1466531) (lf 62128917192781) (lf 3227907) (lf 1466531)) (node (lf 15906218125) (lf 53332287234073) (lf 3424599) (lf 15906218125))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1df611182250dc5 0x1df432a82210cb1 0x1dfe19082f48cab 0x168230ec64b0c39) (w 0x1e062ec85a18c96 0x19042de4783822a 0x12c43ad47858c3e 0x100434047878ea6)) (q (w 0x17623c5c4b10f13 0x1004342478d8c96 0x17823c7c7750eae 0x19042d245e18b22) (w 0x1e243a947918c3e 0x163c2ef47898ed6 0x18fa3c9c5a905aa 0x1e5e2ed87958c82))) (q (q (w 0x16ea3ccc4790949 0x168431e479b8c96 0x1904307479d8232 0x1e7e22e863f8c7e) (w 0x18323d0c4b10a9d 0x1e9608c87a38b42 0x18823d3c64b0c79 0x70414346218b1a)) (q (w 0x1e342dd47a98516 0x1e9e3d385cc8f1b 0x13223d5c4010cf1 0xcf43bf47ad838a) (w 0x1ec6325862a8f5f 0xe1e1c3838d05e9 0x189a1c6c5910b55 0xb9c27485e70c76)))) (q (q (q (w 0x179e0f0821689d3 0x19f2313c19b0409 0x88416a47b387f6 0x1d24218869e8f6b) (w 0x16fc31885a68f6f 0x1eee062867a8f73 0x1ef61c0815508b9 0x1efe0a281410cc1)) (q (w 0x1f060bf825d0021 0x9da3e1c0d7025d 0x9bc2a447c58526 0xc6419083ee8f8f) (w 0xc341c282f48f93 0x12426e47cb8632 0x76c11684ed0426 0x1f3e3dc81168f9b))) (q (q (w 0x16ec2c985d905a1 0x4fc06181188b27 0x112c0b2812c8b77 0x1f4e0d684a68fa3) (w 0xb4c3eac7810231 0x1f6616087168faf 0x177c3edc6150c25 0x1f7e31885f28fbb)) (q (w 0x11c23f0c24105b9 0x18542fa47e38736 0x173a3f2c5c10beb 0x1e8c22d458b8b16) (w 0x1b3e36780108b9f 0x423f3c0ff0202 0x1b1400847e98dc2 0x1b4636880108d8b))))) (q (q (q (q (w 0x8242dfc58d0b7d 0x141c37147eb8bba 0xe0c17a46e38e06 0x173632585cc8fdb) (w 0x17623f7c7970aa5 0x1fce13d87f18b9a 0x9ec3fac58f0ba5 0x19042ff47f78b52)) (q (w 0xf543fcc5a50bff 0x1ff632585fc8ff7 0x162c2d247ff8c7a 0x14542c886349003) (w 0x16a43fa827c9007 0x1b063608010900b 0x18322c8c5910b85 0x163c2d448078ffa))) (q (q (w 0x16a60e281968b1f 0x1fe082807f0255 0x1b843768229032d 0x160c2e348098ece) (w 0x1bb22c1c5b1049e 0x65a2d8c809045e 0xb9a365c7350d96 0x1b840cb45e58bca)) (q (w 0x16242d946e18ece 0x111c2bd45898306 0x123c2a185a88b67 0x16a60bd85630aca) (w 0x122439ac48f0a69 0x202e02382ba9013 0x1832406c1050256 0xa2a407c2090f36)))) (q (q (q (w 0x1b3a408c17b02fe 0x842409c1050206 0x78426e481583c2 0x206623c84da902f) (w 0x15ea40dc7eb05a5 0x192c2f7481d8892 0xd5c410c60d103f 0x182632486089047)) (q (w 0x462324c7df0b4d 0x1e4c08c48258ff6 0x1afe35f80108f27 0x42408c8110021) (w 0x3c439f46c98d92 0x123c29948278d36 0x1ee408c48298912 0x1f2c291482b8412))) (q (q (w 0x6de0bd81b68f97 0x148428f8323098d 0x122c2478560905b 0xc841938522905f) (w 0x20ce2c6862e9063 0x1a6c3ae84330e7d 0x7bc0fe84dc8867 0x12341a384f2906b)) (q (w 0xdbe183836e906f 0xabe158818d055d 0x6d2158c1c7048d 0x66c3a248398382) (w 0x1234278483b8dea 0x204c038865e89e3 0x81c3c682d2907b 0x9ec3d38554907f)))))) (q (q (q (q (q (w 0xa4414986888f4f 0x6d60bd81b49083 0x154a421c38b05e9 0x66c24d4845852e) (w 0x604244847c908f 0x216042812c88fb 0x12e025804d09c1 0x2126023804909c1)) (q (w 0x17722f7c7b10bdd 0x9e22c6c62f0b1a 0x1982317c2d10fe2 0x212e35887b180b6) (w 0x21360f781f50425 0x9da427c1bf0425 0x19142fc48518336 0x17b632285ec8bf3))) (q (q (w 0x11aa429c0c90cf9 0xca404f4855871e 0xc7c18e81d290af 0x1bac10f8666863f) (w 0x216610082210dd7 0x1c52375c6550dd5 0xc6c186485b852e 0x217e1f883eb10bb)) (q (w 0x187a430c4e50a25 0xf2417a461f8c82 0x14840e584c690c7 0x102417a48658a3a) (w 0x104417a4409880a 0x219e0c582b28823 0x154a434c3c505e9 0x73c262455387f6)))) (q (q (q (w 0x1592435c55f0ac6 0xe243f6486d8396 0x1fb60fe88368713 0x6da2e1c8030b85) (w 0xa2c401c2870382 0x33409480b510df 0x19c6338801090e3 0x25a439c26d05b9)) (q (w 0x1b404d823f006a 0x1414280847a90eb 0x6160c2801090ef 0x4aa43cc39b05e9) (w 0x11d429a487b80da 0x21fe12c828a90fb 0x2206238834508d9 0x11b2441c2590575))) (q (q (w 0x4aa442c46f0642 0x11ea443c06d02c6 0xc417a447b8912 0xc6c1854889831e) (w 0x110417784429117 0x110e1c0845c8883 0x14ca319c6150c65 0x73c2b1488d879a)) (q (w 0x160c0c1488f8abe 0x14a613185290b07 0xf4a40cc4fd1031 0x1162448c1150ff2) (w 0x452449c1150f46 0x96429c4895818a 0x5b41cb846e912f 0x226e23c85329133))))) (q (q (q (q (w 0x9e4400c8010231 0x1fbe3f782d0913b 0x11ac2368169074d 0x148a44fc2ef05d6) (w 0x201c22e48a18966 0x103c20848a387aa 0x21e61ca88788823 0x45c3d1c7a308b9)) (q (w 0x10043cf8554914b 0x4d4336479f8962 0x6401a48a78c9a 0x85a00cc09f0136) (w 0x22a6283884f909e 0x14d2309c6330c25 0x9ac2a4463384b2 0x1bb2455c5330a72))) (q (q (w 0xd4a456c6e50ad6 0x180a457c45d1042 0x22c613c87f58fea 0x17f408a842307a5) (w 0x18342f1864b0b56 0x1fe408c45ab8c2e 0x1e8c08a45fd87a6 0x22ce1bc850e8c97)) (q (w 0x1fee06587fb0229 0x129a45ac1e51105 0x22e60d388b7896a 0xb7245dc2590a6d) (w 0x6fc0db48bd847e 0x230618683ec917f 0x22da2f5c5eb05cd 0x22de0cb84f30352)))) (q (q (q (w 0x228a461c4ff0af5 0x180a462c0c902ae 0x7943e046038c2a 0x23262f082d0918f) (w 0x178c2ea48cb8c2e 0xfa401383ea8bab 0x233418683e8919b 0x23461538564919f)) (q (w 0x21aa469c3790a25 0x102c23548d58816 0x236601281b691af 0x236246dc285050e) (w 0x23661428287031a 0x45246ec4f50af5 0x182c31b48df8196 0xb9e173853f0bd2))) (q (q (w 0xa1224ac4b10929 0x2cc14345e98546 0x129c0e085648c6f 0x69c25348e18972) (w 0x150c129853491c7 0xcdc002830a91cb 0x23a627e857a91cf 0x23ae25380290615)) (q (w 0xc1c25648ed894a 0x12943d684ac91df 0x23c6259855e8f5b 0xa1a479c0af0575) (w 0x71426248f58ab6 0x150c129853691ef 0xf54403845691f3 0x23f60b2888091f7))))))) (q (q (q (q (q (q (w 0x45a47fc40b119d 0x17ce2f986310b4e 0x2192318c82308b9 0x1014467482389ea) (w 0x2406465845890cb 0x136c26c804f066d 0x11bc1e484709207 0x21562248854920b)) (q (w 0x14e2483c37108b9 0x12cc28e4909856a 0x4a4022812c9217 0xa743f7490d8af2) (w 0x244602e8116921f 0xa12489c29105a9 0x15ea48ac287004a 0x60423d491788a2))) (q (q (w 0x6ce0bd81b288f7 0x151a0ddc17b0375 0x60423f4547891e 0x97e0bf825e88ff) (w 0x6e20f3c17d03cd 0x123c3e341b982f6 0x152624785488f8f 0x1312261c48b0985)) (q (w 0x122c26444c58916 0x13ce24684f28993 0x1baa263c48b098d 0x5ec41c46eb859a) (w 0x21de0c088769073 0x235a47ec44b11f9 0x121c29f48d7888e 0xb7e16f832e8a7f)))) (q (q (q (w 0x93a0bac17503ad 0xb841d841d782ee 0x5ce0b9819c849f 0x221a0cec17908ed) (w 0x13ec3e642e18896 0xec621d889e865f 0x231223bc4870a51 0x2445b452987ee)) (q (w 0x16162c280028f9b 0xa2c3c5870005 0x15fc001457d8afa 0xe2c080028aff) (w 0x60a2c0c5ad0305 0x19042cb41838b5e 0x166630a85988b2f 0x16da2cdc5e30b35))) (q (q (w 0x191c2be45ad8c8a 0x15fe31d857e8afb 0x18620c1c63b0305 0x18a400145af8c52) (w 0x161630585848007 0x172a2cfc5d70b3d 0x175c2c345b78bae 0x5ee0bd80108b0f)) (q (w 0x420c4c1890021 0x5f400841818302 0x5fe0bf801082fb 0x420c3c1870021) (w 0x1b4c00845cb8d4a 0x178e36d80108baf 0x42305c6d90021 0x1b7400846158d1e))))) (q (q (q (q (w 0x18a636a80108c33 0x65a008c6530021 0x340cb40098012 0x3e0078196801b) (w 0x65e24082e30339 0x21da0cec48908fd 0x5dc23b42e38912 0x11fe24687cc88ef)) (q (w 0x2e40bf83090771 0x7600e81b68903 0x5fa31dc0210515 0x1482320c00d0012) (w 0x7c07046458692 0x1c059886e8c8f 0x1a3e0f781e68ca7 0x178416946a58576))) (q (q (w 0xb4c2c685128da7 0x17262c285c88dab 0x237a36cc7950aa9 0xf1444646db81e2) (w 0x14d41e385388dbb 0x34c0668180878f 0x21de05983b88f9b 0x10f41cb816908dd)) (q (w 0x223602381e6910f 0x1e5e16a87970aa9 0x1afa44fc4f70af5 0x1afe006800f0012) (w 0xdf42f9c5f306a9 0x3c444a48b780ba 0x21f6126887c918b 0xa1a45bc13b116d)))) (q (q (q (w 0xa1248cc25b019a 0x1a3c441491b837e 0x24763c082d08d1f 0x1362089c7f90225) (w 0x7cc279491f89c6 0xf4a491c4e11243 0x840bd49258192 0x24a64648604924f)) (q (w 0x92a495c0710259 0x230a125c2dd03ea 0x3ac08a492d8892 0xb542c68514925f) (w 0x194e05c86528b1b 0xb4235fc6e90d7d 0x67425246e982ae 0x24ce18184a49263))) (q (q (w 0x22aa3ccc4fd0f31 0x11e426c493588f2 0x161a49cc4fd126f 0xd5c1a9803d002a) (w 0xf54053824f0bf6 0xf416f401587a2 0x105a01ec35706a6 0x14dc1f883cb0636)) (q (w 0xc0c1f440a781a2 0x24ee3ee845885bf 0x24f6256831d094d 0x23662a487c711b1) (w 0x11e449b833f1205 0xaec134825e927f 0x173e2e7811484bf 0x11ba4a0c29704f1)))))) (q (q (q (q (q (w 0xbec1e8494390f2 0x250c202846c87a3 0x9641424405888e 0x14d412e83b8928b) (w 0x247408a49478a66 0x13841a489209293 0x17b42f2492189b2 0xc141f7403d807a)) (q (w 0x129401481b28bdb 0x101c17a494b894e 0x12dc499494d881a 0x129418d88ec9267) (w 0xf241a2877e929f 0x254643488ce8eff 0x6ca4a9c4eb0a39 0x12a401281c10502))) (q (q (w 0x1f54168428187de 0x247e196891e8fab 0x158a4aac2570515 0x71c2b249578542) (w 0xcf419f88d692b3 0x2576013888a92b7 0x14d24a9c87912a5 0x150c4ab48f591ea)) (q (w 0x257e061811492af 0x104a4b0c3c30825 0x2596174896385de 0x150c4b3c2550a6d) (w 0x25ae12c88da92d3 0x25b603c815b0255 0x24924b7c4eb05e9 0xc8c2af492587ee)))) (q (q (q (w 0x18fe31f845892e3 0x218a4b9c0cb0231 0x3441f54863867e 0x15042994975876e) (w 0x210a4bcc3b312ef 0x71c2914385870a 0x25ee12e82ba9087 0x1172434c33f10d1)) (q (w 0x25fe287897d8c26 0x12aa477c1b111dd 0x14524c0c1b1060e 0xe0422189838c26) (w 0xeb61d683d2930b 0x9ea4c3c0cd0251 0x31408c49898192 0x2636061889c9317))) (q (q (w 0x15921c1c3830821 0xf2c2a3498f8556 0x11e43d649918ac2 0x94059817a8f5b) (w 0x265606a812e9327 0x24024cbc5710df5 0xfec33949998872 0xa7437f499b8dfe)) (q (w 0x267e0f082ba933b 0xaea4d0c47909c1 0xa7448049a383ca 0x1e3410349018802) (w 0x3cc07a8584934b 0x10f421d82f481e7 0x161613482ba81eb 0x269e1e583c30a65))))) (q (q (q (q (w 0x19ca4d4c0730429 0x11e44d349ab818a 0x26be1e183b8935b 0x22a645481b9042d) (w 0x1042412c0c51049 0x129a4a9c40f12a6 0x57c09549b18346 0x21da4d9c44b01fa)) (q (w 0xd0419b48778786 0x26de27089b589b6 0x11ba410c82106a9 0x15ac38049b98722) (w 0x1e5a4dec6f51377 0x6e23cbc2210962 0x11e449149bf838a 0x150c29a4923926e))) (q (q (w 0x58416e493784aa 0x38600580e09383 0x270e08781fb00a9 0x143a4e2c0f1022d) (w 0x17d41ba83530672 0xce630e862b0c46 0xfba1bac61f092d 0x1e9a287c3e91326)) (q (w 0x129425684af0332 0x62c116882c938f 0x170e2e182089393 0x272e0fa82690595) (w 0xb524e6c2830575 0x2c40bf47f38fe6 0x27463ca8550939f 0x85a4e9c1ad0511)))) (q (q (q (w 0x1fca4eac17d02f6 0x7140d947f38522 0x19ea0d9c4a5095a 0x140c1b749d782ae) (w 0x2766067812886df 0x19c24edc3270955 0x1d924eec679019e 0x16b42c049df905e)) (q (w 0x278611087f28b03 0x812489c2211225 0x8c42e478d8f1a 0x13ca1f8c3f107d6) (w 0x14070485d83fa 0x278e0cd875281c3 0xe224f2c4b3094d 0x11ba4f3c4710876))) (q (q (w 0x20c44b749e990c6 0xc3e18d830e92df 0x13824f5c4bb0a39 0x251a1a0c4db0682) (w 0x1ac32849ed87b2 0x16c32d49ef80be 0x1c5a4f7c9ef0d56 0x27ce38389f18ad6)) (q (w 0x1d744fac56b0e7d 0x1cbc2b5872093ef 0x27ee17d835693f3 0x1d224fec37d0a29) (w 0x28063bb89ff8ad6 0x25fa501c2b50a69 0x27e450089f706f2 0x43c16e82ca92ff)))))))) (q (q (q (q (q (q (q (w 0x43c098897e821f 0x25fe2718349069a 0x1bda502c56b0e0d 0x208422e49e393c6) (w 0x27e450089f706f2 0x4c4015805907e6 0xd0c199810f02fe 0x25fc26f832d067e)) (q (w 0x102c1ee83db0176 0x157425783f3128e 0x72c0e8818b11ee 0x14d405c84c5031a) (w 0xc9c17a834109fe 0x43e2458533134e 0x1fca199c2fb1049 0x15ac3b6455d8336))) (q (q (w 0x50c32c48218e8a 0x43a4bfc7090d52 0x43e5018535056e 0x4b2428c8511159) (w 0x4fc3578129107a 0x1ef6098867b0f7a 0x1af441ec0fd0251 0x10c434586a3027e)) (q (w 0x117409887bd085e 0x27e4500837908ae 0x21442e987db13ee 0x14044de882107e6) (w 0xf741ec857b1186 0x158414689470816 0x14d4299824d021e 0x10e422c410f934e)))) (q (q (q (w 0x14cc4f688e888af 0x30c3c947bd934e 0x43e3de810e9407 0x269c08789ed11b9) (w 0x13b426d410f8a66 0x15ac35747bd89ea 0xafc15649ed8d7a 0x158c1338641140f)) (q (w 0x14d429980b9111e 0x43e087855f0916 0x27ba133c37906a9 0x136a504c0590132) (w 0x1aa242ec34110ba 0x178a505c70300d6 0x178e3b1800d0012 0x283611782290011))) (q (q (w 0x84c10785050371 0x5f40bd8210841f 0x249a507c00d0012 0x249e1098211008a) (w 0x283a042c4510109 0x342e54a0f801e 0x1acc00786b30012 0x3400786c48d67)) (q (w 0x1f1a386c70d0012 0x1b12508c535078e 0x13ec1084a138106 0x148c1a384f0942b) (w 0x1f45094a178a3e 0x40c08286c49427 0x286e0f782ba9433 0x1c1250ec4790959))))) (q (q (q (q (w 0x129a50fc70f05f6 0x7041084a2188f2 0xf141dc4a23838e 0x272627d89c8944b) (w 0x289e1bd83810e55 0x28a621784310d45 0x28ae08281030da1 0x28b60c984ed1059)) (q (w 0x19ea517c2e30a69 0x148a518c74d0802 0x3e44ec4a3390f2 0x28de1db885e946b) (w 0x2766227810313b1 0x20c03b807d0021 0xaa415580089473 0x28f628089b69477))) (q (q (w 0x35c03680711021 0x290626a847a947f 0x28a434c84390e9d 0x13d427b847a9487) (w 0x11b44408444948b 0x28f60f08a3c9103 0x13822f3c5010bcd 0x288c5074a4783c2)) (q (w 0x1112524c2bf057a 0x10ca525c2e905d6 0x292c44244339486 0x29360f08a22910b) (w 0xee2527c2ab05b9 0x233406d4a51888e 0x6844d448cd87d6 0xe5c1ce82f49353)))) (q (q (q (w 0x7c012821494a7 0xa144e7857914ab 0x76c3de4a578512 0x158c19388f694b3) (w 0x23dc2b24a5b8ac2 0x296c2a383cb05d6 0x4c41b884708a8f 0xbbc1d24a5d8a2a)) (q (w 0x29861bc845a94bf 0x11f2531c4b10a21 0x13dc28f4a658a5a 0xa443374a678966) (w 0x55c3374a698d4e 0x29b643c846a94d7 0x28ca537c3df0511 0xbd2536ca6d0af2))) (q (q (w 0x111c47f4a71873e 0x29ce21786ae91ff 0x29d6346814b0cdd 0x29de193831b0f31) (w 0x252a53cc56b0d79 0x1c1dc4a7b8992 0x1f941044a7d8616 0x2a060f284e094ff)) (q (w 0xdaa541c4b705e9 0x148a1b4c3690af2 0xa94142436b89f2 0x2a1e19184c8950b) (w 0x1eca544c2a50ac9 0xfdc3ad47b387ea 0x1cca545c7b30d12 0xa8c16e47338f56)))))) (q (q (q (q (q (w 0xe9a546c22f0f57 0x1cea547c2eb05de 0x1c7a545ca8b0e66 0x842548c67707ee) (w 0x14042bd4a93808e 0x2a4e5498214952b 0x285c2b083cb12dd 0x324337496f8aca)) (q (w 0x4140818810952f 0x257a3e1c0d70f86 0x104c2af48118266 0xbb424782f30916) (w 0x257e282857a85db 0x1efc32881590d61 0x2a6620484708f7f 0x1bca54dc06b0de1))) (q (q (w 0xde422e49ab9356 0x21de1ee8876953b 0x205a47bc48b11ed 0x13dc48548178a02) (w 0x1efe3df897e9217 0x25b2399c7b30e65 0x3c32047b388a2 0x231609988c48c83)) (q (w 0x254a455c8291155 0x141c454495389ea 0x25b64178a5a9153 0x21d24bfc18b1459) (w 0x13ec2bd4875800a 0x234002808e945b 0x37c00380e2811b 0x37e27e8922811f)))) (q (q (q (w 0x25fa071c1931391 0x113c3e1492389ea 0x21d60b088748f87 0x240249fc4fd127d) (w 0x13f43d6490182ae 0x25fe0b0808e8f5b 0x14d24e4c2bd0a91 0x23aa52dc3c70a92)) (q (w 0x19aa475c79908f2 0x126254fc72f06f6 0xcf419b449985f6 0x258e4b183a49543) (w 0xbc4551c48d1205 0x1afa553c489154b 0x147a35fc2a3053e 0x1db2554c48b091a))) (q (q (w 0x1a4a555c72f05f6 0x24f42644aad8296 0x5b43284aaf894e 0x12c43bd4ab18d62) (w 0x128429a4ab38eda 0x2ade1388560956b 0x2ae6330837d0e45 0x13ca55dc1550cdd)) (q (w 0x275255ec4db0682 0x283400689d5801e 0x1862506c229045e 0x1d94004800d001e) (w 0x1ee03d816e8c33 0x41a31fc63f0aa9 0xd3402b4765815e 0xafc15e8a0e957f))))) (q (q (q (q (w 0x2b0e12c8a109583 0x2b1652d81a708f5 0x19ba563c259128a 0x10f42044ac987f6) (w 0x25ac0df89449597 0x340078180959b 0x1902567c4890012 0x3c0bd425184a2)) (q (w 0x1bca569c00d15a3 0x8fc35946f39336 0x266e16e82bf057a 0xa1a039c073042d) (w 0x2b5612c8945004a 0x940d28251050d 0x2b6620580dc95af 0x15921d6c3fb0759))) (q (q (w 0xda256dc3230642 0x2bc14343018602 0x179c280884895bb 0x2af40fc84da95bf) (w 0x2b8e111865095c3 0x942572c0d1050d 0x2b9e1438289034e 0x125a574c3dd112d)) (q (w 0x26445444aeb8962 0x1aaa576c4bd1323 0xbec00a4aef85f6 0x1ade27f86b6802b) (w 0xa5c1fd80c90f4d 0x9b45118ace8f4f 0xa841538ace95e3 0x2bd6138863295e7)))) (q (q (q (w 0x277257bc2ad0ac5 0x19c24eec3cf01aa 0x19c257cc0cd01a6 0x2433f800d001e) (w 0x24314467f8cfe 0x18a63af800f001a 0x1d7e007800902f9 0xa2c143826d0382)) (q (w 0xa8c5678a5a95f7 0x11343904afd854a 0x3400486c895ff 0x1bc2392c725001e) (w 0x822580c7270336 0x30c33c47858f0a 0x2436846798196 0x1932581c00d001e))) (q (q (w 0x26aa0a7c14f0296 0x4fc33046798cf2 0x3400849ab8276 0x1d463a88b02960b) (w 0x20aa581c00f0bc5 0x1f941aa4b078336 0x66c3b547e5840e 0xe4c1b5476b8dfe)) (q (w 0x298403587a486d7 0x2c2e03583589613 0x21f2586c0cb04f5 0x15443e284970a76) (w 0x1f163ca858b0c3e 0xb4a43ec1d50409 0x4f433e4b0f8442 0x2c4e06487f29623))))))) (q (q (q (q (q (q (w 0x2c56148813d05a1 0x263a58bc34d09e5 0x1ac391498f8972 0x2c6e035882a9633) (w 0x1d663ae85670eb1 0x2c7610f805b0f25 0x157a2dbc5b70c71 0x1c4a31cc48f0916)) (q (w 0x92232ac8590caa 0x4f435a4249838e 0x2c41f548598d02 0xb8c26a81e6963f) (w 0x219e0c8886683cf 0x17aa590c03b02e9 0x822591c437086a 0x5ca590c2051642))) (q (q (w 0x5e1028207002e 0x1eca0b9c6790d59 0xcec27447b381fa 0x13a60f182128677) (w 0x247e459891f04cd 0x158207dc0fb10f5 0x15ac3984b258966 0x11241c88470964f)) (q (w 0x11b421d8a529653 0xf1c1dc4b2b88e2 0x16410a4b2d8a72 0x2cc60cc8210965f) (w 0x158a4b0c32712c1 0x26fa599c5430552 0x12ec5194b358042 0x250c207846c966f)))) (q (q (q (w 0x1e7e1bc879e881f 0x1484418834905e9 0x916122836a9287 0x11bc238843d0821) (w 0x2cee27a85209673 0x250a4dcc16d1371 0x1ee410349438792 0x7b40fc84dc967b)) (q (w 0xe661cc8a70967f 0xa145498a55139d 0x151a4e7c1ad13a6 0x295a4e9c96d04d6) (w 0x73c4714a579526 0x9a4136828491c7 0x2d060e7851e94e3 0x2ce25a1c41108d9))) (q (q (w 0x147a5a2c43b10f2 0x8dc46d496f92de 0x1d1a5a3c2a50966 0x1d2a5a4c5690ad6) (w 0x17240eb4b4b8ace 0x1dec217874c8b93 0x1e963d2845c969b 0xa2a5a7c56b0cbd)) (q (w 0x3c004800d02f6 0x7bc1654b5184a2 0x2afc04c4b538576 0x2afe1c980750a42) (w 0x15fe2bf859d01ed 0x167608c87b90415 0x66405e87b983aa 0x2d5614282870576))))) (q (q (q (q (w 0x93c07b859f0bf5 0x85445640ab8156 0x86402c81990406 0x5dc05485c881ef) (w 0x167e25e85228407 0x1f5a2e4c4191121 0x13bc26e489180b6 0x2d2e2b58b4a89df)) (q (w 0x25ba423c2fb108d 0x2d661218b57897a 0x43a039c1e100e5 0x1a625adc52f0a62) (w 0x299a21cca290872 0x13ba533c1fd03ea 0x87c44844ef83ba 0x2d5e1208b569123))) (q (q (w 0x289c32d83790ccd 0x1d3c2b787788ccf 0x2b1c56747799696 0xa14596817b116a) (w 0x224e0788892944f 0x18ba3aac5690ea9 0x1c825a5c2910192 0x116422e842f06f6)) (q (w 0x2d7e2b5867a96bb 0x1d3a5b0c3270825 0x2d265a487730ae2 0x7660ec822b0425) (w 0x19ca54dca9b0d4d 0x19d24cec841133a 0x2a5a420c84110b6 0x1a2a1e7c3cf0cf2)))) (q (q (q (w 0x1ef242dc67b0ad6 0x159c3434a9783ba 0x2d8e03581188d0f 0x67c10a4b65818a) (w 0x343af4b678462 0x3c00681068ebf 0x15bc2b8877096d3 0x79419a84dc8adf)) (q (w 0x10c444947718af2 0x164e2c9820a8863 0x15e425e82430a3d 0x2c0e3b18b029127) (w 0x1ca639085710e51 0x2dae10f805f107d 0xa12469c22111a5 0x240068b6d82f6))) (q (q (w 0x2d560358b5496df 0x184e469861314c1 0x234e1bc898314c1 0x260e335842f0cbd) (w 0x1ed2539ca730d79 0x1dba5b8ca610fba 0xaea3b7c7490ae2 0x82a5b9c75f16d2)) (q (w 0x29fc4fd4b758332 0x72c1234a7f8336 0x121c241854e848f 0x2dde2598564890f) (w 0x2de639880cb0de9 0x1fba2e4c41f0b91 0x172422c45758aea 0x60459645ab8b56)))))) (q (q (q (q (q (w 0x2dee12c8ad50b93 0x15bc3a3856d0e95 0x2df612888da8adf 0x2dfe0028007020d) (w 0x1da25b9c64116e5 0x66c0e984b9097a 0x3c5824b818332 0x9ac3204b058012)) (q (w 0x1484123851c84d7 0x19045b742478af2 0x2db60bf8b6c96df 0x1c845c1c4510d5d) (w 0x26de2bc89b6970b 0x6025c3c4750935 0x12625c4c47b0362 0x2b3c4db44998336))) (q (q (w 0x2e2e228875f001a 0x34004800f0c29 0x2e3e25c8560971b 0x2d66417857916b1) (w 0x1d1a00ec1c30039 0x9f23a3c773085e 0x150c2b04773849a 0x2e4e46383409723)) (q (w 0x1a4a5cac2e90f59 0x7b43af4b978272 0x2cb25ccc1cb03db 0x1ae25cdc641001e) (w 0x82408b8ae395c6 0x2cb25cec591071a 0x113c5cd4b9f8c82 0x2e8e13885349743)))) (q (q (q (w 0x2b3c5d04ba584d2 0x2dbe0078b6e9743 0x196e39582230cb5 0x2e9e397856b15fd) (w 0x15e44db8aa50ebd 0x15ac3a24aa5959e 0x2d3e5a7866a9753 0x2eae55e852d0575)) (q (w 0x19d25d6c56b0e85 0x29aa5d7c145027e 0xfdc2d54a6b828a 0xa9c5c745ab818a) (w 0x3c5678b9e971f 0x3400486ce973f 0x10c43504bb1801e 0x15c434146a18e9a))) (q (q (w 0x19b25dac67b1767 0x29d45dbc13f0272 0x2ee617d876894eb 0x2eee33b84010e59) (w 0x2ec25dec2bf0d65 0x10043264bb18e86 0x116c5dd837b0cd2 0x15b42f14bbf88b2)) (q (w 0x2e2c5d0800f0c52 0x178e0b088bc8adb 0x193a331c6631609 0x53e0a7866d02aa) (w 0x22f64d081f31271 0x2c1634584010ef5 0x2a7a57fcaff0e3d 0x2a7e22e8459085e))))) (q (q (q (q (w 0x2e2e5df842f1609 0x2e8634583f70e79 0x2e2c54f4bc18ad6 0x2e2e2b48682953f) (w 0x1ac33b80c515fd 0x1de257fc117022a 0x159c3b14bc3928a 0x1b84567848f0c66)) (q (w 0x1d8e15e82bf16de 0x2b0c5e2c5671605 0xa9415f86e1159e 0x1d8e3b18bc7853e) (w 0x293a2cfc2410b3d 0xb725e4c23f02ce 0x2f2e11f816782ce 0x6fc0e589451321))) (q (q (w 0x274a5e6c2a3031a 0xa241438ae704b2 0x2d5c3a48b09017a 0x63c2bc87210866) (w 0x62c16089ed0546 0x2f0a4e9c4550ec6 0x11641f98a89038a 0x274c1608a290546)) (q (w 0x15e45ab4a298ec6 0x2f3e151818f0316 0x1a8c397806b1389 0xe345e9c56b17a3) (w 0x27b44e98a290c2e 0xb407249d38582 0x165412782e5077a 0x161c2be83d30bf6)))) (q (q (q (w 0x3bc07680670ace 0x166c3fe88950232 0x116430b860d071a 0x1c6c39880c507ee) (w 0x1a643a786cd0cf6 0xb622a8433037a 0x1a2c39e88c50d45 0x116430b838d0ad6)) (q (w 0x1134219802d1782 0x293c0b7809313a6 0x1d8c16089ed179a 0x15ac582402d88aa) (w 0x1164076ca3101cb 0x2d52077c5a10c1a 0x159c075874b04b2 0x2f4c390874f15fe))) (q (q (w 0x1d8c07789ed0546 0x115401682c10866 0x2eec1bc878e81df 0xb9622a845908b6) (w 0x2c406e8005157d 0x7140e88289050a 0x90416e816f048a 0x2aca122c2a30316)) (q (w 0x14ec2a787a11752 0x2f432986a11176 0x2b540d3828701ba 0x28043bc894504b2) (w 0x11643078795048a 0x3bc22684331516 0x15e416089ed005a 0x1d8c15184550402))))))))) (q (q (q (q (q (q (q (q (w 0x3be0a18aba805b 0x3bc328813f0c99 0xb453a8bcb01df 0x1f82016c7630546) (w 0x122400642458546 0x2dec15f8b2d057a 0x1de4227891904b2 0x15ac37043bd805a)) (q (w 0xef65e383bc8a9f 0x15f6390805f0cbd 0x197c2be82230411 0xafc57345958e92) (w 0xafc57e45fb8242 0x1d2e12c86a1853e 0xa2414382590a8d 0x2f3452781210bf6))) (q (q (w 0xa8c0c7818d179e 0x2dec0828a268243 0x1de448c825915aa 0x6340c582a30242) (w 0xb6016844f077a 0x486342814b0d3d 0x1902016c02d13e5 0x135434743bd93be)) (q (w 0x194c057897b112e 0x69c06e85fb8016 0x251456a857b050e 0xafc392468f84b2) (w 0x1e3e00f887e8d3f 0x14e23d0c8c30add 0x231654287e18942 0x2a223f0c7e10509)))) (q (q (q (w 0xa1c5428877093e 0x28c45ae449f854a 0x2efc54f89830e9e 0xa7c3208afc93a7) (w 0x28a61a2843e944f 0x2aee0c68ac50bd1 0x220a55fc29f15f9 0x185c26a838d125e)) (q (w 0xfcc1ee8459112e 0x24ba1eec57b017a 0x5ec30b88b5071a 0x10cc1ee8a8905ca) (w 0x1a3c0e280d10582 0x115446188e912d6 0x2f456a894511ba 0x96415f8abf050e))) (q (q (w 0x236c24f88c487bb 0x127e2bd8259054a 0x231652d82bf159d 0x127e12c82bd093e) (w 0xa9456184a108f5 0x24be12c828710fe 0x2b1606880d90301 0x11ec5448877112d)) (q (w 0x69c0e28ac7050e 0xaf424f82a30bd2 0xb4100825907ba 0x1b8224fc13f059a) (w 0xafc5be45e9978a 0x15ba563c2a5105e 0xde43d24ae791ba 0x63457647a580d6))))) (q (q (q (q (w 0x23a42b74aed8546 0x127e24f877895fb 0x2b46006800915a1 0x27b250bc4b5142d) (w 0xf84445449f893e 0x12cc544488b804e 0x2bfe31585148967 0x2e2a4c2c2231309)) (q (w 0x1a2c166802d11d2 0x2ba42d44b55893e 0xafc143868f08f6 0x9644a2896b07ba) (w 0x1a245aa8687054a 0xb3401682010d16 0x344c94ae9893e 0x15ec15f82bd0fc2))) (q (q (w 0x69c12c828713be 0xb045db47e1928a 0x19fa574cae916ab 0x96415e82bf1576) (w 0xb4100868707ba 0x127c345854b059a 0x296a1eecb5515d2 0x25142bd82bd0942)) (q (w 0xaf4462468784b2 0x231612c88e91576 0x2e323e7c7cf040d 0x7945b6469d8d3a) (w 0x2d5611187ce95d3 0xf7624f83dd0cdd 0x127e34283f70e71 0x4b25aec0d31255)))) (q (q (q (w 0x1b3a51fca3f01ae 0xc9401a4b7d8ad6 0x149201ac0950136 0x104c1748adb09e2) (w 0x2a1456684bd0b52 0x35c1528ac7057e 0x29144978a5b078e 0x15ec44f88dd057a)) (q (w 0x7fc58b452584b2 0x19561008654925f 0x268245cc4f71171 0x9cc1e749a189fa) (w 0x2b1e2268ba6879f 0x1f4a45ec4fd1179 0x11244dc47d38a0a 0x3ee0ad80fa9373))) (q (q (w 0x2bc2475c4fd11d5 0x14144e74af185c6 0x2c5e25e8b46939f 0x28fa52bc57914ad) (w 0x2aa44164a3f889e 0x2bee0f78afa905b 0xcea59bc2eb166d 0x504448433b890a)) (q (w 0x2c760a08b1c9123 0x1f2a5a3c18b16b1 0xa944c847cb9552 0x151e41785469323) (w 0x1ca4b7caa912dd 0x2aa44a140738a02 0x4e609c84309287 0x2d5a218c1511331)))))) (q (q (q (q (q (w 0x14943bc4999831e 0x115410082cd005a 0xbac52f4b5787ba 0x13c1b4850894bf) (w 0xc6c56d8b6d116a 0x1f844b685410826 0x251456a854b0b52 0x15ec12c82bf0576)) (q (w 0x1a1c5208a5a96b3 0xaec15e857b16b2 0xa1c48c811f023a 0x1de408ec2d904b2) (w 0xb3401683dd16ae 0x5f208fc20108aa 0x2aea16cc0d3019a 0x2db44b58105116a))) (q (q (w 0x246456a8259118a 0x1f8456682dc9483 0x8043bc8a410a96 0x47c1ee82cd005a) (w 0x47c3a58778823f 0x9643508286823f 0xf7408f80d70ef2 0x7ce0f9875e823f)) (q (w 0x1d621eec23f0f55 0x474350c165023e 0x1a8208ec1650402 0x594100811d0a4a) (w 0x2afc34788da823b 0x1a3e57786b48a4b 0x13f412c82bf0a49 0x1de41008b490af6)))) (q (q (q (w 0x139435b411d823a 0x2b8c4fe85110d56 0x12ca288c6bd0ca2 0x3ec368452592a6) (w 0x11c448284148d43 0x2160698084882b 0x1abc32f813b0cf5 0x1d6609d864e8d6f)) (q (w 0x1a8a3d5c8a70cdd 0x18623f0c6bd0266 0x1d6230cc2bf057a 0x2a123acc7ab0266) (w 0x24006800f02f6 0x152c15e8bcd077a 0x3e0fa82a5105e 0x2b32453c37d13f5))) (q (q (w 0x80416b86878d0e 0x215c00c49058ef2 0x1d2c16e485788e2 0x4763bc811d120a) (w 0x2052089c0f10225 0x15ba3a5c19f0a02 0x241608e88ad152a 0x20924e7c9cf1159)) (q (w 0x1a2c3978aab00ba 0x2b8e39e86bd0cd6 0x296a26dc50109b5 0x22b41718aef857a) (w 0x241408e857b04b2 0x13ec55d88da823b 0x11ec2bd82591586 0x4cc34d490591ba))))) (q (q (q (q (w 0x1ad425885109577 0x2bba288c6b90d76 0x2d3a5abc25908f6 0x19925acca010446) (w 0x20aa3b4c7690446 0x2e7431a851116b2 0x47c4fb816d13de 0x22d407588ad0262)) (q (w 0x5ec0cc82dd017a 0x1a1c5208ae5050e 0xafc55f8ad5128a 0x15ec12c8b571186) (w 0x2bba08ec11d0ef2 0x2a5423d856f04b2 0x231457e811d823a 0x1d543ae411d823a))) (q (q (w 0xb7e16f82f48a23 0x4744828ae70239 0x236a08ec11d113e 0x51c328456f9236) (w 0x1a1e3ac87ab0d1a 0x2b92089c1130759 0x1bc27443ad84ae 0x1d660be8abc89d3)) (q (w 0xedc4ba825b014d 0x1eae14e8796814f 0x175c362860b0ce2 0x2ebc53586a8918b) (w 0x246e0aa8658920b 0x28e2520c103130d 0x19c2509ca1302b2 0x4ac0828a1902ae)))) (q (q (q (w 0x290448281311426 0x296a509c131120a 0x9641718a2f04e2 0x11ec57a8a5a9473) (w 0x21fa520c259116a 0x290255fc2591006 0x231406e8ae5820a 0x28e44568abf0bf6)) (q (w 0x1154545811d0af6 0x56c4c345fb8ef2 0x2be40ab86c495cf 0x284c55f80cd15ca) (w 0x17ec3bc80cd920a 0x4544f645fb823a 0x290c22c8617071a 0x231452080eb0202))) (q (q (w 0x2f406b88ad01da 0x33451c80a710de 0x11543bc857b04b2 0x2db2053c5fb023a) (w 0x2552066c1811586 0x2cb22fdc2571006 0x15c4383480388f6 0x75441f45718e22)) (q (w 0x1a32462c2bb0e23 0x18524aac1050202 0xb4a509c10301fa 0x25f428a478d8f1a) (w 0x246e48d867492fb 0x1a3251ccb970d51 0x54651c8151028a 0x13a251cc3190619))))))) (q (q (q (q (q (q (w 0x15ac3bd44e98a02 0x29e0538ae58e9a 0x296a577c29d0cf5 0x2bd60c0818902fe) (w 0x84257cc56b0fd1 0x2bf627d8233033e 0x2d22071c4ed01c5 0x2e431b4b5791ba)) (q (w 0x33652080cc8c6f 0xcaa50fca1f0e05 0x14e2520c4bf1112 0xcda05ac0b5016e) (w 0x55c326435f86be 0x1b7421f415982b2 0x2db65618ad496b3 0x2e2e35c87ab0cdd))) (q (q (w 0xfba5c6c13d0ced 0x292c47b4b978052 0x23de0b58a89150a 0x14e25cec54111a9) (w 0x1faa5d3c25b076e 0x202a5d4c7b50442 0x1f0e3e18259020a 0x24820b9c3cf02e5)) (q (w 0xf3e36e88ab10d2 0x24aa405c14d0c99 0x54c327492181aa 0x202c336492b8292) (w 0x6040c387589017 0xcac0e480328eb3 0x7dc02b40338a46 0x460a980108393)))) (q (q (q (w 0x59423641f78ce2 0x22a60ef88a8976f 0x25025dfc31907d1 0x4141704941849a) (w 0x2f360f2817c978f 0x1bba405c92b1015 0x1ac39748419082 0x1c3c58386ee979f)) (q (w 0xfba583c6a91416 0x28a25e9c023003e 0x26ac3584a2994be 0x1c1a077c0ef0cfa) (w 0x1a624d5c6af028a 0x1a625eac67b0292 0x1aa25ebc6af026e 0x1a4e34986750266))) (q (q (w 0x1c1a5ecc13d0cd9 0xa5c4e349d793ae 0x3d40af87e297b7 0xd2436e844497bb) (w 0x1e0a5efc93f08f2 0x2a8a58acb150186 0xbac21f4aa38912 0x150c4784be185d2)) (q (w 0x19f40a9866091e3 0x55c368415982b2 0x2f961208a4e97c7 0x24fc23c834916b1) (w 0x90c11e8bb096b3 0x19161a2864497cf 0x2fa61a283491045 0x2cfe19f8b3f0c89))))) (q (q (q (q (w 0x230600380b11181 0x193216fc82905bd 0x11d424a4beb827a 0x2fbe1ce847097db) (w 0x296a5f8c15f088e 0x157a5f9c1950912 0x10ec21e86391506 0x57c4b88b389507)) (q (w 0x21aa5fac44f11aa 0x30c584486b8c72 0x5ac59c4bf7827e 0xaac4368a4e97f3) (w 0xa04282893290db 0x5a45f742818aca 0x2f6609b8bd897df 0x1d225fdc22f149d))) (q (q (w 0x252a5fec72106f2 0x2ffe244818f0916 0x1c2434d81370d61 0x2c44358413782a2) (w 0x2c4648281518e12 0x1292600c7f70229 0x1224245882907c6 0xde435c48298af2)) (q (w 0x3642f64c038d56 0x301611082ce8bdb 0x1c221a8c35117d9 0x16720acc1591236) (w 0x940d9491b8186 0x11e4181893d07de 0x30c6004bed89fa 0x302611f8a4e980f)))) (q (q (q (w 0x302e319825911b1 0x5343388bc70c99 0xb84495414d8292 0x534336861512aa) (w 0x524346414d8222 0x1c440546158cde 0x111c0a680d5025a 0x2f6430a414d93b2)) (q (w 0x10244a846158d26 0x13d4553844717d2 0x111c1e288648d1b 0x21fc5cb8abe8d27) (w 0x24ae4ce82d090cb 0x2d3c14e837d0b19 0x254609881630d16 0x137c21383510a29))) (q (q (w 0x754304861f1066 0x1f3c2d185a50b4e 0x27b4078806b17a2 0x1db4559822112a2) (w 0x1cbc351877b0e2e 0x233c1d4856b1402 0x111c214813108ce 0xcfc40b88ad0d1a)) (q (w 0x2f7c34984450692 0xd4652584411692 0x1a2a213c4471101 0x1db444083f30f56) (w 0x15ac500877b0e2e 0x205c456868d088e 0x1a4c2228349067e 0x292c2208b4917be)))))) (q (q (q (q (q (w 0x5344f8446786a2 0x11041a884670c2a 0x119e0a4867a86a3 0x298c2b98aef0aa1) (w 0x176c2ee87951066 0x22b41108467161e 0x12c41a4833f102e 0x1a4c3a28749088a)) (q (w 0x1c1c5a48bdf0d1a 0xd443a7874d0d32 0x14d21a8c4411496 0x125c12684751392) (w 0x18f42ea861d10a2 0x66c14b85550c86 0x1db4559868b0e02 0xfcc2b58a010ef6))) (q (q (w 0x111c08e8165084e 0xd443468817115a 0x1a4c222833f0692 0x292c2208b4917be) (w 0x15ce078881088cf 0x1a2c0998297180d 0x1db438080f10336 0x15ac4f686a30ef6)) (q (w 0xd2440b88ad08ce 0x4743498445067e 0xd4422084471496 0x1f42233cb4917be) (w 0x21d405e86cf00e2 0x16442ea859504f6 0x19ec14b85550c86 0x5944ec842707e6)))) (q (q (q (w 0x1d140cd87490962 0xdf41118afe80e3 0x1c842ca865f0f36 0x1e742aa44278e92) (w 0x19ec09982970186 0x109c0b6888107e6 0x66c03886af00d6 0x1bd440b84b1115a)) (q (w 0x1d3434c87450e92 0xd2c19f84670e42 0x111408e83450692 0x2d245ef868d0d26) (w 0x11042238a4b06a2 0x1a1414886fc80e3 0x119e2238b5686a3 0x66c32b45a38882))) (q (q (w 0x2dac3c686098cca 0x111c06b88648d1b 0x1a34383479d8882 0x1a3632a856b0e42) (w 0x66c489805f0fd5 0x1ddc380868b0cd6 0x1a3439787170eda 0x4c40b186550f3a)) (q (w 0x2d4a346c441115a 0x75434681e5020e 0x1bf45c0891a8d1b 0x109a3cec6850d72) (w 0x15ac3a286f50336 0x19ac0788b548fa3 0x1f443a786a30d7a 0x159425781d10f3a))))) (q (q (q (q (w 0x5f43af8a3b05b6 0x23dc4f781e503ba 0x22b434688fd02da 0x136426f850103aa) (w 0x21ac2a1852f0a56 0x22041a481310b46 0x1a4c1db8869088a 0x18e45a48bdf11fe)) (q (w 0x110422380710816 0x2c7c46640719496 0x13dc0c58a1685b7 0x1a363e086a48b47) (w 0x2c72349c0d910fd 0x23d23e8c28d017a 0x3fc0c047eb90ee 0x12dc18182809023))) (q (q (w 0xb7c31c852b01ea 0x10ec21e840b1506 0x6bc2564281888e 0x244a0d7c5050612) (w 0x1bc433b81571276 0xb7e39187030e56 0xa12408c1011021 0x214612c8af3034e)) (q (w 0x225a434c0c316c5 0x26523f5c2590fd6 0x14042d9487581fa 0xcfc40b45b39692) (w 0x28a429148778692 0x6840bd89bf00de 0x19041198a150426 0x2982037c50101c6)))) (q (q (q (w 0x232c53040e3828a 0x1dec35e8293028a 0x280438b875d0e02 0xb042278ac70ad6) (w 0x233c12a825d00de 0xf341e488bb0a6e 0x21dc21f8aa3078a 0x14042d98be116b2)) (q (w 0x2d24038842903c2 0xf3c5658bec9103 0x111c27e847917fe 0x1f1614987c4879f) (w 0x176c3168a5d0f69 0x8840cd82930f8a 0x1db4380877b1566 0x22b42b58a010e2e))) (q (q (w 0x220423383cf088e 0xb040388acb1692 0x15ac3b343cf80e2 0x204406643cf879e) (w 0x2b2c07a89750bda 0x9644748bf31816 0x1c4223843b079e 0x233a066c8811692)) (q (w 0x164a1e7c3c50792 0x21d435e806b028a 0x233c1db8af517a6 0x66c14984170e5e) (w 0x1db43ae87010ef6 0x7540f2856b0e2e 0x10fc1a4833f09ba 0x13d45f08071079e)))))))) (q (q (q (q (q (q (q (w 0x3345ac8881115a 0x1ac4c644679692 0x1af4345899d14d6 0x15ac38b875d0e02) (w 0xf3429b824d158e 0x113c5f4843f078a 0x2f8444088ad08ce 0xb045a480cd16b2)) (q (w 0x135452d446780e2 0x21d22c9c2bb0586 0x14c426f88c717a6 0x15ec20b88cf0b26) (w 0x38c353462d81fa 0x38e37886fd0dee 0x884559814511a5 0x1cbc38b875d0d7a))) (q (q (w 0xcfc316856b1402 0x10a41e7843f0692 0x2d245ac8be100e2 0x220445680cd08ce) (w 0x1af45fb868a828b 0x15ac500875d0e02 0x51443ac44f158e 0x3344408429115a)) (q (w 0x27bc103414588ce 0x1c4160814488cf 0xbc4179843e828b 0x2b1420b8864918f) (w 0x164a20bc4dd03ca 0xd2419f8417021a 0x1c41e7843f1816 0x9645a48b5917c2)))) (q (q (q (w 0xf141e688ba882f 0xf940f28afa8b27 0x231c20b857909ba 0x22ec21f833f0692) (w 0x2d245ac859311b2 0x231c0a2841784b2 0xac2066c881019a 0x2cdc2b2816909da)) (q (w 0x21e425d87e313d6 0xaea0a2c63909ea 0x22c1f481e50a5e 0x2fc4094801f0632) (w 0x3f44d98bf51672 0x3d4140844702be 0x2442045c40b0c72 0xd545a784250282))) (q (q (w 0x1a2a25dc37114a6 0x12ec59c81311226 0x1e6c2c785f50bb2 0x66c03582090b82) (w 0x1db438086bd0442 0x15ac500872f0e2e 0x2d2445681450116 0x3d4140843b088e)) (q (w 0x16cc038840b0c72 0x12ee03882c1019a 0x43444188b502f9 0x3d425d89750bda) (w 0x1c4223840b0c72 0x21f225dc0cd1692 0x13d432284dd0432 0x21aa297c33f0692))))) (q (q (q (q (w 0x2dc243ec8cf0a56 0x1a2c440c1570522 0x1cbc38b875d0e02 0x10a446e856b1402) (w 0xf3c21f8877115a 0x2d2425d8be116b2 0x2b3a466c0710582 0x1b744b4888f058a)) (q (w 0x10fc4a683c5079a 0x2bda47ac8c710ee 0xf141e68969111e 0x1374449875e91ef) (w 0x13bc1a48969048e 0x218c4a6877f07b2 0x30c3f942478af2 0x1a2c10c8a6b0336))) (q (q (w 0x1db43ae87010d7a 0x10fc2b586450e2e 0x23d4456824711ee 0x113c4638be100e2) (w 0x12ec5ac88cd0af2 0x21aa123cb49019a 0x10fc4a6877f879a 0x22b2431c8c717c2)) (q (w 0x91c431887710ea 0x2d245ac80cd0852 0x1c416088cd0976 0x218e27a8b3e848f) (w 0x218c26c8af31599 0xcfc1a484f50c8a 0x2f3426f464590ee 0x219443e897501b2)))) (q (q (q (w 0x1354086888290c7 0x1c42bd88630fd6 0x21dc19f834917c2 0x91c2c9843f0c8a) (w 0x2d2406684bb16b2 0x2b541d68ae8821b 0x136426e84ef15e6 0xd2419f810d0af2)) (q (w 0x12ec0668593087e 0x2c72066c2471692 0x1abc33d865f0186 0x3d43f18bdd02d2) (w 0x2fbc213410d8e86 0x66c08687490962 0x16cc5f686e50e8a 0x1c42238acb01ea))) (q (q (w 0x1c1c14987431692 0x2dc2086c0cd0dea 0x18b437287491356 0xd2419f887717d2) (w 0x1c421483cf087e 0x2f8438387210e86 0x33439f8b4916b2 0x1be0f0806e848f)) (q (w 0x1b94035898d0cf5 0x93412a825d00de 0x10fc1e283cd0a6e 0x1bd4390874317d2) (w 0x2cc2037cb5917c2 0x1b9410c87c503c2 0x29845b8858d0c1e 0x1bc3a483790962)))))) (q (q (q (q (q (w 0x15e422786af1356 0x2d6439f8745048e 0x10a43838293021a 0x1d3437a87211692) (w 0x1be03882c1019a 0x2b6c3e487d10cbd 0x436223874314a6 0x2ce409889130cf5)) (q (w 0x8243cd85d9021a 0x1d24357822100d6 0x1b940a2819b0116 0xa0407a85b30e8a) (w 0x1c4223843b0816 0x1bd439087431692 0x22e066870700de 0x16f423a84af06e9))) (q (q (w 0x13d429784d90a3a 0x43619f8349068a 0x51638388810cf5 0x66c0a2810d0e91) (w 0x43621488770dca 0x43421f894d11ed 0x22c5ac873f0e8a 0x1bd439087431692)) (q (w 0x1c4160806f019a 0x1f9c45a86ce80df 0x2b2c07a89750bda 0x2c82045c743088e) (w 0x60c2c881990b72 0xa6430b84e7128a 0x2984309828d0536 0x1d22086c22116e2)))) (q (q (q (w 0x19ec4eb810d0c8a 0x132c2148707082e 0x1cfc3a786cd0e82 0x21dc372872116b2) (w 0x164c038808b087e 0x47c0668b4900de 0x1cfc21f88770dca 0x33403785930116)) (q (w 0x2d8a037c0711692 0x17c2e140718fee 0x33606180708117 0x1c2086c1310299) (w 0x1e045874145852e 0x1ac3eb414d822a 0x9b414342478442 0xa6e5a882510503))) (q (q (w 0xa6c0cf8a230511 0x5cc353429b8af2 0x122443c41738cf2 0x251c2a18b9a868b) (w 0xeb62a0888e86eb 0x1c21e2c7f907ad 0x840dc43cd8336 0xe5428c8902879f)) (q (w 0x285459a8212882f 0x10a602e8118884f 0xff61fe83ff0bd5 0x273a1ffc7dd08b9) (w 0x2c3c168828d0432 0x250c238443b85a6 0x11c60358356887f 0x12ee460844d07d5))))) (q (q (q (q (w 0x462133c64904cd 0x139e02d84d5967a 0x13be002800b01b9 0x7e428cc4f71141) (w 0x194c42f452f9216 0x56c0944593800e 0x28408a45b381fa 0x268a050c0bf01ce)) (q (w 0x78442740bf820a 0x16445685c38a02 0xffe1bc83fe8bd7 0x75a2f6c3790c61) (w 0xd7a29fc53f0b6e 0x162c586435f867a 0x57c41e45b78b4a 0x183e31d886e82bf))) (q (q (w 0x22ea316c1ab0bcd 0x95c47946318752 0x18ee28284ac84af 0x18c2322c2591005) (w 0xa9c14346318a76 0xb601687088ca7 0x104a33cc3c50235 0x147c0e3856515b6)) (q (w 0x158a3c0c579097a 0x11844ac47c984da 0x15e425e851d0a3e 0x1f8e09e868a8fa3) (w 0x1fae006800913a9 0x2c523fbc99d1081 0x1c2437b867d104e 0x136419e8902907b)))) (q (q (q (w 0x30c09e87f29083 0x218e09e8b1490bf 0xa9c432c19f14ad 0x21de22489f890eb) (w 0x21f647683190949 0xc6418580230bcd 0x15e452644a38946 0x23060b682dc9143)) (q (w 0x231e1fd80c507a5 0x32466c2250a25 0x2b7c4268ba50346 0x11e44d089b70092) (w 0x23b60f084490af2 0x2252479c23f1181 0x4f446448f5827a 0x96456e8b7a9193))) (q (q (w 0x23f6138896691ef 0x10a247fc06b0235 0x5b4327866d018a 0x25742b244298262) (w 0x292416e464f8512 0x242e27a81e1046e 0x1162488cb270e79 0x13dc291493b885e)) (q (w 0x16845b14943896a 0x9b455b49518bb2 0xaa61548b9092ab 0x8843da806b1349) (w 0x84c1e7821092b3 0x257601081ba879f 0x116a42fc22110bd 0x25d63ed89678702))))))) (q (q (q (q (q (q (w 0x171a4c6c3990a45 0x2940eb81970b5e 0x66c13b827b092e 0x162c30f85510a7a) (w 0x29145d140a58f2a 0x2de408d41d784aa 0x71c0f642558d5e 0x14f61fb845c84ef)) (q (w 0x6e610b884f0371 0x225a10bc479136d 0x25140d6899308f6 0x1c1a2a8c1df03c2) (w 0x2ebc38445af97ae 0x213e11082048b8f 0x3e152800f05b9 0x2624c9c5791581))) (q (q (w 0x265617a88890642 0x280a1d1c3b10745 0x7543e743b18522 0x45c07588c49347) (w 0x269658785d90b42 0x26921afc04906bd 0x16c41549a58442 0x1ac3c2884680b7)) (q (w 0xf144b947858336 0x140452343c58196 0x26fe12c87789357 0x2102233c65508cd) (w 0x1a024e4c579106e 0x273e35a8753027e 0x1a022e3c13d0b8d 0x1ad439b87530b56)))) (q (q (q (w 0xfdc32647378e8a 0x19ac45b872e93ab 0x2d0a45bc7770d16 0x27ae07a888702d2) (w 0x3724f2c4f713c9 0x127c3ab4a03929a 0x1ddc1108716893f 0x288e53986b0942f)) (q (w 0x19265b186491615 0x28a63338ab90ead 0x199251dc1010865 0x372523c6b509ce) (w 0x22443324a49889a 0x2172332c70f0d6a 0x136a525c57903ca 0x67c5b744db83c2))) (q (q (w 0xaf45b74a4d857a 0x2976152854b13be 0x22b4535c11f13ed 0xa1415f8a4d14e7) (w 0x18cc5e24a83937e 0x63c15f81950912 0x656541848f0ece 0x123c0c986330bd1)) (q (w 0x654151829f0912 0xa8c16b89928bd3 0x1d4408f86be85af 0xb5c15f82a3053e) (w 0x1de20cac1950bd2 0x262c33d42d784a6 0x17a62268b830e62 0x28fa35fc9ef1055))))) (q (q (q (q (w 0xdf41ab475182c6 0x195c28281d89317 0x164035805d115a 0x28fe0b4809c9327) (w 0x18dc3e3865306e9 0x2cb41e3848f0166 0xdd612c8633112e 0x2f416887830d75)) (q (w 0x251443f828d15e6 0x704136875e8f07 0x12745c88ace8f8f 0xa2a24ecaf3034e) (w 0x150c5924a838a5a 0x21e42094aa38542 0x2ddc28c83cb1062 0x146627b8aa9164a))) (q (q (w 0xfdc418c0c907a9 0x2ade20885649553 0x92a187c3e1061d 0x1aaa125c2dd037e) (w 0x1c8c32d81650d7e 0x59456c43e18262 0x65446187548d7f 0x1c8c456811f0eba)) (q (w 0x2b4a08fc8ad023e 0xa140cf81ab057a 0x47c3aac2bf137e 0x65408e82a5105e) (w 0xa944178754823f 0x1d5608f8877023a 0x20be08f88770239 0x2ae608f88770af5)))) (q (q (q (w 0x151a542c9bf1509 0x2f41f08503057a 0x115455c89bf050e 0x5b41528755115a) (w 0x2a140cc811f001e 0x230c3524ab9905e 0x1afc1f084ef015e 0xa1c2d480bd0816)) (q (w 0x2ae412c8ad5057e 0x5b40b28a850332 0x22b441782a5001e 0x47c22a88770eaa) (w 0x13e427a8728823f 0x118c0ca43e1823e 0xa942d483e10af6 0xf8615f8a85001e))) (q (q (w 0xafc1f08aed14b9 0x1ca208fc82f023e 0xf862bd84f911ba 0x13be014802710fd) (w 0x95a010c0210f1d 0x2e3435544f983de 0x1e3e1fd87ee8eab 0x1aac08a80f30e41)) (q (w 0x3ce05e86c70e32 0x7bc3e38acf0e69 0x9b40e082591106 0x168408b89ec8e33) (w 0xb444f947358bb2 0x154c33a47358e6a 0x1e542ec82d10e2a 0x225a3e3c5a50b42)))))) (q (q (q (q (q (w 0x95c05984f903ce 0x1c6414541e78016 0x2afa27cc259050e 0x13e405a82e30942) (w 0x96400381e70516 0x11ec46189f883cf 0x964145857b0942 0x156c1f78b2c85c7)) (q (w 0x14d427781e716da 0x1c662bd8259050e 0x1c6455f850313f1 0x27e2171c2e30af6) (w 0xb8e2bd82e30a0e 0x28ec4f685cf0f61 0xda41b883870712 0x13402283e70e6a))) (q (q (w 0x18545bf818701ba 0x236c44b83c7051a 0x13fc28188ad08f6 0x2f40f389f90a0e) (w 0x2d4c07581930316 0x47c0c88259058a 0x34c06b85c88327 0xb145a98193020a)) (q (w 0x79c12c811f0322 0x28bc55a81b68327 0x173e0c6827114e2 0x191612c80bf0c89) (w 0x15ec47485030e51 0x220c322817c8e33 0x191408285c88c8b 0x96406980d70e32)))) (q (q (q (w 0x17262bd82e303ce 0x64c08f81010595 0xb8c12c857b0b9e 0x4f40a688ac8c8b) (w 0x172c36486710a0e 0x3ac32286c50c16 0x15ec0f383e1023e 0x5362e482e3017a)) (q (w 0x251415380a71095 0x29e41f878d0332 0x29c35484e70cb1 0xe1c1c4865501de) (w 0x2f406e83e706d2 0x14d41e3848f0ebe 0x11ec4568509112e 0x11c02788b503be))) (q (q (w 0x53444181d502fa 0xb8c0c981e7023e 0x15ec2e785c907c2 0x16d400b40a784b2) (w 0x3ac44181d501e6 0x1e6c3eb811500ce 0x19dc2ec813d0b42 0x69c4a2828d059e)) (q (w 0x1c943558221037a 0x140c456872b0e06 0x173c05384910a0a 0x2f412c811f04e6) (w 0xf842bd82e30326 0x18c446340178b92 0xfec3fe87ef014f 0x4f4167872d0bb2))))) (q (q (q (q (w 0x19dc38f8221054e 0x1cac38187250d56 0x200a079c28d023e 0x22b407984ff0a06) (w 0x3ce56a81e704b2 0xa9c09e878f0e59 0x1aac33b871f0a76 0x141c51786e30e4a)) (q (w 0xa3413680f30402 0x172400b8ad501b2 0xf8412c811f0326 0x269200bc2e30af6) (w 0x13ec29140d980d6 0x5361fa845881e7 0x2f0a079c4bd01e5 0x25220c9c1a5054e))) (q (q (w 0xb8e35787070b5e 0xa9c3e380a70e29 0xb4438686750e0a 0x16942d085ff0bb2) (w 0x7ca053c28d022a 0x79c2bd41f3891a 0xf864a882d0870f 0x16c411785690c51)) (q (w 0x52434543e78402 0x12460828a12891b 0x2b9a283c4fd1441 0x14144d8456981f2) (w 0x16be00385fa8a0b 0xec22d8c0050f85 0x7f426d43b1827a 0x16d6155899889b7)))) (q (q (q (w 0x2e722e4c2a3144d 0x1c43845cf85d6 0x109e27d84268bf7 0x2a6205cc0b90975) (w 0x4fc2d544bb888e 0x44e06281128b57 0x105a305c2eb1481 0x1f443c044178a2e)) (q (w 0x63e0c789948a2f 0x1cda1d1c2eb0745 0xc3c5944629939e 0xdb40968503004e) (w 0x1e41b4845102c6 0x222c46840278722 0x140c15382890952 0x1e625c81a7094e))) (q (q (w 0xc3e0f085010425 0x16d21b6c4511491 0xbcc2e744a78316 0x1e642880788953) (w 0x44a05cc0b10171 0xe7c30541138266 0x105e1c78416873f 0xe8a068c0d10b25)) (q (w 0x1ac45643a385de 0x16d610f84e68b27 0x98c1e080a30a7d 0xa5c42280e704f2) (w 0x17542cd83fb0192 0x28e3fe863d0c0a 0x532131c2670231 0x1aa435882d10fba)))))))))) (q (q (q (q (q (w 0x99e10c8b2e829b 0x47213cc16b08d9 0x5944f643c1832a 0x10a434b453f8782) (w 0x4c44e2844702d6 0x95c3dc88ac8853 0x37405e8199149a 0x172448a8287050a)) (q (w 0x2a9c15f825900ba 0xd3c3bc8b49169e 0x5b40b28131023e 0x47422385790a7e) (w 0x44c33f40dd8782 0x44e3658bb10d3a 0x4c408c84290f75 0x44e0898b028853))) (q (q (w 0xaf4331805d0d65 0x112c4f788ad151a 0xf0408e811f069e 0x27bc456884d01ba) (w 0x15e402c811f069e 0x14fe1e0811d0896 0x21cc5078aa71691 0x47c1a78235109a)) (q (w 0xf7408e857900b2 0x266a11ac0dd0a7e 0x1ac06e853f053e 0x112c08f8235115a) (w 0xf745de83c1023a 0x22b403580dd0a7e 0x474225811f046a 0xdd408942358782)))) (q (q (q (w 0xaf430c8acf0d66 0xafc06e8245046a 0xf0408e844b088e 0x2a94553800c8227) (w 0x4762a78bb0801b 0x91415f8113058e 0x92c5e1411381ba 0x47415183dd151a)) (q (w 0x44c06e82bd057e 0x362bc800c81bb 0x277c1de8ad10509 0x44e06e82a50a96) (w 0x1d8a007c00f01b9 0x3741528bc3034e 0x118c1c386be823b 0x151c0e288d1050e))) (q (q (w 0xaf43b18ad7137e 0x3c5e1811d057e 0x374152854b13be 0x8d60cf8762823b) (w 0x2f0c11a811d14e5 0x19aa08ec0dd054a 0x1ac02f86bd02c2 0x2a8c4458930846b)) (q (w 0x15bc58b84f70966 0xa9408f834f050e 0x8ec120811301ba 0x28b44564113823a) (w 0x47e08e819514d6 0x15bc58b85250225 0x374152854b13be 0x26fc08e8237023e))))) (q (q (q (q (w 0x65617d86488227 0x11a435f81e70a45 0x47454489551322 0x94089811f001e) (w 0xa944df8287050a 0x12f43b1400f81ba 0x3e06e811d001e 0x134441847d152d)) (q (w 0x7bc27a84dd1542 0x7f40fa8b3b14ce 0x3741ae88dc81bb 0x2cec0f784f509ba) (w 0x2a0a06ec1fd03ea 0x44e2bc88e30382 0x47653a8abb0cf9 0x170a08fc44f13d9))) (q (q (w 0x9a432042379092 0x212440c820f03f2 0x5fc0d681a303c6 0xf8c29a81af0c76) (w 0x2a9c44d8479076e 0x28f20d1c44d0af2 0x12d428241f9846e 0x1372107ca59001a)) (q (w 0xcbc11685211542 0x28f211bc4ed03b6 0x13cc481423b9496 0x21245708212848b) (w 0x14845cc851c8497 0x9a61a084eb1082 0x16b42e2892b044d 0xdc04a813102ea)))) (q (q (q (w 0x268410b835f0086 0x82c10481d503d2 0xd5c2fb85e10b22 0xe940498ac700d6) (w 0x6fc17b894306e2 0x141c3cc81990386 0x340de84b51172 0x142c10784ed115a)) (q (w 0x132c223897905d6 0x15e4177844d1206 0xcda01bc44f13da 0x113401b80df1496) (w 0x292c4db403785de 0x70e12c83c68127 0x89e035889d1379 0xa7e33d80c30de9))) (q (q (w 0x15ac34580c30e01 0x36c1f642a3853e 0xad44db8005061a 0x113401b80b90386) (w 0xf1c4d382eb089e 0xb0453a40378766 0xdc5a440b9920a 0x6cc0d18b48806f)) (q (w 0x15e4455854907c6 0x2e4a0d1c259006e 0x24cc17a8b490af2 0x20a401b85790346) (w 0x1a6c16485c68347 0x19f4061857316c6 0x1c38d62 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(4,1026919682631073927),(6,8670974130622171545768),(7,1581239),(8,44131105699797613446176793),(10,3813882065134531181969828853543102339344777250),(11,133605562441806),(12,62871522110316105037914252),(14,126455515504777),(16,133602944868487),(19,1013423729169129617),(22,8265145753304180457519),(25,4888650044064419881129710902706310),(26,53198934889708114599313542),(27,8966135555948604465332),(30,454634856505781752285016908601761049657410),(37,1071985919098314891),(45,14508844000472858901004305),(55,133605495595214),(56,195611453197918226425913270294),(57,1058442130840756359),(60,9187573050422683074729),(61,67707483638684205618266255),(63,999912927468445835),(66,932345738918355079),(69,279805883901640785041268457489),(70,927837191354318991),(71,117659959279767),(73,8855495625552797745322),(80,708186330525489717430808944659),(81,849264348114804446112893894681),(82,69953158878997602074465058027009925167),(83,330790021390720170016654457234676479377430),(85,34457706651298199509360650),(90,133605830647955),(92,10603995169),(95,129204562944139),(102,195611453197918226425913270297),(104,69521425950597086451187859),(108,53801368292831764477640735),(110,1121528814138482861),(111,8966198612941531087050),(112,117659959222411),(113,7140002459411691748480985925689398),(114,136345952149593),(118,16643792985),(119,123155906691105),(121,9187564030578574876841),(122,1026944424931295389),(123,130845172359183),(125,999886538987937931),(134,8302003194510826807329),(135,9187577560622870315190),(137,606664070016778089910758613142),(142,1008893188418838559),(143,14967037982),(144,1080949679992872993),(155,1008911880251736097),(156,3579078226246335963158),(162,2454367173192523396179511424000022),(166,4543735167950094162212433896407070),(167,85771571437601),(168,1008911880251244577),(172,123158188392481),(175,1013431972620640406),(179,869295894964707473),(185,117659959279639),(186,1342130966025822218),(189,91819019944070),(190,94018043199622),(191,98416089710726),(192,124804368777350),(193,14647165183078376472610),(194,92918531571846),(195,95117554827398),(196,99515601338502),(199,537330057645358923178858102924),(201,136901479964807),(202,255041945144283810672975011862),(203,194621209395299),(206,16242262243),(209,601708682897710300679015653510),(215,1040455773166362759),(217,71939609680754869359984774),(218,1035927981531660455),(219,1035923583082487942),(220,71939572589095693147291782),(221,1035927981531652230),(225,5801323796073848893467670008487983),(228,918831641232777354),(235,133606837969077),(236,1071952930192629902),(243,133606703292563),(246,1026919682966642856),(249,130304208887976),(251,5387097863744825860129),(252,8781708649256818434217),(257,34456821063449881121734662),(263,596758131850869350144362840239),(267,73450914551757489147560074),(275,450634052651076351066990960662),(282,7121168360166916481039),(283,8892402629445760180397),(285,8855495625552797745327),(290,72544330885527007301042348),(291,34155069282436736744677398),(292,8855301948225745174700),(293,72544330885527005220389003),(295,12470512453668838203410),(296,1026921332368310440),(298,86446092128651533319618574),(299,100616723685523),(303,1089971176791556242),(305,279803768244540444497489870862),(307,1071952929722081295),(308,596759038692817022554442670260),(309,1103507265045233832),(315,1026922431947088043),(316,8302034753247350628509),(320,100617462104214),(333,68916999790145688038621334),(335,100061598179351),(337,12214067223),(340,1121529913448865973),(343,136352328261814),(344,7084382987553988771984),(363,12282405043),(364,824252750724522122),(365,67103352950441142543343774),(367,4868332964280764831693917704011823),(368,1013397337668722827),(369,58034269215240516255563798),(370,106394622792125094088638496),(371,2515308503280075497729613917339700),(374,136904567423190),(384,7674777890850203615367),(391,129204428857486),(399,7416487435123968778406),(409,255042247670909129261354000398),(412,13245271208861257801798),(413,307042076882487431396084695084),(416,1071985919098724522),(418,1085492319867273425),(424,1080963973643771961),(431,14027415695),(436,936862535504150670),(437,1085495067438088337),(438,1004416526491730054),(439,8523395675534191083655),(449,9187505493132019638479),(450,1085492868750647503),(452,1026944424327389391),(454,3547423),(460,1085492868750647441),(463,72845750544066088493457553),(465,72543740504141109051113629),(470,1121529912375287977),(472,2398324453952106733582),(482,26297162157928485549760526),(483,133605831123122),(486,255039526444008785631066185750),(487,71939572589096243238879400),(488,12618036865563303231567),(496,23878683266345928245895190),(499,8633945520192078864556),(504,69521425950599287017750671),(510,123314123386405014953541657),(511,11843318655411645177888),(514,8892357587952868188320),(516,1026944424662982860),(519,75264524628598619127906464),(520,1121521666642092236),(522,74961702850856957110714528),(523,8892389117548709028049),(531,72846377850447738093035690),(532,5801326287066791774228020914806798),(536,4612122915974116999197),(537,15033663581),(540,85770296369245),(541,11806956639300933394464),(543,596759038323855116733842325664),(544,15034196124),(545,12987016787981636993041),(555,12987070831177165439005),(563,747788326878469900157426458666),(568,12322785372643577421855),(571,526949196901974034),(573,15705358563),(575,589331096078066865362450088071),(576,8523350641186648252554),(579,206716307021912),(582,68174083268637),(584,87421577379868),(586,13208413754460270772294),(588,108202698242195238399959087),(590,75264598429086809742213287),(591,1080987070233444441),(593,581901642305997168734612545711),(595,1121528814339891369),(596,75264598469620858474914005),(605,8412728725739174199456),(609,1117024664621465768),(610,1080992019110232232),(611,1117020816129196200),(612,1117024664621220008),(618,14508844018487257410486286),(621,129207784300717),(627,14508844018487257410486289),(628,1058442681200550027),(631,133604018937991),(632,130307833036972),(633,131957301805228),(636,133602944958614),(643,1094503917638443174),(647,8191327264457341853834),(648,15705309280),(651,616566986052618781477324857513),(652,9187564043225508806832),(660,29319661219450040407744537),(663,1121528813870252205),(670,12986944724889504055321),(676,136355885252788),(680,8965946382771337650327),(681,13872496542762007986201),(686,255035295166715121084143968278),(692,8191178614880561422481),(694,8412719699296049758367),(696,15705047104),(697,10551947467966604615705),(698,37783396393906147640672288),(702,927820694115704847),(703,222849155601896803509655912454),(704,11031603344631304355874),(705,282280554021248159845097685010),(706,12148097178),(707,15089733908562725388294),(708,15089887040847405711394),(709,3449143),(710,34155991687204313848217632),(711,3514655),(712,3547439),(713,95662813470735),(714,91282754745880577390796838),(715,3449113),(716,3514649),(717,3547417),(718,14206428078128464511811598),(719,9187564047073396924585),(720,3383583),(721,1085496168560328873),(724,9187573042176412975271),(725,436899197472727065),(727,1035928531287326867),(728,1094492919233241227),(729,999886538987978897),(730,19646778751849431402987537),(731,10588822942266880737311),(733,10551974489564368805902),(735,3481903),(737,129204361699470),(741,711649014735487006),(742,3383607),(746,3547447),(747,1035908187906162790),(752,3547457),(753,869295894494961809),(754,14315123807345938333762),(755,129204361674894),(756,10552542026684260679694),(757,129203958038543),(758,34155733468823776454246414),(759,3023183),(761,24181431311140196295327758),(762,3514703),(764,3187027),(765,69521425806464304645660819),(766,26599578134303431016497166),(767,3449175),(769,3514711),(772,8486322008206566809616),(775,8486326530506415587471),(777,279807093454708262015361998880),(778,105563720744993),(782,3383655),(783,3449191),(784,3481959),(787,11142297321521979711530),(788,1035951073960116326),(790,1058446529491222663),(791,2398328961401299927062),(792,133602944655443),(793,134156727894199),(795,116010826260627),(796,16711983320),(799,36573843403009611417452576),(800,1026919683100868776),(803,963870385950048399),(805,29319698112917294823981078),(807,616564265157791339876579729574),(809,1121496924475957398),(810,1080969473349263407),(813,8855364976073895190575),(818,69520318889213394820653078),(819,1080977169931051089),(824,80273610948632),(828,26297162157915291007500302),(831,98967590600728),(835,86871888756769),(838,8966171557803494293638),(839,8486430102296889712670),(841,1094492919233298567),(847,927847638191374414),(848,554664238849610735929219137632),(850,1053940181017772170),(859,86871083008033),(864,819735405792378934),(866,864771402066083904),(868,927821796849270862),(871,80273610948698),(872,1008886590141939808),(873,238048629882912),(874,4169450593402942259232),(876,1896081970556502072),(877,86441553801710807428620317),(878,133605831188693),(880,98967590600828),(884,1441205211435040793),(885,1080959577744744497),(889,1117010367546597430),(904,6309079233575879180302),(916,15705161806),(921,123159664599129),(922,7084261323834065633294),(931,128649974784093),(933,1058446529558601897),(936,8302003207705168330897),(938,927828389891940385),(940,8855509141294314242182),(943,1026919682631098536),(946,711654513434615946),(948,8855473062466562695215),(949,9150620988537844391975),(951,16108044400),(952,1062978719642673291),(953,1396214294466838550),(956,242),(958,864786793550454801),(959,75264487744115471537578184),(961,40379904932084892882362652337404903450),(962,255045269985458178479815516191),(963,9150621011627119288416),(964,1117019166458298457),(965,8486047271590759768153),(966,2398292928205697630240),(968,2941215),(969,19647110820264355939139598),(970,3449209),(971,299615645461891771489036132384),(972,1094503917638443206),(973,3383599),(974,22747295570864065900159207174052491719712086163470),(975,299615645461932311582263738393),(976,16242163919),(977,1292586425275514912),(978,279803768576604364068803043350),(979,4464580488031405129753),(980,100617260703894),(981,299615645461891771488432029721),(982,614091710584585833374241325254),(983,1026940026280878283),(985,113810125070481),(986,11806425149669892284448),(987,1080949679992873053),(989,49483861975063),(990,1085496717980573866),(991,1008911880251637793),(992,133602676392070),(994,1042418959786412277015595376678),(996,136905573990581),(997,596759038582145557614388707462),(998,1022417731398590602),(999,14508844018487257410519054),(1001,1044962122311065775),(1002,2398328948755641057294),(1004,10537107520),(1005,3514721),(1007,3481935),(1008,711654511353274393),(1009,68174083268639),(1010,24181431311148993462222862),(1011,86322065752154),(1012,80273610948732),(1013,71939498793112199188775054),(1014,16108069073),(1016,2629943),(1017,19647073926779507122053142),(1018,2810167),(1019,136352328237113),(1020,2810143),(1021,26599578080272879938953242),(1022,3383639),(1023,3088727),(1024,1400637078378823694),(1026,1292563332980850710),(1027,2892119),(1028,16309330098),(1029,85771571175457),(1030,999896984549843083),(1031,1589797059895279630),(1032,124805107114118),(1033,87421577379930),(1034,1071985915743035558),(1035,129758144315567),(1036,1094504467595583658),(1037,2398292928205429145614),(1038,15973753039),(1039,3383631),(1040,1884262),(1041,614091105974102072920221810888),(1042,26599578080260235488075790),(1043,1008892084880662555),(1044,1094501718413795543),(1045,14508844000472858901004302),(1046,74962293218737005958398120),(1048,12617969311017995788313),(1049,3481969),(1050,130857655943341),(1051,131957301846188),(1052,1035929631336022183),(1053,1035927975893524519),(1054,67706930267884438782476319),(1056,8781713157805590585550),(1057,8892402627796627038377),(1058,13872496542762075086873),(1059,108202661326189092844003375),(1062,130853629173902),(1063,11142342363015744405542),(1065,1008859098928046103),(1066,1085491220020134095),(1067,557140120736047996191108112524),(1068,1035914782559445025),(1069,24),(1070,1080994768225058986),(1071,34154552728566677006180377),(1072,13577366650333239574576),(1073,292764214429433881),(1074,8228076619823022727337),(1075,136352328261805),(1076,86441110935733452277014553),(1077,9187577558973267247304),(1078,1121515067424448672),(1079,8486326530506415587462),(1082,9187482952041386860713),(1083,15101321294),(1084,1085492869623087313),(1085,8191075032088930558091),(1086,71939646596776410226499790),(1087,133602945056918),(1088,279803768724178326555627741209),(1089,133602945089690),(1090,1013431975439237276),(1091,1013431975707648145),(1092,954875282531164297),(1094,1053937981860438159),(1095,136905573990569),(1096,292759816382890001),(1097,9187564045974891733137),(1098,10551929440923711389721),(1099,133605831098551),(1100,8302034753246612430993),(1101,1099011915513651410),(1103,16175128798),(1104,1058468520395137193),(1105,29319698144468883111936022),(1106,29319698112917294823981070),(1107,100949475365900790123339790),(1108,69520872399639042279432326),(1109,1117026313418997970),(1110,1425454),(1111,29319698112943136233275424),(1112,1544765462205054998),(1113,13577312604388730871887),(1114,1094503914349478027),(1115,72543149884022639846219802),(1117,134156727763127),(1118,1094503917571096749),(1119,1035925232752582790),(1120,1013416031379914897),(1121,15772401871),(1122,53802880862786068028850190),(1123,12618117929806504124441),(1124,1950094376537677849),(1125,194068164837408),(1126,13577312604387119996945),(1127,69521425955105635693084872),(1128,1121523865061089449),(1129,34155991763780352463994912),(1130,616567892894588977933727752392),(1131,1121520017039089872),(1132,74962440756647601322213550),(1134,16175161566),(1135,10551929453568162258970),(1136,9187550532427432263849),(1138,1121529913046130869),(1139,7896134317234737184967),(1140,15772475614),(1141,73450914556265487358607560),(1142,73450914551760239202132143),(1143,8781690634858376126599),(1144,9187573055923462799541),(1145,1013416031379857553),(1146,10551929459065653248025),(1147,8966081491310451318922),(1148,1121529911972389045),(1149,29319845722928921377816598),(1150,16309174453),(1151,10551893420373029634070),(1152,544988887400325145),(1153,8781713157805590560972),(1154,105563720261665),(1155,1585381974309797920),(1156,133605831098539),(1157,8892389114797714956448),(1158,1076448282543308939),(1159,4464634531777360429081),(1160,1753174),(1161,96718234826095207838384153),(1163,15973605535),(1164,1094475876803010707),(1165,136187610749469958703415500814),(1166,157784281120800),(1167,61151262720244241241677378726547546126),(1168,8191322730618527293575),(1169,9150670557278186635437),(1170,12618009843415447429145),(1171,8781442908838840983698),(1172,188570606698528),(1174,15772426447),(1175,16108069005),(1178,74962366992199753001500882),(1179,136905506963637),(1180,1094504467595583690),(1181,12987070831177367224352),(1182,1071983720075436198),(1183,8966180598543021744334),(1184,11437787536557365993494),(1185,1085494517749383337),(1186,133603012305062),(1187,1099011914909532372),(1188,2398328948755641090070),(1189,71939646596776408078729384),(1190,1121521666105204940),(1191,71939646596776410427867342),(1193,75264524660127665212891353),(1195,1121529912375042229),(1196,279798327561762288056119066655),(1197,1121520016703463627),(1198,1035927981531652239),(1199,15503966383),(1200,1049461873044013267),(1201,67707852749232456777400464),(1202,123159866687693),(1203,12987016787981905428497),(1204,136905506832565),(1205,8966153548904489402536),(1206,9187577558973266985127),(1207,75264524673638461141811372),(1208,1121530462131069129),(1209,10551929453568162258958),(1210,15827815375333176377361),(1211,1121529913046376658),(1213,133602072543379),(1214,34155991763778153507848224),(1215,7896075758342134489233),(1216,8781695141206782566535),(1217,79171347521552),(1218,34155991763778151293124625),(1219,8191178615430451511443),(1220,11437373169657520111641),(1221,12322933991431280402446),(1222,72846562326920965626658961),(1223,1121523315305357481),(1225,69822181476753834984595471),(1227,128655075008566),(1230,136351656190009),(1231,129204563075226),(1232,1094503917571096746),(1233,51683349887643250088689678),(1235,133605831155925),(1236,8781442908838773792903),(1237,129207784521903),(1238,1094503917571219669),(1239,119311374639250),(1241,123705729720462),(1242,71939757254711858492162186),(1243,8670987650768647307402),(1244,1013430876330533009),(1245,12214558774),(1246,1490998),(1247,1499315),(1248,869295894964723857),(1249,544755278406032920444406988938),(1250,10551947455322220896270),(1251,4827785482278861670450123736801302),(1252,72544220164528519331299500),(1253,105565130203292),(1254,824252201505603735),(1256,1896081971361939512),(1257,12987624833858474352672),(1258,648571678628700176),(1259,105559626563617),(1260,118208238706835),(1261,8781690629910171271334),(1262,968361341193633816),(1264,279794095952418218034696757270),(1265,8486511180284925698087),(1266,1121528813870399654),(1267,564568668182836511250916311197),(1268,564568668182818492454092210336),(1269,75264044999740253053100177),(1270,1294366),(1271,927828394320977935),(1272,12885647424),(1273,1572928),(1274,15033409632),(1275,1835104),(1276,1687630),(1277,12322888959833724805134),(1278,13577312602188029493265),(1279,16107151472),(1280,1966192),(1281,616563056342643159948204327046),(1282,12885925952),(1283,833265998702682280),(1284,515045322516393907422360887311),(1285,7600923336362504347663),(1286,71939498851661743459262606),(1288,1117026313418776754),(1290,1085464278964977830),(1291,1080969472007086127),(1292,864778550032515136),(1293,11946795162),(1294,8966189605742276296870),(1295,8486466157489234174016),(1297,123155906273310),(1298,121510397894802),(1300,1080987069696835665),(1301,1008893738108371040),(1304,136345952141401),(1305,72846562326920966499369136),(1306,8191322730618527391891),(1307,601708380518645410685210747014),(1308,1035942827086372998),(1311,68009751991577410062631048),(1313,10469777501),(1314,16175194339),(1315,4665345441417391235791046412861462),(1317,1080993118353612939),(1319,1121502421899878560),(1320,1013432525933666450),(1321,1026944424327389329),(1322,1071953480082710663),(1323,8228076619823022727334),(1325,1117026313418735794),(1327,1008923428546789520),(1328,12987016787981905813536),(1329,13577348635934797389872),(1330,134705611301043),(1331,136905372786861),(1332,819741997962567710),(1334,596757225045819669482001039536),(1335,8228225256203448934566),(1338,86871888371745),(1339,1094503917571219657),(1340,10603946014),(1341,5030631864864080928426838770172072),(1342,7896161342680993431751),(1343,255041945181199821217651351566),(1344,1071985919098699915),(1347,1117024664621293736),(1349,136354475982937),(1351,1080981022584717456),(1352,963883576465236046),(1353,1071953480082833547),(1354,15772401839),(1355,132506923581613),(1357,7600878300365559554063),(1358,12987016787981637378080),(1359,106394622638968621897572384),(1360,114912791191690),(1363,130857656164558),(1364,12618009843414642122777),(1365,1035941172315086919),(1366,7084252339176946802713),(1367,74962256325246109491724454),(1368,7121168378859754864656),(1369,1117019159747502185),(1370,9003105614086855344295),(1371,9187523509180333392056),(1374,8855509141299683229866),(1375,8966153548354129412230),(1377,1117026313418776759),(1378,1022435325195247754),(1379,14967038030),(1380,711635267551420446),(1382,8966153548904489427118),(1383,124806650757288),(1384,1026919682631073959),(1386,133603012305031),(1387,8412544060559849742471),(1389,136903225057464),(1392,8855509141299683270826),(1393,569517103203394515397063147552),(1394,2031736),(1397,13208413754460270772262),(1400,1022418831984132266),(1401,1121521114201645228),(1404,80273610948699),(1406,1085468127255675049),(1408,8486430115490425069607),(1410,136347764138073),(1411,38219483530618670629929661365341126678),(1412,279803768724178316658479456278),(1414,11437373169657520111647),(1416,123158188507169),(1417,26296534901072137126412313),(1420,8265069139324829949967),(1421,23878056036510077672480790),(1422,2398328957001978265617),(1425,123315045737123898500644930),(1428,1013428677307007121),(1429,68917073752784907527233681),(1430,1094498968627724434),(1433,1121529912375124149),(1436,75264044999740253589995677),(1437,1085497268340654256),(1440,8892402629994106716329),(1442,616566985757479887895876862109),(1443,9187564038825448906897),(1444,234),(1445,3210026233041166532633),(1446,136347495702621),(1447,1179664),(1449,864790096448290970),(1453,9187573052623585460403),(1454,8191178615430451437703),(1455,1024024),(1456,1049461873044013268),(1457,10551893420373096783894),(1458,86441406191725022686732313),(1459,8781474434036165386382),(1460,68915413320611903885770907),(1461,2914878323463230324753),(1463,8412544060560386654376),(1464,279803768724178326555694850080),(1465,8412526040113757798556),(1466,1360178899841269774),(1467,1121528813870317752),(1468,963870381855465495),(1469,8966081491310451245194),(1470,80273610948733),(1471,86871888846983),(1473,122609438769182),(1474,122601586933790),(1475,1612413468081176614),(1476,8634098644228005576842),(1477,4868169530502621550888429625278494),(1479,1121530463137489065),(1482,614091710584585833374241366214),(1487,8966144558197707735208),(1488,117656066465881),(1490,16309305525),(1491,1094498968694874259),(1492,34154552733070276633559054),(1493,606664070348887064718993604762),(1494,1876093),(1496,98967590600794),(1497,15704219672),(1498,1916952),(1499,8302034753247350628511),(1500,8855473044873370263623),(1501,1117005963795832910),(1503,8191327264458147504329),(1504,117654254477401),(1505,12349530278),(1507,123705729622155),(1508,1121502421430018193),(1509,869295894494945425),(1511,927809696113614863),(1514,85767947296801),(1517,4827785482278861670450123669446678),(1521,67705232969259177191153689),(1522,1121528811319795872),(1523,1085466478122246234),(1525,648554082684100624),(1531,279803768724178321057532600345),(1532,75264044999740253590266013),(1533,1121502421832769696),(1534,1080977166776877137),(1536,16926990787607296603275286),(1537,8855364983771751915550),(1538,1441214007528063023),(1540,1121502421430042769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546950,get4 s2546950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d414882bf0e11 0x30c0e185a50b16 0x1cfc39186f70cfa 0x20145b141c38d62) (w 0x9d6061813f049a 0x163c2b982c50d29 0x9d439087730ba6 0x12b40cc844d0186)) (q (w 0x85c4cb42758af2 0x169c2df820b03aa 0xb1434842a58dea 0x1bd44c982a5138a) (w 0x113409f82750de2 0x15e4256819904b2 0x29d44e2866c84eb 0x85c5d942a5858a))) (q (q (w 0x169c2df820b03aa 0x19ec33b806b054a 0x19040e1800504ea 0x12b40cc88290352) (w 0x6bc45685790612 0x111c12682590346 0x113c4f6844d089e 0x12c0ee82168347)) (q (w 0x2b4450d8b490af2 0xf8c25284ad038a 0x11342bc81a30a72 0x7cc04941a39052) (w 0x62c26282e91206 0x15ac35141a98af2 0xa7c58441af8d32 0x70e41380f10e42)))) (q (q (q (w 0x2c042b58a610eb9 0x16fc306820b1076 0x70c08b85a70b42 0xac02c879d035e) (w 0xf941db83e30eb2 0x47452582b50a72 0x16a44568433023e 0x15e455e81d50aae)) (q (w 0x6a400681cb03a2 0x111c0d1810f0ab2 0x24120d7c44d089e 0x5420e1c131149e) (w 0x54609881c3149e 0x247a0e1c56b0eb9 0x1834308881f1066 0x1e74563857914c2))) (q (q (w 0x113c22389f702a2 0x14c497890284eb 0x14e02c89ef0132 0x139c3e7841f053d) (w 0x285a152c9830446 0x98c3f2829f085e 0x98e1bc82a51792 0x82c08b841d1075)) (q (w 0x22cc31a8591071a 0x98c19684d909c6 0x1e7413a8a23158e 0x6bc0a889f700a6) (w 0x340ea81d10396 0x22b40d48abd1392 0x111c0d1844d0af2 0x43c2ac84af089e))))) (q (q (q (q (w 0x340ed83ce80a7 0x6be226823a8353 0x14a0d4c5790351 0xd0c26c4053835e) (w 0x2b8211dc579069a 0x1c1a13ac57904ee 0x10cc4ac82630836 0x98e50089f71446)) (q (w 0x28041318b7113e5 0x113c22389f7158e 0x9d415581511412 0x111c227828d039a) (w 0x2af40ea89c9154e 0x11340c582450476 0xf6448441518af2 0x62c55e81510aca))) (q (q (w 0x5460d788ad0af2 0x24c22681dd0019 0x14e226805302a2 0x296c52582b5136d) (w 0x1d7a029c44d00a6 0x5f446c81dd0326 0x292c12c8633136e 0xdc2268579154e)) (q (w 0x6bc0298ba70346 0x15e412589b680a7 0x54615a8abc8127 0x18cc0be81930a91) (w 0xf9448441af974e 0xe7c41c808d0056 0x253401783050aca 0x6bc22781a305ea)))) (q (q (q (w 0x3425e8037136e 0x2a9c134890309da 0x8ee22680530af2 0x66c035813f1235) (w 0x175c36485cb0ce2 0x14e2125c6c10da2 0x2dd2131c3b704ba 0x27bc30b802b0b22)) (q (w 0xe7c05c89d3011a 0xc141ec83e513ee 0x8ec17a88ab005e 0x7540d782630496) (w 0x340d18037136e 0x2a9c134890309da 0x22b4223844d0af2 0x794017c44f00a6))) (q (q (w 0x15e402588b4811b 0x183454f40b9805e 0x17cc14f881f104e 0x2b1c11382c106aa) (w 0x296c15789ed049a 0x113c077844d13de 0xaea0d7c28d088e 0xc940e981af16b6)) (q (w 0xe7c01983710a36 0x12c45683d907c6 0x3401b82f5097e 0x2a9c134890309da) (w 0x13841968053089a 0x2e40dd8579011a 0xce01780050346 0x15941f681c70f95)))))) (q (q (q (q (q (w 0x36c01988ab129a 0x2c17a84bf0172 0xdc227802f000a 0x240c276800d0346) (w 0x14c2bc8aa704d2 0x13b400681f9089a 0x113455382691206 0x222017c57900a6)) (q (w 0x1a42019c0070016 0x984101403781e2 0xbe0178b488097 0x84c213898d0065) (w 0xacc5b740538466 0x28c43254089801e 0x1e7c389408d853e 0x1c0c38787150cea))) (q (q (w 0x2e2c35d40b98e12 0x6be1108a008347 0x10426e8343066d 0x232c05c404183fe) (w 0x2e641687f705ca 0x10343d785210989 0x2e42b18561080e 0x20d4156811f107a)) (q (w 0x10cc09b8b4908f2 0xafc16289cb03fa 0x11342bc852d04b2 0x2b3c2448447089e) (w 0x17cc4fc40b9805e 0x6445689ef0cce 0x5c408f883d0352 0x15241f6855b050e)))) (q (q (q (w 0xba41778537061a 0xcdc3b283b70a42 0xcb402681811542 0x7f441a813716fe) (w 0x10415f82c503ea 0x11342bc81dd08f2 0x286c0758447089e 0x2d240178acf0172)) (q (w 0x113c08e811e8033 0xec433e4041888e 0x8c42bc89a88173 0x7fe18f830c82e3) (w 0x25ea11dc5791029 0x62c16581e11022 0x13a40178171030a 0x109a0b8c0190462))) (q (q (w 0x15e459d852309a2 0x98e20383ac8497 0x894134c3b10d15 0x1cbc3bb866b00ba) (w 0x9d622681710ad6 0x1b542ef857712e9 0x19ea13bc22505a6 0x197c02e82250762)) (q (w 0x26f413a87210e92 0x5c408f844d13e6 0x1d2c0e38944844b 0x641128275833e) (w 0x295c2688b40844b 0x8cc2bc819f15fa 0xa960f08a14833f 0xfb405e880104f9))))) (q (q (q (q (w 0x26f44cf824d0a62 0xe9449380590642 0x134427580530426 0x68428f87cb13da) (w 0x15e41528199038a 0x297c22787bf0912 0x894119819f0496 0x113401784790032)) (q (w 0x274a029c44702e2 0x39445241719196 0x2c1422c408d811a 0x177c2b5841f0fb6) (w 0x93411382d1053e 0x1ac04680eb0576 0x113c58888ad158e 0x27b44f984470fee))) (q (q (w 0x278c06640e5889e 0x67e39186f70cfa 0x147c4f684d101ca 0x2c44456844d0af2) (w 0x111c3fb8479089e 0x11dc4e8876a8343 0x167410d85a50152 0x1ac26a8b63044e)) (q (w 0x27e4151806b011a 0x27cc0cf80e503aa 0x2c44456844d13da 0x12bc22387f7089e) (w 0x11e400c81bd0342 0x2512046c053005e 0x3960e280a9839e 0x220c40881a50d25)))) (q (q (q (w 0x39428f82cb09a2 0x640c5802f0af2 0x2b32046c08d01cb 0x1e4a0d0c1c708f2) (w 0x2c444f689f30546 0x90c4f781a10fee 0x64226808d0432 0x14c4568447005e)) (q (w 0x268c26e408d889e 0x147446287af01d6 0x27bc296894d09d6 0x71c12185610aca) (w 0x113c22685790432 0x98c25e802f0912 0x2c745a741a18032 0xc6429583ed017a))) (q (q (w 0x13ac4a682f5111e 0x148c28f828d0732 0x27b44f981a112de 0xbc0c584890af2) (w 0x111c0298b11115a 0x6413184bd089e 0x71c566408d811a 0x64029847901ca)) (q (w 0x72c28e40e5805e 0x1f520d0c5790a42 0x6f622784471622 0x1bbc38a80a50e2d) (w 0x2d8c0de88210b4a 0x11343fb89f900d6 0x113c2238b1113da 0x12bc25e89ed0546))))))) (q (q (q (q (q (q (w 0x22b423c84cb0a4e 0x394017844f00a6 0x5c432c40a58032 0x1fdc4f6819f06f6) (w 0x25342b241719622 0x71c1218ac702e2 0x13ac07280a50a46 0x15e404683710342)) (q (w 0x11e400c8489089a 0x111c02988ad005e 0x8844ff408d889e 0x1c02052c9f3142e) (w 0x2e437b40e584d2 0x5c61d88b5e8173 0x10bc369861701c5 0x39405c81710dea))) (q (q (w 0x2c444f689f3014a 0x2962278447089a 0x2b1a05ccb190d61 0x113c05289ed00d6) (w 0x1cb45dd87aa814b 0x38e393872b0cee 0x23402980a51159 0x223c4b68a6e80a7)) (q (w 0xa141ef85a8814b 0x2bcc052852d0ca6 0x29600c818b005e 0x22d40f2804d09b9) (w 0x14dc2a482ef09e6 0x62c2bc83e5158a 0x23402980a50032 0x643d4802f08f2)))) (q (q (q (w 0x136029825900a6 0x2d22029c0a90955 0x10bc397404d809a 0x1ae4035872a811b) (w 0x9042d1847a814b 0x2a6026802f0032 0x462072c2c10099 0xa8c5b181718bd6)) (q (w 0x3b422c8617071a 0x3940208ac70866 0x15e425380a9023e 0x111c00c804d001e) (w 0x22b2020c44713ee 0xb042198bf7102a 0x62c2d485650396 0x1642dd40a98556))) (q (q (w 0x22b41c6822f061e 0xfcc22e87a50c2e 0x3c14f86f50152 0x1e7a072c67b027e) (w 0x3943a6819f852e 0x1d245fe867b027e 0x3c39086f50e8a 0x6863ec86a281cb)) (q (w 0x1dec05483f30272 0x1db4061813f033e 0x1c043bb868b0e5e 0x11342bc80e50ad6) (w 0x1340078041059a 0x2d2423c84470032 0x111c4fb811f005e 0xbe22389f68033))))) (q (q (q (q (w 0x27ca020c2bd0031 0xbc07684591196 0x1043fb844f026e 0x1f22017c4470866) (w 0xbc2a1896907b2 0x26ec41d402f8032 0x62020c8210336 0x1c82017c02f0586)) (q (w 0xf94140404d811a 0x23f4017801904a6 0x56c5ae40198032 0x13640f984e0805f) (w 0x9c4f48b28811b 0x9e22888850722 0x1caa054c0c90d01 0xde438140e59772))) (q (q (w 0xf243bf40ed8e26 0x4de1be8a7e823f 0x4e623c88e10119 0x43a079c23301e5) (w 0x2340dec54311ca 0x1c9c531872c83e7 0xf42112c51306f2 0x2c8a113ca9d100e)) (q (w 0x90622c845d06ee 0x90e337829d0d75 0x27aa125c23310c9 0xe8a129cb39073a) (w 0x10241c88a530742 0x29fa131c8870976 0x29fa134c22313de 0x1de2152c05f0446)))) (q (q (q (w 0x9345a5406f80de 0xb1e1688674855f 0x1de20b8cb6502e1 0xbec24a43058a4e) (w 0xa22186c7450e9a 0x1c1a089c1a70226 0x195a18fc67b0522 0x197a190c6ef0282)) (q (w 0xcaa192c7070282 0xe74018809708c6 0x14e0d380528063 0x32c5bc8037022d) (w 0xde035891116c6 0x25e1ac84210789 0xc42ec879b08cd 0x112414681cf05a2))) (q (q (w 0x108c08d40318896 0x17c41c685ff07ae 0xdf4466411b8bee 0xd0e0078866865f) (w 0x1c0a1a6cac90d75 0x15dc22d435d8eaa 0x177c41987db0a26 0x28da1bac2d50bba)) (q (w 0x2d21bbc0070032 0x6444f40b588f2 0xe660a4869a870f 0xb21cfc4fd1439) (w 0x40ba43a38896 0xe9621286788003 0x1de21d6c7c1133d 0xdf413443b18032)))))) (q (q (q (q (q (w 0x1964389870f0dde 0xc8619086a684d3 0xef64d68a7705e9 0x26021e0c30f1691) (w 0x21458843c98a06 0xb21e8c00f0262 0x1de2016c00f0892 0x22b401683d9802e)) (q (w 0x21c31643dd869e 0x3c36283dd07bf 0xf8e28188ee87bb 0xf761ee800f0ae1) (w 0x1efa1f2c34f07b1 0x2160078131010a 0x194432685ab0cc1 0x2221f6c65d0cbe))) (q (q (w 0x2b54029886704da 0xf241f1848b033a 0x2262bc800f060e 0xa2414581cf04a1) (w 0x3c14488670916 0xa2e1cf877884a3 0xe7e5a481b1060e 0x21fc44182c50ec9)) (q (w 0xa8400481dd0ef2 0xf8e0c980051786 0xa8408382c515a1 0x1c0028ad509f2) (w 0xf8c3bc80250326 0x288c0a642ed85da 0x3c3c180a70d5a 0x139c0d140a7851a)))) (q (q (q (w 0x147c3758a4707da 0x2a2c45681d509a2 0x220c07580a6829b 0x6943d480bd029a) (w 0x96459685790566 0xbb443382b1000e 0x2b541368ad5001e 0x2145a483df073e)) (q (w 0xf741f284510892 0xc02042c005000e 0x130c416838b099e 0x73c1588b2d098e) (w 0x2b5412c808510ce 0xe7c17687790042 0x11442248b4907be 0x1c00783e50af2))) (q (q (w 0x73c13682b2810b 0x42c124809a814f 0x220c28e81070212 0x3c1b484d7099e) (w 0x2b5403a8007000a 0x5c228857909de 0x1e5c3ab409b869e 0x16ac3a4414d8eb6)) (q (w 0x1ed416386b90e72 0x53422e86170bc2 0x26c1b883930c52 0xf44545847b014e) (w 0x11241468867165a 0x5c56a825908a2 0x1400383dd001e 0x26e1a788ad010a))))) (q (q (q (q (w 0x29e344813d0d75 0x1de204dc09b0ef1 0x140c1c98a8700a6 0x21404d83070792) (w 0xdbc145808880a7 0x26c0d8830700a6 0x2d22029c08500ea 0x21402981ab00e6)) (q (w 0x1ce56a877880a7 0x114450d82c5020d 0x26fc1ec8005000e 0x64c03982a10012) (w 0x1de2029c053069e 0x122424780858c66 0xe0413b405380a6 0x113400b87a08113))) (q (q (w 0x25f2029c34f00a6 0x1134461409b8442 0x2dc05984f8820f 0x96444b8b2d0167) (w 0x23f442687ea829b 0xaec2d787a9016e 0xd9c0c084d704ae 0x20242bc8053066a)) (q (w 0x5c00c814d08f2 0x2de12c8b49069e 0x9bc3d4883516e5 0x15e447b80af01fe) (w 0x2c00c82591012 0x1d342d586ba815f 0x1cec3ad86890347 0xac6399890e84ef)))) (q (q (q (w 0x251411081990f19 0x9dc4498af31402 0x16d45a7885b0562 0x22b4588802d13da) (w 0x23f40ea84d10ebe 0x220c4cf8a1b017a 0x22ec29d80af09f2 0x20242248451001e)) (q (w 0x53405b82591692 0x2cc1a780170032 0xdb414d8abe805b 0x6043b881e503fa) (w 0x2d240a68479005a 0x5c12c80191012 0x5e3bc8053069e 0xb600280811151))) (q (q (w 0x2af2040c3ff0f69 0x235c51440af89b6 0x2b3c4f240b386e2 0x210c2b240b795a2) (w 0x2efc4674277897a 0xac602c830e8537 0x2832163c44f1469 0xbb6280830f057a)) (q (w 0x1d6a180c5ef13f9 0xd3e37b867d0f4e 0x98a1b4c7f104f9 0x29c38a426382d2) (w 0x78428080ae814f 0xdb61fa8456815f 0xdbe111880f12cd 0xe0623688990821)))))))) (q (q (q (q (q (q (q (w 0x11ba1c5c22309cd 0xfd41ea4393887e 0xa5c13d439f85f6 0xf461fd88308793) (w 0x294a1eec38d02e1 0xc044c543df8a82 0xe8e00783a28603 0x1dca1f1c5011691)) (q (w 0x8242de82bb0b16 0x97c4d08b4887cb 0xfb63018aa884bf 0x1abc3a4838b0cbd) (w 0x1d5c15287228717 0x1b9c3a986f70cc2 0x12c41a743f59452 0x1d6c4f187530eae))) (q (q (w 0xffe2d586f4869f 0x1bf2203c7a501c9 0x1bda206c6850192 0xffc353441190a6) (w 0xbec1bd88a287ff 0x106e283877886f7 0x4ba20ec0c310b5 0x9aa1f8c44f07e2)) (q (w 0x14e43bc426b891e 0x10962fa89fa883f 0x109e1d48475083d 0x131221fc47915c1) (w 0x24fc3bc444d88f2 0x11de02e88a688d3 0xaf456780af07cd 0x1de2114c229045e)))) (q (q (q (w 0x2eb43b343e79422 0x1c842be813688fb 0xa961be82a4826f 0x2d3c09b856b0e5e) (w 0x23a45cf8821047e 0x8645a48a010ef2 0x11f445689bd1222 0x112c11482bd057e)) (q (w 0xbcc2224229801e 0xbc601389b905e2 0x2da179c3770ef1 0x126a05bc52f11e2) (w 0x2f40cc81150f22 0xdde12c8287128a 0xddc14687bb05c5 0x27b430a814d08ea))) (q (q (w 0x1c8400c873105f6 0x9b44b542e38892 0x9640f08b53031a 0x15ac34c42599106) (w 0x15ac17187448917 0x27cc431867a85c7 0x22b2247c9ed0dea 0x16841268037133e)) (q (w 0xc7c16885d90c5e 0x1bd45bc848f01d6 0x2d244f986150ad6 0x100a247c01913da) (w 0xb4430382930522 0x1a41a980030626 0x10841d783ab00c6 0x1f7c2ec83d7012e))))) (q (q (q (q (w 0x16942d385a10bfe 0x3c406586db0ff6 0x1a8c3a787011556 0x185424786df0e3a) (w 0x27b4224845513e6 0x19da001c0191222 0x1a5437880f110c6 0x11244f980030e42)) (q (w 0x3c4171400393da 0x112439787210d2a 0x962031c00313da 0x1a60018b4901d6) (w 0x25e42680590e69 0x15e430a81e115e2 0xc0a680691692 0x1cd2078c28d0032))) (q (q (w 0xa3407888ad00d6 0x18540a6847506ee 0x2aac3b6806313da 0x1a4171873d0892) (w 0x532001c0190006 0x2d2400184790032 0x1a60ed809280c7 0x15e45538b950489)) (q (w 0x12d45cf409388f2 0x11e400c8ba5152e 0x16fc0d7820681e3 0xdc10b85a703aa) (w 0x6443b8a4b00d6 0x2a9c47688ad08f2 0x250a01bc5790892 0x2e7c283887d037e)))) (q (q (q (w 0x2e9401b8a9701e2 0x15e42248aa70032 0x27b4001806308f2 0xe4f986151692) (w 0x21aa00ccb610ac1 0x18e42bc813907be 0x21e201bc39d0742 0x2ea2031c4610c72)) (q (w 0x10fc01a41398082 0x13c2a0888f10d6 0xd7c02182f5000a 0xe5c5a480371542) (w 0x11242bc83a1073a 0xd6230863908ca 0x112454780dd140d 0x111c4478b9f006a))) (q (q (w 0x113201bc4610c72 0xc8c01b894710f2 0x18e4223855f111e 0xafc001403788c2) (w 0xc82021c44b058a 0x1954332803114fe 0x22b40ea89ef04d2 0x1542f3897b10ee)) (q (w 0x3fc1888a6d05ea 0x1124003800b0066 0x71c230845f06e2 0x704283844b0006) (w 0x20da018c4471222 0xae459684dd068a 0x15e455089c3056e 0x119422f84470892)))))) (q (q (q (q (q (w 0x4045368baa80ab 0x118422f857903ca 0xc405d8054835f 0xc0d788d102e6) (w 0x71c225846510da 0xd40218447173e 0x18e401b85410ab2 0x10942e0403188c2)) (q (w 0x22b423389ef0cca 0x21dc26e881703aa 0x2a840188395068e 0x141c4888173035e) (w 0x7040e388d10006 0x15640218b9f10da 0x11242bc80370a82 0x11941b8844b088e))) (q (q (w 0x2d2401a84610c72 0xc3bc40318ef2 0xc61368030806b 0x18c01bc5410ef1) (w 0x15601884610ac6 0xb7443681f5173d 0x150c31c8465088e 0x118401885630ef2)) (q (w 0x111c1628b9e80c7 0xc42b185430c72 0x1de4031800308c2 0x1df418040038896) (w 0x2d3c40b82fb00ba 0x2d244f68a011042 0x112422583a7067a 0x18c43b84af15b6)))) (q (q (q (w 0x1540c588370972 0xc42b280031222 0x294a001c44708c2 0x158c3bc85410c72) (w 0xe00184610062 0x19ba018cbeb0ca1 0xc601881530282 0x15623c841711d5)) (q (w 0x46c031c0cb1375 0x208205dc2fb13f6 0x1561cd877900aa 0x24445a7805d0176) (w 0x32e2248371088e 0x24a0a0c11b06ad 0x11243bc8821117a 0x11e45258aa08127))) (q (q (w 0xbdc3bc88210126 0x17405d84490282 0x111c4888003169e 0x244403180cb06e2) (w 0x2aa031cb49088e 0x25cc1eb803f026a 0x17c41c685ff04aa 0xbec4fd83bb0bee)) (q (w 0x24441b8805510f2 0x2de437a874300ba 0x1d1201fc74f0ace 0x205c49c88ad054a) (w 0xcb401f87490fda 0x1de4488844b0892 0x2d3c03186f51692 0xb0434c403f888e))))) (q (q (q (q (w 0x25cc09a832500ab 0xfc1aa85f7071a 0xdc402e80630dea 0x27b45a784471222) (w 0xfe22489f90896 0x190c46386310aa5 0xa743bc88c90c0a 0x1cb4381867700c7)) (q (w 0x112422586ab0e3e 0xfc0078003088e 0x2ae00789f28127 0x1f4c25584a30339) (w 0x11242bc887f04a2 0xfc0d68003088e 0x19a4031864c8177 0x502065c4470cba))) (q (q (w 0x1cf406284791556 0x2d242b5885b029a 0x2ac065805d0ef2 0xdc4001803f0126) (w 0x1b3a065c449088e 0x2a4c10a8a550066 0x8643a281ad0176 0x2c743c982fb115a)) (q (w 0xa7402e80c5104a 0x1d3432f867b07f6 0x2ac01880cb0e62 0x112c22384490af2) (w 0xce049803f0006 0xcc02ec44b13d9 0x15e43f688408067 0x2d2401983a10892)))) (q (q (q (w 0x2ae22389108127 0x125205dc30d0e61 0x15ac39e877b1556 0x22b205dc8210176) (w 0x11c402c82190782 0x2acc55589fb0a2a 0xfe401e40cb8e7a 0xbec00a84b10672)) (q (w 0x1d343a0871b0d9a 0x18ac065856b0e62 0x188c30e85f50c06 0x132c23c88210176) (w 0x1de45a48a010a4e 0x122452983bb08ea 0xe8443b805d0126 0x11241b880030066))) (q (q (w 0x151444d4003888e 0x17c5804015926a 0x20643bc40338c12 0x17623c81bc807b) (w 0x1de2049c5430ef1 0x14dc3bc40bb8a66 0x4d623c87788197 0x1de20a0c7c10ef1)) (q (w 0xecc3bc419d8a56 0x6be1da8778835b 0x1de20edc3b70ef1 0x96c3bc421584ba) (w 0x9462d48778842f 0x1de212ac8970ef1 0x23e43bc425990fe 0x97649a877884b7))))))) (q (q (q (q (q (q (w 0x1de2134c7990ef1 0x1b743bc42939232 0xae61e38778856f 0x1de2171c9390ef1) (w 0x255c3bc4301928e 0xc464b58778861b 0x1de2189c7ad0ef1 0x43c3bc4321934e)) (q (w 0x37e06f8778821f 0x1de2191c9370ef1 0x2b0c3bc432594ee 0xd1652d87788673) (w 0x1de21a9c8eb0ef1 0x25a43bc4357959a 0xdde596877886bf 0x1de21cac9a10ef1))) (q (q (w 0x2ad43bc439796f6 0xe7625487788737 0x1de21d3c5b10ef1 0x2d6c3bc43ab8f8a) (w 0xece3468778875f 0x1de203cc0790ef1 0x2e7c3bc43b59106 0xeee5998778876f)) (q (w 0x1de21e3cba50ef1 0x15443bc43df91da 0xaa6154877887f3 0x1de20ebc1d70ef1) (w 0x12743bc440391fa 0x109627c8778882f 0x1de20f3c1e70ef1 0x13bc3bc40218042)))) (q (q (q (w 0x11364bb8778887f 0x1de20dec1bd0ef1 0x9d43bc41138226 0x7ce0f9877884eb) (w 0x1de21c3c3870ef1 0xef43bc40b5816a 0xeb61d68778877b 0x1de20a6c14d0ef1)) (q (w 0x3c43bc40b7816e 0x10e021877881e3 0x1de200ac0150ef1 0x7ac313405d80ba) (w 0x11b401f847288bf 0x9bc1358284807f 0x15ea137c191031a 0x11b21f1c3e3089e))) (q (q (w 0x113c0b2840b00de 0x1f40f181b888c3 0x216a03ec501000a 0x248435041b982ae) (w 0x11961bc88ae83c7 0x119e5b283f70f45 0xfa238c1691655 0x5ac5fc838313ce)) (q (w 0x2bc4a5403f8892 0x47453a86b0815f 0xc6e18d89da823b 0xb1c07d89210d89) (w 0x55c1cc4383889e 0xe6455687088733 0x51c33d439990b6 0x248223cc65f0d32))))) (q (q (q (q (w 0x2a443914489889e 0x12564ea8660891f 0x57a11ec23d0a31 0x7ac0ba415f8896) (w 0x10bc272861282eb 0x12763ff8554885f 0x116a02dc22300b5 0x2d22251c6611306)) (q (w 0x5c04744a589fe 0x20ec0a1805a811f 0x16e357865f0e92 0x23e5a48107011d) (w 0x1a2a03fc45100fd 0x1c043b687170aba 0x23a0a1ca17020f 0x98a047c4a5122e))) (q (q (w 0x11f417a426388fa 0xe2623e838885eb 0x21e2204c47d0811 0x11f446a44a588fa) (w 0x97623e825c8953 0x1012004c47d0011 0x11f44a9440588fa 0xc4e23e8312895b)) (q (w 0xe12259c47d14a5 0x11f4519438588fa 0x12ee23e8ad6896b 0x1d7a25fc47d16d1) (w 0x11f42b644c388fa 0x133e23e8822898f 0x1faa07ac47d01e9 0x11f41db44d788fa)))) (q (q (q (w 0x136623e8b72876f 0x242a1efc47d07bd 0x11f40f644e188fa 0x139623e8a0283db) (w 0x2ada013c47d004d 0x11f412944e788fa 0xef623e83bc84a7 0xe02176c47d05d9)) (q (w 0x11f4207438188fa 0x3c623e80f0881f 0x2da00ac47d0029 0x11f45a240b788fa) (w 0x11c623e847089d3 0xf2201fc47d007d 0x12ec5e143c98192 0x1c6a23ec1910542))) (q (q (w 0x3012275c71d0ad6 0xec447444ed8bc2 0x13de578833889df 0xe3416a82670231) (w 0x10c13542678bc2 0xbac078831284d7 0xec41bb826b0602 0x71409a84fd0af6)) (q (w 0xb56003828b04d2 0xcfc235826b06ed 0x155c17a833d12b6 0x43c25b81f3006e) (w 0x71409a84fd05aa 0xa2c0d8800704d2 0x4d44af81b283e7 0x6cc1ef81f309fa)))))) (q (q (q (q (q (w 0x6ce0f9813509fa 0x6cc09a83b10299 0x139c12e41b391d2 0xd0417a893d04fe) (w 0x2ba0f9c13509fa 0x7cc12e88e1016e 0xcdc00583770772 0xbfc18c831d0606)) (q (w 0xd041de839505ea 0x2de0d9813509fa 0x113401b8085075d 0x7ce09a80b70572) (w 0xa40bd833506a5 0x13cc0c58aaf0992 0x239a014c13509fa 0x6bc0d6802910aa))) (q (q (w 0xd041de8395007a 0xadc17581b309fa 0x6b60f98135016e 0x215423f83870615) (w 0xd041de803d0f7a 0xadc17581b309fa 0x6b400a8135016e 0xa0c057401583e6)) (q (w 0xec41f58aaf0992 0x5427980290316 0xd041de8395007a 0xae417581b309fa) (w 0x6b40f98135016e 0x84c0c58a7a802b 0xd9442a84f315c2 0x540058217066e)))) (q (q (q (w 0xd041de8395007a 0xae417581b309fa 0x7cc09a80b7056e 0xa61c48840802b) (w 0xbd2057c3db14f9 0xd4a05bc2ff0662 0x2ec12e88d70aae 0x2be0d98135015e)) (q (w 0x235c2358043076d 0x4d427e81bd11c2 0x76c0c440bb815e 0x120453e83450612) (w 0x11a417480bb04ba 0x13f401480b71206 0xb8c02781b3026a 0xd6c2354029802a))) (q (q (w 0xc8415b89030892 0x13f4171802905de 0xd4a014c1b3026a 0xbac23583b101e2) (w 0x134c17780df10aa 0xc8415b80150052 0xc2bd404f826a 0x11aa027c4fd009e)) (q (w 0x2ec12e8a7d0762 0xbd41a48347015e 0x2be02780290366 0x6fc106814d1295) (w 0xc7418180df096a 0x4d427e82e9127a 0x5401484d30366 0x20740574015809e))))) (q (q (q (q (w 0x235a00ac4fd002a 0x111c13140298966 0x13602682de809f 0x1f9a057c1930011) (w 0x2de08080ff15f2 0x27ca05dc3b108a5 0x22b45a780bd163a 0x73404a828d04b2)) (q (w 0x1cc0d285c3038e 0x27b405b80090042 0x42408582c3058a 0x2600780fd1692) (w 0x2de33b88f50e3d 0x1c609e829100e1 0x7940ee84bb02f9 0x86411a82dc81bf))) (q (q (w 0x3c60cd86270416 0x33e06a80cf0fd1 0x170c426858509ad 0x6d207fc50103c2) (w 0x7240c581f10426 0x37c4e6405780ae 0xa1c409847b0526 0x2bc0a682a71786)) (q (w 0x6341d889bf00f2 0x36435740798316 0x1c1c39088ad00f2 0x3c00b89bf04ea) (w 0x2e1c20f40799692 0x89c30683a90c3a 0x112c17d873f153a 0xec439886af170a)))) (q (q (q (w 0x18141ee867a81bf 0xfcc39882fb07aa 0x184033804a8203 0x22b44b9827d161a) (w 0x18144cf838d0baa 0x13ac3fd83d501d6 0x2c3401c804a8213 0x175446f897304fa)) (q (w 0xb4a025c4eb071a 0x93c28680ad06d2 0x11d438385f9092e 0x10d420f8bcb0bca) (w 0xea434c837f169e 0x115c22e844308b2 0x181430b862507a6 0x42417c82fd0096))) (q (q (w 0x2de408088770e7e 0xec4398874101be 0xfcc3a781991692 0x1e437a81c50aca) (w 0x542056c4eb0382 0x15e43a280ad14ca 0x15845a4850b0316 0x104a056c1c1038a)) (q (w 0xdc0568015064a 0x7140e085650ac2 0x106a056cb490762 0x114409b41098972) (w 0x27cc11f865f00b6 0x3240e982190fe6 0x104c41d867b0652 0x1d142858731115a))))))))) (q (q (q (q (q (q (q (q (w 0x197a02dc73f0dea 0x8bc11887070112 0x1cfc02d81e10422 0x16e3a783b10af2) (w 0x21dc357841d0201 0x16a044c6f50896 0x1e42b08089006e 0x2b408487450762)) (q (w 0x20ec4f0405b9692 0x228445680898dea 0x1c1c37a867b0192 0x1592080c2ab054e) (w 0x2b4084810100b6 0x16e1d887311692 0xe34025806712e5 0x1abc34c84570c2e))) (q (q (w 0x1c1c32f89c102ce 0x3241fb8089130a 0xec4398873f0cf6 0x12e456883b0dea) (w 0x12645bc87910231 0x112c43b86af00d6 0x8ec456874f0096 0x16c37a84af0396)) (q (w 0x4243a2810100f2 0xec43988b49015a 0xc25682768097 0x148a02dc4bd0af2) (w 0x174c10c87db120e 0xc7c064827b0fe6 0x1c1c2bc86f51076 0x25ba03cc67b07ee)))) (q (q (q (w 0x62c03c82a706ae 0x129c25e83b10e62 0x1b942bc804b0e92 0x253c1b0894280f3) (w 0x4d413481bf11c2 0x12f41d885790836 0x1e603c873e8113 0x1d2403c805b1691)) (q (w 0x2245a440798096 0x1e6025874900f2 0x117430b85e10dd1 0x1cfc33d831f07ee) (w 0x3cc37a83710006 0x1c1c03c823310ea 0x15e40258749094e 0x1aba025c3b10e62))) (q (q (w 0x275c09e873f0896 0x1cfa03cc7070cf6 0x197c35b81550896 0x1e415582dd047e) (w 0x12e02581310cf6 0xc6c1fa82c1029d 0x15e4077841308a2 0x1a1a044c00f1222)) (q (w 0x22422580ad8582 0x6fc0e58561006e 0x21b416e823f17f6 0xec409882ab17ca) (w 0x196409d86a88113 0x27b2018c0310cea 0x112c077c9f1027a 0x242080c85b01e7))))) (q (q (q (q (w 0x27404f802300a2 0x3d444484c10656 0x223c2398037087a 0x8e22480030896) (w 0x14604481010095 0x12c0e1815713e1 0x146044805110b6 0x5ca044c1270759)) (q (w 0x12aa048c0bd0512 0x15e415381a70c9e 0x6fc5e1409d8972 0x8c4456409f838e) (w 0x27c2b58ae3020e 0x72c048856507e6 0x12c10c81bf038e 0x541d8844900a2))) (q (q (w 0x8a048c44b1692 0x2d3c1ac81690562 0xf5c23b83f30842 0x169c2ff87df07aa) (w 0x16c0b88a010b4a 0x1cf43978aab018a 0x15ac42d89ed1042 0xec422480510096)) (q (w 0x112c01a8b49002a 0xa9438040238122 0x15ac4108b4f1402 0x118c128823a80b7) (w 0xaac0c5822f17f6 0x167c02d88768123 0x23cc4888091115a 0x54011800f0556)))) (q (q (q (w 0xec42bc80031692 0x15e425340238096 0x27e160816e8123 0x15ac2198aab11f5) (w 0x11440ae83f51452 0x3c1d88911013e 0xd8c01540f58402 0x8540bf84dd00ea)) (q (w 0x25fc05d8771056a 0xb7400783b10bc6 0x26145a7402b8af2 0x5cc206845107ea) (w 0x12bc0e8802b01ea 0xf2c2b0896d0196 0x2444028804b0786 0x3c1f982ab05ba))) (q (q (w 0x25940c584f3077a 0xec401180910402 0x15ac02d872e8057 0x3c22885e300b7) (w 0x2f2c02b818e80eb 0x1403a817301ea 0xca40e981bb12ba 0xef40158413064e)) (q (w 0x12c2bc83f312ca 0x8c048800f1222 0xaac16e82010762 0x216c2d5875c800b) (w 0x15e4f6802b8ad6 0x10cc46941018bc6 0x57411183f5091e 0x27c24f849508a2)))))) (q (q (q (q (q (w 0x144025810101ea 0x80400789110556 0x27e1d880230122 0x12bc04f807502e5) (w 0xb74002898f0aca 0x3c48882ab0096 0x15a002c3b10122 0x8fc084805b08a2)) (q (w 0x24440258005037e 0xec40118091001e 0x48c03d80ba800b 0x22b45fd85c30582) (w 0x165a48023000a 0x216c38080c90285 0x12c45088ad0ad6 0xef4002891100a2))) (q (q (w 0x15e1d8802312ca 0x216c02089890e01 0x2854456805b8ad6 0xef402b851f09a2) (w 0x25940258579021e 0xa341d889110046 0x156c0e381c1039e 0x1c5a02bcb490b9a)) (q (w 0x15ac3ae868b0dd2 0xa3400280230096 0x12a02bc0570bb2 0xef45a440758ad6) (w 0x1ee01183b112ca 0x2d3c1bc8b471401 0x1cbc555837b0a52 0x1db42d586bd08a2)))) (q (q (q (w 0x1a2c38b80c900f6 0x15c4dd80750eba 0x14402583b11222 0x15e1f980050046) (w 0x1d6113842108c9 0x12f44b7824b06ad 0x1cbc55580750eee 0x15e42d586bd08a2)) (q (w 0xfcc028804b0316 0x8c3ae8057054e 0xec439e876d0d16 0xe5c05f847a80a3) (w 0x139203ac14d137e 0x114402982850162 0x2745c781a70226 0xec4011896500a2))) (q (q (w 0x12c2b58057054e 0xa4c1d8807480a3 0xa9c1288bc280af 0x145a03ac0510316) (w 0x1ee2bc8277068e 0x70429481091555 0x15941b8838509e2 0x15e425e827700f6)) (q (w 0x223c01b818b0762 0xec42bc82770a2e 0x238203dc88f006e 0xde42948aab026a) (w 0x1144397807b0eee 0x1c045a4802b13da 0x15e43ae868b0e2e 0x14403a83b11222))))) (q (q (q (q (w 0x15ac0258023000a 0x28c1e840058096 0x1dec3458aab0097 0x10b421582e680a3) (w 0x4d41a2407b89d6 0x3400280510123 0x2d2416181411436 0x1cf43ae8157060a)) (q (w 0x1c227844b0d16 0x2e38080f90016 0x50a028c8e91691 0x9cc5a4805111ba) (w 0x1cf40648157059a 0x16c3fa8aa8813b 0x27e139874f1556 0x4d439e82af06ed))) (q (q (w 0x2c5a940b19692 0xf1c05880b5042a 0x2d24228809f026a 0x115439e802b0d7a) (w 0x55c16682730e9e 0x2aaa005c09d0522 0x2aa44748b491186 0x52c22c860d0ffa)) (q (w 0x2d241608a430d46 0x1dec4a08344813b 0x7741a082f48163 0x252c0068037096e) (w 0x4d42bc8005021e 0x174c17b83ec801b 0x343bd80b117b6 0x2d241828135078e)))) (q (q (q (w 0x15e410080c904e6 0x2c38b809d08a2 0x1cf401586bd1742 0x26da006c74f08aa) (w 0x7541268475017e 0x1884078827d108e 0x181430085910baa 0x10404f8aa9051a)) (q (w 0x1cbc006876d1556 0x2c38b809d08a2 0xac35e8b491742 0x324139874f08aa) (w 0x1bb43ae800b8e7a 0x1437084db0086 0x2d2418283c70162 0x222006c73d0192))) (q (q (w 0x126c0cc85e70106 0x2aac55486010c42 0x1af4456845100fa 0x1d3c39e85ab0016) (w 0xde3b682731692 0x1c5c148813d04cd 0x126c35181990582 0x18041c686210ae6)) (q (w 0x1f62bc874f0c0a 0x6a4116822b116d 0x1dec1af80050dc2 0xf441d484230842) (w 0xc143a7807d07ae 0x1db406482731692 0xe34214407d9556 0x864312871705ba))))))) (q (q (q (q (q (q (w 0x1ac4238071051a 0x1bb4020805b0f0a 0x112435e872f00fa 0x11d401b875d0896) (w 0x324139874f001a 0x1bb2038c76d0e7a 0x1af4397807d108e 0x174422584490c42)) (q (w 0xdc3b680710eba 0x1cf45a48475026a 0xd9c0fc40378762 0x26ac26d83b70b86) (w 0x1c61d883c70af2 0x2aac47f842307ad 0x112400a86bd0e5e 0x1bb4005875d0896))) (q (q (w 0x174c2c7860300e2 0x1cf40648037001a 0x2e5a4874f0762 0x46c1ac84210749) (w 0x2264204400d80d6 0x1c5c5a78bb7006f 0x52c0a481470eba 0x2d3a038c6a30fc2)) (q (w 0x4ac0a980cf00da 0xb0407e87170252 0x98c5a7407d8262 0x20e09f813b0eba) (w 0x1bc038807d0d7a 0x86416787168113 0x7843bb821109c2 0x6644568ab30a02)))) (q (q (q (w 0x18f41e4805b0aaa 0x18143fe85e10baa 0x1cf455583fb07a2 0x1d3c5a4800b0112) (w 0x4c43bd829704e6 0x1af404187e080b7 0x1c5c1788b4e8107 0x1c40a481470882)) (q (w 0x224041807d0d46 0x8a452740718262 0x16c15e88dd0dc2 0x51c5a78027057e) (w 0x1c409882c10d46 0x9e5a480150016 0x2d3c12987b300b5 0x1c5c0a481530d46))) (q (q (w 0x2d240988015004e 0x55c0d040278016 0x9e013875d0296 0x1af43f0813d0fb1) (w 0x3ec3f44027804e 0x2d22017c569005e 0xb5c140405b802a 0x22623e80ae80fb)) (q (w 0x1741078069098d 0x1a60028451026a 0xec416182c5076d 0x16407580fe813b) (w 0x217204fc97311be 0x2be0f284fd026a 0x127c3db812108b1 0x66c1e440b18eae))))) (q (q (q (q (w 0x3c60f3857a816b 0xcea07ac4eb0b0d 0x13ac2bf40f989d6 0x406275820281ff) (w 0x902083c4eb07f9 0x241da410989d6 0xd622580348217 0x103a087c06f1449)) (q (w 0x4fc233411389d2 0x1a618280688237 0x81a090c4fb046d 0x26ba091c21f00be) (w 0xc3412d82a10c6e 0x4de15386e0824f 0x4ee00787e30e2d 0x128440880350af5))) (q (q (w 0x109412c800f0362 0x18745598496827f 0xb4449185d90eee 0xa34007871703ea) (w 0x1db419c847b08ea 0x54613686e08287 0xce409d813f0286 0x4fe12c81c10332)) (q (w 0x9640e0834302a1 0x2aac05e800c8287 0x2ec39e874f027e 0x3643bb88dd0762) (w 0x1c5c4df80170e5e 0xce45a48135001e 0x3ac04b400d8222 0x14040f0899f09ee)))) (q (q (q (w 0x3c088800d115a 0x365a4828d137e 0x1af405f87cd0285 0x26fc19c8b49001a) (w 0x1d74219845a801b 0x26404a837102c6 0x87c02f881a812b 0x740cc80950cd6)) (q (w 0x1cbc1878259115a 0x1fa4029802101a6 0x1c5c4df80bf0206 0x7608583b5001e) (w 0xec4187859307b1 0x225408b873d00b2 0x16843ed801d0d7a 0xb4401e85d90bbe))) (q (q (w 0xed40fe81f501d6 0x7ec007871703ba 0x45c0298bce803b 0x176405e85a110de) (w 0xc4414682d11292 0x22b40078717137e 0x14c01e8b4880a7 0x7bc0fe8b5301d6)) (q (w 0x26fc0c8818b058a 0xd405d403d801e 0xb0c1cd808f0af6 0xa1c0d386e104e2) (w 0x14e4df800f1786 0x23e006826d026d 0x285c035836b0e5d 0x42c0ea878d0b3a)))))) (q (q (q (q (q (w 0x71444882cb0cd6 0x6dc45f80bd031a 0x1cc14380530332 0x26fc01e808f1786) (w 0x22b4088800f0e2e 0xb4c10c83c0807b 0x45402285a10bb2 0xed412b80eb0fd2)) (q (w 0x1cc14380bd07f2 0xf40078717137e 0x1a2c00e8b48807b 0x3415082a70dc2) (w 0xf601e8045851a 0x14e397845107b1 0x10cc20b89010ef5 0x49404e8a1b0d16))) (q (q (w 0x2f0c1438057034e 0x5340078717137e 0x23e225875d0762 0x40c0928b8904b1) (w 0x1a2c50d801d020a 0x23c146800d15e6 0x1af44df83b1029a 0x75c2bd400d807a)) (q (w 0x285c335802f16a6 0x77c456878d16d6 0x1fa408282bb03aa 0xa4c5e180730332) (w 0x1af4029800d008a 0x3c38b89bf007a 0x23c40687e8801b 0x4c44df829300e6)))) (q (q (q (w 0x76006813b0d7a 0x1a2c4d981570eb9 0x9b416c804716a6 0x1c5c4df82bb084a) (w 0x3409d86bd001e 0x1234351401d803a 0x4ec35e801d01fa 0x360078717001a)) (q (w 0x9bc1758a510195 0x9240e381ed099e 0xe2a00ec003001e 0x148451f80310ad6) (w 0x7742688089003a 0x53401a810b03aa 0x2d240068bc3137e 0x2f400d8025003e))) (q (q (w 0x112c2bc8007001e 0x16c10084470006 0x109400480348007 0x179a001c003001e) (w 0x22b40d58b490042 0x4c07f40038006 0x2601c80e90142 0x2092009cacf0119)) (q (w 0xd1200dc2fb07ee 0x15ac02a401d948a 0x216c0a583b100e2 0xb1c1d881e2803f) (w 0x28ac43d86d0804b 0x198424483b113b2 0x4c4160869b028e 0x1b3a00fc01f10b6))))) (q (q (q (q (w 0x4c424489d915f2 0x1da200fc01f178e 0x51c351402f8336 0x15ac23c403d8cd6) (w 0x216c00f82c1007a 0xf60378404803f 0x11627e81351295 0xde1d8803708d9)) (q (w 0x27b4099848b0105 0x7c42d83b10582 0x3f408689f2803f 0xec4244812902b2) (w 0x14e06a801f0262 0x1c630a804f0061 0x7c5888053003e 0x1c4588405380a6))) (q (q (w 0x52433f4071803e 0x1ce0c48187030a 0x1822041c01f0731 0x22b44ec83e504be) (w 0x2f4095805907c6 0xec409480d7137a 0x27cc0a980710262 0x1954024804710b6)) (q (w 0xec408282e10256 0xf8c4568131003e 0x7dc362404780e2 0x7c098807113b2) (w 0x13c086404980a6 0x4c403889d90d8a 0x11c0248053003e 0x277201ec131007a)))) (q (q (q (w 0x1b140af87b30022 0x1c44ec803d00fe 0x434029801f0262 0x7c01e807f0d8a) (w 0x4c403889d900a6 0xe0a01ec0830023 0x216c0ac802502ae 0x7c0388011007a)) (q (w 0x27645be40118262 0x16cc06a815b019e 0x19f200fc3b101f6 0x965af83b11742) (w 0xfdc1d88bc10e61 0x158a012c9f7004a 0x9201ec26d04e2 0xfec57240478156))) (q (q (w 0x27401a4047808e 0x13e1d889108093 0xd41db88111435 0xc18689bf029a) (w 0xe01183b1001e 0x15ac029c00b0e01 0x2ec203fc00300e3 0x4a041c121007a)) (q (w 0xcb41d484030086 0x15e40358195078a 0x197a009c04f05f6 0x1d243ef822b08ee) (w 0x20c2d383cf076e 0x22b404f81e1007a 0x2d2402d88210026 0x31403f86f50e42)))))))) (q (q (q (q (q (q (w 0x13c22483b10af2 0x109a009c0030046 0x66c423827d049a 0x11c00989ec80ff) (w 0xc14012844b07e6 0xb241db401390b6 0xec403c86990776 0x94011801307e6)) (q (w 0xc0998071060a 0xfcc0128305008e 0x9422589ed0026 0x2d8c456400390b6) (w 0x9603e82b28027 0x9200bc0170175 0x4d43e680570f52 0x26fc0078b49017e))) (q (q (w 0x9600b83b1029a 0x11e14e85751201 0x5340ec82c3159d 0xe8c456807716ce) (w 0xe640ac83b10af2 0x271a03bc00f1622 0x1ea03ec579026a 0x121c2a98265062a)) (q (w 0x39c07484591276 0x1ff42cd860d0c7a 0x32455488a30c0a 0x11c00583fe80f7) (w 0xec448880030346 0x11c380400b804a 0x249420c89008107 0x244402380830146)))) (q (q (q (w 0x1d12041c0030762 0x2aa41cf82f700fa 0x1c8437a80c90146 0x114457280470106) (w 0x244418280030016 0x2d24012899d0762 0x24454081408017 0x1f41e3830706c6)) (q (w 0x2112041c579026a 0x1e541d480cb0a76 0x21c2d285fd0282 0xb4176809f00b2) (w 0x22016c3b11222 0x163c3ed85e906da 0x2d460085d30b32 0x18a401688ad0082))) (q (q (w 0x1b34383874f0106 0xffc14b89ed0b56 0xc05d81730346 0x2c1d880251222) (w 0xbdc03e8aaa8013 0x1c04064829700f6 0xb61d889110ad6 0xbdc12688b11551)) (q (w 0x4d403e83c7068a 0x116203dc2970192 0x1ff430682c10872 0x1d3c03d8745073e) (w 0x1c8437a87070192 0xc140048451005a 0x94488800b15ca 0x265a483b10006))))) (q (q (q (q (w 0x30042d284930db1 0x1c8c22886b111be 0x108c03e875305f6 0x28c1e883d305ee) (w 0xa5c39f85110ad6 0x243ad86f70192 0x9448883050006 0x27c00940098762)) (q (w 0x15ac02a80788017 0x52c01289bd004e 0x1bd2004c9f70012 0x18c4f6401380e2) (w 0x4c00789f30896 0x4e00480ab15ca 0xbec00587f907a1 0x1c44f688210e42))) (q (q (w 0x32413984490896 0x2ac009801515ca 0x3bc03c40138012 0x242258013001e) (w 0xb60388078804b 0x1c44f6813300a9 0x4c012802d0896 0x2642d8b490012)) (q (w 0x8f45bb8adb12c5 0x4e00483b10a5e 0x49a00bc111002d 0x12400b40258762) (w 0x5e182800900ea 0xf413683c30031 0x2404983b106be 0x6416180348033)))) (q (q (q (w 0x10c416286988033 0x1cfc37a874f063e 0x13c001802b0e0e 0x5c00c83b1076e) (w 0x10c0048305000a 0xec40028019076e 0x27b400bc3050012 0x2402e8b488033)) (q (w 0x114257809a8057 0x240018069115a 0xf62b5800c806b 0x299c004404380e2) (w 0x185c2f0843a808b 0xc0228749153a 0x116225873f170a 0x1d245fe80351691))) (q (q (w 0x1cfc02282ad0026 0xac26380430e0e 0x2400280190896 0xeda009c305002e) (w 0x141d8802501ba 0x3dc1ba40258012 0x2ff414680df0bda 0x9402b89bf0e92)) (q (w 0x1d143a782fb1692 0x15e401e8731170a 0x5c4f980030762 0x27dc00c83050026) (w 0x1aba001c0190896 0x24a4554401980e2 0x1d1437a82fb0522 0x27cc029856b170a)))))) (q (q (q (w 0x4c00183b11222 0x6422589f7002e 0x2e0a001c0170006 0x5c001845114f2) (w 0x1dc0ab81c28007 0xc016800300f2 0xe001807901e6 0xeec15489610805)) (q (w 0x4e00180090762 0xec400bc2bf076d 0x2418280050026 0xaf400140058006) (w 0xc140028023002e 0x216c00483b10006 0x162db89728007 0x260cb80f50c35))) (q (w 0x2a52009c2a5169d 0xc47440178006 0x8e00188dc8033 0x116a012c3d10ce9) (w 0x15c373086e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1342130966025822227),(1,223),(2,26296202859673312393682958),(4,34458297014635613919461382),(5,708172730073229160141054795798),(6,1499260),(7,1581239),(8,1761313),(9,43525498934205904325107759),(10,15772475617),(11,1925295),(12,1925351),(13,255044967754003262176997089294),(14,1117025214779523250),(15,118208171581585),(16,12282093703),(17,1974507),(18,103370241671758487270981687),(19,68173412179993),(20,9187491979584224264337),(21,12987070831176561827872),(23,72544035327700243075948583),(24,105563720646689),(25,69520835506133846053937167),(27,8302025743297773043857),(31,75263934238195073376559248),(32,126456051392551),(35,37783396411920546149957657),(37,307045703955067151167474892825),(38,4868332964280764831696666483081263),(40,1892574),(45,1892577),(55,14832820430),(57,5387070839943407607837),(63,7261870192064704909931283600498710),(64,279803768576604373966018437152),(66,16376414391),(69,279805883901640785041268457489),(80,708186330525489717430808944659),(82,8855364983772758269967),(83,1116998271308333089),(84,1035883995227152407),(86,106113476460577),(87,131957167808651),(88,12987588814961758142576),(89,75264487699076176057335889),(90,93696215596118192817561625),(91,86446092236693942233718810),(92,8265069173412978876431),(95,129204562944139),(102,195611453197918226425913270297),(104,69521425950597086451187859),(112,117659959222411),(113,5030631862445306370962464950312992),(114,8855473096552094556231),(118,8855365002463449587776),(120,14899667091),(124,37480722275694266527842348),(125,999886538987937931),(127,27202085446041802861789190),(128,4206091864025759563782),(131,15052993577442018426905),(132,1010265462141132823407404638240),(133,12282314909),(135,121510196527250),(137,9187564039927510597789),(141,29319661219454987001913369),(142,123155906789409),(143,9187559539076595622088),(145,11142189240628413808657),(154,15772475619),(156,569507428365324317504663977998),(162,2454367173192523396179511424000022),(166,15168356535),(167,85771571437601),(172,123158188392481),(185,117659959279639),(186,1342132619454013450),(189,91819019944070),(192,124804368777350),(193,14647165183078376472610),(206,16443531475),(207,299615645461932311582196629529),(220,6510092321),(235,16175194293),(237,14430134419),(255,569514685093617980292298227846),(274,911198830801286066893874798640),(289,1116979573369020446),(290,72544330885527007301042348),(291,34155069282436736744677398),(296,1121515066820493479),(297,9187491980680044454033),(298,15168323767),(300,12282282134),(316,8302034753247350628509),(333,69521425955105635693109454),(335,100061598179351),(337,12214067223),(338,34155954825249060334985233),(340,136904768495797),(348,15168348338),(365,67103352950441142543343774),(370,106394622792125094088638496),(377,1035946125620854931),(386,115),(392,1035929081647317160),(401,16711958709),(407,13577312604387052888081),(409,255042247670909129261354000398),(422,1116979574979878942),(423,614090803521236674385374011439),(424,1080963973643771961),(425,8671014676764995207368),(430,927847086958428193),(439,279803768724034196522601160718),(448,75263934305763911932313745),(454,3547423),(457,72846562295392469431746720),(458,129208120066218),(460,123158188490785),(462,9187559539076864073941),(467,118209782210699),(469,127243907094936548807204902),(471,1121525513992978611),(473,1053937980652208262),(474,12282314906),(475,117659825176744),(477,136903694753973),(484,11437526309087280939033),(486,255039526444008785631066185750),(488,12618117929805699014681),(492,14899667022),(496,23878683266345928245895190),(499,136354609963186),(504,69521167673662054769836182),(506,4868347825001918953402195382108247),(515,2676402517830830543467554402369686920184979478),(520,1008906378532282391),(522,74961702850856957110714528),(526,3691241495),(530,12282183830),(535,2535581007247682051848164851703840),(536,4612122915974116999197),(537,15033663581),(543,13356163207),(559,91277921235013572783104045),(560,9187491976834841059487),(568,1013431976445845649),(580,968361891486376071),(583,1008923978100318286),(584,87421577379868),(588,108202698242195238399959087),(590,1544801199621603384),(593,12987516713378261499920),(594,132506252378321),(596,75264635363109005894017224),(601,123709286916241),(607,6641602578040927518875),(609,98967590625448),(610,1080992019110232232),(618,14508844018487257410486286),(620,810742502202261660),(630,1950120765420929071),(631,15772475607),(647,8191327264457341853834),(648,15705309280),(670,12986944724889504055321),(702,927820694115704847),(704,11031603344631304355874),(705,282280554021248159845097685010),(708,15089887040847405711394),(709,3449143),(710,34155991687204313848217632),(712,3547439),(714,91282754745880577390796838),(715,3449113),(718,14206428078128464511811598),(720,3383583),(725,436899197472727065),(735,3481903),(746,3547447),(765,69521425806464304645660819),(767,3449175),(769,3514711),(775,8486326530506415587471),(778,105563720744993),(782,3383655),(783,3449191),(787,11142297321521979711530),(799,36573843403009611417452576),(803,963870385950048399),(813,8855364976073895190575),(835,86871888756769),(839,8486430102296889712670),(847,927847638191374414),(850,1053940181017772170),(880,98967590600828),(889,1117010367546597430),(904,6309079233575879180302),(916,15705161806),(931,128649974784093),(936,8302003207705168330897),(951,16108044400),(963,9150621011627119288416),(964,1117019166458298457),(965,8486047271590759768153),(969,19647110820264355939139598),(973,3383599),(975,299615645461932311582263738393),(978,279803768576604364068803043350),(979,4464580488031405129753),(986,11806425149669892284448),(998,1022417731398590602),(1005,3514721),(1017,19647073926779507122053142),(1018,2810167),(1019,136352328237113),(1029,85771571175457),(1039,3383631),(1040,1884262),(1045,14508844000472858901004302),(1049,3481969),(1063,11142342363015744405542),(1067,557140120736047996191108112524),(1068,1035914782559445025),(1069,24),(1071,34154552728566677006180377),(1072,13577366650333239574576),(1076,86441110935733452277014553),(1088,279803768724178326555627741209),(1090,1013431975439237276),(1094,1053937981860438159),(1105,29319698144468883111936022),(1110,1425454),(1113,13577312604388730871887),(1120,1013416031379914897),(1121,15772401871),(1131,1121520017039089872),(1158,1076448282543308939),(1160,1753174),(1161,96718234826095207838384153),(1166,157784281120800),(1174,15772426447),(1208,1121530462131069129),(1209,10551929453568162258958),(1219,8191178615430451511443),(1242,71939757254711858492162186),(1245,12214558774),(1246,1490998),(1247,1499315),(1248,869295894964723857),(1265,8486511180284925698087),(1270,1294366),(1271,927828394320977935),(1273,1572928),(1274,15033409632),(1275,1835104),(1276,1687630),(1280,1966192),(1282,12885925952),(1285,7600923336362504347663),(1292,864778550032515136),(1295,8486466157489234174016),(1308,1035942827086372998),(1313,10469777501),(1314,16175194339),(1328,12987016787981905813536),(1332,819741997962567710),(1343,255041945181199821217651351566),(1349,136354475982937),(1357,7600878300365559554063),(1360,114912791191690),(1364,12618009843414642122777),(1368,7121168378859754864656),(1369,1117019159747502185),(1394,2031736),(1397,13208413754460270772262),(1408,8486430115490425069607),(1411,38219483530618670629929661365341126678),(1416,123158188507169),(1417,26296534901072137126412313),(1421,23878056036510077672480790),(1444,234),(1446,136347495702621),(1447,1179664),(1454,8191178615430451437703),(1457,10551893420373096783894),(1458,86441406191725022686732313),(1464,279803768724178326555694850080),(1470,80273610948733),(1471,86871888846983),(1476,8634098644228005576842),(1492,34154552733070276633559054),(1498,1916952),(1505,12349530278),(1514,85767947296801),(1521,67705232969259177191153689),(1522,1121528811319795872),(1523,1085466478122246234),(1537,8855364983771751915550),(1540,1121502421430042769)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0xa642c481070211 0x5c456402b8056 0x120c24288b2802f 0xd6001857a805b) (w 0xfbc1f481db01b5 0xc028403d8006 0xfc0b582528087 0x5e4004403f8006)) (q (w 0x9ec13081008013 0xe40cd806704fa 0xe342ea81150232 0x1d3457587488073) (w 0x175405a40458e8a 0x1fd41e840498c0a 0xc235404f816a 0x14e001846e80a3))) (q (q (w 0x4ba02ac0030259 0xc09440578006 0x18e001812a80bb 0x230a034c003130d) (w 0xc28740718006 0x1de001888480eb 0x215a03cc0030829 0xc07d407b8006)) (q (w 0x20e0018b5c80fb 0xb6a043c0030bf5 0xc06840898006 0x23e00183d8811b) (w 0x94a048c00304f1 0xc14d40938006 0x25e0018380812b 0x44a04cc0030725)))) (q (q (q (w 0xc238409b8006 0xe00180f0813b 0x1ea045c2230115 0xaa41a583b70472) (w 0x47c26284b3088a 0x25c604807700de 0x804284407b8126 0x27e1008310812f)) (q (w 0x21a051c2011119 0x80435240878402 0x2d610083b28157 0x23205dc2010c1d) (w 0x8041fa408d8402 0x32e0088910818b 0x4c402e864700c5 0x287c012405d8022))) (q (q (w 0xf441fd849c804b 0x5a404940cf85f6 0x34e4da839481a3 0x17c1be84cd06a9) (w 0x38a06ac123065e 0x1bc01440d98102 0x1f45f14029873a 0x4c40ac885b0106)) (q (w 0x5e00b8b4880fb 0x12a203ec07d0731 0x9438a40db92e2 0xfe01f8686804b) (w 0x3760f5858102e9 0xf5a06fcc090d3d 0x46c33a407f80fe 0xaf406f40e781da))))) (q (q (q (q (w 0x87401582d081bf 0xae2ec860d0436 0x15a04ec3f30139 0x228a036c06d01c2) (w 0x1f44f940e187ee 0x1fa034c13100d2 0x584244407d85f6 0x12440398a1880ff)) (q (w 0xf32039c103020a 0x1bbc381870f0186 0x28e401e40e98d52 0x2c0442f405180a2) (w 0x3a433a40ed90d2 0x2f4075842481d3 0x23c00b8b63022e 0x3ae047801700d6))) (q (q (w 0x39e38480e70e05 0x2dc050843101fd 0x19dc247872f0b56 0x2e42d085970d8e) (w 0x176c030806700d6 0x8843da87930bb2 0xaa030c1731222 0x1bf44b987930b42)) (q (w 0x1a143b086d70eee 0x18405287570e56 0x5a015c1731222 0xa443784061848e) (w 0x1841a840678cee 0x5c073802b00ce 0x13bc0b9891113da 0xae00a80231622)))) (q (q (q (w 0x1bc2030c06b0271 0x1684030867701da 0x3a44f687b50bb2 0x280458880170056) (w 0x5c0208b1a80c3 0xa7c14889ba8143 0x5c11080a110b6 0x27cc53480671402)) (q (w 0x8c588802b00c2 0x16e4000858280c3 0x7a42c5818304fa 0x66c58385a50b3a) (w 0xa5420e828f10d2 0x19d4505870f01d2 0x1b0c38586ef0e06 0x600b83050d52))) (q (q (w 0x27e400b82a307c1 0x27b4265802b0002 0x26f4148885a80cf 0x132c015800100ce) (w 0x1c3c02480248003 0x2741ea40258cea 0xbec13d85d30c06 0x29c01288590336)) (q (w 0xd740b980930fee 0x32c30a89bd0062 0x18400081310022 0x32000c0170056) (w 0x3aa012c001140a 0x754085402b923a 0x62c0cc82cb0416 0x5c04f8bc3031a)))))) (q (q (q (q (q (w 0x124146802a8093 0x1ac07585a70b7e 0x27b400c8017011e 0x4588802b804a) (w 0x601580008093 0x190a015c13d10b5 0xd34258855509da 0x216401586b90486)) (q (w 0xc404980a7004a 0x409880cb0c2a 0x5c00c80490046 0x235c00e40019692) (w 0x95415c810f094a 0xd40018a4503ae 0x1c05a4003937e 0x56407e806d00ba))) (q (q (w 0x26f2003c0170732 0x76020885b0fe6 0x961108011017a 0x15c15d80590e21) (w 0x22044de402b802e 0x3f4219885b13ee 0xfc41d7802a8063 0x27cc50082210022)) (q (w 0xc400084ef002e 0x28044f98017004a 0x964fc800109de 0x130c17484b906a5) (w 0xc8c27e81dd048a 0x4d405780d3026a 0x88400e402b89fa 0x27dc4f981b9002e)))) (q (q (q (w 0x26f453f80a8803b 0x15c02c841106f2 0x5c110801d017a 0x7650089f30002) (w 0x126391848f0099 0x12400e80311401 0x401289110056 0x1bfa00ec01713e6)) (q (w 0xc5c3c580f908be 0x8942c68789077e 0x88417283790102 0x177441985d90f36) (w 0x963da85df0fb6 0x1d4c3ad87870755 0xae00b86f713c6 0xb94071879f1699))) (q (q (w 0x64015882110b6 0x1ed42ed85df0fb6 0x5c4f980111402 0x1dd2015c01d0fee) (w 0x1bf434280e50096 0xd3c18280e3004a 0x11c3ba4025802e 0x6e401280d90d0a)) (q (w 0x24445458019069e 0x132c00e87f70056 0x128a00ec01713e6 0x20cc3ed801f01aa) (w 0x1d1c521879b103e 0x2dc42ec85dd0bbe 0x7e1bc80110f6a 0x19ea012c2911379))))) (q (q (q (q (w 0x943458683085e 0x28040088017003e 0x44f9801d0a22 0x1c0200fc01d0e52) (w 0xa4441986fb10c2 0xfdc29e80810c22 0x1ca45da83790442 0x2444003876f0a22)) (q (w 0x5c4f98001003e 0x8c5a44007803a 0xcc1034007800e 0x2a8426f81d5109e) (w 0x67428980bf09c6 0x2543cd8833075e 0x2cc2ec85dd01b6 0x1bc489822111ae))) (q (q (w 0x216c2058a010052 0x1c011801913e6 0x2c4a00ec001002e 0x2804020885b0442) (w 0x644f9801d1222 0x1a6200ec0170046 0x54c2b58b4f01a2 0x7442d80270292)) (q (w 0x764de800713e6 0x11424b856b1565 0x304063803b0012 0x20843f982051752) (w 0x17643cd861d0082 0x132c50082210f6a 0x8c1828017002a 0x1fdc00389f310b6)))) (q (q (q (w 0x12c40674009803a 0x20842b587210e9a 0x7e06580271402 0xae3fb802590b6) (w 0x2f5404c82c317cd 0x9c5a7856b0742 0x1c4f981530262 0xac27a885b0056)) (q (w 0x740038009002a 0x27d2003cb49137a 0x3f4146843316e2 0x35c5008425050e) (w 0x3404789bf002e 0x2c453089f48013 0x10cc16885df0fb6 0x109414380fd051a))) (q (q (w 0x24006808f137e 0x5600089f3000e 0x543e680bf1691 0x27cc0008009029a) (w 0x1a2004c007137e 0x4004839901fa 0x156c03a4009800e 0x2e2421f808507ce)) (q (w 0x964143810302f6 0x5c1d380d70156 0x291401a4015937e 0x8c00a801d829a) (w 0x2600380090002 0xa345d4856b0af9 0x96414387510332 0x5c06b8a01011a))))))) (q (q (q (q (q (q (w 0x15ac2ca4015937e 0xb440b185d90f36 0x2ec0cc828d00aa 0x5343e68259050e) (w 0x26fc05f8019002a 0x45a4800d002e 0x36004800713e6 0x2400380030039)) (q (w 0x1f3401080548007 0x64043814d0302 0x264df8017017e 0xed403181ef0145) (w 0x20c4054015802e 0x2400a80fd00e6 0xc00681310022 0x1c400089f3000e))) (q (q (w 0x7fc01e40019692 0x94415d84bf16fe 0xa340ea82c1057e 0x284066859d0432) (w 0x3c02089f900d6 0x41dd80170032 0xebc04440038186 0x40078003000f)) (q (w 0x27e43d289f68007 0x5c061800307e6 0x216c01189ed1402 0xe000800f137a) (w 0x1044fc814515c9 0x216c004c0170186 0x400780190006 0x1aec0cf86b0801b)))) (q (q (q (w 0x3433786ab0d6a 0xc0118a010032 0xe000800f137a 0x17fc1fb84071551) (w 0x1d4a006cb650b4a 0x17fc30f800d00fa 0x5c5b285a50b16 0x36488885b13f2)) (q (w 0x1a3c3588c0301c1 0x6c37b40158cde 0x2a6c37886730df2 0x5c0118015001a) (w 0x3c00181731222 0x1672001c0190002 0x26f420e84d5005e 0x2dfc15d81d513da))) (q (q (w 0xa4048805113de 0x3c205800700de 0x8c00180170032 0x244f640078002) (w 0x216c00389bd001e 0x1e00c8001001e 0x2084006c07d002d 0x16942c585ff0c3e)) (q (w 0x230200ac01716ca 0x1410c865b051a 0x5b406f401b9056 0x3c580801b13de) (w 0x17fc30f800c8037 0x542d286810b16 0xc00b801b0016 0x3c00381731222))))) (q (q (q (q (w 0x2e00080230032 0xa943288ab100f5 0x2c35586b50d72 0xc22a8019002e) (w 0x401180071222 0xe000800f137a 0x64000800f0012 0xf542a684988013)) (q (w 0xe400286050c4a 0x1a04035819b05f6 0x5c00486770d12 0x1c0b98911060a) (w 0xc00c8001001e 0x1ad402786ba800b 0x5c002866f0d1e 0xc00389110032))) (q (q (w 0x1be43798332800b 0x1a9c54d86f10ce6 0x1c4888003000a 0x400780170032) (w 0x1c45a440039692 0x27045a740038006 0x372002c2190446 0x144c104862700ca)) (q (w 0xa3414a828f000a 0x9f413d802d02ee 0x18442c885d51066 0x161bc8a610c2e) (w 0x1b82003c05f06dd 0x302448682bd16fa 0x2d3c0b082bf00fe 0x1405e82f3000e)))) (q (q (q (w 0x216c020843313ee 0x5c500882113f2 0x10c00182c1001e 0x8c01a84ff0996) (w 0x32400240078002 0x1042198a0113ee 0x244441089f910b6 0x132c27f8023000e)) (q (w 0xc160800f002e 0x2d240218001006a 0xa5c200863e800b 0x216c21989f70962) (w 0x8c500882115ca 0x1400c80010582 0x1c423040059692 0x27e40098a00800f))) (q (q (w 0x1c488807b1042 0x59400b80710046 0x22a003c0010032 0x14c2588b4f06e2) (w 0x27e45008ae5006e 0x8c410804100de 0x5940078017125a 0x27e2004c0010032)) (q (w 0x28041ea838f05f6 0xfec2e984b10c06 0x3241e487a700f2 0x216c020807715ca) (w 0x1c00489111042 0xb0400780170032 0x2d24003c00102ca 0xeda001c003000a)))))) (q (q (q (w 0xc4de40059812 0x472001c001001e 0x2600080030582 0x24b4011807b0159) (w 0x2400181310032 0xafc002400b8002 0x16c0044005857a 0xafc04d84d8801b)) (q (w 0x415e800917ca 0xfa009c0030262 0x340098097000a 0x3c00b80350016) (w 0x2400180110262 0xaf4000400b8002 0xb741468024801b 0x13641c883a1047e))) (q (q (w 0x1dc15f8079001a 0x444de81310d0e 0x64005800f0006 0x416080010012) (w 0x53c06240099692 0x5c0118071000a 0xb0406580110262 0x64000800f0006)) (q (w 0x2b9414b801e800b 0xc03889bd10b6 0x1400c8001001e 0x3c4de80070046) (w 0x5a480090002 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h61 h76 h93 h94 h95 h97 h109 h123 h126 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u29 := (R u93 Z1447 93)
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546950 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1129,Z2242,Z3721⟩,⟨Z342,Z1375,(R u34 (R u18 Z2551 18) 34),(R Z3934 u76 76)⟩,⟨(R u93 Z652 93),Z1779,(R u127 Z2847 127),(R Z4049 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,Z3323,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1191,(R u61 Z2293 61),Z3789⟩,⟨(R u1 Z411 1),Z1424,Z2633,Z3959⟩,⟨Z757,(R u98 Z1836 98),(R Z2909 u128 128),(R Z4104 u109 109)⟩,⟨Z949,Z2057,Z3460,Z949⟩⟩,⟨⟨(R u65 Z225 65),Z1226,(R (R Z2378 u109 109) u126 126),Z3861⟩,⟨Z515,(R u94 (R u93 Z1529 93) 94),Z2693,Z3984⟩,⟨Z785,(R u98 Z1937 98),Z2994,(R Z4125 u109 109)⟩,⟨(R u82 Z998 82),(R u34 Z2137 34),Z3542,(R u82 Z998 82)⟩⟩,⟨⟨Z314,(R u18 Z1290 18),Z2466,Z3909⟩,⟨(R Z562 u76 76),(R u34 (R u1 Z1668 1) 34),(R Z2752 u125 125),(R Z4016 u126 126)⟩,⟨Z811,Z1989,(R (R Z3119 u123 123) u128 128),Z4145⟩,⟨(R u93 Z1064 93),Z2205,Z3619,(R u93 Z1064 93)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1154 u31 31) u55 55),Z2254,Z3735⟩,⟨Z348,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),(R Z3938 u76 76)⟩,⟨(R u94 Z700 94),Z1792,Z2855,Z4070⟩,⟨(R u82 Z903 82),Z2042,Z3328,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1210,Z2329,Z3823⟩,⟨(R u1 Z423 1),Z1433,(R Z2644 u123 123),Z3966⟩,⟨(R Z773 u95 95),(R u98 Z1840 98),(R u61 Z2919 61),Z4109⟩,⟨Z953,Z2064,Z3465,Z953⟩⟩,⟨⟨(R u65 Z233 65),Z1230,(R u127 Z2416 127),Z3875⟩,⟨Z522,(R u94 Z1540 94),Z2699,Z3994⟩,⟨Z789,(R u98 Z1948 98),(R Z3017 u126 126),(R Z4129 u109 109)⟩,⟨(R u82 Z1008 82),(R u98 Z2154 98),Z3560,(R u82 Z1008 82)⟩⟩,⟨⟨Z318,(R u94 (R u82 Z1319 82) 94),Z2479,Z3916⟩,⟨Z590,(R u98 Z1735 98),Z2778,Z4027⟩,⟨Z818,Z2006,(R u63 (R u61 Z3126 61) 63),Z4154⟩,⟨(R u18 Z1077 18),(R Z2217 u123 123),Z3639,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z1177 u95 95),Z2266,Z3761⟩,⟨Z352,Z1400,Z2594,Z3944⟩,⟨Z724,(R Z1798 u97 97),(R (R Z2881 u55 55) u64 64),Z4074⟩,⟨(R u82 Z910 82),Z2046,Z3339,(R u82 Z910 82)⟩⟩,⟨⟨Z186,Z1214,Z2333,Z3830⟩,⟨(R u65 Z446 65),(R Z1445 u76 76),Z2652,Z3972⟩,⟨Z777,Z1881,Z2958,(R Z4114 u109 109)⟩,⟨Z963,Z2089,Z3493,Z963⟩⟩,⟨⟨Z275,(R u93 Z1262 93),(R u127 Z2428 127),Z3897⟩,⟨Z554,(R (R (R Z1629 u30 30) u31 31) u64 64),Z2733,Z4000⟩,⟨Z793,Z1959,(R (R Z3093 u59 59) u64 64),Z4134⟩,⟨(R u82 Z1012 82),(R (R Z2191 u47 47) u59 59),Z3577,(R u82 Z1012 82)⟩⟩,⟨⟨Z331,(R u94 (R u82 Z1332 82) 94),(R Z2486 u128 128),(R Z3921 u76 76)⟩,⟨Z622,(R u98 Z1740 98),(R Z2804 u126 126),Z4038⟩,⟨(R Z826 u76 76),Z2011,(R u63 (R u61 Z3138 61) 63),Z4159⟩,⟨(R u82 Z1108 82),(R Z2222 u123 123),Z3683,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1182,(R u61 Z2282 61),Z3771⟩,⟨Z402,Z1406,(R (R Z2619 u55 55) u59 59),(R Z3951 u109 109)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1826 98),Z2897,Z4079⟩,⟨Z917,Z2053,Z3437,Z917⟩⟩,⟨⟨(R u1 Z205 1),Z1222,Z2345,Z3849⟩,⟨(R u65 Z452 65),(R u94 (R u93 Z1481 93) 94),Z2682,Z3977⟩,⟨Z781,(R u34 Z1911 34),(R (R Z2964 u123 123) u125 125),Z4120⟩,⟨Z967,(R (R Z2112 u97 97) u109 109),Z3521,Z967⟩⟩,⟨⟨Z300,(R u93 Z1274 93),(R (R Z2458 u47 47) u64 64),Z3903⟩,⟨Z558,(R u94 Z1644 94),(R Z2747 u125 125),Z4010⟩,⟨Z797,(R (R Z1984 u47 47) u55 55),Z3112,Z4138⟩,⟨(R u93 Z1051 93),Z2197,Z3614,(R u93 Z1051 93)⟩⟩,⟨⟨Z335,(R (R Z1364 u31 31) u59 59),Z2525,(R Z3929 u76 76)⟩,⟨Z645,Z1754,(R u127 Z2840 127),Z4044⟩,⟨(R u18 (R u1 Z840 1) 18),Z2019,(R u127 Z3260 127),(R Z4166 u126 126)⟩,⟨(R u82 Z1115 82),Z2231,Z3697,(R u82 Z1115 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1135,Z2249,Z3722⟩,⟨Z343,Z1381,(R u34 (R u18 Z2557 18) 34),(R Z3935 u76 76)⟩,⟨(R u93 Z656 93),Z1780,(R u127 Z2849 127),Z4067⟩,⟨(R u18 (R Z900 u2 2) 18),Z2039,Z3324,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1192,(R u61 Z2295 61),Z3791⟩,⟨(R u1 Z414 1),Z1425,Z2636,(R Z3960 u126 126)⟩,⟨Z759,(R u98 Z1837 98),(R Z2910 u128 128),Z4105⟩,⟨Z950,Z2058,Z3462,Z950⟩⟩,⟨⟨(R u65 Z227 65),Z1227,(R (R Z2379 u109 109) u126 126),Z3864⟩,⟨Z518,(R u94 (R u93 Z1532 93) 94),Z2695,Z3987⟩,⟨Z786,(R u98 Z1938 98),Z2995,(R Z4126 u109 109)⟩,⟨(R u82 Z999 82),(R u98 Z2145 98),Z3543,(R u82 Z999 82)⟩⟩,⟨⟨Z315,(R u18 Z1297 18),Z2468,Z3911⟩,⟨(R Z563 u76 76),(R u34 (R u1 Z1669 1) 34),Z2753,Z4019⟩,⟨Z812,Z1995,(R (R Z3120 u123 123) u128 128),Z4148⟩,⟨Z1065,Z2207,Z3620,Z1065⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1155 u31 31) u55 55),Z2255,Z3756⟩,⟨Z349,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),(R (R Z3939 u76 76) u126 126)⟩,⟨(R u94 Z705 94),(R Z1794 u97 97),Z2859,Z4071⟩,⟨(R u82 Z906 82),Z2043,Z3333,(R u82 Z906 82)⟩⟩,⟨⟨Z139,Z1211,Z2330,Z3826⟩,⟨(R u1 Z424 1),Z1438,(R Z2645 u123 123),Z3969⟩,⟨(R Z774 u95 95),Z1850,Z2946,Z4110⟩,⟨Z960,Z2065,Z3467,Z960⟩⟩,⟨⟨(R u65 Z237 65),Z1231,(R u127 Z2418 127),Z3881⟩,⟨Z531,(R (R u94 Z1552 94) u126 126),Z2700,Z3996⟩,⟨Z790,(R u98 Z1949 98),Z3071,(R Z4130 u109 109)⟩,⟨(R u82 Z1009 82),(R u98 Z2157 98),Z3561,(R u82 Z1009 82)⟩⟩,⟨⟨Z320,(R u82 Z1323 82),(R Z2482 u128 128),(R Z3917 u126 126)⟩,⟨Z618,(R u98 Z1736 98),Z2782,Z4030⟩,⟨Z819,Z2007,(R u63 (R u61 Z3127 61) 63),Z4156⟩,⟨(R u18 Z1083 18),(R Z2219 u123 123),Z3641,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z1179 u95 95),(R Z2271 u76 76),Z3762⟩,⟨Z353,Z1401,Z2604,Z3946⟩,⟨(R Z746 u47 47),(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),Z4075⟩,⟨(R u82 Z912 82),Z2047,Z3341,(R u82 Z912 82)⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1215,Z2339,Z3831⟩,⟨(R u65 Z447 65),(R Z1446 u76 76),Z2678,Z3974⟩,⟨Z778,Z1888,(R (R Z2959 u123 123) u125 125),Z4115⟩,⟨Z964,Z2093,Z3496,Z964⟩⟩,⟨⟨Z288,Z1265,(R Z2430 u109 109),Z3899⟩,⟨Z555,(R (R (R Z1630 u30 30) u31 31) u64 64),Z2736,Z4006⟩,⟨Z794,(R (R Z1979 u47 47) u55 55),(R (R Z3094 u59 59) u64 64),Z4135⟩,⟨Z1021,(R (R Z2193 u47 47) u59 59),Z3578,Z1021⟩⟩,⟨⟨Z332,Z1341,(R Z2487 u128 128),(R Z3923 u76 76)⟩,⟨Z631,(R u98 Z1742 98),(R Z2805 u126 126),Z4039⟩,⟨(R u18 (R u1 Z833 1) 18),Z2013,(R u61 Z3182 61),(R Z4161 u126 126)⟩,⟨(R u82 Z1109 82),Z2223,Z3684,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1184,(R u61 Z2284 61),Z3774⟩,⟨Z403,Z1411,(R (R Z2620 u55 55) u59 59),Z3952⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1827 98),Z2901,(R Z4083 u109 109)⟩,⟨Z935,Z2054,Z3439,Z935⟩⟩,⟨⟨(R u1 Z206 1),Z1223,Z2368,Z3854⟩,⟨(R (R Z509 u66 66) u76 76),(R (R (R u93 Z1499 93) u95 95) u125 125),Z2690,Z3979⟩,⟨Z782,(R u34 Z1922 34),Z2965,Z4122⟩,⟨Z969,Z2117,Z3536,Z969⟩⟩,⟨⟨Z308,Z1277,(R (R Z2459 u47 47) u64 64),Z3906⟩,⟨(R Z559 u76 76),(R u94 Z1646 94),(R Z2748 u125 125),Z4012⟩,⟨Z805,Z1985,Z3113,Z4139⟩,⟨Z1053,Z2198,Z3616,Z1053⟩⟩,⟨⟨Z336,(R (R Z1366 u31 31) u59 59),(R Z2537 u97 97),(R (R Z3930 u76 76) u109 109)⟩,⟨Z646,Z1763,(R u127 Z2841 127),Z4045⟩,⟨(R u82 (R u65 Z859 65) 82),Z2020,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4167 u126 126)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z2233,Z3706,(R u94 (R u82 Z1119 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1151 u31 31) u55 55),Z2250,Z3724⟩,⟨Z344,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),(R Z3936 u76 76)⟩,⟨(R u93 Z658 93),Z1781,(R u127 Z2850 127),Z4068⟩,⟨(R u82 Z901 82),Z2040,Z3325,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1202,(R u61 Z2296 61),Z3792⟩,⟨(R u1 Z420 1),Z1427,(R Z2641 u123 123),Z3962⟩,⟨Z763,(R u98 Z1838 98),(R Z2911 u128 128),Z4107⟩,⟨Z951,Z2059,Z3463,Z951⟩⟩,⟨⟨(R u65 Z231 65),Z1228,(R (R Z2380 u109 109) u126 126),Z3866⟩,⟨Z519,(R u94 (R u93 Z1534 93) 94),Z2696,Z3988⟩,⟨Z787,(R u98 Z1942 98),Z3001,(R Z4127 u109 109)⟩,⟨(R u82 Z1000 82),(R u98 Z2148 98),Z3545,(R u82 Z1000 82)⟩⟩,⟨⟨Z316,(R u18 Z1308 18),Z2470,Z3912⟩,⟨Z587,(R u34 Z1720 34),Z2755,(R Z4024 u109 109)⟩,⟨Z813,Z1997,(R (R Z3122 u123 123) u128 128),Z4150⟩,⟨(R u93 Z1069 93),Z2209,Z3632,(R u93 Z1069 93)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1156,Z2257,Z3758⟩,⟨Z350,Z1394,(R u98 (R u82 Z2586 82) 98),Z3940⟩,⟨(R u94 Z707 94),(R Z1795 u97 97),Z2878,Z4072⟩,⟨(R u82 Z907 82),Z2044,Z3335,(R u82 Z907 82)⟩⟩,⟨⟨(R Z164 u2 2),Z1212,Z2331,Z3828⟩,⟨(R u1 Z426 1),(R Z1441 u76 76),(R Z2646 u123 123),Z3970⟩,⟨(R Z775 u95 95),Z1852,Z2947,Z4112⟩,⟨Z961,Z2076,Z3488,Z961⟩⟩,⟨⟨(R u65 Z238 65),Z1235,(R u127 Z2425 127),(R Z3895 u76 76)⟩,⟨Z550,Z1606,Z2710,(R Z3997 u109 109)⟩,⟨Z791,(R u98 Z1950 98),Z3091,(R Z4131 u109 109)⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3572,(R u82 Z1010 82)⟩⟩,⟨⟨Z328,(R u94 (R u82 Z1325 82) 94),(R Z2484 u128 128),(R Z3918 u76 76)⟩,⟨Z619,(R u98 Z1737 98),Z2783,(R Z4033 u126 126)⟩,⟨Z823,Z2008,(R u63 (R u61 Z3135 61) 63),(R Z4157 u126 126)⟩,⟨(R u82 Z1103 82),(R Z2220 u123 123),Z3661,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1180 u95 95),(R Z2273 u76 76),Z3763⟩,⟨Z400,Z1402,(R (R Z2615 u55 55) u59 59),Z3949⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1812 34),(R (R Z2884 u55 55) u64 64),Z4077⟩,⟨(R u82 Z914 82),Z2051,Z3352,(R u82 Z914 82)⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1216,Z2341,Z3832⟩,⟨(R u65 Z449 65),(R u94 (R u93 Z1478 93) 94),Z2680,Z3975⟩,⟨Z779,Z1894,(R (R Z2960 u123 123) u125 125),Z4117⟩,⟨Z965,Z2100,Z3505,Z965⟩⟩,⟨⟨(R Z296 u66 66),(R u93 Z1268 93),Z2435,Z3900⟩,⟨Z556,(R (R Z1631 u31 31) u64 64),Z2739,Z4008⟩,⟨Z795,(R (R Z1982 u47 47) u55 55),(R (R Z3096 u59 59) u64 64),Z4136⟩,⟨Z1023,(R (R Z2195 u47 47) u59 59),Z3579,Z1023⟩⟩,⟨⟨Z333,(R Z1362 u31 31),Z2488,(R Z3925 u76 76)⟩,⟨Z633,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u127 Z2834 127),(R Z4040 u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2014,(R u61 Z3183 61),Z4163⟩,⟨(R u94 (R u82 Z1113 82) 94),Z2229,Z3686,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1187,Z2285,Z3784⟩,⟨Z404,Z1413,Z2624,Z3954⟩,⟨Z751,(R u98 Z1828 98),(R Z2906 u128 128),(R Z4101 u126 126)⟩,⟨Z941,Z2055,Z3445,Z941⟩⟩,⟨⟨(R u1 Z207 1),Z1224,Z2370,Z3858⟩,⟨Z512,(R u94 (R u93 Z1527 93) 94),Z2691,(R Z3980 u126 126)⟩,⟨Z783,(R u98 Z1932 98),Z2978,(R Z4123 u126 126)⟩,⟨Z970,(R u34 Z2126 34),Z3539,Z970⟩⟩,⟨⟨Z309,(R u93 Z1280 93),(R (R Z2460 u47 47) u64 64),Z3907⟩,⟨(R Z560 u76 76),(R (R Z1657 u95 95) u128 128),(R Z2750 u125 125),Z4014⟩,⟨Z806,Z1986,Z3117,(R Z4140 u126 126)⟩,⟨(R u93 Z1058 93),Z2200,Z3617,(R u93 Z1058 93)⟩⟩,⟨⟨Z340,(R (R Z1367 u31 31) u59 59),(R Z2538 u97 97),(R Z3931 u76 76)⟩,⟨(R u93 Z647 93),Z1766,(R u127 Z2843 127),Z4046⟩,⟨(R u82 (R u65 Z862 65) 82),Z2021,Z3319,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u94 (R u82 Z1120 82) 94),Z2236,Z3716,(R u94 (R u82 Z1120 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1153 u31 31) u55 55),Z2252,Z3729⟩,⟨Z345,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),(R Z3937 u76 76)⟩,⟨(R Z666 u109 109),Z1791,(R u127 Z2852 127),(R Z4069 u109 109)⟩,⟨(R u82 Z902 82),Z2041,Z3327,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1208,(R Z2298 u47 47),Z3813⟩,⟨(R u1 Z421 1),Z1429,(R Z2642 u123 123),Z3964⟩,⟨Z765,(R u98 Z1839 98),Z2912,Z4108⟩,⟨Z952,Z2060,Z3464,Z952⟩⟩,⟨⟨(R u65 Z232 65),Z1229,(R u127 Z2414 127),Z3868⟩,⟨Z520,(R u94 Z1538 94),Z2697,Z3993⟩,⟨Z788,(R u98 Z1943 98),(R Z3016 u126 126),(R Z4128 u109 109)⟩,⟨(R u82 Z1007 82),(R u98 Z2151 98),Z3559,(R u82 Z1007 82)⟩⟩,⟨⟨Z317,(R u82 Z1316 82),Z2474,Z3914⟩,⟨Z588,(R u34 (R Z1729 u2 2) 34),Z2768,Z4025⟩,⟨Z817,Z1999,(R u63 (R u61 Z3125 61) 63),(R Z4152 u126 126)⟩,⟨Z1072,Z2211,Z3635,Z1072⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1176 u95 95),Z2261,Z3760⟩,⟨Z351,Z1397,(R u98 (R u82 Z2587 82) 98),Z3942⟩,⟨Z719,(R Z1796 u97 97),(R (R Z2880 u55 55) u64 64),Z4073⟩,⟨(R u82 Z909 82),Z2045,Z3337,(R u82 Z909 82)⟩⟩,⟨⟨Z177,Z1213,Z2332,Z3829⟩,⟨(R u65 Z443 65),(R Z1443 u76 76),Z2647,(R Z3971 u109 109)⟩,⟨(R Z776 u95 95),Z1877,Z2948,(R Z4113 u126 126)⟩,⟨Z962,Z2077,Z3491,Z962⟩⟩,⟨⟨(R u65 Z239 65),(R Z1260 u29 29),(R u127 Z2427 127),Z3896⟩,⟨Z551,(R (R (R Z1628 u30 30) u31 31) u64 64),Z2732,(R Z3998 u109 109)⟩,⟨Z792,Z1958,(R (R Z3092 u59 59) u64 64),(R (R Z4132 u109 109) u126 126)⟩,⟨(R u82 Z1011 82),Z2170,Z3575,(R u82 Z1011 82)⟩⟩,⟨⟨Z329,(R u82 Z1329 82),(R Z2485 u128 128),(R Z3919 u76 76)⟩,⟨Z620,(R u98 Z1739 98),Z2789,Z4035⟩,⟨(R Z825 u76 76),Z2009,(R u63 (R u61 Z3136 61) 63),Z4158⟩,⟨(R u94 (R u82 Z1107 82) 94),(R Z2221 u123 123),Z3680,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1181 u95 95),(R Z2275 u76 76),Z3764⟩,⟨Z401,Z1404,(R (R Z2616 u55 55) u59 59),Z3950⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1813 34),Z2891,(R Z4078 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2052,Z3434,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z194,Z1217,Z2343,Z3848⟩,⟨(R u65 Z450 65),(R u94 (R u93 Z1479 93) 94),Z2681,Z3976⟩,⟨Z780,(R (R Z1900 u97 97) u109 109),(R (R Z2961 u123 123) u125 125),Z4118⟩,⟨Z966,Z2106,Z3517,Z966⟩⟩,⟨⟨(R Z298 u66 66),(R u93 Z1273 93),(R (R Z2456 u47 47) u64 64),Z3901⟩,⟨Z557,(R u94 Z1643 94),Z2745,Z4009⟩,⟨Z796,(R (R Z1983 u47 47) u55 55),Z3111,Z4137⟩,⟨(R Z1048 u29 29),(R (R Z2196 u47 47) u59 59),Z3613,(R Z1048 u29 29)⟩⟩,⟨⟨Z334,(R (R Z1363 u31 31) u59 59),Z2513,(R Z3928 u76 76)⟩,⟨(R Z643 u29 29),Z1746,(R u127 Z2837 127),Z4041⟩,⟨(R u18 (R u1 Z838 1) 18),Z2016,(R u61 Z3185 61),(R Z4164 u126 126)⟩,⟨(R u82 Z1114 82),Z2230,Z3688,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1190,(R u61 Z2286 61),Z3787⟩,⟨Z405,Z1421,Z2627,Z3957⟩,⟨Z755,(R u98 Z1829 98),(R Z2907 u128 128),Z4103⟩,⟨Z948,Z2056,Z3449,Z948⟩⟩,⟨⟨(R u1 Z212 1),Z1225,(R (R Z2376 u109 109) u126 126),Z3860⟩,⟨Z513,(R u94 (R u93 Z1528 93) 94),Z2692,Z3982⟩,⟨Z784,(R u98 Z1936 98),Z2990,(R Z4124 u109 109)⟩,⟨(R u82 Z997 82),(R u34 Z2128 34),Z3540,(R u82 Z997 82)⟩⟩,⟨⟨Z310,Z1285,Z2463,(R Z3908 u109 109)⟩,⟨(R Z561 u76 76),(R u34 (R u1 Z1666 1) 34),(R Z2751 u125 125),(R Z4015 u126 126)⟩,⟨Z807,Z1988,(R (R Z3118 u123 123) u128 128),Z4144⟩,⟨(R u93 Z1063 93),Z2203,Z3618,(R u93 Z1063 93)⟩⟩,⟨⟨Z341,Z1369,(R Z2539 u97 97),(R Z3933 u76 76)⟩,⟨(R u93 Z650 93),Z1778,(R u127 Z2846 127),Z4048⟩,⟨(R u82 (R u65 Z864 65) 82),Z2025,Z3321,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1121 82),Z2241,Z3719,(R u82 Z1121 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
