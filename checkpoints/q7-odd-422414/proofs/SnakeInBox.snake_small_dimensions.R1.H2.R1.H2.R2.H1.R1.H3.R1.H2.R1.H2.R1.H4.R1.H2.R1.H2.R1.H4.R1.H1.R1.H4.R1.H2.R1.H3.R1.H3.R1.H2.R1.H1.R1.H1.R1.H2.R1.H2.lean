import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 548871) (lf 3825639449) (lf 1990771) (lf 138554572243056)) (node (lf 15944596496403) (lf 99739700883462732043010058) (lf 3490079) (lf 15944596496403)) (node (lf 2214846481) (lf 16443482325) (lf 3506545) (lf 2214846481)) (node (lf 102816082649227) (lf 1585320401054597152) (lf 704547) (lf 102816082649227))) (node (node (lf 1122313) (lf 4094124085) (lf 139104933028021) (lf 1122313)) (node (lf 7969822190145161560200) (lf 14832738445) (lf 3359035) (lf 7969822190145161560200)) (node (lf 1008894837687255184) (lf 123709622395033) (lf 86871082516496) (lf 1008894837687255184)) (node (lf 15906349229) (lf 7047274595) (lf 123157516910646) (lf 15906349229))) (node (node (lf 25840603766799) (lf 175925887434784) (lf 136905573990584) (lf 25840603766799)) (node (lf 120407060603019) (lf 62128917192777) (lf 3162443) (lf 120407060603019)) (node (lf 1876141) (lf 68725987057755) (lf 100065759117336) (lf 1876141)) (node (lf 97318524526737) (lf 1630362445917470762) (lf 835651) (lf 97318524526737))) (node (node (lf 7674566190327676371080) (lf 13423403142) (lf 3482023) (lf 7674566190327676371080)) (node (lf 8117288054694580748428) (lf 1728595) (lf 3408225) (lf 8117288054694580748428)) (node (lf 11879653543) (lf 121510733389981) (lf 136349911810076) (lf 11879653543)) (node (lf 3557187605) (lf 8855504637150434525356) (lf 16643981398) (lf 3557187605)))) (node (node (node (lf 1204359) (lf 136901614297257) (lf 134156727894226) (lf 1204359)) (node (lf 12282175635) (lf 120410282221707) (lf 3227941) (lf 12282175635)) (node (lf 6509830173) (lf 1540279456911474758) (lf 3252619) (lf 6509830173)) (node (lf 8633913991695749628042) (lf 123709823778976) (lf 1876131) (lf 8633913991695749628042))) (node (node (lf 1812062219) (lf 68723570860061) (lf 991287) (lf 1812062219)) (node (lf 50029725442067) (lf 1504246261309063238) (lf 3350935) (lf 50029725442067)) (node (lf 1368227) (lf 1794139) (lf 9664380944) (lf 1368227)) (node (lf 1360113478899384334) (lf 6913024071) (lf 131953610063926) (lf 1360113478899384334))) (node (node (lf 43432789794823) (lf 614467) (lf 1711436585126035516) (lf 43432789794823)) (node (lf 120409073901723) (lf 123709085573321) (lf 3490127) (lf 120409073901723)) (node (lf 56628003282983) (lf 68725987057749) (lf 10201382936) (lf 56628003282983)) (node (lf 1080961229026328744) (lf 15906726059) (lf 13825261646) (lf 1080961229026328744))) (node (node (lf 7674638256168252833928) (lf 7047159881) (lf 3195149) (lf 7674638256168252833928)) (node (lf 157232310509594) (lf 119860996235410) (lf 3539297) (lf 157232310509594)) (node (lf 12416589993) (lf 139103322218701) (lf 113260301500446) (lf 12416589993)) (node (lf 7852204085) (lf 1925327) (lf 15033221216) (lf 7852204085)))) (node (node (node (lf 1335443) (lf 1414163272303001642) (lf 2007157) (lf 1335443)) (node (lf 12282224787) (lf 6241787981) (lf 3162411) (lf 12282224787)) (node (lf 88521357631633) (lf 53332287348761) (lf 3375485) (lf 88521357631633)) (node (lf 3288702989) (lf 128658163130530) (lf 16107462768) (lf 3288702989))) (node (node (lf 13624254603) (lf 103916399665309) (lf 843831) (lf 13624254603)) (node (lf 32437673615371) (lf 14027448523) (lf 3506497) (lf 32437673615371)) (node (lf 10773348927599370633250) (lf 1558295504352788506) (lf 9664512016) (lf 10773348927599370633250)) (node (lf 3288719405) (lf 62129454243913) (lf 12482953274) (lf 3288719405))) (node (node (lf 96217938927759) (lf 1876169) (lf 139104597278908) (lf 96217938927759)) (node (lf 8043618171440365453450) (lf 132506252353741) (lf 3539287) (lf 8043618171440365453450)) (node (lf 100617059377319) (lf 105180088500219139439820828) (lf 86871887822876) (lf 100617059377319)) (node (lf 133602945179827) (lf 68727060930637) (lf 14630469718) (lf 133602945179827))) (node (node (lf 1220755) (lf 15638077641) (lf 3522833) (lf 1220755)) (node (lf 10805829775) (lf 5973385237) (lf 3359083) (lf 10805829775)) (node (lf 15637749897) (lf 139103053652125) (lf 10604036126) (lf 15637749897)) (node (lf 12685090997) (lf 1974385) (lf 16107044965) (lf 12685090997)))) (node (node (node (lf 11208302727) (lf 103366643826842) (lf 136905641320629) (lf 11208302727)) (node (lf 12416458905) (lf 14832771277) (lf 3522863) (lf 12416458905)) (node (lf 88521223381137) (lf 136904298930389) (lf 3539325) (lf 88521223381137)) (node (lf 7315234829) (lf 1876195) (lf 11677777966) (lf 7315234829))) (node (node (lf 13624500363) (lf 139100905906333) (lf 136905641238713) (lf 13624500363)) (node (lf 102815008792731) (lf 53331750412361) (lf 3195205) (lf 102815008792731)) (node (lf 1417385) (lf 120960977617050) (lf 138548129792016) (lf 1417385)) (node (lf 62125695688721) (lf 136904835670185) (lf 128655343566906) (lf 62125695688721))) (node (node (lf 96217938911367) (lf 1630279) (lf 3162371) (lf 96217938911367)) (node (lf 103914654638221) (lf 123709085524113) (lf 3539291) (lf 103914654638221)) (node (lf 7046766631) (lf 123709890977949) (lf 10469687324) (lf 7046766631)) (node (lf 133603213598867) (lf 139104396091597) (lf 835670) (lf 133603213598867))) (node (node (lf 1728659) (lf 1663051) (lf 3359007) (lf 1728659)) (node (lf 18144022470681) (lf 14832804051) (lf 3375473) (lf 18144022470681)) (node (lf 58827831894059) (lf 53332555800657) (lf 12215148598) (lf 58827831894059)) (node (lf 1499191) (lf 1657386792259289136) (lf 16241279078) (lf 1499191))))) (node (node (node (node (lf 155659) (lf 94300641405253634983526424) (lf 7852679219) (lf 155659)) (node (lf 954862087250813074) (lf 99740291179273090748661770) (lf 3522847) (lf 954862087250813074)) (node (lf 6509830175) (lf 14832803989) (lf 3539313) (lf 6509830175)) (node (lf 129205167055019) (lf 123709890961617) (lf 1335382) (lf 129205167055019))) (node (node (lf 84122371432583) (lf 4094124077) (lf 9298276040562678857908) (lf 84122371432583)) (node (lf 1269787) (lf 15906480269) (lf 3391803) (lf 1269787)) (node (lf 319523) (lf 136904298930329) (lf 10939924496) (lf 319523)) (node (lf 1433647) (lf 7047274567) (lf 12214640694) (lf 1433647))) (node (node (lf 43432789811215) (lf 175925887369248) (lf 136904768684216) (lf 43432789811215)) (node (lf 120409073885339) (lf 62128917192721) (lf 3342667) (lf 120409073885339)) (node (lf 1876149) (lf 68725718605909) (lf 113259898847256) (lf 1876149)) (node (lf 97318524493969) (lf 1630362445917274154) (lf 13825130574) (lf 97318524493969))) (node (node (lf 7674638247921714299016) (lf 7047028807) (lf 3514795) (lf 7674638247921714299016)) (node (lf 8117414157133615939724) (lf 50033618214931) (lf 3473761) (lf 8117414157133615939724)) (node (lf 12416524455) (lf 139103053766813) (lf 138548935098396) (lf 12416524455)) (node (lf 7852171315) (lf 1974507) (lf 16912449622) (lf 7852171315)))) (node (node (node (lf 1335431) (lf 136901614297241) (lf 134156727894194) (lf 1335431)) (node (lf 10671562887) (lf 129207314800843) (lf 3309861) (lf 10671562887)) (node (lf 2214797329) (lf 1777753) (lf 3449251) (lf 2214797329)) (node (lf 3288703019) (lf 123709555343520) (lf 835619) (lf 3288703019))) (node (node (lf 5033287691) (lf 8389107765) (lf 942183) (lf 5033287691)) (node (lf 50031738724379) (lf 1504246261309063182) (lf 3375425) (lf 50031738724379)) (node (lf 1400995) (lf 51133398212635) (lf 119856431841296) (lf 1400995)) (node (lf 1360112928808026126) (lf 6913024039) (lf 136351656640566) (lf 1360112928808026126))) (node (node (lf 43433863667727) (lf 11953940565911115726914) (lf 139104664395965) (lf 43433863667727)) (node (lf 120409073868947) (lf 114912858284177) (lf 3539279) (lf 120409073868947)) (node (lf 56628540203047) (lf 68725987057741) (lf 128653061865496) (lf 56628540203047)) (node (lf 1466419) (lf 15772442795) (lf 131955220676686) (lf 1466419))) (node (node (lf 3422724115) (lf 14564270279) (lf 3293453) (lf 3422724115)) (node (lf 1288047087694594062) (lf 133055135768722) (lf 3178857) (lf 1288047087694594062)) (node (lf 11879653513) (lf 123709890863261) (lf 10603905054) (lf 11879653513)) (node (lf 12416622771) (lf 1925295) (lf 131956428636256) (lf 12416622771)))) (node (node (node (lf 89070240874630) (lf 1414163272303001626) (lf 112434528969722038816768052) (lf 89070240874630)) (node (lf 12282224775) (lf 5436448781) (lf 3359023) (lf 12282224775)) (node (lf 123705863954589) (lf 48934106505241) (lf 3391869) (lf 123705863954589)) (node (lf 7315267629) (lf 860261) (lf 16644333688) (lf 7315267629))) (node (node (lf 11476787339) (lf 103916399599773) (lf 712759) (lf 11476787339)) (node (lf 50029859659787) (lf 936862535504150670) (lf 3522881) (lf 50029859659787)) (node (lf 1384611) (lf 121510733439131) (lf 128652524994576) (lf 1384611)) (node (lf 3288719401) (lf 108807751456828358694338600) (lf 119859250413626) (lf 3288719401))) (node (node (lf 113810124972175) (lf 1745101) (lf 139104060407996) (lf 113810124972175)) (node (lf 1286173) (lf 123709085556881) (lf 3359067) (lf 1286173)) (node (lf 100616656707719) (lf 123709890978005) (lf 10940022812) (lf 100616656707719)) (node (lf 102816619585683) (lf 110016824868412175078228012) (lf 15033172054) (lf 102816619585683))) (node (node (lf 10403094675) (lf 15638143177) (lf 3375389) (lf 10403094675)) (node (lf 10671579279) (lf 7852499029) (lf 3391851) (lf 10671579279)) (node (lf 1400875) (lf 9298154428528259072156) (lf 131951999451166) (lf 1400875)) (node (lf 16443187381) (lf 1657386792527921232) (lf 16913309820) (lf 16443187381)))) (node (node (node (lf 1171591) (lf 103366643761306) (lf 139104664576213) (lf 1171591)) (node (lf 14563942553) (lf 15906513101) (lf 3162419) (lf 14563942553)) (node (lf 123705863938201) (lf 123709622493337) (lf 3383707) (lf 123705863938201)) (node (lf 12684992683) (lf 1908965) (lf 131953073193006) (lf 12684992683))) (node (node (lf 9887797121271134789642) (lf 851282596235411612) (lf 136905641107641) (lf 9887797121271134789642)) (node (lf 120407194837147) (lf 62128917192783) (lf 3227973) (lf 120407194837147)) (node (lf 1482921) (lf 120960977551514) (lf 85772107743256) (lf 1482921)) (node (lf 7583703085) (lf 1080992018976014504) (lf 131953878499386) (lf 7583703085))) (node (node (lf 82209907429036952849072140) (lf 47834058006599) (lf 3187075) (lf 82209907429036952849072140)) (node (lf 121508719763613) (lf 132505178546321) (lf 3244381) (lf 121508719763613)) (node (lf 3825606697) (lf 139103053766869) (lf 123155772080156) (lf 3825606697)) (node (lf 6863008549520194945170) (lf 139104396091565) (lf 15704342614) (lf 6863008549520194945170))) (node (node (lf 12013756563) (lf 50033081294923) (lf 3408159) (lf 12013756563)) (node (lf 2214846493) (lf 16443416787) (lf 3408241) (lf 2214846493)) (node (lf 90068884532266470469812234) (lf 1585320401323098192) (lf 12482723875) (lf 90068884532266470469812234)) (node (lf 12416639155) (lf 16175177961) (lf 16643981414) (lf 12416639155))))) (node (node (node (node (lf 9518817198302440800262) (lf 136901614297269) (lf 7718199347) (lf 9518817198302440800262)) (node (lf 954862087519248530) (lf 99740291233316286277107722) (lf 3178789) (lf 954862087519248530)) (node (lf 2214830105) (lf 5973401683) (lf 3309941) (lf 2214830105)) (node (lf 129205167022219) (lf 123709823844560) (lf 15033720928) (lf 129205167022219))) (node (node (lf 92919001391241) (lf 4094124061) (lf 991335) (lf 92919001391241)) (node (lf 32437673631771) (lf 1695823) (lf 3506491) (lf 32437673631771)) (node (lf 352291) (lf 136903761928345) (lf 100065222246416) (lf 352291)) (node (lf 1360113478899417126) (lf 7047274535) (lf 12214648886) (lf 1360113478899417126))) (node (node (lf 43433863553039) (lf 175925618933792) (lf 1711436585663037500) (lf 43433863553039)) (node (lf 102815008776331) (lf 123709085573325) (lf 3359055) (lf 102815008776331)) (node (lf 1026919682631073954) (lf 68725718605901) (lf 10201251864) (lf 1026919682631073954)) (node (lf 132503030833297) (lf 1630361895557480490) (lf 119860592590926) (lf 132503030833297))) (node (node (lf 7674638256168252850316) (lf 5973352521) (lf 3547567) (lf 7674638256168252850316)) (node (lf 8117414157133615890572) (lf 133605361361107) (lf 3490145) (lf 8117414157133615890572)) (node (lf 11342766217) (lf 139103322218709) (lf 10940039198) (lf 11342766217)) (node (lf 4094107701) (lf 1974479) (lf 14630568026) (lf 4094107701)))) (node (node (node (lf 1204363) (lf 1116994424494424216) (lf 134156727763122) (lf 1204363)) (node (lf 12282224793) (lf 120410416439435) (lf 3326245) (lf 12282224793)) (node (lf 6509830169) (lf 53332287348821) (lf 3187075) (lf 6509830169)) (node (lf 3020251149) (lf 1859683) (lf 1335398) (lf 3020251149))) (node (node (lf 9597722763) (lf 8389107757) (lf 942167) (lf 9597722763)) (node (lf 32437673615379) (lf 1504246261309030414) (lf 3408193) (lf 32437673615379)) (node (lf 1466531) (lf 1558296054712647706) (lf 123154966773776) (lf 1466531)) (node (lf 792729753094504590) (lf 6912794663) (lf 138550679928886) (lf 792729753094504590))) (node (node (lf 87420906365067) (lf 1679561) (lf 139104597410012) (lf 87420906365067)) (node (lf 120409073868939) (lf 132506252353743) (lf 3359063) (lf 120409073868939)) (node (lf 56628003266567) (lf 68725987057693) (lf 131951596797976) (lf 56628003266567)) (node (lf 92487031301390908245950482) (lf 1941613) (lf 136353267253326) (lf 92487031301390908245950482))) (node (node (lf 3422773267) (lf 15638012103) (lf 3457297) (lf 3422773267)) (node (lf 157232310509582) (lf 7852433491) (lf 3211625) (lf 157232310509582)) (node (lf 15637815465) (lf 139103322218653) (lf 119857371365406) (lf 15637815465)) (node (lf 12685058227) (lf 1695919) (lf 835685) (lf 12685058227)))) (node (node (node (lf 4765048839) (lf 1414163272302936090) (lf 139104933028083) (lf 4765048839)) (node (lf 86871620337798) (lf 14027432139) (lf 3457327) (lf 86871620337798)) (node (lf 88521357598865) (lf 53332287332377) (lf 3416479) (lf 88521357598865)) (node (lf 4094009357) (lf 893029) (lf 16912769148) (lf 4094009357))) (node (node (lf 11476885643) (lf 139100906021037) (lf 2039929) (lf 11476885643)) (node (lf 50031738740763) (lf 1712209) (lf 3547567) (lf 50031738740763)) (node (lf 1417379) (lf 120410684874907) (lf 131951059927056) (lf 1417379)) (node (lf 3288719377) (lf 136905372803273) (lf 12483076154) (lf 3288719377))) (node (node (lf 96217938911371) (lf 1876181) (lf 1139544861982818492) (lf 96217938911371)) (node (lf 85837127663781805736280084) (lf 132505178579089) (lf 3391835) (lf 85837127663781805736280084)) (node (lf 100617059360903) (lf 123709890977997) (lf 102265050841116) (lf 100617059360903)) (node (lf 133603213631667) (lf 139104396091627) (lf 827478) (lf 133603213631667))) (node (node (lf 1269907) (lf 15638012041) (lf 3391773) (lf 1269907)) (node (lf 87971601793166) (lf 7852433429) (lf 3539307) (lf 87971601793166)) (node (lf 32438747504683) (lf 9298167940976408625308) (lf 136350046027806) (lf 32438747504683)) (node (lf 12685058197) (lf 1657386792527921200) (lf 15704342630) (lf 12685058197)))) (node (node (node (lf 1368199) (lf 102816283967642) (lf 139104664576181) (lf 1368199)) (node (lf 12416393353) (lf 14027432077) (lf 3326259) (lf 12416393353)) (node (lf 123705863938193) (lf 136903762026649) (lf 83572547584016) (lf 123705863938193)) (node (lf 15906218155) (lf 1941733) (lf 102266795671606) (lf 15906218155))) (node (node (lf 112709673787531) (lf 1135011022027194524) (lf 136905574121688) (lf 112709673787531)) (node (lf 102814874558611) (lf 53331750412305) (lf 3293509) (lf 102814874558611)) (node (lf 1876137) (lf 120410617757850) (lf 86871619387416) (lf 1876137)) (node (lf 7583703081) (lf 59930564976683) (lf 138550948364346) (lf 7583703081))) (node (node (lf 82209907429036952849072136) (lf 47834057990151) (lf 3326211) (lf 82209907429036952849072136)) (node (lf 121508719730837) (lf 132506252353681) (lf 3318163) (lf 121508719730837)) (node (lf 3825541129) (lf 121510733455517) (lf 10469818396) (lf 3825541129)) (node (lf 8929061900174174208146) (lf 132507057627309) (lf 16107044950) (lf 8929061900174174208146))) (node (node (lf 14161240211) (lf 58829979639883) (lf 3440927) (lf 14161240211)) (node (lf 53328528793629) (lf 14832836821) (lf 3457393) (lf 53328528793629)) (node (lf 102816082665643) (lf 1585320401323098144) (lf 1335363) (lf 102816082665643)) (node (lf 101167352135846) (lf 16175145169) (lf 16912449638) (lf 101167352135846))))) (node (node (node (node (lf 1138823) (lf 101717107875993) (lf 134706483585203) (lf 1138823)) (node (lf 10671562899) (lf 120410416455883) (lf 3195173) (lf 10671562899)) (node (lf 2214830097) (lf 5973401671) (lf 3342709) (lf 2214830097)) (node (lf 8633859947400709554314) (lf 123709823844512) (lf 1335397) (lf 8633859947400709554314))) (node (node (lf 900812294652502150) (lf 8389107771) (lf 991319) (lf 900812294652502150)) (node (lf 50029859676187) (lf 44535523139599) (lf 3522875) (lf 50029859676187)) (node (lf 417827) (lf 1008925627771322520) (lf 102264245534736) (lf 417827)) (node (lf 1360113478899417102) (lf 57731273252903) (lf 128655075131446) (lf 1360113478899417102))) (node (node (lf 43432789794827) (lf 1441184869865881632) (lf 1711436585662906428) (lf 43432789794827)) (node (lf 120407194820747) (lf 114912858316945) (lf 3457359) (lf 120407194820747)) (node (lf 1368103) (lf 68725718605853) (lf 123155503644696) (lf 1368103)) (node (lf 132503030800529) (lf 15906726091) (lf 15369617486) (lf 132503030800529))) (node (node (lf 7674638256168252850312) (lf 7047094345) (lf 3383707) (lf 7674638256168252850312)) (node (lf 1302559) (lf 133605361344659) (lf 3514795) (lf 1302559)) (node (lf 15637749927) (lf 123709890928797) (lf 102265185058846) (lf 15637749927)) (node (lf 3825639445) (lf 1974447) (lf 138553095848026) (lf 3825639445)))) (node (node (node (lf 1335435) (lf 1531963) (lf 133605831098546) (lf 1335435)) (node (lf 12282175623) (lf 1053955576194228362) (lf 3162407) (lf 12282175623)) (node (lf 6509830161) (lf 53332287348809) (lf 3219847) (lf 6509830161)) (node (lf 7315234859) (lf 63229100089443) (lf 15704809578) (lf 7315234859))) (node (node (lf 10403029131) (lf 8389107741) (lf 843863) (lf 10403029131)) (node (lf 50029859659795) (lf 1504245711217672206) (lf 3473729) (lf 50029859659795)) (node (lf 1859747) (lf 1558296054712582170) (lf 9664503824) (lf 1859747)) (node (lf 1450033) (lf 1908841) (lf 113262180548666) (lf 1450033))) (node (node (lf 113809185431691) (lf 1745097) (lf 139104597409980) (lf 113809185431691)) (node (lf 8043492070650799079562) (lf 123709085573265) (lf 3424599) (lf 8043492070650799079562)) (node (lf 88859811120682653817520134) (lf 68725718556701) (lf 138548666662936) (lf 88859811120682653817520134)) (node (lf 102816619602099) (lf 68727060930667) (lf 138552290541646) (lf 102816619602099))) (node (node (lf 5570453523) (lf 14564335817) (lf 3490065) (lf 5570453523)) (node (lf 157232243359758) (lf 7852466261) (lf 3342697) (lf 157232243359758)) (node (lf 15637881001) (lf 139103053717661) (lf 123155906297886) (lf 15637881001)) (node (lf 16443154611) (lf 131957100495022) (lf 1876070) (lf 16443154611)))) (node (node (node (lf 9597689991) (lf 103366643826858) (lf 136905641320661) (lf 9597689991)) (node (lf 14563877013) (lf 14832738507) (lf 3506479) (lf 14563877013)) (node (lf 123705863954577) (lf 53332287234073) (lf 3506557) (lf 123705863954577)) (node (lf 7315365933) (lf 958565) (lf 11677646894) (lf 7315365933))) (node (node (lf 13624369291) (lf 139100905971869) (lf 136905641238745) (lf 13624369291)) (node (lf 87421711769739) (lf 53331750412365) (lf 3178821) (lf 87421711769739)) (node (lf 1482915) (lf 120960977617098) (lf 136349106503696) (lf 1482915)) (node (lf 7583703087) (lf 136905372803241) (lf 12483084346) (lf 7583703087))) (node (node (lf 113810124955787) (lf 125358554317000) (lf 1139544861982818492) (lf 113810124955787)) (node (lf 85837127663781805736280076) (lf 132506252353737) (lf 3490139) (lf 85837127663781805736280076)) (node (lf 783718705347707014) (lf 139103322218715) (lf 113260167282716) (lf 783718705347707014)) (node (lf 133602945163411) (lf 139104127639725) (lf 1876054) (lf 133602945163411))) (node (node (lf 1466515) (lf 8560262142083443769480) (lf 3522845) (lf 1466515)) (node (lf 1318945) (lf 14564368595) (lf 3244397) (lf 1318945)) (node (lf 32438747488267) (lf 1843297) (lf 138549069316126) (lf 32438747488267)) (node (lf 16443220149) (lf 1657386792527724592) (lf 16107044966) (lf 16443220149)))) (node (node (node (lf 1630343) (lf 1548349) (lf 139104933028053) (lf 1630343)) (node (lf 14563877001) (lf 15906611405) (lf 3211577) (lf 14563877001)) (node (lf 123705863905425) (lf 136904298930377) (lf 85771570872336) (lf 123705863905425)) (node (lf 12685025453) (lf 2007269) (lf 12214517814) (lf 12685025453))) (node (node (lf 1171471) (lf 175925887434800) (lf 136905574121656) (lf 1171471)) (node (lf 102814874558603) (lf 62127843434513) (lf 3342661) (lf 102814874558603)) (node (lf 1482925) (lf 1810525) (lf 10939990040) (lf 1482925)) (node (lf 7583703057) (lf 1630362445917470794) (lf 704579) (lf 7583703057))) (node (node (lf 6493974569610265067656) (lf 56630151012359) (lf 3350935) (lf 6493974569610265067656)) (node (lf 6936696433977169445004) (lf 8855378520966094717072) (lf 3375457) (lf 6936696433977169445004)) (node (lf 7046897705) (lf 139103053766861) (lf 131951865233436) (lf 7046897705)) (node (lf 3825639475) (lf 139104127393965) (lf 16241279062) (lf 3825639475))) (node (node (lf 14161436819) (lf 50033081278475) (lf 3473695) (lf 14161436819)) (node (lf 2214846489) (lf 16443449557) (lf 3482023) (lf 2214846489)) (node (lf 129205167038635) (lf 1585320401323032608) (lf 13825761358) (lf 129205167038635)) (node (lf 1515577) (lf 1085497268139327664) (lf 138554169589866) (lf 1515577))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x95a1cac39507a5 0x10bc2f043d384de 0x16ae21885aa8bc3 0x12ac23cc51b08f1) (w 0x181628d84aa8c07 0x3a2303c6030485 0x11942594609816a 0x91423184b08967)) (q (w 0x146c249460b8902 0x183e23c84de8c1b 0x10942d5461181da 0x17ec21485a48b57) (w 0x146c25044298b56 0x12f426e848a8943 0x181424945ab8262 0xa5614a83d28c0b))) (q (q (w 0xb1e16382cb04ad 0x11ba1e9c4650905 0x183427c446f89ce 0x184e0db82448907) (w 0x185624a84ff08fd 0x176230bc42f0b6d 0x17ea30cc425084e 0x3aa2f0c6190bc2)) (q (w 0x5e40d34619816a 0x40c080852c8c37 0x4b40ec80128c3b 0x1214286849a83b3) (w 0x108a24dc131039a 0x64013461f83e6 0x188e25084aa8c43 0x11fc23084950351)))) (q (q (q (w 0xbdc14a462581da 0xcec19c83870712 0x136c28484ba852b 0x10321a8c3510496) (w 0x180c07644bb882a 0x1382313c24309b7 0x167a314c5130a2a 0x160c009462b811a)) (q (w 0x18be27384e48c5b 0x18ce1bf86318962 0x13fc26346358486 0x119c24981a8898f) (w 0xe2a233c2430956 0x139c264449385ae 0x6a415684c9892e 0x144c28a84ac8c6f))) (q (q (w 0x118c25882428c73 0x146c269463b89ca 0x18f623184a489a7 0x11ec251c5150945) (w 0x135e31e84d68c7f 0x4a31ec4d30a21 0x161400946418b2a 0xda41b282568b0b)) (q (w 0x1256230849486d3 0x4a321c2c504ad 0x72c10945898b12 0xe741cf844c8c8b) (w 0x133e28584ce8c8f 0x4a266c51b0999 0x119424c450b8af2 0x15e61af82568933))))) (q (q (q (q (w 0x144a266c4cd09bd 0x118c24045138a2a 0x12060b3814488c7 0x4c424f850f090d) (w 0x127e02b80f4890f 0x160e2eb85830289 0x512324c4b70495 0x15d22cac5f30b2a)) (q (w 0x12322f9c56b084e 0x16aa22fc13108be 0x3d20f3c24b03ce 0x1054220448d80aa) (w 0xe7c20c84808b57 0x120609484410886 0x192e10c8035042d 0x1312326c4150815))) (q (q (w 0x145426a44c58a36 0x95c16883848c9f 0x110c20f83b506d2 0x105421e46518882) (w 0x1956263847e8ca7 0x3740424657855a 0x3b2042c1f50606 0x8942b140dd8cae)) (q (w 0x8942ae4563844e 0x182c07646578b6e 0x80e24382028cb3 0x55a243c57f0025) (w 0x10ac2ef41578252 0x2942ae457f885e 0x10fa32dc5b70ae2 0x13f232ec39b073e)))) (q (q (q (w 0x146c278465f88c2 0x8a40bc821489e3 0x19860da82448a37 0x862331c6390481) (w 0x11620f5c1eb03e2 0x1424286658a1a 0x181412146678262 0x6d41138669834e)) (q (w 0x116c22c80048cd7 0x116e208844488b3 0x8521bac2f906e9 0x119425346238c46) (w 0x129e250851088cb 0x118627e8461095d 0x15e227ec3d50899 0x1454279435b86b6))) (q (q (w 0x120e24181a689e7 0x12dc260c50d0981 0x14d2140c24b0502 0x68c0db859b036a) (w 0x166e1e784488af3 0x95a336c3cf07ed 0xbf412b466f86aa 0x19ce08983888ce3)) (q (w 0x83233ac31f04ad 0x7b411d46778272 0x19be1a9866e8cf3 0x10f4220816f0775) (w 0x190e16486428cf7 0x12da29fc53f0025 0x12de12580050cca 0x108a332c3eb0721)))))) (q (q (q (q (q (w 0x4a33ec44b03ee 0xb5c12b41338266 0x19fe02680f485af 0x1a061c58299070d) (w 0xe1a341c1d50439 0x1562342c38904de 0x3d2343c5d10156 0x8f2344c04d022e)) (q (w 0xe42345c44b03ee 0x18ec1be43918732 0x139e27385008c77 0xce4346c3010811) (w 0xd5c228468f85ca 0x10f40b784408d23 0x3a4307837c82df 0xcf414b83388d27))) (q (q (w 0x1a5e0ea840e8d2b 0x3aa34cc51508f5 0x18fc10a469b8c7e 0x113234ec0a501d2) (w 0xdc147469f8342 0x90201bc339066e 0x47416f46a1845e 0x94c1278385070e)) (q (w 0x1a9606482188d47 0x13521dfc3cf077d 0xc6c12b44d58d32 0xc6433a46998642) (w 0xb5e16882d68ceb 0x3a2307c60f0701 0x5c01346a7814a 0x139200bc06900ca)))) (q (q (q (w 0x75420544e589ce 0x183e30780e889cf 0x1a0a354c2bb07e5 0x10bc2cb46ab830a) (w 0x12fc12545998b32 0x1ab631c8448897f 0x110a357c2290425 0xaec1fb46b18412)) (q (w 0x7f400e81568d67 0x10640e8840a8d6b 0x1ade17d843c8833 0xeea35cc4150899) (w 0x12f4125416782ce 0x1aee18e8440897b 0x84235ec3650899 0x59431046bf8396))) (q (q (w 0xe4609783908c43 0x61a0eec12d03b9 0x4b40ed41878256 0x187e1cf861e83b7) (w 0x622211c39f0845 0xe741f041898256 0xeee1cd83ba873b 0x19f21f0c12f0cc9)) (q (w 0x92414246658602 0x9261248282850b 0xeca0bdc12502f5 0xe5c20942838726) (w 0x73609381cc8767 0x126a0a7c123029d 0xd9c3514127824e 0x126e32e86508827))))) (q (q (q (q (w 0x4c2002c45d0009 0x1224098445d890a 0x4c62458130890b 0x11d2125c4b90495) (w 0x13fc23644758a2a 0x11c625a847088db 0x123a23bc4b508ed 0x143424844898a1a)) (q (w 0x11a628784688917 0x1212125c50f0495 0x137423544858a12 0x123e26e84bc88d7) (w 0x12248c4a90939 0x4a400940058952 0x4de09b80128253 0x4a097c12f0025))) (q (q (w 0x4b4009412b8256 0x4d609a8012825b 0x4a24ec57d0025 0x159400944a98b0e) (w 0x12e62c68012896b 0x4a25ec5910025 0x164c00944dd8aa6 0x14262c7801289ff)) (q (w 0x512009c5230025 0x3c0a2400b8016 0x460088144801f 0x19920a2c39907c1) (w 0x3e434e43e1873e 0x143605586ae81f3 0x1112287c3910811 0x55a28ac213094e)))) (q (q (q (w 0x2c09640198032 0x8941204523801e 0x159611784468aa7 0x61a2bec19b0479) (w 0x161e10e82190336 0x1636121846107ed 0x103a2c7c2f90d19 0x3aa2c8c40b05f6)) (q (w 0x194615785938caa 0x199622881a10739 0x8b422f467d8d7a 0x112431e832e845b) (w 0x18f611483470156 0x12de12e825b096d 0x2dc07a802d01c1 0x24c048812e8d1b))) (q (q (w 0x89c23082428d3b 0x1abe03c82e88d47 0x20a360c07f05d1 0x384071807103ea) (w 0xb4c08e838880e3 0xcc0c340e186d6 0x1b0e0ad812683eb 0x103234dc69b0429)) (q (w 0x164c15546c585c2 0x111a2c9c043057e 0x18e422346c78a26 0x1b2e26a832c8d93) (w 0x91e28c84b3048d 0x146607486030481 0x1ade01b83fd0d6d 0x107c332c6650899))))))) (q (q (q (q (q (q (w 0x1b3e084863a8d9b 0xdbe1b7837104ad 0x7460e8841d0815 0xab4154802b0509) (w 0xa1622f84ee8057 0xaa6223862906f9 0xbaa1b8c4110815 0xe2220ec33b00fa)) (q (w 0xa3c19d44ef85ae 0xdc175800d00fa 0x1b460ea81fc85d7 0x3a21b8c38d06e1) (w 0x117c283438d8d96 0xd841ae82568d97 0xac260864886bb 0xdfc31484488057))) (q (q (w 0xdea260c34d0452 0x95a1bdc349061a 0xcda18ec325063a 0x89c1204337883a) (w 0x18a61138242883b 0x19262108205087d 0x111a351c6a307f1 0x5fc10b46638cc6)) (q (w 0xb9c207417f83aa 0x1b561ad86b88da7 0xf761ee81c507fd 0x95a36bc62f0701) (w 0x75410c42998532 0x1b6e1ed844e8db3 0x1b7612b83d90d71 0x1b0620486c10815)))) (q (q (q (w 0x3d236fc1d50d69 0xeea370c0530222 0x107c33d416d82da 0xedc0ab46e3849e) (w 0x1b3636682568dcb 0x117a373c35d0675 0x49a0ddc1bb037a 0x14141d941bd83be)) (q (w 0xa5c3384505891e 0x19c636583b2852f 0x1022365c0cd0d55 0x13941c046e9882e) (w 0x135c10a46eb87e6 0x1bb60e581fc89af 0xda2377c30104ad 0x1bc61c58389063e))) (q (q (w 0xcb2379c2c50ce9 0x1e409446f58156 0x10bc2cf46f7803a 0xbc40f346f98b4a) (w 0x3540ad81910526 0xd3431d419181ae 0x18cc31441e7845e 0x1ab431442938682)) (q (w 0x18ce21785a485e3 0x19b2356c1850439 0x64c22446fb88c2 0x2b405880048327) (w 0x9040f48446800b 0x6cc22e46fd8456 0x188c31446ff8362 0xd9c12b4701844e))))) (q (q (q (q (w 0x804120470386d6 0xbdc20442218442 0x60c10d42ff85fe 0x1c1e17b82e88e0b) (w 0x2e4384c11301e9 0x1abe17b86ae8e17 0x392386c2cf0711 0x5a039c0e300e6)) (q (w 0x5e034817104ea 0x1a628581d90da5 0x8a428d84a70b35 0x19b40bc848283b3) (w 0x129e03b812c8907 0xcf419d82f90531 0x6fc37d86288533 0x89408382428a17))) (q (q (w 0x5340a486668a37 0x5361a681d88293 0x6920ecc30b0879 0xcc0c446058c0a) (w 0x199e0da86288313 0x1bee05d83630675 0x1c3e04980910c59 0x69410881470dd9)) (q (w 0x129a376c49908ca 0x190a388c1fd0126 0xe22389c38b06ce 0x1af43604715852e) (w 0x9b413046bd882a 0x1c5e1e7844484db 0x352135c26b04c1 0x139a040c0a90102)))) (q (q (q (w 0x10bc2fb40a9882a 0xafc1fc47198bba 0x1bae15d86ea8e37 0x15ac38ec42f0ae1) (w 0x10bc218859e8e3f 0x176421985a48e43 0xd341be47218e42 0x1c9615d82aa8e47)) (q (w 0x170c393c42f0b91 0x1c9639285c28e53 0x166a395c0c90439 0x8bc0838347048e) (w 0x102c2c8861e848f 0xbe617c82e88c3f 0xaf615e82c30b95 0x392161c1450815))) (q (q (w 0x3961b58389053a 0x113a396c3e30721 0x1224275472f882a 0xa7c1ce4731829e) (w 0x1b1620886c4873b 0xdce126824f06e5 0xe7422847338d0a 0xb6412b439d889e)) (q (w 0x9cc0b3444f85a6 0xdfa0b3c43f0882 0xb5c1c247358576 0x1ce613e832e8e6f) (w 0x85216dc2db04ad 0x183425081a70052 0x5e41e0402982f2 0x1cee19f84528783)))))) (q (q (q (q (q (w 0x1a041c382710ddd 0x1fc0ee46ef8716 0xb7a0f7c1ef080e 0x17fa39ec24f04a6) (w 0x1dc0ee473f84fa 0x1a6424941dd83fa 0x43c3354741849a 0x1d0e19f86b88cd7)) (q (w 0x12241258001029d 0x56414184eb09da 0x43c2b740018726 0xa520a7c61d0a42) (w 0xaec1c0424b86b2 0x89408486348913 0x934129832689d7 0xf7616a83dc8c3b))) (q (q (w 0x1b8a291c0110a45 0xe5c282425584aa 0x14161cd86ee872f 0x79a0b3c65d02cd) (w 0x48c0a441e78212 0x91e0df82468293 0x108e2c884230815 0x178a31ac6170b61)) (q (w 0x1b8e2ac85d30982 0x138627085130b35 0x4ec0ee82ff064d 0x9cc0a281670776) (w 0xa1414146ef887e 0x1c440aa8128850b 0x1d1613e83c48e23 0x86213ac275004d)))) (q (q (q (w 0x75430f474780ea 0x1b7c0b086d08c3f 0x3c008812e82c3 0x148a3a4c3990016) (w 0x138439a41cf839e 0x86c11981ce89c3 0x75410b41cf843a 0x1d3600e86d08e97)) (q (w 0xba20f9c1f30815 0x9bc221474f8666 0x1b14223475184e2 0x8243a446c5865a) (w 0x24c29f4753840a 0x1a7c22847558122 0x44005812a8d3f 0x3c00584868eaf))) (q (q (w 0x10fa2e3c5c70022 0xe0c2264759882a 0x107c16b4383887a 0xe0e1ff8383073e) (w 0x3c008800b0971 0x1324155475b8bde 0x12c15744c9834e 0x1d760db8242855f)) (q (w 0xa0e1d281590505 0x7341d984910a0d 0x141422141cd83c6 0x10f20f1c3230882) (w 0xf021cdc39f0736 0xdac34c4491879e 0x1032282c5d70ab2 0xf2c0c3475f83aa))))) (q (q (q (q (w 0x4fc33b43cb828a 0x135e26b832e8cef 0x1d8605a804101d5 0x8b23b1c0410ad5) (w 0x2dc316422b8456 0x6ec283422d8116 0xd240f483968ecb 0x166c22282410696)) (q (w 0xd2425f4767879e 0xbbc1cb47698696 0x7a43b283b285df 0x144c1bf84450692) (w 0xfcc28084fb0c5e 0xfcc134838083d3 0x12c2b542c18582 0xfce0a88582872f))) (q (q (w 0xd2c1a482bb0501 0x166c33682c10682 0x12c4289865f0c5e 0xf3c12184ad095e) (w 0xb0621885d88503 0x15aa27dc05101e9 0x2dc33f4501816a 0x46608c80668ecb)) (q (w 0x1102160c2c10b3d 0xb3c1c5476b8646 0xe1c1b3844e8edb 0x156407086990716) (w 0x141c1d9476f8a52 0x3ec3b785d28ee3 0x175c07b81030202 0x1a1a3b7c0ff0a8a)))) (q (q (q (w 0x1c6a384c0a30e12 0x21c2a24773837e 0x154294862d0216 0x1c5a02cc05100b2) (w 0x164417447178822 0xef41974775881e 0x8b42ac432f8892 0x1d408581070a8a)) (q (w 0x16602c80f701ea 0x8b6289864f0d89 0xb0c2ee87170bb5 0x3ba362c3e707d6) (w 0xe2a077c2150c7e 0x142c2ed4717889e 0xfb41f585dd057a 0xb1434c42bd87ce))) (q (q (w 0x8dc11c8582858b 0xdfc1e6873a8d33 0x12c432f862f07ee 0x9cc1dd473b895e) (w 0xcec2e843bb8882 0xe123bbc0a3016a 0x29410947798c86 0x19e60d086788ef7)) (q (w 0xe1a3bec4150585 0x113a3bfc4ef0632 0x1e061c383890636 0x19e63be86790d71) (w 0x116a3c1c41508a1 0x5c1ff445b879a 0x19d4191829f0542 0x45c16e838b0712)))))))) (q (q (q (q (q (q (q (w 0x6dc0da85dd0a52 0x111200bc5d7035e 0x19d214fc3c106e2 0x19d424942a186aa) (w 0x190c33a838a86e3 0x19d21e0c36706d6 0x1e161c4838b06d6 0x1e1e1d781ff0eb1)) (q (w 0xa2e13c828b0e49 0x93c129858f0d99 0x1fe03f81da8e4b 0x76e0db83e30bb9) (w 0x1774294811d09dd 0x1e262eb81b7036a 0x8943c1836d0ab1 0x1084041478b843e))) (q (q (w 0xa7414d807308ae 0x19d4191831901ca 0xdb40898785070e 0x175c10f82250ab2) (w 0x39630a81a680e7 0x19141a080b50459 0xcbc10a4457816a 0x12842698513065f)) (q (w 0x762322c4ab095a 0x1aa41c08411075e 0x144c32f862f088a 0xaec25684af0962) (w 0xc2c36b851683b3 0xebc1d884430ece 0x90431481ff03d2 0x176c15d83cf03b2)))) (q (q (q (w 0xf9c1f585d90bba 0x89c2c085d50b7e 0x178421a85b10bc6 0x170c2e981030802) (w 0x8242c141e987da 0xe8c0154517840a 0x7a42b543b18762 0x5240d981a483d3)) (q (w 0x77c05880ad024e 0x18342508211042a 0xf0a058c179044e 0x5e41e780290502) (w 0x6dc12184ab09e2 0xfa42ed4029844e 0x16fc1f285dd0052 0x40c2d885e30baa))) (q (q (w 0x7a42cb85d30ad6 0xbb403781cc8293 0x144c109832d088e 0x186423d84a30c9e) (w 0xb6a037c341016a 0x136c120428185aa 0xffa176c103044e 0x4621e1c43f08b6)) (q (w 0x18b4193801b0046 0xcec0f782890882 0x95c1ae81d70d2a 0xf0c1db83b50d6a) (w 0xa04011c2c10bae 0x28c052868f0ab2 0x144434d85b10bae 0x176417681ff0162))))) (q (q (q (q (w 0x6bc0d885290e5a 0x176c0bc86690cd6 0x17442ea85bf07c6 0x5242e1804b00de) (w 0x15ac08181e90b2e 0x89c2f084350802 0xb040fc85d30bc6 0xcfc3bb40b18b62)) (q (w 0x18bc075828b0e6a 0x12c42ed8479098a 0xaec12184830956 0x174405885dd036e) (w 0x5242e1804b00de 0x15ac08181e90b2e 0x89c2f084350802 0xb040fc85d30bc6))) (q (q (w 0x7142c1406f8b62 0x19a40228529038e 0xa9c27540b1835e 0xeac2ac83c5069a) (w 0x14a407a81a50222 0x114051860d09e2 0x19a438084ab007e 0x5e411385d30486)) (q (w 0xf7416d83fe8233 0x102c14f8439079a 0x144c10881cb0b22 0x12ac25684a109e2) (w 0x175c0ff85170482 0x16c40bc82c1044e 0xf0c13783268293 0x164404683b70d62)))) (q (q (q (w 0x144c10881cb0d6a 0x69625584ad0942 0x44407a804d0e1d 0x9f426b80a30d0e) (w 0x174c2d885d10682 0x1b40de41e98582 0xbba036c2150422 0x1bf422382b9056e)) (q (w 0xa3a0dec37f06fa 0xcec03882d50062 0x2ec088868f0046 0xcfc1a6862b0ab2) (w 0x12843178511037a 0x9040f4806d094a 0x6c42948149034a 0x2c408c81b50366))) (q (q (w 0x170c2ec85db02f2 0x1cb41f184190b2e 0x17542df83e707ca 0x178c11385d303f2) (w 0x10042f084350b62 0x1512011c2c100de 0x2c60868031811a 0xb0403785d30046)) (q (w 0x3d405b87108047 0x904088809103fe 0xf3c02881d90dc6 0x170c2ed85290576) (w 0x174c1f683eb057a 0x17842d885e3044e 0x8c2ee82c100de 0xf441a483b080a3)))))) (q (q (q (q (q (w 0x76439a82930d46 0xfa42e185d90576 0x12c42ed84c50c5e 0x6dc12180290956) (w 0x17542df80510b2e 0x16c42f182270ba6 0x2c401185dd0bc2 0x8e16085d300de)) (q (w 0x1462ef842b0bb1 0xfcc0ee40238046 0x2c6044862c80df 0x16ac3ac827302d9) (w 0x1e0c139836e8233 0xeea0a4c5ab0eb2 0xe720b6c6490842 0x69609f842103da))) (q (q (w 0x1564052862b0ad5 0x6f616081f90b62 0x15fc25086bf0c99 0x1ae20ecc2430956) (w 0x18ec1fa833f079a 0x16ac3ac830b075e 0x12bc215865f0bbe 0x5242bf41e98486)) (q (w 0x17641c881d88293 0x1b020f7c21f03b3 0x1054392878306c6 0x8942ac857f04df) (w 0x175c2ec839103b2 0x176c0bc85dd036e 0xa2e27983c48513 0xf5c2ef87430e69)))) (q (q (q (w 0x12c428b842b0c5e 0x7a6160824303d2 0x156412281ff0291 0x7a410f82250e76) (w 0x17640db82bb0bc2 0xfa42cb85dd0b86 0x16c42eb83eb07c6 0x1bac1e686d48293)) (q (w 0x1b0418583af04e6 0x105439285ab0eb2 0x8dc104815103ba 0x177416085d70d32) (w 0x6f4377844083bb 0x1194120821303fe 0xcfc39a84e90966 0x10543be86790396))) (q (q (w 0xb0410f81dd0afe 0x170c2ec81450b62 0x8c0a485e107da 0x6f61f385dd0ba6) (w 0x1d620eec5d704dd 0x1e1c35441e9875e 0x138c259865f0482 0x156439a822509d2)) (q (w 0x1e0c0ee83cd067e 0x170c0de80510e5e 0xf9c0a283ed0bba 0x17842e981490b62) (w 0x1d642bf41bd8046 0xb0434c8209076e 0x7fc18585aa83bb 0x12ac19f824106fa))))) (q (q (q (q (w 0x129425086b90c5e 0x72c11d821107b6 0x15fc10f864d03a2 0x7640db85dd03ba) (w 0x178416085d90722 0x16c40de859702f2 0x174c01181490bb6 0x145c3ac41d9843e)) (q (w 0x105439786db07f6 0xb042ec82890afe 0x6f42cb81d90b62 0x8c2e981490bc2) (w 0x434018856a8047 0xb042e980230206 0x7b40f881fc8047 0x52630286288063))) (q (q (w 0x1e120dec04b0c31 0x170c0ecc2cf023a 0x3ac3b0804b0a52 0x8b20eec5d7016a) (w 0x15640e581ed868e 0x8b605a81dd0426 0x177c20283470de9 0x77411682130ab2)) (q (w 0x6fc33641dd816a 0xb4416985dd0a52 0x1e141c382b50cea 0xcfc1a385590226) (w 0x175c25786450cbe 0x10430d422d844e 0x47417285290f12 0x15641ac82950672)))) (q (q (q (w 0x128410a80a3014a 0x9be0bc85d70c1a 0x35422382f50399 0x11d428982130102) (w 0xd1c25584ad0942 0x7360eb86d28103 0xf6c33a85170935 0x1af2147c5d707b2)) (q (w 0x1b0214fc3e30722 0xa9e20a85d70e4a 0x1be160851700dd 0x11407a81170a51) (w 0x1c0433480a3007e 0x140438042bd844e 0x18fc30c42d1857a 0x15ac05a804b042a))) (q (q (w 0x176c0bc82d1002e 0xf941f185970b86 0xfd2168c22707ce 0x13c432f83bf0742) (w 0xf3c31484ab095e 0x19d4209844e85ab 0x14a408e80e10f0a 0x18f42ac82d5037e)) (q (w 0x170c2ed827d079e 0x175c1f683eb0bb2 0x8b216dc2d10bba 0x176c16a859b0656) (w 0x15ac28983e90bb2 0x12b411384d303ba 0x18a425584a108f2 0x177416d8597036e))))))) (q (q (q (q (q (q (w 0x1a1c040422d85a2 0x44c040c5450ab2 0x16c41c283890646 0x174421a82c103f2) (w 0xbb633a838685ab 0x14a408b82ef85a6 0x1a8c1d281a9008a 0x89c2eb82d5056a)) (q (w 0x10ac31484ab0c1a 0xb442ee81b70bb2 0x8c2f185d10bc2 0x44c1b942d58b62) (w 0x202195c38b0cf6 0x175c33a832306d6 0x10d416081f90b62 0x9c419540818ba2))) (q (q (w 0x1044040843d0cf6 0x10ac16a833f088e 0x15ac11685c30bb2 0x1284269851303ba) (w 0x18a425584ad08f2 0x177416d8597036e 0x8c2eb85d105a2 0x17842d885e3044e)) (q (w 0xeac27884908103 0x5e431481490956 0x17742ec85db036e 0xfb41f283e90b2e) (w 0xaf41cb86688293 0x9bc2bf41dd844e 0x118c076422d844e 0x1ad40e58211094a)))) (q (q (q (w 0x9040ff83c3076e 0xb7411684ab0a22 0x6d42b585290096 0x5e40ee81af002e) (w 0xf8c2cb85d90bb6 0x89c01182c107ce 0x5242e180810bc2 0x189a0eec5b10bc6)) (q (w 0x8b60db82118096 0x1143b983a50351 0xa841c5426f836e 0xd4c1c342a18712) (w 0xa84169844f0cea 0x9bc29481170543 0x183432f822d0ad6 0x6dc31484ab095e))) (q (q (w 0x175c1f585970bb2 0x8b60a485c3044e 0x14a408b86a70ad5 0x99c15f838906a2) (w 0xcfc1798291056a 0x166c222866d07ea 0x12bc23c85130cbe 0x16fc31484ab095a)) (q (w 0xca411383770baa 0x176c1e781490b86 0x8c2f08081045a 0x7742ee85e30b62) (w 0xa5408e85588293 0xcfc10980a3014a 0x144c362859b0396 0x12ac25684a10afe))))) (q (q (q (q (w 0x156214ac5d90bae 0x16c4011811d0d4e 0xbbc1c442bd88f2 0x6ec179877085a3) (w 0x1444110859b088a 0x175414a842b057a 0xf3c21a82270b02 0x178c2d8822d0bb6)) (q (w 0x15140db85970bb2 0x178404082a1023e 0x5240df85290bae 0x8b601181dd0bba) (w 0xa8411681170ad5 0x17740a481bf0a52 0x8c2eb808103ba 0xa9c02840818bc2))) (q (q (w 0x1461f3814507d6 0x15ac03987090429 0x119430d803f0096 0xe3c1e284f50932) (w 0xa7c13e81790bbe 0xa3c2e185d90bb6 0x8c16083e507c6 0x1ce2d885d10102)) (q (w 0x1bc416882d906d1 0x14a40de856b022e 0x11e4306865f04de 0x175c12184ab095e) (w 0x5243c5857e8293 0x5261f485c30bb2 0x176c0bc81ef0511 0x1cc2ee814903bb)))) (q (q (q (w 0x16c42f080510b2e 0x1ce2e880810046 0x177c23d838f0515 0x176414f827d037a) (w 0xf9414781790b86 0x5c2ee85db0ad6 0x1442cb81b703b6 0x16c42e880730bc2)) (q (w 0x5e04080230582 0xf12028c11f0f01 0x10ec13c86ed09ea 0x107c1c78737066e) (w 0x11340bc821f0bbe 0x17642ed84530d72 0xf9c1f1828f0b2e 0xd5c16085b10bae))) (q (q (w 0x145c0f483f480e7 0x1ae432f869f079a 0x90c2bf84af082a 0xf7c03741498582) (w 0x114c20f842105d6 0x52410f878b0d22 0x16c41f683eb0bb2 0x178403985dd06ae)) (q (w 0x1be0118081002e 0x114c20f83c7066d 0xd5c10f878b0d22 0xd5c2d885d90292) (w 0x5c2f080730bba 0x165c0ee80230102 0x8c2d8807300de 0x1be2f080170102)))))) (q (q (q (q (q (w 0x11341fe84370709 0x1e0a039c28f0706 0x4742ec857f0cf2 0x6dc29485970542) (w 0x6bc03985dd037e 0x5c1ab85e100de 0x20401182c10bae 0x1be0858544802f)) (q (w 0x1ce1b382d70f09 0xb44191806f0a51 0x178407b83870bae 0xb02040c023002e) (w 0x1dbc2b58149811a 0x1e142f041db802e 0x14a42ac8367089e 0x76c2a2810b020a))) (q (q (w 0x3dc01185d70102 0x109c2e64017802e 0x8642be821c8047 0x3b430a81aa8103) (w 0x77630180ea83b7 0x7a634983050719 0x18441c0830701b9 0x7be219863281bb)) (q (w 0x8b6217842d0bf1 0x1b1a137c0410c4d 0x6d413742798822 0xbf4139832684df) (w 0x3b2139c441087e 0x3c3ab42898096 0xa3e20a86c08517 0x148a14ac46107e9)))) (q (q (q (w 0x61a0e2c1c5038e 0x19a20c3c2170c96 0x1aca0e3c1b5008a 0x4a40fe429f836e) (w 0xa7c27287348253 0x157c11786008543 0x14942188530854f 0x7a605a81e8857b)) (q (w 0x14c2168c42f0bf9 0x10bc2f242d3885e 0x80e0ef820285ab 0x14c216bc1df0425) (w 0x176216dc537084a 0x1dd216ec57f045a 0x2406742eb825e 0x184c15340cf800e))) (q (q (w 0x109c31642a78482 0x32c24342ef89fe 0x4b409440cb819a 0xbce1a081e88253) (w 0x48e09281230355 0x4961eb82390e5d 0x8e6084810f0a3d 0xb72182c0890969)) (q (w 0x59400c432b83aa 0xcde39782dc8033 0x27c18e803d00bd 0x27e20a8166807b) (w 0x59e19f83cd0541 0x159a150c5230ee9 0x14f21a8c5af0096 0x15221aec103021a))))) (q (q (q (q (w 0xa821b3c5410862 0x170a008c0110e92 0xb542e840238046 0xb4616885e28543) (w 0x1ce216ac3110a91 0x20a1b4c0eb09aa 0x37e06f80e30606 0xc9a071c5230c99)) (q (w 0x1d642d582ff0772 0x16f405a85e68607 0x16f40bc85fe864f 0xd4405a85c486d7) (w 0xdbe07680e90096 0x13140d483ad0559 0xdce28184f90932 0xdde2fa842f0bb5))) (q (q (w 0x127a1c1c28d0251 0x10bc2ac438d816e 0x31c07a438f8aba 0x5c413a4397809a) (w 0x9d6046875482e3 0x1d1a1cec1110ec9 0xd9433e407780ee 0xa161c982848743)) (q (w 0x1d02137c10104dd 0x106c1d0425184a2 0xf604d803c8727 0x26e04980910255) (w 0x9da1c1c3830675 0xc6c277425984b2 0x2ac2f24277870e 0xd5c1c4431b8aba)))) (q (q (q (w 0x157435385708743 0x14c21d8c5b70757 0x18a0dcc5f70372 0x1b9a06cc06701b2) (w 0x112c19d43b78182 0xe4401c84e70eea 0x7543558219043a 0x3404a43bb801a)) (q (w 0xf0e1e68454877f 0x90a182c08d0609 0x23429d43c58c0a 0x40c2a843c7816e) (w 0x40c2b843d78212 0xe8c1d2863687b3 0x9601280628747 0x18e03d807d081d))) (q (q (w 0x1ee087810d0a39 0x146a03ec2870ce9 0x872143c1790c46 0x23410643a58302) (w 0xf7609b81330252 0x142a1efc3cd0b19 0x41c28e43f3857e 0x94c172803687eb)) (q (w 0x414085851e806f 0xfd61fa853a87f7 0xff629a810b0a99 0x10f40ff84110cc5) (w 0x118411f44058886 0x106e06286888827 0x16ea1fac3fb07e9 0x149c2de8555048e))))))))) (q (q (q (q (q (q (q (q (w 0x147a123c5b30b72 0xcb220fc10101f6 0x3fc29d432d816a 0x2ac11484d68843) (w 0x1662215c27d084b 0x89c0e3443787ce 0x11560bc81c68897 0x1ec2a3810b0a59)) (q (w 0x1294231860880f7 0x118e23d860888b7 0x115a241c39b0cf5 0xfac2cc44578946) (w 0x108607d84208923 0xa0c01d846909d9 0xb6408f838a88d3 0x156c07d856e823f))) (q (q (w 0x6dc11f43d787ae 0x14f40828550893f 0x9e425644218842 0x129631c875c84f3) (w 0x4aa26ac6fd0dfd 0x1d2c36c8035017a 0x139605e812e89af 0x1392275c39d0a7d)) (q (w 0x12942cd44e5817e 0x13b60c0812a894b 0xe2a277c3010905 0x1482278c2d9022e) (w 0x46227ac551020e 0x1d24071411982d2 0x1b6401a874a81c7 0x13fe301875c82d3)))) (q (q (q (w 0x13d2280c23502fd 0x191c36e441f883e 0x5e41a3842489eb 0x1cb4360442584fa) (w 0xd9620a836506ae 0x1cdc1c282530d6d 0x145e1f183e50736 0x16dc2b880f90ab9)) (q (w 0x1d8c29445258a92 0xc5418b84be8a6f 0xc5e1f68598862b 0x146a29fc29b08a5) (w 0x73a0eec0a503ba 0x39407641cf8186 0xefa28dc04101cb 0x57c14243bf800e))) (q (q (w 0x150606286ac850b 0x157e1c384f10e05 0x90c14f821f0785 0x13a427184b30cbe) (w 0xf0e15d81b70702 0xcea271c22f0eb9 0x1d410e457d8192 0x36c19d407583a6)) (q (w 0xe441dd8775047a 0x8520e9c6d903aa 0xe220c7c197031e 0xa220cbc117089e) (w 0x10e435a421d81fe 0x10e605e87748777 0x155a2bfc0ff01d1 0x87c119824101f6))))) (q (q (q (q (w 0x9f41f585da8b07 0xb022c9c1010b26 0x166e00b80c50e1e 0x17742cd85930ad5) (w 0x69c2cc87050146 0x57422e848b02f6 0x17410f81e5032a 0x11c4121824500b6)) (q (w 0x16042ea84b30932 0x5c15f83f1041e 0x57613e85db04fe 0x13dc01d84e30729) (w 0x794098848508d6 0x176201dc199048a 0x16a0bdc1a9074e 0x914237815f0076))) (q (q (w 0x125c30684ab0486 0xfdc1f5859702f6 0x132c28182ad0e36 0xafc2c085d502ba) (w 0x9f42ed827f04f6 0x15ac0a485448077 0xee01d81010216 0x1d2c0ff821f047d)) (q (w 0x17640a5859f0da2 0x6a400b82dd028e 0x132c0b984b30932 0x52615f82ab0992) (w 0x22c1ce80870c59 0x5763b7856a8297 0x21c045841b0c59 0x42407d85d30ad6)))) (q (q (q (w 0x52c2b5415f802e 0x174c08681030a8a 0x4140af85448207 0x1c3c33a84288297) (w 0x175c34480e10abe 0x5740a5855901ee 0x57c05c815c82bf 0x40c00b814b0ab2)) (q (w 0x174a05cc14b0ab2 0x40e05c8529021e 0x14a404581010ad5 0x2e4294806f0172) (w 0x944381827680df 0x141404b868c8297 0x174401d8148812f 0x177404b838706b2))) (q (q (w 0x165c2e181b50296 0x164316803f00ae 0x15642b580870e16 0x42c08381010a8a) (w 0x14a4081806f002e 0xee2eb80f70172 0x47a02cc31d0b55 0x18c3a7406f8642)) (q (w 0x12fa031c219081e 0x154a04bc30d061e 0xe4434b40b981f6 0x6040c186d10dee) (w 0x4d409981c88207 0x109c07d8560823f 0x1d74230829e8293 0x57608986848297)))))) (q (q (q (q (q (w 0xcf2058c08f0161 0x15ba0afc33b06ea 0x5ee1ae854701fe 0x1c0c070811d05d9) (w 0x60e18e809481c3 0xaba0cac1a307dd 0xe0a0d3c2890caa 0x14c20e4c007019a)) (q (w 0x1c5a10cc57104de 0x29c074423f8736 0x12ac2b8825188f2 0xbd43384277885e) (w 0x159437e84490332 0x11cc28880d701aa 0x15c42f680a704a2 0x1a84121815b0b16))) (q (q (w 0x109c217842d045e 0x10e2053c277068e 0x8cc0bf86d90722 0xca411681d5071e) (w 0xafc1564199814e 0x6660cc872084a3 0x75434b80790ee9 0x1bdc20b875e84ef)) (q (w 0x139406c86ab058e 0x14c42e4816509ae 0x1b443a686df02c2 0x15c43a980410096) (w 0x8b421785e1071e 0x16641c8803f0732 0x13941c740d9828a 0x17ea0b0c22d0e9a)))) (q (q (q (w 0x109c21781610ea6 0x15d20b0c22d04ee 0x7fc3a9824109b6 0x7ac14541658da2) (w 0x76c2b8416382c6 0x51c0b181030b32 0x1a0c10f817302ca 0xe6406c81610db2)) (q (w 0x8b40cc81ef04ee 0x29c1948427085e 0x82c1918442814f 0x10bc05385b681b3) (w 0xc2412d8248814f 0x12fc2228313077a 0xcc41a183450766 0x141c00182e3065a))) (q (q (w 0x62c22f81270986 0x1074314822102b6 0x193c28984cf0956 0x3a423d847d08f2) (w 0x2d4213842d0866 0x56c1014003844e 0x111420e8629031e 0x11ec23c85130956)) (q (w 0x17b42c584270866 0x10443048227085e 0xc2a4820b0ed6 0x162c39085e1042a) (w 0x17a405a85ed0b82 0x116c217822705e6 0xc22d82128007 0x10bc2b88227016a))))) (q (q (q (q (w 0xe40e980f48007 0xa8400185fc8207 0x18c2294003885e 0x49e1f2872880c7) (w 0x58603a819b00ed 0x1de3a580770255 0x1e40b083cb0d2d 0x79a03ac00d00ea)) (q (w 0x14e428f81618622 0x1c720b1c52d0a3a 0x15e429b81630082 0x32c0ff874c82c7) (w 0x7b425585c50b06 0x3ec074847b08f2 0x87c2ab85cf0ad2 0x75411980810146))) (q (q (w 0x15aa065c13f046a 0x15442b7853d02c2 0x15da0b0c4210cb2 0x15e40b181610cb2) (w 0xcd415982c70c86 0x164400f801b019e 0x10841c8869703aa 0x7fc1058095019f)) (q (w 0x16641c886b50c3e 0x1d406583ed07d2 0x8cc04081410272 0x32e09f823503aa) (w 0x314064809305d5 0x8d411980810196 0x20603a81d5027e 0x7dc01882c302ad)))) (q (q (q (w 0xcc08140318276 0x4ac34181d50a82 0x32417540cb8d06 0x24c01880cb018a) (w 0x49c040807503aa 0xfc1638066818b 0x27407d86270026 0x13740db826f0132)) (q (w 0x30c2cc811f0252 0x121c2c8877507da 0x12f42c484b5025e 0x19e03a809503aa) (w 0x81c368809f0bc1 0x33411e87750e92 0x1d404a8067017e 0x3140938081043e))) (q (q (w 0x282033c1d50062 0x1a2c04283610306 0x1b440e4801907c2 0x25410381d30eea) (w 0xfbc205839f0516 0xe435581810722 0x1d403386830256 0xc406281270102)) (q (w 0x824011401983aa 0x8242f040238b8e 0xe44205839f0016 0x1d340ea802307d2) (w 0xc61f687288047 0x643a681f10045 0x18a00cc1270102 0xf2c21183c90b22))))))) (q (q (q (q (q (q (w 0x4ec09c8209030e 0x8e3a5816903aa 0x19dc10683cb03e5 0x61c1f485c680c7) (w 0xe44061877480cf 0x23c03a81d5019e 0x2063a681ff0126 0x6dc07f860b0afd)) (q (w 0x2042e585690a86 0x5040bf819d0e5e 0x8c031820500ce 0x24c0ff80310b32) (w 0x28c03b874d011e 0x6436c81690e96 0x6616e81d5024e 0x7f2011c3b90775))) (q (q (w 0x54c10480318656 0x19e047830480c7 0xe4a040c4150811 0xf1c13a408584a6) (w 0x2761b686728133 0x10aa03bc16900ed 0x39c1b7409f868e 0x2fe07d81dc8143)) (q (w 0x45c00f826b0ed9 0x14e16780530566 0x5b2062c01f04d5 0x181c07540cb840a) (w 0x146a020c041036a 0x3341d240cf836a 0xb601680de8207 0x172206fc3cf0981)))) (q (q (q (w 0x185a08fc53108aa 0x4fe00b81278006 0x49a0a9c42f0971 0xf642f4412781ee) (w 0x58639f85e682af 0x1e0c35c81a10a45 0x13cc3a241638c9a 0x68435c416588f6)) (q (w 0x8bc2de41698f06 0xbc20b6c5630aaa 0x1c543b64181844e 0x60e39982cf00a6) (w 0x14b20c3c28d076d 0x62e11c855b020e 0x16ea0c7c2fd09dd 0x77c22f41998576))) (q (q (w 0xe0415c8768833b 0x9940c841a186fa 0x1e1416c80e08323 0x6d6105876a81c3) (w 0x9441d7802104b1 0x11b4263877300ba 0x860df82bf0cbe 0x5a02ec41502dd)) (q (w 0x104c1fb416f885a 0x74e19582168393 0xdf20eac2a50031 0x90c120837f0322) (w 0x11e423a84ab09be 0x1b0a0c8c22508f6 0x90c0c6806b03c2 0x12cc06b80d50482))))) (q (q (q (q (w 0x6d428e406b88ee 0x7e403581050316 0xb6c15e80d30a5e 0x143422384110806) (w 0x136426984650a22 0xd1c04f80ab0e72 0x7c4071406b845e 0x1e0c2d5805d0736)) (q (w 0x14ec084854680bb 0x356082855a813f 0x5a43c180a90475 0x1bc33740d783a2) (w 0x1760b4805c8213 0x1642d5867504e5 0x63c2274059882a 0x41c2a4853100de))) (q (q (w 0x4161f885ef020a 0x1142b884f10a61 0xfa42fa41078096 0x15742fe822f094a) (w 0x17bc33a838b01ee 0x62c1f285f68317 0x17da0c5c5ef0c86 0xfa42fa83e5094a)) (q (w 0xcfc0c5418d8bfa 0xd641ab835506a6 0x45c14485708317 0x12bc23c80210a62) (w 0xe2c07b84e30956 0x19d4083855d0bfa 0x9e421e40218bde 0x84082827109c6)))) (q (q (q (w 0xd5c2fe822f067e 0x62c2e483590aba 0x17bc33783550cea 0xed407b84048043) (w 0x8bc01085f70926 0x19bc2fe855d0cea 0x17bc1ab835906aa 0x24c0bd4021867e)) (q (w 0x17f4117855c820b 0x6c00f82b2820f 0x16dc01485fc8317 0x10bc2e085ed0bd2) (w 0x63e00b871906ee 0x190c00b81270715 0xe2407b813e824f 0x62c093831f052e))) (q (q (w 0x105c20a839f0c86 0x49c1f4850e824f 0x120a004c00905d2 0x24127831907ca) (w 0x2604982dd024e 0x1492067c101019d 0x14c402881d90cae 0x16640bc8021019e)) (q (w 0xddc2db85ef07da 0x24c00b842f0e3e 0x260ea800907d2 0x33e00b808f05a9) (w 0xcfc0b483e9031d 0x1d6c067862f06fa 0x5c309842f0962 0xf9400481d50e32)))))) (q (q (q (q (q (w 0x7fc16e8209040a 0x58a093c65d019f 0x105418181d104e6 0x75404782dd031e) (w 0x33c1f48391024e 0x174a067c3e50012 0x2406785e9085e 0x412067c3ed0b32)) (q (w 0x2600480cf011e 0x33e228869f0475 0x4161eb80f70715 0xec08283230291) (w 0x10841eb841f059e 0x2660868098820b 0x5b202ac0550b31 0x1222093c21f0436))) (q (q (w 0xe1a0a4c6130c62 0xb020b4c389058a 0x17a20c5c1f90866 0xa428441d18682) (w 0x190425e84a9093a 0x14ac035851e83b3 0x76e16a85e880d7 0x19ba0eec11709f5)) (q (w 0x77e3bf835506e2 0x3d20f0c0b70919 0x244275402d805a 0xd7404f83670126) (w 0xb7204fc07b0a8e 0x103c16e41e788ae 0x7be25d82dc83d7 0x3ee38f80fb071d)))) (q (q (q (w 0x3fe29080ff0a39 0x3fc08581010a79 0x37e07e80de81ff 0x109c1ad86cd0bf5) (w 0x15c42db80df0bfa 0xb3c06380cd0bd2 0x17d41598299056a 0x94c2ec83e904c2)) (q (w 0x13c00385ef049e 0x37e1f285f7051a 0x17642f086530459 0x53406685b681fb) (w 0x17a42ae85fd02be 0x16641f285f701fa 0x9b41f485f507da 0x1c130824d04d6))) (q (q (w 0x157406f82c70566 0x1724027828d0bde 0xd5c083818c81fb 0x1bc3bc8421067e) (w 0x98413580fd00a6 0xacc1f68599000e 0x17bc2ae80df058e 0x1e2e4804f051a)) (q (w 0xb72037c40b05b9 0x103416e40df8812 0x40620a82dc81fb 0xb72083c2e505b9) (w 0x101c16e414d85ce 0x7c620b82dc82bf 0xb720ebc1d705b9 0x1a5c16e41f38902))))) (q (q (q (q (w 0x80e35582dc83ef 0xb72103c6b905b9 0x163c16e4085810a 0x85636f82dc841b) (w 0xb7210dc2ff05b9 0x1a416e40a98152 0x88632682dc80d3 0xb72116c74d05b9)) (q (w 0x1d6416e422f89ce 0x5fe0bf82dc846b 0xb7211cc78305b9 0x106416e423b8b56) (w 0x9363ba82dc8493 0xb7212cc40105b9 0x73416e42658606 0xde01b82dc839b))) (q (q (w 0xb72092c12505b9 0x46416e426d8a02 0x9be34182dc8233 0xb72008c01105b9) (w 0x20416e4271851e 0x9e61b282dc8103 0xb7213fc4f505b9 0x7b416e428f8db2)) (q (w 0x1de03b82dc83db 0xb7203ac07505b9 0x38c16e42978dd2 0x58e0b182dc81c7) (w 0xb7202cc05905b9 0x1b2c16e405d80ba 0x35e06b82dc853f 0x14213bc27705b9)))) (q (q (q (w 0x8a419741098212 0x3a055c0ab068e 0x922007c1c30382 0x4ec06541c18722) (w 0x95c14e80708197 0x44c05d824a8387 0x92e38983868453 0x35604f810d01a9)) (q (w 0x95e3ae81b70529 0x4e009810f0b09 0x50c3ad842f0bad 0x1cd2087c141027a) (w 0x7ec110413d867e 0x5062f083910476 0x13e02782c70565 0x1104221815f0045))) (q (q (w 0x25400485e08047 0x54c058414380f2 0x2c603c8143011e 0xf940a1c4830bc1) (w 0x1c1c174824f05f6 0x10bc32b821882bf 0x57a11dc3ed0b32 0x43c027415f80f2)) (q (w 0x8a027c28d0476 0x1784192820b07da 0xefc083804f030e 0x2c40af81d5002e) (w 0x82c011404f821e 0xfb4130826b0bc2 0x13c03c801f012a 0x632011c721003f)))))))) (q (q (q (q (q (q (q (w 0x5b400b8599085e 0xbe41ab801907da 0xe1407b8113067e 0x1c8403c82a50716) (w 0x1f41ee404f8046 0x165203ec10f051a 0x49c1fd833f094a 0x4dc28484bd0742)) (q (w 0xcec13a81350266 0x3cc02b80f10312 0x166403e82b300a6 0x8a41f680c507ca) (w 0x13c383801907d2 0x1c840498079054a 0x5a027c10f0046 0xbec0a1405383aa))) (q (q (w 0x190c16682f700fb 0x13e087804f0592 0xb2c09086fb031d 0x31c07a829901ee) (w 0x93c03e40b1821e 0xac405886af05d2 0x13c03c81d507d2 0xfb42cc8023011a)) (q (w 0x24c03c815280fb 0x1f2029c0530046 0x1f6011805300ae 0x2c61c084cd0611) (w 0xba412782fb0905 0x63a03cc0790d5e 0x3d406280f70282 0x1e414680c70566)))) (q (q (q (w 0x15c2cc804f0bc2 0x8c03e83e903aa 0x1c841f2805307da 0x13e087835a8047) (w 0x1bca005c10f0015 0x43c2274053821e 0x1f6087873680af 0x142062c10f0781)) (q (w 0x43c3c24051821e 0x3ce087828a81e3 0x71201ec10f0079 0x43c3374121821e) (w 0x4ce0878702824f 0x4209bc10f0501 0x43c0cb4011821e 0x50e08781ce8283))) (q (q (w 0x58a071c10f01c5 0x43c0c1415f821e 0x38608780e082c7 0x5a202cc10f00b1) (w 0x43c0ef4169821e 0x61e087877e8307 0x1ca084c10f0211 0x43c0074073821e)) (q (w 0x62608781c2801f 0x92a0c6c10f0451 0x8ac120410f821e 0x65e102822c831f) (w 0x1702083c107052d 0x1dea0e1c5bf085e 0x18c07941c5844a 0x10bc00b40f3832e))))) (q (q (q (q (w 0x2e031800a839f 0x139412640638bc2 0x18c19580c3017a 0x18e0e982310466) (w 0x760c2801d0255 0x9c205ec39104c9 0xd5c13841d58436 0x2a0efc08502be)) (q (w 0x76c2ec400b832e 0x76e0e184b6832f 0x5c03481cd0c59 0x1b2034c42f0862) (w 0x1194121824102b6 0xc84099406d8966 0x44608884fa8453 0x46c087822902d1))) (q (q (w 0x5a60e1848e8237 0xaa114c1c308b1 0x70c002402b8386 0xa60e18028800b) (w 0x25a118c1c30629 0x70c0d040978386 0x6460e181908343 0x5a031c06304dd)) (q (w 0x39c08241c3841e 0x1ce0398186820b 0xb2001c0030385 0x8c19e400d801a) (w 0x17d2016c28d018e 0x6e432b8531050e 0x16dc2ae800707d2 0x166406080a3054a)))) (q (q (q (w 0x6400b842f07da 0xb4a003c3e5054a 0x185c05282250082 0x3ec38f8017071e) (w 0xa3400f833c814b 0xeaa003c007005a 0x7e1bf84e907a6 0x1942003c0070e41)) (q (w 0xfe2016c161064e 0x1da060c3730746 0x9a41424161845a 0x90c122848903ca) (w 0x189a0c3c4ab09be 0x1bf411581310326 0x11ec28984790956 0x5ac01340ed81da))) (q (q (w 0x1662013c06100ca 0x5f42cc4065835a 0x5ae11182428263 0x1b20abc42f02ad) (w 0x61c1fc417d8362 0xd2c1bf41878576 0x8c40d04193856e 0x64c100845f035b)) (q (w 0x5ac27c81868373 0x25c0d0416b8956 0x25c0b480ec830f 0x3fa076c30d06f2) (w 0x46e07b811b0e1a 0xb20b4c19101d5 0x16ba016c5cf0096 0xe440ea41918332)))))) (q (q (q (q (q (w 0x7a419f805d09fa 0x66608080170c2e 0x12ac312822909a9 0x11e41d6825f0a26) (w 0x2bc05081a708f6 0x16641a883690166 0xf8c2dc827d07ce 0x16bc2db857b0b6a)) (q (w 0x39c0cc85bd0682 0x6f41d481648143 0xf9c2cc836b005a 0xf8c2fe85cf0bfe) (w 0x79c231402d8332 0x1784050802d044e 0x6dc060402d8542 0x16ec2d780e706a2))) (q (q (w 0x16dc0c884910143 0x2ce17982d0815f 0x166418583c30e31 0x2cc08083eb00ba) (w 0x5c39381e9067e 0xb601685e1015e 0x2cc057c1d500b9 0x18d400b81e9067e)) (q (w 0xa842f0802d0722 0x2ce0e785e8805b 0xf54103402d805a 0x157432d816882cb) (w 0x5a607385ed0b16 0x61e2f681870bf9 0x5a619f836302d1 0xaec19f8363003d)))) (q (q (q (w 0x187408c8024803f 0x19940af82a30536 0x7c226839100ba 0xf9c08080cb07d6) (w 0x10440518514803f 0x7ac06f83390396 0x76c04b80b0804b 0x11c02480ad000a)) (q (w 0x6ec25182d6808f 0x3a428c809708f6 0x9417080470c1e 0x163419f83490696) (w 0xe442fa83cf09c2 0x7c168822707d6 0x37401f80430a62 0x10bc15d85ed0b16))) (q (q (w 0x39c31a80170e32 0x7e2f0802d07ce 0xed40af82090469 0xdc06b827f046e) (w 0xf8c0b484510722 0x6cc07640258202 0x5e420886690552 0xf8c39685f501be)) (q (w 0x10bc2c585ed067e 0x6740c34037844e 0x137c0ba815b0426 0x3bc28c86270946) (w 0xfe075847b08f2 0x17b401b83390146 0x37415c82b70b16 0xde113842f0096))))) (q (q (q (q (w 0x61c002825d0611 0x3b403684d109d2 0x5e433481b30362 0x162c2f683e30bea) (w 0x12c06e82b9056e 0xb8401f8227085e 0x941688227006e 0x162c15d82b70e32)) (q (w 0x7e421780dd0bda 0x166400b86350096 0xb412c85e1003e 0x140e785c8800b) (w 0x7c435d40058166 0x8c25381ea803f 0xe2434282de804b 0x88403f8080805b))) (q (q (w 0xfe0a88598806f 0x1662023c1550b31 0x68c10a4049828a 0x1fe388859880db) (w 0x1ad204bc1a30dc9 0x68c0fa40a38346 0x2c60d18586815b 0x166206ec1030b31)) (q (w 0x7742cc40df83c2 0x3a6276859881cf 0x1662007c00f0b31 0x22c25c40eb8222) (w 0x302043c397010e 0x474070408b808a 0x3dc062811a8183 0x43c02980f0818b)))) (q (q (q (w 0x9e40b240538226 0x21e08a808681db 0xde11081a5006d 0xf34317813d040d) (w 0x3be3ae814b0962 0x87c11c8167066d 0x2ec07540ef81de 0x1d4434082de81d7)) (q (w 0x14e4085854e8207 0x27429f802c821f 0x44c039409d86da 0x45630b803a8223) (w 0x42e299810b0a95 0x1ec2c2839d0ab5 0x24c048858480f7 0x46e0be84e88233))) (q (q (w 0x95208ec08d01a9 0x1a425c413d8436 0x1c840048007039a 0x1a61f483910bc2) (w 0x8e1c880230101 0x1a409f85e107d2 0x1c1c17c805c80d3 0x75c0a681ee80bb)) (q (w 0x4bc096806e828b 0x4040048007028a 0x5160ec8584825b 0x4b6096813d04e1) (w 0x1a409ec1570075 0x1a42f08105018a 0xdc2d640698e3e 0x16842d485a70052))))))) (q (q (q (q (q (q (w 0xc5c0c5859d0b46 0xde1f483910bc2 0x1292062c12d0bc1 0xa84217822703a2) (w 0x5c38c837705a2 0xc5c31a8145000e 0xdc06285e10012 0xdc04883e90722)) (q (w 0x2004c3e500d2 0x15741338291069e 0x95c2c68181078a 0x89c0bc8053036e) (w 0x10bc16885b7079e 0x8c00b83770e32 0x10d418b818b07d2 0xf9400480690bc2))) (q (q (w 0x46404c86e08003 0x34c048838d0026 0x2607b8093023a 0xfd4009c20b03c5) (w 0xde07b805302c6 0x1c048812f0049 0xfa40118093006e 0x1a40c586f90012)) (q (w 0x1c7a000c0010bc2 0x1e0008721000a 0x1639080010009 0x7ec05e827302bd) (w 0x32c1c8806f011a 0x14c2004c4910202 0x1304285838f01d6 0x16dc2e483cf0576)))) (q (q (q (w 0x4217837705a2 0x1c842f08009002e 0x1382011c491000e 0x16dc2e482270682) (w 0x10bc1bb82d10542 0x5c00084910046 0x1c39085e10012 0x260008726800f)) (q (w 0xdec18783070055 0x12c41e8862f0912 0x89c31484c50296 0x17b4014829302d6) (w 0x10bc16885b70b16 0x6dc00482bb01de 0x1c00b85e1086a 0xec2003c0b30e32))) (q (q (w 0x94c0c440098182 0xb40ae8389011a 0x8e08983590176 0x24c04880c70971) (w 0xd5c06b402581ce 0x25402381fc8053 0x2e40e281ff0396 0x11e41c784a30956)) (q (w 0x24060810908f6 0x17840c585a50b6e 0x87c1ef40098ae2 0x17f41ac8239040e) (w 0xafc05f850b0aba 0x2429881bf0086 0x124402485f5039a 0x15c42db85c90bc2))))) (q (q (q (q (w 0x40c581cf0b4a 0x9c2004c719000e 0xe44001802b810a 0x73c2db85e10922) (w 0x14c2004c0070012 0x16dc2e4802507e6 0xddc014842f05a2 0x1244000818d002e)) (q (w 0x178439087190092 0x1aa012c009000e 0xe44015402d87e6 0x1884032402b8922) (w 0xbc01a873300be 0x1540738117011a 0x24c0e784b8806b 0xde089809101be))) (q (q (w 0xddc1c780ab05a1 0x134c28982470542 0x90425584ad0942 0x1fc06881ff01ce) (w 0x9401b802b02da 0x178439084910012 0x3c01a4043800e 0x17240168718801f)) (q (w 0x5c1bb82d1085e 0x18d41c88249001e 0x2401b80010056 0x942f087210922) (w 0x244021400f800e 0x263908009001e 0x16dc29382bf0141 0x42dd85670b5e)))) (q (q (q (w 0x10bc10c400f8012 0xd6411c8017043e 0x862012c5e10182 0x17f2015c42f044e) (w 0x5c217802b004a 0x242f080c1001e 0x13fc1d8400f800e 0x5c1c7842f044a)) (q (w 0x18d400780090e32 0x89410885c8801f 0x1c641c7842f036e 0x1c00080c1002e) (w 0xae2f086350012 0x14c4228821f0081 0x10bc05a810106da 0x178400b82a10006))) (q (q (w 0x1c31a802b014a 0xe38f800f0012 0x72c0f681ef0bf9 0xc6c250821300f2) (w 0xe5c25584ad0542 0x16dc32b84b90eba 0x5c38c838f085e 0x45c06080930122)) (q (w 0x178439080030012 0xafc045400f800e 0x42d785b70a4e 0x96c13d84688057) (w 0x944155871b00b6 0x5dc262865f08da 0x119c25584af02ea 0xafc022875d038e)))))) (q (q (q (q (w 0x89c04e85fc805b 0x179400b802d043e 0x10d406981130046 0x14c400485790056) (w 0x17840e785c9001e 0x400387210006 0xa0c0ac87308007 0x94438d8263002a)) (q (w 0x12ac25784c50cbe 0xc32b875d08ce 0x1142bc84350316 0x73c2e4800f0a62) (w 0x17dc00480010bc2 0x8e40b64003839e 0x49c1c34007843e 0x502004c11709e2))) (q (q (w 0x2418c831f024e 0x3e09e80028013 0x6d40288301047d 0x3c07084210646) (w 0xc37c85e101ee 0x82c081400f8316 0x107c07f80f10646 0x178407b8001029e)) (q (w 0x3c0c580030df2 0x244086807a801f 0x23404f80d501a6 0x560c586f90126) (w 0x5c418c805700c1 0x9a015c43f0882 0x7c408080570e66 0x13433f802f0056)))) (q (q (q (w 0x38400480910252 0x8fa013c093011a 0x3f2015c1f10876 0xac016c07903f6) (w 0x62c37c8009004e 0x3dc2f0800f002a 0x24c09440278006 0x4cc14e8071016e)) (q (w 0x244009875105be 0x43a015c0f10e7a 0x87c208849f0d92 0x1a34006833f005a) (w 0x440928135016e 0x814041820903fe 0x3c439e80910056 0x3dc00983fd006e))) (w 0x5400080270046 0xc37c85e1001e 0xd8316 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1695930),(1,16107651104),(2,123157784821791),(3,1121517265977835581),(4,1121520016971522193),(5,1121499123834781831),(6,1080993115668717702),(7,16107651230),(9,1121520014555611289),(10,15033688097),(11,1523798),(12,12550856782),(14,1058448728246247570),(15,136903493353625),(16,9187491980134247612463),(18,76472860111849048178401327),(19,16107651217),(20,76473745587111228199067804),(21,41377089704245667092390085027163250832),(24,102816686727334),(27,8301872603315974676526),(29,704545),(30,75263638950656312859541643),(31,100616656707630),(35,100616522227758),(39,139103053766856),(44,1139547609755123896),(46,1139547609553854610),(49,102816619511965),(50,792727004046802990),(51,100615582728222),(54,842274297670336559),(57,1121528813467205789),(58,12550856851),(59,103366643867782),(60,136905305571539),(62,1085491220020134100),(64,139104932872402),(67,986375739837390950),(75,9187564044321865908271),(77,100616790859914),(81,828762948696866863),(83,5829734127279257632800),(84,1139547610090528951),(86,1053936882281472047),(87,1139547610090799322),(88,8633918497493259206703),(96,136904298438801),(103,9335151500564874297500),(107,9335174021863827759260),(108,1121523865665069209),(110,986391134677852206),(112,1121520013012082833),(113,1139547607003398312),(114,1771099123350495289358),(116,842267148361449518),(118,1139547611097555169),(120,1121520016233332893),(121,9187320822454533054599),(124,2213875024314985848857),(125,10604478497),(127,86871620321313),(128,16980582645),(131,136904366055637),(133,1053925885352951841),(135,1134990678645768225),(136,1121528813467197597),(138,12482723873),(141,58654497756310373103638112957756686368),(143,510074821463145431833873080352),(144,1085466478256726161),(145,166029410197518),(148,828762946549137542),(149,94018043199622),(152,102815948431406),(154,95117554827398),(155,132505379938449),(158,15033679905),(159,1135026965348335648),(161,8080516178031825715357),(164,34155733468823775514845216),(169,80273610948695),(171,123155906224161),(175,9335174021863827734696),(176,103366643876023),(182,138550948626493),(183,1523827),(189,123155906756641),(191,1058449279075934381),(193,1121528813467689120),(197,55),(199,1012731670813146644380595273760),(201,12987070831176561827872),(202,131957100494895),(203,123155503693913),(214,8276094665860160089348510792810521),(220,479138343840596640478122039811007288967193),(224,136904902631605),(227,2914855805465093472273),(228,4169450593402606780464),(230,124259512279187),(231,1523815),(233,103366643867818),(239,626472924366164551718386696360),(247,139104932741298),(249,1121515066820493479),(251,124258908332215),(257,1058448729051447435),(262,15168413909),(270,1288072927291629593),(272,139104932872370),(279,134155586724023),(292,136904365760693),(306,76473745587110676094328984),(310,1139539910891856045),(311,102816619511962),(312,1139547610090782932),(315,124259445203127),(316,1139547611097473245),(324,1288072927291637791),(327,103366643867802),(335,1058466321506164875),(336,1785946),(339,96723363809133159824875552),(360,2064508),(375,136349240868998),(405,12550856883),(443,1917034),(455,1277980),(456,1917155),(462,87421711687819),(479,10604445835),(482,2213825487468602114080),(506,85772108693537),(510,1080947483117223969),(528,86871888822305),(530,37782879876059936313434141),(532,2031798),(539,1974318),(549,37781846714259027175669777),(572,3383583),(584,1925166),(586,3481903),(589,9335174030110500782264),(651,9187564039927376863448),(672,1058448728715944075),(700,131951059410991),(702,990912328102273183),(752,248),(761,16644292638),(777,1441214006924009504),(787,270242368069033998),(794,1523770),(811,102265051201597),(816,1441182670238515217),(819,11806479189566281744401),(837,1103503417425625244),(846,124806851977354),(848,1441220603993653277),(850,986391685037965471),(871,3579082729847909646365),(892,1490998),(911,1294366),(912,182),(913,12987070831177165439005),(917,986391134678106271),(918,1974499)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x42c11383cf0391 0xe440ef8115021e 0x8240ff80f1056a 0xdc2bc802b040a) (w 0x407b801307fa 0x1be42f0800f002a 0x46013818b0006 0x3c00880930019)) (q (w 0x4c1fa818b0df2 0x17840078015004e 0x62c00186f901ee 0x1f2006c4370007) (w 0x4fc2178021003e 0x1c84105849b002e 0x178400680050646 0xf8c2fa400f8006))) (q (q (w 0x14c433382d08023 0x16dc2f080c1004a 0x152410e84790956 0x4002842f0b92) (w 0x4e00b800f001a 0x1c07c81790021 0x17840108013071e 0x10bc2a485b70006)) (q (w 0x3c00b800d000a 0x9e41c880ae800f 0x14003813f01da 0x1638f85e10006) (w 0x55a003c1930359 0x3dc01d80fb00e6 0x1600185e1000a 0x3e391811b0d9d)))) (q (q (q (w 0xd8c0af820904c9 0xe740a940118492 0x112c29840138126 0x234009801105a2) (w 0x38a008c5c9039a 0xed410483ff07b6 0xd7c027812100b2 0x4dc12480d70442)) (q (w 0x65c007401f820e 0x7c168834d010e 0xe3c32b81c70a62 0x17242f481790022) (w 0xddc21785b70bda 0x62c21b872d002e 0x5bc39083e30002 0x178400280150006))) (q (q (w 0x4602e8080801f 0x33c396820d04e1 0x17841f181c10202 0x4200fc7210006) (w 0x462f080030e5a 0x17240e380130a61 0xb442178179044e 0xc1f1801706ee)) (q (w 0x2440088635002a 0x1c840028001001a 0x10942db4011801e 0xb441c7842f0b92) (w 0x400b82a106ee 0x7c001801387c6 0x3e006800f0022 0x18d40e7811f06ed))))) (q (q (q (q (w 0x3dc396802902da 0x4441f181830012 0x14390800d001e 0x600080030bc2) (w 0x400f80130019 0x1784002800f0222 0xe10780018006 0x2002c1850001)) (q (w 0x30c0004009819a 0x3e0648000801b 0x2008c2170001 0x4c400040138656) (w 0x5e0fb8000802b 0x200fc2030001 0x2a4000402180da 0x9611780008047))) (q (q (w 0x2013c1d30001 0x5fc00040298062 0xb605880008057 0x2017c26f0001) (w 0x50c00040318a82 0xde2be8000806b 0x29a01dc28f0001 0x6400040038006)) (q (w 0x10606e80008033 0x2021c0770001 0x1d400040458d4a 0x13614f80008093) (w 0x2027c2770001 0x1cac000405184da 0x156074800080a7 0x202bc0f30001)))) (q (q (q (w 0x18c000400b8016 0x7600e800080b3 0xa2000c1610001 0x15201fc209007e) (w 0xe4400a8057039a 0x5639085e10922 0x67c023801b00c9 0x924020823d026a)) (q (w 0x4c01181cd004e 0x178401f8015006a 0x5639084910722 0x124400dc391009d) (w 0x3fa00ac721002a 0x52013c4210182 0x5cc0084035832a 0x4c31380e5043e))) (q (q (w 0x6cc0dc818e8023 0x12ac26f80070362 0xfe1058028800f 0x144024800b0129) (w 0xa2400a40418e42 0x1042f040478032 0x6ac0b980588083 0x4ec09c8147047a)) (q (w 0x5401080290002 0x10c00585e080a3 0x7fc120821f0056 0x11e424a84ab00a2) (w 0x64025804708fe 0xf8c2b9400b802a 0x5400c83110292 0xae2b7853d0ad6)))))) (q (q (q (q (q (w 0x6dc02c81730789 0x51c10f8573047a 0x41f1813b0272 0xac0ff80210052) (w 0x1c8400a817b0016 0x3042f040218082 0x184c33082a70a6a 0x1254255805103fe)) (q (w 0x12c023847f08f2 0x10438f8019002a 0xae390802107c6 0x3ec07f80e10bc1) (w 0x86010802b01ee 0xa2015c3910045 0x184c0d481ff028e 0x1782014c015036e))) (q (q (w 0x1c8401080418056 0x17c4003801080ab 0x154168854d0bd6 0x11e425580290246) (w 0x12c023847f092a 0x54390817b0032 0x87c006803a800f 0x7fc3508241071e)) (q (w 0x1c3968051009e 0x54025805505a2 0x12ac23f84950032 0x1c840bd804708f2) (w 0xefc01640078e3e 0x145a006c013002a 0x8c19980510876 0x1cb400b8025009e)))) (q (q (q (w 0x11c23f8495006a 0x840068007004e 0x1c8400c80150096 0x14a003c71f0bc2) (w 0x92006c0130136 0x3d406d868b0722 0x66c01c80ad006e 0x340298045003e)) (q (w 0x4c0038015001e 0x1a74027400d8e42 0x1c8400980070062 0x34390801b001a) (w 0xa9400c8720800f 0x23c0944007800e 0x1c105804d0092 0x3e214800d8e42))) (q (q (w 0x134024808f05dd 0x36003800d001e 0x1784009807903dd 0x8f2006c721001a) (w 0x7409d813900b2 0x22404780430146 0x1c00a820b007e 0x2c2f9400f8026)) (q (w 0xf8c390800d001e 0x224047812a8017 0x1c8402c8005000e 0x1c82002c00b01f6) (w 0x142005c0050082 0x125402580070416 0x5400c804708fe 0x2e2f087210016))))) (q (q (w 0x14840d7803d03e5 0xcc0cd81c7078a 0x51c00a800702e6 0xc2b6400d843e) (w 0xb44006802f0012 0xac03380010ad6 0x14003820b007e 0x1c8400585f30032)) (q (w 0x25c0ca4001827a 0x5401f80d9011e 0x178400c82a5000e 0x600280010e42) (w 0x1c000808d0e41 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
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
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h59 h75 h95 h96 h97 h107 h111 h115 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u32 Z1406 32),Z2912,Z4164⟩,⟨Z460,Z1874,Z3465,Z460⟩,⟨(R u32 Z785 32),(R u98 Z2160 98),Z3831,(R u32 Z785 32)⟩,⟨Z1063,(R (R Z2460 u47 47) u64 64),(R Z3995 u107 107),Z1063⟩⟩,⟨⟨Z141,(R u32 Z1501 32),Z3004,Z141⟩,⟨Z617,(R u98 Z1949 98),Z3589,Z617⟩,⟨(R Z829 u96 96),Z2267,Z3897,(R Z829 u96 96)⟩,⟨(R u82 Z1120 82),(R u59 Z2596 59),Z4041,(R u82 Z1120 82)⟩⟩,⟨⟨Z308,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z3120 u123 123) u128 128),Z308⟩,⟨Z653,Z2028,Z3661,Z653⟩,⟨(R u82 Z912 82),Z2332,Z3923,(R u82 Z912 82)⟩,⟨Z1211,(R (R Z2722 u55 55) u61 61),(R Z4091 u115 115),Z1211⟩⟩,⟨⟨Z401,(R (R (R Z1796 u97 97) u107 107) u115 115),Z3335,Z401⟩,⟨Z719,Z2064,Z3759,Z719⟩,⟨(R u82 Z997 82),Z2364,Z3959,(R u82 Z997 82)⟩,⟨(R u18 Z1296 18),Z2802,(R Z4122 u107 107),(R u18 Z1296 18)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1429,(R (R Z2959 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u75 Z541 75),Z1887,Z3491,(R u75 Z541 75)⟩,⟨(R u32 Z793 32),(R (R Z2192 u11 11) u47 47),Z3854,(R u32 Z793 32)⟩,⟨Z1075,(R (R Z2485 u111 111) u128 128),Z4004,Z1075⟩⟩,⟨⟨(R u1 Z205 1),Z1510,(R u63 (R u59 Z3025 59) 63),(R u1 Z205 1)⟩,⟨Z625,(R (R Z1979 u47 47) u55 55),Z3613,Z625⟩,⟨(R u82 (R u65 Z859 65) 82),Z2276,(R Z3907 u107 107),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u59 Z2608 59),Z4046,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z318,(R u34 (R u1 Z1666 1) 34),(R (R Z3201 u61 61) u64 64),Z318⟩,⟨Z660,Z2042,Z3686,Z660⟩,⟨Z924,Z2341,(R Z3934 u115 115),Z924⟩,⟨(R Z1230 u96 96),(R u119 Z2730 119),(R Z4108 u115 115),(R Z1230 u96 96)⟩⟩,⟨⟨Z405,(R u34 Z1813 34),Z3373,Z405⟩,⟨(R (R (R Z747 u11 11) u31 31) u47 47),(R (R Z2112 u97 97) u107 107),Z3764,(R (R (R Z747 u11 11) u31 31) u47 47)⟩,⟨(R u82 Z1007 82),Z2369,Z3969,(R u82 Z1007 82)⟩,⟨(R u18 Z1303 18),(R u127 (R u119 Z2846 119) 127),(R Z4135 u115 115),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1469 u31 31) u61 61),Z2965,(R u65 Z31 65)⟩,⟨(R u75 Z550 75),(R u34 Z1916 34),Z3517,(R u75 Z550 75)⟩,⟨Z805,Z2230,Z3873,Z805⟩,⟨(R u18 Z1088 18),(R (R Z2537 u97 97) u115 115),Z4010,(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1532,(R u63 (R u59 Z3036 59) 63),(R u65 Z227 65)⟩,⟨Z632,(R u119 Z1987 119),Z3618,Z632⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2302 u47 47) u61 61),(R Z3912 u115 115),(R u18 (R Z900 u2 2) 18)⟩,⟨(R u32 Z1184 32),Z2653,(R Z4054 u107 107),(R u32 Z1184 32)⟩⟩,⟨⟨Z334,(R u98 Z1737 98),(R (R Z3226 u125 125) u128 128),Z334⟩,⟨Z669,Z2051,Z3724,Z669⟩,⟨Z948,Z2351,Z3940,Z948⟩,⟨Z1265,Z2767,(R Z4114 u107 107),Z1265⟩⟩,⟨⟨(R u75 (R u65 Z434 65) 75),(R u98 Z1837 98),Z3399,(R u75 (R u65 Z434 65) 75)⟩,⟨(R u75 Z755 75),(R u34 Z2132 34),Z3801,(R u75 Z755 75)⟩,⟨(R u82 Z1012 82),Z2375,(R Z3975 u115 115),(R u82 Z1012 82)⟩,⟨(R u82 Z1325 82),Z2859,Z4145,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z1496 u95 95) u125 125),Z2995,(R u65 Z117 65)⟩,⟨(R u75 Z597 75),(R u98 Z1942 98),Z3543,(R u75 Z597 75)⟩,⟨Z814,Z2261,Z3879,Z814⟩,⟨(R u18 Z1095 18),(R u98 (R u82 Z2577 82) 98),(R Z4028 u115 115),(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1546,Z3112,(R u65 Z239 65)⟩,⟨Z647,Z2016,Z3633,Z647⟩,⟨(R u82 Z906 82),(R (R Z2325 u111 111) u125 125),Z3917,(R u82 Z906 82)⟩,⟨Z1192,Z2693,Z4060,Z1192⟩⟩,⟨⟨Z343,Z1746,Z3317,Z343⟩,⟨Z711,Z2055,Z3741,Z711⟩,⟨(R u18 Z974 18),Z2359,(R Z3950 u107 107),(R u18 Z974 18)⟩,⟨Z1280,Z2793,(R (R Z4118 u107 107) u115 115),Z1280⟩⟩,⟨⟨(R u75 (R u65 Z447 65) 75),Z1852,Z3460,(R u75 (R u65 Z447 65) 75)⟩,⟨Z778,(R u98 Z2148 98),Z3826,Z778⟩,⟨Z1038,Z2446,Z3984,Z1038⟩,⟨Z1341,(R (R Z2884 u55 55) u64 64),(R Z4155 u115 115),Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z1418,(R u59 Z2916 59),(R u1 Z12 1)⟩,⟨(R Z509 u66 66),Z1875,Z3467,(R Z509 u66 66)⟩,⟨(R u32 Z787 32),(R u98 Z2161 98),Z3832,(R u32 Z787 32)⟩,⟨Z1064,Z2472,(R Z3996 u107 107),Z1064⟩⟩,⟨⟨Z172,(R u32 Z1502 32),Z3017,Z172⟩,⟨Z618,(R u98 Z1950 98),Z3591,Z618⟩,⟨(R u18 (R u1 Z833 1) 18),Z2268,Z3899,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1129,(R u59 Z2602 59),Z4042,Z1129⟩⟩,⟨⟨Z309,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z3122 u123 123) u128 128),Z309⟩,⟨Z654,Z2031,Z3670,Z654⟩,⟨(R u82 Z914 82),Z2335,Z3928,(R u82 Z914 82)⟩,⟨Z1214,(R (R Z2724 u55 55) u61 61),(R Z4103 u107 107),Z1214⟩⟩,⟨⟨Z402,(R u34 Z1802 34),Z3337,Z402⟩,⟨Z721,Z2077,Z3761,Z721⟩,⟨(R u82 Z998 82),Z2365,Z3960,(R u82 Z998 82)⟩,⟨(R u18 Z1297 18),(R u127 (R u119 Z2834 119) 127),(R Z4123 u107 107),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1430,(R (R Z2960 u123 123) u125 125),(R u65 Z26 65)⟩,⟨(R u75 Z543 75),Z1892,Z3495,(R u75 Z543 75)⟩,⟨(R u32 Z794 32),Z2223,Z3861,(R u32 Z794 32)⟩,⟨(R u18 Z1077 18),(R (R Z2486 u111 111) u128 128),(R Z4005 u115 115),(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u32 Z1513 32),(R u63 (R u59 Z3029 59) 63),(R u1 Z207 1)⟩,⟨Z628,(R (R Z1982 u47 47) u55 55),Z3614,Z628⟩,⟨(R u82 (R u65 Z862 65) 82),Z2285,Z3908,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u59 Z2609 59),Z4048,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z320,(R u34 (R Z1729 u2 2) 34),Z3222,Z320⟩,⟨Z663,Z2044,Z3688,Z663⟩,⟨Z935,Z2343,Z3935,Z935⟩,⟨Z1235,(R u119 Z2739 119),Z4110,Z1235⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1827 98),Z3378,(R u1 Z414 1)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2114 u97 97) u107 107),Z3793,(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1008 82),Z2370,(R Z3970 u107 107),(R u82 Z1008 82)⟩,⟨(R u82 Z1316 82),(R u127 (R u119 Z2847 119) 127),Z4137,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z1470 u31 31) u61 61),Z2989,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u75 Z555 75),(R u34 Z1918 34),Z3536,(R u75 Z555 75)⟩,⟨Z807,Z2232,Z3874,Z807⟩,⟨(R u18 Z1089 18),(R u34 (R u18 Z2557 18) 34),Z4014,(R u18 Z1089 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1534,(R u63 (R u59 Z3037 59) 63),(R u65 Z232 65)⟩,⟨Z633,(R Z2006 u111 111),Z3619,Z633⟩,⟨(R u82 Z901 82),Z2309,Z3913,(R u82 Z901 82)⟩,⟨(R u32 Z1187 32),Z2671,Z4055,(R u32 Z1187 32)⟩⟩,⟨⟨Z335,(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),Z335⟩,⟨Z671,Z2052,Z3733,Z671⟩,⟨Z951,Z2356,Z3942,Z951⟩,⟨Z1273,Z2778,(R Z4115 u107 107),Z1273⟩⟩,⟨⟨(R u65 Z437 65),(R u98 Z1839 98),Z3451,(R u65 Z437 65)⟩,⟨(R u75 Z761 75),(R u34 Z2134 34),Z3803,(R u75 Z761 75)⟩,⟨Z1023,Z2380,Z3977,Z1023⟩,⟨(R u82 Z1329 82),(R (R Z2880 u55 55) u64 64),Z4152,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z1497 u95 95) u125 125),Z2997,(R u75 (R u65 Z125 65) 75)⟩,⟨(R u75 Z598 75),(R u98 Z1943 98),Z3553,(R u75 Z598 75)⟩,⟨Z816,Z2262,Z3881,Z816⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2583 82) 98),Z4030,(R u82 Z1107 82)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1547 u96 96),Z3113,(R Z272 u2 2)⟩,⟨Z648,Z2019,Z3635,Z648⟩,⟨(R u82 Z907 82),(R (R Z2326 u111 111) u125 125),Z3918,(R u82 Z907 82)⟩,⟨(R u32 Z1197 32),(R Z2696 u115 115),Z4061,(R u32 Z1197 32)⟩⟩,⟨⟨Z377,Z1751,Z3318,Z377⟩,⟨Z713,Z2056,Z3745,Z713⟩,⟨(R u18 Z981 18),Z2361,Z3952,(R u18 Z981 18)⟩,⟨Z1282,Z2794,(R Z4119 u107 107),Z1282⟩⟩,⟨⟨(R u65 Z449 65),Z1854,Z3462,(R u65 Z449 65)⟩,⟨(R u32 Z780 32),(R u98 Z2151 98),Z3827,(R u32 Z780 32)⟩,⟨Z1048,(R (R Z2456 u47 47) u64 64),Z3985,Z1048⟩,⟨(R u75 Z1370 75),(R u119 Z2886 119),(R Z4156 u115 115),(R u75 Z1370 75)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1424,(R u59 Z2928 59),(R (R u1 Z18 1) u2 2)⟩,⟨(R Z510 u66 66),Z1877,Z3488,(R Z510 u66 66)⟩,⟨(R u32 Z789 32),(R u59 Z2173 59),Z3848,(R u32 Z789 32)⟩,⟨Z1069,(R (R Z2482 u111 111) u128 128),Z4000,Z1069⟩⟩,⟨⟨Z184,(R u32 Z1503 32),(R u63 (R u59 Z3023 59) 63),Z184⟩,⟨Z621,Z1958,Z3595,Z621⟩,⟨(R u18 (R u1 Z836 1) 18),Z2269,Z3901,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u59 Z2603 59),(R Z4044 u115 115),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z310,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z3199 u61 61) u64 64),Z310⟩,⟨Z658,Z2039,Z3680,Z658⟩,⟨(R u82 (R Z916 u66 66) 82),Z2337,(R Z3929 u107 107),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1224,(R (R Z2726 u55 55) u61 61),Z4104,Z1224⟩⟩,⟨⟨Z403,(R u34 Z1810 34),Z3339,Z403⟩,⟨Z723,Z2096,Z3762,Z723⟩,⟨(R u82 Z999 82),Z2367,Z3962,(R u82 Z999 82)⟩,⟨(R u18 Z1299 18),(R u127 (R u119 Z2840 119) 127),(R Z4127 u115 115),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1446 u96 96),(R (R Z2961 u123 123) u125 125),(R u65 Z28 65)⟩,⟨(R u75 Z544 75),Z1893,Z3496,(R u75 Z544 75)⟩,⟨(R u32 Z796 32),Z2224,Z3866,(R u32 Z796 32)⟩,⟨(R u18 Z1082 18),Z2488,(R Z4006 u115 115),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u32 Z1515 32),(R u63 (R u59 Z3030 59) 63),(R u65 Z221 65)⟩,⟨Z630,(R (R Z1983 u47 47) u55 55),Z3615,Z630⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2299 u47 47) u61 61),Z3909,(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1176 u95 95),(R u59 Z2614 59),Z4049,(R Z1176 u95 95)⟩⟩,⟨⟨Z328,(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),Z328⟩,⟨Z664,Z2045,Z3716,Z664⟩,⟨Z936,Z2345,Z3936,Z936⟩,⟨Z1259,Z2753,Z4112,Z1259⟩⟩,⟨⟨(R u1 Z423 1),(R u98 Z1828 98),Z3395,(R u1 Z423 1)⟩,⟨(R (R (R Z749 u11 11) u31 31) u47 47),(R u34 Z2125 34),Z3794,(R (R (R Z749 u11 11) u31 31) u47 47)⟩,⟨(R u82 Z1009 82),Z2371,Z3971,(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R u127 (R u119 Z2852 119) 127),(R Z4141 u115 115),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1471 u31 31) u61 61),Z2992,(R u1 Z104 1)⟩,⟨(R (R u75 Z560 75) u107 107),(R u98 Z1932 98),Z3540,(R (R u75 Z560 75) u107 107)⟩,⟨Z808,Z2236,Z3875,Z808⟩,⟨(R u18 Z1093 18),(R u34 (R u18 Z2560 18) 34),Z4016,(R u18 Z1093 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1535,Z3071,(R u65 Z237 65)⟩,⟨Z634,Z2011,Z3620,Z634⟩,⟨(R u82 Z902 82),Z2320,Z3914,(R u82 Z902 82)⟩,⟨(R u32 Z1190 32),Z2690,Z4057,(R u32 Z1190 32)⟩⟩,⟨⟨Z340,(R u98 Z1742 98),(R Z3228 u125 125),Z340⟩,⟨Z694,Z2053,Z3735,Z694⟩,⟨Z960,Z2357,Z3945,Z960⟩,⟨Z1274,Z2781,(R Z4116 u107 107),Z1274⟩⟩,⟨⟨(R u75 (R u65 Z443 65) 75),(R u98 Z1841 98),Z3452,(R u75 (R u65 Z443 65) 75)⟩,⟨(R (R Z774 u95 95) u111 111),(R u34 Z2137 34),Z3809,(R (R Z774 u95 95) u111 111)⟩,⟨Z1025,Z2381,Z3979,Z1025⟩,⟨(R u82 Z1331 82),(R (R Z2881 u55 55) u64 64),(R Z4153 u115 115),(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),(R (R Z1499 u95 95) u125 125),Z2998,(R u75 (R u65 Z128 65) 75)⟩,⟨(R u75 Z599 75),(R u98 Z1944 98),Z3561,(R u75 Z599 75)⟩,⟨Z818,Z2265,Z3895,Z818⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2586 82) 98),Z4034,(R u82 Z1109 82)⟩⟩,⟨⟨Z277,(R Z1552 u96 96),(R (R Z3118 u123 123) u128 128),Z277⟩,⟨Z650,Z2020,Z3639,Z650⟩,⟨(R u82 Z909 82),(R (R Z2328 u111 111) u125 125),Z3919,(R u82 Z909 82)⟩,⟨(R u32 Z1200 32),Z2710,Z4064,(R u32 Z1200 32)⟩⟩,⟨⟨Z378,Z1764,Z3327,Z378⟩,⟨Z716,Z2057,Z3756,Z716⟩,⟨(R u18 Z984 18),Z2362,(R Z3955 u115 115),(R u18 Z984 18)⟩,⟨Z1286,Z2795,(R Z4120 u107 107),Z1286⟩⟩,⟨⟨(R u65 Z450 65),Z1866,Z3463,(R u65 Z450 65)⟩,⟨Z781,(R u98 Z2154 98),Z3829,Z781⟩,⟨Z1051,(R (R Z2458 u47 47) u64 64),Z3991,Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),(R u119 Z2891 119),(R Z4157 u115 115),(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1428,Z2948,(R u65 Z24 65)⟩,⟨(R u75 Z539 75),Z1880,Z3489,(R u75 Z539 75)⟩,⟨(R u32 Z791 32),(R u59 Z2178 59),Z3849,(R u32 Z791 32)⟩,⟨Z1072,(R (R Z2484 u111 111) u128 128),Z4003,Z1072⟩⟩,⟨⟨(R Z191 u66 66),(R u32 Z1504 32),(R u63 (R u59 Z3024 59) 63),(R Z191 u66 66)⟩,⟨Z622,Z1962,Z3596,Z622⟩,⟨(R u18 (R u1 Z838 1) 18),(R Z2271 u107 107),Z3902,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2604,Z4045,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z315,(R (R u32 Z1632 32) u64 64),(R (R Z3200 u61 61) u64 64),Z315⟩,⟨Z659,Z2041,Z3684,Z659⟩,⟨Z917,Z2339,Z3931,Z917⟩,⟨Z1227,(R u119 Z2729 119),Z4107,Z1227⟩⟩,⟨⟨Z404,(R u34 Z1811 34),Z3341,Z404⟩,⟨Z724,Z2109,Z3763,Z724⟩,⟨(R u82 Z1000 82),Z2368,Z3965,(R u82 Z1000 82)⟩,⟨(R u18 Z1302 18),(R u127 (R u119 Z2841 119) 127),Z4132,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1447,(R (R Z2964 u123 123) u125 125),(R u65 Z29 65)⟩,⟨(R u75 Z546 75),(R Z1901 u97 97),Z3498,(R u75 Z546 75)⟩,⟨(R u32 Z797 32),Z2228,Z3868,(R u32 Z797 32)⟩,⟨(R u18 Z1083 18),Z2499,Z4008,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u32 Z1516 32),(R u63 (R u59 Z3035 59) 63),(R u65 Z225 65)⟩,⟨Z631,(R (R Z1984 u47 47) u55 55),Z3617,Z631⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2300 u47 47) u61 61),Z3910,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1182,Z2647,Z4053,Z1182⟩⟩,⟨⟨Z330,(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),Z330⟩,⟨Z666,Z2046,Z3719,Z666⟩,⟨Z941,Z2348,Z3939,Z941⟩,⟨Z1262,Z2755,Z4113,Z1262⟩⟩,⟨⟨(R u1 Z426 1),(R u98 Z1836 98),Z3397,(R u1 Z426 1)⟩,⟨(R (R (R Z750 u11 11) u31 31) u47 47),(R u34 Z2131 34),Z3800,(R (R (R Z750 u11 11) u31 31) u47 47)⟩,⟨(R u82 Z1011 82),Z2374,Z3972,(R u82 Z1011 82)⟩,⟨(R u82 Z1323 82),(R u119 (R Z2855 u115 115) 119),(R Z4142 u115 115),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1495 u95 95) u125 125),Z2994,(R u65 Z115 65)⟩,⟨(R u75 Z595 75),(R u98 Z1936 98),Z3542,(R u75 Z595 75)⟩,⟨Z812,Z2241,Z3878,Z812⟩,⟨(R u18 Z1094 18),(R u34 (R u18 Z2561 18) 34),(R Z4023 u107 107),(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1545,Z3111,(R u65 Z238 65)⟩,⟨Z646,Z2013,Z3632,Z646⟩,⟨(R u82 Z903 82),(R (R Z2323 u111 111) u125 125),Z3916,(R u82 Z903 82)⟩,⟨(R u32 Z1191 32),Z2691,(R Z4059 u115 115),(R u32 Z1191 32)⟩⟩,⟨⟨Z341,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z3229 u128 128),Z341⟩,⟨Z695,Z2054,Z3739,Z695⟩,⟨(R Z966 u115 115),Z2358,Z3949,(R Z966 u115 115)⟩,⟨Z1277,Z2788,(R Z4117 u107 107),Z1277⟩⟩,⟨⟨(R u75 (R u65 Z446 65) 75),Z1850,Z3458,(R u75 (R u65 Z446 65) 75)⟩,⟨Z777,(R u98 Z2145 98),Z3813,Z777⟩,⟨Z1037,Z2435,Z3980,Z1037⟩,⟨(R u82 Z1332 82),(R (R Z2883 u55 55) u64 64),(R Z4154 u115 115),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z1500,Z3003,(R u75 (R u65 Z129 65) 75)⟩,⟨(R u75 Z600 75),(R u98 Z1948 98),Z3582,(R u75 Z600 75)⟩,⟨Z821,Z2266,Z3896,Z821⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2587 82) 98),(R Z4039 u107 107),(R u82 Z1113 82)⟩⟩,⟨⟨Z300,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z3119 u123 123) u128 128),Z300⟩,⟨Z652,Z2021,Z3641,Z652⟩,⟨(R u82 Z910 82),Z2329,Z3921,(R u82 Z910 82)⟩,⟨(R u32 Z1202 32),(R (R Z2721 u55 55) u61 61),(R Z4081 u107 107),(R u32 Z1202 32)⟩⟩,⟨⟨Z400,Z1765,Z3328,Z400⟩,⟨Z718,Z2060,Z3758,Z718⟩,⟨(R u18 Z985 18),Z2363,Z3957,(R u18 Z985 18)⟩,⟨(R u18 Z1290 18),Z2799,(R Z4121 u107 107),(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z452 65),Z1867,Z3464,(R u65 Z452 65)⟩,⟨(R u32 Z783 32),(R u98 Z2157 98),Z3830,(R u32 Z783 32)⟩,⟨Z1058,(R (R Z2459 u47 47) u64 64),Z3994,Z1058⟩,⟨Z1394,(R Z2911 u128 128),Z4161,Z1394⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
