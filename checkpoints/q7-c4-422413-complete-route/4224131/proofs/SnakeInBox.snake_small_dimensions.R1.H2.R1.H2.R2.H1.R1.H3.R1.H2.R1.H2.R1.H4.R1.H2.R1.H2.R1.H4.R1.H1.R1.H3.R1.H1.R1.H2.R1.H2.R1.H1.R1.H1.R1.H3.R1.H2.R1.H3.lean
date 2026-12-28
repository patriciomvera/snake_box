import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 90119) (lf 30239992635415) (lf 123709890863261) (lf 3473779)) (node (lf 117108257235091) (lf 68723570810909) (lf 1630362445917470794) (lf 12215148598)) (node (lf 1368227) (lf 7896134315035445444742) (lf 1056863) (lf 15369502784)) (node (lf 12685025453) (lf 16443416787) (lf 3473729) (lf 15033319520))) (node (node (lf 1105927) (lf 35737953558569) (lf 123709823844512) (lf 3539325)) (node (lf 101165808427156) (lf 11806492703664705601592) (lf 7584194665) (lf 15436374118)) (node (lf 30239724216359) (lf 113263322349706) (lf 3227907) (lf 1597541)) (node (lf 96218744414351) (lf 118761685926086) (lf 3490127) (lf 15435972710))) (node (node (lf 10403045515) (lf 136902151184567) (lf 57731273482311) (lf 113259898847256)) (node (lf 1269899) (lf 680003) (lf 68727597867123) (lf 11677679662)) (node (lf 127005875298439) (lf 13893189774) (lf 3522845) (lf 123159127523406)) (node (lf 1466419) (lf 136903762043093) (lf 3318163) (lf 1466419))) (node (node (lf 13892968591) (lf 9150449853405299277976) (lf 13282160193960349040680) (lf 10469531676)) (node (lf 10805813401) (lf 1026937276964864194) (lf 13872528070709319761976) (lf 123157516910646)) (node (lf 25841543503883) (lf 63228026200147) (lf 3522863) (lf 136353804124246)) (node (lf 12148170901) (lf 12765570287405265141786) (lf 3342697) (lf 12148170901)))) (node (node (node (lf 548883) (lf 11437260579666835849238) (lf 6510338139) (lf 3375481)) (node (lf 30238247673875) (lf 12953559197) (lf 1941613) (lf 1335363)) (node (lf 10773348927599370633250) (lf 15638012103) (lf 8658067577) (lf 12885835840)) (node (lf 8707709976289488486540) (lf 14564368533) (lf 3178821) (lf 868453))) (node (node (lf 11208351879) (lf 66524279136297) (lf 63229100089443) (lf 3441023)) (node (lf 118759605141657) (lf 1441222253865304120) (lf 132506990739632) (lf 16107462768)) (node (lf 30239724199943) (lf 893005) (lf 3350935) (lf 868419)) (node (lf 96768768655502) (lf 1777753) (lf 3408215) (lf 933994))) (node (node (lf 13624369291) (lf 106115288703129) (lf 1612345298024710182) (lf 10201374744)) (node (lf 1279072875734867994) (lf 1728707) (lf 68727329415221) (lf 126455514972206)) (node (lf 8486322021408760414342) (lf 647245) (lf 3309861) (lf 131955220676686)) (node (lf 11289920812058490978322) (lf 136903762043081) (lf 3490145) (lf 11289920812058490978322))) (node (node (lf 1812127763) (lf 1548459) (lf 132506789404873) (lf 10469720092)) (node (lf 15100813465) (lf 56630151012359) (lf 136905574121656) (lf 12214681654)) (node (lf 11745468587) (lf 63228026183699) (lf 3309875) (lf 1876058)) (node (lf 16443187381) (lf 68725987057755) (lf 3506539) (lf 16443187381)))) (node (node (node (lf 1335431) (lf 101167352135846) (lf 6376087631) (lf 3506553)) (node (lf 47832447000599) (lf 106115557073053) (lf 68727060930637) (lf 14362632278)) (node (lf 1417385) (lf 58829979623499) (lf 8658034801) (lf 13826023502)) (node (lf 1360121175480811558) (lf 1761367) (lf 3342661) (lf 933989))) (node (node (lf 204807) (lf 35737953443865) (lf 860261) (lf 85772107743256)) (node (lf 50029725442059) (lf 106115288670369) (lf 64329148555347) (lf 1015843)) (node (lf 88858040197222780681601030) (lf 13758980237) (lf 3514795) (lf 933955)) (node (lf 106114751783081) (lf 53332287348761) (lf 3539287) (lf 136355548954736))) (node (node (lf 94568470126730) (lf 136902151184553) (lf 1044962122311188646) (lf 131951596797976)) (node (lf 8117414157133615939724) (lf 1679555) (lf 2039929) (lf 136351119769646)) (node (lf 7046897705) (lf 7584096333) (lf 3162411) (lf 14362034262)) (node (lf 819754100241744018) (lf 136904298930377) (lf 3359079) (lf 819754100241744018))) (node (node (lf 14161191059) (lf 1466523) (lf 136905372803241) (lf 126454307012636)) (node (lf 123708011454621) (lf 12027736550504384708614) (lf 70926889558125) (lf 12214829110)) (node (lf 783720904639398026) (lf 1744981) (lf 3424567) (lf 933978)) (node (lf 9002857885867424759956) (lf 68725718605901) (lf 3408241) (lf 9002857885867424759956)))) (node (node (node (lf 1597579) (lf 1515577) (lf 12987084341976450695256) (lf 3375485)) (node (lf 48929945346069) (lf 4228309039) (lf 131957302001868) (lf 15033720928)) (node (lf 1876141) (lf 99740291179273090748661770) (lf 8657969217) (lf 1597530)) (node (lf 1360121175480811558) (lf 12617996333166656897046) (lf 3359055) (lf 1015909))) (node (node (lf 5033385995) (lf 101717107974297) (lf 1908965) (lf 100065759117336)) (node (lf 1286299) (lf 106115221553312) (lf 1666395641519816754) (lf 11677491246)) (node (lf 127005875314855) (lf 1504253957890457670) (lf 3424537) (lf 1015875)) (node (lf 132504104607913) (lf 66526426865689) (lf 3440987) (lf 16644014200))) (node (node (lf 113811198697611) (lf 9150449853405433594024) (lf 66528037642343) (lf 10940022812)) (node (lf 1310874) (lf 1876169) (lf 66527500640313) (lf 13087719478)) (node (lf 12416589993) (lf 1513271053890732108) (lf 3408175) (lf 126458199326806)) (node (lf 4094107701) (lf 9150593986187708924056) (lf 3506535) (lf 4094107701))) (node (node (lf 945853788618653843) (lf 68723839311925) (lf 9150634525732254580904) (lf 136349911810076)) (node (lf 319523) (lf 127008023109831) (lf 14020102025498824900700) (lf 117660629778496)) (node (lf 7315365933) (lf 7852499029) (lf 3350935) (lf 15369764960)) (node (lf 31339772796951) (lf 68725987057693) (lf 3539313) (lf 31339772796951))))) (node (node (node (node (lf 286727) (lf 34638307581975) (lf 123160135106716) (lf 3506547)) (node (lf 954862087250813074) (lf 68723570745373) (lf 1630362445917470762) (lf 12885426211)) (node (lf 1400995) (lf 8486430125394151096454) (lf 1056831) (lf 126456722931776)) (node (lf 11879686285) (lf 14295916693) (lf 3506497) (lf 136354475212896))) (node (node (lf 319495) (lf 35737953558553) (lf 15101296800) (lf 3359103)) (node (lf 118757994471572) (lf 11806492703664705601592) (lf 1657395039200706664) (lf 868387)) (node (lf 56628003282983) (lf 1679437) (lf 3260675) (lf 1876163)) (node (lf 792729753094504590) (lf 14497276114) (lf 3539279) (lf 136354877866086))) (node (node (lf 11476787339) (lf 101717107875993) (lf 1612345848116297798) (lf 117657945423896)) (node (lf 1286173) (lf 811075) (lf 66528306159701) (lf 123156980039726)) (node (lf 6715398561535624495238) (lf 13893157006) (lf 3178789) (lf 15369617486)) (node (lf 63225610018867) (lf 123709622509769) (lf 3375457) (lf 63225610018867))) (node (node (lf 927837190347636870) (lf 12685041835) (lf 13282196222757368004648) (lf 13087506460)) (node (lf 12953329821) (lf 1630279) (lf 136905641238745) (lf 12214640694)) (node (lf 58827026571307) (lf 63227623530515) (lf 3162419) (lf 14362312790)) (node (lf 16443154611) (lf 1810525) (lf 3359083) (lf 16443154611)))) (node (node (node (lf 9518817198302440800262) (lf 11437260579116744491030) (lf 6510338135) (lf 3408249)) (node (lf 47830433718291) (lf 12685058205) (lf 68727060930667) (lf 1597603)) (node (lf 1384611) (lf 15638143177) (lf 8658067569) (lf 136352327729216)) (node (lf 1433647) (lf 16443482325) (lf 3195205) (lf 1876074))) (node (node (lf 13355835527) (lf 66524279136281) (lf 106993846205060452603936802) (lf 3473791)) (node (lf 972878685320454292) (lf 106115557171377) (lf 16175169712) (lf 933923)) (node (lf 56628540203047) (lf 7315628109) (lf 3416479) (lf 1597546)) (node (lf 96218677297294) (lf 53332287348821) (lf 3424599) (lf 16643981418))) (node (node (lf 13624500363) (lf 136902151184565) (lf 128108608413863) (lf 15369175064)) (node (lf 103914386186389) (lf 1859779) (lf 112434528969722038816768052) (lf 11677810734)) (node (lf 8486322024707295297670) (lf 7584096335) (lf 3326245) (lf 13825359950)) (node (lf 12282405043) (lf 136903762043033) (lf 3514795) (lf 12282405043))) (node (node (lf 3422773267) (lf 1548443) (lf 132506789404841) (lf 123155772080156)) (node (lf 15101075617) (lf 56630687883271) (lf 136905573990584) (lf 131953610063926)) (node (lf 96218878664843) (lf 118211795902611) (lf 3326259) (lf 15435874394)) (node (lf 12685058197) (lf 53332555816989) (lf 3309933) (lf 12685058197)))) (node (node (node (lf 1597575) (lf 12349530290) (lf 6376054863) (lf 3539321)) (node (lf 47832446984211) (lf 864795044384964764) (lf 68727060930605) (lf 737315)) (node (lf 1482921) (lf 58829979639883) (lf 8658034785) (lf 14362001475)) (node (lf 166029410254886) (lf 52232641470535) (lf 3162439) (lf 1876082))) (node (node (lf 335897) (lf 66524816023577) (lf 893029) (lf 10200834072)) (node (lf 1270030489893355530) (lf 106115490054320) (lf 64329148555315) (lf 1335420)) (node (lf 100617059377319) (lf 15906611405) (lf 3547567) (lf 1597554)) (node (lf 132503030849705) (lf 66526426882073) (lf 3211609) (lf 16107143280))) (node (node (lf 112160656171146) (lf 136902151184537) (lf 127558852591782) (lf 10201481240)) (node (lf 8117414155484147122316) (lf 1745091) (lf 66528306077785) (lf 11677958190)) (node (lf 11879653543) (lf 794701) (lf 3244331) (lf 123159664394326)) (node (lf 1482805) (lf 123709622395033) (lf 3408231) (lf 1482805))) (node (node (lf 12013756563) (lf 1400987) (lf 132506789159081) (lf 10469851164)) (node (lf 123708011454617) (lf 118211393167559) (lf 68727329366109) (lf 12885450816)) (node (lf 1417261) (lf 6241820755) (lf 3506487) (lf 16643981402)) (node (lf 1499191) (lf 68725718605853) (lf 3441009) (lf 1499191)))) (node (node (node (lf 1335443) (lf 35737953558581) (lf 123709890961569) (lf 3391869)) (node (lf 48932092846103) (lf 1432179870104207406) (lf 131957302001836) (lf 1335397)) (node (lf 1876149) (lf 113813212455051) (lf 8657838145) (lf 15033172035)) (node (lf 97318524510375) (lf 12617996333166656798742) (lf 3408207) (lf 1876092))) (node (node (lf 5033517067) (lf 136901614297269) (lf 1941733) (lf 105563317338136)) (node (lf 10537361555) (lf 1597507) (lf 1666395641519685682) (lf 13087653934)) (node (lf 100617059360903) (lf 113813078204559) (lf 3490073) (lf 1597564)) (node (lf 864788446912544936) (lf 66526963769369) (lf 3473755) (lf 864788446912544936))) (node (node (lf 11745222791) (lf 9150449853405433594008) (lf 62129454243881) (lf 95667980976156)) (node (lf 10738679950) (lf 1745101) (lf 13872528070710125199448) (lf 113261912113206)) (node (lf 15637815465) (lf 1728595) (lf 3440943) (lf 14362165334)) (node (lf 7852236853) (lf 12765570287955625001034) (lf 3539303) (lf 7852236853))) (node (node (lf 15944596496403) (lf 35738221912093) (lf 9150666052578913616040) (lf 10469998620)) (node (lf 352291) (lf 118211393151111) (lf 14020102025498824900668) (lf 12885639232)) (node (lf 11879686315) (lf 7852433429) (lf 3375425) (lf 126458870415456)) (node (lf 34638441930791) (lf 68725718556701) (lf 3359091) (lf 34638441930791))))) (node (node (node (node (lf 548871) (lf 11437260579666835947558) (lf 123160135041180) (lf 3309941)) (node (lf 954862087519248530) (lf 12953559221) (lf 1630362445917274154) (lf 12886237248)) (node (lf 1466531) (lf 8486466154191170060422) (lf 778303) (lf 12885770304)) (node (lf 15906250925) (lf 14832836821) (lf 3522881) (lf 15033401440))) (node (node (lf 4764917767) (lf 66524816023607) (lf 15101264032) (lf 3383707)) (node (lf 972878685320454292) (lf 1441222253865320508) (lf 132507057856689) (lf 1335402)) (node (lf 30239321546759) (lf 630859) (lf 3285391) (lf 15435874371)) (node (lf 96768768688294) (lf 14497276102) (lf 3211601) (lf 15436054630))) (node (node (lf 13624270987) (lf 136901614297257) (lf 1612345848116297766) (lf 10201284632)) (node (lf 1279072873654468628) (lf 1630403) (lf 66528306159669) (lf 11677769774)) (node (lf 8486322024707362447522) (lf 113813011087502) (lf 3195173) (lf 126457662455886)) (node (lf 63225610002451) (lf 136904298930391) (lf 3408225) (lf 63225610002451))) (node (node (lf 1204243) (lf 1548467) (lf 13282196226605860028456) (lf 113260167282716)) (node (lf 15100813469) (lf 56630687948871) (lf 136904835801273) (lf 15369420854)) (node (lf 58827026554891) (lf 63228026216531) (lf 3195187) (lf 15033172058)) (node (lf 12685090997) (lf 53332555817045) (lf 3391851) (lf 12685090997)))) (node (node (node (lf 1138823) (lf 101717107957927) (lf 6510338127) (lf 3424633)) (node (lf 30238247673863) (lf 12684992669) (lf 68726792478797) (lf 13825761358)) (node (lf 1417379) (lf 1663051) (lf 8658067553) (lf 12885917760)) (node (lf 34637770743847) (lf 14832803989) (lf 3227973) (lf 16107044965))) (node (node (lf 13356032135) (lf 35737953542169) (lf 125359560868002) (lf 3506559)) (node (lf 1269787) (lf 106115557171361) (lf 16175136944) (lf 1335410)) (node (lf 56628003266567) (lf 14832738507) (lf 3449251) (lf 16107044931)) (node (lf 106114751783085) (lf 66526426882133) (lf 3473751) (lf 1015914))) (node (node (lf 112710479093899) (lf 136901614280857) (lf 127558852821190) (lf 126454038577176)) (node (lf 121506572230805) (lf 1459221260487196738) (lf 136905641074869) (lf 131953073193006)) (node (lf 3825541159) (lf 794703) (lf 3211559) (lf 136353267253326)) (node (lf 12148170899) (lf 136904298930389) (lf 3539297) (lf 12148170899))) (node (node (lf 10403094675) (lf 12013887643) (lf 136904835915945) (lf 10469810204)) (node (lf 106113677893785) (lf 12027664488512300269574) (lf 136904768684216) (lf 12214747190)) (node (lf 11611234443) (lf 117661972979906) (lf 3359031) (lf 868442)) (node (lf 16443220149) (lf 68725718605909) (lf 3285391) (lf 16443220149)))) (node (node (node (lf 1204363) (lf 12349530278) (lf 1843297) (lf 3187075)) (node (lf 47832446984199) (lf 4362592311) (lf 110016382146554406048989228) (lf 1335386)) (node (lf 1876137) (lf 50033081278475) (lf 8658034753) (lf 14362894422)) (node (lf 166030416928810) (lf 52232641470487) (lf 3211591) (lf 16643981413))) (node (node (lf 1138699) (lf 66524279021593) (lf 958565) (lf 10939990040)) (node (lf 10537361555) (lf 106115490054304) (lf 64329148424243) (lf 100067235512366)) (node (lf 127005338443943) (lf 1062970472097464460) (lf 3383707) (lf 16643981379)) (node (lf 132504104607919) (lf 66526963769429) (lf 3359067) (lf 16643981426))) (node (node (lf 11745222795) (lf 136901614182553) (lf 127008761233574) (lf 136349643374616)) (node (lf 8117414157133615890572) (lf 1679561) (lf 66528306077753) (lf 105565330604086)) (node (lf 12416524455) (lf 925773) (lf 3309867) (lf 14362124374)) (node (lf 3825639475) (lf 136904298930329) (lf 3424615) (lf 3825639475))) (node (node (lf 14161240211) (lf 103366039781530) (lf 136904835670185) (lf 131951865233436)) (node (lf 1008911880453062808) (lf 127007486189767) (lf 68727329366077) (lf 13087801408)) (node (lf 4094009387) (lf 5704933397) (lf 3522871) (lf 1015898)) (node (lf 34638441930803) (lf 68725987057749) (lf 3457393) (lf 34638441930803)))) (node (node (node (lf 1597587) (lf 31339772813337) (lf 15101296856) (lf 3416479)) (node (lf 10330573028832560988180) (lf 1581121) (lf 130307430383788) (lf 1876131)) (node (lf 1026919682631073954) (lf 927853687049044106) (lf 3162371) (lf 15033983072)) (node (lf 97318524510351) (lf 12617996332616565440534) (lf 3440975) (lf 15435907174))) (node (node (lf 9597722763) (lf 106115288719529) (lf 2007269) (lf 10201096216)) (node (lf 10537361547) (lf 581699) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 127005875364007) (lf 13893189830) (lf 3522841) (lf 117661569302606)) (node (lf 1080961229026328744) (lf 12691900403601495457816) (lf 3490139) (lf 1080961229026328744))) (node (node (lf 13892706439) (lf 9150418326558640242840) (lf 66527500754985) (lf 100066027552796)) (node (lf 1310862) (lf 1876173) (lf 13872528070710125199416) (lf 117659958689846)) (node (lf 15637881001) (lf 50033618231379) (lf 3457327) (lf 131955757547606)) (node (lf 12416622771) (lf 12765570287955625000986) (lf 3211625) (lf 12416622771))) (node (node (lf 29139004497941) (lf 68723839311917) (lf 59930565173323) (lf 11677319203)) (node (lf 417827) (lf 127007486173319) (lf 14020102025498824769596) (lf 123158187999296)) (node (lf 12684992683) (lf 14564368595) (lf 3408193) (lf 15033253984)) (node (lf 31339772698647) (lf 68725718491165) (lf 3391859) (lf 31339772698647))))) (node (node (node (node (lf 548875) (lf 11437260579666835947542) (lf 121510263619740) (lf 3252619)) (node (lf 954862087519273109) (lf 12953559213) (lf 1630361895557480490) (lf 1597475)) (node (lf 1859747) (lf 14564270279) (lf 210015311609918) (lf 131954281152576)) (node (lf 15906349229) (lf 16443449557) (lf 3547567) (lf 15436914790))) (node (node (lf 4765048839) (lf 31339772715033) (lf 1859683) (lf 3408255)) (node (lf 118759605084308) (lf 1441222253865320504) (lf 16175169768) (lf 16107044899)) (node (lf 56628540153895) (lf 6241755211) (lf 3293443) (lf 15436636262)) (node (lf 96768768688270) (lf 14430126278) (lf 3359063) (lf 16107044970))) (node (node (lf 11476885643) (lf 136901614297241) (lf 1612345848116068390) (lf 123155503644696)) (node (lf 10478164998020038606868) (lf 1663171) (lf 68727329415253) (lf 15369355310)) (node (lf 8486285992611741450374) (lf 6510207053) (lf 3260709) (lf 13825294414)) (node (lf 11289650596080848748562) (lf 123709622509721) (lf 3440993) (lf 11289650596080848748562))) (node (node (lf 3422724115) (lf 12684976283) (lf 136905372803303) (lf 117658213859356)) (node (lf 12953329817) (lf 47834057990151) (lf 136905574121688) (lf 126456051843126)) (node (lf 10994466657705893576714) (lf 50033618214931) (lf 3277107) (lf 827482)) (node (lf 12416622741) (lf 53332555817037) (lf 3457387) (lf 12416622741)))) (node (node (node (lf 1204359) (lf 101167352135846) (lf 6376087639) (lf 3449251)) (node (lf 47830433718279) (lf 106115557138589) (lf 68726792478765) (lf 14362001443)) (node (lf 1482915) (lf 50033081294923) (lf 8658067521) (lf 13825065027)) (node (lf 1360121175480811558) (lf 16443416725) (lf 3293509) (lf 16108003440))) (node (node (lf 108862792384647) (lf 66524816023605) (lf 827491) (lf 3539327)) (node (lf 50029725442067) (lf 106115557105825) (lf 132506990739632) (lf 16644333688)) (node (lf 56628540137479) (lf 15906480331) (lf 3482023) (lf 16107724912)) (node (lf 132503030849709) (lf 66526963769431) (lf 3490135) (lf 16107061360))) (node (node (lf 112711552835723) (lf 106115288604825) (lf 127558852821158) (lf 10201415704)) (node (lf 6936696433977169445004) (lf 1646787) (lf 134705476960436) (lf 11677876270)) (node (lf 7046766631) (lf 925775) (lf 3326247) (lf 13825441870)) (node (lf 12282388627) (lf 123709622493337) (lf 3342691) (lf 12282388627))) (node (node (lf 12013707411) (lf 1466539) (lf 136905372803273) (lf 15369207836)) (node (lf 123705863938201) (lf 12027736546106338197510) (lf 1121530463204868280) (lf 136351656640566)) (node (lf 11745452171) (lf 116562394103954) (lf 3408183) (lf 16107044954)) (node (lf 16443154581) (lf 51133398294557) (lf 3375473) (lf 16443154581)))) (node (node (node (lf 1335435) (lf 12282380454) (lf 6510321753) (lf 3219847)) (node (lf 1253401) (lf 4362592303) (lf 132507057627309) (lf 15033172003)) (node (lf 1482925) (lf 58829979607051) (lf 8657969249) (lf 737347)) (node (lf 166030416928806) (lf 12617996333166656897094) (lf 3162443) (lf 16644874360))) (node (node (lf 2885902347) (lf 106115288719541) (lf 1876195) (lf 95667712540696)) (node (lf 10537361547) (lf 106115489988768) (lf 1666395641519816786) (lf 105564793733166)) (node (lf 100616656707719) (lf 1695823) (lf 3375385) (lf 16644595832)) (node (lf 132504104607917) (lf 53332287332377) (lf 3391835) (lf 1015922))) (node (node (lf 13892706443) (lf 7084382990303170461848) (lf 1908841) (lf 10201563160)) (node (lf 10805797007) (lf 1745097) (lf 66528305946681) (lf 12214362166)) (node (lf 15637749927) (lf 925793) (lf 3359023) (lf 15369683030)) (node (lf 7852171315) (lf 9150562459341049888920) (lf 3457383) (lf 7852171315))) (node (node (lf 14161436819) (lf 1548349) (lf 8855486620552901755048) (lf 10469916700)) (node (lf 1335331) (lf 127008023060679) (lf 68726792364093) (lf 113262583201856)) (node (lf 7315234859) (lf 7852466261) (lf 3162431) (lf 15033213024)) (node (lf 31339772796967) (lf 68725987057741) (lf 3482023) (lf 31339772796967)))) (node (node (node (lf 873787397950750854) (lf 66524279136309) (lf 123709823844512) (lf 3441021)) (node (lf 119309428072601) (lf 35738356260921) (lf 1974385) (lf 15435874339)) (node (lf 1368103) (lf 112163810721930) (lf 3187075) (lf 827459)) (node (lf 97318524477583) (lf 119311441748167) (lf 3457359) (lf 131956831289446))) (node (node (lf 11476770955) (lf 106115288719513) (lf 1892455) (lf 13087473688)) (node (lf 1269907) (lf 614467) (lf 2007157) (lf 117659421818926)) (node (lf 127005338427527) (lf 113813011087502) (lf 3244315) (lf 13825163342)) (node (lf 1080969475564863656) (lf 123709622509781) (lf 3539291) (lf 1080969475564863656))) (node (node (lf 113811198697607) (lf 9150449853405433495704) (lf 66528037642281) (lf 105563585773596)) (node (lf 1261710) (lf 1876181) (lf 13872528070710125068344) (lf 12214550582)) (node (lf 1400875) (lf 63227757764691) (lf 3506479) (lf 14362230870)) (node (lf 12685058227) (lf 12765570287955624935450) (lf 3309929) (lf 12685058227))) (node (node (lf 46731190542357) (lf 68723839311901) (lf 59930565173291) (lf 11678277678)) (node (lf 811043) (lf 127008023044231) (lf 14020102025498287898684) (lf 12885729344)) (node (lf 15906218155) (lf 14832804051) (lf 3440961) (lf 131956428636256)) (node (lf 34638307680295) (lf 123709890928797) (lf 3424627) (lf 34638307680295))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eee15e82c30885 0x15ec2e8c6250ba1 0x1efe307855a8f7b 0x10c1a047c18baa) (w 0x1dec22c87828f87 0x1f1e1dd864c8f8b 0x19423e4c6250af5 0x1f2e3d8877f0776)) (q (w 0x1dea2c2c5330b09 0x18323e3c7a30f8e 0x1f3e2bf87cd8c1e 0x17ca3e8c2a709ba) (w 0x155a3e9c60d0c1e 0xa5435a45578c4a 0x183c2e347d5852e 0x136a3ecc60d0faf))) (q (q (w 0x188c28347db88b2 0x189431147dd8a6a 0x1f8628385c30fbf 0x11243f1c52f0bad) (w 0x1f7e3ef86088fcb 0x1fa63ed87e78a0e 0x84a3f5c2e30679 0xbe419e47ed8432)) (q (w 0x1fc60ab847a8fdf 0xd023f9c3570f4d 0x4ac0c847f58082 0x1ec41ab87828fef) (w 0x1fee2ab85ee8ff3 0x19d23fec0290685 0x141a3ffc76f07d6 0xb8c1a148018c5a)))) (q (q (q (w 0x20161ab87069007 0x1d42403c0610351 0x1d92404c4090816 0x20264048753081e) (w 0x8122b1c6150ac5 0x112c23c480b844a 0x1f4c251480d8612 0x1424245845909c2)) (q (w 0x203e07580dc8fa7 0x113a408c0f30845 0xf2c2764813827a 0x205e1e98424902b) (w 0x206630d861d0b89 0x7a40dc06101b5 0x28a40ec7150d22 0x18436d481f878e))) (q (q (w 0x15400f48218d6a 0x1ad436c86811047 0x1cec41186d2904b 0x14d430c48238d66) (w 0x17262e585c8904f 0x13ba414c5f70b3d 0x10f43cb825307aa 0x6e415c44ef8872)) (q (w 0x16862e585a09057 0x15f2416c52d0ae1 0xa94417c61b0c3a 0x20ce31285b49063) (w 0x143c3c248358b86 0x1c6434a801e906f 0x20e605d80bd0d2b 0x20ee3ba840f0ec5))))) (q (q (q (q (w 0x20f6359873b003d 0x20fe37a8685003d 0x1a6634c871d003d 0x152c16685290b21) (w 0x18a631485069083 0x210e36080610e7d 0x211620884130ea1 0x211e34a80570e7d)) (q (w 0x65c424c52f0ab9 0x3a440f484b8b02 0x1a6402b8740903f 0x1d0403086c2909b) (w 0x1b7420786de909f 0x1d5c207876890a3 0x1a7634e801e90a7 0x21563bc84090ed1))) (q (q (w 0x215e3c284090ee9 0x137a42cc6250ad9 0x21642bd485b8f9e 0x14c42b9485d8412) (w 0x217e30785aa8a63 0x18242d3c6250b4d 0x1b64340801e90c3 0x218e2fb862a8d03)) (q (w 0x15760cb85070aba 0x1582432c23f0141 0x15860cb85338a66 0x6b415b48678b62) (w 0x1b74112876090d3 0x4f410b486b8df2 0x1b741d786ee90db 0x169c2e1486f8dc2)))) (q (q (q (w 0x21ce30e861a90e3 0x1b8437e82250f05 0xa140d8811c90eb 0x6043ab86910d7e) (w 0x1b4c0d6811c90ef 0x69a43cc79b0d66 0x14942b3487b80c2 0x1b4a292c5470392)) (q (w 0x4722a3c8790362 0xb32348c7570d22 0x1acc08e48798b12 0x14a42a546b38f36) (w 0x15406d45298212 0xa6406086b70a97 0x36243ec6d5107e 0x21f643e887f817e))) (q (q (w 0x1a52440c87f107d 0x20fa441c6990812 0x41410b488580ae 0x2fc34a48878202) (w 0x15406f48898182 0x1bda446c0c11117 0xb241d34885910a 0xa6435b488f858a)) (q (w 0x1bdc36a80611123 0xa5c14a88209127 0x2fc00f48939126 0xa5437048958182) (w 0x18406f48978dfa 0x226e0da82b29133 0x166244ec84b0549 0x18742db45998c4a)))))) (q (q (q (q (q (w 0xf74450c5a9113f 0x143c284870a9147 0x1e9423387b2914b 0x22a617c8342914f) (w 0x22ae36981b50f65 0x22b63ae84670eb1 0x22be28685090f05 0x111c458c7e30b59)) (q (w 0x15c63df85709167 0x56c08e47bf832e 0x60427584ed03da 0x195c2858650916b) (w 0x4040828210916f 0x13441ea84ef116a 0x8fc07982b50572 0x22d6162830489df))) (q (q (w 0xcf4163832d05c1 0x183c2ce48b98846 0x1b406580849177 0x2a406c838903d6) (w 0x8fc07982b510ca 0x219609e81aa8197 0x22f63d083650ed5 0x141c15287c90c45)) (q (w 0x1c2245fc27f0f93 0x1b4a460c6fb06ca 0x1eb2461c65b04fe 0x1152462c67304fe) (w 0x692463c2c50596 0x23260d784ab02fe 0x19fe33f86bb003d 0x223c443c887003d)))) (q (q (q (w 0xe3406680849197 0x1a3400f40cd80da 0x10a43be468d8e22 0x233e0f08084919b) (w 0x18b2468c101028d 0x10f4274462d8b96 0x73c10948d38872 0x235e18584ac91ab)) (q (w 0x1b42297c52f0be9 0x1d922fac6bf075e 0x2366335878507e6 0x178a46dc4c109bd) (w 0xbf41a145e38c4a 0x237e22b84ac91bb 0x96e12f811304b5 0x97e088811704b9))) (q (q (w 0xa9a470c2b10959 0x212e28285011096 0x1fec25148e38256 0x17fe30785fe8ff7) (w 0x23962828501054d 0x12aa473c6250bf5 0x122425448e98912 0x23b60ae84ac91d7)) (q (w 0xd0a477c2fb0685 0x38406c48f180be 0x23d60ac81ba91e7 0xcf247bc2fb005d) (w 0xa8a47cc2c5058e 0x1daa47dc4fd105e 0x17ba47ec6df0256 0x18742b748ff91ce))))) (q (q (q (q (w 0x17ea480c5fd0adf 0x182427045fb904e 0x13f4296861e904f 0x10ec24e460d8c1a) (w 0x2416439860a9207 0x242626e890789f2 0x6642b8c5710409 0x1d0420887649217)) (q (w 0x243e30a851c921b 0x2446084800b0a86 0x1372489c16302ca 0x1efc102491588ae) (w 0x246630e85fc922f 0x129a48dc8e70c11 0x18742e9491d8912 0x12f422485fd8bfa))) (q (q (w 0x248613b84fa923f 0x65a491c06d0141 0x9fc15249258a0a 0x147c28e800a924f) (w 0x147e0da84ac8a3b 0x12ea494c02d0685 0x15ec472492b8982 0x13f22b6c56d0a6a)) (q (w 0x89432a492d9062 0x4040a2492f8446 0x1024206873e828b 0x1841a0490d921a) (w 0x24ce09584489263 0x13e249ac05d01b9 0x39c323493787f2 0x1e0c0f988750456)))) (q (q (q (w 0x24ee1a7877e9273 0x1d2249ec225054d 0x1f64270493f86ae 0x250e22c84e09283) (w 0x251637a82250e6d 0x179a4a3c93f0e81 0x6040d349498bee 0x54c0d3494b82fa)) (q (w 0x179630e85e4929b 0x21ac11580e70c85 0x8f4159494f83e6 0x254e07a80d892a3) (w 0x1744268409108d 0x1eba4aac90d066e 0x10243b5495786ae 0x10243b649598ef6))) (q (q (w 0x4ac2b8495b8efa 0x257622b84428ae3 0x3622cbc6150b2d 0x13043a7495f81d6) (w 0x174030867e92c3 0x250e280894292c7 0x1bea4b2c48b09fd 0x1c2a4b3c6f9081e)) (q (w 0x17406f49698456 0x79c1c4808692d7 0x6840b8496d80f2 0x1d408b81e504ea) (w 0x84c1d3815504c2 0x107400f83c7078a 0xb824b7c33b008a 0xe9c1d182f3077e))))))) (q (q (q (q (q (q (w 0x25ce44a80de92e3 0x259c34286f512de 0x25d620886fa92df 0xcec1d349778dee) (w 0x25e6039807701be 0x20fc442804901bd 0x25dc19b896f12f2 0x102437d496f92ce)) (q (w 0x25ee17983a492f3 0xdfc20e497d8786 0x25c4170897f86fa 0xcb44b7498192fa) (w 0x25dc38086f51302 0x25be4b389790dfa 0x1bdc4b7802d0ff9 0xa419f87fd92ea))) (q (q (w 0xd3c383496f805a 0x25be4b789769307 0x17524c2c41b0745 0x1fec0cb49878c1e) (w 0x1c1c19a84590912 0x54c0ab84ad00a2 0x106c35b88d10222 0x36402b806101ca)) (q (w 0x47c282850101be 0x1c044b8896f0ffa 0xe9c17c87030dea 0xf1438589750dee) (w 0x102437e89670746 0x55410947fb8df6 0x184039898991a2 0x1fec1a086f7110a)))) (q (q (q (w 0x25bc3fe83a705f2 0x1fee4b389750dee 0x221437b87fd0681 0x25d44b787fb00ea) (w 0x5543f781469317 0x221403080770426 0x1a143fd898b01be 0x1bdc4b787fd12ce)) (q (w 0xb41d3414792ea 0x1ff61c282e08ff7 0x52a19fc02d067d 0xd043f7893100ba) (w 0x1a1437d84110dee 0x22124b3c14712ce 0x25ca442c6f700ba 0x25be01686850dea))) (q (q (w 0x259c4b7833b12ed 0x55c216844c92cf 0x104437b80610286 0x259c0a387010df6) (w 0x25da4b7c6f50d0a 0x1a144b7814b00c2 0xd0c37b4147828e 0x51c4b386fb0822)) (q (w 0x25be08b81be828f 0x51c01489670685 0x56c23c414792ee 0xb824b3c4a70956) (w 0x1b524b9c3bf0786 0x25d610c822b042a 0x108a4c5c2fb074d 0x1bd4190498d81ca))))) (q (q (q (q (w 0x23dc44a43218092 0xc8437d840f0df2 0xc860a386850dea 0x37a4c7c3d105c1) (w 0x246c26f43218642 0x1c342608991896e 0x10b422a87030852 0xe9c4ba835b0e12)) (q (w 0xea41e2863b0e16 0x22e420e870501d2 0x140416a82db065a 0x51c34287010dea) (w 0xc8420786f90676 0x15be2b785b68643 0x103c37c83211301 0xc8638086f50df6))) (q (q (w 0x1bf22dbc1c1042d 0xc86190897992f2 0x25da4c0c11104c1 0x1bdc19e83218642) (w 0xb824bbc6fb0822 0x7a4267499386fe 0x1c1a4cac4e709da 0x60c24584790952)) (q (w 0xcd402887050222 0x14ac30d84f90912 0x1c0428084df0c16 0x1304384452b8e16) (w 0x1fbc1f9852b132f 0x103c37c84110dee 0x15c386870b0cbe 0x25d419084110dee)))) (q (q (q (w 0xd040a3863b0e16 0x3a41d48973078a 0x1bd4211841d01ca 0x104437b897d0e02) (w 0xc8437d840f0df2 0x1bd444a80d88a57 0x10a438246858d0a 0x17544ccc449112b)) (q (w 0x1c240cb855b0a5a 0x24c435b82e30a0a 0x1be419087ef0e06 0x1bec20886f7081e) (w 0x261406c452d92ee 0x1b5410b807300ee 0x51c442852d0256 0x1fbc38189310d6e))) (q (q (w 0x103c37c84110dee 0xd0429583210df6 0xc8437d84110dee 0xc861d984de828f) (w 0x51c4bc452b8982 0x14b644a8702828f 0x11da44ac45709d9 0x25de27384eb02ba)) (q (w 0xcf24bcc9490909 0x1841a24985858a 0x1a54207881c868b 0x26760aa88d09337) (w 0x7a4c4c989042d 0x109231ac63f0c6a 0x10443b4499f878a 0x79415b49a18e86)))))) (q (q (q (q (q (w 0x45c0de89a38572 0x186427f49a58226 0x243c2c445358a6a 0xc42c4c2cd0016) (w 0xc604e807f00f6 0x1ee3a684110ee5 0x1a32085c10b003d 0x972487c6950822)) (q (w 0x269e15b82b502b2 0x26a6273843d1329 0x26ae36f84110db5 0x26b632084110c89) (w 0x1dba4d7c0eb0845 0xf5c21249b1869e 0x1cf24d9c2d505b6 0x26d6422873f081e))) (q (q (w 0x4224dbc45709d1 0x60415a48419082 0x104c35f49b98572 0x103c3b549bb8d7a) (w 0x103c36049bd8eb2 0x103c32249bf8d7e 0xfcc27f49c18c86 0x1dba4e1c5010916)) (q (w 0x1b0a4e2c75d081e 0x1c32206c6bd081a 0x10124e3c50d0a36 0x1b32201c40305b6) (w 0x272635e8405869e 0x139a4e5c0e910fd 0x13aa23ac4750792 0x4224e6c4e702ba)))) (q (q (q (w 0x1f7c26f45258a4a 0x273e26087df8a0e 0x189a3f0c7e10831 0x141c1ed89d1913e) (w 0x102428683e913a7 0xc3c18a858893ab 0x27661e283a293af 0x276e287827f0545)) (q (w 0x216e28a885b0545 0x16d224ec3330939 0x12a229ac3db0a6a 0x122c24045b58372) (w 0x277e23384ac93bb 0x16224f0c0ed0569 0xb821aec36706ba 0xa9a1b3c3d3079e))) (q (q (w 0xf344c743d38466 0x129c0c2849c931f 0x17bc25149e3895a 0x17dc2dd46258c4a) (w 0xc4c24383db0bce 0x12a424b82e08bcf 0xbe41d349e591ae 0x27a61f483de93cf)) (q (w 0x1fd24a6c94d0355 0x20d420c47f58092 0x180a4f6c3dd13d7 0x27be2de84b70b96) (w 0x14c610385310b5d 0x16ac307859d0671 0x27ce1a686c293e3 0x16ae2d587d70831))))) (q (q (q (q (w 0x113a3ebc34b0d99 0xb324fac13908d6 0xeec20c45918b22 0x27e61a686bc93ef) (w 0x18b6283862d0b5d 0x186c30e85c50831 0x27f6313850693f7 0x1af24ffc3f90fc1)) (q (w 0xfa43f04a0193e6 0x186c30e86269407 0x13e430ec5070c37 0x141c43185d68c4f) (w 0x218e02b80de8baf 0x20604083cf0149 0x16ba052c3570d99 0x186c27f45af8b96))) (q (q (w 0x3a4212461b8a0e 0x17dc2cf8338940b 0x276a2fbc62b0b3f 0x161c2ba4a078b0a) (w 0x141c103862f0aeb 0x282e048822b1413 0x28361a0802b0679 0x188a507c21909b9)) (q (w 0xae2311c5070c4a 0x3a406c462582ba 0x284e07982b49423 0x141a50ac3a90839) (w 0xea41d045f78bee 0xcf45068304942f 0x28661e28976860b 0x1af250dc3c50839)))) (q (q (q (w 0xd5c3614a1d869e 0xccc20e4a1f8d9a 0x288e07586b69443 0xe62512c4590885) (w 0x13b2513c5c710be 0x28a6236844f02aa 0xb32515c139089d 0x170c20c458d8b1a)) (q (w 0x27ae4f583da945b 0x1134227802d0601 0x28c617e8454945f 0x1fc622687f108a9) (w 0x852519c46709cd 0x230c35b4a358482 0x1074212840101d6 0x28e60ab8476946f))) (q (q (w 0x18da2c7c58f0599 0x3ac2124a3b8466 0x11240a78464947b 0x115c2534a3f8886) (w 0x16f2521c4431483 0x1fa436645bd8b96 0xefc1d14a458d92 0x136a206c40d1376)) (q (w 0x289436649bb8c16 0x22ec2ea4a478d92 0x22ee13b82b28bab 0xf72524c3a90849) (w 0x10924e8c50713a2 0xe82525c423070a 0x119c2534a4d85f2 0x294608f8444949f)))))))) (q (q (q (q (q (q (q (w 0xa9a529c861072d 0x1bc4674a558446 0x50e0808142919f 0x133a0a5c1010295) (w 0x41c21644cf887a 0xc061628300885b 0xdba0e8c10503a1 0x40c0b8436f8592)) (q (w 0xdb6164836c82e3 0x20320a4c1010291 0xb14181480d8872 0xc7e163831e8607) (w 0x11da18ec2c70639 0x10e423d44778872 0x126621d849888f7 0x11e224dc43b0935))) (q (q (w 0x15c4b144798872 0x1f6e28887da92c7 0xbc2230c43108c1 0xafc18c42f1857a) (w 0x118e21884628633 0x132a232c43108c9 0x3f40e444cb886a 0x71e07e81c68393)) (q (w 0x1252098c0f90261 0x3ec0b344958866 0xbbe15e82ee82cf 0x10aa176c2bd05d9) (w 0x10244f4442b81fe 0x202e14a880a93d3 0x25d24a7c94f0ec1 0x223c4b849758466)))) (q (q (q (w 0x244e07d891292e3 0x280a4ebc2bf13ad 0xb041ae4a038812 0x27b620489ec86bb) (w 0x22fa45cc2d51171 0x149c00548bf8a1e 0x1486290800a8a4f 0x422005c5230015)) (q (w 0x151408445238a86 0x4262a481088a87 0xb3214dc5770535 0x18bc28342cd8b16) (w 0x141e31585068a8b 0x14ea29cc60f0a71 0x161c29e453b8b96 0x15062c385408a7b))) (q (q (w 0x15422a4c6150b25 0x185414d45518c2a 0x159630b85648537 0xb322a1c6170a85) (w 0x181c29042cd8c2e 0x15de303858c8a43 0x149a005c5ed0015 0x17042c745278b82)) (q (w 0x153e2bc854e8b0f 0x7a2b5c5790ad5 0x43c00f41018202 0x41e083801e821f) (w 0x7a07bc0f7003d 0x41400f41038206 0x436086801e820b 0x7a2bcc689003d))))) (q (q (q (q (w 0x1a8400f458b8d36 0x163e356801e8b1b 0x7a2c9c6a9003d 0x1abc00f45c18cb2) (w 0x7e352801e8b97 0x472008c0110239 0x6c08e4017802e 0x476345811c8037)) (q (w 0x10ae21782c30855 0x10b22f6c7230d39 0x55c406442d886e 0x41e16581068c0f) (w 0x15e207bc68701ed 0x1c842c542bb8576 0x476391811c8af3 0x163a2c5c7270b19))) (q (q (w 0x1cbc2c9458d8e66 0x164e33185c08b1f 0x7a2e0c7370b95 0x1434501401f8e56) (w 0x183e16e88b88b97 0x288a30ac8b10885 0xeb42c346178faa 0x18ae52987da875b)) (q (w 0x18be1d980e90c6d 0x12b232cc89f0b35 0x240c0c2811108f2 0x85a343c9670cc7) (w 0x4408246898052 0x1004211468b802e 0x1a761f184228d37 0x274a350c89f13f9)))) (q (q (q (w 0xccc25546a58626 0x1ab622e88408d53 0x15ea357c00f1311 0x149c2b447218fba) (w 0x137c43083988e47 0x107407483d6901b 0x167c2dd48b98846 0x274e022831e8b3f)) (q (w 0x1af2501c343067a 0x6144814a53949a 0x141a52bc4a7095a 0x1b2c36689dd1292) (w 0x296e13e852894b3 0xa9252ec30d0681 0xf4c31b4a5f9186 0x298607880ef0d6e))) (q (q (w 0x5c2531c18511e9 0x1c841534a658086 0xc4c3f786bc94cf 0x1f3c2704a69861a) (w 0x4433f47cf854e 0x6dc535c0170036 0xad415b824f0492 0x122c30d4a6d8d8e)) (q (w 0x278a30dc6cb0d9a 0xbfc1d34a6f88ce 0x12dc2fd84f894e3 0x29ce26084290916) (w 0x275a53ac277056d 0x19641ed4a7786d2 0x29e643985d28cb3 0x10a42458a4709f2)))))) (q (q (q (q (q (w 0x29ee2c282a2948f 0x29f61ee88a10731 0x180e30185bd07b9 0x1b044df841114a5) (w 0x2036048880c94a7 0x14d624583130a69 0x110c1ed85bd0bb1 0x29aa53fc31305ca)) (q (w 0x2a06363824b04a2 0x291a539ca730d95 0x1b2c36486cd0982 0xd9435f83a105c6) (w 0x291e36686c914e6 0x18642d3862f072d 0x122c3f884f905c6 0x1aec1b286cb085a))) (q (q (w 0x1b3c36884c10d8e 0x122c3654a738d9a 0x2722542c4f91507 0x291c53986bf149a) (w 0xf8c36786d1084a 0x26fc4b8840c9393 0x1b041bf83851392 0x1aec36382e10da6)) (q (w 0x12740888478881b 0x13e24e4c96714ae 0x21cc1ed84b708fa 0x182c41988e708fb) (w 0x136a523c4c10c12 0x295c22b8a470c5e 0x1afc1b286cb084a 0x1304360838507c6)))) (q (q (q (w 0xb8436986cf0da2 0xe8c20686bb0d8e 0x1b1c170837f070a 0x294c4e4462f8d76) (w 0xdfc1c2840d0c5e 0x103635d86c705c2 0x188631085850551 0x90435b88c309fe)) (q (w 0x185e10c86d30c2e 0x186c075827f0d6d 0x1b2c24584250c2e 0x196c36983e30d9a) (w 0x3445a83428c2f 0x1af4182831f008a 0x1b24365842914fe 0x1afc1b286171466))) (q (q (w 0x1b3c36083ff07c6 0x1034273845709d6 0x1b1c17083850716 0xe141bf83a30d76) (w 0x103635d86c705c2 0xdfc20683a3137d 0x1aec36382e1070a 0x24b230bc41d081b)) (q (w 0x13041f9862f84fe 0x272651786c8925b 0x402523c0910731 0x10342114a538052) (w 0x2036115880c881b 0xfcc13f860d09bd 0x161c2f5460d8982 0x25242d64a73892a))))) (q (q (q (q (w 0xb9421483970902 0x1892543c3650626 0x1834369462582b6 0x2a24072865a9513) (w 0x18dc1d98a8b8466 0x2a3607586b701d2 0x2102547c4c10da5 0x6f2248c4930922)) (q (w 0x124e15c82b50302 0x1ada548c2770569 0x103436080eb1516 0x185c1d483cf0c6e) (w 0x1b4435d86c705c2 0xa1c15b440d8d9e 0x1072549c1b71517 0x298c2534a95879a))) (q (q (w 0x2a5e1ad83a294c7 0xb8420683cd0c2d 0x270a206c6bb0d8e 0x185e282827f1062) (w 0xdbc418c0770d5d 0x13f411986209387 0xf8c51e8a370d6e 0x18dc36984c1083a)) (q (w 0x1b3c368840d01d2 0x17fc2dc4a37884a 0x27be4f783da9533 0x1b324f0c23f13c1) (w 0x136c542845713c6 0x16e441987cd0c32 0x362542c3e30d8e 0xc4c54283df015a)))) (q (q (q (w 0x1b0435e83e30d96 0x1b3c2608a370752 0x2a1636984230da2 0x16e43e68a4109b5) (w 0x16541784a4187b6 0xc3452042f1859a 0x29ae3638a6a9483 0x13e2230c15108c1)) (q (w 0x5e424a4a9b8916 0x24720bcc4f909fa 0xc24253449588ae 0x2a761738338923b) (w 0x118626d846109bd 0x120254fc2e30749 0x1782193c32b064e 0x27ec27e4aa18a52))) (q (q (w 0x161c2f5817893f7 0x17ae2608a9a82f3 0x2a8e22a8309089d 0x1062513ca270831) (w 0x1cc1094aa587f2 0xf8c5468422954f 0x1b2c36083650d4a 0x1afc1a686c30da2)) (q (w 0xb941cb4a8d8d9e 0x28ee51d89ce9553 0x29865308a5f0d6d 0x28ee1d483c71475) (w 0x161451d8a61083d 0xd343618a8d0a8a 0x1b4436986cf0d6e 0x2a141e18424883f))))))) (q (q (q (q (q (q (w 0x298617b83a49477 0x3bc31b823314cd 0x28dc16a82d7080e 0x2a3419b8a3b0836) (w 0x107c368834d0d86 0xf0c20e441f8d6e 0xb542348a56950b 0x2aae1ad84ba88d3)) (q (w 0xd3436189af083d 0x2ab420d8a3a955b 0x1b0c5468337146e 0x7045554a37869a) (w 0x109407884069477 0xb5416b83c3083a 0x1b0c20f8a8d146e 0x2c41ae441f869a))) (q (q (w 0x2a3612082b2946f 0x50a555c81909fd 0x2ab6227844d005a 0xb82557c219054d) (w 0x28ba558c3c90782 0xae2559c44d060e 0xe2c4ca4ab584a6 0x2ae62338a33156f)) (q (w 0x2aee16b846f1329 0x59a55ec4cf09d5 0x12da2a8c5230aa2 0x10a455fc6290bfe) (w 0x2b0e0ac84ac9583 0x111a562c1cf042d 0x7b42674ac788ae 0x2b2e0bd81ba9593)))) (q (q (q (w 0x1032566c3e30839 0x286a567c2d705b6 0x44c2674ad1865a 0x12342c44ad388ee) (w 0x121c24082e9006e 0x119c36484290886 0x261c2f289e90fae 0x27f41b083690b7a)) (q (w 0x1b1435288010c52 0x1b3c20f867d0d72 0x1b041f486cb0626 0x129c36647d788ae) (w 0x12fc27c84890916 0x107c3ee861909ce 0x1f5c36083e90d96 0x10123ebc6c30da6))) (q (q (w 0x107c363899508ce 0x1afa202c7d7159e 0x290c17182e5074a 0x261c2f284810912) (w 0x10a431489fd14b2 0x1b3c36984050d92 0x101636086cb0626 0xf7a3ebc36114ed)) (q (w 0x275a41ac419106a 0xd945544a438126 0x162253bc62d14b3 0x39432d80b107de) (w 0xf8404580ad01b2 0x16bc2de8a9d0732 0xc4c35288010b42 0x1afc31b83650d96))))) (q (q (q (q (w 0x263c1e283d50646 0x1b0420283a913e6 0x1b1436386bb0d9e 0x101620f867d0d72) (w 0xaca20fc2790545 0xc343f54a9d850e 0x20cc1cb83db0fd7 0x28b65168aa98b4e)) (q (w 0x2b561d487e10d85 0xc1256bc2f90899 0x110a56cc33d060e 0x2b6e17186c90852) (w 0xe8256ec33d0fde 0xe861ad8a4d15b6 0x1b2c56e830d13aa 0x261c22b84050d7a))) (q (q (w 0x128a526c6cf0c52 0x13342754adb8916 0x2b7e17d83a4899b 0x1b32526ca4d0da5) (w 0x13e424484a71506 0x139c25f87dd0c32 0xf6a526c6d3149a 0xe8656e830d0742)) (q (w 0x293656a8a4d0d85 0xc6643c85970631 0x165e238846711a1 0x1b342768a83842a) (w 0x25435a8357048e 0xb8c1ce80690a3a 0x19f435c833d141a 0xc4443c84050d7a)))) (q (q (q (w 0xeac35c86c50d96 0x1f841d886370b5e 0xf6c1ee8039061a 0x1b3c1b288010b7a) (w 0x2b543618a4d0d7e 0x291e1d88a468623 0xbba188c3110d81 0x961cc8397004a)) (q (w 0xe92177c3651459 0x17d43f04a2d85f2 0x13e41948178949b 0x1f343f684e082f3) (w 0xd6c03b83db0b72 0xa433f8143074e 0xd0c53483a9008a 0xc443688a2d0fde))) (q (q (w 0x11540ab84570d96 0x1aec2168ad705f2 0x1fb636084050d7a 0x2932534c4c109f9) (w 0x1fb618886c30fda 0xe9a3ecc7d90831 0x2a5c25b4ad586b6 0x1f841d483a109a6)) (q (w 0x10a420286bd0d82 0x17fc4c388010b7a 0x1b3c36886c90c52 0x16521d0c6cb149a) (w 0x1fb41d04595859a 0x1112188c3110d86 0x2aa2093c45d024e 0xb8c22143a186ca)))))) (q (q (q (q (q (w 0x293601481428fdb 0x132a570c2410569 0x1ff2265c5870c0a 0xddc2654605865a) (w 0x76e27f84f903b6 0xd0a1bbc32f094d 0x132e17c87ef13a6 0x1ff616a82f31405)) (q (w 0x295a331c32f0cc5 0x198c4b3437786ee 0x16d623585b48cc7 0x264a055c1eb0155) (w 0x159c0e34993865a 0xc441f486c093a7 0x119c56b43118d86 0xc4618886d295c7))) (q (q (w 0x2832572c1411461 0xdf41b74ae7861a 0x113418587f095d3 0x2bb60a9814295d7) (w 0xe5a577c3650731 0xd943674af186ca 0x2bd62608a4495e7 0xc4257bc4c110b5)) (q (w 0xd944064af9931a 0xc1c501480d8982 0x1004206842515f7 0x101435e831115f2) (w 0xf6c450839c95f3 0xc440728af895fb 0xb5421687f095f3 0x1b444b38af495ff)))) (q (q (q (w 0x1af418883c505f2 0x2bd61d486c7080a 0x2bd435f862d15e1 0xb54307833305c6) (w 0x109421183a9080e 0x101435e8311159e 0x18b657c86d30d82 0x1af452282f915fd)) (q (w 0x1b4435d86c7080a 0x29041ad89e6948b 0x290619e832f0cc6 0x290457a84890c4d) (w 0x25cc36884c1148a 0x1af418883c50786 0xfcc35d86c7080a 0x2be432d86d30d82))) (q (q (w 0x15ec52f4a418752 0xd940758aa90d6e 0xc441d48a410d7e 0x1b041f984050d7a) (w 0x18b457c865b0da6 0x1b4422b89949483 0x21cc36585eb15ba 0x1b3431489fd130e)) (q (w 0x196c36986c107e6 0x107457c8407065a 0xc443638acf1482 0x2b72522c4050d7a) (w 0x129c22b86cb0bae 0x101c1968a21148a 0x2b3c520841d15f2 0x175e18884050d7a))))) (q (q (q (q (w 0x3ac35b88c30c35 0x1b4c36083f30c5a 0x186e57c83110cb6 0x186c55c892d0da1) (w 0x175c18280eb0d6e 0x107420382d5065a 0x2b3c360862d1482 0x1b1c20286bd0622)) (q (w 0x1b4c57c865b0d76 0x70410843118d9e 0x71c2b58590880b 0x175e14282b48ad7) (w 0x143c35b8a8101d6 0x1424368847114d6 0x186e188850b0d9a 0x143c35b84ab036e))) (q (q (w 0xc4428586cd1402 0x263c24b861a8c5b 0x142c36686c70d76 0x28f418885090da2) (w 0x143c35b8a010c5a 0x2a1c4e4461b8622 0x1afc36786cb085a 0x13b41d483d1078a)) (q (w 0x12b424481b71502 0x1b0435d861b094e 0x142c3668a010d7a 0x143c35b85090da2) (w 0x17a230dc6d30622 0xccc25345e98b42 0x1434369462d85c2 0x143c51149c98622)))) (q (q (q (w 0x293c56c4a238622 0x288c211832d0666 0x1b1c35d898f078a 0x142c36685090da2) (w 0x2724361861b0622 0x1b4c28786b7147a 0xc464e486c30622 0x13b230dc4670899)) (q (w 0x56c24949c984a2 0xfe455584189447 0x29161c384ce9483 0xfe44fd4a5f89d2) (w 0x44c08b81bc93f7 0xd8c0fa81c69553 0x158c21584b70972 0x124429485230b9e))) (q (q (w 0x27ea1b1c28108be 0x56c23d442b8a06 0xa0c1b145638616 0x13e426f84db0fb6) (w 0x140c26084fd0bd6 0x171443985c311ce 0x1afa1b1c5c70f9a 0x60c0de45cf8762)) (q (w 0x1b841a686da9557 0x2bd61ab86e095bb 0x1baa57cc3570dd5 0xd3c36d4aff869e) (w 0x2c0e1a686e09603 0x2082582caf50dd5 0x8cc3774b07869a 0x1bbc1dd86389613))))))))) (q (q (q (q (q (q (q (q (w 0x8be117841e9617 0x107e20083ff05c1 0x5c3404b0d883a 0x12da587c6e50036) (w 0x67c5764b118982 0xfac4f64aed8052 0x2c3e0088b0e9627 0x2c5625681570349)) (q (w 0x6aa58bc1af034d 0x228a58cc94d0292 0x113a451caf106ca 0x39406d4b1b826a) (w 0x23a427c4b1d8172 0xd0a58fc60b10e6 0x166419c4b2180c2 0x27c452c45998c12))) (q (q (w 0x22841cb49f185ca 0x2fc34048a187c2 0x1ef42224b238182 0x2c3a592c2a90f7b) (w 0x93c15c4b0f8dca 0xa3c12482b4964f 0x1f3e22c87ce851f 0x1f6a594c1570291)) (q (w 0x3ac57a4b2b8f9a 0x2cb609a81a495eb 0x2cbe1438285161d 0x652598c33312cd) (w 0x14343f04b338a66 0x9241278b0e966b 0x2ce608f8196966f 0x14259dc9870889)))) (q (q (q (w 0x2cf625583350306 0x25da55bcab709cd 0x12da569c99515a6 0x2d062248b3f8bfa) (w 0x86425b89010411 0x240627384ed097e 0x12e25a1c1af0955 0x15842ed45fd8bfa)) (q (w 0x6622edc4490ac3 0x1844864b458a66 0x88c2b68206968f 0x217642e82a68adb) (w 0x262c5a4cae90749 0x30434c898b85f6 0x2d1c40480df017e 0x1fd406f4b47921a))) (q (q (w 0x2176111885c9697 0xe8c5a6c3070605 0x1d025a8c3a7169f 0x2d563bf8b53869e) (w 0x147a2b6c5050ad9 0x4f410a4b5788ce 0x40c08081aa96b3 0xb14163834496b7)) (q (w 0x2d7603088ee868b 0x2d74030888901bd 0x2d1c204840b0ea2 0x12c58c4b47921a) (w 0x2d7e1a1834105f2 0x113422a81570285 0x36405f895496c3 0x1f143bf4b6381ba))))) (q (q (q (q (w 0x2d9e02e88dc96cb 0x11525b4c30b08a5 0xbe45b04b6b85f2 0x220e3fa888296db) (w 0x4b609681231221 0x220e47780bf1105 0x37a488c429096d 0x234c3cb48839106)) (q (w 0xaf42ca82ec96df 0x2dc622b84448b2b 0x19125b9c9190975 0x1b025bac6470812) (w 0x1e1a5bbc6c30812 0x2de621b843915ae 0x2dee37084090dbd 0x1dc25bbcb4716ed))) (q (q (w 0x2a725bec7810812 0x10243c14b7f836e 0x129c3c74b818ee6 0xe925c1c4390876) (w 0x95a5c2c30b0612 0x13ac4e681e5055a 0x220e441890c970f 0xe9c1d1802b1699)) (q (w 0x2dc65b884e8969b 0x11525c4c3a9153d 0x13725c5c0290056 0x10b422a4b8d8982) (w 0x25544414b8f85f2 0x2e461ec83a292ab 0xdac5c9c3850745 0x2e5e48c84bc972b)))) (q (q (q (w 0x4ac2edc2e30bb5 0x73c03b8b7b074e 0x176a5cccb770a0a 0x176e5bb812b0a0a) (w 0x864176808d0411 0xf2c274854916ea 0xaf422b8b8110f2 0x10d425f84c1098e)) (q (w 0x261c25b8449088a 0x15642ad8919105a 0xdf41708323032e 0x176c1d383a506b6) (w 0x2e644c48b7b0256 0x1ff45be88570852 0x21545bb895912b6 0x223c1c88b470a0a))) (q (q (w 0x220c486805d066e 0x24344478b8f12aa 0x7cc2168b6085db 0x243402e82f9168e) (w 0xf622edc883111e 0x51c12083d98ffa 0x84c10c809f1096 0xdf403b85db16f6)) (q (w 0x40408f89e7145a 0x223c02e805705da 0x220c4868b7716c6 0x1ff60e789888bb7) (w 0x4045a385db0296 0x223c02e805705da 0x13ea176c883121a 0xbb440445db920a)))))) (q (q (q (q (q (w 0x2026095877a85db 0x212e52b83090685 0x64242ac467089d 0x2c7c26f4857823e) (w 0x2172441c4c10776 0x217628285010122 0x3ac07481471382 0xf54212490d85da)) (q (w 0x2a434d836692ab 0x227234dc71905da 0x1dd434d866904fe 0x1414280885d0c8a) (w 0x1a6e486840f10a6 0x288a42ec80f05d9 0x227615c84e9149e 0xb8444e89cb1365))) (q (q (w 0x1c644298307116a 0x211c21283850316 0x26d442e805d108a 0x13f425f84ff0912) (w 0x140415a877504ee 0x2176176842307c6 0x21cc42e860f1405 0x108c1c281970ab2)) (q (w 0xbb44da8505084a 0x103c486869b0df6 0x1dcc1e684248c1f 0xbb404089c10456) (w 0xccc564889c8103 0x109421182b5131e 0x88c11586fb0ee6 0x1a6e38c885305da)))) (q (q (q (w 0x191442ec92301b1 0x266a040c0810d36 0x4ac4de8b6710ba 0x51a34dc9b50c1e) (w 0x128c44e85f9140e 0x122c227845709c6 0x293c4e2876d085a 0xccc334869b07ae)) (q (w 0x140417087750802 0x62c08f80810a0a 0x4ac4de8b671336 0x26d442987190c1e) (w 0xbb42118385081e 0x20417a8b688103 0x183c09589bd023e 0x2061768425136a))) (q (q (w 0x103c1d98af70ee1 0xdec24842f58a0a 0xea4233809d138a 0x12fc0eb84eb09d2) (w 0xdee38b86930ece 0x124416685a506b1 0xbb420a83fd07f6 0x1c5c3498767108a)) (q (w 0x70c3b84359881e 0xdec1ac84fc87f7 0x27121acc40f0a02 0x13a422b84670946) (w 0xfec1ac84fb097e 0x103c13f82f50ee6 0x15f443980910ada 0x1604297857f0a72))))) (q (q (q (q (w 0x14142808223054e 0x19a40a389c10eea 0x20407280eb01d2 0x183c0958121137a) (w 0x84a040c40f05da 0xd664b582f584e2 0x20436f88d50d2a 0x1dd2040c40f136a)) (q (w 0x3621bdc7710982 0x37402e840f1112 0x7143b843fd936a 0x65438b87671226) (w 0x2d406c44918eda 0x169608f85b68adb 0x48409485570921 0x244103890d07f6))) (q (q (w 0x15ec42c80e91382 0x20410c8501054e 0x141417680eb028e 0x2ce21fdc40f07fa) (w 0x257427344918a0a 0x12e425e84bf0726 0x2d9c4de87710852 0x103c4da80730d2a)) (q (w 0x211a1c9c2170382 0xe4c06f805d039e 0x239c2e889b5108a 0x15ec2ab8491042e) (w 0x20410c8501054e 0xbb407581470a0a 0x103c1fd86df07fa 0x10b21c9c40f0eda)))) (q (q (q (w 0x65c08f844f0e32 0xa9c2bd855707f7 0x51c20782190a02 0xff428282ed01d6) (w 0x1246040839309ca 0x26f40958ac50dbd 0x155c0cb811f0922 0x86428082a70af6)) (q (w 0x3ac0a385050102 0x124620782ed07fa 0x12f425b81d7038d 0x149c2b487710852) (w 0xc41ca80910116 0x19a438b86930ece 0xe5620786950042 0x1db41ca81650329))) (q (q (w 0x124434a8b67137a 0xe4c1d4898f0646 0x39438c89b510a6 0x239c2ab80e91382) (w 0xa9c2bf85390af6 0x20410c8501081e 0xff407581470a0a 0x298c256439385da)) (q (w 0x1246216844e872b 0x27143e783fb1379 0xecc2708457072a 0x155c3e683930ee6) (w 0x2704153857b0afe 0xff407580e9028e 0x141428080810432 0x2060c5840f05da))))))) (q (q (q (q (q (q (w 0x2041c9c0571695 0xc2445a4081936a 0xfee0c48016872b 0x36a1fec3071169) (w 0x9cc0d54539816e 0xd0c444802d0ad3 0x210c4da89bf01be 0x206422840f0102)) (q (w 0x1bda2dbc4290971 0x1b522fcc6fd0696 0x1b82307c7d51122 0xa6456e469b9012) (w 0x202613f866a8f9f 0x1c1a422c0b901b1 0xd5c37e45f98bf2 0x1eca42ec707108f))) (q (q (w 0x149c2aa48918a32 0x442c6452782ce 0x422aac793002e 0x69244ec1b1035a) (w 0x47400b80110206 0x47400b80110202 0x5c0088694921b 0x256602d80dc9247)) (q (w 0x256e0b78055034d 0x24324aec0e712b1 0x25764ae895b0bda 0x25764ae80e710fd) (w 0x294a503c3af13d9 0x288e0d381a50082 0x257414380e7056d 0x29aa4aec24f0492)))) (q (q (q (w 0xadc59782870532 0x92411f895d01ce 0x41413a495d849e 0x36c0ce805514a7) (w 0x298e43f811d12b2 0x2c7e030834f0d19 0x2564060858f16b6 0x4740da887f14c6)) (q (w 0xac41278249035a 0x9d2531c95d0556 0x258c50e41d183a2 0x21fc53686cd01ba) (w 0x2c8c49a8b0094db 0x2a4c375887f03a2 0x29b414c8b3702f6 0x257415882ab14c6))) (q (q (w 0x2432155c249047e 0xdfc1b7490d8036 0xfcc310896492bb 0x176c26e4a6384fe) (w 0x6c41f45db8a06 0x5a40b7801114db 0xd3c37b4b478e02 0x4400b8a6c96c7)) (q (w 0x6bc5114a6d8e02 0x122c22c85da96d3 0x20fa2edc4ab0e0e 0x13042ed4b7580b6) (w 0x9dc38185db8e12 0x29b40c381810e16 0x2dee1a686fc96ef 0x9a40d24b7d81d2))))) (q (q (q (q (w 0x183c12c81591703 0x90c5bb4b8f83ca 0x7941558219171e 0x6040c385da96ef) (w 0x1c2c5bb815514da 0x9dc15587030432 0x16c4a545db83ca 0x2ddc0a481a496ef)) (q (w 0x183c536817d0302 0x7942ed824704aa 0x260c44945db8556 0x2d1c0d281ab035e) (w 0x2dea5a3c60f14da 0x16c44981031396 0x1bd40d281a902de 0x2dde15581590c1e))) (q (q (w 0x183a5c7c0bf01bd 0x2e6606f82ab0ad2 0x2e6e02a805b021d 0x2d1c30786f51732) (w 0x179a5ccc2ab16ee 0x1bec449842907d2 0xd6c0af80df0e12 0x2fc03c86fd04ea)) (q (w 0x7740f38b991396 0x1c0c2828b77168e 0x12aa2edc5db0556 0x2b142ed4b4782fe) (w 0x2dd602a8b7496ef 0x6a40b5805b0205 0x1bda5ccc1af034a 0x2e7e37e8b9d869a)))) (q (q (q (w 0x37c4428b7d01b1 0x12ec1f986029743 0x2e438486fb0cbe 0xe8c1ad80ad0a0a) (w 0x180e1d483af0df2 0x182447385b70e11 0x2e84281860309be 0x2a641ef45b7932e)) (q (w 0x10a418983f30972 0x1c2437d865f0982 0x2b428288850172 0x2e8e04f80dc8c07) (w 0x3a437e4ba58746 0x2e8430185b701ba 0x1c2c5bb82170382 0x1c0c10c85db048e))) (q (q (w 0xaac4cb45b78556 0x1bf41a18b9c8bb7 0xb402d895901d2 0xaac301c60f0292) (w 0x2d025bbc5b702aa 0x108a5a0c2e506ca 0xf8c1f486fd01d2 0x2d3a5d0c50513de)) (q (w 0xd6c5a7c3a70ff6 0x10a45a086f91742 0xc4c19b811f0e06 0xaac2ed85b70e12) (w 0x1f663ec84de9683 0xfcc5d0c6f9075e 0x27c32f86fd0746 0x141428180e101d2)))))) (q (q (q (q (q (w 0x23425d3c2ab0432 0x37449a8ba980c2 0x2ea60148ba89757 0x11741a982811081) (w 0x1f3430c84dd09fa 0x27b42dc8833076a 0x2ea406f80ad07ba 0x197c37e835b07e6)) (q (w 0x2eac07080e9174e 0x14142818b410dee 0x1a0c37f86f30432 0x55411c8a6d02e6) (w 0x1c0c2ed85b716ee 0x117615586fb0556 0x117438582470c05 0x117615585b702aa))) (q (q (w 0x16de05f80c1107d 0x176e307813f10f9 0x16da301c1410b6d 0x180e301860f027e) (w 0x37c43ec34d1125 0x176c07486fd1683 0x176e155845d0c06 0xd3437b8a2d1741)) (q (w 0x1bf41fc87090982 0x384074809f0cbe 0x176c123870b01b2 0x86428285030c06) (w 0x22122edc45d0556 0x16da5bbc893158a 0x1bdc5bb80df16ce 0xaac07486fd069a)))) (q (q (q (w 0xc025bbc5db08ba 0xac3424ba19546 0x2ddc37a842d08aa 0x1176155845d0bb6) (w 0x1ce10b807301b1 0x1c145bb845d01b9 0xb9437c445d8556 0x5540d245db8e06)) (q (w 0xb8c22a468582b2 0x140c1b28a0696ef 0x2e9e3f285ba940f 0x1176155845d0e19) (w 0x17d25d5c3570f1d 0x18c26089fb145a 0x37c36988c30d9e 0x5400785050a06))) (q (q (w 0x27c14b865b0da2 0x272c36180d901c2 0x91c468845d052e 0x2eb6562800f0486) (w 0x1886281862109f9 0x18841fc83e90cd1 0xd343a746218982 0x2ec61a6874a975f)) (q (w 0xd3c3d846218c42 0x2ebc3108bb38e9a 0x188449d884e8c43 0x9dc14981871686) (w 0x3840d0806104ea 0xa5c4e580d901be 0x864562820d175a 0x91c11c845d0556))))) (q (q (q (q (w 0x2d0e02d80de8c43 0x364074834d0d31 0x16c02a89630d1a 0x188422e829701be) (w 0x36407489f2975b 0xa5c31089630d7a 0x188606f8bad08ba 0x188414b8b0701bd)) (q (w 0x1b825d6c45d052a 0xa543108bad1422 0x2eb6139862188ba 0xb41d28a070db9) (w 0x93437781ab0dda 0xfac04f805b015a 0x1f544ac80e9112e 0x2e432e82ab1646))) (q (q (w 0x117414a86210dbe 0x5540d14bb5975a 0x2da457c4bb782b2 0x2eb45da8bb7161e) (w 0x16c4ac80e9112e 0x1f5436c8b23017e 0x188422e82950556 0x1f561a6893e8557)) (q (w 0x24fe1f483eb0cf5 0xaac5b4c13b0355 0x2ed61a6868c975b 0x1a625dcc0c1017e) (w 0x3725ddc0c1017e 0xd145dc4bbd81d2 0x2eec05f80c116b6 0x2eb63108bad177a)))) (q (q (q (w 0x163a5dfc0bf0c41 0x183439d4bc1869e 0x164c05187330752 0xb4c44480b9010a) (w 0x35c5df810d0b82 0x140c5d6805b00aa 0x8e4310845d0432 0x2a225d6c2ab048e)) (q (w 0x2b3c04280a30752 0x1b3c32d86d10432 0x2efe5388b4c9513 0x17435e8a8913e5) (w 0x8e428189f381ae 0x19fc36082ab048e 0x188405c80bf0182 0x2a265d6845d052e))) (q (q (w 0xd6c5d28af30d7d 0x2bce22e82970d82 0xea42fa8adf0d79 0xfac57989ed069a) (w 0x196c5448bbd0d86 0x30405f80b90cfe 0xa5c2818bad0d82 0x91c31080ad08ba)) (q (w 0x2da44654a898556 0x2e965d280750182 0x2e945d6c05b1195 0x281a5d2c0bf0182) (w 0x1de43b4879307d6 0x445de87970cde 0x2f0e14b8a6b00b6 0x2e45d28691110e)))))))) (q (q (q (q (q (q (q (w 0x47453580bf0182 0x2b422e82971512 0x90c12382390c42 0x2e45e14a898556) (w 0x47405f86910206 0x27b25d2c047015a 0x2bcc36183eb0bea 0x1b040568503177a)) (q (w 0x5a414b80b90cb6 0x91c1218a89174a 0x117431082ab0472 0x2e40b486c113e6) (w 0x2a245d282970a06 0xaac11c82470486 0x27ce007845d0c42 0x27cc05f81690cfd))) (q (q (w 0x8e422e8297174a 0x11c1558243048e 0xe92121c6211512 0x85c01680291746) (w 0x11c05f826d0206 0xaac5448243111e 0xf1413042438c42 0x4f403142ab81ea)) (q (w 0x2ea2310cb4d08bb 0x27ce0aa862113ce 0x1dba544c5031625 0x18c2579c73f0696) (w 0x1912589c6790776 0x26525d1c7730776 0xaac1d28303170a 0x2e1423c499584c2)))) (q (q (q (w 0x213c25687d4974b 0x2c0e1e28b029787 0x69402d81550291 0x2340184bc5834e) (w 0x1fec0168b48978f 0x6a5e5c1ab1793 0xab40f28995051a 0x684310827506d6)) (q (w 0x73c10b8155027a 0xe8a4cac015001e 0x2ec43c0496d92da 0x1d1c1a6877c979b) (w 0x90c137896c979f 0x2f460b78b430206 0x179a5e9c7f30ef9 0x1dec3b288d90852))) (q (q (w 0x1f542f3c5050e82 0x113c2568bd3179a 0x96c12e80eb02ba 0xd343a14bd38486) (w 0x105407a82510036 0x94400d4bd58486 0x95a5ebc8970ef2 0x273607583c5139a)) (q (w 0x2f4c4e68bd517ad 0x2bfa4e6c243099e 0xc0c5198983052a 0xf1427383a5170a) (w 0x90c125889301ea 0x13043ec4aff83d2 0xd34320874d0776 0x864282850307d2))))) (q (q (q (q (w 0xb8c2cf4bd38486 0xc4c22a859f87b6 0x2f4c3a088d90bce 0xd343b245e78a0a) (w 0x1e122f3c5e71086 0x179c5e64843975e 0x96c0758843179e 0x62c12189cd15fe)) (q (w 0x674030816902be 0x37c0d082170342 0x10b41b5807706b6 0x5bc5a1810317a2) (w 0x27361a6871c8bcf 0x2bfe1a2871101d6 0x20fc14a88cb0db1 0x2d0c2f3801d15fe))) (q (q (w 0xa5459145e782de 0x2bfe05f88cb107e 0x1de22f3c2730bcd 0x9440084bcf869a) (w 0x1f5449d4bd18496 0x21f444b493b928e 0x223c0818ac510fb 0x38c5a180df0342)) (q (w 0x5bc2f380e50172 0x2dd414a88248bcf 0x374412c18b00b6 0x3725ecc87f17ab) (w 0x9a415b4bad975a 0x21fc5d68bd9033a 0x9cc06d4bdb82de 0x4722f3c5e717b6)))) (q (q (q (w 0x2cb408081e5050e 0x2f6e5e281a5056e 0x179c5ed81b51781 0x2eb402d80610d1a) (w 0x2f6e43f80dd00aa 0x2eb45eec0c101b1 0x2eb643f8bdb17b2 0x79413a8bcb15fd)) (q (w 0x20945db825703ba 0x209612185e7111a 0x2094465805b16d1 0x68a412c5e7111a) (w 0x68e465805b0276 0x2da613a81dd03a1 0xab40d181a701ae 0x2eb444688250562))) (q (q (w 0x27943bf41a38bce 0xd345eb8779069e 0x2f0c1d183c1003a 0x37c03080eb0316) (w 0x69403b83a70896 0xac45e28b2d04ba 0x9d40e7824303ba 0x179c05f8bad055a)) (q (w 0xd3444b48258346 0x3c3108ac4912f 0x96c1e2887c976f 0x18444683a3176e) (w 0x20940d180bf01be 0x3945e7425b8486 0x265408c87430526 0x9d40f2868504ae)))))) (q (q (q (q (q (w 0x184412825b00ee 0x2eb40d180bf01be 0x2b5a0d1c2430bce 0xb8212dca2d09ca) (w 0x96c03145e786d6 0x2fc46880df104b 0x223c216800f002a 0x139a43ec15504c2)) (q (w 0xe041be83a50896 0xa5c535499586de 0xaac1d14bad94da 0x37c01488d1132a) (w 0x984135828d01b2 0x2f24465499582aa 0x265413a80c1176f 0x554121887d175a))) (q (q (w 0x21f60d1860f041a 0x9d406080bf176d 0x183c106887d03ca 0xd34442487d8346) (w 0x2eb64c18884932b 0x68c3078265042d 0xaac0ae844e976f 0xdba155c3a3169a)) (q (w 0x15c155897f92fe 0xac5a48bbe8557 0x2f0e4658bbf80ba 0x223c072842d0556) (w 0x21f4562821703ba 0xaae0d1860f0486 0x3645e1c0c11785 0x183c43e8ac50556)))) (q (q (q (w 0x9c406f42ab8346 0x183c10b82ab1797 0x3d2155c87d0346 0x90c06e80df0172) (w 0x34c07a4bcf8556 0x232c060803d01b2 0xe0c1bf83a50056 0x9821c1c36f06fa)) (q (w 0x10b4227815d09ca 0xac4658057169a 0x2f3c1c183a3074e 0x2b140ee8bb70556) (w 0x90c447887d042e 0x232a155c1a30c1e 0x85a1c1c0430056 0x30413688cb0ff6))) (q (q (w 0xe0e1d3838301be 0x2fc56289f301bd 0xe0e1c1800f002a 0x5c408b882504c1) (w 0x1abc06f8155085a 0x5405f81cf158a 0x183c155888f001e 0x85a357c2430346)) (q (w 0x232c01487fb84de 0x183c15580df0086 0xaac13986af0346 0x2c3c14c8a808557) (w 0x1abe128824b0482 0x209613a807703a1 0x21f656e82991401 0x27ce50f82991609))))) (q (q (q (q (w 0x68c12084e5095a 0x280615580eb0562 0xcec4bb8b3d05c1 0x2db4267840312f6) (w 0xe9406f842d00c6 0x100e164800f06d6 0xe94540c02b01bd 0x5fc0b684030206)) (q (w 0x100e1648119104a 0xe9408682fb10f9 0x280420180c1017e 0x68c357824b0482) (w 0xb2415580eb055a 0x209603180de8807 0x27ca43ec403074d 0xe8c1e084e513ca))) (q (q (w 0x464120887d058a 0x3ac15881a30d5e 0xe9a1e0c4030556 0x2efc06e44039692) (w 0xa6433f487d90fe 0x744060887d1646 0x90443f82b702f6 0x68c35782870496)) (q (w 0x38c1e046af8556 0x2e421e0c2ab0d5e 0xb5416d86af86de 0x1cfc5e9874a93cb) (w 0x13824f9c843069a 0x1d943c183130b32 0x115c4f9877d0e82 0x2d341d482e3089e)))) (q (q (q (w 0x141428183a3074e 0x1666447842d0432 0xc4c32cc6590671 0x1df43a0876511b2) (w 0x141432c49f38a0a 0x1d2c5e9874e8cb3 0xd3439f4a01869a 0xb8c4f98a0115bb)) (q (w 0xd6c1b7837d074a 0x9d402b820d0b32 0x232c060816d01be 0x38c1e0824304be) (w 0x166615580eb055a 0x27ce36082990dbd 0x27cc11e8237002d 0xaac0d186950ed2))) (q (q (w 0xb6416f86ae9403 0x8dc46580170d5f 0x1b3a582c0eb047a 0x1b4c3688a1f1106) (w 0x90c10c85030c6e 0x220c1a087ce9107 0xac40d180430096 0x90c1e08b0501d6)) (q (w 0x38c2cc8a01127e 0x2c140608b690556 0xaac1e08599055a 0xa643404a018486) (w 0x13043764b3d8cfe 0x10642e387cd09be 0x2c145008b3c9693 0x90c15583c10b32))))))) (q (q (q (q (q (q (w 0xa643704a018346 0x2c145008b698d86 0xf040d182430b32 0x2d222ccc2ab01d6) (w 0x1bbc37883f90776 0x140c14c86390cba 0x280612182190a0a 0x196c36983f91105)) (q (w 0x28b41b583d89107 0x2fc0e7898912da 0x2da4500888287b3 0x2fc06f806307b2) (w 0x68c1218599002a 0x3ac15880e30782 0xd343a643d98556 0x19a41fc87748b33))) (q (q (w 0x25843a54883927e 0x1ec24b0c34d127f 0x13043d4496d86ae 0x2c1626087709403) (w 0x2d2628285030fb1 0x1d3c5c8c3bb0982 0xd34320874b0e9a 0x38c12182191106)) (q (w 0x3c4c583c10556 0x17fc25d4bb787b2 0x85c1ee81c10b72 0xe94540802d015a) (w 0x14141ad836f06fa 0x12244834bcf801e 0xe0c1d4818909be 0x23640298bcf0746)))) (q (q (q (w 0x1e0426089e50eca 0x2da411e82370022 0x2edc3bc87830f0a 0x68c12182190a06) (w 0xab415880e30782 0x3c00682ab01d6 0x232c59e42ab87b2 0xf06155887c8707)) (q (w 0x21fc1e08bdd0705 0x20320d1c1a30556 0xaae1d985050a06 0x1afa1c1c50514f9) (w 0xe0a1e0c6dd0532 0x196c21283f30752 0x2da436980ad0172 0xfcc05683830762))) (q (q (w 0xe0e05c865b0da6 0xec41ecc5ab15dd 0x141428186370d9e 0xec417787ce8b57) (w 0x140c31c86b50dda 0x2da444189f30a0a 0xbbe30780e301d6 0xa6431b80910b55)) (q (w 0x38c4f9888305de 0xbbe30780eb16d2 0xf022d5c4290dcd 0xbbe0d1824305de) (w 0xfcc37382e50cb1 0x1bc422a831306ca 0x1b6c21686e90dda 0x37449a80290056))))) (q (q (q (q (w 0x2c8c36c81a30782 0x36436f80b90cba 0x1b3c1b283828f9f 0x90c14c86370122) (w 0x1f3c4f981a30782 0x140c513438381b2 0x9ac06c47cf8a0a 0x183c1c1826b856a)) (q (w 0x20361a786408707 0x190243ec9590705 0x73413a4907869a 0x1c0c14a86e6944f) (w 0x197414a865e94fb 0x2ede5ea8382967b 0x1c425e7c34d0e79 0x203c38e8345069a))) (q (q (w 0x6d42c78b1f16b6 0x30443e8bb70706 0x1a144864b1f81b2 0xadc1338287050a) (w 0x2c7c06085ed0572 0xe0c06c8bb710fa 0x1b7c14a86fa84cf 0x17b61a787428707)) (q (w 0x1a1638682950de1 0x101a133c87f04cd 0x260a43ec2d505ae 0x236258fc44d08ce) (w 0xd343a348d99106 0x2f4e43e8422976f 0x6a25eac2510571 0x28e25ebcb8b027e)))) (q (q (q (w 0x2f6627484eb0616 0xe1c16b8a3909d9 0x128a5edcbd9099e 0x11642514bdd8a16) (w 0x2f8623384a897bf 0x12b25f1c4710959 0x2b0c2764be58366 0x2f9e18983de9587)) (q (w 0x110a2eac5d50885 0x3c1814b3f967e 0x11ea5f4c36f074a 0x13940ae8beb8616) (w 0x2fbe236844e97db 0x2a725f8c0331081 0xcb45014bf38482 0x1ee25fac305116a))) (q (q (w 0x22be45787850a26 0x20de4e388370df9 0x299a4e3c2410421 0x141a28dc51b0446) (w 0x2bf23f2c4290fca 0x17d43614afd86ca 0x1bbc1d986388beb 0x2fe60c384aa97ef)) (q (w 0x191a5fdc24109d9 0x1e0a5fec3af0766 0x2ffe5fe86550762 0x30063a983bb0c85) (w 0x24c2601cab70839 0x30043b04c05861a 0xc4c3d64c0197fe 0x19041d8873c980f)))))) (q (q (q (q (q (w 0x302e465881c9813 0x11122fdc5fb09f5 0xec43274a7994f2 0xec43c04c0d8efa) (w 0x10c0d24c0f8ca6 0x2d7e02c8b5e9823 0x842608cc110351 0x55c0d44c1384ca)) (q (w 0x2fc6054c1582b6 0x306606f80c1182f 0x212a60dc3950685 0xc7c1a0484b85aa) (w 0x6c00f4c1d85aa 0x92c3c58bd1002e 0x30406f4c1f84a2 0xd145dc80de9843))) (q (q (w 0x2e3c61081010d32 0x2e9c1f04c21901e 0x1cac28283130852 0x1ccc2c5836505ca) (w 0xd143888b23027a 0x2bfc080881d052a 0x30444480bf0b6e 0x37c57fc11f015a)) (q (w 0xa5437c4ba79842 0x6dc5874c218dba 0xb2c2164c238372 0x2061c88080885b) (w 0x2572612c38b1591 0x10ec24e495d80ea 0x28e621c8a38893b 0xa3a59bc23f166d)))) (q (q (q (w 0xb1c30240ed81da 0xb261648992851f 0x29a2302c01b0d15 0x142c4b2468b8a12) (w 0x264e2078aee92cb 0x2aea52cc41114b1 0x14241174a6985b2 0x2aee2888bde845f)) (q (w 0xc62306c5090c19 0x104453b4319857e 0x2bbe0068b5e94ef 0x2952293c0fb0a4d) (w 0x234c5ec4a55852a 0x1fa628887e896bf 0x24b24e7c509139d 0x142c30b492d8a12))) (q (q (w 0x23ee28788fa8c2f 0x27ea450c40f1141 0x3e409649fb8a1a 0x1ab621886ac825b) (w 0x146a531c51914c5 0xa4310451b852a 0x29fe2098a7e8c43 0xf4a311c5090c45)) (q (w 0x47430243d38a2a 0x291e2058a468c0b 0x25ea578c40f15e1 0x14442f543c98792) (w 0x295628c8a548bd7 0x228a352c4110d49 0x104c4f848a3881e 0x2bf62078afc93e3))))) (q (q (q (q (w 0xe82543c413150d 0xe439143a1881e 0x1a404781d7038e 0x12f425b83dd07b6) (w 0x141421483651326 0x1c8e024831e80d3 0x12a25ecc27f11f5 0xd945444bdf89ca)) (q (w 0x30a62148444984f 0x30ae016844b1651 0x290628285031481 0xaca616c34d0cc9) (w 0xb544814c2f846e 0x265e4cb84de9863 0x281a619c31313e1 0x8dc5354c3587d2))) (q (q (w 0x10ec2544c37847a 0xb943d24c398872 0xc0c1d24c3b8e9e 0x30c66188478987b) (w 0x22d2215c5050855 0x30fe5908c1d983a 0x11ee2278aa308f5 0x1d02551c34f0e89)) (q (w 0x1ee2620c34f06ae 0x362621c7a508b2 0x13044fd4c45954e 0x31261f98964988f) (w 0xad2231caa108c5 0x54c6094aa1986e 0x313623384e89897 0x313e10a813b0201)))) (q (q (q (w 0x13a241ac3eb1069 0x78c1094c5183da 0x11643da4c5389d2 0x6c5ad4c558f42) (w 0x5c00d858a98af 0x22760d881ad113a 0x227262cc13b041d 0x316e3c38703046e)) (q (w 0x4400b801b0b81 0x8dc1208c5d8f2e 0x115262fc159035a 0x223c40e4ba19742) (w 0x264c3a9488f8026 0xf82630c7810eca 0x13043b14c638626 0xc4c2434c658ebe))) (q (w 0x1414281883498cf 0x31a60d18212906b 0x226a131c263041d 0xeec5a44c6b9702) (w 0x2c561348b1498db 0xd0a637c1571701 0x303c1a90c0e 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,1026919682631073927),(11,1026919682631073931),(13,1026919682631073939),(15,80273610948714),(18,846849518089057878094811643982),(24,381132868086438622484051445136945460723722),(52,2268352339660451890939053325606752926706107787283351748633),(57,100616455323795),(61,136353267253343),(64,778327),(82,131953073070126),(85,7969844721339317092505),(101,123708011634841),(102,121508115734677),(118,106115020071065),(123,80273610948643),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,14905419600110310195234),(133,873791246241448070),(134,873793445264703622),(135,873797843311214726),(142,107214464712872),(147,13208413748962376736809),(150,2089335797133173826439968242941962),(152,10846928735012546469894),(161,819750800968704134),(162,1035927981531660455),(163,12885680192),(164,1035927981128999046),(165,1035927981531652230),(179,1342097980676988938),(184,95669055742090),(188,63140926257732844179407102635525439554),(209,14429921343),(227,1378131176279400466),(228,1378164161628233746),(232,6936795525814429106322),(237,517250467903357363642553964616033355006018),(279,11806479223652350410805),(289,12416393279),(301,9187519004480523329721),(303,1116994424628682904),(305,851281496925102246),(307,12215124031),(309,12953518240),(327,1026942225639629000),(333,1751935443647512622),(341,309521584070549423609587621913),(349,80273610948675),(356,1026942225236975816),(358,1769969634775760962),(374,1835103),(375,833265998299930687),(376,252569994332926266641738121222),(378,12349530267),(384,963883583378350214),(385,1035941177416278150),(386,8486466158039662133442),(392,95663820357678),(396,32040223946947669793529866),(398,113263389532298),(399,13691871370),(400,113643749955257344492765209),(403,1630361895557636173),(415,932356184748441735),(418,13893132463),(428,113811803005063),(430,247615514129579597171806781446),(433,3936251688831021646868733900778557884997058589),(435,8412728726838417309849),(438,14363033811),(439,14228807826),(443,16175136971),(445,8121131098),(449,105565330817087),(457,1695883),(458,1049465171377447046),(464,124829228345221518832894039),(470,122408203798455938494070850),(480,963870387493060671),(484,136903627759817),(489,1441218405574623257),(492,2596433184796368979650289248952342),(509,4787213223945863495938016134922379),(510,1035947225669755014),(513,14430027922),(514,101167352037427),(518,8301953677456122576942),(527,8412728729037172129949),(533,37783211944479808920453149),(534,227),(558,69823066965553753801965702),(560,931039717589282765553613455448),(561,297137347494842329581366870050),(562,1621361844068098088),(564,16175128777),(570,1121530462063894697),(571,1080992019110232232),(572,1117020816129196200),(573,9150666051479267508390),(574,4650209049288385189583074884517069763633700946),(584,127558852559014),(585,8855306451275415355552),(586,16174129257),(588,16108069068),(589,16108069036),(590,15906611372),(613,127008023109836),(614,1121515068766748853),(615,16443408564),(631,1121520015226888345),(643,233105055793214),(653,436900845263970329),(654,14351864145614343323654),(655,132506721984687),(656,14647012050793696149510),(657,14315123789751604543522),(658,282280554021248159845097685010),(659,19948973322278186973741062),(660,15089887040847405711394),(661,930969599781064652067789275161),(662,1035933475129811008),(663,3481969),(664,12654745688531666354198),(665,3547439),(666,21270183513565901537836806884918157372),(668,87971467477131),(669,3514649),(670,3547417),(672,3547421),(673,14499591230488700059682),(674,237503102304318),(675,869293696008290350),(676,3187015),(677,96218006110347),(679,3350823),(680,247603725590029681966163705866),(682,810742502202163314),(683,3383599),(686,576512433511063590),(688,197366498320422),(689,1117024664621359281),(690,3219763),(692,96218408771726),(693,247613398103490328662056001554),(694,10738704531),(695,2842935),(696,91579931144341311065571375),(698,3547447),(699,1787984033285242946),(700,80273610948709),(706,3547457),(707,1824012830304206914),(708,247613398103490317664657686534),(709,1035908187906162790),(710,80273610948722),(711,1080944184179867760),(712,1837523629186318402),(713,702641815480746012),(714,30226318708691662163992582),(715,9187564044322335940742),(716,136353267253345),(719,60147527928094857838059594),(720,3514703),(722,12281339943),(723,3383639),(725,8486321992267675230262),(727,3514711),(730,1085497268072095913),(731,105563519238208),(734,3514715),(736,1116972981198831736),(740,3514721),(741,563003285842886718),(743,7895990143215137570841),(744,3383655),(746,1508763056686776390),(747,106115221594272),(749,8486466149785069477952),(753,3383659),(754,3416427),(755,68916704768357243050016915),(756,2974031),(757,114852565094406983399596124),(758,15369617521),(762,9150593984535890436142),(763,4722789864670293966910),(764,1080987069697228864),(765,13688060632172052971580),(766,1616856045618741298),(767,3449203),(769,8523260545001891299391),(770,1026919683100868776),(771,9150634513084380995726),(774,309521584070549424159477661725),(775,105565331505215),(778,1544791853705740358),(779,37783101309055213106634781),(781,1121528813870399686),(782,209465555796030),(784,64987511364639415912751242),(785,37783396483989137921916990),(786,128106058031264),(787,38690238436163497690366014),(788,230906032537662),(789,2454458798286921186300601679102022),(790,72846340947973834312057026),(791,38690238436154699650940957),(794,684627416971264024),(812,27808651527896491276943423),(817,9150670554529273569480),(831,783706608773414958),(832,819735405792378934),(834,105565331095615),(835,9150670554529273577672),(836,100617260490887),(837,14020088512500852293692),(838,927821796849270862),(840,963869287847886934),(842,80273610948698),(844,1008886590141939808),(845,8486511180284925698087),(846,15100805213),(848,190773858123838),(850,38689574245281106435366974),(852,132505983885488),(854,2454431560583041301546289728946210),(855,9150616508034337407122),(857,98967590600828),(912,176480206962750),(913,13691871387),(989,196819561537603),(990,1445712661903589414),(991,170978219253798),(992,2941231),(993,113813010866315),(994,9150621011627119288416),(995,9150621011629736509529),(996,576512433712513084),(997,9150666047626010296409),(998,3449209),(999,29319845722928921511976982),(1000,38690090862208707044294712),(1001,37783396483988588098945080),(1002,16107815009),(1003,284756435538809092576119111686),(1004,316949224343182218854402818104),(1005,13872496542763753201752),(1006,227057741840446),(1007,38690090862203211029659704),(1008,4722803383716721393726),(1009,3481959),(1010,316947410622438425180156444710),(1011,207266532540478),(1012,36574286196931022201487422),(1013,13892149319),(1014,1612398074985767010),(1015,127008023109834),(1016,74962256293719262832951494),(1017,16106995809),(1018,13892804747),(1019,11142297325370740170794),(1020,136355549806712),(1021,12282323110),(1022,1035928531287302278),(1023,1080949679992873053),(1024,235304079048766),(1025,13892698183),(1026,131954281029696),(1027,113811266068646),(1028,8264843975289668640829),(1029,11437526296992653131814),(1030,113259899133976),(1031,15101075598),(1032,123709823656089),(1033,1044962122311065775),(1034,1121523864993988761),(1035,123708548317337),(1036,3121505),(1037,113811198836890),(1038,963850593868234838),(1039,123709487784084),(1040,819733752497750062),(1041,657604169671082030),(1042,927837191085834374),(1043,15200693644016407478328),(1044,3481935),(1045,1085473625417785504),(1046,3449143),(1047,3121473),(1048,1035943925054292115),(1049,3383643),(1050,29319808829433625991946266),(1051,15033958529),(1052,86322065752154),(1053,14362312799),(1054,80273610948732),(1055,864771402066083904),(1056,247613398103490327562007412770),(1057,15034073212),(1058,1310877),(1059,123158188138560),(1060,3481903),(1061,132505044328590),(1062,8264798949191549976654),(1063,1008884938055467054),(1064,117659958763574),(1065,15369683039),(1066,1121528813870399654),(1067,1360178900847943722),(1068,3383607),(1069,36574286084320138648584248),(1070,131956429291584),(1071,3449175),(1072,3088727),(1073,13892796555),(1074,1040432130981970062),(1075,188570405298214),(1076,869298093920985248),(1077,9150548936445525671993),(1078,127005875388591),(1079,9150593984536427307062),(1080,2892119),(1081,3416445),(1082,9150593972441799458873),(1083,7896075762191498395694),(1084,1747451636638908482),(1085,113811266068650),(1086,14832705692),(1087,1310867),(1088,864779098647478336),(1089,10469777501),(1090,864771402401169472),(1091,873798942822842502),(1092,10402971738),(1093,11745312907),(1094,1433739),(1095,107212182732886),(1096,131950053392449),(1097,864791193610469439),(1098,136903694680169),(1099,1008911881861718079),(1100,13892968602),(1101,1085473625686343855),(1102,69521647212432485109850214),(1103,3416411),(1104,27506309415048039130251290),(1105,34760011924706101771681818),(1106,136352327803005),(1107,1121524408642306150),(1108,127008023109774),(1109,869292043183980590),(1110,9187528005075795230806),(1111,16644833409),(1112,2941271),(1113,1544791853705510950),(1114,1035945575462789254),(1115,131951596937240),(1116,9150598491436738052296),(1117,106115221553213),(1118,126450683011155),(1119,563001634830401565),(1120,105558955417664),(1121,783712101432008750),(1122,85769021038653),(1123,15503745190),(1124,132502896615590),(1125,968374534997622918),(1126,1008869545362612320),(1127,116560246309013),(1128,1035923583082487942),(1129,16711983288),(1130,12349530259),(1131,132505715417264),(1132,15033663581),(1133,113643749973274493660627000),(1134,127007485706375),(1135,16174678121),(1136,1085495066498637985),(1137,3800457156886654279727),(1138,175928236318776),(1139,3383667),(1140,16174678125),(1141,132506721845357),(1142,132503567728809),(1143,118211392684167),(1144,113812742463623),(1145,10537353369),(1146,864792845160399020),(1147,968387730479366279),(1148,1695939),(1149,37783211921949166332772408),(1150,1035927975893524519),(1151,3039601),(1152,41376927422658410936198717563786805270),(1153,15906472108),(1154,3121529),(1155,113259899002904),(1156,316950433453554850310979813432),(1157,18740416487088478128259110),(1158,8412526042313250930856),(1159,927821796849270879),(1160,13651113095330943262802),(1161,2170465435547780508135207559380998),(1162,13873000952519625441336),(1163,2287648496959042740262),(1164,3416435),(1165,3088755),(1166,132506990485703),(1167,34760417784597621097512998),(1168,14020376746725965987948),(1169,8412526040113757700186),(1170,166032631521318),(1171,11806492736650255777821),(1172,113810661818503),(1173,13651153631026661179442),(1174,37783396492986988710314013),(1175,1116976274834137143),(1176,13893189807),(1177,13208332681418425950255),(1178,13892845703),(1179,114852675792886373586575389),(1180,9150593955393597546551),(1181,16107962574),(1182,11806492734451232522295),(1183,113257818792014),(1184,13023977843318680387640),(1185,113643491664804369251631160),(1186,1116999922856960055),(1187,131956429406286),(1188,3481963),(1189,103915594293390),(1190,96218677321870),(1191,9150548919396652752951),(1192,869298094457880745),(1193,1008911880117502104),(1194,136904298463385),(1195,16107061345),(1196,11745362055),(1197,11812593803),(1198,14832787611),(1199,15101075610),(1200,113257818792033),(1201,113809252540462),(1202,14020088508102268911676),(1203,9150670557827942875336),(1204,9150449786876590481433),(1205,13892796551),(1206,136355548954721),(1207,1080969475833340072),(1208,8412728725739308441804),(1209,8412728726839155589314),(1210,864782396040880153),(1211,75264635363109006095352008),(1212,1914089222441615402),(1213,118761685901513),(1214,123709488226505),(1215,15101223058),(1216,9150449853405299318936),(1217,131954280882240),(1218,13893189827),(1219,3449191),(1220,1035928531555958918),(1221,118211392716935),(1222,15101296797),(1223,9187505493132019597506),(1224,316949224343263285846450257976),(1225,12618090910408166268950),(1226,864771402401325120),(1227,930988942704876968273953423416),(1228,108205944923204202298605606),(1229,963850593868234847),(1230,1035929630799093894),(1231,136904298913952),(1232,15369617503),(1233,106115020226720),(1234,1080970025589129376),(1235,74960522106096258303393944),(1236,136904768684244),(1237,113261912252470),(1238,113259898986520),(1239,15101296833),(1240,16106864719),(1241,9150598488137598763160),(1242,14362984543),(1243,136905573728361),(1244,106115221528736),(1245,15348267596606889328728),(1246,126458199326815),(1247,117659421892654),(1248,117657945497624),(1249,1035944476689227950),(1250,131955757547615),(1251,1121502422369714342),(1252,1121523865061171369),(1253,15100747923),(1254,15033983055),(1255,37783396492988639521259576),(1256,38689094629935189986885658),(1257,1801469541252227090),(1258,4612122917624525439038),(1259,247615514018881117781284241414),(1260,136904298914002),(1261,11806479192865823457309),(1262,13356005721448725102666),(1263,136905372786864),(1264,869298094457725081),(1265,132506722271453),(1266,9150593985087727141010),(1267,127008023134415),(1268,12765709902292852490266),(1269,316941969976585272188461531210),(1270,38689205310399632647012378),(1271,287236849347507371761057022026),(1272,34760417753075723381891146),(1273,100067235807295),(1274,1085494518957400233),(1275,106390195037559124554121241),(1276,113261375397934),(1277,37783211944483109133058077),(1278,228707009282110),(1279,38690238350587407786033181),(1280,68727597867114),(1281,13893206214),(1282,15101264025),(1283,299616249703458678613350015002),(1284,38689094494807957900247062),(1285,316949223531480426020239458329),(1286,13893189767),(1287,13872784779737511657576),(1288,15100756121),(1289,1013416031648415897),(1290,15101296729),(1291,118211594469465),(1292,616567892894588977933727752392),(1293,136904298954967),(1294,113261375529006),(1295,131956429144110),(1296,130307229155533),(1297,7158129430352400441490),(1298,13208413754460270772294),(1299,846776247157735571),(1300,1121523315976634537),(1301,1044962122311065769),(1302,127008090284239),(1303,70126220951341723301773506),(1304,1040455772629418119),(1305,1121530463808970968),(1306,136902151168166),(1307,2028466291749516060031442428846086),(1308,1080992019110232231),(1309,1666447872617250931),(1310,15101264065),(1311,891425031574052344718624047174),(1312,37782916796574629567627293),(1313,16617195862012337906097606355501375494),(1314,16443449524),(1315,12618009843415447429145),(1316,15100805209),(1317,15101239456),(1318,819750800968704143),(1319,136905372827879),(1320,1612380482799722594),(1321,58639838992777838612004998),(1322,1441214007528054809),(1323,16175136972),(1324,103367400792108542938767439),(1325,1012672734756945604285477224482),(1326,13892698187),(1327,1121523865128206516),(1328,127008090284233),(1329,37783101309053012338475037),(1330,95669055742095),(1331,576512433712513080),(1332,136905372664009),(1333,810743601982406702),(1334,864790096045736000),(1335,1121528813870416093),(1336,127008023134343),(1337,277331515939669829996165742636),(1338,106114684551229),(1339,316947410474810426097557692478),(1340,1715928639545819174),(1341,15975456864323064266808),(1342,1035933479626129471),(1343,2170475350252355925755882562535503),(1344,13355925639),(1345,75264524651094074658766982),(1346,123709823836361),(1347,284758853980834210783664201807),(1348,29319808829438024038457370),(1349,106114684657824),(1350,1121502422705299632),(1351,783692863468625966),(1352,106115221422141),(1353,132504104575136),(1354,136904298954965),(1355,14497275987),(1356,3039579),(1357,114852675792886373922201692),(1358,106115221553325),(1359,14497275975),(1360,58337607596431973335433262),(1361,126457662546022),(1362,106390195055573523063570461),(1363,101167351947411),(1364,131953543487662),(1365,1080961229026295949),(1366,8560329705972183711912),(1367,1441253594174595134),(1368,9187505488733838868674),(1369,70126220951343373106135234),(1370,1121502421899804825),(1371,1121523865866707160),(1372,9187564043226448634072),(1373,1657391190910009447),(1374,1121515068699639988),(1375,38689906390261073732845630),(1376,316947713149059253364725530686),(1377,1121528813937426601),(1378,12282282131),(1379,1612416766616059942),(1380,16443408573),(1381,864788446912536744),(1382,15101263965),(1383,1013427025824710702),(1384,1121520016703463627),(1385,75264487744119319828267208),(1386,14430027859),(1387,1044962122311327951),(1388,8486479672687170502850),(1389,13577380167729594327144),(1390,13825220698),(1391,118761685901447),(1392,1121502422705299616),(1393,9187564043226314367183),(1394,1040455772629557383),(1395,13892640843),(1396,14564352146),(1397,74962256293719262833090758),(1398,100067437764751),(1399,968387731553378443),(1400,12618090910408166268998),(1401,131955220553818),(1402,869294794446086198),(1403,309521584070535900716010537016),(1404,131953609941046),(1405,119310904819913),(1406,34760011924705551143452694),(1407,7084337946058881548351),(1408,113261912399926),(1409,9187455948036210548790),(1410,68727597867098),(1411,819733753772818478),(1412,9150404751430072582169),(1413,9150404799261513031734),(1414,8412728726288393060509),(1415,819754099772031030),(1416,13651153631026661310546),(1417,9150287705671201398812),(1418,1085471425857708201),(1419,1085463729074946190),(1420,8486322025257252274310),(1421,1044962122311000233),(1422,15100780686),(1423,75264155684695100260737088),(1424,13893157039),(1425,100065961099318),(1426,316944085928837998418522996774),(1427,869291496448458905),(1428,1049465169229701254),(1429,15532703509397612847192),(1430,1040428282691272873),(1431,869298644146520118),(1432,74962293182703810289180872),(1433,238048428548138),(1434,4612122919274464084030),(1435,869296444452053046),(1436,166037463482415),(1437,1896072624640639014),(1438,864791194482761756),(1439,35063091988392191936053318),(1440,864791194348822591),(1441,11745312903),(1442,1950092726666346534),(1443,132502963724459),(1444,36574286124867380446748728),(1445,13892698251),(1446,1035946125889749135),(1447,1035946125889749159),(1448,1035946125889749126),(1449,123159127662688),(1450,131956429406304),(1451,1121528813870129327),(1452,127005942538415),(1453,7158124910807975280774),(1454,118211392954503),(1455,9187577558973266985127),(1456,8523413684433464967302),(1457,113262583488576),(1458,9150666050929376960608),(1459,15503843463),(1460,1008906383766847551),(1461,1040455773166624934),(1462,69823804979453883109982342),(1463,15369437304),(1464,108208048433037489554079782),(1465,1878064824006098994),(1466,864787345521631296),(1467,127008760971335),(1468,125908511481958),(1469,123158187860032),(1470,864779649409474624),(1471,132504104665261),(1472,103915661418662),(1473,1876080),(1474,15638126793),(1475,75264635255000071962632344),(1476,14429134919),(1477,127008760782983),(1478,113643749973274493660758072),(1479,1204366),(1480,309521584070576447956130922521),(1481,121510465020114),(1482,121510465020051),(1483,1878064273109434418),(1484,8892204438074592379026),(1485,873797845257437327),(1486,113262583357504),(1487,123159128309824),(1488,8523413693231168536710),(1489,1116976276981891161),(1490,1117020816129319080),(1491,788221753541312575),(1492,1035941725024346255),(1493,16108003425),(1494,1080969473484251200),(1495,13825441889),(1496,13825359969),(1497,136355549659256),(1498,927821796849270881),(1499,13825294433),(1500,113260100632673),(1501,123155705282656),(1502,15100747918),(1503,118207299051655),(1504,1080944184179867727),(1505,968374535601668239),(1506,8486335539904828006570),(1507,3122240455364105195389350213347628507411333127),(1508,118208708362375),(1509,1466510),(1510,15034073202),(1511,117661569392726),(1512,9187505475537685807239),(1513,123708548317340),(1514,1121502421899878560),(1515,1040455770549117063),(1516,37783211921949166332739613),(1517,75264487744119317680521383),(1518,1657393389933265000),(1519,9187564045974489211056),(1520,1121528814205984944),(1521,136905372336297),(1522,132506721837225),(1523,104576031423286146071388186),(1524,69521204589671502350762184),(1525,1117024664621359272),(1526,131957033476281),(1527,1121523315976249510),(1528,247613398103490327562007363609),(1529,1121502422369697965),(1530,69521389052605890301542534),(1531,9150404799260976144438),(1532,132503836164269),(1533,1121523865061171383),(1534,1008889887535603799),(1535,1117015863091470423),(1536,1117015867252736089),(1537,1121523865866739928),(1538,13892968523),(1539,68175828475979),(1540,7896134288640320413774),(1541,824239005419749462),(1542,1008889886528970839),(1543,1008889887065841751),(1544,96768768655499),(1545,103916198355110),(1546,128104850071694),(1547,824243953222074454),(1548,100614844498006),(1549,8597218683924583137414),(1550,69521130766659259036942470),(1551,1121502422503882858),(1552,963875885588070463),(1553,8892199938323725557814),(1554,16443482301),(1555,284755528844466903999616098330),(1556,13208386729564038815782),(1557,128106460790951),(1558,113260167438364),(1559,869298094457921712),(1560,9150652541780165492904),(1561,34760565381073157921366095),(1562,309521584070576447407985778714),(1563,7121276478999942758446),(1564,16175112368),(1565,1035941172315086919),(1566,8486475169637231820934),(1567,69521130766646064897409158),(1568,15034073201),(1569,1117019159747502185),(1570,101167351988371),(1571,309521584070576449057320304669),(1572,114852565058373786857340957),(1573,851281496925151401),(1574,1121530463808970936),(1575,7158165463547801387146),(1576,1121523863249158325),(1577,1121523862913605813),(1578,1117019159076413545),(1579,4624869764775942602002249773301894),(1580,828762948696924295),(1581,69520060747404500412448832),(1582,1116991675178483832),(1583,7121276479000144109688),(1584,12618581870388051640342),(1585,104576031423285595711594522),(1586,117655865303126),(1587,13355924648408021327914),(1588,118209782366271),(1589,8892199939422968733862),(1590,36574286124867378768969753),(1591,1049442628838744233)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30d62c68c351079 0x31c614382851219 0x2b225f9c1b717e5 0x2a345fd84e9070e) (w 0x25421c3c1b908e2 0xeec52049518372 0x31ce1b284b69483 0x2d22239c4730959)) (q (w 0x25ca63ac3bb07f2 0x29e427d4c778802 0x29e6281848b0852 0x1e6a1dcc3b90b29) (w 0x31e63cb87930982 0x170441e84c10aa9 0x31e400880170036 0x1264029818898f7))) (q (q (w 0x31f61a7874a80a7 0x6c0834c7f8f5e 0x320621b8011002e 0x1812641c13d08f5) (w 0x6c0804c858396 0x32260d68a9c990f 0x1eba1c0c381099d 0x1dca645c7b30982)) (q (w 0x1dc2646c67907e6 0x128a647c67707e6 0x10a422c84b911fe 0x5d42a848ff8a06) (w 0x324e07d803b1923 0x1bb464ac4c10ddd 0x9440d882b2992f 0x326e5fb86dc9933)))) (q (q (q (w 0x2b4a64ec4291449 0x261456c438b8716 0x2b6622c84dc930b 0x327e14581cb04e9) (w 0xa24650c0bb04e9 0x329664282129947 0xea41d24137826e 0x140c4fb4ca78056)) (q (w 0xecc4c949f78a0a 0x32ae01482149953 0x1112656c0bd193d 0x304c54645fd8bfa) (w 0x29e2657c15702b6 0x2f7253cc4c108b2 0xd9453f4bdd8916 0x32ce0cd84ac9963))) (q (q (w 0x3212618cc310959 0x32d610982150272 0x1876284861d0d15 0x206620c88190d15) (w 0x2cb252fca5f17f5 0x29142764bfb8362 0x9442368cb789d2 0x17ee2fd84b888db)) (q (w 0xd0402b887f0c69 0x27041e1828f141a 0x32e620d864b135a 0x1fbc19689731459) (w 0x2704176863f0c96 0x2a7e54f84429977 0x115c152857b0ba2 0x14043258429156e))))) (q (q (q (q (w 0x9fc65d864d0a0a 0x39431880eb0c76 0xbb44e083c5084a 0x18c265ec64f0ca6) (w 0x28f4200863b125a 0x18d45ca82e10ca6 0xcf41a082f300ae 0x1914282863f0c96)) (q (w 0x195465c89c115be 0x18ea5cac2ed197a 0x198c07586510c2e 0x18c443e8b95084a) (w 0x32e43278cbb0c96 0x2e563228cbd05da 0x2e5465dc0e50849 0x26b432b82ed1972))) (q (q (w 0x181e0308606972b 0x192c00b801b0c69 0x7a65cc64b0022 0x1e2c00d80170022) (w 0x6c0088102997b 0x5c008868c997f 0x1a62660c7430036 0x10a46584bb5976a)) (q (w 0x330e2338aac9963 0x331621c843b094d 0x10a43b54cc7802e 0x1d0418987649993) (w 0x333661c890c9997 0x194c28983bb0fc1 0x1a52667c2ed0f02 0x33462c9869907d6)))) (q (q (q (w 0x5c00d80110d31 0x442c54cd38ef2 0x33563c380170036 0x15122aac01b0aa9) (w 0x4ac3d14b45968a 0xb8c0174cd78dde 0x25560748954805f 0x10f621e843909cd)) (q (w 0xfee021803d07f5 0x313a66cc22514cd 0x33764ad8cdb91aa 0x260266fc0e9102d) (w 0x3ac06d4981822e 0x338e1ab875299c3 0x296a3f3c7e709b9 0xfd42c84a5b84f2))) (q (q (w 0x4fc51843f787ee 0x113c60a847a9463 0x8a410f8528982b 0x339663284dc843f) (w 0x13ea05dc0bb1039 0x120a26ac4a309aa 0x2e2c5d04ce79292 0x215e0af885699d3)) (q (w 0x85a675c2430425 0x2072676c0df0342 0x2fc40e4cef80b6 0x33ce1ea84ea99e3) (w 0x1a425f7c13517dd 0x23aa67ac1b3035e 0xea456648eb88ae 0x77c0ee889a99ef)))))) (q (q (q (q (q (w 0x33ee59484ac99f3 0xb82594c0291651 0x11bc256447388e6 0xf4e2bd83d299fb) (w 0x284a06ac38901a9 0x119422243898492 0x235c19982e09427 0x1f3448a48d78956)) (q (w 0x33fe12582b4922b 0x263c2124d018d22 0x108c682c4011a07 0x3426056895e9a0f) (w 0x235a2aec12b0ab9 0x16cc1de48d7870a 0x78c5ed42cd859a 0x10a425e43bd96be))) (q (q (w 0x28ae0ae8a2a8b67 0x10a44fe85e5090d 0x77c0f2821096bf 0x342e22b8a5097b7) (w 0x343633b84c10cf5 0x343e38685cb0df5 0x1662688c2250cb9 0xfa43b94d13875e)) (q (w 0xd9425d4d158f72 0xe601c83189a2f 0x106218cc3570f65 0x23a43d84d139a26) (w 0xaf4160839c9a33 0xeac1a985909a37 0x347611082a68757 0x6aa68fc27f0cc9)))) (q (q (q (w 0x31c444d4d2180be 0x30b41fc8bae9a47 0x2f8a689cd131a4b 0x30942754d278372) (w 0x34a6285877e984b 0x2b72695c3b10c75 0x1e9a696c41907d2 0x2c2431c4d2f8696)) (q (w 0x25a431d4b09925e 0xa5c31b492f925e 0x23c4eb49698c76 0x47400b8cbe9a63) (w 0x4ac17287e4997f 0x15563c985549a67 0x1b0a69ac1010421 0x20fa69bc6fd052e))) (q (q (w 0x1b2269cc67f052e 0x1b0435e86cf14b2 0x260e4c186f69a77 0x1b6036838f0109) (w 0xe3e3d983e90edd 0x34f633a827f0f65 0x136a69fc27f0c39 0x12a26a0c4350862)) (q (w 0x86410a4d4382a6 0x35160cb82a7023e 0xeaa6a3c46709d9 0xb1422643ab8a52) (w 0xc941ef42cb8596 0x14a61f389fd113e 0xfda05dc0bd0175 0x41469a4d4994b6))))) (q (q (q (q (w 0xe619280389a6b 0x33626a5c46b0959 0x14643e44d4d8a2a 0x3546665877c9a9f) (w 0x2ce290853f0165 0x14861ef87d707b9 0x14fe1c2838d0145 0x1f5e3a3848b0e91)) (q (w 0x1d32688cd110cf1 0x31726a9c6db044a 0x164a587cb0f044a 0x355600b80110036) (w 0x5c008801b0b1d 0x1e3439688409aaf 0xf942c848418d4e 0x1eb41f4876c9ab3))) (q (q (w 0xb94214891e9ab7 0xd761ae8398923f 0x32fa6aec3eb0cbd 0x4ac6144d5f82f6) (w 0x1e9c56c87aa9ac3 0x14343d94ad98f3a 0x39c13345178a2e 0x1d3c1a787b29ac7)) (q (w 0x248e00d89229acb 0x1e7a6abc78f1aad 0xeec3a64d6785ca 0x35ae1a68d698c82) (w 0x1062491c7691245 0xeec3dc4d6d9ad6 0xfe43a74d6f8cae 0xfa45d74d718cca)))) (q (q (q (w 0xd5c1c74d738832 0x35b41f48d6e871f 0x195c1d887629aeb 0x35d66ba8d729aef) (w 0x8f4089815b14bd 0x35ee11e882a9af3 0x15526bec3b10c99 0x309c3a54d7f939e)) (q (w 0x360639e86650e7e 0x1a4c3b783630ee1 0x1c5c3b986690eea 0x1d8463284fc86c7) (w 0xe340414d838ec6 0x1812067c0cf01a2 0x128426d40d196de 0x2dbe31487cd0c4e))) (q (q (w 0x34b25a7cb4f0429 0x36166ba87751746 0x1f2a6c3c38f0831 0x2bac1d24d8986ae) (w 0x1acc6bf8c5c95d7 0x9046298a5e9aff 0x31741dd8d7e9b17 0x2ec44e785989b1b)) (q (w 0x172c3a84d8f975e 0x364620a87631802 0x364e3d989cf0f5d 0x10fc17c8b7915d5) (w 0x2b561718ad495d7 0x9044698bf31949 0x32966c987b097e7 0x36462168aeb1b21))))))) (q (q (q (q (q (q (w 0x11dc16b830b1579 0x90410981cb14be 0x20042e48d8688ef 0xacc09c8c12957b) (w 0xe1a6c9c23d0372 0x446434387847a 0x209a643c017023a 0x6e46a548278fba)) (q (w 0x12ac1978a029b2b 0x2fca6cbc2f90fde 0x4044e34387870e 0x7b454649c78036) (w 0x122c5004a8d9552 0x2fce24586269403 0x1ffa6aac66f1aa9 0x27ea6ccc7e106ae))) (q (q (w 0x34943f04d9b875e 0x35bc1fc8b129b3b 0x1f742e18d9d1ada 0x19441d8875c9627) (w 0x3036606875a9b3b 0x297e52f8a8d09d1 0x852546c0570fa9 0x1fa269acd350282)) (q (w 0x15c4544d9f8982 0x8f45d288e09b43 0x3c468807291c3 0x368e0af8192974b) (w 0x345a6d2c275023e 0x1da43ab8c790382 0x2dfc65a82130f26 0x300420c85c311ce)))) (q (q (q (w 0x105446c80e7070e 0x5b465f4c7981c6 0x83406f827500c6 0x31b20b6cba11772) (w 0x2ee665c8c5d18f6 0x18d42e08b911079 0x36945624b918b1a 0x2e42636c1cf017e)) (q (w 0x864216816d0726 0x2e2c5e5821682db 0x31b40b643938282 0xab41588c390726) (w 0x14cc3ee8c79046e 0x300420c85cd0b86 0x10b46c980e7070e 0x38c20a88d90316))) (q (q (w 0x32d40e786ae9797 0x363a357cb7f0426 0x9d2636c8cb1b42 0x31b40e78ac510ae) (w 0x215e20c85cd0a66 0xea41d282f91ad5 0x86415681a310ae 0xe4c60c80d70d5e)) (q (w 0x10b446c8bcb0722 0x1054073838701c6 0x1c8e196872290af 0x183a036c1ef00d9) (w 0x644474bcb9ac6 0x22763c3889c911f 0x314a60cc3911831 0x44c2364c538476))))) (q (q (q (q (w 0x31b628c82a688db 0xbb249bc50d126d 0xa5c1534c79931a 0x347614a8d1c9a2f) (w 0x1542231c43108c5 0x3ec648455181f6 0x29ce2198a729923 0x35322aec2990ab9)) (q (w 0xa5466c4d4d8532 0xf6620483d899b3 0x17da204c4131a65 0x234c1de44138822) (w 0x102e2058d12877b 0xd721b1c76706c5 0x74447435d881e 0x17de14b8c6c881f))) (q (q (w 0x99a447c41117cd 0x145466c42ef85de 0x235e61c88d697cf 0x1482204c2990811) (w 0x21146aa45218822 0x317463d89cf18ea 0x8dc65c86b30aaa 0x30045498d930432)) (q (w 0x215c1358415070e 0xe4c06088ca98db 0x9aa66cc87f01b2 0x215c66c8c6d047e) (w 0x311c41e426b885a 0x215e2c685930b82 0x2342623c34d1b01 0x37c1598cab0372)))) (q (q (q (w 0x854109827104ca 0x25864b08b4898db 0x15c5c84d138b32 0x9d40e78d1300ba) (w 0x344e20a8c0101be 0x2e4418f833f042d 0x30405f8271188e 0x5fc68980ad01ae)) (q (w 0xab42558bb9092e 0x86411e82370562 0x300446c87e118da 0x62c20a838704d6) (w 0x31b219fc0e701c6 0xe1c135833f11c2 0x366c348426b8316 0x1acc62e8c7b1aaa))) (q (q (w 0x9dc14482850372 0xcfe54982b50572 0x17244228aa51aa9 0x31ec60084df0c22) (w 0x8dc59b86b318ba 0x7cc19f8219047a 0x9ac5498415070e 0x3645e180dc867f)) (q (w 0x9ac19f88e190fe 0x3554245893684d7 0x32f46ab86b318f6 0x2cde02b8104867f) (w 0x1d743cf80690f4d 0x194439680698d4e 0x20cc47383570f5e 0x36642e183630b4e)))))) (q (q (q (q (q (w 0x105446c8c010832 0x297c65784769723 0x39c07181f31722 0x163a23bc18b04d6) (w 0xe4c0e78357151a 0x9ac21680df0426 0x19421c9c2f508ee 0x36641ab87af00d2)) (q (w 0x20cc2d384151802 0x1c4a034c5c311ce 0x11de15e873115e2 0x1ec43ae8c8b0641) (w 0x368c13a4b918ca2 0x8340a0816d017e 0x11dc034847b023e 0x2ee429985a70232))) (q (q (w 0x36642e685c306c6 0x300421688d91b0e 0x8f411b8241055a 0x38c07383930432) (w 0x9ac20a81f30316 0xae4625849280d3 0x9ac0c5816d856a 0xd5c5c8406980d2)) (q (w 0x8646c385c70f9a 0xada1b1c4151802 0xa242b680cf1556 0x8fc11b823d0172) (w 0x90413583628727 0x402034c069047e 0x84c0e78cab151a 0x37c1c8840f042a)))) (q (q (q (w 0x35c5e48c1886c7 0x84c0e783630b4f 0x36343254363842a 0xf402183fb0312) (w 0x100c24c8a811816 0x37c1c8841513ca 0x18c6c889888313 0x62c0078015039e)) (q (w 0x86406f81890722 0x9040d18237047a 0x14c6c68cb88313 0x169c4f2821704da) (w 0x10540c480c1017e 0x8f410c80e701c6 0x9040d182b1046e 0x1a41358363055a))) (q (q (w 0x32fa034c06911c2 0x2a4600418982fe 0x5ec0b8426b8752 0x300411f826a86c7) (w 0x311465588ca84d7 0xfee06c80dd0082 0x186224cc48b0ef9 0x1d9446c85eb0742)) (q (w 0x1e0c3c2877d16a6 0x1d4c5ff87810b8f 0x3ac03480e301ce 0x238607580690efe) (w 0x1d043b28ccb13e1 0x8641b2899093cb 0x1df42148c6d0eca 0x1dec3c087530316))))) (q (q (q (q (w 0x1e04260806901d6 0x264603480eb0f0a 0x11f644f891908f9 0x137c10c8b7f1969) (w 0x23641b2847d0c16 0x1d4c3bc877d0eca 0x26443c287810982 0x264603480eb01c6)) (q (w 0x17fc26d8441096d 0xf7445185b90f9a 0x26443c1444186ca 0x3ac3a980e717fe) (w 0x1112470c8e100d2 0x6362148483031a 0x332c27583a90741 0xd9427c83db097e))) (q (q (w 0x20cc439876511b2 0x115c25185ef0be2 0xe1c3bf8a5f0916 0x1e043c287530482) (w 0x38c034877d0316 0x115c56d48e191c2 0x238607588e09323 0x17442f1818d0fb9)) (q (w 0x6362458abb0bde 0x1d0406c89351775 0x1d941b2862b05ca 0x2eea315c7810ea6) (w 0x9ac3154a5f9956 0x1e14260877f0f06 0xad2135c7830f02 0x62c2e382890726)))) (q (q (q (w 0x34d22e3c0690efe 0x30042e3462b988a 0x171e034875311c2 0x8fc06c80c10c55) (w 0x1dec3c0871d0b8e 0x9ae03488e104d6 0x2a4c66982370bad 0x2384034826b1af6)) (q (w 0x109452583d684d7 0x5b41c98bd30b8f 0x2384135818b0196 0xf741f98d548c57) (w 0x20cc4af80ad0172 0x1a4419083650c12 0x32e463d8c5d1246 0x86411b85550d66))) (q (q (w 0x20cc68483dc8e3b 0xfcc1b2868b0c32 0x1acc62e89230d22 0xa241428d550aaa) (w 0x2a4c38e82b504ee 0x18a38ec0cb1af6 0x1c743154a818082 0x328a135c8e104d6)) (q (w 0x273c621462b839e 0x354210471d904e 0x236430e40d587fe 0xffe3c187810f0a) (w 0x35fc65c83b30d21 0xa1c1428c5c951b 0xa1c14285549557 0x8dc5468c5c9723)))))))) (q (q (q (q (q (q (q (w 0x5c4e34a8d8432 0x35e408e80d10022 0x90446984d1050a 0x62c24940d18302) (w 0x2b8406882b8938f 0x23841358ae18482 0x264c172876a84d7 0x2a044af48e18736)) (q (w 0x2ce423d4a81901e 0x109457d85c69673 0x2ffe2458aba9787 0x1c4a5e1c9b31785) (w 0x3ac50f4c459a36 0x4cc6094c478362 0x9ac62382b3143e 0x10142fd4c13847a))) (q (q (w 0x13042458429023e 0x1b2c36986c914f2 0x1b3c36683110da2 0x17ee0758c12880b) (w 0x66c107826d1131 0x6ac09d8ba694f3 0x29e60308a791827 0x674107826d01bd)) (q (w 0x16c5da4c478336 0x311c46a8c1300aa 0x2dba53cc2b114f2 0x333c3c2877f0982) (w 0x38c46c8a791b32 0x41253cc0e71802 0x9d41688bb5839e 0x15406b805b00a6)))) (q (q (q (w 0x2a32029c169034e 0x14c10c8cd31772 0x17ec53c8c2f0566 0x38c46c826b143e) (w 0x322a53cc7f901ce 0xe3e1c78b4906ae 0x1acc65c8c751aa9 0x2c4e94a8d98f6)) (q (w 0x209c38e8c5493a7 0x1d641d9864c8e3b 0x29e60758a789693 0xfe41d7842b16dd) (w 0x1a4463d86b31aae 0xa141438cd31aaa 0x1fe63fc82770512 0x1fe2215c4c10855))) (q (q (w 0x33523fcca790bf6 0x13ec30f87cd0fb6 0x355c65c848b0766 0x32f43488c7b0d66) (w 0x1f6e13b8285050e 0xa1c5354b6f9556 0x2dbc5ac8a6b850a 0x29e415687f901e6)) (q (w 0x31d22fdc26b0bf6 0x1b0c2608523046a 0xa0c36786c50cfa 0x35c13a42358502) (w 0x5fc0d281a7041a 0x8dc2558c39121a 0xa064a8889b036a 0x27ec188829b0469))))) (q (q (q (q (w 0x1b0c31b865b0982 0x7cc14086cf0da6 0x38c14086d1053a 0x17ec0738c0101ce) (w 0x10ac32d452384d6 0x1b3c18886d30d86 0x4cc13181a48857 0xabc1568c3918e2)) (q (w 0x98c21586d084c7 0x9dc2fd826b1802 0x98e07385230512 0x3432215cc310955) (w 0x2c1427f84fb07e6 0x3ac131452389f6 0x35fc5468cd284c7 0xad410c823718be))) (q (q (w 0x6c45b781ad0362 0x2a346bf45fb9802 0x86411e8cd318ba 0x268c15b82b9050e) (w 0x2caa2fdcc010bf6 0x31ec44e861f075e 0x355c669833f18ba 0x32240d8828510ee)) (q (w 0x17ec11f82b9056a 0x189423d45fb943e 0x4f4463842d0922 0x355c3e98cbc8c4b) (w 0x6b462d8c010a8e 0x86411b815918be 0xa2415a82b713c2 0x98c14e86250bf6)))) (q (q (q (w 0xad22fdc26b143e 0x2f4c20647f9846e 0x17ec4d9826b081b 0xecc3e9487784c6) (w 0x151c65c8d570d22 0x8dc62f8c5b197a 0x6c414e82b50432 0x6c45b78547835a)) (q (w 0x1f4e131826b10ee 0x26cc3e986250819 0x10362fd826304d6 0x32e20680cb0bf5) (w 0x27841c986250a8d 0x9ac0658289056a 0x18943ed40cb84c6 0x8fc11e8c3718ba))) (q (q (w 0x268c15b82b9050e 0x32e131826b0196 0x2a821c9c71d1949 0x268c666440d94d6) (w 0x2a4c6bd840d036a 0x32e13582630196 0x98e3c283af0ec5 0x632135c29110d1)) (q (w 0x1e0c3c2877d0f8a 0x6363c0877f0ef6 0x842206c06901d6 0x17bc0e085d114a2) (w 0x10a424584a311fe 0x1b3c36584590982 0xc4436886d30d92 0x151e158840d0d9a)))))) (q (q (q (q (q (w 0x29241c9416d82da 0x32c2a382190346 0x4320c6c069031a 0xd3c060874d00ba) (w 0x1cdc5d280dd01b2 0x8f40c687b118ba 0x5b62a3816d046e 0x53401d81d91921)) (q (w 0x120424184fb09ba 0x178c43987cd088a 0x17bc2f885f30ba2 0x122c21484c10946) (w 0x1b2436786cb08b2 0x1b3436286d10da6 0x9c2ca414d82da 0x3ac3c14027888a))) (q (q (w 0x18640d187dc82db 0x32f463d848b09f6 0xa1c11e8d570d66 0x268c15b82b904ee) (w 0x6360a680cb081a 0xc440d188bb0809 0x536065814d031a 0x1e1426087c50fcd)) (q (w 0x6363c0877f0f06 0x203c43f897f1699 0x32c0d1818d01d6 0x15460c44058432) (w 0x73c10a8c4f0276 0xe442078c690346 0x4cc19f8cd2881b 0x322410982150396)))) (q (q (q (w 0x634029833e8a8f 0x8dc11e82b1055a 0x38c07585470432 0x14e20687dd0c32) (w 0x18405c8b130809 0x14c1fd80dd01b2 0x14e0a680cb081a 0x33520c6c34f0e8d)) (q (w 0x355c63d84dd08b2 0xcfe0a98492855b 0x1e1c22c84290bf9 0x15546ab8c7b190a) (w 0x32240998c5d197a 0x47c0e581c1029a 0x14c11f8213042a 0xee01d855080a7))) (q (q (w 0x73c69a8da116a5 0xe442078c6901d6 0x23645f9414d80d2 0x1a43be87810982) (w 0x32c029814d01d6 0x14c2168aeb143a 0x3ac3c2414d8196 0x5360a686d300d2)) (q (w 0x10b42a285331671 0xc4211fc23d0346 0x8fe11f84058346 0x5360658053029a) (w 0x1b3403480eb0efd 0x8f45ac414d829a 0x10b40a68c830a8f 0xfec065414d80a6))))) (q (q (q (q (w 0x32c029823f029a 0x536029814d0c4a 0x3c450f806916a9 0x178e5e0868c847f) (w 0x2d5406a836f14e2 0x5ec31580cf017a 0x8dc4f081bd0306 0x101403482b7047a)) (q (w 0x2bac144823f056a 0x53402980cb085a 0x151c2168c8281ab 0x2eca06ac0d500a6) (w 0x32c029842d15d6 0xea454b405381aa 0x8640d187df157e 0x1df4260842918da))) (q (q (w 0x14c034877b0f02 0x8d44fd40d58196 0x18dc14d84c10776 0xc4432d86cf0d86) (w 0xa740f980e701aa 0x1b4c034878481ab 0x38c07580d5029b 0x35fc6538c0a81ab)) (q (w 0x86411b81a30182 0xfec43f80d901ba 0x3546bd8a930722 0x5b206ac0530196) (w 0x1fe462e416d80d2 0x5b46bd8a931556 0x35602980d50da2 0x68c07580e70d5d)))) (q (q (q (w 0xea454b847c82f7 0x86426087df13fa 0x1e043be876511b2 0x3ac07386af029a) (w 0x14c06a817b00d2 0x5ec18880e30196 0x53602980d50196 0x5360a6816d0da1)) (q (w 0x3540a6842d19b1 0xa0454940d58196 0x8dc11e890d18e2 0x6d461c840f19ba) (w 0x32c1c8805301aa 0x13e027833480a7 0x1dfa065caa30f3d 0x3563d8875d075e))) (q (q (w 0xb8c25e85a50891 0x5361d183a506b6 0x5320b6c1a307f5 0x4cc608417b8852) (w 0x194c22c8b8c846b 0x1f1c6b787cb0c12 0x8de1c987dd0776 0x8f641f82330c69)) (q (w 0x105450f82971009 0x10546008abc847f 0x1c346cf87088503 0x14c11f82808537) (w 0xe4e029823e8503 0xa6e381829b0e0d 0x14c1c7888d0479 0x8f614084151802))))))) (q (q (q (q (q (q (w 0xa7c32b868b0ca5 0x22643ea429f8466 0x8f6140823d017e 0x8cc32b85cb0c89) (w 0x3004140c29b046e 0x8f6029823d082a 0x8f611e840d0725 0x193a140c4150501)) (q (w 0xeec6b787cb17ba 0x8dc14085ef09b2 0x14c11e84150fba 0x2354446858e846f) (w 0x8fc1ab8243047b 0x9d211bc053046e 0x172c3b7423f84ee 0x8dc1ab82818f66))) (q (q (w 0xe8c51d89888537 0x1c3438486f90982 0x1c121c7c3af0752 0xe4e381870d17fe) (w 0x13045008abb0f41 0x13662458622880b 0x151e3ac875b08b2 0x136662a84d90f51)) (q (w 0x12ec0e08aaf0425 0x151c1d1835b09b2 0x15ec1d783a9080a 0x27f448c87dd0bde) (w 0x98c0bd87ac880b 0xe4c20287a50f6e 0x17bc1d48053082a 0x261c4fe89190fba)))) (q (q (q (w 0xd6c560417b8c52 0x1ebc06a83a30f4e 0xea40bd879f1916 0x5ee20a82370536) (w 0x207211bc34516b5 0x300412188d5111a 0xa6e2068415075e 0xe4e1dd8ceb0c75)) (q (w 0x101605f80b90b25 0x1bda25dcd5d0df5 0x136638286fb18c6 0x151e06080bf0b1d) (w 0x16620bdc17b12d9 0x3042e045a59132 0x265406f45f1817e 0x34ea2fdc0150be7))) (q (q (w 0x17d435f841910e2 0xebc5e745f5882a 0x218c2fa82970fc2 0x2bc402b88028beb) (w 0x200453b85af0cca 0x199c33b8297075e 0x17f61f5865b0ce2 0x17d42fe886315b9)) (q (w 0xa5c4fc45f5911a 0x1f742e18d728bfb 0x6bc66345fd8bfa 0x1544ad8cad129a) (w 0x300443185fd02de 0x14c2fd85f511e6 0x1d2a2fec41502f6 0x1c8468b462385ca))))) (q (q (q (q (w 0x6bc4914625852e 0x1544ad894d195a 0x1894360462b82de 0x17f432282330c56) (w 0x14c2fd85f511e6 0xdf461e45f582f6 0x2d342fdc36f05ae 0x17d400a80df00ae)) (q (w 0x3f407f84bc8beb 0xda4194856a81fb 0x9e423e86270972 0x27f46c1826318ca) (w 0x1f7430c86290bfe 0x17f63af87550e26 0x1d6c214826307d2 0xebc1da87590ebe))) (q (q (w 0x12e02587c28c57 0x1dd433488d91a7d 0x106423e85c48d5f 0x1c341c983650982) (w 0xe4e38486f90e0a 0x1c7602987fd1a71 0x232a2fec4290bf9 0xe3c2e547218ffa)) (q (w 0x13142b5438f8e1a 0xd940328abf097a 0x1edc3d2883d0852 0xf941f38d5b0ec6) (w 0x1f842e584771a82 0x17fc3e688010b5e 0xfa42fe44778c52 0x17f63ac875f0eb6)))) (q (q (q (w 0x7cc1c7862b08ed 0x18a42ff841500a6 0x16ce1b285b2871f 0x17d438e8721071d) (w 0x164c13f8856871f 0x90c46a883d107e 0x105402980d901ea 0x73c1f483928c57)) (q (w 0x25821c9c83f0e1a 0x171444c8873053e 0x22645d7429f8832 0x18ac479829f07d2) (w 0x17d414d80530726 0xa6e1c7840d071e 0xed413185fd0df1 0x98e20a8477075e))) (q (q (w 0x7cc02985f50536 0x1c244e7870c853f 0x1f94382438f94ce 0xb8c53387030e12) (w 0x47c1c783a9074a 0x232c46a8219158a 0x17d4029829b053e 0x1b0444c8adc8537)) (q (w 0x15ac25c429f852e 0x1dd4260822f07ea 0x1c5c0f987e1064e 0x17fc21480650ece) (w 0x17943ee857b0c52 0x1d42117c76b13fa 0x8bc1d483af029a 0x10a431489870bfe)))))) (q (q (q (q (q (w 0x1dac14f87710eda 0x14c37d85f50d2a 0x188c3d0414d8536 0x2d42117c9930736) (w 0x221406f429b8bf6 0x8d60d98234853f 0xb5416e832f12cd 0xc82193ca03067a)) (q (w 0x4cc0d2438f8466 0x1dc10943938366 0x222c44c831c87eb 0x11de2ed86f6863b) (w 0x20722b5c0c10299 0x2b405f8695186a 0x1dc441c86ae8beb 0x10542fa82630df6))) (q (q (w 0x98c05f88ca84c7 0x53402981f30ad6 0x98e1718326829b 0x1bdc2b5c42918cd) (w 0x17d638486fb0e0a 0x5342e088630b31 0x16660a685a50ffa 0x9c42d2c929042d)) (q (w 0x17f64da805d0bf7 0x2bda311c41d05d9 0x230c57b462b84fe 0x1152357c6cf0da6) (w 0xee4270471d885a 0x15fc2e887cd0886 0x116447283550af6 0x85a1aac2330a02)))) (q (q (q (w 0x17f406f43b984e2 0x1d122fec9b500ba 0x262a390c76b0822 0x169c1dc4787801e) (w 0x1f160078bbe8f87 0x1f2e3b784110e91 0xdea3e9c2fb064d 0x3721bdc93f0822)) (q (w 0x3c3e280df0f86 0x18411b45fd8bfa 0x20e04180d2846f 0x250c309858511c9) (w 0x742f389708f87 0xd6c50b45e792fa 0x289448884db05c6 0x187c2e888e70f9a))) (q (q (w 0x116421485010c32 0x20ea30fc4c10bd6 0x39433387db8c2e 0x1fd467080db028e) (w 0x1d4417680570eb6 0x1ff23f3c9c50102 0x207405f87f59132 0x1f9e04087e70bfa)) (q (w 0x232c05f85fd0fe9 0x30623fac7e70bfa 0x17f43f387f500ae 0x111c5c489428fcf) (w 0x1f342bd85d108b2 0x2e1456947f58afe 0x201617683c51806 0x201403d87f511c9))))) (q (q (q (q (w 0x8644af811f028e 0x1dc1fa8075042e 0x1f2c5a8829b06d6 0x1f9c4d089b50e42) (w 0xdda3f3c5fd05da 0x1a1a331c6630872 0x259c1998a570872 0x295a179c32705e6)) (q (w 0xc9c1ca88b505aa 0x1a1e119860c872b 0x31e40758667028e 0x2043a882ed0846) (w 0x1f9c2fe83948feb 0x2c843fe899a872b 0x263c4c283fd0636 0x1c5442982ed0bfa))) (q (q (w 0x2fd2402c3950102 0x17f4402841d14d2 0x20438a87e705da 0x1ff40824395872a) (w 0x24c41a0898900ae 0xf144b98967065e 0xbb44be8cc50bfa 0x1f9c1ca8391081e)) (q (w 0x26244188b36900b 0xe8c16489310682 0x25f46628805083a 0x17f41ca8391081e) (w 0x26d41cac2ed0fce 0x20c61848302900b 0x20e63ba84110e9d 0x73c42d81a1047d)))) (q (q (q (w 0x35c1bd87fd158a 0x51c1198c190806 0xf1c1cf80eb135a 0x1074211807b0752) (w 0x2d4417685051436 0xe7e1ca88050bfa 0xe94072887d0605 0x25ca181c2ed084a)) (q (w 0xc0c1e283c31662 0x17f420789a1073e 0xe441ca82ed0fce 0x1f6c3ad4303900a) (w 0x3940758667028e 0xe56040875105da 0x3645de8041182d 0xe541cfc5fd1786))) (q (q (w 0x266a207c08105da 0xa3c1a0805710fe 0x1094211840f07a2 0xbb442985fd072a) (w 0x204c24b81ba881f 0x293c233898f095a 0x20ec4fa87f50ec2 0x3ac4e0842d0ebe)) (q (w 0x107421183a901d2 0xbb4181871510a6 0x1f6e040840f0eba 0x8cc6328bd91075) (w 0x3ac4e08667028e 0xbb428280e901ca 0x1d841cf87e78102 0x1f6c1f1808105da))))))))) (q (q (q (q (q (q (q (q (w 0x119c1998a56873f 0x1d743ed839f149e 0x26d41818081081e 0x6ec4c083f4873f) (w 0x365c08080eb074e 0x108c5b589f5027a 0xf0c147842d0fe2 0x11451683c5078e)) (q (w 0x1fbc17c8343058e 0x10fc2fe82ed16f2 0x1b02207c39f0606 0x47c49286bd0822) (w 0x138422b8813089e 0x15ec2bf85570f9a 0x239421683030a02 0x3ac4d681470466))) (q (q (w 0x107421183a9078e 0xe7c1768a1b00f6 0x117410b4557881e 0xdbc06f801500ee) (w 0x106c1d1895d06fe 0x103c18185fd05da 0x1ca181c557073e 0x257402088cb0c42)) (q (w 0x17f418180d901ba 0x1062ab839f081e 0x1ce33284110cd1 0xc0e13f837b10b5) (w 0x132c1978aed0955 0x2bac3f78b6b1152 0x1cdc170439f885a 0x103e1e283c30f2e)))) (q (q (q (w 0x1e2c15689050bd5 0x1e3c3cd87930f2e 0xab608d81150232 0x11763f7832d0995) (w 0x140448442f385e6 0xe2e1c589768aaf 0x325c13f897510b5 0x1bc4377865d0c72)) (q (w 0x51c07280410a0a 0x1e922f5c2ed01d6 0x17f63d086710c56 0x51c072850511c6) (w 0x1e8a310c2ed01d6 0x3ac0a3862111c6 0x2c04375462185da 0x322c69e885a8c57))) (q (q (w 0x3ac0a380e50a0a 0x20e23e1c7c305da 0x243a181c5050606 0x1f6e0098019003a) (w 0x394181c30300e5 0x24bc03d83a9028e 0x3ac1e380411356 0x2f1a3f8c2ed0846)) (q (w 0x1044d547f58002 0x6d45388a80900b 0xadc4b9833312ce 0x182c43984fd04ee) (w 0x2e5411583a909be 0xdec41c83e3078e 0x201403d89a10fb6 0xbb43f8841b0a02))))) (q (q (q (q (w 0x216e208876c90af 0x1f2e3e587d70916 0xdbc43984f910ae 0xdec26f887f0c16) (w 0xf8c1df83a90a02 0x2e5403d822b0836 0x20141768839078e 0x1004181436f8fe2)) (q (w 0x1f6c1b7814712e6 0x1ec11583a91342 0x201417683c7172a 0x216c3a343038fe2) (w 0x1f5e51e82ec86df 0x23ea311c3030c45 0x107c039827f06f6 0x89441c862307c6))) (q (q (w 0x26ac4d0807b0fb6 0x141418187d7028e 0x1ee4da804105da 0x276a181c3b30c81) (w 0xbb428280e91612 0x298c5c1437b8082 0x1da43c5879b0cde 0x1ea453187708c47)) (q (w 0x1f5e68684c11916 0x19c424584590aad 0x23ec13f8d3d0ce6 0x11122abc5050fae) (w 0x15ec1aa85d1025e 0x1e944728c430852 0x1e6437887ad0f66 0x2e5457585570f6e)))) (q (q (q (w 0xe4419b83e305e6 0x51c58480e5085a 0x10417680e901d6 0x52c31085ea825f) (w 0x198c3e989310d5e 0x2c24072807b0a0a 0xbb407480eb028e 0x17f43e183a90082)) (q (w 0x4bc20e83a9073e 0x3a407581471612 0x104176850501ca 0x187c00f412f80f6) (w 0x16342c5883d0b1e 0xd04506805710fe 0xe7c1f182f3051e 0xbb409784250846))) (q (q (w 0x259a097c07b0082 0x21cc27f8489073e 0xdec531857d0f62 0x32340a3892f04fe) (w 0x39407480eb0cf2 0x1dcc03d82ed0a02 0x1eac3dc80410dde 0x15c2e042f3825e)) (q (w 0xa3c43f8341141a 0x4bc17984250846 0x188a097c07b05da 0x3a40758147125e) (w 0x10437282ed01ca 0x8ac66282ac85e7 0x108c1e383e3172a 0x1b9426582f3084a)))))) (q (q (q (q (q (w 0x140409782dd0f2e 0x4be03d804105da 0x1d82156c45b1225 0xf8c09780810fce) (w 0xbce176841d084a 0x51a1aac00d063d 0x3ac4a786670c1a 0xdee3b082ed01ca)) (q (w 0xd0450680571039 0x171c21189cb051e 0xea403d82ed06f6 0x1d44429885105e6) (w 0x4bc040875f0082 0xc7c19d8b4a80f7 0x1ec41d42f39406 0x10443b8407b825e))) (q (q (w 0x39443e412f8e96 0x26d41e1841d084a 0x25f41bdc2ed00f6 0x1f9a1cfc07b05da) (w 0x2041cf876107c6 0x104457d841c8823 0x1ec176837b05aa 0xbb466f839f1786)) (q (w 0x1b3a03dc37b00f6 0x9fc4b2437b951e 0x27403e8bf0873f 0x45412b88d28823) (w 0x10a454f445b8236 0xdbc3e58ab90e42 0x2adc22b8839025e 0x21cc27f89a1136a)))) (q (q (q (w 0xf8c13f85010afa 0x20e44ed857b0ba2 0x26ac11180730a0a 0x2e54072841b0082) (w 0xbb4075814701d2 0x4be5648b8680e7 0x2aca039c07300f5 0x286c4da436f88ce)) (q (w 0x1ce176807b00e6 0x24c45778ad1063d 0xc7e03d804105da 0x122408b88f50955) (w 0x21cc27584ff04ae 0x276c47d857d097e 0x104282850104fe 0x3ac0a380e900f6))) (q (q (w 0x132e176841b07c6 0x10a409587bd1a2d 0x19dc338865b0aaf 0x1b4a2f5c5010ce6) (w 0x1edc3d687a50aae 0x39428085eb0996 0x11c455c8457028e 0x3a4075845b156e)) (q (w 0xbb420d807b0082 0x1bc4265865c8aaf 0x2adc23880e50aae 0x10407480eb08b6) (w 0x132e176841b00f6 0x1bc432e84bf0c5d 0x132c10c822309d6 0x3942828501063e))))) (q (q (q (q (w 0x1cc5ca83e3028e 0x10403d80e901d6 0xe2a18fc2ed0836 0x1cc1e4831f145a) (w 0x3a4075845b0836 0xc7e020807b05da 0x2ae4182832d05e5 0x106c072887d05e7)) (q (w 0x1c5407480eb08b6 0xc7c176807b00e6 0x27121c5c0410102 0xc7e18f838b072a) (w 0x4ac1718b21137d 0x115c21484450886 0x122452784a7137a 0x27142e8887309fe))) (q (q (w 0x276c531857b0afa 0x141428083f304fe 0x199c3af875100e6 0x2144111808101ca) (w 0x286c07489c10082 0x3ac0a3807b063e 0x2043ad876305da 0xbb403d831f1436)) (q (w 0xc7e0a98be280e7 0xe2e6618467089e 0x11b424984e51559 0x29bc4e28617028e) (w 0x1d6c3a88305085a 0xa3c498883b0082 0x26d4682866707a2 0x20421188530e2a)))) (q (q (q (w 0xbb40398425078a 0x3a4210404180f6 0x1ee075842080e7 0xb82040c16f1631) (w 0x1b520a3c78f0e5e 0x14243d942ed925e 0x223c3ba43958a22 0xe92265c7ad0e9e)) (q (w 0x142c3d845018056 0xd2c3d945058a12 0x17ae02086a08aaf 0x14d22fec1b917a9) (w 0x34bc3be45358082 0x3ce07984248c2f 0x1c1a30fc43d12ed 0x1ee2310c50b0a1e))) (q (q (w 0x12643bf4395872a 0x188e0d88bd48933 0x2772317c0410fc1 0x2c2415346a18626) (w 0x1d945d187e08d5f 0x10e455647218082 0x1e9a3dec437022a 0x1c823e1c7ab0a22)) (q (w 0x1c863b987650a26 0x1f2220cc0410831 0x145438647c98082 0x1d3a28ac8a50f72) (w 0xa5c15247cb9a3e 0xe5628283948fa7 0x14163ba850f0df5 0x1f4a3ebc27f0fa5))))))) (q (q (q (q (q (q (w 0xd6c2cf47db905e 0x167e02083a3074a 0x1d3a3f0c0b911e5 0x11523f3c7410a1a) (w 0x1e123f8c2ff027e 0x1f6c4b248058932 0x1884448870c8fb7 0x5be0b781028c43)) (q (w 0x3532417c04117cd 0xdfc5c948398082 0x1e7c09586ea9077 0x145c694878490a3) (w 0x215e4d289a690a7 0x2fa242dc04113a1 0x1d3241dc3a31076 0x31dc5304869927e))) (q (q (w 0x1043ec4871883e 0xe5e02083968fb3 0xf721efc04107bd 0x1041ed43dd8082) (w 0xe6e020839a87b7 0xe621cec0410739 0x1041f043998082 0xce6020833887c3)) (q (w 0x273a43bc041117d 0x104504487d8082 0x22760208a0a9123 0x1f7a3eec0410fb9) (w 0x1042a247df8082 0x18a602086288a8b 0x2002452c04113f9 0x10428348018082)))) (q (q (q (w 0x22ee02089ee8a0f 0x92188c0410621 0x1043f240258082 0x22fe0208abe8fcb) (w 0x1fa228dc0410a35 0x10431347e98082 0x1876020861c8c4f 0x2cd2463c04116bd)) (q (w 0x1045a248e38082 0x1576020855c91cb 0x14a247dc0411a59 0x10468d45298082) (w 0x24160208d6c91ff 0x353a484c0411ae9 0x104034490f8082 0x1106020844080d3))) (q (q (w 0xffa488c04117e5 0x10447043ff8082 0x24960208aa491c3 0x209a497c0411b09) (w 0x1044ff48278082 0x250e0208c44927f 0x14a23ec04108f9 0x10440c40538082)) (q (w 0x536020814c9033 0x1362312c0410c49 0x10411744d98082 0x5ee020817a845f) (w 0x27aa4a6c04114cd 0x1042cc49518082 0x166650d87808083 0x1c224adc50d0f6d))))) (q (q (q (q (w 0x3ac3844961947a 0x25c63db850f12db 0x129c2aa84e50bad 0x235c19981b9036e) (w 0x1e4c2128423131e 0x1edc28787090e66 0x11c44e4497192e2 0x133612584cc92eb)) (q (w 0x1be24bbc5af0735 0xe5a4bec7630a1e 0x185661d87a50c2a 0x266e378850f0da9) (w 0x14c628185310731 0x268631d850f0cad 0x26963d2850f0e05 0x197a459c8b3072d))) (q (q (w 0xb141b749a781ca 0x143c38049ab8c36 0x143c37a49ad8f36 0x20a419c49b58e76) (w 0x26fe0168214937b 0x24409588670735 0x175419c48678a06 0x1bda4e0c2e50bab)) (q (w 0x16ea4e2c74f0a1e 0x143c3d649c9937a 0x56424e84ae939f 0x24429849d18222) (w 0x278601481488a63 0x348a4f5c2e510cd 0xa40d38b4717a2 0x2f8c4ef8c390292)))) (q (q (q (w 0x24341258d228293 0x2f8c0a481a5168e 0x944125890c8293 0x69c0148cfa93df) (w 0x2ca40d349f9834a 0x309420e49fb834a 0x1074354840693fb 0x355c28586b293ff)) (q (w 0x2826128824b1403 0x330a505c50b0f6d 0xd343c04a1796ae 0x28ee1db8590943b) (w 0xc7e233831f0921 0xb241bf89311385 0x10b45d042c98746 0x1c7617e871c9387))) (q (q (w 0xd5c3c04a498282 0x225644a84a294a3 0x19da027c497009d 0x328224bc7b704fe) (w 0x6144ef4a67839e 0x5442314185949e 0x16142998d4488c7 0xc2451c821494f3)) (q (w 0xf2c12383a509da 0x28e602a8b168613 0x28e21080cd0145 0x9d2066c8731149) (w 0xa5c487442182be 0x2a0607380d8921f 0xea4053806d09d5 0x2b42d386f9184e)))))) (q (q (q (q (q (w 0x85444280df01ba 0x1b6121865f11aa 0x2b42d38c270df1 0x73c44280df01ba) (w 0x254a546c213042a 0x68c37c8c27015a 0xcdc32f86fd151a 0xb8c57388a0951b)) (q (w 0x226405685b71642 0x2a3e20686f90df6 0x90c46a888d189d 0x217c50a8396953f) (w 0x28561f183390b3a 0x2dea422c0e51089 0x19641728313142a 0x31250ac2e50626))) (q (q (w 0x150442f839d0132 0x3161ee85bf0b72 0x2652550c3130e09 0x1a244c44995839e) (w 0x217c0628a588d13 0x11dc1b283dd0b72 0x296637c86f70e06 0x3161b280c51145)) (q (w 0x2b452c8603005e 0x1bec37c870901ae 0xbc5be863a805f 0xec4613402f8dee) (w 0x2a8e550833894b3 0x2a6625e8a9907c1 0x1c14552c3651429 0x2aee0a6870a955f)))) (q (q (q (w 0xc8255ec28d14cd 0x2854382486190c2 0x1bda55fc8c10df6 0x13044304aaf955e) (w 0x2b6c38348619952 0x1bf41f989a69583 0x91410949a787d2 0x2bc04785889593)) (q (w 0xf844c983ef0162 0x167444f885f07b6 0x26ea1f7c3650b36 0x269c260845708fa) (w 0x1c14216870d089a 0x1c0c1f7833905c6 0xea432f863b13e2 0x108c20e80e501d2))) (q (q (w 0x1bfc1a4834d0dfa 0xd9428186f30d06 0x2a8437d43498df6 0x18ec0488ca887df) (w 0xd261f783489377 0x11dc1f7c13d08a9 0x2abc38149f185c6 0x2abe19b8aa18df6)) (q (w 0x37a56dc13f174d 0xbf45904ae78ad2 0x2a261d78a8885fb 0x2a3c36a82ab0e19) (w 0x1bf4074863b0766 0x2e406e865f1512 0xd9444c8061015a 0x8641904a8f8df6))))) (q (q (q (q (w 0x11f40e7860b0426 0x3a44d388850c76 0xd9428180d901be 0x1bdc547860f0df6) (w 0xecc2204aef8982 0x2ef44d387030c76 0x16dc44289351492 0x130457780ad017e)) (q (w 0x1bec28187050e1a 0xd2437b8a8f0c1e 0x2e4544865e8883 0x1bec02e80df015a) (w 0x3d45328c9e9513 0x4e4121898104c2 0x22140e78ac50426 0x16dc55d80d901be))) (q (q (w 0x183c22086fd1512 0x13441a486f7151e 0xd2637d83650a06 0x27b404783170165) (w 0xfa438283d912a2 0x3d41d880c30e1a 0x73c10982430c76 0x36406f888500ca)) (q (w 0x1bec1b286f30d06 0xcdc30785030dfa 0x16dc301871c8883 0x110637e8b9d0882) (w 0x1bf406f89950d11 0x34aa38ec4410c1e 0x1c146138a1500da 0x1c7405680b90cbe)))) (q (q (q (w 0xd9430784410e06 0x6aa220c6fd0df6 0x2b6c133821704da 0xe4419b8aaf005e) (w 0x2dd405c865f0b6e 0x80c4cc471d817e 0xb8c18686d515fa 0x18ec590893100da)) (q (w 0xbf43818c270762 0x16ec3f1871d0dee 0x2e432f83eb07ba 0x1bec1b280ad0b6e) (w 0x2e7a036c4410dfa 0x1c2c220806d1132 0x2b6c57342038692 0x19641718b1e85fb))) (q (q (w 0x2fc18980d9134e 0xbf40308b750dee 0x1bec3868705085a 0x1c76494856885fb) (w 0x2a8444c80610b6e 0x1c2c37d836505fa 0x169437b49958692 0x37c2db8abf04e2)) (q (w 0x265430787030b4b 0x73c55f88849333 0x183c38189990d12 0xc0430d4689932a) (w 0xe4419b898308d2 0x21c03c43019716 0x8ec54a899986da 0xc0444281cf0426)))))))) (q (q (q (q (q (q (q (w 0x16dc06c80e901ca 0x1a2421683911716 0x265430783490e16 0x180c1dc42038406) (w 0x183c344820301be 0x1c0a101c709132a 0x1c142168aa50602 0x1962180c7090df6)) (q (w 0x1bdc4f883498626 0x80c1f183911132 0x1c1437d870906ca 0x11fc0c943b9885a) (w 0x186445d84f9023e 0x20cc2608ba10a66 0xf6c3858b8b0b7e 0x2afc18983010e06))) (q (q (w 0xf8c1c88503066e 0x1bec38483650406 0x1adc21687050e1a 0x115c30d8ac08327) (w 0x1c143868503089a 0x106c2258ab68603 0x14ac38584410602 0x16ec2dc852f0f9a)) (q (w 0x1c2410185030e02 0xcf2180c42d0e1a 0x110420d8ab70896 0x110638482030e02) (w 0x2ff45328c9f1519 0x1c2c4c0826115de 0xc041ed830d0882 0x4e410c82430c76)))) (q (q (q (w 0x1ff40e78ac50426 0x64c37b888500ba 0x37c38687050772 0xd9410183e301b2) (w 0x26ea09cc6fb0e12 0x1bf42dc80e910be 0xf8c189834d07b6 0xd9413386d50406)) (q (w 0x183c44c86f70df6 0x64e38487050272 0x2a840c982fd0e15 0x226437d870906ca) (w 0x31209cc1390c1e 0x18ec25e842716ee 0x34d410b82430382 0x30405f86f50c06))) (q (q (w 0xd941ee85b90bfe 0xbc13380ad0e12 0x80c1f185b7066e 0x1bec09c80b90cbe) (w 0x176c551402f8722 0x16ec4148391005e 0x2b4384836507ba 0x1bec10183e30272)) (q (w 0x1b4503870a805f 0x80c1f186fb0dfa 0x1b609c8709015a 0xe7404885a50da9) (w 0x18ec381834305c6 0x24d403680e911ba 0x217c01786f7110a 0x1c241b283dd0b72))))) (q (q (q (q (w 0x4e405680bf0b6e 0xbe37d820307c6 0x1b617d80d70685 0xbc37c85b70dee) (w 0x5dc0eb8550818b 0xbc20186f88273 0x169c10a4193817e 0x17a42fa4203817e)) (q (w 0xcdc0d5815f0672 0xc4c17f870305c6 0x35c0c9802d0e0a 0x68c2db82030c1e) (w 0x31437d802f0df2 0x64e0b68266818b 0x167c20d804f12e5 0x11437a83131306))) (q (q (w 0xa6c38689a7196a 0xcdc2068cab00c6 0x37c0d188d5053e 0x64c37d80c50e02) (w 0x116382802f0df2 0x1f3438582ed11b5 0x167c2dc83a9078a 0x1c2438689a707b6)) (q (w 0x140c06f88930626 0x31438286fb01d2 0x11401786f90326 0x1f344cb404f86b6) (w 0x1c2c176859d0e1a 0xea41e283130672 0xe9c1d1889305c6 0x140c382804f01be)))) (q (q (q (w 0x1be40c980c501d2 0x11637d8045005e 0x11437e82711681 0x3160228b7a809f) (w 0x64c10a85a70be5 0xbc37c81a311aa 0x11602286fd009e 0x1be40c9806d0b6d)) (q (w 0x1bdc44980df005e 0xbc37c804518d2 0xd9442d402f818a 0x13e1b283e0808b) (w 0x2aca036c42914fd 0x341a062c467085a 0x26b428a89b501ca 0x88c2984261906e))) (q (q (w 0x60413a899b0382 0x2ea40dd8acb042a 0xea405680df00c2 0x293c38683d51342) (w 0x11c4272832f0956 0xd944da898f06ee 0xf144be89ad0a0a 0x20dc28a862112e2)) (q (w 0x22c0eb8912853f 0x12dc25e83110246 0x2c8422284871326 0x1f8c4a4885f0bfe) (w 0x16ec2dc82e305d6 0x10a414f83e11142 0x141422b88a706ca 0x140c18687ad06ee)))))) (q (q (q (q (q (w 0x25f41d4849f12e2 0x14541ea89a1078a 0x18843cc8739106e 0x13a40898a448247) (w 0x6144ef88f50376 0x48c182893108ce 0x14544da83d1078a 0x1eb2091c621106e)) (q (w 0x1e9422b86150852 0x141452784a706ca 0x25f41d489710666 0x14544da898f078a) (w 0x48c41b8621135a 0x14141b288b2853f 0x15401f81ab023e 0x11c40c180510376))) (q (q (w 0x129c255833508ae 0xf144be83a912e2 0x26b428a89b5131e 0x141201fc8370c42) (w 0x18844b887ad150e 0x25f461d803f0912 0x1e9441b8515078a 0x48c4e283a9053e)) (q (w 0x18844da80c504c2 0x48c41b8515078a 0x129c22b89c0807f 0x27144b887ad0852) (w 0xcbc52787a5061a 0x26b44da898f007e 0x14541e2897d0c42 0x108a01fc123106e)))) (q (q (q (w 0x14628783e3134e 0x277c22781530375 0x26144988467030a 0xf1418683130dee) (w 0x1742728a82818b 0x2c8419e834306ee 0x48c1b784768247 0x264c17180910daa)) (q (w 0x26844da83a9072e 0x10b401f850f07aa 0x25c41e2897d06ca 0x48e41b85150c42) (w 0x16a444f80c507b5 0x143c38280510246 0x25f41b2842d007e 0x14543108971078a))) (q (q (w 0x300a01fc505106e 0x20dc28a803f135a 0x14423782f280a3 0x10744d689b50a2a) (w 0x14601f8621106e 0xd9403689cf0e09 0x25f44f184570a0a 0x26941f18051138a)) (q (w 0x25c44d6841d1572 0x1454310803f106e 0x5c0088c5680a3 0x3161bf83a280db) (w 0xfc0288837083a 0x45c03088f48247 0x60c50282568307 0x45c03081ba8307))))) (q (q (q (q (w 0x60a130c4eb099e 0x2b441a082610592 0x2c3409189ff05c2 0x11c44da8ab91076) (w 0x29a44d6841d156e 0x145401f883700a2 0x93465f403f8c42 0x2441ce405184aa)) (q (w 0x111445883988247 0x26120c1c12b0122 0x280c55883fd06aa 0x16f4447425591f2) (w 0xa7e23382ca84c3 0xbce31d80910da9 0xce2176cb0905d9 0xc2c55942fd85c6))) (q (q (w 0xce217fc2e112e6 0x2fa41b643018b42 0xd561658a2e866b 0xd941ee436f88ce) (w 0xff61b2839c8773 0x18a2213c60f0621 0x14bc28344418bfe 0x11de6a986f68897)) (q (w 0xe72267c50b0e9d 0x33427d45058b5e 0x143e5b988a4819b 0x151228ac0bf19dd) (w 0xfc153453194f6 0x2c9c63845a5853a 0x17ce4bc85068bd3 0x108a2fac50b0ec5)))) (q (q (q (w 0x1062301c817083e 0x17c38e461587d2 0xe361c6808480bf 0x277a30dc1e518a1) (w 0xa1c348462199ea 0x25242834689850a 0x122c28580cc8d6f 0x69c4f081a4819b)) (q (w 0x1b742fa855c8e03 0x2a446c1471d8d7e 0x18643b0887d10d6 0x124a40bc75f0fba) (w 0x199c3eb86f908da 0xf8c1d488171a0e 0x1d5c38a8423084a 0xf042a285850d7e))) (q (q (w 0x1c7638e8759093e 0x3ac3218a550df1 0x15142c2871d01d2 0x1d8c2fa83c10dba) (w 0xf044a645f599c6 0x10b40aa8aac8e3b 0xf0447248178922 0x20de3b1850b0d7e)) (q (w 0x205a449c55d0d7d 0x1d646328629122a 0xf0436e87151126 0x1d843b1850b0432) (w 0x1d6a449c5f504a6 0x17d438a88171322 0x142c1e085070a5e 0x4ac3ac88a18ec6))))))) (q (q (q (q (w 0x20dc453c6bf0dba 0x71404682ac906f 0x81410484a30386 0x15d4297848b0eb2) (w 0x141c3ad875f1142 0x1c4c3aa88370a8a 0x86435f83c10dba 0x190c3b1850b0bea)) (q (w 0x1be2046c8a71126 0x17d410c808d0e3a 0x1f72046c7630a16 0x2252156cc21007e) (w 0xfc3ad852f8916 0xab42f7886b0432 0x18543a845f58ec6 0x17d41d483d50ea6))) (q (q (w 0x190c435803f0ec6 0x170c37c86dd0446 0xb8c3f242ad855a 0x1be4156894c8beb) (w 0x257a156c03f1842 0xd5c3a9880f0a2a 0x236156808d111a 0x1d4a156c0eb0571)) (q (w 0x47c5c0451581d6 0x20de089896e8e3b 0x66c13a80c119e1 0x224e30d81dd095a) (w 0x224c310c6210ec1 0x113c226802d09d2 0x1882449c76108ce 0x2bb41a0462183d2)))) (q (q (w 0x351c55984ad06ee 0x113c38a88930c42 0x2343ae876108ce 0x1be443587d08c43) (w 0x70405d82748fa3 0xa8c102866704ee 0x184c2c2857513b6 0x308437c886b09ba)) (w 0x2ee28484d10dba 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14794586003383372562438),(8,1026919682631073927),(11,1026919682631073931),(13,1026919682631073939),(15,80273610948714),(18,103375185313602399407587406),(19,59485062437019639940397353020015870023),(23,12885426239),(24,381132868086438622484051445136945460723722),(28,3911160149773885464603),(29,30225912736189258144243752),(31,1572993),(32,74961887142624318423302241),(34,38689869393186286123597850),(37,13892935819),(39,12765664862997775466522),(40,9187505471138766872729),(41,136352395354240),(47,113811198795911),(52,869295341987176495),(54,68915929865478614002499726),(57,123709823844505),(61,123709823844545),(64,8486322025255373201542),(65,4462655056206179551408873255616652),(70,117659958911062),(81,8302007709655595442329),(82,131953073070126),(85,7969844721339317092505),(89,19948530528354027813552134),(93,291313611248041650687186589890744060395558),(98,121510532145365),(101,131956832059494),(102,4612208498113751007292),(103,465519862336850895076083253388),(104,1121502422772408497),(106,9150666047630171045977),(118,106115020071065),(121,123709555220633),(123,80273610948643),(126,203417369329699),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,14905419600110310195234),(133,873791246241448070),(134,873793445264703622),(135,873797843311214726),(142,107214464712872),(145,12617964804669589348377),(147,13208413748962376736809),(150,2089335797133173826439968242941962),(151,75263602219317545718259864),(152,10846928735012546469894),(155,8412544060559849742471),(156,289710916110942006585965477898),(161,819750800968704134),(162,1035927981531660455),(163,1080980472493310064),(164,75264524628581024257147055),(165,1035927981531652230),(166,74961887142613322904313953),(179,1342097980676988938),(182,118209782218815),(183,873794546454118534),(184,95669055742090),(188,63140926257732844179407102635525439554),(189,74962256289190918019350625),(193,2109625644049796111800782264066073),(194,136905372786861),(196,1067478468093370536),(198,13825351786),(201,14429716543),(209,14429921343),(227,1378131176279400466),(228,1378164161628233746),(232,6936795525814429106322),(237,517250467903357363642553964616033355006018),(257,968375087236653211),(271,123617129618052973334986786),(279,103371644007116257754800150),(282,1085468127255666827),(283,932341339932147846),(286,8855265918329080037488),(287,97867944640573),(289,12416393279),(298,9187514501980541804748),(301,9187519004480523329721),(303,1116994424628682904),(304,15827788350986566361114),(305,1117025214175764551),(307,12215124031),(309,869290946961080477),(320,1080925489730355262),(327,1026942225639629000),(333,1035946125620822150),(335,136905372786883),(341,309521584070549423609587621913),(342,123708011643056),(349,80273610948675),(356,569521334997426736627082395831),(357,15571148995),(358,297135835857889432578000699416),(374,1116998272919207993),(375,101717040807999),(376,252569994332926266641738121222),(377,7084369463005371957271),(378,12349530267),(382,183631797149770),(383,4685801187414060821794567914881218),(384,235850546364486),(385,7600743172038122463310),(386,8486466158039662133442),(388,9187559539076192723097),(392,11677450286),(396,16107143265),(398,112163810566298),(399,1121528813870137513),(400,113643749955257344492765209),(403,1117025214175764678),(410,8486475167988299972808),(412,183623744045126),(415,72542670448849852262834336),(418,13893132463),(420,32342160285473544350515263),(426,8560329705974331457736),(428,113811803005063),(430,56826525286097205461726639515913764870),(433,97318457401482),(435,8412728726838417309849),(438,14363033811),(439,75264524642109967228846280),(443,16175136971),(445,95665632747566),(448,16443400372),(449,105565330817087),(451,136905372475575),(452,1013416031648391321),(453,9187564043226314096814),(454,995394484165582994),(455,113643749955257344492838937),(457,1085468127255675049),(458,16644964481),(459,1540279456911474758),(460,1540279456911474710),(461,1540279456911376406),(462,1540278906820018198),(463,114852565058373786924490781),(464,124829228345221518832894039),(469,2028481147634597923328545819787298),(470,122408203798455938494070850),(476,12765664863547799822362),(478,9187559539074112315559),(480,963870387493060671),(484,136903627759817),(489,1855549571292708889),(492,316947410253454002462005059606),(493,1558296054712647754),(494,1558296054712647706),(495,1558296054712582170),(496,1558295504352788506),(503,1040455772025577647),(506,116010826260627),(507,15053106169082507141186),(509,118209849516192),(510,12618090910408099020822),(511,9150593952644818518076),(513,14430027922),(514,85221413273628),(516,316947410622438421332469669935),(517,106394622638975221047763031),(518,118209782341695),(519,8302012232500166361208),(520,3122240455364267479428002563906189049081307158),(521,4722776353871411855422),(524,1585337444088905816),(527,8412728729037172129949),(528,103366039650347),(531,105565331505198),(533,9150670554525783654568),(534,227),(542,16711983320),(544,24898437182),(549,24764219454),(557,1121522214183026840),(558,127008425828559),(560,931039717589282765553613455448),(561,36271648864092855810228258),(562,1621361844068098088),(564,16175128777),(566,136904701386921),(569,72846193301954303540723881),(570,1121530462063894697),(571,9150512907648506642489),(572,1117020816129196200),(573,9150666051479267508390),(574,8458081755156015649691427482067026),(584,127558852559014),(585,8855306451275415355552),(586,16174129257),(587,85769557909565),(588,1080987064260730976),(589,16108069036),(590,15906611372),(605,864776896872423488),(613,1558358729090105370),(614,1121515068766822581),(615,113258355630158),(618,7708226811946787259666526789664825),(620,12766074746088867758106),(631,1121520015226888345),(640,118761685377159),(642,1932092074401251350),(643,28455206974),(647,4722888963653842223154),(650,963876433934680150),(651,16107184225),(653,53330676473881),(654,14351864145614343323654),(655,132506721984687),(656,7017998479299053705295266750611462),(657,114853708824070248878407740),(658,282280554021248159845097685010),(659,19948973322278186973741062),(660,4722803382066447106074),(661,930969599781064652067789275161),(662,1035933475129811008),(663,911199132516133065542977069163),(664,576496490592567352),(665,3547439),(666,2596457948433337581060219975884860),(668,87971467477131),(669,3514649),(670,3547417),(671,121510330368153),(672,3547421),(673,14499591230488700059682),(674,28992077886),(675,131951798304880),(676,3187015),(677,96218006110347),(679,3350823),(680,30225064158939170161885194),(682,98967590600818),(683,131949717626959),(686,70375656841263),(688,197366498320422),(689,1117024664621359281),(690,3219763),(692,96218408771726),(693,109412029908202684592807978),(694,10738704531),(695,2842935),(696,91579931144341311065571375),(698,3547447),(699,1787984033285242946),(700,80273610948709),(706,3547457),(707,1824012830304206914),(708,247613398103490317664657686534),(709,1035908187906162790),(710,80273610948722),(711,1080944184179867760),(712,1837523629186318402),(713,702641815480746012),(714,30226318708691662163992582),(715,9187564044322335940742),(716,1121517267923648608),(719,7969961764346053386314),(720,3514703),(722,175926223028280),(723,7932924202246942711954),(725,8486321992267675230262),(727,3514711),(729,111829881547431942942285874),(730,1085497268072095913),(731,105563519238208),(734,3514715),(736,1116972981198831736),(739,9150598488137263218840),(740,3514721),(741,563003285842886718),(743,7895990143215137570841),(744,3383655),(746,3837386691974577864774),(747,106115221594272),(749,8486466149785069477952),(753,1080977170065604742),(754,3416427),(755,8412728725739107090579),(756,68915893012523413186805913),(757,23287824446),(758,15369617521),(760,136349844815992),(761,4722852930458239877162),(762,60148782410283459019259942),(763,1441214007528063023),(764,1080987069697228864),(765,932345738582671495),(766,1121528811319795872),(767,3449203),(769,8412728714191080497305),(770,1026919683100868776),(771,1117020814585495727),(774,309521584070549424159477661725),(775,105565331505215),(778,12987084357369814802520),(779,131956428587087),(781,136904768463029),(782,4612231017210392854588),(783,9187577558973267247304),(784,69823804974936539117060182),(785,1121502421832769696),(786,70373106712623),(787,4722929496601989447742),(788,28186771518),(789,131955221250102),(790,72846340947973834312057026),(791,576514084792107070),(794,684627416971264024),(812,27808651527896491276943423),(817,1117025214175731912),(831,783706608773414958),(832,819735405792378934),(834,105565331095615),(835,309521584070549424159477440537),(836,963876435814318166),(837,14020088512500852293692),(838,927821796849270862),(840,963869287847886934),(842,80273610948698),(844,1008886590141939808),(845,8486511180284925698087),(846,15100805213),(848,109412398870107956041179215),(850,38689574245281106435366974),(852,132505983885488),(854,2454431560583041301546289728946210),(855,96723215973969597569703998),(857,98967590600828),(859,24361566270),(896,8486322025807343861928),(910,103915661418535),(912,9150593950445527056446),(913,14832722075),(963,14430101639),(989,196819561537603),(990,127008962429102),(991,170978219253798),(992,2941231),(993,136355549028458),(994,14429577351),(995,9150621011629736509529),(996,70373106761788),(997,927827290380312637),(998,3449209),(999,29319845722928921511976982),(1000,41210408780411559450778716972390203454),(1001,1441222253865304111),(1002,16107815009),(1003,11806492736650255654941),(1004,38690090862204860565749816),(1005,316950433158366403936270123055),(1006,27717009470),(1007,4722911482202137542712),(1008,1286297),(1009,3481959),(1010,38689869460746876463071270),(1011,123159127793742),(1012,4464634545523806371902),(1013,13892149319),(1014,1612398074985767010),(1015,127008023109834),(1016,1040455773166362759),(1017,16106995809),(1018,381132868086438622484051539715286683033607),(1019,11142297325370740170794),(1020,869298094457921696),(1021,12282323110),(1022,1035928531287302278),(1023,1080949679992873053),(1024,28723642430),(1025,13892698183),(1026,131956428611680),(1027,113811266068646),(1028,8264843975289668640829),(1029,11437526296992653131814),(1030,113259899133976),(1031,15101075598),(1032,123709823656089),(1033,1044962122311065775),(1034,1121523864993988761),(1035,8560329688380199059630),(1036,316950433453550340663233151036),(1037,113811198836890),(1038,963850593868234838),(1039,123709487784084),(1040,819733752497750062),(1041,657604169671082030),(1042,927837191085834374),(1043,4722911475605067776056),(1044,3481935),(1045,1085473625417785504),(1046,3449143),(1047,8120705079),(1048,1049465170840576134),(1049,3383643),(1050,29319808829433625991946266),(1051,131954281717937),(1052,66524816007215),(1053,8486497688185728516296),(1054,80273610948732),(1055,864771402066083904),(1056,72539681625894415052931112),(1057,15034073212),(1058,1843357),(1059,123158188138560),(1060,3481903),(1061,132505044328590),(1062,8264798949191549976654),(1063,1008884938055467054),(1064,8855473083357954695207),(1065,16107962497),(1066,1121528813870399654),(1067,614090802156015483349516943512),(1068,3383607),(1069,4722780864068645797914),(1070,131956429291584),(1071,3449175),(1072,2596457950851484363688857282224150),(1073,13892796555),(1074,1040432130981970062),(1075,319419663222501996252283396121),(1076,136353267228750),(1077,9150548936445525671993),(1078,127005875388591),(1079,9150593984536427307062),(1080,69823878811473873018044573),(1081,3416445),(1082,9150593972441799458873),(1083,68723839320093),(1084,1747451636638908482),(1085,113811266068650),(1086,4612231017210124419128),(1087,1310867),(1088,864779098647478336),(1089,10469777501),(1090,864771402401169472),(1091,873798942822842502),(1092,10402971738),(1093,11745312907),(1094,1433739),(1095,12765628834750780792858),(1096,4722645736836559159318),(1099,1008911881861718079),(1100,13892968602),(1101,1085473625686343855),(1102,38690090731581227435180057),(1103,3416411),(1105,34760011924706101771681818),(1106,27918336062),(1108,127008023109774),(1109,869292043183980590),(1110,9187528005075795230806),(1111,16644833409),(1114,1035945575462789254),(1115,131951596937240),(1116,9150598491436738052296),(1117,35063091961364546388115530),(1118,126450683011155),(1119,4722888963654916128830),(1120,105558955417664),(1121,783712101432008750),(1122,85769021038653),(1123,38689869460746876731506730),(1124,132502896615590),(1125,968374534997622918),(1126,1008869545362612320),(1127,116560246309013),(1128,1035923583082487942),(1129,16711983288),(1130,12349530259),(1131,1085489020795371696),(1132,15033663581),(1135,16174678121),(1136,103371643597287042329468950),(1137,563003285909995582),(1138,576494840318345254),(1139,3383667),(1140,16174678125),(1141,132502963200105),(1142,132503567728809),(1143,118211392684167),(1144,113812742463623),(1145,10537353369),(1146,864792845160399020),(1147,968387730479366279),(1148,1695939),(1149,12987435639791896240216),(1150,1035927975893524519),(1151,188022327369750),(1152,41376927422658410936198717563786805270),(1153,15906472108),(1154,106394622638973022024507484),(1155,113259899002904),(1156,106394622638973022024507483),(1157,18740416487088478128259110),(1158,8412526042313250930856),(1159,62126769537071),(1160,38690238436166247341850686),(1161,2170465435547780508135207559380998),(1163,2287648496959042740262),(1164,3416435),(1165,3088755),(1166,132506990485703),(1167,284758551601733291994249576486),(1168,14020376746725965987948),(1169,98967590600794),(1170,12987084357369814777885),(1171,11806492736650255777821),(1172,113810661818503),(1173,13651153631026661179442),(1174,37783396492986988710314013),(1175,12987624833859011477601),(1176,13893189807),(1177,13208332681418425950255),(1178,13892845703),(1179,14020088509751603503133),(1180,9150593955393597546551),(1181,16107962574),(1182,11806492734451232522295),(1183,4722929486155286560797),(1184,13023977843318680387640),(1185,188030850195478),(1186,1116999922856960055),(1187,131956429406286),(1188,3481963),(1189,103915594293390),(1190,70373106761784),(1191,9150548919396652752951),(1192,38689205310399632647012426),(1193,1008911880117502104),(1194,16711950489),(1195,16107061345),(1196,11745362055),(1197,8657977441),(1198,14832787611),(1199,15101075610),(1200,123709554573376),(1201,113809252540462),(1202,14020088508102268911676),(1203,9150670557827942875336),(1204,864786796167815192),(1205,13892796551),(1206,123705863585856),(1208,1121528813466951794),(1209,8412728726839155589314),(1210,1121528812863496361),(1211,1932092624492609558),(1213,118761685901513),(1215,15101223058),(1216,1116998273120706712),(1217,131955221332032),(1218,1035947225669820618),(1219,3449191),(1220,1035928531555958918),(1221,118211392716935),(1222,15101296797),(1223,9187505493132019597506),(1225,12618090910408166268950),(1228,529902416524211926044438102163),(1230,1035929630799093894),(1231,136904298913952),(1233,106115020226720),(1235,7084274872570193076288),(1236,136904768684244),(1237,75264524642109967430238414),(1239,15101296833),(1240,16106864719),(1241,9150598488137598763160),(1243,136905573728361),(1244,106115221528736),(1246,233651523108934),(1247,109413756493959),(1249,1040449175492542598),(1251,8855306451275012636719),(1252,190770569625670),(1253,15100747923),(1254,15033983055),(1256,1085495068377686185),(1257,163424407602926079720237907974),(1258,4612122917624525439038),(1259,247615514018881117781284241414),(1260,136904298914002),(1261,11806479192865823457309),(1262,13356005721448725102666),(1263,136905372786864),(1265,132506722271453),(1266,554659401522793595301922537559),(1267,127008023134415),(1268,12765709902292852490266),(1269,319419663222502001200085721113),(1270,38689205310399632647012378),(1271,75264044855604722401665196),(1273,100067235807295),(1274,1085494518957400233),(1275,12987052816778924646425),(1276,8892366571509669814442),(1277,8597218666330316988586),(1278,1121520016770441400),(1280,1080962878159519873),(1281,13893206214),(1282,15101264025),(1284,9187559518733214253185),(1285,8657977457),(1286,13893189767),(1287,13872784779737511657576),(1288,15100756121),(1289,891425031574052344718489354278),(1291,75264524642109965819363496),(1292,616567892894588977933727752392),(1293,136904298954967),(1294,15033319503),(1295,131956429144110),(1296,130307229155533),(1297,7158129430352400441490),(1298,13208413754460270772294),(1299,846776247157735571),(1300,1121523315976634537),(1301,1040455771153162409),(1302,127008090284239),(1304,1040455772629491847),(1305,1121530463808970968),(1306,136902151168166),(1307,2028466291749516060031442428846086),(1308,1085463729074946187),(1309,123314123386405014953541657),(1310,15101264065),(1311,891425031574052344718624047174),(1312,309521583812322014981077049369),(1313,16617195862012337906097606355501375494),(1314,16443449524),(1315,12618009843415447429145),(1316,127007486042247),(1317,15101239456),(1318,819750800968704143),(1319,136905372827879),(1320,15033319537),(1321,58639838992777838612004998),(1323,16175136972),(1324,284755528844462387203567468569),(1325,123617277192009961460531234),(1326,13892698187),(1327,8264970107969032282208),(1328,127008090284233),(1329,37783101309053012338475037),(1330,95669055742095),(1331,846777346669387923),(1332,136905372664009),(1333,869298643609649198),(1334,864790096045736000),(1335,1121528813870416093),(1336,127008023134343),(1337,33853944816845430664478764),(1338,106114684551229),(1339,316947410474810426097557692478),(1340,15975704596937387261999),(1342,1035933479626129471),(1344,12953272473),(1346,123709823836361),(1349,106114684657824),(1352,106115221422141),(1353,132504104575136),(1355,14497275987),(1356,34760233285631686878838810),(1357,114852675792886373922201692),(1358,106115221553325),(1359,873798944769122367),(1363,101167351947411),(1364,131953543487662),(1365,1116998823144915064),(1370,1121502421899804825),(1371,1121523865866707160),(1372,9187564043226448634072),(1373,614087779804550414239657631808),(1374,824253850974396563),(1377,1121528813937426601),(1378,12282282131),(1379,1612416766616059942),(1380,136901480038569),(1381,864788446912536744),(1382,15101263965),(1383,1013427025824710702),(1384,1121520016703463627),(1385,75264487744119319828267208),(1386,14429085767),(1387,1044962122311327951),(1388,931005871798895127404382863416),(1389,1040427732398358591),(1390,13825220698),(1391,118761685901447),(1392,136902151168160),(1393,9187564043226314367183),(1394,1040455772629557383),(1395,11745411214),(1396,14564352146),(1397,9150666051479267893455),(1398,100067437764751),(1400,12618090910408166268998),(1401,131955220553818),(1402,869294794446086198),(1404,131953609941046),(1407,7084337946058881548351),(1409,9187455948036210548790),(1411,819733753772818478),(1412,1116992773347090489),(1413,9150404799261513031734),(1414,8412728726288393060509),(1415,74960116241692341310070841),(1416,13651153631026661310546),(1418,1085471425857708201),(1419,1085463729074946190),(1420,8486322025257252274310),(1421,1044962122311000233),(1422,15100780686),(1424,13893157039),(1425,100065961099318),(1426,316944085928837998418522996774),(1430,1040428282691272873),(1431,869298644146520118),(1433,238048428548138),(1437,1896072624640639014),(1438,864791194482761756),(1439,35063091988392191936053318),(1441,11745312903),(1443,132502963724459),(1444,8486466127797655748697),(1446,1035946125889749135),(1447,8486470663288825249975),(1449,123159127662688),(1452,127005942538415),(1453,7158124910807975280774),(1454,118211392954503),(1456,8523413684433464967302),(1457,113262583488576),(1458,9150666050929376960608),(1459,15503843463),(1460,1008906383766847551),(1461,1040455773166624934),(1462,69823804979453883109982342),(1464,108208048433037489554079782),(1471,132504104665261),(1472,103915661418662),(1477,127008760782983),(1479,1204366),(1480,106115557032050),(1483,1878064273109434418),(1484,8892204438074592379026),(1485,873797845257437327),(1488,8523413693231168536710),(1491,788221753541312575),(1493,16108003425),(1494,1080969473484251200),(1495,13825441889),(1496,13825359969),(1498,873798945037435014),(1499,13825294433),(1501,123155705282656),(1502,15100747918),(1504,1080944184179867727),(1505,9150598488137732980888),(1506,8486335539904828006570),(1508,118208708362375),(1509,100067236323391),(1510,15034073202),(1513,123708548317340),(1514,1121502421899878560),(1515,1040455770549117063),(1517,103916131229862),(1519,9187564045974489211056),(1520,1121528814205984944),(1521,136905372336297),(1522,132506721837225),(1525,1117024664621359272),(1526,131957033476281),(1527,1121523315976298665),(1530,69521389052605890301542534),(1531,9150404799260976144438),(1532,132503836164269),(1533,1040437628540108969),(1535,13577366654731688960103),(1536,1117015867252736089),(1538,13892968523),(1539,68175828475979),(1540,7896134288640320413774),(1541,824239005419749462),(1542,1008923974476578905),(1543,1008889887065841751),(1546,74962256293718159898493070),(1549,8597218683924583137414),(1550,69521130766659259036942470),(1551,1121502422503882858),(1552,963875885588070463),(1553,8892199938323725557814),(1556,13208386729564038815782),(1557,128106460790951),(1558,113260167438364),(1561,34760565381073157921366095),(1564,16175112368),(1565,1035941172315086919),(1567,69521130766646064897409158),(1568,15034073201),(1572,114852565058373786857340957),(1574,1121530463808970936),(1575,7158165463547801387146),(1576,1121523863249158325),(1577,136904768413877),(1580,828762948696924295),(1582,1116991675178483832),(1584,12618581870388051640342),(1586,117655865303126),(1587,13355924648408021327914),(1588,118209782366271),(1589,8892199939422968733862),(1591,1049442628838744233),(1592,8412584596255299461288),(1593,13651113095330339184727),(1594,309521584107469920160161439769),(1595,68917073748281861346967709),(1597,1116991675178483829),(1598,13825359985),(1599,16107815026),(1600,124806650757288),(1602,1026921332368310440),(1603,1026919682631073959),(1604,106115221545133),(1606,1116978477884440669),(1607,85770296508509),(1609,30225912776724953459679272),(1610,9150404784419448447030),(1611,1116992771535577142),(1612,1121502422705234089),(1613,9150548930945954291766),(1614,108203325485551235583762502),(1621,101167351849095),(1622,824258249020907659),(1624,284758551638698843234070356047),(1625,1085495065290563751),(1627,136904768422068),(1628,810742502202212376),(1629,15101264029),(1630,98967590600810),(1631,1026919682631098536),(1632,927840490828922958),(1633,75264524642109965081100456),(1634,1974501),(1636,1035891143395270746),(1637,1008919573410086987),(1639,8264825958693344084030),(1640,8264843986837359870045),(1641,1008905284121591904),(1642,1035926881885814886),(1643,9150620988537844391975),(1645,873799495061987466),(1646,873799495061995695),(1648,123708011397262),(1650,113646922826765969847402552),(1651,1914089222441812010),(1652,8523413693231168536719),(1653,100617260572735),(1654,824256600089125018),(1657,1121530462734844057),(1658,8892294512816187367510),(1659,15100256345),(1660,1085473625216540847),(1662,136905372541104),(1663,1121502422705283232),(1664,616558824216758743311718809686),(1665,9187505493131147100320),(1667,9187505493130475733149),(1669,1612416770911297634),(1671,864744460675186750),(1672,9150404801458388541468),(1674,136347495702621),(1675,1441222253865271343),(1676,1116989472665108589),(1678,1441222253865263145),(1680,932341341542989959),(1682,113260167438429),(1683,136905372475561),(1688,16617195862012337906097594810025304082),(1690,8523269561548874596490),(1691,1008911881324986431),(1694,1080949679992610877),(1697,1085497268139008167),(1699,1121528813870317752),(1700,2535548817784198396374167327146018),(1701,132506654736553),(1704,123159127523403),(1705,9150512902143969075257),(1706,810742502202245148),(1707,1080962878159519856),(1708,123314123386407214983512130),(1709,7114334301),(1711,1026919682966642856),(1712,108203104088588605979025455),(1714,16107815036),(1715,8855473044873370263623),(1716,9150512885652569923662),(1720,927827291655610446),(1723,963853891463290969),(1725,1085473625350676640),(1726,8486186877131357364311),(1729,114857103412291026710872124),(1732,9150666047626010173529),(1733,136904768495799),(1738,132506654875817),(1739,1085494518219399344),(1742,8855401009271242760281)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577747 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x70413a80bf1445 0x69408f8715040a 0x3ac48487528547 0x1724151824300c2) (w 0x137430986110aea 0x1a2444d82b70432 0x142426886dd0176 0x47c0d380290ec6)) (q (w 0x237c046875d034a 0x2ee046875d165a 0x6d4151c82f0df1 0x1d7436e87510176) (w 0x115c24840bb811a 0x15fc3e684dd0c27 0x308437c886b054e 0x1d7438a81b50336))) (q (q (w 0x66e28484d1011a 0x1d4c60083e90fb1 0x3b444d80f10432 0x3b628484d11346) (w 0x1f42078c0ef0c05 0x14522bfc4d11842 0x18443ee85c913ee 0x137432183f30c12)) (q (w 0x3b410c82490cce 0x142413487511136 0x1a4422b857f1346 0x5a40cd8d4b095a) (w 0x18842848c650176 0x2ee3b1808d0eba 0x5740ab8b810565 0x5a421580ed895a)))) (q (q (q (w 0x27e20cdc1b509a2 0x1d740cd8515836a 0x2ec36e82a3011a 0x17840fb8a128337) (w 0x17fc1108a5b0972 0x18a44a687c90fc6 0x1d543ad84290a0e 0x308437c87590d1e)) (q (w 0x2343af86dd007e 0x7de0cd80bb0ec6 0x2f8c4f786890565 0x14540da875702d2) (w 0x66c3b081f70547 0x66e05d808d0eba 0x7de04682a30eb9 0x13d42408c930905))) (q (q (w 0x25343e489490442 0x1be43ad84290a0e 0x1d840fb803f1842 0x1d640cd84c10992) (w 0x1b743aa87630176 0x2ee216818b0ebe 0x92c0cdcce50ec1 0x1a4434482b30432)) (q (w 0xacc632892083ef 0x7dc238815d0ec2 0x1224252876308ae 0x24ac1b4875083ef) (w 0x244c66181c50ec2 0x157409081290eb2 0x65434881d3032e 0x1c4c3aa81b70372))))) (q (q (q (q (w 0x1d7c046875d0dba 0x17fc2a28533085a 0x2ec35f83c10c52 0x10a4456819a8547) (w 0x8643a883130902 0x115c24481f7153a 0x1d8c15184ad0956 0x1d6c3af808d0eba)) (q (w 0x25243ee86190c12 0x2ec39e83c10a0e 0x1d64456844e8337 0x1d840cb855d023e) (w 0x1b742a28533105e 0x1afc1e0842d011a 0x66e0cd86f90176 0xd041828aed0921))) (q (q (w 0x1c5452b837705aa 0x2343ae84ad0336 0x21ac31286be8337 0x66c23380bb0df2) (w 0x13720fbc08d0eba 0x1d843ee8609129e 0x182450782b48547 0x1a2463287dd0546)) (q (w 0x2ec1e086dd03ee 0x119c3b0846b08ae 0x66e046875d0336 0x1d6435f855d0db9) (w 0x340205dc0bb0336 0x3ac54985fd0d12 0x142428687610ea6 0x1d7405d8763007e)))) (q (q (q (w 0xc4c2f9408d811a 0x66e4a089248177 0x24320fbc2491135 0x1362151c28d0516) (w 0xc4c1f044f59182 0x1b7c36d86e906ca 0x15fe196833c8a2b 0x357a2f9c0e904cd)) (q (w 0x56615b82b502b2 0x3261f9827f0191 0x2002301c8d70845 0x1886172861192ee) (w 0xa3a344c4c10c4d 0xd041a18307860e 0x108c18384248d1f 0xe52183c3410686))) (q (q (w 0x1d223abc425078a 0x1f463cf898513d6 0x34436686eb0922 0x54c0d8815b056a) (w 0xfc397825117aa 0xfa068c3a90eba 0x1f443ae47d99372 0x6b436688170752)) (q (w 0x1bac5f6803f0e5e 0x355c3ec82411516 0x194401f875701a2 0x1cbc4c7832d07aa) (w 0x34621184250f1e 0xfc196c24b0bad 0x3463bf839501a2 0x1d5e3bf803f01d6)))))) (q (q (q (q (q (w 0x1f4650d83c51075 0x84a435c429117d 0x1e3c6428d5703ca 0x4ec2a348938266) (w 0x19d443b87b2912b 0xd261b283489143 0x1d243b782e507e6 0x228420688990eba)) (q (w 0x19d444a87af0f4e 0x224c143828d0e0e 0x1ece3d9813d0f3e 0x5a413a820d0479) (w 0x37a11ec7b30276 0x8f464282750342 0x151c3d981330f1e 0x1ece10a823d8276))) (q (q (w 0x2a62449c24100a5 0x2b43d383130852 0x219406f87490f3e 0x73c2c7805b1a42) (w 0x1dbc1b2888d0382 0x8f43d7840d0eba 0x163a44ac23d042e 0x22340e7826d1686)) (q (w 0x225611e8895042e 0x28d4453c39500a5 0x22544a6423d847a 0x1c1c3d98219007e) (w 0x2e2c432423d847a 0x1eb41f986728f67 0x1ade35b8486912b 0x1bf4370882f0f05)))) (q (q (q (w 0x22c60c3849c915b 0xafc16184810e51 0x236e2ae83109167 0x14243d789710f69) (w 0x6e42aa48dd8a16 0x2cec3144915836e 0x25060d786049243 0xe4e0e58393034a)) (q (w 0x1d1c3a285b30e79 0x1dea4a7c73f0e96 0xb941fe48cd919a 0x25be14b802e87fb) (w 0x188631088bd0731 0x25a469b896f0b9d 0xfc4b788008b9f 0x25e66ce877e92ef))) (q (q (w 0x25f63838d3d0549 0x2d4a404c8090df9 0x39c15c49918696 0x265e47c8710932b) (w 0xaca4cdc29f0e5d 0x69c638816913de 0x2fc02f8b5a9343 0x1841a280df111a)) (q (w 0x269661584ac868b 0x7cc13380eb128d 0x66a4a3c295005e 0x140c3a784ad08ae) (w 0x19943a68d690456 0x1904075874101c6 0x6d40f9826701ce 0x66e4a38295005e))))) (q (q (q (q (w 0x1d2c04883d90e7d 0x226c0d1808d1812 0x66c6b88be318e2 0x1d0407187430a06) (w 0x99c073864101d6 0xa5401781b503e6 0x1b420cdc345128e 0x12ac23884891482)) (q (w 0x18dc5358277095a 0xbc0f982991796 0xbbc1594947852a 0x1b0c071865b128e) (w 0xa640f9826701d6 0x31d24a3c295005e 0x2f2c31b822b06f6 0x3ac36180e30cb6))) (q (q (w 0xa5401781f304ce 0x16524d6c2990da6 0x110c0fd85958fea 0x14f42e883a1088a) (w 0x249419185cd0b86 0x13ac22b83a904aa 0x140c25f84c709d2 0x165422441fb87f2)) (q (w 0xd840ff81f5091a 0x11f425c893706ca 0x14f42e888e710e6 0x24942e685c30b8a) (w 0x7d621483f90a06 0xe941718a97167d 0xec427683c108ae 0x1b040fd81f50752)))) (q (q (q (w 0x1b3c66186c90852 0x251c15881b9085a 0x1b4c4d686d1143e 0x1b1435c86c70cfa) (w 0x38c32d8bcb0c6e 0x7cc13380eb0d86 0x1af43658295005e 0x17ea0cdc19b0532)) (q (w 0x30405f867f12c6 0x1ff44b141f58d6a 0x4120fdc0df00ba 0x7fe35d81cf10c6) (w 0x11f407283e91a6d 0x1834305865b01b2 0x140c1d982330642 0x1b4c1bd802f06ca))) (q (q (w 0x2b3c07a43218d9e 0x2f84052437b9332 0x2af469b8acb0312 0x8ec00d837b01ca) (w 0x1b1c28183210da2 0x18dc63486bf0d82 0x19fc0aa889301b2 0x140c4318213042e)) (q (w 0x29240ff8ceb0d96 0x1ad435e81f503f6 0x13bc52f40a58336 0x37406c805300d2) (w 0x140c07382431796 0x90417a41f592de 0x21320fdc50300a6 0x257c1098cab039e))))))) (q (q (q (q (q (q (w 0x14c12081fb01be 0x25bc28180690a06 0x7fe57a86ea83f7 0x2be217ac2b31846) (w 0x73417a8b2f1a4e 0xc8613380eb0dc2 0x7fe5978d2703fd 0x7fc13a83630565)) (q (w 0x54133896f0642 0xd8c51341ff85de 0x5413382b305ea 0xfe440c86ec85eb) (w 0xeec17a82770de2 0x18e428181ff0dde 0x197407586e103ea 0x66c13382ef01c6))) (q (q (w 0x7fe052896f03f6 0x1b6c0ff88630d01 0x25ac0cd80a503f6 0x2940fd819b0db6) (w 0x1bb452c86dc83ff 0x1b84071865d11de 0x1b7c4b7826701d6 0x7fc0568b2301ae)) (q (w 0x7ec36d82670c72 0x2960cd80a503ea 0x1b6c44c805f1645 0x29202fc0a50336) (w 0x4ec2b4419b868a 0x7ee1bb834083eb 0x1c4405f81f516b5 0x37c0cd80a500be)))) (q (q (q (w 0x12a422b8b2483eb 0x1cfc0c38a630e92 0x19940178cc10e9e 0xa8c63881e50852) (w 0x68413a874b04ee 0x140c08f8133033e 0x1d1c10c805f0e86 0x1d1410b819b014a)) (q (w 0x73c05288d510da 0x1a3402f819b017e 0x2940cd81f500b6 0x321202fc0a5111a) (w 0x8541098c890266 0x66e19f82b8814b 0x1aca0fac4cf0e91 0xbbe62e81ff8a12))) (q (q (w 0x14a17ac8dd0f6d 0x14243a64321915e 0x115c22584a2867f 0x1dfc3c284991b16) (w 0x214c02f831100d2 0x90446980a50642 0x3ac57040698642 0xe1c034c069114e)) (q (w 0x2aaa120c321014b 0x9020ffc28503fe 0x7fc3fc424181d6 0x35ec549834585de) (w 0x29403480530482 0x1c242d986fa80d3 0x29638287030df2 0x352a120c47117c9))))) (q (q (q (q (w 0x29c329437b8366 0xf061d784188743 0x103a0c4c43b0311 0x30420243bf877e) (w 0x103e075803e880b 0x1ff2225c50d1249 0x14643e94499801e 0x131e504803e8973)) (q (w 0x1fda0b5c16b1471 0x143430a44cf8532 0x13be1a6805e89db 0x5322cac65900bd) (w 0x14643eb414d8a26 0x1466284852a8a27 0x278a295c2970321 0x33144b345c5998a))) (q (q (w 0xc1647c83048b9b 0x23ea2e8c43d156d 0x142c29a45fb8a1a 0x182e28587da8a6b) (w 0x2aea30ac15d13a1 0x14244304659807e 0x1b608e806c8d6b 0xfa08ec0770745)) (q (w 0x18461f4345868a 0x1af628589108d77 0x2062363c50d127d 0xfc4be46dd8a12) (w 0x1f6e21e8ad28faf 0x1fd2291c5090a45 0xa5c53c40038006 0xa7401f82a4852f)))) (q (q (q (w 0x131e26383948feb 0xc7a0a6c4d10299 0x7fc01f431f853e 0x80e10183fa83ff) (w 0x2b621fdc5090d11 0x2fc2d346898f86 0xe00280028b4f 0x42164c97b0591)) (q (w 0x22a23e1c24f0492 0x1a23fbcb6d1716 0x3ac19047f9869a 0x1dcc28487748643) (w 0x1a61a780688ffb 0xd1240cc3211525 0x14c40c83211af6 0x33e01e80ce80a7))) (q (q (w 0x1dfa029c053114d 0x19d2034c0690ff2 0x342190c67b0a16 0x2b840294345869e) (w 0x14a034c06901d6 0x2482029c069070e 0x1a63bd8781119a 0x352a1c3cd250c5d)) (q (w 0x113a0a1c14302a6 0x1f7a3fcc46b1a86 0x56c59647df8456 0x301c3ba48199636) (w 0x21842868d5090c3 0xa5c2a248938fce 0x1c1c11287b0914f 0xfa43a748d38dd6)))))) (q (q (q (q (q (w 0x23e644d893a91bb 0x1cfa47dc82f0f71 0x6cc4a048dd91ba 0x248617283969223) (w 0x173205ac0b501e9 0x33140784925950a 0x24fe64787b6926f 0x18b24a0cd670e91)) (q (w 0x244326462d870a 0x248649083990dce 0x33ca1fbc3f70831 0x24f43d54947848e) (w 0x223a49ec7050dd2 0x26f428349638bd6 0x25ee1728c9c92cf 0x13d601f85eb09e9))) (q (q (w 0x17ae32282230df5 0x19124bec97b0b15 0x1d4437d8773071e 0x2524240438f807e) (w 0x14c01f8296935b 0x1d444bd876a852f 0x10924bdc7730eda 0x3ac13349b597d6)) (q (w 0x9c22149b980a6 0x1974029865e804f 0x102a4ddc22b0466 0x26ec31849bd8a1a) (w 0x27060b48b169377 0xc9619283290901 0x1ba2194c50d0c4d 0x24a458c45ab8b56)))) (q (q (q (w 0x343a494c0610356 0x107c4c649c5805e 0x11962f08464939f 0x1b54017803f11b5) (w 0xb8c18048db8e06 0x1c1418984031002 0xbc01f8015110a 0x10b45b649d181be)) (q (w 0x1f1446d89d1104a 0x2b5419c48db81be 0x269c44f85a107b6 0x1c3418988a51002) (w 0x364017803f0e0a 0x236c4e8c8990dee 0x27c12d898091b7 0x5c441289e1945a))) (q (q (w 0x2b140d0899d085a 0x1bd4021810311aa 0x37c46d87c501b2 0x26244f080628deb) (w 0x29b437d89d1002a 0x73c0aa827503ca 0xa421680d911aa 0xb8c209482581be)) (q (w 0x167c57483a70827 0xfc37d8313134e 0x26763868705005e 0x37c412888501b2) (w 0x2b144ce8884904b 0x209606c80df104a 0x1bd641286f50df5 0xbc01f85db12cd))))) (q (q (q (q (w 0x209601f855c8bb7 0x1bec38283130bb5 0xba617485888bb7 0xda41b08c67006e) (w 0x10a44478339064a 0x252441483130d4a 0xc9640085bd0a0e 0x162a1b4c8250da9)) (q (w 0x3a44ac89cb111a 0x209602d858a8b13 0x223406c80dd017e 0x2d2430687a49053) (w 0x19c42c4840d0e06 0x235410c882901ca 0x29f44b786c90f42 0x298c255879e8b13))) (q (q (w 0x68413a87a5030e 0x8ec5628cd5033e 0x1c0c2c487a3048a 0x73c41480e50ce2) (w 0x1e7406f88d50432 0x29f44b786c9017e 0x1b24446858b0ed6 0x3243d2458992de)) (q (w 0xc4c1f085bf0a82 0x1dac45e879d015a 0x19c42c4805b01be 0x17c381882901ca) (w 0x25bc364840d0eb2 0x115c3f640c994fa 0x2b452e83e08b13 0x1bec1b2888512d6)))) (q (q (q (w 0x16f402983370e12 0xcdc02f831112ee 0xf8602986f9107e 0x1ac02284f30e19) (w 0xc5c4a489d30906 0x2b9438188c70a0e 0x17c384842d0966 0x1bcc01f81f3066e)) (q (w 0x1c1401086f90d06 0x57c0eb80530df6 0x292035c13b1a42 0x1ac2168ae50882) (w 0x14c01f833700be 0x2b94435870280d7 0xcdc02f8709085a 0x1ac0298705007e))) (q (q (w 0x1be437d870906ca 0x14c41f83e100a6 0x1e9413f867080d7 0x11e41858424862f) (w 0xfc02f894c87c3 0x34007806b00a6 0x1d52220c219066e 0x10bc3b3879118e6)) (q (w 0x11041ac442f886a 0x1dd443b866886b3 0x2ffc3d44435809e 0x11063d087b50f6e) (w 0x11e6029803f114d 0x357c6428239041d 0x12ce1ab89788473 0xd623f6c5af0731)))))))) (q (q (q (q (q (q (q (w 0x1eb2414c00f1316 0x164040486b8a1a 0x4ec4644081801a 0x231e1ab866a910b) (w 0x19e426086bd0ce5 0x1af4074869c8d7b 0x2b3435e469d918e 0x1a744dd887d0752)) (q (w 0x18c234ec8c70cf2 0x24ea35ec9bb0a32 0x320442a48c79436 0x293447748c9990e) (w 0x2b0a477cb6b16da 0x38c29c496788e2 0x1f5423389bc8a73 0x24ea3eac05f066e))) (q (q (w 0x191c155878308ce 0xaae02f83370faa 0x24844c5cd7d0ef5 0xaac370499d80be) (w 0x217c2e1899d0faa 0x23641ed85b91066 0xd9407580e301ce 0x1836584860c8557)) (q (w 0x18ac23386ef17ee 0xa5402f8337167a 0x1a1c368462b805e 0x1b42343c65b0c6e) (w 0x20cc23386190d16 0xfcc29a83db0d9a 0x1b2c32d88c30626 0x2e840158ae68d17)))) (q (q (q (w 0x18ac368c13d07de 0xcdc1b2842d0d16 0xbc4b7839100be 0xbc14a86ec8c57) (w 0x20ce4b786ce8fab 0x357a4cec1a316b1 0x28ac0d4886d03ba 0x2e844df87b30056)) (q (w 0xfbc4098439133a 0x10b441987b3827a 0x1f5602f83370faa 0x1ece02f83370f65) (w 0x14d41aa84690d99 0xd9419b86cb0d16 0x230c32d83f30d7e 0x25bc3ea87b3005e))) (q (q (w 0xf1c343453580be 0x167c36183a9078a 0xbc02f831309de 0x1b2c4b7865b07e6) (w 0x1f544b787b30a6a 0x18ac1aa4535885a 0x1f542168337011a 0x13bc37084690be6)) (q (w 0x14d402f834f0dd6 0x1bba315c02f052a 0x167c1d483c50c1a 0x13bc37085f30c56) (w 0xc4c59e83f30faa 0x14d401782950dd2 0x39444b453580be 0x14d4306c05f04ce))))) (q (q (q (q (w 0x1a1e21687b28c57 0x22c04783150165 0xd941ec895113da 0x34dc2e789508117) (w 0x1afc1b288450a06 0x23e02f831312de 0x64c07284ef1a6d 0x25bc36586cf011e)) (q (w 0x23e34380b911e6 0x39469b85cf0115 0x17c28180d90d9e 0x18dc33e86b90186) (w 0x25bc35f80b911e6 0x18ac04785348167 0x25bc42286c2811f 0x23c1f486870327))) (q (q (w 0x15b2047c5350c56 0x2e4445431581ca 0x14d64c6869887b3 0x8ec0d08abd190d) (w 0x23545628c011592 0x1e043bc89e5039e 0x16c34c877d0ea6 0x22e1d8808a8b9f)) (q (w 0x36407284ef0b9d 0x103402f833701be 0x173e1ec80b911e6 0x39458e856d1049) (w 0xfa404587a08c57 0x23cc326862b0ef6 0x173c3ac87250d3e 0x2e4306840d07b2)))) (q (q (q (w 0x23c02f85030186 0x30e1d889508117 0x193406180c90ef5 0x22f454f83f30626) (w 0x1d6439386710f3a 0x22c047805f0a06 0x23ac22340c3881a 0x261c08f819f09fe)) (q (w 0x1674562823d10e6 0xce42c6834f0b36 0x140c44680df00b6 0x16541b2827f00be) (w 0xb9401783f30626 0x13fa1ecc05f0186 0x16a4439834f14e6 0x34c402f8503073a))) (q (q (w 0x2664643837102e6 0x4cc0d0827503ca 0x7c03281cf158a 0x223406f8cdb00b6) (w 0x1ea41b28595061e 0x1a8c39487890f16 0x17c17283d90e56 0xfcc061840d0116)) (q (w 0x25e04b802f04fe 0xc3e0d28d0b0951 0x7b46c1811f16e1 0x9d44398bdb03ca) (w 0x33d415481cb0afa 0x25242408489061e 0x1d7c21485030fc6 0x1604154430f881a)))))) (q (q (q (q (q (w 0x30c13f8503061e 0xfcc1a7823d0626 0x17c206875b005e 0xc3e1378cec8553) (w 0x123c2a842a98552 0x174c2f28c670902 0x9d430d8457088a 0x85401a81cb023e)) (q (w 0x33743b08c4f19ea 0x8cc116823111aa 0xd3c11e82a90432 0xc4c214802f12de) (w 0x30c3aa875b00be 0x103438a830f0ebe 0x103438a8a9f0c86 0x194c1a4864e806b))) (q (q (w 0xfcc318422d80be 0x1a8451f422d845a 0x16742ef85e5130e 0xecc19c85870b36) (w 0xfb41f884291866 0xc4c17283650b2a 0x198433b823180be 0x8b404b86730cda)) (q (w 0x30c045805f05ca 0xd433340979422 0x10340458097006b 0x22c2068034812f) (w 0x1cac54f8952806b 0x2f32116c08b012e 0x8b4189859506ca 0x22c04b88d9066e)))) (q (q (q (w 0x17c061803505ca 0x85c09d8afe806b 0x23201ac03504e2 0xb4224840305ca) (w 0x16ec3f18ae7023e 0x1bb437485ab111e 0xfcc04786e700be 0x2fc056808b167a)) (q (w 0x35c01782951646 0x22ea04bc03504ce 0x167c1ad83c5192e 0x18e4118808d169a) (w 0x37c27786e10be6 0x1bb437485ab0626 0x1b8c02f8337012e 0xa5404786e70dae))) (q (q (w 0xd459e83f3005e 0x2641ce40358116 0x16e42a0885f018e 0xd9445183dd0b7e) (w 0x304655867e8117 0x109c43f80d901ba 0x25e01a896f0486 0xd6c1b28b4f0d7d)) (q (w 0x34da04cc05f066e 0x17c04b80e9069a 0x247c3654097806a 0x70408f829b0d7e) (w 0x84c10a84991956 0x17c19b80df0132 0x2664b786c9084e 0x68c35f82310d95))))) (q (q (q (q (w 0x1b1404786c90132 0x25bc04b86370d72 0x26601a8833006a 0x22a061c0351065) (w 0x80a045c05f05ca 0x30c04586bf0346 0x25c31b8099015a 0xbc32d88c307e6)) (q (w 0x23c4b786c9084e 0x1f1406f408b806a 0x1afc24c829b012f 0x25bc213805f066e) (w 0xd41f481928133 0x2641c880b30116 0x23c01a808b0172 0x3ac1a68b68806b))) (q (q (w 0x14c045c05f04ce 0x2443e7408f806a 0xabc63840b38762 0x31e071856c8187) (w 0x3ac02f83371881 0x64e01a805304ce 0x3ec07f8c670d45 0x236465882aa81ff)) (q (w 0x14c13380eb01c6 0x12b402f8313006a 0x1dfc0da877d0f02 0x14c13380eb09de) (w 0x8b601a808f0326 0x226c2568c6f0185 0x6d4116808d0346 0x23c27787790efe)))) (q (q (q (w 0xd4029826701d6 0x147c3bf422d8326 0x64c116845709de 0x14c047826701d6) (w 0x39c5494035806a 0x30c0fb890c811f 0x9a444d41939872 0x64c6ca815d13f6)) (q (w 0x23e04784ad00a6 0x30e404785e9056d 0x24243ee85c2811f 0x13043c04193806a) (w 0x24e431487cd09ba 0x181c0c986e10f06 0x115c0298035115e 0x27ba047c08f095a))) (q (q (w 0x30c380889b02d2 0x14c0478be308ce 0x2432047c4ad1872 0xae44d18a9302ba) (w 0x12b404781939872 0x1df44b18740811f 0x8b65a389fa83ef 0x8c620883750139)) (q (w 0x36406087c50b19 0xaa6075887f01ba 0x1a944478a370ced 0xbfc1f184010646) (w 0x10942118a4b0f42 0x16f419c82e505ce 0x1d2c18988010b42 0x1ccc3c987910d56))))))) (q (q (q (q (q (q (w 0xaae3d4842d0ee2 0x15c02e887f0b19 0x14c13382f50556 0x258a155c2a90ebe) (w 0xb9e3b882f5127e 0xa141c4845d1785 0x1e8453782ff8846 0xbd43c984230aba)) (q (w 0x341a187c9150dda 0x16321a4c7330f26 0xd43db4375817e 0x1542c643d98ee2) (w 0xebc225441180b6 0x1d2c1558a1c888b 0x3042c680dd126a 0xaae073887f1502))) (q (q (w 0x2a223c42d0715 0x7242b3819502c2 0x82403380230a4a 0x15d40eb845f013a) (w 0x1f7c41385330a7a 0x1d7c1d98545113a 0x1e4439886ab0552 0x1ed411586cf07b2)) (q (w 0xaac32980530dda 0x4240b0851c8017 0x21e40ca80670046 0x117c04e82090b0e) (w 0x15d41bc835103ae 0x1f7c41385330a7a 0x8ac2a2862f1122 0x1ed400587810776)))) (q (q (q (w 0xf643c887310d56 0xaac32980530dda 0x2fb4249400b8d9e 0x65c08f845308da) (w 0x184429987a105c6 0x1bb41ec85450aba 0x28f41d486cf00a6 0x1e0407582a90ebe)) (q (w 0x2e3d7800b06ae 0x2443af82a914a1 0x194c02986ed0016 0x562005c7af0556) (w 0x282c005402399fe 0xfac3b8400b8f5e 0x239423f802680cf 0x122409584a708ae))) (q (q (w 0x1edc57181db0f42 0xedc3af842d0f52 0x21cc3da8353181e 0x2294667862f130e) (w 0xf643c887310c52 0xcdc32980530dda 0x1e0403381598f02 0x1b3c155800b01d6)) (q (w 0x562033c0e30cee 0x56600586cf0556 0x1e040ac83e90f6d 0xc3c46b41598ee2) (w 0x1b3c3998423084a 0x564005806700a6 0xecc309882680cf 0x65c3da87a1023e))))) (q (q (q (q (w 0x245410c824b0aba 0x1bb439982b7056a 0xf642a2853300a6 0xecc2da862082b3) (w 0x17f427f87b50912 0xa245c887b7127e 0x1bb404883d904ee 0xaa43af815900a6)) (q (w 0x21cc314885f01d6 0x2f341ec874b114a 0xaac32986cf00ce 0xf642a2400b8016) (w 0x256c17a878080cf 0x18ba005c00b02b3 0x5861a38a3b1ab2 0x65a0e4c6030849))) (q (q (w 0xfc033853307b2 0x86410a811f0d9e 0x1c2432982230dda 0x16143848d170016) (w 0x2c01f86cf00ce 0x9fc3f086768557 0xaae155800b0e12 0xaac152858500cd)) (q (w 0x2c01f870907b2 0x2dc2a5400b8f6e 0x2de152870880cf 0xd22047c1b5011d) (w 0x2d6437642a581de 0xbd61ec894c8557 0x6d40d489a50685 0x2de0da80b6861f)))) (q (q (q (w 0x1092126c24d03e1 0x6d44ab43498d1e 0x2c1ec80b686a7 0xeee1238212816f) (w 0xd4e00583530e11 0x53222ec1b51329 0xe945ac8215005a 0x1bb428d83a088ff)) (q (w 0x13ac0f181ef0426 0x2c0d781b30aaa 0xf644ad894d0432 0x122c3d441ef8752) (w 0x1cc43d7835103b6 0x1f743db86190f22 0x76e20b83d912b6 0x12ac25f84890651))) (q (q (w 0x253410c81ef09d6 0x105c1d483d912b6 0x76e3db84d103b6 0x20bc3af847f0dd9) (w 0xea40ed87b5075e 0x256c4a682190016 0x172c3b841db87b2 0x76e1ec87b703b6)) (q (w 0x1e4c1ab81490f5d 0x1c2402983530016 0x181c256414983b6 0x5245d883570f5e) (w 0x52600581db06a6 0x86400582250555 0x1ed41e28d4683b7 0x5243c0821903b6)))))) (q (q (q (q (q (w 0x6d401f8709129a 0x76e3af800b07b2 0x158c22941ef98fe 0x22a4516819f078a) (w 0x5243c081ef05f2 0x76e0ed875f0016 0x209c10c822b0555 0x194c25687b508ae)) (q (w 0xf641d483c7078a 0x5243c0815903b6 0x1e0420e800b0ebe 0x31417041ef8292) (w 0x7bc35488d714c2 0x76c3af87330f26 0x9fc1548708818b 0x21cc4b288710cee))) (q (q (w 0x1e4c1f187a9114a 0x5243c083d90e66 0x1ebc0ac87b70ebe 0x5242cc41db818a) (w 0x7bc5758c7c83df 0x3143d7875f085a 0xdd406f40c583b6 0x4fc0d0800b111a)) (q (w 0x255432941db8016 0x1e0411282230f6a 0x272c32941ef8292 0x15142ba82090122) (w 0x47c0ed81a70822 0x2c0a4878107b2 0x7bc14e803f018a 0xaa60308ba083b7)))) (q (q (q (w 0x2c0ed81a900b6 0x76e21680c50722 0x1bb409e88070da1 0x3141c8800b03b6) (w 0x21fc20840c5885a 0x5243c080eb0352 0x76e00580c50e12 0x1d2c06c80ad05cd)) (q (w 0x15540be829110f6 0xadc4d181db026a 0x1ea400583d901d6 0x31438481490f02) (w 0x1d2c0308306818b 0x1e043c980eb069e 0x3140da87af0292 0x7bc15540c58016))) (q (q (w 0x2c1ec894d0432 0x3160628709007e 0x1ccc3c9841f092d 0x23a20edc1490f02) (w 0x2de3db84ff016e 0xa7401f83e303b6 0xa46030800a83df 0x88c3da83d50ca5)) (q (w 0x1e041ec894d105e 0xaae14e803f0292 0x15ec30c81ef083a 0xf6414e803f0fba) (w 0x26ba14ec1490f02 0x5243c0873311ae 0x2c14e8709036a 0xb9c24e841c85cf))))) (q (q (q (q (w 0x12b425589fb02fe 0x2c14e8709036a 0x7cc06281490f02 0x18641cf896c853b) (w 0x19dc3db81590fba 0x109420e8b0d07c6 0x1e041ec87330f26 0xa743d787a90292)) (q (w 0x31f4148834085cf 0xa743d78793051e 0x5243c089af05ce 0xa4415587088523) (w 0xa9433b429185ce 0x1edc0a4878104fe 0x20bc11187b50ca6 0xa761ec87c9129a))) (q (q (w 0x33f4239822d0855 0xb5c16a81b514ae 0x1e0414e8960845b 0x17bc22042a58292) (w 0x1ebc1ec82ab8fba 0x2c06281f3045a 0x1ccc148829d0e12 0x263c152422d8f26)) (q (w 0x1e0414882d5045a 0x5643c987330292 0x8b60ed87c882b3 0x1e4c1b383d30ca5) (w 0x5243c083d90e66 0x56437680530e12 0x31415587ae8523 0x5643768053007e)))) (q (q (q (w 0x314c65b429d87b2 0x17bc10c84a308ae 0x1bb4029803f0fba 0x1edc24583d902b2) (w 0x15ec3d4829d054e 0xfc1ec87af0fba 0x56437680530e12 0x1c2401f82f4853b)) (q (w 0xa960ac86ed00a6 0x2f402681cb0105 0x336c33b8213002a 0x8643e4827704fe) (w 0x263c1e683d5054a 0x2c1ec87330f26 0x1bb40298709007e 0x5243c087b702b2))) (q (q (w 0x19dc13f85228017 0x194c2e680ef0912 0x186414883d305aa 0x14c38480c507b2) (w 0xa743db81590dda 0x1ed40a487810846 0xfc1ec87dd0016 0x2e0ac86ed00a6)) (q (w 0x1f2414882d503b5 0xfc1ec87b50fba 0x56437680530e12 0xf44116404d8016) (w 0x1c2401f83d9009a 0x2c0ac86ed00a6 0x2da005c1490f02 0xfc3ee86190af6))))))))) (q (q (q (q (q (q (q (q (w 0xf640ac86ed00a6 0x1e04005841d07c6 0x11bc2e8404d8292 0x3c432983d30f6a) (w 0x7bc026827f0cee 0x1f742bd8619083a 0xfc1ec87330f26 0x56437680530e12)) (q (w 0x5243c0800b0f6e 0x1ea42978440809b 0x1edc384894d0432 0x1ebc3ee85ef0016) (w 0x14c01f80c5009a 0x2e1ec81590dda 0x13602985b70de9 0x9a041c0cf01b5))) (q (q (w 0x1fa428384c30fc6 0xe44324851108b2 0x17c4b983230752 0xf1432a864b0c7e) (w 0x5d435640278016 0x136c27d848303b2 0xdcc30486191292 0xfec45f87dd0a0e)) (q (w 0x1224260850910fa 0x18f431985cd0cae 0x193421486550646 0x2dc0138650816f) (w 0xea4326800b0852 0x17c4b983c50786 0x9e327864b0c7e 0xc4401f88a70c75)))) (q (q (q (w 0x365c576819f00a6 0xf142168aeb16d6 0x190401388a900be 0x191205bc34f004f) (w 0x113205ec657006a 0x182426d84570826 0x130428483130fba 0x2c21686570c8a)) (q (w 0x193c1e286550752 0x1942062c0bd004e 0x130406640b7816e 0xa544dc863a819f) (w 0x10a418989ac81df 0x2c32285070912 0x193c32680bd0b9a 0xf0c32a86570a12))) (q (q (w 0xf1405b80c5004e 0x1954260800a804f 0x14c2ae8638816f 0x193432b85090c6e) (w 0x6d415640c58caa 0x2a062c219018a 0x4ac0a4c3a50bea 0x137422b851f0c6e)) (q (w 0x3bc3ee8609018a 0x142401380530c72 0x2dc326864f0caa 0x24741d240c58cae) (w 0x122413f8631083e 0x192c1f184f909fa 0x195c28480270c7e 0x9c3ee8619083a))))) (q (q (q (q (w 0x142405b80c50c76 0x2de05e86570caa 0x29a441d40bd9436 0x2f605b8027017a) (w 0x9c20e837f13b1 0x15741648638818b 0xb8456889310c6e 0x10942078a69018a)) (q (w 0x193405b80bd083a 0x2de013863f0c96 0xd449680eb0c75 0x19140058ab90caa) (w 0xe9417b841f0c62 0x195c325841d084a 0x2de31f8027016e 0x18e4029840d12d1))) (q (q (w 0xfc4a680bd81de 0x18ec31f8cdb0432 0x1aba062c639111a 0x128c22b841d0ba2) (w 0x1f742c285ef0916 0x9c32b864f0a8a 0xfc05e80b70ca2 0x31606281f30c76)) (q (w 0x19441d282fb1019 0x2fc31a8027016e 0x18c516849881df 0x5661c885011816) (w 0x18c516855d0c99 0x18e431b803f001e 0x31407780df02b2 0x140431a40c5804e)))) (q (q (q (w 0x9c07780df018a 0x36c02b880c818b 0x31406080b70ca2 0x1f2413f8656818b) (w 0x18c405e863b007e 0x1a8205ec0c501ca 0x3ac05e40c58852 0x21e205ec027084a)) (q (w 0x195a077c3e507ce 0x3ac49d41598a1a 0x7be4e6871083b7 0x215a0acc1590c8d) (w 0x244375422d80a6 0xecc3b942918ca2 0xe6c1ce83650c8a 0x191c0488c60853b))) (q (q (w 0xa9e1ab8850854b 0xaae65e8c1f0bad 0x1eac20785fd1526 0xfc3d387ad0a12) (w 0x1eb2156c86b0efa 0x1cda156c2ad0a16 0xbba164c73b0a12 0x244a173c11b022a)) (q (w 0xc400181210112 0x16fc299853d032e 0x1ce437884cb0cf6 0xfc02985030f32) (w 0xe156816501f6 0xc2848a710be1 0x1734056895d05fe 0xad410c81dd04ea)))))) (q (q (q (q (q (w 0x6e417781ff03a6 0x100419983e30956 0xb9c4b984230646 0xf0c1ca8a930592) (w 0xfc1e283c7004e 0x1712001c3a902be 0xa141c483d70616 0xae2013c385007e)) (q (w 0x9c17781b90c2a 0x9e01f83951526 0x248c22b83650305 0x32e466a84290b8a) (w 0x25c42fe8c23149e 0x342044c03f00a6 0xd72068c4150a16 0x65c175855b10be))) (q (q (w 0x4ac048850310ce 0x1bc404687990f4a 0x12440c1c03f00a6 0x195c4c783230eea) (w 0x54c0ad80d10e76 0x12740448a01022a 0x59407d82b90fb2 0x14c04683a9055a)) (q (w 0xc01383d5007e 0x14c39d881681a3 0x205a0a9c03f09ca 0x62c0a9850b1336) (w 0xc01384e500a6 0x14da0a9c03f01a2 0xc84018820910b2 0x1bac328829110a2)))) (q (q (q (w 0x14c281878d0e5a 0x2a4c0444031807e 0xc8c20083330062 0xea4156816501f6) (w 0x9c1ea8053011a 0xfc06882190006 0xc452b81468063 0x34427283d1070a)) (q (w 0x60a018c003004e 0x195c3ba898f0646 0xc4285879b0e76 0xab40b280fb02a6) (w 0xc01383d50752 0x22c425784c68063 0x139401882b7050e 0xc013803f01a2))) (q (q (w 0xc01f8027065a 0xcfc3a740038846 0xe0018424804f 0x4a40e281c31225) (w 0x140c10482070242 0x1bc428586ea8063 0x1aca044c03f00a6 0xcb4068ccd30a1a)) (q (w 0x22bc01f8a930bfa 0x1cba001c00310a6 0x1e62090c73b0a16 0x214a094c78d0a16) (w 0x54e01f814781d6 0x14343d241838006 0xa7c24841c38ef6 0x47c09581c308ce))))) (q (q (q (q (w 0x1ce4286871a8523 0x14343bb42eb881e 0x7542a142f58f32 0x82c0a88a130bba) (w 0x1e940958d610852 0x2c21680310716 0x3ec0c580530a06 0x134424f82ad02c6)) (q (w 0x60c001840f05ea 0xa444574031807e 0x14c22341518306 0x75601f88af02c7) (w 0x1bc2148c28501a1 0x1bc217bc6ef0a12 0x103c17dc6e10a1a 0xa17fc03f00a6))) (q (q (w 0xc2e4578307881e 0x245a199cb4d01bd 0x140c13282b30432 0x70c09581c1007e) (w 0x62c17f842d0716 0x60c18583070006 0xa4219fc03f00a6 0xc2148c03f050e)) (q (w 0x16c42d685750fc6 0xbac3ba800b1326 0x35dc17f81590122 0xc1c18580e70722) (w 0xc6286803f0006 0x2b4104856f07b9 0xacc13a869b0432 0x23643b283650716)))) (q (q (q (w 0x2f8c005842d0522 0x38c0298503067e 0xc2c07381590122 0x60c17f8307007e) (w 0xc40c5815f0006 0xd4e28187be86a3 0x9d448980211775 0x82c11381c1038a)) (q (w 0x74c00583530412 0x6e40db815101a2 0xbac2818351055e 0x39c0ac809105ea) (w 0x60c17f8307007e 0xc40af82ad0006 0xd8424682e88063 0xf6c2408449015e))) (q (q (w 0x17944c388cd111e 0x15642ad800b113e 0x70c46c87651126 0x1f9c0a881d5032e) (w 0xbfc0b280fb0a06 0xbd4175818b055a 0x1e1400180e30cd6 0x54601f8183060e)) (q (w 0x56606b88f71775 0x13a422b85611ac1 0xac40db80d103c6 0xcfc0e2c03f0a06) (w 0x51434d815904ea 0x349c1c582910386 0xbfc0a8800b085a 0xc0c5815f055a))))))) (q (q (q (q (q (q (w 0xc404683070306 0x516185803f00a6 0x4ac19f81c50015 0xbfc18583070386) (w 0xe15680030306 0x30441e8787175d 0xc40468275017e 0x514286815f00a6)) (q (w 0x6e40014031807e 0xe0c1803f067e 0x60c1838d270521 0xa0a2c30b007e) (w 0xc1c0a2803103aa 0x1df2001c18b0306 0x1f046b0403190d6 0x14c17d4145899e))) (q (q (w 0x26dc0a24151807e 0x31340e181510016 0x22bc068824b03c6 0xc401f81b70372) (w 0x15c426741458006 0x3204177838b19aa 0x140c10c81dd1846 0x704001818b00a6)) (q (w 0x56601f81b70372 0x5140ac840f0569 0x9c44af4145807e 0x5160a28853007e) (w 0x70a0acc5031215 0x3440ac812b030a 0x214c457815104a2 0xacc10c81dd081e)))) (q (q (q (w 0x704001803f056e 0xbda0a2c265028a 0x22ba0acc03f00a6 0x60e148803f1a4e) (w 0x1124171833d1125 0xc34095855b130e 0xc40058429090e 0x70c26785590bca)) (q (w 0xfc457818b02c6 0x2762018c00302a2 0x24425b808d06b6 0x20b4241820909e2) (w 0x15642ad85e51232 0x66401f80530a06 0x1acc65c84290256 0x94c1288c1f165e))) (q (q (w 0xa1c029850312e2 0x103c15c8219050a 0x54601f80030062 0xae40a888ed03fd) (w 0xc401f840f050e 0x1e9428487a282a3 0xa1c0ff8d9502c7 0x32041c541c3807e)) (q (w 0x70c20785fd19aa 0xfc0298287050a 0x62c01881510387 0xfc20782b682a3) (w 0x33520a8c1510062 0x103c0db81b9065a 0x14c018842d0716 0x71601f81510316))))) (q (q (q (q (w 0x714095832d1845 0x14c0188151081e 0xaac01f41c5807e 0x3304633892283ab) (w 0xb8c19e803f065a 0x10a42438449061a 0x261c2ac85e512e2 0x64628181910ab6)) (q (w 0x335412581c30569 0xe2c0e281d50322 0x6e40c58053085a 0x544018840f036e) (w 0x2d820c8c003007e 0x9d41718363001a 0x223c18980ad0672 0x1eaa006c03f00a6))) (q (q (w 0x320e1c7ad0a12 0x15642af889f0b42 0xf8c4778027032a 0x140c23484230b8e) (w 0xc20781c300a6 0x10b417780310712 0x6dc0dc81ff0ffa 0x5140c5803f02a2)) (q (w 0x98c013400d8322 0x17944c38c670892 0x133c21485590ab6 0x1ff400681630256) (w 0x70c0ac80030016 0xd3c3ab40038322 0x7d4001800d8a2e 0xfc0018146804f)))) (q (q (q (w 0xc42984230063 0x28341a281f4828b 0x2fc39180c1021a 0xfc263814512be) (w 0x214c01885170242 0xc01341458006 0x9c2488304804f 0x4841ca83c5051e)) (q (w 0x56c08a819b10a6 0xc0a284930572 0x109401f80310316 0x9e018800310a6) (w 0x48401382d51a05 0x124c1ca8853022a 0xc40c58003028a 0x214c0188423007e))) (q (q (w 0x46450040038006 0xaca013c11b022a 0x9743ec403183ba 0x51601f805305de) (w 0x3ca0a3c11905cd 0x29a417040f387aa 0x92c0684151899a 0x2320acc03f04a2)) (q (w 0x56e1d483c51326 0xe520b1c1930959 0x140c00183110a3e 0x55c6354191807e) (w 0xfc0da819102ba 0x140c0018311072a 0x6d44d1814482bb 0x140c0018311072a)))))) (q (q (q (q (q (w 0x101a0a2c15d007e 0x204407886a90a7e 0x51c0da80eb028a 0xc4445783950592) (w 0x51601f85030006 0xfc0a280e71569 0x6d40798852828f 0x140c0018311028e)) (q (w 0x320a3c145007e 0x140c0018311036a 0x6d403081f5007e 0xfc28180030622) (w 0xc440da8853101e 0x3601f85030006 0x140c00181a70621 0x210428586b082bb))) (q (q (w 0xcc03e807f0462 0x263c04e83990646 0x48442981450752 0x23fc29d80270252) (w 0x8242b984250b5e 0xfc0758089023e 0x694281832110a6 0x1d44ec808d0122)) (q (w 0x16c02a810d12be 0x131c0b9826b02ba 0x22407582b90432 0x14c4298121116e) (w 0xfc28180030622 0xce0068147028a 0xcc4fc89df0289 0xc1888053001a)))) (q (q (q (w 0x9a4006c03f0a06 0xcc0a980228067 0xfc0068145004e 0x1d60b484c68067) (w 0xae415b817d13dd 0x6d461c800d028a 0x140c0018311007e 0x25d40f680d080fb)) (q (w 0x103c0ac82b309d6 0xcc0da814500fa 0xfc28180030622 0x12aa03fc00d02fa) (w 0x226c64c824b0312 0xfc01981b500fe 0x51428180030622 0x2f7c44d4033801a))) (q (q (w 0xc4401f817d02fe 0x340a285030006 0x103c15c40338066 0x1d603a8853007e) (w 0x103c0ac81830565 0x51401f807d0066 0x140c001831100ea 0x103c0114033801a)) (q (w 0x214c0138cbf050a 0xcc0da81b1035a 0xc1888145001a 0x23c2001c503007e) (w 0x2262006cd21005a 0x342e04023817e 0x1e8c40187e4801b 0xc02c833700be))))) (q (q (q (q (w 0xf6c67b8782804f 0x16bc2de89d5072e 0xd941a0830d1002 0xd0c17182f90ec2) (w 0x1640d5811f004e 0x1dcc00587ab001a 0xcdc02f80230f72 0xc3e4400d8006)) (q (w 0x1a9427988be804f 0xd428389490902 0x154a019c0030626 0x1adc01fc1670aee) (w 0x1e0a02cc0030626 0x223c4f483e3124a 0xd843b08059006e 0x1234247803306ca))) (q (q (w 0x31424087b10912 0x141c35b85bd1292 0x1dcc01a83131002 0x2c3d584290f72) (w 0x62c3ca87350f46 0xde001800d0e9a 0x1cd400082f10671 0xfc3b983130f2a)) (q (w 0x1e5439a848d0003 0x5dc40085a10316 0x252463383130902 0xfe00187730a0e) (w 0x3234146828b18b9 0x166001827709fa 0x1ec424489110955 0x1e5c06684fb00eb)))) (q (q (q (w 0x1f600187dd0c32 0x1f427b80010175 0x62c3ca873507e2 0x5cc3b988010b42) (w 0xc21f881918ba 0x2a6c03a86268003 0x1f7430c87970002 0xf1c35740018006)) (q (w 0xd341718783074a 0x33e438580030672 0x1dcc189848b0f62 0xf458e40758f72) (w 0x32341f480d30f06 0x170403a862707c6 0x40e581cd03c2 0xfc258805904ea))) (q (q (w 0x10b440c87f10f72 0x20042d0800d0e9a 0x1f7430c85450b0a 0x1dcc1b2876106c2) (w 0x60018037087e 0x1e0a01ec05b0be1 0x2b1201fc9b909de 0x73c43680370342)) (q (w 0xfc38582950dde 0xfe02d80550b82 0x1dcc05d834f1a31 0x57c3a680030f56) (w 0x166030803f033a 0x1ee423489cf1919 0xd3c1a687b10f06 0x2c3b980010d4a)))))))) (q (q (q (q (q (q (w 0x1cdc3cb8059006e 0x1d3401e803f0f56 0x1c1a000c00300c2 0xf63868705019e) (w 0xa8201fc003124d 0x6d40b140598006 0x1f6001841880eb 0x138203fc00309bd)) (q (w 0xc26d40898006 0x33600184dc813b 0x128a067c00309fd 0xc27d40d18006) (w 0x4a600184fc8243 0x22420a2c0030c5d 0xc3ee41478006 0x566001846082a7))) (q (q (w 0x18a20aec0030a89 0xc45241638006 0x5de001880082cf 0x1a920c1c0030a0d) (w 0xc53b41898006 0x64e00187e48323 0x345a0cdc003117d 0xc2ae41a78006)) (q (w 0x5e600181788387 0x34720e2c0030a51 0xc20541d58006 0x786001840883bb) (w 0x24ba0f1c0031209 0xc41341f58006 0x8c6001847c83ff 0x5ea128c0030c49)))) (q (q (q (w 0xc020417b8006 0x94e001885a8083 0x2532022c0030089 0xc3e942638006) (w 0x9c600186b684d7 0xf0205dc0030175 0xc03442918006 0xa86001838680d3)) (q (w 0x14c2155c0030a1d 0xc3ef42ad8006 0xac600183f6855f 0x7da164c0031279) (w 0xc19241f78006 0x586001816085cf 0x13520a4c0030291 0x26443bf40038006))) (q (q (w 0x15446a869885d3 0x2d406f42eb80b6 0x2a9c123805301ba 0x2af44a940b581be) (w 0x3c0298bbb02d2 0x91c122823b0036 0x2d63bc80b505d6 0xbae0078bc915cd)) (q (w 0xbbe1c180350d09 0xbc63b280350f09 0xba175c05b05d5 0x12ec447402f852a) (w 0x170c2778152852b 0xbc41ff42f583ea 0x30e458a8c7085ef 0x5a44fd42f9836a))))) (q (q (q (q (w 0x30e4029846713de 0x78c3c242fb836a 0x1c840a985c3011e 0x147c17d88d90c0e) (w 0x39c17c889b0346 0x6d403a80e301d6 0x1b7c01a86f083c7 0x78c44c893a85f3)) (q (w 0x18443f85e285ff 0xbfc67080eb00aa 0x267a0f1c1e305d6 0xd43d642ff81d6) (w 0x9840bb43078eda 0x20f4130c03507e6 0x7c4448405015a 0x30411b830b8d1a))) (q (q (w 0x78c190c0bf05d6 0xc9644f816683c7 0x164a19fc2230559 0x9844f483e30a6a) (w 0x20fa1a2c313111e 0x88c17581e30b4a 0x20fc01787e10c6a 0x8121a8c2eb03c6)) (q (w 0x15442938221024a 0x132425884b504e2 0x33c0c48129091e 0x9fc1f980b1015e) (w 0x20f41a283510b26 0x15e415d883f0316 0x16f40a986190af6 0xbc0b1882d02ee)))) (q (q (q (w 0x8dc346831303c6 0x2c175869505d6 0x9a057c2eb003e 0x1c1401780b184ee) (w 0x286430b40cf83c6 0x4963c58be308ea 0x1a24094c8df0199 0x1eb400082250982)) (q (w 0x44c1c081248443 0x20c427183a4824b 0x1d1c1a787a7095a 0x3940b0877c84e3) (w 0x193c15688c514b6 0x9c40f8824d0432 0x6741108125197e 0x182413a81d502d2))) (q (q (w 0x54c03880770af6 0x21fc01782eb0666 0x37c0f187050eda 0x1a8c39487890f16) (w 0x1eb419088990e8e 0x49626080cc80e3 0x1e9c42a8001044a 0x10b42488457069e)) (q (w 0x58630487ad0016 0x202c52284e90f55 0xe9c1d182191856 0x7040e68077040a) (w 0x58408f81a104ea 0x7cc0a98163105a 0x1c1406f801d005e 0xc8444c874703c6)))))) (w 0x2bc067800b00e2 0x1dbc1cf866880e3 0x231c18983e30df6 0x33e1d282e30672))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,136351187067000),(1,940945655644524570919362330681),(5,114),(6,1117006518786801784),(8,1026919682631073927),(11,1026919682631073931),(13,1026919682631073939),(15,80273610948714),(17,13892968595),(18,103375185313602399407587406),(19,4362584124),(23,12885418039),(24,869298094323687600),(25,37783175096033157212422223),(26,8389353535),(27,1117019163170521208),(28,3911160149773885464603),(29,30225912736189258144243752),(30,72542633271600836076093500),(31,1441220604597878813),(32,9150620989089882620001),(34,4243165518152533000218),(37,13892935819),(38,118209782005824),(39,12765664862997775466522),(40,9187505471138766872729),(41,1581239),(44,1441187619047702584),(47,639039),(51,96218006134923),(52,8486511137403972337702),(53,7896138809285666750528),(54,8412526041763293757582),(56,968370136413978679),(57,123709823844505),(58,132504104591520),(61,123709823844545),(62,193520556802136),(63,1693419988130136120),(64,1035941725963935883),(65,465519862336850895076083253387),(68,1693419987324829752),(69,106115087319103),(70,14362787926),(71,8892339555959152025691),(75,14429667463),(76,8486367060702695964735),(78,1693419988130267224),(81,8302007709655595442329),(82,13651626560119993008178),(85,7969844721339317092505),(87,968370136951111735),(88,12684107838),(89,29319845718422571830403097),(90,9187487455640946892896),(91,1085491219684065304),(93,3984978655114472964138),(94,123709487775768),(97,8412584596255232295073),(98,896306371617738378730550288463),(99,12953297043),(100,1035951622239076415),(101,131956832059494),(102,1693419988130267192),(103,4237596246340114452644440820323359961650126927),(104,202317723697256),(106,9150666047630171045977),(118,1085473624880963753),(119,14315123814493904920642),(120,1026944423119003801),(121,136904298733721),(123,80273610948643),(126,203417369329699),(127,199017712181283),(128,873790146729820294),(129,873792345753075846),(130,873796743799586950),(131,124804368777350),(132,14905419600110310195234),(133,873791246241448070),(134,873793445264703622),(135,873797843311214726),(142,118761685672083),(144,1711436585663037500),(145,12617964804669589348377),(146,13872514559911175979064),(147,13208413748962376736809),(148,13873037007704923471928),(150,2089335797133173826439968242941962),(151,75263602219317545718259864),(152,10846928735012546469894),(155,8412544060559849742471),(156,289710916110942006585965477898),(161,8892371075109162901638),(162,53332488683582),(163,279253966913945622),(164,7969961772593195761702),(165,1035927981531652230),(166,1035928528602734689),(168,616566985757439345601814208693),(169,3383358),(172,113652309244507547402813528),(173,846826250805483333048840445974),(174,3539006),(177,3440702),(179,3407934),(181,132502896615563),(182,118209782218815),(183,873794546454118534),(184,95669055742090),(187,3506238),(188,7707625169460437423101979533148226),(189,9150666050926625734753),(193,3473470),(194,136905372786861),(196,3948017612972844769342),(198,13825351786),(200,34760417753075723381891134),(201,4243233078742872473638),(205,522480785270915134),(209,14429921343),(211,175926222979119),(225,6912663599),(226,436899196801892378),(227,1378131176279400466),(228,1085491218274975904),(232,6936795525814429106322),(234,175926222970921),(237,131955221340321),(238,12987624833859279659095),(240,34760565381070958293868591),(241,14429986991),(247,15034073283),(250,1585403422101930081),(251,67707446389373749988671514),(253,132506722099342),(255,544992735422562360),(257,118209849516187),(271,123617129618052973334986786),(278,74962256122560483270328472),(279,103371644007116257754800150),(280,1032479775976032704315389599826),(282,1085468127255666827),(283,932341339932147846),(284,564555972801302889887352275097),(286,131953677688944),(287,97867944640573),(288,136905372328105),(289,12416393279),(296,4362534959),(297,414381199000584218),(298,9187514501980541804748),(301,9187519004480523329721),(303,1116994424628682904),(304,4612167953620597448730),(305,4362584120),(307,12215124031),(309,175926223011887),(320,1080925489730355262),(327,1026942225639629000),(328,1585333595798208599),(330,7018189138990618557812818802376730),(331,238056548868143),(333,1035946125620822150),(334,103372307846721725492936726),(335,136905372786883),(336,927827291655569470),(337,8412566574709897232541),(338,846818694612989590738297348151),(339,8855473083356948062247),(340,69823804974932690222571654),(341,522480784197009458),(342,35738289143864),(343,4464634531777159290905),(344,123323420671525002857349186),(349,80273610948675),(356,11807033205447031865406),(357,15571148995),(358,297135835857889432578000699416),(371,19109822912281631034617071769792004130),(372,1080987069696442447),(373,14429839495),(374,1116998272919207993),(375,12886392895),(376,15033172031),(377,7084369463005371957271),(378,136353267515489),(379,1117015863359963196),(380,12214329398),(381,9187564044323611156655),(382,183631797149770),(383,136904298913985),(384,235850546364486),(385,7600743172038122463310),(386,1035945575932575944),(387,868415),(388,9187559539076192723097),(389,927826745188499590),(391,8892262994765956898958),(392,11677450286),(394,15100780691),(395,1035913683047817277),(396,16107143265),(398,112163810566298),(399,136905372786857),(400,14429839515),(402,2842686),(403,1117025214175764678),(404,4612208495364301094974),(406,136902151151776),(409,1035946125889749146),(410,8486475167988299972808),(412,183623744045126),(415,292768064666525721),(420,8412728729037641613454),(426,8560329705974331457736),(428,117661637206151),(433,97318457401482),(436,864791190926000175),(438,14363033811),(439,75264524642109967228846280),(443,16175136971),(445,132506654728361),(448,16443400372),(452,1013416031648391321),(453,9187564043226314096814),(454,995394484165582994),(455,113648177592711585935032410),(457,72846193171336169176514726),(459,1540279456911474758),(460,1540279456911474710),(462,1540278906820018198),(469,2028481147634597923328545819787298),(470,122408203798455938494070850),(476,12765664863547799822362),(477,136901480038553),(478,9187559539074112315559),(479,1013429227600052344),(484,136903627759817),(493,1558296054712647754),(495,1558296054712582170),(496,9150634525732052992160),(503,1040455772025577647),(506,116010826260627),(509,4612231017211466842174),(510,103367400792108542871592982),(513,14430027922),(514,10402971676),(518,118209782341695),(528,103366039650347),(531,105565331505198),(533,9150670554525783654568),(534,227),(535,24832032869),(538,856701659535591111575078420506),(542,16711983320),(546,12987070844371909402653),(549,1585335794821431325),(557,1121522214183026840),(558,1085473625417834649),(561,36271648864092855810228258),(562,1837534626181881896),(564,16175128777),(566,136904701386921),(571,9150512907648506642489),(572,100609676525615),(573,9150666051479267508390),(586,16174129257),(588,126456119541907),(589,16108069036),(590,15906611372),(601,8855446079355061280857),(604,1441214007528095791),(605,864776896872423488),(613,1558358729090105370),(614,1121515068766822581),(620,12766074746088867758106),(630,1585335794821455960),(631,794687),(634,7600923297329841684506),(640,118761685377159),(642,1932092074401251350),(649,11806479219254303776797),(650,104579684274942151886290970),(652,113643639274792352479641625),(653,53330676473881),(656,7017998479299053705295266750611462),(661,1360122824748253222),(662,1035933475129811008),(665,3547439),(668,106113409335435),(675,131951798304880),(676,3187015),(679,3350823),(683,131949717626959),(690,3219763),(692,96218408771726),(693,109412029908202684592807978),(694,10738704531),(698,3547447),(700,80273610948709),(703,121509928083654),(706,3547457),(708,1612416773058781282),(709,1035908187906162790),(711,1080944184179867760),(712,1837523629186318402),(715,9187564044322335940742),(719,7969961764346053386314),(720,3514703),(722,175926223028280),(723,968374536407097499),(725,1035927977571672118),(727,3514711),(729,111829881547431942942285874),(731,105563519238208),(734,3514715),(736,1116972981198831736),(739,9150598488137263218840),(740,3514721),(741,563003285842886718),(746,3837386691974577864774),(749,1035945574924935232),(753,1080977170065604742),(754,3416427),(755,8412728725739107090579),(757,864774697379110967),(758,15369617521),(760,136349844815992),(763,1441214007528063023),(764,1080987069697228864),(765,1585380326921478232),(766,1121528811319795872),(767,3449203),(770,1026919683100868776),(773,37783101309053562094321711),(775,105565331505215),(782,4612231017210392854588),(783,9187577558973267247304),(785,1121502421832769696),(790,72846340947973834647601346),(794,684627416971264024),(812,74961887183172657987985472),(817,1117025214175731912),(832,819735405792378934),(835,127005875363903),(838,927821796849270862),(840,963869287847886934),(842,80273610948698),(844,1008886590141939808),(845,8486511180284925698087),(846,74959156763271189135605788),(854,2454431560583041301546289728946210),(857,98967590600828),(858,309521584070549423609117614102),(861,8486466158037849686150),(862,930978063257944152151251673116),(867,563003285641347101),(872,8523413693231168676015),(878,37783396492990289057349692),(896,8486322025807343861928),(910,103915661418535),(963,14430101639),(989,196819561537603),(990,127008962429102),(993,8412584594056007590023),(994,14429577351),(995,9150621011629736509529),(997,927827290380312637),(998,3449209),(1000,9187514500331140137160),(1003,11806997176648268120126),(1005,9187559539076260069576),(1009,3481959),(1013,13892149319),(1014,1932092624492707862),(1015,127008023109834),(1017,16106995809),(1018,175926223028284),(1019,8523413693780991590574),(1020,1085497268072366249),(1021,12282323110),(1023,1080949679992873053),(1026,131956428611680),(1028,8265006121920630620221),(1029,11437526296992653131814),(1031,15101075598),(1032,123709823656089),(1033,1044962122311065775),(1034,1121523864993988761),(1035,8560329688380199059630),(1037,113811198836890),(1038,963850593868234838),(1039,123709487784084),(1040,819733752497750062),(1041,657604169671082030),(1044,13893034119),(1045,1085473625417785504),(1046,3449143),(1047,8120705079),(1048,1049465170840576134),(1050,29319808829433625991946266),(1051,131954281717937),(1052,66524816007215),(1054,80273610948732),(1055,864771402066083904),(1057,15034073212),(1058,1843357),(1059,123158188138560),(1060,3481903),(1061,132505044328590),(1062,8264798949191549976654),(1063,1008884938055467054),(1064,8855473083357954695207),(1066,1121528813870399654),(1070,131956429291584),(1071,3449175),(1072,8322146379),(1073,13892796555),(1074,1040432130981970062),(1076,136353267228750),(1078,127005875388591),(1079,9150593984536427307062),(1081,3416445),(1082,9150593972441799458873),(1083,68723839320093),(1085,113811266068650),(1086,4612231017210124419128),(1087,1310867),(1088,864779098647478336),(1089,10469777501),(1090,1085468127255699591),(1091,873798942822842502),(1092,10402971738),(1094,1433739),(1095,12765628834750780792858),(1098,85769021268059),(1100,13892968602),(1101,1085473625686343855),(1103,3416411),(1104,1080949679992610878),(1108,127008023109774),(1109,869292043183980590),(1110,1117015865776586848),(1113,24294293571),(1114,1035945575462789254),(1116,9150598491436738052296),(1120,105558955417664),(1122,85769021038653),(1124,75264524642111064458494120),(1125,968374534997622918),(1126,1035951067315855456),(1127,116560246309013),(1128,1035923583082487942),(1129,9150666030035837517881),(1130,12349530259),(1132,15033663581),(1133,7932964742889455968320),(1134,113256207982670),(1136,103371643597287042329468950),(1137,563003285909995582),(1139,3383667),(1142,132503567728809),(1143,69823804979453883109982376),(1145,10537353369),(1146,864792845160399020),(1148,8265069192660607500463),(1149,136347763875895),(1150,1035927975893524519),(1152,41376927422658410936198717563786805270),(1153,15906472108),(1155,113259899002904),(1158,8412526042313250930856),(1159,62126769537071),(1164,3416435),(1165,3088755),(1167,284758551601733291994249576486),(1168,846820506821127387566534443087),(1169,98967590600794),(1172,1035941725963935914),(1173,13651153631026661179442),(1174,37783396492986988710314013),(1176,13893189807),(1177,13208332681418425950255),(1178,13892845703),(1179,1085491218274820249),(1180,9150593955393597546551),(1181,16107962574),(1184,8855473096552094556231),(1185,188030850195478),(1186,1116999922856960055),(1187,1121530462734835865),(1188,3481963),(1189,103915594293390),(1191,13651626560120932646962),(1193,1008911880117502104),(1194,16711950489),(1196,11745362055),(1199,15101075610),(1202,14020088508102268911676),(1203,136905372663977),(1205,13892796551),(1207,12885418031),(1211,28724166703),(1212,8855446079355061403737),(1213,886440030015614491292758392911),(1214,487322567697236210098364656279447784841295),(1215,15101223058),(1216,1116998273120706712),(1217,131955221332032),(1218,1035947225669820618),(1219,3449191),(1220,1035928531555958918),(1221,8486511163792654278743),(1222,15101296797),(1225,12618090910408166268950),(1227,1597518),(1228,529902416524211926044438102163),(1229,136904701403248),(1232,75264044855599774532173966),(1233,106115020226720),(1236,136904768684244),(1237,75264524642109967430238414),(1239,15101296833),(1240,16106864719),(1241,9150598488137598763160),(1242,9150666052578712027296),(1244,15101075519),(1248,132502896615566),(1249,1040449175492542598),(1250,105559626547264),(1251,8855306451275012636719),(1252,190770569625670),(1253,15100747923),(1258,4612122917624525439038),(1259,247615514018881117781284241414),(1260,136904298914002),(1261,11806479192865823457309),(1262,13356005721448725102666),(1263,136905372786864),(1267,127008023134415),(1271,75264044855604722401665196),(1273,100067235807295),(1274,1085494518957400233),(1277,8597218666330316988586),(1278,1121520016770441400),(1281,13893206214),(1282,15101264025),(1286,13893189767),(1288,15100756121),(1291,75264524642109965819363496),(1293,136904298954967),(1296,130307229155533),(1298,13208413754460270772294),(1300,1121523315976634537),(1302,127008090284239),(1304,1040455772629491847),(1305,1121530463808970968),(1310,15101264065),(1313,16617195862012337906097606355501375494),(1315,12618009843415447429145),(1321,58639838992777838612004998),(1325,123617277192009961460531234),(1330,95669055742095),(1331,846777346669387923),(1332,136905372664009),(1334,864790096045736000),(1338,106114684551229),(1344,12953272473),(1352,106115221422141),(1353,132504104575136),(1364,131953543487662),(1378,12282282131),(1379,1612416766616059942),(1387,1044962122311327951),(1389,1040427732398358591),(1390,13825220698),(1391,118761685901447),(1393,9187564043226314367183),(1395,11745411214),(1397,9150666051479267893455),(1400,12618090910408166268998),(1401,131955220553818),(1409,9187455948036210548790),(1411,819733753772818478),(1412,1116992773347090489),(1413,9150404799261513031734),(1415,74960116241692341310070841),(1416,13651153631026661310546),(1419,1085463729074946190),(1424,13893157039),(1425,100065961099318),(1433,238048428548138),(1439,35063091988392191936053318),(1441,11745312903),(1444,8486466127797655748697),(1454,118211392954503),(1456,8523413684433464967302),(1457,113262583488576),(1458,9150666050929376960608),(1459,15503843463),(1461,1040455773166624934),(1462,69823804979453883109982342),(1471,132504104665261),(1477,127008760782983),(1479,1204366),(1483,1878064273109434418),(1484,8892204438074592379026),(1485,873797845257437327),(1488,8523413693231168536710),(1491,788221753541312575),(1493,16108003425),(1494,1080969473484251200),(1498,873798945037435014),(1499,13825294433),(1501,123155705282656),(1502,15100747918),(1504,1080944184179867727),(1506,8486335539904828006570),(1513,123708548317340),(1515,1040455770549117063),(1521,136905372336297),(1526,131957033476281),(1527,1121523315976298665),(1530,69521389052605890301542534),(1532,132503836164269),(1533,1040437628540108969),(1536,1117015867252736089),(1538,13892968523),(1540,7896134288640320413774),(1542,1008923974476578905),(1546,74962256293718159898493070),(1549,8597218683924583137414),(1550,69521130766659259036942470),(1556,13208386729564038815782),(1558,113260167438364),(1564,16175112368),(1565,1035941172315086919),(1572,114852565058373786857340957),(1575,7158165463547801387146),(1576,1121523863249158325),(1580,828762948696924295),(1588,118209782366271),(1592,8412584596255299461288),(1595,68917073748281861346967709),(1597,1116991675178483829),(1603,1026919682631073959),(1604,106115221545133),(1610,9150404784419448447030),(1612,1121502422705234089),(1613,9150548930945954291766),(1622,824258249020907659),(1625,1085495065290563751),(1627,136904768422068),(1629,15101264029),(1630,98967590600810),(1631,1026919682631098536),(1632,927840490828922958),(1633,75264524642109965081100456),(1634,1974501),(1636,1035891143395270746),(1637,1008919573410086987),(1640,8264843986837359870045),(1641,1008905284121591904),(1642,1035926881885814886),(1643,9150620988537844391975),(1645,873799495061987466),(1651,1914089222441812010),(1652,8523413693231168536719),(1660,1085473625216540847),(1667,9187505493130475733149),(1672,9150404801458388541468),(1674,136347495702621),(1683,136905372475561),(1690,8523269561548874596490),(1699,1121528813870317752),(1700,2535548817784198396374167327146018),(1701,132506654736553),(1705,9150512902143969075257),(1706,810742502202245148),(1707,1080962878159519856),(1709,7114334301),(1712,108203104088588605979025455),(1714,16107815036),(1732,9150666047626010173529),(1738,132506654875817),(1739,1085494518219399344)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577747 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc37b87cb067d 0xce4067886082c3 0x2f41d282e302c2 0x24ec07480e5078a) (w 0x5dc2d081530c32 0x233401940cf805e 0x213a0b0c34d0eca 0xf1442181610bf6)) (q (w 0x20c41ad83a50752 0x170c06784670666 0x37c43f802f02a6 0x21a406640cf8016) (w 0xe920b0c6f71aa6 0x13041d4886105fa 0x54c30480cd03fe 0x1bea0f8c1770b42))) (q (q (w 0x54c304422191b6 0x411281f102c2 0xbac0c58457019e 0x2c06f8899005e) (w 0x78c19081f30442 0xe8c1b589a8819f 0x884017826282c3 0x7c60f1832103e6)) (q (w 0x17ac32385cb0cad 0x58440a83a9078a 0x86411282230002 0x7cc11080cf03e2) (w 0xc8406f81e3005e 0x1a02038c0af00e2 0x2c0c2cf40af9196 0x5861f18a1a819f)))) (q (q (q (w 0x58437083e90de1 0x62c4108313019e 0x33e36f832101be 0xab20b0c18b160d) (w 0x394584865d04fe 0x33c0b086e101d2 0xc8406f81e30daa 0x78c37886e905de)) (q (w 0x9dc15640cf90fe 0x2b1410c81a104ea 0x2354026840d039e 0x1c405780df019e) (w 0x1c6446832105d6 0x339a067cb0904c5 0x1d1c0b0c1830852 0x120a0f8c05f0e8a))) (q (q (w 0x60c4a480bb1992 0xd414c88aa8177 0x183c4f982f90566 0x8860d1807118d2) (w 0x39c44d81e7010d 0x40c177807901c6 0x10c0d0805b042e 0xdb406f80d914ca)) (q (w 0xb6c168849f0442 0x9a413789030936 0x57c24480bb04e6 0x12240af81f102fe) (w 0xea419a83a2810f 0x2ee3e8877d0b96 0x8cc06641e78eda 0x1df449b86ad017a))))) (q (q (q (q (w 0x22541f6827d04f2 0x13041fd812107d2 0x14c38281e70f56 0x1e7435187290912) (w 0x1f343b687ad0e56 0xc1c0a9861902c6 0x10741d482ae819b 0x22543be8937017a)) (q (w 0x1cac26083fb07d2 0x2f63b687ad060e 0x1ba405e80bb0f55 0x126c24e8489019a) (w 0x21c3b687ad060e 0x240c19182db05aa 0x14427540bb82fe 0xebc19487ab097e))) (q (q (w 0x2884606877d1ab6 0x2ec3ad81910752 0x240c18387ad0eda 0x57c0f8817f0876) (w 0x146043879d0912 0x37a043ccb3089d 0x1b02021c043008e 0x11e3698311006a)) (q (w 0x2e3c05dc1a11741 0x12945eb810300e2 0x10b40b8808705a2 0x10c481849b00a2) (w 0x5c2021c00b02fe 0xcbc025834100c2 0x10e021817f1206 0x342028c9490305)))) (q (q (q (w 0x358436a408788c6 0x148205ec7030e0a 0x1b82066c1770b7a 0x1bc20b8c3c5028a) (w 0x5fe1d4865d0d8e 0xf8c0b841e78dc2 0x106c15a41718752 0x9fc36a86c70dc2)) (q (w 0x21f430e821904ee 0xf8c0b886ef0de2 0x1b820b8c65d0752 0x21f43638b09078e) (w 0x1bbc17c865d0752 0x5fa0f8c6d50de2 0xf14370817f85f2 0x9363e2880e8443))) (q (q (w 0x5fc37089af03e1 0x5c611082f902e2 0x5fe4ef81b50715 0x2b44af803f0da9) (w 0x79c36f83f3008a 0x1bc40a9857b0cba 0xfe17c8171011a 0x5c607580e905d9)) (q (w 0xfc36c86e501e1 0x264c42f816281e3 0x7c64c6803e83cf 0x187410c8a9105d9) (w 0x341c37886ef10fa 0x1b9407881f107c6 0x39413383a90db2 0x32ec005803f807e)))))) (q (q (q (q (q (w 0x7c61b282aa81e3 0x1c02110cb3302b9 0x1bda134c11102d2 0xde40cd426f8bb6) (w 0xd94012427186be 0xbe42e586f0804b 0x1b7c1d4803f0dc2 0x9e61be836c807f)) (q (w 0xb4616c843906a9 0x21f216cc29905f1 0x79c3ba87730456 0x7e415542db8122) (w 0xd940f384c110fa 0x18e432286570caa 0x21b4136886483f3 0x43c4a286808557))) (q (q (w 0x4409f8b9885d7 0xb4217ec00f0026 0x4fc0d542d1886e 0x30243a0432180b6) (w 0xca611982508647 0x351c51981e91191 0x291a0f4c1b3035e 0x34543c1433386ca)) (q (w 0xaa61548c14866b 0x13c00f83130d19 0xd1605680bf1112 0x89402c4325864a) (w 0xd46282817680b3 0x28c4011888d046d 0xd3c6ab4023885a 0x256419242379982)))) (q (q (q (w 0x14c133808d111a 0xc9406f40db81b6 0x76c06d435395b6 0xd4a06dc023036a) (w 0x8c06d81a9027e 0x36e029808d111a 0x243467c80bb04e9 0xadc06b842d1a96)) (q (w 0x6d461c805b0046 0x2ec6ca8c708177 0xaa205dc1b51872 0x16c2368135085a) (w 0xa1405d8023046e 0xc413a40bb81b6 0x67c64382b701ae 0xb445d081350342))) (q (q (w 0x36c05d805b085a 0x13040f840318046 0x270a05dc8230d2a 0x2ea06bc05b0046) (w 0xc9413a81c1039a 0x36e1a7899a8177 0x40e6868d0202 0xbbc19280bb04ea)) (q (w 0x2340d0805500b6 0x36c38840bb827a 0x36c03c810081b7 0x23419284eb04f2) (w 0x7b40ef82ef03d6 0xfcc30e407983ca 0x36e38686fb0cbe 0x23641f989cb0d79))))) (q (q (q (q (w 0x77e0b187cd0c3a 0xe3a0f5c0590de1 0x18740ef88d91396 0x1f342c281eb0982) (w 0xbbc046816302ba 0x161402c868083bf 0x406d815d03be 0x9dc15182ef00f2)) (q (w 0x67c1688c870176 0x15406b8135027a 0x1e6018802300b6 0x1fd405dc03d0e15) (w 0xbbc1bd815d0b0a 0x29b458782ac81af 0x1bf206bc2ef01ae 0xea41d7863b00e6))) (q (q (w 0x56209ac87d0a32 0x87c08485e1075a 0x1f3424f81350452 0x1bcc37f868302c6) (w 0xcac247803d0982 0x130430e812107c6 0x1b54386870b0e0a 0x10fc0b38873004e)) (q (w 0x23406b81d305de 0x1f2c1898772807b 0x1454164882f086a 0x37c05680b909ea) (w 0x5742c28167113e 0x8c01e82ef011a 0x6fa01ec03100f2 0x10b45f781a910aa)))) (q (q (q (w 0x4fc446835281af 0x486074893a8213 0x4d61b789ab14d1 0x8c046810901ad) (w 0x1e603c8031007a 0x8c03c842d0da1 0xfcc1dc4079808e 0x2594439816681af)) (q (w 0xa0c01d81608213 0x1794084848b13ba 0xba01dc42902ce 0x2eaa084c6e51372) (w 0xd43cd413f998a 0x12418e41598ed2 0x1841ac83410d76 0xd9435980330e86))) (q (q (w 0x1e2c3488cd50852 0x45408d80711026 0x1da421c82dd0232 0x2622024c4370016) (w 0xcc0e0874306b2 0x1acc66a84290b66 0x58c2ff876906ca 0x45408d81190d22)) (q (w 0xf8c03941bf8016 0x31ec1d982310c96 0x2bc41d4843d0f2e 0x10e421b844d05c6) (w 0x46c08c81150d66 0x59c42f81bf06ca 0x1da40ac804902c6 0x45408d81190d22))))))) (q (q (q (q (q (q (w 0x26a2024c78b0016 0xb7c16e8797077e 0xfcc13f861d0872 0x1acc02488450cde) (w 0x46408d811514da 0x1260ac800b0ed2 0x56622d83d50879 0x46c08a882f14d9)) (q (w 0x5643cb86e50232 0x4fc3bc40498092 0x70c66a40498092 0x12402987bc82b3) (w 0x45408c818b02b2 0x12402986e50236 0x9cc0118928822b 0x42408a83111036))) (q (q (w 0x1de402480eb00a6 0x33143c785ed027e 0x1261ab869a8047 0x942084c2190421) (w 0x384033411590ea 0x46e153869a8233 0x162c00f812b0325 0x15c29c413f8d02)) (q (w 0x74e127882a837f 0x1b8437885cb0dbd 0x77e16c81f905b6 0x6a0f5c02305c1) (w 0x8c00b401b8046 0x460118010802f 0xa3a0f6c0230c09 0x8c09b41f98046)))) (q (q (q (w 0x8460118c70826f 0x32fa10fc0231a0d 0x8c2f342298046 0x8de0118c768463) (w 0x27ba036c02300d9 0x8c12a42798046 0xa0e01182a284ab 0x321a147c0231341)) (q (w 0x8c1c942a38046 0xaa601187c2854f 0xd22168c0230c59 0x8c46442d98046) (w 0x30e01180c285bb 0x54211cc0230471 0x8c17e41518046 0x8e01181e885bf))) (q (q (w 0x1d9446c893503ed 0x14c13380b91776 0x1d417441e9815a 0x7a60f4881b0e82) (w 0x6ac0af8c050909 0x2340488209023e 0x59c41685e500e2 0x14c370880502c6)) (q (w 0x1840f480e70c8e 0xc3c3be833700be 0x1d920f4c05300c2 0x7a43c2893b011e) (w 0x1dfc46c803a811f 0xa3c01881b50ef6 0x1df43bb81e31912 0x38c33587850432))))) (q (q (q (q (w 0x191c10e82271272 0x23c02986e101ce 0x1e040c5884f00be 0x334c14288f88063) (w 0xcdc04782191912 0x1c740c940318062 0x1df43a082e505e2 0x57c40281608077)) (q (w 0xcdc43d805f17c6 0x1df4236877b0076 0x32640f1808d0362 0x1b84018808f1272) (w 0xa018c00b00a6 0x186410c82b504ee 0x1dfc40281530bde 0x23c3c180310f0a))) (q (q (w 0xee01880748007 0x14c01882670006 0x334c22b8c508007 0xad40d881ad01a2) (w 0x54c2f780030572 0xec3bf880504ce 0x14c04782190062 0xc6476842a8007)) (q (w 0x45c11d81370429 0x23e0fe82628077 0x14639c805113b9 0x4de16082c31621) (w 0xa640b185ff0016 0x182410c81288363 0x239c0da82111136 0x6c426081370d72)))) (q (q (q (w 0x4a600587391b2a 0x36540f9842d142d 0x5da094c1290e6a 0x6c615f82bd0602) (w 0x78e3878129005e 0xe4403089c100f1 0x7a60c5800b03c6 0x89409b891b0111)) (q (w 0x2b8c1d484570e6a 0x7a43898a2d15ae 0x78c09486f30e72 0x23ba09bc00b085a) (w 0xebc38d41e98ff2 0x18f45198a050e6a 0x250c1cb80910752 0x22cc24481e90e26))) (q (q (w 0x66c2d785e5097e 0x4dc213897702ce 0xb0c15e800b085a 0x4a401781f30582) (w 0x1f8c0c1412983c6 0xd3438d41378892 0x4de095813683c7 0x17c01789b903c5)) (q (w 0x19841fc80b283c7 0x1c6c38987390c7a 0x26e403880e701c6 0x2ce03a81b10582) (w 0x252422184950901 0xaf40b18183130e 0xbc16182bf03d3 0x1ca409487250166)))))) (q (q (q (q (q (w 0xb0c02f81e88167 0xafc09487250e52 0xa6409b40b38166 0x4a439280b30d72) (w 0x66a059c2c3057a 0x4a616082c30982 0xb0c15f80510e51 0x1460f180b30e5a)) (q (w 0x1c3c03084790d71 0x14c379834d00be 0x14436b80b901be 0x4de5cb81668167) (w 0x4da059c0b30e35 0x4de00582c10586 0x78e38d84ef0382 0x1bcc156827f0e71))) (q (q (w 0x86402886d700a6 0x198427781e30426 0x1c6c02886d70166 0xb0415e83508167) (w 0x1cd4094873883c7 0x14c14b86f28253 0xce42d180510dae 0x1bca0f4c2bf057a)) (q (w 0x14436b805304a2 0x1cd44a3863c83fb 0xe5c0fe84d70136 0x5dc0cd85af097e) (w 0xb0416182bd03c6 0x14c4b780b30016 0x98a04dc0510dae 0xf1c39a863d0466)))) (q (q (q (w 0x26c3898a2d078a 0x2cc37981e90e1e 0x14436b805312de 0x1224459409b8d72) (w 0xf1427341e3894e 0x78c3968a250e6a 0x12fc4c387bb08ae 0x59c0cd81630bca)) (q (w 0x2cc16082c3057a 0x1c94005805312de 0x14436b86b90136 0x115c273873483c7) (w 0xe5c3dd83a909a6 0x58c2d784bf130e 0xb0c15e81770336 0x1b5c029896f0582))) (q (q (w 0x26c392800b00a2 0x26e0f187130d72 0x71e2a68565038d 0x11243dd814f0262) (w 0x66c0b181d7130e 0x1416182bd026e 0x62c02882c10012 0xaea09bc00b0136)) (q (w 0x3a44e58959111a 0x71a059c0b30136 0x12f40a78131098a 0x246422487bb096e) (w 0xe5c2d685a90fc6 0x1c4c059863d0766 0xaf43928137081a 0xb0400480050586))))) (q (q (q (q (w 0x26c0c580510dae 0x26a004c00b0e6a 0x2ce02886d70d0e 0x2405981290015) (w 0x1eec0a781308013 0x1416182bd0892 0x1604d818b00a2 0x53c2a784a108c9)) (q (w 0x252422480051166 0x2cfc25b86010fc6 0x2c16082c3057a 0x12f40a78138800b) (w 0x11243dd88b3090e 0x16a43f189491232 0xb0c15f82bd0b5a 0x2c16080070e3e))) (q (q (w 0x1e394809b0316 0xea427384570ba9 0x1425f8007072e 0x2cc20687250e26) (w 0xb0c15f82bd0362 0x1b5c268809b0582 0x16387800900a2 0x17941ed84f31165)) (q (w 0xafc0b3819b113e 0xcdc02f82c10586 0x1400587390e2e 0x1e27a86f8800b) (w 0x8a2004c223034d 0x172c18c405182fa 0x234c156409b8966 0x25bc0a9857b0972)))) (q (q (q (w 0x4a623b82628167 0x3b2098c24308b9 0xf400540ed836a 0x1c40c5825f0062) (w 0xc417d84ac8063 0x99c07680c31136 0x22c02981b50262 0x76c133403180a6)) (q (w 0xc4029805f066e 0xc44b780468063 0x11a061c6870117 0x169c04c40ed80e2) (w 0xe440b68071042a 0x1c6204cc0c30062 0x2c00f891f06ca 0x1c54393811f0382))) (q (q (w 0x336c10a82130026 0x264061805f111a 0x272204cc08b11aa 0x222400f83450626) (w 0xb9405f80c1066e 0x16c57340c380be 0x22c00580c30276 0xc4c41a877a8187)) (q (w 0x1e743b586710192 0x2b402f805b0556 0x162a098c0310172 0x17c19b81070da2) (w 0x2fc06080990346 0xaac064898a826f 0x22c09b805b0262 0x30c04c82430062)))))))) (q (q (q (q (q (q (q (w 0x1d4401a87628187 0x2640d180c30263 0x4c209bcb430187 0x1a52098c0990346) (w 0x11640444035806a 0x25bc01a88228113 0x6ac02a8ac50062 0xd63fd808b026e)) (q (w 0xce418984ab1361 0x10a422485d90b42 0x254c0c380c905ca 0x79414183070546) (w 0x2e9c0d0819f04ea 0xc402f8137027a 0x55408f81310486 0x26401a800b041a))) (q (q (w 0xbc17c808b0186 0x275c19c402f8062 0xd607081dc8063 0x169202fc02f04c5) (w 0x262c3ac408b805e 0x30e0e1879e8133 0xe72058c02f0161 0x32601781930402)) (q (w 0x4c601782210621 0x36209bc02f067d 0x88c13141218242 0x9a09cc02f0e0e) (w 0xbc0a94027805e 0x48644c8120829f 0xeaa0aac14f0b85 0x75403e821b04f6)))) (q (q (q (w 0x15ec2e181a70fea 0x14188878d0d4e 0x1dfc3ff814f005e 0x36407080e90cea) (w 0x1d743758a810e0e 0x3c0318b8e82cf 0x4840b3416d802a 0x5f6090816c82cf)) (q (w 0x1bac1888a2d0185 0x23cc3ff40c3805e 0x69c2c185c900fa 0xf1c1e5877f11a6) (w 0xc440be80c30752 0x2a0438381670242 0x27c46a40c3805e 0x28b4184817a813f))) (q (q (w 0x27e3bf800f013e 0x740078bb50775 0x3540a24121802a 0x484017877f0ffe) (w 0x284447980d9013e 0x27e508893b0186 0x27a022c02f0089 0x1f204fc00f0a8e)) (q (w 0x864128407d8ffe 0x356038816c8187 0x1e7c42881490f4d 0x31c03e83a9145a) (w 0x54c2e180d50272 0x1dfc04f865103e6 0x35601780710622 0x14cc13b84210331))))) (q (q (q (q (w 0x486017815d055a 0x2b140268219023e 0x35437581cf11aa 0x2fc00780710622) (w 0xa043bf40d5805e 0xbc04f80d512f2 0x35601788a0813f 0x2fc06a895f0e0d)) (q (w 0x27e04f8845013e 0x4e621282370845 0x63a0a4c02f032d 0xbc0ca4153805e) (w 0x5b601787f482cf 0x8120bdc02f040d 0xbc105417d805e 0x63e0178876830f))) (q (q (w 0x27520a2c02f0289 0xbc4ed4195805e 0x666017887c832f 0x51a0cfc02f0b95) (w 0xbc4964147805e 0x576017815c8347 0x5da0b1c02f02c5 0xbc0c14177805e)) (q (w 0x62601781888307 0x6420d8c0050b21 0xbc4804191805e 0x4b6002812c838f) (w 0x66a0c9c02f0325 0xbc30e419b805e 0x75601788e2839f 0x7120bcc00502f1)))) (q (q (q (w 0xbc0ff41c5805e 0x76e017825283af 0x1a20eec0050599 0xbc1504069805e) (w 0x79601787d683c7 0xaba0f4c02f0559 0x1415841f3805e 0x7fe01782c883fb)) (q (w 0xb9a0fbc02f03ed 0x1a72100c02f000a 0x146a44205805e 0x1600280ee840f) (w 0x4fa06dc02f01b5 0xbc06740ef805e 0x4fe0178220819f 0xd4202cc02f00b1))) (q (q (w 0xbc0f34209805e 0x33601780cc83cf 0x2ea0b0c02f02c1 0xbc16d40bb805e) (w 0x83601782708417 0x1a047c02f011d 0xbc04d4007805e 0x4a601781288137)) (q (w 0x11a017c02f03e1 0x50c0a541f196ba 0x52e15287528287 0x20a01ec0710079) (w 0x8640454083802a 0x86e08f81488117 0x60a10ec1c30ef5 0x7a2110cc290fc6)))))) (q (q (q (q (q (w 0x12d43f6422784ee 0x2440f9814702ee 0x12d40bd41478456 0x277a03fc22500fe) (w 0x21240a440238046 0xa5c0ae417b8306 0x8de10c805e83e7 0x8ce32b82330f71)) (q (w 0x8ae3a6822b0c81 0x41c16283ef0261 0xa8a098c10302be 0xb2c22a816902ae) (w 0x1e20abc2c516c2 0x2d8408b818b00e2 0xb14083800b02ae 0x40a038c1310206))) (q (q (w 0x47c0c94131932e 0xb94180817682af 0x7c2b5800a8327 0x60c4a4869502be) (w 0x1c6038858b0262 0xf82121c3e9039d 0xb440fc81b90fde 0x108c0e483c3078a)) (q (w 0xcdc4cb81b9884a 0x19ec10286748393 0x8162c2815c83f3 0x51204ec4c10139) (w 0x2fe465e42539ab6 0x39c0e989a3056e 0x92405582b484bf 0x74c12f81b7197a)))) (q (q (q (w 0x1fcc12983a901ce 0x6de02184aa8157 0xd6c0ed80390329 0x67c1d483b70746) (w 0x1e243b687ad1ab6 0xe619b80ab0c9e 0x2ac01c8c0d04a5 0xd5201ccbb7082a)) (q (w 0x6bc02340ab88d2 0x5a60b4804683a7 0x1dca124c885008d 0x64437342539326) (w 0xe6212fc6db0dbe 0x1f34416885f00fe 0x942a4800480ff 0x160bb81450b5e))) (q (q (w 0x217c0f388e10e7d 0x9612f81630122 0x11a12fcb17008d 0x1fc12942418482) (w 0x6bc134407f90be 0xce1b28032835f 0x54a0b6c27f02d9 0x1d320a9c0fb01f2)) (q (w 0x2daa129c34b0522 0x15fc50142638202 0x9a61ab887484cf 0x1ec2138c3ef008d) (w 0x7f2129c29104a6 0x6c61a381b1076a 0x195a07cc0f90a55 0x7dc3b241998332))))) (q (q (q (q (w 0x67c1da817883ef 0x5e60a7861907d2 0x7f642586630681 0x9ee3d183fd0ee5) (w 0x277c01188f51a8d 0x2bca011c1851356 0xc023428189da 0x34e19880d28007)) (q (w 0x1d32083c10704c5 0x10b40bf42638606 0xe43be417f80a6 0xe8c1c0861e8073) (w 0x222141c2d7099a 0x1d143a6822b04c6 0x226c02340898e92 0xb6419d89848457))) (q (q (w 0x724212842304ce 0x5e626081788393 0xcd41d782810aad 0x27a129c25311ba) (w 0x2f1415c426786ae 0xada140c053036a 0x6d414089a300a2 0x1d3446e829080a3)) (q (w 0x1f61ab807c8503 0xa3e1d48a2d0f8d 0x52214bc931008d 0x1dd214cc6710256) (w 0xc8a150c6570666 0x19e20f1c1e3069a 0x61416e42a58d7a 0x51e1d98146830b)))) (q (q (q (w 0x11a155c0ad0089 0x4ec02341338266 0x16e02d80468277 0x11a031c18b00c5) (w 0x6a402341a5834a 0x6ce0d980468353 0x6ea0dac1b5008d 0x6ac02341bb8316)) (q (w 0x4f609e80468357 0x11a02ac055008d 0x18402341a18342 0x6760ce804680c3) (w 0x6f20d6c1ad008d 0x62c46841bd8316 0xabe0c588f4855b 0x2622158c94b008d))) (q (q (w 0x2c8402342b58316 0xaee0c58b608573 0x11a15ec18b16d9 0x15a402342bf92b2) (w 0xb0e44c80468583 0x165a164cc4f008d 0x316402342cb8316 0xb465cd8046859b)) (q (w 0x11a16bc865008d 0x1aec02342118422 0xb6e0c58cc285b3 0x126216ec18b1551) (w 0x8d402342e18316 0xb9e4468046846b 0x11a174c18b0715 0x1b402342ef93f6))))))) (q (q (q (q (q (q (w 0x9e613c804680db 0x11a0b5c16b008d 0x1c0402342f190f6 0xbee0c5881685f3) (w 0x11a17ec18b06c5 0x62c3fb42a7854e 0xc0e5a180468603 0x11a0a1c18b0285)) (q (w 0x20402343079252 0x19e03380468103 0x11a0c5c18b0459 0x40234037806e) (w 0x3600680468003 0x11a0b7c16f008d 0x6bc02341198232 0x8b616f8046835f))) (q (q (w 0x11a16fc321008d 0xf402340b5816a 0x1d603a8046807b 0x11a11ec23d008d) (w 0x144023430997f6 0x11e311804680a3 0x195a112c22503d1 0x39410f430f92aa)) (q (w 0xc460e187a4843f 0x1bec002c3af0009 0x20f218cc70b0dfa 0x38408c82bf0ada) (w 0xc76111864c8233 0x1bdc37d80c50e09 0xc86381870d0e0e 0x21e245827d010d)))) (q (q (q (w 0x6de12081b705f1 0xd041718ac706ed 0xec44e2427d8686 0x9c05d42f98c76) (w 0xc8e60e83428177 0x21a0bdc11f02f5 0x96c1fa408783b2 0x8ba12dc9e7085a)) (q (w 0x2382117c73f04c6 0x8bc172827b1692 0xafc443422f853a 0x19e072831500ce) (w 0x1a62131ca690fa1 0xd940c4427b829a 0x5ac11a8016853b 0xc561a58874846b))) (q (q (w 0x5863bd880502c1 0x1df206ac0d50e0d 0x111432e416182c2 0xd62192c6ef0de2) (w 0x4cc10a41f183e2 0x325425b4133848a 0x1702122c5ab0de2 0x25ec3b7427b84f6)) (q (w 0xbbc256432b8e7e 0x9e4108822a85df 0x296a108c1b517c6 0x16421481b1024e) (w 0x1d9c3b5876d0eea 0x1b7c39f87730d26 0x53c2e1815d0b0a 0x3202cc1830fc6))))) (q (q (q (q (w 0x55a006c1f1029a 0x9b41a1821705c6 0x10400087a30f56 0x360f8800d029a) (w 0x684114823b0429 0xd0a093c13302d2 0x53621481fb0b12 0xb0a0abc3eb0089)) (q (w 0xae4191802d0582 0xb607680610102 0x20603a80e703e9 0x1eb202cc0590df5) (w 0xa820bcc7ab02f2 0x6240ca88d90232 0xd9412281790626 0x94c24f808100b2))) (q (q (w 0x170c42f808d0502 0x58c2ff842f029e 0xd94064408181da 0x1df43a082e50b66) (w 0x204370877b0eca 0xb40b1885f0bfe 0x372040c0ed011a 0x20400540c980c2)) (q (w 0x4661f5888e8103 0x101444482610d19 0x6c605f80c1015a 0xb0a006c00d0015) (w 0x360f8800d1776 0x199a114c3030081 0x1d6c3a8873d0232 0x1cfc0ab86648233)))) (q (q (q (w 0x3d40d9823882af 0x8f412481ab0352 0x16f408c81570696 0x4ec15f800b02ee) (w 0x30405f827b00b6 0x3b411480ad0172 0x66a0d4c00d00a6 0xd940c8844309a6)) (q (w 0x60c00584290fc6 0x1dec17287650efa 0x1e0c0c8c7410ea6 0x3b400681a90337) (w 0xec4012400d8102 0x30b40c7826e8103 0x210c48380e701c2 0x234161808101b2))) (q (q (w 0xc1a0d4c00b01da 0x55a114c1a904e6 0x2b40468157869a 0x3b411481a90172) (w 0x83401841a98016 0x6242d080950126 0x1df40bb88cd0412 0x1a5c3bb86e106ca)) (q (w 0x1dec3a082e50eca 0x2340d4802d0016 0xb9c5da403181da 0x25609380de8127) (w 0x1be2093c8d50591 0x86412381e905f2 0x2ed413a8277024e 0x6a604a805301da)))))) (q (q (q (q (q (w 0xc0c0d480b50d31 0x36006803105ce 0x2d6076882905b1 0x3b405a805f000d) (w 0x86406080ad00a6 0xc400680c1024e 0xc61428388801b 0x3c432e816d0de1)) (q (w 0x5b610280f18daa 0x7a0d4c28703a1 0x257c15f81b1017e 0x28f41d48af11876) (w 0x3ac17380c90656 0x1f8c0bb85af011a 0x7e20d8c0ed0306 0x5c41908d65032e))) (q (q (w 0x1614016842501ca 0x6c40c1894902ba 0x248404441b1801a 0x7c4be868c8113) (w 0x272c15f8001040b 0xb9c04480e9177a 0xea401f8af11282 0x1f8c19583650362)) (q (w 0x53c0c185af0c12 0xb4046800d02ee 0x33c179408981da 0x109407580e9045e) (w 0xb40bb85af011a 0xafc17541b181da 0x33c02f8b0f01d2 0xbbc0d981b5000e)))) (q (q (q (w 0x2b406080bf04e6 0x6ce07681af005a 0x407481710331 0xea401280df01b2) (w 0xb404481b30362 0x226076808d001a 0x2a0b8c05b0bc5 0x5c406f40898112)) (q (w 0x26c20b8c2c305ce 0x9c18b87cb018a 0x27c0c68d65108a 0x25244af832102e2) (w 0x2c00682c30306 0x5bc14981d082e3 0x87c06f805b05a2 0x6bc0448211001a))) (q (q (w 0x4dc320418d82e2 0x8fc01341378f96 0x6dc00d819d039a 0x37c13781af0482) (w 0x5c40d78211031a 0x6e04480ed0586 0x355c66080c50d65 0x3164918cd5197a)) (q (w 0x31414381ad056d 0x3240c189490016 0x3ac196804700a2 0x2222023c089001a) (w 0xafc1f18051808a 0x2b41ea80e900e6 0x13c189889480e7 0x17ac0cb40c5808a))))) (q (q (q (q (w 0x314064c7750cd2 0x16140bb85bd026e 0x1c039813782ba 0x2b4006808d0a2a) (w 0x5dc2de80470172 0x3b4044801b005a 0x197c130870c8037 0xb638286f70df6)) (q (w 0x2ea00dc01b0015 0x2c029827504ee 0x1ce09d8100808f 0x83a044c3bd0429) (w 0x684562408b8116 0x6c181816f01be 0x4ec023801a8277 0x11e00d83030126))) (q (q (w 0x7c410c805f0059 0x14c136816f059a 0x11c05f80b9015a 0x30405a416f8036) (w 0x17c4102881c816b 0x6aa0b8c0bf0182 0x1f8c05a817100b6 0x2c11e80ed0306)) (q (w 0x30405f807302de 0x36a023c01b008e 0x9d413b80670162 0x3401b800b00a6) (w 0x2ed2006c01b0276 0xc0c00681cb046a 0x22a006c0470036 0x30405f807304da)))) (q (q (q (w 0x161402980ad000e 0x3407680b502ba 0xa9c10b40378036 0x30405f8073006e) (w 0x3600d8047001a 0xbc4158883700d9 0x864093403780c2 0xdc19081e905ce)) (q (w 0x254029827504ee 0x2c0c189490266 0x6a01bc01b001a 0x306c1bb40478126) (w 0x16e0768061052e 0x49c10c81e904dd 0x9d413b80ed00a6 0x254023803700b6))) (q (q (w 0xb9c006801b0606 0x1c11b8126801b 0x3405680c1016a 0x3600d805301da) (w 0x6e146828b0545 0x1b5437881a30dbd 0x1b841fc86dc806f 0x1bbc378865d10de)) (q (w 0x1bf412186fa808f 0x2fe202dc2250e1a 0x2304495406783a6 0x35c37d406d8e1a) (w 0x92c15940738e1a 0x3418f81848117 0x25607180d88127 0x5a405ac03d0015))))))))) (q (q (q (q (q (q (q (q (w 0x39c12e4127801a 0xa1c15982b70267 0xc240058079035a 0x4ee076800d024e) (w 0x4ec0b7c1170169 0x211449d413b801a 0x202417b41718586 0x5dc2e482530f0a)) (q (w 0x3b41618171011a 0x40be8036830b 0x7044e580df05da 0x2ec13b827503a2) (w 0x58c416847b023e 0x7e40888185085a 0x3b403c813b02e2 0x5bc005800d024e))) (q (q (w 0xb7c0864037801a 0x2fc060800d02d2 0x3401b80b50177 0x2a040f18002806f) (w 0x2ec161809512be 0xe00680ed00f2 0x95c4cc83cd13f9 0xac402a810d1396)) (q (w 0xb0c49d884504ca 0x2ec001803705be 0x1e408b811102d2 0x61a02ac00d01da) (w 0xc3a05ac6d505e6 0x32411180ff010e 0x23143e580f100be 0x27c4e580b5004e)))) (q (q (q (w 0x15413a81d10382 0x2524416893b108a 0x58c08f857b0bde 0x10b45d0814f0306) (w 0x23401b84d1087e 0x5a405d82c305be 0x3b403c8003022e 0x2dfa001c00b001a)) (q (w 0x24c08880750266 0x11a01bc003022e 0x11e13b828d00b6 0x1b4017880b0dbd) (w 0x130402382750382 0x17fc0ae85751086 0x36a017c08d02c6 0x11e13b828d03d2))) (q (q (w 0x5f422b8c9b03ad 0x11c13a81c106aa 0xbc23489cb05da 0xb0c216815d0aea) (w 0x69408f825f0002 0x3b403c816903a6 0x24c116810d006e 0x45c088816b0176)) (q (w 0xc076800d00f2 0x10b467440018016 0x1e40b482d700c2 0x34000813d01da) (w 0x31246aa40018016 0xe65e86b31246 0x22a006c3690e05 0x1a0a017c28505ba))))) (q (q (q (q (w 0x52201bc0fb01f2 0x88c1284047811e 0x117c103829080ab 0x17dc48780d1010e) (w 0x5742c281770b92 0x16e245814f0bde 0x17c48785ef010d 0x3443c64061829e)) (q (w 0x32da036c4310866 0x85416582ad0226 0x1c2c04e870c80eb 0x14c32c86fc80f3) (w 0x1dcc1558040810f 0x22e3b08783066a 0x1df2047c27f0c15 0x15c083409383c2))) (q (q (w 0x16c65e409d9152 0x43c085810d01ee 0x163c34c883f107a 0x23443180010af2) (w 0x16e49d843f013a 0x1df204ec847013d 0x274133878500c2 0x27c0ae8533006e)) (q (w 0x10fc268800100b6 0x18c202dc93b12d6 0x88c32b86510a26 0x4c45294061834e) (w 0x9c13b8863013b 0x2d649d833710ba 0x57429980490291 0x2d402d8001013e)))) (q (q (q (w 0x772024c93b12d6 0x1140a283610a36 0x15e466881db038a 0x2eec59188890b6e) (w 0x2fc05c80c1015a 0x1bec25d804480b7 0x9fc334409f8dfa 0x27c022890f0eea)) (q (w 0x1e1c04688d901aa 0x16c05c80ad1276 0x12600084d10092 0x218c465825b05c1) (w 0x202dc8290002 0x12442e80b583e6 0x2ee022881c8093 0x346094831500bd))) (q (q (w 0x27402f826710e9 0x2174059827710c6 0x24ec19b80490002 0x332059c93b12d6) (w 0x163c3b787ff0042 0x344094806d0efe 0xdc0a785ef0bf2 0x16da01bc15d0a66)) (q (w 0x1b62f88b231072 0x33604f87870119 0x17a068c26900bd 0x1b406680d111a6) (w 0x30405c80bf006e 0x12400080b3015a 0x10fc1a58318806f 0x1c1c04386fd0df2)))))) (q (q (q (q (q (w 0xdc024804d0dfe 0x24ea024c037016a 0x24ea024c04912d6 0x30405f88871052) (w 0x71a01bc0370092 0x14b405e812b08ae 0x2024c6d50e06 0x10b414d808785d2)) (q (w 0x63c61640b3806e 0x2d44798906816b 0x33613788430102 0x3462168023011a) (w 0x1d9446680330ef9 0x8c42180d10e82 0xdc059808d085a 0x5403180de8067))) (q (q (w 0x1b84049877a8167 0x2cc01940938e82 0x62438240338002 0x2d41ad86f70df6) (w 0x5141d488430746 0xcc17a88f311b2 0x2e82068c033115a 0x7843d240d58286)) (q (w 0x5e41898245032a 0x172402c828106ca 0x1660b185ff02ee 0x35402c81150df9) (w 0x10b4068808d085e 0x127c00081630bfe 0x77a019c033006e 0x36202cc08d1802)))) (q (q (q (w 0x23402c8035806a 0xdc04380cc80b3 0xcc04b808d085a 0x3340aa8058819b) (w 0x1660198001012e 0x7843bd8b8b01bd 0x10b43be8097011a 0xcc02c87410dc2)) (q (w 0xd40fa40338002 0x1660f9804c806b 0x292066c0330002 0x17fc15a81c104a2) (w 0x4d403a821902c6 0xcc216800100eb 0x2e82052c0cd006e 0x64404540d18436))) (q (q (w 0x10b406840418082 0x294020815d0a66 0x1060198001019a 0x4d410a823704dd) (w 0x2364100408b885a 0x23cc39e87510eb2 0x17240fa8035176e 0x574299815302ee)) (q (w 0x66c0b185ff085e 0xa4201808b1716 0x10400780df0056 0xdc0008033085a) (w 0x3bc17184028067 0xfc0cf8310806b 0x23f413a811d0752 0x4fc0a4827702be))))) (q (q (q (q (w 0x1060ae8533004e 0x34020869b0291 0xaf40ae8533006a 0xcc0008863085a) (w 0x6ec0c082748083 0x11c4045c4ab05fa 0x280c1828377065e 0x95453440a5916a)) (q (w 0x34605280cd85aa 0x2c604e80b1107d 0x280c132806f01a5 0x22d41828bf5014a) (w 0x21c00080f5019a 0x4b2052c037085a 0x764462831702ca 0x9c09f814902e6))) (q (q (w 0xddc23881ed00be 0x3340688305039a 0x21c00680a501c2 0x14cc21680370002) (w 0x17fc21780d902ba 0x218c058806502c6 0x29601983370082 0x10e02182fd0955)) (q (w 0xc941d4804700fd 0x33c43a80e1014e 0x734037825904a2 0x113c235804304ea) (w 0xc6413582770286 0x17242168337087e 0x574299858502ee 0x11e06c886302c6)))) (q (q (q (w 0x23f466b812d0009 0x21d40ec817502ca 0x7fc02f813f0292 0x294023800d04d6) (w 0x218c21780b100ca 0x58c2c285330bfe 0x4020808d02ba 0x25ac0198337006e)) (q (w 0x48402640058066 0x86410b811f0002 0x1064318bb50426 0x3d417e801b14cd) (w 0x6e4fa83bb13be 0x48437f83190df1 0x40410c80410036 0x85c109843f023e))) (q (q (w 0x218c06c8bb5056a 0xcdc01b8001085a 0xcc4b58033000a 0x1dd40c78668800b) (w 0x1c1200dc8d9008a 0x1bf437b86fb052a 0x132c05a81f68067 0x5dc2de803311b2)) (q (w 0xce00280ad0172 0x16f40fb81570231 0x41c0ac403782ee 0x2c8c085810f021a) (w 0x1405f80c10002 0x10601987870066 0x30402087871195 0x1060198005017e))))))) (q (q (q (q (q (q (w 0x2b4046801b013d 0x6e02080050172 0xd644448cd10175 0x2fc01980410036) (w 0x1405680c10172 0x14c08b81a8800b 0x1d0466583388037 0x5dc2d085c903ea)) (q (w 0x24ec15d808705c6 0xe4000842d00a6 0x2cc14d80051502 0x35400040338002) (w 0x106002842d00a6 0x24c0408a81120d 0xcc046893b0082 0x25c002800100a6))) (q (q (w 0x236414e87648067 0x38c01c81e30e82 0xcc04680d901ce 0x2b72019c00500a6) (w 0xea41d1835b03b6 0x236426581f703aa 0x2e405681770b7a 0x236401b40418066)) (q (w 0xcc05680b90082 0xea414187da8067 0xf240bb85c900fa 0xbc13b81d0806f) (w 0x5843bf896502be 0x53c30c80370f0a 0xbe029803911b2 0x1a201bcd8900f9)))) (q (q (q (w 0x46c017803716ca 0xbe02981770b92 0xcdc0df82890139 0x10b415e802e806f) (w 0xdc54080530002 0xbe002803312d6 0x5c1a0831b02a1 0xaf401a401780ae)) (q (w 0x5a01ac96b085a 0xea401a804b0036 0x349c0298001028a 0x1a6c13e877a802f) (w 0x261c19b8017109a 0xaf401b88d902c6 0x25ac0298001085a 0x5e002802f0066))) (q (q (w 0x534171805701dd 0x261c0a2828f064e 0x6e21682bd02c6 0x5c00d884d01bd) (w 0xcdc01b88d9005e 0x25ac02980010072 0x5e00280331502 0x574299811b0291)) (q (w 0xdac09782748037 0x14c1d1811d0086 0x24cc585402f802a 0xa3c193842905c6) (w 0x261c0a283a9005e 0xbe029803902c6 0x6c017821d0dc1 0x5c063887f11b2))))) (q (q (q (q (w 0x2a044b5842d057a 0xcc00280530002 0x3bc3f583de802f 0x304056888919a2) (w 0x5dc2de80bf0172 0x5c3c3842d0602 0xcc00280530002 0x2640e18638802f)) (q (w 0x14c04681450762 0x28a416d809a8037 0xec41d48c010c8a 0x48a017c08d028a) (w 0x1b843b2864706ca 0xde04a8882806b 0xaec1718035005e 0x40bb85af085a))) (q (q (w 0x2a040298017011a 0x2440e3402f800a 0x115c1b283a91802 0x1a43b2814b0c8e) (w 0x16bc370869b119a 0x6a01ac08d02ee 0x2a040178035006e 0x1400b800100a6)) (q (w 0x23200dc03312d6 0x2364056805300a2 0x1400b801b0172 0xd60738934805f) (w 0x19a432283b10895 0x1142e187650eea 0x23640178035029e 0x23400d80ad0172)))) (q (q (q (w 0x140298033002e 0x1bec35a870a800b 0xbb431d870d05e6 0x7940308b62802f) (w 0x6e0ae816d0b0a 0x2017c3f3011d 0x98a019c0050036 0xf14019814310aa)) (q (w 0xce000842d000a 0x1c2a01ac1a71305 0x1c0a01bc70d024a 0xfcc22b8201089e) (w 0x1c3438286fb006e 0x1a0c37f86f70cbe 0x182401a814304a2 0xbb40ae814f0b0a))) (q (q (w 0xce000842d0066 0x1401980e50271 0xd603080f08067 0x94407881c30639) (w 0xde0ae858504de 0xdc06a80351759 0x37c422815d0b0a 0x421680050066)) (q (w 0x9d2019c0010166 0x40441f8109044e 0xe60198bb50206 0x1063b083290c85) (w 0x1d4021c1f31305 0x32b2023c001085a 0x59c072808302be 0x359413b818f03f2)))))) (q (q (q (q (q (w 0x5742998983004e 0x115c055826e8097 0x1be438583b300f2 0x53c304842d0c76) (w 0x18240c782a4809b 0x944028c233029e 0x12c0268041108a 0xcc02c8039008e)) (q (w 0x40598001000a 0xcdc43180b08067 0x259c04540398066 0xdac03b8a210fb6) (w 0xf144ec83c90462 0x9440064015802a 0x4180801505da 0xe40028033085a))) (q (q (w 0xb8c15d8048801b 0x1bec1b2815b0412 0x16bc216800105e6 0x2340b1898702ee) (w 0x70c18b4015800a 0xd417480f1004e 0x10b4000821f002a 0x340ae8585000a)) (q (w 0xbb41288016802b 0x340468001002a 0x26041578d96801b 0x232c17088d515d6) (w 0x10b4000805b10c6 0x7cc431806a802b 0x9c0bd8ac4804f 0x10437c40278002)))) (q (q (q (w 0x3400a80268073 0xf14280400d8066 0x9e04b800c802b 0x39400d8023006d) (w 0x44b5842d01b2 0x6e0138005001a 0x6c176805f002d 0x9ba00bc027011a)) (q (w 0x10b4021813500be 0x25ac10a80150432 0x2eb200ac0df0052 0x14402f401b809a) (w 0x5404b80390036 0x5c4b580df108a 0x14000800d001e 0x1dca006c0051422))) (q (q (w 0x3e36f8645028e 0x1200ac17f0391 0x84a006c00d12be 0x1cc32f40178112) (w 0x8e4ec80068037 0x232013c4d906b6 0x5b409b8009016e 0x16f42c28027006a)) (q (w 0x2b4002897702ba 0x2600680b90002 0x9e080810904a1 0x2fc0608d35002d) (w 0x25fc01180c3001a 0x400680bf015a 0x3041854017800a 0xce0068023817e))))) (q (q (q (q (w 0x1d6201bc14110a9 0x1daa020c75b0442 0x104062876d0442 0x47c0e08457129e) (w 0x8541018213196e 0x9442de85ff0432 0xb401d897702c6 0xcc01b80b9015a)) (q (w 0x10b40068009002e 0x41401340098002 0x30400080178b6e 0xb2013c00d017e) (w 0xe2019c2ed04a2 0x94410c820300a2 0x2b405c8033005a 0x2600680010012))) (q (q (w 0x1be2019c00512aa 0xf3c467401b8036 0xde05480a1041e 0x344413f88fb02d9) (w 0x5742c2826b04a2 0xb605c80ad005a 0x100c01b80c3000d 0x374031802b0052)) (q (w 0x240748033005a 0x30405680050002 0x1e00680bf0172 0xa6432280d70cad) (w 0x2341d4803f004a 0x16f402982ff147a 0x260ae853302ee 0x462fe8a930021)))) (q (q (q (w 0x11b44e38bed05f5 0x2b40008a3d0012 0x3ac00680530172 0x8c0088007000a) (w 0x1c00280eb065a 0x290c3204009801a 0xea401f820b03ce 0x11407e83e300f6)) (q (w 0x10bc0078365009e 0x5dc0b185bd0bfe 0x7aa007c053011a 0x2b44d9800f06e2) (w 0x2e400280eb17a6 0x1c01180210012 0x14011824d001a 0x32a004c00d000e))) (q (q (w 0x2a4c4da81c308a2 0x214050824f0552 0xa405183cf007e 0x8c40780f30056) (w 0x3ac0048031085a 0x14000800700a6 0x1e00680bf0172 0x16dc31a80550d01)) (q (w 0x9a004c0bf0182 0xf1456f400f9052 0x16f42c280350036 0x2b4004897702ba) (w 0xbc2a340118172 0x10142db801f107a 0x400888291112 0x1400380bf0182)))))))) (q (q (q (q (q (w 0x13c0644011801a 0x16144c380bd02da 0x5740b184570b7a 0x7ec186808d12ee) (w 0x21c02e8a0d0f0e 0x2e405680010012 0x1c0028011001a 0x20a400b4009885a)) (q (w 0x2fc06080010012 0x29d2004c00d000e 0x42c2a38003037a 0x2fc05c80c1021a) (w 0x53c30c800501d6 0xe49a800d0002 0x14075832d000e 0x1400480eb002a))) (q (q (w 0x1e1c00d4009800e 0x5742de8585006a 0x2e4056806d12ee 0x340028001001e) (w 0x7f2007c009000e 0x73a008c05d16ce 0x68c2f8401584fe 0x222420285b7107a)) (q (w 0x2fc060800f0022 0x3e0048007001a 0x2400381b90b8d 0x1400780eb17a6) (w 0xa008c00d0172 0x3ac008818b050a 0x140008009001e 0x144aa8001800e)))) (q (q (q (w 0xfcc00a88808007 0x101406080bf107a 0x24d400185f11112 0x1c002800101d2) (w 0x1140464003801a 0x14c408838d103e 0x43c41e83f30006 0x3a449a8889080a)) (q (w 0x2e405f80070002 0x1400680ad0182 0xe00980018016 0x2002c2cf0001) (w 0xb4c0004007858a 0x3600c80008013 0x2007c01d0001 0x3c0384011858e))) (q (q (w 0x1c42009c00d0006 0x4001800f1782 0x7bc0004015801a 0x10b400182ba802f) (w 0x70c3934019800e 0x405788cb0032 0xe001800f001a 0xd940c483e31171)) (q (w 0x64c393829f0016 0x1c6418980030e2a 0x5400b87110e56 0xe0008009000a) (w 0x45c03380ad03a1 0x9c4005803d009e 0xc4c0c98727053e 0x1c540bb85bd0e32))))) (q (w 0x1c44395800301da 0x1c0078013002a 0xcf2000c001085a 0x88001000e) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h29 h55 h59 h75 h79 h93 h95 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u126 := (R u127 (R u125 (R u93 Z3154 93) 125) 127)
  have u121 := (R u127 (R u125 (R u93 Z3163 93) 125) 127)
  have u117 := (R u127 (R u125 (R u93 Z3165 93) 125) 127)
  have u109 := (R u127 (R u125 (R u93 Z3166 93) 125) 127)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1355,Z2370,Z3839⟩,⟨Z489,Z1519,(R (R Z2721 u55 55) u61 61),Z3984⟩,⟨(R u82 (R u65 Z859 65) 82),Z1794,(R u63 Z3235 63),Z4072⟩,⟨(R u82 Z1113 82),(R u98 Z2151 98),Z3617,(R Z4138 u121 121)⟩⟩,⟨⟨Z88,Z1399,(R (R Z2484 u111 111) u128 128),Z3879⟩,⟨(R (R Z612 u68 68) u75 75),(R Z1628 u24 24),(R u40 Z2871 40),Z4006⟩,⟨Z922,(R (R Z1904 u109 109) u117 117),Z3321,Z4089⟩,⟨Z1167,(R (R Z2217 u111 111) u123 123),Z3686,(R Z4155 u121 121)⟩⟩,⟨⟨(R u65 Z231 65),Z1427,Z2597,Z3928⟩,⟨(R u93 (R u79 Z658 79) 93),(R u34 (R u1 Z1668 1) 34),Z2966,(R Z4024 u109 109)⟩,⟨Z963,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3458,Z4105⟩,⟨Z1235,Z2252,Z3756,Z1235⟩⟩,⟨⟨(R u79 Z346 79),Z1446,(R Z2670 u36 36),Z3947⟩,⟨(R u79 Z804 79),(R u98 (R Z1745 u66 66) 98),(R Z3096 u59 59),Z4041⟩,⟨Z1026,Z2070,Z3543,Z4122⟩,⟨(R u82 Z1322 82),(R Z2302 u61 61),Z3800,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1366 u59 59),(R u63 Z2385 63),Z3858⟩,⟨Z515,(R u93 Z1529 93),Z2753,Z3991⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1828 98),(R u63 Z3265 63),(R Z4076 u121 121)⟩,⟨Z1126,(R u98 Z2158 98),Z3632,(R Z4143 u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1403,Z2499,Z3883⟩,⟨(R (R Z616 u68 68) u75 75),(R (R Z1632 u16 16) u24 24),(R (R Z2907 u119 119) u128 128),Z4010⟩,⟨Z934,(R u40 (R u34 Z1917 34) 40),Z3328,(R Z4093 u117 117)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2223,Z3718,(R (R Z4159 u117 117) u121 121)⟩⟩,⟨⟨(R u65 Z238 65),Z1432,(R (R Z2620 u55 55) u59 59),Z3932⟩,⟨(R (R Z695 u6 6) u16 16),(R u98 (R u65 Z1694 65) 98),Z2972,Z4028⟩,⟨Z967,(R u40 (R u8 Z2015 8) 40),Z3495,Z4110⟩,⟨(R Z1260 u29 29),Z2257,Z3762,(R Z1260 u29 29)⟩⟩,⟨⟨(R u1 Z417 1),(R u125 (R u93 Z1482 93) 125),Z2679,(R Z3951 u109 109)⟩,⟨(R u79 Z810 79),Z1765,(R (R Z3119 u123 123) u128 128),(R Z4045 u117 117)⟩,⟨(R u93 Z1051 93),Z2083,Z3560,(R Z4126 u109 109)⟩,⟨(R u82 Z1329 82),Z2332,Z3808,(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1389 u95 95) u123 123),(R u63 Z2396 63),Z3863⟩,⟨Z522,Z1540,Z2767,Z3996⟩,⟨(R u82 Z906 82),Z1860,(R u63 Z3269 63),Z4080⟩,⟨(R (R Z1151 u24 24) u55 55),Z2170,Z3641,(R Z4147 u121 121)⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1411,(R u34 (R u18 Z2557 18) 34),Z3918⟩,⟨Z627,Z1649,Z2920,(R Z4015 u126 126)⟩,⟨Z938,(R u98 Z1938 98),Z3337,(R Z4097 u121 121)⟩,⟨Z1213,Z2230,Z3724,Z4163⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1438,(R Z2644 u123 123),Z3936⟩,⟨Z721,(R u98 Z1731 98),Z3071,Z4032⟩,⟨(R u18 Z985 18),(R u40 Z2025 40),Z3517,(R Z4114 u109 109)⟩,⟨(R Z1285 u121 121),Z2266,Z3784,(R Z1285 u121 121)⟩⟩,⟨⟨(R u65 Z441 65),(R u125 (R u93 Z1492 93) 125),Z2691,Z3955⟩,⟨Z819,(R Z1770 u36 36),Z3188,(R Z4049 u126 126)⟩,⟨(R Z1072 u117 117),Z2117,Z3575,(R (R Z4130 u109 109) u121 121)⟩,⟨Z1337,Z2337,Z3827,Z1337⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1394,(R Z2458 u16 16),Z3873⟩,⟨Z569,(R u63 Z1571 63),(R (R Z2800 u117 117) u126 126),Z4000⟩,⟨(R u82 Z912 82),Z1875,(R u63 Z3273 63),(R Z4084 u109 109)⟩,⟨(R (R Z1155 u7 7) u55 55),(R Z2193 u59 59),Z3680,(R Z4151 u126 126)⟩⟩,⟨⟨(R u1 Z212 1),Z1423,(R u98 (R u82 Z2583 82) 98),Z3923⟩,⟨(R u93 (R u79 Z647 79) 93),(R (R Z1657 u95 95) u128 128),(R (R Z2934 u59 59) u61 61),Z4020⟩,⟨Z952,(R (R Z1984 u7 7) u55 55),Z3434,(R Z4101 u126 126)⟩,⟨Z1226,Z2239,Z3737,(R Z4167 u126 126)⟩⟩,⟨⟨Z342,Z1442,Z2652,Z3942⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u95 95) u111 111),(R u98 Z1737 98),Z3091,Z4037⟩,⟨(R u82 Z1007 82),(R u40 (R Z2032 u36 36) 40),Z3538,Z4118⟩,⟨(R u18 Z1299 18),Z2275,Z3791,(R u18 Z1299 18)⟩⟩,⟨⟨(R Z455 u75 75),Z1513,Z2697,Z3959⟩,⟨(R u18 (R u1 Z833 1) 18),Z1789,(R Z3198 u61 61),Z4068⟩,⟨(R u18 Z1094 18),(R u34 Z2134 34),Z3613,Z4134⟩,⟨Z1344,Z2345,Z3832,Z1344⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1358,(R (R Z2378 u109 109) u126 126),Z3840⟩,⟨(R Z509 u66 66),Z1520,(R (R Z2722 u55 55) u61 61),Z3987⟩,⟨(R u82 (R u65 Z862 65) 82),Z1795,(R u63 Z3236 63),Z4073⟩,⟨(R u82 Z1114 82),(R u98 Z2152 98),Z3618,Z4139⟩⟩,⟨⟨(R u4 (R u1 Z91 1) 4),Z1400,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3880⟩,⟨(R (R Z613 u68 68) u75 75),(R Z1629 u16 16),(R (R Z2881 u24 24) u55 55),(R Z4007 u117 117)⟩,⟨Z924,Z1905,Z3323,Z4090⟩,⟨(R Z1176 u95 95),(R (R (R Z2219 u75 75) u111 111) u123 123),Z3688,Z4156⟩⟩,⟨⟨(R u65 Z232 65),Z1428,(R (R Z2615 u55 55) u59 59),Z3929⟩,⟨Z671,(R u34 (R u1 Z1669 1) 34),Z2968,Z4025⟩,⟨Z964,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3488,Z4107⟩,⟨Z1239,Z2254,Z3758,Z1239⟩⟩,⟨⟨(R Z349 u72 72),(R u93 Z1478 93),(R Z2671 u36 36),Z3948⟩,⟨(R u79 Z806 79),Z1746,Z3111,Z4042⟩,⟨Z1027,Z2074,Z3553,(R Z4123 u126 126)⟩,⟨(R u82 Z1323 82),Z2329,Z3801,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1367 u59 59),(R u63 Z2388 63),Z3859⟩,⟨Z516,(R u93 Z1532 93),Z2755,Z3992⟩,⟨(R u82 Z901 82),(R u98 Z1839 98),(R u63 Z3266 63),Z4077⟩,⟨Z1129,(R u98 Z2160 98),Z3633,(R Z4144 u117 117)⟩⟩,⟨⟨(R u65 Z127 65),Z1404,Z2511,Z3884⟩,⟨(R Z617 u68 68),Z1643,(R (R (R Z2909 u104 104) u119 119) u128 128),(R Z4011 u121 121)⟩,⟨Z935,(R u34 Z1922 34),Z3331,(R Z4094 u117 117)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2224,Z3719,(R Z4160 u117 117)⟩⟩,⟨⟨(R u65 Z239 65),Z1433,Z2630,Z3933⟩,⟨Z703,(R u98 (R u65 Z1695 65) 98),Z2989,(R Z4029 u117 117)⟩,⟨Z969,(R u40 Z2019 40),Z3496,(R Z4111 u121 121)⟩,⟨(R u93 Z1262 93),Z2259,Z3763,(R u93 Z1262 93)⟩⟩,⟨⟨(R u1 Z423 1),(R u125 (R u93 Z1483 93) 125),Z2680,Z3952⟩,⟨(R u79 Z813 79),Z1766,(R (R Z3120 u123 123) u128 128),Z4046⟩,⟨Z1052,Z2094,Z3561,(R Z4127 u109 109)⟩,⟨(R u82 Z1331 82),Z2333,Z3816,(R u82 Z1331 82)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z1390 u75 75) u95 95) u123 123),(R u63 Z2399 63),Z3864⟩,⟨Z528,(R Z1552 u126 126),Z2768,(R Z3997 u109 109)⟩,⟨(R u82 Z907 82),Z1866,(R u63 Z3270 63),Z4081⟩,⟨(R (R (R Z1152 u7 7) u24 24) u55 55),Z2181,Z3642,(R Z4148 u121 121)⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1413,(R u34 (R u18 Z2560 18) 34),Z3920⟩,⟨(R (R Z639 u15 15) u29 29),(R (R Z1654 u95 95) u128 128),Z2921,(R Z4016 u126 126)⟩,⟨Z948,(R u98 Z1948 98),Z3339,(R Z4098 u121 121)⟩,⟨Z1215,Z2233,Z3726,(R Z4164 u126 126)⟩⟩,⟨⟨(R (R Z295 u66 66) u72 72),Z1439,(R (R Z2645 u119 119) u123 123),(R Z3937 u121 121)⟩,⟨Z722,(R u98 Z1732 98),Z3085,(R Z4033 u126 126)⟩,⟨(R u82 Z997 82),(R u40 (R u8 Z2026 8) 40),Z3521,Z4115⟩,⟨Z1288,Z2267,Z3786,Z1288⟩⟩,⟨⟨(R u65 Z449 65),(R u125 (R u93 Z1493 93) 125),Z2692,(R Z3956 u117 117)⟩,⟨Z822,Z1777,Z3194,Z4065⟩,⟨Z1076,(R u34 Z2122 34),Z3578,(R Z4131 u109 109)⟩,⟨Z1341,Z2339,Z3828,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1395,Z2474,Z3874⟩,⟨Z575,(R (R Z1574 u15 15) u29 29),(R (R Z2801 u117 117) u126 126),Z4003⟩,⟨(R u82 Z914 82),Z1882,(R u63 Z3274 63),Z4085⟩,⟨Z1156,(R Z2195 u59 59),Z3682,(R Z4152 u126 126)⟩⟩,⟨⟨(R u1 Z213 1),Z1424,(R u98 (R u82 Z2586 82) 98),Z3925⟩,⟨(R u93 Z650 93),Z1659,(R (R Z2935 u59 59) u61 61),Z4021⟩,⟨Z960,Z1997,Z3437,(R Z4102 u126 126)⟩,⟨(R Z1229 u72 72),Z2242,Z3738,(R Z1229 u72 72)⟩⟩,⟨⟨(R u79 Z343 79),Z1443,Z2654,Z3943⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R u98 Z1739 98),(R Z3092 u59 59),Z4038⟩,⟨(R u82 Z1009 82),Z2064,Z3539,(R Z4119 u117 117)⟩,⟨(R u18 Z1306 18),(R Z2297 u61 61),Z3792,(R u18 Z1306 18)⟩⟩,⟨⟨Z460,Z1514,Z2699,(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1790,(R Z3199 u61 61),(R Z4069 u109 109)⟩,⟨(R u82 Z1103 82),(R u34 Z2137 34),Z3614,Z4135⟩,⟨Z1346,Z2348,Z3833,Z1346⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z1363 u59 59),(R (R Z2379 u109 109) u126 126),Z3848⟩,⟨(R Z510 u66 66),(R u93 Z1527 93),(R (R Z2724 u55 55) u61 61),Z3988⟩,⟨(R u82 (R u65 Z864 65) 82),Z1796,(R u63 Z3246 63),(R Z4074 u117 117)⟩,⟨(R u82 Z1115 82),(R u98 Z2154 98),Z3619,(R Z4140 u126 126)⟩⟩,⟨⟨(R u1 Z103 1),Z1401,(R (R (R Z2486 u104 104) u111 111) u128 128),Z3881⟩,⟨(R Z614 u75 75),(R (R Z1630 u16 16) u24 24),Z2898,(R Z4008 u117 117)⟩,⟨Z925,(R u40 (R u34 Z1906 34) 40),Z3324,Z4091⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R (R Z2221 u75 75) u111 111) u123 123),Z3690,(R Z4157 u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z1429,(R (R Z2616 u55 55) u59 59),(R Z3930 u109 109)⟩,⟨(R (R Z693 u6 6) u16 16),(R u98 (R u65 Z1689 65) 98),Z2969,Z4026⟩,⟨Z965,(R (R Z2010 u111 111) u119 119),Z3489,Z4108⟩,⟨Z1251,Z2255,Z3759,Z1251⟩⟩,⟨⟨Z406,(R u125 (R u93 Z1480 93) 125),(R Z2673 u36 36),Z3949⟩,⟨(R u79 Z807 79),Z1763,Z3117,Z4043⟩,⟨Z1039,Z2076,Z3555,(R Z4124 u109 109)⟩,⟨(R u82 Z1325 82),Z2330,Z3803,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1369,(R u63 Z2390 63),Z3860⟩,⟨Z520,(R u93 Z1534 93),Z2761,Z3994⟩,⟨(R u82 Z902 82),Z1852,(R u63 Z3267 63),(R Z4078 u126 126)⟩,⟨Z1140,(R u98 Z2161 98),Z3635,Z4145⟩⟩,⟨⟨(R u65 Z130 65),Z1406,(R (R Z2539 u117 117) u121 121),Z3885⟩,⟨Z618,Z1644,(R (R (R Z2910 u104 104) u119 119) u128 128),(R Z4012 u121 121)⟩,⟨Z936,(R u98 Z1936 98),Z3333,Z4095⟩,⟨Z1210,Z2226,Z3721,(R (R Z4161 u117 117) u126 126)⟩⟩,⟨⟨Z282,Z1436,(R (R Z2641 u119 119) u123 123),Z3934⟩,⟨Z704,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3007,Z4030⟩,⟨(R u18 Z972 18),(R u40 (R u8 Z2020 8) 40),Z3500,Z4112⟩,⟨(R u93 Z1267 93),Z2261,Z3764,(R u93 Z1267 93)⟩⟩,⟨⟨(R u65 Z437 65),(R u93 Z1490 93),Z2682,Z3953⟩,⟨Z815,(R Z1768 u36 36),(R (R Z3122 u123 123) u128 128),(R Z4047 u121 121)⟩,⟨(R u93 Z1057 93),(R (R Z2111 u109 109) u121 121),Z3572,(R (R Z4128 u109 109) u117 117)⟩,⟨(R u82 Z1332 82),Z2335,Z3823,(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z1392 u75 75) u95 95) u123 123),Z2435,Z3866⟩,⟨Z532,(R u63 Z1560 63),Z2776,(R Z3998 u109 109)⟩,⟨(R u82 Z909 82),Z1867,(R u63 Z3271 63),Z4082⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),Z2183,Z3644,Z4149⟩⟩,⟨⟨Z194,Z1414,(R u34 (R u18 Z2561 18) 34),Z3921⟩,⟨(R u79 Z645 79),(R (R Z1655 u95 95) u128 128),Z2922,Z4017⟩,⟨Z950,(R Z1955 u104 104),Z3341,Z4099⟩,⟨Z1217,Z2235,Z3733,(R Z4165 u121 121)⟩⟩,⟨⟨(R u79 Z340 79),Z1440,(R (R Z2646 u119 119) u123 123),Z3938⟩,⟨Z723,(R u98 Z1735 98),Z3086,Z4035⟩,⟨(R u82 Z998 82),(R u40 (R u8 Z2027 8) 40),Z3524,Z4116⟩,⟨(R u18 Z1290 18),Z2268,Z3787,(R u18 Z1290 18)⟩⟩,⟨⟨(R u65 Z450 65),(R (R u93 Z1494 93) u95 95),Z2693,Z3957⟩,⟨(R Z829 u72 72),Z1778,Z3195,Z4066⟩,⟨(R u18 Z1081 18),(R u34 Z2126 34),Z3579,(R (R Z4132 u109 109) u126 126)⟩,⟨Z1342,Z2341,Z3829,Z1342⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1397,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3875⟩,⟨(R Z588 u16 16),Z1606,(R (R Z2804 u117 117) u126 126),Z4004⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1901 u117 117),Z3317,Z4086⟩,⟨Z1158,(R Z2196 u59 59),Z3683,(R Z4153 u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1425,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨(R u93 Z652 93),(R u34 (R u1 Z1663 1) 34),(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨Z961,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3439,Z4103⟩,⟨(R Z1231 u72 72),(R Z2247 u36 36),Z3739,(R Z1231 u72 72)⟩⟩,⟨⟨(R u79 Z344 79),Z1444,Z2656,Z3944⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u95 95) u111 111),(R u98 Z1740 98),(R Z3093 u59 59),Z4039⟩,⟨(R u82 Z1011 82),Z2065,Z3540,Z4120⟩,⟨(R u82 Z1316 82),(R Z2299 u61 61),Z3794,(R u82 Z1316 82)⟩⟩,⟨⟨Z471,Z1515,Z2706,Z3981⟩,⟨(R u18 (R u1 Z838 1) 18),Z1791,(R Z3200 u61 61),Z4070⟩,⟨(R u82 Z1107 82),(R u98 Z2145 98),Z3615,(R Z4136 u117 117)⟩,⟨Z1349,Z2349,Z3835,Z1349⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z1364 u59 59),(R (R Z2380 u109 109) u126 126),Z3854⟩,⟨(R Z511 u66 66),(R u93 Z1528 93),(R (R Z2726 u55 55) u61 61),Z3990⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4075⟩,⟨(R u82 Z1120 82),(R u98 Z2157 98),Z3620,Z4142⟩⟩,⟨⟨(R u1 Z104 1),Z1402,Z2488,Z3882⟩,⟨(R (R Z615 u68 68) u75 75),(R (R Z1631 u16 16) u24 24),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4009⟩,⟨Z926,(R u34 Z1910 34),Z3325,Z4092⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3716,(R Z4158 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1430,(R (R Z2619 u55 55) u59 59),Z3931⟩,⟨(R Z694 u16 16),(R u98 (R u65 Z1692 65) 98),Z2971,Z4027⟩,⟨Z966,(R u40 Z2013 40),Z3493,(R Z4109 u117 117)⟩,⟨(R Z1256 u29 29),Z2256,Z3760,(R Z1256 u29 29)⟩⟩,⟨⟨(R u1 Z414 1),(R u93 Z1481 93),Z2678,Z3950⟩,⟨(R u79 Z809 79),Z1764,(R (R Z3118 u123 123) u128 128),Z4044⟩,⟨(R Z1044 u29 29),Z2077,Z3559,(R Z4125 u109 109)⟩,⟨(R u82 Z1328 82),Z2331,Z3806,(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1388 u75 75) u95 95),(R u63 Z2394 63),Z3861⟩,⟨Z521,Z1538,Z2762,Z3995⟩,⟨(R u82 Z903 82),Z1854,(R u63 Z3268 63),Z4079⟩,⟨(R (R Z1150 u7 7) u24 24),(R u98 Z2163 98),Z3639,Z4146⟩⟩,⟨⟨(R (R Z139 u68 68) u75 75),Z1407,(R u34 (R u18 Z2551 18) 34),Z3886⟩,⟨Z625,Z1646,(R (R Z2911 u104 104) u128 128),Z4014⟩,⟨Z937,(R u98 Z1937 98),Z3335,Z4096⟩,⟨Z1212,Z2229,Z3722,(R Z4162 u121 121)⟩⟩,⟨⟨Z283,Z1437,(R (R Z2642 u119 119) u123 123),(R Z3935 u117 117)⟩,⟨Z718,(R u98 Z1730 98),(R (R Z3016 u121 121) u126 126),(R Z4031 u121 121)⟩,⟨(R u18 Z974 18),(R u40 (R u8 Z2021 8) 40),Z3506,(R Z4113 u126 126)⟩,⟨(R u93 Z1273 93),Z2262,Z3774,(R u93 Z1273 93)⟩⟩,⟨⟨(R u65 Z440 65),(R u125 (R u93 Z1491 93) 125),Z2690,Z3954⟩,⟨Z816,(R Z1769 u36 36),(R Z3123 u128 128),Z4048⟩,⟨(R u93 Z1063 93),(R (R Z2115 u109 109) u121 121),Z3574,(R Z4129 u109 109)⟩,⟨(R u82 Z1334 82),Z2336,Z3826,(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1393 u75 75) u95 95) u123 123),(R u40 Z2446 40),Z3868⟩,⟨Z565,(R u63 Z1562 63),Z2795,Z3999⟩,⟨(R u82 Z910 82),Z1872,(R u63 Z3272 63),(R Z4083 u109 109)⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R Z2191 u59 59),Z3661,Z4150⟩⟩,⟨⟨(R u1 Z211 1),Z1421,(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨(R u79 Z646 79),(R (R Z1656 u95 95) u128 128),(R (R Z2933 u59 59) u61 61),Z4019⟩,⟨Z951,Z1958,Z3432,Z4100⟩,⟨Z1223,Z2236,Z3735,(R (R Z4166 u121 121) u126 126)⟩⟩,⟨⟨(R u79 Z341 79),Z1441,Z2647,(R Z3939 u126 126)⟩,⟨(R u79 Z752 79),(R u98 Z1736 98),Z3087,Z4036⟩,⟨(R u82 Z1000 82),(R u40 (R u8 Z2031 8) 40),Z3536,Z4117⟩,⟨(R u18 Z1297 18),Z2273,Z3789,(R u18 Z1297 18)⟩⟩,⟨⟨(R u65 Z452 65),Z1500,Z2696,(R Z3958 u121 121)⟩,⟨Z830,Z1780,Z3197,Z4067⟩,⟨(R u18 Z1083 18),(R u34 Z2131 34),Z3606,Z4133⟩,⟨Z1343,Z2343,Z3830,Z1343⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1398,(R (R Z2483 u104 104) u111 111),Z3876⟩,⟨Z610,Z1607,Z2859,Z4005⟩,⟨Z917,(R (R Z1903 u109 109) u117 117),Z3318,Z4087⟩,⟨Z1161,Z2198,Z3684,Z4154⟩⟩,⟨⟨(R u65 Z226 65),Z1426,Z2594,Z3927⟩,⟨(R u93 (R u79 Z656 79) 93),(R u34 (R u1 Z1666 1) 34),Z2965,Z4023⟩,⟨Z962,(R (R Z2006 u104 104) u111 111),Z3445,(R Z4104 u109 109)⟩,⟨(R Z1234 u72 72),Z2250,Z3741,(R Z1234 u72 72)⟩⟩,⟨⟨Z345,Z1445,Z2665,Z3946⟩,⟨(R (R (R u79 (R Z776 u75 75) 79) u95 95) u111 111),(R u98 Z1742 98),(R Z3094 u59 59),(R Z4040 u109 109)⟩,⟨Z1023,Z2067,Z3542,(R Z4121 u121 121)⟩,⟨(R u82 Z1319 82),(R Z2300 u61 61),Z3799,(R u82 Z1319 82)⟩⟩,⟨⟨Z472,Z1516,Z2707,Z3982⟩,⟨(R u18 (R u1 Z840 1) 18),Z1792,(R Z3201 u61 61),Z4071⟩,⟨(R u82 Z1109 82),(R u98 Z2148 98),Z3616,Z4137⟩,⟨Z1352,Z2368,Z3837,Z1352⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
