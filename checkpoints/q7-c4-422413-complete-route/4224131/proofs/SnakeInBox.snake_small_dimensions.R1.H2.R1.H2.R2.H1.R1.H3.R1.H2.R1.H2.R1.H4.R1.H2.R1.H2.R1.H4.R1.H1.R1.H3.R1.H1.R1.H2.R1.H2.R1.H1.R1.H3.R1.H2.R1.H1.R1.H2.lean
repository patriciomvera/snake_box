import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2572340 : Store4 := (node (node (node (node (node (lf 90119) (lf 102816351084699) (lf 1925227) (lf 15369224222)) (node (lf 50029859659787) (lf 127008023109831) (lf 9298276040562678857908) (lf 119859653066816)) (node (lf 127005338443943) (lf 14564368595) (lf 3309863) (lf 16913309820)) (node (lf 16308936883) (lf 68725987057749) (lf 3506547) (lf 16308936883))) (node (node (lf 1269909) (lf 35738221912093) (lf 68727060930605) (lf 100067235512366)) (node (lf 1279072875734867994) (lf 128656686547147) (lf 2072701) (lf 16643981379)) (node (lf 32438747488267) (lf 972895731106496662) (lf 3408193) (lf 32438747488267)) (node (lf 16443220149) (lf 123709890863261) (lf 3416479) (lf 16443220149))) (node (node (lf 30238650343447) (lf 1581121) (lf 13503521123394619293742) (lf 102266795671606)) (node (lf 87421510402190) (lf 647239) (lf 2040001) (lf 15369683030)) (node (lf 11611234445) (lf 123709622509769) (lf 3342667) (lf 11611234445)) (node (lf 1515577) (lf 133056343867619) (lf 128653061865496) (lf 1515577))) (node (node (lf 118209782210711) (lf 581699) (lf 134156727763122) (lf 12482797626)) (node (lf 417827) (lf 63227757764691) (lf 3375385) (lf 15369764960)) (node (lf 96768768655502) (lf 1558296054712647706) (lf 3408225) (lf 96768768655502)) (node (lf 106115288719513) (lf 128108608643271) (lf 126454307012636) (lf 106115288719513)))) (node (node (node (lf 4764917767) (lf 103366643761306) (lf 7181459499) (lf 133051511095326)) (node (lf 120407194837147) (lf 14564270279) (lf 1693419988130267192) (lf 128655746220096)) (node (lf 126455515512999) (lf 16443449557) (lf 3162419) (lf 136354877866086)) (node (lf 16308986035) (lf 123709890978005) (lf 3342709) (lf 16308986035))) (node (node (lf 1466519) (lf 106115557187757) (lf 130307900154029) (lf 113261375242286)) (node (lf 8117414157133615939732) (lf 6241755211) (lf 1711436585126035516) (lf 123159127523406)) (node (lf 129204361732267) (lf 1777753) (lf 3547567) (lf 129204361732267)) (node (lf 1396146674501828646) (lf 1843297) (lf 86871619387416) (lf 1396146674501828646))) (node (node (lf 47830836371463) (lf 21475369020) (lf 1990771) (lf 117659958689846)) (node (lf 106113677910169) (lf 13893189774) (lf 3187075) (lf 133055269191766)) (node (lf 15906250925) (lf 119311441666201) (lf 3408215) (lf 15906250925)) (node (lf 35737953558553) (lf 893029) (lf 138548666662936) (lf 35737953558553))) (node (node (lf 119309428072601) (lf 1459221260487196738) (lf 68727597867093) (lf 123157785346106)) (node (lf 10773348927599370633250) (lf 14430150867) (lf 3359007) (lf 133055940280416)) (node (lf 97318457409704) (lf 120960977617098) (lf 3539297) (lf 97318457409704)) (node (lf 136901614297241) (lf 127558852821190) (lf 136349911810076) (lf 136901614297241)))) (node (node (node (lf 5033385995) (lf 35738222026797) (lf 129758144512170) (lf 12214255651)) (node (lf 12550660251) (lf 1663051) (lf 16712114393) (lf 138551351017536)) (node (lf 860201) (lf 9003002018649834406036) (lf 3506487) (lf 136355146301546)) (node (lf 7852204085) (lf 139103053766869) (lf 3424633) (lf 7852204085))) (node (node (lf 1728691) (lf 139100906021045) (lf 925775) (lf 11677769774)) (node (lf 157232243359766) (lf 7315628109) (lf 16980484285) (lf 128656685744206)) (node (lf 128654538801323) (lf 53332287348761) (lf 3260741) (lf 128654538801323)) (node (lf 101717107957927) (lf 15101304993) (lf 105563317338136) (lf 101717107957927))) (node (node (lf 12282175639) (lf 106115557105825) (lf 1666395641519816754) (lf 15369420854)) (node (lf 123705863938201) (lf 794703) (lf 3350935) (lf 15369715802)) (node (lf 1433647) (lf 123709622395033) (lf 3359067) (lf 1433647)) (node (lf 35737953542169) (lf 1941733) (lf 102265050841116) (lf 35737953542169))) (node (node (lf 972878684850667668) (lf 1745101) (lf 112434676557187076642734132) (lf 128655343566906)) (node (lf 1482925) (lf 133605361377491) (lf 3522847) (lf 15704342629)) (node (lf 63225878454323) (lf 120410617757850) (lf 3342691) (lf 63225878454323)) (node (lf 9150449853405299277976) (lf 1908841) (lf 102265185058846) (lf 9150449853405299277976)))) (node (node (node (lf 11678236815) (lf 33539064438813) (lf 1941613) (lf 14362001443)) (node (lf 1286173) (lf 129206509478091) (lf 16712016057) (lf 15033172035)) (node (lf 12416589993) (lf 1540279456911474710) (lf 3506491) (lf 16912449648)) (node (lf 16443154611) (lf 139103053766813) (lf 3187075) (lf 16443154611))) (node (node (lf 10537345173) (lf 106115557138589) (lf 876591) (lf 11677859886)) (node (lf 720663361889681550) (lf 15906611405) (lf 2072825) (lf 138552290541646)) (node (lf 7315234859) (lf 66526963769369) (lf 3211591) (lf 7315234859)) (node (lf 101167352135846) (lf 106993846205060452603936802) (lf 119856968712216) (lf 101167352135846))) (node (node (lf 118209782161559) (lf 12953526449) (lf 134706483716275) (lf 133053121708086)) (node (lf 1008911880453079196) (lf 925793) (lf 3383707) (lf 133055537627226)) (node (lf 97318524477583) (lf 9150593986187843141784) (lf 3539291) (lf 97318524477583)) (node (lf 106115288719541) (lf 7047274535) (lf 117658213859356) (lf 106115288719541))) (node (node (lf 50029859676187) (lf 12027736546106338197510) (lf 139104664576213) (lf 138550948364346)) (node (lf 1368103) (lf 7852433491) (lf 3309861) (lf 16242221170)) (node (lf 12282405043) (lf 68725987057755) (lf 3285391) (lf 12282405043)) (node (lf 1414163272302936090) (lf 136904835915977) (lf 117658348077086) (lf 1414163272302936090))))) (node (node (node (node (lf 1161964990027087878) (lf 846779546229620890) (lf 7315742795) (lf 126454441230366)) (node (lf 50031738740763) (lf 117661570236615) (lf 2039929) (lf 123158187999296)) (node (lf 127005875314855) (lf 14832804051) (lf 3326247) (lf 128658296356966)) (node (lf 12550856883) (lf 68725987057741) (lf 3539315) (lf 12550856883))) (node (node (lf 1466517) (lf 68723839311917) (lf 110016382146554406048989228) (lf 102266258800686)) (node (lf 121508719763613) (lf 128657491853515) (lf 1711436585663037532) (lf 16912449603)) (node (lf 58827831894059) (lf 118761685926038) (lf 3440961) (lf 58827831894059)) (node (lf 16443154581) (lf 139103322218653) (lf 3506557) (lf 16443154581))) (node (node (lf 47830836387863) (lf 175926223011896) (lf 7584194665) (lf 105565330604086)) (node (lf 88521357631641) (lf 5302214727) (lf 1843393) (lf 126458199326806)) (node (lf 15906218155) (lf 136904298930391) (lf 3211601) (lf 15906218155)) (node (lf 35737953558581) (lf 133056612303075) (lf 10201464856) (lf 35737953558581))) (node (node (lf 963870386419859607) (lf 614467) (lf 133605831098546) (lf 113262180548666)) (node (lf 811043) (lf 63228026216531) (lf 3490073) (lf 126458870415456)) (node (lf 96218677297294) (lf 1558296054712582170) (lf 3440993) (lf 96218677297294)) (node (lf 136902151184567) (lf 128108608643239) (lf 128653330300956) (lf 136902151184567)))) (node (node (node (lf 4765048839) (lf 102816283967642) (lf 130307900137643) (lf 136350046027806)) (node (lf 12550643867) (lf 15638012103) (lf 1693419988130136120) (lf 12885819456)) (node (lf 126456052383911) (lf 16443482325) (lf 3359031) (lf 138553901154406)) (node (lf 1089973376620331187) (lf 123709890977997) (lf 3252619) (lf 1089973376620331187))) (node (node (lf 1728663) (lf 106115557187741) (lf 1135037413527748780) (lf 117659421818926)) (node (lf 8117414155484147122316) (lf 7315497035) (lf 16980549869) (lf 13825253454)) (node (lf 129205167038635) (lf 53332287348821) (lf 3178821) (lf 129205167038635)) (node (lf 1396146674501828630) (lf 6510321753) (lf 95667712540696) (lf 1396146674501828630))) (node (node (lf 47832447049751) (lf 21475369016) (lf 64329148555315) (lf 119858981978166)) (node (lf 123705863954585) (lf 13893157006) (lf 3195139) (lf 136353804124246)) (node (lf 12684992653) (lf 136903762043033) (lf 3424599) (lf 12684992653)) (node (lf 66524816023607) (lf 958565) (lf 86871887822876) (lf 66524816023607))) (node (node (lf 828750302635278484) (lf 1679561) (lf 68727597867061) (lf 12483076154)) (node (lf 1417385) (lf 133605361361107) (lf 3408159) (lf 136354475212896)) (node (lf 105564995944616) (lf 990912328639266970) (lf 3162467) (lf 105564995944616)) (node (lf 136901614280857) (lf 127558852821158) (lf 138548935098396) (lf 136901614280857)))) (node (node (node (lf 5033517067) (lf 35738222026781) (lf 1062978719843958954) (lf 12482723875)) (node (lf 14698143899) (lf 58829979639883) (lf 16712114361) (lf 13825065027)) (node (lf 11879653543) (lf 1761367) (lf 3522871) (lf 138554169589866)) (node (lf 7852236853) (lf 121510733455517) (lf 3449251) (lf 7852236853))) (node (node (lf 945853788618670228) (lf 103916399599773) (lf 925743) (lf 15369355310)) (node (lf 157232243359766) (lf 14832738507) (lf 16980353213) (lf 13825343566)) (node (lf 128655344107691) (lf 66526426882073) (lf 3293509) (lf 128655344107691)) (node (lf 101717107957911) (lf 15101272225) (lf 10201096216) (lf 101717107957911))) (node (node (lf 14429659287) (lf 12953559217) (lf 1666395641519685682) (lf 126456051843126)) (node (lf 123708011454621) (lf 925775) (lf 3449251) (lf 126458467762266)) (node (lf 3154468903) (lf 136904298930329) (lf 3391835) (lf 3154468903)) (node (lf 66524816023593) (lf 2007269) (lf 105563585773596) (lf 66524816023593))) (node (node (lf 972878685320454292) (lf 1876181) (lf 139104933028083) (lf 12483166266)) (node (lf 1876141) (lf 14698602707) (lf 3178789) (lf 15705350250)) (node (lf 63225878470707) (lf 1810525) (lf 3309929) (lf 63225878470707)) (node (lf 1531963) (lf 66527500754985) (lf 105563719991326) (lf 1531963)))) (node (node (node (lf 13825720463) (lf 68723570860077) (lf 68727060930667) (lf 15435874339)) (node (lf 51129237069845) (lf 129207314784459) (lf 16711884985) (lf 15435874371)) (node (lf 15637815465) (lf 1540279456911376406) (lf 3522875) (lf 136355683172466)) (node (lf 12685090997) (lf 139103322218709) (lf 3219847) (lf 12685090997))) (node (node (lf 12147990677) (lf 106115557073053) (lf 843855) (lf 133052584837166)) (node (lf 87971601793174) (lf 15906480269) (lf 2072801) (lf 119861129461846)) (node (lf 7315365933) (lf 123709622509781) (lf 3342663) (lf 7315365933)) (node (lf 101167352135830) (lf 106994141370980030466244642) (lf 123155503644696) (lf 101167352135830))) (node (node (lf 12282224791) (lf 12953526433) (lf 134706483585203) (lf 136351656640566)) (node (lf 1008911880453062808) (lf 1513271053890732108) (lf 3211529) (lf 136354072559706)) (node (lf 96218744414351) (lf 9150593986187708924056) (lf 3244381) (lf 96218744414351)) (node (lf 101717107974297) (lf 6913024071) (lf 119857237147676) (lf 101717107974297))) (node (node (lf 50029725442059) (lf 118211393167559) (lf 139104664576181) (lf 12885450816)) (node (lf 30239724199943) (lf 6241853525) (lf 3326245) (lf 16643981413)) (node (lf 133602945179827) (lf 53332555816989) (lf 3359091) (lf 133602945179827)) (node (lf 1414162721943142426) (lf 136904835915945) (lf 119857371365406) (lf 1414162721943142426))))) (node (node (node (node (lf 319495) (lf 103366643826858) (lf 7315742763) (lf 128653464518686)) (node (lf 10671595675) (lf 126457663258823) (lf 66528305946681) (lf 15369502784)) (node (lf 127005875364007) (lf 16443416787) (lf 3244331) (lf 15435956326)) (node (lf 133603213631667) (lf 68725987057693) (lf 3277173) (lf 133603213631667))) (node (node (lf 1728661) (lf 68723839311901) (lf 139104127639757) (lf 105564793733166)) (node (lf 6936696433977169445004) (lf 1679437) (lf 1711436585663037500) (lf 117661569302606)) (node (lf 90068884478223274941366282) (lf 118761685827734) (lf 3506497) (lf 90068884478223274941366282)) (node (lf 9002857885867424759956) (lf 9298154428528259072156) (lf 3383707) (lf 9002857885867424759956))) (node (node (lf 47832447000599) (lf 175926223011896) (lf 925805) (lf 12214362166)) (node (lf 106113677910173) (lf 113813078204559) (lf 138555109933248) (lf 128657222615126)) (node (lf 12685025453) (lf 123709622509721) (lf 3162451) (lf 12685025453)) (node (lf 66524279136309) (lf 827491) (lf 133051108442136) (lf 66524279136309))) (node (node (lf 1253401) (lf 680003) (lf 2007157) (lf 117660227125306)) (node (lf 368681) (lf 12470512451469814947906) (lf 3391773) (lf 128657893703776)) (node (lf 106114751783085) (lf 1558295504352788506) (lf 3490145) (lf 106114751783085)) (node (lf 101717107875993) (lf 128108608413863) (lf 10469900316) (lf 101717107875993)))) (node (node (node (lf 145138219417606) (lf 1548349) (lf 129207851638955) (lf 138549069316126)) (node (lf 14698127515) (lf 15638143177) (lf 1693419987324829752) (lf 133053792796736)) (node (lf 1384489) (lf 14832803989) (lf 3408183) (lf 15704391786)) (node (lf 1482805) (lf 139103322218715) (lf 3375481) (lf 1482805))) (node (node (lf 1466523) (lf 139101174472891) (lf 925803) (lf 119858445107246)) (node (lf 1302559) (lf 761933) (lf 16980549853) (lf 15369617486)) (node (lf 129205167055019) (lf 66526426882133) (lf 3195205) (lf 129205167055019)) (node (lf 1396146674501730326) (lf 193520556802136) (lf 100065759117336) (lf 1396146674501730326))) (node (node (lf 47832446984199) (lf 175926223011896) (lf 64329148424243) (lf 123157516910646)) (node (lf 123708011454623) (lf 6510207053) (lf 3293443) (lf 138552827412566)) (node (lf 15906349229) (lf 123709622493337) (lf 3490135) (lf 15906349229)) (node (lf 66524279136297) (lf 1876195) (lf 95667980976156) (lf 66524279136297))) (node (node (lf 972865490711134356) (lf 1745097) (lf 112434528969722038816768052) (lf 15369453626)) (node (lf 1482921) (lf 14698586323) (lf 3440927) (lf 138553498501216)) (node (lf 1466419) (lf 120960977617050) (lf 3260771) (lf 1466419)) (node (lf 136902151184537) (lf 127558852591782) (lf 95668115193886) (lf 136902151184537)))) (node (node (node (lf 13691617421) (lf 68723839311931) (lf 129758144315562) (lf 12885426211)) (node (lf 120409073901723) (lf 99740291179273090748661770) (lf 136905641238713) (lf 14362001475)) (node (lf 12416524455) (lf 48934106587159) (lf 3359035) (lf 16241279088)) (node (lf 12416622771) (lf 139103053766861) (lf 3506553) (lf 12416622771))) (node (node (lf 1220629) (lf 139100906021037) (lf 876647) (lf 126455514972206)) (node (lf 19193389082) (lf 15906480331) (lf 139104664395965) (lf 133054732320846)) (node (lf 1417261) (lf 66526963769429) (lf 3342661) (lf 1417261)) (node (lf 101717107859607) (lf 123709823844512) (lf 113259898847256) (lf 101717107859607))) (node (node (lf 100615985504407) (lf 12953559201) (lf 1666395090623021106) (lf 128655075131446)) (node (lf 123708011454617) (lf 7584096333) (lf 3514795) (lf 128657491050586)) (node (lf 97318524510375) (lf 9150593986187843240136) (lf 3440987) (lf 97318524510375)) (node (lf 66524816023577) (lf 1892455) (lf 10469531676) (lf 66524816023577))) (node (node (lf 1269787) (lf 125358554317000) (lf 136905641320661) (lf 133053390143546)) (node (lf 1876149) (lf 16309215443) (lf 3195173) (lf 917605)) (node (lf 11289920815357093109794) (lf 53332555817045) (lf 3309933) (lf 11289920815357093109794)) (node (lf 1414163272303001642) (lf 66528037642281) (lf 10603749406) (lf 1414163272303001642)))) (node (node (node (lf 13825851535) (lf 68723570860061) (lf 68726792478765) (lf 15704342563)) (node (lf 51131384569877) (lf 129207314800843) (lf 136904835801273) (lf 15704342595)) (node (lf 15637881001) (lf 1540278906820018198) (lf 3350935) (lf 138554706460786)) (node (lf 16443187381) (lf 123709890928797) (lf 3375485) (lf 16443187381))) (node (node (lf 14295474325) (lf 9298023808194401697964) (lf 843823) (lf 136351119769646)) (node (lf 87971601793166) (lf 1695823) (lf 2072769) (lf 123159664394326)) (node (lf 11879686315) (lf 136903762043093) (lf 3162443) (lf 11879686315)) (node (lf 101167352037526) (lf 133606435250403) (lf 15369175064) (lf 101167352037526))) (node (node (lf 14429708439) (lf 12953460897) (lf 134156727894226) (lf 138550679928886)) (node (lf 319523) (lf 1728595) (lf 3178773) (lf 138553095848026)) (node (lf 96768768688294) (lf 51133398278171) (lf 3318163) (lf 96768768688294)) (node (lf 136901614297269) (lf 6913024039) (lf 123155772080156) (lf 136901614297269))) (node (node (lf 50031738724379) (lf 127007486189767) (lf 134706483601589) (lf 113262583201856)) (node (lf 88859811084653856798556166) (lf 7852466261) (lf 3162407) (lf 16644874360)) (node (lf 12550840499) (lf 68725718605909) (lf 3391859) (lf 12550840499)) (node (lf 103916399648923) (lf 1049465172316979368) (lf 123155906297886) (lf 103916399648923))))) (node (node (node (node (lf 2617434119) (lf 103366643826842) (lf 59930564976683) (lf 10604118046)) (node (lf 102815008792731) (lf 126458200129735) (lf 1693419988130267224) (lf 126456722931776)) (node (lf 100067236446375) (lf 14832836821) (lf 3326251) (lf 133056342933606)) (node (lf 16308953267) (lf 105180088500219139439820828) (lf 3309941) (lf 16308953267))) (node (node (lf 1269911) (lf 106115557187765) (lf 139104127639725) (lf 11677491246)) (node (lf 8117288054694580748428) (lf 630859) (lf 1711436585662906428) (lf 119860592590926)) (node (lf 102816082665643) (lf 118211594469526) (lf 3522881) (lf 102816082665643)) (node (lf 1499191) (lf 9298167940976408625308) (lf 85772107743256) (lf 1499191))) (node (node (lf 30238650327047) (lf 175926223011896) (lf 925801) (lf 113261912113206)) (node (lf 123705863954589) (lf 13893189830) (lf 3162371) (lf 14362214486)) (node (lf 11879686285) (lf 136903762043081) (lf 3359063) (lf 11879686285)) (node (lf 35737953558569) (lf 860261) (lf 136349643374616) (lf 35737953558569))) (node (node (lf 10330573028832560988180) (lf 811075) (lf 68727597867123) (lf 119859250413626)) (node (lf 434221) (lf 133605092925651) (lf 3490077) (lf 15033303136)) (node (lf 106114751783081) (lf 121510733439179) (lf 3514795) (lf 106114751783081)) (node (lf 136901614297257) (lf 127008828350631) (lf 133051376877596) (lf 136901614297257)))) (node (node (node (lf 2885902347) (lf 35738222026805) (lf 129758144512202) (lf 11677319203)) (node (lf 120409073885339) (lf 127557845983430) (lf 16712114409) (lf 136352327729216)) (node (lf 3825541159) (lf 16443416725) (lf 3424567) (lf 133056611369066)) (node (lf 7852171315) (lf 123709890977949) (lf 3408249) (lf 7852171315))) (node (node (lf 1728667) (lf 103916399665309) (lf 925799) (lf 123156980039726)) (node (lf 157232243359766) (lf 893005) (lf 16980549821) (lf 126457662455886)) (node (lf 102266259734699) (lf 66526963769431) (lf 3227973) (lf 102266259734699)) (node (lf 1396146124410372118) (lf 15101305049) (lf 102264782405656) (lf 1396146124410372118))) (node (node (lf 10671562903) (lf 12953559225) (lf 1666395641519816786) (lf 12214640694)) (node (lf 106113677893785) (lf 7584096335) (lf 3326211) (lf 123159932829786)) (node (lf 15906218125) (lf 136904298930377) (lf 3539287) (lf 15906218125)) (node (lf 66524279136281) (lf 1908965) (lf 100066027552796) (lf 66524279136281))) (node (node (lf 7969822190145161576596) (lf 1876169) (lf 112434676543674628493180980) (lf 126456320278586)) (node (lf 1876137) (lf 16309199059) (lf 3490079) (lf 15436914790)) (node (lf 32439284441139) (lf 120960977551514) (lf 3309923) (lf 32439284441139)) (node (lf 136901614182553) (lf 127008761233574) (lf 100066161770526) (lf 136901614182553)))) (node (node (node (lf 113811198828687) (lf 68723570860085) (lf 129207784521898) (lf 13825064995)) (node (lf 14698373275) (lf 120410416455883) (lf 16712016089) (lf 14630469699)) (node (lf 15637749927) (lf 1540279456911474758) (lf 3391803) (lf 16643981424)) (node (lf 12685058227) (lf 121510733389981) (lf 3539321) (lf 12685058227))) (node (node (lf 1243039680132513813) (lf 139100906021021) (lf 876623) (lf 128654538260526)) (node (lf 19193389078) (lf 13758980237) (lf 1139544861982818492) (lf 136353267253326)) (node (lf 4094009387) (lf 53332287332377) (lf 3162439) (lf 4094009387)) (node (lf 828762948696850582) (lf 1859683) (lf 117657945423896) (lf 828762948696850582))) (node (node (lf 118208171548823) (lf 106115288670369) (lf 134706483716307) (lf 12214730806)) (node (lf 1008894837821505688) (lf 794701) (lf 3547567) (lf 14630649946)) (node (lf 97318524510351) (lf 9150593986187843240088) (lf 3490139) (lf 97318524510351)) (node (lf 66524279021593) (lf 7047274567) (lf 113260167282716) (lf 66524279021593))) (node (node (lf 32437673631771) (lf 1630279) (lf 136905641320629) (lf 136351925076026)) (node (lf 125356406571176) (lf 16309248211) (lf 3227941) (lf 1876080)) (node (lf 102816619602099) (lf 53332555817037) (lf 3162479) (lf 102816619602099)) (node (lf 1414163272303001626) (lf 13282160193960349040680) (lf 113260301500446) (lf 1414163272303001626)))) (node (node (node (lf 1237141) (lf 68723839311925) (lf 68727060930637) (lf 917539)) (node (lf 10478164998020038606868) (lf 119860593524939) (lf 1121530463204868280) (lf 917571)) (node (lf 1400875) (lf 118761685926086) (lf 3375425) (lf 138555109113976)) (node (lf 12685058197) (lf 139103322218701) (lf 3391869) (lf 12685058197))) (node (node (lf 1237015) (lf 9298023808193998979228) (lf 647215) (lf 138550143057966)) (node (lf 87971601760398) (lf 647243) (lf 2040033) (lf 14362124374)) (node (lf 12684992683) (lf 119311441764505) (lf 3244363) (lf 12684992683)) (node (lf 100617260679318) (lf 128658297356515) (lf 126454038577176) (lf 100617260679318))) (node (node (lf 14429905047) (lf 869298094524989600) (lf 134156727894194) (lf 105565599039546)) (node (lf 352291) (lf 50033618231379) (lf 3277077) (lf 15033213024)) (node (lf 96768768688270) (lf 1558296054712647754) (lf 3375457) (lf 96768768688270)) (node (lf 106115288719529) (lf 6912794663) (lf 15369207836) (lf 106115288719529))) (node (node (lf 32437673615371) (lf 127008023060679) (lf 9298262528114529304756) (lf 117660629778496)) (node (lf 100617059377319) (lf 7852433429) (lf 3211559) (lf 16912449637)) (node (lf 133603213615283) (lf 68725718605853) (lf 3424627) (lf 133603213615283)) (node (lf 103916399583387) (lf 1117020815994978472) (lf 10604027934) (lf 103916399583387))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ada390c2f1063d 0x1c8e38b86eb059e 0x1c9621784310d5d 0x9ec393c2f5063d) (w 0x1cae14c82750e53 0x18d638284330c69 0x1cb6217843d0c71 0x169427446358c6a)) (q (w 0x2cc398c51f0e5f 0x1cd602983228e67 0x9d414c840f08ae 0x12ac1e9847904f6) (w 0xce42df47378652 0x1cee2d2851e8e73 0x170a39ec7310491 0x1cfe38b86e70672))) (q (q (w 0x149a3a0c0830165 0x1d0e125852789ae 0x1ce638487390dc5 0x13bc12584d50a49) (w 0x1cfc21787388e8b 0x12e414087370e8f 0x164c2c847378976 0x1c9a3a5c5230e93)) (q (w 0x19a2393c3290e6e 0xef41f447378106 0x1d3e21786e28e9b 0x9d23a8c053064d) (w 0xa6439583498692 0xf4c3a88457081e 0x1632395c4790956 0x1d4624580b70e5e)))) (q (q (q (w 0x16443a9c5930ac5 0x1b4c041866e8eab 0xc9c01484628eaf 0x1cbc2af475985ea) (w 0x122a3aec0b70eb7 0x10bc38b86570396 0x2dc27484d90b1a 0x1d7c21786068ebf)) (q (w 0x1d862d2858c8ebf 0x16fc30181d50ea1 0x17402f875f0e12 0xef422b8327007e) (w 0x12e4232872b0eb2 0x169428a472b8e4e 0x1d6616c87048ea3 0x92a3afc2d90c0d))) (q (q (w 0x1d8e2c884d30a46 0x195c0e587658916 0x1d64232842f0e2e 0x148a3b3c2810972) (w 0x4b431a47698b26 0x3dc09481088ed7 0x1db60df81bb022a 0x1054140876700be)) (q (w 0x9ec13a82990956 0x1d3c373476787a6 0x103c22c87670e9f 0xa0413d82750532) (w 0x12ec1e987270e56 0x1c9e23d84790956 0x4a4395c187020d 0xfbc1f4811701ee))))) (q (q (q (q (w 0x10cc315476784fa 0x45c07b81290edf 0xf4c13e83ef07d2 0x1dce21786c28ee3) (w 0x1044363847b0ee2 0xf4c23c829904ea 0x1dc62558727081e 0xda23b0c7610a15)) (q (w 0xef43b94775853a 0x1c9e39386c70ee2 0x6ea3b8c277058d 0xa0416347778382) (w 0x1dee08b83fe8ef3 0x1c3425d82d90dc9 0x6ea3bfc7270efb 0x1c323c0c051030e))) (q (q (w 0x1e16372878385b2 0x2d4278c4d709e1 0x58a3c4c0830f0f 0xb64375478b825a) (w 0x1e3e0c281ba8f1b 0xa741b48457081d 0x1b5a22bc4ad0956 0xdec2f2479185b2)) (q (w 0x1d8c24447938dae 0x1c5c219863c8ec7 0x41c0dd81c10ec6 0x45c01580f70252) (w 0xfa41f7846307e2 0xa6413a827d0ece 0x11941e983bd081e 0x12ac23d84790972)))) (q (q (q (w 0x1440c3876c8ec7 0x72c2df86530ecf 0x1b8c197876503aa 0x12e423283d30e12) (w 0x1e563b1847b0976 0xb6432b87670b85 0x11ec1e981d50396 0x10bc38b47678ec6)) (q (w 0x1e5425c87670f2f 0x1e6625c87968ecf 0x17923cdc04b0e81 0x2140fc879d8426) (w 0xf7c18d479f80ea 0x1e7c060803f035a 0x1e7e3cd8607002e 0xfc02d87410c0d))) (q (q (w 0x1e7c32b81870eda 0x47c36b86730c6a 0x2fc01380bc8edb 0x1dac16c876c8f3f) (w 0x13a428585150a8e 0xcbc245858d09b2 0x11941e987670f32 0x1e543b1845708f6)) (q (w 0x62404882068a2b 0x145421786e68ec7 0x17c228ac7950976 0x19ca3b3c5ed025a) (w 0x1db6334876b85b2 0x57c0b181130215 0x1d923ccc0170f2b 0x1e8602d81bb0382)))))) (q (q (q (q (q (w 0xcbc3d087990c69 0x1d3c23282d90e2e 0x6ea3ccc4bb0972 0xfc0dd47a180a2) (w 0x1e9604180b48f47 0x72c2e187a10cad 0x163424581c103aa 0xcbc3d284e909b2)) (q (w 0xb6438b86d70c0e 0x1db425d84b90e9e 0xef422c82050f32 0x12ec23285150822) (w 0x115c255877f095e 0xb6434544578efa 0x12f422b84598d06 0x10d438244578976))) (q (q (w 0x24c1b644e9885a 0x14262cc85088a2b 0x9123bec1cb0351 0x674240477f842a) (w 0x1e8602080b68f33 0x7d43d3c7510a3d 0x1eae10a82470f53 0x1a0a3d6c0cd017d)) (q (w 0xfaa3d7c0cf01a2 0x11cc23047b1820a 0x92439880b68f67 0x167c2d085608f6b) (w 0x1ee611b82068f6f 0x2f23ddc057017d 0x3442fe47bd802e 0x188400b86468f7f)))) (q (q (q (w 0x15962b385648f83 0x134c28747c38a4a 0x167c2d0852089a7 0x15423e2c2490a1f) (w 0x1f262af87c78b4a 0x145a3e5c4d50a31 0x1f3627585178b42 0x16723e5c7cb0aad)) (q (w 0x134429a47cf8f8e 0x9d23e8c4fb04d2 0xdba1cfc39f0736 0xd223e9c395052e) (w 0x5c3174349867e 0x169428547d58d52 0x1f663a5848a8faf 0x6b43edc7d70a3d))) (q (q (w 0x1f7e0b681f68fbb 0x6b43f0c4d50a21 0x164c2a547e389de 0xc6c3f3c4ed0fcb) (w 0x1fae2d285468fd3 0x134c27647ed8b1a 0x13bc3f081ae8fdf 0x19240e586ca8fe3)) (q (w 0x4140df47f38cfe 0xe561ca82748feb 0x1934324832f0cb5 0x1fe63f5855e8fef) (w 0x13ba3fdc5a10b3d 0x1cec2a344d589aa 0x1a0c0e586ea89df 0x5c0af45478c9a))))) (q (q (q (q (w 0x1ffe36080f68ffb 0x3da400c52b04d1 0x10c42fb48038e02 0x10c433e48058c0e) (w 0x13ea404c68b100f 0x812268c0e909a2 0x49c27dc209005a 0x203602780ba9017)) (q (w 0xf4c22f480f8122 0x81a409c3cd1023 0x1f0c1244815845a 0x20661798322902f) (w 0x105240dc12d02b9 0x5c060481d825a 0x20861de8410903f 0x1524411c5a10aa5))) (q (q (w 0x209e1de8462904b 0xb2a414c7ef015d 0x13c4057482b8502 0x20b600c82ca815f) (w 0x1812417c7e9016d 0xfb2418c607085a 0x4140b14833820a 0x85410985ea906b)) (q (w 0x19bc10985e0906f 0x1734112863e9073 0x20f63a280b69077 0x20fe2ee80790d9d) (w 0x21061e683d308b9 0xa6409484290825 0x210e17483228827 0x10bc386433f867e)))) (q (q (q (w 0x1dc2f04845886a 0x6ea423c66f0c06 0x212e02888498306 0x213638684390c71) (w 0x2134219842d0c6d 0x1bb41bf86ce909b 0x53420a484f8bba 0x147c1254851827e)) (q (w 0x164c2bf485389b2 0x15ee2d2857a8aff 0x30c05d45938a3e 0x91a42bc05710ab) (w 0x216e25388598a1e 0xb64363485d844a 0x6540cd820690bf 0x163e3fd858e90c3))) (q (q (w 0x218e12387a703ed 0x182a432c3390915 0x16842be486788ce 0x219e433860c8afb) (w 0x131e26484c70005 0x1232264c46708a5 0x4ca3b0c1ad0ec2 0x8541244869827a)) (q (w 0x1f163e284a690d7 0x171a285c8530a15 0x7e2429c1c90396 0x21be123886d8f4e) (w 0x21c631081cb0c49 0x219226bc4d70a35 0xf341e0451b839e 0x21963a8859c8783))))))) (q (q (q (q (q (q (w 0x92a439c2d30dcd 0xb6435948758396 0x21e616c85c290ef 0x115243dc1cb0be5) (w 0xe441ca487d82e6 0x1aa21cac3690723 0xac05d487f90ee 0x220e41481aa9103)) (q (w 0xc82442c1cf0082 0xdb2190c34900a6 0x5140af4887812e 0x44c0af4889827e) (w 0x22360b981f69117 0x2ea447c27d0595 0x1da4123489181b6 0x224e16c87148ed3))) (q (q (w 0x14ae29585990a89 0x2ea29ec5990a79 0x119c35c4545819a 0x225e14e8370912b) (w 0x6b244cc3f10919 0x73c347489b81f2 0x9ec19d8274913b 0xc9244fc3270646)) (q (w 0xdc2450c34104f6 0xecc05d48a385e2 0x42408a81ba914b 0x22a61c58274914f) (w 0x174a455c38b06d1 0xc1c13a48ad843a 0x22c600b82c8915f 0x302459c2890645)))) (q (q (q (w 0x3c40b548b58126 0xcec1a08274916f 0x22ee07581f09173 0x122a45ec3891151) (w 0x119424448bf8666 0x230e08383ea9183 0x12a2462c8a7037d 0x120226cc4d90b3a)) (q (w 0x6fa463c4b50342 0x9c3d648c9830a 0x61410547ad817a 0x1f463e880e89197) (w 0xa0a1dfc3cd077d 0x205c1d648cd8512 0x233e1788322902f 0x18a4468c2d30c71))) (q (q (w 0x2356185845c91a7 0x203a46bc2eb06da 0xa7416348d98196 0x22ce459832691b7) (w 0x2cc46ec75b0759 0xdc4159836c91bf 0x238e02180b291c3 0xf02472c18508c5)) (q (w 0x5e40dd48e787ce 0x23ae2d084ea91d3 0x2da1a1c3430645 0x91a476c1ab0fde) (w 0x1f6412348ef844a 0x23c604a82068fb3 0x13661af84d90aa1 0x154a479c40d0415))))) (q (q (q (q (w 0xd3413a48eb91d6 0x75412548f586a2 0x6640d0820491ef 0x23ee03b80b291f3) (w 0x238c02183310fd1 0x23fe140832691fb 0x1182480c37906c5 0x222c0b1490388ae)) (q (w 0xd843e483ac9117 0x133c28e85408f93 0x103a482c003052a 0x242614c8907884a) (w 0x2f2485c18508bd 0x11d41ff490d8112 0x1f863f0854c921f 0xeb23f7c7ef0355))) (q (q (w 0x2da2a5c54b0ea6 0x2ca3a9c3190fce 0x244602587e98fd2 0xeb229ac53504d1) (w 0x167e2cf85a10ac2 0xc8a489c3790946 0xa4191491580be 0x246628784a8922f)) (q (w 0x153248dc4bf0c5d 0xb3c314454d8ace 0x144e2948512923b 0x2ea294c21d03ed) (w 0x1da42c8491f8196 0x1da61eb831a8b23 0x3ac487872b07d5 0x18cc138842b077a)))) (q (q (q (w 0xef422e847908c6 0x1d6c05a472b8c6a 0x248608481b8921f 0x4ba491c2d30c51) (w 0xef423184170312 0x9d415a84290c6a 0x18ba395c6330e56 0x2ca492c63905b2)) (q (w 0x15742c349278096 0x24a6134846f0a66 0x158e2b187e50631 0x3da495c02b0375) (w 0xc1423b82750852 0x10a40978416925b 0x117a497c275056a 0x18b2498c47702f6))) (q (q (w 0x18fc489893385ee 0x1cac20c846508e6 0x24d6018845e88e7 0x1cac31a83bd08e6) (w 0x14bc13444739236 0x18ac2c5832b0a5f 0x18a414a82810a7e 0xd7c1b084310022)) (q (w 0xa941f485a50aa2 0x128c13a83fb0b3a 0x189c2328305125a 0xb7420c84010c62) (w 0x18fc1bc8635077a 0x14fe319872b0972 0x14fc22f80310e55 0x11cc31c8635077a)))))) (q (q (q (q (q (w 0x11ce39589331236 0xfba29fc28307d1 0x81a2d2c3e90ef6 0xc422f84810342) (w 0x9d44978425005e 0x18d431983bd0e56 0x11ce39582ef08e6 0x18e2395c2ef04e9)) (q (w 0xa6c455477b923a 0xff608b83fc9157 0x1202299c53304d1 0x246e22e84630332) (w 0x9a248ec1d5048d 0x159c2ab452b8a56 0x154639d85508aaf 0x1dd239dc04b0355))) (q (q (w 0x8ac103492d8712 0x3ac1ff88c2925f 0x24ce0c4812f030e 0x18cc231845d08ea) (w 0x12ec25f891a926f 0x20841de8633126e 0x24ca49bc4730c6a 0xa0418f49338c66)) (q (w 0x208423a89329273 0x11cc1de845d08c6 0xa643bd49338c6a 0x24dc317893304ea) (w 0x18d41de840f0c66 0x7543ec462f88e6 0x168427580b48ef7 0x72412545538aa6)))) (q (q (q (w 0x11fe1e9847e9267 0x12023ccc3d30f31 0xf3c1ff448187a6 0x10ae1e8842a87ff) (w 0x492463c30b118d 0xf1c1fb412581be 0x11be1e5846e87ef 0x11c214ac2630529)) (q (w 0xf2c23644718796 0x386070817488db 0xb920bac3c90845 0x37407e42e584ca) (w 0x9e6130827881fb 0xeea1dcc0e30771 0x14c19f40e381c6 0xeee1318904867f))) (q (q (w 0xa211c4cd0005 0x132c00144cd899e 0x132e27980e88007 0x3a2267c4f501d1) (w 0x13e407444f389ee 0x13d6296826881d3 0x1102134c53104d1 0x168427244418aee)) (q (w 0x138e2b384e289cb 0x15aa273c56709cd 0x166429b44f78b32 0x13f62cc84fc89f3) (w 0xa220c5990881 0x166c26740038b36 0x13d62cd84f4899f 0x14ba279c58b09e5))))) (q (q (q (q (w 0x15e42b6452d8b16 0x9a62bc82688a5f 0x14ca211c55d0845 0x147428145318aba) (w 0x141e28e85068a07 0xee2266c51d0999 0x99c07143b984ce 0xee61e283b881c7)) (q (w 0xf0a071c3c501c5 0xf4c46343c3879a 0x14ce29382488a3b 0x684097802f040d) (w 0xc422f848101e2 0x1cac13884bb097e 0xef4410862f0c66 0x14a229bc63508e6))) (q (q (w 0x20c471452980fa 0x34406385ab0bda 0x159e43586248abb 0x23b22b5c213048d) (w 0xfcc3e8456d8082 0x81c09f813087e7 0x15e601785778416 0x162e24587ed0631)) (q (w 0x12322ccc043016d 0x1e4493459b8e92 0x231e18188d48b43 0x235622f830508c5) (w 0xb1a482c04b11d9 0x23ac1b249378546 0x88e11184d09277 0x92249ec2910591)))) (q (q (q (w 0x14dc426493f9076 0x12a43e783628a6f 0x250610e837f00fa 0x34431288f70b55) (w 0xa0441648f781a6 0x251628f82489287 0x1d2e125874b0919 0xfb24a3c2dd08c1)) (q (w 0x252613b83f101f2 0x6ea4a5c55306c5 0x1dda4a6c18700b6 0x1f3c1b0477782da) (w 0x253e22184888f9f 0x2ec13b803f0639 0x1e41db85ed0b4a 0xb8c1b0844f00ea))) (q (q (w 0x24e449149518c66 0x1f1c2bd89510c56 0x20ec253859d0fd6 0xdcc26183b10c4a) (w 0x18ec31e84670b9a 0xc1c31c863f0a6e 0xe24316839d0606 0x18d431982750736)) (q (w 0xe6e022858a8607 0x129a181c4bf0605 0xe7610e807d0f9e 0x129c294844d06c1) (w 0x1f3e39882468b17 0xc64277c4ef0495 0x17b419981d50086 0x34406386250b56)))))))) (q (q (q (q (q (q (q (w 0x1064207492381a6 0x113c2518291076e 0x1f1c2bd87fb06be 0xed24a8c51f0a42) (w 0x254412449538606 0x248c2e6883b06fe 0x189431f846712a6 0x18f417184c30976)) (q (w 0x1f124a8c5370c76 0x2556233837f044a 0x105c4abc1430855 0x18924adc40f12b3) (w 0x250c31a495d92aa 0x25742e680c712bf 0x12ec31f895311a6 0x18f44a8862b0986))) (q (q (w 0x234e42685370c76 0x1e8a4a8c0450631 0x45408447a382da 0x18840dd81bf0b4a) (w 0x11413b816d076e 0xc5c229844f007e 0x16343f5857b0632 0x18fc0ea84670916)) (q (w 0x18f426184bb0c4a 0xb8c1a685ab0652 0x9d4469833b0c56 0xd3629b863b0c66) (w 0x1d4a1cdc1cf0735 0x15d2469c3330086 0x4ec4a9c1750a62 0xf6e1ed844e92c3)))) (q (q (q (w 0x18a417687751099 0xc0c319827511a2 0xe72181c34d0c5a 0x107c3e8434d86fe) (w 0x14ec13c439d8842 0xa744ad441f899a 0x256e03a89268fa3 0x162a4b1c2dd0645)) (q (w 0xc0a2c5c37f00fa 0xdfc1b04303897e 0x15fc2aa496580f2 0x15bc1be85308aff) (w 0xb9629582e486fb 0x1152295c0570645 0xb741af4967876e 0x25ae3fd84a292d3))) (q (q (w 0x25b6192802b063d 0x246a4b7c3b908a1 0xef42074971877a 0x12340c8846e92e7) (w 0x11e4173845c92eb 0x25d64ba848692ef 0x129a4bcc47b08bd 0x9b4317497b8b3e)) (q (w 0x2da317c63312e2 0x140407e497d807e 0x50c135842a8a03 0xef44b9841708e6) (w 0xfbc14583ea88e7 0x118425a820692ff 0x260e02580b69303 0x205a2b1c5630759))))) (q (q (q (q (w 0x68424049858426 0x26261c283ac930f 0x61431081cf0355 0xe4019498b82da) (w 0x263e017836e931b 0x25a24c8c02d0375 0x18be239862f0522 0x18922bcc0310af1)) (q (w 0x834253493f927e 0xe740e9824492d3 0x12a4253846b08d2 0x24fe47b893e88d7) (w 0x18cc239836712e1 0x8a4095820888e7 0x265613f896c9327 0x91a4cbc1850371))) (q (q (w 0xe4c13a49998382 0xae44ab4397872e 0x4924abc40f082e 0x92a279c4f30a0a) (w 0xcf413a45058382 0xfe41f4433d868e 0x26764c783689337 0x241a4cfc08d06d9)) (q (w 0x60c0df49078536 0x268e0d0847e9343 0x269613682710605 0x205a4d3c3e30379) (w 0x12744d349a9842a 0x269e17b8462893b 0x2ca4d5c7430ad1 0x61410349ad8082)))) (q (q (q (w 0x11dc0bf8460935f 0x26ce49a845c9363 0xa044dac299058d 0x26e61488770936f) (w 0x8742c549bb862e 0xc5c4dc835e8b17 0x26724dcc7eb0f8e 0xa041f449bd92ae)) (q (w 0x270614b8778937f 0x21324e1c2971339 0x271e31a89c5936e 0x107a4e4c29904e9) (w 0xd7c1b080090022 0x4ba20fc319062e 0x1cbc3d049cb8286 0x200429e8294939b))) (q (q (w 0x11540c78470939f 0xcc44a849d1889e 0x4600889ce92a3 0xdba4dec29d1379) (w 0x2413c49d3872e 0xc92004c319062e 0x275649c82810056 0x119c24384430945)) (q (w 0x107e171841e93af 0xb1a4b6c27b12d9 0xa743bc49d984fa 0xa744c7877493b7) (w 0x1ede3db84a6931f 0x129a4eec90f0759 0x1d541d649df88ce 0x128c2c784868eab)))))) (q (q (q (q (q (w 0x163e2338445088e 0x26e24f0c0750169 0x161c23649b985c6 0xacc45749e38a62) (w 0x64c17e89e28567 0x245617a891485fb 0x128a4f2c47508b9 0xdc217ec4a905fa)) (q (w 0x25a24f3c2f7012e 0x23743d2496988ca 0x27ae17a832293d3 0xd56135827106a9) (w 0x6ea4f6c1890415 0x1f1c20f49ef8f32 0x107e1d6855f0fd6 0x25a6103896908c1))) (q (q (w 0x18be3e3862f0c69 0x117a4f8c5310b0d 0x1d0431149f382da 0x263a4c5c0431316) (w 0x263c42649f586e6 0x27e6176836c93ef 0x24e24cfc2f7133d 0x9c47f49398056)) (q (w 0xfe414749fb805e 0xfa414685a4851f 0x266e13e899a93fb 0xc5a4ffc2e30631) (w 0x119c3ec4a0185c6 0x16342ce89d69407 0x26e646886291372 0x22c502c189040d)))) (q (q (q (w 0x83410a8623140f 0x10c17187529413 0x283602d80ba9417 0x283e1af88250639) (w 0x22e2416c27b1059 0x18cc4688629138a 0xa641e149c5924a 0x284613585a5058e)) (q (w 0x188c0e0884b10e1 0x159e31285670496 0x10b44eb837d0771 0x15f43fd858d089e) (w 0x9dc50085490fd6 0x119c22482a51422 0x1d921bec2e307aa 0xdf447a85ab03aa))) (q (q (w 0xca431a89c50c56 0x234431486270c62 0x18e426186250c66 0x249425f863d08ce) (w 0x156429385668c67 0x18a4163829106be 0x18d413e862d11a2 0xb8c4dc83330b56)) (q (w 0xe84181896d0c56 0x18a431983b506e6 0x18f4261863911a2 0x159e3168925097e) (w 0xa2449b874d0c69 0x9ac4688629051a 0x11aa319c9250a6e 0x18bc28f859d1412))))) (q (q (q (q (w 0x183c3138631126e 0xdcc135863d0c72 0x18943168633076a 0x159c31d85370986) (w 0x12fc46886290c7e 0x9f431a446b924a 0x159c31d853708d6 0x18fc49288d10c52)) (q (w 0xccc4ea862a88d7 0x18a4233848b0c6a 0x12fc31e81d511a2 0x159e49284c30c4a) (w 0x188c03a835d12d1 0x1574471898b05ba 0x14dc416862b1246 0x1fec3a485670c76))) (q (q (w 0x1484291872f0fae 0x23dc2f685ab0a3e 0x11ac1d980c701a2 0x18fc46886290c5a) (w 0xece49284bf0c7a 0x24941d9838f13ed 0x18b21d9c8d10c52 0xecc26185cd12ba)) (q (w 0x18fc49284bf0c7a 0xc0c13e83c088d7 0xa741c582c712ae 0x1124235884d131e) (w 0xc0e4688629124a 0x2132235c4730c69 0xa3414486350e9a 0x2494181863b0a6e)))) (q (q (q (w 0x106c317863688e7 0x147c29087fb0952 0xe941bf83b5127e 0x173431f89a50c5a) (w 0xc0c31d853704d6 0x20ec25f863d0c72 0xecc49284c30c4a 0x9ec39043a588e6)) (q (w 0x2694235898e8767 0x18ec49283a5097e 0x213446886290606 0x25ea181c9250976) (w 0xadc00a43a5870a 0x106e03e8360856f 0x10aa235c3bd0b49 0x11ce255848101e2))) (q (q (w 0x1932255c2d10c8d 0xb6432b453785b2 0x159e1bc89a88abb 0x191c2d5c2d30cad) (w 0x183e042880c8bdb 0x147c43546238186 0x18b623086588c53 0x10cc32b462f88ca)) (q (w 0x18ce2d587c08c63 0x18ca31bc5370cad 0x130c31b46338c62 0x10c421987c08c73) (w 0x18fe0ea865a8c7b 0x216a3b2c9550c95 0x16b40ea89550c5e 0x1f06096820a8c5f))))))) (q (q (q (q (q (q (w 0x105a416c2130491 0x12ec32e483b877a 0x21c61bd837f0c9a 0x18ba468c91910d5) (w 0x1e7c016802f0196 0x2142e78871044a 0x197425f865b0c66 0x193426186430976)) (q (w 0x18be049864b0aba 0x122c23284670c59 0x1924199802b0052 0x93429187490182) (w 0x16b425f865b03aa 0x12ec32e82250196 0x31c2e786390c86 0x174319862f017a))) (q (q (w 0x18b6319862f0182 0x18da317c42d0cad 0x1fc266462d8c5a 0x854436886a8c67) (w 0x1e7e10682488c73 0x91a211c0810845 0x82a0e8c20f03a2 0x3da438c209032e)) (q (w 0x119c22748f78ca2 0x18be31786549247 0x17bc3a68a0b0cb1 0x195c217863d0ca6) (w 0x191c163829d0c96 0x16b432482cb0c5e 0x157432683510682 0xa3414485ab0c8e)))) (q (q (q (w 0xdec3e443518652 0xc24180845c8c7b 0xc044da82748603 0x282c2d64937877a) (w 0x194445c88f50c92 0x24dc32c85370652 0xd44328842f0ca6 0x236c325862d0bde)) (q (w 0x9c42f686570c5e 0x9d44da85ec8a6f 0xd44328862f0a6e 0x14de096820886a3) (w 0x190249bc3bd0601 0x36403547898f12 0x24c02780c0927f 0x239e22488e692ab))) (q (q (w 0x1f0432587890a9d 0xc401782f7062e 0x194449b897105ba 0x18b42f782770652) (w 0x10cc31084bf0976 0x10bc32982810c92 0xd442ae864d0cae 0x16b40ea848a8f13)) (q (w 0xdf43f588f50b1a 0x193c32286511402 0x130c32182770652 0x10bc32982810c92) (w 0x196423383510cae 0x196c25d865d0f12 0xd462ae864d097e 0xebc1a8898f0c95))))) (q (q (q (q (w 0x12921a8c55d0c9a 0xc1c454437d880a 0x5844348162875f 0x1e2623387b68abb) (w 0x18ba3dbc043105d 0x4041f5435186a2 0xd461a885ec905f 0x21a604380c70179)) (q (w 0x812454c0170595 0xad414f495d82fe 0x25ee20b89698822 0xd5e1ab826d06b1) (w 0x25621acc9f112e9 0x117a4acc973077a 0x5724bac17f08ee 0x52c00a498b8202))) (q (q (w 0x9d200ac0a70152 0x17f23e9c7d304fa 0x26a630389a585b2 0xdb24dcc0190591) (w 0x119424f49c58722 0xfc407c876093af 0xdb24f8c3e907de 0x22d2504c275060e)) (q (w 0x21b412448b580ba 0x65c11f4a0b8426 0x216a509c1451423 0x1f741254a15842a) (w 0xa2414247dd8392 0x1aa2142c3270646 0x118a50bc6e705a6 0x23845044a1985e2)))) (q (q (q (w 0x286e08281bc9413 0xfa41f78117020d 0x287e4fd80ba943b 0x272e20b89cb081d) (w 0xfba510c05d0175 0x9fc13a4a238502 0x289e1408a1c944b 0x282514c29d082d)) (q (w 0x139e0fb851909ce 0x1052515c17308a5 0x6a2516c2910832 0x26fc3774a2f82e6) (w 0xfb2518c3cd079e 0x1f5c0d44a338502 0x12d44d14a358a3e 0x28de0a6842a896b))) (q (q (w 0xc9c191827f1411 0x28e613f83249413 0xc8a51dc2c51395 0x30251ec2e9060e) (w 0x6e251fc0930056 0x290e0de8a418052 0x7d2522c02b08c1 0xb6a0b7c16f042e)) (q (w 0x105a16dc4f50a86 0x198a27ac411056a 0xb3c33e454385a6 0xb443734a478d06) (w 0x292e02583189493 0x19cc30380770bc9 0x17dc16785fc949b 0x291c3454a4f8c0e)))))) (q (q (q (q (q (w 0x294616c8682948f 0x8223acc7590dc5 0x28de27a8411146e 0x2032529c0950415) (w 0x15942c04a558126 0x296630080f694af 0x3da52dc12701ed 0x23543cc4a5d8d0a)) (q (w 0x2440604a5f88be 0x119c1a64a61809e 0x122a531c2e3069b 0x5c08447558eaa) (w 0x299601883708213 0x2832533c97f0505 0xfba534c1bf005a 0xef41f54a6b877a))) (q (q (w 0x29be0cd820494db 0x572538c02f08c1 0x13ea539c119022a 0x4a42ae4a75846a) (w 0xb6437b4a7782c6 0x29ee169871694f3 0x4a453ec4270821 0x49c444820894ff)) (q (w 0x29be0ca8a6e9503 0x179243bc2d110ed 0xdec2f54a8385b2 0x32c05f4a8586f2) (w 0x150e2a18672950f 0x19a2510c0851441 0xbd41424a898986 0xdc447082a09517)))) (q (q (q (w 0x21fc43b88728543 0xba6174827490e7 0x2a142ed83850db9 0x225644a86b490ff) (w 0x81a542c2d90e2d 0x152c4ff4a8d8052 0x2a3e26183a68a97 0x3dc113817d0405)) (q (w 0x55e0ab816502ce 0x105a101c12d12f5 0x11944a3497b825a 0x1b5c16986a6928f) (w 0x213e43f884e9523 0x281243fc4c30c99 0x12f432e4a7194e2 0x28d651a82449527))) (q (q (w 0xdb254ac4e50141 0xde42fd4a97811e 0x10bc47f86029533 0x1d3254dc607100a) (w 0x272a54ec28d0512 0x11dc0c48a590202 0x2a7e1de845d08c6 0xfac16481010031)) (q (w 0x9d452c829907f6 0xef4300847508ee 0x24d613e83bd126a 0x50c4b982990e55) (w 0x24d613e8601126a 0x180449a84f50e55 0xfaa395c27d077a 0x2a7c52c893587f6))))) (q (q (q (q (w 0x9d414c89730852 0x1cac22e847508ee 0x1cae13e83bd0c02 0xd7c1b0832d0021) (w 0x16743f587c7062e 0x2ac2e5837f0946 0x17d417b802f0bf6 0x68416e85f90bfe)) (q (w 0x944d984650902 0xaec212860d1236 0xa644b984190572 0x10043008271054a) (w 0x4630582bd077a 0x172a196c4330c0d 0x25040a7814d0156 0x167630684190856))) (q (q (w 0x4a454fc3ff1185 0x46c0b04aa181d6 0x2964097810107d6 0x17c42ce88211542) (w 0xb140c48187005a 0x11e42fd89590522 0x11743ba847d061e 0x9d446388d505de)) (q (w 0xa0413e872b0022 0x4613b83bd0c02 0x201223cc4bb1349 0xccc1cd40118022) (w 0x167624c81bc8737 0x11ec1ff826b12b1 0x231e23b89b28e57 0x2964463872b1365)))) (q (q (q (w 0xfbc08b81430816 0x1cae008874d077a 0xac4d2c1bb1439 0x11ec300847d1236) (w 0x231c4d98199033a 0x2a2551c3bd0022 0xdcc1bc85cb0f7e 0x1efe1b2835f00fa)) (q (w 0x1bc2fe80d50be5 0x1224194832f0396 0x1efc2aa8749090e 0x17ec2fc839b0b52) (w 0x1d9c17b82f5005e 0x6ec2f78aa302a2 0x246c30682dd0056 0x6840ce81a308f6))) (q (q (w 0x182c232847d0332 0xef430088c71366 0xa44008874d07e2 0x269206ac72b12e6) (w 0xc1422d8481092a 0x45c06a8a590252 0x441f7802b0e9a 0x1284018845f077a)) (q (w 0x61c50e41a3877a 0x11e623c860688b7 0x116c23181a30c1a 0x45c06a8a590252) (w 0x443a683bd07de 0x9b423a846a81ab 0x246c1fc82748347 0x117452c84270346))))))))) (q (q (q (q (q (q (q (q (w 0x45c30080310302 0x1044008874d07de 0x68e1de80d509ea 0x109e52c84270901) (w 0x109c078847b0855 0x117c46a827507f2 0x35420884f50346 0x443a683ef022e)) (q (w 0x16ea008c601077a 0x1baa06ac32f0666 0x68e06a85c70662 0x109e35e83390b6d) (w 0x1b2a22dc05b14d1 0x1c4a0d1c1a3084e 0xcc435242938526 0xcc42e0446b8b6a))) (q (q (w 0x4430444958dca 0x46c08b81608c03 0x9ac15182c88e57 0xefc08080f68ecf) (w 0xdb442747bf879a 0x141c2a048c786e6 0x23e609688f88a83 0xd40b684650349)) (q (w 0x1fec04f81f7094e 0x27e10e84e50a2e 0x12d21a0c341075d 0xf3c1fe43af8616) (w 0x35606a842687fb 0xb92213c8411235 0xf2c4f142e584ca 0x210613189ce896b)))) (q (q (q (w 0xfca1cec3c90739 0xa7c20743f3878e 0x26960c48a709237 0x273e46a848108bd) (w 0xb224f1c2830e99 0x76407b4a69853a 0x65c0dd4a7183be 0x2a960428a0c9547)) (q (w 0x2a9e02d8187037d 0x22a4143c767050d 0xfac4bf83fe8ecf 0x16c4c88a0c9553) (w 0x15602a80ba9557 0x277a556c12f0821 0x13d42154aaf843a 0x59c07b4ab18822))) (q (q (w 0x1bf407b4ab382ca 0x299e53383ee956b 0x264255bc4bf0d05 0x264602d881f00b6) (w 0x2ae636789ff0d79 0x119c3664abb8dd2 0x130c3734abd8d92 0x8a411380f6957f)) (q (w 0x2b0e01382069583 0x297a562c0590375 0xf345384ac7830a 0x1be4233870094e3) (w 0x1ad2564c0f70dfa 0xf3407b4acb85a6 0x5de0bb80f6959b 0x1c52182c30508fd))))) (q (q (q (q (w 0x1b62567c71908ce 0x196a568c5e706fe 0x29941034ad388ce 0x4b427d4a65812e) (w 0x824119817695ab 0x6141024ad78416 0xc9c14488ae95b3 0xccc4ff48af8646)) (q (w 0x2b76013820a95b7 0x2b7e55881490821 0x6e2570c05f0375 0x40c0bb4ae3820a) (w 0x129a572c1bb037a 0xeb24a3c361128e 0x59c4c547898f12 0x2ba6217860295cf))) (q (q (w 0x2bae30480110c09 0x1d82576c12d15cd 0x1d860e78333008a 0x2b32577c1730355) (w 0x273a578ca6f14e6 0x78c0ef8af3959a 0x2bde35680f695eb 0x2be604180770bb5)) (q (w 0x16de02580410b6d 0x2bee03e80830b95 0x199257ec0790ba1 0x2bfe2d785f10086) (w 0x16dc2d680430c91 0x2c0e37080f69603 0xdb2582c6ef01ed 0x2c1e17888e1115e)))) (q (q (q (w 0x26b2584c04b0359 0x5fc4bc49ad80ee 0x29f60958a7c9617 0x242e56384931215) (w 0x2bd4586c12b15b1 0x1182587c24f03b2 0x5140ae4b118926 0x7241234b1395e2)) (q (w 0x134421084a4962b 0x38c22f857108ca 0x3c09240e3876e 0x6ea007c1f503ee) (w 0x291258bc187148a 0xaec2154a458052 0x28ae1718a2a8577 0x7dc229835d094d))) (q (q (w 0xd7628b857d0ff6 0x2c6610281b102b9 0x245a58dc18508c1 0x3c445d4b1d8062) (w 0x2c7e435867e9177 0x1992590c2d90d79 0x2c8e106821515aa 0x88a592c3810a61)) (q (w 0x10bc363421f843e 0x2c9e25d8b208447 0x2a3405d4b298d9a 0x2cb62618b209657) (w 0x1044558814d09f5 0xe0429a4b2f825a 0x74c2444b318706 0x5c4221842109a2)))))) (q (q (q (q (q (w 0x1fec1ae8749094a 0x119c10a85210a46 0xd760828a4282e3 0x2cce3bf81c10fe6) (w 0x1afc4de86bb02e2 0x90436183b70c32 0xee42b886c50942 0x199425f86cb0446)) (q (w 0x5c636384310d4a 0x1224007846513e5 0x147c3a884430842 0x2ac2210c5230e92) (w 0x7d409a89f3823e 0x74c2104135801e 0x11940c684a501c6 0x4d40b6845f139e))) (q (q (w 0x147c29087510ff6 0x38e10a84a1076e 0x1b0a0c6ca411435 0x12fc11182411666) (w 0x5c407186c883a7 0x141c36286190d7e 0x1b1c11183b90ae2 0x74c0a884bf0d96)) (q (w 0x38e363876f0cca 0xedc0718b2f0edd 0x38e36386c50942 0x2b1c472802b0f1d) (w 0x129c1bc86ba82e3 0x12841db844b137a 0x104c08087fe83a7 0x123c23b827507d6)))) (q (q (q (w 0x74c364845f11aa 0x18ac09a899b02da 0x1b1c21884330d4a 0x128436183b70d82) (w 0xee42b885070d8a 0xe0c59241358446 0xabc234853083a7 0x1a540e984a9094e)) (q (w 0x1b2c10a86bd0d7e 0x14843a887fb026a 0x88c1dc856f0a3e 0x38c43582150d7a) (w 0xedc59740e38cca 0x38e07186c50942 0x38c31584330d8d 0x38c21686c681c7))) (q (q (w 0x4d63f9824a81c7 0x74e045817d040d 0x414554811d0319 0x1b0c1db818d8f62) (w 0x3f2210c4b90446 0x28bc003800f01ca 0x1d443eb8aef02e6 0x1b2439389b2800f)) (q (w 0xedc21886a5000e 0x1fcc32481510d8e 0x1b3425c82410842 0x141c28186c501c6) (w 0x147c11183b90ae2 0x90421087f30496 0x1e07186cd0972 0x3e419a8a2f08dd))))) (q (q (q (q (w 0xfd4554848d0912 0x84410784d1021a 0x148c3eb8749000e 0x186435f824b0a3e) (w 0x1b2c36386c3076e 0x1fcc32484bb0d7a 0x1b3425c82410842 0x14bc2c2857101c6)) (q (w 0x1b1c21682230772 0x1e363876f0cca 0x4b420884b109f5 0x1dbc07186cd076e) (w 0x10b436380070d8a 0x1cac55440078d8e 0x2c84363400f87d6 0x1e003867f0986))) (q (q (w 0x38e0e681c509a1 0x4142ce84991481 0x39621786c30f62 0x1dca111c42d0d89) (w 0x1aea072c0e5031a 0x11142548379137a 0x1fec36684310d4a 0x1b3459182490a42)) (q (w 0x88c25f86bd0972 0x11944d98abc8843 0x104408f816e8897 0xfd420c82fb073a) (w 0x122425284a70916 0x1d443fd87490896 0x91428f85210a46 0x1a545978b230cca)))) (q (q (q (w 0x108436586490c32 0x1fcc59482230942 0x1dbc33f80e50842 0x88e01f80b281cb) (w 0xdcc1bc898f0d75 0x14843fd84450952 0x1a94332821510d6 0x9c3e0439d8862)) (q (w 0x10860c189a107eb 0x1fec3a4894f0949 0x91429085230897 0x5b40dc81c108d3) (w 0x12fc3658abd08a2 0x1b3410a839d0d7a 0x1b0c082857b000e 0x2c9c33286c9085e))) (q (q (w 0x1b0c1de81050842 0xe7631586c5085e 0xdcc1bc87750d75 0x21ac29087fb0952) (w 0x1b2c25f86bd088a 0x115422882dd157a 0x1a94003821502e6 0x11be36686c90862)) (q (w 0x5b4102820d08d1 0x1b2c3f98abd08a2 0x4b416c86bd097e 0x1c366846f0cca) (w 0x1b24324857b0cfe 0x39421786c3077a 0xe7431586c5164e 0x10b4219867f01ca))))))) (q (q (q (q (q (q (w 0x39617b8886800f 0x2c7a1cec8590949 0x11a636680070a3e 0x4d4210c1050841) (w 0x18ac16c86bd097e 0x19fc21784330d86 0x11a433280070a3e 0x1e2168b270d8a)) (q (w 0x1a09ac4fd01f9 0x295c2284007965a 0x1e00386c688d3 0xef4237c1011269) (w 0x251439787a489fb 0x13543d24503842a 0x1d440f45078a32 0x161600b8a688a5f))) (q (q (w 0x101e254840706c5 0x16763fd8823128d 0x139a30cc38b1385 0x18ae10e8077070a) (w 0x106a121c7330485 0x2a54275464986f6 0xbe617c84708d7f 0x11c628f87511119)) (q (w 0xee2360c29d1395 0xbe422a46c389ee 0x13dc2c483b908a2 0x17e217cc4cb09a2) (w 0x20c2ce44cb9602 0x297c0dd458986f2 0x20c3ef85888bf3 0x4f40a484148b13)))) (q (q (q (w 0x1d043d181f68e4f 0x92428f872f0ea2 0x1cbc314476f8106 0x1e8e0c389a68c53) (w 0x27a23efc0ff1485 0x119c2f547f386f2 0x211438148598bce 0x72c2e7484589d2)) (q (w 0x251e26a8982926b 0x8cc47b494f8a22 0x13c44c149a7845e 0x82c09f823e9387) (w 0x1cbc4c14a57840e 0x99418e4abd8a3e 0xb5c29a4b1f84c2 0x71c1254b218656))) (q (q (w 0x181c0088ae89647 0xca403840119062 0x12c3f78926964b 0x2c9e1bc84a68fdf) (w 0x260a214c4290829 0x10b436b4b2991ba 0x2cce4e18568965b 0x2cd621b842d0d65)) (q (w 0x1c5a46fc07911bd 0x2cde1d682d9065e 0x152a59cc3fb07d9 0x18fc2d64b3b86f2) (w 0x22742d845ad90a6 0x1142d4463f90a6 0x23722d4c3131602 0x103a2d0c5a106f6))))) (q (q (q (q (w 0x14e413c489d9392 0x14e613b8a0084f3 0x260a46fc37b11bd 0x1be407b49c98fce) (w 0x2cfe21986b2967b 0x260c3034b41887e 0x2a6654c860c9687 0x2d162f282250e31)) (q (w 0x2d1e2f280790dad 0x2d261948b2906a1 0x2d2e0d7815303f5 0x290a5a6caeb0c05) (w 0xf1c2434b4f8206 0x84c39e43c78796 0x1aec025864a8797 0x13462688b208d77))) (q (q (w 0x128c25382af12c1 0x18d41de884c855f 0x2c86041864092c3 0x2d4601c805100d5) (w 0x29625a9c17f040d 0x17a252cc233045e 0x72c35b4935926a 0x72c55a4b558c8e)) (q (w 0xb8c22a48f791ee 0x52c0534b5782e6 0xfc0d6423d847a 0xdec2e94b5981f2) (w 0x2d761bc841e96b7 0x3da09ec13d01ed 0xb4c38c4b5f87a2 0x2d2a5b1c6b916c3)))) (q (q (q (w 0x13ac276851709a6 0x2d963d286409697 0x1ada5b3c6f701ed 0x19da5b4c5b50672) (w 0x3da5b5c6db0106 0x50c4b946d18da2 0xe142f24b6d9076 0x6c45544b6f8e32)) (q (w 0x6ec27582228363 0x179204fc077013e 0x5444fb42238866 0x16624fbcb4106e6) (w 0x27dc1d6856909e2 0x10cc38c49f7865a 0x8ec11c86d096e3 0x1b5c3f986728da3))) (q (q (w 0xcc44fb84330e32 0x1f9c3a049f7897a 0x5c25bac9ff16e7 0x2c3c4904171877a) (w 0x1304426818502e2 0x2b0a0b8c9f702a2 0x2b340bb8ae5044e 0x35c12f4921879a)) (q (w 0x8a44c98727011e 0x248614e83a91242 0xf04490824f14c9 0x2d04426829d137a) (w 0x5c44fb806502a2 0x1a6c5ae87069243 0x186e369870b0c36 0x1c6436b8b3b0e29)))))) (q (q (q (q (q (w 0x5c4490843313ef 0x5c625e80430662 0x77c0a88b4f0c69 0x20c3e4417182e2) (w 0x2c3e1f383269243 0x2d7633c80830db9 0x21325bbc9fd0649 0x5444af4b7982a2)) (q (w 0x5c60b8800710ee 0x1b1a4afc1d915e9 0x28c45bb47738ee6 0x27f449c4af58502) (w 0x24e61ea82811462 0x2bd2518c1510c69 0xf3c1f44af587aa 0x2dee140832496ef))) (q (q (w 0xc8c193828906b5 0x2df61b989dc86b7 0x1d7a0d8c1b114bd 0xefc563417182e2) (w 0x5c443c4b7f961a 0x2e0e16c8b669703 0x1c64339862b0bc9 0x2e1e3c08b80970b)) (q (w 0x2ab25c4c4330b85 0x8e411d8acd16be 0x1fcc14e86d6955b 0x19cc0a881690e4e) (w 0x97c2198b410e32 0x33c0a88b4f155a 0x23a20b4c1711712 0x8743c447f380a2)))) (q (q (q (w 0x1c542f288e9870a 0x10cc38c86730e2e 0x13045c38169155b 0x2b120b4c151109a) (w 0x21e4197885f163a 0x5a42608329150a 0x5a60a8863502e2 0x1c2c42fc62b0bc1)) (q (w 0x5a43af4ac58cde 0x5a40f0887882d3 0x176a0b4c4bd02e2 0xfaa0b8c8fb0e82) (w 0x5a243cc1030236 0x5a65c081e11096 0x1b1a425c5df01ed 0x21da58ec5c30662))) (q (q (w 0x12543624b5f8596 0x2e064a68168892b 0x2e1e29487cb0835 0x2e260b480c51549) (w 0x21da5c5c4c11559 0x68c03083250502 0x13041d48b8b0652 0x18d45c481691702)) (q (w 0x3245554b8182a2 0x96c5c0c1691702 0x5444b081b09713 0x6c65c081df03c6) (w 0x28c200ec9fb0039 0x7405f41b18362 0x2ab200ec0610176 0x54400e81a3154a))))) (q (q (q (q (w 0x78c0f081690752 0x28c45c481b11702 0x53e0a782ba803b 0x16a20d8c22f03a5) (w 0xa456141d3834e 0xaee0cd8aa283c7 0xd622d4c3c912a5 0xef422e4359878e)) (q (w 0x2a8e06487ba92a7 0x1eb2486c0c51219 0x60c10347ad819a 0x24400e8255155b) (w 0x22fa5c0c169003a 0x170c38b86c7159e 0x2e040488a0c9713 0x3da00ec01d02d2))) (q (q (w 0x1f431e41698286 0x2e0616886b28c7b 0x1b9a00ec4bd0039 0x4e40fa4b8b8866) (w 0x130c00e8b8a971b 0x23e047892e803b 0x17425c7c07d0bd5 0x2ad25c8c66706fe)) (q (w 0x2cf25c9c229044e 0x1a5259ec229044e 0xccc2e04b1f963e 0x1f436946c58d8a) (w 0x2cec3064b958bc2 0x27da5cbc5fb0bfa 0x13b43f28abb05b2 0x2dc5cb86089577)))) (q (q (q (w 0x224c3744abb9576 0x206e07f881a972f 0x186a5ccc1051551 0x19ca30dc431085e) (w 0x1c5438c85e5155e 0xeb42b087fb0c36 0x10c4fb4b9b909e 0x31430d86070b86)) (q (w 0x27de3b981a31736 0x1996332832f0cd1 0x1dca5cdcb9b0ee5 0x17723b9cb9b065e) (w 0x1ba4367866914c6 0x1af63b986ed0d7a 0x1c94382843b0d65 0x27dc4de88768e4b))) (q (q (w 0x4b455847738782 0x26f439249f78452 0x1c4c21a870a94c7 0xf0453186bc9737) (w 0x179404f8606973b 0x1b3204fc7190ce6 0xeb25cfc6ed065e 0x2e8e36b8ba186f2)) (q (w 0x2e9633884350cdd 0xda249cc93915e9 0x1dc0fb436985e2 0xc0a5d3c21d15eb) (w 0xca44b14ba98866 0x2abe1bf8aae92c7 0x1f7a357c4370d5d 0x2ba43034bab83be)))))))) (q (q (q (q (q (q (q (w 0x19cc217866e95d3 0x2eb608f81f48cdf 0x1ffc55a832f1605 0x1d6621787588fff) (w 0x2ebe16e83730ee9 0x1c5c363832f0dcd 0x2ece33286769763 0x17ea5dac0f90ab9)) (q (w 0x249257ccafb15f2 0x2b8200ec4c3003a 0x2b5442249258306 0x97a5dcc255176f) (w 0x21144fb812d15be 0x12f400e83c11772 0x27dc1278bb693ef 0x8a457949f7803a))) (q (q (w 0x265c07f8ac3044e 0x1e3e25e81850f1e 0x1e3c1278b7f12bd 0x744fb84bd030a) (w 0x29c40938b188f1f 0x6341ae8259049e 0x21123c7c01d0f1e 0x6f44fbc1551562)) (q (w 0xf0425e801d02ca 0x9dc5af4ac38052 0x2b0c4fb81b895e7 0xf0425e801d02ca) (w 0x5940bd8b8293ef 0x1d6404f417b82ce 0x9c00f80a5109e 0xb2402d829d056e)))) (q (q (q (w 0x6ec12e84c30e4a 0x5545588acd02b2 0x1e3c4fb817b0372 0x59c0b284bd108a) (w 0x33c35e409f803a 0x10bc38441558ee6 0x26f40aa81598e2e 0x12f426188450e4a)) (q (w 0x53c20841558782 0x28f407b80ab0252 0x35e06b835b04e6 0x33c562842f1709) (w 0xb40bc8a9b01ae 0x264401480310046 0x12f40aa88450e4a 0x2eac04f825f0986))) (q (q (w 0x5b41e0801d0f1e 0x97c570815481af 0x27e06b878f013e 0x1da424340d7830e) (w 0x166427687490fca 0x1d6423285c30e0a 0x264458b87810022 0x74261832f0e4a)) (q (w 0x35c0dd803f013e 0x35c5708a85000e 0xde41718920813f 0x1af436887190e2a) (w 0x2aac4de8ae90c36 0xcbc3b588450e4a 0x12f400382550986 0x1e3c54283c11756))))) (q (q (q (q (w 0x179206bc01d013e 0x9c41878027002a 0x147424081bb074a 0x2c5c0c384650342) (w 0x95410682d90e32 0x27c06b8007065e 0x3da00aca85097a 0x65c5c280d78476)) (q (w 0x1bdc3038ae102da 0x5455584bd05b2 0x1e3c5d5809f04aa 0x61c5704015803a) (w 0x130c00a874e813f 0x541ae801c802b 0x2aec02185c2802b 0x2e745528ae90eb2))) (q (q (w 0x96c4228725137a 0x78426181a3000e 0x12f400a878f0782 0x5561eb859a829f) (w 0x170c2cc87b709da 0x5c00887590e0a 0xefc094815f0e4a 0x12f40c3895f14be)) (q (w 0x1c26181a304b2 0x7400a81c103c2 0x15945d1414f829e 0x122c20985950fa2) (w 0xb6438c8acf16ce 0x211439287470782 0x7640e0801d097a 0x130c00a81df03c2)))) (q (q (q (w 0x1184184835a82f7 0xbd448a818700be 0x130c0a7817b04bb 0x53e542801503c2) (w 0x29423288c70ea9 0xac013801f148a 0x61c12e81bf0346 0x96c0e084c3097a)) (q (w 0xf0c0a0824f03c2 0x4140ae8a710252 0x740a78b9904b2 0x1c420a0c01503be) (w 0x78638b817b885a 0x57453881290282 0x740a781051732 0x50600a81df04b2))) (q (q (w 0x1b920a7c4c30e9e 0x574094824f885a 0x1b9c581814f020a 0x76412c81df0282) (w 0x56261801d002a 0x232200ec81f10ed 0x13120a0c185114e 0x2c9a0a7c0150752)) (q (w 0x6fa12cc3790b3e 0xdec2a5425b8062 0xb741b9856284bb 0x1a139c37106de) (w 0xc3e194832f0646 0x1e4a1d2c9850bc9 0x82a2b1c093010a 0x240a2ccc12d0306)))))) (q (q (q (q (q (w 0x111c3a5459b830e 0x186e5ad86808b3f 0x2ab235ec39906d9 0x16c00e46d1846e) (w 0xe94339401d8c6a 0x2440428563061e 0x743458027005e 0xfca00ec2d9002a)) (q (w 0x166442243a58422 0x7441d243f38c6a 0x1d2428f848d123a 0xdd43d284ed0e5e) (w 0x170c0ea89e906ee 0x1a7c30f80150d16 0x1c521d2c6730dae 0x13a416e82e30b36))) (q (q (w 0x26ec1b245638e4a 0x13ac27688230fca 0x1c9436385630f4a 0x25b413a459b8106) (w 0x240a19fc33f0692 0x24241e0818705ea 0x1b5c1d2859b067e 0x7430387050dee)) (q (w 0x1c9427482d90ce6 0x243a1d2c14f108a 0xdcc1cc83ad149a 0x1c941d2829d06de) (w 0x7430383f3108a 0xcfa1f9c14f05b2 0x2ec448a83c11212 0x1c941f983290e7e)))) (q (q (q (w 0x1bdc0a783a9108a 0xc8c5d8433f85b2 0x8344cc43f38652 0x1b1c29384fb124a) (w 0x21142b18569025a 0x1b5c3c987c9075a 0xe9403a808b012e 0xea4013802f07e6)) (q (w 0x18d400a868b067e 0x1dd20a7c2d9029e 0x53c422872516fa 0xea4013802f07e6) (w 0x1d416c801d0c0e 0x207a00eca85067e 0x30c02a414f80b6 0x1a1c21a8688867f))) (q (q (w 0xfce1978006874b 0x1e922b1c43d0e15 0xc4495459b9276 0x1d2e14480708e8f) (w 0x1ac2357c6af0e05 0x1abe35784350876 0x1c0e016802f08c5 0x1c421b5c29706d5)) (q (w 0x8542c44769886a 0x17c58347738a2e 0x91c3bb81f68f1f 0x2fa3bbc5250a32) (w 0x21b441647d1818e 0xec41b641238246 0x1e6619d87988763 0xba645082e9113d))))) (q (q (q (q (w 0x27f2450c2b51339 0x164c22748a796ee 0x242603a888c918f 0x22e248ec2971171) (w 0x74c26549218532 0xa3e13e828e83a7 0x16d2265cafb0bb5 0x1744f5492b8666)) (q (w 0x145617b851492bf 0x25b6112846710b5 0x190a390ca250e41 0x2e3c36e463f8c7e) (w 0x2cd4218870c930b 0x26ee04183609333 0x19a2475c74111d6 0x73c4f849e9859e))) (q (q (w 0x2c54020873293d7 0x19f421b868893e3 0x1b5421b86a693ef 0x2896290886a93fb) (w 0x266435847738ee6 0x72c3bf46b1966a 0x29c610a868a947b 0x1622542c4bf10e5)) (q (w 0x16b412545898a2e 0x1f8e3f180b29537 0x2aae01c805300d9 0x19ca3cec79d0d15) (w 0x92255dc671085a 0x5fc52d4ac3844a 0x19ca0bfc209040e 0x2ce24f4c66313d2)))) (q (q (q (w 0x1e842e14a5b8202 0x2c0e21f8302958b 0x1ada58ac237140d 0x10dc3884895912a) (w 0x10dc3894b198d6e 0x21942944b398d72 0x21944ef4aaf955e 0xafc4a5486583ee)) (q (w 0x2d6e02f81be9297 0x6fc0e0816d10c5 0x1ba2431c1051436 0x2bc2ac4b5f897e) (w 0x2c040e985ee815f 0x2c063e680b483a7 0x2dde4d9847701ed 0x2bf23f3c7e70639))) (q (q (w 0x1dfa57ec0b30e82 0x20f25bec7a50e62 0x1cc405a4b7f807e 0x1dc5c2c82d1707) (w 0x2b860bc8ae0971f 0xc125ccc1c11079 0x12e40dd83230332 0xc1603b80b48333)) (q (w 0x23fa5cec1190fbd 0x66424f4ba385e6 0xa2c1fe81bc8333 0xd2c0f483250332) (w 0xa2e25d8b968333 0x2c221fec0c90175 0x236a5d5c4ed09a6 0x2adc3474bb78512))))))) (q (q (q (q (q (q (w 0x1a0255bc3330662 0x60c56e4bb993fe 0x25c01582a095bb 0x2ef60ad82ca9777) (w 0x2b6c23387ed117d 0x2efe09687948fdb 0xfba5e0c1e70375 0xb8c1b24bc3820a)) (q (w 0x2f1e4e4831c978b 0x3da5e4c2770f6d 0x190a0f5c1ef03d6 0x7e20f7c5b1008a) (w 0x18fa09cc13b0272 0x20c2cd45ad8b5a 0x18fe17183608b37 0x5c60b88afd0ccd))) (q (q (w 0x19342dd883f13e1 0x10d4372483f8d06 0x2f2e09480f695fb 0xc625aacb550cf9) (w 0x4925e6c3330086 0x4c15482950a82 0x7dc4dd8365026e 0x160426b855703f6)) (q (w 0x49604184550b06 0x1c9209bc829035d 0x16722a0c6b1077a 0xbc4d8482986fe) (w 0x49c11484fa979f 0x42e085815c97a3 0x9d45e9c27d11b5 0xdee1bd836297ab)))) (q (q (q (w 0xd8a45bc0ed116d 0x3da5ebc4a90806 0x1a1a5ecc233045e 0xa43e04687885e) (w 0xdee03e837a97b7 0xaca5eec2d71001 0xa2616482cb0512 0x1b9a147c34f051d)) (q (w 0x41425c84bb003a 0x2d9c0cd81ba869f 0x2f7e07f86f702ee 0x6ec0e08b8311dd) (w 0x1d40fe80910c0e 0x8a4345834f0e32 0x8a65ef82330bca 0x232c1e084111089))) (q (q (w 0x2f7c0a6813f0452 0x23be5568229820a 0x8a40938205005a 0x1c5c567885c97bf) (w 0x6740ee868b134a 0x179438c81c103b2 0x25c36b837f1092 0x1c6407f8bdf16ce)) (q (w 0x22c2f28229069e 0x5145b3422991de 0xd3e0cd815d14e6 0x2d9a00ac4c10029) (w 0x2682424c1db03ca 0x23be02d82298452 0x78c05b820d0f9d 0x23bc30381c1007e))))) (q (q (q (q (w 0x2d9c11481df0d16 0x16c5bf860683bf 0x76434582290382 0xd3c10241d983be) (w 0x6d40d981d9024e 0x2b7411441b38452 0xac1df88e4836b 0x7660968997020a)) (q (w 0x8a40d9815b1481 0x5dc43c884483bf 0x49c37b81610372 0x8a40d981d90786) (w 0x5de0da81df025a 0x4b40bb81051089 0x1d43994177836a 0xfc47d41b38492))) (q (q (w 0x1c4c1bf85e2836b 0xc6c35d85fa8373 0x72c32f41df9402 0x260c30442298cee) (w 0x20c339434f8cb2 0xdf40fa47338dae 0x2e9a1bec5170ff6 0x5cc4d687cf8f9a)) (q (w 0x1f863f08aee90f3 0xccc02288ef8636 0x2bbc3ed877e935b 0x2dfe16e83649483) (w 0x1c3a5efcb830491 0x10bc38a4be1885a 0x5c1a747078e0e 0x57c089878a869f)))) (q (q (q (w 0x142c3be4be3825a 0x21c104477d8396 0x7242b64be5846e 0x2f1e0258bc697cf) (w 0x143e124850f164d 0x2ee63468bb90cfd 0x9225f4cb1d0dcd 0x17f25f5c68b168a)) (q (w 0x4b42084a999532 0x2fbe2a586d697db 0x2fc608a886101ed 0xcc45f9c0450635) (w 0x1ef401380be97eb 0x22240b54bf7802e 0x23ec066860697f3 0x2fee2f286e70ce6))) (q (q (w 0x2c9a3e7c7cf11f5 0x1fec0fb89bb089a 0x20c27585171046 0xc0a593c3790f4a) (w 0x17c1934bfd8872 0x6fa5ffc28105ea 0x6145228b1717e2 0xbc4d788cb027e)) (q (w 0x4fc0f14b1b9636 0x2cfc1814c0195ba 0x1f6259fc725020a 0x17c23286a50666) (w 0x5433e86ad1636 0x16d435b81e3041a 0x4fc57b81e503ce 0x7040f1819b15ba)))))) (q (q (q (q (q (w 0x1a9659f88c9132e 0x2fc4356cacd1021 0x4540c288cb027e 0x12bc48548118336) (w 0x62485c18508be 0x20a43064b3f8fea 0x1cbc05a85fb0b96 0x13aa601c51f0a42)) (q (w 0x1a0434880b51052 0x300c12385f30ba6 0x1d404b80911807 0x83440884af0466) (w 0x2c6c0ce8acd0382 0x6fc0dd8115079a 0x2cfc1654c05830a 0x202c3b1814107ce))) (q (q (w 0x2c6c0ce8acd180a 0x6fc0dd8115079a 0x1c0c4d74141830a 0x6140dd81411216) (w 0x1d8e01588e48283 0x764098840d1371 0x1d8c6008add00b6 0x22fc2d841318282)) (q (w 0x1d2428f82470d1e 0x42123c4ed0e5e 0x7042498247016e 0x2c6c02d84650262) (w 0xf3402f800700a2 0xfc0f1820d0ec6 0x4c600a86a50282 0x6ec0df8811135d)))) (q (q (q (w 0x12c3da4141830a 0x1a9619783ac848f 0x3023b1c04b1079 0xf440b4481183c6) (w 0x1ab635680f682d3 0x28641788b0f077d 0x266615e89989217 0x22823f9c1db0fe5)) (q (w 0x37c27942b98572 0x13ce0e789ac81bf 0x77a3b3c0170ecd 0x4b40af41df8626) (w 0x26b6241801c9143 0x1b9202cc0590331 0x14741b641998986 0x22442a49af840e))) (q (q (w 0x2b7619787549373 0x2b32587c32f1651 0x17ba58dc2350462 0x1f0c352487b90f6) (w 0x2c3e1b98b0e9653 0x1e2259fc1cf0ea9 0x1772600c3850672 0x10c2dc4c0580fa)) (q (w 0x182c17184c8980f 0x154c1b04c098bf6 0x302e215891a8aa7 0x262a11ec23d0151) (w 0x1e82606c82f0236 0x20c33147a189aa 0x42a2fbc5f70d4e 0x6242314c0f8252))))) (q (q (q (q (w 0xa4c36e4c1185ea 0x21ee43d860a8527 0x1c5a114c2290c81 0x304e32b868b0396) (w 0x27c2184c3090901 0x4644cb4c15842a 0x1ae240dc0ff1036 0x89433c499786f2)) (q (w 0x1a9a60bc8370ba2 0x85446846a7932e 0x265e153884091a3 0x1cb260cc08501b5) (w 0x105a396c29912f6 0xdb20b4c40f02d2 0x26221c9c0890726 0x19fc1988bf50ff2))) (q (q (w 0x1a444548277116a 0x1fe600b8685138a 0x174a45ac08901b5 0x16c445a87f90726) (w 0xe4e176826d0d06 0xec604983b10f79 0x238413a888f0749 0x53c32183b10726)) (q (w 0x24c3de8955112e 0x28fa1c9c0170d0a 0x7ea1c9c393002e 0xb8c0b983650f96) (w 0xec6343868a874b 0x1c64343c42f0e15 0x8540b9871c8ff3 0x1c72447c1f903f6)))) (q (q (q (w 0xd2c19148b595a2 0xc8c013836c92ab 0xb43d9498985e2 0x2cc41d64a3f805e) (w 0x1f2e3e5888c95a3 0xe7a60dc173155d 0xd821cfc3a30bbe 0x84c33e40af815e)) (q (w 0x72434043a38bae 0x2c843254c1d8b72 0x307e21785e09643 0xca45d04c218bca) (w 0x3096160831a9847 0x106a613c4ed0fca 0x106e17189ff104a 0x15aa614c3bd0e05))) (q (q (w 0xc0448b486d90da 0x1de2173c2e711aa 0x6243e04301881a 0x2d4e1138b52922f) (w 0x1b24aec22712b9 0x125c4534c2b8072 0x2a7413a48a787d2 0x2144404a9d926e)) (q (w 0x30b604183649103 0x30be34082e30b35 0xc5a618c4330d15 0xa644e54c33865e) (w 0x1ccc47185c2986b 0x1cc43a04c378c0e 0xac0a047318efe 0x1dea472c8e5005e)))))))))) (q (q (q (q (q (w 0x9c44b40d581aa 0x126c48a477b8056 0x4142f04c39813e 0x30ee219842f0606) (w 0x179425f82d90bb9 0x30fe3a881f4987b 0x2fd2541ca830bb9 0x284429b4c4184ee)) (q (w 0x130c5414a118f82 0x310e21b85d69507 0x109a622c277178d 0x235c22e836d095a) (w 0x1792213c70305ee 0x24d2256c5e3085a 0x26ea623c1c10e8e 0xff42e58a4b104a))) (q (q (w 0x2d4c19785a70ba2 0x273c42785dd0736 0x5425e84c30b9e 0x109c2ed87030bd2) (w 0x176401582dd187a 0xc422f846505ea 0x311e61e8c469377 0x1cbc065879b0b95)) (q (w 0x1dfc194851f00de 0x174460b85a70fb2 0x261c2e782070736 0x12ec2f58a5f0bf2) (w 0x109c2ed87030bd2 0xbbc012802b05ba 0x119461e82f50bb2 0x174c623803108be)))) (q (q (q (w 0x167c2f245f99376 0x17a42fc85dd065e 0x311c61e82f50bb2 0x175a2fcc9bb0ba6) (w 0x1794216843108ae 0x1fba4ddc5f908ba 0x173c61e85d3126a 0x2a84080884a94bf)) (q (w 0x297c559815f02c2 0x25642e58afb058a 0x17342f0881f0b4a 0x10c4219842f0bae) (w 0x5b438185df095a 0x6242e881870052 0x9c413684270bb6 0x26ec24082e70bb2))) (q (q (w 0x118c0c0845d187a 0x2aa22d2c5e50bf2 0x307a2edc3eb023a 0x169421685e3077a) (w 0x27542eb45a58bca 0x179421784310bc2 0x17a419780070bbf 0x112a2fcc329187a)) (q (w 0x13ec2908523041a 0x1322225c12d0496 0x290428f83150af6 0x112c2e8877f02e6) (w 0x10cc2e6842d0bc6 0x21642e985cf126a 0x16942f385eb0bca 0x130c25d85df0bb2))))) (q (q (q (w 0x17a419485f90bba 0x207c2654315987a 0x96c0168863112e 0x26840df85d1182e) (w 0x178c2f085d70b9a 0x10bc21884331876 0x174c18a8051085a 0x176419985a70bca)) (q (w 0x177426184bb0bbe 0x30f42f483290bf2 0x112e4308a56862b 0xc5461e859f0bd1) (w 0x173218ac5d30bca 0x41461042238446 0x70449a8a430446 0x2a0c2e98c3d062a))) (q (q (w 0xb744968bd48447 0x18644de83b7089e 0x132e4128360862b 0x254a2d2c7c30efd) (w 0x47c0fd45a78922 0x176600b882a8b9b 0xc9a06bc23901ad 0x117423083e10052)) (q (w 0x11760ea87ec8473 0x1522efc0c71549 0x31451040558196 0x2bb459e84fa8bc7) (w 0x17e659783c1025a 0x1c5230cc4c3172d 0x31dc63b0866 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950939722104838),(3,1753174),(4,103375185313602399407587406),(7,9150625516330419536014),(8,16308748318),(10,1581239),(14,136354878382177),(42,1013410532143874201),(44,9187568546275447464089),(71,986394433817034909),(79,133605092688055),(87,3394610782210705539094),(106,554661820739554943554306932761),(107,1026926830597505181),(111,262473513392659557448776220682),(112,1378164162030895155),(113,123617129618052973334986786),(114,133605428519099),(116,14905419600110310195234),(126,10847144907794660253702),(132,8486434611399444652175),(133,8486322025807343861928),(145,32341164021669329054703642),(146,19109802617489906538005272892369387551),(152,133603213631566),(154,14352026281799475060742),(155,2029367048982220718102),(156,1414190210337841178),(158,1026919682966642856),(160,1094477526070411414),(167,932345739924988058),(170,15532703502249109282872),(171,68915893003516763687829647),(172,16644882552),(180,1058470170803470504),(183,11585118260682304167978),(184,10552519497145680912406),(186,13429734148749316948012),(187,102816619552880),(189,136355146301553),(191,73450656103665879947215002),(198,1117019716348993711),(204,128655813328992),(209,1117015867252736089),(216,12550840477),(217,698093680397115414),(218,1288112510515535901),(220,9298212941231439978587),(232,1441187618846318617),(233,963870386419859479),(236,73449143452635238231269527),(239,846816880043695580120248672326),(240,16644915320),(241,12617998487),(245,1121521663957368985),(247,7084369463005371957271),(257,8670987648019868377263),(271,123617277192009961460531234),(273,1277980),(276,9150449853955188408377),(284,9003105610788320764114),(286,5111711971772808855189187672096916),(289,2398346976348290105366),(291,391848905736118303),(295,128657893761120),(300,4612208489316584456252),(301,116010759012502),(302,34760196392146838866862102),(308,1805998431794724930),(313,66196141802114400809312278),(316,1765467134257324038),(322,1035946125889749142),(323,70730646931632093518160014),(324,1026942225639661710),(325,16980525170),(327,1121523315909451977),(329,9298212975317508284491),(330,12175328513094859710474),(336,1053962723422486682),(343,7707625169460437423101979533148226),(345,1026942225639629000),(347,13624508557),(348,15906595021),(349,103916131229846),(365,33853612730416107753144386),(370,4206308056053152637004),(371,133605831139541),(372,8412728725739107090582),(380,4125806661722910743014263376384913609589063714),(382,63140865398124028221031242144504447042),(384,8671010170966411698347),(385,1425454),(386,157234122448925),(388,1135043461982658740),(391,945838393240854617),(394,61481906554174121685688113220847304819),(400,8412683686993852940441),(406,10603585566),(414,1121521666105204940),(415,824246153520562329),(416,8412728729038447386839),(417,1121520016703504534),(420,1026940026482163865),(422,37783396492986989851140125),(423,708174850121096000172169510999),(424,14564114486),(426,1117015867454570701),(427,1117015867454570648),(428,7626493056676983223126425174900802),(429,74961665925842512922214550),(430,127005942538415),(436,1094495670428688586),(437,8117553796213210980506),(445,12765583798203610259485),(446,126035128903319903525101618),(456,1139536064883155144),(457,8080606254972510920768),(458,9335079442422691348680),(459,1026942225773822109),(461,4464634531228745654297),(462,4612208495362153349176),(463,1139534415615557660),(465,7600923335263932358715),(466,284753715308100463677694885914),(471,134706416558269),(472,15436611648),(473,8966104026902922125513),(476,194620672491619),(477,32039412254177977467748358),(479,15705358563),(480,16242229475),(481,16242262243),(483,206716307021912),(485,157784281145373),(493,13651113095330674655303),(505,117655865139289),(506,1058448728716075159),(507,1621357445551800360),(510,869282149592932502),(511,136355079848104),(515,7708172341677700124820318760296474),(521,8670987641972487217325),(525,284754017687192385712879280150),(527,19109721485375914416294164928947306530),(528,1058472918575931567),(529,122407096840658888262115334),(531,136355751149787),(532,1058458625931321514),(533,138554371571884),(544,14352071350785258668078),(549,76169411027720789564817562),(555,1139545412208287850),(556,15033958464),(557,100616455323807),(558,309521584070549423609721593878),(564,1589834447854518322),(565,7896134288640320413774),(566,13724918087124272185396),(567,1121523315976298665),(568,11843327642267988451354),(569,1117027413668823244),(572,16979836958),(575,1135041812513849524),(576,1135043461982617780),(586,8634085150470546735193),(590,75264229494205337832972438),(597,113261912268854),(598,15704752156),(602,36272091640008665385680948),(611,1751936541212622854),(612,13651153631026661179442),(613,1544785255830536218),(614,1842008533760032774),(615,14499591230488700059682),(616,2028481147634597923328545819787298),(617,3449143),(618,3514655),(619,3547451),(620,37782916774058281973399612),(625,3514649),(626,3416349),(627,3394471157979148427290),(628,1884267),(631,23018872888),(632,3547423),(633,36574249186331140179812377),(634,129207784546474),(635,3187043),(636,3187015),(637,12617998506),(638,9187573052624927580329),(640,14905428604010761609222),(641,562999985562935327),(642,21476352065),(643,173179188764703),(644,3186995),(645,20871389240),(647,4612208489316584267836),(649,3547447),(650,133605428519071),(651,3416379),(653,13872496542762679066649),(654,136355885326525),(659,3547457),(660,11585118278274758623261),(661,972895731106177177),(662,1787984033285242946),(663,932341340804661275),(664,1824012830304206914),(665,29058670652),(666,1837523629186318402),(667,1058449279075868826),(668,12618469225971206258775),(670,3187019),(671,8560329705974331457736),(672,16309313742),(673,13825949754),(674,1013416029702013078),(675,9150593972441799458873),(677,34760196396652087829258262),(678,3514711),(680,2842945),(681,414381199000330266),(683,3514715),(686,1053944579131490446),(689,138553901154351),(690,3514721),(691,4612122917624928018491),(693,1441187618846343197),(694,252231819058208793),(699,1053945129088696474),(700,128657021952174),(701,3383667),(702,3416435),(703,3039579),(706,1058466322848276639),(708,1032515439619671655611281924127),(709,940939013525403965817992208413),(711,4612231017211802386520),(712,207262304403512),(713,3039553),(716,1058448729051619482),(717,409872651033993247),(718,1032515441575152628765896966170),(719,544997683224911928),(720,29319808829440772280672285),(722,1589839392301080632),(723,9187573052624927924434),(724,33853944816845430664478764),(725,12214460470),(726,1116998272919207993),(731,963853886832238615),(742,1414224295198343194),(748,1040449725315539103),(749,1117019716349010086),(751,123707340349597),(753,118210453299357),(758,13825916982),(763,8043708259925788049435),(764,76171255918305341284409458),(768,1058472916629209118),(775,87971601817753),(780,16241926258),(781,8043645193034236928064),(785,10671595673),(788,157788307726395),(789,4612122900030191558685),(790,12215115830),(791,15704965174),(792,12214255663),(793,123615100291544634567647238),(794,1884334),(795,15033876534),(796,562985691508981786),(797,16241770610),(798,3579078226249758760989),(799,12765664863547799822362),(804,12765583798204147130397),(818,8265105217604838694970),(823,15436562490),(835,138553901154417),(850,1585333595798208599),(851,9298140911124588765262),(854,1094473677444317352),(855,15705358542),(856,1917134),(861,8043744286519219970071),(862,1139531116342124698),(863,1292583674616979482),(864,8670987648569691291822),(865,213862125977699),(866,8634040080387332194393),(872,1139513522344140954),(897,16309305499),(899,16242229362),(912,601708682971479263127449272524),(913,136354475917432),(914,1884366),(915,129206173704365),(916,1094493471136932041),(917,128104850071694),(918,8670987641972487315559),(919,3383583),(920,37782289463144991978414102),(921,981886980864598043),(922,118761685926041),(923,8264979067335235330075),(924,9150621011629736509529),(925,11437373169657520209951),(926,19260776508),(927,1117015863091658841),(928,1288079525166702614),(929,29058670648),(930,19260776504),(931,14161477815),(932,3449209),(933,7416487435122425118868),(934,1094503917638443206),(935,15436873824),(936,3383611),(937,396364601467592726),(938,4464634536726975152184),(939,8486484160886587252763),(940,15436873841),(941,2892063),(942,23689682966),(943,10603995166),(944,4464580488031405129753),(945,391848905467682847),(946,539796867865449282692048142365),(947,70730646931632093517963423),(948,136355146301543),(949,12483043386),(950,15033909306),(951,55617339620467223978008607),(952,13893189703),(953,73446855664506345747865631),(954,1058466873409683663),(955,129361814882671981649944602),(956,127008023109834),(957,129207314800791),(958,544971292731129894),(959,1441220604597854264),(960,133603012305049),(961,15704342625),(962,15705309290),(963,29058392090),(964,37783396492990289057349692),(965,1058448728514674830),(966,136354475212913),(967,8966144560948835704986),(968,14630527066),(969,981870488190722141),(970,1035927981598785678),(971,16643981415),(972,76171477324287816272371897),(973,10551947485560669921311),(974,864776897878794299),(975,21476384833),(976,235848935399449),(977,133605831172279),(978,157236270161951),(979,2629947),(980,1445688469694595114),(981,4611978784842518511658),(982,123708011438222),(983,725165861937872960),(984,1044962122311065775),(985,1139547611231568050),(986,35738154688534),(987,396364600662286361),(988,1139513522008596634),(989,968361891486441614),(990,932341340871843994),(991,8634098642579275219111),(992,1058448728716075162),(994,563013731270271036),(995,3383643),(996,3579082731499056414746),(997,12802558334100885135386),(998,2580767),(999,4611951758295274070038),(1000,1013397337870090382),(1001,626467483757186866425871523994),(1002,8264857495984155508782),(1003,3383607),(1004,4464634531777360658488),(1005,2629943),(1006,292764214899187734),(1007,101167352111273),(1008,12654984380961251581974),(1009,2066283055127776673814),(1010,3449175),(1011,1292580927314640918),(1012,3247018808625449877526),(1013,3383639),(1015,3209985700644520189978),(1016,1292563332980850710),(1017,12282405017),(1018,1040432131183337622),(1019,9150593984536427307062),(1020,16913318012),(1021,3416445),(1022,932341891634380959),(1023,74961665921321318558793817),(1024,1747451636638908482),(1025,1135006073687965820),(1026,13825720350),(1027,113262583488576),(1028,13825998912),(1029,103366643802285),(1030,87971601793177),(1031,102815075917977),(1032,846779544954421390),(1033,16309330098),(1034,1139516821147631770),(1035,436899747295928380),(1036,120411020517526),(1037,8966176068551893704873),(1038,1062978718233223343),(1039,932341340804694166),(1040,1094504467595583658),(1041,3416411),(1042,2842967),(1043,1094503917571162290),(1044,1032515441575152628214060523546),(1045,127008023109774),(1046,175926223003677),(1047,1044962122311000233),(1048,15704768542),(1049,1044962120432017583),(1050,1040432130981970062),(1051,1134992872366907451),(1052,8486340029205837258813),(1053,1094503917571096746),(1054,35737886253078),(1055,4543799551110257259754182165364767),(1056,32040223946947669793529866),(1057,118761685950614),(1058,1917158),(1059,8486340030308973068315),(1060,833266547921461360),(1062,1917102),(1063,1135030266030686301),(1064,129206173802669),(1065,1116976274834137143),(1066,716158662750707862),(1067,968361341596418201),(1069,4612208486566060326968),(1070,4612208486566060294173),(1071,569499570790385335911064158239),(1072,102816753819802),(1073,571983612963129057768741756954),(1074,309521584070553912365539541018),(1075,9298275992726473170974),(1076,1013412731167154318),(1077,175930249584699),(1078,19647258443769736394416154),(1079,2398346977999235399706),(1080,102816485294234),(1081,1835214),(1082,175929981149239),(1083,1687649),(1084,37783174879836731571675161),(1085,9150449851754554531870),(1086,13651108582383788974135),(1087,106115086680118),(1088,116009215451293),(1089,2066283061724846440470),(1090,4464359791307088150553),(1091,120960977617083),(1092,103915594293390),(1093,96218677321870),(1094,11585073225236054728730),(1095,777502515926371432365142917146),(1096,67706930164301651246252182),(1097,16241279073),(1098,9298276038911934242894),(1099,1058466323049865370),(1100,1693481561116835896),(1101,1396207697464320022),(1102,71335294353922738880110792),(1103,68917073721256414755258518),(1104,1058448728581857422),(1105,1094495120404332698),(1106,1013429223841546390),(1107,127008761389254),(1108,113812742463647),(1109,1058469622188753101),(1110,7084252354570109820987),(1111,8412710711340798935190),(1112,113813010899103),(1113,118211594494102),(1114,9298249004116675018845),(1115,12886384817),(1116,1026944424662982860),(1117,1116998273120706712),(1118,1026944424931451080),(1119,13872496542762007986201),(1120,1693488158186733624),(1121,8560329705972183711912),(1122,1035928531555958934),(1123,1445719259778662482),(1124,1094477526070509718),(1125,1094477526070542490),(1126,119311374598343),(1127,1094495120471548054),(1128,563009333223759931),(1129,544983389170819097),(1130,133605831123122),(1131,1094498968963555482),(1132,123707608785049),(1133,129207314800838),(1134,157786428899416),(1135,3579078226246335963158),(1136,120410617782426),(1137,1288077324264357913),(1138,133605830910135),(1139,124807925784691),(1140,37783396492990288788676637),(1141,3394610782212584628246),(1142,252231819058208790),(1143,284752808613717738307371589654),(1144,986391685037965471),(1145,8670992143371883397274),(1146,1026944424662892697),(1147,74960116241692341310070841),(1148,1103511113872875695),(1149,1288061931101593622),(1150,3579060201952221806617),(1151,1040449725517127830),(1152,12765709902292852490266),(1153,9335146991469098057834),(1154,391843957598208031),(1155,1139539913509396685),(1156,11585253399457786454071),(1157,73450877604221746274427030),(1158,986394431937814670),(1159,23689682970),(1160,3247018808627060531226),(1161,4612208495364301086808),(1162,133605160050871),(1163,1094503914618085530),(1164,1445724207111176252),(1165,8707921672962785788108),(1166,68917073739274662092333259),(1167,1013397337668788374),(1168,71032804631086303169601739),(1169,13651153631026661310546),(1170,118210050850999),(1171,1288077325875011610),(1172,307044495029306091031446962228),(1173,7600743172038122463310),(1175,869297544366366874),(1176,1121529913046130869),(1177,175926222970905),(1178,9150404801458388541468),(1179,1094503917571219669),(1180,1117019716349255887),(1181,1292583126337929242),(1182,13892698187),(1183,554655172828305338993608933524),(1184,4612172457219889520669),(1185,1040449725315530910),(1186,27649384508),(1187,235851083079711),(1188,127000640020519),(1189,414381198799003674),(1190,133603012305055),(1191,170979897040927),(1192,12618009843415447429145),(1193,1099011915513651410),(1194,1121514518809354390),(1195,1135036313882042570),(1196,9298253517067185127626),(1197,1288114711418036255),(1198,1094480824873951402),(1199,133605160050847),(1200,16309313710),(1201,118207567044691),(1202,12765709898993713274909),(1203,1666456664415027250),(1204,8670987648019868508330),(1205,1878069771875745884),(1206,37783396492987538466078749),(1207,111838699131638170830815282),(1208,623996742166823858302160109778),(1209,1094504467595583690),(1210,1121529913046163637),(1211,1139544311555875029),(1212,1139544311555596466),(1213,1058470170803527855),(1214,19194372127),(1215,127008761258150),(1216,76473524203656097062863002),(1217,157236001693727),(1218,9298140883638609731611),(1219,1135043461982617789),(1220,1094495670428696791),(1221,1040428282691272873),(1222,7748434238013682426006),(1223,129207382008015),(1224,932346290217803935),(1225,1058452027854921882),(1226,127008090284233),(1227,3911160149773885464586),(1228,1917007),(1229,1121523315976560841),(1230,14765744330),(1231,133605428519069),(1232,102816619479190),(1233,1135041812513849533),(1234,134156727582907),(1235,6973711533059362496566),(1236,15033679902),(1237,23689961528),(1238,126456119107681),(1239,74962440707106906177945754),(1240,1121529911972421813),(1241,16376553698),(1242,129206509478086),(1243,1058472920455176397),(1244,986375740105891990),(1246,1135036313882026191),(1247,1044962122311327951),(1248,1040451924875927757),(1249,238050106335263),(1250,9335079442422691332250),(1251,118211393200302),(1252,188572083085343),(1253,1058470170803519662),(1254,227052842377241),(1255,9298276039463032750258),(1256,921139219441970303187357958226),(1257,8412701696994047139994),(1258,127008090284239),(1259,1121523865061097589),(1260,127007486197961),(1261,1058472920723677391),(1262,436899747295649818),(1263,14020088512500852293692),(1264,19194404895),(1265,73450914556265487358607560),(1266,1121529913046376658),(1267,133605361270971),(1268,123159128260666),(1269,571996609764109550677863374870),(1270,133603213525146),(1271,76171477324280667164786838),(1272,2398346975798534291481),(1273,1135036313881641003),(1274,129207314800733),(1275,128656686448704),(1276,120960977641626),(1277,127008023109787),(1278,128657491869786),(1279,12618090910408166268950),(1280,12618090910408166268998),(1281,37783396492985339442855992),(1282,133603280773274),(1283,133603280773277),(1284,69823878784448976383066262),(1285,292766414190911514),(1286,100616052662426),(1287,27808651550416138681237526),(1288,623992811276126011666770133146),(1289,9298023808193931911324),(1290,4612208486566060318776),(1291,15034073184),(1292,1094498968963571890),(1293,1040432681274695830),(1294,1040455772025569454),(1295,8523364149783889698966),(1296,118208238706845),(1297,1040455773166624934),(1298,228706807717947),(1299,8523413693780991590574),(1300,1058470171944542378),(1301,111829918476942290041921591),(1302,129204025663563),(1303,11437499272096421175334),(1304,1884207),(1305,1044962121573064870),(1306,2398346976349900914726),(1307,9298217483319410770074),(1308,1040450275608436886),(1309,71032730763035317487648911),(1310,11806479223652350386231),(1311,139104933011611),(1312,37783174906860530037088278),(1313,12349530278),(1314,16376553623),(1315,123159128309824),(1316,15033303119),(1317,12617969311018801094687),(1318,837756402579406875),(1319,123159128031262),(1320,123158188138560),(1321,986391134678106271),(1322,120407261962393),(1323,76169411027718040785748122),(1324,6973711525362110013470),(1325,1121523314097250473),(1326,864790096045736000),(1328,102815008759950),(1329,1135036314150519003),(1330,120410080772283),(1331,1040455773099507878),(1332,129207314800782),(1333,1094503917571063974),(1334,1094503917638443174),(1335,102816753819818),(1336,864759855448563771),(1337,101716571013289),(1338,139100771688618),(1339,837765749569536142),(1340,1876065),(1341,16643981391),(1342,1139539913509134509),(1343,1139539913509036205),(1344,842269349196808334),(1346,2040014),(1347,1013397337601654926),(1348,106115355115578),(1349,1094501167718318230),(1350,103366643630231),(1351,9298154425229187227804),(1352,14631419994),(1353,106115086909494),(1354,1878051626175143962),(1355,990912328639144093),(1356,9298167939323516395550),(1357,1441288232415461441),(1358,8966176092744169758924),(1359,74961924229792541808378024),(1360,614089292400864661346956189867),(1361,968380033428299918),(1363,133602945056927),(1364,1117019716348870822),(1365,972895727750717593),(1366,103366643867802),(1367,37783396492986988307562525),(1368,1135036313881641130),(1369,1026926829993599151),(1370,1116991675178483832),(1371,864740062561566745),(1372,846818694760842776950768074774),(1373,15704997946),(1374,176477455179807),(1375,12952928352),(1376,1026926830597660840),(1377,175930249584669),(1378,1288113063828316191),(1379,76171477315281164759933111),(1380,76171477310752275358351477),(1381,133054732320881),(1382,124806650757288),(1383,1135040155125457008),(1384,123323420671525002857349186),(1385,9150404784419448447030),(1386,129205234262191),(1387,68915671624569631903293594),(1388,1094478076094898346),(1389,103367622207080622914215958),(1390,4464634536726975143992),(1391,1135036313881682090),(1392,118209849516213),(1393,1040432681274720431),(1394,69823878640316744065187990),(1395,1040437628540108969),(1396,15436333086),(1397,1040418382992457758),(1398,8671010152272834715817),(1399,11437499272096421175318),(1400,8375664084311025746090),(1401,9530253383),(1402,11584825526706189361181),(1403,927840490828922958),(1404,981871590654828571),(1406,128657893679200),(1407,7896044219949998620695),(1408,21139546138),(1409,1425487),(1410,1035926881885814886),(1411,8966144560948835467414),(1412,11437373169657520111647),(1413,1139544311555645621),(1414,8966176069101918019757),(1415,8154005869466686513183),(1416,1121529911972405426),(1417,68613513974664914764382374),(1418,139104529899677),(1419,134156727550135),(1420,136355147006072),(1421,1139535512979595432),(1422,963853890657984601),(1423,188030850195478),(1424,8043618185727237677083),(1425,175926222970921),(1426,828746454143238233),(1427,37783175050993310567456799),(1428,1445722007349723223),(1429,846779545021571226),(1430,14630608986),(1431,1135036313881764015),(1432,15053106169082507141186),(1433,194069641224223),(1434,1687659),(1435,1585403414786572375),(1436,138554170261628),(1437,37783175050993312446734358),(1439,36574286124867380446683161),(1440,1687599),(1441,1288116362363461687),(1442,1134992875521056829),(1443,981870488190181403),(1444,8006706636454615506975),(1445,86742604520875811462660118),(1446,711631420401696798),(1447,127005942538409),(1448,828762947488817305),(1449,1094480824873951386),(1450,9150512907648506642489),(1451,111829881506892948957519927),(1452,1396207703839670327),(1453,118209782366374),(1454,9298140900131283918875),(1455,136905438937184),(1456,16912449615),(1457,16913121404),(1458,10552375379754219913247),(1459,98967590600816),(1460,9150512885652569923662),(1461,9150566947541339070491),(1462,1094503917571096749),(1463,1134992875521319005),(1464,16912449583),(1465,1544784703926820886),(1466,34759975017706603835285526),(1467,9187573048776301314216),(1468,1916975),(1469,1040450275608486038),(1470,4612095881731566403615),(1471,1558361475654434842),(1472,13825343585),(1473,21542199322),(1474,292766413452714010),(1475,37782326473739374294351901),(1476,931007081019916737689854804024),(1477,15033172015),(1478,11585046203638290464813),(1479,35738087579677),(1480,8043618171438351753274),(1481,9150454359204419666040),(1482,8486484144393913065499),(1484,101709187899414),(1485,138554170458236),(1486,100617193644201),(1487,9298167937122211668057),(1488,1585335794821455960),(1489,1040451924875927702),(1490,128658297012282),(1491,11585118260681968443421),(1492,1425521),(1493,10588822942266880737311),(1494,1414224295265525810),(1495,1058466322847604819),(1496,1117015867252408409),(1497,9150593984536695742522),(1498,1053944579131293735),(1499,1058466323519627465),(1500,846824134927031085112714854422),(1501,1053962723153895575),(1502,932353986262294695),(1503,8671005645374336917646),(1504,1121496924475957398),(1505,1040455772025577647),(1506,12765664862997775466522),(1507,391858252256043039),(1508,896264710197075993),(1509,8670996634326321684648),(1510,12618117929806504124441),(1511,1121529910428868763),(1512,106115422871725),(1513,1058472920723611849),(1515,940939006552453628518105317402),(1516,1026924631440031901),(1517,1058448728514576535),(1518,1747451637511389250),(1519,35738154688538),(1520,133056611369073),(1521,1058448728514699406),(1522,1139513521471742109),(1523,292764215704543257),(1524,1008923974476628057),(1525,1441290432109838448),(1526,1062978719843836079),(1527,539776617878247292703026634774),(1528,8412557572458243481754),(1529,12617969311017995788313),(1530,12618009843414642122777),(1531,113811198836895),(1532,7084401001952565330062),(1533,708160040004947883829362425878),(1534,1425515),(1535,1094501717474140343),(1536,37783396492990286909382681),(1537,41875611032558429487902788384956284954),(1538,8264843959346414444571),(1539,8043465012764586795031),(1540,7505105637502890508614596360028190),(1541,76170997623369657875005612),(1542,1040455770481967273),(1543,71032878224385271357874344),(1544,133605831139515),(1545,1116998272918880313),(1546,37781330205429360616488985),(1547,1135009371148263485),(1548,8265006124671691874456),(1549,37783396492986988307603485),(1550,8043645190834743615543),(1552,15436316700),(1553,1585386374235431003),(1554,1540279456911450134),(1555,1292581477406072854),(1556,133606435250331),(1557,972865490979594390),(1558,12765556771658043711519),(1559,539799889810910292863407841311),(1560,12885426223),(1561,12618117935304398225478),(1562,8670987641972487307438),(1563,86446239720618525666967639),(1564,136905506873527),(1567,1860019635412680746),(1568,12618469216075332902937),(1569,113260167520284),(1570,896264160105914399)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2572340,get4 s2572340 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2572340 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f0e387842d0e29 0x18ec3e1802907e9 0x1fb60e781ac87eb 0x212e5d387cd0609) (w 0x2841b9898f1169 0x1c542f3842d0e1e 0x87403b84eb09ca 0x28638e85e7060a)) (q (w 0x139635a84310e29 0x28633a86090142 0x29a436c84451281 0x18ec00b82c90522) (w 0x1c742f3842d0e1e 0x28605086750e2a 0x13922f3c33317e5 0x18e434640a18142))) (q (q (w 0x5c05a860889cb 0x130c27246398c76 0x1c3e0f481ba89cb 0x19d242ccc27016d) (w 0x18ec08f812d09ca 0x22d60ca87f489cb 0x26b2496c1051341 0xd3c31d4941820a)) (q (w 0x21ac2a88900869f 0x26ee0488a108aa3 0xfb252fc4ef17e9 0x22e2089c11b0226) (w 0x1ad414089d5136a 0x224c37486f90862 0x1c545f087150d92 0x1b264498b5e87db)))) (q (q (q (w 0x147c041872f11c5 0x31c43585c50c12 0x224c37480a101a2 0x96a050c71d0cea) (w 0x1d408283710ef6 0x1cbc5348639069e 0x18ec14e886b0a3e 0x1ad438e867507da)) (q (w 0x1c5430c868d0862 0x20c3de86088b8b 0x58a37cc63b00ea 0x92428f872f0c72) (w 0x2fa541c63b020a 0x18e4304816316b2 0x147c39787d70f36 0x2a0c32c88750396))) (q (q (w 0x1b6405086f909ca 0x85421886b50b8a 0x1ba438e86190d1a 0x19d41f6863b1126) (w 0x12ec38a86c90e36 0x2b2a050c8930dd2 0x2f8c5fc434f869e 0x147c397834f1142)) (q (w 0x196425f871b10ea 0x1c541f688930dd2 0x18ec14585f90d1a 0x514578434f8142) (w 0x4145898a1a87db 0x2cbc09683f5069e 0x2b5431d80a10516 0x2863e1863b0142))))) (q (q (q (q (w 0x1c1a145c01714cd 0xfb410240a18142 0xd3e082815d15c6 0x20843bd8c2f0141) (w 0x1c9c0a482910036 0x2dcc5dc41498be6 0x225c00d43ed8d02 0x1a3c230833307da)) (q (w 0x52452e81dd033a 0x1442f9867f0b62 0x9c02d802b00be 0x41441a815d14e6) (w 0x2b8c00a84210cbe 0xdc20a4c7f5007e 0x2d6c44b8a67081a 0x524013802b020a))) (q (q (w 0x2adc33f41498fea 0x209c1f643f5802a 0x108432f814907ea 0xac0828b5b007e) (w 0x1442d8805b0be6 0x20ca0a4c0150fea 0x290c0f8811d1792 0x524082801502f2)) (q (w 0x120c00a867f00ca 0xb440f8808823b 0x52408e85f30052 0x10c1f6411d802a) (w 0x19f400b88970be6 0x297453b868b05a6 0xb40188a4303ce 0x52432f810502f2)))) (q (q (q (w 0x47434784210cfe 0x5433f8ab7002a 0xfb61718124823b 0x5c44b85f30d02) (w 0x20d41db82d30cfa 0x4f40f4868b0bb6 0x5e401680311486 0x197c20081050d0a)) (q (w 0x2e74050814902da 0x19fc00a86250842 0x54312811d0b62 0x6540f28bca87eb) (w 0x16c41fa835d02ba 0x5240828685023a 0x52208ec0150c4a 0x23fc40443f5830e))) (q (q (w 0xfd408e802904b6 0x5431281050292 0x1a24216868a823b 0x47600a811d0293) (w 0xec21fac42d0d11 0x170a210c433023a 0x170a272c5b50862 0x170a2e2c5c1085a)) (q (w 0xa643bc85bf085e 0x16f445c85b50b8a 0x16d22fcc5c305a6 0x10bc21885bf13aa) (w 0x2822fcc5c30bf2 0xddc400460994d6 0x8dc595461986ea 0x28640504087810e)))))) (q (q (q (q (q (w 0x16262c480a08c4b 0x18e62e180450cad 0xb8c2dc83330db5 0x2fba31dc31b063a) (w 0x196637386390f26 0x7ea2fcc0410bf1 0xe341b646759602 0x118e23180a08cff)) (q (w 0x16da342c7b30141 0x251c28c45b78bf2 0x2e4c27d45f983ea 0x782346c1e115da) (w 0x13ea346c68d025a 0x1afc49346b58f3e 0x147c35a868e8d7f 0x196c493872f0d1a))) (q (q (w 0x1c244fd87f50d96 0xb4048860b0f2e 0x182a346c075004e 0x1ad603a80b30122) (w 0x1b2600b80b70c15 0x147c39786b50415 0x222455a8249032e 0x1ad65c9868f041a)) (q (w 0x1ad400b87b50c15 0x8245c9868f041a 0x83427d46b58d1a 0x5740ab868f0f6a) (w 0x5c30586fd0d1a 0x23fc36541579116 0x196c105804b0062 0x55c01f81591436)))) (q (q (q (w 0x1a3400b860b14e6 0x1cb43b441579116 0x1b2c2e380710692 0x8c37e804b0082) (w 0x144426a86c88b8f 0x5b401485c7035e 0x5c3058a730416 0x4041e0870901f2)) (q (w 0x196c445868d13da 0x1ad20abc15701fe 0x42c47f86cb0096 0x196c40f81450c16) (w 0x60c0148031156a 0x1a3427d820b10e2 0x8d455a415782ae 0x1ada2e3c8710412))) (q (q (w 0x4b40ab868d94f6 0x1b264f680a08d6b 0x261a365ca8b0141 0x117c46a8a05095e) (w 0x78236cc1890e06 0xb141f746e98d6a 0x1c1e18783ac8df3 0x1c5641187fb17ad)) (q (w 0xc6a38dc7c10605 0x8540fb471d9392 0x8bc566472d8106 0x25c423e89528f2f) (w 0x10c198885888fb 0x1f0e10a8b268f67 0x282400c8210141 0x60405042f185e2))))) (q (q (q (q (w 0x11de23b80a08303 0x28223dc47b0141 0x1184050445f88be 0xef61de80a088c3) (w 0x28223fc44908fd 0x11241e141898312 0x115e22b80a08787 0x282175c2eb0141)) (q (w 0xbdc05042ef85de 0xbd617a80a085ef 0x62a0c2c1850141 0x11d4050418b8892) (w 0x61e0c380a088eb 0xf02410c8a30141 0x235c05043c18892 0x216646480a09067))) (q (q (w 0x282449c9030141 0x25dc05048a392e2 0x1d363a680a09193 0x28246bc94d0141) (w 0x25cc05048d591aa 0x25364d980a09207 0x28248ac9150141 0x2604050497193ce)) (q (w 0x1ca639480a092e7 0x2821d9c3b30141 0x267c0504937926e 0x25664ac80a092ef) (w 0x268a4bac9750141 0x11241d749818892 0x267e50280a0875f 0x2824d1c9a50141)))) (q (q (q (w 0x273c05049a5958e 0x27264f180a09367 0x2b224e7c449159d 0x2b6405049e38892) (w 0x25e64bc80a093cf 0x2824f6cb170141 0x2c3405049b19362 0x233e46780a0940b)) (q (w 0x28250ccb070141 0x29140504a6b9616 0x24c649880a0948b 0x2822cec59d0141) (w 0x394050483b9076 0x1e063c080a081cb 0x28227ec4fd0141 0x258405040118022))) (q (q (w 0x29ee5b680a092c3 0x282541c4491711 0x1e8c050495392a6 0x27e04f80a08f47) (w 0x2823c7c78f0141 0x281c05047038e06 0xda61b480a0940f 0x2820bfc17f0141)) (q (w 0x257c05047218e42 0x2256224889492bf 0x28228ac5150141 0x112402c48cb9196) (w 0x2a2e58880a080b3 0x282552cb770141 0x7640504ab7979e 0x29b653680a083b3))))))) (q (q (q (q (q (q (w 0x282098c1310141 0x1ab405048299052 0x5060a080a08d5b 0x282485c90b0141) (w 0x204c0504ac79806 0x2b265ff80a09027 0x2824f2c9e50141 0x2c540504a3f947e)) (q (w 0x26264c480a09597 0x282224c449111d 0x206c050488f9822 0x1dce3b980a09037) (w 0x282567cb530141 0x30a4050495d92ba 0x8e611c80a095b3 0x28254eca9d0141))) (q (q (w 0xb9c0504917922e 0x2bee61c80a085cf 0x282472c8e50141 0x169c0504427884e) (w 0x2a9e55380a08b4f 0x282413c8270141 0x150405046d98db2 0x28623e80a08a83)) (q (w 0x1b5a23ec79d0ce5 0x1a2c38c86730ace 0x3022b3cb8b0866 0x245a583c0bf1832) (w 0x2f445668aed0782 0x2c2e096809110e2 0x207c19188a510e5 0x174048820b0062)))) (q (q (q (w 0x24440f86b0914b 0x2296452812d00ba 0x7e24b6c1cb12d9 0x1f41bf821d080e) (w 0x24c1798a08880f 0x147c3eb8aee961b 0x1b3c19786da9623 0xee01d80aa9627)) (q (w 0x16b2055cb2d0da9 0x74a36ac0cd0196 0x195a58ac03f16f6 0x2d9258bc653085e) (w 0xb8c22783b7165e 0x275418a80070c96 0x12ec25f865d15a6 0x17bc328872f0af6))) (q (q (w 0x17b458b83510c5a 0x195c21986210c5e 0x344014806e862b 0x7042d687c10072) (w 0x21ac320824b0116 0x130c25f865d0c86 0x188431783510976 0xc5428f86570866)) (q (w 0x109c281864a862b 0x10bc3178653077a 0x12ec261865d0c86 0xc5431685ef0cae) (w 0x2562569c4bf0c82 0xef43294b278522 0x18bc2178621165e 0x2cba310c6570866))))) (q (q (q (q (w 0x12ec3104b2b877a 0x12da310c31515a6 0x16842f8439f873e 0x174433386690cca) (w 0x11c42b544b7800e 0x2b4e60286ce8ccb 0x1222596c07d0db5 0x17a22c8c1cb0b22)) (q (w 0x84c2734b2d965a 0x2ae2273c17300fa 0x27fa55cc54d05b2 0x2862265c2e30996) (w 0x1c0e31287030052 0x3da59ec62d0bdd 0xf3c29f472b8e56 0x119c1cd453f84de))) (q (q (w 0x2bbc55c851096a7 0x1f941608a009573 0x155617183610aaa 0x2d66339863d0bc9) (w 0x20b610984711059 0x192229fc3cd0a7d 0x195c23e8b5b8f96 0x13ba5afc6730bca)) (q (w 0x11ac35444ef8392 0x1aa6171895088d7 0x6341e180910b31 0xa2c00749518972) (w 0xa0c578874a8517 0x8c58d81131122 0x5745f280170052 0x4b43c587c10a6e)))) (q (q (q (w 0x12f4048828b0786 0x1d2e18184b90976 0x297447b859f16cd 0x12ec43885c70ffe) (w 0x171e04884bd0972 0x29745b3859f1569 0x20440d185ad0462 0x2442e3815b14c2)) (q (w 0x40425e84b90976 0x171e18189510e96 0x24427d815b1021 0x1ffe0e582448e97) (w 0x16c434882e316a5 0x153c29387ff0d02 0x224645482770c76 0xc6c24a842d17d1))) (q (q (w 0x2546124851f0fd6 0x5841f5811b02d5 0x23c25a9c3c3002e 0x147c31d8245041a) (w 0x6b428887d70a9a 0x5f4530803f0b5a 0x1a3c0488ab50182 0x254231dc0170cb6)) (q (w 0x5243a5820d097e 0x24453080c1007e 0x9dc31d8277002e 0x22a45a9810101f2) (w 0x254604888708c77 0x22845f18adf159a 0x18ee00b863b025a 0x3a450c05b1259)))))) (q (q (q (q (q (w 0xe4a007c3c3002e 0x1f5c448851f0ffe 0x18b440881ad041a 0x29842d6800f01f2) (w 0x3045ed803f0906 0x1c31d80170122 0x954408400f9142 0x5c0078bf70122)) (q (w 0x2bdc1698b66801f 0x3c3d6887284ab 0xf0c145463b8b8e 0x9542608aed0202) (w 0x9562e38227001e 0x13ea3d6cb0b0785 0x9543d68a6702b6 0x9562e3800f0c76))) (q (q (w 0x4b431dc3c314cd 0x9b423f849e8f5b 0x31c4668283098a 0x2b3405d811b0226) (w 0x1f044388a110052 0x299c1e1809115e2 0x9542e3815d001e 0x44e2e3800f0f5a)) (q (w 0x2ce40dc837f1885 0x14fc4a880f68373 0x3c089810102b6 0x26ec4fb41138b8e) (w 0x6e45dd89fc8a7f 0x92429087fb13be 0x14fc3e08b191672 0x304106822f032e)))) (q (q (q (w 0x16f2060c00f0122 0x278c55a80f701aa 0x2f8c35840d594ba 0x8fc43480c301aa) (w 0x83404880bd0182 0x1d2c3c540bd801e 0x30400786b08183 0x171c12a8113017a)) (q (w 0x3060658872817b 0x171c05e800f1509 0x22b4348400f8606 0xdfc31f40d5982e) (w 0x6e659487fe832f 0x95618184330ded 0x854109839f0e01 0xf441e9826f041a))) (q (q (w 0xe7e5f6830284df 0x2c141e9c42f0ded 0x1bcc21686f68a7f 0x3d425f88f68b7b) (w 0x1bba2e3c0f301de 0xf3c1e683d307d6 0x14ae1a2852a8de7 0x16f237bcb410605)) (q (w 0xf461e883cd17da 0x28bc0d4816d1025 0x9bc3ff851f0fae 0x3e446183d10cda) (w 0xf341e986f30dde 0x3bc52e85c7079e 0x12fc37e80f301ea 0x1ec429f41a9834e))))) (q (q (q (q (w 0x6a432883cd079e 0x95407980ef01ea 0x3ce1c78a9681df 0x3d60e5832f0b3d) (w 0x3be0778a790dc1 0x3bc53c84c30dc1 0x6a625c871881df 0x20c49d4255842a)) (q (w 0x2bf4371426f8e82 0xf3e5cf871e879b 0x35606a8c170cbd 0xf4636b842f0da5) (w 0x20f21e9c45708bd 0x261c230453f8392 0x171e14d899c8b7b 0xd2213ac0ef04e9))) (q (q (w 0x3bc44f434981de 0xe4607783908ca3 0x22e2190c0ef0641 0x3bc47a466d81de) (w 0x1b8607788a28da7 0xcf207bc0ef01ed 0x3bc1cb433d81de 0xe560778394872f)) (q (w 0x2822377c0ef1389 0x3bc3e946f381de 0xace07782b28dfb 0x2b5a380c0ef1565) (w 0x3bc560474b81de 0x1eb607788ae8f17 0x28623e9c0ef15c9 0x3bc44e481181de)))) (q (q (q (w 0x224607789d29027 0x1e3a174c0ef05d1 0x3bc48e478f81de 0x227e0778920913b) (w 0x1c820bfc0ef02fd 0x3bc45e472181de 0x7ae07781ea9143 0x2f62451c0ef1549)) (q (w 0x3bc14448ad81de 0x4f6077813c8513 0x2a72457c0ef17e1 0x3bc06b48b981de) (w 0x28607780a081af 0x1c0a45ec0ef1619 0x3bc1a0470381de 0x3be077872a8683))) (q (q (w 0x1b9a395c0450fd9 0x11823f6c6e5085a 0x2af43ff48c388ca 0x2ff421e8b4c919b) (w 0x33c61548f58606 0x247612485f291ef 0x248634a804b163d 0x248e13282671245)) (q (w 0x118249dc33d13a9 0x24c34b49518a3a 0x1f724c3c07506ca 0x99c43e47dd81f2) (w 0x98c616487d84ca 0x14bc2fa49bb84ca 0x1732297c9bb06ca 0x14ba2e6c41700ea)))))))) (q (q (q (q (q (q (q (w 0x2302297c26504c6 0xb4c34948c187e2 0x9941308c32938b 0xe545db83b293a7) (w 0x189a1cac2f1053a 0x2cba1d9c69f0866 0x10bc34d49e38972 0x303407b49f78d3e)) (q (w 0x2cac0968a6b14fa 0xbdc44b49fd877a 0xa44134a0995b2 0x248250cc81f0056) (w 0x1a5c47f852f104a 0x17d441388970052 0x10c43498ad91432 0x27dc34f842d0d3a))) (q (q (w 0x208c2974a6b8766 0xbdc49086970a92 0x29ac1d9802b05ea 0xecc56c8a190bea) (w 0x1a744fb84310d26 0x160443e869f085a 0x24844128bc48a5f 0x27ec2fa86970d2a)) (q (w 0x1a4c1318091012e 0x5b43e080750862 0x16044fb89fd08aa 0x10b434e826504ce) (w 0xecc29786610d3e 0x2096216869c8a5f 0x17d401f8987103d 0x9941318921163e)))) (q (q (q (w 0x14bc2ab854d0766 0x1a644da866c8a5f 0x2754140869f05b2 0x1a7c4e289f70a5e) (w 0x4c2297c69f104a 0x1a7c29786450862 0x21f61de818c904b 0x10b434d86270d3a)) (q (w 0x14bc322842f0866 0x29da490c4830d3e 0x24c40b480f7058a 0xef427e81051786) (w 0x10b434d86270d3a 0x14bc322842f0866 0x248435088250d3e 0x5a634f82d30d26))) (q (q (w 0xeca169c4330d3d 0x1fd2412c82b002e 0x14bc32283b300b6 0x24c6217869e9243) (w 0x248649889210d35 0x16cc0f48a1b0765 0x274c01f83310d42 0x98434a8b1f062e)) (q (w 0x986297864504ca 0x10fc31385051435 0x98403088250d26 0x14bc32280150cf6) (w 0xd94534869680c3 0x16c00b881f00ea 0x10f434e86930c4e 0x18434d84350876))))) (q (q (q (q (w 0x1604293854d0aae 0x24840b684550b06 0x1914132826704c6 0x18634c81690a5e) (w 0x225a130c21315e9 0xfc01580b300ea 0x12340e08a1a84c7 0x28cc19483f100be)) (q (w 0x286a1b2c10513aa 0x191403085f512fa 0x19ec28289f70a5e 0x189c2978645002a) (w 0x160c29384f105a6 0x994133816d08aa 0xfc5cc426782d2 0x17d413387f515c6))) (q (q (w 0x191400a867b00c2 0x27dc16986270a5e 0x99e44f877880c3 0x17d42ea80c708b5) (w 0x191413289bb069a 0x16042ab80610a5e 0x225c34b81691246 0x24b4018802d0cc2)) (q (w 0x41458f803f0fea 0x1a74349869b06ca 0x10c4217854d0b1a 0x248c2c0857b085a) (w 0x12ec34f86a10d46 0x5a42978645097e 0x1042030c3b300c2 0x253414f8473177a)))) (q (q (q (w 0xffc135826d12b2 0x1d3408b84bf0976 0x45e1de8a1d0c12 0x61c07884bb1365) (w 0x4141de88e5025e 0x5a625f8609022e 0x2532132c18711a9 0x5a440084f508e6)) (q (w 0xef408b8265097e 0x9d413e829e822f 0x45c1de84f51076 0x57c0758a9e82d3) (w 0xa7c162842b15be 0x13d441d8801030e 0x5a446a826d022e 0x5a625d84bf077a))) (q (q (w 0x99613e829904e9 0x12fc37082f50505 0x99448d826b05a7 0x240c25d8117077a) (w 0x3dc077882e869b 0x61c0c08aa1025e 0x246c1628189097e 0xd34136827111aa)) (q (w 0x5a408b83bd1206 0x12ec138895881df 0xd360b480ef0816 0xd3425d82d3022d) (w 0x12ec1358958822f 0xb4e0b480ef0816 0x41c07684bf0901 0x12ec0ad8c3511ca)))))) (q (q (q (q (q (w 0xb241de894d04ea 0x3bc20582d3022e 0x1202083c34d02d2 0x2aa208bc0ed07f6) (w 0x25341f581171146 0x3bc0a1834d020e 0x3be1de81690976 0x5fa083c75b1741)) (q (w 0x1d1405a41178f2e 0x5a60bb86728287 0x2f8c540887101ed 0x9ec36542d3825a) (w 0xed21a6c2f5064e 0x20821d9c3090a3a 0x3ac60743b5853a 0xddc1ba892887ff))) (q (q (w 0xa344df440b80c2 0x22ac336428d93aa 0x117a239c2f11312 0x241c45c445f9182) (w 0x28e2240c3bd119e 0xc8a27ac2751172 0xa64439450585ea 0x13d407784251206)) (q (w 0x10961de88c90902 0xef417a82e70dc1 0x1c5c51e867285cf 0x120638c868b0cae) (w 0xb9c28282f50b4d 0x26d41a44425884a 0x2dec27ac2810693 0x10402585c3000e)))) (q (q (q (w 0x213441e8657007e 0x28c41208c1302a2 0xcac23682ae8a5f 0x1cbc3fd855f1742) (w 0x11b6030837909d6 0x286050847b12a5 0x1b8c385885f0c05 0x18e45f4827288f7)) (q (w 0x1b9a2c0c6e70626 0x169e1b9838d0d4a 0x8dc3458b4713e1 0x1c12116c20d045a) (w 0xd2c49c45b3887a 0x4ac27d45d593aa 0x6c5f145f58466 0x1cbc28f8bea8c13))) (q (q (w 0x9063038241016a 0x2112313c7f50605 0x27c2322c6b11746 0x1c62330c68b08fa) (w 0x198443c866d897a 0x198633985e50c0e 0x12f438c8b01174d 0x19cc0b985e50c0e)) (q (w 0x1d40498097011a 0x1b1c4aa8c128cf7 0x135428f89270ad6 0x1a2c13085190ea2) (w 0x1d433085c30cf6 0x24c303802f004e 0x19cc0b9808d0bca 0x1b1a33dc657012e))))) (q (q (q (q (w 0x1cf41824693924e 0x179433986070d2b 0x24c345809708fa 0x2e143454697811a) (w 0x24c3038075002a 0x2342f280970ce6 0x105c08f86748d33 0x1d44228725053a)) (q (w 0x19cc0b980930c0e 0xf0434c8657012e 0x87435f86c68ceb 0xe344508719069a) (w 0x19cc303802700ea 0x1a6432b85e5012e 0xbc392877506e6 0x24c0468675108a))) (q (q (w 0x13044678bb0869b 0x157c34583ad0652 0xc14373872f0796 0x1c943ba8373069a) (w 0xbc0138675108a 0x25c33980930c0e 0x1ffa182c08d0bca 0x12f438b868b08fa)) (q (w 0x195c0468097147e 0xb401383050fea 0x129420281f8869b 0x147c1a68719043a) (w 0x13ac39785170ff6 0x1b1c2328657124e 0x213432284610fea 0x9c03a8ad90e1a)))) (q (q (q (w 0x24c303802f005a 0x2342f280970ce6 0x1fd433d41f9860a 0xd36182802d004e) (w 0x5cc0258b4b124d 0x545d186570d8e 0xd3418186971682 0x24c303802700ea)) (q (w 0x7e418280970ce6 0xc161a588ce83f3 0x1b9a1a6c1770aed 0xd1c1a08717167e) (w 0x1d5233ac3730652 0x19ee38b86e70e7e 0x19d439487210e49 0x1184232830b04ea))) (q (q (w 0x204402980290b86 0xbdc0fc836d11c2 0x130453884a68d2f 0x1a6601486850e32) (w 0x1a6e44b881f1099 0x1ac44a9848f0e99 0x1a62247c69b0e4a 0x181c24780291186)) (q (w 0x1fec18d82771666 0xeb42af85610fd6 0xdb41b98639163a 0x1b1c33982f703f2) (w 0xe9a34cc6570d2e 0xa0c13684b91372 0xdb4470848f0d36 0x30c23e824884db))))))) (q (q (q (q (q (q (w 0x13c13640b98172 0x1b9c34c86570d2e 0x1a2a136c2f703f2 0x19cc2f283cb0982) (w 0x5bc59180e88507 0x14c4202841d0d16 0x1c6419582fd0982 0x147c2af86bd075a)) (q (w 0x1cbc14185170ff6 0x1c345a182d709d6 0x9b416886b3112e 0xdcc37a861f0dce) (w 0x19cc17b81f906da 0x120c32b86970d8e 0x1194253416f80c2 0x13ac0b687fb08c2))) (q (q (w 0x87402588fb0f9e 0x5be25f816e84db 0x2cda141cb0f0c0d 0x7e41b683731666) (w 0x1b9c363860705ee 0x9b438c44058d2e 0xdcc1c7867f0bca 0xdb420286070ce6)) (q (w 0x1a5c36382f703f2 0x6e435e847c84db 0x149c32b868b0902 0x101638b86a50ad2) (w 0x25842a08a45103d 0xdb447083a70616 0x150220ec2f703f2 0x10744868961002e)))) (q (q (q (w 0xdcc20284bd084e 0x1b1c17b81f906da 0x195c34b86e704da 0x209c382440582de) (w 0x107635982a10876 0x107444b8bf71099 0x101220ec2f703f2 0xbdc0fc836d071a)) (q (w 0x21344de8b408877 0x1182240c30312c2 0x109c2a0881f0052 0x85442d84650902) (w 0x1a2c609843b0e32 0xbdc0fc836d06e6 0x10ee13681a70ce6 0x151406680290839))) (q (q (w 0x69c136843b080a 0x225c422426d83f2 0x12042a08ae3080b 0xbdc0fc81870f46) (w 0x195c0b7826c883b 0x10740e08a1482df 0x5434586730e32 0xbdc0c3846108ca)) (q (w 0x704571896084db 0x1c5c373801d15ba 0xdcc1368685071a 0x1e3c36387a306da) (w 0x61c230846503f2 0xd320b7c2f702de 0x118a136c8cb081a 0xdc40b7818911e6))))) (q (q (q (q (w 0x1ab220ec1f905ee 0x15dc3648a5b024e 0xc2c13a827d1362 0xa84470836d08c2) (w 0xbdc231841d077e 0x10ee0fc816f0312 0xdb421d851d140d 0x5bc0c481f908c2)) (q (w 0x25cc1d3443b85ee 0x118418588e10876 0x7e41b6816f0312 0x13044d7443b85ee) (w 0x304c42e448188c2 0x19fc14785e50e32 0x9b41b9843b01e6 0x9d423282a106e2))) (q (q (w 0x118c1df84610616 0x120434588e106da 0xbdc0b78189083a 0x1ecc2e1416f83f2) (w 0x29da136c6e70d8e 0x1c92147c725020a 0xa3c5b38849169e 0xa3e37b81790036)) (q (w 0x7e4147805510e5 0x107633f8a48851f 0x304303884b0e32 0x10ee35986730bca) (w 0x120602582150f69 0x33c30387190d16 0x1ac21d80c30d7a 0x10ee32b867303f2)))) (q (q (q (w 0x10ea247c7cf0bc9 0xc4014802302da 0xa3c0b7818b032a 0x130438b418b8d8e) (w 0x1c5c16084f2851f 0x1b1c35986730982 0x2fa41d6443b8b86 0x15ac2f2838f0dce)) (q (w 0xdb42b2851f06e6 0x7240d585110fae 0x195c31c843b0d16 0x19cc018816d03f2) (w 0x62c2e186c702de 0x29cc54281f08877 0x4141b88a67081a 0x1acc4cc87251436))) (q (q (w 0xc401481f9002a 0x1bdc21d81790316 0x62e379828482f3 0xa40c5443b83f2) (w 0x10ec0bc418b8062 0xdb20bcc0310052 0x7e401488e10f5a 0x21ac38c443b8062)) (q (w 0x101228ec4b909e7 0x176a34bc1f90062 0x286c3d881050932 0x11f22edc897109a) (w 0x1c3234cc6bd097a 0xa0c38b469b8872 0xe5c1c7899b0dce 0x123c30342838d8e)))))) (q (q (q (q (q (w 0xdb43398283091f 0x176c32b86070096 0x304c12142838d8e 0x12f434c8a4d0d16) (w 0xa0c38c86bd0972 0xc0c40f86070096 0x1a5c2ed86570d36 0x225c1e1802902da)) (q (w 0x5bc01881f902f2 0x21320bcc43b0d8e 0x176e0fc8283912e 0x59c08086f902c1) (w 0x262c4224697908a 0x2f4434b8b668d33 0x5e40be83710bb6 0xc40fc88970786))) (q (q (w 0x26ac2d3469782de 0x22cc38b8c130d8e 0x1a6e34586ef0972 0x2ec4190c27b0641) (w 0xe5c373867b0eaa 0x5bc4b685e501e6 0x221c1b981f911c2 0x5bc4e781cb0906)) (q (w 0x11bc422467b8e32 0x2d9c34d867b0e2e 0xf0c0be8657110e 0x7e40b78183112e) (w 0x5e434b868b0052 0x1264038469b8062 0x266c2e183e90566 0xb14085871717ce)))) (q (q (q (w 0x29d454081450cf6 0x1a6c075880b024e 0x8c0b6881f0c0e 0x195c1b888870052) (w 0x225c1e181790306 0x1a2c0b7803103f2 0xc444b884d0d2e 0x4b437b407183f2)) (q (w 0x7e401882a10217 0x104457683c08567 0x2d9c21582b30dee 0x23840be816f1326) (w 0xace0fc80310542 0xc1c24f81c11469 0x3e41f184bf074e 0x284c4b6815d0e2e))) (q (q (w 0x195c1b9816d0bca 0xf04106868b0e32 0x1ac1368606860f 0x17d40518af10226) (w 0x2cbc1e0830701e6 0x23840a882d30a6e 0x221c011816f0dee 0xacc15086b30306)) (q (w 0xc40bc80710876 0xa8408581f90052 0x5e40fc803100e2 0x1bdc25985368147) (w 0x1c415088870146 0x28e0bc81f90062 0x3ce4cc843f0e35 0xf044de84350e19))))) (q (q (q (q (w 0x25fa085c16f0e0a 0x9d413b82cb02b6 0x12c16e82ed063a 0x181a089c2970d8e) (w 0x49c00782a1928e 0x5bc0fc81510416 0xace05186570d8e 0xa8636382a10cad)) (q (w 0x2ec41f081eb093d 0x22844ab86390652 0x9f437e831d062e 0x15dc09f82c704ee) (w 0xc41d7801714a6 0x299416482dd05da 0x5bc0fc837106de 0x4fe150854d0d8e))) (q (q (w 0x7ae015881f0af1 0xacc40f83af1519 0xa740f5888702de 0xa860fc82a1027e) (w 0xa7415080710aed 0x2eb209fc1f9027e 0x160c20a821d09ae 0x11542f282b90e32)) (q (w 0xedc44882750722 0x5bc33986c117a6 0x7e41b382ed05ba 0xace0c1834c8543) (w 0x1572183c1f90809 0x176c5e18105058a 0xf0c1b882b3060e 0xc1e0b781f9112e)))) (q (q (q (w 0x21344c782a1112d 0x5bc339817303f2 0x12c59287528543 0xbcc363802505ba) (w 0xac0fc881f0c0e 0x1c5c25f8be8804b 0x1b1c2e188d30ea6 0x940e08904862f)) (q (w 0x181c02582dd062e 0x1b1c01581f9103e 0x273c38b402585e6 0xe645c785e4862f) (w 0x1c344c7829d12ae 0x5a434583c109d2 0xc40b780150fea 0xac0fc881f0c0e))) (q (q (w 0x7e43e08844869b 0x19cc0b9802486cf 0x961a6865702de 0x9dc3f28113058d) (w 0xf0c4c18bc709da 0x943e083670416 0x207c303834d0cae 0xac16e816f03f2)) (q (w 0x9617986c70062 0x9400c8a690af1 0x1f4c45781be8033 0x9242928635027e) (w 0x83401282f30056 0x7e40f5829d10a2 0x44e018801911e2 0x541fe85450b01))))))))) (q (q (q (q (q (q (q (q (w 0x7ac14e81130d16 0x1b1c01581f90032 0x311446d401985e6 0xc0c15085b28227) (w 0x236a0f5c019004a 0xf0432b81bf07ce 0xac42686c103d6 0x5bc00c80250062)) (q (w 0x960fc82830033 0x94438082570349 0x114423282490d16 0x7d408f840902be) (w 0x2fec5798bf482bf 0x696363803f08fa 0x1af40628a710e31 0x15f428f815f034a))) (q (q (w 0x1f5c26a854d0a2e 0x3e40d785110a1a 0x13c014855d0b86 0x5c01f805d003e) (w 0x225c38687bd103e 0x5cc01281f90032 0xdb20afc16f0ce6 0x225c422899b072e)) (q (w 0xf0c52081a71826 0x225c35e87190d16 0x640b7803f0ce6 0x10452041a583f2) (w 0x170c128c1c903d7 0x1a2c0d280330072 0x57c303867302de 0x6435e871902f2)))) (q (q (q (w 0x2fa403341a583f2 0x138c2c68a83097e 0x2bbc28887d70c8a 0x1af4339889702de) (w 0xe42e18041006a 0x7e400c81790066 0xa3a01ac15f0c0e 0x170c01a8257839e)) (q (w 0x640fc80330072 0x170a01ac1a502f2 0x1a6212bc1a504ae 0x35c11d82530266) (w 0x97c0a382b681af 0x33c1b880d7014a 0x9444b81c104ae 0x7c0d281f90032))) (q (q (w 0x273c245401f806a 0x130c26087171762 0x6435e816f00a6 0xdac19e402583f2) (w 0xa344ea8939072e 0x21142c6802500c6 0xfc00f8aef0fae 0x225c1e181a5006a)) (q (w 0x19cc0b781f90032 0x198200fc15f034e 0x1f3c3364025949a 0x21142ea86c70096) (w 0x19cc0b988970786 0x135434940358bca 0x98442285190baa 0x942e180350d16))))) (q (q (q (q (w 0x181c00f85e5149a 0x225c1e1817302be 0x19cc0b781f90032 0x195c00c8306803f) (w 0x1c4047401f803e 0x23845474035803e 0x205400c8887006a 0x18e00f81f900e2)) (q (w 0x23e2e18c01051d 0x11bc2d189df0e2d 0x1c3421a8705027e 0x225c159816f0786) (w 0x83400c888706e6 0x89c5b388150e32 0x2f440fc8071040e 0x14c04740a5803e))) (q (q (w 0xc343738033014a 0x83438c80630712 0x17940388207102a 0x64443816f006a) (w 0x24e2019c01f03f2 0x149409f89d5067a 0x5bc1e18245108a 0x7c47088970566)) (q (w 0xcc345801903f2 0x18e02987ac806b 0x4fc1cb852517d5 0x12cc031810b1336) (w 0xd460981c90b86 0x5bc1e18207041a 0xacc32b888711c2 0x7c0fc8019112e)))) (q (q (q (w 0x213403880330d16 0x660fc8019112e 0x221c185841d08fd 0x64359816f03f2) (w 0x81c0be80a30062 0x3cc359401f83f2 0xdb2019c1f90032 0xcc01880a3075e)) (q (w 0x7e0b781f9003e 0x2d04313403382f2 0x12fc54140358e4a 0x7043a185970cfe) (w 0x1c600a868b15c6 0x1c2047c0190e49 0xc0c04787f50056 0x6435981f9087e))) (q (q (w 0x1c92038c03302de 0x14401980190fea 0x1c600c80710dee 0x29c0a582b706dd) (w 0xe4068838f0152 0x28e25d8718811f 0x19cc0fc808f091e 0x7ac38c408f803e)) (q (w 0x12fc25d868b1826 0x23c2e186570986 0x1c432b81730096 0x181c0b7801f0ce6) (w 0x9b435940718d8e 0xbb413a408f8c0e 0x2961cb836d0b8e 0x29e47d87cd04c1)))))) (q (q (q (q (q (w 0x15ec0e089d708a1 0x147438c851f1482 0x179405283f90972 0xedc260868b014e) (w 0x7e41948bb114ce 0x5bc00f867302e6 0x1ac439286c70096 0x1c72052c0f90032)) (q (w 0x294067c04b0582 0x1c436386070d66 0x13cc34540a58032 0x30945d884c10972) (w 0x14443eb854d0a3e 0x5cc02580a5035e 0x1b1c30386730d66 0x5bc00c801f00e2))) (q (q (w 0x195c0288034814b 0x64038808f014a 0xc5c33a40338066 0xe5c13f831f068e) (w 0x170c32b80250d7a 0x2384379806300be 0xcc179872506da 0x7c00c816f03f2)) (q (w 0xce06080ba804b 0xfc31c88bd0d8d 0x18e00c8725004a 0x290438c84b91535) (w 0x18c57787d70a3e 0x195c0e4816f00ca 0x15aa038c01f0ce6 0x30452a408f9622)))) (q (q (q (w 0x9400c80710b86 0x5e401a40718d16 0x9400c801f00b6 0x2fa461286c6814b) (w 0x1acc0fc8545117a 0x18c57785110a9a 0x170c0e7801f0ce6 0x1c9403884c10e2e)) (q (w 0x195c0b780250032 0x169c54140c1814a 0xac02e836d0d8e 0x1f5c2b2858d0182) (w 0x18c0e78aef0a22 0x19cc0b781f90b86 0x130438b8657003e 0x7e01280a500e2))) (q (q (w 0x1c400f804f07f9 0x7e0fc8025014a 0x1794373807d16bd 0x2ec0f980c30196) (w 0xb8c02783fd00c7 0x1c600f86d70d8e 0x65c1af807b0529 0x1c645f5851f0f8e)) (q (w 0x207c29e8bfd0972 0x21cc16882d717ba 0x1e4c12e8b370656 0x236406186e70bca) (w 0xb8c0388673101e 0xff400f86d70dea 0x30603086c7009e 0x295c40f896112e9))))) (q (q (q (q (w 0x1e4c59b84b910e6 0x203c46c80c30dce 0x13c1fe801f0312 0xa54480871881af) (w 0x147c09084b90f8e 0xc0c1248a0b0246 0xb5c5ee881f0a7a 0x1f437a887305a2)) (q (w 0x1c5c19580610752 0x1a2c3c986a5075a 0x19cc2f283fd08fa 0x3bc31a40f38dae) (w 0x247c373410b909a 0x35c027801f01e6 0xef451d8a1c81af 0xc0c426843d0e0a))) (q (q (w 0x35e42a80d681e7 0x30606086c7009e 0x13c019c81f0065 0x3cc3cf899e8243) (w 0x2e2079c5270d16 0x48437b80f314c2 0x149c02783fd0d16 0x12e45f540b98ad2)) (q (w 0x203c46c80c31762 0x2e403889ff0ce6 0x15a42af85270fd6 0xff400f86d70182) (w 0x2462038c6c7009e 0x1c645f58b450556 0x2ec403d84b90776 0x1e4c20f863f06be)))) (q (q (q (w 0x236406186e70bca 0xaf4345861f101e 0x7c36b86c705c6 0x18c339407b80c2) (w 0xb8c21c843d00f6 0x13c1fe801f0dae 0x1b1c32b8071009a 0x35a026c7c70606)) (q (w 0x18e363804f0172 0xeb40e1822109a1 0x157c12582491646 0x18437a861f0a3e) (w 0x1c4026806280e3 0x32c2f286e70f26 0x1a2c00f880d0186 0x1b1c32b804f07fa))) (q (q (w 0xce02780330dee 0x16ca026c1210ded 0x18e181804f16f6 0x15941d688570f25) (w 0x1b9c609824b0a4a 0x18c19483450696 0x7c0198121009a 0xce02783fd0d16)) (q (w 0x1a440b892508f9 0x7c3c9868b0652 0x2dec02c801c809b 0x136373804d122a) (w 0x19cc25c8b870e31 0x5b40c3818305c6 0x16600f86d70e1e 0x205c1068aad08f9))))))) (q (q (q (q (q (q (w 0x1b9c3c9868b1762 0x1343638059003e 0x1794506804f07fa 0x154373833f0f26) (w 0x154439801f0066 0x15943bb40338066 0x19cc3c9830f075a 0x1c5c00a847d0d16)) (q (w 0x424077884c809b 0x155c31f803517ee 0x7c33986d70eee 0x21400a847d0d16) (w 0xb403a81bf0122 0x6ec29581e50d8e 0x1343738a870196 0x244042802d0e1e))) (q (q (w 0x7c0198075005e 0xdfc0514055809e 0x1c3c02686e700aa 0xb403a804f0dae) (w 0x179400f8091005e 0x1b9a026c033010a 0xdfc3c987190976 0x2142f2801f0dae)) (q (w 0x2e1c05140558066 0x1660b986d705c6 0x2b6402c852b0d8d 0x19cc01787250d62) (w 0x2142f2801f0122 0x15402686570066 0x5cc1718b8680b3 0x1b5c31a884d15b2)))) (q (q (q (w 0x18d2031c673003e 0x1c6403186c713f6 0x32c02c8bf70976 0xcc04285e50122) (w 0x16602a804d0cae 0x1a655180170c69 0x1b5c19484e712bd 0x195c2f2801f0ce6)) (q (w 0x11f440b868b0d8e 0x15404880690d16 0x27ec04280590dce 0x1a602686c70066) (w 0x1542038c2e316bd 0x1c6403188b10522 0x6e438b8071147e 0x1d436b868b08fa))) (q (q (w 0x179400f80910ce6 0x1b9c04280690cae 0xcc026805500b2 0x2fdc031866c80e3) (w 0x24403480710192 0x195c01980850bca 0x1ba031c055009a 0x1a61948bb103da)) (q (w 0x1c63928ad90d61 0x1b5c18980690aaa 0x1c5a034c6b300ea 0xca41a5871911d2) (w 0x1b1c0388323097a 0x8402780c900d2 0x7c0488673005e 0x15401980850bca))))) (q (q (q (q (w 0x13e03180590dce 0x14642ab82bf06f5 0x13c23e8071111a 0x16437380630d66) (w 0x19cc2f2804d0cae 0xcc03a8091010a 0x2a9a019c01f0dae 0x174212404d820a)) (q (w 0x28645da872a809f 0x2b2c25c80850e2e 0x2e841d687190f26 0x153c3f585130abe) (w 0xa043638b1d17ea 0x21dc00b88a904ee 0xcc2e1801f0dae 0xb6a02ac04d0cae))) (q (q (w 0x18e41bf8a0f05be 0xa8c36385e5054a 0x9dc14080c70522 0x26644548bf71162) (w 0x12ec07787190d62 0x1bd402680550dce 0x184019801f0dae 0x1c64414852080ab)) (q (w 0x12ec23e807d0ad6 0x1b5c0bb8169030e 0x16634585e5003e 0x19cc23e807d10d9) (w 0x1643ca8bbf023e 0x1794345871703aa 0x1b5c06380cd097e 0x5c01985c3003e)))) (q (q (q (w 0x1543928bf7108a 0x11f40e4886e80c7 0xdea034c6730d16 0xeb42af87c7127a) (w 0x1f403484c10e7e 0x1e545df811f0ce6 0x1c9400b85c30cae 0x1a62f286e7108a)) (q (w 0x74249802f08c1 0x1c646b8187029e 0x1b9c36b879300d1 0xb24206846280d3) (w 0x21440f802b0052 0x1b9c038879500d2 0x1c94422801700c6 0x156019801f00aa))) (q (q (w 0x28740e4827714bd 0xf4c2b340638cae 0x1a2c03188e5030e 0x25845fe85c3018a) (w 0x2c7436383031682 0x3bc3738033009e 0x7c02a8635109a 0x7042b5867280c7)) (q (w 0x5446b88e50d16 0x195c6208a1c80d3 0x157c29387eb00d2 0x17943c983ad0ad2) (w 0x1b1c4b085c300c6 0x1b9c019804f163a 0x15431a884d01de 0x1e4c1d64063803e)))))) (q (q (q (q (q (w 0xbbc01e831080d3 0x73c45f826508ca 0x21c38b83571396 0xeb438c83730972) (w 0x1a42c686d71742 0x9dc5fa87eb0abe 0x195c2e186c7143a 0x13c58e8ad9141a)) (q (w 0x7c01980ef0dce 0x21344b08b4100c6 0xf602a83030c6a 0x3144ff84ef0d15) (w 0x53c3de803f0cae 0x170c00f86d7103e 0x274202ac0850066 0x149c2be824b03aa))) (q (q (w 0xee4004854f0a92 0x14c427b84f90b0e 0x12f4345806117ba 0xddc1ba83790e32) (w 0xc0c5fe843d083e 0x170c37a861f00aa 0xaf43638b1d05c6 0x1b5c019803d10ee)) (q (w 0xe6a02ac061003e 0x12fc25d8717139e 0x1c62e186c700c7 0x195a03dc4bf0e2d) (w 0x2140638a0d00e2 0x1b5c17180550dce 0xcc01e86c7003e 0x5406d8a0c80ab)))) (q (q (q (w 0x2fa45ac86590122 0x1b5c36382e30dce 0x6ea038c033003e 0x540c184bb0896) (w 0x1f1c0cb8718810f 0x2e6124851f0976 0x11f403e80150d16 0x5402d80870ce6)) (q (w 0x1794363801f0dae 0x21e01e805500e2 0xb8c031c0630cad 0x170c04380628183) (w 0x1b5c36382e30066 0xf402a8071003e 0x21e0d380c080c7 0x2e2060c1970145))) (q (q (w 0x195c00a868b08fa 0x18c03a8091010e 0x1b1c02a85e500e2 0xcc2e1801f0dae) (w 0xa644224055807a 0x271a031c2c91056 0x1741748063002e 0xadc15d803a80e3)) (q (w 0x12e43bc88bb03e2 0x2e841d6871906e6 0x40c12585250aca 0x28340df81c101b6) (w 0x27ec01887470652 0x5c31a88ff16f6 0x1a2c019801f0dae 0x15402e80710dce))))) (q (q (q (q (w 0xcc0388b07002a 0xee02a801500ba 0x12ec2f28aaf0e31 0x21cc1a180c70e2e) (w 0xb40188169141a 0x2d0401a830302da 0xf400f86d70076 0x199201ac05500ba)) (q (w 0x179423e81c900fa 0x19cc06680c70d16 0x12ec60d87188077 0x179401783430e2e) (w 0x1b5c01d8a210176 0xf401985c3003e 0x154452867300ba 0x2d0418180350cae))) (q (q (w 0x24cc32b407190e6 0x21e01985c3006a 0x23fc51382dd12cd 0x11f444640b98c6a) (w 0x2e440f8075010a 0x21c28f87510af6 0x1c402a805d0d16 0x195c01e817303e6)) (q (w 0x308c1914087806a 0x14a416e85190aca 0x1e4c25e8719170e 0x1b9c04385e30bca) (w 0x1b5c0f981730076 0xf401985c3003e 0xd432b805500ba 0xc4180820a8067)))) (q (q (q (w 0x18d442688ff144e 0x15402e8091114a 0x18d201ac071006a 0x19cc0198bf7143e) (w 0x15402e8071006a 0xd62ce85208067 0x14c17a83450645 0x834466403b8d8e)) (q (w 0x130c345808b133e 0xcc30384bf0e2e 0x1c9407786b080ab 0x1ccc10a824280e3) (w 0x181c02580550ce6 0x304c345801f0066 0x1c640d384bf0986 0xecc23040558976))) (q (q (w 0x5b404581b1133e 0x1b5c5be88ed0ce6 0x1a2c0198607003e 0x69c25f84c31826) (w 0xbd42db84bb0e32 0x181c02a86c70076 0x67423040558066 0x45445d82f516ce)) (q (w 0x10c0dd81bf0d8e 0x540198607007e 0x1182043c5c3030e 0xbd448a809f0f32) (w 0x27e25d84bf030e 0x1f64085821502d1 0x30da05cc0150d16 0x2f340a0854f09e2)))))))) (q (q (q (q (q (q (w 0x291423082dd005e 0x1b1c19980b908ca 0x1c5c38c81d5013e 0x7c2e184bf0976) (w 0x1a2c0c380330c0e 0x27e02a8657002a 0x8543bf83730069 0x5043398733047a)) (q (w 0x1b5c23087f3005e 0x61c0198607003e 0x14401c80150d16 0x27c02a86570e32) (w 0x195c5a881c10976 0x1b201ac09f00aa 0x76c02880390612 0x195c5a884bb006a))) (q (q (w 0x2d440f4809f00aa 0xd602a8657013e 0x15633987331829 0x170c38b81d50285) (w 0x7c01986070e66 0x1b412a8bde80db 0x181c00f86730e66 0x34c34580d10066)) (q (w 0x2c0c098406d806a 0x170a036c06d02ee 0x16dc069868b0a7e 0xd4068806d0cae) (w 0x19ca01ac0330c0e 0x181a036c6d70f36 0x1b5c019809f8a06 0x543458673003e)))) (q (q (q (w 0x12fc22e87168173 0x1b5c01f80510b86 0xd400f80150d16 0x6ec11988ae8193) (w 0x60c0458aad1342 0x32605c80c9019b 0x324363805f0199 0x22c36840b98172)) (q (w 0x3360a186068193 0x28aa05cc0b90145 0x304c24540d38afa 0x12ec05489cf0456) (w 0x13c42c6806d0116 0xb8c525854f0fd6 0x1b4c36387170742 0x1b5c194834506a6))) (q (q (w 0x195c0198607003e 0x34401c80350172 0x1a2c609883c806b 0x181c01cc4bf0986) (w 0x195c02580b90066 0x1b601986070172 0xd40368aab0d8d 0x16dc01c403581a2)) (q (w 0x181c01a80b90cae 0x5cc44140358066 0x1b5a01cc6730e66 0x13ac41185e50182) (w 0x7c01a8b470166 0x1c32036c0330c0e 0xa4420c8403103a 0x128c4e7807a8153))))) (q (q (q (q (w 0x162c1b186730152 0x1b5c25d871906fe 0x1fec41185170bca 0xd45a380b309d6) (w 0x1ee0198607003e 0xc0c31a89431681 0xcc03686c700f6 0xb744b280a280db)) (q (w 0x2d427588230646 0xd45a385e50dae 0x1b1c1a2803f003e 0x181c03685b70096) (w 0x2d1c120406d8066 0x54345801f0c0e 0xd403686570066 0x1c54275406d8976))) (q (q (w 0x2a6025824280f7 0x27c412180870cad 0x181c5a3806503aa 0x1c5c019806d003e) (w 0xd425d8b45097e 0x2582032c4c30d16 0x1443f989b30fea 0x304c0544087830e)) (q (w 0x2312054c68b0cae 0x1e0404381c100b2 0xec054818700a2 0x1a2c5a280650b86) (w 0x1b426184bf0976 0x181c00f8035168e 0x33434540358066 0x1e040e08033002a)))) (q (q (q (w 0x2fa402188de8077 0x1462e186e70d8e 0x2454194890f00d1 0x7c36b85e500a2) (w 0xd437380330c0e 0x1fd442640518076 0x2bec1ad801d126e 0x61c17a805f122a)) (q (w 0x16601d80350dce 0x1c5c0ea840b117d 0xeb427687490dea 0x238c397855f1742) (w 0x19cc0e884b90d8e 0x157c5d087190192 0x2fa4471872f0a3e 0x170c02880590d8e))) (q (q (w 0x1b5c00a868b0076 0x1b9c0198607003e 0xde40d4403b806a 0x39c23640518dae) (w 0x100c2ba858702ea 0x240415382fd0a62 0xeb419584b90e32 0x208c3fd855f00a2)) (q (w 0x1bd449384eb0e5e 0x120c36386e70dae 0xd400f805180c2 0xcc303803b0cae) (w 0x157c5d0866c80b3 0x1645d889270e5e 0x7c36b80350dce 0x181c363803b0cae)))))) (q (q (w 0x63c20540658066 0x157c24583ad1742 0x1a6276872f0e92 0x1bd460989270fde) (w 0x2ec403287170cae 0x7c36b86c700b2 0xd437380330c0e 0x1a444140598076)) (q (w 0x7dc33940658166 0x102c0b681890326 0x1d24245846508c2 0x1bd427584ed0a2e) (w 0xde438b805905ea 0x7c36b80350dce 0x1a60198607016a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950939722104838),(3,1753174),(4,103375185313602399407587406),(7,69823362131476081516896302),(8,10604134430),(10,1581239),(12,14698537072),(14,136354878382177),(15,1794160),(18,14698135664),(25,1302640),(26,1843312),(28,539798076422293451014121185302),(29,100612965269530),(30,10671243376),(38,1040432130981879922),(39,1058472920454783090),(40,5050874654341218674858791950082074),(42,539798076791228337436114542617),(44,117655395500058),(48,67),(49,118211393200270),(50,164715609117155299606559870837244756705302),(52,74957607178210106071777306),(54,15100436592),(56,123709689544818),(61,86745039725303814443991066),(71,34759015656393339046174742),(79,5829734138824398217275),(80,9150643533480057020530),(81,15100510320),(82,14698340464),(83,2398342469450127876118),(85,15705260122),(87,3394610782210705539094),(94,5030609574688195330716653394485294),(103,396364601266462751),(105,126034796857414182844719159),(106,1135012671697158205),(111,262473513392659557448776220682),(112,1378164162030895155),(113,123617129618052973334986786),(114,120960977428594),(116,14905419600110310195234),(119,1058472921126355058),(122,4464621025927757307959),(123,12081004712),(126,10847144907794660253702),(131,1292601819042373720),(133,123709689282674),(137,71032472508556705922474015),(139,562081301574764766021884788850),(142,127005874454574),(146,19109802617489906538005272892369387551),(152,102816619053134),(154,14352026281799475060742),(155,2029367048982220718102),(156,1414190210337841178),(158,98967926169768),(160,842273745968218226),(161,35737886253082),(164,15705047104),(170,15532703502249109282872),(171,9150517408498885935224),(172,16644882552),(184,10552519497145680912406),(187,102816619552880),(189,136355146301553),(191,6936818041063652671602),(192,12148170866),(194,102816619585650),(195,12282388594),(196,12550824050),(197,986406529720017050),(198,1117019716348993711),(203,104576695600647841765367834),(204,128655813328992),(209,1117015867252736089),(212,16711123056),(216,12550840477),(217,698093680397115414),(218,1288112510515535901),(220,36573585126071831024336951),(233,963870386419859479),(236,56524071293057989585592434),(239,846816880043695580120248672326),(240,16644915320),(241,12617998487),(247,7084369463005371957271),(257,8670987648019868377263),(271,123617277192009961460531234),(273,1277980),(276,9150449853955188408377),(278,626463553309282910957849534489),(284,9003060573691461648498),(288,9297870667660162244634),(289,2398346976348290105366),(291,391848905736118303),(295,128657893761120),(296,37783174906860529969782809),(300,4612208489316584456252),(301,116010759012502),(305,10552596076484711604255),(307,8671010169867034353871),(308,1805998431794724930),(311,3357676757270472679446),(313,66196141802114400809312278),(314,14228750536),(316,1765467134257324038),(322,1035946125889749142),(323,70730646931632093518160014),(324,121510599188622),(325,74961924229800237919944863),(329,9298212975317508284491),(343,7707625169460437423101979533148226),(348,15906595021),(361,1058448728514576526),(370,4206308056053152637004),(371,9298276035065322070130),(373,120410819158130),(375,14295916658),(376,120410953375858),(378,14430134386),(379,14698569842),(380,4125806661722910743014263376384913609589063714),(385,1425454),(386,9187464955233519714418),(388,1135043461982658740),(394,1013409982253522998),(395,1135043453391888496),(400,7933045821430000328857),(406,10603585566),(414,136903762043084),(416,1013431426891849943),(420,8670947113974021800089),(423,69823841746828046554751146),(424,14564114486),(426,1117015867454570701),(428,7626493056676983223126425174900802),(430,127005942538415),(434,113647550407924927855714425),(436,990912328974811250),(446,126035128903319903525101618),(456,139103053766856),(457,8080606254972510920768),(458,9335110967620418527346),(459,121510733349021),(462,4612208495362153349176),(463,1062978719843835950),(465,7600923335263932358715),(466,284753715308100463677694885914),(472,15436611648),(474,8670956121173276180594),(476,194620672491619),(478,129208120270962),(479,15705358563),(480,15436898419),(481,15705333875),(483,206716307021912),(485,157784281145373),(486,128658297323616),(487,9298276029016866521177),(488,15436824666),(493,13651113095330674655303),(502,19109802617489906722472713629464903711),(505,117655865139289),(506,128655746277440),(507,1621357445551800360),(511,8671005642625155195053),(515,940939013525403961419945697309),(521,8670987641972487217325),(525,284754017687192385712879280150),(527,19109721485375914416294164928947306530),(528,105565398114368),(529,122407096840658888262115334),(530,1058472920454709362),(531,136354610241650),(532,1058458625931321514),(533,138554371571884),(544,14352071350785258668078),(548,777502511240898437642916806682),(555,1139545409791606890),(556,15033958464),(557,100616455323807),(559,113647624244424871515144248),(560,134154512908402),(561,124258908258418),(564,1589834447854518322),(565,8265105228602035347534),(567,1121523315976298665),(568,11843327642267988451354),(569,8670983145520625279090),(570,136905641074802),(571,136905640812658),(572,16979836958),(573,623991301299312499258460430386),(574,864793393506418749),(576,4612077867333056913439),(586,8634085150470546735193),(590,75264229494205337832972438),(597,113261912268854),(598,15704752156),(602,36272091640008665385680948),(603,4543799557759496850596632258363447),(611,1751936541212622854),(612,13651153631026661179442),(613,34760011924706101771321366),(614,1842008533760032774),(615,14499591230488700059682),(617,3449143),(618,3514655),(619,3547451),(620,37782916774058281973399612),(625,3514649),(626,13825671192),(628,1884267),(632,3547423),(634,8671010165468853559449),(635,3187043),(637,12617998506),(638,9187537021625127215218),(640,14905428604010761609222),(641,562999985562935327),(642,118761685434482),(643,173179188764703),(644,3186995),(645,20871389240),(647,4612208489316584267836),(649,3547447),(650,120960977199218),(651,3416379),(653,13872496542762679066649),(659,3547457),(662,1787984033285242946),(663,74961038587870233781198879),(664,1824012830304206914),(665,29058670652),(666,1837523629186318402),(667,1058449279075868826),(668,12618469225971206258775),(672,15235399794),(673,13825949754),(675,9150593972441799458873),(677,34760196396652087829258262),(681,414381199000330266),(686,1053944579131490446),(689,138553901154351),(694,252231819058208793),(701,3383667),(702,3416435),(703,3039579),(706,1058466322848276639),(708,1032479775902164654429017956383),(711,4612231017211802386520),(712,4464634540573453680695),(713,3039553),(716,1058448729051619482),(717,409872651033993247),(718,1032495794575179479632694444058),(719,544997683224911928),(720,29319808829440772280672285),(722,1589839392301080632),(724,33853944816845430664478764),(725,12214460470),(726,1116998272919207993),(731,1013393482733314071),(734,76171477175660780352585842),(738,15704719384),(742,94909347827387610566189106),(746,1040455773166624921),(748,1040449725315539103),(751,123707340349597),(755,12618117929805699014681),(758,13825916982),(762,129205167038621),(763,8043708259925788049435),(764,26296350451649647636463647),(768,1058472916629209118),(772,8670897558982810214558),(775,87971601817753),(780,14315123814493904920642),(781,8043645193034236928064),(784,123707273224246),(785,10671595673),(786,1017933926738837618),(787,1040432131183132718),(788,157788307726395),(789,4612122900030191558685),(790,12215115830),(791,15704965174),(792,12214255663),(793,123615100291544634567647238),(794,1884334),(795,15033876534),(796,819738702582046743),(797,8634116675671562698867),(798,3579078226249758760989),(804,12765583798204147130397),(808,8302003222551797006486),(823,15436562490),(834,1139547609016713330),(835,138553901154417),(838,16644685944),(842,292766965087592477),(850,1585333595798208599),(851,9298140911124588765262),(852,103367400765086945107173401),(855,15705358542),(856,1917134),(858,1117021912754937976),(861,8043744286519219970071),(864,8670987648569691291822),(865,213862125977699),(866,8634040080387332194393),(868,102815746965618),(874,9150598470542459920441),(876,136354609979506),(880,76171477279255118197964914),(884,136351992635512),(887,1139531116342476954),(889,8523382168583801094294),(891,1687726),(897,124259512541298),(899,12987453666284765192284),(906,126035128862779262621941786),(909,1058448728715903022),(912,69823546729544850863652978),(913,136354475917432),(914,1884366),(915,129206173704365),(917,11437526309087280939033),(918,94905288935630121780789279),(919,3383583),(920,37782289463144991978414102),(921,981886980864598043),(922,118761685926041),(923,8264979067335235330075),(924,9150621011629736509529),(925,11437373169657520209951),(927,1117015863091658841),(928,1288079525166702614),(929,29058670648),(932,3449209),(933,6899906535768945041562),(934,1058473471284658290),(935,15436873824),(936,3383611),(937,396364601467592726),(938,4464634536726975152184),(939,8486484160886587252763),(940,15436873841),(941,2892063),(942,23689682966),(943,10603995166),(944,4464580488031405129753),(945,391848905467682847),(946,539796867865449282692048142365),(947,70730646931632093517963423),(948,136355146301543),(949,12483043386),(950,15033909306),(951,55617339620467223978008607),(952,13893189703),(953,37783138157505163483897887),(955,129361814882671981649944602),(956,127008023109834),(957,129207314800791),(958,544971292731129894),(959,1441220604597854264),(960,101167351930994),(961,15704342625),(962,15705309290),(963,29058392090),(964,37783396492990289057349692),(965,106115557187752),(966,136354475212913),(968,14630527066),(969,981870488190722141),(973,10551947485560669921311),(974,864776897878794299),(976,235848935399449),(977,124259512279154),(978,157236270161951),(979,2629947),(980,1445688469694595114),(981,4611978784842518511658),(983,725165861937872960),(986,35738154688534),(987,396364600662286361),(988,1139513522008596634),(989,968361891486441614),(990,932341340871843994),(991,8634098642579275219111),(992,1058448728716075162),(993,37783175050993310903001119),(994,563013731270271036),(995,3383643),(996,3579082731499056414746),(997,12802558334100885135386),(998,2580767),(999,4611951758295274070038),(1000,1013397337870090382),(1002,8264857495984155508782),(1003,3383607),(1005,2629943),(1006,752136875589967894),(1007,101167352111273),(1008,12654984380961251581974),(1009,2066283055127776673814),(1010,3449175),(1011,1292580927314640918),(1012,3247018808625449877526),(1013,3383639),(1014,15705309280),(1015,3209985700644520189978),(1016,1292563332980850710),(1018,1040432131183337622),(1019,9150593984536427307062),(1020,16913318012),(1021,3416445),(1022,932341891634380959),(1023,1441218405574606903),(1024,1062978720179241074),(1025,1135006073687965820),(1026,13825720350),(1027,113262583488576),(1028,13825998912),(1029,103366643802285),(1032,986406526230118514),(1033,8707921672962383143112),(1035,436899747295928380),(1036,120411020517526),(1037,8670811988390866919538),(1038,1062978718233223343),(1039,932341340804694166),(1041,3416411),(1044,1032495794575179479080858001434),(1045,127008023109774),(1046,4243043903368260198426),(1048,15704768542),(1049,1017933926604423282),(1050,1040432130981970062),(1051,1134992872366907451),(1052,8486340029205837258813),(1053,1058472919582457970),(1054,35737886253078),(1055,4543799551110257259754182165364767),(1056,32040223946947669793529866),(1057,118761685950614),(1058,1917158),(1059,8486340030308973068315),(1062,1917102),(1063,1135030266030686301),(1064,129206173802669),(1065,1116976274834137143),(1068,842273746773524594),(1069,4612208486566060326968),(1070,4612208486566060294173),(1072,102816753819802),(1073,571983612963129057768741756954),(1074,309521584070553912365539541018),(1075,9298275992726473170974),(1076,1013412731167154318),(1077,175930249584699),(1080,102816485294234),(1081,1835214),(1082,175929981149239),(1083,1687649),(1085,9150449851754554531870),(1086,9150643533478245032050),(1087,106115086680118),(1088,116009215451293),(1089,2066283061724846440470),(1090,4464359791307088150553),(1092,103915594293390),(1093,96218677321870),(1094,11585073225236054728730),(1095,124259243876466),(1096,986399382491603098),(1097,9334998371030180708458),(1098,9298276019114752237646),(1099,1058466323049865370),(1100,1693481561116835896),(1101,1396207697464320022),(1102,8302021240799134081227),(1104,123709890977992),(1105,1121520563573293170),(1106,118210050777247),(1107,127008761389254),(1110,103916399558813),(1112,113813010899103),(1114,8523229028602338467990),(1115,12886384817),(1116,1058472920589369458),(1117,1116998273120706712),(1118,1040451924875534486),(1123,1445719259778662482),(1125,842273747041992818),(1126,4464503914743447609375),(1128,563009333223759931),(1133,129207314800838),(1134,157786428899416),(1136,120410617782426),(1138,124257364795506),(1139,124807925784691),(1140,37783396492990288788676637),(1141,3394610782212584628246),(1142,252231819058208790),(1143,284752808613717738307371589654),(1146,95668115750942),(1147,972883632921452694),(1148,1103511113872875695),(1150,3579060201952221806617),(1151,1040449725517127830),(1152,12765709902292852490266),(1154,391843957598208031),(1155,1139539913509396685),(1156,11585253399457786454071),(1157,70730241089731879131857010),(1160,3247018808627060531226),(1161,4612208495364301086808),(1163,1058448728514576498),(1166,1441257444478517278),(1170,118210050850999),(1171,1288077325875011610),(1173,7600743172038122463310),(1174,1040434330542137494),(1175,869297544366366874),(1178,9150404801458388541468),(1180,1117019716349255887),(1181,1121523315238363340),(1183,554655172828305338993608933524),(1184,824254950284402785),(1185,1040449725315530910),(1186,27649384508),(1188,127000640020519),(1189,414381198799003674),(1190,16376414322),(1191,170979897040927),(1192,9150580471538992431218),(1193,1099007517198532722),(1197,1288114711418036255),(1198,869297544567799922),(1199,118761685508210),(1200,15235137650),(1201,118207567044691),(1204,8670987648019868508330),(1205,1878069771875745884),(1206,37783396492987538466070557),(1207,111838699131638170830815282),(1208,120410080764018),(1210,1121520564580032626),(1211,120960977182834),(1212,1139534962686836850),(1213,1058470170803527855),(1215,127008761258150),(1216,1135041810500395123),(1217,157236001693727),(1218,9298140883638609731611),(1221,1040428282691272873),(1222,7748434238013682426006),(1223,129207382008015),(1224,932346290217803935),(1226,127008090284233),(1227,3911160149773885464586),(1228,1917007),(1229,1121523315976560841),(1230,14765744330),(1231,103366643630194),(1232,102816619479190),(1233,134153036587122),(1234,76171477238698530483658866),(1235,6973711533059362496566),(1236,15033679902),(1238,126456119107681),(1242,129206509478086),(1243,1058472920455176397),(1246,1135036313882026191),(1247,1044962122311327951),(1248,1040451924875927757),(1249,238050106335263),(1252,71032952232058840738758770),(1254,227052842377241),(1255,1134973634403524720),(1258,127008090284239),(1260,127007486197961),(1261,1058472920723677391),(1262,436899747295649818),(1264,19194404895),(1265,1121525514999652527),(1266,1121520566325100658),(1267,846779546565165170),(1268,123159128260666),(1269,571996609764109550677863374870),(1270,134152768118898),(1271,76171477324280667164786838),(1273,1135036313881641003),(1274,129207314800733),(1276,120960977641626),(1277,127008023109787),(1278,1058472918575865970),(1279,12618090910408166268950),(1280,12618090910408166268998),(1281,37783396492985339442855992),(1282,8670816494190054449266),(1283,103366643654770),(1284,1058472920723611762),(1288,623992811276126011666770133146),(1289,9298023808193931911324),(1291,15034073184),(1292,71032915230462858631528562),(1293,1040432681274695830),(1296,118208238706845),(1297,1040455773166624934),(1298,228706807717947),(1299,8523413693780991590574),(1300,1058470171944542378),(1301,111829918476942290041921591),(1302,129204025663563),(1303,11437499272096421175334),(1304,1884207),(1305,1044962121573064870),(1307,9298217483319410770074),(1310,11806479223652350386231),(1312,37783174906860530037088278),(1313,12349530278),(1314,16375799922),(1315,123159128309824),(1319,123159128031262),(1320,123158188138560),(1323,76169411027718040785748122),(1324,6973711525362110013470),(1325,1121523314097250473),(1326,864790096045736000),(1328,102815008759950),(1329,1135036314150519003),(1332,129207314800782),(1334,1058473471284396146),(1335,102816753819818),(1337,101716571013289),(1338,139100771688618),(1341,1058472919582482546),(1343,1139539913509036205),(1344,842269349196808334),(1346,2040014),(1347,1013397337601654926),(1348,106115355115578),(1349,1121511768352768114),(1350,103366643630231),(1352,14631419994),(1353,106115086909494),(1354,1878051626175143962),(1356,9298167939323516395550),(1363,100616455315570),(1366,103366643867802),(1368,1135036313881641130),(1371,1121499123700424818),(1372,37222805977144338106276206299146805270),(1373,15704997946),(1375,12952928352),(1377,175930249584669),(1378,1288113063828316191),(1379,41875103907941224175054970969427214362),(1380,1040449725315604594),(1381,139100771557490),(1382,124806650757288),(1383,869297544567668850),(1384,123323420671525002857349186),(1385,8265123215508995792923),(1386,129205234262191),(1388,129208119681138),(1389,103367622207080622914215958),(1392,118209849516213),(1393,1040432681274720431),(1395,1040437628540108969),(1396,15436333086),(1397,1040418382992457758),(1399,11437499272096421175318),(1400,8375664084311025746090),(1404,981871590654828571),(1407,7896044219949998620695),(1409,1425487),(1412,11437373169657520111647),(1417,9150593986729276547159),(1418,69823436008529866393845783),(1419,15436529718),(1421,1139535512979595432),(1424,8043618185727237677083),(1425,175926222970921),(1427,9298217486069330231371),(1430,9150566931048664883227),(1431,1135036313881764015),(1432,15053106169082507141186),(1433,194069641224223),(1434,1687659),(1437,37783175050993312446734358),(1438,12214255646),(1440,1687599),(1443,981870488190181403),(1444,8006706636454615506975),(1447,127005942538409),(1450,9150512907648506642489),(1451,111829881506892948957519927),(1452,56220806500687744691011666),(1453,2332717292293651395036583345496090),(1454,9298140900131283918875),(1456,16912449615),(1457,16913121404),(1460,9150512885652569923662),(1461,9150566947541339070491),(1463,1134992875521319005),(1464,16912449583),(1466,34759975017706603835285526),(1468,1916975),(1471,1558361475654434842),(1472,13825343585),(1473,21542199322),(1475,37782326473739374294351901),(1477,15033172015),(1478,11585046203638290464813),(1479,35738087579677),(1480,8043618171438351753274),(1482,8486484144393913065499),(1485,138554170458236),(1488,1585335794821455960),(1489,1040451924875927702),(1490,128658297012282),(1492,1425521),(1493,10588822942266880737311),(1495,1058466322847604819),(1496,1117015867252408409),(1497,9150593984536695742522),(1504,1121496924475957398),(1506,12765664862997775466522),(1507,391858252256043039),(1512,106115422871725),(1518,1747451637511389250),(1519,35738154688538),(1523,292764215704543257),(1524,1008923974476628057),(1531,113811198836895),(1534,1425515),(1539,8043465012764586795031),(1540,7505105637502890508614596360028190),(1541,76170997623369657875005612),(1542,1040455770481967273),(1545,1116998272918880313),(1547,1135009371148263485),(1549,37783396492986988307603485),(1550,8043645190834743615543),(1552,15436316700),(1560,12885426223),(1562,8670987641972487307438),(1567,1860019635412680746)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2572340 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b9c01989dd0c0d 0x12f46094087806a 0x21c1bc80690e32 0xd4373801f0dae) (w 0x1cd439f40698076 0xbd401a80690652 0xa9c1b1406980b2 0x2bc27582e51046)) (q (w 0x1c6419b83790166 0xa402986850b86 0x1bd41948323007e 0x1b9c01986070dae) (w 0x16417a8313006a 0x6a2043c069003e 0x2cc397855f1742 0xd2c39a40a98082))) (q (q (w 0x1a404380a90b86 0xec32b805905ea 0xcc303801f0dae 0x133201dc0350dce) (w 0x184296405980c2 0x21e030826880d3 0x14d2054c0610a61 0x18426340b380c2)) (q (w 0xe03080028173 0x108a060c0610969 0x18420f40c980c2 0x3460308632819b) (w 0x16a206bc06106b1 0x18459840e780c2 0x42603082ae81e7 0x2b42090c06117b9)))) (q (q (q (w 0x18430c412380c2 0x128c20c881280c3 0x266c4a6846508ea 0x18d442689611682) (w 0x15843fd83790606 0x2b12099c1a91742 0x22944ea88310696 0x4fe0bb89fd0cae)) (q (w 0x51e3638b331741 0x51c0a5c0330c0d 0x4cc09f81770cae 0x6a45d0856909e2) (w 0x245c03a803a827f 0x2e04099813f108a 0x4fe29082488267 0x2d1a0a3c08b1195))) (q (q (w 0x7c01d814f925e 0xcc3038189004e 0x5a604b881082bf 0x62401d8075029d) (w 0x53e0a5815f02d2 0x57e1b9875d0759 0x23fa0b4c03510e5 0x2b2c5a3416f85ea)) (q (w 0x229430384c50076 0x5a40b78a310606 0x1b5c28283290266 0x53c01a86e7003e) (w 0x223c48b83be8267 0x5a631a8133004e 0xaf40988961144d 0x1244522416f82d2))))) (q (q (q (q (w 0x78c11684c482eb 0x181c32b85c3006a 0x5bc452817500a6 0xaf4098816913aa) (w 0x4ce099801f029e 0x53e39289fd0d61 0x4cc3598b030266 0x5a600a84208267)) (q (w 0x2f20b7c09105a5 0x5a434540bd914a 0x1a445ef860c82eb 0x12c3f3892682f3) (w 0x20c4025862e834b 0x70e21684948353 0x200a0e8c2f106d9 0x10fc09841d583ce))) (q (q (w 0x29bc09683030cf2 0x2e0c12641db8cf2 0x76c4018a05041a 0x4540e080150d22) (w 0x19e40a0807510b2 0x76c048860c83b7 0x4c20edc6790282 0x79633c8713086e)) (q (w 0x7944d283bd0ac5 0x1d456341eb8cf2 0x1f040a3820d012e 0x7ac181812d040a) (w 0x19e40c28015015a 0x76a0f5c1e50382 0x7940f5860d00b6 0x79604888ca83b7)))) (q (q (q (w 0x1cbc0f280b50c19 0x83403a824d0a3e 0x1a440958a051196 0x1d40bc41e5802a) (w 0x614078823314ae 0x5e610680ad002a 0x66e0ed819b03a9 0x66c0dd803f0f69)) (q (w 0x1a440c2820d02f2 0x6ea0bcc1f3002a 0x1c4a0cdc18503c6 0x79c4018a0517fa) (w 0x5e40cd81db03ba 0x6cc465417983e6 0x66c01f81d9041a 0x5434881850376))) (q (q (w 0xa4c5bf419b82f2 0x1b3448582850dba 0x10c3e388590fea 0x934121851f007e) (w 0x814465820d00ea 0x200c2e4812703ca 0x76c0ee81e903ce 0x7cc15e819b0382)) (q (w 0x5e400a8691030a 0x2440a041798262 0x183402d81790c1a 0x11340d5414182f2) (w 0x21aa0bcc1cb0916 0x9220c2c2150f52 0x10401c419b88e2 0x66c33940398392)))))) (q (q (q (q (q (w 0x400641b38e66 0x136c200843d01be 0xbe430f86f5099e 0x13ac28b857d03f6) (w 0x1bd40e381cb016a 0xe439981730c3e 0x6cc10a8211041e 0x1f22000c6730802)) (q (w 0x3840408377089a 0x137c28480b9010e 0x1417f803709ba 0x1382006c18f00ce) (w 0x146c0d6800d139a 0x15b43d085950a22 0x16d2006c3390082 0x19f201bc6b7039e))) (q (q (w 0x10cc218830317ee 0x5b42ce40398d16 0x2e601f81ae810f 0xc5a070c05d1179) (w 0x19f20c7c8950862 0x6b610a80831296 0x2a441bc8b610d4d 0x75645a8a1a838f)) (q (w 0x22120eccc130285 0x1e9c3ff41db82e6 0xd7418141e3911a 0x1a04041865e83cb) (w 0xbcc046889683d7 0x60423b846083db 0x6740ca846083e7 0xd842bf84c8832b)))) (q (q (q (w 0x7e62ae8302833b 0x5840b181190279 0x83e19489d48233 0x121a02ec05d1085) (w 0x10c401a421188ce 0x8b65fb83028443 0x1e6c275844512d5 0xb2c13b88ee8477)) (q (w 0xf6409a423d8756 0x1234002811100c2 0x157c2c6872b0d4a 0x179c2a787eb0a26) (w 0x144c0d54005839e 0x26c04e888c8223 0x1434271851700ce 0x6ba033caef0a22))) (q (q (w 0x2f44181409b82e6 0x49e0938302813b 0x69209aca810605 0xb8c041826f0586) (w 0xc0a0d2c6db0d6e 0x2a42b741ab94b6 0x94e10a8a02848b 0x1d3212ac5a51741)) (q (w 0x13b413b87491132 0x10c04187410fd2 0x17c404c800c8087 0x1904309866b096e) (w 0x111c1eb83f6801b 0xddc05480d70ae6 0xc641d68ba105be 0x23f43a487e50abe))))) (q (q (q (q (w 0x1d0404184ed0e5e 0x193c32586410bde 0x194a04cc1cf03ae 0x10c27688fd02aa) (w 0x19042f787410106 0xf1a06bc0990c96 0x20c27680650e92 0xf7c3b040658e82)) (q (w 0x180c0a8800507ae 0x1942ff860111ea 0x1c06b8099001a 0x361698302800b) (w 0x19608b823302fd 0x280204cc4d5016d 0xb8c23380cd07b6 0x157c2bd87eb06f2))) (q (q (w 0x5e418c40d79742 0x45e3a484d30fca 0x23aa0aac9fd0605 0x12aa0bcc2e306f2) (w 0x5941ff41d7802a 0x25ec1814165802a 0x97639b86ce84af 0x5ea12fc079015d)) (q (w 0x2ba130cbb1065e 0x20c37d806180c2 0x2c4c197804b05c6 0x1b5a132c0070fee) (w 0x253c0d7426981ea 0x26e025809a84db 0x182c43d859f0c0d 0x12c5ba427f8be6)))) (q (q (q (w 0xa163b487088507 0x9e2146c4350ca9 0x69433b40038006 0x12dc33b41a58096) (w 0x46450d42798c82 0x1c642168712851f 0xb3c35286b68527 0xa865d58982852b)) (q (w 0xa3a151c3c70df5 0x78a147c10503aa 0x85444642138426 0xa96347865b0e3e) (w 0x25b2153c21503c5 0x141c15242ab9722 0x109400342a58106 0x2752157c03f0096))) (q (q (w 0x83c003426784ce 0x191c51e86b8841f 0xace33e86630d6e 0xb1a15bc5330b05) (w 0x13b414887e50a72 0xaee17187a50b36 0x23fa15fc32f0505 0x1d2424342c180a6)) (q (w 0xb1e46680068587 0xb3e28184310145 0xb3c28184bb0d71 0xb3e54888730a86) (w 0xb4e19489d51765 0x1a16bc1c106b9 0x1d24227836505c6 0x92c28f85230af6))))))) (q (q (q (q (q (q (w 0xedc33c846705ae 0x10cc181818d0976 0x199c33b86730eda 0x20c0a142d7859e) (w 0x41452181c105b7 0x1c5d882ba85bf 0xaee05682df1286 0xcbc172c9d5000d)) (q (w 0xbb62cf82e98652 0xb7e21982df0605 0xaee16b82cf0576 0xaee15d87910d9d) (w 0xb5c16f85030145 0x70424440a38576 0x12940b6844315c6 0x15ec3fd874908a2))) (q (q (w 0x21ac28f85210a46 0xedc36e821508ce 0x10cc181818d0976 0xaec05186db0dae) (w 0x1ccc0ec40a385ae 0x8a42cf41d98146 0x99215dc2d30cee 0xb8c14181250d86)) (q (w 0x196c0b986eb000e 0xb5e16c854684cb 0x50a107c20f0b3d 0x76415d808305ae) (w 0x83a0ecc0a3059e 0x1b3c32580f50396 0xb3c0ec86db0dae 0x16dc44141d98146)))) (q (q (q (w 0x19dc25d82a4841f 0xc740058002854b 0x249c0258b090102 0x1fac133800705c6) (w 0x2aec28f872f0fae 0x184c15e83d50496 0x28c0ec86410452 0x2e3c2e74003859e)) (q (w 0xa940e582df862a 0xd140b9820e854b 0x1fba107c9d506a2 0x83c00382df02e6) (w 0xb3c0018083054a 0x2bba001c1d90146 0x147c13387d70d76 0x72c325824b0156))) (q (q (w 0xc33386db0c96 0xe16780a303b2 0xafc00384f513a9 0x76c2d8842d0d12) (w 0x1a0434181690c86 0x28e403865f03d6 0x1fbc275848501a5 0x34e00382830f36)) (q (w 0x5cc216868904ce 0x201c05181690c86 0x1a2c32f81eb0d02 0xc0a001c0030d1e) (w 0x1c443940a390fa 0x12ec38f40718006 0x766399803a82d3 0x27b20f5c87d1751))))) (q (q (q (q (w 0x115c130859f0382 0x10b414980070dca 0x2aec281817b1592 0x1c400181d903d6) (w 0x7640778aba83b3 0x12ec14941eb8006 0x76407781eb0a06 0x7ae3c881d98006)) (q (w 0x7ac36780ef0155 0x19ca0ecc00303b2 0x76403881eb8576 0xea107c00301de) (w 0x83c125c0830006 0xa94077878c854b 0x3bc16b42bb8006 0xb3e00182a503b2))) (q (q (w 0x117a16bc7f70b3d 0x13b40b68a6d0e92 0x1f8c3cd87ef01f2 0x20c1de82d7055e) (w 0xaec49c82cf000e 0x3bc1de820f054a 0x83e0ec80710006 0x72c31742a59576)) (q (w 0x93e07a824e8577 0x50a125c24b0549 0x92c0bd80830576 0x83e0ec820f054a) (w 0x1b3c49c80f5000d 0x1b6c36b80ef077a 0x764107864b0156 0x2942038c00300e2)))) (q (q (q (w 0x1c4345800301de 0xe038868b07ea 0xc0a02cc05901e5 0xb444b4071831a) (w 0xb608287f504b6 0xb2079c397131d 0x10cc339402d8ef6 0x83e21980a483b3)) (q (w 0xc439802d0606 0x29c07985e88497 0x276c0b980070096 0x276412586770cb6) (w 0x3ce4398003053a 0x45c13984ed12b5 0x19044ed80070096 0x263a152c29d05a6))) (q (q (w 0x1d43f742bb8722 0x197444881730396 0x1972167c21501aa 0xb3c19787890372) (w 0x276c15d800713ea 0xa744ec824b054a 0x3ce07988730006 0x1c376804b1481)) (q (w 0x19342a389db0576 0xa744ec80f30cd2 0x3ce125800310e6 0x45a0dcc2dd0225) (w 0x3cc50441178096 0x2062079c00310e6 0x3cc52342a580a6 0x1d43b889108577)))))) (q (q (q (q (q (w 0x1c197804b04e6 0x1a3c125864313b6 0xaec14e80f30d06 0x10c412040f38006) (w 0x9061118077015a 0x90444a87c50d71 0xdcc1c7838d01aa 0x3cc2a1899d0006)) (q (w 0x6c41a42418006 0x1bdc056818d081a 0x78c2d542418482 0x92e11180d500ee) (w 0x206215dca4116c1 0xaec01f85b7068a 0x3cc12583150396 0x110c252424b8006))) (q (q (w 0x148410a87fb0b22 0x191c15988950d72 0x150c25d824b0d66 0x92e120868d01e6) (w 0x8a632082290ec5 0xc159c431003d 0x12c2858aee8577 0x8a415d864716aa)) (q (w 0x8a6120824b000e 0x9061de8ad91065 0x90425d82f70dc1 0x8a607980030452) (w 0x263c120c9d91141 0x3cc114824b853a 0x3cc12588090006 0xa5438b40f38006)))) (q (q (q (w 0xf2c0da42298d4a 0x1620dac07710c6 0x1ac202cc6f10c3a 0xcd4091429581e6) (w 0x2132091c2cd0166 0x620c6c3c3031a 0x3cc3c282bb885a 0x522166c003052a)) (q (w 0x12ec16642cf81e6 0xe2c1a0872085af 0x35412442df8712 0x636079818c85f3) (w 0x35455d86950959 0xc16680f3071e 0x6d425642fd85ae 0x3cc06a8abb109a))) (q (q (w 0x63417e897705ae 0x63607981490006 0x18ba0dac89d06d1 0x2aea17ec18d01e6) (w 0x72c0bd42ff81e6 0x2904149417b9826 0xbf402582ff02f6 0x6341e18939000e)) (q (w 0x63607982d7052a 0x6d64ea82df0369 0x78414982151199 0xbf40da80071576) (w 0x3cc00182d7031a 0xe1678295059a 0x20c0a1c1cb0285 0xa361468652831b))))) (q (q (q (q (w 0x26b458b818d07a1 0xc3b681590e9e 0xbcc1908390852b 0x3d439c8007133a) (w 0x72c00c842f0b3e 0x241c0ac89ad162e 0x1d3c392829d0782 0xc4228003052a)) (q (w 0xb3619a8108852b 0xf42167c2150edd 0x298c00182d78f86 0xc1e0866f0ff2) (w 0xb7e001874f052a 0xa5600182951736 0xbf600182df0509 0x1fc023837d00b1))) (q (q (w 0xa9c520885b0a42 0xa340b981cb147a 0x85417e8467135a 0xc16f8ba5052a) (w 0x16600182df079a 0x16400184bb0ff1 0xa361c7898e80ff 0x2c5c4de82cf07a1)) (q (w 0x12841e081c10396 0xa56422872502b2 0x156c0418077070d 0x110c07380690272) (w 0xac43a887490912 0xbec28f85230792 0x94c3bf885b073a 0x19bc10a84e9052a)))) (q (q (q (w 0xea403f815908ce 0x160a02cc00300b2 0x73406f40698f0e 0x28bc0fd89010026) (w 0x157c28984d70f8e 0x219410d82170ad2 0xec2009c37902e6 0x16602c80778006)) (q (w 0x1a9203fc9410379 0x18a405840df93ea 0x11cc1b984a681cf 0x189423083bf08ca) (w 0x145c3fd81f702da 0x14c4c6413985e2 0xd844b18ba080a7 0x13ac39788230abe))) (q (q (w 0x19ba0dec0b506f2 0x26b43a741f78006 0x10bc41c42178976 0x63458b42958f3a) (w 0xf440fb800302b2 0x1fe40018159042e 0x98c03f418d8006 0x3d42cf8b170382)) (q (w 0xcbc2b484f10032 0x1c25d874f01be 0x1c9431a8845072a 0x1640c6800302b2) (w 0x3da03fc0030ff2 0x140c1e8418d832a 0x65603f81f70006 0x2c426a80270eed)))))))) (q (q (q (q (q (q (q (w 0xfc015889700ea 0x2c403a8272842f 0x1fc25084c484c7 0xe244f7846084e7) (w 0x85c4ce82f7030e 0x1d409c4217853a 0x28f429082c7076a 0x5641398217162e)) (q (w 0x8540ca8725108a 0xc0fb807f0942 0x12a202cc07700b2 0x2ca03bc363145a) (w 0x774570407f81a2 0x6560f387de8273 0x220fbc75b04c5 0x742004c53b05ba))) (q (q (w 0x275419489fb02be 0x57e17888ff007e 0x18ba0e8c4c30d9d 0x2444b4217802a) (w 0x2d4024807501a2 0x157c27887eb016e 0xf5410b80df0ad2 0x196c3088007057a)) (q (w 0x261d480150fee 0x2c15680a90a01 0xa8c18d83ad05c2 0x10e413080498ea6) (w 0x2a61d480070f06 0x3463a98baf0759 0x115403a82dd112d 0x1b040a983b703f6)))) (q (q (q (w 0x110409042178606 0xcac10b815105b2 0x100406f86fb01a2 0x157c04d810f0152) (w 0x15f43a484d30fca 0x13ac276872f0a2e 0xaf41ea8983120a 0x240b980070096)) (q (w 0x2a600a887e8013 0x24068c4c30fd9 0x177410c84ce8243 0x1d404684ff111a) (w 0xb74005837101fa 0x145c02587530636 0x43c06e87e509d6 0x260c27684d30136))) (q (q (w 0x2e36f8173120a 0xb741db85cd06e1 0x37614e845308a2 0x64437584850015) (w 0x3741208173120a 0x26c10b8151133a 0x13b428b857d09a6 0x5cc1ea898309d6)) (q (w 0x240548121053a 0x1e0c0cc4009800e 0xef4213400b8576 0x7da004c0090016) (w 0x2e14e80df065e 0x12c15d86711512 0x1c00486770c82 0x84433c4009802a))))) (q (q (q (q (w 0x14440d781730cee 0x2e8c01f80990b2a 0x26fc07c83f1097a 0xd4419483c31446) (w 0x236c00a800913aa 0x1fb204cc0090502 0x1c0c0da83bd02be 0x7ea004c0090132)) (q (w 0x54c07d82ad00fe 0x134c2af809b0d4a 0x13b439782e10a2e 0x12c4c1875309d6) (w 0x191c35b832f02e6 0x5421f86ab0c2e 0x26c08780488133 0x1d2426987e50abe))) (q (q (w 0x260c47684ed0e5e 0xf54024c1730096 0x1a3204cc0090132 0x240eb8099065e) (w 0x2ecc0674099800e 0xea404c86630c82 0x2660038009002a 0x1ada04dc4c3142d)) (q (w 0x26404d40cf9256 0x150421340998012 0x185c355807e81bb 0x111c16184ec80ff) (w 0x62c02940df816a 0x37a029c2f3011a 0x163c1c1838100fe 0x12f40c786b30d72)))) (q (q (q (w 0x11c1d4872301ba 0x1fe00a80090bda 0x15c409183b908d1 0x1fe168807e81bf) (w 0x88c4768053006d 0x26425e86b911d2 0x37400a85ed02e6 0x1fc00483a90e46)) (q (w 0x86c5c684a4806f 0x13ac07185170ff6 0x1c6406f80b711da 0xdc218861f0dea) (w 0xea41ea872300fe 0x5cc25e818f166a 0x2406e80150bda 0x18ac0298222806f))) (q (q (w 0x5cc25e86b916d2 0xdc15980150bda 0x150c00480dd0132 0x26004809b0012) (w 0x1fdc32580d71525 0xea400a86110cb6 0x1b5c15f8716806f 0x2c4c197826480a7)) (q (w 0x14c21684330092 0xea400a8007006e 0xd242e14037857a 0x2754399871703b6) (w 0xb6449c83c30502 0x5401b89d506a2 0xde3b5800907aa 0x1b844808271164d)))))) (q (q (q (q (q (w 0x1f242af82dd0f8e 0x12f432e83791742 0x18bc3fb864b1642 0x1261d48009002a) (w 0xa4c13081070f35 0x22e2029c3a90156 0xa4231407f86aa 0x213c46e40998056)) (q (w 0x27aa06bc3a902e2 0x20c2dc87b704ee 0xea06ec04b16d6 0x23dc06e80df85b2) (w 0xea403f804b01ae 0x12f402983bd0132 0xdc00480070092 0x16240c980c080a7))) (q (q (w 0xde4275823b05aa 0xcac5d883cf0f36 0x12f40298b13065e 0xea400480070092) (w 0x10b401d4049806e 0xef405587830106 0xdc00480491272 0x16bc04c88f68093)) (q (w 0x24e413c800500fe 0x2aec16983bd055e 0x12433b86670c82 0x240568015006e) (w 0x542f640058752 0x1acc2c786b8806f 0x1c8c25e81c71296 0x1454880830752)))) (q (q (q (w 0xcbc0d240498012 0x67416e873480a7 0x252c35b86b916d2 0x14c00384bd038e) (w 0x20c0b980490652 0x240028a91006e 0x1cca024c0050a86 0x13c449385f70862)) (q (w 0xb9c00382290ad2 0x12f405686b1038e 0x240028049006e 0xc0c2198abf000b) (w 0x10cc08586e6806f 0x5cc06940498606 0x2aec0f080831272 0x912029c0ab0786))) (q (q (w 0xf141dc82a905f6 0xa0c092826f11d6 0xaf402581d105c6 0xb042dd40c182e6) (w 0x1bac09281db05ba 0xedc13386cf04ba 0x5cc06080071272 0xdc0a882bd07aa)) (q (w 0x1405480530802 0xde0028a890012 0x14e32680ef0c5d 0x68c2dd81cf0085) (w 0x87404340438dd6 0x23dc2ee884f0f9e 0xef427580990086 0x1fb4376807f0f36))))) (q (q (q (q (w 0x12c25e86cf04ba 0x1401b8053000e 0x10e26180150012 0x10c49c83bd01a1) (w 0x19a2021c037000a 0x240218abb01de 0x26a004c037000a 0x62002c009000a)) (q (w 0x130400240098866 0xde1bf8b86800b 0x1a021c0051089 0x225c16e81ed0226) (w 0x194c42387570e4a 0x10c00280ad002a 0x641e8405380ea 0x20c029842f0e4a))) (q (q (w 0xb6400c4053800a 0x1c1a00cc0050e4a 0x114416e83dd0026 0x273c1bc806908a6) (w 0x1bd40b984010e32 0xf440a884bd007e 0x2c5c26081590e0a 0x12f44f94013802a)) (q (w 0x2c4275851703f6 0x1d3c0b287590026 0x5458b81730782 0x10c029874f0032) (w 0x14c3a780df000a 0x4e0028635000a 0x19ba00cc1b9112d 0x1626180050026)))) (q (q (q (w 0x4e049877b0175 0x1e12021c0051351 0x163a029cbf717fa 0x26741b9877907e6) (w 0x181c14e842f0c06 0x1304008860b1062 0x12f400285fd0c1a 0x1a4009805280d3)) (q (w 0xcbc17286028027 0x2a642c7842f0652 0x4430586070c1a 0x142fe84c1097a) (w 0x10cc01940138026 0x4c5fb830300a7 0xb64019401390e6 0x1fe45886c080d3))) (q (q (w 0x1fa043c0690085 0x16145d4407f853a 0x1f5441540998dce 0xb8c3a78433000e) (w 0x12f4376884f170e 0x17740b980990d9e 0x31404386690dce 0x4e15e80130086)) (q (w 0xca043c8b10605 0x10c0098785085a 0xb6401e401390e6 0x10e00980050022) (w 0x10cc1818ad91431 0x17f4373874f142e 0x4e00980050086 0x4e00980430fd9))))))) (q (q (q (q (q (q (w 0x10e2e486a90db9 0x26638885e70b81 0xc0a04dc0ff0605 0x4b418140a98252) (w 0x3060ae8302815b 0x4ba062c1610605 0x58c18140d182a2 0x35e082830281a7)) (q (w 0xc0a06ec1670605 0x5c18140e382b6 0x3ee0808302802f 0xc0a07ec4130605) (w 0x222c18140ff9112 0x41640e83028203 0xc0a083c98b0605 0x80c181410b94e6))) (q (q (w 0x44e40f8302821f 0xc0a090c9910605 0x1d9c1814123906a 0x4a63df8302824b) (w 0xc0a096c80b0605 0x13f4181412f95e2 0x56e2cc830282a7 0xc0a0aec17f0605)) (q (w 0x2b54181415f88de 0x58e29b830282c3 0xc0a0b2c7fd0605 0x5dc18141678f7a) (w 0x5de53f830282e3 0xc0a0bfcae30605 0x5bc181418b8726 0x63e606830282df)))) (q (q (q (w 0xc0a0c8c81b0605 0x245c181419391f2 0x67659783028333 0xc0a0d2c1511869) (w 0x24b418141af9422 0x6e635a8302836b 0xc0a0e7c34f0605 0x55c18141d18dd2)) (q (w 0x75e145830282af 0xc0a0edc5d90605 0x2f418141f7914a 0x7ee4f18302817b) (w 0xc0a032c0650605 0x13418142038c12 0x53e0a78302809b 0xc0a08cc1190605))) (q (q (w 0x754181421195ce 0x85e2c2830283ab 0xc0a024c1510091 0xa3c1814151832a) (w 0xb60168302832b 0xef210cc8671455 0x2cf210dc3b716ae 0x160098015000a)) (q (w 0x1caa009c3e50595 0x130c002421d9292 0x1402c8ae8800b 0x8ee00284588453) (w 0x78a120c42f0065 0x44c0618075052a 0x1c39c80570f76 0x90438280f50b3e))))) (q (q (q (q (w 0x19bc518874f002e 0x8ec0e58229000a 0x30e061822c80af 0x15e392805702b1) (w 0x91601f80750225 0x3d4194895f000d 0x1d3c01981cb0b3e 0x564114823b00ae)) (q (w 0x23c12281e280af 0x9160e585eb106e 0x8b212ec4bb00ad 0x28c43928263818e) (w 0x2e541bf8a9484cb 0xf44120870b0bc2 0x305c3ff852114d2 0xec4392801704ca))) (q (q (w 0x9740028a310cde 0x15e0ac822900ae 0xa7444841598972 0x223413d83d100ea) (w 0xd2c3a883250e5a 0x1c2df851f007e 0x854128877f1482 0x15c23d870b120a)) (q (w 0x141d8817302b2 0x28a2120cae90e4a 0x8543d581b3023e 0x564120842f0e32) (w 0xec43b681730782 0x6ce5748725000a 0x85421787570335 0x434380050762)))) (q (q (q (w 0x1c9457481b3137a 0xf040ac80050762 0x111446840018eda 0x10bc38583790367) (w 0x1d4448481128483 0x1dfc520851f007e 0x904019425d842a 0x1c9403f824187a2)) (q (w 0x1db4000874f0762 0x12fc1e08159000a 0x141d8400180ae 0x1c18285be80ff) (w 0x99601f804b0082 0x2c40f683cb0bc1 0x39a058c3b500ea 0x2c4003801900ea))) (q (q (w 0x15c012842f04ca 0x1fe400080110e4a 0x1dcc1e840b182b2 0x443fc80b101cf) (w 0x5643b6807f0e9e 0x140c36b40018002 0x85448e40b18866 0x12fc00041ed8c1a)) (q (w 0x72412a400180ae 0x90212acbe90b86 0x19bc1d88725042e 0x40ac80050e9e) (w 0x602b84bf1462 0x15e49380750031 0x11220acc081132d 0x6427580750a2e)))))) (q (q (q (q (q (w 0x906348860d00ae 0x5e634181790d01 0x9963cd87cd0e59 0x1044148841909b1) (w 0x12c0bc426f882e 0x11408841798be6 0x10c2e4854f0392 0x17ac4c28b5a8087)) (q (w 0xb8c02180c301aa 0x1434886ed0dba 0xcc42a5404382e6 0x174c06185b103de) (w 0x7d43a889448223 0x44410a826f023e 0x7d6171803706f2 0x2902021c0430cf1))) (q (q (w 0x1cea137c1c9008a 0x197a126c24d0fb6 0x17ca0f5c00503d6 0xcbc13f418b8316) (w 0x85c139c60b0bfa 0x85e14e8779000e 0x275419481db04fd 0x16b40f7823c84f3)) (q (w 0xcbc066861b0186 0x185434786830d02 0x8f600b82bd034e 0x2ae2134c2690db5) (w 0xcc0428113007e 0x69c06185ad0346 0x9a613486ce8347 0xba42f48b2d1059)))) (q (q (q (w 0x18f407a85e884f7 0x9a4171827b16b2 0x2b4c10940f5800e 0x68c07a86eb0bba) (w 0xf540038273047a 0x407981eb042e 0x69c13c8005034e 0x21cc002800101e6)) (q (w 0x68e03e81e281eb 0x99c00280f31009 0x31c51041eb8002 0x1a3460d8b62842f) (w 0x150c10b82231522 0x99c0f580e10976 0x28f20f5c0f50002 0x12ec30682190b26))) (q (q (w 0x182c003828d0bf6 0x2be410985ca842f 0x17cc40282170496 0x4079860b0be2) (w 0x84e0f580f5000a 0x19e210bc4bb01e9 0x174412582170556 0x3d4000854304c6)) (q (w 0x1432f86770426 0x1a04033841a842f 0x7bc2e9824b0666 0x31c36a867d0b62) (w 0x1a2c01c84310196 0xe60d380070d1e 0xe3c044888106d9 0x32c2da4067818e))))) (q (q (q (q (w 0x1d401f80450176 0xe8c2eb81e3011e 0x1a3411080898396 0x19e003824b00ce) (w 0x33c12984bb16c5 0x1f8456d408f8d1a 0x23c21885c30c72 0x8b43468a910c1e)) (q (w 0x912047c1a7018e 0x9740b4825d0976 0x1e740d185e48177 0x1a3454880890862) (w 0x1c7a044c08f0176 0x30c25d8935006e 0x72c36d868d05c6 0xe4033808910a6))) (q (q (w 0x4109821702e6 0x7ac00380f5000a 0xcc1964039834e 0x10cc002800101e6) (w 0xc44bc40398072 0x75c07d80f70142 0x1802033c3bd02ee 0xe400280f3009e)) (q (w 0x3cc30080670002 0x19e01c8001000a 0x1407980530c01 0x19e000803900ce) (w 0x3ba044c9691075 0xe41de84c5084e 0xe600280670002 0xe2033c2e3178d)))) (q (q (q (w 0xa94272408f8972 0x384402880904a2 0x23c0028b630a86 0x401c833d1276) (w 0x15e02b85f08143 0x2ee14e80d10829 0x6428f808d05f1 0x197c02b85f10e5e)) (q (w 0x24c0894057800a 0x18ac04682228127 0x31e0c285f30032 0x1a0c2fe82150bf1) (w 0x15c0b98241018e 0x105408f877b0126 0x21cc0478005053a 0x2ec5a040c7800e))) (q (q (w 0x10ac05080bb818e 0x1de405d40a1811e 0x31e00080a10536 0x944272834b0549) (w 0x2d8c2a18809100a 0x401c800501c2 0xae406380bb011e 0x87c12440a18142)) (q (w 0x33419582d50166 0x156429383791646 0x199c1bc82e306be 0x197c33986690cf2) (w 0xf5400286130cd6 0x1a42059c08f0002 0x2d741d240bb82f2 0x2ec0c2860d0dba))))))))) (q (q (q (q (q (q (q (q (w 0x2cc0b9808f000a 0x7d434040c7800e 0x31c02181850d06 0x23c0028ab1023e) (w 0x69c00380b302e6 0x1b72063c0a1057a 0x17ea067c60d07da 0x34610a8007048e)) (q (w 0x1c06882b70435 0x100405d80cf042a 0x3861db8173000e 0x5c0b2810102d5) (w 0x14063840d01c2 0xa440598001011e 0x31e05082bd000e 0x2bc04082d51081))) (q (q (w 0x17c2040c2bd0096 0x3341958081010e 0x184c15e83d50802 0x19a41bc86730cd6) (w 0x199c171808f0cf2 0xe4000893b000e 0x24ec00382bd0166 0x382040c0390002)) (q (w 0x31c2078081010e 0x401c80051276 0xaf4047842b0142 0x6b4041819a8103) (w 0x2d8c4048805038e 0x27a40028a91142e 0x17413a40b3811e 0x88a02ec33d132a)))) (q (q (q (w 0x9bc01b84e50c46 0x5cc02e800705c6 0x2cc5b188091522 0x401c800513d2) (w 0x176040808f0142 0x20636e84810bf5 0x26d4040827700cd 0x144db80070176)) (q (w 0x1744d4876d0002 0x2040c08f0142 0x34436e40b38ef2 0x20414c8086818f) (w 0x1b5a02ec87300ba 0x10cc3458719013e 0x14c047800503b2 0x176050805d0103))) (q (q (w 0x64315808d0ba5 0x1a0c348818b02e6 0x21e04780050cbe 0x17aa02bc08f00ad) (w 0x64025808d014e 0x15c0b988d10c1a 0x26740038373010e 0x1c9c20c893b02ca)) (q (w 0x414e84150852 0x174054808f0072 0x24ec14c80b28033 0x44202bc0390002) (w 0x1c05d82e3006e 0x1a040b9837900ae 0x1432f86830d22 0xde00c808f034e))))) (q (q (q (q (w 0x21e14089b51275 0x20c02584f700c1 0x33c30682e30772 0x1860b986ff0dba) (w 0x1c0b98265018d 0xf54030875f0107 0x1db42008037000e 0x23c00c8057057a)) (q (w 0x20c2fe40618002 0x6404780610dda 0x18602b876d006e 0x1d43eb80b90225) (w 0x3e4435819b0a3e 0x5c02180d3042a 0x5cc02b800700c2 0x2a400c80370eda))) (q (q (w 0x30c200cc05d011e 0x240404037800a 0xe425f88730032 0x6617789e48013) (w 0x6445180fd04e9 0x10e1de899b02a6 0x40048039006e 0xdc0588b70806f)) (q (w 0x12e44de876d0086 0x10045758039077a 0xde43980010012 0x401c80530085) (w 0x27a402bc0370012 0x205c311846a80bb 0x14544708373074e 0x285c2188ad905ee)))) (q (q (q (w 0x2002030cb63042a 0x29ec054829f056a 0xf400c80611146 0x54c02e8a47009e) (w 0xe41de84b9000a 0x15c01b80090002 0xe425f80571682 0x640d282748003)) (q (w 0x6625f80588013 0xde002805910cd 0x20c201cc0011089 0x52201ec00500b2) (w 0xca027c001000a 0xc41881e1049e 0xf0c49c8007000a 0x12ec01c80010d62))) (q (q (w 0x2f9c2e24003809e 0x175441580171062 0x1f2a02bc3c30d62 0x12b423e864900fa) (w 0x1760008abb000a 0x1a001c4b90005 0x20c402b80618902 0x5cc00182930072)) (q (w 0x1400081491576 0x20e1c281b28103 0x1b942e080c3095a 0x1ac412e81c9085a) (w 0x2ac171805c811b 0x1b9c2e1801f0186 0x15c00381c9011a 0x1ac4149808104ba)))))) (q (q (q (q (q (w 0x5cc00281490006 0x12fc00080391576 0x524040825d02f6 0x1435882931576) (w 0xe0018001034e 0xc02bc00116f1 0x1760008aba8007 0x20601f889b03f1)) (q (w 0x10b40e582ed0dc9 0x402786b103c2 0x1640a5408d8072 0x2752046c08d000a) (w 0x12e4046408f8696 0x27c0008292813f 0x10439880aa8143 0x17044e086050392))) (q (q (w 0x1ac4047893b03b6 0x28421680610083 0x174046823b0072 0x1143ee40618002) (w 0x12b406185c103f2 0x18457580170106 0xc2168041000e 0xe411d808d00ba)) (q (w 0xe00086b10142 0x1ccc3cd837900f5 0x23c003801f0156 0x28410a8039011a) (w 0x1c34358823b00ba 0x152020c0010006 0x8ec02085c3003e 0x2892020c0030142)))) (q (q (q (w 0x17945b7807d0e2a 0x30c12a4045842a 0x76c00f80ab008a 0xc38680410c0e) (w 0x27c02e80a10d62 0x1fb401c823b0002 0xe0008b790002 0x20454340418976)) (q (w 0x1232022c0170002 0x1b142e08099043a 0x7c0554055800e 0x11402a842d080e) (w 0x1fec3a48263095a 0x1f5c3a887eb0f8e 0x20ac28f85210a46 0xa4c0f08017147a))) (q (q (w 0xe40bd88310d62 0x1740d3800500b2 0x4020804f0006 0x602b8003097e) (w 0x25da001c01703f1 0x743a74039872e 0x7600082290c5a 0x18da020c0850225)) (q (w 0x431640458002 0xbb40e081e4809f 0x181c30585f30bfa 0x1402c80010bde) (w 0x16c0ca4055803a 0x15400b804f00af 0xb5c3fc401d803a 0x14574866f0762))))) (q (q (q (q (w 0x7425c83c1137a 0x17602780558e9e 0x10409081e901b5 0x5c02e805b017e) (w 0x211400e800500aa 0x10602080da80ab 0x1e0202ec05b0125 0x2a2c0dd406183d2)) (q (w 0x1ee0c3877b05ee 0x1ee03d83bf0f45 0x1d3c03f80e70ff1 0x12e403d89a90eda) (w 0x1ee00e8055008a 0x104116407d809e 0x1f4002805b00c2 0x10600e805500f6))) (q (q (w 0x31409e81dd03c9 0x15606b81510246 0xfc57f825b11fd 0x1272030c5f1107a) (w 0x27545118a3300be 0xb6c603407b81ae 0xb44d4811d107a 0x7a4030807b000e)) (q (w 0x35c08e81e50382 0x18600e8041008a 0xf0c1f5849903c9 0x10402280d700c2) (w 0x1540278061803a 0x740208061002e 0x147c3bf829280ab 0x70401f80b70e5e)))) (q (q (q (w 0x26a40c3817f0c4e 0x12e4021811d1576 0x104022801d00aa 0x11406b80430006) (w 0x7600e804100aa 0x2cf400e80050031 0x12fc00e40198002 0x18c32840418452)) (q (w 0x2f1429985588087 0x10c00382c90522 0xec41e88295005e 0x1f4402e80050cde) (w 0x44c03a801d002e 0x10e020801900b6 0xbc45d81150319 0x10c25f8121154e))) (q (q (w 0x5c02d8113150e 0x7400280190082 0x10e14382ca8083 0x17ec0f682e3118d) (w 0xb401b85f1076e 0x1402c80a300e2 0x99c00384bb023a 0x12fc0208019003a)) (q (w 0x5c02b402d803a 0xb600c8041005a 0xc00e84bf007a 0x10400c80d7005a) (w 0xa00cca310007 0x760028059065a 0x195c016c4330005 0x14c00140018002))))))) (q (q (q (q (q (q (w 0x140ba401d803a 0xf625c801c806f 0xa01bc0370001 0x1b5a000c001041e) (w 0xb437387190f86 0x1db401b8001007a 0x22000c003065a 0x6400083bd1336)) (q (w 0x72000c01d0006 0xc5bc8001097e 0x2617a81f28003 0x400180691715) (w 0x21cc000c01d097e 0x16400088048007 0x43924019800a 0x147c61f8542803b))) (q (q (w 0x47c25d80d50492 0x32c0b681f10216 0x16c22d862703aa 0x35c000800503ca) (w 0x13c00e85df023a 0xc25f80030032 0xc0008b408007 0x414e89708003)) (q (w 0xa7412b83c10007 0x211443980058002 0x760be80008033 0x2016c2270001) (w 0x8bc00040378462 0x1060958000807b 0x2022c0ad0001 0x25c000404f8312)))) (q (q (q (w 0x15e04a800080ab 0x202cc2010001 0x244000405b83fa 0x186115800080bb) (w 0x2031c08b0001 0x8240004069840a 0x1f6103800080f7 0x203fc2370001)) (q (w 0x49c00040818416 0x21611a80008107 0x2045c2330001 0x414000408d83fe) (w 0x2464348000811f 0x2049c6c90001 0x28dc000409589f6 0x2664ba8000812f))) (q (q (w 0x204fc9a10001 0x43c00040a194c2 0x29e4d180008147 0x2054c1350001) (w 0x29bc00040ad90c2 0x2ce54680008163 0x205cc74b0001 0x1e2c00040bb93ce)) (q (w 0x30e0968000817f 0x2063c12f0001 0x39400040cb8362 0x34652c8000819f) (w 0x2069c9250001 0x2ab400040d582b6 0x396503800081c3 0x2073c15d0001))))) (q (q (q (q (w 0x58400040ef94ae 0x3d60b1800081e7 0x207ec71b0001 0x22b40004105956e) (w 0x4464978000821f 0x208ac9a70001 0xe7c000411f82e2 0x27604e80008243)) (q (w 0x2093c1310001 0x29d4000412b9636 0x4be4478000825b 0x2098c16f0001) (w 0x2b3c00041358322 0x52e4ae8000827b 0x20a9c1930001 0x674000415b8332))) (q (q (w 0x5860d7800082bb 0x20b1c8e50001 0x6e40004165836a 0x5ae36c800082d3) (w 0x20b7c1cf0001 0x744000417190e2 0x55e0ab800082e7 0x20bacacb0001)) (q (w 0x7dc0004177933e 0x2f605e800082f3 0x2007c00f0001 0x554000417b83f6) (w 0x5f60c1800082ab 0x2032c0650001 0x340004147828e 0x5fe2fa8000801b)))) (q (q (q (w 0x20c1c2030001 0x4cc00041418282 0x53e0a780008267 0x3da000c7b90001) (w 0x118a054c0a90202 0xf32080c04f05ee 0x4820c2c285135a 0x21141e080f50962)) (q (w 0x62e0ae88448313 0x21120c4c3c10312 0x624049818d808a 0x2c5c0a183b08313) (w 0x1d40ae84bd15d2 0x63442283c102ae 0x1d406f41438312 0x1d3c43b81890286))) (q (q (w 0x62a0a1c4b901bf 0x1420c5c1430782 0x1fe41e881bd05b2 0x9c03a875f162e) (w 0x50c00c80450126 0x1d3c42280df0316 0x37e1e080a280a3 0x11405189ad02ad)) (q (w 0x14400c83c10e9e 0x28c09584c48287 0x49c09a80bb057a 0x5400c80450286) (w 0x4d6028818500a2 0x47e02882d9023d 0x38c07b81dd1485 0xf320a1c1510106)))))) (q (q (q (q (q (w 0x4d41e0817b023e 0x3dc04280c2830b 0x834414813e810b 0x51c0a0822300ea) (w 0x11425c80fd0176 0xefc0b140bb830e 0x47c36786830176 0x4d40c280150032)) (q (w 0x5c098405180a2 0x6405dc84501be 0x1740ad40df80a2 0x49206fc0df00a2) (w 0x14400c80df02f2 0x10a00cc0df0d5e 0x10e0bc8017001a 0x1461c482eb06d9))) (q (q (w 0x37e00283bf0201 0x1aba054c1710151 0x6206fc0df02b6 0x2b0c32e41018976) (w 0x47e32186210b9e 0x622092c0550311 0x21d41d8413193c2 0xdfc6104135962e)) (q (w 0x1fe409a807700c2 0x147c106804507a2 0x13ac39788230ff6 0x140c480750262) (w 0x254080804502ae 0x164228ae9008a 0x1c92080c04b0fe1 0x1600c84bf000a)))) (q (q (q (w 0x6600281250175 0x64002805701bd 0x1402e80428033 0x6da002c7250032) (w 0x9c07b809b0216 0x5740228069006e 0x5f406a8069029a 0xaf409383c10242)) (q (w 0x21143928045000a 0x662168784800b 0x2cea012c02501fa 0x6a4055829304c2) (w 0x24e400384bd0fda 0xa4a021c0fd0786 0x152c25683790002 0x93c3738bb10b42))) (q (q (w 0x7840d480ab0292 0x1c02182730c5e 0x9407e83c31272 0x10e2618025800a) (w 0x119c1ce84430b21 0x5240f082930396 0x1f410684bb0c5e 0x94021803501fa)) (q (w 0x10e03c8242804b 0x403e84ad041a 0x33c17b89508003 0xbd4184823880af) (w 0x18ba04dc9d51466 0x1c35285691386 0x5cc02b884f0136 0x4f408889a90252))))) (q (q (q (q (w 0x1f407e84bd0fda 0x72c000405782d6 0x7840d480ab0292 0xbd400382730c5e) (w 0x12bc2598461019e 0x1f407e8057098a 0xbdc2de4001800a 0xcec2de405180a2)) (q (w 0x52202bc9d505ea 0x440f0809b919a 0x130c10680fd0c42 0x1f425d8057000e) (w 0x5240e580428177 0x440f081a90156 0x3f405d82230c5e 0x15c00384c3041a))) (q (q (w 0x12ec028807d0976 0x14012807d0002 0x20407e86b10106 0x7c59d86d68003) (w 0x1fb43c28261085a 0x1c0d482930986 0xf0c00284bd1272 0x13c02286b1008a)) (q (w 0x19c31740118002 0x9dc37780258156 0x12ec1f7897f04e6 0xf0c49c80070022) (w 0x3dc07d8031008a 0x140418001003a 0x160c2b8896e8087 0x1bc41268743043e)))) (q (q (q (w 0x10b40e584670c3a 0x78441881490526 0x10c26280350c5e 0x1c00e80f7021a) (w 0x5b400283d51272 0xf0c00880010106 0x13c02286b1008a 0x27407b40118002)) (q (w 0x141088171006b 0x1ed2028c0110087 0x364035845903a6 0x12ec02bc00704e6) (w 0x214085801b11fe 0x34028800500fe 0x5c401880f5041a 0x400880290046))) (q (q (w 0x4dc03c868080cf 0x1972042c8cd0096 0x217205dc6430eca 0x183443380cf86fe) (w 0x2142f9887b0bf6 0x88c06080f90176 0x83407b810f028a 0x16b43d7806a810b)) (q (w 0x302206fc905119a 0x17cc30687ff0b26 0x42c0b0862101be 0x13141d4808501d6) (w 0x5b444b88ff000e 0xc407a820d02d2 0x6c014802302e2 0x4002800d00ce)))))))) (q (q (q (q (q (q (w 0x18ba000c0510022 0x1ec10688310136 0x1449c800702ae 0x41e180510022) (w 0x4404980010d62 0x4610880be8003 0x2972009c0130189 0x34401e804b0f6a)) (q (w 0x8e10681150116 0x219c2e5837f10b5 0x17cc43d85fb0c1a 0x45c1278bb0807b) (w 0x18bc49384ed0292 0xf0c49c84bb000e 0x11403a80519062 0x19e00284bd0002))) (q (q (w 0x2ac042c823032d 0x26e49384eb0526 0x88c05fc8310c5e 0x18c02a806701a3) (w 0x1449c800703c2 0x403a80450786 0x2033c0450d62 0x10b444940df80aa)) (q (w 0x66261801881d7 0x249c112882909d5 0x18bc0a482930156 0x33c306410d808a) (w 0x4342f9887b0bf6 0x1c23280eb0032 0xbc01d80a70446 0x1d4072805513f6)))) (q (q (q (w 0x1140008059011a 0x53a00cc00500ce 0x15a00cc01900ce 0xdc07b810b0042) (w 0x4b425e8063041a 0x15e00c8001004e 0x15a033c9fb0009 0x41c08d8a330976)) (q (w 0x4b401b80f701f6 0xde00c800501e6 0x208c34881970d01 0x2d405d84eb119a) (w 0x19c0038011007a 0x3cc10680370446 0x140ab805500c6 0x4600c800100ea))) (q (q (w 0x17b4346877d1011 0x4ac04a403781f2 0x440c180df0146 0xb456640578032) (w 0x1ffc404402d813a 0x2d4397851f023e 0xf403a84c502e6 0x440518183005a)) (q (w 0x37c106800100c6 0x4600c809500ae 0x440ab84bd00a1 0x1400080750032) (w 0x24e4003806301a2 0xf0c0008075000a 0x4435880df0022 0x192c04285ce8023))))) (q (q (q (q (w 0x2d415084eb0cba 0x8440a58034805b 0x1ffc0a44035800a 0x2d4397851f0c5e) (w 0x20c40ab8095041a 0xd40aa800100ea 0x53c00280190022 0x5f40b740018022)) (q (w 0x403883c3008a 0x26640934011800a 0x40388011077a 0x944184001800a) (w 0x663da81488023 0xfa41f780e30025 0x4e02283c3000a 0x127c13a828913f1))) (q (q (w 0x31416483e5052e 0x2c5400c4025800a 0x364418849700e6 0x11401280e307d6) (w 0x2b406584bf0982 0x1f40d0819f041a 0x20c0af80f7003a 0x4400280011336)) (q (w 0x4c13b8281000e 0x4600280450786 0x1ac2009c0450d61 0x26a008c0450022) (w 0x130445b401d80f2 0x20c0af802581ee 0x1141e180010022 0xd602a8011800a)))) (q (q (q (w 0x4a01ec0bf000d 0x18c111803d13f6 0x1d402284b9006a 0x4600080050022) (w 0x4e41881a90031 0x1c00d8031112e 0xa4018820d0de6 0x10c040807b0152)) (q (w 0x8a00dc011000a 0x74256402380c2 0x3dc045807a803b 0x116201ac2810356) (w 0x77c2a785270492 0x9c44c0849f0652 0x9dc162808f0856 0x8c06381ab07f6))) (q (q (w 0x3d40bf84bf041a 0x12e40bd84c1001a 0x18bc0d4826c801b 0x1ea01ec0c101f2) (w 0x341e1818f0046 0x140008035000e 0x260a006c01b0022 0x1e42a940238202)) (q (w 0x8e011864b05c6 0x30400380f91352 0xa4509884f11fe 0x12fc111816d0062) (w 0x12e426080fd01ea 0x6c00880050002 0xa044534035801a 0x1461e1800513aa)))))) (q (q (q (q (q (w 0x20c4317801d0155 0x5b4509803c803b 0x1304040807b1352 0x402880070972) (w 0x3401a84bf0022 0x3600881710002 0x1ac40bf818301ed 0x8c5274035801a)) (q (w 0x3e44738327000e 0x88c509884f0182 0x5b40188029097e 0x13040ae80fd01ea) (w 0x6c00880010972 0x343588035001a 0x18da006c01102e2 0x24fc4118bc5183a))) (q (q (w 0xb405a81c109d6 0xa4406080f91352 0x27ec4288145000e 0x12fc11f80270042) (w 0x1304031809500aa 0x4400280010972 0x3200dc00d00ea 0x74003402380c6)) (q (w 0x6c02a802313f6 0x3400280010972 0x127c5a4883e8037 0x130406083e3127e) (w 0x17ec25c84bf109e 0x127c0e983290996 0x9406083e3127e 0x213c01389fb000e)))) (q (q (q (w 0x2c425f820d033e 0x5ec260815301e6 0x4400280010972 0x18c07880ed00ea) (w 0x6e006801b00aa 0x6c4fd80d1000d 0x425c806300aa 0x6e0068075000a)) (q (w 0x14843e387fb00ed 0x2d8c11282490a3e 0x213c03a8a471522 0x12e426084bf0446) (w 0x6c02a80630d62 0x360088001001a 0x1c10684c10025 0x55400081ab0502))) (q (q (w 0x2008c005001a 0x445424013950a 0x20c07b800d02ee 0x4600680930002) (w 0x1bc31b81c31221 0x36454584911352 0xbc01080a70076 0xa040728007004e)) (q (w 0x23403a84c1097e 0x9dc006815500b2 0x4c00280010356 0x6e008808301ee) (w 0x13c0348063047d 0x7600084c10972 0x62011c08b01c9 0x2a2c4d4893f03a6))))) (q (q (q (w 0x83402d802f0042 0x8c0aa84c1097e 0x44fd8027001a 0x3400e80c3000a) (w 0x46009801b0022 0x26a40e9825f0155 0xac42780d900d6 0x12fc25c800905ee)) (q (w 0x7cc16e81550982 0x88c073819f015a 0x4404c80ed00ca 0x414002800d0002) (w 0x2600680010022 0x3f407a80b91425 0xfc0b2400d802a 0x12e40068831107a))) (q (q (w 0x3040e08151023a 0x290c0ee81190286 0x2400280d70002 0x401381648003) (w 0x21da000c0050012 0x130c06287ed002e 0x20c07b80fb01ba 0x10c0008005008a)) (w 0x13 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1294382),(1,129207314800754),(2,1884206),(3,1753174),(4,106114952937518),(5,581898014790249665552722419734),(7,8523359626942741372974),(10,1581239),(11,113810124955694),(15,1794160),(25,1302640),(27,9150512907648507371570),(28,120409946300530),(32,15772000427),(36,119854418624559),(38,1040432129907769390),(39,1466482),(41,1302575),(46,1302683),(49,1286299),(54,15100436592),(61,12617859226),(63,16980091037),(64,11946770586),(65,11611234350),(67,1121525515335426255),(68,71032915316054894205812850),(72,123705729720462),(73,11409768562),(74,1540266),(75,1135036313881624730),(76,136904365744242),(79,12282282134),(80,10671562894),(82,14698340464),(85,15705260122),(86,12416622746),(87,3394610782210705539094),(89,12617728151),(94,9150625486642531426350),(96,96768433111086),(100,14942272545964605792262),(102,2332729673507802052770283804803106),(105,14429913271),(106,129204898447406),(107,127005875298350),(112,12617965722),(115,846769099258085422),(116,14905419600110310195234),(119,9298023803246062305434),(123,12081004712),(126,129204562903086),(127,103915459821614),(132,940872213068901052624753360980),(135,12684951709),(137,932332544376094766),(145,1040432130646196270),(147,12281856078),(151,15168364658),(153,14429339760),(156,136903627563189),(158,106115020046450),(164,15705047104),(167,13825359918),(170,129208119345198),(172,262473514831676750677806407707),(179,932333094467485742),(181,16644849778),(186,16979828850),(187,12617728114),(188,14429708334),(190,1499315),(192,12148170866),(213,1121523314097201198),(249,136903292002418),(300,4612208489316584456252),(307,1058472921126330575),(329,16913350780),(358,63140865400600512910112788594914197593),(478,129208120270962),(560,134154512908402),(572,16979836958),(647,4612208489316584267836),(663,74961038587870233781198879),(681,414381199000330266),(768,1058472916629209118),(792,12214255663),(797,8634116675671562698867),(856,1917134),(919,3383583),(938,4464634536726975152184),(969,981870488190722141),(1010,3449175),(1021,3416445),(1028,13825998912),(1041,3416411),(1054,35737886253078),(1081,1835214),(1161,4612208495364301086808),(1193,1099007517198532722),(1217,157236001693727),(1252,71032952232058840738758770),(1255,1134973634403524720),(1258,127008090284239),(1261,1058472920723677391),(1277,127008023109787),(1279,12618090910408166268950),(1304,1884207),(1314,16375799922),(1346,2040014),(1375,12952928352),(1440,1687599),(1443,981870488190181403),(1447,127005942538409),(1464,16912449583),(1468,1916975),(1488,1585335794821455960),(1496,1117015867252408409),(1504,1121496924475957398),(1541,76170997623369657875005612),(1545,1116998272918880313),(1560,12885426223)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2572340 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (w 0x2407880bd0279 0x53a004c001000a 0x5d42628091002e 0x1404180bd0012) (w 0x44c0a7400d8002 0x3407784af148a 0x20c05e804f02ee 0x360048001000a)) (q (w 0x4600b80ff00f5 0x5140b680370181 0x3c008809501fa 0x4004800d02f2) (w 0x3c00886b1000a 0x14000800d02f2 0x44a004c00d0126 0x4e0a7800d8056))) (q (q (w 0x60407381a108c2 0x2407680f1017a 0x2004c001000a 0x174004401980ba) (w 0x4454280098002 0x5e400780830032 0x1b92008c0050002 0x52421680ab0a1e)) (q (w 0xe410684650526 0x2cc23080db0066 0x3413e80a10052 0x400b81670226) (w 0x3dc0d58873000a 0x2426084bf0972 0x20c002801102aa 0x3400981f2801b)))) (q (q (q (w 0x24c00080110012 0x26000805d0022 0x48c06a80170c75 0x5e400780830032) (w 0x1400480d70002 0x140008009009a 0x2e82002ca310003 0x13ac3fd8379059a)) (q (w 0x2004c72f0abe 0x10cc000400d96f2 0x2008c607001f 0x10cc29740139682) (w 0x425e8c30802f 0x4c00b80008033 0x5e00c84790972 0xd7a00ccb710001))) (q (q (w 0xde419580af02b2 0x6c25f86e68037 0x7c36b82e313fe 0x13ac27688230fca) (w 0x21c003804b1306 0x10cc37a868b0a5e 0x6415e80010802 0x5c009800116f2)) (q (w 0x11c064401d800a 0x2d40e681c501d2 0x243aa813b016e 0x1b5c1bc891304b2) (w 0x2754373832913b6 0x187c37a840104ce 0x2c55f401f8e2e 0x2afa005c4c10e2e))))) (q (q (q (q (w 0x260c00586d70012 0x273c00f80070096 0x130421986f50e2e 0x2de400c80010802) (w 0x4c00b801d0002 0x2002c011000a 0x25a002c0050c62 0xc8c02083e7005e)) (q (w 0x2f0424d80f7064a 0x17c04f80d30272 0x79c5a7400982fa 0x40c02080f68017) (w 0x6ec0df8081015a 0x1425c8008802f 0x2d1c08780e08013 0x1b1c171855300ea))) (q (q (w 0x1b9c05286d706f2 0x2425c8719097e 0x2c000843316f2 0x260008a31000a) (w 0x17c0be89fb002d 0x28c40028b790026 0x1fc070400b8002 0x1314066879300c6)) (q (w 0x187c00a86e71762 0x29403686d70d8e 0x1400982bd0016 0x4219843d0012) (w 0x14c00040058022 0x4ba002c0050013 0xef40b5400b877a 0x180441e88088023)))) (q (q (q (w 0x3c0994015800a 0x10fc0934017800a 0x272200cc001000a 0x302c07b826b07f6) (w 0x2241de80990082 0x30c4000401d877a 0x142608010803f 0x4a008c00116f2)) (q (w 0x2a001c0050006 0x11944a9400b800a 0xcac00d810905ba 0x208c3fd855f1742) (w 0xde420084eb0e5e 0x1b5c38c86f51306 0x1804000804b0866 0x2c00e82bd000e))) (q (q (w 0x431880050972 0xc00280010092 0x52001c0011462 0x195c609804b0a5e) (w 0x7c00b8007001e 0x1430080030002 0x3400c80011462 0x451880110012)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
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
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h67 h69 h73 h95 h120 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u9 := (R u73 Z406 73)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2572340 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z1490,Z2700,Z3974⟩,⟨Z633,Z1789,Z3017,Z4069⟩,⟨Z950,(R u98 Z2145 98),Z3505,Z4152⟩,⟨(R u73 Z1271 73),Z2341,Z3840,(R u73 Z1271 73)⟩⟩,⟨⟨(R u73 (R u65 Z437 65) 73),Z1514,Z2768,Z4017⟩,⟨(R (R Z695 u6 6) u16 16),(R (R Z1901 u69 69) u97 97),Z3177,Z4099⟩,⟨Z1037,(R Z2218 u111 111),Z3615,Z1037⟩,⟨(R u82 Z1332 82),Z2370,Z3875,(R u82 Z1332 82)⟩⟩,⟨⟨Z518,Z1606,(R u55 Z2829 55),Z4034⟩,⟨(R (R Z776 u95 95) u111 111),(R u55 (R u40 Z1964 40) 55),(R u128 (R u127 Z3297 127) 128),Z4117⟩,⟨(R u82 Z1108 82),Z2254,Z3670,(R u82 Z1108 82)⟩,⟨Z1394,(R (R Z2538 u81 81) u97 97),Z3935,Z1394⟩⟩,⟨⟨Z557,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),Z4051⟩,⟨(R u18 (R u1 Z838 1) 18),Z2067,Z3432,Z4134⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3759,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1426,Z2623,Z3955,Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1497 u95 95) u125 125),(R u55 Z2713 55),Z3978⟩,⟨Z648,(R u98 Z1827 98),(R (R Z3093 u59 59) u64 64),Z4074⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2157 98),Z3553,Z4156⟩,⟨(R u73 Z1280 73),Z2356,Z3849,(R u73 Z1280 73)⟩⟩,⟨⟨(R u73 (R u65 Z446 65) 73),Z1528,Z2789,Z4022⟩,⟨Z720,(R u34 Z1910 34),(R (R Z3201 u61 61) u64 64),Z4105⟩,⟨Z1053,Z2223,Z3620,Z1053⟩,⟨(R (R Z1363 u31 31) u59 59),Z2435,Z3919,(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z530,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2912,Z4039⟩,⟨Z809,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3318,Z4121⟩,⟨(R u82 Z1115 82),Z2258,Z3718,(R u82 Z1115 82)⟩,⟨Z1400,(R u34 (R u18 Z2560 18) 34),Z3939,Z1400⟩⟩,⟨⟨Z610,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2977,Z4056⟩,⟨(R u18 (R Z900 u2 2) 18),(R u73 Z2094 73),Z3460,Z4138⟩,⟨(R (R Z1231 u72 72) u120 120),(R (R Z2323 u111 111) u125 125),Z3764,(R (R Z1231 u72 72) u120 120)⟩,⟨Z1430,(R (R Z2641 u119 119) u123 123),Z3959,Z1430⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z1502,(R (R Z2748 u119 119) u125 125),Z3983⟩,⟨(R u73 Z656 73),Z1852,(R u128 Z3109 128),Z4078⟩,⟨(R u18 (R u4 Z986 4) 18),Z2166,Z3578,Z4160⟩,⟨(R u18 Z1303 18),Z2361,Z3860,(R u18 Z1303 18)⟩⟩,⟨⟨(R u73 (R u65 Z452 65) 73),Z1533,(R u63 (R u55 Z2814 55) 63),Z4026⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u34 Z1922 34),(R u128 Z3218 128),Z4109⟩,⟨(R (R Z1072 u69 69) u81 81),Z2230,Z3637,(R (R Z1072 u69 69) u81 81)⟩,⟨Z1369,(R u128 Z2477 128),Z3925,Z1369⟩⟩,⟨⟨(R u73 Z541 73),Z1646,(R (R Z2934 u59 59) u61 61),Z4043⟩,⟨Z816,(R u40 (R u8 Z2020 8) 40),Z3328,Z4126⟩,⟨Z1129,Z2267,Z3733,Z1129⟩,⟨Z1406,(R u98 (R u82 Z2586 82) 98),Z3945,Z1406⟩⟩,⟨⟨(R Z615 u68 68),(R u98 Z1739 98),Z2991,Z4060⟩,⟨(R u82 Z910 82),Z2102,Z3467,Z4143⟩,⟨Z1242,(R (R Z2328 u111 111) u125 125),Z3774,Z1242⟩,⟨Z1446,Z2647,Z3965,Z1446⟩⟩⟩,⟨⟨⟨(R (R (R Z347 u67 67) u69 69) u72 72),Z1508,Z2753,Z3995⟩,⟨Z671,Z1881,(R u128 Z3115 128),Z4085⟩,⟨(R u82 Z1007 82),(R (R Z2193 u47 47) u59 59),Z3595,(R Z4164 u120 120)⟩,⟨(R u82 Z1323 82),Z2365,Z3866,(R u82 Z1323 82)⟩⟩,⟨⟨(R u73 Z486 73),Z1538,(R u63 (R u55 Z2821 55) 63),(R Z4030 u120 120)⟩,⟨(R Z772 u111 111),(R u98 Z1948 98),(R u128 (R u127 Z3291 127) 128),Z4113⟩,⟨(R u18 Z1083 18),Z2242,Z3644,(R u18 Z1083 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2511,Z3930,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z548,(R u128 Z1650 128),Z2947,Z4047⟩,⟨(R Z827 u72 72),(R u40 (R u8 Z2031 8) 40),Z3341,Z4130⟩,⟨Z1161,Z2274,Z3741,Z1161⟩,⟨Z1421,(R u55 Z2601 55),Z3950,Z1421⟩⟩,⟨⟨Z622,(R Z1769 u36 36),Z2997,Z4064⟩,⟨Z917,(R u34 Z2125 34),Z3495,Z4148⟩,⟨(R u73 Z1264 73),Z2332,Z3823,(R u73 Z1264 73)⟩,⟨(R (R Z1471 u31 31) u61 61),Z2681,Z3970,(R (R Z1471 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u9 9),(R Z1494 u95 95),(R u55 Z2703 55),Z3975⟩,⟨Z634,(R (R Z1794 u67 67) u97 97),Z3071,Z4070⟩,⟨Z952,(R u98 Z2148 98),Z3506,Z4153⟩,⟨(R u73 Z1273 73),Z2343,Z3841,(R u73 Z1273 73)⟩⟩,⟨⟨(R u73 (R u65 Z440 65) 73),Z1515,Z2776,Z4018⟩,⟨Z713,(R (R Z1903 u69 69) u97 97),(R (R Z3198 u61 61) u64 64),Z4101⟩,⟨Z1038,(R (R Z2219 u111 111) u123 123),Z3616,Z1038⟩,⟨(R u82 Z1334 82),Z2371,Z3878,(R u82 Z1334 82)⟩⟩,⟨⟨Z519,(R (R (R Z1627 u16 16) u24 24) u31 31),(R u55 Z2860 55),Z4035⟩,⟨Z804,(R u55 Z1970 55),(R u128 (R u127 Z3300 127) 128),Z4118⟩,⟨(R u82 Z1109 82),Z2255,Z3690,(R u82 Z1109 82)⟩,⟨Z1395,(R (R Z2539 u81 81) u97 97),(R Z3936 u120 120),Z1395⟩⟩,⟨⟨(R Z563 u67 67),(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),Z4053⟩,⟨(R u18 (R u1 Z840 1) 18),Z2076,Z3437,Z4135⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3760,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1427,Z2624,Z3956,Z1427⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z1499 u95 95) u125 125),Z2736,Z3979⟩,⟨(R u73 Z650 73),(R u98 Z1828 98),(R (R Z3094 u59 59) u64 64),(R Z4075 u120 120)⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2160 98),Z3572,Z4157⟩,⟨(R Z1283 u81 81),Z2357,Z3854,(R Z1283 u81 81)⟩⟩,⟨⟨(R u73 (R u65 Z447 65) 73),Z1529,(R Z2805 u120 120),Z4023⟩,⟨Z722,(R u34 Z1911 34),(R u128 Z3214 128),Z4106⟩,⟨Z1058,Z2224,Z3632,Z1058⟩,⟨(R (R Z1364 u31 31) u59 59),(R u40 Z2446 40),Z3922,(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨Z531,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2921,Z4040⟩,⟨Z810,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3319,Z4122⟩,⟨(R u82 Z1119 82),Z2259,Z3719,(R u82 Z1119 82)⟩,⟨Z1401,(R u34 (R u18 Z2561 18) 34),Z3940,Z1401⟩⟩,⟨⟨(R Z612 u68 68),(R u98 Z1735 98),Z2978,Z4057⟩,⟨(R u82 Z906 82),Z2096,Z3462,Z4139⟩,⟨(R (R Z1234 u72 72) u120 120),(R Z2324 u111 111),Z3765,(R (R Z1234 u72 72) u120 120)⟩,⟨Z1436,(R (R Z2642 u119 119) u123 123),Z3960,Z1436⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z1503,(R Z2749 u119 119),Z3985⟩,⟨(R u73 Z657 73),Z1866,(R u128 Z3110 128),Z4079⟩,⟨(R u82 Z997 82),Z2170,Z3579,Z4161⟩,⟨(R u18 Z1306 18),Z2362,Z3861,(R u18 Z1306 18)⟩⟩,⟨⟨(R u73 Z455 73),Z1534,(R u63 (R u55 Z2815 55) 63),Z4027⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1936 98),(R u128 Z3219 128),(R Z4110 u120 120)⟩,⟨(R (R Z1074 u69 69) u81 81),Z2233,Z3639,(R (R Z1074 u69 69) u81 81)⟩,⟨Z1370,(R u128 Z2480 128),Z3926,Z1370⟩⟩,⟨⟨(R u73 Z542 73),(R u128 Z1647 128),(R (R Z2935 u59 59) u61 61),Z4044⟩,⟨Z819,(R u40 (R u8 Z2021 8) 40),Z3333,Z4127⟩,⟨(R u55 Z1142 55),Z2268,Z3735,(R u55 Z1142 55)⟩,⟨Z1412,(R u98 (R u82 Z2587 82) 98),Z3946,Z1412⟩⟩,⟨⟨(R Z617 u68 68),(R u98 Z1742 98),Z2992,(R Z4061 u120 120)⟩,⟨(R u82 Z912 82),(R u73 Z2103 73),Z3488,Z4144⟩,⟨Z1248,Z2329,Z3799,Z1248⟩,⟨Z1447,Z2656,Z3966,Z1447⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),Z1509,Z2755,Z4005⟩,⟨Z678,Z1886,(R u128 Z3116 128),Z4091⟩,⟨(R u82 Z1009 82),(R (R Z2195 u47 47) u59 59),Z3596,Z4165⟩,⟨(R u82 Z1325 82),Z2367,Z3868,(R u82 Z1325 82)⟩⟩,⟨⟨(R u73 Z491 73),Z1540,(R u63 (R u55 Z2823 55) 63),Z4031⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1950 98),(R u128 (R u127 Z3293 127) 128),Z4114⟩,⟨(R u18 Z1094 18),Z2250,Z3651,(R u18 Z1094 18)⟩,⟨(R (R Z1390 u95 95) u123 123),Z2513,Z3931,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z550 73),(R u128 Z1651 128),Z2948,Z4048⟩,⟨(R Z829 u72 72),(R u40 (R Z2032 u36 36) 40),Z3352,Z4131⟩,⟨Z1167,Z2275,Z3745,Z1167⟩,⟨Z1423,(R u55 Z2606 55),Z3951,Z1423⟩⟩,⟨⟨Z627,Z1777,Z2998,Z4065⟩,⟨Z934,(R u34 Z2128 34),Z3496,Z4149⟩,⟨Z1265,Z2333,Z3833,Z1265⟩,⟨(R (R Z1473 u31 31) u61 61),Z2682,Z3971,(R (R Z1473 u31 31) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z1495 u95 95) u125 125),(R u55 Z2704 55),Z3976⟩,⟨(R u73 Z645 73),(R (R Z1795 u67 67) u97 97),Z3087,Z4072⟩,⟨Z961,(R u98 Z2151 98),Z3521,(R Z4154 u120 120)⟩,⟨Z1274,Z2345,Z3847,Z1274⟩⟩,⟨⟨(R u73 (R u65 Z441 65) 73),Z1516,Z2787,Z4019⟩,⟨Z718,Z1905,(R (R Z3199 u61 61) u64 64),Z4103⟩,⟨Z1046,(R (R Z2221 u111 111) u123 123),Z3618,Z1046⟩,⟨Z1337,Z2380,Z3881,Z1337⟩⟩,⟨⟨Z522,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u55 (R u40 Z2862 40) 55),Z4036⟩,⟨Z806,Z1997,(R u128 (R Z3316 u120 120) 128),Z4119⟩,⟨(R u82 Z1113 82),Z2256,Z3697,(R u82 Z1113 82)⟩,⟨Z1398,(R u34 (R u18 Z2551 18) 34),Z3937,Z1398⟩⟩,⟨⟨Z565,(R u34 (R u1 Z1668 1) 34),Z2965,Z4054⟩,⟨(R u18 Z890 18),(R Z2088 u9 9),Z3452,Z4136⟩,⟨Z1210,(R (R Z2302 u47 47) u61 61),Z3762,Z1210⟩,⟨Z1428,Z2630,(R Z3957 u120 120),Z1428⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z1500,Z2745,Z3980⟩,⟨(R u73 Z651 73),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),Z4076⟩,⟨Z970,(R u98 Z2161 98),Z3574,(R Z4158 u120 120)⟩,⟨Z1288,Z2358,Z3858,Z1288⟩⟩,⟨⟨(R u73 (R u65 Z449 65) 73),Z1530,(R u63 (R u55 Z2808 55) 63),Z4024⟩,⟨Z724,(R u40 (R u34 Z1916 34) 40),(R u128 Z3215 128),Z4107⟩,⟨Z1064,Z2226,Z3633,Z1064⟩,⟨(R (R Z1366 u31 31) u59 59),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3923,(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨Z532,(R (R (R Z1632 u16 16) u24 24) u64 64),Z2922,Z4041⟩,⟨Z813,(R u40 Z2013 40),Z3325,Z4123⟩,⟨(R u82 Z1120 82),Z2262,Z3722,(R u82 Z1120 82)⟩,⟨Z1403,(R u98 (R u82 Z2577 82) 98),Z3943,Z1403⟩⟩,⟨⟨(R Z613 u68 68),(R u98 Z1736 98),Z2989,Z4058⟩,⟨(R u82 Z907 82),(R u73 Z2097 73),Z3463,Z4140⟩,⟨Z1235,(R (R Z2325 u111 111) u125 125),Z3771,Z1235⟩,⟨Z1439,(R (R Z2645 u119 119) u123 123),Z3963,Z1439⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z1504,(R (R Z2750 u119 119) u125 125),Z3987⟩,⟨Z660,Z1875,Z3112,Z4081⟩,⟨(R u82 Z998 82),Z2174,Z3589,(R Z4162 u120 120)⟩,⟨(R u82 Z1316 82),Z2363,Z3863,(R u82 Z1316 82)⟩⟩,⟨⟨Z459,Z1535,(R u63 (R u55 Z2817 55) 63),Z4028⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z1937 98),Z3222,Z4111⟩,⟨Z1076,Z2235,Z3641,Z1076⟩,⟨Z1375,(R (R Z2483 u104 104) u111 111),Z3928,Z1375⟩⟩,⟨⟨Z544,(R u128 Z1648 128),(R (R Z2938 u59 59) u61 61),Z4045⟩,⟨Z822,(R u40 Z2025 40),Z3337,Z4128⟩,⟨Z1156,Z2270,Z3737,Z1156⟩,⟨Z1413,Z2594,Z3947,Z1413⟩⟩,⟨⟨Z618,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2994,Z4062⟩,⟨(R u82 Z914 82),(R u73 Z2106 73),Z3489,(R Z4145 u120 120)⟩,⟨(R Z1260 u9 9),Z2330,Z3816,(R Z1260 u9 9)⟩,⟨(R (R Z1469 u31 31) u61 61),Z2665,Z3967,(R (R Z1469 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u72 72),Z1510,Z2762,Z4007⟩,⟨Z690,Z1892,Z3117,Z4093⟩,⟨(R u82 Z1011 82),(R (R Z2196 u47 47) u59 59),Z3613,Z4166⟩,⟨(R u82 Z1329 82),Z2368,Z3873,(R u82 Z1329 82)⟩⟩,⟨⟨(R u73 Z492 73),Z1548,(R u63 (R u55 Z2824 55) 63),Z4032⟩,⟨(R (R Z774 u95 95) u111 111),Z1958,(R u128 (R u127 Z3294 127) 128),Z4115⟩,⟨(R u82 Z1103 82),Z2252,Z3661,(R u82 Z1103 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z2525,Z3933,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z551 73),(R u128 Z1652 128),(R (R Z2959 u123 123) u125 125),Z4049⟩,⟨(R u18 (R u1 Z833 1) 18),Z2064,Z3412,Z4132⟩,⟨(R (R Z1177 u95 95) u119 119),Z2283,Z3756,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1424,(R u55 Z2607 55),Z3952,Z1424⟩⟩,⟨⟨Z628,Z1778,Z3001,Z4067⟩,⟨Z940,(R u34 Z2131 34),Z3498,Z4150⟩,⟨(R u73 Z1267 73),Z2335,Z3835,(R u73 Z1267 73)⟩,⟨Z1479,(R Z2696 u120 120),Z3972,Z1479⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R (R Z1496 u95 95) u125 125),Z2710,(R Z3977 u120 120)⟩,⟨Z647,(R (R Z1796 u67 67) u97 97),(R (R Z3092 u59 59) u64 64),Z4073⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2154 98),Z3525,Z4155⟩,⟨(R u73 Z1277 73),Z2351,Z3848,(R u73 Z1277 73)⟩⟩,⟨⟨(R u73 (R u65 Z443 65) 73),Z1527,Z2788,Z4020⟩,⟨Z719,(R u40 (R u34 Z1906 34) 40),(R (R Z3200 u61 61) u64 64),Z4104⟩,⟨Z1051,(R (R Z2222 u111 111) u123 123),Z3619,Z1051⟩,⟨Z1341,Z2381,Z3918,Z1341⟩⟩,⟨⟨Z529,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u55 (R u40 Z2865 40) 55),Z4038⟩,⟨Z807,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3317,(R Z4120 u120 120)⟩,⟨(R u82 Z1114 82),Z2257,Z3716,(R u82 Z1114 82)⟩,⟨Z1399,(R u34 (R u18 Z2557 18) 34),Z3938,Z1399⟩⟩,⟨⟨(R Z588 u16 16),(R u34 (R u1 Z1669 1) 34),Z2966,Z4055⟩,⟨(R u18 Z894 18),Z2093,Z3456,(R Z4137 u120 120)⟩,⟨Z1213,Z2307,Z3763,Z1213⟩,⟨Z1429,Z2636,Z3958,Z1429⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1501,(R (R Z2747 u119 119) u125 125),Z3981⟩,⟨Z654,(R (R Z1850 u68 68) u104 104),(R u128 Z3108 128),Z4077⟩,⟨(R u18 Z972 18),(R u98 Z2163 98),Z3575,Z4159⟩,⟨(R u18 Z1297 18),Z2359,Z3859,(R u18 Z1297 18)⟩⟩,⟨⟨(R u73 (R u65 Z450 65) 73),Z1532,(R u63 (R u55 Z2811 55) 63),Z4025⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u40 (R u34 Z1917 34) 40),(R u128 Z3216 128),Z4108⟩,⟨(R (R Z1070 u69 69) u81 81),Z2229,Z3635,(R (R Z1070 u69 69) u81 81)⟩,⟨(R (R Z1367 u31 31) u59 59),(R u128 Z2473 128),Z3924,(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u73 Z539 73),(R u128 Z1645 128),(R (R Z2933 u59 59) u61 61),Z4042⟩,⟨Z815,(R u40 Z2019 40),Z3327,Z4124⟩,⟨(R u82 Z1121 82),Z2266,Z3724,(R u82 Z1121 82)⟩,⟨Z1404,(R u98 (R u82 Z2583 82) 98),Z3944,Z1404⟩⟩,⟨⟨Z614,(R u98 Z1737 98),Z2990,Z4059⟩,⟨(R u82 Z909 82),(R u73 Z2100 73),Z3465,Z4142⟩,⟨Z1236,(R (R Z2326 u111 111) u125 125),Z3773,Z1236⟩,⟨Z1440,(R (R Z2646 u119 119) u123 123),Z3964,Z1440⟩⟩⟩,⟨⟨⟨Z346,Z1507,(R (R Z2752 u119 119) u125 125),Z3993⟩,⟨(R u73 Z663 73),Z1880,(R u128 Z3114 128),Z4083⟩,⟨(R u82 Z1000 82),(R (R Z2191 u47 47) u59 59),Z3591,(R Z4163 u120 120)⟩,⟨(R u82 Z1319 82),Z2364,Z3864,(R u82 Z1319 82)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z1536,(R u63 (R u55 Z2820 55) 63),Z4029⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1938 98),(R Z3228 u125 125),Z4112⟩,⟨(R u18 Z1081 18),Z2236,Z3642,(R u18 Z1081 18)⟩,⟨(R Z1388 u95 95),Z2488,Z3929,(R Z1388 u95 95)⟩⟩,⟨⟨Z545,Z1649,Z2946,(R Z4046 u120 120)⟩,⟨(R Z825 u72 72),(R u40 (R u8 Z2026 8) 40),Z3339,(R Z4129 u120 120)⟩,⟨Z1158,Z2272,Z3739,Z1158⟩,⟨Z1414,(R u55 Z2600 55),Z3949,Z1414⟩⟩,⟨⟨Z621,Z1746,Z2995,Z4063⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u73 Z2109 73),Z3491,(R Z4146 u120 120)⟩,⟨Z1262,Z2331,Z3818,Z1262⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z2670 u36 36),Z3969,(R (R Z1470 u31 31) u61 61)⟩⟩⟩,⟨⟨⟨(R u73 (R u65 Z434 65) 73),Z1513,Z2767,(R Z4009 u120 120)⟩,⟨(R Z694 u16 16),(R (R Z1900 u69 69) u97 97),(R Z3121 u123 123),(R Z4095 u120 120)⟩,⟨Z1023,(R (R Z2217 u111 111) u123 123),Z3614,Z4167⟩,⟨(R u82 Z1331 82),Z2369,Z3874,(R u82 Z1331 82)⟩⟩,⟨⟨Z512,Z1552,(R u63 (R u55 Z2826 55) 63),Z4033⟩,⟨(R (R Z775 u95 95) u111 111),(R u55 (R u40 Z1961 40) 55),(R u128 (R u127 Z3296 127) 128),Z4116⟩,⟨(R u82 Z1107 82),Z2253,Z3665,(R u82 Z1107 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2537 u81 81) u97 97),Z3934,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u73 Z554 73),(R Z1653 u95 95),(R (R Z2960 u123 123) u125 125),Z4050⟩,⟨(R u18 (R u1 Z836 1) 18),Z2065,Z3417,Z4133⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2297 u47 47) u61 61),Z3758,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1425,(R u55 Z2613 55),Z3954,Z1425⟩⟩,⟨⟨Z632,Z1780,Z3016,Z4068⟩,⟨Z948,(R u34 Z2137 34),Z3500,Z4151⟩,⟨Z1268,Z2339,Z3837,Z1268⟩,⟨Z1481,(R Z2699 u120 120),Z3973,Z1481⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
