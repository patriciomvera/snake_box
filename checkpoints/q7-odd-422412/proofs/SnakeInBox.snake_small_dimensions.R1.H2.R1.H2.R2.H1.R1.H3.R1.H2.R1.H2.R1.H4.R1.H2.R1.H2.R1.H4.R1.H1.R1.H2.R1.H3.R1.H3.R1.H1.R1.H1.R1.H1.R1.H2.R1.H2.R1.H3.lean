import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2076544 : Store4 := (node (node (node (node (node (lf 548871) (lf 12416639129) (lf 1925227) (lf 102264245534736)) (node (lf 936845490254913672) (lf 47834057990151) (lf 136355885498580) (lf 16241279011)) (node (lf 53330676293657) (lf 132505178579089) (lf 3195173) (lf 1597526)) (node (lf 11142112670088899674126) (lf 6241869899) (lf 3490139) (lf 133056611369066))) (node (node (lf 4764917767) (lf 1532082) (lf 1639371844329701452) (lf 10200834072)) (node (lf 116558702747794) (lf 14564270279) (lf 136904768684216) (lf 133052584837166)) (node (lf 1368103) (lf 7852433491) (lf 3162419) (lf 16644595832)) (node (lf 12953460911) (lf 53332287299617) (lf 3457383) (lf 12953460911))) (node (node (lf 13490069641) (lf 4362477601) (lf 132507057856721) (lf 136349643374616)) (node (lf 12282159239) (lf 6241755211) (lf 1007679) (lf 136351656640566)) (node (lf 127005338427527) (lf 48934106587159) (lf 3506497) (lf 15435874390)) (node (lf 11289920815357025861650) (lf 893029) (lf 3482023) (lf 11289920815357025861650))) (node (node (lf 96216999387271) (lf 1859779) (lf 134706483716307) (lf 16107405424)) (node (lf 7969822190145161576584) (lf 1504246261309063182) (lf 3482023) (lf 12885450816)) (node (lf 1342104577880973346) (lf 66526426882073) (lf 3408207) (lf 15704342624)) (node (lf 101717107957927) (lf 66528037642343) (lf 3449251) (lf 101717107957927)))) (node (node (node (lf 1597575) (lf 16711688377) (lf 13355992207901063921706) (lf 9664315408)) (node (lf 3422740499) (lf 127007083520135) (lf 66527500640313) (lf 102266258800686)) (node (lf 10805813393) (lf 1728595) (lf 3326245) (lf 1597536)) (node (lf 97318524510351) (lf 12765696388745191374922) (lf 3375457) (lf 136355548954736))) (node (node (lf 11208351879) (lf 2588730) (lf 139104396091597) (lf 105563317338136)) (node (lf 30238247673863) (lf 15638077641) (lf 8255332411) (lf 105565330604086)) (node (lf 56628540137479) (lf 6241820693) (lf 3424567) (lf 737358)) (node (lf 132504104607919) (lf 12987084341976047943712) (lf 3309929) (lf 132504104607919))) (node (node (lf 13624270987) (lf 12953518240) (lf 1085497268139327664) (lf 12215091254)) (node (lf 48930482233367) (lf 7315628109) (lf 8658034753) (lf 13087752250)) (node (lf 1515687) (lf 1540279456911474710) (lf 3195205) (lf 16643981398)) (node (lf 133603213598867) (lf 57731273482279) (lf 3391859) (lf 133603213598867))) (node (node (lf 783705509597364358) (lf 696397) (lf 134156727894226) (lf 11677319203)) (node (lf 10738704532) (lf 53331750412365) (lf 3424519) (lf 12885639232)) (node (lf 129204361715851) (lf 53332287234073) (lf 3539279) (lf 2064480)) (node (lf 101167352135846) (lf 13282160193960349040712) (lf 3416479) (lf 101167352135846)))) (node (node (node (lf 106662426919046) (lf 3959840811) (lf 130307900334251) (lf 9664503824)) (node (lf 10134659219) (lf 5436416071) (lf 13872528070709319761976) (lf 11677581358)) (node (lf 12953329809) (lf 63228026200147) (lf 3162411) (lf 15436636262)) (node (lf 96768768688270) (lf 1567303803656110156) (lf 3514795) (lf 16913465464))) (node (node (lf 13356032135) (lf 4362592303) (lf 1974385) (lf 10201251864)) (node (lf 47832446984199) (lf 1663051) (lf 139104664527069) (lf 12214517814)) (node (lf 12282355879) (lf 16443416787) (lf 3244349) (lf 15704342606)) (node (lf 16174686353) (lf 106994141352965631956762658) (lf 3457387) (lf 16174686353))) (node (node (lf 2195532) (lf 1597507) (lf 1990771) (lf 1597596)) (node (lf 84628054252200188107210760) (lf 14832771277) (lf 3162371) (lf 12483035194)) (node (lf 1450121) (lf 53332287348821) (lf 3342661) (lf 15435874394)) (node (lf 133053390676114) (lf 1612345848116068390) (lf 3539315) (lf 133053390676114))) (node (node (lf 44533509398543) (lf 1679561) (lf 2007157) (lf 548899)) (node (lf 10805764239) (lf 62128917192783) (lf 3490065) (lf 128655746220096)) (node (lf 128655344099466) (lf 136354006204616) (lf 3424599) (lf 16643981413)) (node (lf 1515577) (lf 132506789404873) (lf 3441023) (lf 1515577)))) (node (node (node (lf 1543626759) (lf 3959840811) (lf 129207784521898) (lf 133050571571216)) (node (lf 14161436819) (lf 7047159881) (lf 136905574121688) (lf 11677769774)) (node (lf 352291) (lf 102158438020455122562727954) (lf 3440943) (lf 16107724912)) (node (lf 35737416622097) (lf 121510263619740) (lf 3342691) (lf 35737416622097))) (node (node (lf 84122371432583) (lf 11732417495893935570990) (lf 13577380161132188991568) (lf 126454038577176)) (node (lf 10268893319) (lf 12175328519691929477186) (lf 16980476124) (lf 126456051843126)) (node (lf 15503646887) (lf 16443482325) (lf 3350935) (lf 2064462)) (node (lf 32439284424723) (lf 133056343859394) (lf 3285391) (lf 32439284424723))) (node (node (lf 43433863536647) (lf 811075) (lf 13651140117479000129618) (lf 1278048)) (node (lf 6789122479188201341064) (lf 44535523139599) (lf 3293443) (lf 131953878499386)) (node (lf 1908873) (lf 66526963769431) (lf 3490121) (lf 16643981402)) (node (lf 11437260579666835947558) (lf 1044962122311188646) (lf 3342709) (lf 11437260579666835947558))) (node (node (lf 936836693155233928) (lf 1630279) (lf 139104933028083) (lf 737315)) (node (lf 10738647182) (lf 53331750395921) (lf 3277083) (lf 16913006656)) (node (lf 26941189349391) (lf 51133398278219) (lf 3359067) (lf 133056342933606)) (node (lf 66524816023577) (lf 136905372803273) (lf 83572547584016) (lf 66524816023577))))) (node (node (node (node (lf 1161964990027153414) (lf 16711622839) (lf 59930565173291) (lf 105562780467216)) (node (lf 1204243) (lf 56630151012359) (lf 138554908754132) (lf 16643981347)) (node (lf 53330676293649) (lf 132505178546321) (lf 3227941) (lf 737347)) (node (lf 11142112670088899641358) (lf 67626072694859) (lf 3244381) (lf 136355146301546))) (node (node (lf 4765048839) (lf 1532074) (lf 139104396091627) (lf 95667712540696)) (node (lf 1237015) (lf 15638012103) (lf 1121530463204868280) (lf 136351119769646)) (node (lf 30239724199943) (lf 6241853525) (lf 3326259) (lf 2064451)) (node (lf 11879702673) (lf 12987084341976316444752) (lf 3506535) (lf 11879702673))) (node (node (lf 13490135177) (lf 35737953509409) (lf 132507057660081) (lf 16912678936)) (node (lf 819738705199775878) (lf 7315497035) (lf 210015311839294) (lf 16912924726)) (node (lf 127005875298439) (lf 48934106488855) (lf 3522881) (lf 15704342614)) (node (lf 102816619585683) (lf 958565) (lf 3506545) (lf 102816619585683))) (node (node (lf 11745239183) (lf 598083) (lf 134706483716275) (lf 16241623154)) (node (lf 7969822190145161560200) (lf 1504246261309030414) (lf 3514795) (lf 13087801408)) (node (lf 1342130966965346338) (lf 66526963769429) (lf 3440975) (lf 16107044960)) (node (lf 101717107957911) (lf 62129454243913) (lf 3506553) (lf 101717107957911)))) (node (node (node (lf 1204363) (lf 136902151184537) (lf 13355992207901063725098) (lf 9664380944)) (node (lf 5570224147) (lf 126457260597442) (lf 13872528070710125199448) (lf 105564793733166)) (node (lf 12953329821) (lf 50033618231379) (lf 3162407) (lf 827459)) (node (lf 97318524477583) (lf 1810525) (lf 3440993) (lf 16913399920))) (node (node (lf 13355835527) (lf 2588736) (lf 131957302051020) (lf 10201096216)) (node (lf 47830433718279) (lf 15638143177) (lf 8255266907) (lf 12214362166)) (node (lf 10846928735012479320070) (lf 7852433429) (lf 3473719) (lf 786510)) (node (lf 132503030849681) (lf 1859683) (lf 3342697) (lf 132503030849681))) (node (node (lf 13624500363) (lf 12953452704) (lf 132506990543024) (lf 12483526714)) (node (lf 48932092846103) (lf 14027432139) (lf 8657969249) (lf 12482887738)) (node (lf 1368201) (lf 1540279456911376406) (lf 3227973) (lf 2064470)) (node (lf 102266796662930) (lf 1612345848116297798) (lf 3424627) (lf 102266796662930))) (node (node (lf 1187857) (lf 11953940565911115726914) (lf 134156727894194) (lf 12214255651)) (node (lf 120957017759892) (lf 62127843434573) (lf 3293449) (lf 12885688384)) (node (lf 129205167022219) (lf 66526963769369) (lf 3342675) (lf 15435874405)) (node (lf 101167352135830) (lf 13282196222757368004680) (lf 3359103) (lf 101167352135830)))) (node (node (node (lf 1105927) (lf 483379) (lf 129758144512202) (lf 126453501706256)) (node (lf 12013707411) (lf 7047028807) (lf 136905641238745) (lf 11677646894)) (node (lf 88521223381137) (lf 63228026216531) (lf 3309867) (lf 15704342595)) (node (lf 96768768655502) (lf 139103053717661) (lf 3539297) (lf 96768768655502))) (node (node (lf 7305658333200028598407) (lf 4228341815) (lf 70926084186217) (lf 10201284632)) (node (lf 10256632912558071889926) (lf 50033081294923) (lf 139104597410012) (lf 12214550582)) (node (lf 11745419399) (lf 14832836821) (lf 3277117) (lf 16107044942)) (node (lf 132504104607889) (lf 106994141370980030466244642) (lf 3506539) (lf 132504104607889))) (node (node (lf 1171471) (lf 581699) (lf 67627817787443) (lf 1278030)) (node (lf 84122774184073) (lf 15906513101) (lf 3187075) (lf 12483076154)) (node (lf 1908913) (lf 66526426882133) (lf 3162439) (lf 15704342618)) (node (lf 1089973376620322962) (lf 1612345298024710182) (lf 3178869) (lf 1089973376620322962))) (node (node (lf 82209907429036952849072136) (lf 1745097) (lf 66528306159701) (lf 1597475)) (node (lf 1319063) (lf 53331750412305) (lf 3326231) (lf 131954281152576)) (node (lf 1053944579064422538) (lf 119311240331416) (lf 3473751) (lf 2064485)) (node (lf 35737953558553) (lf 16175145191) (lf 3473791) (lf 35737953558553)))) (node (node (node (lf 2617368583) (lf 67623924949035) (lf 1941613) (lf 136349106503696)) (node (lf 86321931657363) (lf 5973286921) (lf 136905574121656) (lf 126455514972206)) (node (lf 417827) (lf 116562394103954) (lf 3457327) (lf 16241279043)) (node (lf 62126769446959) (lf 53332555800657) (lf 3359079) (lf 62126769446959))) (node (node (lf 10268778631) (lf 1581121) (lf 13577380161132188991536) (lf 128653061865496)) (node (lf 12282175639) (lf 112163810721930) (lf 139104597410012) (lf 128655075131446)) (node (lf 15503515783) (lf 14832803989) (lf 3375425) (lf 737366)) (node (lf 63225878470707) (lf 133056612294850) (lf 3375473) (lf 63225878470707))) (node (node (lf 9731956875) (lf 1630403) (lf 13651140117479000129586) (lf 1278053)) (node (lf 7969714099905612644488) (lf 44535523106831) (lf 3326211) (lf 133053390143546)) (node (lf 1044936280432230536) (lf 53332287348761) (lf 3162443) (lf 2064474)) (node (lf 11437260579666835947542) (lf 127558852591782) (lf 3252619) (lf 11437260579666835947542))) (node (node (lf 936845489248256136) (lf 47834058006599) (lf 136905641320661) (lf 786467)) (node (lf 1318945) (lf 62128917192777) (lf 3326235) (lf 639043)) (node (lf 26941189316623) (lf 67626206978131) (lf 3391835) (lf 136354877866086)) (node (lf 12953526455) (lf 16712081641) (lf 10470162448) (lf 12953526455))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 67627146567755) (lf 9664225296)) (node (lf 3422724115) (lf 98531217785703672605851654) (lf 138555110105300) (lf 2064419)) (node (lf 1297089471455625232) (lf 131955422757064) (lf 3260709) (lf 1597530)) (node (lf 11142112669538808283150) (lf 6107586635) (lf 3293533) (lf 16913350762))) (node (node (lf 79187223900077411688054791) (lf 12550815914) (lf 132507057873101) (lf 100065759117336)) (node (lf 30238247673875) (lf 13490512009) (lf 8255332459) (lf 16912859182)) (node (lf 56628540203047) (lf 7852466261) (lf 3359031) (lf 2064579)) (node (lf 16174686383) (lf 12987084341976316444704) (lf 3539303) (lf 16174686383))) (node (node (lf 900803498022609030) (lf 96718788228421268019740704) (lf 132506990739664) (lf 1277987)) (node (lf 1253401) (lf 6241787981) (lf 8658034801) (lf 105565599039546)) (node (lf 1035927981531652230) (lf 1540279456911474758) (lf 3547567) (lf 16107044950)) (node (lf 133603213631667) (lf 1892455) (lf 3539313) (lf 133603213631667))) (node (node (lf 11745222795) (lf 630851) (lf 134706483585203) (lf 16644276344)) (node (lf 6107389971) (lf 1504245711217672206) (lf 3547567) (lf 12885540928)) (node (lf 102816082649227) (lf 53332287332377) (lf 3457359) (lf 16241279072)) (node (lf 100617327796375) (lf 66527500755017) (lf 3187075) (lf 100617327796375)))) (node (node (node (lf 1597579) (lf 16711622809) (lf 13355992207350703931434) (lf 9664413712)) (node (lf 417811) (lf 109964519030918) (lf 13872528070710125199416) (lf 11677491246)) (node (lf 10805780625) (lf 63227757764691) (lf 3211559) (lf 1597541)) (node (lf 96218744414351) (lf 53332555817045) (lf 3473761) (lf 136355683172466))) (node (node (lf 11208417415) (lf 4362592315) (lf 138554371817676) (lf 13087473688)) (node (lf 47832447000599) (lf 14564270217) (lf 8255266875) (lf 13087719478)) (node (lf 10847144907794593103878) (lf 14564368595) (lf 3506487) (lf 827470)) (node (lf 12953460881) (lf 63229100089443) (lf 3391851) (lf 12953460881))) (node (node (lf 111062084075659) (lf 106115221553312) (lf 132506722107568) (lf 12886179904)) (node (lf 48932092846089) (lf 14832738507) (lf 8657969217) (lf 12482953274)) (node (lf 1908903) (lf 1540278906820018198) (lf 3260741) (lf 786522)) (node (lf 133053390700723) (lf 1612345848116297766) (lf 3473779) (lf 133053390700723))) (node (node (lf 18143082831881) (lf 1646787) (lf 134156727763122) (lf 12482723875)) (node (lf 14765260957) (lf 53331750412361) (lf 3244301) (lf 12885729344)) (node (lf 102266259726474) (lf 136903762026649) (lf 3359063) (lf 16107044965)) (node (lf 101167352037526) (lf 13282196226605860028488) (lf 3383707) (lf 101167352037526)))) (node (node (node (lf 2617319431) (lf 483371) (lf 129758144512170) (lf 128652524994576)) (node (lf 12013723795) (lf 7047094345) (lf 136905641238713) (lf 11677679662)) (node (lf 106113677893785) (lf 50033618214931) (lf 3359023) (lf 15705071722)) (node (lf 96218677297294) (lf 139103053652125) (lf 3162467) (lf 96218677297294))) (node (node (lf 1122313) (lf 4228341807) (lf 62129722695761) (lf 10201333784)) (node (lf 10268893331) (lf 58829174317131) (lf 16980541676) (lf 12214599734)) (node (lf 15503581351) (lf 16443449557) (lf 3326269) (lf 16241279054)) (node (lf 1080969475564880016) (lf 133606435250403) (lf 3244397) (lf 1080969475564880016))) (node (node (lf 43431850270727) (lf 614467) (lf 64329148555347) (lf 1278038)) (node (lf 101715094462601) (lf 15906611405) (lf 3252619) (lf 126456320278586)) (node (lf 1515657) (lf 48934106603545) (lf 3211591) (lf 16107044954)) (node (lf 1499191) (lf 127558852821190) (lf 3277173) (lf 1499191))) (node (node (lf 114910844559497) (lf 1745101) (lf 1675403390463279188) (lf 639011)) (node (lf 1319055) (lf 62127843434513) (lf 3375385) (lf 133053792796736)) (node (lf 1433647) (lf 136354006204568) (lf 3490135) (lf 128658296356966)) (node (lf 66524816023607) (lf 136904835915977) (lf 3506559) (lf 66524816023607)))) (node (node (node (lf 4764852231) (lf 12550815914) (lf 62129722712141) (lf 16912613392)) (node (lf 117108525703317) (lf 99135754527527676485877768) (lf 136905573990584) (lf 128654538260526)) (node (lf 811043) (lf 1744981) (lf 3506479) (lf 16241942642)) (node (lf 62125695688721) (lf 53332555800609) (lf 3408231) (lf 62125695688721))) (node (node (lf 10268844169) (lf 4362543153) (lf 13577380161132188794928) (lf 131951596797976)) (node (lf 100615582834823) (lf 1679437) (lf 1056891) (lf 131953610063926)) (node (lf 100617059360903) (lf 16443416725) (lf 3440961) (lf 786518)) (node (lf 63225610002451) (lf 827491) (lf 3441009) (lf 63225610002451))) (node (node (lf 96216999387275) (lf 1663171) (lf 13651140117478999998514) (lf 15436316774)) (node (lf 7969822190145161576596) (lf 43435743043599) (lf 3350935) (lf 136351925076026)) (node (lf 1400875) (lf 66526426882121) (lf 3342667) (lf 827488)) (node (lf 11437260579666835849238) (lf 127008761233574) (lf 3375481) (lf 11437260579666835849238))) (node (node (lf 936845490254913678) (lf 56630687899719) (lf 139104664576213) (lf 15435874339)) (node (lf 35736342700049) (lf 53331750363153) (lf 3293473) (lf 1597518)) (node (lf 25841409253391) (lf 6241869907) (lf 3440987) (lf 16913317990)) (node (lf 106115288719513) (lf 16175145161) (lf 95667175669776) (lf 106115288719513))))) (node (node (node (node (lf 1204359) (lf 12953526425) (lf 13355992207901063921738) (lf 13087408144)) (node (lf 188435) (lf 98531217821732469624815622) (lf 2039929) (lf 100067235512366)) (node (lf 10805813401) (lf 114912656949392) (lf 3309861) (lf 786499)) (node (lf 97318524510375) (lf 8255135827) (lf 3318163) (lf 133057014022256))) (node (node (lf 10134610055) (lf 12550815914) (lf 139104127639757) (lf 102264782405656)) (node (lf 47830433718291) (lf 14564335817) (lf 8255332443) (lf 102266795671606)) (node (lf 56628003266567) (lf 7852499029) (lf 3408183) (lf 704590)) (node (lf 106114751783057) (lf 12987084341976316379168) (lf 3211625) (lf 106114751783057))) (node (node (lf 11476787339) (lf 12953518256) (lf 132506990739632) (lf 11678220334)) (node (lf 31338296188951) (lf 7315529805) (lf 8658034785) (lf 12482797626)) (node (lf 1450151) (lf 12617969311018801217558) (lf 3178821) (lf 16241279062)) (node (lf 133602945163411) (lf 57731273482311) (lf 3359091) (lf 133602945163411))) (node (node (lf 11745222791) (lf 696387) (lf 133605898215603) (lf 2064540)) (node (lf 18925174802) (lf 1712209) (lf 3383707) (lf 12885606464)) (node (lf 129205167055019) (lf 66526963769417) (lf 3490127) (lf 16643981408)) (node (lf 828762948696850582) (lf 66528037642313) (lf 3219847) (lf 828762948696850582)))) (node (node (node (lf 1597587) (lf 1531963) (lf 130307900334283) (lf 9664462864)) (node (lf 679955) (lf 1646665) (lf 13872528070710125068344) (lf 13087653934)) (node (lf 12953329817) (lf 47834460741651) (lf 3326247) (lf 15435874371)) (node (lf 96768768688294) (lf 53332555817037) (lf 3490145) (lf 16913416306))) (node (node (lf 13355901063) (lf 4362592311) (lf 138554573168844) (lf 10201186328)) (node (lf 47832446984211) (lf 8560262142083443769480) (lf 8255135803) (lf 12214452278)) (node (lf 10847144912192639614982) (lf 14832804051) (lf 3522871) (lf 15435874382)) (node (lf 16174817457) (lf 106993846205060452603936802) (lf 3441003) (lf 16174817457))) (node (node (lf 2195472) (lf 106115221553312) (lf 1085497268139327664) (lf 1278019)) (node (lf 84628054252200188107210772) (lf 15906480331) (lf 8657838145) (lf 12482986042)) (node (lf 1515697) (lf 1777753) (lf 3293509) (lf 827482)) (node (lf 133053122240658) (lf 13208337187768711561254) (lf 3506547) (lf 133053122240658))) (node (node (lf 44532435656719) (lf 1745091) (lf 133605831098546) (lf 12885426211)) (node (lf 14765236372) (lf 62127843434569) (lf 3293453) (lf 126456722931776)) (node (lf 128654538793098) (lf 136903761928345) (lf 3408215) (lf 16241279077)) (node (lf 100617260679318) (lf 136905372803303) (lf 3408255) (lf 100617260679318)))) (node (node (node (lf 4764803079) (lf 1007675) (lf 129758144315562) (lf 131951059927056)) (node (lf 14161207443) (lf 5436416009) (lf 136905641107641) (lf 11677728814)) (node (lf 319523) (lf 63227757748243) (lf 3408175) (lf 16107044931)) (node (lf 1450033) (lf 138553297895628) (lf 3309923) (lf 1450033))) (node (node (lf 1188989885655097350) (lf 4228309039) (lf 62129454063665) (lf 10201374744)) (node (lf 100615582834835) (lf 58829979639883) (lf 16980541660) (lf 12214640694)) (node (lf 12282290311) (lf 14564368533) (lf 3309887) (lf 16643981390)) (node (lf 1466419) (lf 128658297348290) (lf 3342701) (lf 1466419))) (node (node (lf 43433863553039) (lf 680003) (lf 64329148424243) (lf 1278042)) (node (lf 119307280507017) (lf 44535523139655) (lf 3260675) (lf 128655343566906)) (node (lf 1908921) (lf 53332287348809) (lf 3375433) (lf 16241279066)) (node (lf 31339772698647) (lf 127558852821158) (lf 3309941) (lf 31339772698647))) (node (node (lf 792721505079378056) (lf 116561924391106) (lf 1675405039932047444) (lf 704547)) (node (lf 1237135) (lf 62128917192781) (lf 3522841) (lf 136352327729216)) (node (lf 26941189349415) (lf 136354006106264) (lf 3539287) (lf 131956831289446)) (node (lf 66524279136281) (lf 16712016103) (lf 3539327) (lf 66524279136281)))) (node (node (node (lf 2617434119) (lf 12550815914) (lf 1639370194860933196) (lf 10470227992)) (node (lf 116558434312338) (lf 14027399367) (lf 1121530463204868280) (lf 131953073193006)) (node (lf 19596607522) (lf 6241820755) (lf 3522863) (lf 16643981379)) (node (lf 62126769446929) (lf 53332555735073) (lf 3424615) (lf 62126769446929))) (node (node (lf 110511187435657) (lf 4362543137) (lf 13577380161131920359472) (lf 133051108442136)) (node (lf 12282159251) (lf 5436448843) (lf 1056831) (lf 133053121708086)) (node (lf 127005875364007) (lf 48934106587207) (lf 3473729) (lf 827478)) (node (lf 63225878437907) (lf 860261) (lf 3457393) (lf 63225878437907))) (node (node (lf 9731956871) (lf 1728707) (lf 13651140116928103333938) (lf 15704752234)) (node (lf 7969822186296669536392) (lf 1504246261309063238) (lf 3449251) (lf 16912957498)) (node (lf 58827831894059) (lf 48934106505241) (lf 3359055) (lf 15435874400)) (node (lf 11437260579116744491030) (lf 1908841) (lf 3424633) (lf 11437260579116744491030))) (node (node (lf 7674638256168252850312) (lf 56630687948871) (lf 139104933028053) (lf 16107044899)) (node (lf 53328528744465) (lf 62128917192721) (lf 3178789) (lf 704579)) (node (lf 11142112670088899674150) (lf 67626206978123) (lf 3473755) (lf 131957099724906)) (node (lf 136902151184567) (lf 16712016073) (lf 100065222246416) (lf 136902151184567))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e4e0ce819f0d15 0x1e4c2fe819b0c05 0x1e5617882de8f27 0x1e5e3c487670e6e) (w 0x166a3ccc2a704ed 0x178428c479b8bda 0x1d9a3cfc59f0f3b 0x14ea3d0c75f07c2)) (q (w 0x13942a147a38bda 0x177a3d2c2450a87 0x1ea629e87a78bc2 0x1eae2ef85e10b79) (w 0xed41ea47ad887e 0x14562f685148f5f 0x1ec6118822f0d0d 0x177c3d9c5e10b15))) (q (q (w 0x123c3dac3a90bbf 0x1ee61f0848a8f6f 0x139e27385eb0985 0x16223ddc5ed0bb9) (w 0x17b42f547bd8bda 0x1f0626185890f7f 0x1e6c2ee47c38752 0x153c2c385068f8b)) (q (w 0xe343e3c26b023e 0x1f2e27085a08f93 0x5240f547cd87a6 0x17723e8c1ef0f9f) (w 0x1ee426187bf8f7e 0x1eee3dd85248fa7 0x16ea3eac167043d 0x1f662f587d78bda)))) (q (q (q (w 0x47a3edc4c3087e 0x176c2da45078a0e 0x47c20f85030fbb 0x107c3ee854a8fbf) (w 0x1644278441f84d6 0x1354298822889e3 0x65226ac11f0a06 0x4940bf453182ce)) (q (w 0x1f860ae82228fbb 0x1eb43dc47e38302 0x1eb61f0819f05fe 0x87a3f2c5150b75) (w 0x71410f47e788c6 0x1fae0cd82448fd3 0x130a3f6c1c90441 0x13942fb47ef8bea))) (q (q (w 0x28c0f547f18986 0xf4c09081ee8fe7 0xbfc07f83a88feb 0x1fe611a868a8fef) (w 0x1fee25584ad0d9d 0x1ff6116822f0d4d 0x1a223ffc15f0301 0x1952400c231045a)) (q (w 0xdac3188803820e 0x201607d83a906b2 0x9141d48489087d 0x201e29d85890b76) (w 0x1482404c1c90021 0x7d40ec45218bca 0x20363eb859a9017 0xf5a407c4230889))))) (q (q (q (q (w 0x11e42364811827e 0x205621184129027 0x4240bc7010021 0x206634386ad00ca) (w 0x150440dc5910b1d 0x159240fc3a7103b 0x16442b348218b82 0x14a2411c51d0acf)) (q (w 0x17b42bc44df89be 0x42412c5890af3 0x1c9400848278e0a 0x20ae37180109053) (w 0x42416c7090021 0x17c4261482f8d92 0x1fc63f8852e9063 0x146a419c13f031d))) (q (q (w 0x17b4292483589c2 0x77441cc53b106f 0x20f6271852c9077 0x15b241fc5e10ae1) (w 0x1ab400848418bda 0x146c2e085f29087 0x147a28dc1830986 0x20fc2b144e589ca)) (q (w 0x1ac40fa87488a3f 0x4fc0f748458dce 0x1ac41ac86c0908f 0x21042c448498d6a) (w 0x21360a9849a9097 0x1d9a3d1c7a30ad9 0x213e35a86eb03ea 0x138e271858f074d)))) (q (q (q (w 0x1422428c54704d5 0xd2a26ec11f09ba 0x11e424e45098ada 0x21560a684a090a7) (w 0x215e1df848d0ee1 0x63a42cc5150b11 0x8dc345485b82ce 0x1b9411786ae90bb)) (q (w 0x21860b3841690bf 0x218e375822f0d69 0x1052432c1a9048d 0x17b42af4867876a) (w 0xb8c435c58910d3 0x15ee2f4857a90db 0xfbc3c5486f8ade 0x11e424c48718efa))) (q (q (w 0x1d141f7874090e7 0x1314265876690eb 0x21e6214844a90ef 0x21ee37584c70ded) (w 0x21ec26784c90ecd 0x4d41f983da90f7 0x1ad426386c090fb 0x22063e5857290ff)) (q (w 0x1d4a294c79d0a51 0x1e763fd86d7095e 0xf6a3fdc5e10ac5 0x4fc0ca4883827e) (w 0x1de41898750910b 0x96c13083dc910f 0x222e1f083d09113 0x42446c1650445)))))) (q (q (q (q (q (w 0x2084171488f8d1e 0x224e37e80109123 0x1dea44ac3ad0ec1 0x64244bc75f098e) (w 0x534226489982ca 0x4c40d081929137 0x17d62c885f4913b 0x21dc3b184c70f11)) (q (w 0x227e0e181ea90ef 0xaac22648a1816e 0x13842df48a3854e 0x1a4c1ac86a2914b) (w 0x22a60a7824a914f 0x172a455c1990489 0x11c03b45cb8bc2 0x171e2f685c6915b))) (q (q (w 0x10b2457c41b088d 0x22c6226844705a6 0x70c11048b382ae 0x1acc0928750916b) (w 0x22e60db821e916f 0x177424848bb82ba 0x22fe0db8220917b 0x13fc460c5e509a1)) (q (w 0x123a461c11f0006 0xdac24748c588e6 0x23262f485c8918f 0xf4c2e485e90b39) (w 0x54406c48cb88be 0x134c2688002919b 0x134e05f801089a3 0x1eec24848cf8182)))) (q (q (q (w 0x17a428b47bb83ba 0x234e04a822091a3 0x23560f981f50c81 0x1a8a46bc1af048d) (w 0x1a2a46cc6dd02be 0x123a46dc68703ea 0x7dc46348dd83ee 0x237e09283d2918f)) (q (w 0x6dc0dd82270da1 0x11c024841891c3 0x23960fa824491c7 0x12d2473c4230829) (w 0x1f5c2af48e988e2 0x16fc270853e8faf 0x16fe23884b689c3 0x602475c4230965))) (q (q (w 0x41c32c48ed80a6 0x20e641c81da91df 0x16fa2e4c8d10b91 0x17042d848f18716) (w 0x23d60a3819091e7 0x12ca47bc15f0815 0x17a42d648f98836 0x195247dc5270bd3)) (q (w 0x106c25c48fd8216 0x1f963f2818091ff 0x11122d6c8d10b59 0x17942ad48d18836) (w 0x240623f84b68ab7 0x185a481c44d0de5 0x66c482c69f0332 0x1e4c482490782ea))))) (q (q (q (q (w 0x242609081dc920b 0x167a485c1f70ded 0xccc13b490d8bc2 0x11140a9844a921f) (w 0xcd415682769223 0x245624184989227 0x123a48bc2210d89 0x88c0e5491986c2)) (q (w 0x247641b85ba9237 0x128248fc3df0941 0x5a40ca492182a6 0x2496479840a9247) (w 0x423f2c7e50879 0x6b403e49278c5a 0x23042a3492980b6 0x230a2a3c26b0006))) (q (q (w 0x53c12441b98372 0x7140f748c18496 0x24b61ef849a9257 0x12ca497c1ff0491) (w 0x10413b4931866a 0x24ce26786f88083 0xea249ac2a10519 0x16442e1493785fe)) (q (w 0x24ee0e282209273 0x88a49ec33908d1 0x55c24e493f82d6 0x12dc35249418932) (w 0x25160e2846e9287 0x1efe26187bf091d 0x17ba3e0c7c10749 0x251e26183890af6)))) (q (q (q (w 0xf6a4a4c2b30a8d 0x11a24a5c2a9053e 0xc4c358494d876a 0x6bc223494f8d66) (w 0x254e1f7844c92a3 0x25561a5884b0751 0x151e18a830b0a8d 0x65c4abc3df0899)) (q (w 0x25660fc82450922 0xe242d885c10afd 0x12422d8c2b7081a 0x1ed61f0836b0f6a) (w 0x163a47ac8f50329 0xbec21c49399272 0x4e448d495b87c6 0xa8c18d83d708de))) (q (q (w 0x25761da828d04e6 0x257e1ea814d07b9 0x11f43524961876a 0x1a3c4ae896092c7) (w 0x5ac0e5495d8016 0x2c1da895d08de 0x136208804c92cb 0x13d4068496788de)) (q (w 0x3e42b680fb0bda 0x7dc056805b0696 0x2c31180c3008a 0x25a634980350d0e) (w 0x16c4b5c10d01f1 0x25be43582de92db 0xf42fe49718752 0x121c453897105e6))))))) (q (q (q (q (q (q (w 0x25ce34d869304fe 0x76c41ec83d0ae9 0x236c0db834b0f62 0x9244b380a30d16) (w 0x1a4c343805b12da 0x544126868a91b7 0x3ec46d85fd0206 0x229c13f896912e6)) (q (w 0x259434d86970d26 0x259e0aa84870d22 0x11c4029804d08d1 0x17742b188c705ca) (w 0x15b42b885ed0bc2 0x9fc1b080ad0696 0x1a6c31186930d2e 0xc12026c68712ca))) (q (q (w 0xc1603b80790886 0x191c103809d01b1 0x25c407d81030d16 0x1a5c4b685fd05e6) (w 0xbcc18285fc813b 0x15c42f0856305be 0x28c07980f70696 0x1a5c13f88a7013a)) (q (w 0x9d44b3804d0d26 0x121c34889650d36 0x1a7c21186a4809b 0x12444b3c3e1013b) (w 0xd2c2b685ed0bba 0x1a4c13f8361015a 0x259434d862303ee 0x170c4ad49698d0e)))) (q (q (q (w 0x11342ac869f0b22 0xbb40ac8151053a 0x25b44a4830707ca 0x1a3405180af0162) (w 0xc7413a86990cd2 0xd434b869104fe 0x25b406a88da8ab3 0x40c34540d5821a)) (q (w 0x5444aa8805049a 0x3542fe82f302aa 0xd2c2b685ed0b12 0x134343841b0ab2) (w 0x1a4c13f869512d2 0x229c4b2869b0d22 0xc1206ac4870d2e 0x236e086855980b6))) (q (q (w 0xa741d4806d05c5 0x17842ab85890ac6 0xf2c2cd859f0bda 0xf942c385970766) (w 0x2c4001894909b2 0x1b6179827f015e 0x1a2c14ec2070491 0x1b44aa80fb0206)) (q (w 0x35446d85fd05e6 0x1a4c13f8697114e 0x1a34243804d12d2 0x100422886990cd2) (w 0x1a6c343831d04ea 0x13634a89650d22 0x11a423684111235 0x131404e406d88f6))))) (q (q (q (q (w 0x15c43d983a481ab 0x1a8c06a804c8aaf 0x126a026c00b00da 0x272036c15902aa) (w 0xbc421c40d58996 0x168c4b383ca8f67 0x246e0b587e891b7 0x4e44b2c3f307ad)) (q (w 0x11a423e842f12cf 0xea24b4c275076a 0xbc434f497385da 0x1a942c484230752) (w 0x25d626185eb0bda 0xe3c17680ab0a8d 0xe941d4834b068a 0x17b42e085890ae6))) (q (q (w 0xf7c1e5859b0b42 0x200434581ff0936 0x1a64334868d12ea 0x168634484af04fe) (w 0x3ec07f85590bf9 0x188c03686950b42 0x25041a7836d0d2e 0x9d423d84690756)) (q (w 0x1a4448d86930d36 0x3e2036c04d12d2 0xf2a2acc05b0222 0x165c1d9894907ca) (w 0x29c00184d90b0e 0x3e22d0c27f0156 0xb8c3118053021e 0x17b42d1855f0b42)))) (q (q (q (w 0x25c42c785890b22 0x15642fe82f30752 0x1a64334868d0146 0xbc404e45a184fe) (w 0x1a2c2d08955013b 0x100425789751002 0x1a4c348827f0d12 0x1a8c18e88a70d2a)) (q (w 0x17f22d0c4510d2e 0x14c02d82e305e6 0x15941a580a301f2 0x17cc2f085c10ae2) (w 0x51c0f649778be2 0x188c0fe824d12f3 0x3ec2ac85fd01fe 0x55403a824c8ab3))) (q (q (w 0x3fc2fe83051252 0x156405d80f70c46 0x25dc26188010d16 0x1a4413f8689095e) (w 0x1a5407d869b0d26 0x168434b8275114e 0x25a434d891b00da 0x35434b404d809a)) (q (w 0x11a2026c04d00db 0x13403ac40f12c6 0x130c2fa8574809b 0xc1613f834b01ab) (w 0x2b434a84af0d22 0xd3c1b682330c46 0x20244a0869b0d12 0x11a42368693076a)))))) (q (q (q (q (q (w 0x103e347804d08f6 0x11bc2acc411044d 0x12bc4ba45a19012 0xbb44a445f58d2a) (w 0x3e402982e305ca 0x15941a580a30162 0x17cc2f085c10ae2 0x8cc25784c30be2)) (q (w 0x229c2fa80fb0d2a 0xc7434c86690d1a 0x1a5c34882330d26 0x1684344869104fe) (w 0x1a6c34780110106 0x17bc26145a18d26 0x103c02685a08bdf 0x1064404816c881f))) (q (q (w 0x258c23645a188de 0x1b42078687038e 0x13400885a1076a 0x1422026c0750d1e) (w 0xccc4a140758bda 0x1562207c47b1282 0x7b2284c945038a 0x9222acc1370402)) (q (w 0xe2c4a141fd83fa 0xe9449c84388b43 0x1a7c2d083e105e2 0x106c352842308fa) (w 0x15462a8826a8beb 0xb7c29c892985d2 0xf9409589490a1e 0xd141e583d3062a)))) (q (q (q (w 0x17042b8859f0aca 0x17c42f983ab0bc2 0x1a344b184c308d2 0x9fc18e86990cd2) (w 0x15c60fd81ec8acb 0xea22e0c3d30242 0x17c07c409d813a 0x3ec07f85fd0be3)) (q (w 0x25a40fe862292d3 0x17b42c4809d01f6 0x11a41d585c10b36 0x1594400868b12c6) (w 0x233c2848689095e 0x4c002868f0d2a 0x1a1c348869304fe 0xe40d8807e813b))) (q (q (w 0x188c34f85fd00be 0x2b417382f105e6 0x15d42c7834b0746 0x17d446d80fb0b22) (w 0xeac4b185a104fe 0x1a44349896308d2 0x1a5c35188a7013a 0x27634d804d081e)) (q (w 0x7f6217813b12c9 0x7f2207c03107ad 0x9d41da846908fa 0x10bc036809c885f) (w 0x1ef4292404d809a 0x276220849880db 0x10be056810112a9 0x14262f587bd0745))))) (q (q (q (q (w 0x149621c880d0795 0x20222b2c5910ae9 0x1eac21c457582d6 0x1a6c34f83e10f72) (w 0x14be2a2852e8b37 0x168626181db0bee 0x1f022e0c0ad03ee 0xbc42cd45eb8202)) (q (w 0x24e41d1459b8d3e 0x14bc0ef45f58872 0x236e178843c8f7b 0x9dc4b2c4270d49) (w 0x130a026c68f009a 0xcbc4a147d98fb2 0x1a3c4b282770662 0x161c2eb404d809a))) (q (q (w 0x250e13584750a9e 0x7b24b2c3e10795 0x5242504969829e 0x25de1fb83d712eb) (w 0xfdc4bdc13907ad 0x152e2a5826a92fb 0xa324bfc5890745 0x26061ea83d70062)) (q (w 0x1a924c1c3ef0931 0x11e425a4985896a 0x262623c84b2930f 0xe8a4c5c3950c8d) (w 0x9aa4c6c34b1096 0xeac234454f8a9e 0x11a24c8c471131f 0xdfc3ca4993890a)))) (q (q (q (w 0x1f9e3f384b4932b 0x9dc352898b0971 0x112a4c5c04d0d1e 0x142426149978602) (w 0xb8443583a68a13 0xc54185894890d7 0xb7c1a283e5003e 0x157c2b683cb07a6)) (q (w 0x16242c885ed0b46 0x131c1d1898d0b1e 0x21b41d4455f84fe 0x16062c885808adb) (w 0x1a7a2c7c04d1309 0x262a2c8c69b0fa6 0xaea2c7c58f12c6 0x17b620a84130096))) (q (q (w 0x104a2cfc7fb0b3d 0xe8a3fdc3ab0562 0x9fc16f486d8716 0x261613f879492c7) (w 0x260445383df0915 0x11124c5c6a30d1e 0x15ec1c4499987de 0x26760f982449337)) (q (w 0x2821dcc2610771 0x97c18d499f8126 0xa2e12d828a8637 0xaea146c25b0519) (w 0x8ec48242bb84ba 0x24d612d8934920b 0xfa23dcc4c50f71 0xf0c23a43e9877e)))))))) (q (q (q (q (q (q (q (w 0xa1e129828688eb 0x58a15cc2550571 0xefc1f541638232 0xfb61df83ec87d7) (w 0x70223bc3c308ed 0x45c09541c18236 0x10861e084208257 0x58218cc2570631)) (q (w 0x45c09741618232 0x4b608b812c825f 0xec2142c2530509 0x4741d743b1823a) (w 0xece08e83b2875f 0x248a463c4c7118d 0x2f42ac492380ca 0x1fde26587f68ab3))) (q (q (w 0x24da405c22f1015 0x13243d649378996 0x268608c88c28f5b 0x151a4a4c2551291) (w 0x132c2fa454784ae 0x1ed626387b48beb 0x201a217c35b085d 0xd642af48078992)) (q (w 0x136626c80028abf 0xa26dc4db0005 0x13a4012400389ae 0x135e27f811e804b) (w 0x47a274c501023d 0x141408f44ff8a06 0x8e629b8238823f 0x9aa280c54904d5)))) (q (q (q (w 0x17dc261426b8a9a 0x130e2f984c28a07 0x13da012c5e10049 0x17942ca44f78a8a) (w 0x14de2f285528a0b 0x1442285c5e50a15 0x179c27445118bca 0x14062f3850089d3)) (q (w 0x152a27fc5db09fd 0x16e400145458bb6 0x47e2dc811e8007 0x13aa135c5b904d5) (w 0x161c27744eb8b0e 0x13f62c384fc89df 0x13622a4c5870b09 0x161c2a744d98b0e))) (q (q (w 0x13ce29c84f28a97 0x143a27dc53909f5 0x14e4291450f8a72 0x14d629c85348a47) (w 0xec226dc53909b5 0x9641d743b184b2 0xece12c83b2875f 0xeba1d8c3bd0761)) (q (w 0xef41d943af877a 0x14e613083b68767 0x422a6c2610021 0x1c34008454f8ce6) (w 0x161638880108aa7 0x422c3c71d0021 0x194400845958e32 0x176e39080108b73))))) (q (q (q (q (w 0x422f0c7150021 0x131c40245e58c0e 0x17ce44083ca8bcf 0x17de1ae83530a95) (w 0x1582328c2b712c5 0x26423546738af6 0x1f1a386c4690636 0x139c29d480587ca)) (q (w 0x1f663ec843c92c7 0x76a4d1c47d096d 0x147c17249a58a5e 0x24f6197893c934f) (w 0xcc6235833108dd 0x144c26880e502c1 0x9ec164854b10a2 0x101c20683890502))) (q (q (w 0x2084479858105be 0x1a3434c84c30fde 0x26a615b84ab0cd2 0x9124d5c309131d) (w 0x1ea424849ad92c6 0x11140cb83df048a 0x11e425b47a98896 0x71c05f81ea935f)) (q (w 0x26ce2f484069363 0xa0e02a828305c5 0xd32339c6730711 0x15824dac2790146) (w 0x2fc44749b39366 0x257c34d49b78182 0x26ee05683489373 0x25223f9c1b70fe5)))) (q (q (q (w 0x11c422c49bd84f6 0x16a24e0c3ab137f 0x16fc24745a98a96 0x271642089c38bba) (w 0x13a44e3c5a707d1 0x101c47985729393 0xadc13f83ad068a 0x26e24e5c313094e)) (q (w 0x25224dcc27904fe 0x11c424e49cd814e 0x914270843e939f 0x27461c584b689c3) (w 0x1424347827708fa 0x274e34f82f10d42 0x26a43ca82810a8d 0xbc43348699056e))) (q (q (w 0x262a4d4c7ef0ace 0xec44d4869d076a 0xf9c1c6854b0b2e 0x1e9c40d848b0746) (w 0x1a6434988310fde 0xbc435086a30d1a 0x1a724eac3c50d22 0x27542c849d78b1e)) (q (w 0x274c15e869f0d46 0xe8a2c8c6910d2a 0xbc43f7881b13a2 0x164423889d38d3e) (w 0xe2c25c45918d22 0x11124ecc42913ab 0x27641d189db85ce 0x27663f7881b0852)))))) (q (q (q (q (q (w 0x169c1db83c507d1 0xba4184850108d2 0x27441d18389052a 0x276413b831d08fa) (w 0x15ec40d848b07be 0x20c42f787ef0f4e 0x1a64347869d056e 0x1a8434a86910d1a)) (q (w 0x1a84351858f0862 0x2776210840693b3 0x11a42a283ab0b6a 0xc2418582ed05d2) (w 0x206c47883890746 0x17bc3f7857b0bd2 0x1a943468699056e 0x275c4efc4710862))) (q (q (w 0x1a54348869313b2 0x9da4ecc6a10d4a 0x10a425a49a39346 0x104c16684b893c3) (w 0x1a944ec859093c7 0x104c16589108b23 0x13434785ed13b3 0x164425589d693cb)) (q (w 0x136a2c8c6a10d2a 0x279e2a889d7810e 0x9ec140838f071a 0x206c1a283490746) (w 0xbc441887ef107e 0x19a434686990d3e 0x1a4c18984a70d22 0xa041c789e693d3)))) (q (q (q (w 0xd141a4838904f6 0x20c42f7883f0af6 0x9dc34e831d056e 0x1a6434784290846) (w 0xc4c4ea86690d1a 0xc7634b8691094e 0xe8a4f3c2b7128d 0x206c1a2838905ae)) (q (w 0x17bc3f7883f0af6 0x27a418e82d79062 0x1a4434b86930626 0x74143431d894e) (w 0xa1e21184b8803b 0x122a284c2f10a11 0x1e9c1d6845507d2 0x169c2da89dd1062))) (q (q (w 0x279c18885010a8a 0x129c2f785e9056e 0xfa647484588623 0x101a18ec31d0d49) (w 0x108c34e82b7075a 0xc4c16b44558836 0x1a5c18e85908b4f 0xe5413b431d8d2a)) (q (w 0x129c22a45918726 0x1a5c453831c88ab 0x16d625387ee863b 0x25c22dbc4dd0b6d) (w 0x9d41b849dd856e 0xf7c474848a93d3 0x1e9c1d182e7088a 0x1a942da88311036))))) (q (q (q (q (w 0xccc49849eb894e 0x17a44c784069263 0x263e15b84ab0bde 0x268a4f6c333096d) (w 0x155400e49a38852 0xe6c28082e105be 0xba4188401d86ce 0x1422188c3a305da)) (q (w 0xe3c3e449ef914e 0xc7414789ef0f93 0xc76334868d0d32 0x27ae352842313d5) (w 0x1a724f8c3df11a1 0x206c45389eb0622 0x1a8c34686990b6a 0x72188c31d0d3e))) (q (q (w 0x108c22a869d056e 0xe341c7868d0d32 0x1a9200ec3590d4a 0x159c2f4801d13aa) (w 0xc4435185b50bde 0x275a00ec31d0d3e 0x9ec2a886690d1a 0xc4c1a483450502)) (q (w 0x1a642da85650d26 0xc441c6838f0d1a 0x9c42f6401d803a 0xa8c14f84448623) (w 0x112c1548446863b 0x275e1da899288ab 0xd2c1e9801f09a1 0x152c42885970766)))) (q (q (q (w 0x243440d83a305d2 0xc5441887ef107e 0x27ae13f82d70616 0xa3c4eb89f38d36) (w 0x1004211804d04e6 0x1a84334868d0d32 0xc244f7869f003a 0x136453869305ae)) (q (w 0xa041a5801905c9 0xbb4174854713af 0x20fc2b3881b0746 0x1a7415b88310fde) (w 0xb5c3348699009a 0x1a6a026c8a70d26 0xa3c2f689eb076a 0x1a3c200858f04e2))) (q (q (w 0x1a84334868d0d32 0x21444eb84d093d7 0x206c1d182ed05d2 0x20c43f7883f0ace) (w 0x1344f5869d056e 0x1a4c16b83150616 0x74334868d0d32 0x1ebc34e404d914e)) (q (w 0x27ae1da841285af 0x122a4f7c38b01d9 0xde43ca49f588ea 0x26a416b49f7868a) (w 0x165c350869b0762 0x9fc34686990a96 0x9ac2ea89f507be 0x159c4fb827904f6))))))) (q (q (q (q (q (q (w 0x20c43f7883f0f4e 0xe341c7868d0d32 0xa3c4ef898a84d7 0xeac1d885970a96) (w 0x108c34e82b7080e 0xe3c34686990836 0x1a6c35086a5071a 0x229c349826b0d3e)) (q (w 0x1e9c351801d009a 0x12e42f785e91062 0x7602686a50716 0x20c441f837d0689) (w 0x134349801d04fe 0x4e40f6401d914e 0x9ae0858248809b 0xb0616282c105bd))) (q (q (w 0xb5e171801909b5 0x15162a285830721 0x22c18c82d70ad5 0xb7a045c3450696) (w 0xb2420f43198572 0x107e1f082c98872 0x1a522b5c2870d3d 0x13742d5401d803a)) (q (w 0x16ae1ef87ae8b07 0xa8e1ee82a307ad 0x1a6a2b5c2f10ad5 0xdfc1d1498b8abe) (w 0x20fc410858b05be 0x262a4d4c3450ae6 0x17b44ea83ab076a 0x19a434686990d1e)))) (q (q (q (w 0x15d44ae498b8d2a 0xa8c0e4813b111e 0x163c34783b508de 0xf844c8852492bb) (w 0x257434d859b04fe 0x262c20d84230d3e 0x14962c782710ad6 0x23ac230831113c9)) (q (w 0x26e2188c68f0846 0x26a413f869b076a 0xc24188869f05e2 0x229c34986a30a4a) (w 0x129c35084af0d12 0x1a54255869d0d4a 0xb342f64311803a 0x12d2230c3b513d6))) (q (q (w 0x9c42f6822108c6 0x1a3c211858f0a4b 0x1a6c14483d48ad7 0xf7c1f085750822) (w 0x106c2fa82230442 0x1a7c178858f0a4a 0x1a74188838b0ad6 0x12ac34486a10d4a)) (q (w 0x229c34a84af094e 0x7600e86a30d1e 0x203a144c50b0255 0x76a188c2a70556) (w 0x9fc1a2452583ee 0x166e18483448ad7 0x139a2fac2811291 0xfc41dc48a78952))))) (q (q (q (q (w 0x17b6211880f0bda 0x7a200ec01d0d2d 0x16fc3df495d838a 0x16ae2d5843e9317) (w 0x21424c8c4dd0bb1 0x1fba2adc3190ab6 0x16a41f544e389c6 0x1f5e3eb843c9373)) (q (w 0x7ba0ffc1ff048d 0x277e060814303a2 0x7c44f2c34f0939 0xf54150898093f3) (w 0xdbc1b6827693f7 0x27fe105824c93fb 0x1e6619982d10f31 0xf7c500c20d0941))) (q (q (w 0xd5c31182c91407 0xe9c1d4832306b6 0x1282191c68d0d32 0xc7c2a8420b8416) (w 0x281e2088222940b 0x116226dc4db0ab9 0x7ba504c8310b96 0xb5c1a64a0b8386)) (q (w 0x252434f828105e2 0x117c238808d1306 0x19a41e283af08b2 0x165c2a88313094e) (w 0x1a3434c82b30a96 0x111c0a784a0941b 0x284621183ef141f 0x165c24c83af137d)))) (q (q (q (w 0x9ec164854b07be 0xe34191839d13ee 0x129c3468699071e 0xbc418983c50802) (w 0x2832164ca110d3e 0x169c1c4835706a2 0x15942c085cb0592 0x20c42c485bb0ace)) (q (w 0x7418984e70fde 0x10043508695094e 0x12e2164c6a50d2e 0xb243494323884e) (w 0x26fe10184a08593 0xfec5074a0d87ee 0x256c3e34a0f8846 0x19a434686990836))) (q (q (w 0x382508ca0f0d3e 0x284425c4a13807a 0x1a5c1c5838f071a 0x139c2dd86a5003a) (w 0x1a6c3508695094e 0xf7c4074a118592 0xbc41e8869f142b 0x252416b801f05ce)) (q (w 0xd4404382b30aa2 0x169c1c4834d06ae 0x1a3434c831304fe 0x16042b285670cd2) (w 0x129c418890d0fde 0x284434986a10d2a 0x1a5c35282c90d36 0x284605686868593)))))) (q (q (q (q (q (w 0x106c4ea4a178c46 0x1a6c1d684071433 0x129c2f785e912ee 0xadc34783bb0d42) (w 0x1a9434a82c90d3a 0xc4c3494a1b803a 0x1a7435084a713ce 0xb2650d86950592)) (q (w 0x23e250dc0fb01d9 0xbc428484390716 0xfbc273869f0b76 0x1a5425383df0926) (w 0x1a94164834f0d42 0x203c34f48f9803a 0x24d250ec2e705e2 0xf6c0f68a1f805e))) (q (q (w 0x23e416482030272 0xeec4fd4a21803a 0x289605180f89447 0xd2407d8a2780a6) (w 0x159c2b283a905c2 0x28a627387ef0b12 0x2522143c38b050d 0xa0413d8a2b815e)) (q (w 0x159c2b289f70692 0xa1c34f87ef1452 0x1a4c18985a7071a 0x129c3348699143a) (w 0xb241a786a10d2a 0x288434388f90d4a 0xb2434788f91446 0xc4c2b542878d2e)))) (q (q (q (w 0x1fbc2b286930b4f 0xd3c143869b094e 0xa1e16486a10d2a 0x35625380d50b4d) (w 0xb263d782a10b1d 0x163a47cc2e70895 0x109c25a4a218556 0x28a640e83a89447)) (q (w 0x27ca516c2050939 0x10042c782c9051e 0x1144334868d0d32 0x1a661a78697050e) (w 0xedc13f859b08d1 0x15944fb43b78d36 0x1a5c3f786990ace 0xb2434d827f069e))) (q (q (w 0x166e34982871442 0xdbc31181c51421 0x2634184858f08da 0x12bc4d4868906f6) (w 0x23ac34f458f869e 0x163c34c859b0716 0xb2450e869b04fe 0x7423c86971442)) (q (w 0x1a5434982870d4a 0x1a5c1f789d28593 0x1a9400e8479069e 0xb2434e84ab050e) (w 0x1a7c468898e8b1f 0xe8c284830905ce 0x11e41a7869713ce 0x162414386a5003a))))) (q (q (q (q (w 0xb2434e84ab09ce 0x7423c89d10b1e 0x1a4c1db82870d4a 0x1a3c25587ef0aca) (w 0x1a9400e8479069e 0x1a54164869d050e 0xc3c26d82b88593 0x22c1a2801904d2)) (q (w 0x21a4420879505c6 0xbc41d1898d0b12 0xede23c89408573 0x7435282870592) (w 0xa1e1d5870c803b 0x1682164c08709b1 0x109413b44db815e 0x166e3cc84b68b1f))) (q (q (w 0x1a6613b83931201 0x26ea468c47f04ed 0x240413b498f86b6 0x26a609488c29203) (w 0xa124ddc9390879 0x861a483450042 0x108c188893106e1 0x177e2ef83a4850b)) (q (w 0xe62280c5010aa9 0xbdc3e3455584e6 0x27ce087824893a7 0xe8a487c2cd121d) (w 0xcbc4c449f785ce 0x284604684d09313 0x108c188893104ed 0x1e963d285928623)))) (q (q (q (w 0x27a2498c14f0899 0xfcc4a849e984e2 0x28860e48226943b 0x139a517c2790695) (w 0x152c2eb4a31894e 0x28d621189869467 0x28de21c89390751 0x173a51cc3590751)) (q (w 0x11c422e4a3b8aca 0xfdc5004a3d93a2 0x28fe17387c29403 0x912520c2750855) (w 0x14ec1d48491086e 0x20c4273881b0f4e 0x24e421f44378fde 0xd2249cc2ff126e))) (q (q (w 0xc4c1a24a438626 0x291e4048220948b 0x12ea524c0ad03b9 0x292e21484450926) (w 0x1a42290c5210381 0x6bc226401d803a 0x12dc21488d0949b 0x293e34783f90972)) (q (w 0x2932528c209048d 0x1a8c267868b07f6 0x2936265869f098e 0xb4425a833904ed) (w 0x1a3c1548441149e 0x25442218a50949f 0x133c3458a4d149e 0x132c34f84c70d46))))))))) (q (q (q (q (q (q (q (q (w 0x1262221c6970d4a 0x19424a8c4b30f32 0x16ca339c2b70ce6 0x8242504a4d8ace) (w 0x76221801c949f 0x24da221c3350905 0x1a4a4ddc2ff1376 0x25c0084a5386b6)) (q (w 0x14440b14a55805a 0x12ac35d4a5789ae 0x296e14088c294b3 0x106252ec1f90d81) (w 0x5ac1134a5f876a 0x21e6180887894c3 0x11a2531c1670445 0x64a532c335065a))) (q (q (w 0xed4532406180c2 0x29a60b8819494cf 0x64a535c171031d 0x4d41eb4a6d8356) (w 0x29c642088bc94df 0x20961d288250711 0x269e13f89a70b4d 0xaea4c8c99108e9)) (q (w 0x29ce20c8415059e 0xdd61ba827306ed 0x9321bbca3313e9 0x1f141e84a33840e) (w 0xaac13b4a758922 0x29de1da8a6713f6 0x63a53cc1110499 0x21bc1c44a7b826a)))) (q (q (q (w 0x29f62eb847490df 0x116a4d2c0a31349 0x23fc21e4a7f8376 0xf7c09087ba91ff) (w 0x1da23ddc3d507ba 0x20ec1224a81896e 0x2a0e04a80109077 0x194a542c1cb08dd)) (q (w 0x4fc0f64a878216 0x20ee0f9883a9513 0x5fa545c1010c65 0x57c3b04a8d82be) (w 0x2a4604d80dc951f 0x1032547ca8f0da1 0x5b420c4a938756 0x2a5e15583da952b))) (q (q (w 0x230a54cc1250b09 0xb541cc4a9b824e 0x2a7e25b84b5153b 0x20ea550c1bb08b9) (w 0x232422e4aa38336 0x2a9e272817e954b 0x1972554c1bb03b1 0x66c4ce4aab8216)) (q (w 0x10342f4859c933b 0x11c1114aad87a6 0xa401583dc955f 0x30405f88169563) (w 0x1400580c29567 0x23b60ae88ec956b 0x7b40f480c11505 0x2ae6092875e956f))))) (q (q (q (q (w 0x209a4abc2e712ad 0x163a55dc0b50172 0xfe4222458f9146 0x2afe23c870c957b) (w 0x2b0623c894114ca 0xb3e20a82cf0831 0xb8a561ca650e19 0xbc43044ac584fe)) (q (w 0x2b2617a843e958f 0x21763d8885d0d51 0x28de26582f1146d 0x126a55ccab90d69) (w 0x2b0c4a04acb829e 0x14146895e9587 0x66c37c4acd8576 0x2b4617882e0959f))) (q (q (w 0x10ec178819b0dc9 0x132c3d944398872 0x106c3eb87948f67 0x132c20c84150562) (w 0x136428947d785e2 0x69c37a451382c2 0x206c2e74ad38c32 0x2b5e19c848095ab)) (q (w 0x20aa56cc4b9096a 0x1baa56dc06500ce 0x193256ec6e706b2 0x177c2474adf820e) (w 0xbcc15b886a8bbf 0x1fe4362486b897e 0x7bc0e383ba8ff3 0x1aa43458adb07ba)))) (q (q (q (w 0x2b863718233046a 0xf72571c2a30519 0x9fc3734ae5876a 0xed41eb4ae78dde) (w 0x2bae0a7819295d3 0x2bb6373827f0dc9 0x63a577c14915d5 0x1b12578c14f0292)) (q (w 0x1aa41198af394c6 0x217257ac2070402 0x2bd61038af50402 0x3e257bc27907b9) (w 0x21ac42f4af980a6 0x81c56f4afb80a6 0x88404d81ce95fb 0x2bfe1c5864d01d6))) (q (q (w 0x1b9c2b083131335 0x180c15b82f305c2 0x1304029806310be 0x2bbc3758aff10ba) (w 0x2bd437886f515fa 0x1aa411986c510ba 0x291a4cdc2070402 0x2174371806700ca)) (q (w 0x2bd635482330d8a 0x2bba197c32f0635 0x2174374899b15ea 0x192a4cdc2070402) (w 0x40c4354aef820e 0x14c03186bb0bfe 0x5240c7819302ce 0x8b435387b1029e)))))) (q (q (q (q (q (w 0x266c11786b30d5e 0x192408380ec8f63 0x8bc10087b10716 0x8bc10086b51336) (w 0xbfc39947b19336 0x2b1c1d4499b85e6 0x18ca563c4bf126e 0x1fe257ec75906d6)) (q (w 0xbcc2b647f99002 0x13e4073456d897e 0x1f2c1e840038006 0x2bfe085864a89f3) (w 0x1ff436282330d51 0x2c0613c856c8ffb 0x111a581c10b0c91 0xadc16f4b058846))) (q (q (w 0x2c2615b82e0960f 0x19c03180650bc9 0x1bc411786ba9617 0x1be411786c2961b) (w 0x2c461d68aac961f 0x19c56d822f1031 0x8dc361481982ea 0x73c1104b138d4a)) (q (w 0x1a5411b86b2962b 0x1a5c11b86b4962f 0x2c6e08586669633 0x1ae22abc5571485) (w 0x9fc35c4b1d875a 0x2c86454885c963f 0x2c86590824910b9 0x2c8e2fe82370bfd)))) (q (q (q (w 0x3e2592c2b30a8d 0x2ca60338b278172 0x18a2595c2d50855 0xb405c81930342) (w 0x2c84033822f01f2 0x2cb45938624965b 0x2c82596cb2100ce 0x2d407c4b2f911a)) (q (w 0x2cc459785b89663 0x2c8403285b89667 0x89c04988cc966b 0x9343264b378312) (w 0x2ccc59a80b5166e 0x8bc30f8b210f62 0x3e2596cb2d0c92 0x68412548d391a6))) (q (q (w 0x8bc3148b339642 0x2bd437a4b358c4a 0x1ba437782b7134e 0x269e42f80530dce) (w 0x1ae4081827f0ad9 0x269c11785ff0d62 0x63c1ed8167161a 0x218c42f814b02b2)) (q (w 0x2cdc1a78935049a 0x2d404d80d901ba 0x2cb40298b350f62 0x217e590806300ce) (w 0x2c8442f82491031 0x88a42fcb350f62 0x8bc37149a78312 0x2e442180110492))))) (q (q (q (q (w 0x217c59880f9165e 0x255242fcb350f62 0xf6c07f86ef15da 0x6940a986031336) (w 0x21ba596c35b0346 0x2cb4373486f8626 0xf6c58f8954965b 0x6940a985ff1336)) (q (w 0x1ac4357835b0346 0x64c596822f0202 0x28c061802f005a 0x12fc40c80f910c6) (w 0x2c7e42f80c51642 0x2c7a4d3c9a70495 0x59c5394b1f9666 0x1bbc11786b8965b))) (q (q (w 0x1924117864c965f 0x2cde0b384189667 0x2ce6359822f0dd1 0x2cee2ff822f0c05) (w 0x2c7a4c6c35b1319 0x3ac59948d391a6 0x298c5868afb0716 0x24c4318b3901fe)) (q (w 0x2c7c42f8b3b0442 0x217e59088d300c6 0x217c46989a71641 0x234e0b38af090bf) (w 0x12da4d3c2090499 0x18257dc4b51656 0xb40c94b1f8266 0x2cce5418b2b804e)))) (q (q (q (w 0xe6259ec1ed03d2 0x2cfe19c859105a2 0xda5a0c14d0935 0x141a00ac29b002a) (w 0x56039801509d6 0xe9a5a1c275060d 0x11c0b84b4585e2 0x5245788b478326)) (q (w 0xf8421d4b49829e 0xee25a6c19b1697 0x147c16f4b4f88c6 0x5c01b451f868a) (w 0x1cc1d482e30536 0x2cfc25c401785e6 0xfbc2234037896a 0x2cfe18182768537))) (q (q (w 0xf5a5a8c15f0811 0x208c0c14b5387ee 0x1da426387909047 0x24ce499876896ab) (w 0x40426781f31359 0xeb43e684c296af 0xd8431347cd894a 0xd6c3584b598dba)) (q (w 0x8cc31282330d6a 0x249c1b085da96b7 0xd641b0863496bb 0x19041ad876696bf) (w 0xdac3184b5f96be 0x2d865af87490e7a 0x1baa497cb5b125e 0x2d8e31486e706b6))))))) (q (q (q (q (q (q (w 0x742497c22d125e 0x2d8a5b2c4650132 0xd6c3934b63845a 0xd6c3b24b678c5e) (w 0x3d444e4b698c7e 0x24be5b1892f16b6 0x7425adc047031d 0x2d8e0f681e9012a)) (q (w 0x24bc3118a530d2d 0x27cc3fc492f846a 0x4c40f64b6b8f62 0x1ff45b7c0bb16db) (w 0x83c5b589f30f62 0x64a497c92f0f62 0xcd42c74b5b96b6 0x163e25088b10936))) (q (q (w 0xc4c5218a3b08bd 0x54c0a6819296d7 0x2dce1fd88b096e3 0x2dd6266819f0fb1) (w 0x226244fc0bf113d 0x61c111489980ca 0x9fc4aa4b77848e 0xd3c2508b6096f3)) (q (w 0x2df609a853896f7 0x210a5bbc14916ed 0x3c371822f0262 0x2c4615b8b1096ff) (w 0x1ac435786bf04fe 0x2c443724b818982 0x2e041178aed0dea 0x2cbc0ae8167161a)))) (q (q (q (w 0x20240a381350322 0x2c4659c81210982 0x882556c4c11559 0x2dfc008889f1622) (w 0x2c460a4888d16ee 0x88411181651505 0x94c13d89b896ef 0xe2c47f49b9877e)) (q (w 0x139c28485bb11ff 0x2e44214b7f85e2 0x9d41b94b81816a 0x9841dd4b8384e2) (w 0x295612f8a548777 0x2e02487c25d121d 0x114c53e4b818176 0x206640c885c88a7))) (q (q (w 0x2d425a2c4cb1689 0x13145a64b51895a 0x277e00389de969b 0x267208cc1190a25) (w 0x9fc4dc4513845e 0x1f4e26287d2933b 0x279a284c4cb0a11 0x9b42f649b98956)) (q (w 0x26ee26589ba8bdb 0x10e2339c4ab0ce5 0x8bc41d44398996 0x279e08b8a9a9077) (w 0x2d5a402c3bf1009 0x8c45514a9b845e 0x17ae26785ea9547 0x27123d4c4c90f51))))) (q (q (q (q (w 0x13244ac49c58992 0x105402582ba92b3 0x132c4ad4b578826 0x10be267842e92b7) (w 0x17b2289c4cd0a25 0x133455145ed84e2 0x107e262841e9547 0xb8a5bfc4cb16fd)) (q (w 0x2e1613f82f300ae 0x2e1e198848508d5 0x1ff25c4c1a70495 0x83c11a86870342) (w 0x83c3fe824b0466 0x2e2e14082e28d0f 0xa325c6c4230d79 0x103e3d783b5081e))) (q (q (w 0x1a1a5c7c3ad0799 0x8cc10787fd1606 0x1a1e40d83a48467 0x92c5c8c10b0c8d) (w 0x29aa5cac2351727 0x108c44e813100ca 0x1ce4179861c913b 0x17ec179865294d7)) (q (w 0x22745358768972f 0x83c088844b172a 0x227612582e70466 0x20aa5cacb47031d) (w 0x1ea5ccc00d001e 0xbcc30180630296 0x8b45ca86e50dd6 0x83c44e87f905ce)))) (q (q (q (w 0x2e6e13f83d080f7 0xb9c22584230df1 0x1ee116889d00f6 0x64409e81691055) (w 0x1be244ecadb0326 0x4840c94b9d960a 0x55c5ce4b9f80a6 0x2c007822d156e)) (q (w 0xb2c15d4b9d8466 0x1fe40988b9c9743 0x64a5cec233041e 0x83c3fc8ba38262) (w 0x4845ca4ba58466 0x2e7437883ad07a6 0x14c1718563121a 0x2e94372827f00f6))) (q (q (w 0x2e9e116820f0ff2 0x2e9c37a81c708dd 0x158c41f83450612 0x1bbc29c827f05c6) (w 0x2e7403d8233125e 0x8b45d286e500a6 0x71c1dd82a2974f 0x4fc57081ef051a)) (q (w 0x1fe41168ba5174e 0x8cc05f8007041e 0x2b8611686e7173a 0x3ec37589dd0dd1) (w 0x8b449784bf01f2 0x208432886e893bb 0x2774051834b0ae6 0x1bc403d892f04fe)))))) (q (q (q (q (q (w 0x1b9c09f86ef113a 0x2b8456d82330326 0x1b94116820f0ff2 0x7ec123407b845a) (w 0x1df203dc07b0466 0xe8a44ec73904fe 0x2e8a4eec34506f2 0x7ba570c9b115b6)) (q (w 0x2b6c0f7c0bf038e 0x2b825d3c193173b 0x7fc10787f90406 0x1ba2570c22d0466) (w 0xb8c2b1883f0b4e 0x2d8a5d4c6e704fe 0x8cc1078ae10406 0x8b44978ba89757))) (q (q (w 0x14c09f86ef1753 0x1b94031860305ea 0x1fe437986f50466 0x1ec5d5822d041e) (w 0x83c3fc8ba315c2 0x7fe11981ff0466 0xea4563899b0c2d 0x2d040f64ae1897e)) (q (w 0xf442cf82e29757 0x4fc37783e104fe 0x1fe4119822d0242 0x2c0444143d1841e) (w 0x18a437780ff02ae 0x2cf437a87b11752 0x1b9c37583d1174e 0x7fc37b8233125e)))) (q (q (q (w 0x2b6c007806500a6 0x2e94031860305ea 0x1bcc10787f90dca 0x15c41e8c07b045a) (w 0x9c26945718466 0x22240c98b5b0ae2 0x3c412744d38466 0x9fc39e40f183da)) (q (w 0x183c39582f505c6 0x24bc12580fb158e 0x21a440d83d100a6 0xf8424885dd0bc6) (w 0x93e0f8892f097e 0xf441278aab0495 0x16243fb8766849f 0xbd413f82e310d2))) (q (q (w 0x1cdc3bd87490c36 0x7fc497824f0c82 0x15b2127c7b100a6 0x9fc125876301f6) (w 0x185c39987450eee 0x1ec4978063049e 0x64c02984d307a2 0x64c1e8823301e2)) (q (w 0x92c085866081e3 0xd2a127c07b07a2 0x12fc13f83e114e2 0x15c612583d089a7) (w 0xbc42cfc4bf16f1 0x2aae03280f894e3 0x2b1e30782f50e55 0x2c062b883d10222))))) (q (q (q (q (w 0x42c58082ff0bf5 0x19842b883d10222 0x15c41e8810b00f6 0x2c0649e870c80f7) (w 0x1e6c445827f0ca9 0x194c32c83a90b12 0x1ec12786650cba 0x7fc49784bf0216)) (q (w 0x3c409f812107a2 0x1ee2b880fb0466 0x8d403d8b9307a1 0x104c025816c80f7) (w 0xfaa0ffc41501e3 0x7ec124424f8b06 0xfae19e809e87a3 0x8b434583d10465))) (q (q (w 0x8b43458b91046a 0x4f40084235846a 0x42432643d1956e 0x160e11686e48ae3) (w 0x8d403d81a70c11 0xbfe17f82f10b06 0x69c3754b79958e 0x8d403d822d16f2)) (q (w 0x2b8c1ee42ff85fe 0x2de60a7807a95c7 0x28c37c84791755 0xc4c41f86f50696) (w 0x9fc328851f0ac6 0xbfc119822d125e 0x11e44264b91856e 0x2adc0608b98909b)))) (q (q (q (w 0x2e4e0c3816903da 0x1be43eb884d0771 0x1bc45c9827f032e 0x8d41e286e71722) (w 0x1bac116823300f6 0x160e11686e90b06 0x54c41f8a2f1105 0x2b8c1d5840d0b5e)) (q (w 0x1ec49784c1056e 0x1b9c11a8233027e 0x1b940ae822d0de2 0x3040328923110a) (w 0x22245448ab70146 0x1ba42c186ef027e 0x1bdc11a8233045a 0x205a2c1cb79045a))) (q (q (w 0x290c39e45af8012 0x28be3b287d78e9a 0x8d403d81a10b05 0x1ec0d082348b07) (w 0x1e6c576888a96f3 0x4841f0843f0b76 0x12fc54481ed0dde 0x1ec0cb8233045a)) (q (w 0x160c5bc82ff046a 0x1baa445c07b029e 0xd2c42085890fee 0x54c301888304f2) (w 0x28c03d892f0346 0x222c37380bb0c52 0x8ce11682350466 0x10fc13f80750b75)))))))) (q (q (q (q (q (q (q (w 0x8cc37783e10dca 0x1ec0cb892f097e 0x1b9c2c180a305fe 0x1ec0d0822d1116) (w 0xeec5714075846a 0x1d40d286f28467 0x1d6116807b046a 0x1432116c2b70819)) (q (w 0x1baa17fc12b09d2 0x68403a450d85e6 0x111a03ac07b046a 0xc4c22c407b8822) (w 0x160e0a3895c846b 0x7b2445c1ab0321 0xb40f5492f805e 0x872576c1c512ba))) (q (q (w 0x2904240421d8386 0x7b2520cafb15b2 0x1282013c029004e 0x1172014c2a9054e) (w 0x7142414a3b9476 0x259401182fe8907 0x4fc0f44023879a 0x2de609c8ae285ff)) (q (w 0x1282045c27f0115 0x76a5c8c49b0886 0x3044934b938376 0x8045b64b99817e) (w 0x1134214830696db 0x1d43444ba5888e 0x17240bf4689803a 0x11e424d45c988b6)))) (q (q (q (w 0x2ea62d483ec974f 0x2eae39582b70e99 0x2eb603a82370d4d 0x4945a888fb03b1) (w 0x23ee0dd8237075a 0x16a25d7c20911ad 0xa4c1f682c30642 0xf4c206845f08b6)) (q (w 0xeb40af88fb079a 0x14ac47987cb094a 0x6ec0ec85271192 0x138a149c237024a) (w 0x131c3e143ed898e 0x16a603a8aa88a4f 0x140a42cc8590301 0x4943bd48fb954e))) (q (q (w 0x4441254aa98d82 0x2ece09b81ec9763 0x28ba527c3f7149d 0xc4c5504bb58aca) (w 0x12341e485a89543 0x139c28185dd0a5e 0x148c2ec43c980ea 0x279623889e48a47)) (q (w 0x1e4e48387930de5 0x241e03e815100f1 0x264a5dbc1f51359 0x264e130825f04de) (w 0x2ee603a885f0d95 0x144a5ddc1c508d9 0xf4241cc1f31072 0x222a44cc899113e))))) (q (q (q (q (w 0x274c21f488b80c6 0xbdc20f83a693a7 0x13741b183670aa2 0x229440d87a70922) (w 0x2ef626187ef1062 0x124424683631321 0x25ce1b389729323 0x4ba5dfc1531021)) (q (w 0x6e0bf81810036 0x87a097cb7107ad 0xa8c13b4bc182ca 0x135c285801a9787) (w 0x6c19387b8978b 0x13941b1850b0f82 0x1374281855109ae 0x8a00dc15f095a))) (q (q (w 0xbdc3ef402387c2 0x135c285812c8f73 0x14bc2d487df803e 0x12a40dd85030b42) (w 0x2f260b48190978f 0x10224c8c5dd1321 0x2ac45714bcb91e6 0x2f3e1f7849a979b)) (q (w 0xed45a9c13516a5 0x22be1ef88ae97a3 0xc6a5e9c19f1591 0x92a18dc46f0662) (w 0x2d1c53d4115822a 0x4560d081148663 0x2c125a3c29f0519 0x207c1224bd587e6)))) (q (q (q (w 0x10f450c83a6903f 0x14fc2a088a51036 0x2f6604d80e897af 0x24da190c32108ed) (w 0x1d14250860b069e 0x1cf40d281530346 0x2f761c783a697b7 0x1d440587df1725)) (q (w 0x14c0c847df8376 0x21141e487de97bf 0x1b9c33b873f0e92 0x232422d85030a5e) (w 0x6ec25480750bde 0x12821e4c6b10e8e 0x83421483fb13fa 0x3ba5f0c7010fbf))) (q (q (w 0x74e0e98be38126 0x118c5b28be31509 0x1cf20e9c1d3096e 0x40c39e4b65899e) (w 0x2f761748bdc97c7 0xd9c1b184dd0aa2 0x21143f787bf1036 0x1cfc37f89af0e92)) (q (w 0x1b9c5b280750cee 0x1cf439d86cd095e 0x1d2c39384b708e2 0xf1c11e8bc697cb) (w 0x1ecc1bc82df087a 0x11743a28b4505e2 0x206c4528be108b6 0x1fbc26188c90ace)))))) (q (q (q (q (q (w 0x1d1c1e481bb0bde 0x1cf4238841b17ca 0x12bc39384b70972 0x1d433b873f0e76) (w 0x2d943a581750d62 0x1efa1e3c6e70d9a 0x12bc39d43c996c2 0x11e43a483c9168b)) (q (w 0x1b3403a84b708e2 0x2a446143c98e96 0x1cfc37f85a1014a 0x12a40f980750cee) (w 0x7cc1e487470376 0x2d9435883c70c62 0x1cf2052c6cd0dce 0x182a054c6310202))) (q (q (w 0xf265f183c78346 0x2f1e18d841116f9 0x2f1c3a387f10b51 0x12e40c981910242) (w 0x1ac403a81d31662 0x1b3439d84af0e96 0x182c03183c90152 0x29407d8be3047e)) (q (w 0x29632a86e716ca 0x133c5f182f3103d 0x2a639e8197078e 0x23cc40582190815) (w 0xadc41884c309be 0x108c5ca87430242 0x12bc03a84550836 0xfc03b41d38d9a)))) (q (q (q (w 0x2f8c30583c780c6 0xbc45b083ed020e 0x2a40e987450a12 0xe2c03a87010b22) (w 0x1cf426786cd095e 0x1ac442286550e92 0x1c9c05286e70e96 0x106c3ec40a98e76)) (q (w 0x182c5f184e283a7 0x6943a282f10346 0x12bc03a84cf0716 0x12c424c43c98e76) (w 0x1f661fc88a308aa 0xbc4267807509c5 0x182c1e386308fe3 0x1fc407d8be30202))) (q (q (w 0x1c042c887d90e8a 0x2a41e486550716 0x1c9c39d873d095e 0x1d2c36686e7014a) (w 0x2d22054c1a1014b 0x28ca1e3c157160a 0x23f412543c9821e 0xe8a052c0a9014a)) (q (w 0x289c0ef40a986ce 0x115401b47f18306 0x117a47ec44b103f 0xebc190c45b0642) (w 0x135c26e85050bb2 0x2d961da8ac088b7 0x8440c280190371 0x1cfc37f880b03ba))))) (q (q (q (q (w 0x6e25e3c0750cee 0x6e633b873f0dfe 0x141c0dc82c90b41 0x13942978bc70246) (w 0x211426780750a06 0x1a4c39e86e70e92 0x19dc36686b1014a 0x202a0dcc6ff0e7e)) (q (w 0xb260928b4d123a 0x6e63668b450371 0x66c4fe8a9b0c61 0x108c1ef87450932) (w 0x1c341d58539079a 0x261c4d78393072a 0xf1439e870108f2 0x8540bf4845824a))) (q (q (w 0x21143a385a9047a 0x20c4272852f121a 0x133c03a81250a06 0x16ca422c6550e7a) (w 0x18c45a881010d0e 0xed41a789fd0e86 0xfd438684990756 0xe2c1c98591072a)) (q (w 0x11e44c389af0836 0x1d0439e84cf0e02 0x8f4546845a8b67 0x116e0dd807503b2) (w 0x141c26c80e50e75 0x1394297845b0246 0x1d1c2f785031192 0x1cfc37f88450b66)))) (q (q (q (w 0x1cf426780750cee 0x6e45a284870caa 0x1a4c35886cd0dce 0x9aa052c74b014a) (w 0x24f448041b983e2 0x72a22dc27304ea 0x14cc11546878132 0x19dc39f822b823e)) (q (w 0x29605285338476 0x2f0a422c4230895 0x205a480c3b508fa 0x247607c896d00be) (w 0x2cfa546c3b515c5 0x2d6c5994b3f8602 0x2cce09f8a8903d2 0x2ec5e1c06301f1))) (q (q (w 0xf1e0d283c6978f 0x18c45b08a3f12b1 0x139c2ee853b0e92 0x2cf25f0c73d099e) (w 0x2f960988be396b6 0x2fa63808be7834a 0x2925f5c3ad08bd 0x1d143a583c717d2)) (q (w 0x2fb610180a497d3 0x21125f7c5910ca9 0x4c45b1481f903e 0x1cec25784e697e3) (w 0x65c122853b17e7 0x133c366807503e2 0x133c4c84bf58e7a 0x16ec1b3841e9323))))))) (q (q (q (q (q (q (w 0xfb42738527071a 0x1d2439f86ff0e82 0x67c273880686cf 0x4fc0c980630c16) (w 0x1cec17884af06ce 0x133c36680750e4e 0x2fd420080a50e7a 0xf845de43678e92)) (q (w 0x24341d68022883f 0xf8427388311322 0x1d433b873f0e82 0x1d2426780a503aa) (w 0x2d22011c6cd095a 0x1a4c5f486e706ce 0x201c3dc8b4a86cf 0x133c03a84e70b76))) (q (q (w 0x19dc39f87b9968a 0x107a4c8c4010d9a 0x1bfc11e84cf00ea 0x1d2420086770e7e) (w 0x1d044c88b450e82 0x1c9a20fc7490d9a 0x139c403899185e2 0x12a439e84cf00ea)) (q (w 0x65c5df83b50e8e 0x1b34380841f1666 0x1d2405286930e7a 0xd8c23887d2883f) (w 0xbec20d89d3096a 0x16ec1f088071696 0x8c11e84cf09ce 0x19dc39f86ff0e82)))) (q (q (q (w 0x12b43a4873d00ea 0xe5421540238d9a 0x118c32a84b7096a 0x2ccc0f48bbf0776) (w 0x29409f84310e02 0xd9c20f87430046 0x1a4c5f4874b0dce 0x264447f84e28047)) (q (w 0x1b3403a84e70b76 0x1d1c2548197099e 0x16421b3c6cd109a 0x214c5d389af0556) (w 0x238c0988b3c883f 0x2f8a47fcba30e02 0xee44c8c4791682 0x294380836711fe))) (q (q (w 0x16441cc436797da 0x4fc5e88b6291ff 0x29439e8bed06ce 0x274e1c584e286cf) (w 0x1d1c453858917b5 0x2cf63668075109a 0x1f0c3e082f71409 0x2824250834f09ba)) (q (w 0xf3423883df07c6 0x1bfc5b181211682 0x1d1c05286770e7e 0x1d43a08831121a) (w 0x26443a383ad0d9a 0x2943808741167a 0x264636684ad0e7a 0xd3c1ef89390c15))))) (q (q (q (q (w 0x65c4298ba70346 0x264409f8b3316c6 0x8c1b3874317da 0x294380869317d2) (w 0x1d2c373873d099e 0xd9e0ab897a8047 0x12e41c58b4507d9 0x1d40a9880f05ce)) (q (w 0x1d2c211873d0d9a 0x108c3a48701103e 0x3c4473497b8e96 0x1c045f740f18772) (w 0x28164a580369323 0x19dc39f87b90e81 0x10043a4873d0d9a 0x1b9c4bd87450336))) (q (q (w 0x109c48047b98046 0x19542c884b9096e 0xed438081390546 0xc7c1d24901814a) (w 0xebc23983631412 0xbdc17d85990aa2 0x139c2c4880709ba 0xf1448087470952)) (q (w 0x25ec3a2819b0f72 0x19dc39f86ff0802 0x1cf426786cd00ea 0x1d24011874b0dce) (w 0xb9c1a782ae8b33 0xe9418e83fd0086 0x12e41c5859107da 0x10e27385890e02)))) (q (q (q (w 0x1fa157c0570e4d 0x44c01e815b0882 0x10c157860b0362 0x5fc32a80530242) (w 0x140c272815f0ffe 0x1b3403a84ad099e 0x11d2089c0a50402 0xabe2468491064a)) (q (w 0xadc15a83630721 0xb9c39383ed0a4e 0x102c15783df089a 0x10c2a485d90836) (w 0x8f432a850709ba 0x19dc39f8113032e 0x17a427385dd02be 0x1d425684cf0bde))) (q (q (w 0x1082021c4510d9a 0x2d4420682c30b6e 0x10c3a383ad0227 0x19dc39f843117c2) (w 0x17a43a0815f0e92 0x1b3403a84ad0bde 0x6a021c73d099e 0x6e40382f705f6)) (q (w 0x177402187450336 0x19dc39f86ff09ce 0x133c05281d500ea 0x1b3425687490e7a) (w 0x13945e240438e86 0x1d433b873f0a06 0x1cf426780a503aa 0xf14366815f095a)))))) (q (q (q (q (w 0xfc4181844c8587 0x16444d184b8863b 0xc9618e87010caa 0x182c19283bb12cd) (w 0x29416181970332 0x6a021c0430e86 0x133c03a84e70bba 0x10c3a2819b095a)) (q (w 0x1bfc3a485990e86 0x75436686770e7e 0x1d2c39e86e7014a 0x28d4078401b8046) (w 0x107a021c1750846 0x44a078c7010406 0x1d1c1d685ef0bd2 0x19dc39f865501e2))) (q (q (w 0x12b421880a500ea 0x10c3a186cd02be 0x1e92021c4cf0e82 0xe2c01483a703e2) (w 0xb9c0cb84b9006e 0x1c04211880f160a 0xfbc26786cd00ea 0xeec4be40f18086)) (q (w 0x3c4089c6550b66 0x1cf43668043078a 0xe3439d4043814a 0x13741a785510f82) (w 0x10f41ef82f70942 0x7fc20d843b12b6 0xee425488a70b76 0x80c32a841f0e8e)))) (q (q (q (w 0x1c0433b873f0dfe 0x1cf426786cd00ea 0x66c0ba8741014a 0xf6a078c0430e8a) (w 0x4e450681ff8542 0x29425c899107ea 0x4e40ff83728587 0x126c250847f13fa)) (q (w 0x1a620ffc2030e02 0xb0c21381ff07ea 0x3c405287010caa 0x8c373874b0036) (w 0x6fc2ec832081e3 0x20d40bf89e709ba 0xeb42f784c31192 0x19dc39f86ff0e8e))) (q (w 0x6fe0af84ad00ea 0x6fc23c845b0e19 0x121c38087410a72 0x6fe3a187450336) (w 0x10c0df83c50225 0x1b3439e84cf014a 0x1b9c011801b01e2 0x1b8e96))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297269463525507078),(10,370243832365260899336396033602587111596046),(11,3925385817382702776461946627167761744936443918),(13,105565599219744),(14,11677450286),(16,846849518089030855946956030024),(18,127242025229758921382625287),(19,101167351849095),(20,136903225057464),(27,1139540462124204226),(32,954875284208885897),(38,127005942538390),(48,792729752825897095),(54,2892087),(58,516155),(61,8892389116999019921579),(69,3813882065134531181969828853543102339344777250),(78,9187577559523492823249),(82,12483739734),(84,106390195037559124419805257),(106,316947410474810426097557692478),(138,106114617417881),(140,2435231451799701569542),(143,26911473698),(149,1324087980348203014),(150,1324114368627269638),(151,1040455770481934478),(176,163831125229611),(177,163834346553387),(220,12953296953),(224,1378164162030886930),(233,71633577728150930561941552),(247,133602945056915),(254,9298226493270062104711),(261,1121523865061171353),(270,102816619511955),(277,6711410722),(278,109412288162616967747461162),(281,1089999768187617414),(282,111830139842387969061904471),(284,14905257476571978448942),(295,4427691511732970782754),(309,12953518237),(321,12322888955985366491143),(322,1139547061341741273),(323,134156727779427),(324,1751929944948400134),(325,15436677319),(326,13423403142),(329,163354646046384696539016463816118745096239),(333,1121528814205984944),(334,12953321625),(337,127008761258150),(343,113652751997893262736949304),(348,11693284394948783677978421543951604352758361636898),(349,13691871370),(352,1504253408134668358),(356,299615645646426766220475121711),(359,129207784546474),(363,8296332496021207130562548075782162),(383,1040432681274720431),(386,316949526094981240349438492694),(392,9335137998014409965762),(396,827043686533867342118183862342),(397,133605830836370),(398,1085494517279621265),(401,139103993299149),(407,14832787602),(408,8634116660276386717862),(435,127008761127095),(442,16644776088),(443,511805949951477851509452113648690531991618),(471,194620672491619),(472,194621209362531),(473,194621209395299),(475,139104933011672),(476,16242229475),(477,16242262243),(483,1139543209359646895),(484,12953452697),(488,7158165463547801387146),(500,111834973429771085680492626),(501,134700376170642),(519,1094503917638443208),(527,9335174031207931773085),(535,29319661219450040407744537),(539,21270122686145944710783477134066647072),(540,111228259463236327041671215),(545,138554908754137),(553,1819521877275213875),(554,132506990485680),(560,8966180598543021744322),(570,204517015437396),(571,204517216788564),(577,9298262511619103187123),(609,233105056022590),(616,1751936541212688390),(617,2454451367623817491130021256298518),(618,6711361570),(619,26039058466),(620,1823994135250616326),(621,316949525504568319356380266515),(622,27448344610),(623,3449143),(624,2596428235151315392007591835336736),(625,38690127670121865480224800),(626,3547439),(627,227057742069822),(628,26374602786),(629,3318025),(631,3318029),(632,3514641),(633,3350807),(635,3547417),(636,1914087023149891622),(637,3350811),(638,3318049),(639,26643038242),(640,12064621030353373036610),(641,237503102533694),(642,3187043),(643,27112800290),(644,36876406899306595483246654),(645,3186983),(646,864735663978184721),(647,3350823),(648,3186987),(649,96718234826095207838384153),(650,3383599),(653,38690127512471687051657230),(655,26599578134329822517215302),(656,1751962931102638098),(657,3055923),(658,93696215411453015573602326),(659,36876702047209575275806752),(660,2548015),(663,3547447),(664,1058448728514674830),(665,1581142),(666,3350845),(667,3187015),(668,15705358563),(673,3547457),(674,30226576990133590396829762),(675,247615514129579597174357114886),(677,14942313105852063088706),(678,124804368777350),(679,80273610948643),(680,15052993570294320398402),(681,80273610948709),(682,121509726724252),(683,2596433184796295188168745448374294),(684,12282175623),(685,454634856505781752285016908601761049657410),(687,1349335297463611990350640413746811213680492578),(690,3514711),(691,3514703),(693,12618036865563303231567),(694,240186966904296145429062623246),(696,105563921981504),(698,73450914385104509913620614),(700,3383643),(701,3416411),(704,3514715),(705,1094477526137757873),(706,1035908187906162790),(707,1089951383434608754),(711,623997044324500793411344203952),(712,1139532215182966941),(714,1080944184179867760),(717,1139544860707659970),(719,2089328376143321542761969745133590),(720,38690127512476085635137558),(723,103367400792108542938767439),(724,11437499272096421175334),(725,7464528444035822600730809821954096),(726,2973999),(727,107212182732886),(728,302089711967283698051882541098),(730,1927611016977014846),(732,85771705991302),(735,16980344949),(736,316949526759059509657848922137),(739,3383667),(740,20273079979989820661391728704789757990),(741,3449203),(749,1116972981198831736),(751,316949224343182217754622492704),(752,1053922586415644778),(754,657604719695413264),(755,1585355587641417808),(756,3416427),(757,36875816580976038073843737),(758,9335142504913780211913),(759,228707009511486),(760,87970997739655),(761,1544791853705740358),(762,16617195862012337906097615703833329682),(763,122408203798455938494070850),(808,100949254004974105169363023),(825,264950301641537240492568870991),(835,116010960470195),(836,12483674158),(902,134156727894228),(969,8855301942176215605295),(970,12322934001327489499206),(971,12323542065895017365574),(972,121510599205058),(973,3383655),(974,15704998011),(975,2941231),(976,1117019159009239136),(977,2810177),(979,3449209),(980,4888645085047202400040100240490528),(981,3088753),(982,299616552525258935523852427281),(983,1094503917638443206),(984,12416393279),(985,13577312604388730871887),(986,299615645461932312132019552281),(987,316949224343182215555062366240),(989,38386042693122816755359914631568482326),(990,15975159621249294188566),(991,38690127778221451213520952),(992,38690127670121866017095712),(993,38690127670119666456969248),(994,3088743),(995,3689727158896883679266),(996,30226724577600826977566754),(997,3481959),(998,38689869460746876463071270),(999,100617260687510),(1000,12282380438),(1001,36876702132791713634910270),(1002,129205167079599),(1003,1540294300922478614),(1004,9335174030110232223920),(1005,38690127742186056587919408),(1006,91277699689437103546294314),(1007,9335174030111305908377),(1008,1531947),(1009,11142675627738969530382),(1010,2596428236360241198103724942508046),(1011,9335147005764091469994),(1012,133603213631658),(1013,792320314938127972791786790944),(1014,16308986003),(1015,235304079278142),(1016,6288294741275066629685464460025894),(1017,101167351095319),(1018,108205613165563492789141574),(1019,12987016787981636935697),(1020,105565599940671),(1021,129758143471691),(1022,105565600006207),(1023,91277847263391892245962766),(1024,102266258858047),(1025,10805780566),(1026,36573880323514957749043234),(1027,8356652372349728709480075435048992),(1028,8965991420966902775942),(1029,11437526296992653131814),(1030,3023207),(1031,1139543212648366288),(1032,1044962122311065775),(1033,1139547611231568050),(1034,1139543212648317130),(1035,80273610948694),(1036,864791193812328511),(1037,3514721),(1038,2892097),(1039,9335137998565373657264),(1040,3481935),(1041,12359597778953730048014),(1042,2596450515956845183492593700913184),(1043,80273610948698),(1044,138548264124550),(1045,864771402066083904),(1046,80273610948704),(1047,837749804301860922),(1048,230906032767038),(1049,1040432131049119914),(1050,3481903),(1051,3383607),(1052,2292073236158125428422458579558422),(1053,316932297130984129881297854486),(1054,2810167),(1055,3449175),(1056,3383639),(1057,819735405792378934),(1058,1139543212648169648),(1059,1040432131183337622),(1060,136351656386614),(1061,2892119),(1062,1139547611231355057),(1063,1116998272918749241),(1064,14315123807345938333762),(1065,1139547611231617208),(1066,136903694680231),(1067,13873068506513700331576),(1068,13023680565607273938958),(1069,1058448728581857446),(1070,105565331505215),(1071,102816552321087),(1072,1062978718233223343),(1073,105565330866239),(1074,132504104665263),(1075,1094504467595583658),(1076,3383631),(1077,2170458015767001613512579800506382),(1078,12987503193784427675728),(1079,103669890555472977651753034),(1080,1135044010932306022),(1081,1139547611231748312),(1082,1121524407836917846),(1083,16644964481),(1084,1139543210634641553),(1085,16644571265),(1086,132506654916783),(1087,136351656714294),(1088,2941271),(1089,1044962120432017583),(1090,1040432130981970062),(1091,1089997560506671187),(1092,15503745190),(1093,132502896590993),(1094,12550791307),(1095,783706608773414958),(1096,1914073827399745550),(1097,80273610948686),(1098,1053905541636317280),(1099,136354877939814),(1100,7158178974896976429231),(1101,132505111232679),(1102,138553900851271),(1103,102816686727315),(1104,842274297670213779),(1105,132505715417264),(1106,3481969),(1107,1860057022566219835),(1108,12953526432),(1109,792320313167227027617648738321),(1110,6494024117452704669832),(1111,132502963200105),(1112,1135039612953886896),(1113,1135039612953501872),(1114,12550856851),(1115,1035927975893524519),(1116,12550750259),(1117,12549775403),(1118,15200693644016407478328),(1119,1531955),(1120,1581216),(1121,450396248902615046),(1122,113643749955256794804297784),(1123,13872496542762679066649),(1124,3416435),(1125,302092130003417384696483823654),(1126,6789199044230358679700),(1127,106664910053514),(1128,9335174032308114620610),(1129,129205167136943),(1130,1116976274834137143),(1131,16174817464),(1132,9150422825756194070571),(1133,111225898279994891749154864),(1134,113643749955257344559865881),(1135,13208332681418425950255),(1136,765675165014482995),(1137,129207784038539),(1138,792320315233275877971072516128),(1139,1139543212648317098),(1140,16980476021),(1141,1139544862318485724),(1142,11142603614676092059695),(1143,10805780576),(1144,16979501149),(1145,3481963),(1146,11745443982),(1147,109412288167125514036142127),(1148,132506990280785),(1149,38690127512471687051690022),(1150,1139543212715163824),(1151,9335047913376606388418),(1153,8560226104488653357120),(1154,1080959577744744497),(1155,114359947894926),(1156,11437733460926311882774),(1157,9150449786876590481433),(1158,3449191),(1159,121510599155912),(1160,16175169744),(1161,1103501219409182857),(1162,9298280542513307254996),(1163,105565062168634),(1164,113643749955257344492765209),(1165,1094503914618151051),(1166,5903647236803215368278),(1167,136903694680169),(1168,136903694680241),(1169,129204361674891),(1170,15680281961188467228714),(1171,684627416971264024),(1172,1010189298781407367250928271426),(1173,1094477526070509718),(1174,136905573728361),(1175,896317493198766215),(1176,132506722107577),(1177,16913006721),(1178,14564253830),(1179,12987016787981636993041),(1180,316946806048821128525536034833),(1181,16308986039),(1182,133605831188693),(1183,15772115083),(1184,16712106200),(1185,35365286531782856464203842),(1186,1094498968359362743),(1187,38690127647603317721874494),(1188,2028466290842674116885172300431366),(1189,127007620407462),(1190,1099011915513651410),(1191,100063276326966),(1192,76473745668182069678317762),(1193,1121528813870252208),(1194,316941969755201819257287737366),(1195,132502963167313),(1196,62480206769714182103696266515259326489),(1198,1094477526137757862),(1199,15503999174),(1200,133606435250374),(1201,176480207192126),(1202,13208413754460270772294),(1203,132506655146167),(1204,100617193570454),(1205,84122707042446),(1206,84122707042443),(1207,1589814654229102662),(1208,316941969755170293510409076768),(1209,106390195037559123547332640),(1210,136904768684199),(1211,136904701657304),(1212,101167352127638),(1215,15200693630821462638672),(1216,1044962122311205058),(1217,1121530463808970968),(1218,100949475365906288218857546),(1219,139104933011692),(1220,9335174031210750582995),(1221,626464155521397212254109679672),(1222,316941969902775771846964092950),(1223,12618009843415447429145),(1225,138555110088899),(1226,826981124880988234435349045318),(1227,1085497266327126161),(1228,1121528814205984976),(1229,131947905556497),(1230,36271648796553706618847303),(1231,116560246309013),(1232,450396249506594822),(1234,15975560445464823652402),(1235,136902151110816),(1236,31133529501159257752748050),(1237,134156726853715),(1238,38690127525990183119224864),(1239,139104933011676),(1240,133603012305043),(1241,12359868027920748134474),(1242,1540340484101824594),(1243,824254399454986286),(1244,38689574245281106435366974),(1245,34156139337730741036646417),(1246,16617195862012337906097615151594356742),(1247,136904768684215),(1248,13651694121256531943506),(1249,124528694463670396914434104),(1250,103674724075314193145274424),(1251,1765472633627656264),(1252,4132543606553617956898),(1253,284758853980834210783664201807),(1254,136128068501605072126751667825461067702278),(1255,136903694680181),(1256,16980541533),(1257,66797874449683617770094624),(1258,16980475997),(1259,103375480398456633684475911),(1260,1085497268340801741),(1261,132506990739537),(1262,58492968715562717144939291760409534534),(1263,1089998115900416135),(1264,139104597450957),(1265,1139540463869247693),(1266,136901546647641),(1268,16644776141),(1269,1094504467595583690),(1270,139104597254357),(1271,10738704477),(1272,132505110683753),(1273,12953518233),(1274,931043344366741608341088960596),(1275,12987449150588899262552),(1276,136905572950073),(1277,1044962122311344322),(1278,1121515617918664857),(1279,1121502421899804825),(1280,136904701575321),(1281,136903694426217),(1282,9335115477816712904870),(1283,130307900334267),(1284,38690127755702903992107070),(1285,842273746773524627),(1286,136904701575351),(1287,1139547611097555160),(1288,1751936542353670150),(1289,7969822190145161576593),(1290,1139543212648169577),(1291,6715398552734161813527),(1292,16979435613),(1293,14765236257),(1294,132506990731457),(1295,14564253847),(1296,133603213525139),(1297,139104597401805),(1298,10738581527),(1299,10737606671),(1300,11843386209406055743520),(1301,136128068501605072126751667837006543773702),(1302,1121530462130856089),(1303,1540364119910842390),(1304,1860057022566457406),(1305,106114684551321),(1307,34156139369260888915304480),(1308,106390195037559124084260896),(1309,12655015937498684211250),(1310,111834972916356878393032754),(1311,63171096990839730782847008),(1312,1139547061408891114),(1313,12618090910408166268950),(1314,12618090910408166268998),(1315,1094481374629412998),(1316,93694961032856553415557145),(1317,76473745654662473696542925),(1318,2974031),(1319,136904701575361),(1320,16711688368),(1321,783679667449479193),(1322,116009685147786),(1323,477436539975327778),(1324,1053942376617959478),(1325,30226355579657962484154386),(1326,9150404751430072582169),(1327,1094503917571096746),(1328,129205167079563),(1329,15772115119),(1330,133605831155925),(1331,1094503917571219669),(1332,8633913992245169733770),(1333,138548129570897),(1334,1085463728604979342),(1335,127558852821167),(1336,2292167330180429690711001501270038),(1337,129207784259722),(1338,316949223900487379383126261798),(1339,8966176092743431454914),(1340,106115221553297),(1341,127005405601962),(1342,222109201481812),(1343,111830139842387969061642295),(1344,16376365152),(1345,873796744135131270),(1346,8966135548799832473746),(1347,12953329742),(1348,1040432681274695830),(1349,684600475714592801),(1350,1094503917570801798),(1351,1053944573828915243),(1352,65288783381671362860073107),(1353,13356465093558519021610),(1354,8670987639222433071242),(1355,1040450824424702118),(1356,69518621698681120282239015),(1357,4501442438886804815897),(1358,130306960687260),(1359,139104597213340),(1360,916112505588842238706562064439),(1361,279794095952418218034696757270),(1362,15385134060407697850418),(1363,15975159617400802197542),(1364,9150620988537844391975),(1365,96218006077579),(1366,264950301862821598836293976102),(1367,12550529163),(1368,127008760782983),(1369,100615448510550),(1370,100065759912075),(1371,873799495061913738),(1372,1035927976296177703),(1373,84122774093914),(1374,1121528814205796553),(1375,1139547611231699156),(1376,139104933011682),(1377,136905574211810),(1378,12322888959833724805134),(1379,79172421288017),(1380,111225898279992691517685777),(1381,136905574121649),(1382,1040455772428394696),(1383,1135012666797334575),(1384,12322934001327489499150),(1385,8929021365024385925136),(1386,3039585),(1387,136355885498589),(1388,139104865894636),(1389,864787345521631296),(1390,105561237168192),(1391,105563922047040),(1392,106394327211814426520313888),(1393,127008760971398),(1394,1094503917571063974),(1395,1035933472713662528),(1396,1094503917638443174),(1397,101716570980494),(1398,1094477526137757831),(1399,102265387163706),(1400,12416573610),(1401,1058451477292908602),(1402,8965982411016452440127),(1403,127008760971335),(1404,10738647055),(1405,139104597442794),(1406,1116976276981891161),(1407,106115355648058),(1408,134156727894237),(1409,106115087212598),(1410,1139543212648366256),(1411,12322906976431257542726),(1412,12322906976431257542670),(1413,96217066496016),(1414,1053947878135644223),(1415,138551351492671),(1416,6899870505320913616959),(1417,138550680338495),(1418,133053457809554),(1419,100067235807295),(1420,100067235856447),(1421,16913014945),(1422,8486321992267675230262),(1423,96768768483463),(1424,100067236380735),(1425,819750799357239312),(1426,2028466291749516073564784185065478),(1427,87971199041671),(1428,96218006102151),(1429,96768768532615),(1430,1058470169796796554),(1431,1035933479626129471),(1432,87971199082638),(1433,8523269561548874842287),(1434,819743103312715800),(1435,1058470170803527855),(1436,105565330817087),(1437,864791193677455376),(1439,1085484072456175761),(1441,117112015749264),(1443,14027382918),(1444,128655344214191),(1445,111225898316026438285582384),(1446,111225640025577860217970735),(1447,134705611301043),(1449,136904701657263),(1450,16913465473),(1451,129758144512204),(1452,9150422813659485626426),(1453,96768768655499),(1454,74959009283906837427200087),(1455,136349643120727),(1456,16644243545),(1457,1089973376754573478),(1458,1139547611231772903),(1459,83569393999950),(1460,1089954680358510679),(1461,302092129818918422061672448022),(1462,100617059246230),(1463,101167352111257),(1464,15637799054),(1465,1135044011470176432),(1466,36876406948839592770912273),(1467,873801143792361606),(1468,127008761110662),(1469,127555698098265),(1470,128658095595687),(1471,626434536285301723494812729392),(1472,84122774093878),(1473,14564303000),(1474,100949106403997718168330257),(1475,1135043461848514738),(1476,106114617442449),(1477,12322816898391328538631),(1478,9335119983613550919734),(1479,13208386729564038815782),(1480,1135044011537268920),(1481,93695994050526330485137430),(1482,1053944579198673062),(1483,85771571437649),(1484,824242304827080728),(1485,13208337187767973437478),(1486,73449327915567977048694848),(1487,96768767614991),(1488,14027415690),(1489,100617126535310),(1490,9335137996364001443984),(1491,1139547611231748280),(1492,297139463225707137219013705794),(1493,7181434955),(1494,102266795712559),(1495,16712081601),(1496,12953452689),(1497,101167351906439),(1498,1932177287492075542),(1499,316949526758960430466046754848),(1500,100066296184895),(1501,1099011913835569335),(1504,102816284008587),(1505,96218006077585),(1507,824254949814902929),(1508,1058442681200525451),(1509,15680281961188467425322),(1510,127008760971407),(1511,1121530463808970936),(1512,1121529913650503855),(1513,111225898279992691517825041),(1514,1139543212648358064),(1515,794833974502180204739759046688),(1516,87971467567251),(1518,106390194929469433955590176),(1519,96768768688143),(1521,7158165463547868733606),(1522,873799495061995695),(1523,1085474175173714095),(1525,111830139837879971723493426),(1528,1089973376754573487),(1529,1860057020620062779)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2076544,get4 s2076544 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2076544 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12e42c881b108a9 0x10e38080238846 0xf8421f8bf30b75 0x1d2436680750e82) (w 0x12e42308ad681e3 0x74c3808113896a 0x10c3a282f100ea 0x1b3439d84af0e4e)) (q (w 0x1d140cd82f101e2 0x2f1c34984cf0086 0x1ffa078c727014a 0x9040dfc07515f2) (w 0x133c03a84c3106a 0x40431880bb01f6 0x1b34256873d014a 0x13940df41d38d26))) (q (q (w 0x3c40e98742837f 0x18c4081860b178e 0x29407d86550202 0xd3c54840f18e7a) (w 0x1b3403a8b7f03a2 0x1c040528205083e 0xdbc25041d18e8a 0x7420e9c20507ea)) (q (w 0x1c9c02187450336 0x7462f4840c8087 0xb0e1d681ff8bde 0x10e40cd81bf0b89) (w 0x12e41ef88750836 0x1d040e985911302 0xeec0af82b70586 0x7ac3a380430e86)))) (q (q (q (w 0x3c42578205083e 0x1c9c5e386930e76 0x1954318860b0176 0x6c07d81010206) (w 0x29436680750e02 0x1d2c373873d099e 0xd3c48f843e8037 0x139c5bf80438b76)) (q (w 0x55c22340f185e2 0xc8603a88a68587 0xc9625782b711ed 0x1b0a1b1c58f088d) (w 0x1af21c8c6f91016 0x7d432443ed83ea 0x10860cc88e487fb 0xf6a22dc4a70a05))) (q (q (w 0x41c333454984f2 0x16661a0845c8b1f 0x16ce12982570699 0x4840bd81930039) (w 0x237a2dbc19700a6 0xfec1b1469984fe 0x25523dcc1b10f4b 0x1ffe13d835705da)) (q (w 0x172c1a489e508b9 0x1fbc41881f10aca 0x2e5c51c48758b42 0xbc430b48a78cca) (w 0x1e3a472c99b0c12 0xf6a47bc75b094e 0xce4241490187ee 0x256e1ad8628923f))))) (q (q (q (q (w 0x126c19982ab06e5 0x6c4226497b893a 0x18924c8c3fb12fb 0x18a24cdc8d514ba) (w 0x183246ac8d51216 0x8c4311490b85e6 0x68c5d149a38c52 0x279e4b4819293cb)) (q (w 0x1ebc37a4a358262 0x2a744c347af8de2 0x12ac3c04a39935e 0x28406f4a5d894e) (w 0x2a46267864c8143 0xe9254ec1250a35 0x206c56bc48f11e2 0x2cf629e85410f4e))) (q (q (w 0x2d063c484230f05 0x185e30b84230c29 0x18343aa83591375 0x7aa5a2c41b0eb2) (w 0x12ac3b04b518402 0x2c0b782229747 0x9fc3e64bbd839e 0xfec0d884468f9b)) (q (w 0x98421389fc977f 0xdb41fb870d0a72 0x11e41068941174e 0x1ccc2538b74978b) (w 0x2dd639486090e6a 0x18343aa80570fc9 0x129c02b86188fcb 0x16ec27284e70302)))) (q (q (q (w 0x10f433045c58b8a 0x1e4c5ba87e50b8a 0x2ef40ae842311ca 0x193400e841b0446) (w 0x12ac39847e5978a 0x21641d34b758e52 0x12e4111838b02ba 0x2a9e553859297b7)) (q (w 0xf6c3c983a50242 0x28041fb8999069e 0xb3414684130772 0x5741cc827105a2) (w 0x12d4111838b0672 0x1c5de801d0972 0x8843f28987039e 0x434083858f01f6))) (q (q (w 0x11e45e284b48fcb 0x9140eb818297c3 0x21d4281854309ca 0x2f843b28313094e) (w 0x66435a874d036e 0x1cac307822100ae 0x3ec08687e50dd6 0x2ef23f2c01d0b1e)) (q (w 0xda43acbc50846 0xfec2228bc58052 0x8843848875041a 0x2a4437584cd0ec6) (w 0x1f963f2858f020e 0x2eda43ac7df177d 0x1cdc3048b750332 0x28a42104a918d5e)))))) (q (q (q (q (q (w 0x1acc306835905e6 0x108435d4bbf8eb2 0x139c2558b410c2e 0x229c2c985890a86) (w 0x10c42118a91177e 0x10f41f68b408843 0x139c45282450956 0x164c2c4858d0a86)) (q (w 0x23943c98b45114e 0xfb600e841b0842 0x15c30d81f50bfd 0x164c2a1824517b6) (w 0x23943c98653114e 0x2602210c3ed003a 0xb44488461787e6 0x12e425a83390732))) (q (q (w 0xe6643d83ed0842 0x1bc4377827912c1 0x12ac5c282e30dea 0x206c3e188690b6a) (w 0xd6417980570b12 0x1ba437b8603114e 0x21ec00e83990dca 0xb3c1518acc8733)) (q (w 0x4943af83b514be 0x1d943b0815d0242 0x116c25581810306 0x14ec2a18bb70a2a) (w 0x183c455819900ae 0x1d9c39586b5109e 0x4341cc86eb0e9a 0x742c780fb020e)))) (q (q (q (w 0x56a151c7e510f6 0x2aa401e81b107e6 0x76c0ef81f10242 0x1f021ccc6c1036e) (w 0x236a1f6c7bf11e2 0x2f45d944218336 0x129c47d40bd840a 0x1ca430487350332)) (q (w 0x1e4c55383a88fcb 0xd3c1b78ba511ca 0x740a3814d0942 0x88c0ae8121040a) (w 0x1b9402b860291b7 0x15c253851a94bf 0x1cac30787650332 0x236c28dc6eb0e9a))) (q (q (w 0x236e09081c5003a 0xfec0a387df088d 0x132c37186f31523 0x2a443b14aa7899e) (w 0x2a9c38486eb099a 0x4340f581ed11b6 0x163c07d820501e6 0x10842ca48db8546)) (q (w 0x29045a285c502d6 0x106c0ae801d0f26 0x228c05045c595b2 0x1714050cba504e6) (w 0x4dc0a58147029a 0x74111815d0fca 0x7ac0e288a110f6 0x16d22e2c1ed0242))))) (q (q (q (q (w 0x1ba437a88a71036 0x21ec0f585c5038a 0x714090851a8b6b 0x8040f581ed0b6a) (w 0x3ec08380f3021a 0x21ec151801d0b1e 0x1f342f042a391b6 0x1a6a28dc5870b0a)) (q (w 0x1a54348869d0ca2 0x1bc432886ee8b6b 0x16d411886e50dd2 0x2394570858910d2) (w 0x1bac11886968b6b 0x223c118882a8b8b 0x5ac16789fc8f9b 0x2e942da87cd001a))) (q (q (w 0xee4250834f06de 0x2f40268147029a 0x7ac0e281ed1142 0xb3e2e2885d0f62) (w 0x16d6111816b1481 0x1a4435085a70d35 0x2842da47e58d2a 0x52c0a3814d0f9a)) (q (w 0x7b40e282cf026e 0x41c079810d03d6 0xa8c3d8885d1142 0x28640180fb0b1e) (w 0x202a151c7090fbd 0x1b9a167c1850a52 0x1bd2294c6930462 0x23c268458f9276)))) (q (q (q (w 0xb6602c82d90712 0x8040d8889b03d9 0x15c27580169007 0x196c32286530a0e) (w 0x1fbc27885671036 0x12bc32b40178332 0x41c34485fb002e 0x60a00bc0fb018a)) (q (w 0x1f0c27884e5002a 0x560cc87ef0a06 0x2843fc801715dd 0x208c562401791de) (w 0x133c47740a1824a 0xc742074017802e 0x196e1a8892889d7 0x5a411c3ab0d31))) (q (q (w 0x2e6a00bcadf021a 0xfbc5b186d50242 0x814250885307be 0xdb4130870c911f) (w 0x226e4298479083e 0x1cc2453c13916c5 0x122a46dc733108a 0x7b2477c3c3077e)) (q (w 0x60c122812103e2 0x29061f784a09253 0x2a46130825b07a9 0x1352553c7e111f5) (w 0xdb451c4aa9841e 0x19dc26a4a3990a6 0x103c2214acd8e7e 0xfbc5e784a106de))))))) (q (q (q (q (q (q (w 0x2b7e092872e8887 0x714576854d0635 0x1d4c252875695c3 0xe5c0764aed94ba) (w 0x88449f880895df 0x9dc1fc84a0968b 0xfec2504ba593fa 0x210c54c851a9767)) (q (w 0x97454a8a8512be 0x97c12d800d001e 0x2a6600e82610012 0x23425dfc33901d5) (w 0x27f4250849d07fe 0x5345b148d1840a 0x7b25b1c4a110a6 0x12bc3ad4bdb8296))) (q (q (w 0x2fb611e83ec97d3 0x2cf62678b3d0489 0x1f8a46cc8d90f05 0x1325f7c50309ca) (w 0xf7c4ed4bf38402 0x2fd60e28b5093b7 0x2d5a509c2011425 0x22d44164bf784c2)) (q (w 0x11c425a876897f3 0x9043f14bfb8836 0x2de61da8b788fc7 0x21d25fec3ab15ed) (w 0x5241eb4bff8e12 0x108c40f4c0182ae 0x9c55787cc903f 0x217405d88a101f2)))) (q (q (q (w 0x2abe00e86890f62 0x3e24d0c0af1341 0x25da601c93f1576 0xf406c4c0593f6) (w 0x77c05889a0980f 0x23ec0ae821f036e 0x87e11885030a5e 0x2b8a4d0c125154d)) (q (w 0x2e43f8854d0242 0x24fc11080f9036e 0x23c0014aa79662 0x9e43ca8870811f) (w 0x1df41d583dd07ae 0x4840be8125081a 0x1c8c3b982b7043e 0x130c47987ef0ace))) (q (q (w 0x1df2604c4cf0462 0x30243c289a1154e 0x1ce428184e50a5e 0x14c11884cf0e96) (w 0x24fc5c080f89343 0x1b7c4d086c2954f 0x26863ad8017155e 0x3e40db80a30b41)) (q (w 0x1e4436181f50442 0x1b7c0298231099e 0x268600b8aaf1342 0x24fc07c80b91051) (w 0x302e3c28c099662 0x14c4d084ab0dbe 0x2d124d0c75b002e 0x15d2606c0f90172))))) (q (q (q (q (w 0x15222bac3b51562 0x159c56882e510e2 0x2a743f781210efa 0x133c25582b7043e) (w 0x152639187730462 0x1d2c36187391816 0x18745c2877c953b 0x20a4004805f0aea)) (q (w 0x159c26188f70fda 0x11c0c0851d106a 0x2a74110822302ba 0x8c426785490f0a) (w 0x152639c86c30e96 0x140c5db84e50fc5 0x1df23f1c231099e 0x17c2ba8a6b0142))) (q (q (w 0x30245a282210446 0x12ac47b87851326 0x1ce42a487910fc6 0x2abc118874b0d86) (w 0x1b7c4d0875b002e 0x1d54178843e8a93 0xeec1eb83df07de 0x484092875117c2)) (q (w 0x133c273821f0b76 0x1c0c3a7873b0462 0x14c5f08c0315da 0xd2c16d83a2843f) (w 0x159440d87e38716 0x28c0ed852d01da 0x195c11080f9036e 0x87c3ac835903ea)))) (q (q (q (w 0x2abc11884cf0e76 0x87e0298729002e 0x268611884cf17dd 0xb5454ec9fd1281) (w 0x2bb423c8987135e 0x2c524d0c7051342 0x301c0344b159662 0x5ac0038093041a)) (q (w 0x3dc1108223039e 0x1a64d08be1162a 0x12d44b6841102dd 0xf7c23880a307ae) (w 0x1d44248848f03b6 0x48409287a709be 0x5740c082cf0a32 0x18341108223036e))) (q (q (w 0xd640fa8b3d0206 0x87c39d80690eb2 0x2abc11884cf0d66 0x40c2fd4069802e) (w 0x26865de8220843f 0x13940c080531629 0x8c42678a5d0a06 0x27f42c8832297df)) (q (w 0x3c2c3432386de 0xc8c3314c038012 0x301c04980dc980f 0x129c60181cf041a) (w 0x8840c088350986 0x5ac58a805301ee 0x57411884cf17de 0x2abc0348be10446)))))) (q (q (q (q (q (w 0x2a4c5714bef802e 0x1cdc3c1877b056e 0x23cc090812503ea 0x8c426188fb0b42) (w 0x1e440d89f69527 0x76c069838b0a5a 0x7d407480ed0c2a 0x1e0c32f805706b2)) (q (w 0x2a4c2558b750e86 0x14c07c80a30172 0x34e0ae8231099e 0x185432fc96d02dd) (w 0x2cf40ed81030146 0x1d0c3c1835903ea 0x20d426f84c30956 0x57406981810a32))) (q (q (w 0x133c1108223036e 0xb242ca49f78462 0x104c2c2841b0846 0x97439081b712be) (w 0x884130800904b6 0x88c0b58b31181a 0x2abc0348bef13ee 0x2b7c16742c9802e)) (q (w 0x8c437e87370aea 0x257e0db805302ba 0x15d430d8b850ef5 0x1d242ed872100be) (w 0x1044580457582d6 0x1d02549c4b5096e 0x118c2478bcd06b2 0x4840928a9308e2)))) (q (q (q (w 0x257c2ba81f5059e 0x14740db87a70ace 0x60411087ed0a32 0x88c0ae82c900a6) (w 0x1a411884cf13ee 0xb265f78017155e 0x6dc0ae80d30301 0x140c110822309ca)) (q (w 0x34e11884cf14ba 0x129c39a84210f0d 0x145441a85bb0986 0x2b6420d84230302) (w 0x88c0ae8b1500a6 0x133c5f782c901a6 0x1a400b8aaf0462 0x12e405187e281a7))) (q (q (w 0x102c029841b01f2 0x23cc111815d0302 0x130c2b2881b09ca 0x12ac15b87ef0a06) (w 0x159c5c242c98d5e 0x6042ff86b90a3a 0x210c029805f1562 0x8843f680f908c6)) (q (w 0x574549816b1702 0xb3e35786b10446 0x13940c08053154d 0x1afc111845b02ba) (w 0x212416486bb059e 0x1a406986b117de 0x5c5578231099e 0x101c4d589b880d3))))) (q (q (q (q (w 0x261c4d7841b0716 0x192a069c2b708f2 0xc4c4dc838b01da 0x130c47980d30db6) (w 0xb26367879d0dae 0x11e44c384271539 0x108c21086d8859f 0xe2228ec4cf0836)) (q (w 0x11c41c584590ff6 0x172c28e84b50972 0x139c41885810b76 0x1b6c18984a70fde) (w 0x8c426782c9059e 0xc5400145758d9e 0x275c25b838b1372 0xadc2b3856508e2))) (q (q (w 0x1e7436b87ef0f7e 0x1b2c36786c70cda 0x11c428e84b48d63 0x133c27387bf0b76) (w 0x23a424747e38462 0x133c2dd85dd0a3a 0x206c43680ec8ff7 0x147436c85c305e2)) (q (w 0xd6436584cf0846 0x1b544118b568b87 0x170c25c8461072a 0x1e6c11884cf1532) (w 0x1b740fa83590ff6 0x1b6a2e1c6a70d96 0x1ac43f185c3094e 0x1b740fa83590c96)))) (q (q (q (w 0x1b2c3678a990aea 0x1524034801b0d4e 0x5c5578231099e 0x88c47680f880d3) (w 0x170e28184e50a93 0x2ec358c231099e 0x170a3fdc93b11ee 0x2bb435845c38176)) (q (w 0x5c55780bb1276 0x209c25385868d63 0x88c2e1816b017a 0x133c1028be11142) (w 0x5c55787fb0462 0x116c2c340bd8d62 0x15242da84e5104e 0x15640e18ad90846))) (q (q (w 0x1ac405e8bf516a2 0x8c426787fb0176 0x1b7c05ec017155e 0x226c51c445b80d2) (w 0x26e22dac6db0a93 0x9ec174839f0a8e 0x14c49482e505c2 0x150c27289d701f2)) (q (w 0x140c1ac85670aca 0x116c16486dd0fde 0x133c3ce86d7056e 0x1b4c336801b0462) (w 0x2f436586cf0176 0x116e00b8aaf00d2 0x12e420b836f121d 0x1b640ae851d111e)))))))) (q (q (q (q (q (q (q (w 0x3c447d85bb0f96 0x8c426784e70986 0x129c2da40f1840a 0x8140f6812101e2) (w 0x2be40c140f18d9e 0x13942dac1ed0242 0x133c3f1850303e2 0x1b7436580bb0462)) (q (w 0x16ec28e84168b87 0x20bc28a80470092 0x3e402980270306 0x8c40f689b10242) (w 0x1b6c10086cb0176 0x1b741ac85c3094e 0x1b2c36780bb01e2 0x2f400d845b0dbe))) (q (q (w 0x11e00b8aaf00d2 0x1261c5839d1315 0x14bc40588bb11f5 0x2a2034c2310a06) (w 0x21c00140a985da 0x3c645d880a817b 0xe8a0e8c1d10a2d 0x1774024849112ae)) (q (w 0x1fbc27383ed1036 0x14761068bb288b7 0x22a2e1c425132d 0x1e2a045c8691082) (w 0x4945cd46b18336 0x1b5c4ab86508daf 0x1ac40cb8b728fc7 0x1d6c25587848ff7)))) (q (q (q (w 0x208e43a860c8f0b 0x20d638a88750c29 0x2abc3fd8be11341 0x15d436f47fb802e) (w 0x1fec00d86c90d96 0x15d600b8aaf008e 0x133c0fa83590921 0x21b61ef87910ff7)) (q (w 0x139c2ee81971162 0x1d2c11886b1099e 0x2bea447c7850d86 0x7d41ac848f08e2) (w 0x177435e87890e8a 0x116a44dc4cf09ce 0x133c0fa88e986b2 0xccc19d80da91db))) (q (q (w 0x11f405184b7007a 0x1f8420543998732 0x9dc1cc8ad90836 0x21e43bd8221063a) (w 0x1e0c30d82b70fc6 0x23b439b87590e42 0x140c29787ef0ace 0x133c26188f30f96)) (q (w 0x25cc3e443998462 0x116c487c2430f82 0x1acc35788490d82 0x65c35b866b0d56) (w 0x8c426787ef1036 0xb945fe874092bf 0x5dc0bd8125081a 0x8840db880b0242))))) (q (q (q (q (w 0x1c9c3a18749056e 0x226c4af83990e76 0x130c2b3852f11e6 0x8c426787ef0a06) (w 0x5de0cc819b032e 0x5ee3bf84ab0ea9 0xf4c173840505bd 0xf7c41087cb089a)) (q (w 0x9fc4058a750a56 0x164a1ccc1f5024a 0xcec1d180db134a 0xb9c25b838b0666) (w 0xfcc13b844d08fa 0xe643a88405863a 0x21e411081b7007a 0x1d6430681f506b2))) (q (q (w 0x8c426787530e0a 0xe0c16f439995da 0x1594226834505ce 0x14ac29683df1042) (w 0x49413f880b14ea 0x10143ba475383ea 0x8840db803d0ea6 0x18540fa835910f2)) (q (w 0xe6425587150f06 0xe665768231099e 0x1d0a202ca590d65 0x10141cc873b0956) (w 0x223c0bb8b7502f6 0x2abc0cc819b032e 0x23b436f4177802e 0x1a9c36c879d0dba)))) (q (q (q (w 0x8c42ba81770036 0x2abc023819b032e 0x9fc1e94177802e 0x240a2815a82f7) (w 0x9dc106803d028b 0x1874169830308f6 0xeac22684471586 0xf1436b869907be)) (q (w 0x1c42181c1970332 0xfec10683630886 0x1472181c1970606 0x1134169839993fa) (w 0x244144443888e 0x2cc420c816b0886 0x2b1416f80530562 0xee41ef844d05ce))) (q (q (w 0x65c1e2827f0dae 0x130c3e587ef0ace 0x15d639c84cf0462 0x110a3a1c19b10e1) (w 0x15d43a1877d1522 0x1ac40cb87390606 0x8c426784c30f96 0xfbc27543038d86)) (q (w 0xc0e181874a8887 0xfec01e814506c5 0x1e2c30e8443041a 0x66c0cb830311ee) (w 0xfcc20741458332 0x1b5c3fd877a8607 0xb7c1ac89dc8887 0x11341738791113a)))))) (q (q (q (q (q (w 0x159c0cb844307be 0x17743f7881b0aca 0x8c426187cb09ce 0xfc41814443899e) (w 0x260418e861c89d7 0x65c4c983b509d6 0x15d613d87c689d7 0x23141d18a45071e)) (q (w 0x1e443c781f506b2 0xb9c34287730e46 0x110c275886d089a 0x206c2b28199032e) (w 0x133c27385dd0fde 0x1ce4361874b0462 0xc0a221c6b10eb6 0x22fc3a94303863a))) (q (q (w 0x1e441ac83030efa 0x1d2c361861d0e72 0x1ac422188f70eb6 0x6640cb84cf028a) (w 0x5dc00b8aaf008e 0x1b5c1a78a02828b 0x10441f443038b4e 0x9e41fb83d50756)) (q (w 0x1ddc500834f148a 0x15943e585cb0606 0x129c3f784c31062 0x1ccc3aa87870626) (w 0xc0e5f086bd0e8a 0x88c18183fb1609 0x4941eb87768607 0x6dc208880b0242)))) (q (q (q (w 0x12d41ef82210446 0x14bc2ee84710ff6 0x133c28184e70f7e 0xfa61ac81f50462) (w 0x5ac2ca80b90be1 0x129c3c382230fda 0x1e243a2875507d2 0x66c18186bd120a)) (q (w 0xc0e2678231032e 0x12e401b82d117ed 0x211421182a905a3 0x51418182a9960a) (w 0x11c0cb8017155e 0x207c36f414582ee 0x5dc0a286c90db2 0x2abc023819b032e))) (q (q (w 0x14c0c24145802e 0x484272815d02ef 0x7b4281822301f2 0x23dc11884cf040a) (w 0xf6a181c0bb17ea 0x22741f983e98272 0xc4c1ac834504f2 0x15943ad878f0f22)) (q (w 0x2ec5fa88f70fde 0xc0c118874b099e 0x127419e80dc8607 0x110e10289fd174a) (w 0x11c35883030dbd 0xc0e0a28017155e 0x25b40e1805f0b29 0x1b64482822101f2))))) (q (q (q (q (w 0x2342275c0bb0336 0x17c6382860d10f2 0x18241898a3d1371 0xf5428d46b18c32) (w 0x96c00686fd07f6 0x1ac443c84430012 0x7b40db81210be2 0x81441a88a103d6)) (q (w 0x200a28dcaed0776 0xd6422d8243147e 0x65c267860d0eb2 0x185445f86b08487) (w 0x17c432f82228be3 0x6640cb851b0486 0x2bb441885cb0176 0x2472121c231099e))) (q (q (w 0x2ec3058b510386 0x90e0cc893b0486 0xd6422d881b121d 0x1e7416486dd0fde) (w 0x1b1c36986cb0d9e 0x8c4121801b0cda 0x51418184eb032e 0x5c2678aaf008e)) (q (w 0x51418184eb0552 0x11c0cb8017155e 0x23ec45d87f0808f 0x516281852f09ca) (w 0x1d62121c3fd0cc9 0x1cda164c6b303ea 0x1422181c6af03ea 0x10e17884e70086)))) (q (q (q (w 0x14dc2a8830b0041 0xbdc1f084d709ba 0x17741d187fb05f6 0x139c02485651036) (w 0x133c39484af0fde 0xbde0fa8359167a 0x106c24787ab0841 0xff625b84b908e2)) (q (w 0x13ae583833f1371 0x3b41cb82bd0f8d 0x11c4550878f08f6 0xd3c1ab83510932) (w 0x1c8c3b986850a12 0x27bc1ef87390eb6 0x172c39c82f1087e 0x133c27388310b76))) (q (q (w 0x2fa4107801b0462 0x1b0c00b8aaf008e 0x29ac02b8014872f 0x1a1411884cf0c3a) (w 0x5630e81030ee6 0x83428dc7250f71 0x31439c878b002a 0x2abc29bc04717d2)) (q (w 0x1f0a1cbc397002e 0x14da2f8c35705da 0x5c55783970336 0xf9c3e443978cce) (w 0x4944e343e78a12 0x1b0c1c884e989d2 0x2a410987730d0a 0x140c29787ef1036))))))) (q (q (q (q (q (q (w 0x1a143b9872307ce 0x6ec189845e8723 0x26043c783ab0a6f 0x6c418e88b1081e) (w 0xe3c1c688050efa 0xf7c1f3878b0722 0x543c883590ff6 0x1a143b987230eb6)) (q (w 0x139c2ee80c50d86 0x2a645f488310b96 0x83c00d83970e72 0x2abc11884cf008e) (w 0x11dc5504015802e 0x1f0439a85d506a2 0x7c411f841f023e 0x133c41885cb090e))) (q (q (w 0x47e37e872d0cea 0xe462388aa10e69 0xf7c20d8499130e 0xd3c1d0843f087a) (w 0x48c04188c2872f 0x16c02f81831126 0x1cb433a86fb00a6 0xe5c1d182e7120e)) (q (w 0x47c3f581030c12 0x13942a187ef1036 0x172c27385bb0a06 0x1ca411884cf1062) (w 0xe4425b411f8e66 0x8345d24391935e 0xe541c9838b023e 0x20c42e587290722)))) (q (q (q (w 0x194c37e8231099e 0x16645c9411f8d5e 0x261c23887570376 0x2dfc0f8841b096a) (w 0x140c29780430842 0x20c42e584e70b76 0x196a1cbc231099e 0x13743e084e30be2)) (q (w 0x208a1f3c4cf047e 0x1d541f382450206 0x2a642818543072e 0x1d3c11884cf041e) (w 0x1d521cbc7030cf2 0x12e420d84210fbe 0x139c2dd83970716 0x8c4267820f1532))) (q (q (w 0x1db438b83e6872f 0x133c0f880430cfe 0x23ec10881d8883f 0x93a23bc5030a5e) (w 0x2dfc21f83c106ae 0x8c426782f10842 0x13fc276804e8783 0x4941e0876d009f)) (q (w 0x9140818477022e 0x140c2a18487083e 0x8c426784e70b76 0x1f041a7851c8783) (w 0x107e11884cf047e 0x45c02788750c21 0x107c12284770206 0x2a6428185430782))))) (q (q (q (q (w 0xf0611884cf041e 0x1e1c276c4230f01 0x106c55083250842 0x26bc25b84b908e2) (w 0x16ec1cb83c10716 0x172c26188f309ce 0xe5e11884cf1062 0x7c420f80430d79)) (q (w 0x10a1e0c231099e 0x10e11884cf041a 0x17fc02188750d79 0x150c1e082450206) (w 0x10e11884cf0a06 0xc942108b8d0d75 0x10a1e0c4cf0836 0x1acc1e084b90716))) (q (q (w 0x83c08f8a99072e 0x23cc27385bb008e 0x5c55782310986 0x16443294043899e) (w 0x1abc39983910fb2 0x20c42e587290dfa 0x1c5c3e3411f899e 0x14741c8c67f0eda)) (q (w 0x17c41a7835105d2 0x133c12087c109c6 0x1d521cbc19b0462 0x1dfa20fc60d10ea) (w 0x34e3c382cf01a6 0x65c0cd8397023d 0x13b406943978462 0x11c420d8aa1064a)))) (q (q (q (w 0xe2c4d784b70972 0x172c26188f3072e 0x83c54c841f1062 0x65c0cd8199023e) (w 0x1af2069c4cf0462 0x107c06983c111fa 0x66c0cc811f1532 0x16ec4798043032e)) (q (w 0x8c426784e70986 0x11c1078017155e 0x1c1416787568087 0x10c25784a90f3a) (w 0x54023820f0036 0x11dc17b84e88087 0xfb402483a3052a 0x1fec3f7881b06b2))) (q (q (w 0x133c11884e70bba 0x66c476873281a7 0x1cdc18180d3032e 0x1bec33a872d0d5e) (w 0x1a643bd40d38462 0x1e345ab84610756 0x13ac1ca8aa10f06 0x1d6433284710716)) (q (w 0x106c1ac84b50972 0x159c178842116fe 0x1f2c27385bb0fde 0x133c41885cb0986) (w 0x2a44e4411f8462 0x2edc23b8049024a 0x19e43ac82c90ff6 0x17743f7881b0e9e)))))) (q (q (q (q (q (w 0x2a6267823109ce 0x1c7c3b8868307cd 0xf0c42b42cf83ea 0x11dc0818117009e) (w 0x140c2a182cf048a 0x8c426784e70bba 0x7d41ac848e809f 0x11c420d83251682)) (q (w 0xb3e26784b70972 0x2a4167838b009d 0x23cc27385dd023e 0x8c406984cf0986) (w 0x122c4ed83a2809f 0x12e435e84710716 0x1b041e08b7f096a 0x206c02786b31092))) (q (q (w 0x139c2ee85bb0fde 0x133c11884c311e6 0x23b43aa404f81a6 0x1a0c3e340a98eb2) (w 0xd44174871f0ee2 0x1f0427185f106b2 0x47e11884cf0482 0x177405482cf0716)) (q (w 0x8c426188f309ce 0x2a60cd8197099e 0x66c054895f0d79 0x133c0698a99009e) (w 0x1d42027c20f0462 0x9e413f88a50b56 0x19e41d182b90b1a 0x2a617887570e06)))) (q (q (q (w 0x133c054838b07f9 0x8c3aa40a986b2 0x40c32b860d0152 0x1c143948231167a) (w 0x207c3aa402386b2 0x8c054c1970336 0x1e7438287590592 0x13c25684af0952)) (q (w 0x5c55780150086 0x56023820f0036 0x814021c0bb0b69 0x8c45f4850309ca) (w 0x1e2c28d861c809f 0x814027819b0332 0x11c00b8aaf099e 0x1394021404f802a))) (q (q (w 0x2fa426782010a06 0xe342a840438462 0x137408f85f1071e 0x1dcc391875b0e72) (w 0x8c426782410d0a 0x2abc027804317d2 0x11c107801b002e 0xc7c1a24043802a)) (q (w 0x10fc2dd88410116 0xd6417883e10572 0x74c01b404f84fe 0x5dc07c40d39332) (w 0x7b40908231042a 0x8c428184e5040a 0xb9c4e941778176 0x74e21188450972))))) (q (q (q (q (w 0x1d5a0bbc4cf02ed 0x5dc25784a90a92 0x85447d4177840a 0x80405d81ed0242) (w 0x116a10ac231099e 0x1cdc3998359047a 0x66c0cb84cf0462 0x133c1208bec8573)) (q (w 0x66c118878906b2 0x1d6419287828593 0xe2c25c841b11d2 0x90411e811f03a6) (w 0x133c11884c311e6 0x85415c82c9032e 0x13c09c8750823f 0x382027c7030cf2))) (q (q (w 0x1d5414281d38296 0x8c0f881ed009e 0x2a43ac8729099e 0x12bc254879d0e0a) (w 0x2ec0bb811f095a 0x5c55780150086 0x56023820f0036 0x8e234868708d5)) (q (w 0x12e422a833911fd 0x2ffc3b14043896a 0x11e0cc860f0336 0x2bc26c404f8d2e) (w 0x16a45c985070246 0x1d841ef8b048153 0x12ca08fc7e30dae 0x103420d83ab127a)))) (q (q (q (w 0x1cac5d5815f064a 0x5de23e874d095e 0x1d8421183b516ad 0x1d7c18e827702ee) (w 0x23cc0548765023e 0x130c2b3852f0f96 0x21ec42787ef0a06 0x19ec3ae86b5009e)) (q (w 0x1cf42e287090e0e 0x21e43a684af0e56 0x664307819b0ec6 0x13e0cb80150d2e) (w 0x106c21183250ec1 0x130c47980430153 0x13c05d844310f6 0x6643b1860f10f2))) (q (q (w 0x1c2400b81970336 0x12bc34b872b0b8a 0x1262027c0150e9a 0x10ec21383df13fa) (w 0x2a419287630ec2 0x2a8423884b50836 0x47e25786970e12 0x11e434c83ab0045)) (q (w 0x5dc143840c842b 0x2d943b08bab02be 0x1d9423c82150ebe 0x1f2c47985cb023e) (w 0x139c26188310b76 0x83c34b872b0e7a 0x47e35a874d095e 0x57c1d681d102fd))))))))) (q (q (q (q (q (q (q (q (w 0x5de3a684af1756 0x74621189e316ad 0xee409281770ec2 0x8f63b286970ebe) (w 0x2812120c3ef1809 0x2f140f885a90242 0x108c40785d10a5e 0x9041d583bb0a6e)) (q (w 0x1c243b2823d07de 0x8f63a684af0e7a 0x60c02b88750c1d 0x49410a85a509ca) (w 0x1ad4107872b0e12 0x10a44a889988307 0x1d7c1f7898313fa 0x1d8c11e84790306))) (q (q (w 0x1a5c384811f099a 0x136208fc6b50e7a 0x15c0c0821109b6 0x48c28384fd020a) (w 0x140c5db84e508ee 0x47c43d8767109e 0x19ec3ae80c50d6a 0x1cac39e85c50e0e)) (q (w 0x543a684af0d2e 0xc8c5b14105809e 0x116208fc709040a 0x14142a583af08e6) (w 0x141c26b82ef05d6 0x2a43b18b4d087a 0x1d941898ad90836 0x1a5c383867b0eba)))) (q (q (q (w 0x1fd20c1c767095e 0x2d5c13f83ab169e 0x12e423083950ebe 0x8463958709096a) (w 0x1d7c5638a771425 0x109c3b18b4d087a 0x60c108841b0152 0x1d8432c811f0ece)) (q (w 0x16ec3e588f30b96 0x139c2618831037e 0x1cac39e87090a06 0x1d34257820f0d2e) (w 0x9043af40a98176 0x1c243b083bb02ee 0x278a08fc7650d2e 0x47e214811f0772))) (q (q (w 0x34c08f83fb174d 0x7b422181210852 0x21ec26682050ec6 0x13c08280bb0152) (w 0x542e28709002e 0x512027c0150ed2 0x1d94253875f024a 0x270424d40a98e9a)) (q (w 0x83450083f713f6 0xc4c41885cb0152 0x1d343848765094e 0x11c5f0873d0d6a) (w 0x34e1068bce8153 0x2a634b80a90ed1 0x5fc22f815d11c1 0x16942ce84e51192))))) (q (q (q (q (w 0x49418983ad0d32 0x1c341518988820b 0x4143b2847908d2 0x1d3439e875f0a72) (w 0xa8c25a41058ec2 0x41412083bb08f2 0x41639586970e12 0x224208fc9d916ad)) (q (w 0xf6c2e6805704f2 0x51c17384590c1e 0xa6c4cc847110ea 0xee418983ef01a6) (w 0x7441d58be10eca 0x11c3b181050846 0x2a425e8933099a 0x1d342e28709002e))) (q (q (w 0x13c36886970e56 0x11e00a873d0d6a 0xb82054c7090c2d 0x101c0bc841b11f2) (w 0x159c05483ab081a 0x12ac26188f30fde 0x65c18e872b0ec2 0x159c3e587e30ebe)) (q (w 0x2eac25587ef0986 0x1cf4395874d0ec2 0x183c0cd8763032e 0x108c02140a98332) (w 0x2a43b485c30e12 0x66c0cc87630c1e 0x106c3f34043832e 0xeec206840702ba)))) (q (q (q (w 0x2f3459340a98756 0x12ac5d580a915c6 0x1d7c3b4874d0ec2 0x23cc0348121024a) (w 0x1d343b084ab0986 0x1ad443d80430ece 0x13943f0817e8153 0x1e840e8876281a7)) (q (w 0x169434c86d70756 0x1d7c092876901a6 0x34e021873d0e56 0xf5a082c7090225) (w 0x1d8c21d83df140e 0x484082841b0846 0x1d9c27385bb00d2 0x1a5c35a80d30086))) (q (q (w 0x2b8c05c80e08087 0x29dc0a681591802 0xed43848105084e 0xf5c09d8b4480d3) (w 0x129c3b283b500d2 0x34c3a687090086 0x1da434b86d10d6a 0x5c023887b0152)) (q (w 0x13c36886970b8a 0xeb44654043802a 0x1343af404784fe 0x6dc3958761008e) (w 0xc4c25381ed0242 0x8140f581c50eca 0x1cf43a686d10176 0x238c5f983b880d3)))))) (q (q (q (q (q (w 0x1a407c80270022 0x81445081eb038a 0x9e05d86d10e12 0xd3c1008bdb01c1) (w 0x1d7c5fa876501aa 0x2ec3a6872b0e7a 0x2ec013887b17e6 0x171402786d10086)) (q (w 0x136200ac017002a 0x1bb4115401781ca 0xba42a340278cde 0x5600a80268087) (w 0x117a013c2910f8d 0x48457b404f917e 0x2a605d80f880d3 0xf2a069c4630935))) (q (q (w 0x246c5704105942a 0xf744da81ec8227 0x290c3f9845e8277 0x129c189883f0b96) (w 0x5de0928b8e828b 0x60e3bf8baf0f05 0x6fe3c184ab0eb1 0x1dfa108c4cb0f15)) (q (w 0x7b210ac6d902be 0x2eb4344422b8176 0x9060878b20847b 0x1b7a143c7b113e5) (w 0xd6433242a397d2 0xb2610389f28573 0x25ec25b4015802a 0x18f408086f2859f)))) (q (q (q (w 0x129c25786da85d7 0x1b3c254875685df 0x12bc31342ef85de 0x25ec4d742f78c66) (w 0x129c31f431f88f2 0x12bc35343238c66 0x13bc28343978d66 0xbc4481405180a2)) (q (w 0x1d432543c185ce 0x91c079897887cf 0x182a0fdc1fb0492 0x1bd21f6c63101fe) (w 0x24c04f43fd9462 0x1bc454987e8883f 0x12bc25583fd0d8a 0x1edc3e1858908e2))) (q (q (w 0x25fa213c6e90752 0x1b12024c4e70092 0x12425784a70b1e 0x1b9c1ad86e9084e) (w 0x53c0ab86f70782 0x18a437281f10406 0x1260fd8175002a 0x7b407980f700fd)) (q (w 0x6c41e0814d02b2 0xbc417986f30c06 0x1bc2213c6e505ce 0x12bc25586c50226) (w 0xff427389b10dd2 0x1ebc57341138dd2 0xd2c521832504f2 0x1fbc261856511e6))))) (q (q (q (q (w 0xfaa1fec6e7095e 0xfae11080eb0386 0x267418f8a450de9 0xff4063848f0dee) (w 0x108c379843907be 0x159447983250de2 0x1b1425787ef0986 0x12e4238841b07d6)) (q (w 0x17742dd86e5096e 0xe341c7838b01f6 0xea432686e90746 0x1b9c1ad81130b12) (w 0x543148049084e 0x2732024c1fb02ea 0x155c46283890156 0xa3c0e286f50626))) (q (q (w 0x19bc37285910442 0xd6c37486e30dda 0x15e43d3864d0dce 0x16242c584b713a2) (w 0xd6c3db83a908e2 0x1f32063c4c10dce 0x70c45680f900be 0x180c110822303c6)) (q (w 0x18a406380fb01fe 0x5540f887f9002a 0x55c1e082030dee 0x4ea063c6e5029e) (w 0x169c1d586ef0272 0x16242c58841028a 0xfac32641138626 0xe8c07d838b13a2)))) (q (q (q (w 0x24ec37a81130752 0x18a41ad86e90dca 0x1fe406384270dce 0x5d400a81fb0092) (w 0x190c1ad874a8093 0x44e1ad8638818f 0x4ee39480570c19 0x27a0a2c0750dbd)) (q (w 0x27e07480ed0676 0x12602481fb0df1 0x214c53283ff06e5 0xbc43e140e9974e) (w 0x1e2c178873881db 0xa3e27388bc82ab 0xc7e36584af0e51 0xf84147432585e2))) (q (q (w 0xf06178862e8677 0xf5a1f5c09b01b1 0x199a1fec13902a6 0xd6c3a2442784d6) (w 0xd6c36644398c7a 0xd6c31944438c4e 0x1984284865288b7 0x11de11d804888c3)) (q (w 0x16541f08075051d 0x122e2c285db105e 0x2e6224cc1750f25 0x90442e44d98176) (w 0x8e603a82388483 0x2f4a26dc00d0b5d 0x41c59844e9899a 0x13b625585b089d7))))))) (q (q (q (q (q (q (w 0x2d2a277c4cd0fd5 0x8c445544fd898a 0x93e1df824e89ff 0x2d8a28dc4a71541) (w 0x129c29b45498406 0x163626387b68a6f 0x24e22c7c2371071 0x8bc5db45998996)) (q (w 0x16a60868bc68b3b 0xdda023c4a5008d 0x132c5eb437791de 0x136e00784da8b57) (w 0x13ba2d7c0751725 0x131c4b944ef8462 0x108626684208b63 0x2822cec4c90b39))) (q (q (w 0xbcc17040a1846e 0x17461398b428b6b 0x94c38d8a450dfd 0x180407f86268bab) (w 0x18ec25686268bb7 0x1804257860c8be3 0x185e12f84688c23 0x1b32329c3ad16d5)) (q (w 0x9fc3a8465b96b2 0x1bfa32fc34b1486 0xd643a545b38b66 0x4fc4448b328cff) (w 0x19fe33f87688d0f 0x1ac636a84af0ea1 0x1e243a283590ec5 0x1b5e0d0824c8d9b)))) (q (q (q (w 0x1cb636884ad0ec1 0x2f223a1c13116b5 0x3fc301405d80ba 0x2b6c0818b0a8ea7) (w 0x1b1408086268edb 0x1bcc118869e8eff 0x1ebe0068b768f27 0x423dbc4ab0dd1)) (q (w 0x1f6611087c98386 0x209a3efc7530c51 0x1f623f1c82f095e 0x59c10e47e78e02) (w 0x1b1425786e8843b 0x1b6425787548fd7 0x1fce19e80ee8fe3 0x13fa3fac27f0e69))) (q (q (w 0x117a3fcc23112c6 0x2faa401c11b023a 0x97400848058626 0x106610e81670832) (w 0x290c1a587f50ef1 0x1d0e0d287428feb 0x2462013c0271489 0x4c40c7481f83f2)) (q (w 0x22343ec4823834a 0xa8415280de906b 0xa9657386e481bf 0x20e608181010bf1) (w 0x1bc437283ad0459 0x1932429c6f50dd2 0x13a435e421f843e 0x149242bc6af0bfe))))) (q (q (q (q (w 0x3c5424525836e 0x1aa2436c26104be 0x40c304487191aa 0x1ba243ac72b0dca) (w 0x185243cc60d0206 0x2a2c37446158206 0x1bc4080863a911f 0x226e0fb87ba9123)) (q (w 0x183a30ac6150ec1 0x20e641c863501fa 0x26fa450c1af134d 0x24844d348ab87f6) (w 0x6844d348ad8412 0x179602b85e49163 0x22f639482f10ea9 0x1aa2103c2070dad))) (q (q (w 0x1f0236bc8710b42 0x1d82465c74d15fa 0x6ac18e48919122 0x15561388554863b) (w 0x234626584cf0de5 0x1f7e41c87df0dd5 0x1cda276c15f09d9 0x1d8246ac72b098e)) (q (w 0x1a240af88d9098e 0x131c3a648e1841e 0xbc417548e38eb2 0x23b61998a9e91d3) (w 0x23a47cc88d148d 0x15e4170838900aa 0xbcc1d3858910d2 0x5040304055856e)))) (q (q (q (w 0x23e09a890080c3 0x21821d3c1650021 0x1af22bcc2d5059a 0x1da247dc777024a) (w 0x12ac31942118422 0x104425a48ff8c76 0x21360a7884c9203 0x7b216ac2d5130d)) (q (w 0x1e1a481c13115e2 0x185a483c4cb175e 0xc4497461784c2 0x243e09286c28063) (w 0x10fa48dc14d031d 0xda42a8424f849e 0x42c331436586ca 0x16ae2d5824486d3))) (q (q (w 0x24a248eca2909fd 0x161a494c54309ca 0x64a497c0b9016a 0x217c36d493980ce) (w 0xcdc077493d80ea 0x254625e89c2866f 0x70623a85230381 0x1f1a291c33513d9)) (q (w 0x241c3c642fb85f6 0x92c37a4907898e 0x1d40b0885292bf 0x169c2b988f30982) (w 0x58637286e90dea 0x5408685a910bd 0x147c375835b0c52 0xadc13f80750d8a)))))) (q (q (q (q (q (w 0x1240b045a78dca 0x424110885f038a 0xe34428864d0a22 0x1b8437684bf0736) (w 0xba420080750d8a 0x5862d386eb05da 0x4340d5889910bd 0xd6c31480150f62)) (q (w 0xe242be883f068a 0x1bac17886f302c2 0x1d436286e30982 0x5862d382b704fe) (w 0x14360b0850d0c05 0x17a40ae89af10a5 0xd642b082230dee 0xbcc37c851f0ca2))) (q (q (w 0x1d436284c10dd6 0xe2c13f8401056e 0x169c0b086028b4f 0x169e4ad86ea82c3) (w 0x5860b0850d0ce5 0x12434581671205 0x16a652186e88a1b 0x582339c3ad0ddd)) (q (w 0x4f43e448538626 0x1bc23e4c1ed03d6 0x1b141898161165a 0x245a0b0c6e500ea) (w 0x1bca48bc09500ea 0x23d24adc6030356 0x3cc42f496382ca 0x1a2a4b6c0750d8a)))) (q (q (q (w 0x3dc375804912c6 0x20ac03a86c5097e 0x245e4b689170182 0x152c0ea80490471) (w 0x179c1c6838f10be 0x9ec2bd85890712 0x16d428f856110d2 0x1bb456e86eb05e6)) (q (w 0x1b1426084bf0dc2 0x1ba418986e900ea 0x1b1425f850c8473 0x2172286c6eb00ea) (w 0x1bc448b850d14c6 0x1b143748239056e 0x4fc1ee423980ea 0x1245e1868a8a1b))) (q (q (w 0x217c48b84bf0dd6 0x15c603a86c50ae2 0x143788b111245 0x1bbc1dc885302c2) (w 0x114437480750d8a 0x1bb60a08b108bcf 0x2b7437582f30a3d 0xeec15b83dd04f2)) (q (w 0x179c37685310de2 0x8e40298a5f0d16 0x1d436285710c06 0x1b94374831308a2) (w 0x1bac024868a8473 0x25b642e84bf10a7 0xee42f3806502c1 0x1b9422886e90dde))))) (q (q (q (q (w 0x2b8c0c6822282c3 0x179e03380750d8a 0xeec10e80f510bd 0x1d43628adb0bce) (w 0x8764b6816108a2 0x1bb429883bb16a5 0x1b144b68161043a 0x8e437b845100ea)) (q (w 0x1b140998b10843b 0x26bc37c423980ea 0x1522f3c21d0dea 0x15626084bf00ea) (w 0x1d436282390a61 0x25b4510881892db 0x1d4362885d02ce 0x7143e7892a92db))) (q (q (w 0x28823e7c0750d8a 0x1b1411c8819031a 0x180a11cc85d00ea 0x1b8433780550346) (w 0x26ec37940558dd2 0x4240d2841b0c06 0x65c37c864d0972 0xd6411c8af50326)) (q (w 0x1bd42f386f70dd6 0x217c42e80fb043a 0x245c03a86c50f9e 0x1baa084c21d0dea) (w 0x4c4429421d8092 0x12fc10e45e7897e 0x1a2c56d8aea8cdf 0x179c50581ed0cde)))) (q (q (q (w 0x179e48b80750d8a 0x1bc437582b71049 0x19c0a0853115ba 0x4241c584c1097e) (w 0x1d4362885f01f6 0x58437483130dca 0x8ca337c5e710ba 0x1d43628b110a62)) (q (w 0x179c42e86f502c2 0xe2c43586ea8467 0x1b1442f80fb0212 0x15c430186e900ea) (w 0x1bc22b8c5e70dca 0x8cc029857114c6 0x1bd403a86c50cde 0x2bca2b8c5e710ba))) (q (q (w 0x19be2f3885d00ea 0xfbc37587950de5 0x5041ee83d704f2 0x3d411947cf8dca) (w 0xe242bf88210f9e 0x19bc37883bb056e 0xc4c0b085710dee 0xe2c37484c10dea)) (q (w 0x1d4362885f0212 0x5862f3885d0dca 0x8e457a80550325 0x3ec084838b0dd6) (w 0x179c42e86e510be 0x15603a86c502c2 0x58402a896d0de1 0xd3202ac6e70bce)))))))) (q (q (q (q (q (q (w 0x137c41f81df00d2 0x4261fd844480d3 0xdc22a814f0051 0x234408486e3006f) (w 0x58643d89330dd6 0x13343b1810910f5 0x21ea084c161099e 0x1d8c3848933006e)) (q (w 0x5842678109099a 0x12840148372806f 0x111c0d2814f002a 0xf6c3af410987f6) (w 0x2720b0c27904fe 0x24cc384887b0b36 0x1bac2668763006e 0x2eac4d98650813b))) (q (q (w 0x1d7c1d6873d0e9a 0xeec395829f07aa 0x11fc23c82770eca 0x12f41738441013a) (w 0x10a4384841b10f6 0x13343b184230ec2 0x27649980370dd6 0xf5c5bd89cb0ebd)) (q (w 0xfec2268147029e 0x1d8423c87650776 0x1132119c74d0e7a 0x8cc11cc3fb1596) (w 0x8ce2668763018a 0x8ca220c7090731 0x18d404e84230836 0x13343b184290882)))) (q (q (q (w 0x21ec49980370dd6 0xf54573409d8e56 0x20f41a5423384f2 0x6dc220c27903b6) (w 0xcb429c846d07b6 0x228c056827714ca 0x52410189410d52 0x2e9c23c81f1029e)) (q (w 0x1b8c2118429097e 0x133c01b893307f6 0x2741ad887b11a2 0xb9c58386e488ab) (w 0x24cc46884230de2 0x29142b98821006e 0xd6c26784550dea 0xf5c3394571813a))) (q (q (w 0x1134238814708b2 0x15bc46485710472 0xfec37884bd148a 0x108c1dd835b10f6) (w 0xc4c499803711a2 0x27426784550dea 0x116411986e488b3 0x108c37484550776)) (q (w 0x234401b893307f6 0x27426786e710f6 0x10a437183990c52 0xdc04e88d1099e) (w 0x291201bc87b1266 0x6ac03e409d8aca 0x8ce16682ba80fb 0x12f409281bb0b91))))) (q (q (q (q (w 0xfbc54842cd897e 0x18a405686a888ab 0x15c64cd887088b3 0xeea2cdca911301) (w 0xfec4398977141e 0x179e189834c8b93 0x72168c42305a1 0xb2c5ab466f90ba)) (q (w 0x80c5f246738826 0x260414f83d48f9f 0x11c425b87389033 0xc0e18186e490a7) (w 0x4ba21ec19f0879 0x15941a6486b979a 0x21ee0cd89ac90e3 0xc4c468caa50bdd))) (q (q (w 0x19dc39f8050922f 0x287c25040518566 0x6b4125467783da 0x130a499c0fb1257) (w 0x2e45bb4925924a 0x18c400a806301f2 0x6c373873d0202 0x24ce07d87011266)) (q (w 0x19544b6c1150029 0x1cf408183ed0dce 0x2b321f6c9330c16 0x1132052c0a5041e) (w 0xac146465587e6 0x24ce00a83728057 0xaa4b9c2f10751 0x19540c983d9053e)))) (q (q (q (w 0x64a015c3f3026a 0x159c3f749798dda 0x2b643cc85c89303 0xfcc40784230972) (w 0x24924c1c3bb0772 0x8e2492c4ab056e 0x1aa23ccc9410f32 0x217c353485790ae)) (q (w 0x84c22f498980ea 0x1bd425386e88427 0xd441ab8550932f 0x12ac4c08650933b) (w 0x14ec2ee89588ca3 0xea44258a4292b3 0xb5c2ae49a186b6 0xd14134830f0632))) (q (q (w 0x12b443488410116 0xea43e18589095e 0xd12045c07504fe 0x49c1e942698a8e) (w 0x1c6441a41278766 0xc3a09ec13d061f 0x19c575430f800a 0x4f40f68a0b0b2a)) (q (w 0x594467413d861e 0x4f6111813d0e32 0x5fa187c86f1489 0x7dc30d43198336) (w 0x69453d455d8bf2 0x1b6c05689a08e33 0x21be36786d10c4e 0x95412c84070e25)))))) (q (q (q (w 0x1e61658078934b 0xb2e4228153101d 0x23024d5c19b087d 0x88c17749b38216) (w 0x2bb453182ee936b 0x6440a385309383 0x2aa417749c382ce 0x2b4a4e3c76f0d02)) (q (w 0x1d324e6c10101fe 0x270400a49d1911e 0x1f6409b8ab693a7 0x24fc4e384a70e0a) (w 0x16aa4ecc2ef15da 0x130425e82f10336 0x276e11984128b57 0x277649f84230972))) (q (q (w 0x3e23dac2f10f69 0x21044c749e381f6 0x271c25389d093db 0x3ec12489f393a6) (w 0x1d5442c87f693ef 0x65c0d7860d0276 0x4ee2608247035a 0xb2c56c802905a1)) (q (w 0x265c2c787550846 0x1cec1ad80ad0276 0x27dc11081b70e9a 0x276435989b502ba) (w 0x271c2538aed11ee 0xbbc26089c1003a 0x9dc9d30646 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297269463525507078),(10,1425561),(11,14942272563558670942214),(13,12886425686),(14,11677450286),(16,846849518089030855946956030024),(17,1099011914909302966),(18,127242025229758921382625287),(19,465525387628749518235464580135478538813474),(20,136903225057464),(21,1085494518957342895),(24,109413756493959),(27,1572993),(32,954875284208885897),(33,16617317566374386972368890594213511174),(35,284758551601733291994249576486),(36,824229107063062575),(38,127005942538390),(39,13651432854753314095186),(40,50033551073355),(42,12885426239),(46,1058442681200550027),(48,1040428282691068039),(52,8539466439743022005193428015923222),(54,2892087),(58,516155),(60,7564079388915934544008),(61,8892389116999019921579),(62,8892267488468502978702),(69,11693284381335993437091556119155030637781149024279),(71,136904701427887),(78,15827824379233628250182),(79,87971467559058),(80,255041945181199821217651351566),(82,1491030),(84,100616052613262),(94,297269463525548038),(99,138548666441817),(105,9187573050975391776947),(106,316947410474810426097557692478),(111,7416487435122425118868),(116,9335174031210079256728),(118,316949526463956654770031673376),(120,93698650647388621143105574),(130,886441541578812005919631360070),(132,1121528814205829329),(137,8486186877131357364311),(138,106114617417881),(140,2435231451799701569542),(143,132506990764258),(147,886472062269703258505560317959),(149,1324087980348203014),(150,1324114368627269638),(151,1040455770481934478),(157,16241852539),(158,1080966727188471920),(162,16912957503),(170,138554572021841),(176,8560036900521772703815),(177,163834346553387),(187,108203104088588605979025455),(189,13208332681419566997542),(193,1053948423730757738),(220,12953296953),(223,136355146326136),(224,4317051569788936413202),(232,139104396075234),(233,7969822193993922060438),(247,133602945056915),(253,1581239),(254,9298226493270062104711),(255,38690127715161159886159914),(259,106114617442457),(261,1121523865061171353),(264,16913399937),(265,13651140116928103333947),(266,8855491099955487432747),(270,864791742359535663),(271,864776900026572833),(277,101167352037529),(278,109412288162616967747461162),(281,14832722058),(282,111830139842387969061904471),(284,136905574195408),(286,102266796621887),(288,100067236323391),(289,1116992773615525945),(295,7464243683065815785373643538038818),(308,56826525286097205461726660409856114694),(309,12953518237),(321,12322888955985366491143),(322,1139547061341741273),(323,12953264191),(324,1751929944948400134),(325,15436677319),(326,13423403142),(327,38690127778214854143754296),(329,163354646046384696539016463816118745096239),(333,1121528814205984944),(334,12953321625),(337,16912957563),(338,126456722677824),(340,139104396075184),(343,113652751997893262736949304),(348,1116978476005138519),(349,13691871370),(352,1504253408134668358),(353,132506990354608),(356,1581209),(357,139104396075216),(358,21436154476303134535663187721095340074),(359,1139547611298463896),(362,1139547611231658189),(363,8296332496021207130562548075782162),(364,529536854514479726879297405104746829987855),(373,8855301930079440609313),(375,16241868923),(379,102264782938136),(381,279804675603033005060243603490),(383,1040432681274720431),(385,1116998272918601785),(386,316949526094981240349438492694),(391,302092129597557493177158025286),(392,9335137998014409965762),(396,91278068637833224842985510),(397,133605830836370),(398,1085494517279613073),(399,12483256398),(400,227057742012475),(402,837737158240116817),(407,14832787602),(408,8634116660276386717862),(411,120960843423901),(413,316949526759176625790363615288),(433,76171514199765411928932528),(434,123314123386405014953541657),(435,127008761127095),(436,133053860290674),(442,16644776088),(443,62476312249936261170533370821792563266),(456,1080925488857841736),(459,102266796204086),(460,1121528812058198169),(467,7158178969948368552070),(471,194620672491619),(472,194621209362531),(473,194621209395299),(475,139104933011672),(476,16242229475),(477,16242262243),(480,684609272277508120),(483,1139543209359646895),(484,12953452697),(488,7158165463547801387146),(499,12483526719),(500,127558852591799),(501,55616491367525793297227912),(502,704545),(510,127008761110705),(514,128655075270710),(519,1094503917638443208),(524,71032730672954528108724358),(527,116560246276245),(528,111225344855148633803726895),(531,16913014968),(535,29319661219450040407744537),(539,21270122686145944710783477134066647072),(540,1080947480969617497),(542,111225898279994890608189457),(544,492726735213625594044070903830),(545,837753100084912186),(553,1819521877275213875),(554,136905372786883),(556,7084369463005371957271),(557,684600475714789463),(560,72541305110521234890358846),(570,204517015437396),(571,869295341987176495),(577,9298262511619103187123),(581,337599989490859269897237404605288458944568),(588,1080969473349263407),(609,233105056022590),(616,1751936541212688390),(617,2454451367623817491130021256298518),(618,6711361570),(619,26039058466),(620,100615448510488),(621,1597526),(622,27448344610),(623,3449143),(624,2596428235151315392007591835336736),(625,38690127670121865480224800),(626,3547439),(627,227057742069822),(628,13577312602188029632529),(629,86321931640974),(630,264948790484262719457119920175),(631,11806425149669892284448),(632,3514641),(633,3350807),(635,3547417),(636,1914087023149891622),(637,3350811),(638,13577348635934797389872),(639,96718788228417968880746513),(640,12064621030353373036610),(641,237503102533694),(642,3187043),(643,27112800290),(644,36876406899306595483246654),(645,3186983),(646,1040455772025577647),(647,3350823),(648,3186987),(649,96718234826095207838384153),(650,3383599),(653,111829918476942290041921591),(654,136905372663961),(655,26599578134329822517215302),(656,1751962931102638098),(657,16980320469),(658,93698355499481792522690582),(659,36876702047209575275806752),(660,105564793913407),(663,3547447),(664,1058448728514674830),(665,1581142),(666,3350845),(667,111829881506892948957519927),(668,15705358563),(673,3547457),(674,30226576990133590396829762),(675,247615514129579597174357114886),(676,1139547609419432119),(677,14942313105852063088706),(678,124804368777350),(679,80273610948643),(680,15052993570294320398402),(681,80273610948709),(682,14832705692),(683,2596433184796295188168745448374294),(684,12282175623),(685,454634856505781752285016908601761049657410),(686,9150269686871960772624),(687,1349335297463611990350640413746811213680492578),(690,3514711),(691,3514703),(693,12618036865563303231567),(694,240186966904296145429062623246),(696,1116998272919207993),(698,247614305093061503704348770338),(700,1058467422225785007),(701,3416411),(704,3514715),(705,1094477526137757873),(706,1035908187906162790),(707,1089951383434608754),(710,36574286124865180886564896),(711,279794095952431733781381193750),(712,1139532215182966941),(714,1080944184179867760),(716,34155991763778151360233489),(717,127558852821192),(718,4501550525277861707808),(719,2089328376143321542761969745133590),(720,38690127512476085635137558),(723,864774697312247872),(724,103370241644737440403423254),(725,5131754197129270249089962047037472),(726,2973999),(727,11437499272096421175318),(728,12987052816778052313120),(729,22951780374),(730,12322861933837510909966),(731,34088149114895),(732,85771705991302),(735,16980344949),(736,316949526759059509657848922137),(737,1085496716571312273),(738,105564793995327),(739,3383667),(740,1139547611097522392),(741,3449203),(744,14295900304),(746,1540364119575298115),(749,6862873421734660751393),(751,316949224343182217754622492704),(752,1053922586415644778),(754,44131105699797614385815567),(755,12618090910408099020822),(756,3416427),(757,36875816580976038073843737),(758,9335142504913780211913),(759,228707009511486),(760,1053944577587634200),(761,1544791853705740358),(762,16617195862012337906097615703833329682),(763,122408203798455938494070850),(776,102264246067216),(778,1053921484755968033),(779,16376553667),(808,316944992623171196288982704190),(809,2474738730197105543031256487706646),(810,132506654998704),(813,1116994972370542650),(815,103371643597287042329468950),(823,105565331505198),(825,129758144512209),(827,9187523493234663153830),(831,16912425049),(835,1040432681274704047),(836,12483674158),(844,108202661326189092844003375),(856,126456320450662),(870,136355548889177),(875,41209962542632411384679149925575311382),(886,8523238031402606903359),(902,134156727894228),(908,132506654728362),(918,128655343706208),(929,132503433502859),(937,7084198295981418356761),(950,7084337934513203847201),(959,7084387477404552478753),(962,16913350779),(969,1080969475363045439),(970,12322934001327489499206),(971,12323542065895017365574),(972,1121530463808889026),(973,3383655),(974,15704998011),(975,2941231),(976,1117019159009239136),(977,2810177),(978,9298280541961001042096),(979,3449209),(980,4888645085047202400040100240490528),(981,3088753),(982,299616552525258935523852427281),(983,842269347720290438),(984,12416393279),(985,13577312604388730871887),(986,299615645461932311582263738393),(987,105561371533376),(988,9298280541961001042065),(989,38386042693122816755359914631568482326),(990,15975159621249294188566),(991,38690127778221451213520952),(992,38690127670121866017095712),(993,38690127670119666456969248),(994,3088743),(995,3689727158896883679266),(996,58639802162356030840946826),(997,3481959),(998,7084333430913241235519),(999,1121502972125511855),(1000,12282380438),(1001,36876702132791713634910270),(1002,129205167079599),(1003,1540294300922478614),(1004,873801144329126022),(1005,38690127742186056587919408),(1006,91277699689437103546294314),(1007,105563317993505),(1008,1531947),(1009,837749804301860987),(1010,103372086837106047573483566),(1011,842273744894345302),(1012,133603213631658),(1013,105565599522880),(1014,16308986003),(1015,235304079278142),(1016,131953878589552),(1017,134704940097693),(1018,103372086837060417840930838),(1020,38690127525986883980230673),(1021,113643491624268673533354039),(1022,105565600006207),(1023,38689205287875036433350678),(1024,102266258858047),(1025,1666398940054568995),(1026,916112505551912728359462428722),(1027,8356652372349728709480075435048992),(1028,8965991420966902775942),(1029,11437526296992653131814),(1030,3023207),(1031,1139543212648366288),(1032,1044962122311065775),(1033,1139547611231568050),(1034,1139543212648317130),(1035,80273610948694),(1036,1044962122311278786),(1037,3514721),(1038,2892097),(1039,113643749955257344492838937),(1040,3481935),(1041,132503433502890),(1042,2596450515956845183492593700913184),(1043,80273610948698),(1044,138548264124550),(1045,864771402066083904),(1046,80273610948704),(1047,837749804301860922),(1048,230906032767038),(1049,1040432131049119914),(1050,873801144329429126),(1051,3383607),(1052,83572547919905),(1053,316932297130984129881297854486),(1054,2810167),(1055,3449175),(1056,3383639),(1057,819735405792378934),(1058,1139543212648169648),(1059,1040432131183337622),(1060,136351656386614),(1061,2892119),(1062,139104933011633),(1063,1116998272918749241),(1064,14315123807345938333762),(1065,14764908622),(1066,136903694680231),(1067,111230030706492458335535158),(1069,1058448728581857446),(1070,105565331505215),(1071,102816552321087),(1072,1062978718233223343),(1073,105565330866239),(1074,132504104665263),(1075,1094504467595583658),(1076,3383631),(1077,127008761045158),(1078,133603750527158),(1079,4908803683722222307753427508584480),(1080,1932092074401251350),(1081,1139547611231748312),(1082,105562780581921),(1083,16644964481),(1084,864770299802632225),(1085,316949526463812525286761029664),(1086,132506654916783),(1087,136351656714294),(1088,2941271),(1089,1044962120432017583),(1090,1040432130981970062),(1091,1089997560506671187),(1092,15503745190),(1093,132502896590993),(1094,12550791307),(1095,864774697849143329),(1096,1053947876122378273),(1097,80273610948686),(1098,1053905541636317280),(1099,136354877939814),(1100,7158178974896976429231),(1101,38386042693122816755359914631501127702),(1102,138553900851271),(1103,102816686727315),(1104,136905372475552),(1105,132505715417264),(1106,3481969),(1107,1089998115900424375),(1108,12953526432),(1109,136905372663991),(1110,136903694753952),(1111,132502963200105),(1112,136902151102624),(1113,1135039612953501872),(1114,12550856851),(1115,1035927975893524519),(1116,12550750259),(1117,12549775403),(1118,131947905630289),(1119,1531955),(1120,1581216),(1121,450396248902615046),(1122,113643749955256794804297784),(1123,13872496542762679066649),(1124,3416435),(1125,614064203389609944866364047392),(1126,6789199044230358679700),(1127,106664910053514),(1128,38690127755702902918201394),(1129,129205167136943),(1130,16644055118),(1131,16174817464),(1132,9150639005139001606187),(1133,9334989346784066486350),(1134,113643749955257344559865881),(1135,13208332681418425950255),(1136,9150638998538911440939),(1137,16644055130),(1138,131951059804241),(1139,1139543212648317098),(1140,72542633411202530060918817),(1141,1139544862318485724),(1142,1139544860976160924),(1143,1693423836756484184),(1144,16979501149),(1145,3481963),(1146,11745443982),(1147,16913416315),(1148,1094481374629716102),(1149,8855473083357954695207),(1150,1139543212715163824),(1151,128653062004760),(1152,1139544861915766955),(1153,100617059385494),(1154,1080959577744744497),(1155,1089977221353717857),(1156,11437733460926311882774),(1157,648571678695759951),(1158,3449191),(1159,1135007168568090663),(1160,16175169744),(1161,1103501219409182857),(1162,9298280542513307254996),(1163,316949526574718185655385964594),(1164,113643749955257344492765209),(1165,128104917229738),(1166,2596388616234354981376979225542673),(1167,9298262516566905512115),(1168,136903694680241),(1169,129204361674891),(1170,38689611206323248063561770),(1171,684627416971264024),(1172,71948177324236739686803869238558982158),(1173,12953321617),(1174,136905573728361),(1175,1089955232597753970),(1176,132506722107577),(1177,119311240331438),(1178,14564253830),(1179,12987016787981636993041),(1180,96768768655495),(1181,16308986039),(1182,1089971176120139839),(1183,15772115083),(1184,16712106200),(1185,35365286531782856464203842),(1186,1094498968359362743),(1187,38690127647603317721874494),(1188,2028466290842674116885172300431366),(1189,127007620407462),(1190,1099011915513651410),(1191,100063276326966),(1192,124528694463667648135364664),(1193,1121528813870252208),(1194,316941969755201819257287737366),(1195,132502963167313),(1196,8356949506672030896337829201444889),(1197,7084346957653296545808),(1198,1094477526137757862),(1199,1089967877585256512),(1200,133606435250374),(1201,102816082411659),(1202,13208413754460270772294),(1203,132506655146167),(1204,100617193570454),(1205,84122707042446),(1206,12953297049),(1207,1589814654229102662),(1208,316941969755170293510409076768),(1209,106390195001530327132397600),(1210,136904768684199),(1211,136904701657304),(1212,8523238031952899588159),(1213,1121530462466408600),(1214,132506722107537),(1215,15200693630821462638672),(1216,184176788586558),(1217,1139543762806792386),(1218,100949475365906288218857546),(1219,139104933011692),(1220,100066296062006),(1221,626464155521397212254109679672),(1222,316941969902775771846964092950),(1223,12618009843415447429145),(1224,136905372598417),(1225,138555110088899),(1226,826981124880988234435349045318),(1227,133053792870464),(1228,1121528814205984976),(1229,1116992773347090489),(1230,123314123386405015691821122),(1231,116560246309013),(1232,2596433184796258276661797782233110),(1233,864786796167815192),(1234,1630431716156735555),(1235,136902151110816),(1236,31133529501159257752748050),(1237,111225898279992691584933935),(1238,38690127525990183119224864),(1239,139104933011676),(1240,133603012305043),(1241,1581213),(1243,824254399454986286),(1244,38689574245281106435366974),(1245,34156139337730741036646417),(1246,16617195862012337906097615151594356742),(1247,136904768684215),(1248,16241778811),(1249,129205167054990),(1250,103674724075314193145274424),(1251,16241352818),(1252,4132543606553617956898),(1253,284758853980834210783664201807),(1254,73146543022279771713445913),(1255,136903694680181),(1256,105563317551137),(1258,16980475997),(1259,103375480398456633684475911),(1261,1062978719844114570),(1262,1139543212648317115),(1263,1089998115900416135),(1264,139104597450957),(1265,10067492897),(1266,100617059180686),(1267,824254950217531534),(1268,16644776141),(1269,1094504467595583690),(1270,15237447501882203758617),(1271,10738704477),(1272,132505110683753),(1273,133053792870433),(1274,931043344366741608341088960596),(1276,136905572950073),(1277,1044962122311344322),(1278,1121515617918664857),(1279,1121502421899804825),(1283,130307900334267),(1284,38690127755702903992107070),(1285,842273746773524627),(1286,136904701575351),(1288,1751936542353670150),(1291,6715398552734161813527),(1292,16979435613),(1293,14765236257),(1294,132506990731457),(1297,139104597401805),(1298,10738581527),(1299,10737606671),(1301,136128068501605072126751667837006543773702),(1302,1121530462130856089),(1303,1540364119910842390),(1305,106114684551321),(1306,100617059221646),(1307,34156139369260888915304480),(1309,12655015937498684211250),(1312,1121528813870317752),(1313,12618090910408166268950),(1314,12618090910408166268998),(1316,93694961032856553415557145),(1317,76473745654662473696542925),(1318,2974031),(1319,136904701575361),(1320,16711688368),(1321,783679667449479193),(1322,116009685147786),(1323,477436539975327778),(1325,30226355579657962484154386),(1328,129205167079563),(1329,15772115119),(1330,133605831155925),(1331,1094503917571219669),(1332,8633913992245169733770),(1334,1085463728604979342),(1335,127558852821167),(1336,2292167330180429690711001501270038),(1337,129207784259722),(1339,8966176092743431454914),(1340,106115221553297),(1341,127005405601962),(1342,222109201481812),(1343,111830139842387969061642295),(1344,16376365152),(1345,873796744135131270),(1346,8966135548799832473746),(1347,12953329742),(1348,1040432681274695830),(1350,1094503917570801798),(1351,1053944573828915243),(1352,15571148995),(1353,1139544862452703403),(1354,8670987639222433071242),(1355,1040450824424702118),(1357,4501442438886804815897),(1361,279794095952418218034696757270),(1365,96218006077579),(1366,264950301862821598836293976102),(1368,127008760782983),(1369,100615448510550),(1370,100065759912075),(1371,873799495061913738),(1372,1035927976296177703),(1373,84122774093914),(1374,1121528814205796553),(1375,1139547611231699156),(1376,139104933011682),(1377,136905574211810),(1378,12322888959833724805134),(1379,79172421288017),(1380,111225898279992691517685777),(1383,1135012666797334575),(1384,12322934001327489499150),(1386,3039585),(1387,7627057597229965989214747544191008),(1388,139104865894636),(1389,864787345521631296),(1393,127008760971398),(1394,1094503917571063974),(1396,1094503917638443174),(1397,101716570980494),(1398,16242262139),(1399,1135023668021428381),(1400,12416573610),(1404,10738647055),(1405,139104597442794),(1407,106115355648058),(1408,134156727894237),(1409,106115087212598),(1410,1139543212648366256),(1411,12322906976431257542726),(1412,12322906976431257542670),(1413,96217066496016),(1414,1053947878135644223),(1415,138551351492671),(1416,6899870505320913616959),(1417,138550680338495),(1419,100067235807295),(1420,100067235856447),(1421,16913014945),(1422,8486321992267675230262),(1423,96768768483463),(1424,100067236380735),(1425,819750799357239312),(1426,2028466291749516073564784185065478),(1427,87971199041671),(1428,96218006102151),(1429,96768768532615),(1430,1058470169796796554),(1431,1035933479626129471),(1434,819743103312715800),(1435,1058470170803527855),(1436,105565330817087),(1437,864791193677455376),(1439,1085484072456175761),(1442,1094503915087945862),(1443,14027382918),(1444,128655344214191),(1447,134705611301043),(1449,136904701657263),(1450,16913465473),(1451,129758144512204),(1453,96768768655499),(1454,74959009283906837427200087),(1455,136349643120727),(1456,16644243545),(1458,1139547611231772903),(1459,83569393999950),(1460,1089954680358510679),(1461,302092129818918422061672448022),(1462,100617059246230),(1463,101167352111257),(1464,15637799054),(1465,1135044011470176432),(1467,873801143792361606),(1468,1094503917570941062),(1469,127555698098265),(1470,128658095595687),(1471,626434536285301723494812729392),(1473,14564303000),(1474,100949106403997718168330257),(1475,1135043461848514738),(1476,106114617442449),(1477,12322816898391328538631),(1479,13208386729564038815782),(1480,1135044011537268920),(1482,1053944579198673062),(1483,85771571437649),(1486,73449327915567977048694848),(1487,96768767614991),(1488,14027415690),(1489,128651115626587),(1491,1139547611231748280),(1492,297139463225707137219013705794),(1493,7181434955),(1495,16712081601),(1496,12953452689),(1498,1932177287492075542),(1500,100066296184895),(1501,1099011913835569335),(1502,8929278076804780155054),(1503,1103499017432834196),(1504,102816284008587),(1509,15680281961188467425322),(1510,127008760971407),(1511,1121530463808970936),(1512,1121529913650503855),(1514,1139543212648358064),(1516,87971467567251),(1518,106390194929469433955590176),(1519,96768768688143),(1521,7158165463547868733606),(1523,1085474175173714095),(1528,1089973376754573487),(1529,127005875183766),(1532,842273744894345312),(1533,7852630112),(1536,15503999161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2076544 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x265c4f985ab0e51 0x270400e813b03e2 0x23dc4e384a70982 0x4ee4e384a70eaa) (w 0xb46382898313b9 0x23dc168813b0e99 0xbbc57689c7094e 0x4ec4d986568277)) (q (w 0x2d5a09dc9c7094e 0xb4621188450602 0xd6c2388a3b0691 0x209c416849d0626) (w 0x6dc2c389330276 0x9b40e281e30146 0x13640e1801104de 0xdcc49043239566))) (q (q (w 0x3dc05d83230326 0x70c008826d04de 0x1c9a137c1e503c6 0x1cd4398872f100a) (w 0x1d7a191c13b0e52 0x30413744d9912a 0x16ae48f897a84df 0x1d9439e8b6b0e99)) (q (w 0xd6c2fc47f78276 0x179e13f85e690b3 0x113a2d4c5a90dcd 0x244c02284290602) (w 0x1160ad82ad01ae 0x120a06bc1651045 0xcda0adc91f0fe6 0xfe405d83730b56)))) (q (q (q (w 0x199c0f181c51722 0x1a6c3298694855b 0xc0635086930d3a 0x182a19bc23100a9) (w 0xd221fcc613060a 0x294a227c305110e 0x120e4d185c5066e 0x199a2d5c0c70ed1)) (q (w 0x78c156849d02b6 0xc8c02b83f882b7 0x140c2e584e50302 0x4ec18083371062) (w 0x5740b5898312ce 0x1140cb81b10446 0x22ac01b849b069e 0x35c0ad8baf07f6))) (q (q (w 0x78c05181c5036e 0x9bc006800503ca 0x1d9426c87f6801b 0xdc19b87ee808b) (w 0x56e21c876281af 0x2b2421f82f10c1d 0x16ec03b83230932 0xf7c0ac81530b96)) (q (w 0x2dec00e883109ce 0xdc09d815b0906 0x172c5bf8322855b 0x12441886610336) (w 0xab41808045066e 0x2b8c01b813b013e 0x1d12024c3bb000a 0xc8c22783ed01da))))) (q (q (q (q (w 0x35c41885650b96 0x4ec1808045066e 0x1242d54045806e 0x3cc4b18ae3008a) (w 0x2ec00280a301ee 0x9bc00681fb0776 0x7140e181e303ca 0x4041e0400d836e)) (q (w 0x9bc49f800c808b 0x126567878a801b 0x70e4728ac70ec5 0x24da137c4c70bbd) (w 0x43c12642ad9036 0xf06257874c8603 0x236447084c70da1 0x12665d788d487f3))) (q (q (w 0xd8a26cc2f505c5 0x2b41a545ab974e 0x2a1c5dc45df86b6 0x194e117805503aa) (w 0xcdc25f84770e55 0x11dc581898888ef 0x11de3298691066e 0x11da329c6530d5d)) (q (w 0x224a348c653146a 0x1b2c3488067116a 0x2234329847700ea 0x1a4603a86cb08ee) (w 0x1d436586fd1069 0x11dc32986910182 0x194e0988b9488ef 0x186a348c47915f5)))) (q (q (q (w 0x7b23f9c60f098e 0x97c4a247f7801a 0x7a2443c0110a9a 0xfec22647f78fee) (w 0x1b1425686f0912b 0x2386110879c9157 0x1d32472c4ef0039 0x241c01b48f79746)) (q (w 0x244e0fd8036920f 0xda48fc47908d1 0x82401b44998932 0x1f7611b87dc9243) (w 0x25ca10ec9130439 0x15b423b49138996 0x258e2538b6a8adb 0xc62116c4ab0459))) (q (q (w 0x129c18743198462 0x25ce54889fa861f 0x11da2cfc59f08ed 0x29c423b44d389a6) (w 0x20665488818932f 0x20124dac3bf1391 0x133427048058956 0xae0d2802a899b)) (q (w 0x1b5a21bc4cf086d 0x3144e844e1806e 0x24a611889288daf 0x642264c4c91315) (w 0x131419d498b82ce 0x3b626580ec8677 0x2372262c05509c1 0x1edc37844e1897a)))))) (q (q (q (q (q (w 0xcac04281c08f6f 0x7dc27080cf03b6 0x13dc1b084c1015a 0x21042ee85770a5e) (w 0x7061fb8538810b 0xcae38984ad0d8d 0x9ba256c9c50691 0x12ac38a426f86b2)) (q (w 0xb5425b48dd8e0a 0xb5623c83f504ee 0xfd620585ad0309 0x1e722d6c4710f7d) (w 0x18724e0c8e1038a 0xea24e2c0570222 0x1dfc36849c7818e 0x272649f8b2c8eff))) (q (q (w 0x1b7208fc425023d 0x1efa212c62703f2 0x54c53d49d383ee 0x51c4b449d994de) (w 0x18a43da86f292d3 0x1bac37286ef0dee 0x27ce076878893bb 0x27de1708ad1158d)) (q (w 0x8b24fdca4d05c1 0x68c58f4a0182be 0x7a40a980d29407 0x4c413082030f9e) (w 0x2f8c20882c281a7 0x69413081311046 0x8b452682e48587 0x14e45be8330940b)))) (q (q (q (w 0x283e0fb87b48663 0x1e2a487c90f0ef9 0x1be2509c64312b2 0x6dc4234a15896e) (w 0x11441d583b908be 0x1b24254871c943f 0x12f4056898c9443 0x1b1425486f4931b)) (q (w 0x6e299801a9453 0x14ce1d288e90745 0xd2435c80ad0c71 0x87c32c48e98ad6) (w 0x190c08086f8843f 0x1bcc17886e49463 0x2c041da879c9473 0x28ee17786df08f2))) (q (q (w 0x1b2a51ec5910c95 0x6c51d86d504fe 0xe5c192898c9477 0xe2c17b897b0406) (w 0xdbc51e43258036 0x1e6436c86d1064a 0x1b7c23c86c91282 0x85e10b8a3b05de)) (q (w 0xca192c1a51129 0x1dfa019c0b900ce 0x1fac17b81010782 0x85c4d782a28f33) (w 0x212c2b5421785de 0x12bc3ac42ef9226 0x259244ac2170dba 0x107a406c4fd101a))))) (q (q (q (q (w 0xcf60758221067a 0x574116441f896e 0x2914065834c92f7 0x67405040cb8626) (w 0x208417240a180ae 0x104040419d8986 0x2063db84c48083 0x18a431e8a6311c9)) (q (w 0x23961b08958898b 0x19524c6c13510d5 0x7cc3744a3b835e 0x13a430c4a3d8c66) (w 0x1cd251fc6f50f0e 0x4ec3938729122e 0x1d6440f8632922f 0x207e01b873b0dd2))) (q (q (w 0x198433287d30cb9 0x10f617a843c948f 0x293618988bf11a1 0x7e432481fb0c99) (w 0x27cc3b34a5383ee 0x40c30d49f38e6e 0x2e5c3e14a598ece 0x42c0888b9694bb)) (q (w 0xafc163840694bf 0xa6c1698952857f 0x1964080864c94d7 0x2c7435d4a6f8c3e) (w 0x29d61ac87c294e3 0x1f52543c56705c9 0x21345284a8b9012 0xbcc07f87c29533)))) (q (q (q (w 0x1dbc11a873e953b 0x4ec1e183bd0e9e 0xf0e1ac8344846b 0x4ec3f787c31769) (w 0x27064e0813a8e7f 0x1cfa54fc15703d9 0x15941a44aa188ee 0xf061e086d0954b)) (q (w 0x60e01b84c70305 0x4be5588141025d 0x50e0a1836703d9 0x244a553c15707ad) (w 0x128240ec4ef103a 0x1d7a554c3fb1262 0xd9c01841138226 0x2abe286813f15c6))) (q (q (w 0x2b1e1ee803115c5 0x37e139899f01bd 0x59c07a86ed0329 0x2b261dd8aae933f) (w 0x2b2e2a6806714d1 0xa557c3b5155d 0x2b362ab80a70156 0x12fc03a85c50906)) (q (w 0x1a4c31186690d1a 0x2c440ca4669866e 0x2b3e0b28065000a 0x28d2566c35b1599) (w 0xb9c4f84ad380ce 0x1c7638e883493e3 0x1c7441ac0c115a5 0x1c7637a822f0d7e))))))) (q (q (q (q (q (q (w 0x2b4e0fc836109a5 0x1d436d81fb0e39 0x1c76056859e8db7 0x24f411783690de9) (w 0x1afa1b4c6db0d7e 0x1a8411b833703f6 0x2da454e436986d2 0x1b6e48387648d43)) (q (w 0x1fbc2b3804305c1 0xe3c1d14043964a 0xa0402182db0a8e 0x2da42ef898f04f6) (w 0x1dbc34080150c7e 0x206c2b281fb0d7e 0x1cd43a383690fde 0x4ec3ab86db0eca))) (q (q (w 0xb8634084dc8087 0xbee1c6838f05f5 0x1f0c1c682ed0aa1 0x206c5ee83650f82) (w 0x1dbc17083658fde 0x1d5c01b83690e36 0x18fc080813b0e6a 0x2472021c0430dea)) (q (w 0xb8608081f906d6 0x1fbc06684f100e5 0x6640808a9d0ff2 0x1d92039c05705e6) (w 0xd641a540438086 0x1fec35f40cd84fe 0x12245d444f18f1a 0x5402142998532)))) (q (q (q (w 0x19c01685308087 0x14c60a68b948913 0xb7a340c20503d5 0x26b437a437986f2) (w 0xda4250820b03e2 0x1afe1c584c88417 0xac38c83f300f5 0xd6428e878c80f7)) (q (w 0x1d943a3834f16d2 0x1ee0d2807a8a3b 0xc0236dc0bb1511 0x14743e143018352) (w 0xbcc483813b06d2 0x28ca28ec7650e6a 0x3fc37a863f0352 0x10c28e80fb0206))) (q (q (w 0xd3c105451d8eca 0x201c1ef80ed0f1a 0x1bd451f819f0206 0x16ec179806b0592) (w 0x1cd428e878709ce 0x4ec1b48765120e 0x1ac350863e80d7 0x1d1c09d873506d2)) (q (w 0x257a035c765120e 0x3b407d8101139a 0x4ec39a804306d2 0x1d1c5b4863f0eca) (w 0x18640d58bb08417 0x1e0228ec04300d6 0x112c422841b124a 0xda43e182e70f1e))))) (q (q (q (q (w 0x241c3ab813b0e6a 0x5740d5874716d2 0x1ac30c80431116 0x1e1c28e86f50202) (w 0x82e31f87650416 0x18c02e892f01f1 0x13c231fc20b021a 0x19443bc813f0536)) (q (w 0x112c22382e707be 0x2494418841b0f4e 0x4ec39a83690f02 0x1d9448387470eae) (w 0x5740318a6d0356 0x1ac30c80431116 0x1e3a225c51d0dea 0x161c0a083b905a2))) (q (q (w 0x198c275844b00ba 0x10c03181ab14da 0x17603586190416 0x1ac30c863f0085) (w 0x1ac30c80430346 0xd441c685088417 0x8b41d885970a96 0x10740cb819102ba)) (q (w 0xf541ef87b3087e 0x2c1c3bc827904f6 0x82c1dd87810ca2 0x130c2dd882111e6) (w 0x1743c382f109ce 0x241c035861900c6 0x4ec3ab87470eca 0xda43b7871b0e6a)))) (q (q (q (w 0xe0456840438086 0x1ae173895280bb 0x82e0fc83610991 0x2212168c4291221) (w 0x211c05f81fb15b6 0xda40b488ce86d3 0xda642381fb0dc6 0x1bcc1c0c98109b1)) (q (w 0xa34301829f0892 0x220c029806304f2 0x2bc437284110326 0x2adc1b3896902ae) (w 0xdc4ef89231506 0xda409f86e300aa 0x1a2c0fd8a631452 0x7ec3458aaf03f6))) (q (q (w 0x1a2c09f8ae2851b 0xa341dd8ab103f6 0xda60028ae2853f 0xeec09f829f14d2) (w 0xa7e0fd868b051a 0x2a7c5bb83fd1655 0x204409f86e3053e 0x7ec345828d0776)) (q (w 0x10760fd8b9c853f 0xa7a224c1a50d0d 0x7ec345813f083a 0x15401b8380883b) (w 0x257445586e504f2 0x1bcc0a9814f1106 0x64c301829f051a 0x7ec345813f083a)))))) (q (q (q (q (q (w 0x4fc20e8193034a 0x25721c0c1fb0d16 0x10760298a6915d6 0x15940ff82dd0695) (w 0x1b9457187ef0756 0x28c05d862906c2 0x5743788055006e 0x10740b288ab000a)) (q (w 0x14c442813f053e 0x1b9c146868b0702 0x4fc4f342dd83f6 0xff220ec1fb0d16) (w 0x107416e86f701a6 0xe040298193053e 0x34e0fd868b027e 0x34c0fd81a30d15))) (q (q (w 0x2eec1b085ac85bb 0x18a41018b490dee 0x238404b80b70dce 0x7c441581c7108e) (w 0xb743438b5b00c2 0x4fc146829f01a6 0x7ec02a80370d16 0x25e0fd821c80c3)) (q (w 0x1132069c35b1225 0x260458341c78a62 0x29b40a58076851b 0x2cd214fc1ab00c6) (w 0x5c432881491132 0xa7a16ec62d0c76 0x20e214fc83901f6 0x2c941a643818346)))) (q (q (q (w 0x18e413f898507c6 0x159421f83df07b6 0x139c3f785bb0ace 0x23fa20ec6370c42) (w 0x107620e87990912 0x30a225cae50085 0x30e41c806313ca 0xb7418281670f31)) (q (w 0x4d40a4863916f6 0x133c1c0819116e2 0x18bc318823b111e 0x18c14f863d008a) (w 0x2cd400580a31072 0x3ec31a80c3017e 0x30c0d181928187 0x3ec07c883900c6))) (q (q (w 0x278a061c83900c6 0x107216ec83900c6 0xb40178b35032e 0xb7405180c11656) (w 0x18f402280c30026 0x223c07d84cf053e 0x18d431786310476 0x2d3c25889da8187)) (q (w 0x88c5498ae5067a 0x190c47f813b0442 0xe8459282de853f 0x9fc182834d06ae) (w 0xb763f785650ace 0xe740de89490711 0x290c22f835706a2 0x1f84116433d8626))))) (q (q (q (q (w 0xcf40218ae50c76 0xb7431c83dd0756 0x15942c088f30b96 0xa7c3f784c31062) (w 0x133c07d86370c42 0x14317823b111e 0xbc01680a30026 0xa7e31880c10c4a)) (q (w 0xfbc31e80451355 0xf6c1ef87fb0c82 0xb742dd85dd0c72 0x189414f879909ce) (w 0x28c060802d005e 0x187c26786370c42 0x18d43178631111e 0x8ec06189a30c46))) (q (q (w 0x20e402f80f90026 0x16c07c401381f6 0x1fa44048ab5005b 0x25ec31d402f844e) (w 0x18bc3168a8d005e 0x23fc5a2813a808b 0x11214fc62d0f32 0x18f2022cae30756)) (q (w 0x5340a381490b56 0x23cc02281210632 0x188c28184c309ca 0xbc0ae823b1346) (w 0xc541a4433d8c5a 0x16407c80030146 0x114090818500a6 0x130c272856511e6)))) (q (q (q (w 0xcf45af85030fde 0x18ac310802f02ba 0x18c431a84cf0c5a 0x8ec4d186230c5e) (w 0xa0405e4003841e 0x117a017ca451486 0x141407383af011a 0xacc4ce885109f6)) (q (w 0xd441ce89b90712 0xbc18984cf06ae 0x20c42b285810b96 0x83c00180430fde) (w 0x133c31b862b0c42 0x18c444780fb1072 0xa7c06189a30c5e 0x18e411d86350026))) (q (q (w 0x252402c8b8a8007 0xe841a8839d0712 0x296c522402f86ae 0x159c2b28581005e) (w 0x188402183130fde 0x18c426786370c56 0x2142022c0e50c5e 0x18ea05ec38d071e)) (q (w 0x188c31784ed12c2 0xba44bf40e784f2 0x2f4073854709ce 0x5c26885970762) (w 0x18ac310827b0502 0x268c31786310c6e 0x39e22880e50c72 0x67219ec96f0745)))))))) (q (q (q (q (q (q (q (w 0xbb4174854700b2 0x18841c2837d067a 0x8ec44784cf0c6e 0xd1a0cec62f0c62) (w 0x208441f82e5144e 0xcf61c4857f0afa 0xc6c07c81e51569 0xed454a800b00b6)) (q (w 0xac415b863b151a 0x27bc19e42b18c5e 0x18c426780e7033a 0x268c02282b10c5e) (w 0x8ec44786390c46 0xcfc4a340e781f6 0xe841ce898105be 0x1dfc02282b101ce))) (q (q (w 0x187c26786390006 0x18c444780fb1072 0x30c4d186230c5e 0x8ec31a8013053e) (w 0xbc043834c8007 0xb72017c27f0ad6 0xe841a08ac500b2 0x159c2b28581005e)) (q (w 0xde41d140458fde 0xadc0938b2480b3 0x214428282d905ca 0x16417682e9073e) (w 0xbc189830b008a 0x159c2b285810f96 0x139c3f784c30b12 0x4c14f800304fe)))) (q (q (q (w 0x18bc06186231346 0x18ac310888f0c62 0x18d411d84cf0c6e 0xe3c17483a28007) (w 0x19045d7863c8027 0x2cda017c4c70996 0x17fa022c26104ba 0x3d40c940c39376)) (q (w 0x684123824b0292 0x1af426586b481cf 0xbe0178634824f 0x128a0cec5650bbd) (w 0x29440a7815311da 0xdcc250423b9366 0x53c0a983390aaa 0x8ee4d9823b14a2))) (q (q (w 0xa7e2fc89bb0c79 0x183c3b180a10e55 0x70c34b875f0d6a 0x2a845918b7e8143) (w 0x28433084cb1376 0x4ec0528b7b0386 0x198405680c28563 0xac45bd80a1053e)) (q (w 0xf5c07780fb014a 0x2c049816f0822 0x65c0d68221039e 0x29440a78153028e) (w 0x12e420d82231182 0x7ec5d78a990476 0x2b435e40a181ce 0x8dc35c40c38c7a))))) (q (q (q (q (w 0x285c2cf40ef8d36 0x2c8c2b682f300ae 0x2c64077811104fe 0x3be07d81fb08ee) (w 0x192211dc9b30c3d 0x2b414fc1fb1366 0x8ee0fd80a50476 0x1572158c9b30cb1)) (q (w 0x14bc41081dd170a 0x9fc1a585770ae6 0x7dc39b42d9824a 0x235456b87368673) (w 0x14b441b881b0bba 0x49416c833903ba 0x2d84077801d01f6 0x39c0fd80a50142))) (q (q (w 0x230408882b10476 0x14bc45f81da8673 0x1cbc17983a90b26 0x1dec44b861303ee) (w 0x3bc07d81110672 0x2940508b611182 0xac411d80e703f6 0x44416c862e8673)) (q (w 0xce431c82b10476 0x2d8446080ef003a 0x39c0fd80a50142 0x9fc179895481df) (w 0x4442ff86af05b3 0xac4077887f0d72 0x2d8446080fb0476 0x3be0fd80a1014a)))) (q (q (q (w 0xc1a11dc4c70751 0x91c16981491296 0x4440d78a3b143a 0x24dc2fd42b181de) (w 0x18d40568a2e860f 0xce418386608673 0x232a19ec5651036 0x263c30f4347962e)) (q (w 0x10c05283470626 0x231c3ac43478276 0x11c422e83130c66 0x21041a3838b096e) (w 0x4ec07383070b12 0x44419e85cf0bc6 0x21dc0218661053e 0x3ec15880a116c2))) (q (q (w 0x18d2183c1fb014a 0xc1c3b38b190b82 0x4ec4d98221036e 0xa7c0fd80e7014a) (w 0xa7e15880a110ee 0x91c0a3815315d1 0xda2183c3b51802 0x88c123816f028e)) (q (w 0x2bec23180e71802 0x3bc14f83070442 0x39e16488c10562 0x2ebc10a84cb151d) (w 0x60a077c68907f2 0xda0b7c7610996 0x574111817501de 0xbe017803681df)))))) (q (q (q (q (q (w 0x5de3ee879f02ed 0x6bc01b4183925a 0x2ef214fc211042b 0x734348803703f6) (w 0xdc0fd88770d22 0x73614f821502ea 0xf6444b827f0931 0x10241a583ab04f2)) (q (w 0x14b420d88f30aca 0x5240ed84470a56 0xbc5b080ad02ae 0x21fc25f84bd021e) (w 0xdc0fd80a503e2 0x92c0db80ef175e 0x5bc0e68037048e 0xdc1048876805f))) (q (q (w 0x73401b8247005e 0x2e9c0e0891e805f 0x2d5458d88a0839b 0x10a123c037042b) (w 0x131c390429f88de 0x39c01b43078e12 0xc1e18388fc868f 0xc1a1b4c45115b1)) (q (w 0x91c01b8baf035e 0x15c5d887f2848f 0xadc4714307806e 0x12f418383f506f3) (w 0x5bc24c80ef097e 0x494123841b035e 0xdc0fd8baf10fe 0x12f44fd840a86fb)))) (q (q (q (w 0x1264077830706f2 0xb9c123841b02de 0x2ebc1be88970caa 0x1962123c037035e) (w 0x132c36843078996 0xc1c33043798db2 0xc1a1bec26b060f 0x11c40c143818216)) (q (w 0x10cc14982cd03e2 0x17a4206840904aa 0xeb40bb8517077e 0x5de24384bd0fba) (w 0x60e3af84cb0eed 0x9aa149c14707ad 0xc1c57d8037092a 0x5dc0c18293048e))) (q (q (w 0x10c0cb80ef06f2 0x88412386910776 0xe0401b402f805e 0x91c01b802f0496) (w 0x3be5488710805f 0x49a017c02f02dd 0xbc01b81fb048e 0x842017c24710ee)) (q (w 0x2a92017c02f048e 0x204c02141278612 0xdc49088d682df 0x16940db87bc82ef) (w 0x6ce0d98a788307 0xdc0bb892106f9 0xdc0d782a882ef 0xbc0bb8b5510ee))))) (q (q (q (q (w 0x21941a383c6805f 0x12fc017801d10ee 0x844017c177006e 0xbe0178037042a) (w 0x1c470880915d9 0x39c3c840078016 0xde13f89648017 0x4ba0bbc1ab0b85)) (q (w 0x51c32a412f876a 0x8465608784835f 0x23fc1ed80ad0881 0x8341a781f10292) (w 0x1e141db81cd07ee 0x13041088467080a 0x85c0e280a5036e 0x14e4108421591c2))) (q (q (w 0x3ec4604211842a 0x2b40018458842b 0x92e0018628848f 0xa4e00a82151461) (w 0x3fc4158a030c05 0x22c4125888d0202 0x6844ff42cd81f6 0xd1e07d8b26860f)) (q (w 0x1db41a3872511f1 0xa4c0e482cd060e 0x922149c22101f6 0x28c4166c0fb0412) (w 0x3e21a3c015060f 0x81405d89b10eda 0xc1c1a380fb03f6 0xdf6081861c86f3)))) (q (q (q (w 0x3ec1be82070df1 0x27fa1bec307068e 0x8fc0ee41a7834e 0x484108883109be) (w 0x1ff40c986f9005e 0xa4c07d8307034e 0xd1c1be806306f2 0xd1c0d1837c834f)) (q (w 0xa4c0d386c28527 0xdf40318a2506f2 0x1f6a0d3c0fb068e 0x24ec0524293805e) (w 0x179444943078036 0xde64338042868f 0x5439380ad0c5d 0xe06235804286fb))) (q (q (w 0x10a1cec4690085 0xed4021439f88da 0xed62288480875f 0x10a1ddc4510775) (w 0x119c02143d788c6 0x916017824487b3 0xea20e7c451039d 0xbc1d243a9805e)) (q (w 0xfd623c8042874b 0x123a1fcc47d0085 0xbc2484409805e 0x1076017848c8817) (w 0x10ea219c4650085 0xbc1d1443b805e 0x7160e280428747 0x10a220c47b0085))))))) (q (q (q (q (q (q (w 0xbc21f41c98392 0xee622883b8887f 0x2552231c02f1189 0x114448a4465805e) (w 0x11a601787c088cf 0x25c2235c9450085 0xbc2d0446d805e 0x11e601784e688df)) (q (w 0x140a23dc02f0f7d 0xbc418447d805e 0x121e01785ee8903 0x130a244c02f0fdd) (w 0xbc4dc448d805e 0x12464d88042891f 0x10a24ac02f13e9 0x261c021449993d6))) (q (q (w 0x12c638680428947 0x35225cc4510bd9 0xbc19040d5805e 0x12f653280428643) (w 0x10a25fca670085 0xbc3e144c39586 0x132e017883a898f 0x1eea1bbc02f06ed)) (q (w 0x1fb402144cf805e 0x13b60178a0889cf 0x10a278cb870085 0x160c021440f881e) (w 0x138e01784e289f7 0x10a281c7e90085 0x264c021451792ba 0x14c601789188a3b)))) (q (q (q (w 0x10a2aacba70085 0x26bc021455d950a 0xc6e18d80428adb 0xaba2becb650085) (w 0x2f4402142af805e 0x160e01788ee8aff 0x1f9227fc02f09fd 0xbc2ab458788a2)) (q (w 0x167e01787fe8aaf 0x10a011c0230085 0x2a4c02145a196f2 0x16b64a680428b57) (w 0x1752245c02f0915 0x3a402145c188a2 0xa3e017828e81d3 0x2fc22e1c451114d))) (q (q (w 0xbc3fc45d588a2 0x17b622887f48bcb 0x10a2f7c02f1049 0x24ec02145fb91f2) (w 0x18fe017889a8c33 0x10a331c86d0085 0xbc5ee468b909a 0x93e017824e8d23)) (q (w 0x24a2350c02f1359 0x2afc02146f5805e 0x1c6648f80428e1b 0x10a30bc6170085) (w 0x1144437471b90e6 0x2ba40214735805e 0x1d5e01789a08e8f 0x7fa182c02f0609))))) (q (q (q (q (w 0xbc49241ff805e 0x22e017808a8ecb 0x19423b7c4511305 0x11442274651805e) (w 0xbc4e3444f805e 0x1e0658080428ef3 0x10a191c4510645 0x221c02142d585aa)) (q (w 0x4ee228813a8f0f 0x23423c6c45115d9 0xbc52e478f805e 0x14ce01785328f3f) (w 0x10f21dbc3b70085 0xbc4e9443d805e 0xbc22889168f77 0x1efe2288a208f7b))) (q (q (w 0x10a3e0c02f1499 0x29dc02147c3955e 0x1f862288ac88fb7 0x21ea170c02f05c1) (w 0xbc03947e5805e 0x8d6228823480e7 0xd923f4c02f1599 0x2a2c0214365805e)) (q (w 0x1fbe0178a9c8fdb 0x1cfe01784510e7d 0x29d20f7c1ef0085 0x2a3402147f3805e) (w 0xa36017828c8feb 0x16216ec02f05b9 0xbc0094059805e 0xbe01782d88027)))) (q (q (q (w 0xcf216cc4510671 0x734021433988a2 0x4be0978042839b 0x10a108c2110085) (w 0xc1c02141a7834e 0xe5c0fa88948087 0xcf60808752860f 0x1a840cf83c70ec5)) (q (w 0x7c430781fb0dd6 0x114636880750e5a 0x1cb6033806517f1 0x3ec41c8bd9043d) (w 0x20b40fd86eb08a2 0x1146396806700ca 0xeba3a9c2011071 0x1e8429d83670642))) (q (q (w 0x70c0cf84cd048a 0x11443a983c70ec6 0x7c439686d100ea 0xc8630781fb0dd6) (w 0x20b444f85d50921 0x13a2228c06700ca 0xc8422844cd8f42 0x9fc27c848c8643)) (q (w 0x1202228c72b0e7a 0x8bc02a44f989be 0x1cb61d6822c845f 0xf723a9c1f308dd) (w 0x5a447a47f99212 0xeec57147fb80ca 0x2df418d47ff82d2 0x6940c948078396)))))) (q (q (q (q (q (w 0x20464c480f51013 0x29c435c827f1559 0xadc40881210dda 0x59c05280f50d76) (w 0x1d423b89890d4e 0xeb45e546bb82ba 0x23cc2464811891a 0x20961c584689027)) (q (w 0x11a2415c1010005 0x11b217dc4c705f6 0x3b4365483185e2 0x1af241dc6d90da2) (w 0x20fc240484781da 0x1b0a433ca43109b 0x2f2436c6a901ce 0x16fc23d486f89a2))) (q (q (w 0x68c03181928b7f 0x17fa43bc13510e7 0x40407f86a91256 0x21ee31286b501f6) (w 0x21ec081896d0d51 0x1da43fc6490d6a 0xfc00a80630346 0x21fc2ff86ad0b22)) (q (w 0x286c07d887b0c92 0x1646361803f8c92 0x215a43dc1b7073d 0x107242bc3df07de) (w 0x296437b487f88e2 0xf040818610910b 0x1fcc33248878fd6 0x22660d482a8912f)))) (q (q (q (w 0x226e03a80e70da9 0x2a5a19dc3590675 0x22a413548a18542 0x1b3a453c0fb0496) (w 0x4ec23788670376 0x2e242ed86d09153 0x7ec07d80751642 0x16bc1ad86d09157)) (q (w 0x11f429781b91152 0x39c01f80ad1156 0xfb4453813b03f6 0x16a408087d68373) (w 0x3942fa872a8b53 0x15942c0834d0712 0xc4c244875d0cf6 0xd6c1af83550e9a))) (q (q (w 0xfb445380750276 0x4ec42645f58716 0x17d442685a88faf 0x6e445380750276) (w 0x1bc459f84b88b53 0x1b94284848f05d6 0x12e6371888f0276 0x223c371831304ee)) (q (w 0x84a2fac101067a 0x2a541d584810b96 0x4ec11980f900c6 0x123c448802d00ea) (w 0x1bac18988390e56 0x28c06485f50e9a 0x3ec3bf80750b52 0xe4c1ca83ed114e))))) (q (q (q (q (w 0x1d4a016c1b90716 0x1f64590803f048e 0x3ec02f805b00c6 0x16e41c8221036e) (w 0x171449f848f0ec1 0x25438483a71506 0x17c06081ce80bf 0x1cac02d80f9012a)) (q (w 0x4ec07d882b0e12 0x1b5c18982230442 0xe2c453802d0372 0x12e419e402d87da) (w 0x1b8c375827706b6 0x1b5c189802d00aa 0xe2c1f688a70372 0x1962016c3950726))) (q (q (w 0xb4537405b8202 0x9240f8846e80bf 0x6ec0fd803f01f6 0x39c056864b00ea) (w 0x7ec01f813b07da 0xb430f805f005a 0xfe00a824a805b 0x21ea02fc8210919)) (q (w 0xb042ad409588e2 0x84e17384c68373 0xdd2010c3130041 0xcf63248989020e) (w 0x298c35d842b13a9 0x189442e82230fd2 0xcf44fe80a1014a 0x19ac03a86c30d4e)))) (q (q (q (w 0x1ad435685910d56 0x9c05240a18d66 0x131c355866b0d6e 0x120441f838f071a) (w 0xd3c35a80a108d2 0x1352013c6b30b22 0x19ac35b80270952 0x26240838372804f)) (q (w 0x9c13a82710c92 0xb9c52586c28143 0x11a426386bd0716 0x2844f486af01da) (w 0x164435a80270276 0x18c03e4027869e 0x6ec11086ca80fb 0x1ec445540a1836e))) (q (q (w 0x3ec117885f04d6 0x3ac04981ce84e3 0x40c37c40eb8442 0x1db441641cf8c3a) (w 0x2dc213ac06500ce 0xcf600a84a100c6 0xb3a1c9cb710941 0x173c53f43958412)) (q (w 0x25cc19c87350756 0x293c1fb834f0c92 0x70c0fd80a50276 0x3ec5d7839508e2) (w 0x39c085810f0222 0x20fc16c86b48673 0x29409d84810f3e 0x42c08880fb03f6))))))))) (q (q (q (q (q (q (q (q (w 0xce41f3810f16c2 0xb6658d810b01ce 0x20ea19cc3bb1319 0x1ad21cac6d10bb6) (w 0xf9e2c886af108e 0x4ec05688670eb5 0x2d8432186c30857 0xa7430f44a9814a)) (q (w 0xb6616c88c0853b 0x180436e81030fe5 0xf1c43b820d0386 0x1b1409d87b10da2) (w 0x1b7c00a801b05b2 0x172c24044b98c4e 0x29144de83888ab7 0x15ec07280b108e6))) (q (q (w 0x121c237878f107e 0x6ec18980750902 0x16a610086c288e7 0x172c29b83ab1801) (w 0x6c09d85a90902 0x12e4321875b00ea 0x254c1dd88188b53 0x26722edc3ef0552)) (q (w 0x176c31e80ed09ba 0x1a842c481970d22 0x18ac310863708f2 0x92c31486350c66) (w 0x1d400d81f10276 0x16a425c82d9041a 0x2d2420883688bb7 0x53c00a8c0114f6)))) (q (q (q (w 0x190441284c88beb 0x92c314863516c2 0xb6409d85db0bea 0x16a425c807503e2) (w 0x18bc10685f48973 0xeea25cc5a90972 0x53c6008a7b02ce 0x1de22edc0150b53)) (q (w 0x2f5432a858905ce 0x268c3f2863d08f2 0x30042d483bb0c46 0x18a40f8813b029e) (w 0x12e42ed824b0c6a 0xfdc5bd44b985b2 0x17d61fb84a08bb7 0x18f409a89a301d9))) (q (q (w 0xdcc4b9876f1142 0x17d4167847f0926 0x18bc31a824b0bb6 0x281c1dd447f8c5a) (w 0xda41da82730b36 0x108c11784c4876b 0x150c31d86250ae2 0x28c2c982b7009a)) (q (w 0xc4c2ab83a50bde 0xfcc51b863c898b 0xe2c25b83b507be 0x2d841b4841b098a) (w 0x18cc31a813b08fe 0x92c31786430c62 0x25aa1b4c4b905b2 0x11fe00a83b580c6))))) (q (q (q (q (w 0x1d54306819f0525 0xaa262cb390dd2 0x1ccc2edc07b0776 0xc0c39b8359086e) (w 0x4ec23b872b0dca 0x52181c0a505b2 0xda400a833914c6 0x13e627c81de8673)) (q (w 0x13122f7cad50a6d 0xd3c2508a4107be 0x21e43f984c70eb2 0x77a262c60d05e6) (w 0x6ec5368121144a 0x4ec24084df00c6 0xd3c19e87588beb 0x1d3439480ed0fe6))) (q (q (w 0x28c11f85ae8c3f 0x1d5445e861f12d6 0x18c24084df0bea 0x6c3fe813b021a) (w 0x1b3c16c86e90e9a 0x5436d86b30672 0x1d3426280c50972 0x1b6c3fe813b0e52)) (q (w 0x6c16c84b9002a 0x146a11fc0c50672 0x192c3248665139e 0x1e7c2e5834f06b2) (w 0x1ff409d86590902 0xb6425c80150db6 0x31419c801b047e 0x1982262c10701f6)))) (q (q (q (w 0xd3c1ab824f1482 0x1e7c2ce88970b76 0x19245cb83c508f2 0x1ff409d864d0c8a) (w 0x1e3a127c1970036 0x156c29b461f88e2 0x8fc35a813b0756 0xce4368801b0ffa)) (q (w 0x31425c80150db6 0x188e00a89d905b2 0x2b8a27cc0a309f1 0x19c032818b0a9a) (w 0x3e409084f88317 0x1b6c1274195832a 0x31419c84b9002a 0x93e16c821f0c46))) (q (q (w 0x3dc0c5809b1199 0x93c0ca84f9802a 0x1b6c3fe813b0376 0xce416c84b9002a) (w 0x8ea0cac4c5018a 0x1b044248a431096 0x16ec42b424f8b22 0x28c12784a108f2)) (q (w 0x1ff409d84f901f2 0x8fc19c801b05b2 0x1abc1798027098a 0x12e400a86db0bfe) (w 0x6543248623018a 0x31425c80150db6 0x192c27c88f4832b 0xce425c8015032a)))))) (q (q (q (q (q (w 0x420cac4c5018a 0x3e211fc8890ffe 0x8fa0c4c0150312 0x61c0c480b50172) (w 0x61e2628015032a 0x2d405c8135047d 0x56407040b5802a 0x12e419e84a1098a)) (q (w 0xae432c4189818a 0x3bc55580110136 0x131406e80e102b2 0x6c25c8015078a) (w 0x2d40c480c50672 0x43401c80e08313 0x19c0a08193030e 0x65606284b9002a))) (q (q (w 0x8fe10f879f0cb1 0x56407780110136 0x62406e80e11556 0x1ff409d83c5098a) (w 0xb6425c80150db6 0x2d40ca80c50672 0x3be05a8015076a 0x63406c815907b5)) (q (w 0x5408384eb0136 0x1ff409d823e8313 0x1b6c077834f076a 0xb6406283390972) (w 0x15320cac015016a 0x2f340ca8aab0312 0xed426280f9031a 0x5407780b5126a)))) (q (q (q (w 0x2ca205ac0c50972 0x5040c98187021a 0x2d600a80b500ce 0x2d40c881a3030d) (w 0x29ac13b40ef802a 0x29ea0a0c37108aa 0x2d40778063030e 0x110c41d40ef802a)) (q (w 0x172423341878da2 0x6261f789530ba2 0x2d9c395419596c2 0xf7c0f88b7a847f) (w 0x16ec0cf84e90d42 0x874030424f88f2 0x87642c860e80c3 0x1b6213bca0d16c1))) (q (q (w 0x1f840b38145078e 0x115603a86871066 0x27da233c5a90d0d 0x1bd43a2856900a2) (w 0x8843a4800d0312 0x1a4c02b819905c2 0x182c39382f308ce 0x1cec39e86310036)) (q (w 0xb6403080ef0fbe 0x1d9c0fc85e4801b 0x19540e141998c1e 0x1f7c09d84c705ce) (w 0x66431a42e1866e 0x1843ef813b05c2 0x28c02b86f48333 0x131c39f872b0c1e))))) (q (q (q (q (w 0x4ec0e1890508fa 0x6240cc42e182ea 0x1843ef833705c2 0xb9c32a418984ee) (w 0x7e4478858c8333 0x1a9434a86a30cd2 0x3bc22a84679346 0x7222ac2d900c2)) (q (w 0x10c40cc84550bb6 0x66616c80ef0fbe 0x9e418982e30e51 0x233c0298883143e) (w 0x64c435888902ae 0x4ec09f868716b6 0xb8c233801c85c7 0xea42c488690b8e))) (q (q (w 0x3bc3ef81990386 0x1da20ccc2d900c2 0x1a5c09f81930642 0x9dc0c48a0d0332) (w 0x3616c80ef001a 0x1ff442f80f512f1 0x59c1dd8bcc8313 0x66609a818f0326)) (q (w 0xe541f385ef0751 0x10441d5829b0386 0x63c0c98171179a 0x2943ef813516b6) (w 0x16bc03683a882e3 0x1b3c30680ad05e6 0x1acc3948633147a 0x1f7c09d819902e2)))) (q (q (q (w 0x340c480a501de 0x93c314406d85b2 0x8fc10e835b0872 0x5c605287df032a) (w 0x4ec2fc82f3098d 0x9de09d87ee8333 0x18742ab838b0959 0x17fc3018313015a)) (q (w 0x66413b860d0c36 0x1b41818571014a 0x3bc3ef813b02e2 0x1b616c800d0312) (w 0x1d340ccc13b10cd 0x18d405286b5015a 0x654127815a84ef 0x1bac395860f04ee))) (q (q (w 0x1f7c09d818900da 0x1b600682d901de 0x1ad430781f30bc9 0x6563ef86eb0c6a) (w 0x17e430d820b0c05 0xbcc1c5861d12a6 0x131c23482e70386 0x1e8c27f429b8fbe)) (q (w 0x18241be81f31486 0x1ca4372862f0d5e 0x21740ca81710536 0x34052806d0cde) (w 0xb6407787df0276 0xb9c4a981c2801b 0x4ec11784c680db 0x9c117827702e3))))))) (q (q (q (q (q (q (w 0x1b41a782d90fbe 0x656077800d06ea 0x228c4a985d10281 0xa6e10186868283) (w 0xfa2171c2e10039 0x29142cc827907be 0xcdc34a85fd0d3e 0x50414d890505c6)) (q (w 0x1624420819500c2 0xd3c16c87df0752 0x3bc006837500da 0x15c02885b485c7) (w 0x1a4c39d860b0e4e 0xea42c4886905c6 0xa6c036834f0fbe 0x65400680ef06ea))) (q (q (w 0x1714170405185b2 0x50414d80510d2e 0xd3c1ba819500c2 0xb6407787df001a) (w 0x219c05186f4801b 0x183c13b805708fa 0x4ec3a686eb0e56 0x140401040518fbe)) (q (w 0xbe41c685c1046a 0x15942e582f305fa 0x35c24084c708d2 0xb6c37a40218276) (w 0x15940518609148a 0x11f426388670042 0x18409d83c501ae 0x18cc039860c80db)))) (q (q (q (w 0x4ec030806d0e52 0x18ca036c0510fbe 0x50635986e91536 0x15942fc898f0bfd) (w 0x50418980d70042 0x4ec1e2805100da 0x1cc39340218fbe 0x1b9c39e86310c16)) (q (w 0x14616c80ef0276 0xd3c5b0814f1481 0x5d40da80510042 0x340cb82d901de) (w 0x87412785a68043 0x283405240518fbe 0x8fc0d2815b00a2 0xb6409d834f16c2))) (q (q (w 0x8400e800d01de 0x1c9c076874480a3 0x3bc3ef813b0e7a 0x32a036c2d900a2) (w 0x1a8409f883f02c2 0x18d413b848107be 0x3b4149874d0dd6 0x912065c7df0276)) (q (w 0x6562a18a8903e2 0x1d5c2c980a30186 0x1d5431e86f30752 0x65435741b58ec6) (w 0x1d5c0b885930146 0x1cac372862f0752 0x1b40da80cb0e52 0xb6407787df0386))))) (q (q (q (q (w 0x8400e800d032e 0x8400e81a500a2 0x2acc4814021801a 0x4fc3f0892302ce) (w 0xcdc052801b0d26 0x2ada028c2d90042 0x4fc4918889029e 0x25a2036c00d0fc2)) (q (w 0x17f417987570146 0x1b44d185c50d2a 0x11dc00680ef0fbe 0x14416c8021066e) (w 0x1bb41dd886a801b 0x1ff44c480f5133e 0x8bc19b800d0cde 0x61a006c2d90042))) (q (q (w 0xd6c1f340218efe 0x21dc00640518c4a 0x14602886b4801b 0x30c3b4834f01d9) (w 0xb3c24e824706fa 0x146c1d5847100d2 0x7c451e83130a6e 0x1440dd84810b96)) (q (w 0x3442e8021014a 0x1a609d82d901de 0x91c22c87e50185 0x840dd806908de) (w 0x3442e80510cde 0x4ec07780a505b2 0xc4c4c786ea8043 0x1b651e81f300d3)))) (q (q (q (w 0x3aa034c0690dd1 0xe2407d8a6f0716 0xd540ad89490a26 0xc4c433823f06be) (w 0x11f42a180d70b02 0x48c23781bd0236 0x120426f80ad03ba 0x1d52065c0a500a2)) (q (w 0x1ca43a6888f01a6 0xda403680690196 0x172c11a80510042 0x35c24085651036) (w 0x19bc05280ef0276 0x8616c800d10ba 0xd6c0cb806b0e7d 0x4ec3a6888f0282))) (q (q (w 0x5240b04051814a 0x8fc1ad8b7b069a 0xc4c06b88670aca 0x4ec0568051014a) (w 0xfbc42e866f014a 0xc4c0dd861e80a3 0xce43198627179e 0x3bc09d80510972)) (q (w 0xb64006885d014a 0x172436140518042 0x860108051004e 0x1b04013c8250415) (w 0x14635485910d6a 0x1d3440f8457131d 0x219c23785650f4e 0x2d8409d80d70902)))))) (q (q (q (q (q (w 0x29409d8051015a 0x15c45b0885d0cde 0x190435f847280a3 0x188431b86250c4e) (w 0xce4314862f0c66 0x15c45b080a50276 0x3442e80210952 0x12a402880ef05b2)) (q (w 0xb64006885d0042 0x404013402181de 0x259a013c72b0e6e 0x1a840cb82a90776) (w 0x23ac1dd83d480a3 0x11ec147847107be 0x1a602881010ece 0x19ec3b384631379))) (q (q (w 0xe2c01684690712 0x2ac053827900d2 0x1e9c1898867148a 0x223c02840698902) (w 0x14609d80690e9a 0x1d9a034c20b13e5 0x1a603481010b7e 0xb423487e50ec5)) (q (w 0x159402880690716 0x4ec01380d70b02 0x4c1c6857480a3 0x1a0c38f8a450bd6) (w 0x1440fc87590ece 0x206c2e58235004e 0x4ec06b84810aca 0x84c509405196c2)))) (q (q (q (w 0x1da408084790fca 0x14409d879103f2 0xb9c4ac405196c2 0x3b43a28479098e) (w 0x1cf41f687270e92 0x14609d8b6100a2 0x170a034c2e712f9 0x14410181390fee)) (q (w 0xb64010806101de 0x12e419c85c280a3 0x34010801d00a2 0xe2c20f864680a3) (w 0x1a9405180f30aae 0x2742e7406b8d2a 0xf6c0db845f04f2 0x30040ab87d10756))) (q (q (w 0xc4c035804d0272 0x171419b81010d2a 0x120c29488011346 0x84030800d00a2) (w 0x3609d82d901de 0x10da010c3130f1d 0x1222026c1f506b2 0x19fc3c8405190e2)) (q (w 0x1482036c4b700d7 0x77c04680bd0432 0x7fc2c0852f0712 0x132a04ec48908fa) (w 0x1df437c8643024a 0x292024c0490d86 0xc240518279069a 0x34e16a85388197))))) (q (q (q (q (w 0x7fa075c0e70e45 0x96412a868902be 0x1b1c03a84010656 0x3ce17286fa81df) (w 0x159c0ae819100a6 0x954129848903fe 0x1d4200832b04b2 0x3ac36380ef0352)) (q (w 0x5745ef82e481df 0x46e24481ff0ace 0x96412a82530656 0x94c08d41238802) (w 0x1c7a08dc25904aa 0x1bc20d859d1332 0xb9416f89a505ce 0x122424385670bd2))) (q (q (w 0x1b84200825504a6 0x1c0a0a0c0ef045e 0x50430241618956 0x58408d81970356) (w 0x18aa08dc0ef045e 0x5e400a87071536 0x35c0ff856705ca 0x1b8412c825504a6)) (q (w 0x46c0ea866f045e 0x3be0b086fb01de 0x91408dc1970551 0x6bc3a3414183ea) (w 0x1c4c1d783f31032 0x1c8a077c00d01de 0xb9c1ef8171901e 0x20843e582df0796)))) (q (q (q (w 0x96412a82530ae6 0xd64192871e82f3 0x95c0bc83450e0e 0x2c14391418784a6) (w 0x9140818706832b 0x6a40d586e10c0a 0xf2c1ef8195032e 0x15a42b18543121a)) (q (w 0x1bec0c382e705be 0x96412a82530dfe 0x21fa0c3c0ef0e1e 0x46c0bf419587be) (w 0x1b1c10d87230237 0x13943e5848d044a 0x169429781d9036e 0x494129825907a6))) (q (q (w 0x3bc38781870d1a 0x6bc0ae811a835f 0xf4c2d284e50e46 0x94c0c3868d024a) (w 0x46e077870f04b2 0x159c16f82f30e0d 0xf2c0d585a30c0a 0x95412983df1236)) (q (w 0x59c077870f04b2 0xf4c0eb85b2830f 0xb7c2b181af921a 0x5e40c3817105ce) (w 0x46c12c825504a6 0x18aa0b8c0ef0e1e 0x5437f85b3015a 0x7cc0d986e0830f)))))))) (q (q (q (q (q (q (w 0x15c30280150c56 0x159c0f8825505ca 0x1a3409283d30b46 0x3bc387825304b2) (w 0x1bea02bc11b0df6 0x120202bc05702e2 0x7d438f8217035e 0x3bc387825904a6)) (q (w 0xf4c5cf82e482e3 0x1204246890d1042 0x6be12c825504a6 0x1c7c0fb83010c55) (w 0x1b840d481af042e 0x1c3c37d817902e2 0x15c08d81f101de 0x5c625787028237))) (q (q (w 0x4941e987cb091a 0x15c363811b0d1a 0x3bc387825904a6 0x1b1c531868c80af) (w 0x15e02b8075046e 0x3ac36380750245 0x46e02b87130352 0xf2c16f89f1080d)) (q (w 0x1234486882111e6 0x96412a82530902 0x1c3c08d822f02c2 0x1bec02b871301de) (w 0x1f2c0b0848c8237 0x1a3411b812507a6 0x1c3c02b87130236 0x15e12c825301de)))) (q (q (q (w 0x3be12c825311bd 0x3ca08dc8b91015 0x128c38f811b02fa 0x574203841b0e46) (w 0x7fc26f882111e6 0x9541298481091a 0x8dc0b086e104b2 0x106c25a872281e7)) (q (w 0x123423888f3080e 0x9540b080f309da 0x3ce11b825704b2 0x96424085cb009d) (w 0x1a3409d823704ae 0x13c2be8722809f 0x46e34680f30e26 0x16942728a570fb9))) (q (q (w 0x1c2c08d870f01de 0x1b840cd820f0ce2 0x1a3407980570e2e 0x14bc07887dc81df) (w 0x4944b285a509ca 0x1c5c0cd825904a6 0x1c2c26b40f180ae 0x83c0b185110ce2)) (q (w 0x18ac0a481d28237 0xf7c1a780c90e8e 0xe04238841d0812 0x7740ec80a3036e) (w 0x3ec1d7868d046e 0x1c1a091c4df0f4e 0xf7c21f840b0742 0x16ec09181210e8e))))) (q (q (q (q (w 0x1c5c28c85150f4e 0x324315412380ae 0x32c0db80e103b6 0x11c41a785ad0702) (w 0x137c41f841d0816 0x3ec1d781d50f4e 0x1bc03f86048193 0x3242de843f05ce)) (q (w 0x2a9c1ef815902a6 0x484029844b0e8e 0x46c091817f0302 0x15c38b819b046e) (w 0x3c438783af03ea 0x3ec389868d0e3e 0x12ec0b582328193 0x106c39183790932))) (q (q (w 0x1c5c20e843b08e2 0x762065c71f00ae 0x1d1c09083191176 0x1e9c45280cb07be) (w 0x14f429f8515106e 0x1c3c06482450a76 0x3bc38f81f501e2 0x1c5c370819b046e)) (q (w 0x1a34079871300ae 0x1e54383404f809e 0x13e075804e8193 0x8dc240883f030d) (w 0x13c36381710d1a 0x95c12983c2809f 0x3be38d87228197 0x322078c1610e25)))) (q (q (q (w 0x1c5c12a82530ace 0x1fb202bc6fb00ae 0x3ac11740c980ce 0x298c0b886c681d7) (w 0x1b1a027c0f1009e 0x13c244807501d6 0x6dc2ad845e809f 0x13e02b804e81d7)) (q (w 0x1aaa02bc6190d8d 0x3ba078c04f0c32 0x57c36340ef87de 0x57441185030d1a) (w 0x2c1c2b085e9081a 0x1aac12c825504a6 0x15a079c703009e 0x1c0c02786ab095e))) (q (q (w 0x20fc065870680af 0x1bfc08dc0750902 0x3c4363871f00ae 0xebc4b340ef81de) (w 0x1c4c07986fa8247 0xb9c0778057097e 0x1814081846c81e7 0x94c0798b3f0df6)) (q (w 0x7ec370825104aa 0xb9c1a7804f0d56 0x1552079c70701de 0x57e1f78953029e) (w 0x26920b0c0f31261 0x112434683371026 0x7ec222841b02c2 0x1aac079812300ae)))))) (q (q (q (q (q (w 0x148c1b84123809e 0x3cc0af812307e2 0x174a077c0ef0e46 0x17741e784950512) (w 0x32c2b988410f96 0x412c825306b2 0x17ca079c04f04ce 0x18aa091c25904a6)) (q (w 0x1aac1a7835b145a 0x48c134415f809e 0x3cc38f83f502be 0x1c2c132825307be) (w 0x1c0c13180010ce2 0x12c2079c0ef0e1e 0xfd41888539097a 0xe2c1d141238e36))) (q (q (w 0x58640788eb05ce 0x270430c811b0d8d 0x46e37f804f0d56 0x1c7c08d81a51609) (w 0x3bc12880f30246 0x3be38381750dfe 0xb0c33940f393c2 0xfd438f82d10236)) (q (w 0x1aac077842901e6 0x57a077c723009e 0x9a4065871f07ea 0x1c1c02b80d70aca) (w 0x1bfc077868d0e46 0x19c4385826504a6 0x1aac0fd82630002 0x11b2000c703009e)))) (q (q (q (w 0x1c1c178882b06b6 0x7ec370825504a6 0x438b804f0d56 0x41c05440018c56) (w 0x1bec32786ff0002 0x17a000c04f0d56 0x14c17284af00ea 0x95412986fb0002)) (q (w 0x607886c70e06 0x95c12987d70689 0x3aa02bc0010dfe 0x18ac05d86810276) (w 0x15c1ac835b0e3e 0x13c355825704b2 0x1f22000c0010dfe 0x18ac3d880bb159e))) (q (q (w 0x1d4363825106b6 0x7ec37082310d1a 0x279202bc04f0d56 0x147c179860500c6) (w 0x4118868d00ae 0x95412986ff0df6 0x1c1c0fd86e104ae 0x1baa000c04f0d56)) (q (w 0x27e2027c76901ce 0x1e3c237886708e2 0x17e09a880880af 0x1da4054c155098d) (w 0x35e09e86d88197 0x932075c9b50815 0x1f740c28197138a 0x2d842f540ef824a))))) (q (q (q (w 0x3ce215864281e3 0x7ec12580f10df1 0xb41f680f30b22 0x4ec1c58b6108d2) (w 0x3c61b58468805b 0x1a5410181310a2d 0x1b3c07383371672 0xd3c39480ed00ea)) (q (w 0x3ce3ad83b70e9a 0x46e0798619042d 0x53409ec5550eb5 0xfdc3a341558292) (w 0x1acc45b8aa282bf 0x18cc05688d3003a 0x80c10686e90d66 0x5540af813d0412))) (q (q (w 0x3cc26082170422 0x60c1cf41638e76 0x18cc19683cd015a 0x7400a8933116e) (w 0xeac35987510e76 0x57c08d84930986 0x216c1ff83df0982 0x8440aa816302a6)) (q (w 0x1d6a079c0f3042e 0xea2079c0f3076e 0x65c40d844d05ce 0x2b40ee84cb0a5a) (w 0x1ba435988b7147a 0x46e319835b066e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,67),(1,83567246057496),(3,1053948977983152251),(5,136352395387000),(6,1892467),(9,12986944727089064566861),(10,1425561),(11,14942272563558670942214),(13,1523798),(14,11677450286),(16,36876517660835281210163250),(17,1099002566376079474),(18,127242025229758921382625287),(19,5132063684858842682934220147900441),(20,136903225057464),(21,132506655146159),(22,9150580439648188506174),(23,255044967790932804960025493521),(24,109413756493959),(25,7305698874393506152583),(27,108203325476538538166771791),(31,105564793479192),(32,64080743203950997856845969),(33,933974),(34,129205704024239),(35,284758551601733291994249576486),(36,5111761500859396926670839136649238),(38,2474753587290744318060569953755168),(39,12550144064),(40,4501397412237386694678),(42,12885426239),(43,41374696107530867356059210439863975958),(44,7140235153751439452691640003190854),(45,85766269313049),(46,100949475338882491699814414),(47,132506654728334),(48,127006479409216),(52,132506721591377),(53,16913465433),(54,136355818209369),(57,302086688951636773542775955473),(58,516155),(60,7564079388915934544008),(61,132506923622575),(62,1085481871150940305),(64,614088988730365535160514265110),(66,6957171063876399451797927797981209),(69,1271282688770091462077457424766480533688680471),(71,136904701427887),(74,115456573587507),(75,12281446447),(78,747943138645028863337549426928974219447918088180841365526),(79,87971467559058),(80,63227153539123),(82,1491030),(84,76171181622369505350500384),(90,127005069877363),(94,117269494288334069109948482),(97,8855256894083166822423),(99,138548666441817),(100,71031550081329410503426162),(101,9298239944136298315808),(102,103367622153040725921095702),(105,626472924144799119783128219762),(106,34760417753075723381891134),(107,1080964527627829306),(111,60755865068537200627622038),(115,16980123835),(116,9335174021861411586162),(117,930967483681179397312951549986),(118,36876406899304395855872032),(119,50183468486001163975309707929287254058),(120,36876702047211773090856985),(121,1121458986962075680),(130,886441541578812005919631360070),(132,1121528814205829329),(137,1035911484024758359),(138,106114617417881),(140,2435231451799701569542),(141,328070753989092074165710155065084615188512),(143,132506923581645),(145,626472924403049034864165142642),(147,1932160244524965910),(149,1324087980348203014),(150,1324114368627269638),(151,1058472917770231922),(157,1007731),(158,1121523862913040474),(160,6490997543674864084549563834621984),(161,1040455771018674311),(162,16912957503),(173,131951596798041),(175,1121525515335024754),(176,871586261218094943512927412312),(183,1139547609016713330),(187,1085496716571304081),(189,13208332681419566997542),(196,8523260553249638703167),(197,1040428832446890127),(202,1693488165703065656),(204,4243161012903638188054),(206,15827743312240104103961),(211,9298280538107340922913),(220,454634856505789181738788928763192777687106),(223,136355146326136),(224,136904903041251),(225,16107307089),(226,102816619585650),(227,8892384600202501554351),(228,102816350888050),(230,9335174026261203189874),(231,1135012668878102561),(232,139104396075234),(247,100616455217266),(253,1581239),(254,9298226493270062104711),(259,106114617442457),(261,626464155300031761076726513689),(264,136904902140018),(266,1581089),(267,16711630971),(271,105563586428961),(277,101167352037529),(278,13355924648408021327914),(279,12885418039),(282,24831221861),(284,136905574195408),(285,12987052816778656350240),(286,102266796621887),(287,10201276494),(288,100067236323391),(289,1116992773615525945),(290,11806208975238511067168),(293,105563317084184),(308,56826525286097205461726660409856114694),(309,12953518237),(311,36574286124867380379582496),(312,819741448072519713),(314,864787345521631265),(321,12322888955985366491143),(322,1139547061341741273),(323,12953264191),(325,15436677319),(326,36876185511349515530584126),(327,4501550546720553156664),(332,277330306792439746886575341625),(334,106113610776600),(335,124258908258418),(337,16912957563),(338,126456722677824),(340,139104396075184),(342,15827815375332907941905),(343,13873626949019069382712),(344,9335137974922652164248),(348,1116978476005138519),(349,13691871370),(351,13355992207350703988813),(352,1504253408134668358),(356,1581209),(357,139104396075216),(358,16711688225),(359,1139547611298463896),(363,8296332496021207130562548075782162),(366,1360485670062857004655012549679156810356015110),(373,8855301930079440609313),(375,279805582297415733729571758112),(379,102264782938136),(381,20273019095622507366446447916373786656),(383,1040432681274720431),(386,36876037923889975262691350),(387,837769594503962681),(391,34760011924706101771714630),(392,9335137998014409965762),(396,11142342363015744405542),(397,124256760512626),(398,1085494517279613073),(399,12483256398),(401,13651644583309428244530),(402,136905372598447),(407,14832787602),(408,1053967119858139311),(411,12885418031),(413,302093943761104214360051925048),(414,1121515066820337809),(419,5387097863744825712655),(433,76171514199765411928932528),(434,67793102486619682687750833450011328537),(435,127008761127095),(443,7626485626920758319577906935300162),(446,95662746558487),(448,134155586650226),(456,1080925488857841736),(457,1121515066820518030),(459,102266796204086),(460,1121528812058198169),(462,134155586912370),(463,134154512908402),(465,1585320401323098192),(466,1585320401323098144),(467,7158178969948368552070),(468,1585320401054597152),(471,129208120270962),(472,194621209362531),(473,194621209395299),(474,96217536315537),(475,139104932790386),(476,15436898419),(480,12483256416),(483,1139543209359646895),(484,12953452697),(488,7158165463547801387146),(491,134705409581170),(492,124808731189362),(499,8855256877588881588278),(501,55616491367525793297227912),(502,704545),(506,139104933027954),(508,139104664330354),(510,127008761110705),(514,128655075270710),(517,1693419987324829752),(519,1058473471284674674),(524,71032730672954528108724358),(526,1693419988130267192),(528,111225344855148633803726895),(530,9150422813657874776121),(531,16913014968),(533,76166569783223191328972825),(535,29319661219450040407744537),(537,134704335839346),(539,2474753587290744322564169581133856),(542,13577312604387052888081),(544,136905641074802),(545,837753100084912186),(548,1085494516138827951),(551,6937153573743423205664157828890646),(552,4501473984977668915238),(553,1819521877275213875),(556,7084369463005371957271),(557,684600475714789463),(560,72541305110521234890358846),(561,13872496542212319518776),(562,29319698144468883111936022),(564,4501442453732426498080),(565,1017928977057505394),(566,29319698112943136233275424),(567,4501284807952044539926),(570,204517015437396),(571,639039),(572,27716960318),(573,4501550553317622923320),(574,28992028734),(575,10268885137),(576,28186722366),(577,864786796168028223),(579,27918286910),(580,28723593278),(581,41210936217145906969877612866453569592),(582,28455157822),(583,3948017612972844769342),(584,101167351881842),(593,139104932954226),(600,134155586928754),(606,124259378307186),(609,136905574072434),(611,4501442451532866371616),(612,626464155300031761626482327608),(614,911198830800867222780734087185),(615,4685796227187585439156907138277398),(616,1751936541212688390),(617,299615645461891783584133873686),(618,6711361570),(620,12322933991431280402446),(621,1597526),(622,27448344610),(623,3449143),(624,113643565487816607464349721),(625,4501442453731889627168),(626,3547439),(627,12550561906),(628,13577312602188029632529),(629,86321931640974),(630,4501528034770401509438),(631,11806425149669892284448),(632,1135043460707270770),(633,3350807),(635,3547417),(637,842274297670410354),(638,13577348635934797389872),(642,3187043),(643,27112800290),(644,36876406899306595483246654),(645,3186983),(646,1040455772025577647),(647,3350823),(650,3383599),(651,842274297670320242),(654,138555109695602),(658,93698355499481792522690582),(659,36876702047209575275806752),(663,3547447),(664,13872496542762007986201),(665,871582330290318916059782643791),(666,3350845),(668,15705358563),(673,3547457),(674,30226576990133590396829762),(675,247615514129579597174357114886),(676,1139547609419432119),(677,14942313105852063088706),(678,124804368777350),(679,80273610948643),(680,15052993570294320398402),(681,80273610948709),(682,1139547610493157490),(684,12282175623),(686,8338874179505261527154),(687,1349335297463611990350640413746811213680492578),(690,3514711),(691,3514703),(693,12618036865563303231567),(694,139104932823154),(696,1116998272919207993),(700,1058467422225785007),(701,3416411),(703,1121525515335098482),(704,3514715),(705,206716307021912),(706,1035908187906162790),(707,103371643863014263818477614),(711,279794095952431733781381193750),(712,12214255649),(714,1080944184179867760),(717,127558852821192),(718,4501550525277861707808),(719,3579060206902842753046),(720,1058472918307094642),(725,1139544861915308146),(728,12987052816778052313120),(731,34088149114895),(732,85771705991302),(737,1040433780853497971),(738,105564793995327),(746,837770698043023475),(751,12618009843414642122777),(752,1053922586415644778),(755,103367400792108542871592982),(756,3416427),(758,103371643597288691664085014),(760,1053944577587634200),(762,596739995343772621286876340279),(763,122408203798455938494070850),(765,873801143792222322),(776,102264246067216),(778,1053921484755968033),(779,16376160370),(780,12550856818),(799,4685796227187585439156907070922774),(808,32342566113845914806902846),(809,1053944579668443311),(810,132506654998704),(813,1116994972370542650),(815,103371643597287042329468950),(817,107214867447922),(823,105565331505198),(827,9187523493234663153830),(835,1040432681274704047),(837,139104932470898),(840,12986944727088460570656),(844,108202661326189092844003375),(848,4501298322049528627232),(856,126456320450662),(870,136355548889177),(877,1040432681274695833),(886,8523238031402606903359),(902,1139547610090733682),(908,1139547610090717298),(910,2089328376143321542753173115240473),(918,109412029908202684592807978),(929,132503433502859),(931,1058473471284396146),(939,284755528844462396549617623062),(946,3984978655114472964138),(960,134155587002482),(962,16913350779),(963,6899906522572792053874),(966,15704481907),(969,1080969475363045439),(970,12322934001327489499206),(971,12323542065895017365574),(972,864793393238073377),(973,3383655),(974,15704998011),(975,47153420176756252923641888),(976,1117019159009239136),(978,9298280541961001042096),(979,3449209),(980,4888645085047202400040100240490528),(981,3088753),(982,299616552525258935523852427281),(983,842269347720290438),(984,12416393279),(985,13577312604388730871887),(986,299615645461932311582263738393),(987,128655746359360),(988,9298280541961001042065),(989,36876702132777966987829273),(990,522480783928574002),(991,107214866964595),(992,56521783595018683849302078),(993,1058472918307430514),(994,3088743),(995,3689727158896883679266),(996,58639802162356030840946826),(997,3481959),(998,7084333430913241235519),(999,1121502972125511855),(1000,12282380438),(1001,36876702132791713634910270),(1002,129205167079599),(1005,8671010165468115255410),(1006,11142297321521979711530),(1007,105563317993505),(1009,837749804301860987),(1010,36876406755174912585228320),(1011,842273744894345302),(1013,105565599522880),(1014,71031550081329410167849074),(1015,36875816562956691560407057),(1016,131953878589552),(1017,36876702047209025519992864),(1018,1058472917166243954),(1019,1121499123901980838),(1020,767592648161838583403851997206),(1021,15772016779),(1024,102266258858047),(1025,1666398940054568995),(1026,111829881547431942942285874),(1027,70729023456002577330749554),(1030,36574175493948582075613232),(1032,36876480735830733566230570),(1034,1139543212648317130),(1035,80273610948694),(1037,3514721),(1038,279803768576604373966018437152),(1040,3481935),(1041,132503433502890),(1043,80273610948698),(1044,138548264124550),(1045,83569393803297),(1046,80273610948704),(1047,837749804301860922),(1048,34155733468823776722993184),(1050,12282355847),(1051,3383607),(1053,72542411915160707647619104),(1054,2810167),(1055,3449175),(1056,3383639),(1057,819735405792378934),(1058,1139543212648169648),(1060,136351656386614),(1063,1116998272918749241),(1064,14315123807345938333762),(1065,14764908622),(1066,136903694680231),(1070,105565331505215),(1071,102816552321087),(1072,1062978718233223343),(1073,105565330866239),(1074,132504104665263),(1077,127008761045158),(1078,102816551534646),(1079,2028481148843671343925058345254918),(1081,11745411217),(1082,105562780581921),(1083,15503581329),(1084,864770299802632225),(1086,132506654916783),(1088,2941271),(1089,1044962120432017583),(1090,1116998270368808993),(1091,864793392701202465),(1093,132502896590993),(1094,12550791307),(1096,1053947876122378273),(1097,80273610948686),(1098,12483256440),(1099,614065412093956037870889713696),(1100,1139543212648046767),(1101,1139537162514776127),(1102,138553900851271),(1103,102816686727315),(1104,127008157278374),(1106,3481969),(1110,136903694753952),(1111,132502963200105),(1112,136902151102624),(1113,1135039612953501872),(1114,12550856851),(1118,131947905630289),(1119,1531955),(1120,1581216),(1121,450396248902615046),(1124,3416435),(1127,106664910053514),(1129,129205167136943),(1132,9150639005139001606187),(1133,9334989346784066486350),(1134,15705071739),(1136,15704932475),(1138,8356949506672030891834229574074393),(1139,1139543212648317098),(1140,846820506821127387566534443087),(1145,3481963),(1146,11745443982),(1147,15704481888),(1149,8855473083357954695207),(1150,1139543212715163824),(1151,128653062004760),(1152,1139544861915766955),(1157,648571678695759951),(1158,3449191),(1159,1135033562148757543),(1160,16175169744),(1161,12987016787981637378080),(1169,129204361674891),(1171,684627416971264024),(1177,119311240331438),(1178,14564253830),(1180,96768768655495),(1183,15772115083),(1184,16712106200),(1185,35365286531782856464203842),(1188,2028466290842674116885172300431366),(1191,100063276326966),(1192,124528694463667648135364664),(1195,132502963167313),(1197,7084346957653296545808),(1201,34760233285634986286137366),(1202,13208413754460270772294),(1204,12282372246),(1209,127558852821209),(1210,136904768684199),(1211,136904701657304),(1213,13356212883732445225039),(1214,132506722107537),(1218,100949475365906288218857546),(1220,100066296062006),(1221,1058448728581857422),(1223,12618009843415447429145),(1224,136905372598417),(1226,826981124880988234435349045318),(1227,279805582297415733728296304662),(1229,1116992773347090489),(1233,864786796167815192),(1235,136902151110816),(1236,31133529501159257752748050),(1241,1581213),(1243,824254399454986286),(1247,136904768684215),(1248,15704973435),(1249,129205167054990),(1252,129207784399023),(1253,284758853980834210783664201807),(1256,105563317551137),(1259,103375480398456633684475911),(1262,614090803521092542702476001312),(1266,100617059180686),(1270,15237447501882203758617),(1273,74962255802767520559513632),(1278,1121515617918664857),(1280,109411734719758510718410799),(1281,11745239175),(1282,264948790447315183715521740814),(1285,842273746773524627),(1286,136904701575351),(1287,299615645461932311582196629529),(1288,1751936542353670150),(1290,134155184111680),(1292,16979435613),(1295,916144242363741077015062536274),(1297,139104597401805),(1298,10738581527),(1301,136128068501605072126751667837006543773702),(1306,100617059221646),(1308,1080969470195408960),(1313,12618090910408166268950),(1314,12618090910408166268998),(1315,614090803520930396626706169918),(1316,93694961032856553415557145),(1321,85770027606041),(1322,116009685147786),(1327,106113677402193),(1328,129205167079563),(1329,15772115119),(1334,1085463728604979342),(1335,105563586494497),(1337,129207784259722),(1340,106115221553297),(1342,222109201481812),(1344,16376365152),(1345,873796744135131270),(1347,1932087675817869326),(1348,1040432681274695830),(1354,8670987639222433071242),(1357,4501442438886804815897),(1362,1932092624492707862),(1363,127008761127078),(1364,136905372664016),(1369,100615448510550),(1371,873799495061913738),(1372,1035927976296177703),(1373,84122774093914),(1374,1121528814205796553),(1378,12322888959833724805134),(1379,1040455771086053542),(1381,70730536107031019956355210),(1383,102816082387007),(1385,299615645461887267889878343702),(1393,127008760971398),(1397,101716570980494),(1399,1135023668021428381),(1400,12416573610),(1404,10738647055),(1405,139104597442794),(1407,106115355648058),(1410,1139543212648366256),(1412,12322906976431257542670),(1413,96217066496016),(1414,1053947878135644223),(1415,138551351492671),(1416,6899870505320913616959),(1417,138550680338495),(1421,16913014945),(1424,100067236380735),(1426,2028466291749516073564784185065478),(1427,87971199041671),(1428,96218006102151),(1430,1058470169796796554),(1431,1035933479626129471),(1437,864791193677455376),(1439,1085484072456175761),(1443,14027382918),(1444,128655344214191),(1449,136904701657263),(1451,129758144512204),(1453,96768768655499),(1454,74959009283906837427200087),(1456,16644243545),(1462,100617059246230),(1463,101167352111257),(1464,15637799054),(1465,1135044011470176432),(1473,14564303000),(1479,13208386729564038815782),(1482,1053944579198673062),(1488,14027415690),(1493,7181434955),(1495,16712081601),(1496,12953452689),(1503,1103499017432834196),(1504,102816284008587),(1516,87971467567251),(1523,1085474175173714095),(1529,127005875183766),(1533,7852630112),(1536,15503999161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2076544 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cec08d82030279 0x3cc3aa8baf07f6 0x25cc4bb411b8d2a 0x46a09ec3fb075e) (w 0x24ca08dc74d002a 0x8e40a388a10882 0x5561fd844d1552 0x1d3400a845b098d)) (q (w 0x4f4108815505ce 0x1cec34a83370236 0x46e0798755175e 0x9e404781230eb5) (w 0x1d341cc8633085e 0x111c35982e705a6 0x46c0d287cf064a 0x1d545d783fb0dd2))) (q (q (w 0x3ce39d870501e6 0x18c0d1803d00ed 0x1d3407d820710f2 0x3cc07d88b113a2) (w 0x183407f874c8237 0x2744104824d035a 0x3ec08d80150c66 0x2e0c02040f381e6)) (q (w 0x24cc3ef82a701f6 0x106499826d059a 0xcd454081011429 0xb3412580410666) (w 0x1be441587688083 0x1061668041076e 0x15545c1844115dd 0x53c0a984a10936)))) (q (q (q (w 0xb3407d8a6f0082 0xa422083728083 0x52c0a4807f0936 0x68c0318b710326) (w 0x10416680fb0fbe 0x2dc44ba81928053 0xa43ef81a300c6 0x64a014c2cd0082)) (q (w 0x384048801504ea 0x12840ac815301c6 0x83407d88ad10aa 0x18c03b40418052) (w 0xa407d8015007a 0x1b8c081860680ff 0x3dc1f540918e12 0x38e00a80fb04ea))) (q (q (w 0xe9c0088169100d 0x64c47a84eb0266 0x46e0d3876881ff 0x1f3c07f8bd904e9) (w 0x22c403f821f0122 0x1fe01480fb002a 0x42091c0bb12d1 0x15fc3fd828b0066)) (q (w 0x38c2aa84eb0236 0x5440a9821f0122 0x22c403f81470346 0x834020836f002a) (w 0x1da2014c0fb0052 0x1fb2020c217098e 0xa2c0198041008a 0x1284587834f06de))))) (q (q (q (q (w 0x54c09189230386 0x6940d081a302a2 0x15fc1068029028e 0x3244c5407f802a) (w 0x70c0204091808a 0x18c08680768083 0x3d4070403d807a 0x12840c9815901ee)) (q (w 0x10203bc20d10aa 0x244331803d0f4a 0x8340148b0f0ff6 0x1fc03b834f0792) (w 0x288c4fe4041802a 0x1041db83f50c2e 0x106106801516de 0xdb430b80d30961))) (q (q (w 0x8341db83f50aaa 0x84401480ca80ff 0x1dc1a78b73161e 0x1fc1068b6f0792) (w 0x32a03bc0150082 0x54c250834f161e 0x1fc03b81a50342 0xa45b780410422)) (q (w 0xf6a020c015041a 0xfdc10181390cee 0x1fe1fa82ce80ef 0x82403f8209084d) (w 0x7042aa407f8082 0xccc2b6409181d2 0xedc45083730197 0x34e02080910292)))) (q (q (q (w 0x14e2070c4bd0e19 0x34e1db80e101a6 0x236a065c0cb076d 0x77429587cb0d32) (w 0x1ddc47d86bd0186 0xc240db816e8187 0x210441b834903b6 0x18e434c837c81c7)) (q (w 0x5d405280e3015a 0x108435740e98f36 0x14fc45280e90d6a 0x128c20d84ef0a76) (w 0x162451c83a881d3 0x1bac22c86a901c6 0xeac19b80c301d2 0x240457840c3814a))) (q (q (w 0x7c410180c30cde 0xdcc15382ab0aaa 0xc443ed868b0196 0x185c07080d30802) (w 0xedc1fa834f1706 0x30e03f80410052 0x122065c21708f1 0x1a9432186c3015a)) (q (w 0x29401480cb11a6 0x1f6c03f80c3161e 0x1045c184970c2e 0x243c52486c28093) (w 0x63c35280cb8c86 0x1f6c02484470822 0x2940208b830986 0x7c403f80c3161e)))))) (q (q (q (q (q (w 0x185c0a7814902ae 0x11e2024c837092e 0x30c58780490422 0xa5c3e3404980fe) (w 0x2b41c7838d01a2 0x1da432183a50752 0x3cc00086850ee6 0x30c05280410052)) (q (w 0x13d42c486c303e2 0x1261a780c30092 0x1e2c04787e50d49 0xdcc1538abd0542) (w 0x126c108842d0882 0x1c945c183f70fb6 0x1b0c37c864303e6 0x30c03f8b0f0092))) (q (q (w 0x1e2a069c0290082 0x10bc30e82f10f72 0x1df439c889d005e 0x190c37c80ad01a6) (w 0x12436187690e4a 0x1fc0208029014a 0x20c2017c34f0186 0x12607682ef0706)) (q (w 0x1874352821700e5 0xd8c3dc8be709f6 0x2274024878b07f6 0xd3c01480f30e72) (w 0x1c943b4802f0406 0x1fc37c80410c86 0x1ce061874b0efa 0x30c03986190289)))) (q (q (q (w 0xbe0178077005e 0x1df406383050e71 0x6c0a280a30ed2 0x215428b81ed042e) (w 0x30c0208203141a 0xb4c0844073805e 0x57c44e40779552 0xb9c2168149085e)) (q (w 0xfec55480770942 0x2a403bc9410882 0x34e36186f9014a 0x34c05481091551) (w 0x422054c9410882 0x25042208aa900ee 0x22741d7897680ef 0x1dc3c582f1085e))) (q (q (w 0x31c05482110e72 0x1da432186f90d86 0xbc0398b0f014a 0xa4020807f0186) (w 0xe3c1c689428053 0x20f42ef402f8002 0x754062889d0196 0x20a40fe8b568083)) (q (w 0x163c3c5893f023e 0x2b4151831b036e 0x1e1409d83af0e96 0xa8c09d804109ce) (w 0x1ce0f981010e96 0x1de3c8852509e1 0x18fc29682790339 0xebc014879100ee))))) (q (q (q (q (w 0x31c05687850276 0x29ca03bc0c50e96 0x5740db83ab14c2 0x1f2c07781df0d32) (w 0x15dc2b984e50a5e 0x243c02085df03e2 0x1ce403b877d113a 0xa8c3c280730df2)) (q (w 0x1da43a580ad03aa 0x1e141518a630d4a 0x6541c040418982 0x48447083af0e8e) (w 0x1e9c0ed81dd036e 0x3543bb407389be 0x1de3998755001a 0x1e4a010c4a70041))) (q (q (w 0x1fe03a81fb01ae 0x2192054c27f0bbd 0x22ca061c145078e 0x39c0d4886514c6) (w 0xac458940c38186 0x30c11e8b210482 0x2b426940c383f6 0xf24313865b03ee)) (q (w 0x1b74006889b0342 0x30c36c823d014a 0x7ec03a80e70d4e 0x1b441ad871c8197) (w 0x29e407d86270386 0x226c10489a70792 0x1d435380a50186 0x340d081fb01ce)))) (q (q (q (w 0x7ec073823d0196 0x195a069c1450197 0x190c3b480ad0eae 0x43c08581c30d86) (w 0x34c42f80fb0222 0x30c0fd80a50196 0x217c0738b1a8197 0x35e0a280d383f6)) (q (w 0x38603a80d315fd 0x192a071c3af1801 0x294056899704e2 0x30c36c86270d4e) (w 0xa1c03a86d10886 0x2d22061c0d303f6 0x32c061889b01c6 0x8f406b80e10492))) (q (q (w 0x13a2061c1fb01a6 0x10941f0840b0f56 0x15423b80750dba 0x81411540cb8186) (w 0x9e423286d081a7 0x196c1ed80fd05ea 0x28c313807f0036 0x2a2436d844902a6)) (q (w 0x4c423b8b490ca6 0x21dc300822f0d4e 0x1d406180551002 0xd9c00683ae81af) (w 0x1b2406b8923156e 0x1a9c02a88010262 0x386061822f00ea 0xc449a83d7093d))))))) (q (q (q (q (q (q (w 0xfdc04785d505fe 0x1a9c0708b530406 0x154400822f00ea 0x7340a240318186) (w 0x80c2ea8ab71246 0x8bc35381310d92 0x1d406180551002 0x196c269807e811f)) (q (w 0x2ec3a184250036 0x1b240f68ab70146 0x200411786a70262 0x1d436e80c300aa) (w 0x38e03a86d501c3 0x6c03a83130d9d 0x1d0c49c801081d3 0x1d435381310d92))) (q (q (w 0x30c02a8801045e 0x28c5858a3481df 0x3bc03f84d30196 0x196c00d80e903de) (w 0x38c0f88201029e 0xc436a808f0dba 0x8bc03a86a70262 0xc606180551002)) (q (w 0x13040f787470915 0x80432d815703e2 0x19c5ad8b490406 0x1a9c098814f0326) (w 0x154400822f00ea 0x208426c40e38186 0xf6c50f82790b9a 0x180406586d515c6)))) (q (q (q (w 0x19c03180e3119e 0x196c0c98b5b00a6 0x80c100814f02ae 0x4c436484770982) (w 0x1a9c03f80551002 0x32e061822f00ea 0xf6c06b8935093d 0xff40a987c307ae)) (q (w 0xbfc34385c30182 0x1d435381311512 0x30c02a8801045e 0x1b5404780e081af) (w 0xc403a80cb01ae 0x1544008be70063 0x1d4364822f0d4e 0xf1c0a2408f8186))) (q (q (w 0x2004018808f01af 0x79a018c0c300aa 0x3bc467809901ae 0x4c43648743034a) (w 0x200411780750d4e 0x23e01880c300aa 0xc2404780cb01c1 0x2440a240998062)) (q (w 0x34c2ea8ab71246 0x4c436486d50132 0x1d435380551002 0x23c06580c3045e) (w 0x2b1a048c0310612 0x24417f85c307b2 0xc4184808f0196 0x1d435388010262))))) (q (q (q (q (w 0xc60618055045e 0x3430c40758c32 0x24fc018408f8062 0x1a5418980470d3a) (w 0x11dc19b869b0d26 0x23c3e881b70186 0x1594241834a8123 0x1a741d683d30b46)) (q (w 0x28c05d81e514c2 0x1a4c13f80310122 0x23c06183370d36 0x1f32048c12108ee) (w 0x2460618091026e 0x1a5204cc16b11cd 0x1a9404c869d100a 0x1fc1a5856f1192))) (q (q (w 0x6dc4d18ad306c2 0x7a435180a30176 0x2443fb81ed156e 0x1a3c01880550772) (w 0xcdc34d869304fe 0x15623b808f0186 0x15cc34a88f30459 0x22d402a80748123)) (q (w 0xc4c38240558062 0x6dc0e285e1008e 0x1c0438880450242 0x1f240f681eb0012) (w 0x227c0478477159e 0x179a004c03100aa 0xeb438283d31102 0xf442f0846b04fe)))) (q (q (q (w 0x11dc52a8ab30b0a 0x48406080a3113e 0xc402a87d50a72 0x2f04047800903ca) (w 0x240f280550062 0xeb44b18704808f 0x161420c8b5d0e2a 0x15444f8a831566)) (q (w 0x2405d80c10146 0xc428b83b90fee 0x11c0f481b7011e 0x30402a80310f5e) (w 0x282c40b40098012 0x20d40188acf1622 0x11e06183370d26 0x2fc0f183a7044d))) (q (q (w 0x20d43808031008e 0x30c00483370d26 0x19441a87e6808f 0xc419b8693008e) (w 0x7bc3c340478186 0x1560188165106a 0x209c03ac2b71409 0x17842c283ad04fe)) (q (w 0x2660ae804708ee 0x282a03ac07508ed 0x14c0068099017e 0xc40b38165106a) (w 0x1560048aeb00aa 0x18642c383ad0121 0x1a6c023803108ee 0x23c048c0c3066e)))))) (q (q (q (q (q (w 0x268c0ae804706c2 0x5ac34e80090f62 0x15406183370062 0x2fe10186a28133) (w 0x2406183370132 0x74434e409980aa 0xee4177809100fe 0xc4c2e284830d36)) (q (w 0x1a9434a800d01f6 0x2644db861901f2 0x30c018833708ee 0x57402380090f62) (w 0xf84205409180aa 0x2c14420807f0bba 0x240f886a50b0e 0x30c19b869b008e))) (q (q (w 0x80c0a781570d46 0xcdc01886190012 0x1d434a407f8186 0x14c0ae869d075a) (w 0x30c19b80910c32 0x11c13f803100aa 0xd8405f407588ee 0x11c34d807500fe)) (q (w 0xcdc00487b11346 0x88c04780550186 0x88401840478062 0x26004804703c2) (w 0x30c004822f1091 0x29b45018b10808f 0x11b435e82f31676 0x1644597827f1062)))) (q (q (q (w 0xadc4318047014a 0x262407a8a63161a 0x1acc23b803110ba 0x15600480c3045e) (w 0xf6c0e1827908d9 0x1bb45b881a300be 0x2c3415b80550312 0x11c07a886314c6)) (q (w 0x21744c4859108ee 0x30c11780090d66 0x286418740478062 0x2cbc15b89cb04fe) (w 0xa4531800d161a 0x1acc42e80a508ee 0x30c11780090d86 0xe4a018c0470062))) (q (q (w 0x218c1ad86250f62 0x11c018834f01ea 0x2442e8989014a 0x2f2004c0c3045e) (w 0x19f43bd80571422 0xa041a186b90ed6 0x123c1cd828d0ca2 0x4189835706b2)) (q (w 0x1a443e340318012 0x40c2e7881b008f 0xcf4238861308ba 0x1b5410681bb093a) (w 0x1dd43bd87fb165a 0x1bbc31c876b0cfa 0x4ec00683b90626 0xb7a02ac001014a))))) (q (q (q (q (w 0x252202bc3890736 0x208411a80571006 0x2bc058857b1192 0x9fc0288487091a) (w 0xd5c1ac834f00aa 0xc4189835106b6 0x24052800d0276 0xa0c04480b280ab)) (q (w 0x17fc279802105e6 0x127419e855108e2 0x20842c4820d0d22 0x9fc028848d08f2) (w 0x164442486250d72 0x3409d80550d6e 0xd6c1ab834f0626 0x400480a506a2))) (q (q (w 0x7c515812a80ab 0x165c1d983d3022e 0x9fc2a8854b0a1e 0x7e00082b3056e) (w 0x7c1df83bd0795 0x15ec486882100ae 0x121c240848d00a2 0x2413f835106ae)) (q (w 0x1d65318210803f 0x225403a8a63037d 0xd640ba801f00eb 0x77a00fc055014a) (w 0x137c14f81b71352 0x1fe00480010902 0x1a4414c85b70d41 0x252416e879505ca)))) (q (q (q (w 0xeac1e583d30252 0x1bdc3b8868300fe 0x20842c480290d82 0x12042468479121a) (w 0xc2418a834100ea 0xd5c1ac827f003e 0x2402a80a506a2 0x4d4571401f8002)) (q (w 0x27203ac3af025e 0x141428583b1025a 0x15c05e82810686 0xadc3b88357091e) (w 0x2084243857b0f06 0x41ac81bf091a 0xec44bd407f8012 0x152c30d85971116))) (q (q (w 0xa343cb82e905e6 0x17a4410807f067e 0x6fc15b8487091a 0x1dec3b880750f06) (w 0xd5c1ac81750d82 0x7c02a80a506a2 0x15401480090002 0xa341da81c2803f)) (q (w 0x4840ee80a30686 0x1560048b6110d6 0x10740db84710701 0x166c09083df03b2) (w 0x1e9c031831d14da 0x91203fc00909be 0xa34172806f00e2 0x150c2468821056e)))))))) (q (q (q (q (q (q (q (w 0x1fe2037c00908fa 0x183c03782790686 0x1d843b3805500fe 0x2447b848109be) (w 0x23410c811880ab 0x4140834308de 0x10d415740718012 0x17dc44585d70d9a)) (q (w 0xa3403782bf0c1e 0x101c116815d00e2 0xadc3b3875d02ea 0x1e9c24385e90ec2) (w 0x2400088f70902 0x65c27e86cc80e3 0x57420181911116 0x1d9416387c680ff))) (q (q (w 0x1bc029860f00fe 0x1d7c13f865105ca 0x208403883ab00aa 0x1d8424682b7114a) (w 0xd743ae867b11ee 0x4004876706a6 0x165c15e85f680ab 0x10041d583b316ae)) (q (w 0x13ac32c40718002 0x12c03c8039105a 0x434209841516ae 0x12cc035403980c6) (w 0x10741e084710af2 0x1e6c3e585dd091a 0x1d7c3b387a112ca 0x5dc366404b8012)))) (q (q (q (w 0x29b436640798096 0x24341e989650242 0xaec43083c10902 0x1fec3af827f00f2) (w 0x1d740388039075e 0x18c5b08767014a 0x203436640398012 0x644445827f032e)) (q (w 0xeac1d784110ebe 0x1c620d80630ece 0x1574219832f00d9 0x2d8432c84eb0636) (w 0xe40388a6300db 0x29435a805500c6 0x2c401a80248073 0x26c4a480db0252))) (q (q (w 0x9fc410865905ca 0x1fd43af8481091a 0x29cc416818d0106 0x19c03280f701ea) (w 0xf043ae867b00a6 0x298c036800914c6 0xd4c1ae8b61069e 0x29435a80550ece)) (q (w 0xf7c0d28446804b 0x24344b283cb0d9a 0x1d9c0b383c10902 0x244436640358012) (w 0x12e5d082bb0096 0x9fc0258035082d 0x67c40640358ebe 0x106c03584230d9a))))) (q (q (q (q (w 0x1fec3af827f006a 0x183c01283ab075e 0x1d9c42780550072 0x7c35a86eb0052) (w 0x19ec4614025814a 0x14405880af0eba 0x24189875f04fe 0x94006813b0002)) (q (w 0x7e052801f0d6a 0x14b42b285e70051 0x7cc3af8ab903ba 0x1ad431a80ad0dd6) (w 0xa2012c009014a 0x2d843378025001a 0x11a012c01f002a 0xa409d84790b12))) (q (q (w 0xd4401f86370c42 0x2d84012835706b6 0x4052801f002a 0x2724398401f8012) (w 0x13b40dd83ad0d96 0xee409d872f0f7a 0x2943578313001a 0xa439b40258012)) (q (w 0x1cdc106823e806b 0xe6052872b06b2 0xe424e84710049 0x541ac8737006a) (w 0xd3c00f823f0e56 0x6e4271401f814a 0x18341e582f3075a 0x128419e83df10f2)))) (q (q (q (w 0x29413f874d0e9e 0x12344108481121a 0x4ec394800d0ea2 0x3cc10680090002) (w 0xd6c1a887590c66 0x7c3a6835906ae 0x19f200fc34f014a 0x9608b811d02f6)) (q (w 0xea201ac1130e81 0x24263403986b6 0x1dac33e886e807f 0x159c4eb8313091e) (w 0x1d44522827b056e 0x1dd425284890aca 0x11e00080090e82 0x21c023834300ad))) (q (q (w 0x12242c085670626 0x1d043af82b7094a 0x11e00487750ea2 0x2ec0838af91611) (w 0x197c01880350736 0x15943af865d008e 0xc4c244848f0ace 0x1cbc3a884a50e82)) (q (w 0x1fda018c0090eea 0x11e10189bf029a 0x41c2758b270021 0x18e400a865d0ff6) (w 0x12240188565131e 0xc4c09d86b90e22 0x14c00487510e82 0xee40e8877c8097)))))) (q (q (q (q (q (w 0x1ae09f81ee80ab 0x243a2815b00ed 0x1c6004818480db 0x77a03cc00903b5) (w 0x24234407f8012 0x21e004846e8107 0x11e2044c0010abd 0x2423d408d8012)) (q (w 0x2460048508811f 0x121a04cc0090901 0x24244409d8012 0x2c6004848c815f) (w 0x1512059c0090f51 0x42a540bf8002 0x30e00088508183 0x1342065c0010aa1))) (q (q (w 0x416b40d38002 0x35600480d481af 0xdda00ec0090039 0x2426740db8002) (w 0x38e00487d281c3 0x5a074c0090a4d 0x2414740178002 0x3ce004846081df)) (q (w 0x10da076c00901d9 0x2426440f58012 0x3f600486a081f3 0x1d92084c0090609) (w 0x4045410b8012 0x446004844e8117 0x27ca089c0090f3d 0x2452341178012)))) (q (q (q (w 0x46e00487ba8233 0x1f0208ec0090f79 0x241b2411f8012 0x243f741238002) (w 0x4ae004820a8253 0xa3205ec0010179 0x243f9412d8012 0x4c600488e4825f)) (q (w 0x13209bc009112d 0x2419d404d8012 0x4f600484508273 0x20ea028c00900a1) (w 0x2440841458012 0x52600485f4828f 0xf9a013c009004d 0x24215414d8012))) (q (q (w 0x400482fa829f 0x50600481408003 0x3c2016c0090059 0x2402440f18012) (w 0x54600481988093 0x1da039c00900e5 0x2401040778012 0x860db80788013)) (q (w 0x25404341538a5e 0x7ec0304095811e 0x30e06980c280c3 0x2c20aac4dd0195) (w 0x5665c781578f96 0x2a920adca630039 0x46c04380af08ae 0x2ba043c1f7015a))))) (q (q (q (q (w 0x34c05e411b8aca 0x5a40998010817b 0x69447a819309d6 0x97c2a6855c81a7) (w 0x2d4316415f8022 0x137c03f801b015a 0x20bc0dd87bf0132 0x4412d83dd0242)) (q (w 0x2a540b9407f8a9a 0x1fc356850d016b 0x4412e825b0a9a 0x57c286816c80ff) (w 0x4412d854d00fe 0x154c2a784d480ff 0x1fe03f815f841e 0x3520b1cbb10dc5))) (q (q (w 0x20b440b892706b6 0x16144498015104e 0x2a4493416580fe 0x159400a8817105a) (w 0x1e1c42188dd015e 0x1534008825d016a 0x2a603f858502ca 0x1c842ca83e10f65)) (q (w 0x1c942dd8719102a 0x153403881698a2a 0x1c6092825d04be 0x97412f854d02d1) (w 0x165418c816282d3 0x20a412e854d102a 0xd1c0b487dd032e 0x104c20d882d00e2)))) (q (q (q (w 0x210c092815d0152 0x4412e80b50f0e 0x1fc2c281650a9a 0x1c600886fd003a) (w 0x2a63f1804511b9 0xd642d8801904d1 0x1c9438c8721019a 0x2bc2b2881b0d22)) (q (w 0x154c2a7881704fe 0x1614449825f0a9a 0x44054882700fe 0x2d6008870900e2) (w 0xd4402b80e51291 0x179c00c882d06ae 0x205c13f80d50626 0x15942b385530a9e))) (q (q (w 0x59c41780af0b02 0x2c4479872d0e2a 0x1614449815d016a 0x1c4054882700fe) (w 0xe8441640198022 0x1442b3838505be 0x205c13f8109015e 0x209c03f85851126)) (q (w 0x1c400c80110152 0x6407d8053144a 0x9fc54380ae8033 0x161405482b7102e) (w 0x178400c889300fe 0x209c0388011008a 0x181c58589e4808b 0x6426d8ac505e6))))))) (q (q (q (q (q (q (w 0x1c405480af0ace 0x1fc2c288930022 0x11412f854d0aba 0x2b1440b40458022) (w 0x153440a859505e2 0x1c54414858504ba 0x159c47980450e5a 0x224c0ae80af0162)) (q (w 0x209c00c807f0b0a 0x1c2400880710152 0xe2c07c40198022 0x118c17480be808b) (w 0x7e407880e90b62 0x1624062875916c2 0x1463a7808d0bba 0x1522029c5350451))) (q (q (w 0x40c3af4057808e 0xe9a038c6ef0c26 0x72411180151406 0x1bc444886150f3a) (w 0x1c54470878d042a 0x42443b877480ff 0x28c05d8015003e 0xfb403f873108fe)) (q (w 0x1fe44886f10c2a 0x2a63ce80e70f09 0x2c6173881b0071 0x2d601f895701dd) (w 0x11c42978021073d 0x861d2826f0b26 0x29f205fc52f00f1 0x6ec31340e58182)))) (q (q (q (w 0x18cc3188009023e 0x2d8402b86250276 0x2d8423883f5069e 0x2502004c635018e) (w 0x265b08009069e 0xd6c05280470035 0x11e1a78b610012 0x25241c482c10185)) (q (w 0x9fc2f380a70156 0x19ec395800d006a 0x241aa835f0eba 0x15942b3874d0626) (w 0x1cf409d80af0b02 0xa45b04009808e 0x3d407540098012 0xa943af877b03f2))) (q (q (w 0xd652280d504f6 0xd43a680510dd1 0x2342ee80af0aca 0x264486800d004a) (w 0x23a2023c01b0276 0x2b402381fb129e 0x1594004800d0222 0x11e00d813b015e)) (q (w 0x1b94013c0270e71 0x6c09d800903f6 0x21c3574051808e 0x2402380510e6e) (w 0x1d7a023c01b0276 0x404028c72b01aa 0x27440068a45054a 0x290c3ac40578012))))) (q (q (q (q (w 0x7ec2c880ad010e 0x2400d804700ae 0x11e09d80af0aca 0x20c0fc80450e95) (w 0x21e3a4873d0dce 0x30e52181110e51 0xd2063c13b0012 0x17740578565004a)) (q (w 0x9c04c890d011a 0x2bc2b28a45054a 0x4ec0fd8087001a 0x4ac3ad40278012) (w 0x1d343ac86e9005a 0x240fd8087004e 0x35435c40278276 0x31a016c6af0d66))) (q (q (w 0x294006802d015a 0x2bc2b28009004e 0x53c2c840278276 0xfb402b81fb01ce) (w 0x2bc2b28047004e 0x20a013c0090276 0xb9c0984035808a 0x2cc0588540808b)) (q (w 0x10a023c4230282 0x142d04043804e 0x106c46c810a800b 0xb2c48886530f06) (w 0x1e44173861b0362 0x45c39b803f0252 0x1bca043c759112a 0x1bbc02483d10e86)))) (q (q (q (w 0xa9437186e5003a 0x7e4248809700c2 0x2c604381fb03e2 0x50c00e806b0fc5) (w 0x7443f888cf103a 0xc7c4e083af000a 0x2241bf846c800b 0x2cc1d5808985ce)) (q (w 0x1ed43f8842303a2 0x1b2400286b104fe 0x12bc18f866d0da6 0x2d2063c0351382) (w 0x1bbc024812912b6 0x1b943f5801d13ba 0x31c04b8061054a 0x21c02181fb0162))) (q (q (w 0x1192058c009004e 0x108c05982e70116 0x1ac413f87b50fe2 0x7e401a89c1000a) (w 0x1c1439486e90d9e 0x10c0fd80b10cf2 0x160048027010e 0xc9c17680b50721)) (q (w 0xfc0478197058a 0x7e407e80f50106 0x1437c87390546 0x18640fd8009010e) (w 0x2340224005804e 0xebc3d04043825e 0x3e458287810ec6 0xf7c23881970ed2)))))) (q (q (q (q (q (w 0xf04077808f01fa 0x9c00486190ece 0x7ec375876703f2 0x2ac00b4045800a) (w 0x5e23a830b0692 0x176400b86190da1 0x23c2b284dd0a0e 0x1d3402288f7015e)) (q (w 0x1d7433d80270012 0x1bac3b381f90e7a 0x422002c1fb000a 0x3ec0048799144a) (w 0x18437786e507da 0x1f7c04b801d00c6 0x12c200bc61903f6 0x1161d7840f04e6))) (q (q (w 0x2ac592806905bd 0x4241f2856b0ec6 0x19ec3af87a104fe 0x15942b387670eba) (w 0x2802030c3df015e 0x220c1ea801d0756 0xeac15f854680d3 0x4b41848295073a)) (q (w 0x275c0348279068a 0x18402287611756 0x15942f483df08e2 0x274077808f0ace) (w 0x1d9c3ae867b015e 0x243cc86d10e56 0x7e44e887df07da 0x7ec00b81010ece)))) (q (q (q (w 0x9c30c8027000a 0xb9c4228788800b 0xfc0008791032e 0x1a0c36088951536) (w 0x1e2a000c7590ee2 0x5e01a804301ea 0x244c35880730b15 0x11c05687f1141e)) (q (w 0x5c18f82a3072e 0x9c004899b0002 0x2302000c005014a 0x2254021c03f14be) (w 0x294a023c0090dee 0x1860f8857104d6 0x23c14a832701c9 0x17742c1806101de))) (q (q (w 0x20c01f808d058a 0x11c00280270012 0x1a605f857680c3 0x382043c3e10fe1) (w 0x9e43588097875e 0x7dc05685df019a 0x114c17480c08163 0xe942c184e10652)) (q (w 0x177406780790072 0x210427b852f0b12 0xc7c2cf80b10aee 0x1841cb80ad03ee) (w 0x9c0048001008e 0x552000c005014a 0x1b041c685df0522 0x5c3ac87710d06))))) (q (q (q (q (w 0x18416285651336 0x1e74041803f015e 0x1405280090002 0x162418489ec8003) (w 0xba010c3a50042 0xe942c18531052e 0x13dc2c485dd01a2 0x177c23285771082)) (q (w 0x20743c4402f815a 0x1cdc53181d1003a 0xb9c16587888073 0x1dec13f842f0092) (w 0x1cdc3c88039075e 0xe605287590d82 0x74400e881d0d79 0x2ca023c6af14c6))) (q (q (w 0x1ed435e84230112 0xeac1d786b904fe 0x1adc35786c3008e 0x11e05280170cd6) (w 0x9bc23885ab0445 0x214020898f06f6 0x29400b820f008e 0x25c3a840478012)) (q (w 0x2142ef80cd04f2 0x11c39486b3015a 0x9c0048039002e 0x266c000820f014a) (w 0x20dc03c4039800a 0x11e1c581b712a2 0x6fc39b80530245 0x82029c7590ee2)))) (q (q (q (w 0x101447080ad008e 0x2402980170f0a 0x410780a5004e 0x5e01c80051336) (w 0x8637480e70eb5 0x2272005c00b0ded 0x9e404b82a501ce 0x21b405681f7005e)) (q (w 0x1a42ef402f814a 0x25c2788279036e 0xe60fb80ad075e 0x2c013802f0041) (w 0x240028001002e 0x39c45f80808017 0x1be44d986668043 0x5c43680ad0042))) (q (q (w 0x2c00280a50002 0x2bc09380948003 0x2141c383488017 0x2c056874d095e) (w 0x1d9c35a81f7015a 0x29401380090002 0x230437b4001800a 0x5e000810101f6)) (q (w 0x1140b080870d61 0x1384205847107be 0x2c442085890bba 0x860fb82a3063e) (w 0xbac37489950a65 0x162c2b180e704f2 0x1cc01c809703a2 0x2c0108101075e))))))))) (q (q (q (q (q (q (q (w 0x164400b80ad03ee 0x240138005014a 0x54c2bb402f8002 0x39c15285df0442) (w 0x164201cc101015a 0x10600080050082 0x39c01c802f0dc9 0x7dc00580210082)) (q (w 0x2b40138009002e 0x40400280a50b22 0x2a43db40218002 0x8400b81f70016) (w 0x2b401380090202 0x1405280010b22 0x16c273809e802f 0x2c07d83c1009e))) (q (q (w 0x29405680270012 0x164400b876703ee 0x18e2000c0050002 0x18c400480d5001a) (w 0x412002c6330c5e 0x22c04c82e7121a 0xebc31c827f0212 0x3b431e81d10756)) (q (w 0x2430c82f70c4e 0xc31a86310c42 0x4002862f0c52 0xbda005c0010c86) (w 0x18f4026881d02b6 0x18c400483af03a2 0x18a400186350c82 0x431280050c5e)))) (q (q (q (w 0x8ea00bc00b0ae2 0x2cc2a082e71036 0x12431e84230282 0x2400b863904fe) (w 0xc31a86310c82 0x1894319862f0c52 0x190c00585710002 0x55c34c400b8002)) (q (w 0xeac1d7801d0c72 0x1431e81d11132 0x18c400482f701da 0x2c07381fb0c4a) (w 0x431780010c6a 0x3ec460800a802f 0x2e0008643002e 0x25f200bc0010009))) (q (q (w 0xe342fc80db07be 0xba417982ed0bba 0x234041863d05ce 0x18cc47f80ed007e) (w 0x5c00586410012 0x431480030c6a 0x17c2001c0010c5e 0x18d200bc64301ce)) (q (w 0xc00b80090086 0xc10a80010016 0xb9c4c8806c8003 0x4a401f80ed0c16) (w 0x400487270e7a 0xb2c44e40038276 0xfc07682e700ee 0x291406a875f0062))))) (q (q (q (q (w 0x2e09d80af0aca 0x183417389911179 0x2c3a68129007e 0xc09d80010012) (w 0x2ac13e80bc8017 0x5445228083014e 0x19d4394872b0e5e 0x232411a80030016)) (q (w 0x4ec057809d0aca 0x2001c00d0012 0xe001800b8052 0xfb409d811b00ad) (w 0xe00080290006 0x264056883f0185 0x24006813b005a 0xa400181fb014a))) (q (q (w 0x600580050002 0x2db2001c38b10a5 0x400a80058176 0x15406a875a8013) (w 0x6c00f81d10e72 0x2e00683b90012 0x2a00bc0510e99 0x2e000801514c6)) (q (w 0x472002c0050001 0x162448980830006 0x6ec00b813b011a 0x7c0a2802d00ee) (w 0x34005813b0012 0x400a8a630036 0x2e06a890a8007 0x2c00bc0a10645)))) (q (q (q (w 0x1e3401f809d1192 0x2c086807c8017 0x7c016803f05ce 0x3400080150062) (w 0x2405280030f1a 0x760d281c68017 0x8600f80d50e99 0x1d7c00480a50e56)) (q (w 0x2e006800b004f 0xb403b80ed002d 0x2c04e88c9003e 0x294001878d001a) (w 0x8405240038012 0x24001800d0ebe 0x21e2001c0030e56 0x1b3a005c87501aa))) (q (q (w 0x2c0a486cb01aa 0x16441f680fb00aa 0xee44e4801f0006 0x240008015001a) (w 0x12c02e8090802f 0x2bc2b3872f0ea2 0x17b4051847e8043 0x2bc2b2800307da)) (q (w 0x2400f813b001a 0x2aec23f402d8002 0x1dc010800b005a 0x5400f87fb002e) (w 0x4ec1f6800d0002 0x56200bc0030012 0x5740908147115e 0x18c44581ab14da)))))) (q (q (q (q (q (w 0x35c1f180ca8043 0xf2c18b830d056a 0x15ac088898505e2 0x15942b3802504fe) (w 0xeb404c890d015e 0x940168728804b 0x8d4005802100ee 0x274464801f0062)) (q (w 0xfb40068001002a 0x5c03f80090276 0xe00680270006 0xa72005c0e70ccd) (w 0xc00080c5021e 0x400a8003022a 0x208c05b80188007 0x45b685590e86))) (q (q (w 0x694198802a801b 0x5e000801500f6 0x1be408b804d0f15 0x62c5754019829a) (w 0x1ac5538acb16b6 0x43e1813f0db6 0xc03a40218006 0x28e40fa8034804b)) (q (w 0x53408b803f0032 0x7c00d80250f3a 0x400a80170042 0x443b80148033) (w 0xf7c09a83da804f 0x9e413d838d01b6 0x221409683a30026 0x6403f887910ea)))) (q (q (q (w 0x2342ee8589003e 0x9c0e1879d0036 0x400a8021004a 0x23a009c0170006) (w 0x1d9c3b1843d17f6 0x183c375884f0e56 0x2342dd80270026 0x8400f80250f3a)) (q (w 0x4e0008015002e 0x540d282a90ccd 0x87c09b40178002 0xfe400e82e7167e) (w 0x3401186630036 0x5c29c8001002a 0x5e33380030026 0x108c13081a511f9))) (q (q (w 0x66151879d03a2 0x5400c80170cb1 0xa145ca40178002 0x26c06c80dd0296) (w 0x19c03280f70022 0x6941e3866301fe 0x41c00a8003001a 0x2f6400840198002)) (q (w 0x41c069806700ca 0x24c5df40118002 0x8c27884850396 0x14740088539001a) (w 0xc00b81070032 0x360098001002a 0x197412181390cc9 0x2592008c64d0cc2))))) (q (q (q (q (w 0xf8413f840b0f8a 0xc7c35887f1060e 0x1d8a00bc7eb112a 0x1cac3af8767006e) (w 0x5c04c8011121a 0x5e15c801a8023 0xe2c25b84710231 0x4c006801701e6)) (q (w 0x660d1803c802f 0x1ac43f887ad0c22 0x5400b87eb112a 0xeac01184710002) (w 0x4c006801f0022 0x5e00180090036 0xf043b380e30ec5 0x8c23880170ebe))) (q (q (w 0x2400f80110756 0x34009801b0006 0x9fc02c40118cce 0x6400040178ad6) (w 0x21d400b88788033 0x16240e1803f00e2 0x2bc2b28567011a 0x18c0d180fe802f)) (q (w 0x24331801f002e 0x4c00d80150006 0x460008011001a 0x178c44382ad0c21) (w 0x14183840b0032 0x1ac43f8835907c2 0x5400887eb112a 0x34009801b0002)))) (q (q (q (w 0x1334439860e800b 0x23409e85bb0242 0xf043b3876307c2 0x14375872b0ebe) (w 0x400a8013001a 0xc01480010592 0x19540338b46800b 0x3602f81a510fa)) (q (w 0x4600080bb17e5 0x36000800d0029 0xc11083d715f5 0x1e140e7803e8027) (w 0x21ac00f8a630026 0x21dc09a80110386 0x140008015001a 0x14e406489c28027))) (q (q (w 0x16e200bc00304c2 0x400a8005111a 0x6410f81128037 0x2400f800f000e) (w 0x400a800514c6 0xcc06f828a800f 0x19c099803b15d6 0x1c18d801b0172)) (q (w 0x54001888d002e 0x1e00980050002 0x2007c00f0bf5 0x3c0af40139652) (w 0x1c083888d0026 0x1400080150006 0x67c47b859c800f 0x183c35a8a630ec6))))))) (q (q (w 0x440068767043e 0x54001802910ee 0x1c37580050002 0x41c00985fa801b) (w 0x400a8003001a 0x360038709000a 0x298c3b088f700dd 0x2400c884f0c1e)) (q (w 0x1d3437580030052 0x1cac39e875f04fe 0x54002800d000e 0x1400580018002) (w 0x11366 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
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
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h79 h84 h95 h111 h123 h125 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u81 := (R u84 (R u82 Z901 82) 84)
  have u86 := (R u84 (R u82 Z906 82) 84)
  have u90 := (R u84 (R u82 Z907 82) 84)
  have u114 := (R u84 (R u82 Z909 82) 84)
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u79 Z2418 79) 111) 127)
  have u109 := (R u127 (R u111 (R u79 Z2424 79) 111) 127)
  have u107 := (R u127 (R u111 (R u79 Z2427 79) 111) 127)
  have u103 := (R u127 (R u111 (R u79 Z2428 79) 111) 127)
  have good : Claims4 f s2076544 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u84 Z1428 84),Z2700,Z3902⟩,⟨(R Z405 u70 70),Z1764,(R (R Z3015 u90 90) u114 114),Z4011⟩,⟨Z796,Z2053,Z3489,(R Z4082 u107 107)⟩,⟨(R Z1153 u55 55),(R u13 Z2285 13),Z3739,Z4159⟩⟩,⟨⟨(R u1 Z103 1),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R (R Z2779 u22 22) u62 62),Z3920⟩,⟨(R (R Z510 u66 66) u90 90),(R u98 Z1827 98),(R (R Z3122 u123 123) u128 128),Z4031⟩,⟨Z917,(R u34 Z2125 34),Z3553,Z4100⟩,⟨(R u84 Z1213 84),Z2453,Z3789,(R u84 Z1213 84)⟩⟩,⟨⟨(R u84 Z186 84),(R u30 Z1620 30),Z2897,Z3938⟩,⟨(R u79 Z555 79),(R u34 Z1910 34),(R u63 Z3240 63),Z4048⟩,⟨Z962,Z2174,Z3618,(R Z4118 u107 107)⟩,⟨(R Z1260 u26 26),(R u34 (R u18 Z2560 18) 34),Z3830,(R Z1260 u26 26)⟩⟩,⟨⟨Z332,(R u98 (R u65 Z1695 65) 98),Z2946,(R Z3957 u14 14)⟩,⟨Z616,(R (R Z1982 u47 47) u55 55),Z3335,Z4065⟩,⟨(R (R Z1044 u5 5) u22 22),Z2233,Z3682,(R Z4136 u112 112)⟩,⟨Z1369,Z2652,Z3861,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u84 Z1438 84),(R Z2722 u55 55),(R Z3906 u103 103)⟩,⟨(R u1 Z420 1),Z1782,Z3091,Z4018⟩,⟨(R u79 Z805 79),Z2064,Z3496,(R Z4086 u112 112)⟩,⟨Z1158,(R Z2297 u47 47),Z3758,Z4163⟩⟩,⟨⟨(R u65 Z126 65),(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2793,Z3925⟩,⟨Z520,(R u98 Z1837 98),(R u63 Z3137 63),Z4035⟩,⟨Z937,(R u34 Z2135 34),Z3575,(R (R Z4104 u103 103) u109 109)⟩,⟨Z1217,(R Z2460 u47 47),Z3799,Z1217⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z1655 u94 94) u95 95) u128 128),(R Z2908 u119 119),(R Z3944 u14 14)⟩,⟨Z572,(R u34 Z1922 34),(R u63 Z3271 63),Z4052⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z2193 u47 47) u59 59),Z3633,(R Z4122 u107 107)⟩,⟨Z1280,Z2598,Z3835,Z1280⟩⟩,⟨⟨(R Z349 u103 103),(R u34 Z1723 34),(R (R Z2959 u123 123) u125 125),Z3981⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),Z2013,Z3343,(R Z4069 u109 109)⟩,⟨Z1065,Z2241,Z3688,(R (R Z4140 u62 62) u112 112)⟩,⟨(R (R Z1389 u95 95) u123 123),(R Z2670 u20 20),Z3875,(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),(R u30 Z1452 30),Z2733,Z3910⟩,⟨(R u65 Z434 65),(R u34 Z1800 34),(R Z3096 u59 59),(R Z4022 u103 103)⟩,⟨(R u79 Z811 79),Z2070,Z3517,Z4092⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2354 u14 14) u62 62),Z3763,(R Z4167 u62 62)⟩⟩,⟨⟨(R u65 Z130 65),(R u63 Z1562 63),Z2859,(R Z3929 u107 107)⟩,⟨Z532,Z1852,Z3220,(R Z4039 u107 107)⟩,⟨(R u84 Z948 84),(R u98 Z2151 98),Z3601,(R Z4109 u103 103)⟩,⟨(R u84 Z1227 84),Z2512,Z3806,(R u84 Z1227 84)⟩⟩,⟨⟨(R (R (R u6 (R (R Z272 u2 2) u5 5) 6) u14 14) u22 22),Z1659,Z2912,(R Z3948 u14 14)⟩,⟨Z590,(R u98 Z1942 98),Z3317,(R Z4056 u112 112)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z2224,Z3641,(R Z4127 u109 109)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z2619 u55 55) u59 59),Z3841,(R (R Z1286 u81 81) u90 90)⟩⟩,⟨⟨Z363,(R u98 Z1735 98),Z2965,Z3989⟩,⟨(R u79 Z755 79),Z2019,Z3397,Z4074⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z2270 u107 107) u112 112),Z3719,Z4149⟩,⟨Z1394,Z2679,Z3883,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u13 Z1464 13),(R (R Z2752 u119 119) u125 125),Z3915⟩,⟨(R u65 Z452 65),(R u34 Z1813 34),(R (R Z3118 u123 123) u128 128),Z4026⟩,⟨(R u18 (R u1 Z836 1) 18),Z2089,Z3539,Z4096⟩,⟨Z1190,(R (R Z2377 u109 109) u112 112),Z3774,Z1190⟩⟩,⟨⟨Z172,(R Z1574 u15 15),(R Z2880 u55 55),Z3934⟩,⟨(R u79 Z543 79),(R Z1877 u5 5),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4044⟩,⟨(R u84 Z952 84),(R u98 Z2160 98),Z3613,(R (R Z4113 u62 62) u103 103)⟩,⟨Z1247,(R (R Z2538 u81 81) u114 114),Z3823,Z1247⟩⟩,⟨⟨Z319,(R u34 (R u1 Z1669 1) 34),(R Z2933 u59 59),(R (R Z3952 u14 14) u112 112)⟩,⟨Z612,Z1962,Z3325,Z4061⟩,⟨(R u84 (R u82 Z1012 82) 84),Z2229,Z3658,(R Z4131 u109 109)⟩,⟨(R Z1363 u59 59),(R Z2643 u119 119),Z3849,(R Z1363 u59 59)⟩⟩,⟨⟨(R Z401 u70 70),Z1746,Z2992,(R Z3997 u109 109)⟩,⟨(R (R u79 (R Z771 u77 77) 79) u95 95),Z2026,Z3446,(R Z4078 u62 62)⟩,⟨Z1132,Z2281,Z3733,Z4155⟩,⟨Z1413,Z2690,Z3895,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u84 Z1429 84),Z2707,Z3903⟩,⟨Z406,Z1765,(R (R Z3016 u90 90) u114 114),Z4013⟩,⟨Z797,Z2056,Z3491,(R Z4083 u109 109)⟩,⟨(R Z1154 u55 55),Z2293,Z3745,Z4160⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2781,Z3922⟩,⟨Z512,(R u98 Z1828 98),(R Z3123 u128 128),Z4032⟩,⟨Z934,(R u34 Z2128 34),Z3561,(R Z4101 u62 62)⟩,⟨(R u84 Z1214 84),(R Z2456 u47 47),Z3791,(R u84 Z1214 84)⟩⟩,⟨⟨(R u84 Z187 84),Z1623,Z2901,(R Z3939 u62 62)⟩,⟨(R Z562 u107 107),(R u34 Z1911 34),(R u63 (R (R (R Z3247 u47 47) u55 55) u59 59) 63),(R Z4049 u62 62)⟩,⟨Z963,Z2179,Z3619,(R Z4119 u107 107)⟩,⟨Z1273,(R u34 (R u18 Z2561 18) 34),Z3831,Z1273⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z1714 34),Z2947,(R Z3958 u14 14)⟩,⟨Z617,(R (R Z1983 u47 47) u55 55),Z3337,Z4066⟩,⟨(R (R Z1048 u5 5) u22 22),Z2235,Z3683,(R Z4137 u112 112)⟩,⟨Z1370,Z2653,Z3863,Z1370⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1439,(R Z2724 u55 55),(R Z3907 u107 107)⟩,⟨(R u1 Z421 1),(R (R Z1793 u103 103) u107 107),(R Z3092 u59 59),Z4019⟩,⟨(R u79 Z806 79),Z2065,Z3498,Z4087⟩,⟨Z1161,Z2329,Z3760,(R Z4164 u62 62)⟩⟩,⟨⟨(R u65 Z127 65),(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2802 u86 86) u114 114),Z3926⟩,⟨Z521,(R u98 Z1839 98),(R u63 Z3138 63),Z4036⟩,⟨(R Z938 u20 20),(R u34 Z2137 34),Z3577,(R (R Z4105 u103 103) u112 112)⟩,⟨Z1218,Z2488,Z3800,Z1218⟩⟩,⟨⟨(R u65 Z239 65),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R Z2909 u119 119) u128 128),(R Z3945 u14 14)⟩,⟨Z575,(R u98 Z1932 98),(R u63 Z3272 63),(R Z4053 u103 103)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z2195 u47 47) u59 59),Z3635,(R (R Z4123 u62 62) u107 107)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z2615 u55 55) u59 59),Z3837,(R (R Z1282 u81 81) u90 90)⟩⟩,⟨⟨Z353,(R u34 (R Z1729 u2 2) 34),(R (R Z2960 u123 123) u125 125),Z3983⟩,⟨(R (R Z720 u77 77) u94 94),Z2014,Z3357,(R Z4070 u112 112)⟩,⟨Z1069,Z2242,Z3706,Z4141⟩,⟨(R (R Z1390 u95 95) u123 123),(R Z2671 u20 20),Z3880,(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R u30 (R u13 Z1453 13) 30),(R (R Z2747 u119 119) u125 125),Z3912⟩,⟨(R u65 Z440 65),(R u34 Z1802 34),Z3111,(R Z4023 u107 107)⟩,⟨Z814,Z2076,Z3524,Z4093⟩,⟨(R (R Z1180 u95 95) u119 119),Z2374,Z3764,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z139,(R u63 Z1566 63),Z2870,(R Z3930 u109 109)⟩,⟨(R Z533 u15 15),Z1854,(R (R Z3224 u125 125) u128 128),(R Z4040 u109 109)⟩,⟨(R u84 Z949 84),(R u98 Z2154 98),Z3602,(R Z4110 u103 103)⟩,⟨Z1228,Z2513,Z3808,Z1228⟩⟩,⟨⟨Z300,(R u34 (R u1 Z1663 1) 34),Z2919,(R (R Z3949 u14 14) u103 103)⟩,⟨Z593,(R u98 Z1943 98),Z3318,Z4057⟩,⟨(R u84 (R u82 Z1009 82) 84),Z2226,Z3642,(R Z4128 u109 109)⟩,⟨(R Z1287 u81 81),(R (R Z2620 u55 55) u59 59),Z3842,(R Z1287 u81 81)⟩⟩,⟨⟨Z378,(R u98 Z1736 98),Z2968,Z3990⟩,⟨(R u111 (R u79 Z757 79) 111),Z2020,Z3430,Z4075⟩,⟨(R Z1075 u81 81),(R (R Z2271 u107 107) u112 112),Z3721,(R Z4151 u62 62)⟩,⟨Z1400,(R u84 Z2680 84),Z3884,Z1400⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1465,Z2753,Z3916⟩,⟨Z486,(R u34 Z1814 34),(R (R Z3119 u123 123) u128 128),Z4028⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z2112 u107 107) u109 109),Z3540,Z4097⟩,⟨Z1191,Z2446,Z3784,Z1191⟩⟩,⟨⟨(R u84 Z175 84),Z1606,(R Z2881 u55 55),Z3935⟩,⟨(R u79 Z544 79),(R (R Z1900 u103 103) u109 109),(R (R Z3229 u94 94) u128 128),Z4045⟩,⟨(R u84 Z953 84),(R u98 Z2161 98),Z3614,(R (R Z4114 u107 107) u109 109)⟩,⟨Z1248,(R (R Z2539 u81 81) u114 114),Z3826,Z1248⟩⟩,⟨⟨(R u79 Z328 79),(R u98 (R u65 Z1689 65) 98),(R Z2934 u59 59),(R Z3953 u14 14)⟩,⟨Z613,Z1965,Z3327,Z4062⟩,⟨(R u84 Z1021 84),Z2230,Z3661,(R (R Z4132 u62 62) u109 109)⟩,⟨(R Z1364 u59 59),(R (R Z2645 u119 119) u123 123),Z3854,(R Z1364 u59 59)⟩⟩,⟨⟨(R Z402 u70 70),Z1751,Z2994,(R Z3999 u112 112)⟩,⟨Z777,Z2028,Z3449,(R Z4079 u103 103)⟩,⟨Z1135,Z2282,Z3735,Z4156⟩,⟨(R u84 Z1425 84),(R u84 Z2691 84),(R Z3896 u14 14),(R u84 Z1425 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,Z2717,Z3904⟩,⟨(R u1 Z414 1),Z1769,(R (R Z3017 u90 90) u114 114),(R Z4015 u62 62)⟩,⟨(R (R Z799 u14 14) u15 15),(R (R Z2058 u103 103) u112 112),Z3493,(R Z4084 u109 109)⟩,⟨(R Z1155 u55 55),(R u13 Z2294 13),Z3747,(R Z4161 u62 62)⟩⟩,⟨⟨Z113,(R (R (R Z1498 u77 77) u94 94) u125 125),Z2782,Z3923⟩,⟨Z515,(R u98 Z1829 98),(R u63 Z3135 63),(R Z4033 u62 62)⟩,⟨Z935,(R u34 Z2131 34),Z3572,(R Z4102 u62 62)⟩,⟨(R u84 Z1215 84),(R Z2458 u47 47),Z3792,(R u84 Z1215 84)⟩⟩,⟨⟨(R Z189 u66 66),Z1631,(R (R Z2906 u119 119) u128 128),(R Z3941 u14 14)⟩,⟨Z565,(R u34 Z1916 34),(R u63 Z3269 63),Z4050⟩,⟨(R Z969 u81 81),(R (R Z2191 u47 47) u59 59),Z3620,(R Z4120 u107 107)⟩,⟨Z1274,Z2594,Z3832,Z1274⟩⟩,⟨⟨(R u79 Z340 79),(R u34 Z1715 34),Z2948,(R Z3959 u14 14)⟩,⟨(R u13 Z637 13),(R (R Z1984 u47 47) u55 55),Z3339,(R Z4067 u103 103)⟩,⟨Z1063,Z2236,Z3684,(R Z4138 u112 112)⟩,⟨Z1381,Z2655,Z3866,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u84 Z1440 84),(R Z2726 u55 55),(R Z3908 u109 109)⟩,⟨(R u13 (R u1 Z423 1) 13),(R (R Z1794 u103 103) u107 107),(R Z3093 u59 59),Z4020⟩,⟨(R u79 Z808 79),Z2067,Z3500,Z4089⟩,⟨Z1167,Z2330,Z3761,Z4165⟩⟩,⟨⟨(R u65 Z128 65),(R u63 Z1557 63),(R (R Z2804 u86 86) u114 114),Z3927⟩,⟨Z522,(R u98 Z1840 98),(R u63 Z3139 63),Z4037⟩,⟨(R Z940 u20 20),(R u98 Z2145 98),Z3578,(R Z4106 u103 103)⟩,⟨(R u84 Z1225 84),Z2499,Z3803,(R u84 Z1225 84)⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),(R (R Z1657 u95 95) u128 128),(R (R Z2910 u119 119) u128 128),(R Z3946 u14 14)⟩,⟨Z585,(R u98 Z1936 98),(R u63 Z3273 63),(R Z4054 u107 107)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z2196 u47 47) u59 59),Z3637,(R (R Z4124 u109 109) u112 112)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z2616 u55 55) u59 59),Z3839,(R (R Z1283 u81 81) u90 90)⟩⟩,⟨⟨Z358,(R u98 Z1730 98),(R (R Z2961 u123 123) u125 125),Z3985⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),Z2016,Z3375,Z4071⟩,⟨(R (R Z1070 u81 81) u86 86),Z2265,Z3716,Z4145⟩,⟨(R (R Z1392 u95 95) u123 123),(R Z2673 u20 20),Z3881,(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u30 (R u13 Z1455 13) 30),(R (R Z2748 u119 119) u125 125),Z3913⟩,⟨(R u65 Z446 65),(R u34 Z1811 34),Z3112,(R Z4024 u109 109)⟩,⟨Z815,Z2077,Z3536,Z4094⟩,⟨(R (R Z1181 u95 95) u119 119),Z2375,Z3765,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z141,(R u63 Z1568 63),Z2871,(R Z3931 u112 112)⟩,⟨(R u79 Z539 79),Z1855,(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4041 u112 112)⟩,⟨(R u84 Z950 84),(R u98 Z2157 98),Z3604,(R Z4111 u103 103)⟩,⟨(R Z1232 u86 86),Z2525,Z3813,(R Z1232 u86 86)⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1666 1) 34),Z2920,(R (R Z3950 u14 14) u107 107)⟩,⟨Z599,(R u98 Z1948 98),Z3322,Z4059⟩,⟨(R u84 (R u82 Z1010 82) 84),Z2227,Z3644,(R Z4129 u109 109)⟩,⟨Z1341,(R (R Z2641 u119 119) u123 123),Z3847,Z1341⟩⟩,⟨⟨Z398,(R u98 Z1739 98),(R (R Z2990 u26 26) u62 62),(R Z3993 u103 103)⟩,⟨(R u111 (R u79 Z759 79) 111),Z2021,Z3432,Z4076⟩,⟨Z1129,(R (R Z2272 u107 107) u112 112),Z3722,Z4153⟩,⟨Z1401,Z2681,Z3885,Z1401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1494 u77 77) u94 94) u95 95),Z2756,(R Z3917 u62 62)⟩,⟨Z498,Z1824,(R (R Z3120 u123 123) u128 128),Z4029⟩,⟨(R u18 (R u1 Z840 1) 18),Z2117,Z3542,Z4098⟩,⟨Z1192,Z2448,Z3786,Z1192⟩⟩,⟨⟨(R u84 Z184 84),(R u30 Z1617 30),(R Z2883 u55 55),Z3936⟩,⟨Z546,Z1905,(R u63 Z3232 63),Z4046⟩,⟨Z960,(R u98 Z2163 98),Z3616,(R (R Z4115 u107 107) u112 112)⟩,⟨Z1251,(R u34 (R u18 Z2551 18) 34),Z3828,Z1251⟩⟩,⟨⟨Z329,(R u98 (R u65 Z1692 65) 98),(R Z2935 u59 59),(R Z3955 u14 14)⟩,⟨Z614,Z1971,Z3328,Z4063⟩,⟨Z1023,Z2231,Z3670,(R Z4133 u112 112)⟩,⟨(R Z1366 u59 59),(R (R Z2646 u119 119) u123 123),Z3858,(R Z1366 u59 59)⟩⟩,⟨⟨(R Z403 u70 70),Z1754,Z2997,Z4005⟩,⟨Z794,Z2029,Z3473,(R Z4080 u103 103)⟩,⟨Z1141,(R u13 Z2283 13),Z3737,(R Z4157 u62 62)⟩,⟨Z1426,(R u84 Z2692 84),Z3900,Z1426⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u84 Z1437 84),(R Z2721 u55 55),Z3905⟩,⟨(R u13 (R u1 Z417 1) 13),Z1770,Z3071,Z4017⟩,⟨(R u79 Z804 79),(R (R Z2059 u103 103) u112 112),Z3495,(R Z4085 u112 112)⟩,⟨Z1156,(R u13 Z2295 13),Z3756,Z4162⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1499 u77 77) u95 95) u125 125),Z2787,Z3924⟩,⟨Z516,(R u98 Z1836 98),(R u63 Z3136 63),Z4034⟩,⟨Z936,(R u34 Z2134 34),Z3574,(R (R Z4103 u103 103) u107 107)⟩,⟨Z1216,(R Z2459 u47 47),Z3794,Z1216⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R Z2907 u119 119) u128 128),(R Z3943 u14 14)⟩,⟨Z571,(R u34 Z1917 34),(R u63 Z3270 63),Z4051⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z2192 u47 47),Z3632,(R Z4121 u107 107)⟩,⟨Z1277,Z2597,Z3833,Z1277⟩⟩,⟨⟨(R u79 Z343 79),(R u34 Z1716 34),Z2958,(R (R Z3960 u14 14) u62 62)⟩,⟨(R (R (R u13 (R Z639 u5 5) 13) u14 14) u15 15),Z2011,Z3341,(R Z4068 u107 107)⟩,⟨Z1064,Z2240,Z3686,(R Z4139 u112 112)⟩,⟨(R Z1388 u95 95),Z2664,Z3868,(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1447,Z2732,(R Z3909 u112 112)⟩,⟨(R u13 (R u1 Z424 1) 13),Z1799,(R Z3094 u59 59),Z4021⟩,⟨(R u79 Z809 79),Z2068,Z3506,Z4091⟩,⟨(R (R Z1177 u95 95) u119 119),Z2331,Z3762,(R Z4166 u62 62)⟩⟩,⟨⟨(R u65 Z129 65),(R u63 Z1560 63),(R (R Z2805 u86 86) u114 114),(R Z3928 u103 103)⟩,⟨Z528,Z1850,(R u63 Z3140 63),(R Z4038 u103 103)⟩,⟨(R Z941 u20 20),(R u98 Z2148 98),Z3579,(R Z4108 u103 103)⟩,⟨(R u84 Z1226 84),Z2511,Z3805,(R u84 Z1226 84)⟩⟩,⟨⟨(R (R (R u6 (R (R Z268 u2 2) u5 5) 6) u14 14) u22 22),(R (R Z1658 u94 94) u128 128),(R Z2911 u128 128),(R Z3947 u14 14)⟩,⟨Z588,(R u98 Z1937 98),(R u63 Z3274 63),(R Z4055 u109 109)⟩,⟨(R u84 (R u82 Z1007 82) 84),Z2223,Z3639,(R Z4125 u109 109)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z2618 u59 59),Z3840,(R (R Z1285 u81 81) u90 90)⟩⟩,⟨⟨Z362,(R u98 Z1732 98),(R (R Z2964 u123 123) u125 125),Z3987⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),Z2017,Z3378,Z4073⟩,⟨(R (R Z1072 u81 81) u86 86),Z2269,Z3718,Z4147⟩,⟨(R (R Z1393 u95 95) u123 123),Z2678,Z3882,(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u30 (R u13 Z1457 13) 30),(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u65 Z447 65),(R u34 Z1812 34),Z3113,(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2080,Z3538,Z4095⟩,⟨Z1182,(R (R Z2376 u109 109) u112 112),Z3773,Z1182⟩⟩,⟨⟨(R (R Z165 u2 2) u20 20),(R u63 Z1571 63),Z2878,Z3932⟩,⟨Z541,Z1866,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4042⟩,⟨(R u84 Z951 84),(R u98 Z2158 98),Z3611,(R Z4112 u103 103)⟩,⟨Z1235,(R (R Z2537 u81 81) u114 114),Z3817,Z1235⟩⟩,⟨⟨Z310,(R u34 (R u1 Z1668 1) 34),Z2922,(R (R Z3951 u14 14) u109 109)⟩,⟨Z600,Z1959,Z3323,Z4060⟩,⟨(R u84 (R u82 Z1011 82) 84),Z2228,Z3652,(R Z4130 u109 109)⟩,⟨Z1349,(R (R Z2642 u119 119) u123 123),Z3848,Z1349⟩⟩,⟨⟨(R Z400 u70 70),(R (R u98 (R Z1745 u66 66) 98) u114 114),(R (R Z2991 u26 26) u62 62),(R Z3995 u107 107)⟩,⟨(R u111 (R u79 Z768 79) 111),Z2025,Z3439,Z4077⟩,⟨Z1130,(R (R Z2274 u107 107) u112 112),Z3724,Z4154⟩,⟨Z1404,(R u84 Z2682 84),Z3886,Z1404⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2778 u22 22) u62 62),(R Z3918 u14 14)⟩,⟨(R (R Z509 u66 66) u90 90),(R u98 Z1826 98),(R Z3121 u123 123),Z4030⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),(R u34 Z2122 34),Z3543,Z4099⟩,⟨Z1202,Z2450,Z3787,Z1202⟩⟩,⟨⟨Z185,(R u30 Z1618 30),(R Z2884 u55 55),Z3937⟩,⟨(R u79 Z550 79),(R u34 Z1906 34),(R u63 Z3236 63),Z4047⟩,⟨Z961,Z2172,Z3617,(R Z4116 u107 107)⟩,⟨Z1254,(R u34 (R u18 Z2557 18) 34),Z3829,Z1254⟩⟩,⟨⟨(R u79 Z331 79),(R u98 (R u65 Z1694 65) 98),(R Z2938 u59 59),(R Z3956 u14 14)⟩,⟨Z615,(R (R Z1979 u47 47) u55 55),Z3333,(R Z4064 u62 62)⟩,⟨Z1038,Z2232,Z3680,(R Z4135 u112 112)⟩,⟨(R Z1367 u59 59),Z2647,Z3860,(R Z1367 u59 59)⟩⟩,⟨⟨Z404,Z1763,Z3003,Z4009⟩,⟨Z795,Z2031,Z3488,(R Z4081 u107 107)⟩,⟨(R Z1151 u55 55),Z2284,Z3738,Z4158⟩,⟨Z1427,(R u84 Z2693 84),Z3901,Z1427⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
