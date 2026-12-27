import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 136353267253326) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 132504104607917) (lf 12617996333166656897094) (lf 3506479)) (node (lf 46731190542357) (lf 31339772813337) (lf 1612345848116297798) (lf 3506535)) (node (lf 33537051025429) (lf 1581231) (lf 132507057627309) (lf 138548666662936)) (node (lf 127005875298439) (lf 129207314800843) (lf 16712007864) (lf 105564793733166))) (node (node (node (lf 13356032135) (lf 138553095848026) (lf 13356032135) (lf 13356032135)) (lf 133602945179827) (lf 1558297154224275530) (lf 3506491)) (node (lf 47832447049751) (lf 136902151184565) (lf 13282196222757368004648) (lf 3482023)) (node (lf 10671579279) (lf 1581245) (lf 63228563054643) (lf 133051376877596)) (node (lf 32438747504683) (lf 1504253957890457670) (lf 25636634718) (lf 117659958689846))) (node (node (node (lf 7453250302387237781643) (lf 133057014022256) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4094107701) (lf 16980336797) (lf 3342661)) (node (lf 31337759301653) (lf 1414162721943142426) (lf 59930564976683) (lf 3187075)) (node (lf 319523) (lf 1630279) (lf 66528306159701) (lf 131951999451166)) (node (lf 8633859947400709554314) (lf 63227757748243) (lf 3482023) (lf 128655343566906))) (node (node (lf 3422740499) (lf 1396146674501828646) (lf 63229100089443) (lf 3539287)) (node (lf 32437673615371) (lf 68723839311925) (lf 1941613) (lf 10200834072)) (node (lf 98967590600866) (lf 1035945575462789254) (lf 139104933028021) (lf 14630469667)) (node (lf 166029410254886) (lf 5973385299) (lf 3522847) (lf 13825065027)))) (node (node (node (node (lf 1204363) (lf 126458199326806) (lf 1204363) (lf 1204363)) (lf 1080969475564880040) (lf 12617996332616565440534) (lf 3309875)) (node (lf 17044108140563) (lf 66524816023607) (lf 128108608643271) (lf 3228009)) (node (lf 156134677913620) (lf 1532063) (lf 1974385) (lf 95667980976156)) (node (lf 1384489) (lf 1053962173398221003) (lf 68727329366077) (lf 119858445107246))) (node (node (node (lf 145138219417606) (lf 16241279077) (lf 145138219417606) (lf 145138219417606)) (lf 133602945163411) (lf 12765570287405265141786) (lf 3350935)) (node (lf 100615582834823) (lf 136901614182553) (lf 132506789404841) (lf 3473779)) (node (lf 1302671) (lf 12953559225) (lf 1666395090623021106) (lf 10940039198)) (node (lf 58827831894059) (lf 13893189774) (lf 8658034801) (lf 128655075131446))) (node (node (node (lf 113811198697611) (lf 138554706460786) (lf 113811198697611) (lf 113811198697611)) (lf 12148170901) (lf 1679517) (lf 3457359)) (node (lf 12416393367) (lf 846779546229620890) (lf 1630362445917274154) (lf 3416479)) (node (lf 1368227) (lf 118211393167559) (lf 64329148440629) (lf 11677319203)) (node (lf 7315234859) (lf 120410953392339) (lf 3293449) (lf 138550948364346))) (node (node (lf 12013707411) (lf 12416639155) (lf 133606435250403) (lf 3473755)) (node (lf 50031738707979) (lf 95509714830349899919687724) (lf 68726792478797) (lf 102264782405656)) (node (lf 56628540153895) (lf 50033081294923) (lf 1135043461982617780) (lf 15704342563)) (node (lf 97318524510375) (lf 1745107) (lf 3260709) (lf 15704342595)))) (node (node (node (node (lf 1105927) (lf 136353804124246) (lf 1105927) (lf 1105927)) (lf 63225878454323) (lf 14430126230) (lf 3473719)) (node (lf 47830836387863) (lf 66524816023593) (lf 127558852591782) (lf 3391851)) (node (lf 1302559) (lf 864793395251757214) (lf 1657395039200706664) (lf 10469531676)) (node (lf 860201) (lf 630859) (lf 1711438235534458940) (lf 131953073193006))) (node (node (node (lf 5033517067) (lf 131956831289446) (lf 5033517067) (lf 5033517067)) (lf 8929043885775664726162) (lf 1794261) (lf 3473729)) (node (lf 118209782145171) (lf 9150449853405299277976) (lf 136905372803273) (lf 3309941)) (node (lf 1302685) (lf 614467) (lf 133605898215603) (lf 105563719991326)) (node (lf 90068884478223274941366282) (lf 647245) (lf 3187075) (lf 138550679928886))) (node (node (lf 113811198828687) (lf 16443220149) (lf 1135026967093543068) (lf 3277139)) (node (lf 32437673631771) (lf 35738222026781) (lf 130307900137643) (lf 3383707)) (node (lf 368681) (lf 118210990497927) (lf 112434676557187076642734132) (lf 12482723875)) (node (lf 12684992683) (lf 120410819158163) (lf 3522841) (lf 119859653066816))) (node (node (lf 14161207443) (lf 12416639127) (lf 827491) (lf 3514795)) (node (lf 120407194820747) (lf 139100906021045) (lf 110016824881924623227781164) (lf 117657945423896)) (node (lf 56628540137479) (lf 58829979607051) (lf 13872528070710125199448) (lf 16241279011)) (node (lf 97318524477583) (lf 1761367) (lf 3162411) (lf 16912449603)))) (node (node (node (node (lf 11208351879) (lf 128657491050586) (lf 11208351879) (lf 11208351879)) (lf 63225878437907) (lf 66526426882073) (lf 3359035)) (node (lf 47830836371475) (lf 136901614297269) (lf 62129454243881) (lf 3285391)) (node (lf 1288081172555055126) (lf 1441222253865304120) (lf 16175136944) (lf 10469810204)) (node (lf 12416589993) (lf 15906480331) (lf 139104664527037) (lf 102266795671606))) (node (node (node (lf 13624270987) (lf 131957099724906) (lf 13624270987) (lf 13624270987)) (lf 3825639475) (lf 16980336853) (lf 3178821)) (node (lf 6715326495144419672198) (lf 33539064422427) (lf 1080992019110232232) (lf 3408249)) (node (lf 1286297) (lf 1679561) (lf 1099011914909499570) (lf 119857371365406)) (node (lf 129205167055019) (lf 50033618231379) (lf 3326211) (lf 117660227125306))) (node (node (lf 927837191354310790) (lf 31339772796967) (lf 6376054863) (lf 3359063)) (node (lf 32437539397643) (lf 33539064438813) (lf 1062978719843958954) (lf 3506559)) (node (lf 1482915) (lf 127007486173319) (lf 139104664576213) (lf 13825064995)) (node (lf 15906349229) (lf 133605361344659) (lf 3408159) (lf 131954281152576))) (node (node (lf 7748434236364146507923) (lf 12282290327) (lf 1892455) (lf 3359079)) (node (lf 8043492070650799079562) (lf 139101174472877) (lf 139104127639757) (lf 128653061865496)) (node (lf 127005875314855) (lf 113813212455051) (lf 136905641238713) (lf 16912449571)) (node (lf 11745419407) (lf 52232775721031) (lf 3359023) (lf 126457662455886))))) (node (node (node (node (node (lf 1138823) (lf 138552290541646) (lf 1138823) (lf 1138823)) (lf 132504104607913) (lf 12617996333166656897046) (lf 3522863)) (node (lf 86321931657363) (lf 66524279136309) (lf 1612345848116297766) (lf 3539303)) (node (lf 1279055281468424212) (lf 1581215) (lf 1080994218401956012) (lf 86871887822876)) (node (lf 6715398561535624495238) (lf 120410416439435) (lf 136905574121656) (lf 11677491246))) (node (node (node (lf 891803995751956615) (lf 15435874405) (lf 891803995751956615) (lf 891803995751956615)) (lf 133603213615283) (lf 1558297154224275482) (lf 3522875)) (node (lf 47832446984199) (lf 136901614280857) (lf 13282196226605860028456) (lf 3359091)) (node (lf 1302683) (lf 12953526449) (lf 1666395641519816786) (lf 136349911810076)) (node (lf 58827026571307) (lf 113813078204559) (lf 8658067577) (lf 119858981978166))) (node (node (node (lf 112161730035853) (lf 136355548954736) (lf 112161730035853) (lf 112161730035853)) (lf 7852236853) (lf 2072789) (lf 3211591)) (node (lf 48929945346069) (lf 12685107379) (lf 58830516477995) (lf 3219847)) (node (lf 352291) (lf 56630687948871) (lf 66528306159669) (lf 133051511095326)) (node (lf 8633913990596238000266) (lf 63228026183699) (lf 3514795) (lf 131953878499386))) (node (node (lf 5570224147) (lf 1396146674501828630) (lf 106993846205060452603936802) (lf 3359067)) (node (lf 50029859659787) (lf 35738221912093) (lf 68727060930667) (lf 10939990040)) (node (lf 1368103) (lf 15638012103) (lf 136905641074869) (lf 14631067738)) (node (lf 20267261994) (lf 7852433491) (lf 3178789) (lf 14362001475)))) (node (node (node (node (lf 1335435) (lf 128657222615126) (lf 1335435) (lf 1335435)) (lf 1466419) (lf 118211661586583) (lf 3359031)) (node (lf 47830433718291) (lf 31339772715033) (lf 127558852821190) (lf 3309929)) (node (lf 1286299) (lf 1499311) (lf 70926084186217) (lf 100066027552796)) (node (lf 3825541159) (lf 981897982156300426) (lf 1711438235534524524) (lf 11677769774))) (node (node (node (lf 1138699) (lf 16643981413) (lf 1138699) (lf 1138699)) (lf 133603213598867) (lf 14698569931) (lf 3375425)) (node (lf 118207768879239) (lf 7084382990303170461848) (lf 136904835915977) (lf 3506547)) (node (lf 87421577519247) (lf 12953559217) (lf 134706483716307) (lf 95668115193886)) (node (lf 58827026554891) (lf 13893157006) (lf 8658034753) (lf 131953610063926))) (node (node (node (lf 96217938911367) (lf 138555109113976) (lf 96217938911367) (lf 96217938911367)) (lf 16443154611) (lf 2072733) (lf 3490127)) (node (lf 101165338640532) (lf 1548349) (lf 1630361895557480490) (lf 3441021)) (node (lf 1400995) (lf 127007486189767) (lf 68727597867093) (lf 11678277678)) (node (lf 7315365933) (lf 133605092925651) (lf 3424531) (lf 12885450816))) (node (node (lf 14161191059) (lf 101717107957927) (lf 128658297348258) (lf 3490139)) (node (lf 120407060603027) (lf 106115557187757) (lf 68726792478765) (lf 105563317338136)) (node (lf 30239724199943) (lf 58829174317131) (lf 2039929) (lf 15704809578)) (node (lf 11879702699) (lf 16443416787) (lf 3309861) (lf 16107044931)))) (node (node (node (node (lf 2617434119) (lf 138552827412566) (lf 2617434119) (lf 2617434119)) (lf 32439284424723) (lf 14430027926) (lf 3506487)) (node (lf 47830433718279) (lf 66524816023577) (lf 127008761233574) (lf 3457387)) (node (lf 52228882915351) (lf 1581121) (lf 16175169768) (lf 113260167282716)) (node (lf 11879653543) (lf 7315497035) (lf 1711436585663037500) (lf 133052584837166))) (node (node (node (lf 13624254603) (lf 133056342933606) (lf 13624254603) (lf 13624254603)) (lf 8929061900174174208146) (lf 1794253) (lf 3506497)) (node (lf 118208171532423) (lf 1531963) (lf 136905372803241) (lf 3342709)) (node (lf 1302681) (lf 680003) (lf 134156727894226) (lf 10603749406)) (node (lf 129204361732267) (lf 925775) (lf 3227907) (lf 105565599039546))) (node (node (lf 783713206178758790) (lf 16443154581) (lf 6376087639) (lf 3293523)) (node (lf 50029859676187) (lf 68723839311931) (lf 129207851638955) (lf 3408255)) (node (lf 10773348927599370633250) (lf 127007083520135) (lf 139104933028083) (lf 12483584058)) (node (lf 15906218155) (lf 133605361377491) (lf 3391773) (lf 12885729344))) (node (node (lf 12013756563) (lf 12282388647) (lf 860261) (lf 3162467)) (node (lf 120409073868947) (lf 139100906021037) (lf 139104396091627) (lf 119856968712216)) (node (lf 88859811084653856798556166) (lf 99740291233316286277107722) (lf 13872528070710125199416) (lf 16241680498)) (node (lf 11879702671) (lf 52232775721043) (lf 3244331) (lf 117661569302606)))) (node (node (node (node (lf 13355835527) (lf 131956025983066) (lf 13355835527) (lf 13355835527)) (lf 92484965266054652776169490) (lf 66526426865689) (lf 3391803)) (node (lf 47832446984211) (lf 136902151184567) (lf 66527500754985) (lf 3375473)) (node (lf 157236471259162) (lf 175930450911292) (lf 132506990739632) (lf 126454307012636)) (node (lf 15637815465) (lf 1941709) (lf 16980549821) (lf 105565330604086))) (node (node (node (lf 11476885643) (lf 133056611369066) (lf 11476885643) (lf 11476885643)) (lf 4094074931) (lf 14698586269) (lf 3195205)) (node (lf 7895918115861830975622) (lf 1414163272303001642) (lf 1117020816129196200) (lf 3424633)) (node (lf 1581213) (lf 1745097) (lf 133605831098546) (lf 10604027934)) (node (lf 129204361715851) (lf 63228026200147) (lf 3350935) (lf 119859250413626))) (node (node (lf 1204243) (lf 31339772796951) (lf 6376054815) (lf 3408215)) (node (lf 50031738724379) (lf 68723570860077) (lf 129758144315562) (lf 3539327)) (node (lf 1417385) (lf 127008023044231) (lf 139104664576181) (lf 13825761358)) (node (lf 8707709976289488486540) (lf 981902380739747986) (lf 3440927) (lf 133053792796736))) (node (node (lf 1220629) (lf 828762948696850582) (lf 57731273482279) (lf 3408231)) (node (lf 8043618172539944263826) (lf 139101174472861) (lf 139104127639725) (lf 131951596797976)) (node (lf 127004935774343) (lf 129207314784459) (lf 16712106216) (lf 16912769148)) (node (lf 132503030849709) (lf 52232775720983) (lf 3408175) (lf 128656685744206))))) (node (node (node (node (node (lf 1204359) (lf 119861129461846) (lf 1204359) (lf 1204359)) (lf 864788446912544936) (lf 12617969311018801217558) (lf 3162419)) (node (lf 954862087519248530) (lf 35737953558569) (lf 1612345848116068390) (lf 3178857)) (node (lf 1279055281468424212) (lf 1532087) (lf 1135037413930401964) (lf 10469269532)) (node (lf 8486285992611741450374) (lf 129206509461643) (lf 2072701) (lf 113261375242286))) (node (node (node (lf 204807) (lf 15704342629) (lf 204807) (lf 204807)) (lf 133602810945683) (lf 1558297154224209946) (lf 3244349)) (node (lf 118207768879251) (lf 136902151184553) (lf 136905372803303) (lf 3391859)) (node (lf 10671546511) (lf 1581241) (lf 1666395641519816754) (lf 138548935098396)) (node (lf 58827831877675) (lf 13893189830) (lf 8658067569) (lf 12214640694))) (node (node (node (lf 96217938911371) (lf 138554572243056) (lf 96217938911371) (lf 96217938911371)) (lf 12416622771) (lf 1745053) (lf 3244363)) (node (lf 5972893719) (lf 12550824107) (lf 1630362445917470794) (lf 3375485)) (node (lf 417827) (lf 47834057990151) (lf 68727329415253) (lf 136350046027806)) (node (lf 1417261) (lf 102157552558725185994768402) (lf 3547567) (lf 133053390143546))) (node (node (lf 5570453523) (lf 1396146674501730326) (lf 106994141352965631956762658) (lf 3391835)) (node (lf 50031738740763) (lf 68723839311917) (lf 62129722712141) (lf 95667712540696)) (node (lf 30239724216359) (lf 15570903238) (lf 1117027414004367540) (lf 15435874339)) (node (lf 20267261990) (lf 7852466261) (lf 3195173) (lf 14630469699)))) (node (node (node (node (lf 1335443) (lf 131955757547606) (lf 1335443) (lf 1335443)) (lf 32439284441139) (lf 14430126278) (lf 3408183)) (node (lf 17044108140551) (lf 66524279136297) (lf 127558852821158) (lf 3342697)) (node (lf 1286285) (lf 1499295) (lf 7584194665) (lf 102265050841116)) (node (lf 7046766631) (lf 1053955576194228362) (lf 14020102025498824900668) (lf 126455514972206))) (node (node (node (lf 2885902347) (lf 16912449637) (lf 2885902347) (lf 2885902347)) (lf 6863008549520194945170) (lf 14698504347) (lf 3408193)) (node (lf 118209782161559) (lf 9150449853405433594008) (lf 136904835915945) (lf 3539315)) (node (lf 10671579279) (lf 12953526449) (lf 134706483716275) (lf 100066161770526)) (node (lf 58827831861259) (lf 113813011087502) (lf 8657969217) (lf 133053121708086))) (node (node (lf 113810124955783) (lf 12685090997) (lf 16980287645) (lf 3539279)) (node (lf 1269787) (lf 35738222026805) (lf 130307900334283) (lf 3539325)) (node (lf 1466531) (lf 113812943986823) (lf 68727597867061) (lf 12214255651)) (node (lf 1351139265865949226) (lf 118211795902611) (lf 3522835) (lf 113262583201856))) (node (node (lf 10403111059) (lf 101717107957911) (lf 133056343859362) (lf 3539291)) (node (lf 120407060603019) (lf 106115557187741) (lf 68727060930637) (lf 10201096216)) (node (lf 56628540203047) (lf 58829979639883) (lf 66528306077785) (lf 16107044899)) (node (lf 97318524510351) (lf 2007253) (lf 3326245) (lf 16241279043)))) (node (node (node (node (lf 4764917767) (lf 14630559834) (lf 4764917767) (lf 4764917767)) (lf 63225878470707) (lf 118211594469526) (lf 3522871)) (node (lf 47832447000599) (lf 94300641405253634983526424) (lf 1908841) (lf 3244397)) (node (lf 157232243359766) (lf 175926223011896) (lf 132506990739632) (lf 117658213859356)) (node (lf 12416524455) (lf 893005) (lf 14020102025498824900668) (lf 136351119769646))) (node (node (node (lf 10403045515) (lf 136354877866086) (lf 10403045515) (lf 10403045515)) (lf 8929061901273685835922) (lf 2072795) (lf 3522881)) (node (lf 118209782210711) (lf 33539064487979) (lf 132506789159081) (lf 3252619)) (node (lf 1581215) (lf 811075) (lf 134156727894194) (lf 113260301500446)) (node (lf 129205167038635) (lf 925773) (lf 3260675) (lf 12482797626))) (node (node (lf 927837190347636870) (lf 9002857885867424759956) (lf 6376087631) (lf 3342675)) (node (lf 32437539397651) (lf 33539064504349) (lf 129758144512202) (lf 3441023)) (node (lf 1384611) (lf 127008023109831) (lf 136905641320661) (lf 12885426211)) (node (lf 12685025453) (lf 120410953375891) (lf 3522845) (lf 126456722931776))) (node (node (lf 14161240211) (lf 12282388631) (lf 893029) (lf 3309923)) (node (lf 120409073868939) (lf 139100906021021) (lf 132507057873101) (lf 10201374744)) (node (lf 127005338443943) (lf 120410416455883) (lf 13872528070710125068344) (lf 16643981347)) (node (lf 11745452199) (lf 48934106587207) (lf 3309867) (lf 119860592590926)))) (node (node (node (node (lf 11208417415) (lf 133055537627226) (lf 11208417415) (lf 11208417415)) (lf 92487031301390908245950482) (lf 1794139) (lf 3440955)) (node (lf 30238650327047) (lf 136901614297257) (lf 66528037642281) (lf 3408241)) (node (lf 157236471259158) (lf 175930450911288) (lf 1990771) (lf 128653330300956)) (node (lf 15637881001) (lf 1679501) (lf 139104597409980) (lf 12214362166))) (node (node (node (lf 13624369291) (lf 136355146301546) (lf 13624369291) (lf 13624369291)) (lf 3557187605) (lf 16980336845) (lf 3227973)) (node (lf 7896026205551422750854) (lf 1414163272303001626) (lf 1117024664621220008) (lf 3449251)) (node (lf 1581209) (lf 1745101) (lf 2007157) (lf 126454441230366)) (node (lf 129205167022219) (lf 63228026216531) (lf 3416479) (lf 12483076154))) (node (node (lf 3422724115) (lf 31339772698647) (lf 6375989279) (lf 3424599)) (node (lf 32437673615379) (lf 68723570860061) (lf 1062978719843958954) (lf 85772107743256)) (node (lf 1482921) (lf 963883583378350214) (lf 134706483601589) (lf 14362001443)) (node (lf 1433647) (lf 1089988771796639890) (lf 3473695) (lf 136352327729216))) (node (node (lf 15944596496403) (lf 1515577) (lf 57731273252903) (lf 3424615)) (node (lf 8043618172539944263818) (lf 1581243) (lf 139104396091597) (lf 133051108442136)) (node (lf 127005875364007) (lf 120410282221707) (lf 136905574121656) (lf 100067235512366)) (node (lf 132503030849705) (lf 52232641470487) (lf 3440943) (lf 131955220676686))))) (node (node (node (node (node (lf 1335431) (lf 14362124374) (lf 1335431) (lf 1335431)) (lf 1080969475564880044) (lf 12617996333166656798742) (lf 3277107)) (node (lf 1237015) (lf 35737953558553) (lf 1612345298024710182) (lf 3211625)) (node (lf 156134677913626) (lf 1532079) (lf 1135039063399170220) (lf 10940022812)) (node (lf 8486322024707295297670) (lf 129207314768011) (lf 70926889558077) (lf 117659421818926))) (node (node (node (lf 335897) (lf 16107044965) (lf 335897) (lf 335897)) (lf 133603213631667) (lf 1558295504352788506) (lf 3277117)) (node (lf 118208171548823) (lf 136902151184537) (lf 132506789404873) (lf 3424627)) (node (lf 1302679) (lf 1581233) (lf 1666395641519685682) (lf 10603487262)) (node (lf 32438747488267) (lf 113813011087502) (lf 8658067521) (lf 126456051843126))) (node (node (node (lf 113810124955787) (lf 136355683172466) (lf 113810124955787) (lf 113810124955787)) (lf 12685058227) (lf 2072781) (lf 3342667)) (node (lf 10330573028832560988180) (lf 12550758555) (lf 1630362445917470762) (lf 3391869)) (node (lf 811043) (lf 12027664488512300269574) (lf 68727329415221) (lf 138549069316126)) (node (lf 4094009387) (lf 102158438002440724053245970) (lf 3383707) (lf 136351925076026))) (node (node (lf 82814444134824463330082835) (lf 1396146124410372118) (lf 106994141370980030466244642) (lf 3440987)) (node (lf 50031738707987) (lf 68723839311901) (lf 62129722712109) (lf 100065759117336)) (node (lf 56628003282983) (lf 1663051) (lf 1135041812513849524) (lf 15436374118)) (node (lf 166029410254886) (lf 12544308436063486623764) (lf 3227941) (lf 15435874371)))) (node (node (node (node (lf 89070240874630) (lf 133055269191766) (lf 89070240874630) (lf 89070240874630)) (lf 63225610018867) (lf 118211594469526) (lf 3424567)) (node (lf 30238650343447) (lf 66524279136281) (lf 1044962122311188646) (lf 3359083)) (node (lf 1548445) (lf 1433759) (lf 8657969257) (lf 105563585773596)) (node (lf 7046897705) (lf 1053962173263995018) (lf 1711438235534524476) (lf 128654538260526))) (node (node (node (lf 5033385995) (lf 128658296356966) (lf 5033385995) (lf 5033385995)) (lf 8929061901273753084066) (lf 120410617757850) (lf 3440961)) (node (lf 118208171532435) (lf 9150449853405433495704) (lf 128108608430249) (lf 3277173)) (node (lf 10671595673) (lf 581699) (lf 134706483585203) (lf 102265185058846)) (node (lf 90067113590792198824411146) (lf 7583948877) (lf 3162371) (lf 136351656640566))) (node (node (lf 113811198697607) (lf 16443187381) (lf 16980222109) (lf 3162451)) (node (lf 17044376608787) (lf 35738222026797) (lf 130307900334251) (lf 3359103)) (node (lf 1859747) (lf 127008023060679) (lf 112434528969722038816768052) (lf 12215148598)) (node (lf 11879686315) (lf 133605361361107) (lf 3424537) (lf 117660629778496))) (node (node (lf 12013723795) (lf 12416639143) (lf 133056612294818) (lf 3318163)) (node (lf 120407194820755) (lf 139101174472891) (lf 68727060930605) (lf 113259898847256)) (node (lf 56628003266567) (lf 50033081278475) (lf 70926621024345) (lf 16107462768)) (node (lf 11879702695) (lf 1745045) (lf 3309863) (lf 16643981379)))) (node (node (node (node (lf 10134610055) (lf 126458467762266) (lf 10134610055) (lf 10134610055)) (lf 63225610002451) (lf 48934106603545) (lf 3211577)) (node (lf 30238650327059) (lf 94300641436780481642561560) (lf 66528037642343) (lf 3342701)) (node (lf 1288081172555055126) (lf 1441222253865304120) (lf 16175169712) (lf 119857237147676)) (node (lf 15637749927) (lf 1679563) (lf 16980549869) (lf 138550143057966))) (node (node (node (lf 11476787339) (lf 138553901154406) (lf 11476787339) (lf 11476787339)) (lf 1482805) (lf 1794205) (lf 3547567)) (node (lf 118209782145159) (lf 33539064487963) (lf 136904835670185) (lf 3375481)) (node (lf 12953297049) (lf 1459221260487196738) (lf 134156727763122) (lf 117658348077086)) (node (lf 129204227498123) (lf 1728595) (lf 3293443) (lf 113262180548666))) (node (node (lf 927837191354310794) (lf 1499191) (lf 6376087583) (lf 3391829)) (node (lf 50029725442067) (lf 68723570860085) (lf 129758144512170) (lf 3473791)) (node (lf 1417379) (lf 118211393151111) (lf 136905641320629) (lf 12886237248)) (node (lf 15906250925) (lf 133605092909203) (lf 3359007) (lf 128655746220096))) (node (node (lf 14161436819) (lf 100617327796375) (lf 958565) (lf 3342691)) (node (lf 6862900449933387776138) (lf 139101174472885) (lf 132507057873069) (lf 126454038577176)) (node (lf 100616656707719) (lf 129206509478091) (lf 13872528070709319761976) (lf 16644333688)) (node (lf 11745452175) (lf 48934106587159) (lf 3391789) (lf 13825253454)))) (node (node (node (node (lf 13355901063) (lf 136354072559706) (lf 13355901063) (lf 13355901063)) (lf 92487031319405306755432466) (lf 52232909905947) (lf 3473723)) (node (lf 47830836371463) (lf 136901614297241) (lf 13282160193960349040680) (lf 3457393)) (node (lf 1288081172555055126) (lf 12953559217) (lf 64329148424243) (lf 131951865233436)) (node (lf 1400875) (lf 1695823) (lf 1056863) (lf 113261912113206))) (node (node (node (lf 13624500363) (lf 138554169589866) (lf 13624500363) (lf 13624500363)) (lf 7852171315) (lf 14698520733) (lf 3293509)) (node (lf 1253401) (lf 1414163272302936090) (lf 1925227) (lf 3539321)) (node (lf 105563720745112) (lf 14228750536) (lf 68727597867123) (lf 128653464518686)) (node (lf 6862972516324592599178) (lf 50033618214931) (lf 3449251) (lf 126456320278586))) (node (node (lf 1812127763) (lf 30239992635415) (lf 1859683) (lf 3490135)) (node (lf 50029859659795) (lf 35738221977629) (lf 129207784521898) (lf 86871619387416)) (node (lf 1482925) (lf 1035941177416278150) (lf 139104933028053) (lf 14362632278)) (node (lf 166029410254886) (lf 1089990970819895442) (lf 3490079) (lf 138551351017536))) (node (node (lf 29139004497941) (lf 35737953558581) (lf 56631493189671) (lf 3457383)) (node (lf 1286173) (lf 1581239) (lf 139104396091565) (lf 136349643374616)) (node (lf 127005338427527) (lf 129206375243915) (lf 16712106168) (lf 102266258800686)) (node (lf 132504104607919) (lf 52232641372183) (lf 3457327) (lf 133054732320846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1202426c3d30819 0x120a427c32f066a 0x1032428c141028e 0x1b4433c48538682) (w 0x215e36885d690ab 0x1af42fe48598c56 0xea242ec67d10b7 0x1b44315485f806e)) (q (w 0x218e072811890c3 0xea4432c03700a5 0x18d62e2863490cf 0x170c3194869863a) (w 0x1aea319c5df063a 0x21b6317886b8d7a 0xeaa437c31d0ae6 0x11a42454871802e))) (q (q (w 0x21d636885f890e7 0x168243bc4970ae1 0x1ada43cc5c70d9e 0x1b44367487b8da2) (w 0x21fe42a86b690fb 0xc7230cc6d10c31 0x170433f48818c5e 0x1ada442c4871107)) (q (w 0x221e2d0887d90fa 0x182a444c8610bf1 0x102c1d2487b90f6 0x22361a083a49117) (w 0x12f2447c3550749 0x1b4434d4891832e 0x225601c83aa9127 0x178244bc0350751)))) (q (q (q (w 0x5b40f048998b8a 0x227629584d49137 0xeaa44fc8750d35 0x17e40f148a18032) (w 0x1b642d045f98b8e 0x16842e286da9147 0x1a842ee45e18bc2 0xb4438f48a58bfe)) (q (w 0x22a61a083aa914f 0x22ae18c82d10e2d 0x104a456c16d03c9 0x39408d40ab8156) (w 0x22c60d481e2915f 0x3a459c72b0e5e 0x181245ac14d0456 0xa2413046058d82))) (q (q (w 0x22e61698316916f 0x144245dc24f0ad1 0x224c33c449d893a 0x22fe122822c917b) (w 0x23060e881d30b39 0xaec461c6190c55 0x17f40f248c58632 0x1f4421a87de918f)) (q (w 0x232e27985129193 0x472466c5530a6d 0x234618d88cf90b2 0xbb63ef82ed0f91) (w 0xbb417d82f50f65 0xc0c180872a85db 0x234e3af800e85eb 0x1df43a78045001d))))) (q (q (q (q (w 0x235e2e386c491ab 0x192a46cc6a10c91 0x236e300864b8ce2 0x175a2dfc5bf0c1d) (w 0x1b2431648dd91ae 0x238618d88df8d8e 0x3a471c4530e71 0x198a075c0eb01da)) (q (w 0x170c31048e58da2 0x23a6364861a91cf 0x239c33548eb8bb2 0x1d8e3b1800e91cf) (w 0x204a476c8e50d89 0x3a477c82108a6 0x1d5c00748f18ef6 0x1d4e3a9800e91e7))) (q (q (w 0x17b419b85bb0c81 0x23de36a85a091eb 0x23e62238443067d 0x23ee22a84591009) (w 0x79447ec5c10bfd 0x1b12480c63111ff 0x2407d490390ea 0x116c40940fb81fa)) (q (w 0x116c3f940fd8e8e 0x116c3e749058e6a 0x116439b49078e62 0x3a482c90508ba) (w 0x182a484c0ef01e2 0x21b42ba490b8da2 0x243e485862a921b 0x170c309491184ca)))) (q (q (q (w 0x1972489c5df04ca 0x24562ed865d8d7a 0x1b4432c4917880e 0x176a48cc6b70cb3) (w 0x1d3c007491b8b7e 0x247635086d68e9f 0x17fe0f285a10bfe 0x794301c5c50c05)) (q (w 0x1e841448810923f 0x10f419f49218f9e 0x249636486c69247 0x1792493c5c30bbd) (w 0x17960a986170d86 0x180208bc917022d 0x170e2ef81e50b86 0xcda30bc75f02c1))) (q (q (w 0x1dec0b0475f8c72 0x54c2dd85ec8ef7 0x17b62a9857e8b77 0x23ca494c3d50821) (w 0x136a495c7cd008e 0x154c29a492d8372 0x24c623484d6925f 0x1992499c9010635)) (q (w 0x24de32d89358d92 0x168c3a349398846 0x24f648d81149277 0x24fe2d385a30fb9) (w 0x250639885ab0e89 0x16044a1c4b111f1 0x20dc2528844928b 0x25261aa83aa928f)))))) (q (q (q (q (q (w 0x20424a5c8990229 0x154c2bd494d8b56 0x16a42d687dc929f 0x254e46c85dc92a3) (w 0x255640684a51011 0x32a4abc4fd0a2d 0x1241d54959814a 0x183e42d860e92b7)) (q (w 0x2576132885b83ca 0x257e38085a50df5 0x2586395845b0f0d 0xeac1d2803900a5) (w 0x1e1c48b811c92c7 0x117439549178e56 0x238c39b49658f0a 0x116c22b880491c7))) (q (q (w 0xef440b48e391c6 0xb4c168872492cf 0xc6c43086ce92d3 0x25b6173896b8b42) (w 0x25be3df82d10e35 0x25c639082d10f89 0x25ce38482e70f2d 0x25d63a28457103d)) (q (w 0x20024bbc4970909 0x20424bcc74508ba 0x4724bdc74508b6 0x179414a46338c66) (w 0x25f63a5800e852b 0x1cfa3adc75b001d 0x26063a1897f88c2 0x4724c1c2490109)))) (q (q (q (w 0x6124c2c1e5114a 0x65c28c41858292 0x34438d49878326 0x1b624c4c7bf0e7a) (w 0x262e2ef86d98ce2 0x1a7a4c6c5e10239 0x129c1b2498f8b82 0x7440ec84da9323)) (q (w 0x264e368868e83b3 0xafa4cac3590755 0xab24cbc2dd0352 0xc72156c2af02ba) (w 0xabe0b6859f1202 0x14424ccc62b0639 0x1af4353489f913e 0x1a3a4cdc61d0d4f))) (q (q (w 0xc72347c5111126 0x1b4435148938b3e 0x267e2708516933b 0x8a4d0c1990409) (w 0x237c18c402386ae 0x205a4d2c58f1347 0x1b124d3c7a302da 0x26ae26289a99326)) (q (w 0x1a8a4d6c6c90c19 0x2bc00748d791ae 0x7c1d549af8166 0x1ae649286b89363) (w 0x1b124d9c5730b16 0x18ac18c49b59216 0x26e646182bc936f 0x183c13049bb8632))))) (q (q (q (q (w 0x183c0f349bd83ce 0x8540d489bc937f 0x270636085ae937b 0x270e0a980010bc6) (w 0x15ca4e2c1a30356 0x14fc3a249c7892a 0x272e36486a49393 0x18342ba83fb04c5)) (q (w 0x1a942e385bd0d6e 0x15d21fdc59f0d46 0xff41f9826310f6 0xfce2cf83fb0a4e) (w 0x144a1fdc1a903cd 0x1b2433d487b89c2 0x249c08a49cd8d4a 0x2746315831a939f))) (q (q (w 0xc6a4e4c9c90e8d 0x222418d49d385ce 0x167c16989d583c6 0x16c42d7800093af) (w 0x16c61c183a88b5f 0x146234ec9250d39 0x14f42c649d983fe 0x277629f852693b7)) (q (w 0x182c2e3862b1125 0x17ea4efc2650c17 0x278e30d89e18d92 0x163a4f2c2d30635) (w 0xa2437f49e791c2 0x230c15f49e9850e 0x167c16989eb8632 0x1f1c0d4879493db)))) (q (q (q (w 0x1df4144878093df 0x27ce0b6826493e3 0x188a4fac2150581 0x13842c845c58b8a) (w 0x27e616e871693ef 0x11b24fdc16d090d 0x1864362446d829e 0x27fe2e0861093fb)) (q (w 0x280601d803d09bd 0xeb2501c4e10b19 0xe426f43ad8702 0x14fc1f94a05806e) (w 0x281e144831c87e7 0x135a504c4970aed 0x14f42924a0b89e6 0x17062e08630941b))) (q (q (w 0x26ee2cf82d11375 0xc742e0c5c10d3d 0x283e14487308d3f 0x248a508c2150a51) (w 0xd241d249238872 0xc6448782629427 0x285e49e8262942b 0x103a50cc28f011e)) (q (w 0x5b44de4a1b814a 0x1a964f086a4937b 0x187c50ec6a10d25 0x27fe4ff867e943f) (w 0xaf2510c48704c2 0x6a42644a23842a 0x289e3648690944b 0x14f42ce460d8c1a))))))) (q (q (q (q (q (q (w 0x28ae1a583aa9453 0x144a516c5c50575 0x58c2474a2f894e 0x1a464f08690891f) (w 0x193a4f0c4cb03c6 0x28c631c864f8d82 0x16f62de85fb03c5 0x25f2519c53f1005)) (q (w 0x10ba51ac04d00a2 0x1443c04a378702 0x10642bb4a39920e 0x28262cf8a089477) (w 0x61a51ec4e30b21 0xd2c1d48051061a 0x842188433067e 0x1f341c089070eae))) (q (q (w 0x1f3c22987d108b2 0x11643e68381074a 0x28fe3e784530fa2 0x1f3c22c83a50f99) (w 0x290e09489069483 0x1f3c22c87cd0752 0x291e14787dc948b 0xeaa524c3ab0f99)) (q (w 0x1f3c22c87cd0042 0x10c4515833e9497 0xdd4186830f030e 0x291448387571496) (w 0x114c3e884590f9a 0x117c4f04a4b8f9e 0x1ecc0cb81a90916 0xc3418481870306)))) (q (q (q (w 0x1440268a390746 0x1f3448387571496 0x28fc3eb87cf08b2 0x3a4f0ca4506ce) (w 0x115c3e883831252 0xe0c3e84a398e62 0x2c439888f308ae 0xc3451c4a3f816a)) (q (w 0x28e64f08757147e 0x28fe22e830d0e61 0x104a51cca390f9a 0xfa419f4a458692) (w 0x293652284111497 0x640108a3f1491 0x1f6251cca39149f 0xf4c2174a518766))) (q (q (w 0x295635e867c94a7 0xcfa44fc89f03c9 0xf241a48a578866 0xcfa52cc7cd074a) (w 0x10cc1d38a5b8692 0x104252ec42f006a 0x29740078a5f8162 0x115c3e88a590862)) (q (w 0x28fc3e6830d0e62 0x27843ab8a39149e 0x28fe16e870e9473 0x293e00e80210829) (w 0xea252ec909085d 0x10c452b4a6180a2 0xd2422b87d114c7 0x61c53083a50e62))))) (q (q (q (q (w 0x27844478a390eae 0x6401083a694cb 0x2972532ca6514cf 0x115439887d1149e) (w 0x1d5c53287cd08ba 0x29143e64a4f93c2 0x299650987cc94bb 0x24ae3e6804d1255)) (q (w 0x115c3e687310752 0xf241e687d108aa 0x1cc2534ca4f13c2 0x61c3e88a6108ae) (w 0x1f344478a6714b2 0x293c51c89e10eae 0xd3c0cb8364949f 0xcfc18781870306))) (q (q (w 0x29a451c87570866 0x11543e8845d0e62 0x104a527c9e1149e 0x2784527801d0042) (w 0x2966218833e949f 0x1cc422b87d106ea 0xd541a48187061e 0x293c51c89e10eae)) (q (w 0xdf419f4a678042 0x10441ea83c911e6 0x841878187069e 0xc3c0c34a698eae) (w 0x14fc2bd87dc94d7 0xd3c52c4a6d8a7a 0x29a44d7837d14d6 0x117422a87310fa2)))) (q (q (q (w 0x27843ab8a670f9a 0xdf60108a4f1472 0x278452cc3d50819 0x11bc2454a6786fa) (w 0xf5c1e6833f06ee 0x26bc0c18415032e 0x115c3e6873100a2 0x28e453387d108aa)) (q (w 0x293c01c800f06fa 0x2912533c9e10eae 0x115c1c58731135e 0x293c4f08757083a) (w 0x29643e849af8672 0xdf44f08a67135e 0x1d5c5278039001e 0x26bc0fc8186935f))) (q (q (w 0x10320c3ca390eae 0x27841be89af8856 0x292452784550fa2 0x27820c3c18706fa) (w 0x61c00e837d0826 0x145c0cd84ba830f 0x10ac208437d8a26 0x115422c87d10f9e)) (q (w 0xf5401188f293c3 0x1f340c384110706 0x26fc132402393c2 0x28e604a828f030f) (w 0x14f413289b50b1d 0x1f742c0857b04fa 0xd8c3ea816d1472 0xcfc16e83ab0696)))))) (q (q (q (q (q (w 0x10742cf84311192 0x1c3c37581a9012a 0x4cc3d987810f36 0xc24187830d0262) (w 0x1f5c01187cf120e 0x27843e6838106ea 0x26d61cb8a4c8047 0x8c3e884530f9e)) (q (w 0x1cc2011c9e10f9a 0x28e601184570252 0x1f424d6c9ad0cc9 0x16f430d4a399472) (w 0x10ac2078a428b7b 0x8e01183a31472 0x8e01189e10f99 0x103e01184131481))) (q (q (w 0x15ec2c0824f0acd 0x241c22e8a5c8c37 0x1d420849e18e62 0xd448488f3120e) (w 0x8c3ab83a90036 0x298a51cc7d1081e 0x1cc43e7890906a2 0x28e43e6845d08b2)) (q (w 0x1d5e3e8840f0eae 0x854484c30d0f35 0x1b142e386a30a4e 0x1a8e2cf82dd0b1e) (w 0x29b435183090f65 0x294c20887db076e 0xd8c21b870f0046 0x10cc19f89e1081e)))) (q (q (q (w 0x4a41d4440f8862 0x1f3c22c87cd0d47 0x10cc19f89e1081e 0x1f4401188c90862) (w 0x1a8c398440f8eae 0x103c22a87cd08ae 0x10642ba40238046 0x8240ad8206881f)) (q (w 0x82652a88c6840f 0x10ac53247578906 0xcfc1cf8349081a 0x1f5a463c4330862) (w 0x1cc24f0c7d508c2 0x231c3e6845d024e 0x49c01148c78046 0xaaa51cc7310047))) (q (q (w 0x27fc1324a418332 0x115c51c4a43890a 0x15ea463c8c70fa2 0x292624a8a398a7a) (w 0x12e2527c2450555 0x29662bd857f033a 0x26ae2cf89ab0b21 0x8e4638023120d)) (q (w 0x138c0f189030b21 0x78a463c59f0352 0x1b8c007490391fa 0x171c36285908dc7) (w 0x183e30782648b8f 0xcdc00089c10c71 0x20403e80250c73 0x84c4e14907818e))))) (q (q (q (q (w 0x9442b449c1841a 0x115440f42518b36 0x5540074a5d9002 0x1e8c22a879e82ab) (w 0x1bbc22a86f294cb 0x29a622f853494cf 0x1fca535c3b31035 0x23ee47d87f508a6)) (q (w 0x27d2536c4950af9 0xed448349f593c6 0x23d647a815294df 0x1e1a538c5bd057d) (w 0x1ff2539c78508b2 0xaf253ac80d08b2 0x114c3dd4a778b8a 0x26fc1334a798f72))) (q (q (w 0x20242298816937f 0x26fe0b689be94f7 0x29f63c384530f11 0x29fe37884530de5) (w 0x2a0640684531035 0x1e42541c3d30821 0x2a1e3c28a858766 0xf3c544c3ed0a65)) (q (w 0x26e64dc831a9517 0x1e14546c3810749 0xd04234878d0686 0x15ec0ce857e951f) (w 0x2a4e1cb842e9523 0x2a5622d80910231 0x176254bc2270a75 0x21f42ba4a998d92)))) (q (q (q (w 0x2a6e29f887d8b42 0x108454ec9350da5 0x26b41314a9f8b42 0x26b61de82150846) (w 0x2a861b4836f0c71 0x472551c4690a65 0xc62552c2631236 0xc62553c5a705ce)) (q (w 0x1412486c5ab121a 0x171c3314aa98736 0x80c28a4aab8842 0x2abe27184c4955b) (w 0x1992558c4a50a31 0x2ace4318a999532 0x18e255ac0e5084a 0xc721dfc3bf0772))) (q (q (w 0x34c21246398526 0x75c5544ab786da 0x144255cc5190a26 0x2af63688abb8d36) (w 0x1a4e34986a10cd1 0xdb455fc4cb0842 0x2b0e06881189583 0x258a562c3550829)) (q (w 0x225a563c3ab0032 0x262c08d403d807a 0x19c435548978b42 0x13524c5c66b0a46) (w 0x2b2e1bb8ac989f2 0x2b3629e820b0a6d 0x1e5a48dc91b04c5 0x13dc0b04acf89e6)))))))) (q (q (q (q (q (q (q (w 0x2a4452c824515a3 0x2b3c3c84ad38afe 0x228a567c5a90b46 0x245408e4ad58ce2) (w 0x28408b4ad78806 0x19c42ef811e822f 0x2b66254848c8bbf 0x190419b4adb82f2)) (q (w 0x168436c865e8c83 0x218a56ec4070db3 0x1b4c2d045e18bc2 0x1cac2f0877e95bf) (w 0x1b1c36486d295c3 0x162c571c5a10d8f 0x2b9e362858c95cb 0x5ec56c4ae98da2))) (q (q (w 0x2b820bdc1610a0e 0x2d4182872b08ae 0x19aa56cc411010e 0x11c1d44ad595aa) (w 0x168448e867e95c3 0x1e4424b8481123b 0x2bb605686e495d7 0x2b465488ad114b1)) (q (w 0x2b42577c8bf0afd 0x1bc568caef0446 0x2bbe2aa85370822 0x125c240887f0aed) (w 0x164243fc78d0f22 0x27c45524af191be 0x1cac05c8457027a 0x3c57080870efa)))) (q (q (q (w 0x14dc105841100de 0x2b64577879507da 0x1dfa56cc7890e96 0x2bbe3c08ae185a6) (w 0x2b6656c83610749 0x1d2c2aa8ad30a6d 0x197e338865e95e7 0x171a56ec0a115b9)) (q (w 0x1e043bf86cf05a6 0x1cac17a83090b42 0x168436385908b8f 0x2bd60de88b48d8f) (w 0x21fc27985c70f2d 0x117c56e82f513e2 0x13843be83ed0a66 0x1e343c2834308aa))) (q (q (w 0x1b3c1698ae88b8f 0xbfc3bf85a10f02 0x14f42ac8797060a 0x1e243c2845509c2) (w 0x120455e867890ff 0x19e63c68791092e 0x1b6c07282d314ed 0xbfc2d0872b0f02)) (q (w 0x13cc3cb8a77861a 0x82c113877f0cf2 0x21fc299853708be 0xd0c22a84e10b8e) (w 0x10343c38af30f2a 0x1e2456c878506be 0x15b42c546798f1a 0x1af4362867d0902))))) (q (q (q (q (w 0x168436786d50da2 0x1e4427987970adb 0xfb4299845f0766 0xd0c22a84e10cf2) (w 0x10343c38af30f2a 0x1e2456c878506be 0x171436d46798f1a 0x1b562d082c10cfb)) (q (w 0xb7415e89fd0b21 0x1cc00780f50efe 0x3ac38480cd0416 0xfb43cb85370e96) (w 0x138433c842f0872 0x1bc1c2800e81d7 0x19e6206841106be 0xe8243fc3090e55))) (q (q (w 0x2a22324c6a10c92 0x3ae0758ad9899a 0x185256ec635154d 0x98c36d86158c6e) (w 0x2541478ae98b42 0x2bde31c878095e7 0x104257cc2dd0d8d 0x1dfa57dc40d003e)) (q (w 0x14dc105822714ee 0x2bec53e8a7787da 0xe9257ec0eb0f12 0x1e5257fc3a90036) (w 0x14dc57f85c715a6 0x1e1c3a58afd07da 0x171e075878915f6 0x1e5257ec29f0afd)))) (q (q (q (w 0x1e141a18ad10ada 0x14cc29b845f15fe 0x14270874b07da 0x1e340758afb0f0e) (w 0x168455e86ce8adb 0x171c53b856c8d9f 0x1e240758afb14fa 0xbd41848aee81d7)) (q (w 0x23e43cb456d8e56 0x3ae56c80eb0b8f 0xaf253bc2450afd 0x10c40754abd85ba) (w 0x1aec35e866681d7 0x3ac2348a888d77 0x14dc2348ad281d7 0x2b3c3ca85550a66))) (q (q (w 0x1032075c74b01d6 0xd82568cafb06be 0x2aea569c3a515fe 0x2bd40df4abb892e) (w 0x10443c34ad9806e 0x2c061cd833e95df 0x28408c40eb81d6 0x2c161e58b009607)) (q (w 0x3ae1cd8a4b01d5 0x137a583c4970901 0x9a42bf4b0986ce 0x12340ca85809617) (w 0x9a429a4b0d895a 0x12b40bc848c961f 0x2c4e1f483da9623 0x162a31ec63d066d)))))) (q (q (q (q (q (w 0x841ae4b158d3a 0x124a58bc48b091a 0x22442494b1986b2 0x12942bd48918916) (w 0xd6445084929637 0xa3c09e86e4963b 0xc6258fc77d13e2 0x217c26d4b2192e6)) (q (w 0x2c9655387809647 0x1e24593c4571319 0xea409484330e56 0x1044568808706ee) (w 0x3941604b29867e 0x171a596c77f1657 0xddc5694b2f8b4a 0x1e02599c33f1663))) (q (q (w 0x2cd6224813512e6 0x2cbc5948b33150d 0x10cc3c44b298f22 0x2ce629e858e966f) (w 0xcda59dc0e50849 0x92c2b4463f8c7e 0x15da59ec5330a76 0x1b5c2d04887910e)) (q (w 0x2d062ab8536967f 0x12cc0e7816115b2 0xea457f85130a2e 0x128a56cc37709b6) (w 0x6362408487031a 0xb141bf81cf037d 0xdfe29d84d509ae 0x2d0e2d383270f01)))) (q (q (q (w 0x19fc35086d70b42 0xd0c1bf845f0902 0x145c24a8ad10f0e 0x2b643c284550a26) (w 0xcfc3c680eb0e96 0x3ac1be437f9652 0x5821bfc37f1652 0x91c0ec85130966)) (q (w 0x154c29b859d072e 0x1d2c1bf879706fa 0xdfe594833f01d6 0x145a33fca770a6d) (w 0xec0df86a1839e 0x136c3a58a93058e 0x28c419b42c786f6 0xdfc16387888daf))) (q (q (w 0xb1e075833f1652 0x1bc33c8b23001d 0x1d2c2088afb15a2 0x19e624a851286ff) (w 0x19c43354a318902 0xaf447384248cd7 0x1dfc0ec80db06ce 0xb0c548870902c2)) (q (w 0x167422682cb048e 0x19c610585550e96 0x28406985d70231 0x4cc315872b0da2) (w 0xc8c3c082ab063a 0x9f422285170e12 0xc8c28b45d78efa 0x1e5c2eb85a70f02))))) (q (q (q (q (w 0x15fc122867104d2 0x1e1c53e8a591522 0x14dc075841d06fe 0x10ba1bfc2c70aaa) (w 0x21fc3bf45d781ea 0x19f633e85a08ce3 0xdfc368c4310f11 0x1a8426d437f858e)) (q (w 0x198e43086628d43 0x1e32430c0a104c5 0xfb4163487f95d6 0x67c1628b2c94ef) (w 0x15b415d4ad98416 0x67c1628ad90efe 0x36c3384ad98416 0x1114384467181a6))) (q (q (w 0x136c1b384250ce2 0x1b24311866515b2 0x168436d86d30c6e 0x3ac53b82c70a6e) (w 0x19f633e82bc8c47 0xb0c384877f0ce2 0x1e5c2ce844d0596 0x82c16380eb0c46)) (q (w 0x8b2161ca770a6e 0x3dc0df830d02be 0x10bc162803b00e6 0x188e1c0843b09b6) (w 0xb0e16382c30da1 0x26ea368cad114e5 0x27c422287090ce2 0xc2418687810efe)))) (q (q (q (w 0x1e2422b872b05ea 0x82c16186d10c46 0x3ac3a58a770a6e 0xb0e1bf8795058e) (w 0x135c26a803f0715 0x1e3458387908c47 0x1b4e1c28b228da3 0x1e044f8829315d9)) (q (w 0x26ee1c08ad28e97 0xb0c2d184430f2d 0xb0e163837f0f2a 0xb1e2d08a9d0845) (w 0x13545448397067d 0xb0e07582c308d2 0x144a1bfc3550819 0xa4c4864a77894a))) (q (q (w 0x1b242ec811a953b 0x34c08d46658cca 0x2bae143831c95b3 0xb0a576c29b0afd) (w 0x19c43844b239496 0x1a44c14b298846 0x11ae0a7846a80d3 0x60a119c14d0465)) (q (w 0x53c23741838292 0x8c60a6823088df 0x70a0dfc14b037d 0x52c0e041c38296) (w 0x8d60a682348383 0x8b2117c14d045d 0x53445f422d829a 0x260e0238a34917f))))))) (q (q (q (q (q (q (w 0x6c2128c3ed04a1 0x16a443b41b18286 0x127e239849e90ef 0x12821b9c33106e5) (w 0x11cc25144a188e6 0x154623b85508947 0x87a2a7c4770a9d 0x51410e421f828a)) (q (w 0x86e0a2821a843b 0xf12278c47509e1 0xccc1e343c58666 0x6be0a181ae878f) (w 0xd1a0b9c14102e5 0x51c2324347865e 0x118e0a3846288cb 0x218a233c14708cd))) (q (q (w 0x50c4e2486388ae 0x28d61988aa0938b 0x25b21dfc333077d 0x258448b4aa18b4e) (w 0x5ee003817a922f 0x22dbc5b70001 0x16cc00045b98b72 0x62da80008b67)) (q (w 0x19a2dac5cb00cd 0x178c0a940678b9a 0x17362f381528b97 0x54a2f1c5e902a5) (w 0x17dc0e641538bd6 0xcde31d8336839b 0x16821f3c65707cd 0x1b242e945a18db6)))) (q (q (q (w 0x73636481cc8ba7 0x173a1f3c6c907cd 0x1af42da45cf8d7a 0x174631b85d08b6b) (w 0x19a2eac6370ba9 0x1b0433940678c6e 0x17a636085f08bcf 0x1a2219bc6c3066d)) (q (w 0x1ad42d945eb8d6a 0x173635a85cc8b67 0x22f8c6b50c79 0x1a642f140018d32) (w 0x172633785c88bc7 0x16da2fbc66f0ca5 0x19bc31f45b78cde 0x16e631485b88c6f))) (q (q (w 0x3a0a4c149001d 0x53c007415982b2 0x52e0a5800e829f 0x3a0a6c14d001d) (w 0x1ca4007415782ae 0x18ee3b3800e8c53 0x3a31ec773001d 0x1c1c007463f8ede)) (q (w 0x195e3bb800e8ca7 0x582007c76b001d 0x2c0b04007800e 0x3600681608017) (w 0x118a0b0c33508c9 0xcd42334463866a 0x586238816088cb 0x1192231c47108c5))))) (q (q (q (q (w 0x169c45c446588e2 0x19be22d8b0288cf 0x26b2339c4571569 0xdf4368468988a6) (w 0x120424a857b0f2a 0x14d422f88f714aa 0x135234cc78d01d6 0x1af629586b5872e)) (q (w 0xb0c59180eb0d32 0x80412a800c8d33 0x169c3c0831f0646 0x2cbc3c888f90f2e) (w 0x144c28b819b0d7a 0xd0c34c8b2f0f22 0x2ccc03580770f0a 0x3ac53e878707b6))) (q (q (w 0x2c8c19e878d0586 0x1c2433882c6863f 0x2c8c1db86998892 0x260c1d446bd8586) (w 0x115c3c2872b06ee 0xb0c1eb86bd08aa 0x2d0c3cb46bd9646 0x2cbc3c8851711f2)) (q (w 0x1e24075831f0d7a 0x1af631a831a863f 0xc7e5918433063d 0x292a360c1810459) (w 0x135416186c3872e 0xb0e18f80eb08d2 0x75c0ad84bb0a31 0x2af218fc37d0a0a)))) (q (q (q (w 0x9b445f44bb81b6 0xb0c23585328d93 0x1b6e19f83ed0da3 0x1b6a383c98f0a21) (w 0x53236dc33f07d2 0x1caa394c00b000e 0xde41d48125164e 0x2b44043806f12fa)) (q (w 0xea23b3c41115f6 0x1e143958983072e 0xedc34c845508ae 0xb4418c476b80ee) (w 0x11ac3b585348edf 0x1b443c486db0586 0x108c06d87088da3 0x1dc29a476b8892))) (q (q (w 0xe6c28b477387b6 0x171e2d185c68eef 0x1df44d6c08f1549 0x4f414d872b0dca) (w 0x1e5c2d38781026a 0x9f42cf820b11f2 0x14d42e387950afe 0x171e36882c308d6)) (q (w 0x1b4619e84471679 0x1b3455ac5d5020d 0x1c2416e80db0b1e 0x1b4255ec7970892) (w 0x1b4616186db08d6 0x2bde372813515ed 0x23d2581c4fd06f9 0x1d9c53e4b238936)))))) (q (q (q (q (q (w 0x14ec3c486c510f2 0x1d9e16186db08d6 0x1e04593c2fd0efd 0x163c596c2e705ba) (w 0x14f422487090ece 0x171c36885530f2e 0x21e431546d18db6 0x1cac55384570ecf)) (q (w 0xc24182878113e2 0x23e43cb879505fa 0x27c455e877e93e3 0x1e2422488f90e12) (w 0x27c636d85c70a7a 0x1a661db86990f11 0x4d459a89e70f01 0x1e2434c84570e56))) (q (q (w 0x1b6c4f885530f2e 0x1a662e386d10a7a 0x168c368c4470f2d 0x2bba4f8c6db0f2a) (w 0x167c5618a95010e 0x10942608592957b 0x23a449a8925057e 0x1cac55e86e495df)) (q (w 0x2bbc2ec8135027a 0x112438480db05ba 0x1e042cf853d0f1e 0xbf43bf87970b4e) (w 0x154c3cb85a70f02 0x27c636d82c313e2 0x16a43cb8b030f21 0x182255ec7950b46)))) (q (q (q (w 0x23c046821d0b6e 0x1b94339805d047a 0x4d409e872b020a 0x130406d87490f06) (w 0x12ec15f8593035a 0xb742ea85c50d8a 0x1c2433688e501b6 0x1e3c3c484490ed6)) (q (w 0x1dfc3cb83b70a7a 0x1e5c2d3878105fa 0x167c4f88abd0aa6 0xb0c28e85c70d32) (w 0x100a02ec7890db6 0xaf2046c5751232 0xdd456941ad81a2 0x8f6048811c843b))) (q (q (w 0x17636d843300b9 0x19ba2e3c61504c5 0xfa4544460981a6 0x14d41f5853a8d33) (w 0x1d260508aa48db7 0x46a324c6490cd1 0x1caa3b5c3a112a6 0x1dfc18489198236)) (q (w 0x2b7c49388e90976 0xe3a4f8c6711146 0xeac1d28a898072 0x1e244f88796954b) (w 0x1e124f8c5370416 0x2af622a8a7d06fe 0xfb43c4870913e2 0x10c4221844507d2))))) (q (q (q (q (w 0x14640eb850493e3 0x287459f45058a26 0x2bbe3c78791155e 0x27c619f89f100b9) (w 0x109259ac2e50b75 0xb7406d859111da 0x2d1e2aa8b1a968b 0x1b925a4c8dd0b21)) (q (w 0x2d363c08b4b8c72 0x10944b986bd0cd9 0x145c19386710f02 0x112438483b30f22) (w 0x1af61b685850736 0x27c25a7c8e10b21 0x1af6161878f0d7a 0x2d4633888970e55))) (q (q (w 0x11241d487090252 0x1d9c18e4b53872e 0x4e4372829316ab 0x1af45a9878496af) (w 0x75c4d046bd93e2 0x2d662b4853696a7 0x16325adc45f0a75 0xc14570469d8d3a)) (q (w 0x177e2ef88a295c3 0x125418e886d0aed 0xc9c28b4b5d8a26 0x34003897c96bf) (w 0xedc29b497d8016 0x12425b1c20b16c3 0x21f25b2c49502c6 0x1af4368487d851e)))) (q (q (q (w 0x34c54a46bd93e2 0x4f409d86e50e12 0x29a61058a688da3 0x1e44363c4e30d8d) (w 0x129455c4b678f1e 0x2dae193851896d3 0x26325b6c2ff0ef9 0x1af459b4b6f8122)) (q (w 0xf5c20a46bd93e2 0xd541d58983015e 0x115422b87850e56 0x1af4219878914fa) (w 0x1e5235ec05d13e2 0x1e5c3c885a316d2 0x17416188f9165e 0x24942c742c38d7a))) (q (q (w 0x108c35d88768d7b 0x177a35dc3bd0832 0x1aec3c38411010e 0x4f439586e501a6) (w 0x111438483e9026a 0x1e4c29f84310f12 0xcfc22187970586 0x163a35dc7910f1a)) (q (w 0x1e0443bc97315c6 0x1e4c29f84450d76 0xcfc22187970586 0x1e0431a8b208d77) (w 0xa3c2b981350d7e 0x29c05a86e50efa 0x29f422b84110e56 0x1e241f484450d76))))))))) (q (q (q (q (q (q (q (q (w 0xb0c3c9853f0862 0x125c19f84430f2e 0xc6235dc78d0f22 0x23b421149f18c6a) (w 0x108c49b84029643 0x100e1de84190122 0x138408c88dd0b15 0x1e1c208808706fa)) (q (w 0x1cac37280d30806 0x14fc1f48135027a 0x111438482c30f26 0x10c43c484430f2e) (w 0x100e19f87950d76 0xc6246ec6710845 0xef43c384110e96 0x1b1431a88e511ba))) (q (q (w 0x1e044b9858f0d9a 0x1e4c29f83e90806 0x1e5c22287090586 0x1e5421887890886) (w 0x237c5534403867e 0x1e0427082930b16 0x4cc09a837d0dca 0x1aec20184570e56)) (q (w 0x10c43c484450e12 0xb0c3c987950a7e 0x100e19f84430f2e 0x23235dcabd0f11) (w 0x1b443c0408d812a 0x1b142c782e70ada 0x108c33688e51132 0x1caa2b6c671077a)))) (q (q (q (w 0x21c46ec1270bbe 0x19c42b687870822 0x14fc20186bb0f12 0x110c3cb83e90f2a) (w 0xcfc21884450e12 0x2aaa201c2c30f26 0x108a2b6c4e306da 0x1e043388aa70cc6)) (q (w 0x1c243cb83bd064a 0x19c446e466384fa 0x198c3c38411010e 0xfa4221857f0e12) (w 0x10c43c4844507da 0x100c1618793067e 0x108433586808807 0x198e1b683430902))) (q (q (w 0x1aee15082a512f9 0x108a46ec7670631 0x1b940698a951532 0x2aae09a813d0e56) (w 0x115c20881270e55 0x1e241f4840314fa 0x163a201c33f0862 0xd841d54abd9642)) (q (w 0x2cbe01c80031643 0x163c25d851f0845 0x2dc642c8318966f 0x279a5b9c4f70a2d) (w 0x2dde29f8b7585ce 0x137c5bcc1d30a0d 0x1e025bec4d516f7 0x1b443954b7f96ee))))) (q (q (q (q (w 0x21c20946d1826a 0x236147808c9703 0x2e0e22f853d0a45 0x2b5e20c809115ad) (w 0x127c5c2c5b90d19 0x2b86570877c970f 0x21f629f887d16d9 0x46a31cc62b0c71)) (q (w 0x4d4384872b01a2 0x27943c04b6d8276 0x13b447a4b8996da 0xb9c54e44ed89de) (w 0x2a765a9851291eb 0x2c9a5a9c2710afd 0xe045be4b2796da 0x2df61db841096db))) (q (q (w 0x85408c88eb0975 0x2cda5c5c0d3011e 0xd0c2404b3781b6 0x2e3e0698422971b) (w 0x4d444c8ad90e55 0x1c243cb8b7f0b42 0x1e24201844911f2 0x1b9256cc2c30f26)) (q (w 0x1e5256bc13915ae 0x262c2104ad995b2 0x2e4600d84149317 0x10821e3c6d7078d) (w 0x156c4be46d786da 0x2e561b68a9e9727 0xcfa053c0a70821 0x1082226c44d089e)))) (q (q (q (w 0xd9c210444f876e 0x16ec34b4b9789aa 0x2e6e271858a9733 0x2e761a083b70819) (w 0x1c41ef4b9f8842 0x122a5d0c413081a 0x2e961a78ba3894e 0x14925d3c49510f5)) (q (w 0xd3c2454ba988be 0x2e962348ba49757 0x2cf25d6c3630a25 0x11a426a4baf88d2) (w 0x15641e585329763 0x2ed62ad85349767 0x2ede27a837b09a9 0x1a525dcc3410825))) (q (q (w 0x16ec34645eb8bd6 0x2eee1a7840c8d2b 0x294a5dec53f1735 0xce428340ed81da) (w 0x2ec426f80eb03a6 0xd8c24640eb88d2 0x28408e4bbf8926 0x2ec41cb86229783)) (q (w 0xd6c2094bc388d2 0x2f1e1a8833e978b 0x98a5e4cbad0819 0x13cc5e44bcb8416) (w 0x188c295859c9793 0x4c456b872a979b 0x2f3e148846695af 0x113a5e8c2d312d5)))))) (q (q (q (q (q (w 0x241ed444f86ce 0x22645c44bd38716 0x1e5c3bf85a10c6a 0x100c2198ad89713) (w 0xbf458f8b2497ab 0xbf43c04b25860a 0x2b7c492858f12e6 0x1e543c9853f086e)) (q (w 0x11425ebcb890f2e 0x2f5c3c483bd15ae 0xce43ca87930f0e 0x100256bcbd50676) (w 0x18d45924bd58686 0x1e5421b87090b42 0x2632592cb890f2e 0x4c4372872b012a))) (q (q (w 0xc143be84510272 0xcec19c8b890f0e 0x2b5e5928ad70586 0x4f4372841910f9) (w 0x10dc2c789730f02 0x1e5c29f8adf124a 0x13b4148831690fb 0x16442c7854d0a96)) (q (w 0x3ac2158bae964b 0x129c1a7836481d7 0x1e0421b88769713 0x1e543cb87930a7e) (w 0xcec1a78ba090ef 0xcec5ab845097af 0x21dc3ca8ad90672 0x1d9c55348778f02)))) (q (q (q (w 0x10dc20887090e96 0x1e043cb879507a6 0xc623a5cad710ee 0x263431a808f15c2) (w 0x141256bc2930b42 0x2df256cc339094e 0x2b5c3954ae1810e 0x114409c81310dca)) (q (w 0x1e043cb87950e96 0x21dc161833b0672 0x21de1db85268e97 0x1d2c4518927164d) (w 0x18d40998b4a8e97 0x188c253846c95af 0x1672593c4f31196 0x2b5c2d04b4b9726))) (q (q (w 0x228c49386d10f02 0x1d2c21a87890f2a 0x1e24225870916a2 0x2bda56bc74b086a) (w 0x168431a87950266 0x177c570842295ef 0x24d457b872b01a6 0x1e24225870915be)) (q (w 0x2b5c3c3874b086a 0x10fc21d833e8e97 0x137c1cd8b788877 0x2cc5e2443f89aa) (w 0x28e62558a3895af 0x123424580210305 0x2bde13e857e95c3 0x2c342c0826f15c1))))) (q (q (q (q (w 0x13d426a4b51891a 0x2de6258833e96af 0x2eaa5c9c4ab0915 0xfb430d4bab8956) (w 0x2f662528b1b178b 0x2f6e19d84b10c35 0x144a525ca4b15a1 0x12ac30d4bdd89ea)) (q (w 0x2f862b3857e97bf 0x16025f1c4f9067d 0xa642be4be5854e 0xdec5644be78ac2) (w 0x100c5ed8a849593 0x2fa63a587890866 0x6be2e585e9035d 0x2fa22f4c4950c35))) (q (q (w 0x14625f4c789086a 0x13dc4be8beb8332 0xa642bf4bed8a26 0x2fc6586897c97df) (w 0x16025f9c29d0b01 0x13cc25985150332 0x2fd624a88ca8a2b 0x2e5a5fbc1cf0409)) (q (w 0x129423688a30cd6 0x100c19e84f50c36 0x1e4c1de874b17b6 0xcf42014b9797d2) (w 0x2e5c5424bf98676 0x2fee23684d4972f 0x100c25284f5072e 0x2e8430d8a8506c6)))) (q (q (q (w 0x2e5c3c38bf9083a 0x159a5cbcbe90e96 0x135a5fec4b902ba 0xd9c26e4bff88be) (w 0xef42258b2889bb 0x1e4c5f488a30cd6 0x122426a4b29972e 0x300e1b188f89803)) (q (w 0x2fa420e8ba1172e 0x2ca6594878717f2 0x2e5c59488cb1509 0x2e5e27f8bf09653) (w 0x186c5f8c4a51509 0x1e1a602cbf90e96 0x301e1a083431742 0x289c26284e11462))) (q (q (w 0x23dc56f8aef14aa 0x1e5c602878d08c2 0x1e3c1b68793083a 0x28c65fc8be91652) (w 0x144a577cbf10e95 0x2a142bd8561172e 0x2ca42378a3115de 0x17ac2784a858e96)) (q (w 0xe5428681c9031a 0x289c24084c50996 0x301c47b8adf14aa 0x1614542878d08c2) (w 0x1e3c1b68bf91462 0x1d2c2b5878b1652 0x14363c98be9083a 0x17ae36c83bd17a9))))))) (q (q (q (q (q (q (w 0x2b8236cc55717dd 0xf6429d478b961a 0x2a1604781189463 0x2fb2577c36d0741) (w 0x2ca62bd85810aae 0x14ca5cbc4ff0b39 0x11a45d547738ee6 0x2fa62348b5097ab)) (q (w 0x16042ab8bed0a09 0xecc3c884b10af6 0x1d2c28682c30672 0x21e44cc878097db) (w 0x154c2bf827d064a 0x14365f6874b0a1a 0x22323a5c3770749 0xb7459b499986ce))) (q (q (w 0x2fb629e857c966f 0x24625f7c3550915 0xddc19f49839306 0x30160e981be97e3) (w 0xd043c684610901 0x104a603c3a5111e 0x2962438c35710e2 0x1672604c33b0abe)) (q (w 0xe0421f4c0b89f6 0x303e4b98b4e981b 0x7e1b0801f0195 0x304619d83491741) (w 0xe14609c85f09bd 0x305e1a583a4982b 0x163a5abc37716ad 0xcdc3214c198a7e)))) (q (q (q (w 0x126c0b484828c87 0x18dc358854e9837 0x1ac65be84228a9f 0x153e12183e50a9d) (w 0xea260ec3630749 0xf5c52f4c1f870a 0x30862aa853294bf 0x153c2c54c238796)) (q (w 0x3cc217454f8b22 0x12c42824c2587b2 0x1042614c33f184f 0x12945f44c2b87ae) (w 0x2cc619c8b30985b 0xeaa617c06f117d 0x2a261aa888f1512 0x1412618c0a110c5))) (q (q (w 0xd245524c338912 0x2ab261bc339186b 0x14f429b4aad8952 0x86e303821a9873) (w 0x14d2303c4ab0af5 0x12542824c3b8416 0x30fe10a8a14987b 0x124258cc1811631)) (q (w 0xdfa620c18106b2 0x310e1aa841300e2 0xd92622c1930921 0xaa42c04c478956) (w 0xd2c5c94c49895a 0x312e4c3848c9727 0x260c08d80ef0e55 0x64c0c14983819a))))) (q (q (q (q (w 0x313e14f8310989b 0x1002628c34d0755 0x14fc4864c53877a 0xd241eb840c98ab) (w 0x2dbe5b7878698af 0x24de21089370811 0x31661a4887112c5 0x4e439586e516de)) (q (w 0x1e1422484030262 0x17a43ca4b6f8a1a 0x13543c78bbd180e 0x23dc56f8a55124a) (w 0x11b41cd87970f22 0x11441cb888f0a3a 0x14343c28bf916de 0x223c28e8bfa8bd3))) (q (q (w 0x301a5fdc50d0f0a 0x12545fd878f123a 0xe5c1cd85e90a26 0x1e145fc8b6f08a2) (w 0x239c15f45e98a1a 0x1e54600861a923b 0xe6c28e8b6716fe 0xe5c19c8ad3074a)) (q (w 0x14343c28bf908a2 0xef4555878112e6 0x1e1c38487970f12 0x1e524b9cb6f0bd2) (w 0x1e044b98bd916ee 0x1e1c56983bd1556 0x114419c83970bd2 0x14343c28bf90f12)))) (q (q (q (w 0x1e5c28e8b6f0e12 0x21f643e87948bd3 0x25ce1a489af0749 0x10cc201850d0f0a) (w 0x2cb65968b66935f 0x2dbc384846d181a 0x17a428687850a3a 0x2f7c43e4b7f8f2e)) (q (w 0x14744d7878716fe 0x17a45fc84330806 0x2dfe607878090fb 0x2d325efc51d17b5) (w 0x1b3409a81330c6a 0x138426f858b10ca 0xea41a58bad08da 0x14741c08aff074a))) (q (q (w 0xfd42b84b4d8a7e 0x1a9c43584810a46 0x125423088f714aa 0x1e3c56c8ab90f1a) (w 0x2f7c3ca853f169a 0x100c43e89af0f0e 0x14343c285e90866 0x2fe422843f58f2e)) (q (w 0x1e4c161833916de 0x15c64d7840387ea 0x22642958983085d 0xea41b185a10af6) (w 0xce41c08b6d074a 0x14343c282c30806 0x1e5c59683f50f26 0x21fa2f4cb6f0e12)))))) (q (q (q (q (q (w 0x3ac5b6845f151e 0x1e4c20182c30672 0x14343c28bf907ea 0x17a43ca85710f0e) (w 0x2a5408080c681d7 0x1cac58f84190122 0x4f409a83050dca 0x22642e887810efe)) (q (w 0x2d9c2d082e705ba 0x1e5c2f4879501d6 0x15c43c38b6f0e12 0x12c45948c2881d7) (w 0x24448b41018672 0x4d4372872b0832 0x13845bf8787027a 0x1e5c1d28341175a))) (q (q (w 0x2b642358b3c8ba3 0x1e542e883810856 0x2dbc2b880eb0202 0xfd43c984030586) (w 0x3ae286878517f2 0xf4c1fac3490819 0xea409489188807 0x1c24338842506ce)) (q (w 0x3ac28687850896 0x168445188990cd6 0x3ae07584350f12 0x160a286c5610afd) (w 0x1aec4be85718ac2 0x144c28c84ff0406 0x17a61f6833e8ba3 0x3aa338c3bd1555)))) (q (q (q (w 0x2b443c3478d9686 0x176449a8423077a 0x1c241f480d30236 0x4d409d833f0e56) (w 0x1e4c3c685170736 0x1e4425284b100ba 0x1e042d187950b4a 0x114202ec0eb0b4e)) (q (w 0x160c1cd813b0ac6 0x80410186bb12fa 0x1e2402e85130a32 0x168c3ca85a50f22) (w 0x3ac3cb85a70f02 0x1aee192858080bb 0x13fc2cb89a10b05 0x144c28c85d10f1b))) (q (q (w 0x16722e8c8f90962 0xcac5a5487d8ab6 0x2c9c28b84b5039e 0x1e3c56788cb09b6) (w 0x24d42128ab706ce 0x1c24069811b0bb2 0x4ec47c84470e56 0x1e542d58781026a)) (q (w 0x3ac3c287890ba2 0x2ada02eca8700ba 0x171415f432b8cca 0x199630a82648ba3) (w 0x1c22344c0950d11 0x1df2338c13b0ce2 0xbf417f877f1716 0x1cac09e86e50f12))))) (q (q (q (q (w 0x1e0409d8709026a 0x1dfe07587970b4e 0x1e4c161833b0201 0x168c3c887950efe) (w 0x40607587970b4a 0x1e4c60886710f0d 0x40447c805d0f12 0x1dfe192857e8ce3)) (q (w 0x19c608086710aa6 0x12c4289878d0a31 0x19c43c085ad0f22 0x19c608080eb11f2) (w 0x19742128999080d 0x2442ec85db126a 0x31643c384190da2 0x4d4372872b01a6))) (q (q (w 0x1e542d58781027a 0x23e422587090ce2 0x174080878901d6 0x40625886ba80bb) (w 0x169c3c887950f02 0x1e5c19f85a50b46 0x3ac21a84310866 0x152c276405d80ba)) (q (w 0x36c21140eb8a9a 0x1b4623488908ce3 0x1c262b4815f0a0d 0x1e3600e80710291) (w 0x1e7a3c7c3570825 0xa4c3d747958766 0x245e168831a90ff 0x119a48cc46909bd)))) (q (q (q (w 0xb9c3d847678ece 0x266616e85909307 0x16da444c88903c5 0xcfa06fc0df01c6) (w 0x1d3a4d7c449088a 0x1c2a543c00d0016 0x260e22484471306 0x3132434c8690d99)) (q (w 0x14da0f8c01903e2 0x7cc28b4a8f80e6 0x2a1e0038a869557 0xea2567c1eb0a2d) (w 0xef449c4b1f83ee 0x1441d5493998a6 0x135c1cc838a9653 0x11a45bd4b2d89be))) (q (q (w 0x22d45184b439762 0x155c29a4b4b8e9e 0x180c0f14b4d8446 0x2dbe06d899696cf) (w 0x2dee036803d0e9d 0x2dfe06984570235 0x18825c5c34b067d 0x14c1d449cf939e)) (q (w 0x265c4fe8a3c97f3 0x29542414bfb85ba 0x2f165e2857a9803 0x2962603c2150a49) (w 0x148a5fec61b17fa 0xbf401149cd939a 0x10343c68412981f 0x9944ff8486989b)))))))) (q (q (q (q (q (q (q (w 0x314e0fd851693ff 0xaba62cc59f0e0d 0x8242434c5b850e 0x180c0f34c5d82da) (w 0x31860d489d698bf 0x28562cf82871429 0x182e143860b04c5 0x532488c9110639)) (q (w 0x92c1164c6380de 0x2442632c53b0a66 0xf4c29d4911850e 0x14cc125853a98cf) (w 0x71c4e14c6987a6 0x31a4116853a98d7 0x65c0c14c6d87a6 0x270a637c48b0926))) (q (q (w 0xa1416781a702d6 0xc6c0f181e50482 0x31c631a8603063a 0x132a4f1c9e3057d) (w 0x1344ca4c7388be 0x31de1a78c6e98eb 0x13524fac9f503c5 0x1322602c4df180a)) (q (w 0x31e60f186918d22 0x31ee0d482d113a9 0x121a63ec3550925 0xd3c19f4c7f8682) (w 0x320e1aa8c6e9903 0x270a642c38109bd 0x148a643c16f02ce 0x8542934c8988c2)))) (q (q (q (w 0xd9c27084da9917 0x14f434e8510991b 0x1a762c0857f092a 0xd1e1978643068d) (w 0x982321c9cb0a4d 0x11c44e14c8f842a 0xb4c3a949c3866a 0x324e1b184129923)) (q (w 0x3256315890b04c1 0xaaa64bc2dd0e3d 0x15fc548824d0652 0xca61698a14849b) (w 0x326600c801b0925 0xfca1eec3e907b9 0x6a42fc43f3842a 0x1ae42c645f98c56))) (q (q (w 0xaec30c89d08d73 0x14141b183aa9937 0x327e252848c993b 0x83610682d70575) (w 0x24462cf80951221 0x4d4099802314fe 0xc0c4714ca191c6 0x20644e289d49947)) (q (w 0x125440e848d08d2 0x15d42bb8c550a9a 0x114c3f288150832 0x167c18e862f10d6) (w 0x329629e857e98ab 0x2a02653c59f0b1e 0x32a624a84a50a22 0xb9c62a8ca7103d))))) (q (q (q (q (w 0xc74316892508a6 0x32a262ac59f050e 0x14dc40e4ca78b3e 0xd0420283b70a3e) (w 0x15dc29e84950922 0x114c2cf84190aea 0x12ac47c44058416 0x101440f85810aeb)) (q (w 0x196404a860b08a6 0xc74317886b0c56 0x167c0998a7f050e 0x101647181350046) (w 0x315402d8c750ec5 0x8c53f84051042 0x4c409a81330e2e 0x5b40b5816514f6))) (q (q (w 0x23ec4718ca102c6 0xc343d1440588a6 0x114c47184050cb3 0x207429f8820880b) (w 0x32a61a588f898ab 0xcfc655c4690d31 0xe5c1a5881d071e 0x29e41d483ab042a)) (q (w 0x98c53d83090252 0x23ec650809502da 0x18ac485813314fe 0x9f42cf8453063a) (w 0x238c09a8023080a 0x101647184530cb2 0x146232cc0950cb1 0xc344714a79953a)))) (q (q (q (w 0x4cc18682ac953b 0x1282650c8e3026a 0x22c04985b90d1a 0x1f943b0881514de) (w 0x15ac13e802b08a6 0xed419b408b8322 0x105c0c884a10d0e 0x11e4650856b0116)) (q (w 0x1c5c20287e5102a 0x173c0998a7f0262 0x167c13e831d0c5e 0x238c09a802308a6) (w 0x68c27381cc8117 0xb7c084409385c6 0x18b42e985bb00fe 0x29ba084c59f063a))) (q (q (w 0x20420b83e707fa 0x15ec29e81090c82 0x1f943b08815076a 0x173c0998a7f0056) (w 0x307c40c80930c5e 0x18b447d8405008e 0x4d4011859f063a 0x114c47181310e2e)) (q (w 0x154c22187728103 0x1264040881e8127 0x9f40458a7b092e 0x4d453c8a8108a6) (w 0x241a040c1dd11c6 0x2062045c3ff07f2 0x120460f810988c2 0x64647d88e3008e)))))) (q (q (q (q (q (w 0x206427188f911dd 0xeac1d4834b070a 0x73647d88e3008e 0x23bc0498a3b103d) (w 0x2064235881d09c6 0x73453d8c1f0322 0x20428883b50116 0x1d8440a8a791502)) (q (w 0x11c01581dd0fca 0x4c438b88fb080a 0x18ac42a813314fe 0x263c31785cf10d6) (w 0x167c13e831d0c62 0x238c09a802308a6 0x644049881c8103 0x1394271808b11de))) (q (q (w 0xeac1b18b2e8117 0x101402384790752 0x24e04088fb11c6 0x2a020c8c59f1475) (w 0x7362528ca7039a 0x24c53d8191103e 0x21ac4c78081092a 0x9f418e862f0c62)) (q (w 0x4cc53f84050b3e 0x238c09a802308a6 0x167c04585108103 0x114c3f28761102a) (w 0x12c4590408b8056 0x11ac0458a810127 0x73453d8c1f1032 0x173c4c78191103e)))) (q (q (q (w 0x18bc318885510d6 0xc2cf831d0c56 0x1c5c47d8405008e 0x114c0998a7f0262) (w 0x125447181350046 0x7361b183608117 0x166c2b081db0015 0xcfc22884b70b2e)) (q (w 0xe9c1bc803f0066 0x238c023857f07da 0x81c00181cd11f6 0x23ec02380030126) (w 0xce47181350262 0xde419f83ed0afd 0x207c01984ab0752 0x11c0ee808b0526))) (q (q (w 0x4cc53f88fb080a 0x238c09a802308a6 0x2042c040338102 0x945c340818066) (w 0x9c0638a6f00fa 0x1d8440a84790cb2 0x106401584530fca 0x13140d189c28117)) (q (w 0x1f4012887b0992 0xd9c32c80c700fe 0x126c40c8a810752 0x22c53d8c1f092e) (w 0x1014023802b0ec2 0xcc098871711f6 0x173c31589930832 0xc74317886b0322))))) (q (q (q (q (w 0x20440f82930b3e 0x29fc09a802308a6 0x238a012c8e30266 0x960128a7d061e) (w 0x106418e886d1411 0x412019c59f0526 0x149203fc0d700fa 0x12c4289408188c2)) (q (w 0x13ec179859c8117 0x2a4445f82450e52 0x14d429980770afe 0xe6426f40938aa6) (w 0xecc3db40c789ae 0x81e4b2805c81af 0x1c7a19bc08f0c65 0xe9e3e1874101a2))) (q (q (w 0x31ba1f3c4f709ad 0xfe61c5800306ba 0xfe41c28b1d0299 0xcfc61183cf060e) (w 0x137c06383e714b2 0x91439488bf036a 0x14cc03b8a910afe 0x10ac3b943f98a6a)) (q (w 0x16b442243fd8a66 0x324c06482aa87ff 0xfe419d83fd05fa 0x1ca445f81b509be) (w 0x15ec548857f048a 0xfe629a853300ee 0x16821fec10b08a1 0x105e1698405945a)))) (q (q (q (w 0x126600580070c79 0x166e00580070ea5 0x166a2e7c3b30f85 0xecc39a459b801a) (w 0x1c00586288cb3 0x268c51e4687801a 0x15ca436c2e70ea7 0x19643a046b98d72)) (q (w 0x23be00688f290f7 0x23ba483c3b30f99 0x22ea477c0070016 0x23ca4b2c5350db6) (w 0xd72022c0450096 0x11a424949a3977e 0x1f541a187ce945b 0x29be234848c9477))) (q (q (w 0x210a2b2c3ed0ac9 0x29ee4008a798766 0x135a53ec4ff18a5 0x1f0a540c1b309f6) (w 0x19dc0b04b1d81ae 0x2a4c1c641618b76 0xd04324438d885e 0xa9400346498842)) (q (w 0xf3419f4b218542 0x2cbe2bc851a879b 0x1672519ca330ffd 0x11843d34b878aa6) (w 0x328601c8a529847 0xdbe1b78369077d 0x140a1dfc3b30ddd 0x6e459645038736))))))) (q (q (q (q (q (q (w 0x2cb629e8b608373 0x1c7a5b0c3b31071 0xecc3fa4ca78766 0xcec2284cad9036) (w 0x138c39f4caf8672 0x140e281859c9963 0x32ce2088afb0171 0x1a1a64acc95062d)) (q (w 0x6cc1f34cb583a6 0xbfc4f38730996f 0x125c28849e78b4a 0x312e25a8c4a9973) (w 0x2d42296c52d08d9 0xbc42ce4b518956 0x250c28c4cbb8ac2 0x165c0cc8582997b))) (q (q (w 0x32fe25985130a32 0x1462660c4b317d5 0xbf43984cc383fa 0x2fae5f58580998b) (w 0x41a663c5610af5 0x13cc2ce4cc98ba6 0x1a1c4a18cc69997 0x180c3304cbf997e)) (q (w 0xdb42124cc783c2 0x27364e68480999b 0xf7c5d0800506bd 0xfe45858534999f) (w 0x2c3c1fc4cd1899a 0x222418b4b0f88d2 0x334e0d484c69113 0x335629a846914b1)))) (q (q (q (w 0xbfc39882d313cd 0x154c3a383050e5e 0x279e3a08cd50a7a 0x5d411680091809) (w 0x2bd43438cd582f2 0x11a4299853b0aae 0x3366586868699af 0x336e1bb839b1761)) (q (w 0x1a1c2548cd50919 0x137c5a181d315ea 0xcfa66ac4691762 0xd2c66d8cdd8d32) (w 0x10441ae4cdb88d2 0x6fc0ba8bbf19bf 0xfc66d84690d0e 0x2b841b18cde99c3))) (q (q (w 0x1bc670815b0366 0x1403b82250452 0x2f0a66fccdb08d2 0x3372670ccdb09a2) (w 0xd4c6708ce386f6 0xfc2348cdf0c52 0x2f0c2348ce299bf 0x336c66f88b506a6)) (q (w 0xf6a66fc03f09a2 0x18a2670c35d000a 0x3382671c35b07ae 0x18a2672c33f06f6) (w 0xce41a9862307b2 0x14ec36d8ce319ca 0x11a4268803f19be 0xe1c3144cdf99b6))))) (q (q (q (q (w 0x2f4e5e98ce787b2 0xd9c1d088db03c9 0x13ec34381750e56 0x14cc29d8b3d0496) (w 0x2efc482816317a6 0xd0419d834f06a6 0x31c26b8cdb0e6a 0x31c66e846919be)) (q (w 0x335246dc46919be 0xf2c5d985330aba 0x3356234833d0db6 0x336c001835d1602) (w 0x2cf266fc8db1762 0xd6c6718cd517c6 0x2f8e46d8bb108d2 0xcfc67084f91679))) (q (q (w 0x337c5f18cab08d2 0x32ae46d8bb119b6 0x14cc2ae855902f5 0x1d020bdc33d079e) (w 0xcfc5db8cd58766 0x336c39a835d02f6 0x236c26f8bb103a6 0x2f8a0bdccab08d2)) (q (w 0x32ac0bd8a530076 0x5ee23488db09be 0x2f8e1d985190e81 0x156c3a385a3167d) (w 0x1a1c57082210a6a 0x79c47e8be30326 0x1d1439a81bb0e56 0x137c0cf8bb103a6)))) (q (q (q (w 0x336c482836311b6 0x5ec5df8163069e 0x165c59e4cab88d2 0x23266fc3d90a66) (w 0x32c36f8ce18832 0x14ec1db878d00d6 0x5d43968c050456 0x1a1c2d4819502f2)) (q (w 0x74c279855b0e82 0x14f423484df1762 0x5f41828c0482eb 0x1b7c20c808d0e5a) (w 0xedc3c6806b0196 0x1d1c59e88bb0b46 0x337c3b9853d02ea 0x1cdc4828cab0c52))) (q (q (w 0xcec1a78353177e 0x1d1446d8bb102f6 0x3362046ccdb08d2 0x2f4c5d884df03a6) (w 0x336c234833906a6 0x5d604685570aaa 0x31c5d884ad1969 0x5d419f8ce5162e)) (q (w 0x155466d846919c6 0x335a0bac08d0aae 0x1a1c256848d0042 0x2342348bb103a6) (w 0x84114862882f7 0x5ea0cac48d15c2 0x155419f80c7072e 0x5ee234808d0aae)))))) (q (q (q (q (q (w 0x21e427086c50b15 0x6cc3a084d70b4a 0x11a40ad8195196e 0x12ac1a7890519b2) (w 0x155c0ba853b02f6 0x23466d84690a7a 0x8841fc41758e8e 0x656234817b8a6a)) (q (w 0x14d403b8b0b0459 0xfe21a9c4690a66 0x14d40ca8353044e 0x5d6046846902ea) (w 0x1a1c27d88c11261 0x24c29a82211622 0x137a0cac4690aa6 0x5d40db84d719a2))) (q (q (w 0xd4e234808d032a 0x12ac5df826b0b01 0x31c1a98555067e 0x8845888687036e) (w 0x11a4046819502ea 0x22ee183878a86a7 0x2bd4063833f0956 0x11a42aa8557045a)) (q (w 0x6540ba80090006 0xd4c1fc8353011a 0x2f8a1a9c08d08d2 0x1cd40e986870326) (w 0xcfc1a78bd291b7 0xc66d84df018e 0x14ec046819502ea 0x2bd623483530db6)))) (q (q (q (w 0xfc5d88cdb11b5 0x6dc34384ad091a 0x155c0ca817515ea 0x11a404683530a6a) (w 0x13d4253833e811b 0x12f419c8b4282eb 0x155c1a9c55b02ea 0x1a1c11085350db6)) (q (w 0x6ec0db8bb118de 0x124c0cb8003007e 0x6de046887308d2 0x6fc03b817f0c51) (w 0x155c5a685330a6a 0x18a40bf81be8377 0x14cc29a80770446 0x88c2ae83528447))) (q (q (w 0x74c26886870376 0x21cc2348493032e 0x172a1a9c1b7011a 0xc140df46058c0a) (w 0x317c35f48db82fa 0xbf439882890ae6 0x21cc24a872b037e 0x168c29e819f02c6)) (q (w 0x236c39687450e8e 0x57c0dd82230ab6 0x11a40468493036e 0x2c4609e873095eb) (w 0x199c43585730512 0x238c67086df0842 0x339c1eb87390e6e 0x1cb457a817f0c52))))) (q (q (q (q (w 0x1d1c1db85a311b6 0x14f42ae855b167a 0x57c0dd82230e8a 0x21cc24a84690926) (w 0x2ec41b381b7011a 0x279c63741bb86a6 0x15a400284ab094a 0x6cc1f5852f07b6)) (q (w 0x21cc0cb81bb0d0e 0x88e234808d0926 0x1dc2aec6c10c51 0xdec62682228d83) (w 0x1b6c2b484ab067e 0x2ec40db86c10a6a 0x1a1c2c281b506a6 0x11a424981970376))) (q (q (w 0x31ba111c08d10e6 0x124c2ae80050452 0x1d042d48a9e8abb 0xedc1a98bb106ce) (w 0x154c1eb88e30e8a 0x1ce429a82230e8e 0x6cc2ae853b07b2 0x6ec34381b5036e)) (q (w 0x21cc2348493032e 0x2c4436f46c1811a 0x21ac2b9828f0512 0x60439681e10bfa) (w 0x1d0436085a90c52 0x1d1c2a987450a2e 0x14d429d853d0446 0x6cc0da872b0aba)))) (w 0xd4c0dd8687039e 0x58c24a819f036e 0x21cc2348493032e 0x1b7811a)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,1053922586415644778),(15,69521130735134064464044180),(17,12885680192),(18,119861129502807),(25,36574175471426185154011161),(30,13892804747),(34,7084337941660231131200),(46,11677712430),(51,130869245464505973024653331),(52,116560246309013),(63,10478160494420411228179),(64,13651113095330943262770),(69,136905372827849),(70,8966176092742223118366),(73,9335174031210683580598),(83,118211594150041),(85,118210788794503),(99,129207784546474),(107,113262180835386),(111,122407096840658888262115334),(117,2535600817311215543855833111920674),(118,8966104026352293486731),(125,981886983952629915),(126,1135024764445753439),(128,136905372541121),(132,8634058074443668545626),(139,28413003779752412666126362),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(169,14905419600110310195234),(170,92918531571846),(171,95117554827398),(172,99515601338502),(176,282281160255261575416230772770),(185,10847144907794660253702),(186,8892398125847945208020),(189,9187577560622870315189),(193,819750800968704134),(194,1035923583082487942),(195,2066283060076317294614),(198,891425031574052344718624047174),(200,113643491624267574021652505),(202,76473745663677920227606558),(214,11584825526706189361181),(215,2028384577127457100133599765872650),(216,10994736874783114616842),(219,8966176092740344070174),(220,71032730812578761746538634),(223,837765199746654346),(224,1053937981860438154),(225,1053944578930204810),(230,1049465171377447046),(236,129206173802669),(248,100067437764751),(259,113261375897646),(260,24092467238),(262,11585118260682304167978),(269,14757656497436332810258),(270,8486488679886425268424),(271,11289920815357093109778),(278,837769598330101906),(279,1089973376620331187),(280,1089971177462849682),(281,1089973376486105234),(282,1089973376620322962),(286,1288081176313192473),(294,1121530460318908568),(296,16645005501),(330,2434136757675242939008448914014232),(342,1116998273120780440),(343,3800457156886654279727),(353,133604085973038),(355,576512435457507354),(374,851266649557827642),(378,12952387614),(399,76171477306278366437540040),(404,309513724207903388367862308886),(405,32342234072448186699718682),(411,38689094508318756782202905),(419,30226318708691662163992582),(439,247615514129579598823825883142),(441,12175328519691929477130),(446,1117025214578606280),(447,127008023134415),(454,8634062630277010899082),(467,8855274911783164182555),(470,1058466322848465038),(479,113259899133976),(482,12470404365078758055954),(483,282280555275775397087943344146),(486,968389932053233811),(494,133055269986450),(499,1085496717980573866),(505,309521584070567438007828676663),(506,118211594543305),(508,9187577560622870315190),(509,1360145915297783846),(510,1135026967093543067),(511,1135039056150757441),(513,1094495120404373705),(514,4722789854223926706218),(519,113643749955257344492765209),(523,38690238337060664039063594),(541,14698479773),(543,1135039063265132746),(550,16980181149),(551,1558361483170791515),(561,194620672491619),(562,194621209395299),(563,1441220604597854264),(565,15705358563),(566,16242229475),(567,16242262243),(583,1044962122311188519),(588,8929034874177625145458),(590,13577380165530571079721),(591,1621357445551800360),(592,1621361843598311464),(593,1621361844068098088),(605,11585118278274758623261),(622,1062978719843696715),(630,2535581007852255610587576606720034),(632,13429788193594314162220),(641,9335151511563211866284),(642,1135039612953886924),(646,139104932528309),(650,1139547611097555113),(662,134705611301043),(679,63140926257734053179022700758591701058),(680,13724936103172250435636),(690,136355885498548),(694,2596457948433337590067419230625852),(696,1139547610493157557),(698,139104932929767),(717,837768498281513018),(720,28992077918),(727,14351864145614343323654),(728,120410415939723),(729,14647012050793696149510),(730,127242468005662085500534803),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,21139677226),(735,3449143),(736,3023169),(737,19260629030),(738,3547451),(739,1950089428668399638),(740,3318025),(741,14315123789751604543522),(742,14647165183078376472610),(743,131953878229050),(744,1950091627960025114),(745,3416349),(746,3547421),(747,986403780672577675),(751,576512431430516758),(752,4722789871266356781078),(753,14794739135668052885538),(754,11548112178695171801122),(755,3187043),(756,16443343048),(757,316947410474823938545774420047),(758,139104933011640),(760,1787984033285242946),(763,3318099),(764,176478797389871),(767,70375052795942),(769,3547439),(770,11326751249810657181730),(771,136905574113481),(772,10551947485560401289245),(773,3505174138220519301142),(774,2974007),(775,1364621477110136854),(778,3547447),(779,963869287847886934),(780,3383611),(781,1135044011537268948),(785,8707921672962785788108),(788,711649014735487006),(793,4722789856972504293398),(794,3547457),(795,1824012830304206914),(796,1855553423341527065),(797,1035908187906162790),(798,1089951383434608754),(799,1080944184179867760),(800,1837523629186318402),(801,1878064824006098994),(804,7342227529734657007690),(805,3514703),(807,3187027),(809,702641815480746012),(811,1116972981198831736),(812,113260301787166),(814,3449175),(815,3514711),(817,2170475350252355934763081817276495),(818,1950089428668301334),(821,3514715),(823,1288077325875011610),(824,12765570287405265018909),(825,409868251980619798),(828,16175169641),(830,4722789854223926706202),(831,1121530463943016629),(835,810742502202261534),(836,284753715308032908034016755737),(839,1634877041063854184),(840,1364650067902414890),(841,2974043),(842,13318999609771288756258),(844,16309305557),(846,75262421249359270604800060),(847,202868485791800),(848,1085497268340605101),(849,13893189791),(850,3039535),(851,3449203),(856,12766115255396575436826),(858,129758144512205),(860,316950433453554850310979551288),(861,16712007873),(862,1878071421747232828),(865,14161633480),(867,4722929494952654913596),(868,837771247530205330),(871,576522881959002206),(872,74962367014719950362837190),(873,129758144356491),(874,4722789853673566847002),(875,12765628835850292445263),(876,136905506611381),(877,133605831123122),(881,684627416971264024),(899,1914100217960824936),(900,76171477324296063951732940),(916,810746350761476242),(932,3468379729814993911839),(933,129206509478086),(935,819735405792378934),(937,38690238422652147106021432),(939,468430992672415782),(941,927821796849270862),(943,1747451636638908482),(945,981864992377716826),(947,4722929484504475590712),(949,3468343710914586075162),(951,11806492703664504242205),(953,9003105606939157643476),(955,16174915760),(957,1135006073687965820),(959,16712106177),(965,9187523510829667762350),(966,116009685147786),(967,118211392749703),(970,113261912399926),(1062,133605361377478),(1063,196819561537603),(1064,196819561537571),(1065,14430126151),(1066,3383655),(1067,3383583),(1068,2629919),(1069,20871241766),(1070,2941231),(1071,113813010866315),(1072,11437373169657520209951),(1073,1288079525166702614),(1074,783720354011013254),(1075,7637861869309471735942),(1076,209465555558456),(1077,3449209),(1078,38690238422652147105988637),(1079,4722911482203211309112),(1080,14430101639),(1081,1094503917638443206),(1082,3383599),(1083,1666447868389384242),(1084,27717009502),(1085,131955221053470),(1086,1139544312226742453),(1087,9150404751430072582169),(1088,230906032300088),(1089,3481959),(1090,1914086473058533414),(1091,4722911475605470642232),(1092,4722659249834531610666),(1093,968389932254576791),(1094,13893189703),(1095,127008023109834),(1096,9150666051479267770566),(1097,175928236318776),(1098,113813078196363),(1099,70375052664858),(1100,3547423),(1101,1360143716006092842),(1102,9039999100585275711690),(1103,4722875449008145686566),(1104,113812742398087),(1105,28723642462),(1106,2482463),(1107,8855139778499468304443),(1108,13892698183),(1109,792347517355773034457530327096),(1110,166033168457775),(1111,1288081176581857311),(1112,166033436925999),(1113,11142671185719375781918),(1114,1094477525801844870),(1115,11437526296992653131814),(1116,11806492736650255753272),(1117,9187523510829667803318),(1118,3023207),(1119,837771247731761298),(1120,139104596893867),(1121,2629947),(1122,38688024574646132826062890),(1123,37783101309055211026210863),(1124,105561438502976),(1125,139104396075240),(1126,1139547611231568050),(1127,176477924745238),(1128,4722789856972772728854),(1129,963850593868234838),(1130,55011991514685236757053486),(1131,3121523),(1132,3481935),(1133,8523220015355098620042),(1134,576512433712496696),(1135,3121473),(1136,209465555558460),(1137,119861130018911),(1138,3383643),(1139,2842939),(1140,3416379),(1141,2580767),(1142,3121499),(1143,864790096045736000),(1144,1134987379708313724),(1145,864771402066083904),(1146,37783396497488939069972505),(1147,28186771550),(1148,2072776),(1149,119861130412127),(1150,3481903),(1151,28521652262),(1152,21542330406),(1153,28521652266),(1154,117661569892447),(1155,113262583488576),(1156,105563787100214),(1157,3383607),(1158,4464634531777360658488),(1159,2629943),(1160,3505273222910215241753),(1161,1292563883072208918),(1162,2810143),(1163,1441222253865295901),(1164,1094503917571096746),(1165,1292563883072307222),(1166,1562782060006162458),(1167,29058523174),(1168,9150548936445525671993),(1169,16980336840),(1170,3416445),(1171,3514655),(1172,120410952876179),(1173,7084265876919165763648),(1174,1062978718233223343),(1175,1139547611231699122),(1176,1094504467595583658),(1177,576496490458243110),(1178,3416411),(1179,28413114460223453268590614),(1180,34760085711682396609888282),(1181,1134993976173994014),(1182,170976138706966),(1183,136352327803005),(1184,1116998271308406814),(1185,139104932995305),(1186,139104932995256),(1187,9298280537558256320614),(1188,127008023109774),(1189,238046348001302),(1190,1117010363989803073),(1191,139104933011688),(1192,136352327802993),(1193,2744607),(1194,9187528005075795230806),(1195,139104395829424),(1196,968375085223280787),(1197,113812742463627),(1198,252231818856939542),(1199,1135039057694302232),(1200,963865988372881454),(1201,932353986195079302),(1202,9298276039463032791218),(1203,8486484121853924925523),(1204,1134992872366907451),(1205,70375052943420),(1206,576529478088925213),(1207,8486340029205837258813),(1208,8929061886975671803965),(1209,120410953343177),(1210,1117012564959494239),(1211,13208413754460270542886),(1212,1117005967889727583),(1213,1117010365936238687),(1214,810743601982406702),(1215,8633787858466026315806),(1216,8929278060856559296542),(1217,923337983531655222),(1218,423364206046470166),(1219,16174620839),(1220,8486340030308973068315),(1221,35063091961365645899743306),(1222,70375052664854),(1223,3481969),(1224,132506654941382),(1225,3383659),(1226,127007485706375),(1227,94905289007684416478355482),(1228,14020102025498287628317),(1229,3039547),(1230,3383667),(1231,16174678125),(1232,864792845160399020),(1233,69823804974949734867583110),(1234,4722929496599103504440),(1235,8486484158686758821927),(1236,3121515),(1237,37782916841616125547069500),(1238,3468240117676453912601),(1239,1638557),(1240,113809588076679),(1241,38690238458685894813351992),(1242,118211393183894),(1243,1855553419583389752),(1244,4722659249834732961818),(1245,8671005662968670707912),(1246,34760565381055563587575855),(1247,3800277004654618165270),(1248,16616688732438838669006218255830958086),(1249,245127845437653925773738852358),(1250,2170465435547780508135207559380998),(1251,13873000952519625441336),(1252,9298275992726473170974),(1253,3416435),(1254,35063091988392191936053318),(1255,173175161962518),(1256,226507985788988),(1257,1441222257891876893),(1258,576496490458243114),(1259,4612113896130075811882),(1260,132506721984687),(1261,14020628948305098670140),(1262,13651153631026661179442),(1263,3505174138770610765846),(1264,8634112159971199967296),(1265,1364623676401860634),(1266,1441222257891876923),(1268,1116976274834137143),(1269,38688024574646132825997338),(1270,37782437037097581654917146),(1271,9150422825756194070571),(1272,1950129011758170168),(1273,11437445227251558113302),(1274,4243016879570935955482),(1275,1711498159119638588),(1276,8043483046404751335483),(1277,13208332681418425950255),(1278,3121467),(1279,31133455732197912253612054),(1280,129207784136843),(1281,14020592919508079771708),(1282,129207784038539),(1283,1441222257623441463),(1284,113643491664804369251631160),(1285,1139543212648317098),(1286,1666466560019808306),(1287,7084261359569871495198),(1288,13651108582383788974135),(1289,118211393175753),(1290,28714386562823242708623382),(1291,2066283061724846440470),(1292,4464359791307088150553),(1293,968389381894381715),(1294,3481963),(1295,2974011),(1296,31133455732197912253710374),(1297,11585073225236054728730),(1298,13355929156954310008879),(1299,3416427),(1300,139104060145781),(1301,127007486189710),(1302,1094503917571063974),(1303,132506990731465),(1304,1094498968963268755),(1305,9298248997517256466510),(1306,247615514018881117781284241414),(1307,1058466323049865370),(1308,136904701452405),(1309,8486466149785069477952),(1310,14020102025498623565884),(1311,7084252354570109820987),(1312,7084382990303170535576),(1313,31435871654542306642804758),(1314,118211393167510),(1315,9150449786876590481433),(1316,16711065705),(1317,1035946125621297352),(1318,118211393192086),(1319,7084382990303103352984),(1320,131954280882240),(1321,1094495120404332698),(1322,3449191),(1323,14698578120),(1324,1121530463741853896),(1325,968390482010407111),(1326,1117012568180719711),(1327,133605092679827),(1328,113813010899103),(1329,1794248),(1330,981897980679020598),(1331,981897978665754648),(1332,134156726853683),(1333,131956025802831),(1334,136905573728361),(1335,1094503917638443174),(1336,270248416389709850),(1337,963883581632667694),(1338,1080981572138434655),(1339,136905372827879),(1340,136355548954703),(1341,136355549659256),(1342,139104395583661),(1343,981902376712265752),(1344,1139539913509036205),(1345,133605361377430),(1346,10551960978765486702617),(1347,819754099772031030),(1348,8634116677871190270156),(1349,133605831172309),(1350,129207314800838),(1351,1099011913835307155),(1352,16712106153),(1353,120410617782426),(1354,1288077324264357913),(1355,1094498968359362743),(1356,2842911),(1357,38690238458685344117882936),(1358,119861130223711),(1360,68725785501725),(1361,1099011915513651410),(1362,1053962173465329862),(1363,1441220604597829661),(1364,138554371817644),(1365,132506990272655),(1366,1085497268072095913),(1367,13356005721448725102666),(1368,136905372786864),(1369,12802463775551140388886),(1370,238048294182938),(1371,104576031423285595509874717),(1372,138554640253160),(1373,15200693644017011621991),(1374,316950433268988321034756653082),(1375,32342381659918175750930474),(1376,32342381659918175750971434),(1377,10551960980964509982742),(1378,1040449725517127830),(1379,932353986195153054),(1380,1139539913509396685),(1381,1139539913509298381),(1382,133604756594739),(1383,132506990272683),(1384,1035946125889749192),(1385,1035945575932575944),(1386,23287824478),(1387,127008022716551),(1388,1135039612953878729),(1389,1085494518957400233),(1390,1950127362490695709),(1391,27918336094),(1392,8560329705972183711912),(1393,25569525854),(1394,576529479565672542),(1395,15200693646216236204092),(1396,4722789852024635015190),(1397,1441222253865263129),(1398,136905573802167),(1399,12322906978081263181894),(1400,1445725857519599676),(1401,38690090763120168722120729),(1403,16712106041),(1404,4722929492203003142173),(1405,14430126215),(1406,136905573720217),(1407,13893189767),(1408,15906537672),(1409,9335169526511208865992),(1410,1094505016009056456),(1411,13208413754460270772294),(1412,129207784259659),(1413,136905573720243),(1414,136904701657257),(1415,9187577560622870356153),(1417,119861130453138),(1418,1661898639633449068),(1420,1040455772629557383),(1421,136905574195431),(1422,131955221282874),(1423,113813010899115),(1424,1121502422503882887),(1425,20106703344301110340738612848971055138),(1426,517282369436115811950656172812113717723170),(1427,626470808782878213465056051401),(1428,113812742463647),(1429,11584965138294637936671),(1430,133602609111123),(1431,9187582063123052830896),(1432,1058472370632253645),(1433,8671005660219757420744),(1434,1012672734756945604285477224482),(1435,63145348290971402350547985950191345693),(1436,1711502557166149692),(1437,12765570287404728147999),(1438,9298276039463033012434),(1439,28455207006),(1440,1121529911972372658),(1441,76171292834334579537576138),(1442,316950432973840415854866948125),(1443,1121529914053157077),(1444,1292603470189002812),(1445,601707171482019217629267410998),(1446,1121529913046163637),(1447,576529479028449340),(1448,1121523315976511662),(1449,136905573720215),(1450,70375052943416),(1451,1085496717980852429),(1452,76171477315273469722001586),(1453,133604757094499),(1454,72846488071511477347426360),(1455,16175169729),(1456,131957099675727),(1457,134156726722611),(1458,127006881423399),(1459,29058523178),(1460,1135044011470176487),(1461,16175136961),(1462,76171182131347190535807180),(1463,94905289007702009469853725),(1464,1292603466162077752),(1465,132506923172013),(1466,576529479565320221),(1467,4722929499351238058013),(1468,1121528814004502732),(1469,7637771786870221488182),(1470,14429634643),(1471,157236269932573),(1472,14430027799),(1473,1666466567536140370),(1474,13318846477486608433158),(1475,1139547611231781052),(1476,132506655056073),(1477,1040448076048335047),(1478,13208337187768711700559),(1479,12765570287405264789533),(1480,968389378673074311),(1481,1121523315976560841),(1482,4722848419712927940687),(1483,1139544862318100653),(1484,13466573562360965169186),(1485,14020102025498824941675),(1486,14429085767),(1487,12766115224610048393287),(1488,1089990971021230278),(1489,1085494518957547718),(1490,8966203116541158547657),(1491,16174129257),(1492,1666456664482406450),(1493,1121523315976626377),(1494,132506990485703),(1495,76171477315286115515269330),(1496,1094504467595583690),(1497,1139544311555875029),(1498,1139544311555596466),(1499,1085496717980950733),(1500,14429634631),(1501,127008023134409),(1502,114852675792889122835538027),(1503,127008761258150),(1504,1288081176313389087),(1505,8966180598543021719758),(1506,138555177189608),(1507,968390481809039495),(1508,9335137998014275797193),(1509,1396214294534086678),(1510,5132051339918259620950751416254652),(1511,11806479223652350386217),(1512,576529478088925243),(1514,9187573052624927908041),(1515,1089998118048161993),(1516,1135044011537342695),(1517,1135044011537342665),(1518,132506923630797),(1519,1135044011469906035),(1520,9298280542511964815540),(1522,136904768495769),(1523,1139547610493149365),(1524,9187573052624995147950),(1525,136905372795049),(1526,136904768422005),(1527,1044962122311327951),(1528,1058462474557808840),(1529,136904768413865),(1530,139104396075113),(1531,864788446912536744),(1532,7637861869308599156870),(1533,316950433158366385793120051226),(1534,76171514204273412018962632),(1535,129758144053347),(1536,1896072624640639014),(1537,16980451527),(1538,8670987639222433071242),(1539,13651113095330338922551),(1540,1139547611030405333),(1541,1139544861915447469),(1542,9298240006267967594703),(1543,12550135872),(1544,1089990971021189321),(1545,1058470171139195019),(1546,129207784562827),(1547,127007486197961),(1548,14020102025499160502332),(1549,13208413748962376736809),(1550,128106997825737),(1551,129206508961931),(1552,1121529913046376658),(1553,8486321992267675230262),(1554,1094495119531794579),(1555,9298280541963685560521),(1556,9298280541963685626060),(1557,133605092409491),(1558,9187573055923731357870),(1559,837771247731761303),(1560,10551947485560669921311),(1561,76171219020334487643455687),(1562,8634058129426230116553),(1563,1053962174002225353),(1564,133604757094517),(1565,134156727894067),(1566,1135039612953657449),(1567,316947409072718248962184110102),(1568,1044962121035997319),(1569,127008023109779),(1570,1044962120431968425),(1571,136904701452486),(1572,136904701190297),(1573,1085494518957547689),(1574,118210788909194),(1575,75262716658506217787998361),(1576,113812943519879),(1577,132506990272685),(1578,9298249004114326233178),(1579,1094492920844198035),(1580,1914091971288039519),(1581,3800457156886587105305),(1582,463924642386993199),(1583,238047421874214),(1584,4612167955818681425967),(1585,98416425255046),(1586,8966135548799832473746),(1587,1094498968963571890),(1588,1094498968963571893),(1589,16616688737389691836617105506075492358),(1590,73450582456316567458594962),(1591,8523413684433464967302),(1592,71947061667895796566174990947026485266),(1593,1630427866859126826),(1594,127007485845639),(1595,69823804979450584575099014),(1596,486447588594540586),(1597,4722848403767861567517),(1598,1040455773166624934),(1599,1612398074918617126),(1600,1040449725651321031),(1601,69823804979453883109982342),(1602,1058470171944542378),(1603,17115838850114959986196219847254360074),(1604,13651113095330943262802),(1605,13651113095329265180727),(1606,129204025663563),(1607,11437499272096421175334),(1608,56220437682920204058239037),(1609,128107534688406),(1610,38688024574644483491512358),(1611,8855139785649448001595),(1612,127008760782983),(1613,4722659249834732961834),(1614,76171219020321291960393870),(1615,1121528813870399654),(1616,8966104026349072146571),(1617,119861130305631),(1618,16711614581),(1619,131951864963100),(1620,139103724757191),(1622,131956026753114),(1623,138553096478876),(1624,8633787863964255625246),(1625,7933045807683017572498),(1628,13577380165530571079783),(1629,1139547610761617589),(1630,139104932995248),(1631,9335174030106943537182),(1632,136905372410025),(1633,132506721837225),(1634,102814940921886),(1635,188569398624294),(1636,229252201160730),(1637,1139544862318485692),(1638,12765628835850292420634),(1639,599232500292500700848365093064),(1641,13355929156955920621615),(1642,131951999180830),(1646,133605831049416),(1648,316949224343168704206558650393),(1651,601709891565221448482181660702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa3c13087070c21 0x31bc00e80cb0dbe 0x16a4249816303ba 0x115436741bb8e5a) (w 0x339c1c287390e6a 0x6ec395817f0c52 0x82c11082450492 0x16a42ad85330a6a)) (q (w 0x13ec3a287410d0e 0x65c24a819509e6 0x137c04688730926 0x11a40db84d709c2) (w 0x5f4183822c82ff 0x125444f419582be 0x234249816310e6 0x11a40db84d709c2))) (q (q (w 0x15a429a81950e56 0x124c0cb84bd0676 0x1d042d2808d10e6 0x31c283815f0e8e) (w 0x11a40db84d702fe 0x5fc2558cdc82ff 0x6dc063808d10e6 0x1a640ba417f88d2)) (q (w 0x234439817f032b 0x5fe23481b709ae 0x5d434382250db5 0x21cc249819707ce) (w 0x11a40db84d7011a 0x155436841bb82fe 0x12ac19f42238676 0x13ec1118b3d0493)))) (q (q (q (w 0x1dc11285330d0e 0x2344398493032e 0x11a40db80c709ae 0x15a20bfc1bb02fe) (w 0x141a111c68709f6 0x12ac111815f0ab6 0x5fc29a86db067e 0x6dc26b80c70376)) (q (w 0x2344398493032e 0x9e4209408d88d2 0x11844428b3e82ff 0x6ee1de8936836f) (w 0x92c29780770465 0xd4e46b858c8447 0x1576206836315a1 0x1a1a360c0ad0e6d))) (q (q (w 0x1a1a367c2030402 0x1d0a368c2a50542 0xce464e4707811a 0x227e2598518910b) (w 0x2c84005800d001d 0x160249bc2a50542 0x1cba4f3c40d06c6 0x136a54fc305061a)) (q (w 0xd2c5464af5833e 0xc0457f8bf89623 0xfc40124b178606 0x27962d389e4804b) (w 0x1ca2590c4571675 0x168c60c4729801a 0x28f62d28a3c9677 0x2e3a55bc455156d))))) (q (q (q (q (w 0x117408d4b8f88ae 0x2f8e22b88ae97a7 0x270a5e0c45b1781 0x16a465c49c3828e) (w 0xf1e19983c69833 0x2fea2f5c4550bd5 0x168c54d4bfb8b4a 0x2b0622a8ac09537)) (q (w 0x2dda10ec3390439 0x169c4d24b778b46 0x13b623a84ec934b 0x321a075c47501d5) (w 0x11cc5914c878282 0x236e46d827a9647 0x198a436c5ad10d9 0x16ac5ae466388b2))) (q (q (w 0x1a762d2869c96bb 0x15e02b800300b1 0x2baa02cc5a91779 0x11545ca4aeb8b5a) (w 0x2c9e19c8b26972b 0x2f4249cc4531271 0x169c20b4bbd8b4e 0x6ee22981ba882f)) (q (w 0x14d2229c2d112d5 0x2e425e8c6db0ad2 0x1407b4b91802e 0xb9c4d24c9d8006) (w 0x120a65ac7c91957 0xe041d44cb788c2 0x2d161b68b449973 0x12f2668c3430909)))) (q (q (q (w 0x1fe266bc48d177e 0x125c4254cd98766 0xfc0df4cdb906e 0x6fa66ec4d709aa) (w 0x24c45d8803f039e 0x128634a84a099bf 0x18a2026c04d18a1 0x144234ac04f0092)) (q (w 0xb7459d4b15962a 0x135c063850699c7 0x20cc24b884699cb 0x2c006865699cf) (w 0x268c2494ce9800e 0x3ae07585909347 0x33ae407853f1025 0x2bfa676c36d0995))) (q (q (w 0x13fc28b4cef8702 0x2e3c476858e99e3 0x1b0636086de91db 0x132a679c4f30a2d) (w 0xef429146938d26 0x2e5e2b28b9699eb 0x1ffa1a3c41b068d 0x200a20dc8410766)) (q (w 0x340a74cf78766 0x52267cc0070016 0xfac2b34cfb801a 0x211429f884099fb) (w 0x6be0e381ae99ff 0x2ff2680c53f0f5d 0x307425c4d0387da 0x34160f683a8983b)))))) (q (q (q (q (q (w 0x14ca683c4970ae5 0xf4c57d4d0987a6 0x175e1c385d69a17 0x1672686c0350c51) (w 0xebc3204d0f8aca 0x34462af857e875f 0x2cea686c0171a19 0x163a689c5a315c6)) (q (w 0x19ac3628423165a 0x1462596c8a310f2 0x267c2c64d158406 0x345e1a18734933f) (w 0x1d0c68cc08d0e7d 0xa9425685809a37 0x347610a8262895b 0x8541a9c3530a49))) (q (q (w 0x60a68fc5a705a6 0x31bc1ae89a31896 0xec01f8a528307 0xd7609483aa8077) (w 0x4a436f4d218696 0x2d3a691c6f108b6 0x1bac5a7c4e305ce 0x348c44281350df6)) (q (w 0x1b742cf83810df2 0x10cc218833f086e 0x116c36f84350e02 0x138c37c4d238de2) (w 0x138428984db0df6 0x67c31689250b22 0x1bac17389d50636 0xe943728363026a)))) (q (q (q (w 0x1b742cf8d2314c2 0x10cc218833f086e 0x116c36f84350e02 0x10ac1d24d238de2) (w 0xcfc4b98d229a4b 0xea2691c4330862 0x29fc0948127136a 0x348c37984570dbe)) (q (w 0xeac0928412936b 0x137c37c4a7f8692 0x10ac0cf81a908da 0x10444eb834f07a6) (w 0x1ba437581270826 0xc3c18483030dca 0x10c419f845d0dbe 0x1bbc22c86f10866))) (q (q (w 0x26d453384350e02 0x24064808316936b 0x340058007001d 0x34003814a93af) (w 0x2c003875a9a47 0x5b43cf4d27801a 0x80c44f4d298ff2 0x157c4ab833e9a57)) (q (w 0x13f4688833e9a5b 0x14642588d2d0b3a 0x34be30188b09a5b 0x1c5a698c8fd1161) (w 0x46c5f18d3381a2 0x6a434888b09a6b 0x34de2528ae08d23 0x1a9629286a503c1))))) (q (q (q (q (w 0x2fb2696c3271a59 0x120c2928bed892a 0x11840b688830d4e 0xaec31d861f0c3a) (w 0x95c0ee81a91a6e 0xc044be461d842a 0x282c4eb861d12fb 0x52c177859b0596)) (q (w 0x33e4394892f0932 0xbe4006800b000e 0x2a1a30ecd2d05ee 0xbdc17c861d05fe) (w 0x1a9c2ed461d9a5a 0x15f42cc851a9a73 0x18741018d2d0966 0x18762a9857c8b33))) (q (q (w 0x15ea696c0e51a65 0x18341304d338b2e 0x19ca306c16d19a6 0x349c30b80a106da) (w 0xc0c58b855d0da2 0xa84152829b150e 0x248c1f48763071e 0x129419f82fd0b36)) (q (w 0x13cc4eb84fd0962 0x13fc005800d000e 0x19ce2cc82a1054a 0xa9415084ff12f9) (w 0x11843064b178b32 0xbf42cd460d842a 0x774570863b0c1a 0x24bc31e8673162e)))) (q (q (q (w 0x1ca4006800713ae 0x13fc5438cf90016 0xa8413e84e109e6 0x18362cc82a50536) (w 0x166c4de8a0b126d 0x18ec497849905fa 0x2a1c13e814d0296 0xa841528cf90536)) (q (w 0xa9415080070b32 0xa84152800b0b32 0xa94150800d0b32 0xa6c0ee8d370b32) (w 0x166415082a519f2 0x166415282a112fa 0x126610085168537 0x19ce050808f0de1))) (q (q (w 0x8042cc8b2f0b39 0xa6e306829b05f2 0x1ea22ccc16d1485 0x1042306c7990352) (w 0x3943814937810e 0x115c39a497d81b6 0x34c3864a4388aa 0x1cbc04887b8950f)) (q (w 0x2443d04b178dd2 0x1bda597c6730dce 0x2ada693c16d011e 0x22945f14d3b926a) (w 0x1c31d4d3d83c6 0x261269fc00b001a 0x350e0478d4182da 0x351637487bf0e5e))))))) (q (q (q (q (q (q (w 0x16822e1c5c316fd 0x35260b68d4798be 0x352e3d7816d1069 0x34f26a6cbe30e7d) (w 0xd8c4264d3d8352 0x5341c1855c9a9f 0x213429b848900de 0xcfc1f686991a16)) (q (w 0x2a4c5418a531a9e 0x11743b54d5187a6 0x354e2d28b3e8ed7 0x3062542c0d11509) (w 0x14f4534469f8d3e 0x29542b988b70906 0x782534c86b0b7e 0xa1c18c4d55833e))) (q (q (w 0x356610982669aaf 0xaec15e802d0361 0x240e48185dc8363 0x322a6adca99171d) (w 0x11ec6474c8b877a 0x168435b86150ae6 0x5b44174d5d90f2 0x357e0f288b10f52)) (q (w 0x2bc623385a715e1 0x210a3b3c5a70ecd 0x334a6b0c5ad0b56 0xa245aa4d6389c6) (w 0xb9c2d388ec9acb 0x89e113853691db 0x10926b3c06f0821 0x27943e7491d923a)))) (q (q (q (w 0x215c4574d698276 0x2014315873711c6 0x35a621b8d690262 0x20443e7832d0b05) (w 0x164c2d185a70a7a 0xc9c3e745938b22 0x164c366863513ca 0x13846b4871505ba)) (q (w 0xcfc1b18519175a 0x34f439b4593874a 0x34f60ff81350f0e 0x19b46b4c89917c5) (w 0x2cd61708b349ad7 0x35b64718c0d1209 0x5826b7c62b13c9 0x5ca0b0c53f0a9a))) (q (q (w 0x323c00981b102a2 0x18644858d1d042a 0xa3414185ba82a3 0xa0e5df833e82e7) (w 0x301a6b8c16d0905 0x131a6b9c80f19d6 0x57c5e84d75943a 0x35e61ec842e9aef)) (q (w 0x35ee027804911a5 0x119a6bec3830f19 0x3842d74d7f9242 0x360e252857c9b03) (w 0x326a6c2c3a91209 0x32e264dc2d30b4e 0x2ef448288e303ee 0x1c526c3c80b0f9e))))) (q (q (q (q (w 0x169c18d4d8981a2 0x20344aa85189b17 0x35d46a94d8d88f2 0x12241d54d8f89c6) (w 0x17462e885a09b23 0xea44ca803f11a5 0x241447183d903ee 0x9f46c189209b27)) (q (w 0x364c6c78767101a 0x11ac22f819f0f9e 0x7ac6c64d8f897e 0x14d46c785369b2b) (w 0x185a6c7c7b91b0e 0xb4c4d24d9783f6 0x14f43e789210f72 0x7ac4cf4d999b1e))) (q (q (w 0xb4c2d388790d8a 0x366e10e8c28933f 0x16144cf890511c6 0x24141b38b1e933f) (w 0x1b144c988790992 0x267c40684e30b1a 0x12fc0cf82d30b4e 0x131c6c98b5a933f)) (q (w 0x1634362899310f2 0x15544cf8d9509c6 0x1f3c16985a71b32 0x14f43dc8d87033e) (w 0x35fc3e7499f9b1e 0x138c567880c963f 0x287423084c709c2 0x67c16982bb0c3e)))) (q (q (q (w 0x36340f4848c959f 0x28f25adc80912aa 0xb4c15d86190d8a 0x2d6a6bfc7b9033e) (w 0x18ac58f8d7f159e 0x11bc10a82bb0c32 0x361c25f899f101e 0x1f3c16987a1033e)) (q (w 0x2eb41d5499f8f72 0x164a567caab06fa 0x119a2c9cad30676 0x14f42c686cd0c6a) (w 0x24c423484e10a6a 0x164a58fc2d30b4e 0x2cc65988acf099a 0x2cc45adc90511b9))) (q (q (w 0x2c7c29a85a705a6 0x16344718ae29aff 0x2b3c26f84e10702 0x2d6c16985a71662) (w 0x35fc29e85a705a6 0x35dc6724acf963e 0xf646bd8d84963f 0x2cc648288e30702)) (q (w 0x136c27086b91872 0x1d9c48288e30702 0x2c7c2348809092e 0x20444908acf101a) (w 0x1f3c16985a70b0a 0x13d41bb84da959f 0x14dc5988766963f 0x2d6e29e89a49663)))))) (q (q (q (q (q (w 0x314a598c2d31662 0x155c259861709ee 0x2cc413e857f0b02 0x120c12c81b09873) (w 0x135c2e6845f0be6 0x220c2c684e109de 0x168459f86c50b8a 0xa1416985a710f2)) (q (w 0xd8c5464d7784fe 0x35dc48288e31666 0x160429e8555092a 0x2034598827d0afe) (w 0x1d7440388091872 0x21e2598c80b03ba 0x16345c986c5120a 0x31c36d853d067e))) (q (q (w 0x24c423484e107f2 0x169c3d08acf1662 0x2b3e40587cf05a6 0x542598c615191d) (w 0xb42db85ef0bea 0xaec15e8013012e 0x242c30c82611a3a 0x1d743f189b7042a)) (q (w 0x1b320a8c2d30b4e 0x163468f847b1662 0x20444908ceb0d72 0x1f3c16985a70b0a) (w 0xaf22f7c7a1101e 0x21e4089cd1d0226 0xb4c2d3890b0c32 0x169c4db880f042a)))) (q (q (q (w 0xe0447145f585a6 0x1b1443c86b9920a 0x9f42bf853d0b1a 0x137c27085ef0bea) (w 0x1e84404846d09ae 0x1cdc3e782d30b4e 0x1cdc0a887ce8bdf 0x35b20a8c7a1101e)) (q (w 0x267443c852508be 0x14944cd81b09663 0x135c2e6845f0be6 0x1b142c684e109de) (w 0x12944aa853d1662 0xa1413f85810afe 0x11e40a8827d1242 0x16143ae88070bde))) (q (q (w 0x202c3e782d30b4e 0x2b3c3d0880f042a 0x2aac6c8415183ba 0x2d6c29a41b18a26) (w 0x13be25f846b05a6 0xcfc21584b71839 0x2414471821d1852 0x12cc6cb85168bdf)) (q (w 0x163427084e3101a 0x16042f788790d8a 0x14d436d853d0aae 0x13bc13e89210a76) (w 0xb4c2d3858508d6 0x295a277c4bf0f9e 0x280c0d845ef879e 0x17bc29b853b0a7a))))) (q (q (q (q (w 0x2b6418c862d124a 0x1d4a0d8c5a70b0a 0x238c0d8880d0b4e 0x12fc1698767120a) (w 0x2554271869c8363 0x17be13e89210b02 0xb4c27784790362 0xf120d8c1510f9e)) (q (w 0x14a42f185450ca2 0x69406e80e50a4a 0x2b7c20b867d1396 0x30a220bc2d30b4e) (w 0x245a277c21d0862 0x4e438a8a3d11be 0x241447184ef101a 0x9fc14386f1082e))) (q (q (w 0x11842fa8921050a 0x16143ae88071012 0x1cdc3e782d30b4e 0x1e844078215097e) (w 0x7be0f78518882f 0x13be2c28ceb1349 0x85448586190225 0xb4c2d388dd136e)) (q (w 0x1e8440787370f9e 0x6c420b84790bde 0x1f3c169899f02a2 0x215c5f141138f72) (w 0xb4c2d389d102a3 0x18844938be28363 0xf6a20bc0e5057a 0x44a2f7c53b0db6)))) (q (q (q (w 0x13042124113861e 0x14f455e45f38b22 0x35a42d045f5876e 0x34421b87148ca3) (w 0x267e59781148ea7 0x47a089c3010225 0x20124dbc2bf11d6 0x15fa3a9c0e50ea6)) (q (w 0x14624e8c5570542 0x3444dc4a03894e 0x2742d749b98e2a 0x355c19488ce9557) (w 0x169c3d086f1165e 0x4e44dc432985a6 0x169c089820b0652 0x1ee439b87cf05a6))) (q (q (w 0x1f3a089c301061e 0x14f44e343298636 0x26e625a8518919f 0x41a4e3c5ab1ac9) (w 0x2af631685d301a2 0x452567ca99156d 0xc54598c62b10ae 0x26e64dc833e9667)) (q (w 0x2d6e089844b1025 0xaf207bc03d01ed 0x171418a8ac304b6 0x19c433686351132) (w 0xedc21a880511c6 0x3443e782d10f42 0x238c6b24c398e6e 0x154c40885ab086a)))))))) (q (q (q (q (q (q (q (w 0x1f3c3d08c390a6e 0x2d6c38a81131026 0x33242ec4b5b8f72 0x15461f185509873) (w 0x82c10a8b5b101d 0x21da5adc7a10f72 0x105c40248778a7a 0x185a20bc7370882)) (q (w 0x7ec0fe84b10ae2 0x9f4490880d11f2 0x1f3c18d83150b5a 0x332621a88e28ae3) (w 0x203268fc4b10a31 0x16ac2d68811197a 0x1c5455e85710652 0xca639b87cf082e))) (q (q (w 0x105e168844b0e29 0x1ee45ad87cf0652 0x2482089c1131026 0x44a194c27d0bda) (w 0x18645114113861e 0xb642e545718c56 0x2af62d48d0685b3 0x185a5adc89917a5)) (q (w 0xc040894cbd85f2 0xfe427089da8227 0x44c18849db9262 0xe046098c049acb) (w 0x35a61fd880a9827 0x1602251c4a30905 0x1a645c54d6d8956 0x2e2e2348b5718de)))) (q (q (q (w 0x1f3c408892109dd 0x169c48044ef9026 0x2e2a6bbc16d05a6 0x3192277c4ef18ea) (w 0xc0028c050856 0x60e08984690306 0x17c33b81a70b71 0x288c23182bb02d6)) (q (w 0x35cc10a8c8f1a3a 0x2e2e3ae87e3101e 0x1d9c277818311f5 0x18644ce8b8b1012) (w 0x35dc233862b1216 0x204449084bf1aca 0x1e1c40987cf05a6 0x60e3dc87a10226))) (q (q (w 0x82c66b815d17a1 0x13be0f082bb02c6 0x56c288849515c1 0x67c4988ce509c2) (w 0x11a40c1880d09de 0x18644ce898f1716 0x18c440488751216 0x12fc2338d770c56)) (q (w 0xb4c2d387870f42 0x1ee408988130f9e 0x119a0c1c9211022 0x60c40584ef8bf2) (w 0x204c3e787871242 0x1bc20c1c7b90226 0x35dc3b3c2870266 0x14f46034b8b9026))))) (q (q (q (q (w 0x1e2c2bd880f08be 0x1e2e3d084a517d2 0x31d616985a71111 0x14924edc46913b5) (w 0x19dc0a984630a8e 0x59402f85b90b6e 0x8546478d1d02d6 0x6844ed880f1446)) (q (w 0x249463a819f034e 0x18b44858619133a 0x201c3f184670c56 0xb4c2d387a10eba) (w 0x2e2c3b38809097e 0x13ba5c5c8130f42 0x60c5c5880b0ece 0x1e1c3d087cf1aca))) (q (q (w 0x60e3dc88130226 0x1b52277c8b11015 0x270a5c5c0dd0426 0xb6c0f3816b02ca) (w 0x2e2c36a82bb01c2 0x16842e28603041a 0x25c04e89c281c3 0x5b46ae8267051a)) (q (w 0x270e10a85a10c2a 0x5cc2dd8165191d 0xb5c4e184630cee 0x1d7440384bf1a26) (w 0x6840d385a10c2a 0x38639b821501c2 0x17fa16bc0dd1b01 0xb5c2e545ff82da)))) (q (q (q (w 0xb6c0b581651387 0x1b5415d820d03ce 0x8362d085c50c06 0x1d4c0898a710f0d) (w 0x1c52538c7b90e6e 0x29c45c5c2dd0276 0x29c60c188130f72 0x225e3a985a3112d)) (q (w 0x2aea555c0971555 0x203424b848310aa 0x117c270816d0b26 0x137c26d8809043a) (w 0x241447186b91232 0x67c0d4880b112e 0x1e8440885a314e2 0x44c39b88130f0e))) (q (q (w 0x2e2c15f48978f72 0x29c639b87530b7a 0x2aee33a84650905 0x20245f285b7092a) (w 0x276c597809d04be 0x249c3628a55023e 0x1f8c451887911ee 0x202c28e87a10eba)) (q (w 0x5ac0b289c093b7 0x7944e0c1a1034e 0x1e843ae88070fc6 0x35761008b7298eb) (w 0x2f942ab84b30c2e 0x47c59782a70afe 0x1694310880d124e 0x35de3a9867d057a)))))) (q (q (q (q (q (w 0x16dc24a8abb12a9 0x47c597809d17ca 0x18042d28a55124e 0x270463a89db0bfa) (w 0x201c3f18d770426 0x1d4c28e87a10eba 0x6a440581a7033e 0x225c53887371716)) (q (w 0x1e1c3dc88130306 0xc9434e42138226 0x138416e8593101a 0x246426d8715043a) (w 0x241447186b9086e 0x67c0d4880b0426 0x204c3c3889714e2 0x84e3dc81130306))) (q (q (w 0x1cdc3a985bd0581 0x164e40787a1042a 0x23dc07086a71ae5 0x33ac40985a3101e) (w 0x117c5c5835281c3 0x1ae426d84df09c2 0x204c2d18ceb01c2 0xaf2070c80f042a)) (q (w 0x46c2ec88e91716 0x203c10a88130ea6 0x25522dec7370f42 0x15ec4c784950a22) (w 0x11e4511853d0c3e 0x117c23682dd06a6 0x1d4c26f871509c2 0x238c35c843709b6)))) (q (q (q (w 0x38440885bd0b3e 0x164c0cf81a91016 0x1cdc109880f042a 0x44c3c387a10f72) (w 0x1012070c1831026 0xc0c07042138352 0x9f413140e18306 0x337c28b4183810e)) (q (w 0x11a46b4435389e6 0x14942a88528880b 0x179c35984630aa3 0x24a2c9c5cb0b76) (w 0x233c24645bd88d2 0x13bc30fc4690a6a 0x225e17b8cbc8d3b 0x2032467c3030e6d))) (q (q (w 0x282c27084950a22 0x25562348931091a 0x54c23185430a49 0x6840f049db8cea) (w 0x2aee03b822c94e3 0x202410582590d39 0x248c402469d82c6 0xc0c5df873701ca)) (q (w 0x202436a84ef08d2 0x202a277c5a10c06 0x13bc0cf81a912aa 0x168430188090d3a) (w 0x21e434d88f710d6 0x16ac48044ef82c6 0x226a5c5c16d0d3b 0x105c5c54be58352))))) (q (q (q (q (w 0x1f3c490869c9717 0x1a7608987871022 0x1f8c34e89c11111 0x24842d5875d100e) (w 0x44c3c388110f9e 0x203a34ec7b90f42 0x6842db89db12aa 0xaec02f819f034e)) (q (w 0x26744c78263057a 0x18ac318890b0c32 0x201c3f1880b062e 0x58c5c588090eba) (w 0x16ac64a816502d6 0x25540d488c492ab 0x1f3c49085ab0d3a 0x44c3c380e11022))) (q (q (w 0x1ee420b87b90f42 0xa0a34ec0e10f9e 0x1cda141c4690ab2 0x1d4c46748c5965e) (w 0x79c2fd88e9057e 0x21e45648ca2919f 0x2efc36d86b7067e 0x5b440484690c3e)) (q (w 0x231230fc80f02c6 0x994490c135027a 0x1e8430f85a10c2a 0x225c43e861692ab) (w 0x13cc67982010406 0x2b261818cc893b7 0x854105880b12aa 0x6a446749558f42)))) (q (q (q (w 0x1d4c4e782be919f 0x233c12f83030e6e 0x25563d089550352 0xc0c39b8753136d) (w 0x202c0d488cf04be 0x167c2d4880d13b6 0x1e8410a880f12aa 0x1e844908186919f)) (q (w 0x20342d4861f030f 0x187e40787a113b6 0x248662f8ac90b41 0x24840b68ac909dd) (w 0x85446782b5101e 0x34f428c44ef8f42 0x23e421a84a7100a 0x20340c3816d1012))) (q (q (w 0x187c40584ef0b52 0x82c40888cf056a 0x1bc20c3c7a1042a 0x1ee40c3828f027a) (w 0x38408987870f42 0x1bc20c3c69d1022 0x1d4c39b813d1432 0xc0c40887a10e6e)) (q (w 0x61e3dc869d030e 0x2402277c5bd1015 0x201c3f188891382 0x202230fc7a10eba) (w 0x13be0b681a909de 0x1e8430f8c950576 0x187e18b862b0c32 0x11ac34ecbf50905))))))) (q (q (q (q (q (q (w 0x101622f84051012 0x10140b68b1b1011 0x20342a9820b125e 0xaec2778260880b) (w 0x242c30c8855080a 0x16b418a862b10ea 0x1ee420b83290c3e 0x1f3c0c380e10f42)) (q (w 0xf12194c1130f0e 0x14942948549083e 0x164c33a865508c6 0x69c0d085b70b72) (w 0x288c15d805f0352 0x18644ce88791a3a 0x5b40b581651216 0x85418b8c950c56))) (q (q (w 0xb440988714880b 0x20243c5880a883f 0x323c15d816d0352 0x18ac4858619133a) (w 0x10142d6880d062a 0x16143ae88070fc6 0x1e8410a87870ad6 0xca44078767083e)) (q (w 0x1e843dc87cf1aca 0xca60c380e10226 0x110c3b9860708d5 0x2e1c21a84fb11f2) (w 0xa8415288970c2e 0x61c07085ed0aa6 0x24f468e42a58652 0x1d4c3d0813d165e)))) (q (q (q (w 0x249c4cf44058e6e 0x1e845118621027a 0x164a20fc7370ea6 0x6a40d0826702da) (w 0x176c4fa89cb0b7e 0xa2c10a81150bb2 0x90409e86f1165e 0x1d744038405083e)) (q (w 0x1d4c3d0856b0b0a 0xa9440781350e6e 0x1e1c3dc81870652 0xc2c070c0e10226) (w 0x45618687368227 0x61e0e781d709b5 0xb4c152c5f90635 0x14642808b788653))) (q (q (w 0x21c46844058a2e 0x13be2308528883f 0x2ed2280c19b1195 0xa0a2a4c4690442) (w 0x2e64278428389f2 0xe4e1c984f08bf3 0x452278c4ff14ed 0x1c5407087b901a2)) (q (w 0x16ec34684a28c2f 0x1f3c5de87b88c3f 0xb4c2d389d48cab 0x1d4e0d487cf0f72) (w 0x306232ac6551025 0x27922e0c9e50b82 0x1e2e36687678c6a 0x19b2444c8571add))))) (q (q (q (q (w 0x10dc30b47678ece 0x225e524858c8c2f 0xafc0cf89f709b5 0x18ac3168619124a) (w 0x1ae4471861713ca 0xb4c2d38655061a 0x3843e787b91026 0x44c3a987868c2f)) (q (w 0x185c40588130f72 0x185e20b831a8227 0x54408a46558b56 0x44c07086550c56) (w 0x4563dc87cf1022 0x28c20a8cbe30e6d 0x10d440246558452 0x54208ac113022a))) (q (q (w 0x215c07087b9061a 0x5460898435100a 0x251413e84170629 0x1ee430b85ad101a) (w 0x54431581130f9e 0xdb45124113822a 0x54659388f8822b 0x22c220bc30d1209)) (q (w 0x1c9230bc1a913c6 0x1c2a3a9c7210a7e 0x249c5e048cf8512 0x24865e087309203) (w 0x229608e88a503cd 0x24f619783330811 0x19ba4aac2850639 0x15fa48dc0a11236)))) (q (q (q (w 0xb9c389499f8a56 0x276e1a189fa936f 0xfe235ec53d0d79 0x1602297c52f0a62) (w 0x263439849e3896e 0x2896652852693eb 0x2ac2518c89916fd 0x21fc3734a4983fe)) (q (w 0x291c375487f93d2 0x25436f4a4793d2 0xf9a564c3f1165e 0x2c69143e7836a) (w 0x2e2e151857e96f3 0x154c3b94b998ac2 0x210c279883c97eb 0x31d64938b7e98bf))) (q (q (w 0x1f3264ac9151781 0xb9c4224ca394a2 0x34c40d4cbd8e3e 0x26842c04cdf8e3e) (w 0x34f65678b7e9a47 0xccc3f28b950fd1 0x5b410484849acb 0x35a6105867c8413)) (q (w 0x35be3fa80db0e25 0x23726b9c2b903c5 0x23763a2872d0512 0x3e26bbc4a50b01) (w 0x1ca207cc003000a 0xb9c4254d7b8496 0x27bc41e4d7f8e46 0x3606254851893df)))))) (q (q (q (q (q (w 0x46a6c2c5ad12d5 0x85433e4d879206 0x363e2ab857e9b1b 0x5b46684d918546) (w 0x364e1a1848699a3 0x36563fd84e30ff9 0x2002467c8cf0e45 0x194a6cbc79f0512)) (q (w 0x194e0058007001a 0x2c003800d0c7d 0x22ce459873e9b33 0x22fa0eac1d519e1) (w 0x33c6299853500ee 0x39e07380e90b6d 0xa5a176c2ed0e1d 0xaa447742978bca))) (q (q (w 0x15f62ab857c8bcb 0x2caa6cecbe30e61 0x1a4c5904b2b8352 0x73c5bc46938352) (w 0x32da6d0c19b1b3f 0x34d439c4cb782da 0x28c6518866c9b47 0x36963e088af0e7d)) (q (w 0x20f2457c8af0e69 0x341e41788391a0e 0x369e17c82f719f1 0x36a60af82f70a05) (w 0x20e26d5c7290bdd 0x1d1a6d6c7c30352 0x36c63e48daf97c6 0x11b26d9c0d117a5)))) (q (q (q (w 0xecc4224db5945e 0x36243dc4db79006 0x36e66d288189b13 0x36aa6ddc20319e5) (w 0x1d8a6d5c00d19f2 0x36f6006800b000e 0x1432556c4f31559 0x2445614dbf8532)) (q (w 0x370e5bf87249b83 0x37164018d950b21 0x24ba6e3c3811809 0x13cc66e4dc98e52) (w 0x36c66d888209b97 0x37363e480e51041 0x1c4a6e7c1dd12c5 0x22bc3fa4dd197f6))) (q (q (w 0xd542094dd38f6e 0x1f240d4883e9bab 0x2f5c6be888e9baf 0x335c1aa889106fe) (w 0x35f60de84de9123 0x1e005800719f5 0x8ca005c2f91815 0x159400542338496)) (q (w 0x33ee1018d809817 0x1c5a010c0210309 0x137a6eccac310c6 0x28f440d4ddb8296) (w 0x1a5602886949bbb 0x2b22095c12b1a19 0x57c6054ac984ae 0x343622e89849817))))) (q (q (q (q (w 0x12826efc5ad0639 0x57c5cb44a188e6 0x6be0a181ae972f 0x1d220b0c14702c1) (w 0x5144e0474988b6 0x8f622c823c828b 0x17e208bc45b022d 0x16b434f45f988ea)) (q (w 0x270622e898c8d3f 0x4aa592c5ad1649 0x1154666412b80da 0x58623b8160999b) (w 0x281a578c2d315e1 0x74c5bc4de18b56 0x345e68b873c9bc7 0x1bea1d6c3410759))) (q (q (w 0x2a6433843bf877e 0x379e06d87249bcb 0x20826f4c98f1831 0x34d26f5c7471b86) (w 0x1f8a6f6c8a3124e 0x36c5fd4def927a 0x1c6c06d88169be3 0x37d644c8d349be7)) (q (w 0x1cf2000c0010435 0x1efc37b871b1b82 0x37d4366421b9012 0x2e061a08b809beb) (w 0x138c6ca85b1001d 0x162a6fbcc190766 0x341426d4df98a96 0x37ee1d38bd29a0b)))) (q (q (q (w 0x2d8c3384dfd8e82 0x2d8e30c88e5057a 0x22426fec1351bf9 0x2fbc63e8dd5032e) (w 0x6b616e81ac9123 0x1cfc3818df10e71 0x2eec19f4bef8e5e 0x1eec5bf870c9777)) (q (w 0x37c61058b2a9bab 0x2c726ffccd91061 0x37626f6c87b1bda 0x67c15d4e01810e) (w 0x38165dc84809c07 0x381e4be8d2d0e71 0x1cba6fec13b1bf9 0x52c6724e099baa))) (q (q (w 0x24a605889289c17 0x11fe0f3847f0741 0x177c3604e0d8996 0x130c24046c1810e) (w 0x383e02485b08987 0x13ba01fc03f10bd 0x178439844ef877a 0x2c0c19f485f8f66)) (q (w 0x5345058bd09607 0x38460a7814b02b2 0xe9419c839906f9 0xa4c2074e13954a) (w 0x38564c38184881f 0x14ea70bca3b0f99 0x232a039c07300ea 0x19b203acb031926))))))))) (q (q (q (q (q (q (q (q (w 0x11ba581cccd16b6 0x10dc64e4b5b951a 0x38660138152993b 0x18c4492889718b1) (w 0xb9c271831b0c5a 0x1cfc3a088978b3e 0x225c4054c598e06 0x316422d8715101a)) (q (w 0x1cfc22d880a912f 0x20345fd87149017 0x2fee22d8d890f72 0x167c6b184e30d1d) (w 0xf241a88a568d1f 0x295e05b84110826 0x290c39c845d0fe9 0x1c0262cc30d1487))) (q (q (w 0xcfa6b1c84b0066 0x10dc3814c5198a2 0x22cc43a862b122e 0xc3418580230b3e) (w 0xbfc089845b153e 0xc14186890519de 0xdd61ba8afe9b13 0x2f1a70dc0b70f1d)) (q (w 0x2f1e57d84130792 0x387639e845d0ff1 0x1ff252bca571b11 0x1bba6c4c74108ba) (w 0x15da70fc6df08ba 0x21544358481068e 0x224c1da862b0c5e 0xd1e149859f092e)))) (q (q (q (w 0x1cf21daca571539 0x1d1a2bbc81708ae 0x290a710c82108ae 0xed405b8a570f1e) (w 0x205c22a87f8816f 0x2de18680b6876b 0x1e3e40d84550ff9 0x28ce519845518a9)) (q (w 0x1c32463c969118d 0x231c07e4a57996a 0x2a7c3a08435086e 0x8c089896108b6) (w 0x202c17f83050616 0xf6451b48c7861a 0x371c22d814f0256 0xbfc182830b0226))) (q (q (w 0x170439e412b816e 0x25ec22d8a9f0e82 0xbfc2bd80230226 0x2dc07e8a8d039a) (w 0x14ac2708047086a 0x305401b842f09b6 0x32e4095803d060a 0x14a095c8c70702)) (q (w 0xc2c05b8cb9061a 0x2bc454f45c1918e 0x44c13d845b04fa 0x56c17f81850046) (w 0x10d4270850701fa 0xdc21784db0a62 0x11c01e8305182a 0x87409585c10092))))) (q (q (q (q (w 0x231c05b8cb90702 0x279446f8998807b 0xf601e84168257 0xf4c283c2750a75) (w 0x1d6a2e0c3d30822 0x2cf23adc62908ba 0x354454584350b02 0x117440148c787a6)) (q (w 0x25a44d248df8e8e 0x279c3844a5794ae 0x9d413884db0a6e 0xec21a8431067e) (w 0x297c208814f070e 0xf4c2e0846b0866 0x1d8a01ec0b7007a 0x1d022e0c62908ae))) (q (q (w 0x185a384c81b08ae 0x20643c487bb1a5a 0x25f430b476388ae 0x1ce439f872f0e56) (w 0x115c39546178ec6 0x22541d2472b8f12 0x115c36f4c558692 0x27e43dd4cb58de6)) (q (w 0x4ec5f784570ec6 0x225444547638e56 0x170452188958816 0x2a7405a80b70162) (w 0x4fa283c507007a 0x10341a482ff135e 0x141c23583851116 0x2dc05885c11486)))) (q (q (q (w 0xf454e80b5015a 0x222e22b87ba8a0f 0x1cac30b8bef12d2 0x8c1d483050092) (w 0xcfc1bc89af05fe 0x1c2452f85c10796 0x291447c8e21016e 0x104401e8a9d0a0e)) (q (w 0x141c52f85c1182a 0x185e05b803d153a 0xfc26d8b050821 0x170430b846b070a) (w 0x141c52280b714be 0x3164186803d153a 0x116c314403d807a 0x116c39e450791a6))) (q (q (w 0x138c34f46179012 0x203422d87408d3f 0x1a3c66480fc9013 0x1a3e4b0897b092e) (w 0x332407e8437112d 0x116c54f89810d1e 0xc1418580230226 0x185c471803d05fe)) (q (w 0x3032347c80b1012 0xf4236868f1992 0x10ba347c90511c6 0xf3420843dd87ba) (w 0x291447c43cd948a 0x10d452185c10162 0x3222469c68f016e 0x21544ce8b07173a)))))) (q (q (q (q (q (w 0x8a4fcc4610d8a 0x163417f83051922 0x138c2cf853f13f2 0x2dc007863f11e2) (w 0x2b417f813e801f 0x10c421b8bfd148a 0x18ec3ad800f0cae 0x1a3c01e80b70c7a)) (q (w 0x3e347892911a6 0x18f640c84570e7d 0xf341cb830b17f1 0x290c05b85c10162) (w 0x376a007c68f001e 0x2dc494875b0702 0x3c347803d08da 0xc141858c048caf))) (q (q (w 0x170405883cd06ee 0x2dc00786571486 0x3e347803d08da 0xf363478a13067d) (w 0xf3232bc9f900b1 0x10c4219800f0706 0x234e22e87fe879b 0x24a639f845d0ff5)) (q (w 0x195a469c8d30e85 0x235c64446578a7e 0x4fa46bc59f0b16 0x2b446b853d15da) (w 0x2f142ae8c93076e 0x10cc19f843709c6 0x234c32b89790862 0x10d446f8929007a)))) (q (q (q (w 0xf343478e1d1b12 0x27e61498a56879b 0x10fa52bc59f1629 0x11b41e68387086a) (w 0x23e21e6c00f007a 0xf345218a9d9822 0x3062582c03d0d1e 0x1d0a45ec977117a)) (q (w 0x388258ac81d08ae 0x1a3c4ba8b050cae 0xf458a87090aee 0x340a582c3cd0c7a) (w 0x30445828a5911f2 0xf41e6868f1486 0x3c1e68a43182a 0x1bba007c03d08da))) (q (q (w 0x1164377403d8066 0x1a3e22c8800879b 0xf44004b059022 0x121201ec4590ff2) (w 0x21545dcc4971772 0xc340074bef8c56 0x2a7c0958702801f 0xbfc011811308b6)) (q (w 0x10dc27080fd060a 0xe945698bad086a 0x2dc2cf85070706 0x2212095c8e3001e) (w 0x13dc6914bfd80a6 0x10c45fe833e9923 0x32e210ec8e3043a 0x2405b821d00a6))))) (q (q (q (q (w 0x238c0078cc90256 0x25cc19f412b8616 0x4ac10ec4330862 0x103444a85c092e7) (w 0x29141a480b1112b 0x2ff605b812b11f2 0x222e182888b153d 0xd241be839b063d)) (q (w 0x2d4c208431f9c26 0x18f25a9c3e907da 0xc2c395859f054a 0x2ff4710888b05a6) (w 0x332617f802312e6 0x2c4681c3851c21 0x348e5228a131822 0xc6405682931969))) (q (q (w 0x1b341f486350822 0x138427a8591067e 0x167c4ba8d2306fa 0x2ff4710888b05a6) (w 0xbfc0118973016e 0x222e664800f0256 0x2c7a4b9c34912c5 0xcfc433c39710ce)) (q (w 0x33244458b5312e6 0x4ac00780b70616 0x222e056813e8257 0x23d2095c30d0255) (w 0x200437787130a7e 0x44c22c87ff1006 0x4cc09881350046 0x106434748f5920a)))) (q (q (q (w 0x241409a88f50226 0x105e09584168d1f 0x4cc089868f0799 0x25e21e6c905026a) (w 0x14dc4f3853d13f2 0x2b413a82711c3e 0xf4c17f84110046 0x237c5218417060a)) (q (w 0x1a413d42718256 0x141427b89a10196 0x104c6498bad0a32 0x8c4fc89b5015a) (w 0x14fc17f830b1c2a 0x9c44698bdb12f2 0x10c4219833f001e 0x237c21b80b7082e))) (q (q (w 0xc140958a43086a 0x1a61b1835e801f 0x4ae41084551005 0x9c638989990f6d) (w 0x2a7a007c30d001d 0xc2c4b08bfb0d22 0xd9c40484e3060a 0xd2c54683a51016)) (q (w 0x10c421b80fd067e 0x241447184350866 0x1ae41d24417801e 0x10c419f8ad90696) (w 0x238c20b84350866 0x307a20bc00f120a 0x24946e2468f808e 0xa4c17388930c5a))))))) (q (q (q (q (q (q (w 0x4cc09886ef0e26 0x1ae622c88030b3e 0x31f220bc30d082d 0xd546218c4d029e) (w 0x25ce1d5803911eb 0x3c05b888f06aa 0x117439740b7882e 0x2fee1698b538f6e)) (q (w 0xbfc18289f90045 0x2b44698e1f0a7e 0xcfc1a78413109a 0x10cc218843711be) (w 0x105c0078979086a 0x2f12056c30d016e 0xcfc1a784ab109a 0x2b421a84330862))) (q (q (w 0x1e22007c417001e 0x9c2056c78508aa 0x3c62c42719b2a 0x115438b400f816e) (w 0x116c39740b78e26 0x11743cf44178f72 0x30fa22ec00f0e5a 0xc7401147858b3e)) (q (w 0x123a3dccb5305fa 0x266c5114bfd892a 0x307e09e80229337 0x117414782891c3e) (w 0x31660438262987f 0xa3c1448c1f0dbd 0x3c22d872d07e6 0xa240b689de87e7)))) (q (q (q (w 0x1cb422d87a093bf 0x116c3a14cc9801e 0x116c1f987429a47 0xfce00780e1082e) (w 0x3f4675853f1a45 0xbf444b80229a47 0xe640f88516912f 0x223c63e89491512)) (q (w 0x1cb422b87a283e3 0x21c447a4399801e 0x1cba6edc88f070a 0x32d222bc7bb08ae) (w 0xe641478289183e 0x11bc0f88890983f 0x1b7c22d86f083e3 0xa3c1448023027a))) (q (q (w 0xabc4b046f19992 0x32d619381f30046 0x23d2462cac91189 0xde64478a8906f2) (w 0x12ac27188d71c39 0x16046c483b70a7a 0x25e45ed89e70afe 0x9f446f88d3187e)) (q (w 0x9945fe857291eb 0x1b34365861510d6 0x36242098059010e 0x11742cf8ad9069e) (w 0x16646f853f1252 0x10cc21a855d0a09 0x1adc61e85728d97 0x1b2c1db8c89133a))))) (q (q (q (q (w 0x10cc2cf86571b12 0x387421a88df0a7e 0xcfc21a80591252 0x4fa02cc4330862) (w 0x32421b86cb864a 0xedc46b853d0afe 0x157464984e31c3a 0x2f6c30d8d890956)) (q (w 0x237c469805912f2 0xcfc49488f508de 0x16621a84330862 0x10ac255846d087d) (w 0x25e45ed89e70b02 0x10cc19f8435187e 0x235e13e80590862 0x1adc1328b650ae5))) (q (q (w 0x148c356899d0c2a 0x21c4c8843f08be 0x103420983b70856 0x23d621a859f069e) (w 0xc9c2c588690045 0x15745d6851909c2 0x1ee2434c59f081a 0x18d44ce89dd042a)) (q (w 0x13842c586cd0d8a 0x21a41db842b09aa 0x237c29f88f50b3e 0x10cc218833f086a) (w 0xc1c10347b988ba 0xd0468e859916a6 0x10ac208840d010e 0x185422e8435087e)))) (q (q (q (w 0x362424b85730d7e 0x23d470e846d0f72 0x10cc19f845d0b3e 0x14fc46b80590862) (w 0x1ee6469843511be 0x1574236842b087d 0x25e45ed861b0956 0x10cc19f84350f72)) (q (w 0x16610e80590862 0x1bc4f380c91965 0x10440078c67167a 0x10c4219833f086a) (w 0x30fc578421d87a6 0x16042eb897916a6 0x1b4659875b0192 0x13341938a530046))) (q (q (w 0x3c5d6851909c2 0x353c68588df0822 0xd3c10e846b086a 0x10c4219833f109a) (w 0x15ca3adc05907a6 0x185435b8263159a 0x125c583868310aa 0x1ee622e859f187e)) (q (w 0x8c1838bfb1349 0x27fc0b682070602 0x279c2bd827d0a7a 0x1d6c6c487b912f2) (w 0x1044043821d08be 0x353c21a88df08ba 0x21341a78e1d0682 0xf4c2188433067e)))))) (q (q (q (q (q (w 0x100c19f421d80b2 0x10cc02c821d08bb 0x116c38140598862 0x87602c84370e2a) (w 0xbf43adccab0045 0x87407e86f107e6 0xfce02c84351a46 0x382378c0590de1)) (q (w 0x2abc44b898108b6 0x10dc0078c1d06ce 0x2f6c40484b701fa 0x2a3440584ab0c2e) (w 0x25ec21a861b06c6 0x10c4219833f07e6 0x295a22dc059120a 0x266420b47b98a7a))) (q (q (w 0x116c4c988970d8a 0x138c10e84370b3e 0x186c1b18a8d1016 0x25ec5ed8809120a) (w 0x10c4219833f07e6 0xfce21a805901fa 0x11ac1b18d251679 0x10cc21a8ad90a0a)) (q (w 0x32d430b445b8862 0x32e41a583630a32 0x2414664845b151a 0xfcc2188433067e) (w 0x141602c897b0de2 0xb741738c0f082d 0x10ac59e845f1356 0x24141a583a506ce)))) (q (q (q (w 0x8742188433067e 0x141440484e307e6 0x186e21a805901fa 0x383c4b0816d1179) (w 0x33241a0834d0a0e 0x10c4219833f120a 0xd3602c88090c2e 0x2cf421583d9074a)) (q (w 0x202c271861b08d6 0x241421a80fd0862 0x1414404897b07e6 0x309420b461b80b2) (w 0x3f42cf834d1332 0xfcc10e843500b2 0xf64547842e869b 0x138426d803f0a0e))) (q (q (w 0x1adc2b9853d069a 0x125c33d8855124a 0x117c1a08617160e 0x2db45468aff1686) (w 0x1414404861b0702 0x241421984350b3e 0x1644bd86f107e6 0x105e1a58c46869b)) (q (w 0x18d455386bb0045 0x9f429e858b0d9a 0x3f42cf85810af6 0x1641a6821d086a) (w 0x10ac3dc85328a0b 0xfcc20b846b074a 0x138c2828363092a 0x202c4828c291012))))) (q (q (q (q (w 0xcfc1a6843501fa 0xfce02c84310866 0x1aec13e853d0eb5 0x2a341b185810af6) (w 0xcfc10e834d07e6 0x10c402c890501fa 0x2a2202cc4350866 0x3f618f888f072e)) (q (w 0x87602c8a4311c6 0x1c2444886570aed 0x25d431e846f043a 0x304447c8e21162a) (w 0xc7e02c88e31486 0xe5c1cd888f06f9 0xfce183872a869b 0x99468e816d08ae))) (q (q (w 0x13842c586cd0c2a 0x307c2bb837d010e 0xcfc1f48ddb0822 0xe64471859f069a) (w 0x25d447c8e210a7e 0x10fa282c0591486 0x115a283c8f9072e 0x1cac30a8d1d060e)) (q (w 0x307c2b985990d7e 0xd0402c83990b3e 0xfa4208840d010e 0x11b424b8507067e) (w 0x388429f8ddb0aee 0x1414384897511f2 0x238c5218c11063e 0x23e218fc059162a)))) (q (q (q (w 0x111c61a45058692 0x290c471821d11f2 0x1a7c011421d80b2 0x16460f863d0ec6) (w 0x185e2cf89b28a0f 0x124283869f181d 0xf5c361814d0752 0x185c29e85330a6a)) (q (w 0x23e471084e3183e 0x15dc24b846b0c7a 0x290c18f887106f2 0x25d410e870911c6) (w 0x290c4718c3700b2 0x5b4395421d80b2 0x318c1d48a210092 0x117c26683410416))) (q (q (w 0x1a64208840d0a6e 0xdf419f83cb07da 0x25d460f8399069a 0x8746ed857710e2) (w 0x1644718a43063e 0x186e361843e8a0f 0x26d232bc699167a 0x2824011813d018a)) (q (w 0x185435b8ddf04ca 0x120c34188550c6a 0x125c60f839902da 0x3aa062c0590e12) (w 0x2494428884f1836 0xc64315862d10aa 0x115c0118969134a 0x31439583070602)))))))) (q (q (q (q (q (q (w 0x1c2424b865708be 0x376c4d785770a0e 0x25d41cc859f183e 0x290c10e88e3063e) (w 0x31602c88f91c42 0x315c52288711129 0x238c18f80c50692 0xfca062c0591486)) (q (w 0x85412c845703ca 0x19ec30189cb0102 0x2e841a084810d06 0x9f42bf853d07da) (w 0x125458a84610732 0x23e447180c5178a 0x5b43ab408180b2 0x3812075c0590732))) (q (q (w 0x1e14315808710aa 0x115c01189690632 0x3ac39583070602 0x26bc1cc859f0102) (w 0x18f42bb8b1508c2 0xde447c8bc5092a 0x238c52180c510e2 0x7cc395408180b2)) (q (w 0xea428b83410412 0xe641cb839b074a 0x23e455c84950aee 0x238c521887106f2) (w 0x22b41cc40eb80b2 0x318c29d420980b2 0x1242e083d70822 0x1b3430182090e56)))) (q (q (q (w 0x2964271853d0b16 0xe5c07583a90e12 0x11ac0408699067e 0x167c43883790aee) (w 0x388447180c51486 0x20602c863d11f2 0xe5c075c39b09a9 0x1362104c3ed067e)) (q (w 0xe5c1cd83a910ca 0x21c1a08598843b 0xcfc1f48411081a 0x8242bf827d043a) (w 0x15dc43883990e56 0x290c0408ddb08da 0x238c0628bc5092a 0x145a10ec05911f2))) (q (q (w 0xc7e1cb839b1a0a 0x10442bf80c90d95 0xc7c19f83e907da 0x290c04089af043a) (w 0x87602c88e3018a 0xd0413e820b1441 0x10342bf853708be 0xcfc1e583ed0d32)) (q (w 0xe64395816d10ce 0x3146ed857710e2 0x87402c88e31486 0x30bc29b43998102) (w 0xf2c1f684110afe 0xe6418f8307067e 0x314040800f043a 0x87602c88e31486))))) (q (q (q (q (w 0xea426d81f710c9 0xfb419f83970736 0x376c438821d14b2 0x1644718a430102) (w 0x17b46574081818a 0x2e210ec1390192 0x315c522821d10e2 0x290c00780811822)) (q (w 0x16602c88e3018a 0x1ea4040cc610f31 0x8c00787b111aa 0x1df2062c059026a) (w 0x3c3d887a90102 0x20602c81350046 0x206218fc7950f55 0x3654271839988aa))) (q (q (w 0x35943f043f38f1e 0xc0c02c44578b3e 0xe661cc87fa89b3 0x164007813310fd) (w 0x30ea283c4d90046 0x9c276457788d2 0x152c3c787e10eb2 0x1e3c1d98a5d0a9a)) (q (w 0xf1c2608426804f 0x1edc03f8d6f13da 0x269423b87f50ff6 0x16442e9862b11ca) (w 0x167c553862d124a 0x386203fc0b705ce 0x11543b0881909d6 0x11dc22b863700fe)))) (q (q (q (w 0x18b44928591134a 0x2dc173859f154e 0x152c29f83f10612 0x16441cc84e90a9a) (w 0x167c553862d124a 0x269402c8133136a 0x4ac4d780b705ce 0x3c532828911f2)) (q (w 0x298c52e84d90046 0xf1e51989a480ff 0x13845e1837d004d 0x26d431689250b22) (w 0x167c0998aa7134a 0x3c532828900b2 0x26bc05b82e714ba 0x23e409584d90046))) (q (q (w 0xb9c1e3807f14c6 0x23e409589af016e 0x298c5328a5d0512 0x9e00784d90046) (w 0x15da03fc6b900b1 0x243450a803d0a7a 0x1bbc17380950832 0x16409881330e26)) (q (w 0x200a01ec28908b2 0x298c47d43c788b2 0x21b44174027804e 0x22dc0b688310e36) (w 0x162c2718cbc884f 0x4c42cf858f1a0e 0x3c02c813310fe 0x1c2c43687aa88af)))))) (q (q (q (q (q (w 0x14d410584270f52 0x249443584570a7a 0x18ac316862f1216 0x298423582c3063a) (w 0x167c1cb80fd111e 0x4cc43f8131004e 0x1a62213c00f00b2 0x2a2422bc45108d6)) (q (w 0x9c02c8131084e 0x277c0438bee884f 0x298441b879702da 0x1ec41448893111e) (w 0x115a260c059001e 0x1304361839706fe 0x109c07e8845135e 0x13640114427804e))) (q (q (w 0x21fc5534427884e 0x115e02c800f0266 0xb9c51e86cd0c6a 0x210c39180230983) (w 0x20f407e89af09b2 0x23e401384271096 0x33fc436883a884f 0x185a274c7530a7e)) (q (w 0x1c7438d84e3092e 0x13a44d282e7197a 0x21540b8848289d3 0x336c230862b068e) (w 0x20fc42288371126 0x13a4424882d0f62 0xe7c07e89b51122 0x21fc098846f07e2)))) (q (q (q (w 0x16409981350046 0x3f62138027001e 0x164427081f106f9 0x21b43168843124a) (w 0x8c52382e708ae 0x4c409981350e46 0x109c01380590b3e 0x20f4425800f0f5e)) (q (w 0x30aa07ec8f901fa 0xd1e02c81f1815e 0x5340ac88f917a1 0x1a3c4388347029e) (w 0x1042213c059004e 0x13a602c8457824e 0x9c1a6833f07d2 0x11b430d84e8869b))) (q (q (w 0x109c1a688f91bb6 0x382a013c02701fa 0x298c01340fd82ae 0x55e18480e0804f) (w 0x1640078027004a 0xd361848058804f 0x104a013ca63004d 0x109e02c834f024e)) (q (w 0x299418782af0159 0x2072056c059001e 0xed222ac7ff08aa 0x141c2138577815a) (w 0x9c47d84d90046 0x55c013805914fe 0x141e0128059001e 0x211465e8cff0b1d))))) (q (q (q (q (w 0x17046fb8cf68b83 0x18b43188925131e 0x324a2e0c59f063a 0x186e02c8617824e) (w 0x10445e383d50b81 0x4a46ff8a7b118e 0x4c419c8123024e 0x3c02c813310fe)) (q (w 0x10d430d8ab908d6 0x8c02c8133055a 0x141c213800f09b2 0x25bc59d4123804e) (w 0xab641a88371066 0x27e42c8853f12e1 0x4cc4da81310b3e 0xabc3cb45c180b2))) (q (q (w 0xabe00785c10f62 0xabc4258af10f8d 0xc743168925055a 0x10ac23684d509c2) (w 0xc3c09384111506 0x4c421a859f0612 0x8c02c813310fe 0x9c213800f09b2)) (q (w 0x3f2091c5070246 0x2b643fc40fd829e 0x116403f809513be 0xc3c070808114e6) (w 0x4d4011800f0612 0x48c582802700b2 0x1fe02c8133136a 0x1edc5ae84e115e1)))) (q (q (q (w 0x38422c84191006 0x2c1402c800f0612 0x3c09a802310fe 0x16409989b50246) (w 0x1e7c01e88028103 0x29d418480e108b2 0x8c582800f0102 0x1fc0918059026a)) (q (w 0x1fe1e38812807b 0x16401e83090799 0x1164389403d8246 0x10d401e40818e2a) (w 0x11643ff403d8a0e 0x4945224123901e 0xf41a480590756 0x116c2834125804e))) (q (w 0x552156c027007a 0x13dc217820507b2 0xd8c5d685190242 0x2a3465c868f14c2) (w 0x13428381350702 0xab40138059007a 0x9b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600871),(5,1139544861915488429),(6,98967590600851),(7,1499231),(15,69521130735134064464044180),(16,1035937327380496551),(17,12885680192),(18,14630510679),(19,16644636767),(25,36574175471426185154011161),(29,1094495120404078731),(30,16644685919),(31,13892935819),(34,7084337941660231131200),(38,136355751272543),(43,113261375897743),(44,1294431),(46,11677712430),(51,130869245464505973024653331),(52,1049465170840576134),(57,133605830647955),(58,626472622171607642006491922582),(63,1135024767666978911),(64,963883580424708124),(69,136905372827849),(70,1094503917570736158),(73,9335174031210683580598),(83,118211594150041),(85,118210788794503),(86,8043708214291827531832),(91,981897978934190108),(98,623992508823125513945502965814),(99,129207784546474),(107,113262180835386),(111,122407096840658888262115334),(112,117660227911766),(115,122407096840672632358789126),(117,129207784546506),(118,8966104026352293486731),(123,7637789802918334128274),(124,981871590655615111),(125,981886983952629915),(126,9298240006262598221958),(128,136905372541121),(132,8634058074443668545626),(137,117660630597718),(138,109411771653779054783848495),(139,3247018808627060531226),(145,1089988771393192031),(146,16644759647),(149,1135026966690234463),(162,247607957310063223079140941863),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,9335142504913780293838),(169,14905419600110310195234),(170,92918531571846),(171,117659959287894),(172,99515601338502),(176,37783396502000237560561704),(185,123617129618052973334986786),(186,8892398125847945208020),(189,9187577560622870315189),(191,118210789040295),(193,1396217599444312114),(194,1035923583082487942),(195,129206173704365),(198,891425031574052344718624047174),(200,113643491624267574021652505),(202,73451135939714570308608226),(214,11585118260681968443421),(215,247606446115881703097323814922),(216,562999985562935327),(219,38689869460746878073749542),(220,71032730812578761746538634),(221,4243161012353010024470),(223,837765199746654346),(224,1053937981860438154),(225,1053944578930204810),(230,1049465171377447046),(234,139104395698349),(236,129206173802669),(247,132506721837223),(248,133605092483219),(259,113261375897646),(260,134705946837192),(262,1427417850506677007530128195947216313386287135),(265,38689574254271261716135983),(269,5801338663746843266007961497813086),(270,9187573043277065298071),(271,11289920815357093109778),(273,134704335896755),(275,1099011913835569335),(278,837769598330101906),(279,1089973376620331187),(280,1089971177462849682),(281,1103514962096447634),(282,1089973376620322962),(286,1288077327485624345),(292,1121524415823773900),(294,1121530460318908568),(296,16645005501),(312,7707909931336253087401383312728142),(321,76473598089726430331855014),(330,2434136757675242939008448914014232),(331,2434136759790973803798492227059736),(333,139104932995265),(338,4722848403767928774703),(353,133604085973038),(355,576512435457507354),(363,117570471193471488694116358),(364,960671695881713977011655163933),(374,7084400972808057208860),(378,12952387614),(399,131955221250102),(404,4722929491651301171247),(405,32342234072448186699718682),(411,38689094508318756782202905),(419,133605092384863),(422,1531999),(425,76473524293741836458475694),(430,13893157023),(439,247615514129579598823825883142),(441,12175328519691929477130),(442,120410416455815),(444,8634116677871190270086),(446,1117025214578606280),(447,127008023134415),(454,8634062630277010899082),(457,13429788193594314154028),(460,1053962173397418079),(467,8855274911783164182555),(470,1058466322848006215),(471,15053052125886106165314),(474,1035947774887903327),(479,131955221004312),(482,12470404365078758055954),(494,8929210537655118545042),(499,1085496717980688557),(505,72544183235002223406456927),(506,118211594543305),(508,9187577560622870315190),(509,1360145915297783846),(510,1135026967093543067),(511,1135039056150757441),(513,1094495120404373705),(514,1121528812594921645),(519,113643749955257344492838937),(523,136904701501641),(525,133057014775922),(527,5571493222693997084703),(541,14698479773),(543,1135039063265132746),(550,16980181149),(551,1558361483170791515),(553,576512433712488477),(554,1089990970416447583),(555,14430126239),(558,8966104026352964985036),(561,194620672491619),(562,194621209395299),(563,1441220604597854264),(565,15705358563),(566,16242229475),(567,16242262243),(575,6775072554536879025069517389029418),(583,1044962122311188519),(588,132506990420141),(590,13577380165530571079721),(591,1621357445551800360),(592,36271648864090106494255138),(593,891425031574052344718489354278),(598,136904701386921),(605,11585118278274758623261),(608,74958013011091024360513565),(609,108202808927172076109348907),(622,1062978719843696715),(628,14430126175),(630,309519165997517728723721584674),(631,111829881547431942942285874),(632,1139547611097522349),(640,1139543212647915689),(641,9335151511563211866284),(642,139102651015367),(643,16644784223),(646,139104932528309),(650,1139547611097555113),(662,134705611301043),(663,9187573052623585460403),(676,9335147005214604058805),(679,63140926257734053179022700758591701058),(680,921139219441970303187357696050),(686,1049465171444646094),(690,136355885498548),(694,2596457948433337590067419230625852),(696,11843327642267988451354),(698,139104932929767),(699,8486484171881234047032),(702,1121529913448792245),(713,4125806661722910743014263376384913609589063714),(716,31435871654542306642878486),(717,837768498281513018),(720,28992077918),(727,14351864145614343323654),(728,120410415939723),(729,14647012050793696149510),(730,127242468005662085500534803),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,9335174031210683621558),(735,3449143),(737,409853407164358685),(738,3547451),(739,1950089428668399638),(740,3318025),(741,14315123789751604543522),(742,14647165183078376472610),(743,131953878229050),(744,4722789854223926640666),(745,3416349),(746,3547421),(747,1058466323049701515),(751,576512431430516758),(752,4722789871266356781078),(753,14794739135668052885538),(754,75262716653999869247299648),(755,3187043),(756,16443343048),(757,38689869442725882091987023),(758,139104933011640),(759,8966135553199758000274),(760,1787984033285242946),(761,63145347830456800377844448818769518618),(762,606654394809750490895757049882),(763,3318099),(764,307042983687456028022492430370),(767,576517383460937775),(769,3547439),(770,11326751249810657181730),(771,136905574113481),(772,10551947485560401289245),(773,3505174138220519301142),(774,8633913996085943459883),(775,1364621477110136854),(778,3547447),(779,128107534688415),(780,3383611),(781,128107534688351),(782,1139547611231748280),(783,487304290122605574901487157182466651111458),(785,8707921672962785788108),(788,711649014735487006),(793,4722789856972504293398),(794,3547457),(795,1824012830304206914),(796,1855553423341527065),(797,1035908187906162790),(799,1080944184179867760),(800,1837523629186318402),(801,1878064824006098994),(804,7342227529734657007690),(805,3514703),(807,3187027),(808,576512435457318943),(809,810742502202245148),(810,1094498968963309715),(811,76171477315288864562888904),(812,113260301787166),(814,3449175),(815,3514711),(817,264950604278852041168223092815),(818,1950089428668301334),(821,3514715),(823,1288077325875011610),(824,12765570287405265018909),(825,963853886832238615),(828,16175169641),(830,4722789854223926706202),(831,1121530463943016629),(835,810742502202261534),(836,284753715308032908034016755737),(839,129206509101195),(840,486447588594638895),(841,32342381646398029476257823),(842,932341339932188702),(844,16309305557),(846,108208195993507317894889510),(848,1085497268340605101),(849,13893189791),(850,35063091961341453690814502),(851,3449203),(856,12766115255396575436826),(858,129758144512205),(861,16712007873),(862,1878135743378858044),(864,453133812519817181160886452248),(865,14161633480),(867,4722929494952654913596),(868,837771247530205330),(871,8892199937224012447774),(872,9187347845151808798750),(873,129758144356491),(874,4722789853673566847002),(875,12765628835850292445263),(876,136905506611381),(877,133605831123122),(881,684627416971264024),(899,1058472916629209118),(916,98968060395688),(932,391843957598208031),(933,129206509478086),(935,819735405792378934),(943,1747451636638908482),(947,190773656559675),(949,355825057190371354),(951,11806492703664504242205),(953,9003105606939157643476),(955,16174915760),(957,1135006073687965820),(959,16712106177),(965,209465354231867),(966,116009685147786),(970,113261912399926),(1062,133605361377478),(1063,196819561537603),(1064,196819561537571),(1065,14430126151),(1066,3383655),(1067,3383583),(1068,2629919),(1069,20871241766),(1070,2941231),(1071,475425195965945745545563209750),(1072,11437373169657520209951),(1073,1288079525166702614),(1075,72846451533853885751083142),(1077,3449209),(1079,4722911482203211309112),(1080,14430101639),(1081,1094503917638443206),(1082,3383599),(1083,1666466566462398514),(1084,27717009502),(1085,131955221053470),(1086,1139544312226742453),(1087,1116992773347090489),(1088,230906032300088),(1089,3481959),(1090,9298244509316563935374),(1091,4722911475605470642232),(1092,157788307726395),(1093,7932964743439480750231),(1094,13893189703),(1095,127008023109834),(1100,3547423),(1101,1360143716006092842),(1102,9039999100585275711690),(1103,136905372336297),(1104,113812742398087),(1105,28723642462),(1106,3468199578132176691222),(1107,8855139778499468304443),(1108,13892698183),(1109,792347517355773034457530327096),(1110,166033168457775),(1111,86445796872624778605346875),(1112,166033436925999),(1113,11142887365099633491998),(1114,1094477525801844870),(1115,11437526296992653131814),(1116,11806492736650255753272),(1117,9187523510829667803318),(1119,837771247731761298),(1120,139104596893867),(1121,2629947),(1122,7896026205551489114135),(1124,105561438502976),(1125,139104396075240),(1126,1139547611231568050),(1127,9150404801458388541468),(1128,4722789856972772728854),(1132,3481935),(1133,571983915489858026226276548746),(1134,614073271440088721703345553438),(1136,209465555558460),(1138,3383643),(1139,2842939),(1140,3416379),(1141,2580767),(1142,37783211917454912755327005),(1143,864790096045736000),(1144,1134987379708313724),(1145,864771402066083904),(1147,28186771550),(1148,2072776),(1149,119861130412127),(1150,3481903),(1151,28521652262),(1152,235851083079711),(1153,19260629034),(1155,113262583488576),(1156,105563787100214),(1159,2629943),(1160,3505273222910215241753),(1161,1292563883072208918),(1162,2810143),(1163,1441222253865295901),(1164,1094503917571096746),(1165,3209985700644520189978),(1166,28413114401664562478006298),(1167,29058523174),(1168,10552402388157576249399),(1169,16980336840),(1170,3416445),(1171,3514655),(1173,7084265876919165763648),(1174,1062978718233223343),(1175,1139547611231699122),(1176,1094504467595583658),(1177,576496490458243110),(1178,3416411),(1179,14430126103),(1180,4243161012903638253594),(1181,1134993976173994014),(1182,1540282755446235158),(1183,136352327803005),(1184,1116998271308406814),(1185,139104932995305),(1186,139104932995256),(1187,9298280537558256320614),(1188,127008023109774),(1189,238046348001302),(1190,1117010363989803073),(1191,139104933011688),(1192,136352327802993),(1193,2744607),(1194,1441222253865263145),(1195,139104395829424),(1196,968375085223280787),(1197,113812742463627),(1198,252231818856939542),(1199,1135039057694302232),(1201,932353986195079302),(1202,9298276039463032791218),(1203,8486484121853924925523),(1204,1134992872366907451),(1205,70375052943420),(1206,576529478088925213),(1207,8486340029205837258813),(1208,8929061886975671803965),(1209,8523364149786775699590),(1211,13208413754460270542886),(1214,711654509138894875),(1215,8633787858466026315806),(1217,923337983531655222),(1218,423364206046470166),(1219,16174620839),(1220,8486340030308973068315),(1221,35063091961365645899743306),(1222,70375052664854),(1223,3481969),(1224,132506654941382),(1226,127007485706375),(1227,94905289007684416478355482),(1228,14020102025498287628317),(1229,13688002049638943612954),(1231,1121529913113469112),(1232,864792845160399020),(1233,8523413693231168536710),(1234,563013729458290744),(1235,8486484158686758821927),(1236,3121515),(1238,3468240117676453912601),(1239,1638557),(1240,113809588076679),(1242,10201325592),(1243,7600761188634916823101),(1244,1085484072120484009),(1245,8671005662968670707912),(1246,34760565381055563587575855),(1247,3800277004654618165270),(1248,70374046031894),(1249,16616688732437931716369072554770653190),(1250,2170465435547780508135207559380998),(1251,66526762246199),(1252,9298275992726473170974),(1253,3416435),(1254,35063091988392191936053318),(1255,173175161962518),(1256,136905506693301),(1257,1441222257891876893),(1258,576496490458243114),(1259,1053941280395296874),(1260,132506721984687),(1261,108202661326189092844003375),(1262,13651153631026661179442),(1264,8634112159971199967296),(1265,136902688047273),(1266,175930249584699),(1267,1121514518809747640),(1268,1116976274834137143),(1269,38688024574646132825997338),(1271,9150639005139001606187),(1272,1950129011758170168),(1273,11437445227251558113302),(1274,7084261363420645294102),(1275,1711498159119638588),(1277,13208332681418425950255),(1278,3121467),(1280,129207784136843),(1281,132506654941360),(1282,129207784038539),(1283,1441222257623441463),(1285,1139543212648317098),(1286,1666466560019808306),(1287,7084261359569871495198),(1288,13651108582383788974135),(1289,118211393175753),(1291,2066283061724846440470),(1292,4464359791307088150553),(1293,968389381894381715),(1294,3481963),(1295,2974011),(1297,11585073225236054728730),(1298,13651712112015071395890),(1299,3416427),(1300,139104060145781),(1301,127007486189710),(1302,1094503917571063974),(1303,132506990731465),(1304,190771374579741),(1306,247615514018881117781284241414),(1307,1058466323049865370),(1308,136904701452405),(1309,8486466149785069477952),(1310,1711436585461702716),(1311,7084252354570109820987),(1312,7084382990303170535576),(1314,118211393167510),(1315,1116998270905163831),(1316,1121528813870129327),(1317,1035946125621297352),(1318,118211393192086),(1319,7084382990303103352984),(1320,131954280882240),(1321,1094495120404332698),(1322,3449191),(1324,1121530463741853896),(1325,968390482010407111),(1327,133605092679827),(1328,113813010899103),(1329,1794248),(1330,981897980679020598),(1331,981897978665754648),(1332,69955552220664109067963232467118645286),(1333,131956025802831),(1334,136905573728361),(1335,1094503917638443174),(1336,1360119526213394470),(1337,963883581632667694),(1338,1080981572138434655),(1339,136905372827879),(1340,136355548954703),(1342,139104395583661),(1344,1139539913509036205),(1345,133605361377430),(1346,86441664356074460052430873),(1347,6862891406993494630427),(1349,133605831172309),(1350,129207314800838),(1352,16712106153),(1353,120410617782426),(1354,1288077324264357913),(1355,1094498968359362743),(1356,2842911),(1357,4612231017210527285304),(1358,1139543761263190223),(1359,12281397278),(1360,68725785501725),(1361,1099011915513651410),(1362,1053962173465329862),(1363,1441220604597829661),(1364,138554371817644),(1365,117570471175457090184601610),(1366,9335137998015349399721),(1367,13356005721448725102666),(1368,136905372786864),(1369,12802463775551140388886),(1370,238048294182938),(1371,12765628834200219279389),(1372,138554640253160),(1373,950361788171845811),(1374,13872496542763753201720),(1375,32342381659918175750930474),(1376,3948044634570608992298),(1377,10551960980964509982742),(1378,1040449725517127830),(1379,932353986195153054),(1381,1139539913509298381),(1383,10588913033502492188701),(1384,1035946125889749192),(1385,1035945575932575944),(1386,23287824478),(1387,127008022716551),(1388,1135039612953878729),(1389,1085494518957400233),(1390,1950127362490695709),(1391,27918336094),(1392,8560329705972183711912),(1393,25569525854),(1394,576529479565672542),(1395,15200693646216236204092),(1396,4722789852024635015190),(1397,1441214007528054809),(1398,136905573802167),(1399,12322906978081263181894),(1401,38690090763120168722120729),(1402,129758144315435),(1403,16712106041),(1404,4722929492203003142173),(1405,14430126215),(1406,136905573720217),(1407,13893189767),(1408,15906537672),(1409,481935193209561114),(1411,13208413754460270772294),(1412,129207784259659),(1413,136905573720243),(1414,136904701657257),(1415,9187577560622870356153),(1416,1058472920723611849),(1417,119861130453138),(1419,7896044219949998620695),(1420,1040455772629557383),(1421,136905574195431),(1422,131955221282874),(1423,1085496716705767594),(1424,1558295503815794719),(1425,2454431560583041301546289728946210),(1426,63144820480378256494269466650385809442),(1427,76473487400253688167121097),(1428,113812742463647),(1429,94904624852840169098043423),(1430,601692661014597149105469227034),(1431,963870386016215063),(1432,176473696845846),(1433,2398346976348290105366),(1434,123617277192009961460531234),(1435,63145348290971402350547985950191345693),(1436,1711502557166149692),(1437,1711436585998639164),(1438,9298276039463033012434),(1439,28455207006),(1440,1121529911972372658),(1441,76171292834334579537576138),(1442,2596457946922180315549132560752669),(1443,1121529914053157077),(1444,1292603470189002812),(1445,601707171482019217629267410998),(1446,1121529913046163637),(1447,4722929494952654675997),(1448,1121523315976511662),(1450,70375052943416),(1451,1085496717980852429),(1452,76171477315273469722001586),(1453,1089995919091949766),(1455,16175169729),(1456,131957099675727),(1457,8377239354493023089999500712058906),(1459,29058523178),(1460,1135044011470176487),(1461,16175136961),(1462,76171182131347190535807180),(1463,94905289007702009469853725),(1464,1292603466162077752),(1465,132506923172013),(1466,576529479565320221),(1467,563016481592844317),(1468,98967590625448),(1469,7637771786870221488182),(1470,14429634643),(1471,157236269932573),(1472,14428987415),(1473,1666466567536140370),(1474,13318846477486608433158),(1475,1139547611231781052),(1476,132506655056073),(1477,136905573703833),(1478,13208337187768711700559),(1479,1558295504352436253),(1480,118211594018951),(1481,1121523315976560841),(1482,576519582283087951),(1483,9335169527061702738093),(1484,139104932503705),(1485,14020102025498824941675),(1486,14429085767),(1487,12766115224610048393287),(1488,1089990971021230278),(1489,1085494518957547718),(1490,8966203116541158547657),(1491,16174129257),(1492,1666456664482406450),(1493,1121523315976626377),(1494,132506990485703),(1495,76171477315286115515269330),(1496,1094504467595583690),(1497,1139544311555875029),(1498,1139544311555596466),(1499,1085496717980950733),(1500,108206793631067478386597926),(1501,1040449725651370188),(1502,68725785501755),(1503,127008761258150),(1504,157236001693727),(1505,8966180598543021719758),(1506,138555177189608),(1508,9335137998014275797193),(1509,1396214294534086678),(1510,5132051339918259620950751416254652),(1511,11806479223652350386217),(1512,9298276039463032750258),(1513,157235464626202),(1514,9187573052624927908041),(1515,1089998118048161993),(1516,1135044011537342695),(1517,1135044011537342665),(1518,132506923630797),(1519,1135044011469906035),(1520,9298280542511964815540),(1521,157236270161951),(1522,11142315362309506523183),(1523,1139547610493149365),(1524,9187573052624995147950),(1525,136905372795049),(1526,136901546647657),(1528,1058462474557808840),(1529,136904768413865),(1530,76473745663672971553325268),(1531,864788446912536744),(1532,7637861869308599156870),(1535,129758144053347),(1536,1896072624640639014),(1537,16980451527),(1538,8670987639222433071242),(1539,13651113095330338922551),(1540,1139547611030405333),(1541,9335169527061300125869),(1542,9298240006267967594703),(1544,1089990971021189321),(1545,8670987648569691291822),(1546,129207784562827),(1547,127007486197961),(1548,1657391190910009447),(1549,13208413748962376736809),(1550,8855486620551492485288),(1552,1121529913046376658),(1553,8486321992267675230262),(1554,1094495119531794579),(1555,9298280541963685560521),(1556,9298280541963685626060),(1557,133605092409491),(1558,9187573055923731357870),(1560,10551947485560669921311),(1561,76171219020334487643455687),(1564,157783945355290),(1568,1044962121035997319),(1569,127008023109779),(1570,1044962120431968425),(1571,136904701452486),(1572,136904701190297),(1573,1085494518957547689),(1574,118210788909194),(1575,75262716658506217787998361),(1576,954876934147391623),(1577,132506990272685),(1578,118211393167499),(1579,1094492920844198035),(1580,1396198901371297842),(1581,3800457156886587105305),(1582,463924642386993199),(1583,9335169524304802873450),(1585,98416425255046),(1586,8966135548799832473746),(1587,1094498968963571890),(1588,1094498968963571893),(1589,16616688737389691836617105506075492358),(1590,73450582456316567458594962),(1591,8523413684433464967302),(1592,71947061667895796566174990947026485266),(1593,1630427866859126826),(1594,235851351318557),(1595,69823804979450584575099014),(1596,486447588594540586),(1597,4722848403767861567517),(1598,1040455773166624934),(1599,1612398074918617126),(1600,1040449725651321031),(1601,69823804979453883109982342),(1602,1058470171944542378),(1603,2089335797133173826439968242941962),(1605,111829918476942290041921591),(1606,129204025663563),(1607,11437499272096421175334),(1608,616566986089566322714534617262),(1609,128107534688406),(1610,188572083085343),(1611,8855139785649448001595),(1612,127008760782983),(1613,562985691509047338),(1614,986390583579992199),(1615,1121528813870399654),(1616,8966104026349072146571),(1617,131955221332032),(1618,16711614581),(1619,131951864963100),(1620,139103724757191),(1621,563013729458257949),(1622,131956026753114),(1623,138553096478876),(1624,8633787863964255625246),(1625,7933045807683017572498),(1627,108203104088588605979025455),(1628,129207314800782),(1629,1139547610761617589),(1630,9298239962829606625341),(1631,9335174030106943537182),(1632,136905372410025),(1633,132506721837225),(1634,102814940921886),(1635,188569398624294),(1637,1139544862318485692),(1638,1558304301049831450),(1639,599232500292500700848365093064),(1640,108202698242195238399959087),(1641,13355929156955920621615),(1642,131951999180830),(1643,9150666051479267508390),(1644,126457662546022),(1646,8707921672960638042284),(1647,8855419025868774957083),(1648,316949224343168704206558650393),(1649,14020088512500852023325),(1650,9298240006267967209642),(1651,9150675058121249792105),(1652,1116991675178483832),(1653,9298249001915302977622),(1654,13355924648408021327914),(1655,129207314800775),(1656,9003105606937009922230),(1657,139104396075184),(1658,13651113095330339184727),(1660,124806650757288),(1661,132506654875817),(1662,1135041812513841332),(1663,9298249016208954138736),(1664,9150404784419448447030),(1665,614091710621479308325842731142),(1666,8707921662516351344815),(1668,1099011914909573335),(1669,133605361377415),(1670,355810211635912726),(1671,9335169527061367193780),(1672,139104932765880),(1673,563016481593081916),(1674,132506721984681),(1675,8486430102296889712670),(1676,1094501713648107550),(1677,1040418382992457758),(1678,11437499272096421175318),(1679,136905372541104),(1680,127007486189727),(1683,69518842685763405895426071),(1684,8486430115490425069607),(1685,136905372475561),(1686,981870484633411611),(1687,238051448545327),(1688,233653402034223),(1689,139104932962536),(1690,10552519480648845975583),(1691,75264524642109965081100456),(1692,3039519),(1693,15385066492666975608861),(1694,481935193209561117),(1695,1035926881885814886),(1696,3800452647788864593942),(1697,3800452647788864593945),(1698,569508638951742732826738876463),(1699,576512432504389670),(1700,4722830405312002252842),(1701,9150620988537844391975),(1702,10552591539343201099835),(1703,1094502817254269129),(1704,1094502817254269082),(1705,233104854622302),(1706,166037731794982),(1707,11806492703664571342873),(1708,11437247068317056942099),(1709,1292583126337576989),(1710,132506923311277),(1711,11142887389289425362991),(1712,136355549028417),(1713,5111781284323462942300635015077953),(1715,118211594313875),(1716,6604510890821396422682),(1717,190771374809119),(1718,136904701452472),(1719,8043708243427744768027),(1720,13208337187768711438383),(1721,1360120626530344987),(1722,1914089222441812010),(1723,136905372786872),(1724,1094495119531524243),(1725,134702188298408),(1726,1058470170803527819),(1727,9298275991627162460221),(1728,132506654736553),(1729,1121530463808970936),(1730,62128715735100),(1731,423364206314905626),(1733,175930249584700),(1734,38689869402176441069002778),(1735,136905506619573),(1736,136905506594969),(1737,13208332681419566997542),(1738,8855491110951476633678),(1739,9150512902143969075257),(1740,1080962878159519856),(1741,5111783787106199810167836115632335),(1742,10552402388157844684859),(1743,98967926169768),(1744,128105185681579),(1745,86446239594516632696471611),(1746,86446830016428881285464155),(1747,1139535513248047272),(1748,9335151511563211907253),(1749,8966099522201434030248),(1750,8855491099955487432747),(1751,10552672604137701728315),(1752,10552672637127211860092),(1753,1288072928096935965),(1754,1090003616814358729),(1755,138554572914812),(1756,86446830160559466013868126),(1757,1139543212648046761),(1758,981883686357368922),(1759,139104932520117),(1760,86441664482177448642060313),(1761,10552672603038190100511),(1762,940910601039015841513018605628),(1763,71032730817082911062605962),(1764,76473745663672969002844328),(1765,76473450479738993033724076),(1766,9298140900131283918875),(1767,932353985121140783),(1768,4178562653427602455024767401844762),(1769,86446239810705911779672142),(1770,10552519497145681133599),(1771,9298212957725321977899),(1772,86446239585475346231975958),(1773,129208120172751),(1774,114856808282398597606752316),(1775,175929444278328),(1776,175929981149239),(1777,130304208887976),(1778,10588854486707537928221),(1779,9297861642867312123931),(1780,1914096369670127719),(1781,10552672637125332795516),(1782,594277112915047844012515917918),(1783,1540348726613663766),(1784,94907281256061970101428255),(1785,8486484144393913065499),(1786,14057400854653660782623),(1788,14020102025499160445013),(1789,708174244883314844923282972703),(1790,10552618580187787690063),(1792,86446239585506684662407199),(1793,1414224295265525810),(1795,981871590654828571),(1796,10552519497145816154170),(1798,60154341881823189201315906213925740586),(1799,120410416210059),(1800,74962367019223544285446278),(1801,74962293200719308108980422),(1803,8486466157489234174016),(1805,118211393020039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf40138d2100b1 0x4a421583a8855b 0x10d419d8059167a 0x182c04a80e0855f) (w 0x8c007820b116a 0xaba1e3c059026a 0xf401382ad08d6 0xcc38d42af8a0e)) (q (w 0x4c41738cbd0e2a 0xce02c81350046 0x2bfc0908d79029d 0xe0465c8b6d0d1e) (w 0xf4013833900b2 0x10d402682af0a0e 0x358c422404d8a0e 0x28f2090c813106e))) (q (q (w 0x4a444242af85ce 0x10d401e802700b2 0x339c0c840278a0e 0x14fc6758cff10d6) (w 0xcc18c89a50c5e 0x4d4011887f0b3e 0xce00780590266 0x4820c8c1291971)) (q (w 0x4cc09a80230066 0x1304421403380b2 0xcc4258723107a 0x26d41568191004e) (w 0x49401e8507086a 0x4d401181330262 0xfca013c04d00b2 0x15dc2708b1b1786)))) (q (q (q (w 0xc6431689250b22 0xa1c4d2853d0b3e 0x3c532813314ce 0x8c09880b705ce) (w 0x9c0958059026a 0x269451c8d288067 0x11643cf82871222 0x1fc0708a7305ce)) (q (w 0x26d419f8a830102 0x4c400784330862 0xc2409a80230266 0x9c02c8127061e) (w 0x320442640338066 0x1e8422c879e807b 0x22fc29c404d801e 0x4862aa83cb0afe))) (q (q (w 0x11c0628c5b0c75 0xe5c53083a90586 0x8c007812108a2 0x26d40988caf026a) (w 0x11ac1a380590266 0x9c019887106f2 0x49c5ab8a4c818b 0x31434780fd029e)) (q (w 0xcc02c8871069a 0x2e6c38e40c5868e 0x18b41738cbd124a 0x4c42cf831d134a) (w 0x48602c81350046 0x16400780c502ad 0x10cc22e40c5804a 0x4843d841258862))))) (q (q (q (q (w 0x16041e3853d04fa 0x10ac1b1853b0a66 0xea41d5846b0706 0x30a40948c51082e) (w 0x10cc0c8800f14c6 0x16409989b50862 0xcc0628125004e 0x2a4452785348067)) (q (w 0x186c47c40c58afe 0x154c21a857b11f6 0xe92090c033004e 0x105c1b1846b099a) (w 0x934062859d11f2 0x16409981350af6 0xcc0138553001e 0xd045d040338242))) (q (q (w 0x2b44230848107d2 0xe641f98bd9076a 0x2f1424a812b08aa 0x1224209412191f6) (w 0xc3c09383b519ba 0xa1c47d80ad0612 0x4cc4da800f14ca 0x48402c81350046)) (q (w 0x164415584e102be 0x2154492857f1522 0x2694315862d0a7a 0x32bc5e282e7154e) (w 0x4c405b859f0256 0x26d40078a65050e 0x16409a80230266 0x23e45eb8576815b)))) (q (q (q (w 0x299447d8287015a 0x26d409a8023001e 0x298a056c0590266 0x2b421a8bc50c2e) (w 0x5a448840b780b2 0x1d643fc87f309da 0x24941d985910fc2 0x29d42a285470c5a)) (q (w 0x2f6c25589a50632 0x48c53182e7050e 0x2dc040807f009a 0x8c098859f178a) (w 0x16409989b5026a 0xcc01380ad086a 0x13a436186a28047 0xcc02c80231822))) (q (q (w 0x9402c800f02ae 0x298c1b1835c801f 0x10d402c8033178a 0x3e0138023001e) (w 0x12942468193113d 0xf2c56840239a6e 0x13cc3114025968e 0xce523879a804f)) (q (w 0x1362d485a31089 0x20fc4018ccd1041 0x1fe6f3882080b3 0x3332040c3970711) (w 0x1f7c2d180db15aa 0x1f4438787d70f9a 0x2b600787dd0f66 0x19b205bcddd1031)))))) (q (q (q (q (q (w 0x108c05b4121956a 0x3c492893500b2 0x1f546a0879a80b3 0x2372091c00f0e62) (w 0x16945a24125801e 0x333438e412b89c6 0xafc16e87130e2e 0x37642ec88e9126a)) (q (w 0x1d020b4c00f1a5a 0x1cd439f87030256 0x362a095c00f0e72 0xab642b862b12d2) (w 0xd1e2d185a51085 0x2b8c13885a50ff9 0x2632138c00f068e 0x2e5439f434d801e))) (q (q (w 0x108a1aec7390e6a 0x18ca1bcc00f01ca 0x1ecc374808f050e 0x3c1c4c13b0272) (w 0x218c54c83788733 0xedc1a6835c876b 0x12c42068087127e 0x2ae44d783631926)) (q (w 0xedc1da43c78276 0x208420683cd810e 0x26bc1b18c930e8e 0x2c921e3cab9078e) (w 0x34bc33643f385a6 0x1ea42ff882e884f 0x2df402c4455801e 0x2f4c3984059810e)))) (q (q (q (w 0x2f4a22cc97d13ca 0x20843e88d2d055a 0xb7448e42ad8e72 0x116e1b6800f01b6) (w 0x206c38b84e315f1 0x28f222ec00f068e 0x1b142648ccd0572 0x228c43c8a1d0cd6)) (q (w 0x3c27185a51aa6 0x1f4416980b68573 0x3c6b48b2c816f 0xe6c34c8450891b) (w 0x1232260cbc308d2 0xb7409a87cd0b4e 0x1fd409887131ade 0x31cc63244c99006))) (q (q (w 0x2e5456f83b7144e 0x3c159836d0352 0x136606d848c899b 0xc3c02e84cd0e3a) (w 0x1336169800f061a 0x1e8c2d0828915b9 0x1c5c40f830d09d3 0xacc056800f099a)) (q (w 0x1c743b38670815b 0x116a266c00f0652 0x141e3eb870f0352 0xca43e844cd899a) (w 0x2b441db84cd1032 0x13240f880ad16d2 0x3c657830f00ba 0x169c28387d0815b))))) (q (q (q (q (w 0xc3c02e84c9015a 0x25a448e40ad801e 0x1f7c03f8dd706da 0x1324056883f1042) (w 0x3c159830f00ba 0x2fda056c1350262 0xdf426d85170966 0x11441cd839717ba)) (q (w 0x32bc2608ad107d2 0x2b40988303061e 0x10440438168815b 0x18843358671076e) (w 0xc0410389970352 0x35bc3fd81b10f9a 0x200c3fa87350e26 0x25f42464169801e))) (q (q (w 0x6c605685a705a6 0x19b431a889908b1 0x25f40d887d7199a 0x34d20d8c0ad02d2) (w 0x3c696899711d6 0x5a40d882ac8653 0x109c66641b1815a 0x168c24642ad92fa)) (q (w 0xab438e883d05ba 0x265c38142ad92fa 0x22642e28db917c6 0x2b441db84230cda) (w 0xacc4be82ad16d2 0xc041038caf02d2 0xab600780ad0362 0x1ce440c83290e2d)))) (q (q (q (w 0x6c41808207055a 0x22646d741b1815a 0x1fc41f8ccd0cda 0x2b40b481b11042) (w 0x33e414c831082d3 0x73c19381eb0afe 0x136c28b84b30a56 0xe5c5ee837d09aa)) (q (w 0x2b441f484510736 0xacc65781690982 0x2a645904169815a 0x222445741b197c6) (w 0x3c40187f50f9a 0xab60078bbc840f 0x15ec0cc85570555 0x24fc2ae89e71a3e))) (q (q (w 0x23c1da898d076e 0xab439886eb0f36 0xc2c4d78139174a 0x23c1a64329801e) (w 0x1f4437987a30b4e 0x4e418583290e72 0x14ec26780408653 0x2bec13a8bad11e6)) (q (w 0xd9c1db8411081a 0x176449a8b2106f2 0x297c156873117c6 0x24944fb8bac884f) (w 0x2794043862d0826 0x1f4416985a711a2 0xc4402b84270e72 0x26bc08682b30652))))))) (q (q (q (q (q (q (w 0x2d044254057801e 0x32cc3bd89c700de 0x3c18581fd0f62 0x5745f98b58821b) (w 0x434188820504ea 0x15745d6851909ee 0xde41db8411081a 0x3945e985d9126a)) (q (w 0x15c41087470fbe 0xff45d282b3040e 0xf1c4d78139088a 0x4ec0b48449015a) (w 0x155c58d405782d2 0x4361db8b94815b 0x2b420b4c36d1239 0x3332086c803021a))) (q (q (w 0x35ac1bc42079532 0xca60078d4884eb 0x363a1e3c00f0ca1 0x109e10086cf0da2) (w 0x9d222cc39b06f9 0x61c3bb4275876e 0x363c67c44c9872e 0x13541018201065a)) (q (w 0x2fca266c39b0eee 0xb4c6e245078966 0xdb415c45398f9a 0x15de3ec87d70573) (w 0x2b7c4928539177a 0x167e02b800f068e 0xae638f82b90e39 0x2da2b6c00f0ad9)))) (q (q (q (w 0x15c2cf87d10f16 0xacc09d8270816f 0x136616e84d884e3 0x9c426c813b0571) (w 0x9c605b8057068e 0x11722cfca1d0229 0x2dc13888190276 0x249459240b780ae)) (q (w 0x9c62d08adf0c6a 0xb4c3ac87e10fee 0x1ff43e68801001e 0xa24233445d868e) (w 0x1d0418687ab0b83 0x1f64169848d01ca 0x15c1a385a10c6a 0x1c441f9460b801e))) (q (q (w 0x136438787190e0a 0x2b7c49285a10c6a 0x3c3058057068e 0x1f9c3b284ec87e7) (w 0x21444278b2489db 0x11d45e784ed092e 0x2ebc2278b4289db 0x4c41f9444f801e)) (q (w 0x1cc404684ec8c37 0x163c072854d0a96 0x168431a848d0b22 0x23dc52a8adf124a) (w 0x117c58344ed801e 0xedc2068b3d0682 0x1cc422783790faa 0x112430d84ed05a6))))) (q (q (q (q (w 0x2dc30583f3088a 0x23dc52a8adf126a 0x29e40078057068e 0x1c0a1f9c05708ba) (w 0x136449a813506f2 0x130456883b715be 0x2dc02b8347195e 0x8b205bc00f07e6)) (q (w 0x4ec05b444f87ae 0x117609d84c0816f 0x9c205bc0b707e5 0xb4c3b088150fca) (w 0x207c40d8347001e 0x2a1409e86f284e3 0x1ce409d800f0e2e 0x226417f87a3026a))) (q (q (w 0x9c43e8800f0b42 0x2de05b8057068e 0x111422482490af5 0xb4c2c7853d0493) (w 0x249429c85770572 0x2dc02b8adf09b2 0x26bc2604271801e 0x9c605b827117aa)) (q (w 0x1c3c52c82d31671 0x9f445c42b9995e 0x3942bf873107e7 0x18d42c7848d0a7a) (w 0x3c56f89250b42 0x1044043885e891b 0xb4c3988379076e 0x136415c8131091a)))) (q (q (q (w 0xacc56f8925126a 0x15c05b8271001e 0x1ff46e887fa84e3 0x1c7c6d6845a8573) (w 0x15fa22dc2b31072 0xfce2c7853d07e6 0x14ec246c06f0d91 0x2962276c41113ce)) (q (w 0x32bc4be8ad10bea 0xf342ae4539801e 0x169c3ec43cd9926 0x15c138854b8b4a) (w 0x163a2a6c30304e3 0x4ac3bf853d1bea 0x167c334412b801e 0x116c38e8ccd09c6))) (q (q (w 0x25f409582b905ba 0x1742a680570982 0x3c13880b70602 0x14ca095c2710276) (w 0x14d215cc57b0912 0x19b422f85c51be2 0x3941b68ccd0d26 0x167e65887408aef)) (q (w 0x14cc29a82a1089d 0x1c2a227caed0afe 0x1b7417f85f5811e 0x4f41db8703076a) (w 0x32bc29c8ad105ba 0x2dc138812b0a9a 0x2de138813b00ae 0x17409d84c108b5)))))) (q (q (q (q (q (w 0x16943fe82710602 0x4ae0078057016e 0x2b446fe83b71bc9 0x1ff41598caf0e3e) (w 0x4ac09d800f00ae 0x2de13880b70b4a 0x32b2095c2b90819 0x15c6db80b700ae)) (q (w 0x136026884a80af 0x1f4205bc6d70e7d 0x17fc02e42719b3a 0x116e1b68aae8573) (w 0xb4414981a913d5 0x35bc38986ef0ff6 0x23e229cc7cd1002 0x15360938413069e))) (q (q (w 0x3c5ca86710e39 0x104405a8c648c17 0x24d4305461b83e2 0x2062305c00f15be) (w 0x182c3e8871718f6 0x1534235861b076e 0xacc187805d0a72 0x4cc00780570896)) (q (w 0x25f46668d4c8a73 0x21c49a86b08c63 0x35bc39a834d15be 0x368a31dc00f0fea) (w 0x228c49a89270c62 0x15c225863b15be 0x177a29cc00f0a72 0x380420846319a5a)))) (q (q (q (w 0x182c66683b70e7e 0x249c56f893512fa 0x2f4a305c00f1146 0x182c49387391a5a) (w 0x2002305c00f1146 0x5a231dc7cd0b56 0x20f44f780db05a2 0x3c15985ab0e46)) (q (w 0x6a41b68e0c82d3 0x1f5c30188d9143a 0x1c3c338866d0cd2 0x3c02e81690faa) (w 0x207c2d587d08c7b 0x18f41db861a8ca3 0x112c187854d08d6 0x35843ec454d8566))) (q (q (w 0x81c3eb461b92a2 0x2aa103c16917c6 0x1041eb814d06a2 0x7ac0f985330a6a) (w 0x1464021813f0b2e 0xf341038a7d0a26 0x3ec4a0897d08d6 0x194430d854d1712)) (q (w 0x112c47c85390c76 0x2041598057088e 0x10e00788788083 0x14ea040c87f0639) (w 0x3ee2088c6500de 0x2de0078379016d 0x81e00789130231 0xc3c19f830d18ed))))) (q (q (q (q (w 0x11a456b839b1766 0x185c46543519786 0x377c453831886f3 0x214c4bb453990fe) (w 0x1e6c338816d076e 0x1f543ee870f0fb2 0x2b7c49a8539001e 0x23dc52a85a10c6a)) (q (w 0xde4099830d001e 0x110c187833f00ba 0x15c0208351088e 0xde447c4351801e) (w 0x10402b83510c36 0xc6414986c086a3 0x1c0c3a282d111ba 0x1044043885f0bc2))) (q (q (w 0x24d431a8423076e 0xacc1f88adf0b42 0x14e61a8800f12fa 0x232c47c84a70799) (w 0xd4429c861b1282 0x15c225804100ae 0x1fd41bc8a6a86a3 0x324a1e6c05711f2)) (q (w 0x29ac00788cb083e 0x1c5c16883cd0e72 0x1f4432888f90896 0x10402b83510fea) (w 0xf36165841e86a3 0x87429a826d0189 0x23e42558c9308d6 0x3162a9857b0bda)))) (q (q (q (w 0x2c3a20fc05706a2 0x16b44f845398aa6 0x1cc43a0866d05a2 0x25f41da84230e06) (w 0x2dc456143b5801e 0x206c39c82d10b5a 0x49c1da87d10e2e 0x23e42588c93010e)) (q (w 0x17b413e85530af6 0x157422583b7001e 0x15ec2f6841f0a72 0xd4602b83510aa6) (w 0x1ff441c85770e81 0x2e2447c43b59036 0xb0229cc057083f 0x22642e28db90352))) (q (q (w 0xacc4be84230cda 0x23ac160454d801e 0x6a46968d350c2f 0x4d42a688190e72) (w 0x14d4299820b076e 0xc0402e853908d6 0x8b229cc00f06a2 0x15362088537014a)) (q (w 0x2b0233dc8f900ad 0x16a43fe46938352 0x16a441c469f9002 0x16a440d46a3907a) (w 0x1bc05c46b1903e 0x104457d85370a9a 0x3c4be82c68a9b 0x1ae431887388d73)))))))) (q (q (q (q (q (q (q (w 0x15dc3a24631801e 0x16a434f86a3103e 0xd3c20980870c62 0xf5c116853508d6) (w 0x1741da854d076e 0x3c6d482b30602 0x15365dd846a876b 0x19ec09a82ff0769)) (q (w 0x112c1a880570a72 0xc0c1a843b580ae 0x1a4c23f873c8a73 0x374c08d81a906da) (w 0x180c44c88d91b4a 0x25f4211866d0cd2 0x229223fc00f0566 0x1bcc0d4816d011e))) (q (q (w 0x206440b87390f46 0x11ac07d83b708fe 0x14e433d8b89027a 0xacc1a8830100ba) (w 0x11fe1a882ff001e 0x1fd22a6c54d01f5 0x1d022bbc6b90c16 0x2f4c305c7450b52)) (q (w 0x2dc4be866d1132 0xedc2bb869f0d62 0xbfc19c82b30a9a 0xd4423f85390cf6) (w 0x112c02b83b50ab2 0x2acc05b43b580ae 0xc9c67940b7801e 0x3c1598dec88ff)))) (q (q (q (w 0x104c00e8c6e8aef 0x11a4318c34f177e 0x20d42d488308cf7 0x5b428787aa8d27) (w 0x176c52a84870902 0x21c1a0845f023e 0xacc208840d01f6 0x25f43498275001e)) (q (w 0x19ec2bb86b10c16 0xc0402e88f90a72 0x15c1a883b508fe 0x2f2419f40fb801e) (w 0x3ea13ac4f3179a 0xd4417f80570896 0xed64be82bc81f7 0x122419f83e90819))) (q (q (w 0x2e1c235839b0956 0xa8467c8da70016 0x17b42bd8a91089e 0xacc1a880fb0aa6) (w 0x229c3ec405780ae 0xd4606d8b6281f7 0xd42227c1eb0409 0x23c4fa4351801e)) (q (w 0x143e00787310f36 0x1b7229cc00f12d5 0x16ac3ef45778bea 0x2a7a2fac93f1096) (w 0x18ac3cc88e5156e 0xa4c0078aa7138e 0x1c343e387b30dd2 0x1ae63db87c10f92))))) (q (q (q (q (w 0x14e4287c50f0dd5 0x1ae42fa8309060a 0x2adc3a246bf80ae 0x23944008723107a) (w 0xc744c1862b138e 0xc14287800f10fe 0x15c35c86bf0612 0x1cba287c4510bea)) (q (w 0x1edc3e0870d1a7a 0x1afe69d8ade8d73 0x1f343eb870f0e62 0x271c6bf46c1801e) (w 0xc1436085391306 0x4cc35c800f0bea 0x143e02b84510a1e 0x1a642068c3315a1))) (q (q (w 0x32bc287833d07d2 0x1d1c5678dc2867b 0x1ae64018725107e 0x1b263898b950e39) (w 0x1d1a365c9b71005 0x3c173883f0d7e 0x2b7c02c85de8d9f 0x1b1c38e4059801e)) (q (w 0x16466f80d30e4a 0xaba02cc00f024a 0x1ecc3e1845b1352 0x1edc3e087c90e1a) (w 0x233c574870a8d8f 0x1b0402c86cb0d9e 0x89c00785f50612 0x117c043820b0d8e)))) (q (q (q (w 0xfb434c84110a6e 0x15c19e850f07d2 0x89e22c8a4a80b3 0x3c3d9896d0e19) (w 0x2b4219ec0570f92 0x17d419e450f87d2 0x180c57a81e2867b 0xe6c1cb85f50b42)) (q (w 0xe5c49682c3001e 0xcf465784510736 0x32bc02c84c10a1e 0x207c18284e880b3) (w 0x1eec41085f5001e 0x1643e8871700ae 0x2adc181872e80b3 0x1edc3dd8adf126a))) (q (q (w 0x3c02b870d0f82 0x15c3e487c70b46 0x2e3c364433d80b2 0x3c1ae8adf126a) (w 0x1b1e5188b8e89d3 0x1d1a026c3470099 0x200c392883f156e 0x16417e833c8d93)) (q (w 0x108c1db8ad0867b 0x1cbc0698adf126a 0x3c026870d026a 0x15c02c822705fa) (w 0x32b4657833d0982 0x32bc19e84c1044e 0x15fc13e8aa680b3 0x18d4362858f0a7a)))))) (q (q (q (q (q (w 0xb9c210866d11ca 0x1c343d9836d0b4e 0x1eec3db87c10f92 0x43441f433d801e) (w 0x4745c083a0821b 0x19b4334889911b2 0xc2427446cf8842 0x1f42368cad1076e)) (q (w 0x1b44410871712da 0x2b441db833d001e 0x32bc02c805716d2 0x1f3457787d68da3) (w 0x1b1c39846d7801e 0xc2435c85a70e1e 0x169c3e846c7876e 0x1b4436386f19042))) (q (q (w 0x2b441db8057067a 0xcf602c8caf16d2 0x1c343978d5b1c11 0x2e3c39a46c78f76) (w 0x2e3c39f46d18e26 0x1084368836d0e3a 0x2dfc39a4709801e 0xbac0ed47158e26)) (q (w 0x12cc0f38687033e 0x1cf4396851b02da 0x15dc08e41db884e 0x180c44c81db16fe) (w 0x11ac5a687090cda 0x350c37941db801e 0x76c40b87a30e72 0x4f416186c705fe)))) (q (q (q (w 0xedc19e8301026a 0x2da41cd839d15a2 0x32bc02b802508a2 0x2d82012c00f00b2) (w 0x18ac472842106da 0x76e00782e70636 0x1c52175c3091639 0x1f346ca86cb1692)) (q (w 0x1af4316433d8a96 0xb9c1db831b0256 0xcf46538a5103b6 0x15c17586b90a96) (w 0x2d3a095c059004a 0x1f4440c881b0de2 0x9409588210e2e 0x3c2a58ade8257))) (q (q (w 0x21142d6810c83b7 0x1c2449a81db0fbe 0x32b456883b705d6 0x9465780570256) (w 0x144412184a0821b 0x263c0b285f30b16 0x26140d18935124a 0x23c6c385d90bba)) (q (w 0x1cd43cf871501a6 0x1fec6ca87fd0dde 0x4ae00787590e26 0x20e43a08cdf0655) (w 0x329c1d981db801e 0x1ff42d2812a8487 0x15ac35c82ff0486 0xc041618cad08f2))))) (q (q (q (q (w 0x16942c5412b827a 0x1c7a121cd950ffa 0x90c27485a503b6 0x36dc38488e50d8a) (w 0x138c2d28ae483b7 0x76c41088191036 0x2964568853d076e 0x9408681350256)) (q (w 0x960078059195e 0x1ddc2598187089d 0x1b0c5ee84cd09b6 0x143c228839b15a2) (w 0x16465780250982 0x1f54194879a821b 0x43444e8a588257 0x143c36184510736))) (q (q (w 0x16401284c115a2 0x2b6419f4025995e 0x32ca02cc4450892 0x164012410d9ace) (w 0x20044e3879e80b3 0xedc3244187801e 0x76e00784110826 0x90e3db8b950f81)) (q (w 0x104c1a080810dad 0x21e4315898d010e 0x3c2fa8b3f11b2 0xc14098835d0272) (w 0x2cf41db8243004a 0x1642fa846b0d32 0x61c3e6424380ae 0x112461389ae830f)))) (q (q (q (w 0xbae5ca84548587 0x90e01282c30485 0x87c24d81cb0c09 0x8dc2b98ae50b1e) (w 0x18429a8bd10a7a 0x16fc45b82650416 0xa240b689250d6e 0x1e8c56f887911ee)) (q (w 0x207c1838789060a 0x20843b088150a3a 0x1bc440b87d10f76 0x11ac12182c3001e) (w 0x166012805700b2 0x1640e5c13b0049 0x87e2ff87a280b3 0x116c2c5849d02c1))) (q (q (w 0x23944c78a1d0d8a 0x15b421082e50cd2 0x58600784e306da 0x90e22284491775) (w 0x1f0c3e38161076e 0x1edc3e087c90f66 0xb220b0c5f508f2 0x78c06682cb033e)) (q (w 0x23f4493811f062e 0x2cfc45182890c56 0x1f5c39f87a910f2 0xc240c38b95107a) (w 0x14c41db85f500ba 0x104c0438305001e 0xc1c4d78243069e 0xc1c31889ae823f))))))) (q (q (q (q (q (q (w 0x1640b08305023e 0x26ba08fc057004a 0x9245dd852b1756 0x28f20b0c4450892) (w 0x58408f424391c2 0x72c02c8cad004a 0x10846f48668823f 0x1f1c3df836d09c6)) (q (w 0x1edc3e087c90f86 0xedc18381cb801e 0x47c2358699167a 0x1fe2124c05700b2) (w 0x20046ca87fd1832 0x21e434d82eb1006 0x134124830500ba 0x1a6459e83b70396))) (q (q (w 0x15c02c811f08d6 0xc1410f41cb801e 0x1341838789043f 0x72c3dd800f102e) (w 0x72e08f805900ae 0x15ec45f826d1925 0x162c29e85350afe 0xf5c21088e50d8a)) (q (w 0x3c4d784ed076e 0x1f0c1b684e30b4a 0x11ac3db87c10f92 0x9f462c8c928493) (w 0x14d42bf857b0416 0x2b9447b853d0b7e 0x152c182800f0f3e 0x9b623588031b2a)))) (q (q (q (w 0xdb45ca8b9d0741 0x1b3c1ae42c3801e 0x4e408642eb801e 0xdb417583b70a76) (w 0xc1c02e830908aa 0x9244d7826d08d6 0x16408f81cb00ae 0x1f7a136c00f004a)) (q (w 0x9b4175c54b07fe 0x15c0e58249060a 0xbf40128059023e 0x15c01280590492) (w 0x1eea0e5c11f0396 0x92602b81cb060e 0x15c3dd800f043d 0x1e2441085a5102e))) (q (q (w 0x47c0e5881b0492 0xe243cc405980b2 0x3c187830b0e5e 0x1f243e385a3004a) (w 0x18e4374411f80ae 0x3c3e3813910f2 0x1f243e385a3004a 0x1efa0e5c0570f66)) (q (w 0xbfc22e87990bfe 0x1f243e385a300b2 0x72c007805d00ae 0x3c4e3411f823e) (w 0x87e183811e8397 0xedc2988b090841 0x92600782c9021a 0x67c095887f16a9))))) (q (q (q (q (w 0x3c56f89350492 0x1742fa810f0272 0xbf4184867b07fa 0x47c02c8305135e) (w 0x942248445043e 0xa24534411f801e 0x87c3178dde843f 0x9b60078b548493)) (q (w 0xe64397432b8512 0x1ecc2d382b9061e 0x1efc09d800f0f32 0x940b080570f92) (w 0x22c6488d1e8573 0x267c4f3433d8962 0x10fc315831d04fa 0x4ac0f1838b10ea))) (q (q (w 0x42c164819f037a 0x5841758449021e 0xc1c4d7833d00ba 0x3c01280590572) (w 0x104410e810c8217 0x26bc098810b0a5e 0x4ec0128059023e 0xc2c19e410b804a)) (q (w 0x1644d787b70b9e 0x15c08f810b004a 0x94085813b060a 0xe6c6aa84da8217) (w 0x5b43d5410f872e 0xcdc379411f9062 0x3c09881390e72 0xa2441085a3004a)))) (q (q (q (w 0x207c08587a30fa2 0x15c3dd82fd0216 0x2bac379412b8216 0x79443a862b0272) (w 0x1e2419e816d1036 0x5844d78307102e 0x15c3dd8059004a 0x42c3e8812b0f46)) (q (w 0x117c24a8c00804b 0x43c26a85130bfa 0x9202cc3970736 0x15c08587bb05fa) (w 0x42c02b87bb060a 0x1f1c2d58b94804b 0x1f043dd87b3018a 0x111c221854d076e))) (q (q (w 0x43c09a8e08821f 0xdb4210866d1132 0x1eec2a687c1076e 0x3c2258443088e) (w 0x58c0438206821f 0x11a41a78bbf0826 0x9d41e680748257 0xc3c39787c70b56)) (q (w 0x34c0958b1d001e 0xa243dd830f0e5e 0xde418840758f8e 0x125c10f88808257) (w 0x5b409587c302c3 0x1d402e867b0f7e 0x1e643e385ab0512 0x1d600787b30e1a)))))) (q (q (q (q (q (w 0x324c10e8127027d 0x111c03a85530af6 0x43c22588f90886 0x1d602b80250f6e) (w 0x15c3db847f0b9d 0x940878075004a 0xb0a03ac0570f6e 0x1f42087cb3f11b2)) (q (w 0x34f43a2412b8d82 0xcac40f8723107a 0x1d40c383090256 0x19ac5cf86d6837b) (w 0x994308861311b2 0xdb40b681db010e 0xae600787d70faa 0x76c0f280870c1d))) (q (q (w 0x16ac41e8d4b06da 0x76e0998a470572 0xae63878d3d0fad 0x16ac3918d3d1079) (w 0x19440ed89410572 0x107c02e8187037a 0x3c0128075060e 0x1e6c2d5810e837b)) (q (w 0x6f43d187af0f52 0x18ca0dec00f030e 0xd7414481db801e 0x21c30d83090256) (w 0x202095c34f0826 0x2e5441e40818266 0x2eec1db812b103e 0x61c221844711f2)))) (q (q (q (w 0x9403a81bd0c36 0x20408e872c8257 0x108433686351132 0x2eec20983b7010e) (w 0x1e6c1b688f9069e 0x111c09587a30f52 0x186c0c380250886 0x2f2a040c00f037a)) (q (w 0x104429d8615010e 0x3c5ca83b70b42 0x4ae235828916c2 0x1c8c41e86bf0e89) (w 0x4ac36042c3801e 0x76a095c61b0586 0x4ac53542c3811e 0x61c0de80750612))) (q (q (w 0x2060de831f0102 0x111c183867b067d 0x1d401284691766 0x232c25a8cf88257) (w 0x9d431182f105e6 0x110c22384f3044e 0x34a41244187804a 0x1ff43fc84970f3e)) (q (w 0x186c3e688011b2e 0x5860b68160837b 0x87a113c8ad1061 0xecc113421f892e) (w 0x291c18e862b10ea 0x3c02e861b0266 0x177447e82268493 0x17438f874116fe))))) (q (q (q (q (w 0x2dfc39e432b801e 0x5b410f43378e36 0x18ac3178857066e 0x170a10fc2891bbe) (w 0x1c8c3a283379a96 0x186c124832b043e 0x58210fc00f00ba 0x207c40b881b0512)) (q (w 0x1740de861b043e 0x4ac03a8187060e 0x6f4528800f0102 0x1d40c3830700ba) (w 0xc7c00780810256 0x2040958075030e 0x43a040c0250896 0x3c163410f801e))) (q (q (w 0x1d417e808082c3 0x61e67c8dc88103 0x31601280c50101 0x2e426780f90591) (w 0x8741268127170e 0x157464983d70a5e 0x154c03a88f90af6 0x20406280930256)) (q (w 0x112c03a82fd004a 0x16ac0874075804a 0x1edc3e087c70f66 0x1d2040c0570f76) (w 0x324a040c081060a 0x232c13a8a9f079a 0x110c47c8b1d001e 0x1ecc2d58025088e)))) (q (q (q (w 0x15c03a80810f8e 0x1d417f8075060a 0x16b4319872e8103 0x324c3e18087016a) (w 0x17b42bd827d0962 0x3c3d9855311f2 0x94040807500ae 0x9603a830505fe)) (q (w 0x94568850f199d 0x338c4fe84ba80af 0x206007811880eb 0x1002062c00f0239) (w 0x3c08d410f801e 0x46e00784248233 0x108208ec00f0845 0x3c203412b801e))) (q (q (w 0x8760078408837b 0xe8210fc00f0851 0x3c4684249801e 0x9d60078984849b) (w 0x2a6a163c00f1541 0x3c561432b801e 0xde60078ae886bb 0x16821c4c00f15e5)) (q (w 0x3c47b439d801e 0xf360078ade8743 0x2cfa1fec00f1145 0x3c4c543ff801e) (w 0x101e0078ce08803 0x177a204c00f0da9 0x3c59b441f801e 0x176007805c8843))))))))) (q (q (q (q (q (q (q (q (w 0x19c2211c00f157d 0x3c0db4425801e 0x109e0078452836f 0x34d2214c00f15c9) (w 0x3c6a24445801e 0x113e0078d128893 0x2472229c00f0cf9 0x3c5424455801e)) (q (w 0x12760078d5288bb 0x84a260c00f0be5 0x3c1064213801e 0x13360078d46841b) (w 0x27d2267c00f0bfd 0x3c2e844e9801e 0x143e007893c89db 0x3612295c00f1359))) (q (q (w 0x3c6c6452f801e 0x152e0078d868a63 0x37622a6c00f1149 0x3c10d456d801e) (w 0x15de0078dc08437 0x37ba2c5c00f110d 0x3c2f045a1801e 0x173e63a83fc801f)) (q (w 0x19b22e8c16d04e9 0x293408d80871296 0x1dfa2efc367072e 0x169c3ed833f07da) (w 0x1dda2f0c8f91092 0x169c3ed85e1064e 0x2f6a2f0c8f91092 0x178404584b11a66)))) (q (q (q (w 0x22c2588d328bc3 0xcb42c045f391f2 0x15a2fec4a50a32 0x4ec39045ff94c6) (w 0x25414385988c0b 0x2cbc462872c8c1f 0x204c2d387ce8c27 0x18c6184813e8c5f)) (q (w 0x18ce3d885a70f35 0x18e637585a70e01 0x192641b85a70fa9 0x922224c4490f31) (w 0x804202467191b2 0x155c0cc8daa8cf7 0x12c40eb857b0b02 0x1f3233ecd1f0116))) (q (q (w 0x1a8235cc8030b4e 0x169c39846a189ee 0xa7c31c46bd8e8e 0x1afe05080910c66) (w 0x1c3a360c8990189 0x1b242d387d7156e 0x37aa363c6bd0d72 0x226446c86d70b4e)) (q (w 0x1bc4363866d0cd2 0x18bc35c86490686 0x144c2aa8b008d8f 0x171c31946c98af6) (w 0x1afc10582690d06 0x15fc29b848104fa 0x1a642aa83e908be 0x136c0f58bf68b8f))))) (q (q (q (q (w 0xe6c1cb87770d8e 0x1ae41a185c7067e 0x19242f089af0c5e 0x1d2431941eb8d7a) (w 0x14dc13e820b04d2 0x1b0c22885550afe 0x1af40f58ad3072e 0x12cc24a89af0c5e)) (q (w 0x7ae2f086c9094a 0xfa42bf8a4f0a6d 0x192c36b45c78aaa 0x33442cc8681050e) (w 0x16456986b90686 0x5b42e3833f072e 0x18e4319805d012a 0x7ac099830d061e))) (q (q (w 0x125425984a50c92 0x18bc37885e10d92 0x7ae520851a80b3 0x1622e3c5a7107d) (w 0x23c202cc5e10cfa 0x33e233ec1f10d1e 0x15541f486a10cfe 0x34c22885df0d32)) (q (w 0x21c433e86bd10ce 0x3fc65786c90966 0x178437880590216 0x152c261811a8cfb) (w 0x176c069893514aa 0x4a46f586bd0bb2 0xe5c1d283a90682 0x11ac41f8699067e)))) (q (q (q (w 0x129424a81dd0cfa 0x3fc65786c9128e 0x178437880590216 0xd92261c5a70a12) (w 0x19f64d784b10692 0x19fe1d286c30819 0x177e35e80d30bbd 0x1c94261805d061e)) (q (w 0x1bc42f0810b0cfa 0x30aa363c5a700b2 0x12409f88f1014a 0x17436383a914c2) (w 0x19f42d387250986 0x1bc42f0810b10e2 0x29447944c380b2 0x18ca363c049027e))) (q (q (w 0x1b1c02e816d1116 0x47424283b70822 0x17642ed893514aa 0x1c3c35e80d316fe) (w 0x1b1c0f8892a8d8f 0x7c6438839f0752 0xe5c52681270bbd 0x130c324870f03e2)) (q (w 0x1254252867f0682 0x42c33e8caf0d92 0x16637885e100b2 0x1dea085c9150439) (w 0x6640eb88ef0b4e 0x146a0f8cd1f0116 0x6660ad81991552 0x7c2261c01b06c9)))))) (q (q (q (q (q (w 0x12c42bd85810aae 0x1662f0805914c6 0x7c62a989430af5 0x8740b686650cc1) (w 0x177e39e8d170e5a 0x17840f8810100b1 0xc9c3bb833e8203 0x11aa332ccf90d32)) (q (w 0x8045a3869916e6 0x34ac08089d10cca 0xcfc2f081f100b2 0x34ac33282010eee) (w 0x7c402c89d10202 0x34f438641018bc2 0x17863dd87b70f82 0xa6c332cbdb14c5))) (q (q (w 0x109233ec1010a3a 0x24d408e467f91ce 0xef436846c78bb2 0x1092364c7f30fea) (w 0xef44be82dd0242 0x1ce438187470e5e 0xbfc3d141218536 0xb742ec88e91446)) (q (w 0x1c5c41086f30aee 0x4040908d2d0536 0x19f409a813b027a 0x2044318a868d97) (w 0x2c6c5c1848a8d9f 0x272c32e821d0682 0x184c36785d90bb6 0x4841f884a505fe)))) (q (q (q (w 0x4d409d813d0cfa 0x1c6a245c101077a 0xfc43648343171e 0xd9c09546c9877a) (w 0x8741a086c9074a 0x17642ed89350cba 0x4841de848b0d9e 0x4d409d81010cfa)) (q (w 0x19f436587ba8243 0x48417f86128917 0x4f409a83f10916 0x122e17f80e08243) (w 0xc045fc46c98242 0x1400480570d86 0x15fc25283eb07be 0xa6c5ed81350b02))) (q (q (w 0xfae3bb845080af 0x104402b832d07d2 0x19f414d813b0d92 0xf7a02bc1010a3a) (w 0x147433e807107d2 0xd7a196c0570202 0x2bec2068bdb0bfa 0x122c080851d0536)) (q (w 0xc0402e435f8242 0xd7e196835e8bfb 0xe5c1c782090efd 0x2e400480530752) (w 0x4d457d830105fe 0x32bc1968057027a 0x2f64236867d0276 0x40428e829b06be))))) (q (q (q (q (w 0x15e17e81210916 0x2c6c6bb824f19f9 0xcb612782aa8243 0x245c1afc8590231) (w 0xc2c02e467d81a2 0x12e664984b88d93 0x1d0c365c0d10231 0x1b5648180c48da3)) (q (w 0xb4009818b18d5 0x4640f281e300be 0x90444c8603018a 0x29dc0eb8ab08e13) (w 0x12860c784a083af 0x18d418e87090635 0x1c560a282648e13 0xf32395c14503c9))) (q (q (w 0x28413a4749924a 0x10223abc16d0ea7 0x236436b475b8352 0x14fc3ef46d78cd2) (w 0x1d9e22f8ac08ec7 0x2ce05980af11e5 0x2023bbc3bd02c1 0x34c176410b8216)) (q (w 0xef410f42ed81ca 0x1e1664a821c8eff 0x1723c4c99b1915 0x2a6410f478b83fa) (w 0x198e23086628f1f 0x1e5e33688990231 0x32e426f81ed17ed 0x14745e241ed8702)))) (q (q (q (w 0x17d417580590f43 0x4fc35f801e8f73 0xcfc1f789af0d7a 0x1bc41a081bb072e) (w 0x12c4569836714c6 0x14745ec862f0f72 0x7e17585f500b2 0x18e404a830d0c65)) (q (w 0xd040dd801f0266 0x2b4c53183670de2 0x12c402c851d17b2 0xbac2fa862f0f72) (w 0x18cc182870c803f 0x1bc45e0844516fe 0xfbc09486bc87df 0x1ee42588a63135e))) (q (q (w 0xeaa1f7c2eb0bea 0x19b444c83ef003e 0x1bc41b383bd0256 0x1ee42588a6315a6) (w 0xbac02c851d17b2 0xe2a00fc62f0bea 0x4cc35e43ef872e 0x1af604a80a10c72)) (q (w 0x1afe3d985a70f91 0x14745ec846d01d5 0x3ae2fa82eb00b2 0x30c3198afd0c71) (w 0x19740828a23043a 0x19b433385d50b8a 0x109416e80c39272 0xef43ef870f01b6))))))) (q (q (q (q (q (q (w 0x18e62fa82eb00b2 0x1c9403f80c30849 0xef431c85a712d2 0x17d417580590de2) (w 0x1af4663821c80ff 0x2f64324834302da 0xef400f86b90a3a 0x17d417580590c5e)) (q (w 0x1740cf83050c66 0x1fc35f81b909be 0xfbc075833f07da 0x2f64324834308da) (w 0x32bc00f86b90a3a 0xbac02c862f0de2 0x14f464540c38bea 0x272c6be86bf00fe))) (q (q (w 0x6ec10e83670cb6 0x16437883bd0d7a 0x1fa075c5f505d6 0x18cc18286bf0412) (w 0x11b465780c301d6 0x14745ec86490686 0x1ae42fa82eb00b2 0x1474332862f003e)) (q (w 0x1fe2fa82eb00b2 0x147403f8bdb135d 0x1fe2fa82eb00b2 0xef433185c70fad) (w 0x12542588a630de2 0x7c35c862f1572 0x16428e8bd90c92 0x7e03f85f505d6)))) (q (q (q (w 0x1fe00f83e908ad 0x21c447985a711e1 0x14745ed8bd90bfe 0x7c2fa82eb00b2) (w 0x32403f813e8187 0xfa41f684110afe 0x147400f8bdb135e 0x1fe17585f500b2)) (q (w 0xa8c4d08051027d 0x7ec02940eb82be 0x3ac155800d0266 0x1444ac813e801b) (w 0x159c129815f040a 0xc3409f40518afe 0x14400680eb853e 0xcfc1cb83a90186))) (q (q (w 0x26bc531807f07d6 0x12cc5ec85ff10e2 0x147400f8bdb178a 0x3617585f500b2) (w 0x10440af80c917c1 0x1241ef813f040a 0xea40068009008e 0x1fc19f83eb072e)) (q (w 0x298c5e285ff0966 0x7c5ed89af17b2 0xbac2fa80590a3a 0xd246818aa4801b) (w 0x23e46088c571426 0x344388435088e 0x10d40f88a9c803f 0x23ca00fc01f001a))))) (q (q (q (q (w 0xe9401c863f0b5a 0x104c03888710756 0x3400f8505081a 0x1460e587b2803f) (w 0x1663e385ab0f65 0x167429682c90362 0x81407c8a0b03aa 0x7cc4a0805317ee)) (q (w 0x12d41b380390252 0x144c1d283ab1c26 0x112c5d68a2f0a2e 0x186c21a865111f2) (w 0x16ac423407f801a 0x32c37f40c38fb6 0x9f403d80c1010e 0x197418a8105043a))) (q (q (w 0x19b433386350baa 0x1c8c16880db084a 0x1dcc3ed407b8b56 0x15bc24084610183) (w 0x199c441865d021e 0x1f5438784250cd2 0x112c03d87d70fba 0x11ac1a086510886)) (q (w 0x111c21a8aa50696 0xacc089800d11f2 0x44c1de80c080f7 0x306328846b0566) (w 0x3042d58773108d 0xacc089807b077a 0xd2c23586510886 0x23e42238435154a)))) (q (q (q (w 0x352c3a9407b801a 0xc1402e89410f5e 0x7c40883070612 0x1743ab879a8183) (w 0xc244a08307060a 0x3042d587cf0faa 0x165c00f807b00b2 0x1fc2798aa50696)) (q (w 0x3447c8447086a 0xc1c0e0407b8c36 0x1fe0e7803f0386 0x13f4258838f15a5) (w 0x2ac428b8519007e 0x21042d687da8183 0x416154813e81f3 0x23220d8c57b00f5))) (q (q (w 0x206a0dcc7cf077a 0x6e42d6880d077a 0x2e120e0c00d0b0a 0x121c0c6821d0026) (w 0x1aac1b888830cbe 0x118429184230d52 0x209c40d88391062 0x4e406876d0fd6)) (q (w 0x2734354850b1ae9 0x1f5c3ea84610a46 0x14f40e080130b5a 0x16c4a780f90362) (w 0xd0457f81cd0296 0x15ac01f8aa5071e 0x1fc0608447033e 0x4e006801f00f6)))))) (q (q (q (q (q (w 0x4c03fcca91549 0x2302009c00d088e 0x12dc5bc80cb0af2 0x130c00b8b99010a) (w 0x4a44b1813f000a 0x1ec00683ab03ee 0x306627813e810b 0x304099830d0555)) (q (w 0x18c2060c15b036a 0x3045bc81bf0552 0xc3c0828b788183 0x16042b080c10366) (w 0x23e404283630af6 0x110c225803f00f6 0x1ea009c013001a 0x2a9201fc00d0be6))) (q (q (w 0x111c03d85811806 0x35b42364085801a 0x21427d84d711f2 0x3403d85ed0026) (w 0x36642d688ee8027 0x36c1688788810b 0x2144f188f88183 0xfc006807b0026)) (q (w 0x4e006807b0a1a 0x41602e816d12b9 0x12ac1b188311652 0x4fc3d580950af6) (w 0x158415182990df6 0x2034009827d00f6 0x110c223833f003e 0xfc006844b0b5a)))) (q (q (q (w 0x17430a89f28363 0xd9c10e8a610cc2 0x6ec41881b38382 0x2541a0834b01f2) (w 0x1bec09f8365129e 0xa74154819d0f56 0x206c19f81b11b32 0x1ec00f85ad101a)) (q (w 0xfc22584470886 0x6c6009827d001a 0x3e40dd81b30fa9 0x253c04a83410696) (w 0x67409f86eb06ca 0x9f4225807b0552 0x1f4400f87cf0026 0x6ce01f800d11f2))) (q (q (w 0x9f43ea830f0209 0x254303879b0026 0x1584151813f0dd6 0x1ec3cd81b3010a) (w 0x7c3e780130896 0xfc0d8800d11f2 0xa6414e88ee810b 0x4c03d81b1010a)) (q (w 0x4c075807a810b 0x3e2082c00d0896 0x4741db81b9119a 0x176448d89350416) (w 0x4cc398860901a6 0x1c3c082879b0556 0x7c2c287cf0fa2 0xfc006844b00f6))))) (q (q (q (q (w 0x56c0af801304fa 0xd9c60e4105810a 0x18242ec89350236 0xaac099874119be) (w 0x3ac38f881b0f56 0x112c03d857b0956 0x2140ad815f0026 0x16b419f801f101a)) (q (w 0x342218447020a 0x1b1c30441b1807e 0xaac099874119be 0x3ac38f881b0f56) (w 0x6c42a980f90382 0x56c08285ad101a 0x112c009808502be 0xfc03d801f001a))) (q (q (w 0x4c21a800c8027 0x20f42d587d68027 0xfe187805c803f 0x1ee37f85ab0dd5) (w 0x21639185ab0e1d 0x36c07289410262 0x1f0c2d687b281d7 0x1c7c2d6870e820b)) (q (w 0x1f442d6881a8363 0x1d042d687308367 0x1bec2d686ea8373 0x1f3c2d6880c8377) (w 0x7364a687ce8387 0x8260b682150d49 0x94e37580950f35 0x16ac37f80950f5d)))) (q (q (q (w 0x21fc019429d84a6 0x1ebc2d5879a8067 0x20d42d587d485d7 0xfbe184810486e3) (w 0x20c2211c30b0f55 0x1eaa25bc7d50b5a 0xc1408244c3861a 0x16b43fe45058f56)) (q (w 0x99a285c0130f9a 0xc3c02a450d842a 0x89c168850480ab 0x1a0c31a8603062a) (w 0x12dc187848100ba 0x2fd424a84ab08be 0x186c2f6894f04fa 0x16b4221843511f2))) (q (q (w 0x3422581b114a2 0x17430787aa844f 0x16b424a830f061a 0x188a18ac4b714a2) (w 0x4c0068447086a 0xc542bd859708da 0x70c09981bb044e 0x1002282c00d0c36)) (q (w 0x20e42b3c36d08c2 0xc542bd853d0a0a 0x70c0d9861b096e 0x29442d681330376) (w 0x10d411380f90382 0x3043d541bb801a 0x14f4184830d020a 0x3e40dd84ab0af6)))))))) (q (q (q (q (q (w 0x10d40d9861b044e 0x23e40e1844b0362 0x30652885ad001a 0xd041a18c47096d) (w 0x3447c861b0182 0x117c0c640c18386 0x2a8c299868b096e 0x3e431b83450aa6)) (q (w 0x7041dc836f06d2 0x47408d8839076e 0x176c49a8a55156e 0x6e466f8bd30bb2) (w 0x186c2b581c30182 0x16b441387eb0eda 0x6c421a81b314a2 0x4fa060c00d0896))) (q (q (w 0x16041db84110192 0x942218ba106c6 0x186c06088f90026 0x416006844b086a) (w 0x337c0828a310239 0x112c0d881b30372 0x3452885ad086a 0x9240cf84dc820b)) (q (w 0x20e4187805d03c6 0x2364353852308c2 0x19b433486670c06 0x63421283ee831b) (w 0x3e422581b10366 0xd045eb846d096e 0xd8c2bd85970a7a 0x10d400980251742)))) (q (q (q (w 0x186c06088f90886 0x3452885ad020a 0x3e41db845681f3 0x7aa060c0c1020a) (w 0xc2408940f98b2e 0x6363258248820b 0x2c6c0d8c55d0af5 0x6e622b81cc8367)) (q (w 0x15844a2857901f1 0x4c0d980f9801a 0x41420880b5014e 0xedc06083bd0372) (w 0xcc14e8598814f 0x232c186849505d6 0x46a05ac00d0266 0x4c07581690dae))) (q (q (w 0x1842075c01f06da 0xcc14e82630ce2 0x3ac02c8a9705d6 0x7c29d836d0416) (w 0xc3c02e80b508d6 0xdc41a181330896 0x940e688f9145e 0x4c20e80c1001a)) (q (w 0xedc05381010186 0xc2402c40b58182 0x112c279830f01d6 0x29c080800d016a) (w 0x26441b840eb8182 0xcfc07583410686 0x13f405381010886 0x2d600680c1016a))))) (q (q (q (q (w 0x30c05a80250399 0x4c20e80a70202 0x10d432840a78182 0xc3407c40b5801a) (w 0x4cc47c84b10af6 0x30405380b5001a 0x3ae0458922814f 0x3406089431a65)) (q (w 0x3044a180c10a26 0xc3c10240f9801a 0x144c28b81d5096a 0x118426284e10b3a) (w 0x19a450e800d0182 0x416053836d0256 0x8741328341091d 0xc341758033053a))) (q (q (w 0xdc42538bd7039a 0x199c30a865d020a 0x11bc1b6812b0cda 0x4c47c8b27003e) (w 0x340608133014e 0x41607c86510a3a 0x11b40138567003d 0x111c053801308f2)) (q (w 0x194400680c10a3a 0x5a6082853d01f2 0x6ce2cb8a2f11f1 0x30407c816906e2) (w 0x2d2082c105001a 0x2d607c8105083a 0x110c32887670ee5 0x29c00681b3086a)))) (q (q (q (w 0x164187805d0352 0x30405a80c30612 0x2a0c020410581f2 0x1641a9801f020a) (w 0x4c184830f024e 0x2d4061800d0182 0x18f4328404181f2 0x3e422580a7086a)) (q (w 0x1641878041001a 0xa7202cc30901f2 0x1a0432f821d061a 0x117c0e683430902) (w 0x111c24a8027004a 0xdc402c88cb086a 0x4c05a80c30082 0x30407c8133014e))) (w 0x41801a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1338782651207984607975840436797446),(3,98967590600871),(5,1139544861915488429),(6,16913006721),(7,576510784042164246),(9,13893107841),(15,1117021363334291562),(16,1035937327380496551),(17,9187564043226314096814),(18,133605294268622),(19,76473450479738995181469900),(25,1116998272919207993),(29,1094495120404078731),(30,8966158071747718054092),(31,1302574),(32,105563787632719),(33,3383424),(34,7084337941660231131200),(38,138555110064257),(40,864793391157166135),(42,927828944010428550),(43,136905372475521),(46,1425454),(51,130869245464505973024653331),(52,1049465170840576134),(57,133605830647955),(58,37783396492986988307562525),(61,1116998270905753624),(63,9335106470618062250188),(64,157232243359766),(66,1116998271174189084),(69,136905372827849),(70,1094503917570736158),(73,9335174031210683580598),(85,118210788794503),(86,1121529914053157045),(89,7932964730244871307328),(91,579403694313109506524442779670),(96,131954281291855),(98,19193389078),(99,129207784546474),(107,113262180835386),(111,122407096840658888262115334),(112,117660227911766),(115,122407096840672632358789126),(117,1139547611097563355),(118,8966104026352293486731),(123,7637789802918334128274),(125,8855301932278463569979),(126,9298240006262598221958),(128,136905371951218),(132,8634058074443668545626),(133,3210102802479893921814),(134,7933045807684426907800),(135,1540279456911474758),(137,117660630597718),(138,109411771653779054783848495),(139,3247018808627060531226),(140,19193389082),(141,190221619118106),(142,190221619183642),(143,8855473083357954695207),(144,9298280542513911357651),(145,69520318997307479908802582),(146,74960116142588953339854878),(149,190221619183690),(162,247607957310063223079140941863),(164,91819019944070),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,9335142504913780293838),(169,14905419600110310195234),(170,92918531571846),(171,117659959287894),(172,99515601338502),(176,70374851756058),(185,123617129618052973334986786),(186,8892398125847945208020),(189,9187577560622870315189),(191,118210789040295),(193,1396217599444312114),(194,1035923583082487942),(195,9335174031206992150696),(198,235850546364486),(200,129207314800799),(202,73451135939714570308608226),(204,9298244509318241525929),(214,11585118260681968443421),(215,247606446115881703097323814922),(216,9187577553474702426318),(219,4722884455657577693222),(222,1540279456911376406),(223,837765199746654346),(229,8120705079),(230,1117010368218013782),(234,139104395698349),(235,136905372786861),(236,129206173802669),(237,576496490189676566),(246,71032730817082911465283752),(247,132506721837223),(248,139104933011697),(259,2066283055127776673814),(260,287236849531992808752303956010),(262,174245343079359018887799839951105105870879),(265,4722848401019082522671),(269,708171223601909578370112487526),(270,1540278906820018198),(271,1558295504352788506),(273,134704335896755),(278,837769598330101906),(279,1089973376620331187),(280,1089971177462849682),(281,1103514962096447634),(282,1089973376620322962),(286,1288077327485624345),(289,4722929494952654676028),(292,183623744045126),(294,576496490458112022),(296,16645005501),(297,7084369463005371957271),(310,8590467128),(312,10552519500444350283835),(314,25841073643542),(321,76473598089726430331855014),(330,2434136757675242939008448914014232),(331,2434136759790973803798492227059736),(333,139104932995265),(338,4722848403767928774703),(342,8389140539),(343,14020088508102268690461),(348,70729244699791686139117599),(353,4722659247635441115161),(355,8389140509),(363,117570471193471488694116358),(364,960671695881713977011655163933),(374,58035412769258448464633883),(378,12952387614),(399,131955221250102),(404,576517380843626538),(405,563016481593032760),(406,9039769388963176186008),(411,614087779435331782344005902365),(414,9187564045423659712686),(419,136355549028477),(422,8590188566),(424,124830593980743173806710813),(430,1288061931101593622),(431,21542199322),(439,247615514129579598823825883142),(440,1117019164311036006),(441,12175328519691929477130),(442,120410416455815),(444,576491542320398358),(446,1117025214578606280),(447,127008023134415),(452,4722911466257004249113),(454,8634062630277010899082),(457,13429788193594314154028),(460,6862895930934087311391),(462,3539072),(464,3440768),(467,8855274911783164182555),(470,1058466322848006215),(471,15053052125886106165314),(474,94906506713487256108621874),(479,131955221004312),(482,12470404365078758055954),(483,70374851567647),(486,3408000),(494,8929210537655118545042),(499,1085496717980688557),(501,9298244500520806252700),(505,940931153109513257440810336315),(506,118211594543305),(508,9187577560622870315190),(509,1360145915297783846),(510,3506304),(511,3473536),(512,4280162592939940921418),(513,1094495120404373705),(514,1121528812594921645),(515,38690090862199362336251929),(516,576493191252230170),(519,113643749955257344492838937),(523,136904701501641),(525,133057014775922),(527,70370824765462),(528,7708172398800220013494626989596701),(529,131953140301878),(530,1558295504352665629),(531,70373106737181),(532,70377133736044),(541,14698479773),(543,1135039063265132746),(546,1288149350664855583),(548,69520097636378601299853359),(550,16980181149),(551,68727597850684),(553,576493741612089370),(554,3357640720776872411162),(556,1117025214175748296),(557,109412398870107956041179215),(558,10551803352778528759833),(561,194620672491619),(562,194621209395299),(563,1441220604597854264),(565,15705358563),(566,16242229475),(567,16242262243),(575,139104396075201),(581,117660697706582),(582,102266997989527),(588,132506990420141),(590,28455182449),(591,1621357445551800360),(592,36271648864092855810228258),(593,891425031574052344718489354278),(598,136904701386921),(604,8855486620552029077654),(605,11585118278274758623261),(608,7708172342585058639871938595741722),(609,131952066560054),(612,132506923409581),(614,70371898638374),(615,70375656841263),(620,8965694149300729634845),(628,864777998464188438),(630,576493741612023834),(631,111829881547431942942285874),(632,1139547611097522349),(640,1139543212647915689),(641,9335151511563211866284),(643,136905372393641),(645,131954281291854),(646,11437499272096353927190),(647,188022327369750),(650,1139547611097555113),(661,252231819058208793),(662,134705611301043),(663,7583834172),(664,4722884429816101527578),(668,8590467132),(676,9335147005214604058805),(677,25841342079002),(678,211692274780987414),(679,63140926257734053179022700758591701058),(680,921139219441970303187357696050),(686,1049465171444646094),(690,136355885498548),(694,10552519480646496935958),(696,11843327642267988451354),(698,139104932929767),(699,10551929455767118389273),(702,1121529913448792245),(709,576527279736946744),(713,4125806661722910743014263376384913609589063714),(717,837768498281513018),(719,8855491084563197567006),(720,188030850195478),(727,14351864145614343323654),(728,120410415939723),(729,14647012050793696149510),(730,127242468005662085500534803),(731,14942159955973048975366),(732,15089733908562725388294),(733,15089887040847405711394),(734,9335174031210683621558),(735,3449143),(736,11806479223652350386231),(737,409853407164358685),(738,3547451),(740,3318025),(741,14315123789751604543522),(742,14647165183078376472610),(743,70374851338269),(744,463901001343295510),(745,3416349),(746,3547421),(747,1058466323049701515),(751,38219483505852613669947778816893239318),(752,70730204155715732373979167),(753,14794739135668052885538),(754,75262716653999869247299648),(755,3187043),(756,16443343048),(757,38689869442725882091987023),(758,139104933011640),(759,8966135553199758000274),(760,1787984033285242946),(761,16980582641),(763,3318099),(764,307042983687456028022492430370),(766,1581102),(767,126458267287752),(769,3547439),(770,133053859905564),(773,1117024659587473438),(774,8633913996085943459883),(777,963870386419859479),(778,3547447),(779,1292565532004139034),(780,3383611),(782,1139547611231748280),(783,487304290122605574901487157182466651111458),(788,711649014735487006),(794,3547457),(797,1117005970171502670),(799,1080944184179867760),(800,1837523629186318402),(801,1878064824006098994),(805,3514703),(807,3187027),(808,1117012567241269338),(809,810742502202245148),(810,1094498968963309715),(811,76171477315288864562888904),(812,113260301787166),(814,3449175),(815,3514711),(821,3514715),(823,1288077325875011610),(824,233651523108934),(825,963853886832238615),(828,16175169641),(829,1121528812595060909),(830,576496490391003165),(831,1418683915904180253),(835,810742502202261534),(836,284753715308032908034016755737),(839,129206509101195),(840,486447588594638895),(841,1117024664419311718),(842,932341339932188702),(844,16309305557),(846,108208195993507317894889510),(847,1117024662808698958),(848,132506923385005),(849,1117024664687747178),(851,3449203),(856,1117024663614005338),(858,129758144512205),(861,16712007873),(864,29058392086),(865,14161633480),(868,1499182),(869,157234122448925),(871,10552375365460568563734),(872,10552627568140756672541),(873,129758144356491),(874,25841342078998),(876,136905506611381),(877,133605831123122),(881,684627416971264024),(899,1058472916629209118),(900,1072094763337013074250831249439),(906,51509613241051774149857492653679403030),(916,98968060395688),(917,747746009309096012116107059243),(932,3121280),(933,129206509478086),(935,819735405792378934),(941,4722848400468722704410),(943,1747451636638908482),(945,9298023770806375309376),(949,355825057190371354),(951,11806492703664504242205),(953,9003105606939157643476),(955,576523980329639962),(957,1135006073687965820),(959,12765664862997775466522),(962,3210102802481504575510),(965,132503030800430),(966,116009685147786),(967,1292583126337929242),(970,113261912399926),(971,23287029786),(976,138555177107571),(1062,133605361377478),(1067,3383583),(1068,2629919),(1069,20871241766),(1070,2941231),(1072,11437373169657520209951),(1077,3449209),(1079,4722911482203211309112),(1080,14430101639),(1081,1094503917638443206),(1083,1666466566462398514),(1085,131955221053470),(1086,1139544312226742453),(1089,3481959),(1090,9298244509316563935374),(1094,13893189703),(1095,127008023109834),(1100,3547423),(1101,1360143716006092842),(1104,113812742398087),(1108,13892698183),(1109,792347517355773034457530327096),(1110,166033168457775),(1112,166033436925999),(1113,11142887365099633491998),(1114,1094477525801844870),(1116,11806492736650255753272),(1117,9187523510829667803318),(1119,837771247731761298),(1121,2629947),(1124,105561438502976),(1125,139104396075240),(1127,9150404801458388541468),(1132,3481935),(1133,571983915489858026226276548746),(1138,3383643),(1139,2842939),(1140,3416379),(1141,2580767),(1142,37783211917454912755327005),(1143,864790096045736000),(1145,864771402066083904),(1148,2072776),(1150,3481903),(1151,28521652262),(1152,235851083079711),(1155,113262583488576),(1156,105563787100214),(1159,2629943),(1163,1441222253865295901),(1164,1094503917571096746),(1167,29058523174),(1168,10552402388157576249399),(1169,16980336840),(1170,3416445),(1171,3514655),(1173,7084265876919165763648),(1174,1062978718233223343),(1175,1139547611231699122),(1176,1094504467595583658),(1177,576496490458243110),(1178,3416411),(1179,14430126103),(1181,1134993976173994014),(1184,1116998271308406814),(1185,139104932995305),(1186,139104932995256),(1188,127008023109774),(1191,139104933011688),(1193,2744607),(1194,1441222253865263145),(1195,139104395829424),(1197,113812742463627),(1199,1135039057694302232),(1201,932353986195079302),(1202,9298276039463032791218),(1203,8486484121853924925523),(1204,1134992872366907451),(1207,8486340029205837258813),(1208,8929061886975671803965),(1209,8523364149786775699590),(1214,711654509138894875),(1215,8633787858466026315806),(1219,16174620839),(1220,8486340030308973068315),(1223,3481969),(1224,132506654941382),(1226,127007485706375),(1228,14020102025498287628317),(1233,8523413693231168536710),(1234,563013729458290744),(1235,8486484158686758821927),(1239,1638557),(1240,113809588076679),(1244,1085484072120484009),(1245,8671005662968670707912),(1246,34760565381055563587575855),(1247,3800277004654618165270),(1248,70374046031894),(1249,16616688732437931716369072554770653190),(1250,2170465435547780508135207559380998),(1252,9298275992726473170974),(1253,3416435),(1255,173175161962518),(1256,136905506693301),(1257,1441222257891876893),(1258,576496490458243114),(1259,1053941280395296874),(1260,132506721984687),(1261,108202661326189092844003375),(1262,13651153631026661179442),(1264,8634112159971199967296),(1266,175930249584699),(1267,1121514518809747640),(1268,1116976274834137143),(1271,9150639005139001606187),(1272,1950129011758170168),(1277,13208332681418425950255),(1280,129207784136843),(1281,132506654941360),(1282,129207784038539),(1283,1441222257623441463),(1285,1139543212648317098),(1286,1666466560019808306),(1287,7084261359569871495198),(1288,13651108582383788974135),(1289,118211393175753),(1291,2066283061724846440470),(1292,4464359791307088150553),(1293,968389381894381715),(1294,3481963),(1295,2974011),(1297,11585073225236054728730),(1298,13651712112015071395890),(1299,3416427),(1300,139104060145781),(1301,127007486189710),(1302,1094503917571063974),(1303,132506990731465),(1306,247615514018881117781284241414),(1307,1058466323049865370),(1309,8486466149785069477952),(1311,7084252354570109820987),(1314,118211393167510),(1315,1116998270905163831),(1316,1121528813870129327),(1320,131954280882240),(1321,1094495120404332698),(1322,3449191),(1324,1121530463741853896),(1325,968390482010407111),(1327,133605092679827),(1328,113813010899103),(1329,1794248),(1334,136905573728361),(1335,1094503917638443174),(1336,1360119526213394470),(1339,136905372827879),(1342,139104395583661),(1344,1139539913509036205),(1345,133605361377430),(1349,133605831172309),(1350,129207314800838),(1352,16712106153),(1353,120410617782426),(1354,1288077324264357913),(1359,12281397278),(1361,1099011915513651410),(1362,1053962173465329862),(1363,1441220604597829661),(1364,138554371817644),(1365,117570471175457090184601610),(1366,9335137998015349399721),(1367,13356005721448725102666),(1368,136905372786864),(1371,12765628834200219279389),(1372,138554640253160),(1373,950361788171845811),(1374,13872496542763753201720),(1376,3948044634570608992298),(1378,1040449725517127830),(1379,932353986195153054),(1381,1139539913509298381),(1384,1035946125889749192),(1388,1135039612953878729),(1389,1085494518957400233),(1392,8560329705972183711912),(1395,15200693646216236204092),(1397,1441214007528054809),(1402,129758144315435),(1403,16712106041),(1406,136905573720217),(1407,13893189767),(1408,15906537672),(1409,481935193209561114),(1413,136905573720243),(1414,136904701657257),(1416,1058472920723611849),(1417,119861130453138),(1419,7896044219949998620695),(1420,1040455772629557383),(1421,136905574195431),(1422,131955221282874),(1423,1085496716705767594),(1424,1558295503815794719),(1425,2454431560583041301546289728946210),(1427,76473487400253688167121097),(1429,94904624852840169098043423),(1432,176473696845846),(1433,2398346976348290105366),(1434,123617277192009961460531234),(1437,1711436585998639164),(1438,9298276039463033012434),(1441,76171292834334579537576138),(1445,601707171482019217629267410998),(1448,1121523315976511662),(1453,1089995919091949766),(1455,16175169729),(1459,29058523178),(1460,1135044011470176487),(1461,16175136961),(1463,94905289007702009469853725),(1466,576529479565320221),(1467,563016481592844317),(1468,98967590625448),(1469,7637771786870221488182),(1470,14429634643),(1471,157236269932573),(1475,1139547611231781052),(1477,136905573703833),(1478,13208337187768711700559),(1480,118211594018951),(1481,1121523315976560841),(1482,576519582283087951),(1483,9335169527061702738093),(1484,139104932503705),(1488,1089990971021230278),(1489,1085494518957547718),(1491,16174129257),(1492,1666456664482406450),(1493,1121523315976626377),(1494,132506990485703),(1495,76171477315286115515269330),(1496,1094504467595583690),(1498,1139544311555596466),(1499,1085496717980950733),(1500,108206793631067478386597926),(1503,127008761258150),(1504,157236001693727),(1505,8966180598543021719758),(1512,9298276039463032750258),(1513,157235464626202),(1515,1089998118048161993),(1516,1135044011537342695),(1517,1135044011537342665),(1518,132506923630797),(1519,1135044011469906035),(1521,157236270161951),(1522,11142315362309506523183),(1523,1139547610493149365),(1524,9187573052624995147950),(1525,136905372795049),(1526,136901546647657),(1528,1058462474557808840),(1529,136904768413865),(1535,129758144053347),(1538,8670987639222433071242),(1539,13651113095330338922551),(1540,1139547611030405333),(1541,9335169527061300125869),(1542,9298240006267967594703),(1544,1089990971021189321),(1545,8670987648569691291822),(1546,129207784562827),(1547,127007486197961),(1549,13208413748962376736809),(1552,1121529913046376658),(1553,8486321992267675230262),(1554,1094495119531794579),(1556,9298280541963685626060),(1557,133605092409491),(1558,9187573055923731357870),(1560,10551947485560669921311),(1564,157783945355290),(1568,1044962121035997319),(1569,127008023109779),(1570,1044962120431968425),(1572,136904701190297),(1573,1085494518957547689),(1574,118210788909194),(1577,132506990272685),(1578,118211393167499),(1579,1094492920844198035),(1582,463924642386993199),(1583,9335169524304802873450),(1585,98416425255046),(1586,8966135548799832473746),(1587,1094498968963571890),(1588,1094498968963571893),(1590,73450582456316567458594962),(1591,8523413684433464967302),(1592,71947061667895796566174990947026485266),(1596,486447588594540586),(1598,1040455773166624934),(1599,1612398074918617126),(1600,1040449725651321031),(1601,69823804979453883109982342),(1602,1058470171944542378),(1603,2089335797133173826439968242941962),(1605,111829918476942290041921591),(1606,129204025663563),(1607,11437499272096421175334),(1609,128107534688406),(1610,188572083085343),(1611,8855139785649448001595),(1612,127008760782983),(1613,562985691509047338),(1614,986390583579992199),(1615,1121528813870399654),(1616,8966104026349072146571),(1617,131955221332032),(1618,16711614581),(1621,563013729458257949),(1622,131956026753114),(1623,138553096478876),(1625,7933045807683017572498),(1627,108203104088588605979025455),(1628,129207314800782),(1629,1139547610761617589),(1631,9335174030106943537182),(1632,136905372410025),(1633,132506721837225),(1634,102814940921886),(1637,1139544862318485692),(1638,1558304301049831450),(1640,108202698242195238399959087),(1641,13355929156955920621615),(1642,131951999180830),(1643,9150666051479267508390),(1644,126457662546022),(1646,8707921672960638042284),(1650,9298240006267967209642),(1652,1116991675178483832),(1654,13355924648408021327914),(1655,129207314800775),(1656,9003105606937009922230),(1657,139104396075184),(1658,13651113095330339184727),(1660,124806650757288),(1661,132506654875817),(1662,1135041812513841332),(1664,9150404784419448447030),(1666,8707921662516351344815),(1668,1099011914909573335),(1669,133605361377415),(1670,355810211635912726),(1671,9335169527061367193780),(1672,139104932765880),(1674,132506721984681),(1675,8486430102296889712670),(1676,1094501713648107550),(1677,1040418382992457758),(1678,11437499272096421175318),(1679,136905372541104),(1683,69518842685763405895426071),(1686,981870484633411611),(1688,233653402034223),(1691,75264524642109965081100456),(1692,3039519),(1695,1035926881885814886),(1701,9150620988537844391975),(1703,1094502817254269129),(1704,1094502817254269082),(1707,11806492703664571342873),(1708,11437247068317056942099),(1710,132506923311277),(1711,11142887389289425362991),(1720,13208337187768711438383),(1721,1360120626530344987),(1722,1914089222441812010),(1723,136905372786872),(1725,134702188298408),(1728,132506654736553),(1729,1121530463808970936),(1736,136905506594969),(1737,13208332681419566997542),(1739,9150512902143969075257),(1740,1080962878159519856),(1741,5111783787106199810167836115632335),(1743,98967926169768),(1744,128105185681579),(1748,9335151511563211907253),(1749,8966099522201434030248),(1750,8855491099955487432747),(1752,10552672637127211860092),(1753,1288072928096935965),(1754,1090003616814358729),(1757,1139543212648046761),(1758,981883686357368922),(1759,139104932520117),(1763,71032730817082911062605962),(1765,76473450479738993033724076),(1766,9298140900131283918875),(1767,932353985121140783),(1770,10552519497145681133599),(1771,9298212957725321977899),(1773,129208120172751),(1775,175929444278328),(1776,175929981149239),(1777,130304208887976),(1781,10552672637125332795516),(1785,8486484144393913065499),(1788,14020102025499160445013),(1789,708174244883314844923282972703),(1793,1414224295265525810),(1795,981871590654828571),(1799,120410416210059),(1800,74962367019223544285446278),(1801,74962293200719308108980422),(1803,8486466157489234174016),(1805,118211393020039)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae202cc43502a1 0x23e44648025164e 0x25040098585086a 0x4e400680c10082) (w 0x34c581801e814f 0x23e43288025164e 0x29c2d58723086a 0x1044a080130272)) (q (w 0x4fa053c00d0182 0x3402080b58896 0x4e404240a7814e 0x3145bf809100f6) (w 0x117c5c6837080f7 0x232c0138bc3092a 0x111c00984f300b2 0x194403d85db14aa))) (q (q (w 0x30405381cd086a 0x2160208941001a 0xae455b85ab0e45 0x176449a8085003e) (w 0x10d4225865100f6 0x73400680411282 0x33408c401f814e 0x2c3428a846e8083)) (q (w 0x92203dc4b3129e 0x14aa042c0c512a6 0x1e3c5f140a7842a 0x17cc00f40c381ca) (w 0x3200fc00d0182 0x142c009863b0be6 0x9b4477400d803e 0x13fc13e8cc10ac2)))) (q (q (q (w 0x3428985810af6 0x1efc26787988027 0x250c009401f9abe 0x3061de821c8027) (w 0x3e62b686cf0f75 0x41629286a70741 0x8720a8cd970f99 0x1c241ce41698cbe)) (q (w 0xff449381188367 0x6ee32183cc8373 0x1720e0c9f10739 0x3418e41c3860e) (w 0x122c08941cd8626 0x7ae42c80c48227 0x15f2113c4890af5 0xcb42c0429d8542))) (q (q (w 0x28741ff42a18af6 0x16940218ae68573 0xbf407042eb89c6 0x8c603b8230862b) (w 0x55c39b88070365 0x1e1c3e7875d0fc6 0x107a0abc315001a 0x1584281431581a6)) (q (w 0xc1c0ab431d82be 0x280c47c40e181c2 0xcb612c84a282af 0xd16289849510dd) (w 0x18aa1a9c2fd0019 0x247c1ce43698086 0xee649d874486e3 0x16421f7c0d10a95))))) (q (q (q (q (w 0x23f41ff44578e92 0x3445587d08913 0x123e06881b88917 0xc4c168800d0a71) (w 0x12de1b38af4896b 0x120222bc2d308ad 0xc0c3a044dd88ca 0x81c0a286d48a0b)) (q (w 0xe9c147808f1432 0xbf43d587910f86 0x209c3f582ff0602 0x4d409d88430e82) (w 0x81e006813d0df6 0x132a285c00d0799 0xa243d942b98572 0x9b439845158f8e))) (q (q (w 0x2c843864567801a 0x1eea2b6c7030e2e 0xb4c29c448b8916 0x15f669883fe8adf) (w 0x6b2204c2150811 0x85422e859991d6 0x17d62d283fc8b8f 0x181e68e890f1171)) (q (w 0xcc419a84c50fd1 0xda61b488b88c13 0x282c6e581cf19e5 0xa1c09786fc839f) (w 0x1eb4213826d0e42 0xc243e2800d061a 0x2122213c3030fb6 0x1f144b882d30896)))) (q (q (q (w 0x183e189800d0a72 0x1846189800d0365 0xa1416789c30231 0x14e444c809d04fe) (w 0x341ce834d04da 0x10ec390461b8626 0x58c40e80d1177e 0x20cc0f38be30232)) (q (w 0xe7419486031132 0x11bc0d484270e86 0x4044234623897e 0x18be2d285a31082) (w 0x10d40688b031039 0x18bc424813b0e42 0x1d0c17f87ad0c46 0x188e180805d084e))) (q (q (w 0x20ec1cf80590835 0x4f437e441b8c46 0x212431789c1011e 0x1eb421387430836) (w 0x109c368441b85fe 0x18141ce88990f8a 0x152a302c60f0fb6 0xa3c1318265028a)) (q (w 0x20a43f6829b108e 0x344047830100ba 0x1bf422e85db0b7e 0x1eb42138743027a) (w 0x188e09d872105fe 0x20cc318c41711f1 0xc0402e827502da 0x1d0c09e86fd011e)))))) (q (q (q (q (q (w 0x211c17f87ad084e 0x212431188410b52 0x106c3ff86050c5e 0x106e3e2860f0fb6) (w 0x106a302c35f0635 0x23c007460f85fa 0x14062808cf2801f 0x312065c06b0195)) (q (w 0xa1c1614623811e 0x18be05087848587 0x1fca082c4610209 0x1ffc3fd87f909de) (w 0xd0c06046338fea 0x10d4223838e8183 0x18de00683fc871f 0x343ea824d0e79))) (q (q (w 0x18e60628740849b 0x360a31dc3050f65 0x1e6214cc2990aae 0x2540de463d8616) (w 0x190e32e83a0837b 0x33a22ccc59906b9 0x1dea324cd990b52 0x2282328cce90b46)) (q (w 0x1052010c1850042 0x2c61aa83d70162 0x1f3c3ed84ef0fa1 0x1f6a0c2c7d70faa) (w 0x343eb87d5020a 0x196e2598cc2820b 0x14ca010c1770041 0x15c00641778aa6)))) (q (q (q (w 0x198e2d6831a80af 0x274a332c5a31bf1 0xce422c46a58b5a 0x90e2d2824288b3) (w 0x6622d6c5ad03b5 0x1dc2084199833a 0x181e2d38606833b 0xd12354c00312c5)) (q (w 0x3418d43458b56 0x215c31585ab8626 0x1bc0ce46b9818a 0x115e2d38456833b) (w 0x2da274c00d09d1 0xbc467c40b78222 0x283c39642f185e6 0x320c64c89488b4f))) (q (q (w 0x81e1d982068d7b 0x16a439180d10f8d 0x1f2235fc111074e 0x1c7a363c7c70b46) (w 0x1f1a367c7230b52 0xed2368c7c30b52 0x1b5e305897d139e 0x1dca378c7490b1d)) (q (w 0x123429b46fd804a 0x1c862f0872e891b 0x144a08ec7970239 0x31c27a85171b42) (w 0x1bcc04787a28a27 0x1ba414987c68ea7 0xf5c0ce853a8eaf 0x1d9e2228dd48ebb))))) (q (q (q (q (w 0x1dee1eb822b0a75 0x1e623c2c5a70e89 0xa2442145158a2a 0x1eca3c3c7ab0fb2) (w 0x343e88789878e 0x1e23c8c7310f1f 0xb9c3e44797814a 0x43a3d6c9690e1a)) (q (w 0x1e34065410f8686 0x32e1c0838507b6 0x1e3626a8de309bd 0x1ee607880ef11e5) (w 0x85410f88e70581 0x105c2f447c5877a 0x105e2528bdd1636 0x2e1a076c38701d9))) (q (q (w 0x5ea0ecc4fb03b2 0x1d120bdc78d0aae 0xed23f9c6df0526 0x8d21dac70305a2) (w 0xa9402e47f780de 0x14ea152c7310d2a 0x8a41eb80b108d6 0xc4c00682a48163)) (q (w 0xeac1cb8a5a854b 0x169426743d78752 0x15c26747ff8e8e 0x1cf43ff874106fa) (w 0x1743ae86948fff 0x14e23aec46b0ffe 0xbd4006873105ce 0x26bc38188f90e8e)))) (q (q (q (w 0x202608083b88fff 0x1cc439787ad0549 0x1cfc17f83050162 0xa9665587308163) (w 0x1d0415789250a15 0x26bc38188f90e8e 0x2fcc343480b8e62 0x202c14c84a503ae)) (q (w 0x2a7a14cc2ff1a32 0x186447289250842 0x1d04331862b0c5a 0x1ce414c874317b2) (w 0x1cc4173800d14c6 0x1d1c4d7870305fe 0x2ddc398429991f2 0x1d14331c2ff0c33))) (q (q (w 0x2a7a407c7470e06 0x17428588e916de 0x1d1c38187390616 0xa6440787431a32) (w 0xbfc53188f9135e 0xb9c00681c08533 0x1d1c1898703101f 0x2da43c289af11f2)) (q (w 0xc4c40588f9011a 0x1cba408c2991a32 0x1ce440482fd09b2 0x1c0c47c874714c6) (w 0x2044398851d135e 0x207617e872e9027 0x10c36288339332 0x204c3a0859f0b4a))))))) (q (q (q (q (q (q (w 0x1d1c04688110e62 0x2364d7870311f2 0x10841578cc50e5d 0xf3436285c5126a) (w 0x1ce439f8043073a 0x1d0c4d7870314c6 0x1d1c3a085a5011a 0x85403a42af91f2)) (q (w 0x186617e861880eb 0x1d12408c2e71989 0x24d4210872f0c32 0x10c3628743079a) (w 0xe742e28a630e72 0x23e43a387410b4a 0x18664d78703011a 0x1084409c8110e5d))) (q (q (w 0x1b143a183cd126a 0x171453187390086 0x23e43a385a5073a 0x20ee4d78703011a) (w 0x1cc40f38259062d 0x1740cf852905fa 0x10fc49684db08be 0x18ac396812b06ce)) (q (w 0x108439789cb0c06 0x298c39c83cd126a 0x26bc381839d0b8a 0x20ec2c884e10e86) (w 0x23415780430d8a 0x1d1c3a085a50532 0x60c20842af91f2 0xef428f80e10afe)))) (q (q (q (w 0x163c29e82af076e 0x1b1430a86191076 0x298c39c8043073a 0xa6404687430e5a) (w 0x23e43a387410b4a 0x1d1422787428307 0x1d1c0c1808d17b2 0xbf43c242af91f2)) (q (w 0x101e1de84068a3f 0x1d43978811055d 0x1d0c0c18bd90e8a 0x1ce414c872d011a) (w 0x1c0c47c874714c6 0xbf4152408d935e 0x1cb403a872f0a3e 0x1c0c3a38a630e72))) (q (q (w 0x23e44e48745135e 0x1d1c3a286630e86 0x1d0c4d7870311f2 0x3429e86f080eb) (w 0x26bc381873105ce 0x7020c1c8f90e8e 0x1d40c1857f04fa 0xbfc39882e7001a)) (q (w 0x23e43a389af0e06 0xa6629e8a588307 0x10c36282e70b1e 0x1cbc66287410b4a) (w 0x19ac36285c50842 0x16942fa8043073a 0x1d1c53187390e82 0x1d0c4d7870311f2))))) (q (q (q (q (w 0x14c2152c075011a 0xbf439782dd12fa 0x23e43a38a630e72 0x1cb43a189af0e06) (w 0xa9403a80570306 0x23e4163874680eb 0x1d439889af0e06 0xc94407873080eb)) (q (w 0x1c0c47c874704fa 0x13243434183935e 0x15542ab84b3067e 0x1d40c1857f0b02) (w 0x19ec5ba87308307 0x14f42ab84b30d0e 0x1c0c3a3857f0b02 0x147447c8809135e))) (q (q (w 0x1d4046846b0d32 0x80439842a58306 0x155c655851b0d0e 0xabe13e853d0af2) (w 0xf5c058875d0e59 0x6641578773004a 0x1a6419f839b054a 0x1d1c531818308d6)) (q (w 0x2344d7870311f2 0xb7440940b180ea 0x1c0c3a385910307 0x1d428e8809135e) (w 0x234058837d09c2 0x1474404874911f2 0x163a058c07511f2 0x26bc381853d0306)))) (q (q (q (w 0x1d042d280430d8a 0x60e05888f90e8e 0x1cb4241816d0ffd 0x1cbc182849708be) (w 0x296426c87450cae 0x26bc3818a630e72 0xffc441808d0e7a 0x23e43a387410b4a)) (q (w 0x1d603a81830162 0x1cfc2cf88331015 0x1b144d7870300ea 0x1d1c3a085a50086) (w 0x17203ac0b111f2 0x281c41e408d83e6 0xd120c1c7d70f52 0x19c41ff41998512))) (q (q (w 0x34c4be870c83e7 0x2a42152cd2d0f76 0x61e0c382af8aa6 0x209c3f5800d0e11) (w 0x1bca1ebc7d90eda 0x20143e8881f081e 0x8f4375440f801a 0x287426244c98f9a)) (q (w 0x1f443eb836d07fe 0x23641ff451b801a 0x1d1420c86de8a3f 0x21c44b9888e8af3) (w 0xa1453885ca8beb 0x69c194461984fe 0x198e04d8d588caf 0xe561c883950989)))))) (q (q (q (q (q (w 0x62e0c7818b0905 0x1ca0c7cd1f067d 0xf2c208407388d2 0x19ee678857e8ce3) (w 0x1bc63e084610f7d 0x8123a4cc230f51 0x28da3aeccf30a02 0x1f3449583d901de)) (q (w 0x2ce0598a828fff 0x7ce0068a3b03e5 0xe7c0f98c9900a9 0x301202ac3670ffe) (w 0x10bc1ec80450612 0x276c484404580aa 0x11a43ea83a114aa 0x34001804508be))) (q (q (w 0x12c02e80051256 0x281402240558f9e 0x19942a7404588d2 0x136c32284e10be2) (w 0xac01b88c906e6 0xf6408788f30762 0x10bc362865f076e 0x7cc1b3804307fa)) (q (w 0x4b402a80450faa 0x3425f851d0f9e 0x1ffc20e87cb0fa6 0x1ee465080b2806f) (w 0xde01b83d31722 0x1f54022c00d099d 0x17400c8a2d00ab 0x12e484801b0096)))) (q (q (q (w 0x2043cd80e50c75 0x341ce8899099e 0x1e6c18287888167 0x3402e80b30142) (w 0x1f3c3e8804b0e62 0x6400d8a2d0faa 0xdbc321821c8167 0x1e6c050851f0492)) (q (w 0x13c3e68e170616 0x1f4c00687cf0166 0x6c51680110eaa 0x1f4402587310032) (w 0x13e04782748023 0x5c20940b382da 0x2a32008c01b0022 0x2e42096c0110036))) (q (q (w 0xd9c0f9436f87a6 0x43a1d8c36f085e 0x3272087c00d0c86 0x33408b879b060a) (w 0x1f5408783b70762 0x43e1b787cf0e62 0x1d7c24a85e709b9 0x29541c88a6306ca)) (q (w 0x31406685db0ed6 0xedc1fb83e10762 0x1f2c3e984bf0a3a 0x43c3ea87cf0e62) (w 0x4b43e6836f1c2e 0x6c516804b0022 0x123c387410f8032 0x1e6c18287b3086e))))) (q (q (q (q (w 0x4b470b810f0c5e 0x1f3c0258731001a 0x6c516801106de 0x7cc3e640118032) (w 0x662178367146e 0xc1400dc48f0f65 0x2a341a0862f0f36 0x1c3c01b8731001a)) (q (w 0xe421783b7086e 0x1dac1c883728097 0x27c2dc864701a2 0x1f2c068810b0132) (w 0x1c3c398841d0eaa 0xc14317879a8133 0x1f3470b80990f66 0xe421783b70096))) (q (q (w 0xdc39884bf0056 0xae21b847907e2 0xac47983d90031 0x6623c83f10022) (w 0xd447980f30035 0x3421b870f0032 0x6601b87310022 0x58c13386150739)) (q (w 0x1e6c4d1820b0142 0x1cc32a8a370a76 0x11a450288f307b2 0x341f880190faa) (w 0x4601b87310022 0x3454180870699 0x443e780370e62 0x66006834c8023)))) (q (q (q (w 0x6e27986b5004d 0x1cf2013c0450f35 0xd240c880e11782 0x1e9c1d987f9151a) (w 0x46418289888057 0x18ac41788570056 0x20dc17386a50486 0x30a2015c73d0e36)) (q (w 0x7740158831067a 0x90c418402b8626 0x20dc65c882f110a 0xd4094802a806b) (w 0xb9c2198a630862 0x10dc38d8435106e 0x1384045402b99b2 0xc6431689250b2a))) (q (q (w 0x16042bd827d0a7a 0xb9c01588310962 0x10dc53188370e36 0xae189800d086a) (w 0xd2c5528ac71459 0xde072821e806b 0x1ecc006857d0fad 0xc2c02e83050073)) (q (w 0xf1c3e8404585fe 0xc143d9800d0702 0xbfc022830d0e62 0x11617f88f315fe) (w 0x20544148cf5100d 0x1cfa025c47708e2 0x1ce39e873909de 0x2bfa04cc0171361)))))))) (q (q (q (q (q (q (q (w 0xddc60240f3872e 0x155458585368217 0x12ac1ba833f079e 0x2c641ac8b5b1882) (w 0x28b40798aa4821f 0x3ce08783590302 0x26bc1f68afd027d 0x11bc186874b067e)) (q (w 0x310458c84ab01e6 0x9ea079c2ff06b2 0x2a4079830b0042 0xe5c2284021853e) (w 0x5dc6108aff0272 0x8429682230466 0x3cc002829f0afe 0x1d1c6e68a948043))) (q (q (w 0x342b740a98e02 0xd9c225856c81e7 0x2a429c82d115fe 0x18dc493866b01e6) (w 0x11408982ff001a 0x2a60108003000a 0x2a458b80190e5d 0x386c186802105fe)) (q (w 0x10dc3d6831a8033 0x341ce8635086a 0x1402283050032 0x28da00cc2ff0006) (w 0x3192010c07100da 0x327a022cc6f0816 0x17d2054c00719f2 0x43e01280f386aa)))) (q (q (q (w 0x1554208848d0afd 0x4b619f81178796 0x1a8428b8d05037d 0x7ce58f837709ea) (w 0x103210fc4b317d5 0x138c22b4223844e 0x27ba113c7c7107a 0x106a119c745061e)) (q (w 0x1cac1f74243860e 0x9ee36585dd11fa 0x2e5a18cc4270e85 0x1f6a18dc75d03aa) (w 0x20a4307800d0366 0xc643c987710fda 0x107c15b82628633 0xcf61ce8615011e))) (q (q (w 0x992121c2430631 0x23ac3654319851e 0x10640de4359835a 0xd9661c8118837b) (w 0xde21b7c19b1889 0x3420f81c1056e 0xc2c3c043758626 0x22c43d943b185fe)) (q (w 0xfde06d870e87e3 0x113a20dc30d12c5 0x133c373442785ba 0x168c1b8445785fe) (w 0xc14373870102da 0x1bdc37f83070dca 0x1bac019846686e3 0xb7409d86dc891b))))) (q (q (q (q (w 0x18d4362848d0b1e 0x1c042d1839d0086 0x12361b886e90dfe 0x14dc03781270171) (w 0x2e61e98a831a16 0xb744cc83510d89 0xdf44d784e10dba 0x1bcc1b886e90b46)) (q (w 0x14fc121853d0172 0xd4637f8701091a 0xdf662b8c550dc5 0x2e4012887106a2) (w 0x123429e853f0486 0x14e205cc6ff0e02 0x1bac16986ff0b46 0x1ba438080b905fe))) (q (q (w 0x49c36f40b986e2 0x10dc35d813e86a3 0x2a0c1a88111004a 0x17fc2588bdb004a) (w 0xdf45ed43518172 0x1b9422b813e86e3 0x14da22bc049008e 0x2cc2246c3ed07d2)) (q (w 0x1bac36f8aa701a6 0x9f40438325024e 0xfa41f684110afe 0x7fc530813e89bb) (w 0x133c18686e68a3f 0x115c28f86e500a6 0xcfc1f583970752 0x26bc37986dd09ba)))) (q (q (q (w 0x21c402b837114c6 0x1c0437b80b906a2 0xd46426810e8173 0xd445d0899114c5) (w 0x1b7a1a8c40d07d2 0x2ddc37581350b9e 0x90c5ec86ff0b46 0x298c36e86f3021e)) (q (w 0x1c041a8834f135e 0x10d408740b98172 0x94438837c821f 0xd4605c88f9086a) (w 0xc9c36f800d0629 0x1bcc0438519024e 0x2e841b1844b0dba 0x2e421a835111f2))) (q (q (w 0x8fc2a08b22862b 0x14a437f83950392 0x1a9c2bd8481098a 0x199c29e8883143a) (w 0x4ac2008ac10cd2 0xdb418a8411076e 0x1bbc59386f908c2 0x2e84608834106c6)) (q (w 0x1bdc12186ed0dc2 0x2e421a86f311f2 0x72605c844306a2 0x23e211fc4350171) (w 0x8fc0e480b917ae 0x12d436e40b986a2 0x1bac15687010896 0x8fe18481c98dd2)))))) (q (q (q (q (q (w 0x2a0a18ac575129d 0xfca1a8c6f3010e 0x6cc0e1437185a6 0x1b7c37a86ed0dc2) (w 0x72411f86eb001a 0x7261ef8cb28367 0x6ca11fc46108b5 0x2e41df437d85fa)) (q (w 0x169416e8452872b 0x23e421a8c108753 0x90c10a83a90e02 0xbfc37380b90df6) (w 0x4d436f80d1072a 0x1ba40d9813b0dba 0x2c235439586fa 0xc542a981870cf6))) (q (q (w 0x107a005c9d105fe 0x169406884d906a2 0x1b7c1ca800b0e02 0x1bec09d81350dba) (w 0xdf437481b30172 0x1bfc2d4848e86a3 0x1b7409a86df06a2 0xdf437481b30276)) (q (w 0x45205cc0b90df6 0x28b4121435189c2 0x28741a8859c86fb 0x333422a86690596) (w 0x90a1a8c1a906da 0x6a410640938126 0xe566338242841b 0x1fa1d4c6d50e71)))) (q (q (q (w 0x6a41f7407f886a 0x17438587a90f32 0xa3c38a8a18877f 0x17b412143df81a2) (w 0x15ac6eb859307d7 0x2042ec89cb02da 0x6840b285cb05ae 0x20940a2816b0286)) (q (w 0xacc30681a90fd2 0xfce00682ff00ba 0x161c6d685250201 0x272c15e83f30b4a) (w 0x118c04085d911d2 0x16ec2e5867705ae 0x5ac0b281a10286 0x1fa4412814502da))) (q (q (w 0x174159860d0352 0x20e2040c00d05fe 0x29c3d4410180ae 0x1cfa0a2c00d05fe) (w 0x1ea41478145026a 0xf7a0a2c00d05fe 0x117404785db0b7e 0x4ec09a871d0e7e)) (q (w 0x209400682ff0f52 0x4f437c42d78fd2 0x1f0408089ef05ae 0x3417e81dd001a) (w 0x9f414080808203 0x23c13d82750a56 0x4d437c871d0e7e 0x1ea40ee813d0276))))) (q (q (q (q (w 0x1f043f4882505fe 0x40428486a305fa 0x83c4e24081801a 0x98c0b2816b042e) (w 0x16943d5410184ca 0xb5e00682ff0f62 0x1f406782e90205 0xa042f189c50c4e)) (q (w 0x1d1c2d28740819f 0x1eac2d487ae8207 0x14aa140c00d05fe 0x50c0068313019e) (w 0x5942d281a30352 0x17642e9827502d6 0x90a067c08f018a 0x33c12c81010016))) (q (q (w 0x31413a85db0b7e 0x1c343978dd7011e 0x4ec09a85a50dd2 0x1ed46d686d1027a) (w 0xbfc1a9860d0f7a 0x33e04081a9001a 0x5b43df832702ad 0x3142ed85bf04ca)) (q (w 0x1ba44f786c7051e 0x774006813d00ae 0x33e06780810352 0x40638085a30dfd) (w 0x33a189c00d027a 0x1e62067c00d05fa 0xf7e00682ff06a6 0x23c1a9813d0dd1)))) (q (q (q (w 0x6a41ef800d019e 0x4d440e40cf8102 0x33c04081a9001a 0x226c42e8cb68103) (w 0xc9c00640cf94da 0x1ec42d187ae864f 0xee436a808f07bf 0xbfc09a80570626)) (q (w 0x2f0407043f3801a 0x115604780b88803 0x3409d83ef0d9d 0xbf4368860b08af) (w 0x35ea22dc00d0606 0x145c27f84fd1372 0x2caa22dc55908b6 0x182c35884c7143e))) (q (q (w 0x13840ab86d10d46 0x14cc2ce845f08d6 0x8b403b845b086a 0x82c04082ff045e) (w 0x3418182fd064e 0x11ac70986fc88b7 0x110c47c815706c6 0xa9430b876689bb)) (q (w 0x13f6006830305fa 0x13f439689bf0e79 0x184c1b183a50e42 0x104447c8157071e) (w 0x8d43fb800900ee 0x112c09e851909ba 0x57c1258503086a 0x82c04082ff08b6))))))) (q (q (q (q (q (q (w 0x3418182fd064e 0xc74005822e846b 0xbf417f82350536 0x14ac1ef4235801a) (w 0x4d417f83b90626 0x26bc27e4313801a 0x82c56c838f94c6 0xbf436383030772)) (q (w 0x1dc59e43a5801a 0x57c19d822f045a 0xe942358aa9071e 0xee410582ff0a2e) (w 0x3417e86c70606 0x2e4309438f80ae 0xbfc09e86d5011e 0xe9608182d7001a))) (q (q (w 0xc9c11a8303071e 0x3211ac081001a 0x20c211ac2350642 0xf7a190c8370b4a) (w 0x152a1c7c00d05fe 0x321efc2a50102 0x168c41a445b8606 0x14ec12144dd906e)) (q (w 0xfce04083f289fb 0x10d4552836316d5 0xfcc223800d11f2 0xc0c1f787348a07) (w 0x140c38982fd0f6e 0xfcc2258081001a 0x147e1b68c788a07 0x166c1f783030d0d)))) (q (q (q (w 0xbf428b82010ca6 0x14ae006887d0896 0x1a441b684351b79 0x9521b6c9d70b36) (w 0x14dc1ed806b0646 0x156c21a8443004a 0x3411a835306da 0xe7c29584ff09c2)) (q (w 0xc8e1f980810a06 0x15342f080b7134d 0xc0c13e86130bbe 0x55c09e806b04aa) (w 0xbf429b83b707b6 0x110c225802501c2 0x20417f855b086a 0x140c1cf800d046a))) (q (q (w 0x165c29a406b87e6 0x13fc191806b19f2 0xfcc11a80810a56 0x2de06d835080d7) (w 0x142462f81450df1 0x51600683f30536 0x1e8c37986230e71 0x249c09e8145022a)) (q (w 0x78c2fd8601144e 0x140c040800d05fe 0x1ac18184e10486 0x147c3dd406b801a) (w 0xbf421a806b0f82 0xfcc040800d09c2 0x2d7c006406b8a06 0x36f2035c06b022b))))) (q (q (q (q (w 0x194c21a8251016e 0xbe417b89d70b36 0xa6c03582ef05f6 0x1ae281800d07e6) (w 0x80c4ab84431371 0x1ae1f9806b001a 0x13f205bc2070d3d 0x5161db845f0a42)) (q (w 0x82413e853d019d 0x20439e8461137a 0xc0c17e83de819f 0x55e006844b086a) (w 0x55c3978b51019d 0x3418182fd03ba 0x2c121846f11f2 0x1cfa067c00d05fa))) (q (q (w 0x33c006830302ae 0x3fc17e83be819f 0x3fe0ee800d05fe 0xbfc07f813b0e15) (w 0x1cb207fc0cf001a 0x33c07f81578606 0x115a067c00d05fe 0x182c1a986d10102)) (q (w 0x33c035800d0606 0x4d404083a4819f 0x1ae067800d00d6 0x2063e185a50f91) (w 0x33e0b2828b04c9 0xaf412182410b25 0x9ec0d085bd04c6 0x23a44e585bf01a2)))) (q (q (q (w 0x17642ed86e90dee 0x169417e816502da 0x184c36a82751782 0x1b7c37d895f01c2) (w 0x1bd405c86e10dba 0x12fc17f86e70dda 0x4d409d856b00d6 0x19a05cc057001a)) (q (w 0x5ac2db807d0782 0x164c0a986ad123e 0x1172033c06b097e 0x11c439d85251a72) (w 0x33a07fc21508ee 0x1cca067c16510b6 0x81e19783330c5e 0x164a033c0cf00ce))) (q (q (w 0x15d435d40cf8d4e 0x90a11ac00d0413 0x13545d8845f180e 0x14f42f4839b072e) (w 0x1aec040857f0956 0x15c00682fd064a 0x23c06285d91396 0x4d403582350206)) (q (w 0x20605c8057001a 0x40e08180b30641 0x8d600682ff0891 0x135c0cf87c50751) (w 0x30442cb80e10c26 0x42c1b3833f0afe 0x304c60a8e07180a 0x344411a813b05fe)))))) (q (q (q (q (q (w 0x2c2368243064a 0x40c035835303ba 0x3409a80570172 0x5b410d410b8102) (w 0x289210dc899123e 0x3841de821b0d5a 0x8d410a800d05fe 0x1aec00280688437)) (q (w 0x4d417f8ba10392 0x1a410d8cac80d3 0x90c1928d110276 0x20408183530016) (w 0x4d408580570172 0x2040818435001a 0x2e402b800d026a 0x11b4609879480d3))) (q (q (w 0x3417f806b03ba 0x1f41e185b48103 0x1f606880890432 0x22616a82110579) (w 0x321c040807d0f45 0x6843d2879d08f2 0x7943cc83ef034e 0x90c00682ff0e5a)) (q (w 0x1f410487a680fb 0x23f400582430112 0x17642ed85dd11d2 0xd4c3cc86cb01a2) (w 0x1eac16b870b0e5a 0x4d409d82ff00d2 0x2e05c8057001a 0xc0c1dc804f071d)))) (q (q (q (w 0x15e0058101001a 0x1a60128d4f14c5 0x1ac679804f0501 0x116c679860a80fb) (w 0x2262d486fa8103 0x20403e86ff19e6 0x23e205cc00b00d6 0x372c279887d1b6a)) (q (w 0x1bfc2d482fd0df6 0x1ac0af800b03ba 0x2e2081c00d05ee 0x3202bc057064e) (w 0xee205cc06b08fe 0xbf418186c7014e 0x90a053c38f001a 0x11a466e410b9786))) (q (q (w 0x189417441c985fa 0x1b6c0ba42098b9a 0x29c1218a6f08d2 0x58c03583130416) (w 0x4541c7816d09ba 0x15c1c78101051e 0x1b1a053c0b90016 0x1c8c1dc85c705fa)) (q (w 0x404006813b026a 0x29c05c884b071e 0x11a40ca41158016 0x1ac08a824314de) (w 0xe3c0b684dd02c6 0x45605c800b00ae 0x16620cac2fd19b9 0xc4c39183b904ba))))) (q (q (q (q (w 0xe3c006813b026a 0xbf436382151096 0x5b426e81c90486 0x340ee815f071e) (w 0x29c08a800b00d6 0x164a053c0570172 0xb040d080ff1432 0xd742ec88e91396)) (q (w 0x85409d86cf0d7e 0x182c234808f0486 0xd4c368830319ae 0x40c0b2816d0d26) (w 0x29c02683470502 0x8dc02b81630282 0x1ac00584bf001a 0xd601a8bc280af))) (q (q (w 0x23f459084b703cd 0x2f8c48f85dd0cda 0x1a4c0b6860b00d6 0xc0c36880350502) (w 0x111c60581dd05fa 0x13ec21a86b111f2 0x3403580570c92 0xbf46e540358016)) (q (w 0x1ac0ee800d19f2 0x29c1008cf2814f 0x15c035800d006a 0x1346ae8650806b) (w 0x1ac0068057006a 0x2cc26e40358016 0x2c080838f0772 0x3402682031b02)))) (q (q (q (w 0x3409a800b006a 0x124425788f8809b 0x2040b1807c80af 0x1f6035800b009a) (w 0x15c053c355016d 0xd4026800d155a 0x47202bc06b0016 0x10d435880e5077a)) (q (w 0xedc55140b78486 0x6541a08283043a 0x38405b8469145a 0x176c32e807d00ae) (w 0x77417f808f018a 0x3455686d102b6 0xd4026808106a6 0x1bfa02bc06b0016))) (q (q (w 0xa0402b807d8112 0x1ac01a804d155a 0x38202bc00b001a 0x69c0d082d500ce) (w 0x3fc36b80a70282 0x23c02786d51432 0xdbc305897d0d9e 0x161417f83030276)) (q (w 0x90c10a807d08f2 0x1ac414083530da2 0x64c0cd8a6f086a 0x134556800b00ae) (w 0x13e006806b006a 0x3418180b30c15 0x13c00586930502 0xd40268dbb00fa))))))))) (q (q (q (q (q (q (q (q (w 0x4f4035800d0016 0x1154339400b801a 0x3400585fc806b 0x90a006c5390017) (w 0x2c1a6404d9856 0x15e3c28566809f 0x14e2033c44700fd 0x2c3e187d901f6)) (q (w 0x75c05680a880d7 0x1fe00585ce80fb 0x274a040c00b0371 0x196c02e40898016) (w 0x2b60058316814f 0x90a059c9310485 0x88412140b787a6 0x3fe11282428173))) (q (q (w 0x90a080c5570485 0x14cc12141038a6a 0x65629b8242822b 0x90a0cdc4690485) (w 0x147423741a1916a 0x7262a982428373 0x90a100c00b0ae5 0xf3c12142038796)) (q (w 0x8661ec82428423 0x144210dc00b0b21 0x2c2c642218016 0x8d6005858e844b) (w 0x90a117c51d045d 0x8ac12142518aaa 0x8a611482428457 0x90a0edc00b03b5)))) (q (q (q (w 0x1474236425594a6 0xa06545824284f7 0xde2141cb3d0485 0x2c1c4428b8016) (w 0xb065d78242857b 0x10a16bc8730485 0x2c1ce40438016 0xbbe00583a085d3)) (q (w 0xff217bc00b0799 0x2c1ff42f98016 0xc4e0058b9485f7 0x90a18bc6990485) (w 0x2c20f43218db6 0xc9600584208647 0x90a193c51d17b1 0x2ec41214347985a))) (q (q (w 0xd4628e8bd6869b 0x90a1a9c84d0485 0x1dcc121435597d2 0xdbe52f824286db) (w 0x90a1bcc6d90485 0x2c2f54389984a 0xe5e62b8242871f 0x30421cec4030485)) (q (w 0x2c4ea439f8a3a 0xe9663682428743 0x90a1d4cc690485 0x2d0c12143b987f2) (w 0xf060058916877f 0x15921e1cb4b0485 0x2c0db43cb8a3a 0xf364b28242836f))))) (q (q (q (q (w 0x90a1e7c92f0485 0x342c12143d397a2 0xf7e684824287b3 0x90a1f7c51d172d) (w 0x2ed412143f3970e 0xff628e8d0e87f3 0x90a1ffc00b0851 0x319412144038c3a)) (q (w 0xee01d8242883f 0x355a210c00b08a5 0x354412144298016 0x114e54182428893) (w 0x84a22ac00b0981 0x152412142138016 0x116e2f7824288af 0x133222ec9190485))) (q (q (w 0x2c09244698016 0x11b600584ce824b 0x13b2237c00b1381 0x2c4aa447f8016) (w 0x12de0058932895f 0x162a260c00b0a61 0x2c4cc44cd8016 0x9b6005826c899f)) (q (w 0x90a26ac6550485 0x9412144d79c22 0xca60058328804b 0x58201ec03d0485) (w 0x2c26c41618016 0x2c1cc44d98486 0x48628e81208733 0x1dda26ec00b0e11)))) (q (q (q (w 0x36ac12144ed8016 0x14460058c708a07 0x90a00fc00b003d 0x253c121417782ee) (w 0x7c60f882428a3f 0x33f202cc51d00b1 0x2c3b745218a3a 0x122600584888a57)) (q (w 0x1022296c00b0cf9 0x2c00744098016 0xb0e00582c2801f 0x90a298ca6f0485) (w 0x2c15c429d853a 0x123e005848e8573 0x18ca0c2c51d0309 0x147408245338a3a))) (q (q (w 0x6ee00581ba820b 0x90a29ac00b0c09 0x14741ee45379842 0x7660ec824287bb) (w 0x7020c3c1870485 0x2c3ad41c18016 0xf1e00583c68a73 0x101a157c2af0485)) (q (w 0x3b412144078016 0x14ee3bd824281db 0x90a0c1c00b0305 0x2c32b417b82f6) (w 0x4600882428a83 0x12a18dc51d0635 0x114121404b8a3a 0x45e08b8242808b)))))) (q (q (q (q (q (w 0x8c22a4c6710485 0x2c19e42318a3a 0xda60058368867b 0x90a246c48d0485) (w 0xc54121410f821e 0xdc60058370862b 0x832096c12d0485 0x2c2be420d8016)) (q (w 0x1a603482428017 0x90a03ec07d0485 0x3ec3e142439b22 0x14762308cec81f7) (w 0x7022a5c62b0399 0x115415f454d850e 0x12ea15fc0db05ba 0x11846ba44558cfe))) (q (q (w 0x25fc669454f85f6 0xd22a9c73d0e7e 0x12841104555827a 0x155e13e81cc8943) (w 0x15663cd82150209 0x1f543eb8cb70f35 0x14e610a85388ab7 0x8a2b2c2cb0019)) (q (w 0x1af22b3cab103fe 0x15b64a48c7d03f2 0x184a2b7c2cb0b55 0x1e6a2b9c303027a) (w 0xc243cc457d896a 0x4cc019458785ba 0xbaa2c6c1350b17 0x197417742eb85a6)))) (q (q (q (w 0x38e07181188b1f 0x1e62019c03304d9 0x3340404591860e 0xab42c8877c8b2b) (w 0x1ec409d879b0c22 0x1cb43ce874d0f4a 0x9b22c8c44b0262 0x249411245a384fa)) (q (w 0x10dc01245a58c5a 0x152e42b854a8b53 0x1e743a687a50c21 0x8ce11982ba8b6b) (w 0x16f627f81d507e5 0xfba2e3c46d00b9 0xbcc1fe45cd83aa 0x13fc24c45cf82be))) (q (q (w 0x174e5d68ba28933 0xbea2efcd710fa9 0x2d9c17445e19106 0x14ac16885708bcf) (w 0x1c743eb87c101b6 0x314c02e45719032 0x1a3419685508bd3 0xa142f185bb0d5e)) (q (w 0x7043d9432d84fe 0xfbc2e785150596 0x126412b85f309fe 0x1f5416884c08b9f) (w 0xcb22f5cdf30e36 0x67c40a8a0b0212 0xaec14480db0286 0x1424168852b1446))))) (q (q (q (q (w 0x85413d81c50b0a 0x295417485c50c6a 0x173c2f582ef0d4e 0x42621a844b0932) (w 0x282c2ce853d0ab1 0x1024260819f0596 0x95c08487d101b6 0x9ec21a849909fe)) (q (w 0x118438e40db8b9e 0x17b62f983ee8213 0x282c14481090659 0x17b416581d10382) (w 0x36c382870f0e32 0xbbc52a86a70bd6 0x1614284827b0b9e 0x10d424c844b038a))) (q (q (w 0x4261fb87d081b7 0x36e06d84f10b99 0x41a0e8c51504d9 0x342ea870f0212) (w 0x1264225843505d2 0x7545148344820f 0x13fc3e385150f66 0xfde33c820083ab)) (q (w 0x167429e82ef10d6 0x13fc08381d505e6 0x126412b80db0b7a 0x1e14069836489e3) (w 0x1c3c2788a470266 0x112c21a81990fa2 0x754179859d0a7a 0x126406d85bd020e)))) (q (q (q (w 0x1e12083c4ff04ae 0x95c52381330c22 0x1dd43f7882b0382 0x29f402e81070fba) (w 0x41e24c80db0b7a 0x21ac1fb826d0fb9 0xfcc2ce853d05de 0x36c27f81070596)) (q (w 0xcdc40f41998932 0x75612b8289119e 0x1f741e3828d0411 0x7543e987550fa2) (w 0x90452381330f0a 0x28bc53e805d0332 0x71412b858511f2 0xfcc24c844b086a))) (q (q (w 0x13fc08382cb01b6 0xe54037845281b7 0x26943cd4107874a 0x32465981350b0e) (w 0x1ec4141858104fa 0xa042c884350e16 0xf7c29e80b70892 0x11ac08383950456)) (q (w 0xf6401e874f0bae 0x8ac05b84531526 0xf0a01ec107072a 0x3d608380f507b2) (w 0xf607a83170079 0xdfc2358b7b146d 0x114c1ec803d016e 0x133c21a87b081eb))))))) (q (q (q (q (q (q (w 0xd7427085d9124a 0x1e64396870b09b6 0x175c07880ed0076 0xf64216806d0e9e) (w 0xee05b8453010e 0x1e7c04383410109 0x1cb41b380f506a6 0xe1c01e814f015e)) (q (w 0xf64229803b04aa 0x1b61a78a628077 0xec1a9803d08d6 0x10e42e9833e8077) (w 0xf60cd8bb709e6 0x184c09e852d0f35 0x1644385803b0222 0x1b2c385403b8f32))) (q (q (w 0x3a6074840881db 0xbba07ac247045d 0xb3c2c941998d4e 0x82649a82f683ab) (w 0x9b212ac29304d9 0x93c0544283850e 0x7f40fd8d771636 0x1ee03d82a083fb)) (q (w 0x6ea146c2890159 0x28fc3ef4337877a 0x249417b43658f5a 0xe96271854e86ff) (w 0x1c0a081c20b0205 0x5c05d84b50272 0x2ee17f873100e2 0xbbc32e88a90439)))) (q (q (q (w 0x2ec04383b70e6e 0x1d205dc3050e5e 0x1c470d862918aa 0x21c02740bb8176) (w 0xbe205dc0bb0787 0x26405e416982d2 0x1eca04cc0bb00e2 0x76a05dc3650f5a)) (q (w 0x72452c40bd850e 0x21c027869486cb 0x26420583ab00e2 0xeac00b805280e3) (w 0x5e04c840b00e2 0x26400b840b0d51 0x264205801712b6 0x10ac5894017824e))) (q (q (w 0x266092873080e3 0x1032092c01707e9 0x12cc2c04127802e 0x16bc16a82d887eb) (w 0x85406c80d50426 0x3560b2816b0a72 0x13a06cc0950631 0xb6607082d58142)) (q (w 0x11f424a84910e79 0x6f426681630682 0x185436f828f01b2 0x36617c865f05d2) (w 0x3620dec5ab0e61 0x3662b587370af2 0x1e7218cc25d04d9 0x1f2c18c83f7860a))))) (q (q (q (q (w 0xbe2204c04f05fa 0x10240f2440b924e 0x102624488b10f6a 0x10b63f180a10b41) (w 0xcc402e81a90571 0x143a21cc7b5066a 0xbe223ec0a1192a 0xc0421c418d831a)) (q (w 0xcbc0c6448985fa 0x12663f084918662 0xc1c399840900b9 0xc3c39944098612) (w 0x197c28780a109e3 0xcd410a85290d56 0xc3c21c45798666 0xadc05645878812))) (q (q (w 0xade3e588610cde 0x129420189e50fe1 0xadc13e82890fde 0x198431a88990c2a) (w 0x161c39980a10a1e 0x1ed424487cb0af2 0x1f8a15bc4090872 0xade24c82b701e6)) (q (w 0x2842201c3010f95 0xda204c333066a 0x1f8a01bc3330662 0xadc3f4847d1bb6) (w 0xc24399447d8932 0xc5c19f448988fa 0x33740af85130933 0xc3c244819b0ba6)))) (q (q (q (w 0x11f439982b70fd2 0x12a44c385308913 0x13cc0cd83d30e52 0xc5c0ba44a989ee) (w 0xd1c254815d15c2 0x1ccc12b830f0912 0xadc3f4819b08fa 0x6660cc840882eb)) (q (w 0xc243da417582ea 0x5d623e873302ea 0xade1c08a130875 0xd1e3f1830f040d) (w 0xadc204c2490fc1 0xdc29587e50e22 0xbe4174866b0c6a 0xcc419782fb11b2))) (q (q (w 0xc043e5830f0e66 0xade1a383070f6a 0xcbc19a85e1090d 0xadc3c1834782da) (w 0xcfa15bc1750fce 0x12542c0447d84a2 0x1fbc1778a550902 0x1f9c19a832f0512)) (q (w 0xadc201827d02ea 0xadc62e8782856f 0x5d43f38335065e 0x12045d384c4856f) (w 0xbbc17d8a55143a 0x1f9c19a8331065e 0x5d615b87e902ea 0xade19a832f13f5)))))) (q (q (q (q (q (w 0x10b415b80f30fcd 0x124432e8a550fc2 0xc243c1873305de 0xd1e1a387e68807) (w 0x121e0ba83b30fd5 0x1ed21d9c3b30fc1 0x122620181998332 0xd1c248c19b0d79)) (q (w 0x121c3f0878304ae 0x100c21c87e90912 0x25409986ec868f 0x163c1a387e30b42) (w 0x1f941ce8922812b 0x19ac24e80370fe2 0x1f9c15b86811106 0x163c3f4842d0922))) (q (q (w 0x25439984390912 0x100c3da84870fc2 0x5d43f582570f06 0x8421d80f6812b) (w 0x2dc229839d146e 0x82401b40218222 0x1ed401080f78fca 0x252010c095060e)) (q (w 0x19ac01b4209860e 0x1ed408380f6806f 0x95c010846b0412 0x252010c09509e2) (w 0x3de3f18207061e 0x8240cc40218042 0x1fac1d980210333 0x1104388402182ea)))) (q (q (q (w 0xc043e582890a56 0x15941f94207812a 0x13843e582070fde 0x18d450e86090602) (w 0x8243da82e905f6 0xdc3994207812a 0xc1c18782f90f6a 0x846ed80f6806f)) (q (w 0x192c198832f0812 0xdc3f2402185f2 0x287455787f1040e 0x66401087e905f6) (w 0x5d43f583350662 0x30c3994021812a 0x1b60368352806f 0x1fc204ac02107ed))) (q (q (w 0xc143da82ad086a 0x843ce82ff0f96 0x141c1bc8cf88187 0x367c67940f78d42) (w 0x66c56d84571416 0x2e41e688da82eb 0xc3401b40b982be 0xccc19880950f6a)) (q (w 0x30c3f280210f3a 0x31c4ca838a8043 0x107c12582c50f1a 0xb5c0cb811509fa) (w 0x66c64c80050006 0xc5a001c37d0302 0x252401240378336 0xc01b83db012b))))) (q (q (q (q (w 0xe002819b1932 0x31bc1be81f90129 0xe2a04ac0030336 0xdc1ed40c38756) (w 0x31c0618009083e 0xc1c0fa81f908ba 0xc0cd8c6f06fa 0x9cc27e4095812a)) (q (w 0xc82061c37d0336 0x2541be819b04e6 0x4540bf83da822b 0x2404a837d0186) (w 0x474435840e8187 0x32c3b382a50bb6 0xc34137844b0e0e 0x57c27e83d3076e))) (q (q (w 0x6fc29e82290716 0xc141b68149180a 0x66c25e8c4d0672 0xbfc00182d7032e) (w 0x30c1be809502fa 0x9cc36184fc8197 0x65c0cd84ab02f6 0x5d405c83d2822b)) (q (w 0x454065827904e6 0x25416b837d0336 0x8a40a440b98186 0x106c1c540cb8642) (w 0x32c05c845d018e 0xc04a817d0186 0xb02001c19b06fa 0x9ac6bd858109f6)))) (q (q (q (w 0xcfc5df80b302f2 0xb0204ac19b018e 0x25420f85971176 0xdb4004845b07b6) (w 0xd2c1b1834f0716 0x31c22e80b3067e 0x66c18b80030336 0x165c012836c812b)) (q (w 0xd2c24c40b9862e 0xc27c819b0172 0x42c1a58bf08173 0x2e4221834d0187) (w 0x30c00140b98006 0x30e0cd8317069a 0x6fa065c0371602 0x2b8422d83050012))) (q (q (w 0xdb40c981e91af6 0xd8c1a783bf0a32 0xc0cd8339177e 0x30c0e984d10172) (w 0xe0658037012a 0x6ec145853d15ed 0x2562a58118806f 0xcfa05cc563067d)) (q (w 0xab43dd40c386f6 0x42e0cd83d28197 0xd6c20a80b70005 0x4762298002822b) (w 0x50418c87a509b9 0x23f4174846f03ca 0x11ba0a4c02105f6 0x28d412440918122)))))))) (q (q (q (q (q (q (q (w 0x51c6c9876482bf 0x16ac3ec41758282 0x5f61ad837c82f3 0x5f20bfc4b70fb1) (w 0x18e200ec115003a 0x11b441841158816 0x3bc2ca874082fb 0xd04042874081df)) (q (w 0xcfc1cb840d0ffa 0x2bc037819507da 0xd9c5498453010e 0x1be10c80ef085e) (w 0x1d04042c0a10229 0x65429e82348303 0x16642ec820b124a 0x64e16e80a106ba))) (q (q (w 0x3fc18181330555 0x3fe0ca857f1522 0x1b3431a830302f1 0x1d0407f853d046a) (w 0x1c7c42282dd0326 0x1f0c10c8437086a 0x3fe3d5806f101a 0x10d438f81931089)) (q (w 0x5e63a087c3086e 0x5e20c9c4411089 0x1be037880d0432 0x1e1c21a83691089) (w 0xc0c12b87c30fb2 0xdfc11a406f80de 0x1f640ca82d30a7a 0x211410c82ff0452)))) (q (q (q (w 0x1eac07f806e82f3 0x10d40bc87c280df 0xb2c0bf406f80de 0x17408f82c905fa) (w 0xc14183819b09a6 0x1bc00281a109fa 0x240778219085e 0x310c042880c81ff)) (q (w 0x11ac1c683050f56 0x68410c84fd01fe 0x3bc002800900de 0x1be03783090e82) (w 0xba2042c68d093d 0x3fe185805d07ae 0xc340bcc2ff0e82 0xd6421a884482ff))) (q (q (w 0x1f0c38f81330e82 0x28416986b8832f 0x4dc3a088450fb2 0x1f0c0cb812f0882) (w 0x166438f41378f56 0x5fc1058136832f 0x15fc4214137901a 0x1eac37d820b057a)) (q (w 0x8bc122880d026e 0xc343a0419980de 0xbfc31b8927047a 0x203409b86fb0332) (w 0x318c20841998ffa 0x318c2088198837f 0x66603b80050012 0x84c64d819301f5))))) (q (q (q (q (w 0x1f64185805d1b5a 0x28dc41c87c305fe 0x11046d480fa8327 0x83428287d883a7) (w 0x84c0e9884505a6 0x20e43e188270eda 0x65c3a041e98042 0x1d0405087c3086e)) (q (w 0x65e40681930f56 0xe9c3ec87871665 0x110418e8da903a6 0x1d040508197108a) (w 0x8bc0f4805d061e 0x82c0c987ab01ea 0x1dc0778199146e 0x1de0ce880d00de))) (q (q (w 0x20343d589010e81 0x171470140f58612 0x211435684db05ba 0x248c294871f0736) (w 0x2c4422f843b067e 0x1bc3e180091b8e 0x64e21583d1076e 0x64c0cbc00b1071)) (q (w 0x17403787c3042a 0x6e40028c6e8333 0x10bc1d1806f146e 0xc143e141d381de) (w 0x74c249816307f6 0x20e4217805d0746 0x28dc17d88fd0372 0x21120e9c06f01de)))) (q (q (q (w 0x28ac491843b192e 0x84c0cc87c303a6 0x1bc3e182151072 0x64c51b419980ba) (w 0x1f0c10a80ef0332 0x2234317419380de 0xf5440683b70856 0xc2c3d5830f0e82)) (q (w 0xba417e83d68333 0xc240cc805d0e82 0x371c6d6846883a7 0x1eac0c9827b023e) (w 0x66402e8009061a 0x1720c9c06f03a6 0x64c0294197832e 0x2400281971972))) (q (q (w 0x64e0e987c30332 0x1746d685e700b9 0x65e0778193146e 0x21c08a4199861e) (w 0x23c30341158332 0x1dc125822e83a7 0xa1c0e9407780de 0x45403c80830df6)) (q (w 0x1d043e1806f0fb2 0x211412b80770332 0xc0407781930882 0xc040354077832e) (w 0x65c211819700ee 0x3d203cc30700ef 0x3d617c8077060a 0xb2c17e84290fb1)))))) (q (q (q (q (q (w 0x1bec021862b0f56 0x47c0db83411436 0x1e4641883100ba 0x1bc0dc8005060a) (w 0x3bc03b8a371072 0xb2208ac0f50326 0xae40cf8115037e 0x3d4641883108c2)) (q (w 0xc14217836700f2 0x28dc41c81b900ee 0x3bc00480050326 0x6043d5406f80de) (w 0x1de4068309060a 0xf54208808708dd 0x1ff4184874100ee 0x24437d407780de))) (q (q (w 0x1ff40ce880d026e 0x1e63a0807700de 0x2032048c2ff01fd 0x1eaa07ac74105aa) (w 0x2463a080f50122 0x249c3a086230df5 0x37ea07ac7ab05f2 0x5e407a87970106)) (q (w 0x1ff407782f9124e 0x1e43a0807700de 0x172037c09107aa 0x84174830f0a22) (w 0xc0c3ec88270eda 0x1bc03b87c300b6 0x1f6202dc06f0986 0xc2407d406f8506)))) (q (q (q (w 0x18ac3ec812f0b56 0x47203bc3030086 0x1bc37d4079815e 0xc343d5830300ee) (w 0xf3c1fc82b080df 0x1f6405e86fa80ef 0x172041c0350276 0x20a048c0210c22)) (q (w 0x1d040bf87ab0272 0x1fc40d408380de 0x1d0402d80830e3e 0x294208408380de) (w 0x2f601089c4815f 0x16da077c0210b65 0x842dc40f58042 0x3fe010864081f7))) (q (q (w 0x37a08ac0210b5d 0x8464340df8042 0x4de0108aaa825f 0x1372073c02101cd) (w 0x8430d41798042 0x60601083ae82ff 0x20c9c0210c21 0x8406a40018042)) (q (w 0x35631580ac8043 0x4a0cbc1110549 0xbfc2b9419985fe 0x1ecc247870e833b) (w 0x64a0e9c731037f 0x64a0f4c7190e0a 0x14b40fac7bd0ea2 0x12d438141e983d2))))) (q (q (q (q (w 0x1740e981e90e5e 0x7e6156874683d3 0x35cc2d542078e5e 0x180c106c1190413) (w 0x18dc17489270c6a 0x12602481e88453 0x16c20f4c34b0d51 0xc1417f84370092)) (q (w 0x2ec0064049861a 0x1d343d28090845f 0x170441e424b8f36 0x20fc3d487d70f82) (w 0x383c0f48a6284d7 0x674050824a83d3 0x1cf20cec0e1009e 0x674396824b88da))) (q (q (w 0x1742d8804703d2 0x298c50980491c1e 0x1b4c0f940478706 0xd7c056404989ea) (w 0x7a60b184b6833b 0xc1441083c70f91 0x95c18687470f62 0x9be47f82fa83e7)) (q (w 0x1ba2139c9e50e8d 0x8f63db872f047a 0x9e6210825b0645 0xa9628f82af0971) (w 0x632155ccf90f19 0x11ec292418d8686 0x288c461828c8563 0x5440e687cc856f)))) (q (q (q (w 0xb5e047804e858b 0xc1e3e880e50f65 0x91612782450329 0x2b82112c53d0449) (w 0x24dc68e424f8336 0x2ee40438264861f 0x5341e9432182da 0x109c3ef432f829e)) (q (w 0xcc63d9870f0fba 0x212a199ce070981 0x18d41744227844e 0x80c1288194866b) (w 0x4960928a44832b 0x13207fc5bb01fd 0x564197404d814a 0x10c3158208814b))) (q (q (w 0xdca101c2e90c06 0xae2077c0ef0c8a 0x172016c02d005e 0xb9c29a41fb83f6) (w 0xcbe169854c8413 0x276c133820b0289 0xb408c414582da 0x84610885368673)) (q (w 0x1721a3c37708f9 0xef43dd434b9492 0xd362928523042a 0x18fa1a7c0a10a19) (w 0x72c3a2405b80b6 0x32e065882086b7 0x50c0f0c14103c1 0xd7e2c8870a86bb))))))) (q (q (q (q (w 0x19da01dc0a10075 0x1cc21b4c46501f6 0x12c44d7435b86b6 0xf2c0ae820486db) (w 0x8161f78cf31996 0x67c23f43738ade 0x18d46f0863c86fb 0x1ef404887c705d2)) (q (w 0x1d5c13640918ea2 0xf1c04887b286ff 0x122c09c87528123 0xe2e09c86f28707) (w 0xe3640a87610325 0x1e8c144838306e9 0x18d41c6805d0616 0x1eec3e8881f05d2))) (q (q (w 0x4e438740918122 0x47408943838dd6 0x11321c6c0870142 0x1721cbc4f3145e) (w 0x2cca1cdc30b03ea 0x172a1cec1970176 0x5fc3d743a3826e 0x1c2a1d3c82b0eea)) (q (w 0xf1c3e843af8a5a 0x11cc23a82208767 0xf1e114805c877f 0x11220e8c39b03a1) (w 0x9dc63185311402 0x66c08e801d072a 0x17411481f484ef 0xb54089439b8616)))) (q (q (w 0x1c8c1ac884a8797 0xada1acc437086a 0x1f243d8872501a2 0x16ac31689251676) (w 0xade21b84350176 0x1f1c3d7821506b1 0x7ae0f58de086b3 0xe6c04882b706b1)) (q (w 0xd661448374856f 0x10dc5df80bb03d1 0x17401e819b14c6 0xf604882b70616) (w 0x10c421f80710581 0xf421a80718336 0x66c048827709aa 0x3d856e)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,143617366974359995321851920390),(1,129208120197234),(3,98967590600871),(5,7181131823),(6,532540),(7,409860005374976025),(8,8670956108524597166144),(9,139104932995264),(11,14161666199),(12,136903090692231),(13,9335137998015014060238),(14,1058472920454586482),(15,11142887389289694806063),(16,2332742053813671624023010051375133),(17,9187564043226314096814),(18,119861197521010),(19,864791190926000175),(21,9187514497025020796975),(22,58830448975883),(25,1116998272919208001),(26,83566574952471),(27,9186996507748172447766),(28,1053947878403735599),(29,66195551632414177451302935),(30,614089292400711531263110422559),(31,1302574),(32,19194404895),(33,413),(34,38386042735230309766337391595998986354),(35,14698537099),(36,1085496716705767610),(37,1666451723256750181),(38,118207768846450),(39,253974),(40,864793391157166135),(42,1035933471706898479),(43,1116998272919257118),(44,1139543212648153203),(45,1080984316354281584),(46,1425454),(51,139103926280399),(52,128107534729330),(53,1080969476168712304),(54,127008291610738),(55,16107430000),(56,5111781310923926682495376069640306),(57,7505070978810781734718419558088734),(58,13423067166),(59,626465971271593633750669525106),(60,8671010164365583343730),(61,626472924403049035413115551896),(62,1121528813869924466),(63,6107160605),(64,253978),(65,16107331696),(66,1837530227665584168),(68,175930249584669),(69,136905372827849),(70,11879440430),(72,1117012567241736223),(73,9335174026812032729202),(74,35737886253082),(76,9150449851754554556446),(82,9298275986130812846194),(83,136905372278830),(84,9187564043223227007144),(85,118210788794503),(86,175926223011896),(87,118211594100883),(88,132504574214174),(89,1062978720179241074),(90,139101107110040),(91,120410953375858),(92,1121531011081502901),(93,1135012671697158205),(94,264949393471234821048244518918),(96,103367400792108542871592982),(97,1058466323184050376),(98,19193389078),(99,129207784546474),(101,1135026965347778625),(103,4694475664285441633123424192337446827991564322),(106,226503757889592),(107,113262180835386),(108,7895918115859816964126),(109,139104395567159),(111,14942272545964605792262),(112,14362787926),(113,157236269932555),(115,14942272559708702466054),(116,4243160996958571937803),(117,1139547611097563355),(118,10552357351059911786527),(119,262470491963684835303855570950),(121,15503909071),(122,1823976541990764550),(123,75264524660124914688647282),(124,10552519497145680912406),(125,1841990940500246534),(126,9298240006262598221958),(127,30226244885672274507923490),(128,136905640812658),(129,134155586125875),(130,70730646814484620961644594),(131,8338914727845095194738),(132,8043645193032022056987),(133,76171477279255116050219122),(134,7933045807684426907800),(135,139103724822642),(137,14362820694),(138,1751918947952836614),(139,1121514519010951282),(140,19193389082),(141,190221619118106),(142,1058472920454709362),(143,8855473083357954695207),(144,9298280541963484291187),(145,69520318997307479908802582),(146,14430101705),(147,118211393142935),(149,190221619183690),(150,9187446934790850691186),(151,255045873156951779398740230154),(155,14351814606019314769930),(162,7261870192064704909931283600498710),(164,819698567253188639),(165,94018043199622),(166,98416089710726),(167,124804368777350),(168,9150512907648506642489),(169,14905419600110310195234),(170,92918531571846),(171,106115086336030),(172,99515601338502),(175,6774572423133676802713414434701318),(176,6107578394),(180,47834259308566),(185,123617129618052973334986786),(186,1612415116274950179),(187,1139547610090717298),(188,15975330763532491046943),(189,9187537018878160076914),(190,1080990361922756655),(191,3689641581156973690911),(192,1837530777085706319),(193,11807033228537447759978),(194,7505070978810781986962331767668786),(195,1139547607003398258),(197,1612345298024603689),(198,56630687948874),(199,1121528812595151024),(200,129207314800799),(201,450395700019347487),(202,1121514519010885746),(203,981886983817388059),(204,139104932995255),(205,129208120270962),(206,292766964886265882),(208,842271545871089778),(214,11585118260681968443421),(215,247606446115881703097323814922),(216,9187577553474702426318),(217,12886147096),(219,517972787932479526),(220,15705333875),(221,63779392602162),(222,1441257444478517278),(223,864793393506025503),(224,4362567736),(225,1531950),(228,139104933027954),(229,8120705079),(230,21475369016),(231,9335137998015013798062),(232,9150449853947336671263),(233,864793393640996928),(234,276878198151856822737083150989925393887339331652485154),(235,136905372786861),(236,9335174026810422042738),(237,35737886253078),(240,166029410254883),(245,544971292730974230),(246,71032730817082911465283752),(247,132506721837223),(248,139104932995186),(249,138553096331388),(250,837705268711514143),(252,1134993971878518814),(253,132503030833198),(254,1121528813869998255),(256,1693419988130267192),(257,35738087710747),(258,626472622171607621113958744179),(259,1135009371282481182),(260,562985689629827098),(262,96725208690656086061342751),(264,1121520566727778418),(265,481918149437308975),(268,120410684416114),(269,208915598770236),(270,1540278906820018198),(271,16712081577),(272,202317723697256),(273,9187577554025263587538),(274,1711502556964683836),(275,76171477274726773384159297),(276,864726866542845983),(277,102816350888050),(278,837769598330101906),(279,1135012671697158209),(280,950359589014364275),(281,6369290704535133238451958136061982),(282,208915598835772),(286,86445796998760756637524026),(287,896306371617738378730550288463),(289,136901345615986),(290,115461137539186),(292,183623744045126),(293,1035914779405180958),(294,8486367051903113068566),(295,71032952232041246404968562),(296,136905641074802),(297,7084369463005371957271),(298,8120705049),(309,792357796619918106011788296298),(310,532536),(311,385062),(312,10552519500444350283835),(313,11807051201145991553054),(314,25841073643542),(316,2213875032562933686298),(317,15436898419),(320,124259512524914),(321,4362526745),(325,30790016974870),(326,1441218405574606903),(330,2434136757675242939008448914014232),(331,2434136759790973803798492227059736),(332,1121528264047263861),(333,139104932995265),(334,1121523863517569138),(336,9187523489386238115992),(338,76473745650164371492618354),(341,1058456975187476648),(342,8389140539),(343,139104932405362),(344,111829918476949987696984103),(347,9150449853950692171807),(348,58830449360938),(350,544983387359035417),(351,940939013525403961419945697309),(352,76171477279255118197964914),(353,35737819144217),(354,11807033213144284971086),(355,8389140509),(362,5838921759),(363,3691241497),(364,117659958435871),(372,432),(373,4612208498113751031867),(374,58035412769258448464633883),(375,420),(376,1139535512979595432),(378,12952387614),(379,416),(380,428),(381,424),(387,8043645209524696244251),(391,93699684065904603773206583),(393,58829979664463),(394,139104932913266),(395,15168348274),(396,35737819209751),(397,76473708761182570936647795),(398,9335174029561348718773),(399,131955221250102),(400,7261870225915882372859095769604143),(401,2080587798),(402,940939013525403965817992208413),(403,1135044011470151795),(404,56628540203050),(405,563016481593032760),(406,276899572657911084732245871725231149004965029429477410),(407,562985691509088281),(408,76171477085575591450533952),(409,65892287042749350055206967),(410,321),(411,522480784801194034),(412,1288088323876970507),(414,2250768520160596975641),(418,8892393559568301957176),(419,75264672234066509316030578),(421,1121528813870129198),(422,916141522391061676920597569591),(423,93695994163116321102151711),(424,1040451375120064627),(425,120410953269362),(426,9187537022178641166450),(428,4464404832252774834198),(429,1116998271307800606),(430,20267261987),(431,12214255644),(434,9335174029561080381554),(436,34458297014635613919461382),(438,136905372803229),(439,118209782112370),(440,14020966784797604585531),(441,6490997545790706143284233430261825),(444,136901480063090),(446,94012271190042),(447,1116994972370346042),(449,105557411463192),(452,986399381619105906),(453,119857304256536),(454,71032915135853724371771415),(455,4243215057748501389391),(457,13429788193594314154028),(458,1017933926738837618),(459,1139543212648358045),(460,837755846246457375),(462,5111707020012651605529463437385750),(463,981902930159935603),(464,35738154819626),(465,2028377149487147582856308617043978),(466,4612203994514123972650),(467,9150404781667179257887),(468,1017933926738862194),(470,1058466322848006215),(471,6715317440110234353695),(472,12281446446),(473,981890276178485279),(474,777474102996887604790609461278),(476,9187577556224219463794),(479,24696987749),(480,175926223003677),(481,1237023),(482,12470404365078758055954),(483,864786790329311263),(485,117660226871327),(487,1139547610090455154),(492,120410952753266),(494,8080637785666051260531),(495,1099002568590942322),(499,1085496717980688557),(501,139104932528242),(504,11142698213910786867247),(505,1139547610761625714),(506,136905372401833),(509,1360145915297783846),(510,9335169523759611019379),(511,8389558380),(512,1288147153386397727),(514,1121528812594921645),(515,36574286205931623916429337),(523,1121528814138876111),(530,1558295504352665629),(531,563016481592795165),(532,1441187618913443865),(546,1288149350664855583),(551,68727597850684),(553,120410952876146),(554,4612095891077415190557),(556,136355616964813),(561,194620672491619),(563,1441220604597854264),(564,3154460710),(565,15705358563),(566,6912663599),(567,5301854230),(581,96722109214379864847237176),(582,14295646322),(583,3959676957),(591,1621357445551800360),(592,7464223873909382567510261274869794),(593,891425031574052344718489354278),(598,136904701386921),(599,175926222970921),(603,35738154819622),(605,11585118278274758623261),(608,517946946456313882),(612,86445797025779051504599071),(614,66527433523256),(615,1711436585125765149),(619,74962293205176722878677106),(620,563012631691485213),(628,105563719991318),(630,63228026216474),(631,111829881547431942942285874),(638,124258908258418),(640,139104396075177),(641,8043744285425212391538),(643,136905372393641),(645,3408064),(650,9150449853955188408377),(653,70730204092622452745166912),(654,109412029908202684592807978),(655,139104932921458),(656,1135041810433212531),(661,1441187618846343197),(663,7583834172),(665,7505070978810781986970028349177906),(666,35738154688538),(668,4243233054552609906714),(669,1017931725836279922),(672,463903200903553035),(676,118211795402866),(678,35738154885145),(679,517973337956999210),(680,921139219441970303187357696050),(681,7342811701979354568379362254905374),(682,106106563321879),(683,21476352065),(684,579425458704555253046377447483),(685,7261682063566002567025611843829807),(686,1049465171444646094),(690,1548353),(691,9187564043226314186934),(694,1040455773166624950),(696,4746623647146921537925904060579895),(698,139104932929767),(699,10551929455767118389273),(702,864791187973128221),(709,1116998272919265337),(710,136351656960057),(712,12215099446),(713,4125806661722910743014263376384913609589063714),(717,837768498281513018),(719,8855491084563197567006),(721,1515585),(722,1445724207648178236),(723,7084369466306188484638),(724,118211325698162),(725,21475369020),(726,508942495779119126),(730,819690869933596703),(733,15089887040847405711394),(734,1139547611097047154),(735,3449143),(737,409853407164358685),(738,3547451),(739,11677786167),(740,3318025),(741,14315123789751604543522),(744,463901001343295510),(747,1058466323049701515),(751,886434588446978270551398080559),(753,14794739135668052885538),(754,75262716653999869247299648),(755,385066),(756,132506990256174),(761,16980582641),(763,3318099),(764,307042983687456028022492430370),(766,1581102),(767,126458267287752),(769,3547439),(777,963870386419859479),(778,3547447),(780,64473683330876377718920003313610309666),(783,487304290122605574901487157182466651111458),(792,139104932913359),(794,3547457),(795,3506368),(805,3514703),(807,3187027),(812,113260301787166),(815,3514711),(817,11437373171306787553299),(821,3514715),(823,1288077325875011610),(835,810742502202261534),(836,284753715308032908034016755737),(839,129206509101195),(846,108208195993507317894889510),(848,132506923385005),(851,3449203),(852,932353986195079307),(860,35738154688534),(864,29058392086),(868,1499182),(869,157234122448925),(874,25841342078998),(888,8634112156672665083962),(899,1058472916629209118),(932,8634112154473641828406),(945,9298023770806375309376),(947,1288149352678916127),(959,12765664862997775466522),(962,9150449851754554531870),(963,9150666030035837517881),(965,132503030800430),(967,981890284365807647),(968,981890284366577728),(976,138555177107571),(1017,9150296712868308394014),(1067,3383583),(1072,11437373169657520209951),(1083,1666466566462398514),(1085,131955221053470),(1089,3481959),(1100,3547423),(1101,1360143716006092842),(1110,166033168457775),(1112,166033436925999),(1113,11142887365099633491998),(1119,837771247731761298),(1124,105561438502976),(1127,9150404801458388541468),(1142,37783211917454912755327005),(1143,864790096045736000),(1148,2072776),(1150,3481903),(1155,113262583488576),(1167,29058523174),(1168,10552402388157576249399),(1169,16980336840),(1170,3416445),(1171,3514655),(1178,3416411),(1179,14430126103),(1186,139104932995256),(1203,8486484121853924925523),(1207,8486340029205837258813),(1215,8633787858466026315806),(1223,3481969),(1235,8486484158686758821927),(1239,1638557),(1245,8671005662968670707912),(1252,9298275992726473170974),(1253,3416435),(1260,132506721984687),(1261,108202661326189092844003375),(1262,13651153631026661179442),(1264,8634112159971199967296),(1266,175930249584699),(1267,1121514518809747640),(1268,1116976274834137143),(1277,13208332681418425950255),(1285,1139543212648317098),(1286,1666466560019808306),(1291,2066283061724846440470),(1297,11585073225236054728730),(1299,3416427),(1314,118211393167510),(1320,131954280882240),(1322,3449191),(1324,1121530463741853896),(1329,1794248),(1334,136905573728361),(1339,136905372827879),(1344,1139539913509036205),(1350,129207314800838),(1367,13356005721448725102666),(1372,138554640253160),(1373,950361788171845811),(1374,13872496542763753201720),(1378,1040449725517127830),(1381,1139539913509298381),(1384,1035946125889749192),(1388,1135039612953878729),(1392,8560329705972183711912),(1397,1441214007528054809),(1406,136905573720217),(1407,13893189767),(1414,136904701657257),(1417,119861130453138),(1421,136905574195431),(1422,131955221282874),(1423,1085496716705767594),(1434,123617277192009961460531234),(1437,1711436585998639164),(1461,16175136961),(1468,98967590625448),(1470,14429634643),(1471,157236269932573),(1477,136905573703833),(1481,1121523315976560841),(1484,139104932503705),(1492,1666456664482406450),(1493,1121523315976626377),(1499,1085496717980950733),(1503,127008761258150),(1504,157236001693727),(1513,157235464626202),(1519,1135044011469906035),(1522,11142315362309506523183),(1523,1139547610493149365),(1526,136901546647657),(1535,129758144053347),(1538,8670987639222433071242),(1539,13651113095330338922551),(1540,1139547611030405333),(1542,9298240006267967594703),(1545,8670987648569691291822),(1546,129207784562827),(1547,127007486197961),(1549,13208413748962376736809),(1560,10551947485560669921311),(1572,136904701190297),(1573,1085494518957547689),(1578,118211393167499),(1585,98416425255046),(1599,1612398074918617126),(1600,1040449725651321031),(1602,1058470171944542378),(1605,111829918476942290041921591),(1606,129204025663563),(1607,11437499272096421175334),(1609,128107534688406),(1613,562985691509047338),(1617,131955221332032),(1618,16711614581),(1623,138553096478876),(1625,7933045807683017572498),(1628,129207314800782),(1629,1139547610761617589),(1631,9335174030106943537182),(1637,1139544862318485692),(1640,108202698242195238399959087),(1642,131951999180830),(1643,9150666051479267508390),(1650,9298240006267967209642),(1655,129207314800775),(1657,139104396075184),(1660,124806650757288),(1661,132506654875817),(1664,9150404784419448447030),(1666,8707921662516351344815),(1670,355810211635912726),(1674,132506721984681),(1675,8486430102296889712670),(1677,1040418382992457758),(1678,11437499272096421175318),(1679,136905372541104),(1683,69518842685763405895426071),(1686,981870484633411611),(1691,75264524642109965081100456),(1695,1035926881885814886),(1701,9150620988537844391975),(1723,136905372786872),(1741,5111783787106199810167836115632335),(1743,98967926169768),(1752,10552672637127211860092),(1753,1288072928096935965),(1759,139104932520117),(1767,932353985121140783),(1771,9298212957725321977899),(1773,129208120172751),(1775,175929444278328),(1776,175929981149239),(1781,10552672637125332795516),(1795,981871590654828571),(1803,8486466157489234174016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298c25381ef177d 0x7be0cd828083d3 0x7a60cd81e90621 0x9de3e185150b59) (w 0xdd638580d10645 0x2ec1ba82890381 0xd642c84375874e 0x10d413b83a706ea)) (q (w 0x41c089803b03d2 0x24415b803d0336 0x305c531403d8222 0x10dc0df41e98702) (w 0xf601e81bf8122 0x10d446480bb1675 0x233a13bc41d086e 0xec215bc5150d96))) (q (q (w 0xd6617486031162 0x20fa1bac1a50575 0x9e4295439b855a 0x10c31580d105a2) (w 0x5340a78394874f 0x180c10681f4829b 0xbe4174862b124e 0x836185805d0086)) (q (w 0x8343d983590fad 0x4e4374420d807a 0xec601a804e86b3 0xf462c883cd8272) (w 0x249c05d82b70381 0x244106843505f2 0x1c3a048c20d07a2 0x1f343d98db3079a)))) (q (q (q (w 0x83417c89270f36 0x133c38742b78122 0xf363ef84e30f66 0x9b43c38289044d) (w 0xf2e07983ca844f 0x83415b80910f36 0xbe449387668123 0xade0e587c6841b)) (q (w 0x131a1e9c1cb0f4d 0xae20d2c1a509d6 0x154415a84c70726 0xb3c2dd86970d66) (w 0xad617786a7059a 0x1f1c168844b0e45 0x1bda15cc84b001a 0x1c021c9c71b0272))) (q (q (w 0x95605d813904aa 0x1d9a1ebc0351a39 0x249c1edc139086a 0x1b9a1bfc37f05f2) (w 0xbe449383db0616 0x9b41448293078e 0x1c92185c37f0572 0xa4c3808139091e)) (q (w 0xc2c3e482550382 0xab40e841c18572 0x169405641c18382 0x95621a830683a3) (w 0x9241c8802f01dd 0x2ec0ce402f813e 0x3be522833e813f 0x4465c419d8a92))))) (q (q (q (q (w 0xa4e21b870e8493 0xae63d980d181a2 0xbe449387cd17a6 0x6fe0e081be8617) (w 0x70608d8c8d0435 0x5e203ec21f00f9 0x20da10dc60306ba 0xf24640421f9936)) (q (w 0x15fa1bfc4110826 0x312c127439184a2 0x318c27e43c7894e 0x6e42b343c9802e) (w 0xef422a43db85fe 0xfbe40d871f108a 0xcfa1e3c19b078d 0xfde0cd81ef176e))) (q (q (w 0xda21a7c16d069d 0x5b463f4369828e 0x100e23687be87f3 0xcfc1a4812701dd) (w 0xbfc2aa879881df 0xec2298112824f 0x2764029403b810e 0x32e45468a6306c6)) (q (w 0x2daa029c04719de 0x3b43cc406980d2 0x249c09e804f006a 0xd621b82ff05f2) (w 0xc8c4938445024d 0xf42076c19705f2 0xd601a80ed05fe 0x1cf2010c02107f5)))) (q (q (q (w 0x57a076c1a90652 0xe3c1f280a30136 0x26e64580c10686 0x24078838707b9) (w 0x19dc0b9830e8013 0xb6c1db811308c6 0x113c4ee83370a4a 0x185410a84790a7e)) (q (w 0x30617786a705d2 0x82057c3d5015d 0x5a2010c2e90c06 0x198c1b480a3028a) (w 0x5b41a189db0a82 0x29541748615097e 0x2aec0bb40f185de 0xc943794127879e))) (q (q (w 0x3b417a415f8dba 0x2a2076c0350e5e 0xf6c252829d03ae 0x323c158820082e7) (w 0x1ce214ec2150a7e 0xc82158c703084a 0xba4177861514aa 0x133216dc03505ea)) (q (w 0x125c16d81130832 0x1b7c14780350e7a 0xd43a28741027a 0x1cf423682f485b7) (w 0x49609280748643 0xc8618180350641 0x1cf44bf89c9180d 0xccc26c43258e5e)))))) (q (q (q (q (q (w 0xb7638182dd0e72 0x1cf467981ff0b8d 0x1cfa09ac135006a 0xb72076c03501da) (w 0x4ec3a3872f00a6 0x17fa029c0350536 0xa6c03481ff97be 0x5a40a282f480d3)) (q (w 0x1a408986131a2e 0xba4177861514aa 0x1cf409e80530e6a 0x14e181803505fe) (w 0x1a653184b11571 0x14e181805301d9 0x1c1c21a84270e8d 0x1d1409d87030e5e))) (q (q (w 0x1a2408940ed806a 0x1d1436f828f0e5e 0x376c32c4169806a 0x3b439c8e0702d2) (w 0xc84383813d0276 0x3b601a87410e5e 0xba430183011165 0x3b60768169806a)) (q (w 0x17214dc1dd0621 0x7741aa41f783ee 0xc060ee8ae085eb 0x34da188c1dd1809) (w 0x341402e433383ba 0xd560ee8c12866f 0x8a0e7c1dd039d 0x2a0402e402383ba)))) (q (q (q (w 0xe1e0ee86a886d3 0x11218dc1dd0635 0x7f402e404583ba 0x7f60ee824e80bb) (w 0x812127c1dd06e5 0x7741e3420583ba 0xde1de803683bb 0xc8418181e902d1)) (q (w 0x19ac22582b082d3 0x4ec16e42b185f2 0x3841de82b10e8e 0xbfc39787391bb6) (w 0x5a41908003006a 0x171415f42b18606 0xba438186c50cd6 0x1d1c09d804305f2))) (q (q (w 0x1cbc39f873900ce 0xc841588169006a 0x4d416d41698606 0x1c1c02c80ec826b) (w 0x16601a8169026a 0xaf4147830f0e6d 0x27741db813d0dbe 0x1a9c1908707042a)) (q (w 0x1d1c17482ef0c2a 0xd4397874500b2 0x1cd401a8cd480b3 0xcca09ac03502d2) (w 0x2c6c1a5853d1752 0x1c1c10a84ad026a 0x16417786a70642 0xc0c01a82ff0e5e))))) (q (q (q (q (w 0x3b618180ec80b3 0x36408785390bf9 0x4ec09e84351c0e 0xd4397873f0e8a) (w 0x366181832100b2 0x2b6401a830300e9 0xc8402c80d901da 0x366181813480eb)) (q (w 0x3640298cfb02e5 0xd40ab807500b2 0x6fc1ad403585fe 0x16601f8053806a) (w 0x40a03ac03500a1 0x2af464782610a7a 0xba430a80430d6e 0x125c0b6848308be))) (q (q (w 0x1f642c582ef14aa 0xd40e582570faa 0x1f540b6869c81b3 0x3640e78de108be) (w 0xbbc3158a5500ea 0x16402980350086 0x4241be81c080eb 0x19ac02186c50fa2)) (q (w 0x114c3e740d985f2 0x2ec06c813304a6 0xa7413280870262 0x185402186b704ae) (w 0x1ecc17786a705d2 0x162c01a87df0faa 0x95c01a87d502da 0x1d402c81cb00a6)))) (q (q (q (w 0x9b409989e880eb 0xd40df87450fba 0x21dc2ae407580ea 0x137a076c5810afe) (w 0xe7c1c08cb903ee 0x9ec5658c09067e 0x43e01a89208207 0x95c09ac0350535)) (q (w 0xe7c604833e8277 0x1f441de812a82af 0x4ae17c866b006a 0xb3c45687650b25) (w 0x9b41208403042a 0x10c315852f095e 0xbbc35382e90c06 0xd9c095806f02d3))) (q (q (w 0x384347804b0622 0x9ec1aa8acb02ae 0x16142b584bf04ae 0x1be03a82ef0d4e) (w 0x4ae23b84710a49 0x1ecc3ea80f10f99 0xfc0874173806a 0x3e20e0c2e91132)) (q (w 0x4e421a872f0142 0x9b414386e90266 0x3840e082e91132 0x7de12b80750206) (w 0x1c5c0998c310769 0xb4422584350dba 0x8541368287001a 0x7dc17485c51132))))))) (q (q (q (q (q (q (w 0x95c08180e10382 0x2e642f2410380ea 0x3b4398827d07ae 0x85413d8369007e) (w 0x19bc06883068383 0xd43d982e91132 0x7de01f873081a3 0x704068c0e101a2)) (q (w 0x185412b80350f66 0x1d417786a705d2 0x324c2bd42658206 0xedc0dd853d14b2) (w 0x9f468e80870822 0x185458e821501da 0x1d417786a705d2 0x40c58e428f8206))) (q (q (w 0x2f0422587028207 0xba444c800d05a2 0xa3c0708103007e 0x1eca081c25704ca) (w 0xaaa132c03504da 0xedc1b3824503b2 0x99470381610236 0xbe4315866b0916)) (q (w 0x9f422584350086 0x40c01f83eb055e 0x1cba081c075006a 0x1d443de87b30326) (w 0x12fc0b4411b806a 0x1a9c09585850ad6 0x1d020b0c07505de 0x1540b0876d0326)))) (q (q (q (w 0xd408d82150256 0x15608182ef0d4e 0x1a9c095856b02d1 0x4cc37d416185de) (w 0x58408f8c8f050e 0x1bc20182151946 0x12fc12b803500aa 0x40c17486150b0a)) (q (w 0x9b42ef405580ea 0xfac28f827d092a 0x295402a809308be 0x95c01a810305de) (w 0x2fb40dd405580ea 0x10441a083b7090a 0x185413380870826 0x1be1778a5505d2))) (q (q (w 0x14f4209834914b1 0x38420883b70376 0x3474043825710c2 0x85403a82e90c2a) (w 0x13c12e806e8207 0x85412b810f01c2 0x1f5403a82e91132 0x43e13e80350e62)) (q (w 0x1f54087816d191d 0x47e1748615006a 0xba444c82ad1b61 0x1541aa811f02c3) (w 0x5a20ecc40304f6 0x1a9c095856b055a 0x40a122c21505de 0xd439887b3021e))))) (q (q (q (q (w 0x40e01f80351946 0x4e4087c2830dd1 0xd41cc822e851f 0xa7608180550e5e) (w 0xab43a3877902fd 0x85417786a70256 0xfc0818055053a 0x2ec2a681b28207)) (q (w 0xa7601a81310266 0x180c01a88ad0fa9 0x5243fe42b185d2 0x76415882450e82) (w 0x1d4081840304ae 0x4c438741d9897e 0xd543ef87d10976 0xa743ec8907006a))) (q (q (w 0xd4201821503b2 0xba42e2827b00aa 0xd3c39841038206 0x1546d841d98faa) (w 0x2ea14ec2e91132 0x9b4006828706b2 0xafe01a87b300aa 0xae216dc03b009d)) (q (w 0x20b40bf42b9806a 0xc8c15c82ad0ef2 0x40c02a82570076 0xb4c0de403b857e) (w 0xae639881bd8e8e 0x18ac02a80350076 0xe0a01dc2bf0086 0x1f7c3e8800f09b2)))) (q (q (q (w 0xe2c69642dd806a 0xcbc233827901ca 0x10c315829d05a6 0xafc02a810305ba) (w 0x18ac15f82b90076 0xee02a80350086 0x21c050845301c1 0x16aa072c04f04ae)) (q (w 0xeb44fd42798176 0x117c2d587d50022 0x2954021862b06aa 0x4c405d803f05de) (w 0xd402a81030076 0xd4c22f83f8853b 0x5cc0708107820e 0x295412b80350faa))) (q (q (w 0x2ec14e800d05de 0xfc02a80350262 0x1f7a081c1030076 0x4c405d800d01b2) (w 0xfc2018103006a 0x200a01dc0550076 0x3a202ac83701e2 0x198c0518115034e)) (q (w 0x186413e806f01c2 0x20840b68c8f04ce 0x180c12b8779106e 0x85409582e90c2a) (w 0x3ba037c2ef0d4e 0xd5c05540a3822e 0xddc19b85168157 0x13dc2f440d989ea)))))) (q (q (q (q (q (w 0x23419d818e81d3 0x2360248cb91376 0x1f7a074c0e90a05 0x7b468f406f80de) (w 0x3e2078c0a714c6 0x2c431080a1124e 0x3e67038caf1446 0x65c01a809f0f65)) (q (w 0x40e49b80e0813f 0x27c10a80f9142e 0xfb41f4857f04fa 0x26bc19f80bb032e) (w 0x17cc12b8bdf0162 0xec13d80f101b2 0x27e01f803500ea 0x2c609f836d0541))) (q (q (w 0x234058824301d1 0x29c04f803f0146 0x1d412b803501b2 0xab408f408d8076) (w 0x17cc01a811b00de 0x9ec1aa80750076 0xb1c386409f811a 0x2c601a87b30f92)) (q (w 0x19ac084832f02bd 0xbe426086c50b8a 0x1bc099804305d2 0x27c09880bb0162) (w 0xd413d85f306aa 0x27e03a803b011a 0x123400288bf0afd 0xeac228836104a2)))) (q (q (q (w 0x6440948131195e 0x12405185f30536 0x95c01a808d013e 0x332a002c0750076) (w 0x1e2c6cf82cb0ac2 0x282c0cf8cf30576 0xab416a8746811b 0xd41d98730813f)) (q (w 0x2c627980ea8147 0x1c04143833d0851 0x366021862b0e8e 0xab4401818d106d) (w 0x1be156806e81d3 0x95c1778a55020d 0x1564f2805481d7 0x1ecc01d81c103fd))) (q (q (w 0xbbc35382e90c2a 0x3c603a8035000a 0xd4078825701a1 0x7fc21a801a81a3) (w 0x2c400d40f184f6 0x2c605d854c8037 0x1cbc09981310dd2 0x1cba07cc03505aa)) (q (w 0x6c07c4107807e 0xec12b80f101c2 0x1d4068827b000a 0x854095817e8037) (w 0x1c0208ac2ef0d4e 0xd409981310162 0x1de408a87470163 0x6c10a808d055a))))) (q (q (q (q (w 0x9ec03a82e90b8a 0x38200dc0d10076 0xd43d980f101f2 0x9ec01d81cf04ae) (w 0x23603a80050036 0x3840ec813304a5 0x323c133827d01da 0x95c01a87d502da)) (q (w 0xbbc35382e90c2a 0x34610a8075000a 0xd9c09d80090621 0x95c0ff80e101d2) (w 0x34413d803b039e 0x1d4002801b011a 0x73c04680d100de 0x1d401a827b0036))) (q (q (w 0xb6c01240098076 0xfc39784010037 0x14174889904ae 0x3ac012406f8012) (w 0x12542d18580811b 0x1bc04680e119a2 0x1ecc3db82ef14aa 0x1d400280350f7e)) (q (w 0x1d1a037c00904ae 0xd400d873106e2 0x1b14315803f03e2 0xc2c3c7401b8086) (w 0x27a068c0350e62 0x1bc00d80e103e2 0x2401f80d104ae 0x6e03a803b000a)))) (q (q (q (w 0x234012802b0fa9 0x1540b9408d806a 0x10c315808d01c2 0x240f8806f0036) (w 0x1401d807504ae 0xd401e835a800b 0x15a004c03f000a 0x1f1a00dc257006a)) (q (w 0x33a01dc03500a2 0xbbc142827f059e 0x210c13682ad0a5e 0x1f42028c7751056) (w 0x112c3ef80c1086e 0x1f743e98755097e 0x15601a80050076 0x1f7447c827706a1))) (q (q (w 0x10c3628331006a 0x15601a8055000a 0x38415e81330dd5 0x6c12b87dd00aa) (w 0x85401a8005007a 0x1440e5801b8076 0x12fc01d82150036 0x93a028c00508f2)) (q (w 0x212a02ac0430c56 0x18ac0e5805513ca 0x2401a82b70086 0x112004c01b00a2) (w 0x66c00e811d00f2 0x1421a80028037 0x8b408540458012 0x129c10c830102ba)))))))) (q (q (q (q (q (q (q (w 0x66c0f783f70582 0xd401e8707007e 0xb0410c807080a3 0x6c00181ef00a2) (w 0xf43838045007e 0x2412b8005006a 0x157c1f482228013 0x1b7a00dc351067e)) (q (w 0x1a9c1a6403d8506 0x2efc47c404585de 0x15d42bd4007800e 0x1e58680070ac2) (w 0x56c1b485750601 0x14f40224007800e 0x38447c84ab0af6 0x24003845f0036))) (q (q (w 0x111c21a8257000a 0xd41e58730800f 0x6e0038161000a 0x14bc257827f03a9) (w 0xa8c054404584da 0x1042028cd771892 0x138425040558242 0x14f4476870c80df)) (q (w 0xa1c374857f0272 0xd43d9800904fa 0x4e416186e880e3 0x1ecc0508071073a) (w 0xef400387c9006a 0x3cc07081e90f76 0x1cba038c257000a 0x14bc03880bb0262)))) (q (q (q (w 0x1c01a87b30f86 0x140f4801a80e3 0x424276401b80e2 0x14bc1f740758fa2) (w 0x6c09880bb00ea 0x1c01a8071042a 0x140f480f301c2 0x24002841704ae)) (q (w 0x6c01a8ca28037 0xd421b822e80e3 0x2c7203ac071000e 0x1c400381610036) (w 0x4c4117401b80ea 0x1c400d8007006a 0x129400387a08037 0x1e00d8009000a))) (q (q (w 0x6e1dc834702f5 0xfc68d838d009d 0xdec19f84ab05ea 0xc0f78b0d02f6) (w 0x14004819b097e 0x9543374005800e 0xba444c80350e62 0x2615680d8800f)) (q (w 0x85423082990a49 0x20d2038c2ef0d4e 0xb840d7407587a6 0xe945578031001a) (w 0x1f0c25784350f92 0x1efc37887c10f66 0x10c31580350f7a 0xc600282f7144e))))) (q (q (q (q (w 0x1bda03cc17f0e7d 0xa4a046c26d050e 0xd43ef81f7035a 0xc410a82e90b8a) (w 0xe9c1c9409f886a 0x306136873d050e 0x33e06c832f0365 0x18ac01a813904f1)) (q (w 0x6fc4e440d18086 0x34406740e9806a 0xc421a809f006a 0x5fc39e4031807e) (w 0x854095814708c2 0x6f204fc2ef0d4e 0x20da067c0e11782 0xd411340d1855a))) (q (q (w 0x2962075c00504ae 0x13bc29e80e1073e 0xa3c0cb40f18a4a 0x3e601a87b30102) (w 0x3e43978133021d 0x3e601a87b30062 0x1f5c4f080f1037d 0xd43ea87310fa2)) (q (w 0x1417786a704ae 0xe9c225871c8213 0xfc08480050e7e 0x42e01880f9042a) (w 0xb54070839f00e1 0x14c078873904ae 0x424060810b08c2 0xbbc3538257007e)))) (q (q (q (w 0x1c607c82150062 0x1564078853f0fb9 0x1f7c3e887d713c2 0x42617786a70faa) (w 0x149407480f10195 0xbbc35380c108c2 0xc410a81090736 0x14038803504ae)) (q (w 0x3fa038c03f01f2 0x6c43ee8c1b0a86 0x139c27283b707c6 0x146c0c285290a7a) (w 0x1f343eb89e10ab2 0x95c3aa87d50fb2 0x1a9c10a812b14aa 0x1da403c40c185de))) (q (q (w 0x1cc0ba817e80f3 0x295412b80e10a66 0xbbc35382150256 0xedc29e80530362) (w 0x1e404f85290a4a 0xbbc35382150256 0xc407c80710182 0x60a029c035000a)) (q (w 0x10c3158257006a 0x9f42b84073800a 0x1401a80ed0896 0x1e404d80e080f3) (w 0x1fec417881900e6 0x197c32582570ed2 0x1a9c10a812b05f2 0x1542039c00505de)))))) (q (q (q (q (q (w 0x4ac2f186af0396 0x1184021862b095e 0xb3410a82ef0d4e 0x14743ac4079859e) (w 0x8ca04dc1430ec2 0x1714021862b051a 0x1e410a800505d2 0x289c12b80750136)) (q (w 0x9f4536407585ee 0x14cc1a1826d0902 0xedc29e81b101c2 0x95c23085290a4a) (w 0x85417786a714aa 0x3844b3831280f3 0x1fe440b827d01da 0x1cc03a807904da))) (q (q (w 0x85417786a704ae 0x3e403880c10b0a 0x44401a80050062 0x8fc3eb405380a6) (w 0x1f7c3ec87cd0fa2 0x1e406840738faa 0x1c4039839b01d6 0xd417b8a270062)) (q (w 0xc607c800500a6 0x2f943eb40538806 0x5a441c40718faa 0x1c435382150256) (w 0x180c177803100a6 0x15ac01a800505d2 0x14c03881cb107a 0x1417486030062)))) (q (q (q (w 0x11044d34073806a 0x79c0a9816b01ce 0xb3c5f2896f095e 0x14e410981e1059a) (w 0x4ac03880730352 0x95c01a8053042a 0xba430180430c56 0xc400282ef0d4e)) (q (w 0xac401840718b0a 0x20e4122826a80e7 0x10c3158257006a 0x1c40398031000a) (w 0x2f9410f407580a6 0x1d403cc2150352 0xc4039807100a6 0x7da018c2e90c06))) (q (q (w 0x14e01a80310122 0x7da038cbab11f1 0x14c03880e11782 0x226401881b904ae) (w 0x14e002803505d2 0xd4048803f0f09 0x1c2039c26d04ae 0x2f0443d40718372)) (q (w 0x95c033807101c2 0x1cc00282e91132 0x14e01f803100a6 0x892033c0f301ad) (w 0x1ba409c857f0176 0xd43d9827d050e 0x1002038c26d0f92 0x95c3e1872f00ce))))) (q (q (q (q (w 0x19e17488990062 0x2f0407080f3120d 0x95c01a87d90e62 0x1d617488990062) (w 0x13c3a382eb0e81 0x6ec1db8411010e 0x9f410a857f0a7a 0xe6c03980cf04da)) (q (w 0x95c01a806700ea 0x10c31580530062 0xfc00282e91132 0xe601a803880a7) (w 0x14a033c00500a6 0x1cba039c257026a 0xb94250407583ea 0x4cc374409189c6))) (q (q (w 0xd43d987c315d6 0x1ce03980430c56 0x4ac010844b0e1d 0x1f5c3aa82ef0d4e) (w 0x140298035042a 0x2c0c1402180e6 0x10c31582570137 0x18ac0228838813f)) (q (w 0x1a9c10a812b0086 0xba4301835d05de 0x11e404f856b1162 0x842c282e90c06) (w 0x140298031006a 0x22c41cd402180e6 0x180c039802100ce 0x86029800505d2)))) (q (q (q (w 0xf3c09382470639 0xc6010800504ae 0xc6018831508d5 0x11600280210076) (w 0x138c01a80710f65 0x1b143e487c10f86 0x11401d80050086 0xb9434d84a08077)) (q (w 0x9b4297804304fe 0x6fc0fb40458396 0x23c0ed4053806a 0x14018805280cf) (w 0xf343ec40718042 0x1402186c50fae 0x1c60388139006a 0xd403883b103ed))) (q (q (w 0x14018805880e3 0xab439240738042 0x1c401d83a70272 0x1cc0fc800900e6) (w 0x2601f803b00e2 0x18ac04d40718276 0xec12b80350086 0xc2039c0050012)) (q (w 0x8600280730042 0xd43eb800b0075 0x2c2004c0050012 0x84038803b055a) (w 0x180c1f840098012 0x143eb805305d2 0x1f1a010c1cb006a 0x8402c883d0016))))))) (q (q (q (q (q (q (w 0x68c44d4021800a 0xad41ba832c8063 0x295417485c508c2 0x85409582f7144e) (w 0xee14282ef0d4e 0x1f5c3ea81a90651 0x34171870c80a7 0xa1c19686e90272)) (q (w 0x1ecc37887bf04ca 0x1401a87510f7a 0x15ac2c280090a12 0x8417786a714aa) (w 0x14a45be80e0801b 0xd44f0803f000e 0xbbc353800504ae 0x185468e8087042a))) (q (q (w 0x1e136800d05d2 0xd400381cd00a5 0x34021862b000a 0x9f44a28008800f) (w 0x240f88021000e 0x14403d40078042 0x95c01a8007094a 0x1e010800901b6)) (q (w 0x363ee87630209 0xd40df803f0649 0x1400382ef0d4e 0x1ecc6f087c680a3) (w 0x1e40064059806a 0x9ac0288059042a 0x10c3158257006a 0x1400382e90c06)))) (q (q (q (w 0xba444c8338801b 0x4dc10b828a80a3 0x1a34251817101ea 0xb9459a81530b96) (w 0x10c31580ad05c2 0x149202cc2ef14aa 0x1c617786a7194a 0x9f4038825b0189)) (q (w 0x1cbc257805100b2 0x2264021862b0a12 0x24006856b05d2 0x1ecc3e087bd0ea2) (w 0x1efc00286f1006a 0x14601f80070f92 0x95c68e88610205 0x3741e24059842a))) (q (q (w 0x23c00785f70646 0x62c14b8bc102a6 0x69429483b700b2 0x1f7c39885450a8e) (w 0x1f5c08287d513c2 0xba430a88990eaa 0x15ac17b8a2714aa 0xbbc35382150256)) (q (w 0x1de401d8836801f 0x3c1cd826d055a 0x14401f856b0a12 0x140048007001a) (w 0xa1430f400f806a 0x5b4018826d04fe 0x1f043d986f10f7e 0x142401a87510f7a))))) (q (q (q (q (w 0x295417486030012 0x20ba018c00505de 0xc4029807908da 0x180c006856b001e) (w 0x14003803505d2 0x3e0fd8404801b 0x3c2cd81010afd 0x99413e8391014e)) (q (w 0xd40df8009001a 0x95c00f400f820e 0x141748603001e 0x1cc4072878e801f) (w 0x1c92006c00d006a 0xe9c15680d90272 0x7e4007800d000e 0xfc0078007001a))) (q (q (w 0x375c44d8836801b 0x1400382e90c06 0x1e00782ad001a 0x1e00382b10019) (w 0x1462006cb350109 0x6e401184a500ba 0x14003802104ae 0x1c010807d0012)) (q (w 0x1b2439640058012 0x5c1524007800a 0x1e6401a857c8013 0x3e00285910e16) (w 0x14ac38540178d92 0x2c39f401f8b1a 0x4e43f9826c8017 0x8601a81bf0e62)))) (q (q (q (w 0x1cbc01083c10e05 0x6fc021862b0e62 0x164400f4021806a 0x1e6401a879b0042) (w 0xc3400280430c56 0xc34007401f8042 0xc609a8016801f 0x28a01dc11b002d)) (q (w 0xec00b827b06aa 0x14610d82e8807f 0x14439c82030efd 0x24d44e583670096) (w 0x44c60a850b0622 0x7c01a8acb02ae 0xec00b827b06aa 0xd540b0404b807e))) (q (q (w 0xfc025801704f6 0xd43c8403b8076 0x12e03a8016807f 0xb2c0e9852f0105) (w 0x13ec1c383f3029e 0xd8c225826900ee 0xfac1b282af030e 0x36fc0e48afd0a3e)) (q (w 0xc400c8017006a 0x14ba029c03b003e 0x92421b805b0176 0xc400c8035008e) (w 0xee029803b003e 0x64c00b4059807e 0x16202dc7bd0ea2 0xec02c81610096)))))) (q (q (q (q (q (w 0x7c318803b80a6 0xec0f4803e80a7 0x1de441681928077 0xec02581f9055a) (w 0xe401dc01700a6 0xd41144039802e 0xe402d8017007f 0x12e01a878e8073)) (q (w 0x1eca029c2410121 0x2a02cc03500b6 0xe439780170076 0x7c01a80128017) (w 0xe0407b40398016 0xc400f801706aa 0xf24209403b8016 0xdbc62a8349029e))) (q (q (w 0x7c0188019025a 0x12e156804a80b7 0x176531819917bd 0x4c5ef89af0419) (w 0x7c018800b00ba 0xd846e74013806a 0xde428184f70116 0x12401d805b0a0e)) (q (w 0x7c00b80310032 0x12c02c40198016 0xe400c806903e6 0x4c005801f0062) (w 0x2c00f801300fa 0x4e31582728017 0x1cc4397803903f1 0x2e007800b006a)))) (q (q (q (w 0x660058005063d 0x1ecc39886cb0e1d 0x64c381401f806a 0x1d429783bf05a2) (w 0x10dc035801f06ba 0xbe44c788fd124e 0x7e00b803505f6 0xc601a82710f65)) (q (w 0xc400b803f00e9 0x21ec00f82f9124e 0x5e00c830d0016 0x1e6200cc03503a5) (w 0x7e09c8005075e 0x7c14f8945045d 0x5c01081390032 0x112c5ef4019806a))) (q (q (w 0x5c00585ff0b52 0x6401a813e803f 0x1b9a00fc021003e 0x1e642c8870b0aee) (w 0xba444c86c9000a 0xc600f81130032 0xe600580350991 0x249c01c82290479)) (q (w 0xc400c80350c6e 0x6600f81130016 0x8e42fc4007800e 0x132c15a836b0426) (w 0x154c0d4826d0316 0x73c0e2873f12fe 0x5c2848585197e 0x1cec393872f0ad6))))) (q (q (q (q (w 0x289c39e87350e62 0xbec44180350a16 0x10c009827b0016 0x8401a87310e5e) (w 0x32fa003c0070032 0x1cc400382070b7a 0x8400b80350032 0x215c13e80d4800f)) (q (w 0x1c2c16886cb1aee 0xd43cd87990b22 0x2a2002c017000a 0x2f9c2838a7709fe) (w 0x5c0028327094a 0x8403e8021000e 0x32fa002c017000e 0x1c0fc801703ae))) (q (q (w 0xd4398872f0042 0x5da002c00f000a 0xacc00240079626 0x3e17e80048017) (w 0x12009c1cb1069 0x6840024017836a 0x7e16480048033 0x12010c3050009)) (q (w 0xc2400240318386 0xe61158004806b 0x1201dc2f30009 0x32ec002403f8712) (w 0x12e2eb80048093 0x1202cc2f10009 0x14ec002405b87ce 0x60058000800b)))) (q (q (q (w 0x18403187490a51 0xc5c2b4400b812e 0x148a02ec3a907be 0x1863a487b11a02) (w 0x164438580890f61 0x34c1af40638f36 0x18e19a806280d3 0x1ae05b89e715a1)) (q (w 0xe5403580c90219 0x1eaa035c0b708a6 0x9c3ea407182fa 0x7a039c031004f) (w 0x3c01340758416 0xefc02840778062 0xc4021869b00ee 0x1cf4456872c80a3))) (q (q (w 0xc417d88fd00a2 0x144038803080a3 0x1c60c9879a80a3 0x16c505850116f1) (w 0x41203bc05104f6 0x27405e820f0a86 0x126c234804f0016 0x1f4c3eb855b02da)) (q (w 0x1cc43ea87dd0f36 0xbbc35382fb1106 0xc4236801280f3 0x13842b283fc80f7) (w 0x1e940bc407d8a9e 0xba403d80838e9a 0x67c03a407b8062 0x5b403e82610596))))))))) (q (q (q (q (q (q (q (w 0x1d1439f85a70132 0x1e403d873d0e5a 0x3c03b82ef0b7e 0xaa41fa40758062) (w 0x1d203cc6f700ef 0xc203ac0510be6 0x34100407b88da 0x14fc144828d0312)) (q (w 0x20d441b87d51a7e 0x1adc03d87651046 0x1d428480430c56 0x3c13d805100b6) (w 0x1e94038872c801b 0x3c006807d8e9a 0x37c1e2400d8062 0x127c342868b0c9e))) (q (q (w 0xcac10081bb07c2 0x1adc0b2825d04be 0x21604e853f0086 0x2f0408c800b03ca) (w 0x23f417c8927009e 0x1d9417786a705f6 0xc403d8835106e 0x226018824b0a12)) (q (w 0x194000823b089d 0x5bc00a81b68003 0x13c08c802d0002 0x1a9c29282f9124e) (w 0x1ebc68087a905de 0x1cb403087b10e92 0x1a9c044874d0f4e 0x144018800d05de)))) (q (q (q (w 0x1dc693400180ea 0x118c5068582801b 0x1f541268b350cee 0x1d94131827d1a2a) (w 0x272c25981891046 0x3142ed85bf0bb2 0x76c68a87d4802b 0x12cc006801504b2)) (q (w 0x23c03c400d8062 0x77c0cf801e802b 0x82c007824d0596 0x17742df88fd04ce) (w 0x3400a80c50bb6 0xc403d88371a7e 0x402d84bf00ea 0xc4125827b00a2))) (q (q (w 0xa9c0c9855a801b 0x14842bd857f092a 0x23c07086f70822 0x249c0278bc1010e) (w 0xc417d888305f2 0x92c03d88230eca 0x403a8031001a 0x1d3400780708003)) (q (w 0x4006c72d0f4a 0x22b439e40018062 0xb65ef80b8802b 0x2e2a02dc5e70061) (w 0x67c063808d005a 0x144000827b00b6 0x122016c00f0faa 0x144000802d09e6))))) (q (q (q (q (w 0x11b400787d50026 0x3401840138062 0xe8a009c013005b 0x13c0d181ab02ca) (w 0xbec47e85e703ca 0x1d9411b80310093 0x20bc39e80011046 0x146018846d0026)) (q (w 0x6ac0d1800b025d 0x23f42f381e5009e 0x8dc17786a705f6 0x1ea439687a70f4a) (w 0x4018801300a2 0x617c89270082 0x52005c1450439 0xc417d88fd0002))) (q (q (w 0x6007803100fa 0x7a009c26f0061 0x312411888ef0076 0x2df429340158822) (w 0x8dc00a87dd0a86 0x21c0f18049033e 0x464066860306ba 0x28407082e91132)) (q (w 0x1bac17786a70256 0x97c018804f011e 0x4ac0c9804f0026 0xbbc353801304be) (w 0x13c174860306ba 0x64c3eb40138062 0x180c1ae8013104a 0x4e007803105d2)))) (q (q (q (w 0x200ac31903c9 0x7e66a80138026 0x5439c8259006d 0x377c5c9892303ca) (w 0x3c39b873100ae 0x1d0400f87350ada 0x10c31581b90002 0xc400982e90c06)) (q (w 0xde0078056803f 0x400f80238046 0x3401880130372 0xc6c018400d8062) (w 0x3406d8cbf001e 0x79412c85928027 0x9fc30186a7038e 0x14bc17785e7050a))) (q (q (w 0xc40e5826d05d2 0x1c9c25f858508f2 0x3400787310e76 0x4e00987410002) (w 0x11bc42b862b0589 0x10f41bf401f818a 0x2dfc1cb87128077 0xb143fa862b10ae)) (q (w 0x38401d8149001e 0x3c00f80870142 0xbb410240418062 0xec02087d10102) (w 0x7c04380a101c2 0x400785850062 0x13cc53b800d0026 0x5200fc001001a)))))) (q (q (q (q (q (w 0x106174804f0c06 0x14600980498062 0x97c29483bb0301 0x3ec33a846303ca) (w 0xec3e880e301be 0x21c04b809d0d4e 0xbbc04086031132 0x11e401882e9009e)) (q (w 0x3c3e98755097e 0x7c3ec87cd0026 0x4006800f00a2 0x3200fc01305b2) (w 0xb6400f80011bb6 0x328a006c02d0026 0x4e0188041001e 0x9640cf8bff0a49))) (q (q (w 0x13842c485e703ca 0x180c022826d0a5e 0x7e17786a705d2 0x382009c01310f5) (w 0x13c04380a100aa 0x1062ab85808077 0x17c0508085123d 0x1d5404084e905d2)) (q (w 0xc400787dd0fbe 0x4c01d850908f2 0xee0248001001a 0xba431a84a50081) (w 0x4009800f0e62 0x4e01d80370076 0xedc294825f03c9 0x3842b68ac508be)))) (q (q (q (w 0x180c35380870142 0xc417482ef009e 0x1cc201bc0010026 0xc43938479003e) (w 0xdc000800d0e8e 0x7e01b8741001e 0x4a01dc00f0e61 0x2020c00103d2)) (q (w 0x742024c0131bb6 0x1e141a284e105ce 0x1c0c09e87450e62 0x1d1420386df0272) (w 0x12439b84171392 0x4c00f80410e72 0xdc000800d0e8e 0x167c022803a8027))) (q (q (w 0x439384790e82 0x3401b87470026 0xdc00981b90046 0x601680010062) (w 0x9b4297869b00a5 0xd0c017400d8086 0x884413401380be 0x200fc47308ea)) (q (w 0x2ca000c0350042 0x71c120898f00de 0x1ae42ee8141033e 0x40628d0d0daa) (w 0x1e7a011c03108f2 0x30a016c6ef050e 0x2c340fe817b0956 0x1c1c0ed84e8805f))))) (q (q (q (q (w 0x52401840378002 0x23c23686f68077 0x1c2c03f87a28083 0xb5c39840458b22) (w 0x19a024c6eb0f36 0xec377879f005a 0xf4396402d8092 0x8401687310077)) (q (w 0x4036402d806a 0x14e000802480a3 0xb2024c0210091 0x418a405581e6) (w 0x1a6c00f821a80b7 0x303200fc04305d2 0x13c01d40438336 0x15401dc61309d2))) (q (q (w 0x33bc07e40558042 0x11c0008381007e 0x32ca02fc02d016a 0x401080b7000a) (w 0x17c235803b000b 0xaaa01dc0550042 0xfc677815902aa 0x402383810d42)) (q (w 0x8440028d9a80bf 0x401d805f08d6 0x1602a80b5005a 0x16d40188041009d) (w 0x15402480210062 0xf2016c02d024a 0xee0108613009e 0x1cb43d180690645)))) (q (q (q (w 0x12401686130076 0x840198021000a 0x1600780350092 0x840188211005d) (w 0x62016c0010336 0x2dc1ca801d0096 0xcfa00ec0010336 0xa040188bb703ba)) (q (w 0xfca017c0010336 0xabc0c3805909f6 0x24c00280010486 0x2bfc0a740338002) (w 0x30341c08047007e 0x2bc025814c8077 0x400283d9016e 0x1a0c2df800a807b))) (q (q (w 0x2f0436085db0cc2 0xc43e687d51c2e 0xf6426b400b8142 0x405b804d0096) (w 0xb543cd4041800a 0xb8417282948093 0x9d435c81db02ce 0x13600280bf0062)) (q (w 0x2002024c04901c1 0x13e0f58d4b1a1a 0x3bc1c280190329 0x13dc58f84db0156) (w 0x5e0008005002e 0x66000802d0005 0x1e6c0088cb90015 0x6401e80e10002))))))) (q (q (q (q (q (w 0x174401580308017 0xae00c80310142 0x4c3cf805f0075 0xb9c026864d0a6a) (w 0x16443d3870b02f2 0xac3a687a50f62 0x12fc00080310016 0xcc20e80190ad6)) (q (w 0x1ca005c03d01c2 0x7c01840198032 0x6c00b8cf8803f 0x4e403b8053195e) (w 0xcc0008243003e 0x6400582d9000a 0x1c2c0698208802f 0x5c3d187b10b22))) (q (q (w 0x2e00580330032 0x5e050804f0061 0x10d401780431945 0x8c3c340198002) (w 0x28401b828902a2 0x56c672401b8016 0xe840b1819f19ae 0x164438582e7096e)) (q (w 0x10c00c801b0f62 0x66c00e80e1005e 0x10d400580010062 0x38405081228033) (w 0x2c3e68a510082 0x32e4018879b0032 0x292008c0010022 0xf6405b80af0096)))) (q (q (q (w 0x4a00dc0050002 0x5e435c85350c9a 0x1e9c3cf870b05ce 0x1d343d287b10b22) (w 0x4e20e8031002e 0x33bc0a5814f1909 0x4c1c08047007e 0x64008801b01c2)) (q (w 0x2c25f8001086a 0x4e42e1870e8023 0x1f440b680050062 0xc018879b0faa) (w 0x382009c0010022 0x440018053002e 0x114009800b0002 0xa246a540178022))) (q (q (w 0x38405081db04ea 0x11641e1819c8033 0x5c0008003003e 0x6400580110026) (w 0x44001800b0062 0xa200bc0130002 0x54c0f285c902de 0xb8c16f829111fa)) (q (w 0x2dfc29a80950bba 0x1e943a68005017e 0x34c01887a70f5e 0x5c3d185910e16) (w 0x2c00880030026 0x1c1c12540038002 0x401880030e5a 0x2401240038042))))) (q (q (q (q (w 0xf3c0bb8039000e 0x1e2f984350002 0x38402482d50105 0x1f42004c2e90062) (w 0x312005c70f16fe 0x2c17d88fd002a 0x460188637124e 0x249c21a800b0106)) (q (w 0x112c018863705d2 0x16c23580068017 0x1e001800b00ae 0x401280510011) (w 0x9c005c00901e6 0x3bc03540138062 0x5600082110866 0x5407082d50b69))) (q (q (w 0xc018800b08d6 0x1c140bc40158026 0xffc11a847505ce 0x37ac13e857f0a7a) (w 0x14018813904da 0x18dc492892705d2 0x5400980070a16 0x402e80088027)) (q (w 0x4c001846b000e 0x4e400840098016 0x1c0318009000a 0x75c00687408013) (w 0x1c9c23c8c490d0e 0x1400082430ad6 0x1cfc3a380570496 0x1c00487310e5a)))) (w 0xd401080030062 0x1e 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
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
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h97 h108 h112 h114 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have u110 := (R (R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112) u128 128)
  have u80 := (R (R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112) u128 128)
  have u46 := (R u110 Z2329 110)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4112,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1223,(R Z2191 u59 59),Z3542⟩,⟨Z472,Z1397,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z677,(R u127 (R u95 Z1588 95) 127),Z2795,Z3939⟩,⟨Z963,Z1892,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4019⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4132,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1265,(R (R Z2297 u46 46) u61 61),Z3595⟩,⟨Z531,Z1433,(R Z2671 u36 36),Z3830⟩,⟨(R u80 Z752 80),(R u95 (R u80 Z1635 80) 95),Z2932,Z3958⟩,⟨Z1025,(R (R Z1984 u7 7) u55 55),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),Z4039⟩⟩,⟨⟨⟨Z244,Z4162,Z244,Z244⟩,(R u18 Z1299 18),(R u110 Z2365 110),Z3641⟩,⟨Z568,(R (R Z1473 u31 31) u61 61),Z2710,Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,Z2968,Z3977⟩,⟨Z1072,Z2080,Z3335,Z4060⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1363 u31 31) u59 59),Z2499,Z3724⟩,⟨Z632,Z1513,Z2753,Z3920⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R Z1796 u97 97),Z3004,Z3997⟩,⟨(R (R (R Z1151 u24 24) u31 31) u55 55),(R u34 Z2119 34),Z3467,Z4079⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4118,(R u65 Z28 65),(R u65 Z28 65)⟩,(R Z1233 u72 72),(R Z2196 u59 59),Z3560⟩,⟨Z513,Z1401,Z2623,Z3795⟩,⟨(R (R (R Z697 u6 6) u16 16) u46 46),(R u127 (R u95 Z1595 95) 127),Z2859,Z3943⟩,⟨Z970,(R Z1899 u97 97),Z3195,Z4024⟩⟩,⟨⟨⟨(R (R u4 (R Z165 u2 2) 4) u36 36),Z4147,(R (R u4 (R Z165 u2 2) 4) u36 36),(R (R u4 (R Z165 u2 2) 4) u36 36)⟩,Z1277,(R Z2302 u61 61),Z3613⟩,⟨Z546,Z1440,Z2680,Z3839⟩,⟨(R u95 (R u80 Z758 80) 95),(R u80 Z1644 80),(R (R Z2938 u59 59) u61 61),Z3962⟩,⟨Z1038,(R (R (R Z2008 u104 104) u111 111) u119 119),(R u63 Z3269 63),Z4045⟩⟩,⟨⟨⟨Z342,Z4166,Z342,Z342⟩,(R u82 Z1322 82),(R u112 (R u110 Z2370 110) 112),Z3684⟩,⟨(R u80 Z597 80),(R Z1498 u125 125),(R (R Z2724 u55 55) u61 61),Z3875⟩,⟨(R u82 (R u65 Z859 65) 82),Z1777,Z2975,Z3981⟩,⟨(R u18 Z1083 18),Z2091,Z3357,Z4064⟩⟩,⟨⟨(R u65 Z440 65),(R u95 Z1368 95),Z2525,Z3738⟩,⟨Z638,Z1522,Z2761,Z3924⟩,⟨Z926,Z1854,(R Z3017 u114 114),Z4007⟩,⟨Z1156,(R u110 (R u98 Z2148 98) 110),Z3493,Z4093⟩⟩⟩,⟨⟨⟨⟨Z88,Z4122,Z88,Z88⟩,Z1242,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3577⟩,⟨Z519,Z1412,(R (R Z2645 u119 119) u123 123),Z3803⟩,⟨Z724,(R u95 Z1600 95),(R (R Z2881 u24 24) u55 55),Z3947⟩,⟨(R u18 (R u4 Z986 4) 18),(R u40 (R u34 Z1906 34) 40),(R (R Z3201 u46 46) u61 61),Z4030⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4154,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1285,(R u112 (R u110 Z2356 110) 112),Z3617⟩,⟨Z554,Z1446,Z2690,Z3848⟩,⟨(R u112 (R u80 Z807 80) 112),(R u34 (R u1 Z1666 1) 34),Z2958,Z3966⟩,⟨Z1046,(R u40 (R u8 Z2015 8) 40),Z3318,Z4049⟩⟩,⟨⟨Z346,(R u82 Z1332 82),(R u110 Z2380 110),Z3703⟩,⟨Z621,Z1503,Z2736,Z3881⟩,⟨(R u18 Z890 18),Z1781,Z2991,Z3985⟩,⟨(R u82 Z1107 82),Z2097,Z3439,Z4069⟩⟩,⟨⟨(R u65 Z447 65),(R u95 Z1373 95),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z659,Z1533,Z2779,Z3929⟩,⟨Z937,Z1872,(R Z3092 u59 59),Z4011⟩,⟨Z1161,Z2170,Z3517,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4128,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1254,Z2233,Z3589⟩,⟨Z525,Z1424,Z2654,Z3823⟩,⟨(R (R Z747 u16 16) u31 31),(R (R Z1629 u16 16) u31 31),(R (R (R Z2910 u104 104) u119 119) u128 128),Z3953⟩,⟨(R u82 Z1007 82),(R u98 Z1937 98),Z3221,Z4034⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u18 Z1290 18),(R u110 Z2361 110),Z3632⟩,⟨Z559,Z1455,(R Z2696 u114 114),Z3859⟩,⟨(R u112 (R u80 Z816 80) 112),(R u98 Z1735 98),(R Z2962 u123 123),Z3971⟩,⟨Z1064,Z2065,Z3327,Z4054⟩⟩,⟨⟨(R Z351 u72 72),Z1343,(R u63 Z2399 63),Z3716⟩,⟨Z626,Z1508,(R Z2749 u119 119),Z3885⟩,⟨(R u82 Z903 82),Z1791,Z2997,Z3993⟩,⟨(R u82 Z1120 82),Z2109,Z3462,Z4075⟩⟩,⟨⟨Z455,(R u95 Z1384 95),Z2594,Z3784⟩,⟨Z666,Z1541,Z2787,Z3935⟩,⟨Z952,Z1882,Z3112,Z4015⟩,⟨(R u95 Z1172 95),Z2175,Z3536,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4113,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1226,(R Z2193 u59 59),Z3543⟩,⟨Z486,Z1398,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R (R Z692 u6 6) u16 16),(R u127 (R u95 Z1589 95) 127),(R Z2802 u114 114),Z3940⟩,⟨Z964,Z1893,(R (R Z3123 u108 108) u128 128),Z4020⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4141,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1268,(R (R Z2299 u46 46) u61 61),Z3596⟩,⟨Z532,Z1436,(R Z2673 u36 36),Z3833⟩,⟨(R u95 (R u80 Z753 80) 95),(R u95 Z1637 95),(R (R Z2933 u59 59) u61 61),Z3959⟩,⟨Z1027,Z1997,(R u63 Z3265 63),Z4040⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4163,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R u18 Z1306 18),(R u112 (R u110 Z2367 110) 112),Z3644⟩,⟨Z569,(R u95 Z1474 95),Z2719,Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),Z1763,Z2969,Z3978⟩,⟨Z1074,Z2083,Z3337,Z4061⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z1364 u31 31) u59 59),Z2511,Z3733⟩,⟨Z633,Z1514,Z2755,Z3921⟩,⟨Z917,(R u98 Z1828 98),Z3007,Z3998⟩,⟨(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u34 Z2125 34),Z3488,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4119,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1235,Z2211,Z3572⟩,⟨Z516,Z1402,(R (R Z2641 u119 119) u123 123),Z3799⟩,⟨(R u110 (R u80 Z701 80) 110),(R u127 (R u95 Z1597 95) 127),Z2870,Z3944⟩,⟨(R u18 Z972 18),(R Z1900 u97 97),(R (R Z3198 u46 46) u61 61),Z4026⟩⟩,⟨⟨⟨Z194,Z4149,Z194,Z194⟩,Z1280,(R u110 Z2307 110),Z3614⟩,⟨Z547,Z1441,Z2681,Z3840⟩,⟨Z761,(R u80 Z1646 80),Z2946,Z3963⟩,⟨Z1039,(R (R (R Z2009 u104 104) u111 111) u119 119),(R u63 Z3271 63),Z4046⟩⟩,⟨⟨⟨Z343,Z4167,Z343,Z343⟩,(R u82 Z1323 82),(R u112 (R u110 Z2371 110) 112),Z3686⟩,⟨(R (R Z615 u68 68) u108 108),Z1500,(R (R Z2726 u55 55) u61 61),Z3876⟩,⟨(R u82 (R u65 Z862 65) 82),Z1778,Z2977,Z3982⟩,⟨(R u18 Z1094 18),Z2093,Z3405,Z4065⟩⟩,⟨⟨(R u65 Z441 65),Z1369,(R (R Z2537 u97 97) u114 114),Z3739⟩,⟨Z651,Z1528,Z2762,Z3925⟩,⟨Z934,Z1855,Z3071,Z4008⟩,⟨(R u95 Z1157 95),(R u98 Z2151 98),Z3495,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4123,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1247,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3578⟩,⟨Z521,Z1413,(R (R Z2646 u119 119) u123 123),Z3806⟩,⟨Z737,Z1606,(R (R (R Z2906 u104 104) u119 119) u128 128),Z3949⟩,⟨(R u82 Z997 82),(R u34 Z1911 34),(R (R Z3202 u46 46) u61 61),Z4031⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4155,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1286,(R u112 (R u110 Z2357 110) 112),Z3618⟩,⟨Z556,Z1447,Z2691,Z3849⟩,⟨(R u112 (R u80 Z810 80) 112),(R u34 (R u1 Z1668 1) 34),(R (R Z2959 u123 123) u125 125),Z3967⟩,⟨Z1053,(R u40 (R u8 Z2021 8) 40),Z3321,Z4050⟩⟩,⟨⟨(R Z347 u72 72),(R u82 Z1334 82),(R u63 Z2394 63),Z3704⟩,⟨Z622,Z1504,Z2745,Z3882⟩,⟨(R u18 (R Z900 u2 2) 18),Z1782,Z2992,Z3986⟩,⟨(R u82 Z1109 82),Z2102,Z3452,Z4071⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1378 95),(R u34 (R u18 Z2557 18) 34),Z3765⟩,⟨Z663,Z1535,Z2781,Z3930⟩,⟨Z940,Z1877,(R Z3093 u59 59),Z4012⟩,⟨(R u95 Z1163 95),Z2171,Z3521,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4129,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1256,Z2239,Z3591⟩,⟨Z528,Z1427,Z2656,Z3826⟩,⟨(R (R (R Z748 u7 7) u16 16) u31 31),(R (R (R Z1630 u16 16) u24 24) u31 31),(R (R Z2911 u104 104) u128 128),Z3955⟩,⟨(R u82 Z1009 82),(R u110 (R u98 Z1948 98) 110),(R u110 Z3222 110),Z4035⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4159,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1293 18),(R u110 Z2362 110),Z3633⟩,⟨Z560,(R (R Z1469 u31 31) u61 61),(R Z2697 u114 114),Z3860⟩,⟨(R u112 (R u80 Z819 80) 112),(R u98 Z1736 98),(R (R Z2964 u123 123) u125 125),Z3973⟩,⟨Z1065,Z2070,Z3328,Z4055⟩⟩,⟨⟨Z406,Z1344,(R u63 Z2401 63),Z3718⟩,⟨Z628,Z1509,(R (R Z2750 u119 119) u125 125),Z3886⟩,⟨(R u82 Z906 82),Z1792,Z2998,Z3994⟩,⟨Z1126,(R Z2112 u97 97),Z3463,Z4076⟩⟩,⟨⟨Z459,(R Z1391 u123 123),Z2598,Z3786⟩,⟨Z667,Z1542,Z2788,Z3936⟩,⟨Z953,Z1886,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4016⟩,⟨Z1212,Z2177,Z3538,Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4114,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1229 u72 72),(R Z2194 u59 59),Z3553⟩,⟨(R Z510 u66 66),Z1399,(R (R Z2619 u55 55) u59 59),Z3793⟩,⟨(R (R Z694 u16 16) u46 46),(R u127 (R u95 Z1592 95) 127),(R Z2804 u114 114),Z3941⟩,⟨Z966,Z1894,Z3177,Z4022⟩⟩,⟨⟨⟨(R u8 (R u4 Z146 4) 8),Z4143,(R u8 (R u4 Z146 4) 8),(R u8 (R u4 Z146 4) 8)⟩,Z1271,(R (R Z2300 u46 46) u61 61),Z3601⟩,⟨Z542,Z1438,Z2678,Z3835⟩,⟨(R u80 Z755 80),(R u95 (R u80 Z1638 80) 95),(R (R Z2934 u59 59) u61 61),Z3960⟩,⟨Z1032,(R (R (R Z2005 u104 104) u111 111) u119 119),(R u63 Z3266 63),Z4042⟩⟩,⟨⟨⟨Z340,Z4164,Z340,Z340⟩,(R u82 Z1316 82),(R u112 (R u110 Z2368 110) 112),Z3665⟩,⟨(R u4 Z574 4),(R u95 Z1484 95),(R (R Z2721 u55 55) u61 61),Z3873⟩,⟨(R u18 (R u1 Z838 1) 18),Z1764,Z2971,Z3979⟩,⟨Z1076,Z2086,Z3339,Z4062⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1366 u31 31) u59 59),Z2512,Z3735⟩,⟨Z634,Z1515,Z2756,Z3922⟩,⟨Z922,(R (R (R Z1850 u68 68) u104 104) u108 108),(R Z3015 u114 114),Z4005⟩,⟨(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u34 Z2131 34),Z3489,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4120,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1236,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3574⟩,⟨Z517,Z1403,(R (R Z2642 u119 119) u123 123),Z3800⟩,⟨(R u110 (R u80 Z712 80) 110),(R u127 (R u95 Z1598 95) 127),(R u40 Z2871 40),Z3945⟩,⟨(R u18 Z974 18),(R Z1901 u97 97),(R Z3199 u61 61),Z4028⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4151,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1282,(R u110 Z2311 110),Z3615⟩,⟨Z548,Z1443,Z2682,Z3841⟩,⟨(R u95 Z764 95),(R u80 Z1649 80),Z2947,Z3964⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),(R u63 Z3273 63),Z4047⟩⟩,⟨⟨Z344,(R u82 Z1325 82),(R u110 Z2374 110),Z3688⟩,⟨Z618,Z1501,Z2732,Z3879⟩,⟨(R u82 (R u65 Z864 65) 82),Z1779,Z2978,Z3983⟩,⟨(R (R Z1100 u6 6) u24 24),Z2094,Z3410,Z4067⟩⟩,⟨⟨(R u65 Z443 65),Z1370,(R (R Z2538 u97 97) u114 114),Z3741⟩,⟨Z653,Z1529,Z2767,Z3926⟩,⟨Z935,Z1866,Z3085,Z4009⟩,⟨Z1158,(R u110 (R u98 Z2160 98) 110),Z3496,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3579⟩,⟨Z522,Z1418,Z2647,Z3813⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2907 u119 119) u128 128),Z3950⟩,⟨(R u82 Z998 82),(R u40 (R u34 Z1917 34) 40),(R Z3203 u46 46),Z4032⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4156,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1287,(R u112 (R u110 Z2358 110) 112),Z3619⟩,⟨Z557,Z1452,Z2692,Z3854⟩,⟨(R u112 (R u80 Z813 80) 112),(R u34 (R u1 Z1669 1) 34),(R (R Z2960 u123 123) u125 125),Z3969⟩,⟨Z1058,(R u40 (R u8 Z2027 8) 40),Z3323,Z4051⟩⟩,⟨⟨(R Z349 u72 72),Z1337,(R u63 Z2396 63),Z3706⟩,⟨Z624,Z1506,(R (R Z2747 u119 119) u125 125),Z3883⟩,⟨(R u82 Z901 82),Z1789,Z2994,Z3987⟩,⟨(R u82 Z1113 82),Z2103,Z3458,Z4073⟩⟩,⟨⟨(R u65 Z450 65),(R u95 Z1379 95),(R u34 (R u18 Z2560 18) 34),Z3773⟩,⟨Z664,Z1536,Z2782,Z3932⟩,⟨Z950,Z1880,(R Z3094 u59 59),Z4013⟩,⟨(R u95 Z1166 95),Z2172,Z3524,Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4130,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1259,Z2276,Z3593⟩,⟨Z529,Z1429,Z2665,Z3827⟩,⟨(R (R (R Z749 u7 7) u16 16) u31 31),(R (R (R Z1631 u16 16) u24 24) u31 31),Z2912,Z3956⟩,⟨(R u82 Z1011 82),(R u110 (R u98 Z1949 98) 110),(R (R Z3225 u125 125) u128 128),Z4036⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4160,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1296 18),(R u110 Z2363 110),Z3635⟩,⟨Z564,(R (R Z1470 u31 31) u61 61),(R Z2699 u114 114),Z3861⟩,⟨(R u112 (R u80 Z822 80) 112),(R u98 Z1739 98),Z2965,Z3975⟩,⟨Z1069,Z2076,Z3331,Z4057⟩⟩,⟨⟨(R u1 Z414 1),Z1349,(R u63 Z2402 63),Z3719⟩,⟨Z630,Z1510,(R Z2751 u125 125),Z3918⟩,⟨(R u82 Z907 82),(R Z1794 u97 97),Z3001,Z3995⟩,⟨Z1129,(R Z2114 u97 97),Z3464,Z4077⟩⟩,⟨⟨Z460,Z1394,Z2604,Z3787⟩,⟨Z668,(R u127 (R u95 Z1583 95) 127),Z2793,Z3937⟩,⟨Z961,Z1887,(R (R Z3119 u123 123) u128 128),Z4017⟩,⟨Z1215,Z2183,Z3539,Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1232 u72 72),(R Z2195 u59 59),Z3559⟩,⟨Z512,Z1400,(R (R Z2620 u55 55) u59 59),Z3794⟩,⟨(R (R (R Z695 u6 6) u16 16) u46 46),(R u127 (R u95 Z1594 95) 127),(R Z2805 u114 114),Z3942⟩,⟨Z969,Z1898,Z3190,Z4023⟩⟩,⟨⟨⟨(R u8 (R u4 Z158 4) 8),Z4145,(R u8 (R u4 Z158 4) 8),(R u8 (R u4 Z158 4) 8)⟩,Z1274,(R (R Z2301 u46 46) u61 61),Z3602⟩,⟨Z545,Z1439,Z2679,Z3837⟩,⟨(R u95 (R u80 Z756 80) 95),(R u95 (R u80 Z1640 80) 95),(R (R Z2935 u59 59) u61 61),Z3961⟩,⟨Z1037,(R (R Z2006 u104 104) u111 111),(R u63 Z3268 63),Z4044⟩⟩,⟨⟨⟨Z341,Z4165,Z341,Z341⟩,(R u82 Z1319 82),(R u112 (R u110 Z2369 110) 112),Z3670⟩,⟨(R Z588 u16 16),(R u95 Z1487 95),(R (R Z2722 u55 55) u61 61),Z3874⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z1768 u36 36),Z2972,Z3980⟩,⟨(R u18 Z1081 18),Z2088,Z3341,Z4063⟩⟩,⟨⟨Z429,(R (R Z1367 u31 31) u59 59),Z2513,Z3737⟩,⟨Z637,Z1516,Z2757,Z3923⟩,⟨Z924,Z1852,(R Z3016 u114 114),Z4006⟩,⟨(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2140 u46 46),Z3491,Z4091⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4121,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1239,(R (R Z2218 u108 108) u111 111),Z3575⟩,⟨Z518,Z1404,(R Z2643 u119 119),Z3801⟩,⟨(R u110 (R u80 Z713 80) 110),(R u127 (R u95 Z1599 95) 127),(R u40 Z2876 40),Z3946⟩,⟨(R u18 Z985 18),(R Z1903 u97 97),(R (R Z3200 u46 46) u61 61),Z4029⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4153,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1283,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨Z551,Z1445,Z2683,Z3847⟩,⟨(R u80 Z804 80),(R u34 (R u1 Z1663 1) 34),Z2948,Z3965⟩,⟨Z1044,(R u40 Z2014 40),Z3317,Z4048⟩⟩,⟨⟨Z345,(R u82 Z1329 82),(R u110 Z2375 110),Z3697⟩,⟨Z619,Z1502,Z2733,Z3880⟩,⟨(R u82 (R u65 Z866 65) 82),Z1780,Z2989,Z3984⟩,⟨(R u82 Z1103 82),Z2096,Z3434,Z4068⟩⟩,⟨⟨(R u65 Z446 65),(R u95 Z1372 95),(R (R Z2539 u97 97) u114 114),Z3756⟩,⟨Z657,Z1530,Z2768,Z3928⟩,⟨Z936,Z1867,Z3088,Z4010⟩,⟨(R u95 Z1160 95),(R u110 (R u98 Z2161 98) 110),Z3505,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4127,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1251,Z2227,Z3582⟩,⟨Z524,Z1420,Z2652,Z3817⟩,⟨(R (R Z746 u7 7) u16 16),(R (R Z1628 u24 24) u31 31),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3951⟩,⟨(R u82 Z1000 82),(R u110 (R u98 Z1936 98) 110),(R u110 Z3220 110),Z4033⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4157,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1288,(R u112 (R u110 Z2359 110) 112),Z3620⟩,⟨Z558,Z1453,Z2693,Z3858⟩,⟨(R u80 Z815 80),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R Z2961 u123 123) u125 125),Z3970⟩,⟨Z1059,Z2064,Z3325,Z4053⟩⟩,⟨⟨(R Z350 u72 72),Z1341,(R u63 Z2398 63),Z3708⟩,⟨Z625,Z1507,(R (R Z2748 u119 119) u125 125),Z3884⟩,⟨(R u82 Z902 82),Z1790,Z2995,Z3988⟩,⟨(R u82 Z1115 82),Z2106,Z3460,Z4074⟩⟩,⟨⟨(R u65 Z452 65),Z1381,(R u34 (R u18 Z2561 18) 34),Z3774⟩,⟨Z665,Z1539,Z2783,Z3934⟩,⟨Z951,Z1881,(R Z3096 u59 59),Z4014⟩,⟨(R u95 Z1169 95),Z2174,Z3528,Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4131,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1260,Z2289,Z3594⟩,⟨Z530,Z1430,(R Z2670 u36 36),Z3829⟩,⟨(R (R Z750 u7 7) u31 31),(R u95 Z1634 95),Z2922,Z3957⟩,⟨Z1023,Z1958,(R u63 Z3235 63),Z4038⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4161,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1297 18),(R u110 Z2364 110),Z3639⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),Z2700,Z3864⟩,⟨(R u80 (R Z824 u72 72) 80),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2966,Z3976⟩,⟨Z1070,Z2077,Z3333,Z4059⟩⟩,⟨⟨(R u1 Z417 1),Z1355,Z2488,Z3722⟩,⟨Z631,Z1512,(R (R Z2752 u119 119) u125 125),Z3919⟩,⟨(R u82 Z910 82),(R Z1795 u97 97),Z3003,Z3996⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R Z2115 u97 97),Z3465,Z4078⟩⟩,⟨⟨Z471,Z1395,Z2610,Z3789⟩,⟨Z671,(R u127 (R u95 Z1586 95) 127),Z2794,Z3938⟩,⟨Z962,Z1888,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4018⟩,⟨Z1217,Z2188,Z3540,Z4111⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
