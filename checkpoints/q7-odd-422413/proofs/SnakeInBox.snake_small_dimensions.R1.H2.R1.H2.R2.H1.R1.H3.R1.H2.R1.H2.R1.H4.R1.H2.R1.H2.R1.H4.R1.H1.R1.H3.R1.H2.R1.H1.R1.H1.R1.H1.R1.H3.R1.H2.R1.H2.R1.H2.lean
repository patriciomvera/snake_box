import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2568132 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443154581) (lf 63779392733266) (lf 141838208024582)) (node (lf 12013723795) (lf 12886425782) (lf 3318163) (lf 12013723795)) (node (lf 8117288054694580748428) (lf 63228026216531) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15906218155) (lf 121510263619740) (lf 15906218155) (lf 15906218155))) (node (node (lf 13356032135) (lf 35737953558569) (lf 134706483601589) (lf 13356032135)) (node (lf 47832446984211) (lf 127008023044231) (lf 1245208) (lf 47832446984211)) (node (lf 270353) (lf 14832804051) (lf 270353) (lf 270353)) (node (lf 4362477609) (lf 127558852821158) (lf 4362477609) (lf 4362477609))) (node (node (lf 13624369291) (lf 136902151184537) (lf 1121530463204868280) (lf 13624369291)) (node (lf 119309428007063) (lf 15638012041) (lf 136351656640566) (lf 119309428007063)) (node (lf 6912663591) (lf 1777753) (lf 6912663591) (lf 6912663591)) (node (lf 32439284441139) (lf 132506789159081) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 97316510998665) (lf 35738222026805) (lf 3309861) (lf 97316510998665)) (node (lf 6107127819) (lf 14832771277) (lf 1982578) (lf 6107127819)) (node (lf 15637749897) (lf 50583642456138) (lf 15637749897) (lf 15637749897)) (node (lf 1089973376620322962) (lf 15906480301) (lf 1089973376620322962) (lf 1089973376620322962)))) (node (node (node (lf 9799024774) (lf 31339772796951) (lf 134156727894226) (lf 9799024774)) (node (lf 14161436819) (lf 35737886392352) (lf 3342697) (lf 14161436819)) (node (lf 8117414157133615890572) (lf 133605092925651) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 8707709976289488486540) (lf 5906235424) (lf 8707709976289488486540) (lf 8707709976289488486540))) (node (node (lf 110512261243017) (lf 66524279136281) (lf 136355885252788) (lf 110512261243017)) (node (lf 118207768879251) (lf 7047028807) (lf 136349643374616) (lf 118207768879251)) (node (lf 106113677893785) (lf 16443449557) (lf 106113677893785) (lf 106113677893785)) (node (lf 7583703057) (lf 66527500755017) (lf 7583703057) (lf 7583703057))) (node (node (lf 95118293049483) (lf 33539064422427) (lf 7785513020) (lf 95118293049483)) (node (lf 119309428007049) (lf 14698520779) (lf 126456320278586) (lf 119309428007049)) (node (lf 126456052375686) (lf 8120901705) (lf 126456052375686) (lf 126456052375686)) (node (lf 63225878470707) (lf 15906660555) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 7674638247921714299016) (lf 4094124085) (lf 3162419) (lf 7674638247921714299016)) (node (lf 120407060603019) (lf 14832738445) (lf 136353804124246) (lf 120407060603019)) (node (lf 3959775243) (lf 120960977617050) (lf 3959775243) (lf 3959775243)) (node (lf 7852171315) (lf 62129454063665) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 4764852231) (lf 30790016974870) (lf 2007157) (lf 4764852231)) (node (lf 954862087250813074) (lf 1679561) (lf 102264245534736) (lf 954862087250813074)) (node (lf 2147696662) (lf 133605092909203) (lf 2147696662) (lf 2147696662)) (node (lf 2886000655) (lf 16309346531) (lf 2886000655) (lf 2886000655))) (node (node (lf 2885902347) (lf 94300641436780481642561560) (lf 66528238960728) (lf 2885902347)) (node (lf 819738705199775878) (lf 14027399367) (lf 1277980) (lf 819738705199775878)) (node (lf 160532187676712) (lf 48384350765078) (lf 160532187676712) (lf 160532187676712)) (node (lf 132503030833297) (lf 13282196226605859799080) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 112711552966797) (lf 32989308600346) (lf 3227907) (lf 112711552966797)) (node (lf 7969822190145161576584) (lf 119860459298954) (lf 119859653066816) (lf 7969822190145161576584)) (node (lf 7046897705) (lf 136903762043081) (lf 7046897705) (lf 7046897705)) (node (lf 11289920815357093109778) (lf 15839346858) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 1204243) (lf 4362575917) (lf 3350935) (lf 1204243)) (node (lf 981886983818403986) (lf 7583965257) (lf 131956831289446) (lf 981886983818403986)) (node (lf 12550758539) (lf 761947) (lf 12550758539) (lf 12550758539)) (node (lf 12685058227) (lf 62129386946608) (lf 12685058227) (lf 12685058227)))) (node (node (node (lf 11208351879) (lf 100617327796375) (lf 8121131093) (lf 11208351879)) (node (lf 5838675991) (lf 1630279) (lf 126453501706256) (lf 5838675991)) (node (lf 1318945) (lf 5973385299) (lf 1318945) (lf 1318945)) (node (lf 2818883598) (lf 57181517430822) (lf 2818883598) (lf 2818883598))) (node (node (lf 10403045515) (lf 136902151184565) (lf 136905641238745) (lf 10403045515)) (node (lf 119307280507029) (lf 14564335817) (lf 1490998) (lf 119307280507029)) (node (lf 12081004712) (lf 118761685926086) (lf 12081004712) (lf 12081004712)) (node (lf 132504104607889) (lf 136904835915977) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 122891) (lf 12550824091) (lf 3350935) (lf 122891)) (node (lf 6107144219) (lf 14027432139) (lf 1753174) (lf 6107144219)) (node (lf 12416589993) (lf 136903761928345) (lf 12416589993) (lf 12416589993)) (node (lf 133602945163411) (lf 7584194605) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 3422773267) (lf 106115557073053) (lf 3342663) (lf 3422773267)) (node (lf 103914386137229) (lf 114912656949392) (lf 103914386137229) (lf 103914386137229)) (node (lf 7315234859) (lf 121510733389981) (lf 7315234859) (lf 7315234859)) (node (lf 12416622741) (lf 132506990543024) (lf 12416622741) (lf 12416622741))))) (node (node (node (node (lf 1138823) (lf 9002857885867424759956) (lf 63779392733234) (lf 1138823)) (node (lf 14161207443) (lf 1581121) (lf 3309923) (lf 14161207443)) (node (lf 8117414157133615939732) (lf 12470404365078758055954) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15906250925) (lf 6174736464) (lf 15906250925) (lf 15906250925))) (node (node (lf 84122371432583) (lf 35737953558553) (lf 136905641074869) (lf 84122371432583)) (node (lf 3691175943) (lf 117661167575174) (lf 117657945423896) (lf 3691175943)) (node (lf 532513) (lf 16443416787) (lf 532513) (lf 532513)) (node (lf 7583703081) (lf 127008761233574) (lf 7583703081) (lf 7583703081))) (node (node (lf 13624500363) (lf 136901614182553) (lf 136904768684216) (lf 13624500363)) (node (lf 101715094446217) (lf 8560262142083443769480) (lf 105565599039546) (lf 101715094446217)) (node (lf 127005875314855) (lf 8120901719) (lf 127005875314855) (lf 127005875314855)) (node (lf 63225610018867) (lf 1080992019110232232) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 114910844559497) (lf 35738222026797) (lf 3326245) (lf 114910844559497)) (node (lf 6107389979) (lf 15906513101) (lf 2031736) (lf 6107389979)) (node (lf 8560118009301034123400) (lf 50583642456090) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1482805) (lf 132507057627309) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1105927) (lf 31339772698647) (lf 134156727894194) (lf 1105927)) (node (lf 86321931657363) (lf 12953526449) (lf 3244397) (lf 86321931657363)) (node (lf 2214813719) (lf 133605361361107) (lf 2214813719) (lf 2214813719)) (node (lf 3288686631) (lf 1859683) (lf 3288686631) (lf 3288686631))) (node (node (lf 900812294115631238) (lf 66524816023605) (lf 2039929) (lf 900812294115631238)) (node (lf 118207768879239) (lf 5973352521) (lf 100066027552796) (lf 118207768879239)) (node (lf 106113677893777) (lf 16443482325) (lf 106113677893777) (lf 106113677893777)) (node (lf 62126769446953) (lf 66527500754985) (lf 62126769446953) (lf 62126769446953))) (node (node (lf 112710479093899) (lf 32439015923739) (lf 7785381948) (lf 112710479093899)) (node (lf 6789122479188201341064) (lf 120410282221707) (lf 131953878499386) (lf 6789122479188201341064)) (node (lf 1384489) (lf 8120901657) (lf 1384489) (lf 1384489)) (node (lf 63225610002451) (lf 15839543498) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 7674638256168252850316) (lf 4094124077) (lf 3277107) (lf 7674638256168252850316)) (node (lf 120409073885339) (lf 8707854109071898132620) (lf 126458467762266) (lf 120409073885339)) (node (lf 1342104577746755594) (lf 120960977551514) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 4094107701) (lf 62129655578704) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 2617434119) (lf 30790016876566) (lf 8121131123) (lf 2617434119)) (node (lf 954862087519248530) (lf 1745097) (lf 105562780467216) (lf 954862087519248530)) (node (lf 2147696654) (lf 981902380739747986) (lf 2147696654) (lf 2147696654)) (node (lf 3221569574) (lf 16242229475) (lf 3221569574) (lf 3221569574))) (node (node (lf 5033385995) (lf 136901614297257) (lf 66528238960696) (lf 5033385995)) (node (lf 963870385950048390) (lf 14564270279) (lf 119857237147676) (lf 963870385950048390)) (node (lf 1417385) (lf 48384350666774) (lf 1417385) (lf 1417385)) (node (lf 106114751733905) (lf 136905372803303) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 918828891648401546) (lf 32438948806682) (lf 3285391) (lf 918828891648401546)) (node (lf 7969822190145161560200) (lf 5436448843) (lf 126456722931776) (lf 7969822190145161560200)) (node (lf 11879653543) (lf 119311441666201) (lf 11879653543) (lf 11879653543)) (node (lf 133602945179827) (lf 15168258218) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 1812127763) (lf 4362575901) (lf 3178821) (lf 1812127763)) (node (lf 981886983818403978) (lf 7583965201) (lf 136354877866086) (lf 981886983818403978)) (node (lf 102266125508746) (lf 761941) (lf 102266125508746) (lf 102266125508746)) (node (lf 12148170901) (lf 132507057856689) (lf 12148170901) (lf 12148170901)))) (node (node (node (lf 13355835527) (lf 1515577) (lf 8121131061) (lf 13355835527)) (node (lf 47832447000599) (lf 1468220762355195910) (lf 131951059927056) (lf 47832447000599)) (node (lf 4362346525) (lf 6241820755) (lf 4362346525) (lf 4362346525)) (node (lf 1450033) (lf 56631426072614) (lf 1450033) (lf 1450033))) (node (node (lf 11476787339) (lf 136901614280857) (lf 136905574121688) (lf 11476787339)) (node (lf 101715631349911) (lf 15638077641) (lf 117659958689846) (lf 101715631349911)) (node (lf 1368103) (lf 118761685926038) (lf 1368103) (lf 1368103)) (node (lf 864788446778294416) (lf 136904835915945) (lf 864788446778294416) (lf 864788446778294416))) (node (node (lf 122887) (lf 12550758555) (lf 3178789) (lf 122887)) (node (lf 3959644179) (lf 14832738507) (lf 1785946) (lf 3959644179)) (node (lf 11879653513) (lf 1117012018962530504) (lf 11879653513) (lf 11879653513)) (node (lf 133603213598867) (lf 1639371844329504812) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 5570256915) (lf 1581243) (lf 3244363) (lf 5570256915)) (node (lf 121506572181645) (lf 131955422757008) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094042157) (lf 121510666338508) (lf 4094042157) (lf 4094042157)) (node (lf 16443187381) (lf 132506722107568) (lf 16443187381) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 1499191) (lf 63779392602162) (lf 1204359)) (node (lf 12013756563) (lf 35738154893344) (lf 3342691) (lf 12013756563)) (node (lf 8117414157133615939724) (lf 12470512453668838203410) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15906349229) (lf 6174736416) (lf 15906349229) (lf 15906349229))) (node (node (lf 92919001391241) (lf 66524816023607) (lf 136355885498580) (lf 92919001391241)) (node (lf 5838659591) (lf 126457260597382) (lf 119856968712216) (lf 5838659591)) (node (lf 4362346521) (lf 14295916693) (lf 4362346521) (lf 4362346521)) (node (lf 4362477585) (lf 1908841) (lf 4362477585) (lf 4362477585))) (node (node (lf 7453250302387237781643) (lf 7084382990303170461848) (lf 7852630077) (lf 7453250302387237781643)) (node (lf 119307280490633) (lf 1663051) (lf 1523770) (lf 119307280490633)) (node (lf 127005875298439) (lf 5973401625) (lf 127005875298439) (lf 127005875298439)) (node (lf 63225878454323) (lf 1117020816129196200) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 6493974569610265067656) (lf 35738222026781) (lf 3162411) (lf 6493974569610265067656)) (node (lf 120407060603027) (lf 14027432077) (lf 119861129461846) (lf 120407060603027)) (node (lf 1400875) (lf 50583642390554) (lf 1400875) (lf 1400875)) (node (lf 3825639475) (lf 131957301805228) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 1543626759) (lf 30239992635415) (lf 134156727763122) (lf 1543626759)) (node (lf 99516339658901) (lf 869298094524989600) (lf 3252619) (lf 99516339658901)) (node (lf 2214813711) (lf 133605361377491) (lf 2214813711) (lf 2214813711)) (node (lf 3288686607) (lf 23757373539) (lf 3288686607) (lf 3288686607))) (node (node (lf 1812062219) (lf 66524816023593) (lf 66528305946681) (lf 1812062219)) (node (lf 118209782145171) (lf 7047094345) (lf 102265050841116) (lf 118209782145171)) (node (lf 106113677861009) (lf 14832803989) (lf 106113677861009) (lf 106113677861009)) (node (lf 106114751766673) (lf 13282160193960348811304) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 95118293082253) (lf 32989308665898) (lf 3162371) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 13758980235) (lf 136351925076026) (lf 7969714099905612644488)) (node (lf 3825541159) (lf 136903762043093) (lf 3825541159) (lf 3825541159)) (node (lf 63225878437907) (lf 15839543466) (lf 63225878437907) (lf 63225878437907))) (node (node (lf 7674638256168252850312) (lf 4094124061) (lf 3309875) (lf 7674638256168252850312)) (node (lf 120409073868939) (lf 1712209) (lf 131956025983066) (lf 120409073868939)) (node (lf 12550774955) (lf 120410617757850) (lf 12550774955) (lf 12550774955)) (node (lf 7852204085) (lf 62129655578672) (lf 7852204085) (lf 7852204085)))) (node (node (node (lf 11208302727) (lf 30239925518358) (lf 66528306159701) (lf 11208302727)) (node (lf 1237015) (lf 1745101) (lf 1179664) (lf 1237015)) (node (lf 2147663886) (lf 1089988771796639890) (lf 2147663886) (lf 2147663886)) (node (lf 3221569550) (lf 1892455) (lf 3221569550) (lf 3221569550))) (node (node (lf 10403029131) (lf 136901614297241) (lf 66528238829624) (lf 10403029131)) (node (lf 84122774184073) (lf 15638012103) (lf 136349911810076) (lf 84122774184073)) (node (lf 1482921) (lf 119311441748167) (lf 1482921) (lf 1482921)) (node (lf 132504104607913) (lf 132506789404873) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 1171471) (lf 12685107371) (lf 3293443) (lf 1171471)) (node (lf 1269787) (lf 6241787981) (lf 131954281152576) (lf 1269787)) (node (lf 12416524455) (lf 136903762043033) (lf 12416524455) (lf 12416524455)) (node (lf 133603213615283) (lf 1941613) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 3422740499) (lf 106115557187741) (lf 3293509) (lf 3422740499)) (node (lf 981886983751221386) (lf 132505178579089) (lf 136355548954736) (lf 981886983751221386)) (node (lf 3288703019) (lf 761933) (lf 3288703019) (lf 3288703019)) (node (lf 16443154611) (lf 132506990739664) (lf 16443154611) (lf 16443154611)))) (node (node (node (lf 11208417415) (lf 35737953558581) (lf 136905641320661) (lf 11208417415)) (node (lf 3691175955) (lf 127008023060679) (lf 100065759117336) (lf 3691175955)) (node (lf 270365) (lf 7852433491) (lf 270365) (lf 270365)) (node (lf 4362477613) (lf 128108608643271) (lf 4362477613) (lf 4362477613))) (node (node (lf 13624270987) (lf 106115288604825) (lf 136905574121656) (lf 13624270987)) (node (lf 101715094462601) (lf 15638143177) (lf 119858981978166) (lf 101715094462601)) (node (lf 3691323431) (lf 118761685827734) (lf 3691323431) (lf 3691323431)) (node (lf 1080961228892078224) (lf 136905372803273) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 9664848010) (lf 846779546229620890) (lf 3227941) (lf 9664848010)) (node (lf 6107127827) (lf 15906480331) (lf 1884262) (lf 6107127827)) (node (lf 15637815465) (lf 1117012018828214424) (lf 15637815465) (lf 15637815465)) (node (lf 837769598330101906) (lf 16175177933) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10403094675) (lf 1581239) (lf 3162451) (lf 10403094675)) (node (lf 121508719730837) (lf 131955422724240) (lf 121508719730837) (lf 121508719730837)) (node (lf 7315365933) (lf 121510666338460) (lf 7315365933) (lf 7315365933)) (node (lf 12685058197) (lf 1990771) (lf 12685058197) (lf 12685058197))))) (node (node (node (node (lf 1204363) (lf 31339772796967) (lf 63228495937586) (lf 1204363)) (node (lf 14161240211) (lf 35738154827808) (lf 3178857) (lf 14161240211)) (node (lf 8117414155484147122316) (lf 120410953392339) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15906218125) (lf 6174670880) (lf 15906218125) (lf 15906218125))) (node (node (lf 110511187435657) (lf 66524279136297) (lf 134706416484532) (lf 110511187435657)) (node (lf 5838921751) (lf 5436416071) (lf 126454038577176) (lf 5838921751)) (node (lf 88521223381137) (lf 14832836821) (lf 88521223381137) (lf 88521223381137)) (node (lf 7583834161) (lf 66528037642343) (lf 7583834161) (lf 7583834161))) (node (node (lf 86321394720907) (lf 1531963) (lf 7785513052) (lf 86321394720907)) (node (lf 119309428007061) (lf 181424519471114) (lf 119859250413626) (lf 119309428007061)) (node (lf 100066833784966) (lf 8120901717) (lf 100066833784966) (lf 100066833784966)) (node (lf 32439284424723) (lf 1117024664621220008) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 7674566190327676371080) (lf 4362575931) (lf 3309867) (lf 7674566190327676371080)) (node (lf 102814874558603) (lf 15906611405) (lf 131955757547606) (lf 102814874558603)) (node (lf 3959791659) (lf 120960977617098) (lf 3959791659) (lf 3959791659)) (node (lf 4094074931) (lf 1974385) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 2617368583) (lf 30790016974886) (lf 133605831098546) (lf 2617368583)) (node (lf 117108525703317) (lf 178126521466952) (lf 3187075) (lf 117108525703317)) (node (lf 1812127759) (lf 120410953375891) (lf 1812127759) (lf 1812127759)) (node (lf 3288653839) (lf 23757471843) (lf 3288653839) (lf 3288653839))) (node (node (lf 2885804043) (lf 66524816023577) (lf 66527500640313) (lf 2885804043)) (node (lf 118209782145159) (lf 7047159881) (lf 105563585773596) (lf 118209782145159)) (node (lf 368681) (lf 48384350765126) (lf 368681) (lf 368681)) (node (lf 132504104607917) (lf 13282196222757367775272) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 112710479126669) (lf 32989308665882) (lf 3187075) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 14698504331) (lf 1572928) (lf 7969822190145161576596)) (node (lf 3825606697) (lf 119311441764505) (lf 3825606697) (lf 3825606697)) (node (lf 11289920813158069854226) (lf 129757540335786) (lf 11289920813158069854226) (lf 11289920813158069854226))) (node (node (lf 7674638256168252833928) (lf 4362575925) (lf 3309881) (lf 7674638256168252833928)) (node (lf 837755303000948874) (lf 7583965261) (lf 136354072559706) (lf 837755303000948874)) (node (lf 11611234443) (lf 1810525) (lf 11611234443) (lf 11611234443)) (node (lf 12416622771) (lf 62129655382064) (lf 12416622771) (lf 12416622771)))) (node (node (node (lf 10134610055) (lf 12416639143) (lf 7852679221) (lf 10134610055)) (node (lf 3691192343) (lf 14228750536) (lf 119856431841296) (lf 3691192343)) (node (lf 1745010702) (lf 1089990970819895442) (lf 1745010702) (lf 1745010702)) (node (lf 3221536782) (lf 57181517660198) (lf 3221536782) (lf 3221536782))) (node (node (lf 11476770955) (lf 106115288703129) (lf 66527433523256) (lf 11476770955)) (node (lf 101715094462613) (lf 13490512009) (lf 105565330604086) (lf 101715094462613)) (node (lf 1482925) (lf 118211661586583) (lf 1482925) (lf 1482925)) (node (lf 132503030800529) (lf 132506789404841) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 139279) (lf 12550824107) (lf 3326211) (lf 139279)) (node (lf 3959660571) (lf 7315628109) (lf 136352327729216) (lf 3959660571)) (node (lf 15637749927) (lf 136903762026649) (lf 15637749927) (lf 15637749927)) (node (lf 133602810945683) (lf 7584194637) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 5570224147) (lf 106115557138589) (lf 3342661) (lf 5570224147)) (node (lf 103914386186389) (lf 132505178546321) (lf 103914386186389) (lf 103914386186389)) (node (lf 4094009387) (lf 121510733455517) (lf 4094009387) (lf 4094009387)) (node (lf 12685090997) (lf 132506990739632) (lf 12685090997) (lf 12685090997)))) (node (node (node (lf 13355901063) (lf 66524279136309) (lf 136905641320629) (lf 13355901063)) (node (lf 5838659603) (lf 118210990497927) (lf 105563317338136) (lf 5838659603)) (node (lf 270361) (lf 14564368595) (lf 270361) (lf 270361)) (node (lf 7583703085) (lf 127558852821190) (lf 7583703085) (lf 7583703085))) (node (node (lf 11476885643) (lf 136902151184553) (lf 136905573990584) (lf 11476885643)) (node (lf 119307280507017) (lf 14564270217) (lf 131953610063926) (lf 119307280507017)) (node (lf 3691307015) (lf 118211594469526) (lf 3691307015) (lf 3691307015)) (node (lf 1466419) (lf 136905372803241) (lf 1466419) (lf 1466419))) (node (node (lf 9664848006) (lf 1548349) (lf 3260709) (lf 9664848006)) (node (lf 3959644171) (lf 13758980237) (lf 1966192) (lf 3959644171)) (node (lf 15637881001) (lf 1794139) (lf 15637881001) (lf 15637881001)) (node (lf 1089971177462849682) (lf 16175177901) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 10403111059) (lf 1532087) (lf 3342675) (lf 10403111059)) (node (lf 6936696433977169445004) (lf 1728595) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11879686315) (lf 121510666272924) (lf 11879686315) (lf 11879686315)) (node (lf 16443220149) (lf 64329148555315) (lf 16443220149) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def p2568132 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13de0d481a70925 0xe6a27cc2b9052d 0x13cc26084fb8282 0x13fe071811089fb) (w 0xa5a280c391073d 0xe9c218450386a6 0x13ac07184c88863 0x141e0ab83c68a0b)) (q (w 0x64a284c2d909f1 0x69c144450b8282 0x143e055833c8a1b 0xfc2288c0e30225) (w 0x123c2344513885e 0x73e09881cf08b6 0xcf2234c225041d 0x77228ac2b10572))) (q (q (w 0xd54221451783de 0xa3c22c84768a33 0xd3c281451b88c6 0x147618683388a07) (w 0x3c6079800701e1 0x1302079c1bf049d 0x10fa28fc4bb0686 0x114c235452186aa)) (q (w 0x118a229c45f03a2 0xf3222cc13108b2 0x3f4049445f8722 0x402049c1fd065a) (w 0x55c1fd41fd86f2 0xaec1e2415382a6 0xfea196c3f907ee 0xf4215cc2b9057a)))) (q (q (q (w 0xb8c1f244638082 0xdc01d806488d7 0x12f40a084ea8a47 0x149e247844c8a4b) (w 0x14a6098800108b6 0x215fc2bf0055 0x12a2226c44f089a 0xf4a227c223044a)) (q (w 0xbe2295c03f0082 0x14b61fb83f90576 0xee01d803d07a5 0x93a297c2250511) (w 0x50410745318392 0x11f6247847c8a67 0x126e0d381a50935 0xdb226bc22909ad))) (q (q (w 0x9b42574535861a 0x14e619382968a6f 0xfd41fc815d0789 0x14ee1908296878b) (w 0x10ec22181fb084d 0x10fc0af83c28a7b 0x149c239453f8876 0x14a2239c28f0002)) (q (w 0x3fa293c1c1038e 0x4c22a0c04904f2 0xa541bf451b8a36 0xc3419d437d86fa) (w 0x143e281850e86ff 0xda42a1c32b0811 0x57c21f45458616 0xacc19d45478876))))) (q (q (q (q (w 0x114c0984549867e 0xdb416d836888a7 0x153620984348a97 0xa122a7c3910811) (w 0x6d41fb455184e6 0x15561d983fa8aa7 0x4421b2c37106c9 0xdc41c24557814e)) (q (w 0x11de23b828e8ab3 0xce22adc0230195 0x7c19d455d854a 0x4941c2401f8672) (w 0x157600f855c824b 0x110a119c2330885 0x5561dd83a102aa 0x157e1dd81430741))) (q (q (w 0x158620f81d30815 0x158e1d080210545 0x141c1d14565873e 0xecc21d4507873e) (w 0xa3e23a828e8acf 0x10a223ac2c906cd 0x15a6204840f03ea 0xb42076c0ed06d9)) (q (w 0x15ae1e683cb0086 0xfd22b6c371070d 0x1154000456f8766 0x115e22b800088ab) (w 0x4c2000c4510001 0x1174098445188b6 0x4c6230813088b7 0x222ec48f08c9)))) (q (q (q (w 0x123422d4001891a 0x1156240845488b7 0x115a147c481051d 0xfc231445788e2) (w 0x118e132828488c3 0x146a232c2e707f1 0xeac28d42ab8556 0x115423643a98752)) (q (w 0x11b619085428757 0x11c62058323081d 0x454052809f08ad 0x12061388458813f) (w 0xf92246c2ff0819 0x150e1e9848f8302 0xf5e1ec83d70a35 0x24228dc2ff0675))) (q (q (w 0x246084810500fa 0xcf419c8083062d 0xf6a2b9c29d0ae3 0xed41cf43db8916) (w 0xa4c2b9448b853a 0x15d61c684028ae7 0x122a2bbc29d073d 0xe442b4448b8722)) (q (w 0x15ee1c883ca8af3 0xcbc19980770609 0x3a4167836a860b 0xf7416483ca8afb) (w 0x160613b81388aff 0x12222c1c2df00cd 0xad41d0458588b2 0x7fc21445878746)))))) (q (q (q (q (q (w 0x15ec16d856a83ff 0xa8419e45898722 0x163616785348b17 0xc561b580870629) (w 0x112a2c7c267050d 0x25428d442d885a 0x164617f84048a37 0x164e1bc8377052d)) (q (w 0xf2c1e982e7091d 0x7360e68404891f 0xe841cf8021028d 0x55422182170043) (w 0xb2414b42178742 0xf7417a83f48b2b 0x16661de82968b2f 0xd3414b459b8a7a))) (q (q (w 0xfc0b9435186a2 0x15de1dc85768b3b 0x167e1cf82b30ac9 0xd661ac8357052d) (w 0xecc2b3832b0a79 0xc9c17084f88b43 0xa4c1de853c89f3 0xc5618a8366877b)) (q (w 0x168e1e8846102e5 0xa122d2c2410885 0xe941cc45a784ce 0x5fc0dd45a98876) (w 0x16ae17082968377 0x19210bc391042d 0xe442bb45ad809a 0x16be1ee82968aef)))) (q (q (q (w 0x10fa2d8c18102e5 0x164c1b545b38846 0x105c0e184028b6b 0x16de209844a882f) (w 0x73a2dcc0a70229 0xb6c29c45bb83ca 0x16f620e84088a73 0xecc10b45bf8612)) (q (w 0xa4414a835a842f 0x7c60f881dc86b7 0x14ea2e0c3b70aa5 0x90c221453b85b6) (w 0xfa414445c38776 0xcc21f4c389086e 0xb9c1fa45c58602 0x8fc22145c7852e))) (q (q (w 0x106c20c83d68b93 0x141e1c885068b97 0x20e00e80830011 0x1302117c22f0981) (w 0x37c22b45cd8696 0x9bc14245cf81b6 0x68422845d18456 0x38422a45d3833a)) (q (w 0x68409840dd81ba 0xc7c20440e1833a 0x17561c8831f8652 0x4222ebc2790b01) (w 0x150a03ec10500fa 0xa5a2a1c57b0722 0x17542cf85d9857a 0x107c20545db8722))))) (q (q (q (q (w 0x8f409c41d583aa 0x104422045dd846e 0xce4041833c8883 0xa5c19383688bbf) (w 0x178e04080088bc3 0xdb41b583210b55 0x10240fa81dc8b57 0xacc15245e5881e)) (q (w 0x103a2f3c33f0676 0x7d420745e9861a 0x14a20fac30d0812 0x77420745eb82ee) (w 0x17820fac30d03ea 0x55c0a345e18a96 0xf2a0abc39f0746 0x17822d8c3d30b62))) (q (q (w 0xa5a2f0c33b0a92 0x117422845ed853a 0x17be0e4820e88bb 0x17c615e82b50679) (w 0x6600c801b0745 0x9322f9c29d0679 0x16ba134c1c104d2 0x176421e42b98572)) (q (w 0xfec1f245af8a2e 0x10f4122813302b2 0xd6414b8509057a 0x75413d83cd07a6) (w 0x102404485af04ae 0xf4a0acc31f0816 0xa8a0eac3cd05ba 0x5cc0018157066a)))) (q (q (q (w 0x4d414883dd0786 0x75412b81dd026e 0xb340b943c38112 0x4dc21e83c30796) (w 0x75412b81dd0a2e 0x102c204808902b2 0xf0e02b849482b3 0x124a284c04f00dd)) (q (w 0x47c25244938242 0x131406b84b08b5f 0x17d61ef83cc8bb3 0xb4400182a302ad) (w 0x14fc14b85bf0616 0x5b41e981d50bea 0x10fc0f781390a2e 0x102404481590a8e))) (q (q (w 0x48c24942a38816 0x124e08c806f05a3 0x12fc27380a70421 0x124c10d8289034e) (w 0x145c0df827b099e 0x139e20584090112 0x1bc1e184930229 0x17c412280950176)) (q (w 0x139c15d82c104f6 0x60c15182c10576 0x5b42fa83cd030e 0x10fc0f781390a2e) (w 0x2240ac843b0a8e 0x133a044c40b0812 0x99c12640bb834e 0x7be1c883a282b3))))))) (q (q (q (q (q (q (w 0xc4a122c3910741 0xbcc26f42a38642 0xbce18885e68577 0x1232189c41309c1) (w 0xf7c1e843a38822 0x7ac16a82aa8877 0x111c1f5817b029e 0xbf2155c3ed0892)) (q (w 0xfb217dc2fb0522 0xac40a942fd874e 0x54e1e083a1073e 0xe7e09680270199) (w 0xfda1f5c471052d 0x10407744478766 0xbde17b8296891b 0x1402075c0eb06d1))) (q (q (w 0x5ca159c2bd0566 0x74c04444938086 0xd1425444e78816 0xd2c25145178686) (w 0x13621a5c51709d2 0x15721a2c4a1068a 0xae2274c339056a 0xae6221843d0652)) (q (w 0x10f60da81af0271 0x34a211c423052d 0x9f425c4517811a 0x174001805e8a7f) (w 0x11c4214840a80bb 0xc00280ee80bf 0x10a61b7836881df 0x151e28083910ac5)))) (q (q (q (w 0x158e1d08587078d 0x124e1e684930795 0x15ec021817f02e5 0x16141d7445f88be) (w 0xf340ea83e48b0b 0xc8e19184268b7f 0x7a213c30d0811 0xb3c07645f1861a)) (q (w 0x10a617f842881db 0xe8e1b183a30895 0x14d22fbc1c90421 0x12e22fcc03f0086) (w 0x12ca2fdc4dd0282 0x128a259c0e301ae 0x14a251c0a7012e 0x14e0848103006a))) (q (q (w 0x128c24e80990975 0x50404b84a68947 0x13040a084f2894f 0x178618685e08977) (w 0xaf615a82bd0a39 0x11b428e839d09d1 0x14d415e82970a72 0xaf618683690a96)) (q (w 0x17aa274c0a70425 0x14e60cb8193005e 0xa1a2fec5e30675 0xb241e845ff834e) (w 0x180e0e382148c03 0x18160a681ed0261 0x2a4303c0ab0011 0xca619484248c13))))) (q (q (q (q (w 0x40c07f804f06f5 0x183615783ac8c17 0x1352307c0570229 0x77224dc49b09ee) (w 0xdcc14744f7800e 0x12061378480851f 0x11da017c02f02d5 0x65a308c37506e6)) (q (w 0xa3a017c193005e 0x37c226428f86ea 0xf6e22d83da86eb 0x180222dc1230509) (w 0x824088460187ba 0x8e421f4613849e 0x28c2264615883e 0x186604580b28c2f))) (q (q (w 0x164230dc0d7049d 0x69c2c745918822 0xe6c15483b08c3b 0xfcc01043b1872e) (w 0x89c09e820e8c3f 0x94a311c4510c43 0x8520e3c0db038e 0x14a2312c199021e)) (q (w 0x9ac312813f027a 0x71c129824d01be 0x36c1ba41c784d2 0x15d21bac45104d3) (w 0x15d622a84850c0a 0xec2302c09d0c2d 0x185e2428489071e 0x1152225c1e90895)))) (q (q (q (w 0xeba313c05b00b2 0x5f41f783ed055a 0x38c1d1417b82f6 0x5f607180f306e2) (w 0xfe41fd83e30b31 0xbde17a82f6875f 0x1e42dd43af875e 0x1aa2ccc251049a)) (q (w 0xae41fb406b809a 0x12ae11284aa8573 0x1e603c83ab03a1 0xf420e8c037020d) (w 0x5aa1d5c16d07c2 0xb0401543e188ce 0xaee15d84948583 0x8be227822f0939))) (q (q (w 0x119e22784d7093d 0x10fa26bc16d0be9 0x5040cb45bb8476 0x9440c685108c53) (w 0x144607182670b1e 0x12f2221c3b30885 0x1aa272c4e5014e 0x48c144406b8362)) (q (w 0x18b602681048c57 0x18be1bb808f0201 0x10fa318c1a70a5d 0x12d211dc23b083e) (w 0x89427144ab8956 0x23c06744b58972 0x474257435786ae 0x5740bf8138895f)))))) (q (q (q (q (q (w 0x158e0a385628c67 0x125231ac1210921 0xb3c00446378242 0x13fe09084fe8c73) (w 0x127e091811f093d 0x18ee27780e30999 0x18f609581ad0519 0x11231fc5d90221)) (q (w 0x9e431e464185b6 0x125c07184908c7b 0x124608a811100ae 0x136a321c17107a5) (w 0x444322c4c501c6 0x19260cf81308c8f 0x192e09485d70519 0x36625680d9098d))) (q (q (w 0xe860a1815d0741 0x131e13a81290519 0xeba097c12f02f5 0x60409c417b8362) (w 0x6160c285be8303 0xd9a0d8c3d70555 0x9b430d42ab861a 0xebe074858c84db)) (q (w 0xbf41f882f10b95 0x32a17ec3a70862 0x221ebc08b024e 0x49c07f407f80fe) (w 0x12be09184ae87e3 0x134a2c6c123099d 0xafc06545cb8246 0x7cc08342bf819e)))) (q (q (q (w 0x73e0ba81ce820f 0x7ce0428087081d 0x16d230dc3270ab9 0x11b41bd42cb8596) (w 0xd9416983a88b6b 0x10dc20d84190706 0x5f2169c371086a 0x2b42f0417d84ce)) (q (w 0x764188840e8753 0xdb619b836c83b3 0x1312152c2b50549 0xd9a136c4b104da) (w 0x14ec24742b5859e 0x11a220cc46d0ad2 0x106e25f84f10282 0x167a236c5ed0a39))) (q (q (w 0xac419c44bf8766 0x119e23384b68a77 0x6e00d80170679 0x1342326c0e306c5) (w 0x3cc1d1464f8246 0xa44149837a81e7 0xe14216845a8747 0x19460a08198885b)) (q (w 0x16241c882e70b69 0x193417f855c8b13 0x16d62c483a306de 0xf12232c2e108c9) (w 0x136a326c2e105ce 0xefc11945b58b6a 0x5f60be84ce8467 0xdbc0be864f0709))))) (q (q (q (q (w 0x137a0bec5b50682 0xa340cd81b905fa 0x1254169821b044e 0x3cc090825f04d6) (w 0x137425c80e3070a 0x9f409484db09c6 0xe12079c34106ba 0xd041aa84a1023e)) (q (w 0xe8c2c480f306de 0xdbc2da832706fa 0xa7c28740f382fa 0x1794040840e82fb) (w 0xc8430d42278676 0xa7e07984c484d7 0xe8c135864d06f5 0x129c10742d38b12))) (q (q (w 0x173409242fd8422 0x49611782fd093a 0x134c25b84670a65 0x172c1f44125824a) (w 0x83c29984bb09e2 0x9bc22542fd8682 0x112a092c12500f2 0xd76019807903ce)) (q (w 0x894108810b0a19 0xa6427e835d0836 0x2c0928609067a 0xd841b180090066) (w 0xff42ae82ff0622 0x2c03c410b8972 0xd841b180090066 0x7a420682ff0622)))) (q (q (q (w 0x10d417e83fd0822 0x42c1a084e3044a 0xf441c5817104ae 0x133c1b784b90832) (w 0x9ac1bd82e705b6 0x16241d1829f01e6 0x9fc14f827b05a6 0x464144400b853e)) (q (w 0x133c10d81f90c16 0xd0409183848067 0x107c2678033087e 0x95412d81bb0272) (w 0xeac1e8819b077e 0xb841b7846507ea 0xce1bd82db05ce 0x17ec079c1a70325))) (q (q (w 0x59426784df0217 0xdf401983d1024b 0xa7c16d82e70016 0xe8c2c4826b06f6) (w 0x2c13d829e8017 0x2c13f829e8017 0xc4c271400b89b6 0x6ee1df85c88067)) (q (w 0xc8a0f4c2390b65 0x9562b3844303f6 0xbbc1c382d707dd 0xc6c03d847284af) (w 0xb4e0a68192853f 0xc4009814d0bd5 0x44c0cb819500e6 0x1552009c1eb022a)))))))) (q (q (q (q (q (q (q (w 0x1612039c56f0306 0x4c143418382a2 0x13e406940138512 0x11ac1e842fd8202) (w 0x13e4037403d807a 0x31403740cd819a 0x4d41e340c58202 0x8be11784668627)) (q (w 0xbae01b804305d5 0x15921aec1c90429 0x7430c43618766 0x14640b180d301a2) (w 0x8cc0db8243004a 0x15c0894233877e 0xf2c16c856a86f7 0xe1e25a84ce86fb))) (q (q (w 0x18321d1c5130511 0x12042a684330912 0xf1e1db83fa8757 0x106602782f500dd) (w 0x114a20dc59f02a9 0x89414241e783ce 0xe4415883ea887f 0x12341b442b18a02)) (q (w 0x46c231436786ce 0x13b407184ca8237 0xb5e16b83da87d7 0x160a129c1c904a5) (w 0xa440be43db85b2 0x112e096806e82fb 0x10a61c284290661 0xf4205dc0bb09bd)))) (q (q (q (w 0x17fc2674453859a 0xe440f9446389be 0x60e156818288cf 0xa32156c3430709) (w 0x11ae09681b3047a 0x1932135c29304d5 0x49c11944738522 0x12361aa85f08467)) (q (w 0xfe215cc3b30571 0xf942b543e387c6 0xfe431983f487cb 0x129e0ea83dd06fa) (w 0x12d625280970979 0x3d407880350211 0x12ee27b817281e3 0x76e18881db081d))) (q (q (w 0x1e2276c03901e9 0x414257407983ca 0x126c0ca41e58232 0x8942d3449b8786) (w 0xf5e05483d689ef 0x9ce13382730959 0x136a078c0f10205 0x6041e944ad86e2)) (q (w 0x13e42e341818796 0x3442514327864e 0xe440aa818087a7 0x139e20f84e689fb) (w 0xb3c19d807f06d1 0x7e155830d003e 0xa3203fc4e70301 0x12cc06c450f846e))))) (q (q (q (q (w 0x12ce29a800a81b3 0xef2002c00505e5 0x28430142f387fa 0x5440a683968143) (w 0x111c1718554877b 0xacc2ef8586888f 0x17f2289c391053a 0xc7e1848471063e)) (q (w 0xe22253c57f094d 0x4ec10a45338686 0xb060b082c08aab 0xace2ea82b3052d) (w 0x6960d280570025 0xe8e0d383a30711 0x8ac116842f0361 0x6160c283cc8363))) (q (q (w 0xa4c1a683090ab9 0x10be29d855c869b 0x41e0ee81f1020d 0x7c619c839d044d) (w 0x10341ce8081067d 0xe740ed42278812 0x89c21c833903e2 0x31609380c483e3)) (q (w 0x13820f7c1ef09c1 0xacc00f42278bd2 0x103620784e08813 0x103e13d83910925) (w 0xe4c249c27b0925 0x166a29dc1370c2a 0x13820f4c61503d2 0x14442624005800a)))) (q (q (q (w 0x5bc07a451189b6 0x159603e8189020a 0x7dc08482e500a5 0x10842a741f783f2) (w 0x64410a44218af2 0x139a2a7c2530392 0xd5406745838722 0x25c26c84a1011a)) (q (w 0x9322c2c095014e 0x6442448451025e 0x173c134814d0282 0x16142a785f7042a) (w 0x10ac0f1805b09be 0x131425c81c90472 0x9b2097c27d04f6 0x9ec25c84c50392))) (q (q (w 0x18fa097c12f04fa 0x4b4250809704f6 0x12e409781190256 0xf0c270827d0372) (w 0x53618684e0825f 0x13820e9c1d309c1 0x107c27041d783ae 0x9b620584e08473)) (q (w 0x1092186c39109c1 0xff40ef439187fa 0xc5e1fe831683bf 0x1382184c30909c1) (w 0xc44270430b8616 0x7861fe81e08623 0x1382205c41d09c1 0xff41c9441d8a6a)))))) (q (q (q (q (q (w 0x107e1fe853c8727 0x1382212c54509c1 0x15e427045358ad2 0x15161fe85708a7b) (w 0x1382245c48b09c1 0x11c427045018a02 0x15a61fe85a088e3 0x13822b8c57709c1)) (q (w 0x15ec2704217842e 0x15ce1fe85728aef 0xc5228ec51d09c1 0x141c270431587fa) (w 0x7d60fa84e08a0f 0x1382044c08909c1 0x176c27045438a86 0x17e02f84e08af3))) (q (q (w 0x13822a3c54709c1 0x109c270457b8be2 0x16162f284e0884f 0x13822c4c5f909c1) (w 0x178427042bd857a 0x117e22f84e08b37 0x13822b0c56109c1 0xea427041d983b2)) (q (w 0x7ce0f984e08753 0x1382005c00b09c1 0x11b427042ab8556 0xce1fe803288db) (w 0x138212ac3fd04a9 0xff4191459f8c2a 0xac615884e08647 0xca2122c24509c1)))) (q (q (q (w 0x1234270432987fa 0x16862de84e0891b 0x138200fc01f09c1 0x13f427044b38966) (w 0x139e27384e089fb 0x13821d7c3af09c1 0x1fc27041db83b6 0x144e28984e080ff)) (q (w 0x1382233c46709c1 0xc7c27042b38566 0xdfe1bf84e0863f 0x13821a6c34d09c1) (w 0x102427041f183e2 0x103e20784e08813 0x138211dc23b09c1 0x160c27044218842))) (q (q (w 0x4be1fe812e89c3 0x11220e8c03f03a1 0x3d408243fd87fe 0x60c1f640f580fa) (w 0xb2418a418387de 0xb241554315852a 0x15e02b862887db 0x166a1f7c54f022d)) (q (w 0x7d411381f30102 0x13bc114854c8103 0x101204dc09b0b8a 0x1714209854d0412) (w 0x127425284a90602 0xd8425f82f283e7 0x826139853683eb 0xfa20b5c17902d5))))) (q (q (q (q (w 0x15a114c2250686 0x9cc26140578352 0x4a408041a98412 0x1264090860e8203) (w 0x132427f84988243 0x72431a420989d6 0x124425c8141042a 0x160407841218242)) (q (w 0x19c03282e10366 0x3a401c804b0c7a 0xf0c08b427381ce 0x9cc1f4c0d506c3) (w 0xe0a139c5030252 0x4041b783410576 0x112a080c5030096 0x9e409c81010366))) (q (q (w 0x9cc07f82fd04ee 0x30405f85030096 0x4a405980950172 0x2e613e80030162) (w 0x9405fc64506c1 0x9e42ee813901a6 0x7f407f827704ea 0x2fa060c1290096)) (q (w 0x164c15a4101812a 0xa5c2638101060e 0x304014802502b6 0x2f404a80b30172) (w 0x30613e80030162 0x14740f083910405 0x56e18b800a8203 0x3fc02480470379)))) (q (q (q (w 0x2f4060864b0bae 0x9f400180b10252 0x34c2a085dc8183 0xc05881290182) (w 0x482060c0b904fa 0x2c13d81218ae6 0xb6c14b82cf04fa 0x18f402e8105008a)) (q (w 0x4a4146804902fe 0x5fe0018638808b 0xb0a07dc0fb0af9 0x4142c982fb06da) (w 0x11ac05a817f01f6 0xa34046813902ba 0x41207dc129016e 0xa5a0bfc04b0c82))) (q (q (w 0x59413d817f0242 0x4a404a827d032a 0xa742fd81968243 0x12c17d82970586) (w 0x3ec090800b020a 0x11ac0ae805d0786 0xa340cd80450272 0x2e409480b3012a)) (q (w 0x23c04680b5016e 0x9f400180b10182 0x2542be80be808b 0x30402280fd04ea) (w 0x19401e844a80bb 0x3e402e81b30a46 0x2d402282790bae 0xc05881290182))))))) (q (q (q (q (q (q (w 0x941b0403d84fa 0x175c07b85dd01a6 0x11606a812904f2 0x17606a846b06c1) (w 0x2d601e809507d1 0x18f403185170271 0x192031c129051a 0xf4205fc0bd0516)) (q (w 0x80c195829705ce 0x9c078800b03c2 0x18c09c8067011a 0x4a405a80bf0c7a) (w 0x11402e80350072 0x10407480e7007e 0x2cc05880b9007a 0xd604a827d0006))) (q (q (w 0xa5a01cc3bf0a31 0x10bc0b183090052 0xf628182b10292 0xa6014802505f1) (w 0x52414b857d0ae5 0x34c0b1808f01fa 0xf74281803d0052 0xc13e855307f6)) (q (w 0x4a411e81b5051a 0x157419280d28053 0x82201ec503052e 0xf440b284b90ca2) (w 0x11cc1ee82cd0afa 0xf420c83c3008b 0xa41db83c102c2 0x6d413d81dd0072)))) (q (q (q (w 0x4a413e8135047a 0x12c23080fe8053 0xb041f985170a06 0x42201ec08d0006) (w 0x145c28183270096 0xae04680030056 0xadc19c810102b5 0xa4c1a9805301a6)) (q (w 0xf428c802b0522 0x6e40d78139011a 0x4a413e864b04f6 0xfc21d402b8bae) (w 0x177402480ff0082 0xa42eb802b016e 0x2cc0588129006a 0xa604a827d0006))) (q (q (w 0x61c296402b8c0e 0xf7c296403580a2 0x16b401a810908ca 0x2cc00b85dd04f2) (w 0x2dc094827d0056 0xf8a00bc28b017a 0x26c25c4035835e 0x10f201ec34b03e6)) (q (w 0xf7423284730a76 0xa3412080908083 0x10f409c827900a2 0x6ec1ee82950a76) (w 0x167408240498082 0xf44172813704ee 0xf7414883c505b2 0xa9419e83d28097))))) (q (q (q (q (w 0xc0038029008a 0x5840af81730786 0x10f419683f70266 0xbd416c83d10096) (w 0x9f40208049078a 0x10613d83dd0522 0x1161ee85c10271 0x5c2bb858b0629)) (q (w 0xb642b2816f0012 0xa340c4807d0122 0x9e4028803508ca 0x9ec14a8045035e) (w 0x7da00bc3dd0082 0x11941fc828d05ea 0x412022c277026e 0xb6417282e10b46))) (q (q (w 0x12613b813707ba 0x18041e882df01e9 0x114a025c3dd02e6 0x4dc1ee804b05d6) (w 0xf426c404b84ee 0x124025403d8a8a 0xf2025c27b002e 0x16741e7403d852a)) (q (w 0x7e407f803d073a 0x9dc09b827d046e 0xa404682be80a3 0x5cc01e8003000e) (w 0x14424983d1073a 0x12c1bc82e905b6 0x6e4207804907ea 0x9f400b8137008a)))) (q (q (q (w 0xf7402085c104f6 0xecc20f8216802f 0x5e14a8041002e 0x40a01ec20b0511) (w 0x1022020c59301ca 0x15fc21382970656 0x202022c30d0916 0x74c0104049861a)) (q (w 0x772025c30d026a 0x91402581810286 0x9ac1b4404b861a 0xacc2f94051860e) (w 0x89421b4053852e 0x156427784d1097a 0xf7401a840e80bb 0x4641ed82d0806b))) (q (q (w 0x15dc1be803500ba 0xe94186850707ba 0x10e404440358a02 0x51400a814d006a) (w 0xacc28081ef067e 0xa8400c85130682 0xe18680030b16 0x1c188831f0a79)) (q (w 0xc4c0254015861a 0x4d42b1401983ba 0xa4416e801900be 0xc342c2830900a6) (w 0xcea00cc003002a 0xd615980530612 0x2416e86430031 0x5401a830d07ba)))))) (q (q (q (q (q (w 0x1a424d40198006 0x4e402583a102c2 0x9f4186803b00be 0x12e0d484628077) (w 0x7fc10081e503a2 0x9f401d81d304da 0xdc25983dd0032 0x5bc0b8857705c6)) (q (w 0x54004803f0086 0x7540b282950006 0x4e200ac30d006a 0x66186855f0ac2) (w 0x9b408384af0095 0xcd427e859f0472 0xf7400c81570b0a 0x5bc0b884b30796))) (q (q (w 0x1c2958037059a 0xc3401a81d50006 0x4cc25d4019802a 0x103412281d7028e) (w 0xc440ed81d903e2 0xc00a80190012 0x56186803503aa 0xc00e82a103dd)) (q (w 0x6609184d48007 0xa1c142814f0b31 0xd624483ac803b 0xcea01bc25f0499) (w 0x9ac1c0403b8152 0xa60038028807f 0x652021c15b0545 0x14e143804b8492)))) (q (q (q (w 0x5341b4405d8226 0xa9c16a829e80bf 0x9c4116845080c7 0x19e2e882870512) (w 0x1a61268031049d 0x246186861f08bd 0x159a04dc30d0b09 0x110a059c44706a2)) (q (w 0x2ca05ac44706a2 0x4e205ac0b503f6 0x6dc1e340b9877e 0x2fe0b48528817b) (w 0x3060d9823f0519 0x2fa069c11f0941 0x5a429340bf82ce 0x396127825102ce))) (q (q (w 0x1312010c30d0041 0x12b41c140e787de 0x140c17682d90b56 0x3e4062834106a6) (w 0x32c07b80d10126 0x9411e83d70056 0x46406981b308d6 0x13c28a8296804b)) (q (w 0x30c05b806500da 0x13e14680f1011e 0x2408480c70035 0x942eb401b809a) (w 0x8dc012813880cb 0x34c08c8065051a 0x16b42c9801a80db 0x6e004802302fa))))) (q (q (q (q (w 0x164c061851500dd 0xa4074810501fe 0x34c036804d0036 0x6e08c8065051a) (w 0x22c0208353073d 0x34c032801b0152 0x32419d401b8232 0x3d41f880cd010e)) (q (w 0x2a40458139009a 0xc840214023800e 0x1422032c0f10676 0x19428180c909f2) (w 0x18b409c406581e2 0xcec021804f09da 0x8c032808f018e 0x8c015828d046e))) (q (q (w 0x464069828d046e 0x942eb801b004a 0x2ac2ad401b84f6 0x80c194800a8047) (w 0x10403e80ff010a 0x33c013806106aa 0xae04680a907ae 0x2c0f083290405)) (q (w 0x3fc084835501d2 0x240148047019e 0x8dc04680230056 0x34c13d813904fa) (w 0x6c0d680250232 0x9400d81ad0b02 0x2c08e84b08017 0xa5a005c58d0c6e)))) (q (q (q (w 0x2a4002401b8a92 0x960ef825c8047 0xd8a014c1a70025 0x159a015c1110a36) (w 0xb4a020c44303f6 0x18c1c44043829e 0x4540168011070a 0x4619983310222)) (q (w 0xd72023c30b0b41 0xd0c271404f814e 0x115c24240618022 0x174a032c38f00c7) (w 0x5426c406d8ba2 0x133a037c095014e 0xbda03ec58d0a22 0x49c026806b0c5e))) (q (q (w 0x1ae0c68250809b 0x17442db82d70891 0x6840ce82670826 0x1b42c7408580a6) (w 0x1b6042805b04d2 0x44c133806b0b1d 0xf9c26284e300da 0x1dc20a81cc80d7)) (q (w 0x9a422684770222 0x164131845108b2 0x8b417782f100b6 0xe8c01485ff0456) (w 0x1ac26f84e30a1a 0xa9c1824029898a 0x174c070847d051e 0x163c216822b06e6))))))))) (q (q (q (q (q (q (q (w 0xd0c133853308b6 0x1b626c835f09c6 0x1de262807d008a 0x178c122852b0579) (w 0x5400182270432 0x131403e806d061a 0x8a426c40858052 0x137c04284b90102)) (q (w 0xa418684e300ee 0x26a014c4cf00fa 0xc34212830b08ce 0x133c091802880ef) (w 0x994309811a8053 0x35402f407d81ae 0x2161c2811106de 0x10a2043c59b09b1))) (q (q (w 0x852045c11101aa 0x9a42e9408d8496 0x14e0898053011f 0x10ca049c61d09bd) (w 0x10c41a383490362 0x132c26483a70826 0x1ac0148093099a 0x29c0434029899e)) (q (w 0x184c142406b812a 0xd0401540878982 0x19a015c3710ab2 0x164313844d01c2) (w 0x2bc31c40678ba2 0x3541d4859b083a 0x1314288802900da 0x8ac03a81ce80db)))) (q (q (q (w 0x93c128814f00eb 0x138c2c782850222 0x13140368267040a 0x18242cd406d8052) (w 0x184c25580d5075e 0x99c14284b900fa 0x1844153832e80fb 0x43c1b4809f05fe)) (q (w 0xab4299842906de 0x37c27184f70a3e 0x8bc03e84d901aa 0x1b42628267050a) (w 0x44203ec0290a22 0x184c127825100ea 0xa140a7807d010e 0x1b426282670b1e))) (q (q (w 0x180401f40298052 0x1c2c483af06ce 0xa4267403f829a 0x102014c4cf0246) (w 0x2f41ee813906a2 0x4e2020c0730ade 0xacc2b5815507be 0x1b6270830d094e)) (q (w 0x1ce11081ab0511 0xaa002c0ad0009 0xc8c19d407581c6 0x1f622380b306a2) (w 0x169c0cd821b0571 0x21e26280290b1e 0x24a054c48f06d5 0xb2a043c4c5010e))))) (q (q (q (q (w 0xbcc14b40ad81d2 0xe4c2bf805106a2 0x15fc14b405181aa 0xa402881128167) (w 0x9440e2808e80a3 0x99c2c7818d02b2 0x1314028808f80b6 0x17d405c83fa80a3)) (q (w 0x9341ab816505ee 0x7141308235024e 0x176402984a103c6 0x25405280990336) (w 0x131408a805d0226 0x23c01481a5092a 0xe4c288805109b2 0x21c2628093098a))) (q (q (w 0x2bc01f800880a3 0xfb2002c0050b36 0x179c00d80ef06f2 0x1406a8111012a) (w 0xa4049814d069a 0x27c30b4005898a 0x740b4818d0316 0x99c2c781a1033a)) (q (w 0x1314102842b07ce 0x1444028800509b2 0x24c014808709ba 0xee414b4005898a) (w 0xa60028280803b 0x29c26c807509b5 0xfe29f84c50c8e 0xcec19e83070bd9)))) (q (q (q (w 0x18a029c50300a3 0x71c201838d02d2 0x28c019c1c90066 0x1762628395013a) (w 0x85406d800f0065 0x72402e81150222 0x1bc007c395098a 0x12613e80488067)) (q (w 0x11b202ec3430115 0x17c2a5834106ee 0x17426c814d010a 0x138c08880d50bb2) (w 0x3e01f800f0066 0xd5429085910675 0x25c26c84a10482 0x13140e48095014e))) (q (q (w 0x30409781388067 0x4ac126825f051a 0x86c1e181910c7a 0x4442fb82150bb2) (w 0x13140e48033022a 0xd541bf405d801e 0x29c04b84d90942 0x18f409c405f812a)) (q (w 0xf0c2cf85c30482 0x45431f8341068a 0x17c02484d90116 0x12e401f800f00ba) (w 0x54c010400f84fa 0xa44056403f876a 0x1761ad82b28093 0x652031c3550b49)))))) (q (q (q (q (q (w 0xdc146406f817e 0x100a01bc19b0316 0xdc037838d03da 0x4fc09e85cf090a) (w 0x43406d821b009e 0xe540e480e70422 0x9f425c80a70232 0x1314007800b09b2)) (q (w 0x173c0b3857480df 0x14c4034824d01b6 0x12a034c13f0392 0xdc03483ef021a) (w 0x464108821b009e 0x72400584d9014e 0x16ba01bc27d0972 0x38c09c85d70a1e))) (q (q (w 0x92c0cc404b8232 0xa5c2c3813b042a 0x35408680a90592 0x1a600584d9014e) (w 0x86c206808301a1 0x4ec10a8213037e 0x15e414b8587004e 0x9e18682cf0592)) (q (w 0x9c2a180490b61 0x47408f84b10942 0x46403481170786 0x2c26c830d014e) (w 0x1bc00780770972 0x1c04d402784fa 0xd8c16282ff0b62 0x136c18684ad06ca)))) (q (q (q (w 0x1bc13e8645000f 0xc3401f4027804e 0xc3403b80b2807f 0x5c1ef856a8093) (w 0x1c08c80d90096 0x151c02e83b70122 0xc3401f804900da 0x1bc007800b04fa)) (q (w 0x13a003c4c5004e 0x136425c80370282 0x149a007c27d0016 0xc0a013c1a3033e) (w 0xde2038403063a 0x852024c02b09d5 0x87c271404b8bf6 0x17bc0b3814f0a52))) (q (q (w 0xe340a086510c52 0xcc242847f006e 0x37c06d810f0b9e 0x12c05380a306be) (w 0x13e13e80070392 0x188409c812f09c5 0x7ac1468451035a 0x17bc096846b0436)) (q (w 0x16412f81670c0a 0x94c2fd84a1092a 0x13c1bd81130a62 0x1c13e804b012e) (w 0x614146404f8392 0x86c09686290336 0x125c08784b502ca 0x15c10a86250bde))))) (q (q (q (q (w 0x38c28283eb0a4a 0x724003839304fa 0x17631184e280af 0x13bc12b82c706c9) (w 0x188405f406989ea 0x11ec0f5803300d2 0x6440c680010bde 0x94c04e80a300b2)) (q (w 0x15c08881130a62 0x142a000c1c9009e 0x137c013c24b004e 0x45402d804b09ba) (w 0x13e06a80df00d6 0xdbc23a85030941 0xdfc0a68341070a 0x155c04a809709b2))) (q (q (w 0x18a027c04f0222 0x87c1cb863b074a 0x12141078375071e 0x173c12581670346) (w 0x139425a86510c52 0x1494282810f0146 0x15e071827d000e 0x45410a805b004d)) (q (w 0x14141f5852500ae 0x1c13e80e301be 0x15e01584da804f 0x13c013855709b2) (w 0x14fc003827d0002 0x9e00384dc8003 0x13e0a0808d0ca1 0x1364053810d004e)))) (q (q (q (w 0x9f4000800b0972 0xef41d38230804f 0x189c032846f072e 0x85410980a10382) (w 0xa0c26f84dd0bf6 0x45c02c805b04fa 0x47c0078027014e 0x12e400584d9000e)) (q (w 0x13a000c27d0002 0x2c26c80a7021a 0x1ac32884ea804f 0xe12027c0d5021e) (w 0x101418183190636 0x59c0a7813103da 0x50432886290bde 0x121423f8037071a))) (q (q (w 0x28c08785cf08aa 0x36c06f80e30392 0xde0e4804b014e 0x6442f781eb00b9) (w 0x5a40b381130c0a 0xcc0e482530a62 0x44413e8007006e 0xce003827d006e)) (q (w 0xef4098821f0761 0x92c0b38487041e 0x13c302845500ca 0x37c035852509d6) (w 0x28c04e80d501c6 0x136402f8056806f 0xf241e2404f814e 0xe241b782ed0556))))))) (q (q (q (q (q (q (w 0x5341a08549070a 0xe1202ec08106fe 0xa6419e8341095a 0x17402481410736) (w 0x44c02c8065009e 0x28c04e809504fa 0xdc00380a709b2 0xde1f3800704fa)) (q (w 0xf241e181b907ed 0x9f4040841d057a 0x12606a81150c8a 0x5c0f4804d0271) (w 0xd041a2812b0466 0x10a41e1863f00c2 0x191408a805509b2 0xcc01b804901aa))) (q (q (w 0xcc01b81110002 0x5e13e84b90002 0x9c26e400f801e 0x5c003827d0972) (w 0xa3412f80e4804f 0x84c032821b077a 0x13742fd81b90142 0x16c02c827d0786)) (q (w 0x13640538119022e 0x9c13e84b90016 0x5c0008007001e 0x1e03c82128003) (w 0x852000c0010989 0xb40a0805b000e 0xf82003c111022a 0x18a4018817508aa)))) (q (q (q (w 0x274051810f0ca2 0x5e187803a801f 0x1102005c00b09b1 0xbfc1cc8405074a) (w 0x25419e833b0532 0x41404027842a 0xeec20d402d840a 0xce1ac85ba8063)) (q (w 0x60a00bc355002d 0x14342ff821d04e2 0xd201bc631034e 0xa425b40358902) (w 0x133a014c02d0002 0x401480050002 0x14000858c800b 0x2002c2470003))) (q (q (w 0x5b4000402984f6 0xee12e8000805b 0x2024c27f0001 0x96c000404d84b2) (w 0x1560758000809f 0xba02ec0ed0001 0x135c000402f800a 0x1860ed800080bf)) (q (w 0x2031c00502d5 0x140074001804a 0x9600281e6801f 0x1002002c005000d) (w 0x3408840078602 0x3c089400d8226 0xa42674065822a 0x4038853880d3))))) (q (q (q (q (w 0x1cc08581650322 0x17fc28681eb04be 0x1a40d3801300b6 0x117401740018972) (w 0x1174031401382ee 0x14e4143402f82f2 0x600084de80c7 0x1ae0e1821d041d)) (q (w 0x64c02186270c91 0xea021c1410ca2 0x70c0218165030a 0x13a410a81bf0396) (w 0x29c1c984d30282 0x6425c800b0246 0xe2000c0290002 0x1814109400b8486))) (q (q (w 0xe1c035852f0ba6 0x50400cc059099e 0xe627180650052 0xeaa01ac2af0069) (w 0x104c112843f0296 0xe427984d30272 0xe4c000805f07ce 0xd421a40398052)) (q (w 0xd6112843f0866 0x9a01cc0390971 0x86c05384d906a2 0x9e0a0820f042a) (w 0xaa414d815109d1 0x50427d83970762 0xc8c14c85a88087 0x13641a8833b067a)))) (q (q (q (w 0x1be0a08095014e 0x133c11085d300c5 0x16402d8029089a 0x9c0e181cb00ca) (w 0x13740a0806f0426 0xe4c0008039094e 0xa42c640018972 0x16fa000c0010073)) (q (w 0x41c98125026e 0x4c07940638052 0x69c2ff850d0442 0xcc17984228027) (w 0xff4021403386b2 0x115c12f84790912 0x9c0df81cb0076 0x5941e681d507aa))) (q (q (w 0x16402d83930a16 0x12a013c42b00ca 0x174c31386050396 0x78c01384cf01c2) (w 0xa403183e70002 0x626e806500b2 0x194000801909c5 0x12e426e81410052)) (q (w 0x104c01a40018072 0xcc02781d4804f 0x133c250806709c6 0x27404b800d00ca) (w 0x138a019c0d50222 0x128409c80670016 0x27426c8033099e 0x44400680a7012e)))))) (q (q (q (q (q (w 0x406a84dd00ca 0x12e41c9805f0052 0x1cc137802e8067 0x13c42ff80370216) (w 0x1cc29c402f89a6 0x137c03585ff034e 0x1640178141099e 0x4440068113013a)) (q (w 0xcc014800101aa 0x87429c40018972 0x14342ff8073007a 0x27426784df0176) (w 0x14ba006c05b0222 0x133c2718019031e 0xbe01e81968033 0x137a019c5b909b1))) (q (q (w 0xd608a802f034e 0x120c070838d082d 0xd4034403b81ba 0x66c05a807c806b) (w 0xf608a8095005e 0x15410d85510961 0x10e2b482550886 0xa4267803d0065)) (q (w 0x6641068406807b 0x152c1c5816505fe 0x12a2025c57f0c02 0x14c1a0844f0a9a) (w 0x12e04a804b00a2 0x684013803b09dd 0x44c01780d50096 0xe5408a80970146)))) (q (q (q (w 0x1a401e803307ce 0x1012013c0350002 0x4c313820700f6 0x88410e84450262) (w 0xdc28685ff07b2 0x133c1ca84df001a 0x10c2b684da801b 0x133c020835105da)) (q (w 0x41d985970052 0xd0400840138786 0x104400384da8023 0xe2c00885670086) (w 0x4c26c81f5014e 0x9c014800d099e 0xa400c40018002 0x12425c80270002))) (q (q (w 0x18405840018072 0x1e001830d002a 0x12e2006c50d09bd 0x133c00684a10446) (w 0x12fc10b4011893e 0x4003830d0022 0x3600684ce8023 0xedc2a34013893e)) (q (w 0x14d421082930272 0xcc200cc30d00be 0xd2c009801905fe 0x128c26c8011045e) (w 0x1652003c001000e 0xc4010807f0772 0x137404b80048023 0x4e00084a10972))))) (q (q (q (q (w 0x166c00d804f0c01 0x127c0094019829a 0x151a003c049000e 0xf9409c82910776) (w 0x4e18684e7005a 0x137200dc00f0055 0x1a013c001000a 0x400240078052)) (q (w 0x11b416d848e800b 0x1c1aa801f008a 0x44000830d008e 0x41868049008e) (w 0x361c3800c8023 0x7e212804d08e1 0x7c2bf803f052d 0x440068001061a))) (q (q (w 0x17400440118092 0x1c246814d002e 0x4401340178002 0x12e400b84d9014e) (w 0xe1c31540178092 0x5c26f84cf034e 0x2ac1a78018802f 0x8c02e80090af6)) (q (w 0x660038001029a 0x7e26c80a7004d 0x12e400880170032 0xb3403f40118092) (w 0x1842e182970012 0x1c1aa85710006 0x82004c001061a 0x4c01881d5003a)))) (q (q (q (w 0xc34044840b0012 0x15a004c0110002 0x12e426e8027001e 0x3c00f84b8801f) (w 0x2600680090022 0x13cc277801b0009 0x260248008800b 0x1372006c00100d9)) (q (w 0x5ec09c400f80ca 0xd3411d800f0786 0x400383550016 0x7c0088009001a) (w 0x12e40088009001a 0xedc2aa8244800f 0x10842068139037e 0xc04a8157066e))) (q (q (w 0x4186805f002a 0x138c1a185588007 0x4400184d909b6 0xe25c80070012) (w 0x13740a0802508d1 0xa1404e819d0342 0x1411280270a5e 0x133c25c801f0002)) (w 0x12400380030022 0x290b1a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568132 : (runProg 5 (evenMask 217) (s2568132,get4 s2568132 0) p2568132).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h39 h48 h55 h59 h61 h62 h79 h95 h97 h103 h112 h117 h125 h126
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u64 := (R u63 (R u62 (R u48 Z3267 48) 62) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3969 u39 39) u79 79) u103 103)
  have u17 := (R (R Z3993 u39 39) u103 103)
  have u81 := (R (R Z3994 u39 39) u103 103)
  have u33 := (R (R Z4079 u39 39) u103 103)
  have u50 := (R (R Z4106 u39 39) u103 103)
  have u114 := (R (R Z4107 u39 39) u103 103)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have u191 := (R (R u63 (R (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) u61 61) 63) u64 64)
  have u205 := (R u191 Z3880 191)
  have u206 := (R u205 Z3881 205)
  have u208 := (R u191 Z3882 191)
  have u210 := (R u191 Z3883 191)
  have u212 := (R u191 Z3884 191)
  have u214 := (R u191 Z3885 191)
  have u207 := (R u208 Z3331 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u143 := (R Z3465 u213 213)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u171 := (R Z3719 u209 209)
  have u173 := (R Z3735 u207 207)
  have u176 := (R Z3758 u206 206)
  have u179 := (R Z3787 u209 209)
  have u184 := (R Z3826 u206 206)
  have u185 := (R Z3835 u207 207)
  have u188 := (R Z3858 u206 206)
  have u190 := (R Z3873 u206 206)
  have good : Claims4 f s2568132 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1334 82),(R (R (R Z2933 u59 59) u61 61) u185 185),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z446 65),(R u95 (R (R Z1600 u79 79) u87 87) 95),Z3756,(R u65 Z446 65)⟩,⟨Z719,Z2076,Z719,Z719⟩,⟨(R u82 Z1109 82),(R (R Z2381 u112 112) u126 126),(R u82 Z1109 82),(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1399,Z3001,(R u65 Z130 65)⟩,⟨Z528,Z1792,(R (R Z3928 u39 39) u103 103),Z528⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z2148 98),(R u48 (R u15 Z786 15) 48),(R u48 (R u15 Z786 15) 48)⟩,⟨(R u23 Z1187 23),(R (R Z2642 u119 119) u123 123),(R u23 Z1187 23),(R u23 Z1187 23)⟩⟩,⟨⟨(R u65 Z238 65),Z1439,(R Z3121 u123 123),(R u65 Z238 65)⟩,⟨Z601,(R u98 Z1841 98),Z4048,Z601⟩,⟨(R u23 Z935 23),Z2223,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1236,Z2692,Z1236,Z1236⟩⟩,⟨⟨Z391,Z1501,Z3495,Z391⟩,⟨(R u15 Z633 15),(R u98 Z1942 98),(R (R Z4111 u39 39) u103 103),(R u15 Z633 15)⟩,⟨(R u82 Z1012 82),(R (R (R Z2297 u47 47) u61 61) u173 173),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R Z1287 u81 81),(R u117 Z2789 117),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1344,(R (R Z2959 u123 123) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z452 65),(R (R (R Z1631 u31 31) u64 64) u160 160),Z3800,(R u65 Z452 65)⟩,⟨Z723,Z2093,Z723,Z723⟩,⟨Z1126,(R (R (R u48 (R Z2460 u47 47) 48) u64 64) u176 176),Z1126,Z1126⟩⟩,⟨⟨Z187,Z1404,(R (R Z3017 u114 114) u126 126),Z187⟩,⟨Z542,(R u34 Z1802 34),Z3938,Z542⟩,⟨Z815,(R u98 Z2157 98),Z815,Z815⟩,⟨(R u23 Z1192 23),Z2655,(R u23 Z1192 23),(R u23 Z1192 23)⟩⟩,⟨⟨Z281,Z1455,(R (R (R u62 (R Z3199 u61 61) 62) u64 64) u190 190),Z281⟩,⟨Z611,(R u117 Z1886 117),Z4059,Z611⟩,⟨(R (R Z969 u81 81) u87 87),(R u48 Z2240 48),(R (R Z969 u81 81) u87 87),(R (R Z969 u81 81) u87 87)⟩,⟨Z1248,(R u117 Z2732 117),Z1248,Z1248⟩⟩,⟨⟨Z402,(R u62 Z1507 62),Z3553,Z402⟩,⟨Z653,(R u98 Z1949 98),Z4122,Z653⟩,⟨(R u23 Z1037 23),(R (R Z2325 u111 111) u125 125),(R u23 Z1037 23),(R u23 Z1037 23)⟩,⟨(R u18 Z1297 18),Z2878,(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1364 u31 31) u59 59) u155 155),Z2965,(R u1 Z101 1)⟩,⟨(R Z509 u66 66),(R u98 Z1735 98),Z3902,(R Z509 u66 66)⟩,⟨(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),Z2106,(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z747 15) u31 31) u47 47) u143 143)⟩,⟨(R u23 Z1141 23),(R u117 Z2525 117),(R u23 Z1141 23),(R u23 Z1141 23)⟩⟩,⟨⟨(R u1 Z211 1),Z1420,(R (R (R Z3092 u59 59) u64 64) u188 188),(R u1 Z211 1)⟩,⟨(R Z559 u79 79),(R u98 Z1826 98),(R (R Z3949 u39 39) u103 103),(R Z559 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z2193 u47 47) u59 59) u171 171),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,(R Z2673 u50 50),Z1224,Z1224⟩⟩,⟨⟨Z293,(R (R (R Z1471 u31 31) u61 61) u157 157),Z3321,Z293⟩,⟨Z616,(R (R Z1900 u97 97) u103 103),Z4069,Z616⟩,⟨(R u18 Z985 18),Z2257,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1260 u17 17),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z406,(R u62 Z1515 62),Z3613,Z406⟩,⟨(R Z667 u79 79),(R u48 Z2028 48),Z4154,(R Z667 u79 79)⟩,⟨(R u117 Z1069 117),(R u62 (R u48 Z2332 48) 62),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u82 Z1319 82),(R (R (R Z2884 u55 55) u64 64) u184 184),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1381,(R u62 Z2977 62),(R u65 Z126 65)⟩,⟨(R u15 Z519 15),Z1746,Z3912,(R u15 Z519 15)⟩,⟨Z777,(R u34 Z2119 34),Z777,Z777⟩,⟨(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151),(R (R (R Z2619 u55 55) u59 59) u179 179),(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1155 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z231 65),Z1433,Z3111,(R u65 Z231 65)⟩,⟨Z595,(R u98 Z1836 98),(R (R Z4038 u39 39) u103 103),Z595⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2217 u111 111) u123 123),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1228,Z2681,Z1228,Z1228⟩⟩,⟨⟨(R u23 (R u15 Z314 15) 23),(R u95 Z1485 95),Z3328,(R u23 (R u15 Z314 15) 23)⟩,⟨(R u15 Z622 15),(R u98 Z1932 98),(R (R Z4103 u39 39) u103 103),(R u15 Z622 15)⟩,⟨(R u82 Z1007 82),Z2269,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1277,(R u62 Z2768 62),Z1277,Z1277⟩⟩,⟨⟨(R u1 Z423 1),Z1540,Z3651,(R u1 Z423 1)⟩,⟨Z714,(R (R Z2059 u103 103) u112 112),Z714,Z714⟩,⟨(R u18 Z1083 18),Z2364,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨(R u82 Z1328 82),(R (R Z2909 u119 119) u128 128),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1337,(R (R (R Z2934 u59 59) u61 61) u185 185),(R u65 Z24 65)⟩,⟨(R u65 Z447 65),Z1606,Z3773,(R u65 Z447 65)⟩,⟨Z720,(R Z2086 u33 33),Z720,Z720⟩,⟨(R u82 Z1115 82),(R (R (R u48 (R Z2456 u47 47) 48) u64 64) u176 176),(R u82 Z1115 82),(R u82 Z1115 82)⟩⟩,⟨⟨Z172,Z1400,Z3007,Z172⟩,⟨(R u15 Z529 15),(R (R Z1794 u97 97) u103 103),Z3929,(R u15 Z529 15)⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z2151 98),(R u48 (R u15 Z787 15) 48),(R u48 (R u15 Z787 15) 48)⟩,⟨(R u23 Z1189 23),(R (R Z2646 u119 119) u123 123),(R u23 Z1189 23),(R u23 Z1189 23)⟩⟩,⟨⟨(R u65 Z239 65),Z1440,(R (R Z3122 u123 123) u128 128),(R u65 Z239 65)⟩,⟨Z605,Z1850,Z4050,Z605⟩,⟨Z952,(R u48 Z2229 48),Z952,Z952⟩,⟨Z1239,(R Z2696 u114 114),Z1239,Z1239⟩⟩,⟨⟨Z398,Z1502,Z3496,Z398⟩,⟨(R u15 Z634 15),(R u98 Z1943 98),(R (R Z4112 u39 39) u103 103),(R u15 Z634 15)⟩,⟨Z1021,(R (R (R Z2299 u47 47) u61 61) u173 173),Z1021,Z1021⟩,⟨Z1288,Z2795,Z1288,Z1288⟩⟩⟩,⟨⟨⟨Z88,Z1349,(R (R Z2960 u123 123) u125 125),Z88⟩,⟨Z486,(R u95 Z1637 95),Z3813,Z486⟩,⟨(R u15 Z725 15),Z2096,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u23 Z1130 23),Z2488,(R u23 Z1130 23),(R u23 Z1130 23)⟩⟩,⟨⟨(R Z190 u66 66),Z1407,Z3071,(R Z190 u66 66)⟩,⟨Z547,(R u34 Z1810 34),Z3944,Z547⟩,⟨Z817,(R u98 Z2160 98),Z817,Z817⟩,⟨Z1200,Z2656,Z1200,Z1200⟩⟩,⟨⟨Z282,Z1464,(R (R (R u62 (R Z3200 u61 61) 62) u64 64) u190 190),Z282⟩,⟨Z612,Z1887,Z4061,Z612⟩,⟨Z970,(R u48 Z2242 48),Z970,Z970⟩,⟨Z1251,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1251,Z1251⟩⟩,⟨⟨Z403,(R u62 Z1509 62),Z3559,Z403⟩,⟨Z654,Z1955,Z4127,Z654⟩,⟨(R (R Z1048 u17 17) u53 53),(R (R Z2326 u111 111) u125 125),(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R u18 Z1299 18),(R (R (R Z2880 u55 55) u64 64) u184 184),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z1366 u31 31) u59 59) u155 155),(R u62 Z2966 62),(R u1 Z102 1)⟩,⟨(R Z510 u66 66),(R u98 Z1736 98),Z3903,(R Z510 u66 66)⟩,⟨(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R Z2112 u97 97),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z748 15) u31 31) u47 47) u143 143)⟩,⟨(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1151 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u1 Z212 1),Z1429,(R (R (R Z3093 u59 59) u64 64) u188 188),(R u1 Z212 1)⟩,⟨(R Z564 u79 79),(R u98 Z1827 98),Z3951,(R Z564 u79 79)⟩,⟨(R u82 Z906 82),(R (R (R Z2195 u47 47) u59 59) u171 171),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1225,Z2678,Z1225,Z1225⟩⟩,⟨⟨(R Z296 u66 66),(R (R (R Z1473 u31 31) u61 61) u157 157),Z3324,(R Z296 u66 66)⟩,⟨Z617,(R u34 Z1906 34),Z4073,Z617⟩,⟨(R u82 Z997 82),Z2258,(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1265,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1265,Z1265⟩⟩,⟨⟨(R u1 Z417 1),(R u62 Z1516 62),Z3632,(R u1 Z417 1)⟩,⟨(R Z668 u79 79),(R u48 Z2031 48),Z4156,(R Z668 u79 79)⟩,⟨(R (R Z1070 u81 81) u87 87),(R u62 (R u48 Z2341 48) 62),(R (R Z1070 u81 81) u87 87),(R (R Z1070 u81 81) u87 87)⟩,⟨(R u82 Z1322 82),Z2898,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1394,(R u62 Z2978 62),(R u65 Z127 65)⟩,⟨Z522,(R (R Z1768 u33 33) u39 39),Z3914,Z522⟩,⟨(R u15 Z780 15),(R u34 Z2122 34),(R u15 Z780 15),(R u15 Z780 15)⟩,⟨Z1182,(R (R (R Z2620 u55 55) u59 59) u179 179),Z1182,Z1182⟩⟩,⟨⟨(R u65 Z232 65),Z1436,(R (R Z3118 u123 123) u128 128),(R u65 Z232 65)⟩,⟨Z597,(R u98 Z1837 98),Z4039,Z597⟩,⟨Z917,(R (R Z2219 u111 111) u123 123),Z917,Z917⟩,⟨(R Z1229 u87 87),Z2682,(R Z1229 u87 87),(R Z1229 u87 87)⟩⟩,⟨⟨(R u23 (R u15 Z317 15) 23),(R u95 Z1487 95),Z3488,(R u23 (R u15 Z317 15) 23)⟩,⟨(R u15 Z630 15),(R u98 Z1936 98),(R (R Z4104 u39 39) u103 103),(R u15 Z630 15)⟩,⟨(R u82 Z1008 82),(R Z2270 u112 112),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1280,(R (R Z2776 u50 50) u53 53),Z1280,Z1280⟩⟩,⟨⟨(R u1 Z424 1),(R u127 (R u95 Z1583 95) 127),Z3665,(R u1 Z424 1)⟩,⟨Z715,(R (R Z2061 u103 103) u112 112),Z715,Z715⟩,⟨(R u18 Z1087 18),(R (R Z2376 u112 112) u126 126),(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨(R u82 Z1329 82),(R (R Z2910 u119 119) u128 128),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1341,(R (R (R Z2935 u59 59) u61 61) u185 185),(R u65 Z25 65)⟩,⟨(R u65 Z449 65),(R (R (R Z1629 u31 31) u64 64) u160 160),Z3774,(R u65 Z449 65)⟩,⟨Z721,(R Z2089 u33 33),Z721,Z721⟩,⟨(R u82 Z1120 82),(R (R (R u48 (R Z2458 u47 47) 48) u64 64) u176 176),(R u82 Z1120 82),(R u82 Z1120 82)⟩⟩,⟨⟨Z184,Z1401,(R (R Z3012 u114 114) u126 126),Z184⟩,⟨(R u15 Z530 15),(R (R Z1795 u97 97) u103 103),Z3930,(R u15 Z530 15)⟩,⟨(R u48 Z796 48),(R u98 Z2152 98),(R u48 Z796 48),(R u48 Z796 48)⟩,⟨(R u23 Z1190 23),Z2647,(R u23 Z1190 23),(R u23 Z1190 23)⟩⟩,⟨⟨Z244,Z1441,(R u62 Z3195 62),Z244⟩,⟨Z606,Z1852,(R (R Z4053 u39 39) u103 103),Z606⟩,⟨Z963,(R u48 Z2230 48),Z963,Z963⟩,⟨Z1242,(R Z2697 u114 114),Z1242,Z1242⟩⟩,⟨⟨Z400,Z1503,Z3517,Z400⟩,⟨Z651,(R u98 Z1944 98),Z4114,Z651⟩,⟨Z1023,(R (R (R Z2300 u47 47) u61 61) u173 173),Z1023,Z1023⟩,⟨(R u18 Z1290 18),(R (R Z2805 u114 114) u126 126),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1355,(R (R Z2961 u123 123) u125 125),(R u1 Z99 1)⟩,⟨Z497,(R Z1658 u128 128),Z3854,Z497⟩,⟨(R u15 Z726 15),Z2102,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u23 Z1132 23),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R u23 Z1132 23),(R u23 Z1132 23)⟩⟩,⟨⟨(R u1 Z205 1),Z1412,Z3087,(R u1 Z205 1)⟩,⟨Z554,(R u34 Z1811 34),Z3945,Z554⟩,⟨Z820,(R u98 Z2161 98),Z820,Z820⟩,⟨Z1222,(R Z2670 u50 50),Z1222,Z1222⟩⟩,⟨⟨Z287,(R (R (R Z1469 u31 31) u61 61) u157 157),Z3317,Z287⟩,⟨Z613,(R u117 Z1888 117),Z4063,Z613⟩,⟨(R u18 Z972 18),Z2252,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1254,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1254,Z1254⟩⟩,⟨⟨Z404,(R u62 Z1510 62),Z3560,Z404⟩,⟨Z664,Z2011,Z4129,Z664⟩,⟨(R u117 Z1058 117),(R (R Z2328 u111 111) u125 125),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u18 Z1303 18),(R (R (R Z2881 u55 55) u64 64) u184 184),(R u18 Z1303 18),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z1367 u31 31) u59 59) u155 155),Z2968,(R u65 Z117 65)⟩,⟨Z512,(R u98 Z1739 98),(R (R Z3906 u39 39) u103 103),Z512⟩,⟨(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R Z2114 u97 97),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z749 15) u31 31) u47 47) u143 143)⟩,⟨(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151),Z2594,(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1153 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z225 65),Z1430,(R (R (R Z3094 u59 59) u64 64) u188 188),(R u65 Z225 65)⟩,⟨Z593,(R u98 Z1828 98),Z3959,Z593⟩,⟨(R u82 Z907 82),Z2198,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1226,Z2679,Z1226,Z1226⟩⟩,⟨⟨Z300,(R u95 Z1475 95),Z3325,Z300⟩,⟨Z618,(R u34 Z1916 34),Z4075,Z618⟩,⟨(R u82 Z998 82),Z2259,(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z1268,Z2753,Z1268,Z1268⟩⟩,⟨⟨(R u1 Z420 1),Z1529,Z3639,(R u1 Z420 1)⟩,⟨(R Z670 u79 79),Z2053,Z4163,(R Z670 u79 79)⟩,⟨(R u18 Z1077 18),(R u62 (R u48 Z2343 48) 62),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨(R u82 Z1323 82),(R (R Z2906 u119 119) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1395,Z2994,(R u65 Z128 65)⟩,⟨(R u15 Z524 15),Z1780,Z3923,(R u15 Z524 15)⟩,⟨(R u48 (R u15 Z781 15) 48),(R u34 Z2125 34),(R u48 (R u15 Z781 15) 48),(R u48 (R u15 Z781 15) 48)⟩,⟨(R u23 Z1184 23),Z2623,(R u23 Z1184 23),(R u23 Z1184 23)⟩⟩,⟨⟨(R u65 Z233 65),Z1437,(R (R Z3119 u123 123) u128 128),(R u65 Z233 65)⟩,⟨Z599,(R u98 Z1839 98),Z4040,Z599⟩,⟨(R u23 Z922 23),(R (R Z2221 u111 111) u123 123),(R u23 Z922 23),(R u23 Z922 23)⟩,⟨(R Z1231 u87 87),Z2690,(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R Z1498 u125 125),Z3491,(R (R (R Z350 u79 79) u87 87) u103 103)⟩,⟨(R u15 Z631 15),(R u98 Z1937 98),(R (R Z4108 u39 39) u103 103),(R u15 Z631 15)⟩,⟨(R u82 Z1009 82),(R Z2275 u112 112),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R Z1282 u81 81),(R u117 Z2782 117),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u65 Z437 65),(R u127 (R u95 Z1586 95) 127),Z3697,(R u65 Z437 65)⟩,⟨Z716,(R (R Z2062 u103 103) u112 112),Z716,Z716⟩,⟨(R u18 Z1094 18),(R (R Z2378 u112 112) u126 126),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R u82 Z1331 82),Z2912,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1343,(R (R (R Z2938 u59 59) u61 61) u185 185),(R u65 Z28 65)⟩,⟨(R u65 Z450 65),(R (R (R Z1630 u31 31) u64 64) u160 160),Z3793,(R u65 Z450 65)⟩,⟨Z722,Z2091,Z722,Z722⟩,⟨(R u82 Z1121 82),(R (R (R u48 (R Z2459 u47 47) 48) u64 64) u176 176),(R u82 Z1121 82),(R u82 Z1121 82)⟩⟩,⟨⟨Z185,Z1403,(R (R Z3016 u114 114) u126 126),Z185⟩,⟨(R u15 Z531 15),(R u34 Z1800 34),Z3934,(R u15 Z531 15)⟩,⟨Z814,(R u98 Z2154 98),Z814,Z814⟩,⟨(R u23 Z1191 23),Z2652,(R u23 Z1191 23),(R u23 Z1191 23)⟩⟩,⟨⟨Z275,Z1447,(R (R (R u62 (R Z3198 u61 61) 62) u64 64) u190 190),Z275⟩,⟨Z607,(R (R (R Z1875 u33 33) u39 39) u53 53),Z4055,Z607⟩,⟨(R (R Z964 u81 81) u87 87),(R u48 Z2235 48),(R (R Z964 u81 81) u87 87),(R (R Z964 u81 81) u87 87)⟩,⟨Z1247,(R Z2699 u114 114),Z1247,Z1247⟩⟩,⟨⟨Z401,(R u62 Z1504 62),Z3524,Z401⟩,⟨Z652,(R u98 Z1948 98),Z4120,Z652⟩,⟨(R u23 Z1025 23),(R (R Z2323 u111 111) u125 125),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u18 Z1293 18),Z2859,(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1363 u31 31) u59 59) u155 155),(R (R Z2964 u123 123) u125 125),(R u1 Z100 1)⟩,⟨Z498,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3866,Z498⟩,⟨(R u15 Z735 15),Z2103,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u23 Z1135 23),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R u23 Z1135 23),(R u23 Z1135 23)⟩⟩,⟨⟨(R u1 Z206 1),Z1413,Z3091,(R u1 Z206 1)⟩,⟨Z558,(R u34 Z1813 34),Z3946,Z558⟩,⟨(R u18 Z890 18),(R (R (R Z2191 u47 47) u59 59) u171 171),(R u18 Z890 18),(R u18 Z890 18)⟩,⟨Z1223,(R Z2671 u50 50),Z1223,Z1223⟩⟩,⟨⟨Z288,(R (R (R Z1470 u31 31) u61 61) u157 157),Z3318,Z288⟩,⟨Z614,(R u117 Z1898 117),(R (R Z4067 u39 39) u103 103),Z614⟩,⟨(R u18 Z981 18),Z2253,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R Z1259 u17 17),(R (R u117 Z2749 117) u119 119),(R Z1259 u17 17),(R Z1259 u17 17)⟩⟩,⟨⟨Z405,(R u62 Z1513 62),Z3586,Z405⟩,⟨(R Z665 u79 79),(R u48 Z2025 48),Z4131,(R Z665 u79 79)⟩,⟨(R u117 Z1059 117),Z2329,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u82 Z1316 82),(R (R (R Z2883 u55 55) u64 64) u184 184),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1372 95),(R u62 Z2972 62),(R u65 Z125 65)⟩,⟨(R u15 Z518 15),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3908,(R u15 Z518 15)⟩,⟨(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R Z2115 u97 97),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143),(R (R (R (R u15 Z750 15) u31 31) u47 47) u143 143)⟩,⟨(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151),(R (R (R Z2616 u55 55) u59 59) u179 179),(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151),(R (R (R (R u23 Z1154 23) u31 31) u55 55) u151 151)⟩⟩,⟨⟨(R u65 Z226 65),Z1432,(R (R (R Z3096 u59 59) u64 64) u188 188),(R u65 Z226 65)⟩,⟨Z594,(R u98 Z1829 98),Z4035,Z594⟩,⟨(R u82 Z910 82),Z2211,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1227,Z2680,Z1227,Z1227⟩⟩,⟨⟨(R u23 (R u15 Z308 15) 23),(R u95 Z1484 95),Z3327,(R u23 (R u15 Z308 15) 23)⟩,⟨(R u15 Z621 15),(R u34 Z1922 34),Z4077,(R u15 Z621 15)⟩,⟨(R u82 Z1000 82),Z2265,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1271,(R u62 Z2767 62),Z1271,Z1271⟩⟩,⟨⟨(R u1 Z421 1),Z1538,Z3641,(R u1 Z421 1)⟩,⟨Z703,Z2056,Z703,Z703⟩,⟨(R u18 Z1081 18),Z2362,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨(R u82 Z1325 82),(R (R Z2907 u119 119) u128 128),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1398,Z2995,(R u65 Z129 65)⟩,⟨(R u15 Z525 15),Z1781,Z3925,(R u15 Z525 15)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z2145 98),(R u48 (R u15 Z784 15) 48),(R u48 (R u15 Z784 15) 48)⟩,⟨(R u23 Z1186 23),(R (R Z2641 u119 119) u123 123),(R u23 Z1186 23),(R u23 Z1186 23)⟩⟩,⟨⟨(R u65 Z237 65),Z1438,(R (R Z3120 u123 123) u128 128),(R u65 Z237 65)⟩,⟨Z600,(R u98 Z1840 98),Z4046,Z600⟩,⟨(R u23 Z934 23),(R (R Z2222 u111 111) u123 123),(R u23 Z934 23),(R u23 Z934 23)⟩,⟨Z1235,Z2691,Z1235,Z1235⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),Z1500,Z3493,(R (R (R Z351 u79 79) u87 87) u103 103)⟩,⟨(R u15 Z632 15),(R u98 Z1938 98),(R (R Z4110 u39 39) u103 103),(R u15 Z632 15)⟩,⟨(R u82 Z1011 82),Z2276,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R Z1285 u81 81),(R u117 Z2783 117),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u65 Z443 65),(R u127 (R u95 Z1592 95) 127),Z3706,(R u65 Z443 65)⟩,⟨Z718,Z2064,Z718,Z718⟩,⟨(R u82 Z1103 82),(R (R Z2379 u112 112) u126 126),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u82 Z1332 82),Z2921,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568132 ok2568132)
