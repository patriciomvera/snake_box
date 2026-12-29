import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2577967 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 14564335817) (lf 8658034753) (lf 14362001475)) (node (lf 14429642887) (lf 14832836821) (lf 3391835) (lf 16643981414)) (node (lf 12550774955) (lf 139103322218709) (lf 133050571571216) (lf 12550774955)) (node (lf 136902151184565) (lf 13577380161132188991536) (lf 16643981347) (lf 136902151184565))) (node (node (lf 13355835527) (lf 14832738507) (lf 3490065) (lf 2064451)) (node (lf 1843357) (lf 53332287348809) (lf 3244397) (lf 1843357)) (node (lf 106114751733905) (lf 6376087631) (lf 10201374744) (lf 106114751733905)) (node (lf 12550815914) (lf 134156727894194) (lf 917550) (lf 12550815914))) (node (node (lf 10035389090457605750792) (lf 53331750363153) (lf 3408183) (lf 14362132566)) (node (lf 417827) (lf 136903762043033) (lf 3449251) (lf 417827)) (node (lf 6863008549520194945170) (lf 893029) (lf 14631010394) (lf 6863008549520194945170)) (node (lf 12953518256) (lf 2039929) (lf 133053121708086) (lf 12953518256))) (node (node (lf 47832447000599) (lf 133605361377491) (lf 3227973) (lf 15033303136)) (node (lf 1368103) (lf 120960977617098) (lf 10470162448) (lf 1368103)) (node (lf 101167352135830) (lf 1941731) (lf 1597475) (lf 101167352135830)) (node (lf 1745097) (lf 8255135803) (lf 16912957498) (lf 1745097)))) (node (node (node (lf 1597575) (lf 1663051) (lf 3162371) (lf 15033172035)) (node (lf 48932092846089) (lf 48934106488855) (lf 3473761) (lf 2064496)) (node (lf 15906250925) (lf 139103322218653) (lf 10200834072) (lf 15906250925)) (node (lf 7084382990303170461848) (lf 67627817787491) (lf 12214255662) (lf 7084382990303170461848))) (node (node (lf 1122313) (lf 12322848423588720623686) (lf 3195173) (lf 15033172046)) (node (lf 1581201) (lf 66526963769429) (lf 3457393) (lf 1581201)) (node (lf 1466419) (lf 12987084341976450695256) (lf 133051108442136) (lf 1466419)) (node (lf 12550815914) (lf 66528306159701) (lf 102266795671606) (lf 12550815914))) (node (node (lf 5570224147) (lf 114912656949392) (lf 3522871) (lf 16913186902)) (node (lf 1466531) (lf 136904298930329) (lf 3187075) (lf 1466531)) (node (lf 12148170901) (lf 1941733) (lf 1278064) (lf 12148170901)) (node (lf 680003) (lf 13872528070710125199416) (lf 12482797626) (lf 680003))) (node (node (lf 100615582834835) (lf 8043744303020015894674) (lf 3342667) (lf 835685)) (node (lf 92370185240710) (lf 14698561738) (lf 100065222246416) (lf 92370185240710)) (node (lf 35737953558553) (lf 15906660523) (lf 14362001443) (lf 35737953558553)) (node (lf 1876181) (lf 16980541660) (lf 117660629778496) (lf 1876181)))) (node (node (node (lf 1335443) (lf 14698504331) (lf 3326211) (lf 835651)) (node (lf 14564139161) (lf 12617996332616565440534) (lf 3162467) (lf 14564139161)) (node (lf 11142112670088899641358) (lf 8265136760400524181660) (lf 102264782405656) (lf 11142112670088899641358)) (node (lf 9150449853405299277976) (lf 13651140117479000129618) (lf 1597486) (lf 9150449853405299277976))) (node (node (lf 111062084075659) (lf 1712209) (lf 3162411) (lf 917582)) (node (lf 12953297049) (lf 66526963769369) (lf 3391859) (lf 12953297049)) (node (lf 102816619602099) (lf 15101272273) (lf 1277998) (lf 102816619602099)) (node (lf 4362592303) (lf 136905641320661) (lf 12214452278) (lf 4362592303))) (node (node (lf 14161436819) (lf 50033618231379) (lf 3350935) (lf 14630568026)) (node (lf 1482915) (lf 9150593986187708924056) (lf 3359103) (lf 1482915)) (node (lf 1499191) (lf 1612345848116297766) (lf 376867) (lf 1499191)) (node (lf 1728707) (lf 136904835801273) (lf 119859250413626) (lf 1728707))) (node (node (lf 14429659287) (lf 7852433491) (lf 3490127) (lf 16241279077)) (node (lf 15637749927) (lf 123709890978005) (lf 13087408144) (lf 15637749927)) (node (lf 1405189058262908952) (lf 15235375275) (lf 15033172003) (lf 1405189058262908952)) (node (lf 118210990497927) (lf 1056863) (lf 15369502784) (lf 118210990497927)))) (node (node (node (lf 2617434119) (lf 6241787981) (lf 3514795) (lf 16241279043)) (node (lf 1228942) (lf 118761685827734) (lf 3424615) (lf 1228942)) (node (lf 62126769446959) (lf 6510338139) (lf 10201186328) (lf 62126769446959)) (node (lf 483371) (lf 134706483716307) (lf 15033172014) (lf 483371))) (node (node (lf 9731956875) (lf 53331750412305) (lf 3506479) (lf 119861129461846)) (node (lf 15100747921) (lf 123709622509769) (lf 3342709) (lf 15100747921)) (node (lf 102816619585683) (lf 13060808269526108487714) (lf 1278019) (lf 102816619585683)) (node (lf 1581121) (lf 139104933028021) (lf 12214640694) (lf 1581121))) (node (node (lf 1237015) (lf 102158438020455122562727954) (lf 3506497) (lf 16913219674)) (node (lf 1482925) (lf 67626206978123) (lf 3473791) (lf 1482925)) (node (lf 11437260579116744491030) (lf 66528037642343) (lf 12482723875) (lf 11437260579116744491030)) (node (lf 1646787) (lf 136904768684216) (lf 12483084346) (lf 1646787))) (node (node (lf 12282159251) (lf 7852433429) (lf 3424599) (lf 2064485)) (node (lf 8560118009301034123400) (lf 121510733455517) (lf 123154966773776) (lf 8560118009301034123400)) (node (lf 136902151184567) (lf 16980484301) (lf 917539) (lf 136902151184567)) (node (lf 7047028745) (lf 778303) (lf 136352327729216) (lf 7047028745))))) (node (node (node (node (lf 1138823) (lf 15638077641) (lf 8657969249) (lf 14362894422)) (node (lf 14429905047) (lf 16443449557) (lf 3318163) (lf 2064486)) (node (lf 12550758539) (lf 123709890928797) (lf 136349106503696) (lf 12550758539)) (node (lf 136901614280857) (lf 13577380161132188794928) (lf 16644333688) (lf 136901614280857))) (node (node (lf 11208417415) (lf 15906480331) (lf 3522833) (lf 2064579)) (node (lf 1253521) (lf 66526963769431) (lf 3342701) (lf 1253521)) (node (lf 97318323159184) (lf 6376054863) (lf 15369175064) (lf 97318323159184)) (node (lf 12550815914) (lf 134156727763122) (lf 16241279022) (lf 12550815914))) (node (node (lf 3422724115) (lf 62128917192721) (lf 3424567) (lf 14362214486)) (node (lf 811043) (lf 136904298930389) (lf 3506553) (lf 811043)) (node (lf 8929043885775664726162) (lf 958565) (lf 15033663584) (lf 8929043885775664726162)) (node (lf 1597507) (lf 66528306077785) (lf 136351656640566) (lf 1597507))) (node (node (lf 47832446984211) (lf 120410953375891) (lf 3293509) (lf 133055940280416)) (node (lf 30239724199943) (lf 14765744338) (lf 9663963152) (lf 30239724199943)) (node (lf 101167352037526) (lf 1941707) (lf 1335363) (lf 101167352037526)) (node (lf 1876169) (lf 1702428286762303546) (lf 12885450816) (lf 1876169)))) (node (node (node (lf 1204363) (lf 50033081294923) (lf 3187075) (lf 15033983072)) (node (lf 10330573028832560988180) (lf 12617996333166656897094) (lf 3490145) (lf 136355683172466)) (node (lf 26941189316623) (lf 139103053717661) (lf 10939990040) (lf 26941189316623)) (node (lf 9150449853405433594008) (lf 67627817787475) (lf 12482723886) (lf 9150449853405433594008))) (node (node (lf 11476787339) (lf 12322848423588720623630) (lf 3227941) (lf 827470)) (node (lf 1843345) (lf 53332287332377) (lf 3482023) (lf 1843345)) (node (lf 32439284424723) (lf 12987084341976450695248) (lf 136349643374616) (lf 32439284424723)) (node (lf 2588730) (lf 1675403390463279188) (lf 105565330604086) (lf 2588730))) (node (node (lf 12013707411) (lf 123159329734800) (lf 3211577) (lf 123159932829786)) (node (lf 1859747) (lf 136903761928345) (lf 3219847) (lf 1859747)) (node (lf 16443154611) (lf 2007269) (lf 16241623154) (lf 16443154611)) (node (lf 811075) (lf 13872528070710125068344) (lf 13087752250) (lf 811075))) (node (node (lf 118207768879251) (lf 8929188018558074372242) (lf 3359055) (lf 1876070)) (node (lf 11879653543) (lf 1810525) (lf 102264245534736) (lf 11879653543)) (node (lf 66524816023607) (lf 15906463915) (lf 14362632278) (lf 66524816023607)) (node (lf 1026937276964864194) (lf 16980476124) (lf 119859653066816) (lf 1026937276964864194)))) (node (node (node (lf 1597587) (lf 981896882577490058) (lf 3350935) (lf 1597542)) (node (lf 7969822186296669536392) (lf 119311441748119) (lf 3309923) (lf 7969822186296669536392)) (node (lf 11142112669538808283150) (lf 9298167940976811344028) (lf 105563317338136) (lf 11142112669538808283150)) (node (lf 1531963) (lf 13651140117479000129586) (lf 639022) (lf 1531963))) (node (node (lf 1171471) (lf 53331750412365) (lf 3359023) (lf 16241279054)) (node (lf 15100780697) (lf 123709622509781) (lf 3424627) (lf 15100780697)) (node (lf 100617462112403) (lf 123709823844560) (lf 12215091254) (lf 100617462112403)) (node (lf 4228341815) (lf 136905641320629) (lf 117659958689846) (lf 4228341815))) (node (node (lf 945853788350218387) (lf 47834460741651) (lf 3375425) (lf 14630649946)) (node (lf 1417385) (lf 1794139) (lf 3383707) (lf 1417385)) (node (lf 11437260579666835947558) (lf 1612345848116068390) (lf 1335342) (lf 11437260579666835947558)) (node (lf 1859779) (lf 136905574121688) (lf 123157785346106) (lf 1859779))) (node (node (lf 100615582834823) (lf 6241853525) (lf 3539279) (lf 16242221170)) (node (lf 12416589993) (lf 123709890977997) (lf 9664315408) (lf 12416589993)) (node (lf 106115288719541) (lf 129757540335786) (lf 15033720928) (lf 106115288719541)) (node (lf 109964519030918) (lf 1056831) (lf 12885737536) (lf 109964519030918)))) (node (node (node (lf 9597689991) (lf 7315529805) (lf 3547567) (lf 16241942642)) (node (lf 1286297) (lf 118211594469526) (lf 3457383) (lf 1286297)) (node (lf 62125695688721) (lf 6510338135) (lf 117657945423896) (lf 62125695688721)) (node (lf 8254873643) (lf 134706483585203) (lf 827438) (lf 8254873643))) (node (node (lf 9731956871) (lf 62127843434513) (lf 3522863) (lf 123159664394326)) (node (lf 1008911880117485712) (lf 136904298930391) (lf 3252619) (lf 1008911880117485712)) (node (lf 133603213631667) (lf 1089996469384528034) (lf 1597596) (lf 133603213631667)) (node (lf 4362543153) (lf 9150688575524852891828) (lf 15369420854) (lf 4362543153))) (node (node (lf 30238247673875) (lf 120410953392339) (lf 3522881) (lf 15033213024)) (node (lf 1876141) (lf 8255152219) (lf 3506559) (lf 1876141)) (node (lf 101717107957927) (lf 62129454243913) (lf 12483584058) (lf 101717107957927)) (node (lf 1679555) (lf 1121530463204868280) (lf 12483166266) (lf 1679555))) (node (node (lf 14429642899) (lf 14564368595) (lf 3473751) (lf 2064613)) (node (lf 1400875) (lf 139103053766861) (lf 15369109520) (lf 1400875)) (node (lf 101717107875993) (lf 16980484269) (lf 1335408) (lf 101717107875993)) (node (lf 14027399367) (lf 1720445434587758654) (lf 16913006656) (lf 14027399367))))) (node (node (node (node (lf 1204359) (lf 15638143177) (lf 8657969217) (lf 14630469699)) (node (lf 118209782145159) (lf 16443482325) (lf 3375457) (lf 16241279088)) (node (lf 11879686315) (lf 139103322218701) (lf 16912613392) (lf 11879686315)) (node (lf 136902151184553) (lf 13577380161131920359472) (lf 2064419) (lf 136902151184553))) (node (node (lf 13355901063) (lf 15906611405) (lf 3522841) (lf 14362001486)) (node (lf 1581209) (lf 53332287348761) (lf 3375473) (lf 1581209)) (node (lf 105564995944592) (lf 1843297) (lf 10201382936) (lf 105564995944592)) (node (lf 1532082) (lf 133605831098546) (lf 16643981358) (lf 1532082))) (node (node (lf 188435) (lf 123709085556881) (lf 3473719) (lf 133055269191766)) (node (lf 1368227) (lf 136903762026649) (lf 3539321) (lf 1368227)) (node (lf 8929061900174174208146) (lf 1876195) (lf 1278053) (lf 8929061900174174208146)) (node (lf 581699) (lf 66527500640313) (lf 16912924726) (lf 581699))) (node (node (lf 47832446984199) (lf 133605092909203) (lf 3342661) (lf 136354475212896)) (node (lf 56628540203047) (lf 14765744330) (lf 10939924496) (lf 56628540203047)) (node (lf 100617260679318) (lf 1941675) (lf 1597603) (lf 100617260679318)) (node (lf 1745101) (lf 139104597410012) (lf 13087801408) (lf 1745101)))) (node (node (node (lf 1335435) (lf 1486237360156401730) (lf 3252619) (lf 1597541)) (node (lf 12416393367) (lf 12617996333166656897046) (lf 3514795) (lf 16913416306)) (node (lf 11142112670088899674150) (lf 139103053652125) (lf 10200924184) (lf 11142112670088899674150)) (node (lf 9150418326558640242840) (lf 64329148424243) (lf 12885426222) (lf 9150418326558640242840))) (node (node (lf 13624270987) (lf 12322848423588720590862) (lf 3309861) (lf 1876046)) (node (lf 1843393) (lf 66526963769417) (lf 3506545) (lf 1843393)) (node (lf 63225878470707) (lf 12987084341976450662480) (lf 16912678936) (lf 63225878470707)) (node (lf 4362592315) (lf 1675405039932047444) (lf 12214362166) (lf 4362592315))) (node (node (lf 12013723795) (lf 123159329702032) (lf 3326265) (lf 14630559834)) (node (lf 19596607522) (lf 8265118743802991411352) (lf 3342715) (lf 19596607522)) (node (lf 12416622741) (lf 57731273252903) (lf 16644276344) (lf 12416622741)) (node (lf 1630403) (lf 13872528070709319761976) (lf 12482887738) (lf 1630403))) (node (node (lf 10268893319) (lf 8929206032956583854226) (lf 3440975) (lf 917605)) (node (lf 12416524455) (lf 53332555817045) (lf 105562780467216) (lf 12416524455)) (node (lf 66524279136281) (lf 1859755) (lf 14630469667) (lf 66524279136281)) (node (lf 1630279) (lf 139104597410012) (lf 123158187999296) (lf 1630279)))) (node (node (node (lf 873787397950750854) (lf 1679437) (lf 3449251) (lf 917571)) (node (lf 14765236372) (lf 118761685926086) (lf 3342691) (lf 14765236372)) (node (lf 1450033) (lf 9298167940976811278492) (lf 10201096216) (lf 1450033)) (node (lf 3959840811) (lf 13651140117478999998514) (lf 14362001454) (lf 3959840811))) (node (node (lf 43433863553039) (lf 53331750412361) (lf 3440943) (lf 16643981390)) (node (lf 15100780689) (lf 136903762043093) (lf 3178869) (lf 15100780689)) (node (lf 102816485367955) (lf 1859683) (lf 12483526714) (lf 102816485367955)) (node (lf 4228341807) (lf 139104664576213) (lf 119858981978166) (lf 4228341807))) (node (node (lf 954862087250813074) (lf 63228026216531) (lf 3440961) (lf 133055537627226)) (node (lf 1482921) (lf 51133398278219) (lf 3408255) (lf 1482921)) (node (lf 11437260579666835947542) (lf 1612345298024710182) (lf 12214255651) (lf 11437260579666835947542)) (node (lf 696397) (lf 136905574121656) (lf 12483076154) (lf 696397))) (node (node (lf 118207768879239) (lf 7852466261) (lf 3342675) (lf 16643981413)) (node (lf 15637815465) (lf 139103322218715) (lf 117657408552976) (lf 15637815465)) (node (lf 136901614297269) (lf 1941613) (lf 835619) (lf 136901614297269)) (node (lf 1646665) (lf 1007711) (lf 12885819456) (lf 1646665)))) (node (node (node (lf 10134610055) (lf 7315628109) (lf 3383707) (lf 16643981379)) (node (lf 1286289) (lf 1777753) (lf 3506535) (lf 1286289)) (node (lf 62126769446929) (lf 6510338127) (lf 119856968712216) (lf 62126769446929)) (node (lf 1007675) (lf 133605898215603) (lf 1876014) (lf 1007675))) (node (node (lf 79174434898054) (lf 62128917192781) (lf 3326259) (lf 14362124374)) (node (lf 319523) (lf 136903762043081) (lf 3375481) (lf 319523)) (node (lf 133602945163411) (lf 827491) (lf 1278030) (lf 133602945163411)) (node (lf 11806492703664705568816) (lf 9298262528114529304756) (lf 12214648886) (lf 11806492703664705568816))) (node (node (lf 47830433718291) (lf 133605092925651) (lf 3547567) (lf 15369764960)) (node (lf 1876149) (lf 104576584825608357357961290) (lf 3539327) (lf 1876149)) (node (lf 101717107957911) (lf 136904835670185) (lf 12885426211) (lf 101717107957911)) (node (lf 1745091) (lf 8255332443) (lf 133053390143546) (lf 1745091))) (node (node (lf 118209782145171) (lf 14832804051) (lf 3490135) (lf 917606)) (node (lf 163831125205026) (lf 121510733389981) (lf 9664512016) (lf 163831125205026)) (node (lf 136901614297257) (lf 15906480301) (lf 16241279011) (lf 136901614297257)) (node (lf 14564270279) (lf 8658034801) (lf 639043) (lf 14564270279))))) (node (node (node (node (lf 1335431) (lf 8560262142083443769480) (lf 8657838145) (lf 14631329882)) (node (lf 48929945346057) (lf 1761367) (lf 3440993) (lf 16643981424)) (node (lf 15906218155) (lf 123709890863261) (lf 10470227992) (lf 15906218155)) (node (lf 136901614182553) (lf 1990771) (lf 2064547) (lf 136901614182553))) (node (node (lf 13356032135) (lf 44535523139655) (lf 3178789) (lf 14630469710)) (node (lf 1843353) (lf 66526426882073) (lf 3441009) (lf 1843353)) (node (lf 105564995911824) (lf 106390194929471084095537232) (lf 10201464856) (lf 105564995911824)) (node (lf 1532074) (lf 2007157) (lf 2064430) (lf 1532074))) (node (node (lf 3422740499) (lf 123709085524113) (lf 3506487) (lf 136353804124246)) (node (lf 1400995) (lf 136904298930377) (lf 3162491) (lf 1400995)) (node (lf 12416622771) (lf 1908965) (lf 1278054) (lf 12416622771)) (node (lf 614467) (lf 13872528070710125199448) (lf 105565599039546) (lf 614467))) (node (node (lf 10268893331) (lf 133605361344659) (lf 3162443) (lf 16913268832)) (node (lf 100616656707719) (lf 120960977617098) (lf 9664053264) (lf 100616656707719)) (node (lf 1515577) (lf 15906660555) (lf 1335374) (lf 1515577)) (node (lf 1876173) (lf 16980541676) (lf 12885540928) (lf 1876173)))) (node (node (node (lf 1597579) (lf 14698520779) (lf 3293443) (lf 1876163)) (node (lf 12416393365) (lf 12617996333166656798742) (lf 3539297) (lf 16913465464)) (node (lf 11142112670088899674126) (lf 9298167940976811344076) (lf 100065759117336) (lf 11142112670088899674126)) (node (lf 9150449853405433495704) (lf 63228563054643) (lf 548910) (lf 9150449853405433495704))) (node (node (lf 13624500363) (lf 12322848423038629232654) (lf 3326245) (lf 835662)) (node (lf 10537345169) (lf 53332287234073) (lf 3539313) (lf 10537345169)) (node (lf 11289920815357025861650) (lf 15101305049) (lf 1335452) (lf 11289920815357025861650)) (node (lf 4362592311) (lf 139104933028083) (lf 13087719478) (lf 4362592311))) (node (node (lf 14161207443) (lf 1728595) (lf 3244349) (lf 15369715802)) (node (lf 1384611) (lf 9150562459341049888920) (lf 3416479) (lf 1384611)) (node (lf 16443187381) (lf 1612345848116297798) (lf 2064540) (lf 16443187381)) (node (lf 1663171) (lf 136905641107641) (lf 117660227125306) (lf 1663171))) (node (node (lf 12282175639) (lf 6241820755) (lf 3457359) (lf 1876080)) (node (lf 11342766217) (lf 53332555817037) (lf 9664225296) (lf 11342766217)) (node (lf 66524816023577) (lf 1663147) (lf 14631067738) (lf 66524816023577)) (node (lf 56630687948871) (lf 1056891) (lf 12885729344) (lf 56630687948871)))) (node (node (node (lf 1543626759) (lf 6241755211) (lf 3482023) (lf 1597552)) (node (lf 1237135) (lf 118761685926038) (lf 3359079) (lf 1237135)) (node (lf 35737416622097) (lf 9298154428528259072156) (lf 13087473688) (lf 35737416622097)) (node (lf 8254873651) (lf 13651140116928103333938) (lf 14630469678) (lf 8254873651))) (node (node (lf 43433863536647) (lf 62128917192783) (lf 3457327) (lf 2064462)) (node (lf 15101075613) (lf 119311441764505) (lf 3309941) (lf 15101075613)) (node (lf 133603213615283) (lf 13060754226330580041762) (lf 12886179904) (lf 133603213615283)) (node (lf 4228309039) (lf 139104933028053) (lf 123157516910646) (lf 4228309039))) (node (node (lf 954862087519248530) (lf 50033618214931) (lf 3473729) (lf 136354072559706)) (node (lf 1876137) (lf 67626206978131) (lf 3441023) (lf 1876137)) (node (lf 11437260579666835849238) (lf 1908841) (lf 12215148598) (lf 11437260579666835849238)) (node (lf 11953940565911115726914) (lf 136905573990584) (lf 15369453626) (lf 11953940565911115726914))) (node (node (lf 118209782161559) (lf 7852499029) (lf 3359063) (lf 16644874360)) (node (lf 15637881001) (lf 139103053766869) (lf 119856431841296) (lf 15637881001)) (node (lf 106115288719529) (lf 200118431940684) (lf 1335398) (lf 106115288719529)) (node (lf 7047159881) (lf 1007679) (lf 133053792796736) (lf 7047159881)))) (node (node (node (lf 11208351879) (lf 14027432139) (lf 3457297) (lf 16644595832)) (node (lf 1581213) (lf 53332287348821) (lf 3539303) (lf 1581213)) (node (lf 106114751766673) (lf 6376087639) (lf 123155503644696) (lf 106114751766673)) (node (lf 67623924949035) (lf 134156727894226) (lf 835630) (lf 67623924949035))) (node (node (lf 1187857) (lf 62128917192777) (lf 3359031) (lf 15369683030)) (node (lf 352291) (lf 119311441666201) (lf 3424633) (lf 352291)) (node (lf 133603213598867) (lf 860261) (lf 14362574934) (lf 133603213598867)) (node (lf 12953526449) (lf 9298276040562678857908) (lf 12214730806) (lf 12953526449))) (node (node (lf 30238247673863) (lf 133605361361107) (lf 3178821) (lf 15033221216)) (node (lf 1026919682631073954) (lf 121510733439179) (lf 83572547584016) (lf 1026919682631073954)) (node (lf 101167352135846) (lf 128108407095464) (lf 12886237248) (lf 101167352135846)) (node (lf 1679561) (lf 8255332411) (lf 136351925076026) (lf 1679561))) (node (node (lf 12282159239) (lf 16443416787) (lf 3539287) (lf 16241279078)) (node (lf 102815948431499) (lf 139103053766813) (lf 9664593936) (lf 102815948431499)) (node (lf 136901614297241) (lf 13577380161132188991568) (lf 16241680498) (lf 136901614297241)) (node (lf 15638012103) (lf 8658034785) (lf 1597518) (lf 15638012103))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1662348c2610529 0xdda349c4f90236 0x4742c646958682 0x46427646978236) (w 0x8a234bc69709ce 0xd3a34cc237063a 0xd4234dc1c50396 0xe1234ec0bd0186)) (q (w 0x134c24b469f8d2e 0x1992351c4530d43 0x1492352c65f06b2 0x134c22946a78562) (w 0x198415885268d53 0x106c22d46ab8d0e 0x1a04353865e88b7 0x1ab626084be8d4f))) (q (q (w 0xafc0f546af88aa 0x1ac62698432857f 0x1ace0d881af0b11 0x12fe25f84c1090d) (w 0x1ade1e586b5865a 0xfea35cc359078d 0x12f235dc41d09a2 0x134c24246bd89a6)) (q (w 0x1b0626984d08d7f 0xcb4361c3fb090a 0x1b1e35084bc8d8b 0x1b2633e824309f9) (w 0x33423184830859 0x105c24d46cb83ae 0xfec36084bc8937 0x1aa421946c18d72)))) (q (q (q (w 0x1af635e843e8d53 0x1344366c4d30949 0x1b461fd83850d9f 0x1282216c42d0199) (w 0xddc21586d38976 0x1b4c23046d5819a 0x10821bbc1d706ee 0x113c0d54421891a)) (q (w 0x6ae066842b081a 0x69a206c0e50219 0x10cc087844f81f6 0x1ac42524433883a) (w 0x1b4e09d81a288c3 0x69236bc1190379 0x136c1fd46d9827e 0x1b7607081648db7))) (q (q (w 0x163236fc2430659 0x1d414c46e1836a 0x6b40d785a880eb 0x1a7e1ac869e8dc7) (w 0x6b60d881ad0b15 0xcb4372c3c50709 0x114c24284a5037a 0x32409f80148dcf)) (q (w 0x1bae04180988dd3 0xefa376c16b02a5 0x80414c46ef829e 0x51c0a046f183f6) (w 0x1bd608383e68de7 0x17ac2f682f50bf5 0x1be616083d88def 0x5237dc3af0745))))) (q (q (q (q (w 0x122a2b5c6030ad6 0x1bfe22c86fd891a 0x11c2237c4ab08dd 0x1c0621c8471891a) (w 0x5220ac4150885 0x52221c6070ade 0x522b7c5870c46 0x522afc5e50abe)) (q (w 0x522b9c5730c16 0xfea2adc5cb0ab6 0xc040f544d789ae 0xadc15f4301860a) (w 0xc841918638856f 0xc1620b8436857f 0xf9a381c4570222 0x18ea382c3490696))) (q (q (w 0xb82383c31d0646 0x10fa384c1cf03a2 0x1c36229870b89a6 0x1064223470f82ae) (w 0xd241a583e48e23 0x11e626084788e27 0x12f438ac4d308ed 0xe1420d84ae8e2f)) (q (w 0x1c6e20d847e8e33 0x155e2d785570029 0xfec21b84ab09b1 0x10ea2d7c111086f) (w 0x11e4236441b8836 0x16cc0b586468e3b 0xbec0f5471f8bd2 0x16cc15185c28e43)))) (q (q (q (w 0x1c5424247238b6e 0x17b40b586648e4b 0x132c21447278b6e 0xcaa214c0cd0896) (w 0x75a20cc4190916 0x161c06f444b88be 0x104c21744cb8cf6 0xebc1eb4413819a)) (q (w 0x161e3588484885f 0x592394c263052d 0xa6a395c0c50192 0x1632396c1cd03a2) (w 0xebc1d0472f836e 0x1cce17a82e28e63 0x121439ac4d308d5 0x120239cc22d0e6f))) (q (q (w 0xebc1e94481899e 0xff420285f88e77 0xff420186648e7b 0x17b41ff85f88e7f) (w 0x101c20086648e83 0x1c6c14747418e82 0x1304236471b8892 0x19fc12a86508e87)) (q (w 0x1d1e1ac83528e8b 0x10a633a842902e1 0x154e2a985910029 0x1cae396872b0029) (w 0x159e2ff85670029 0xe7a02bc14900ad 0x3a20a4c3450696 0x123426d40e9818a)))))) (q (q (q (q (q (w 0x19841ff868689b7 0xd2c1ea473f8e7e 0x4e40b04749868e 0x105c254474b80d2) (w 0x165415185a48e9b 0x63c06a818a8e9f 0x34c06c818c8317 0x63e08b81bc831b)) (q (w 0x12ca230c4610701 0x4e40d244b38982 0x1d4e07286508ea3 0x1d560e781d105d1) (w 0x6923abc4bd0799 0x4a40d24759828e 0x18a4190864a8eb7 0x1d7e26484088ebb))) (q (q (w 0x1d860668001084e 0x12c23b1c2b10795 0x1af40a944b1899e 0x179c0528518899f) (w 0x102c20480008ecb 0x55c35e83cc8813 0x1d9e02681a48817 0x1da60b4816b0a55)) (q (w 0x1dae331831d0c65 0x1db62db831d0b61 0x1dbe332831d0c69 0x1dc631b831d0ccd) (w 0x1d7418c831d0c4d 0x1dce0b683ca8ebb 0x6923b1c16d0ec5 0x3941aa477580a2)))) (q (q (q (w 0x32c1a2833a8eef 0x5b4052851e8677 0x1de633281510e4e 0x1dee314831b0c49) (w 0x1df60de870d0dd9 0xe123bfc2ff0a79 0xf323c0c2430236 0xe9c1f3478386b2)) (q (w 0x1b36366846a8f0b 0xf9220bc41708ad 0x105c2544787874e 0x12a617b8720882f) (w 0x1c1c3bd472185c2 0x1186230810e8e0f 0x5523bdc2830775 0xbfc17147898e1a))) (q (q (w 0x1e1e1ba87868f17 0x159a3c6c37507cd 0x1e122b9c573063a 0x9fc135478586ea) (w 0x1e4604f853e8f1f 0x174a3c9c37507d5 0x54a3cac5cd063a 0xc74317479781ca)) (q (w 0xc743b247998cbe 0x1dbc3bc816b02da 0x119e26484668ecb 0x13fa3bcc0610a3d) (w 0x4643cdc5a1022e 0x1e6e34b879a8f3b 0x12923c1c3f10f05 0x5b42fc479f8e2a))))) (q (q (q (q (w 0x1e8e13082e88f43 0xc742f680a10a6d 0x1e9e26084988f4b 0xa6a3d4c2f303d5) (w 0x7aa3d5c023004e 0x9c14c47ad8502 0x1ec617982e48f5f 0xb8a3d9c1fd052d)) (q (w 0xae40f547b58442 0xb1c0f547b78566 0x1e963d285e68f73 0x1ea23ddc3250ded) (w 0x6942e342f185e2 0x49c06981248f7b 0x49613082e281a7 0x1292093c21105c9))) (q (q (w 0xe9c1e947bf8e16 0x59c1ab83d88f83 0xf5c07b835e8f87 0x84417447c587a6) (w 0x10ee38c843a8f8f 0x58438cc0ed01d1 0x523e5c1650f93 0x193a285c5170a16)) (q (w 0x150228bc62d0642 0x117a3e6c53d0642 0x117e0eb80010ebe 0x195a3afc12b0ec1) (w 0x523e7c6350642 0xc842b340cf819e 0xc8428e47d18886 0xcd41d047d38a32)))) (q (q (q (w 0x1f5e09d81648fab 0xafc313831f0c49 0x18fc191862c857f 0x159c191856a8fb3) (w 0x1f7619186368fb7 0x1f7e30183230bfd 0x1f862c983230b29 0x4b433f80e50b45)) (q (w 0x107421f815502ae 0xfe41f881bd08a6 0x10fe3cd87a4883b 0x1f8e2c9831d0b31) (w 0xc523f2c4070bf5 0x12b2189c31303ca 0x4ec0d24315891a 0x1fa613082968fcf))) (q (q (w 0xbec3f5c20f05c9 0x1d615b80748fdb 0xfa23f7c103034d 0xaf41e947f185ea) (w 0x3dc1eb47f386ba 0x1ecc14d47f587a6 0x1fde1f485a68f67 0xf8434282610ca5)) (q (w 0x1ed417447f987be 0x1fee09d83a48f6b 0x100433082bb0d0d 0x1b0c19447fd880e) (w 0x52c1cd83ba8d87 0xba41b881a88fff 0x8ac39b832686e3 0x1c941964801846e))))))) (q (q (q (q (q (q (w 0x94422f4803851e 0xb0c3dc445f84ae 0x1ee60a581a28587 0xd6415886b50799) (w 0x7ac12d82128d6b 0xc542454805839e 0xd6c11f837e862b 0x20261da85a6900f)) (q (w 0x202e19687370451 0x554388c71108f9 0x203e11b837e901b 0xcb2408c1030da5) (w 0xce41a74813846a 0x136c23e48158926 0xda40d444db87f6 0x135626a83fa902f))) (q (q (w 0x2066073817b02c5 0xc9a232c46503ad 0x11f2268c4d10d7e 0x40c374447d891a) (w 0x20241b0839e8d7f 0x112622e84489037 0x20761fd815509ba 0x9614a8025052d)) (q (w 0x207e1bf8315064d 0x208601281f30529 0x1f12411c2370705 0xaec19948258576) (w 0x20a60508530904f 0x57c0b0802301d1 0x20b61bc85a69057 0x16742c8881b03d6)))) (q (q (q (w 0xdfc3cf828a9037 0x1e7e201823703de 0x1fda367c6cf07f5 0x20b40f5827f04fa) (w 0x1fde40d85910b3a 0x169a40dc359069d 0xebc1f3482d87ce 0x20c61d783e4905f)) (q (w 0x14c21e7c3cf02c1 0xbcc1704833861a 0x120c40a4835841e 0x422f840f06b6) (w 0xa2c1478257002e 0x12742358477045a 0x122c242848d09a6 0x8dc0f7831b064e))) (q (q (w 0x11ae078835e88bf 0x11de1478725064d 0xefa0ebc46303ad 0x118e1cf83a50296) (w 0x11b419382d90d31 0x126426984c1090a 0xc6611b8319092e 0xfaa245c4bf078d)) (q (w 0x16440f585a71066 0x1432246c7f70b3a 0xa74158829700d6 0x125e26883fa80d7) (w 0x20b2260c7390659 0x202424644d18fee 0x1d0c24c448d89a2 0x134618083e48933))))) (q (q (q (q (w 0xa2a269c1ef0d31 0x7b411647178e2e 0x1d0e0b481bc8e73 0xf5a404c20f0f61) (w 0x74c19d481582f2 0x15e02580568677 0x9a20a2c0c90289 0xd2c1dd426983a2)) (q (w 0xef61a583bc8777 0x9b20a1c0c90285 0x73c109426d83a2 0x9ae0e8826a8427) (w 0x5020f9c1cd03e5 0xd2c37741418192 0xefe1a583be8ddf 0x1bca1afc34706bd))) (q (q (w 0x6e43cd46f38192 0x1e3e0e8878e8f37 0x1ffa3bdc34b0ef5 0x10143fe47ff8696) (w 0x1ae61fe86b88ffb 0x8321d5c3430755 0x2fc07e420d838e 0xeb61a183ac81fb)) (q (w 0x962060c0c1025d 0x30c19b412f8392 0xcde061833884b3 0x206219cc3ff0ec5) (w 0x100c36f407380e6 0x1bb60d786ec8dbf 0x2002214c5810851 0x100c18c47638806)))) (q (q (q (w 0x200618d88028633 0x11da401c31d1015 0x100c40f44778636 0x1ad61ff86b49017) (w 0x2373c4010dcd 0x1044000440f881e 0x104621380cc8003 0xf8a066c42b0199)) (q (w 0x131c1f14427899a 0x10ae26e83fa87c7 0x107a1fdc4d907f5 0x1174211441f8956) (w 0x109622e84248847 0x10c222ec4c90921 0x13241f144318992 0x33625d80cc87c7))) (q (q (w 0x75a207c483081d 0x114421e41d78906 0x1136228844c887b 0x52000c4510001) (w 0x34400a40c5818a 0x32e065801481a3 0x52063c0c70029 0x158c00a40c98192)) (q (w 0x120e2bb801488a3 0x52248c57f0029 0x14bc00a44ab8af6 0x131e2c180148977) (w 0x37a00ac4e50029 0x3406f4007800e 0x4600880de801b 0x96206fc56501bd)))))) (q (q (q (q (q (w 0x72c19b42598396 0x96619e8258866f 0x1ffa19bc33d066d 0x74c06544c984fe) (w 0x11460e184508197 0x120a06fc60f01bd 0x186c24844838c26 0x12ae30b84aa8923)) (q (w 0x131a25dc53b0975 0x13c400a44c78c3e 0x133618e8762802b 0x1e7a26cc3fd0d3d) (w 0x1c5c35c44dd8646 0x13c60dd83c889cb 0x592297c0510741 0x1c0644563803e))) (q (q (w 0x14bc1344565801a 0x29c167452f873e 0x1402787ca859f 0x15ee35d84528aef) (w 0xe92167c2cf0665 0x9a22bfc3a104fe 0x424a4583809e 0x15ee2bd81bc892b)) (q (w 0x183e0de86af0799 0x3400880070aa5 0x186e1d783e88c27 0x1f5234fc0330131) (w 0x1e40b046af8252 0x97c1714717827a 0x1fc03c85528ec7 0x1f56030828c8f3f)))) (q (q (q (w 0xb923ffc27b05c5 0x96c17148198412 0xf961db83e4903f 0x20b60b383a707ad) (w 0x105e0de84170709 0xa6a2bbc0510aed 0xbac1f448338042 0x20e617583ea906f)) (q (w 0xc9a309c59d0c25 0x1bf414582dd044e 0x135436d84790902 0x8dc24b422789ae) (w 0x1206038829685bb 0x125e185830d03d5 0x1b9a41dc2370655 0x2c4057858d0d2e))) (q (q (w 0xcb415885310a1a 0x9b241ec6bb0dfa 0x13e14c8295009e 0xa6241fc09b0a61) (w 0x64204484180e2 0x124c19b828f06aa 0xc9c11981d70896 0x1b6c23c87a70dfa)) (q (w 0x89c128825709ae 0x1b6a00cc59f03de 0x16942d08237107a 0xed412e839e844f) (w 0xed61d583c684af 0xb5614582d50d31 0x124e10c82170451 0x20f611680170001))))) (q (q (q (q (w 0xa3c024812f08ea 0x8dc362412f8516 0x210e106822888eb 0xdda422c2370659) (w 0xd641bf8847843a 0x212e0f682989093 0x169c426c2ff0a61 0x214625482e2909f)) (q (w 0x69a20cc4190db5 0x15c049485386d6 0x215e09881a490ab 0xb8a42cc2370b41) (w 0x2164114485b909e 0x11bc0f782e50412 0x7bc127828b08f6 0x16543a7885b0b3e))) (q (q (w 0x12fc1da485b909e 0xf7416b8251064e 0x13943c384dc84a3 0xcdc22e84b504a2) (w 0x7bc1ac8319069e 0xf742d082370b3e 0xc9a128c5970b4e 0x11bc243822905b2)) (q (w 0xb66145847b08f2 0x1d3c42d82510b49 0x134a128c2270b2a 0x1cd42cf845f0416) (w 0x168411b8327090a 0x16542a8858f0b36 0x216c2cb83dd0e9e 0x82e12882eb044e)))) (q (q (q (w 0xf7c2c5885305c9 0x7c40f542518b46 0x169c12883ea8633 0x9461058125044e) (w 0x12e434a81d50769 0x121c35684130946 0x117e1ac83271016 0x117a128c84f04a1)) (q (w 0x167c11b85510b36 0xb6c19544a38b42 0xdd41bf84ad0dfa 0x167c1ac85a707d6) (w 0x165c2d285a1046e 0x168a16dc22704a2 0x1fbc2a944b5891a 0xa54286826500ea))) (q (q (w 0x167c22f829d0562 0x16742c884b503be 0xbac2d285510b36 0x12d222fc5a30b42) (w 0x99403544b587ba 0x7c425187ef0aa6 0x168411b845f096a 0x168c1f0858b0b4a)) (q (w 0x89c128859707ba 0x1ae16d82eb0416 0xa2a105c4530379 0x4040d3422783de) (w 0xb6e127839484a3 0x1ae03588290b31 0x12e222fc3df0d75 0xbe40f544a38826)))))))) (q (q (q (q (q (q (q (w 0x20414c42f985fa 0x844402855303e2 0x210c233844a85fb 0xa840f7821708cf) (w 0x12d6139823709a6 0xbf225fc1f10531 0xb8c17287ed04c6 0xa7425a85950b3a)) (q (w 0x168411b832b065a 0xfec36d846f0dfa 0x165c2c7859b0b3e 0x165c2cc85a7109a) (w 0x12d60bc81c085fb 0x5940b181470289 0x13960fb86ca89bb 0x1d3e172836f034d))) (q (q (w 0x26414c80330e71 0x162c426874e8e73 0x168c17e83df0b4e 0xad40f542fd8b2e) (w 0xb140f542b5857a 0xdec1f547878596 0xfac1bc81ea900b 0xee40ba83d49017)) (q (w 0x213e1dc83e8909b 0x11a2429c365034d 0x12cc1c840018002 0x20a417e439189ae) (w 0x216e09c816485fb 0xf6242ec17507ad 0x201c365485f82fa 0x15442c7859b06ea)))) (q (q (q (w 0xbbc17683eb0b42 0x12942d3859905d6 0x168c17e83dd0d76 0x121419548078b3e) (w 0x1aec40385a1046e 0x16642d182fd07ba 0x87c110882685fb 0x16260308588900f)) (q (w 0xdd441c48618a1a 0x89e12a82269073 0xbf226dc3dd09b6 0xf3c1d042fd9052) (w 0x21761d9885c879f 0xad4431c37907cd 0x219e1bd83e690cb 0x1fdc434c4a91061))) (q (q (w 0xcaa3fbc59d0b22 0x88c170486b862a 0xbec4184223844a 0x98411182b485f7) (w 0x12340fa80188447 0xe1c2a8858f0b36 0x6614e859905fa 0xebc2ce859110c9)) (q (w 0x7d617e85a700d6 0x64238847d05a9 0x7bc14e85990db6 0x660fa85950b3e) (w 0xb2c286813b0b11 0x11dc127848d0746 0xf8416c858b05ae 0x642d042d5853a))))) (q (q (q (q (w 0x21642cf81ef05aa 0x169c03583af0b32 0x660fa859505fa 0x4bc23481d51085) (w 0x17439a8715107a 0x20dc1938477090a 0x2164286859f03de 0x642cb87f70596)) (q (w 0x15442c781f50b2a 0xebc14e8599070e 0x6617e85a700d6 0x17615a822305f5) (w 0x75412980010419 0x8b4097828b002e 0x121439a87150d32 0x611b832708ee))) (q (q (w 0x20bc1ba886b06fd 0xebc1e983570b32 0xbf400c8599046e 0x20dc2d0806b0b4e) (w 0x1ac17e85a7075e 0x116022840e8033 0xd7a00cc8290031 0x642c9406b81ea)) (q (w 0x7841db87c48033 0x8361dc83e683eb 0xf4a111c2a50fa9 0xf940f542d58406) (w 0xc541c142d78952 0xbee26483ec85b3 0x55217ec1e10621 0xbfc1f4437f871a)))) (q (q (q (w 0x103e254812487cb 0x11de132807d052d 0x12da246c265052d 0xc5419641d783ae) (w 0x154613d826c896f 0x1626141836707d9 0x69a245c48b0659 0xc541c2459b820e)) (q (w 0xa323eac2430dbe 0xadc42047f784aa 0x202e180880a906f 0x1682420c3b907ad) (w 0x6441485990806 0x1e3e3c782e28033 0x1b7a0a7c14f07cd 0x26216cc24305b2))) (q (q (w 0x10c407e48598102 0xdc41d240fd8822 0x10c60b785c286e3 0x1c8c15880710a1d) (w 0x6a2432c3250b86 0xc0c0f5486b8206 0x4dc0d44303860e 0xa0c13d839e90db)) (q (w 0x21c6033809890df 0x1ea2134c27b04d1 0x9ec2c147a98502 0x75e0eb83b48b07) (w 0xed608c83590c1d 0x183e1e686c706a5 0x1d341c283590b79 0x1b7c121811b0912)))))) (q (q (q (q (q (w 0x13a405685b70b86 0x16fc0d885ab0152 0x1c9c160851e8d8f 0x12a440f487382d2) (w 0x21d60a58142903f 0x43a43bc7930705 0x10ec08848798836 0x7ac14082e28877)) (q (w 0x1c3e38781bc90f7 0x32243ec5510531 0x52c0a0487f809a 0x7ca440c3a5073e) (w 0xa6c14b888383fa 0xe92443c263110b 0x52c1d2488984c2 0xe92445c261073e))) (q (q (w 0x222e130888b0282 0x2ea43dc7b510f5 0x5a4387488d8122 0xcde24a83368e1f) (w 0x142a24ac8730b6d 0x120a439c51b00f6 0x5140b0488f81ca 0x137407480d501da)) (q (w 0xf9c11283109123 0x1d2433b489387d2 0x225e2588394912b 0xf9a44cc41b0219) (w 0x4b40a943498692 0x10760b4841c9137 0x19723a1c1190e85 0xa6244ec62d063a)))) (q (q (q (w 0x54a44fc20503fe 0x150a450c4530e16 0x442451c4f9013a 0x133c3c148a5806a) (w 0x133e1fc876f0eca 0x1e0e28c831d0a3d 0x1ec04087c70ae5 0x15ca453c75d0132)) (q (w 0x26403d80810fde 0x20409385729153 0x22ae04c875d00f6 0xc2456c1070061) (w 0x2042b983e706ca 0x1dc41d382df00f6 0x55422084b1072a 0x93c1fc80590eca))) (q (q (w 0x22a43ca812d07ea 0x1dac04c80830eda 0x22ac3ae88a704c2 0x55441683948063) (w 0xfd41fc84150966 0x5640728798905b 0x1522457c7e307f2 0x340c087a50e86)) (q (w 0xf5c3fa83e7115a 0x11042588395074e 0x11543b882ff115e 0x22ac16f8031105a) (w 0x1dac4548795025a 0x229c127829304c2 0x1d741fa83f907e2 0x1db402c889d0fc6))))) (q (q (q (q (w 0x1ec04085730106 0xc604c80710f06 0x1e0e330831d0c61 0xa6c14b80211105) (w 0x224400f84dc905b 0x212e14e884a9107 0x1e0c1ac84cf06a6 0x1d940a984450936)) (q (w 0x1e6407283f90ede 0x220c3b6812d0fc6 0x20b4130876b04c6 0x1e543ae8031012e) (w 0xe5444f87c0888b 0x1fb425881eb056a 0xfd41fc81530882 0x96c127889d0e5a))) (q (q (w 0x4b43f1879901ca 0x1dac13188830eda 0xc404b882d04c2 0x1dc422287950eba) (w 0xad444f83d8872b 0x59c3f6872d03d6 0x96c44e8445072a 0x1dc40188097105a)) (q (w 0xac0d343958eba 0xa64010857307eb 0x98c44e872d056a 0x1d740188097105a) (w 0x1d743b887ed072a 0xd9426483e68883 0x1dc4222c1a7034a 0x25c4168441072a)))) (q (q (q (w 0x8c402040318062 0xe5617f82e4812f 0x110603f80790ad5 0xba4135827d05c9) (w 0x132622080988963 0x21fa267c09f0a85 0x15ce0b1815f00fe 0x197a3aec27d04d5)) (q (w 0xc4383476581ca 0x19c03684428063 0xc4050854080cf 0x2b40184707863e) (w 0x1db618485408ed7 0xf54379885307cd 0x218c0e881eb040a 0xebc1d0839f00a2))) (q (q (w 0xd261d7834910de 0x51c1a388670ac9 0xd241eb87f507a6 0xe841cf81d100a2) (w 0x4642304349875e 0x7bc1164461880a 0x90c11b84f28edf 0xe123b8c7e5070a)) (q (w 0xbcc16647838476 0x2042c1806d05ca 0xd1c0e8820503d6 0xb9417986668f2b) (w 0x147c3fe874285e7 0xaec16085b70bda 0x12943b882f30a5e 0x1a5c08786b108a6))))))) (q (q (q (q (q (q (w 0x7440f583570d12 0xec0198205068e 0xe7c43787950132 0x64414803085e7) (w 0x16aa179c2f30ee3 0xbcc359c6b30e5e 0x3ec35f81c106de 0x3d40e883d10692)) (q (w 0x8141af80d50282 0xbce1d0839f00a2 0x5021e8c7650b6d 0x1441af80d5034e) (w 0xbcc1cf82050742 0x1ea43f582c285e7 0xb1c15d852f0fb2 0x21bc1cf81d10062))) (q (q (w 0x18438d81588e5f 0x18fc0db80e503de 0x16ec335862d0a46 0x16ee40482c28a47) (w 0x4a416488290a46 0xe84397829d03a2 0xdca164c39f04c2 0x61c2b2837d0202)) (q (w 0x77c0f3820f059a 0x19ec0f54187828e 0x74402886f3030e 0x1844068222830f) (w 0x16f42928223836e 0xdf6320865f0b3e 0x18a428c82230b25 0x62111c5b10c4a)))) (q (q (q (w 0x6dc2d345238f2e 0x11242e285238a46 0xa740f7828b08fe 0xb2c1be82230c92) (w 0xd2413082c9030e 0x59c437824f0252 0xe7c17983d50e5e 0x100c42241878742)) (q (w 0x1bf433386370d12 0x1a0c14e8523088e 0x61c29782bb0b8a 0xbcc1ea81670e5e) (w 0x21bc1d081290692 0x51c1288564830f 0x1441eb86f30fea 0xf4c1a381d10742))) (q (q (w 0x17ea0c3c39f030e 0x8dc11542238232 0xbce201880e8593 0x19cc00680070921) (w 0x34003855a86fb 0x3240d444478bae 0x442234491818e 0x148e08281a6888f)) (q (w 0xeea379c0ff034d 0xfac38dc3e7050a 0x34008855e8e5f 0x1bba3b2c5f1000e) (w 0x1202377c3a10afe 0x26c29b40918122 0x1b8637085c68f2b 0x1e5e2f981ef0bd1))))) (q (q (q (q (w 0x1c6e1bd871b1009 0x1e523ccc6a106a1 0x6c42984795814a 0x1e540d8883e8f83) (w 0x8e412186308f2b 0x2ec15d81908fc7 0x209c39d83168fd7 0x153415885068ffb)) (q (w 0x6b60d686e0901b 0xfe41f982390981 0x1b860da85308983 0x14d2407c2430d69) (w 0x6b4370c09f0dc2 0x218e04f8534908b 0x167c2cc880f0b41 0x220e2d2850d09ce))) (q (q (w 0x1b8c2e381b30b55 0x14d40d985328dc7 0x14ca0d9c6e3013e 0x6c4309489d813e) (w 0xec39546138eca 0x21123b2c0830072 0x8439548a7834e 0x20b404c48a98056)) (q (w 0x1dd4455c083105b 0x252456c8450d66 0x1fac15e80db05f2 0xbe63ca81910c26) (w 0xbfc2fd81b10b4d 0x20243db4095812a 0xbe406b80950176 0x594136814700aa)))) (q (q (q (w 0xa6400f827b0fae 0xac3b288a90e56 0x22ac041872d0132 0x1e5442286b3114e) (w 0x6dc2984055915a 0x6dc2e240958a66 0x5e404a42f98b4e 0x8404c47eb80aa)) (q (w 0x22a60408299114f 0x692455c1b70a65 0xf404c48ad8286 0x229a458c87f115f) (w 0x27c3f548a78102 0x1bcc39547eb80aa 0x21143ca818d0106 0x1d64456418d8fd6))) (q (q (w 0x16d2456c2610de7 0x31a2cbc597036e 0x1d5417481a7005e 0x5dc0b9800c9167) (w 0x165e221864f0b2e 0x31c01586eb1159 0x165c3aa81a71166 0x9b22cbc055108a)) (q (w 0xb4401582970da6 0x340f181e90dd6 0x20c0bb81730e56 0x219436348ad815a) (w 0x22ac2d346c7836e 0x154c0db855690cb 0x16640db85b69157 0xfe41f986c69167)))))) (q (q (q (q (q (w 0x69c01580990a62 0xb4c45688ab1166 0x21143ca818d0b2e 0x154056809f0fd6) (w 0x6343a88094831b 0x25602a809f108a 0x1540c6c09f0a9d 0x229c222829a80ab)) (q (w 0x211404a808100aa 0x6dc2d040558fd6 0xb43d140958b7e 0x139c0db84e88b2f) (w 0x77c0f083168d8f 0xb6615882d8862f 0x916122824703d5 0xf541eb820508d5))) (q (q (w 0x78423583d8848f 0xef612383bd0506 0x92e12581df0499 0x464126c3590701) (w 0xa2c38e82288fd7 0x6160c281c09157 0x442134c2b504d1 0x1f9433348ad8e02)) (q (w 0x101c0b4857a8fcb 0x22de0bc83d8916b 0x22e615182a70a3d 0x22e429582a50cc9) (w 0x18ec158851a9173 0x7840f282489177 0x22e445d8646917b 0x146415286249177)))) (q (q (q (w 0x2306395856a917f 0x230e14a81ff1041 0x58c0af804d0289 0x231e0f78800918b) (w 0x232614e83d91175 0x129443bc2eb10ed 0x16fc11b85b09197 0x233e17f8532919b)) (q (w 0x11aa149c2930b05 0x20c220446b868e 0x159600885648883 0x89a18fc31f0fed) (w 0x6e424a42278642 0x132637584c8892b 0x20ea134c1d104d1 0x36438d45838806))) (q (q (w 0x1fae1fe87ea8e37 0x118a03ac00900e9 0x7a40fa44638292 0x136e19084da83eb) (w 0x11823a1c1af0e85 0x1d2412344618362 0x1b061fe86c0848f 0x1c3a16ec40305b9)) (q (w 0xc4441470f835e 0x20ee19188aa8fef 0xb62245c3ff0915 0x6bc45a42d987fe) (w 0x21ee3aa887a9107 0x15921dac1b10769 0xc74164456581be 0x160e18e85828593))))) (q (q (q (q (w 0xb723a1c4050e85 0x10141da42dd863a 0x1ff615d87fc876b 0x8b2424c3fd1091) (w 0xc6c0f78239006a 0x111e2eb84468637 0xefe2bf83bf0741 0x14c22bfc01d1065)) (q (w 0x5cc0e04531813e 0x22ae0f783529067 0x3a210fc21f0425 0x1a0a45ac145000a) (w 0xa62468c63703de 0x64c0d648d383e6 0x231e1f988c6835b 0x235634183590d1d))) (q (q (w 0x79413e82490665 0x14c40d641e583c2 0x2a409141ad836a 0x92604e8536836b) (w 0x235e27c823b0c51 0x242b584410e59 0x192c18f863a91b3 0x9fe13f829691b7)) (q (w 0x1bba46ec07702c1 0x41c0d146ef8276 0xc1e18387b6820f 0x1c00680110195) (w 0x4c42b248df868a 0x238e1ac83c891c3 0x692472c2610049 0xcec1b948e791c2)))) (q (q (q (w 0x47c09088e091d3 0x39c4708160823f 0x7f43d648eb8046 0x1cb614b829b0e5a) (w 0x1eb608086d30e35 0x23b600f801d02c5 0x80e101820107b1 0xd42477c07d02c1)) (q (w 0x2140b148f186b2 0x4be0f7812e91e7 0x5b415380610815 0x5d40be88de8817) (w 0xa1c040887291eb 0x1e403f850a90e7 0x4400380c691ef 0x34003856691f3))) (q (q (w 0x16c247dc62d0022 0x162a47ec62f01ca 0xf522c5c019035a 0xffc20c48ff875e) (w 0x240e1ff86c49203 0x12ea44dc1ad1135 0x2416004800f0026 0x8aa1bec01106f9)) (q (w 0x10aa380c10f0e02 0x39434048999132 0x1cb417149078b86 0x1a42396c2610f6a) (w 0x1a423dac1ff040a 0xd42100c1fb0402 0x1aba1c4c3c90712 0xf243768351074e))))))))) (q (q (q (q (q (q (q (q (w 0x1abe35684150f4e 0x562484c1010da5 0x10f425c412b8256 0x18e41f2853e887b) (w 0xd1c1e943e58c92 0x1a5c2fa43478696 0x1004343434b8f3a 0x5ac2bd490b880a)) (q (w 0x7440ee84628af7 0x4ec1d1446383a6 0x5a43c48742921b 0x204e15688128f13) (w 0xd42487c3871189 0x8f436a491181ca 0x2456050853e9227 0xf5a48bc11d0f05))) (q (q (w 0xcaa48cc3b30302 0x1d3437e83831072 0xeb241cc45708b2 0xe9c16d427184e2) (w 0xeb6121838285b7 0x1912471c3fd11c5 0xdec417491b87be 0xc9e1568326923b)) (q (w 0x9641c98271072d 0x1044209845d0972 0x44c00b875e84b3 0x18043768157032a) (w 0x9c60d685690c7a 0x15a431e86010ebd 0x1174022881c88bb 0x112413880e3085a)))) (q (q (q (w 0x101c0d6842b0836 0x18ec2f486470e3e 0x173c2d985950062 0x116300863d0ad2) (w 0x3943f587bf0dd9 0xfac1ba86430c82 0xf840cb863905fe 0x16542d98647008a)) (q (w 0x17a42e7853f0c92 0x1e1c441851a808b 0xd5c32183d30232 0xbfc297833506a2) (w 0xebc30d830b061a 0x18ec01886030c7e 0x66408640e381ca 0x38c322889b0376))) (q (q (w 0x135c20d84490f4e 0xc40d680e50856 0x190429f863b080e 0xf941d7864481c7) (w 0x11407183e107be 0x16542d985cf0bd2 0x11648a87910c92 0x129437389130499)) (q (w 0x38e20381ad0d76 0x1aa0cbc2eb0d85 0x1ae21788ff040a 0x23fc30d8205092d) (w 0x8141eb4199885e 0x9c642683b906be 0xeaa185c0e106a5 0x9d61e483cd04ea))))) (q (q (q (q (w 0x14fc1f583630729 0x18e437e858305d6 0x38c1c283e1095a 0x15a431e864706b2) (w 0x165408c8641080e 0x38e3128643046e 0xf7c22f88cb0831 0x6f40b381990c8a)) (q (w 0x8dc07188390a7e 0x165432186250232 0x173c0d686030c7e 0x17a431d8031080e) (w 0x932071c9150c92 0xf26200835909e2 0x1dda1f2c09b0a9d 0xe740c3442d83de))) (q (q (w 0x8dc27f41878736 0x70222ec7e309e6 0xf74346445f8a46 0x81416644ad8cb2) (w 0x12e61eb83d50502 0x10c63b484310a1d 0x13c63b487a10a25 0x146e28981b10a19)) (q (w 0x37e06f800d11f1 0x1212291c0e50b5d 0x90436545af8f32 0xdf6339837c8483) (w 0x16ce281816b09d1 0x57a301c1191045 0xd42764639818a 0x6c42af463f8bce)))) (q (q (q (w 0xc542c145538aa6 0x1bfc36b43158c06 0x37c0d4471f8b06 0x114a3b4c5650ebf) (w 0x1dba219c1bd0866 0x6aa3d0c0e5115a 0xf1a3dfc5d50ab2 0x58a1e3c343067e)) (q (w 0x6f407087e382ce 0x41c06f48238222 0x166c2b241078346 0x64c0d54107820e) (w 0x18f42b481aa8b37 0x18f60ce85e08ad3 0x196231cc0c90c71 0xbbc365488387c2))) (q (q (w 0x232e3f3868a915b 0x64c33685790355 0x100408c857a91f3 0x244e18d868091ff) (w 0xf5a193c235064d 0x4ba1d9c1830766 0x22aa097c7350e2a 0x4c24148ab81ca)) (q (w 0x5ac31a4915801e 0xbfc1f5491f8b62 0x4bc137828a9243 0x41c284a50e2a) (w 0x7bc151823706b2 0x248e1ef85c68003 0x54a082c10501bd 0xc6c275475b8eb6)))))) (q (q (q (q (q (w 0xffc2a649258bb2 0x24a60378162924f 0x215603b885511b9 0x237606a80d90245) (w 0x24ae318811b09e5 0x1a32441c8830bc1 0x2152496c5e107be 0xf842ee485583c2)) (q (w 0xf7c32a492f87ba 0x14422e8c92f0ba2 0x186a497c51d07c2 0x14a2498c3af0972) (w 0x16a2499c51d07ba 0x110a49ac5b507c2 0x36008800d000e 0x18d2008c1ef0cf9))) (q (q (w 0xd4a221c5190562 0x193c006410b8216 0xd4e0ba8840801b 0x1d7e38288e10ebd) (w 0x1a3a420c3590be5 0x192249bc52d0562 0x1aaa49cc52d054a 0xca41958443046e)) (q (w 0xa94292493b864a 0x189c01a84f6927b 0x24fc08d8110927f 0x17824a0c65309ee) (w 0x244c3234943835a 0x159439849138a06 0x24c60bc89308e63 0x864356827703ad)))) (q (q (q (w 0x135c1ac86c1047e 0x1f5a4a2c9030d86 0x47c4154947803a 0xa6c0138884823f) (w 0x8dc344494982c6 0x137401388909297 0xa7414b82990aee 0x253e0ae81a4929b)) (q (w 0x25462b280070f95 0x75a3abc6bb0ead 0xd641e382770d36 0x1e9c11e823f0d82) (w 0x135c3628549097a 0x15342a386c30d76 0x17341f0862683af 0x254e3fc85da84ef))) (q (q (w 0xa5c14d81fd05a1 0x91e1d7824683fb 0x255613081490e59 0x11d24abc3590ead) (w 0x190c2e7862507be 0x52c0a246458c8a 0x20ac00281448297 0xee446280f101d2)) (q (w 0x12d245bc8b707ae 0x9fc1dd495981d6 0x48408f427f8ef6 0xeee12888e0823f) (w 0x5840b180eb11c1 0x25423bdc7050382 0x424091495182ee 0x46c36787828213))))) (q (q (q (q (w 0x1b3e1ac87808247 0x1a3c31b80010d05 0xf842c286210d12 0x9e01380e88f03) (w 0x2312368c3590da1 0x1f5245ac82b116a 0x1d743e3495b8236 0x21540f9475d824e)) (q (w 0x149c152864290ab 0x173c49285cc92bb 0x257e46e81c0924b 0x2354282895b0d11) (w 0xcc37549618d12 0x152416e853c92c7 0xc9445d896092cb 0x153435a854692c3))) (q (q (w 0x18d24b3c5070a92 0x21ca4b4c503006a 0x1bc47b487380e2 0x25ae05286b291ef) (w 0x1dba46cc00f11b1 0x101448b476f8646 0x1b5e20286d6922f 0x932409c31d1025)) (q (w 0x6c40c7424d87fa 0xc9e1ff8326831f 0x792367c3fd0d9d 0xd0442341e584f6) (w 0x148e0db8522908f 0x1ada47fc1b711fd 0x6dc3c446b787fe 0x1f5620187d48f13)))) (q (q (q (w 0x1c7a2bdc1af0af5 0x1d241de471f880e 0x1d262018838877b 0x2362097c323025d) (w 0x6c436b48398026 0x204e1ff88128daf 0x180a18ec31d064d 0x10042bd4327880a)) (q (w 0xc5620283148af7 0x1e82301c1b10e3d 0x100c000471f836e 0x1e8648986348003) (w 0x21f246cc2390455 0x1cba43ec57f0042 0x69c0d2813106ca 0x40c2b94913831a))) (q (q (w 0xf641db82cd03b2 0x37c07580f507aa 0x29438281a708be 0x70448988dd0382) (w 0xf56054818d064a 0x5cc0bc81070e5d 0x63438283d502ee 0x5ce1ac87d4820f)) (q (w 0x17642ef84eb0236 0x1b3c33f43d58bb6 0x1d3428086850d16 0xcb4362848907be) (w 0x244e1ea81ad08ba 0x29445d80a9020e 0x2374419496d864a 0x19fc18d863292df))))))) (q (q (q (q (q (q (w 0x191435d83df0a02 0x121439a8925035a 0x22dc22e829d065a 0x25b40bc81070152) (w 0xd644ad4107831a 0x7bc08580008c8b 0x13f427983590ede 0x13d427f84ef09c6)) (q (w 0x1b3c2a3400188ba 0x42e19684890e9a 0x138e33e831b0c61 0xcb424287350216) (w 0x190c36786408217 0x1d343d080010216 0x12241f087350d42 0x6b419686c5090a))) (q (q (w 0xc9445d83d508ba 0x294054809f070e 0x29449881070fce 0x60c68107064a) (w 0x1c143d689510ef5 0x2a44b78913020f 0x25340c680010106 0x20c054896f020e)) (q (w 0x75a085c18d0002 0x384130894107c2 0x6b41c381631292 0x1174196848f0836) (w 0x75c0b3896683af 0x42c406845d07aa 0x20c0c6896f020e 0x294054809f0002)))) (q (q (q (w 0x20c22f877a820f 0x42c4ac88b48217 0x25bc041817902c6 0x5e40b182470152) (w 0x4041818d020e 0x405684ce8003 0x42e3c6824c820f 0x75e1c286cd0edd)) (q (w 0x13aa123c2f50665 0x14421eac50107be 0x13d6294845f87be 0x140627583e109ed) (w 0xe7a3bdc0b70a9d 0x23543ab478d83a2 0x1e8611d876e8eaf 0x140c34089690c6a))) (q (q (w 0x22de09c80c88f5b 0x19223abc7570d11 0x5cc2e949138546 0x6b42ed85d909d6) (w 0x173c15185d282e7 0x244e48986668b9f 0x199a492c9450d05 0x169e2d38001015a)) (q (w 0x24c633e811b09f9 0x1cba4a6c26105c1 0x6fc08f896f10a6 0x1d7a08fc5a70e0a) (w 0x47c0e0883302ee 0x47e3f385a70e36 0x41e08f81070b15 0x47e2ec83e10ca1))))) (q (q (q (q (w 0x17620bbc3e10245 0xf7c33141bf87be 0xf7c2ed45a78ba6 0x190c15186608e37) (w 0xf7c2ef475f8d0e 0x173a4a8c68b1067 0x169c4a882a31236 0x256639686569237)) (q (w 0x1e8a477c13911dd 0x24dc3ab49678422 0xe8c14181fc8eaf 0x99423b813d00fa) (w 0xa0e04e854e83fb 0x142c1d1c16f0769 0x25b6241855f0956 0x17cc2fa864509d9))) (q (q (w 0x5bc3fb496f8362 0x146c192896f0b1a 0x2743e085fa8fef 0x3bc07447c18fee) (w 0x64141896092e3 0x41c19288bb0f82 0x25860b7852c8507 0x1ab436b88410799)) (q (w 0xcb4247848708b6 0x17ec4b087569083 0x4ec3e487d68eaf 0xf1c310892492c3) (w 0x220c492c6bb097a 0x146c15887c092e7 0x1f43e547c1820e 0x1fbc4b649758272)))) (q (q (q (w 0x41c4ba89370032 0x1d5a3e0c7c10506 0x1d5e0838943125a 0x25cc0fe896712d9) (w 0xe1c08383250d12 0x162c14187571286 0x2620fec9370f82 0x6c42d0428387ea)) (q (w 0x1c6442d45a18bea 0x1fbc2b747198e96 0x1d5e0fe806f0e32 0xea43e0c6210d95) (w 0x1614341868d0d82 0x12f411e823f078e 0x1c621e3c6bb1206 0x16143e0471980d2))) (q (q (w 0x8f41e283810682 0x23021e2c6e70dae 0x1c643f7856b00ee 0x32c37786388ad7) (w 0xf12065c81108c6 0xaa435d84a508a6 0xf162fd8119055a 0x1d5c4a1892d078d)) (q (w 0x14426e43c78d12 0x1d1c34146ef82ca 0x7b449684d70f4e 0xa5c37780e10532) (w 0xa8c0718077053a 0xf1c0fe8943020e 0x5ca1e3c6890eae 0x176c05184eb023a)))))) (q (q (q (q (q (w 0x5ce19281ad0b8e 0x38a377c3871249 0x178408380770f02 0x38c13089488e33) (w 0x220c1c381070f02 0x17841da81670e32 0x17ec08c83870d06 0x41c0b986ef0b16)) (q (w 0x1a243ab81fd078e 0x220c1e2858a82e7 0x250c03b829704c2 0x5cc14e82a301c6) (w 0x41c0fe8757078e 0x1f2442d41738d12 0x1fdc083824883fb 0x28c4b743c5820e))) (q (q (w 0xf16083858d078a 0x58c04d897110a9 0x144c03b829900aa 0xa7415182b10bd2) (w 0x164a1e2c107078a 0x146c0b786b5046e 0xf140d8859f020e 0x1a5c3ea84e6878f)) (q (w 0xd6408383c70146 0xf1e1e281b10b3e 0xf1c158883f0a35 0x168408383c50362) (w 0x3fc47343c5820e 0x1fbc06440ff834e 0x17941e3c1a50272 0x5bc26f46ef820e)))) (q (q (q (w 0x1c661ac83b512b6 0x1494364816f1081 0x5bc28347578e32 0x1d5c04e8547076a) (w 0xf1400c81070eaf 0x20c45d46ef8dde 0x25d42858283064a 0xc9437782b11176)) (q (w 0x120c32280148a17 0x28c1fa81a50272 0x191600c806f0132 0x1bbe0d28139018d) (w 0xf143224781834e 0xf7431346458a16 0x1f8c36b47c18c66 0x1f8e00987808f93))) (q (q (w 0x1914151856b0a15 0x924276450b91f2 0x17cc1ac895b0493 0x24bc4a2456b8032) (w 0xed40b785210a2a 0x22ec3ab856a8c8b 0x6419281070106 0x5da2b5c06f078a)) (q (w 0x179c27685eb06b2 0x24ba0bbc5f30b8e 0x1c6638c86bb0562 0x5bc247845b0dad) (w 0x1c643538525065a 0x116c3e44719864a 0x151c00c84d9095e 0x44407087190136))))) (q (q (q (q (w 0x640bb86e70d62 0x151a0bbc6970066 0xcac244874d09b2 0x5dc1ca82e505d6) (w 0x26401c802d08ba 0x12dc1c24177820e 0x1a741a086ca896f 0x1e9c3f5823d0d36)) (q (w 0x1aec26b84a50dce 0x151a26cc3590232 0x15ac0bb475785fe 0x5de28583c502e6) (w 0x59c1ef87170bed 0x144c15886b508ea 0xf42f380a3046e 0x157c2e380790132))) (q (q (w 0xf1408385f3020e 0x1b022b5c1770a16 0xd0415489450752 0x8fc3f5869b09b2) (w 0x135c36884a50f4e 0x8fe1ac81190d76 0x38c22084770e55 0x14021d4c29d0546)) (q (w 0xea44ad86450146 0x8fc1ac85d1070e 0x5438b83d489b3 0x540518518802b) (w 0x12dc0b3816f046e 0xd6408c83b512b6 0x13d41318480802b 0xea407184411182)))) (q (q (q (w 0x5414e82a30562 0x41c00c823f09b2 0x1b2438c86e6802b 0x151c08c809d0136) (w 0x5bc0578524847f 0x114c2a386c90dae 0x1ca2057c6bb1206 0xa8c35380e300d2)) (q (w 0x41c11f80af053a 0x1d5c1714069864a 0xf7c328867f04ce 0x1764241806907c2) (w 0x5dc2858173002a 0x561e280190ad6 0xbb404e824109fd 0x240c36182190a92))) (q (q (w 0x194c33686150af2 0x2be04d854880d3 0x38a0bbc3250d56 0x2643758059051a) (w 0xb94171802d049e 0x5dc361806905d6 0x1a636d847d020e 0xb940bbc2ff0a91)) (q (w 0xf8432982198422 0x176c1e2817300d2 0x63a034c0150a16 0x26c27f852702de) (w 0x114c2fa8549013a 0xb8a0c7c1070d76 0x194c342826702ee 0x176c0c783e107be)))))))) (q (q (q (q (q (q (q (w 0x640b980690956 0x5600a850b078a 0x59c034c4a304e9 0xcf426e8163070e) (w 0x1a743a3881b01c2 0x1a84356817386b2 0x17aa0c7c4a5094e 0x173211fc5c707c2)) (q (w 0xf84329424187be 0xd6c45642758bb6 0x1b7c1c2841904e6 0x1aec25284850486) (w 0xd6c04e850286b7 0x18742c0865706b7 0x6c408c854d0cea 0x169408385f90d0e))) (q (q (w 0xea417f81268753 0x54340868f0a9a 0x18742c0835a8753 0x4640d8854d0cea) (w 0xd6e08385f90b4a 0x98c32384d30c69 0xbfc17282e30412 0x1534347835b0cae)) (q (w 0x16940d886db08e2 0xea426381070bf2 0xd6e00a86810d0e 0x15321d4c61f0f01) (w 0x232c2ef43c585fe 0xb921eac3e107ba 0x195c108868f078a 0x1e042ef43c587aa)))) (q (q (q (w 0xf5630f865707c2 0x541ad83c50751 0x160c39b84d28753 0xba417582090c6a) (w 0xea44a8826705c6 0x191c1e284c707aa 0xd6c00a86810d0e 0x177c408868a8753)) (q (w 0xf1632b83e107ba 0xf143f7896712a1 0x25441f08958878b 0x131c03e87e30bbe) (w 0x19dc1ad83a9078a 0x9ec4694015802a 0x7f2136c26d03c2 0x9b444241fd8272))) (q (q (w 0xbc00584b084db 0xbe3aa81a70f02 0x1baa13dc00b0eb9 0x179a1adc1a70056) (w 0xbac17043a98f2e 0xd6c01742e1849e 0xf16055803086b7 0x38c1eac3230a79)) (q (w 0x120601880ad0142 0x59c3f0843f0865 0x2643d2803311da 0xfc403f83c50ed6) (w 0x1ec2219c48107f2 0x96c0f881eb100e 0xaec14b8299068e 0xc40048433010a))))) (q (q (q (q (w 0xa6401084c8887f 0x1c1c21980850576 0x10fe0018031087e 0xc62240c67b0f6d) (w 0x1edc012829904b6 0x524012c0090062 0x5260188261106a 0x1372012c8090049)) (q (w 0x43c07080fb034e 0x245c257841b0222 0x13ec3168359006a 0x19dc2ce866b0cde) (w 0x1e6c21f800507f2 0x2140a4876b0f4a 0xc401283c50866 0x10ca012c433010a))) (q (q (w 0xc8431b41498dd6 0xc8431743198cb2 0x1443e43c58ca2 0x77c1bc84d087f3) (w 0x194c19086308907 0xa6414e83b48643 0x524476802102ce 0x10fc3e780311052)) (q (w 0x214190876b0f4a 0x941e280250866 0x11041918566804b 0x1f740714149804a) (w 0x844172881105ea 0xc403c81490647 0x4f43e541498ed6 0xc8c3ed4433804a)))) (q (q (q (w 0xc43b581490866 0x20c4424149804a 0x5260a48261004a 0xc8e0a48083057d) (w 0xcca1d8c3b11049 0x20a2219c0310602 0xa7415d87cf0746 0x63c085443f8062)) (q (w 0x77c44f87fd0f9e 0xccc0f681f3062e 0x1f4c3cd843f0532 0x29c05080ab0736) (w 0xc41f889610f96 0x99412e8321078a 0x9419182bf110a 0x42e0a4876b0f4a))) (q (q (w 0x1bc40f983310531 0xc8c15f80310216 0xa52085c149004a 0xfaa0a4c1d1039a) (w 0xc417a82e506c6 0x98c016872a831f 0x20c442809905ca 0x7ce050854e839b)) (q (w 0x63e0c7825d8062 0x18e40b2806f0321 0x34406780c50192 0x22142bb826c819f) (w 0x42c0c782bf0106 0x1f44434025804a 0xc405087cc81a3 0x1b5c08c87028217)))))) (q (q (q (q (q (w 0x9b61808318831f 0xc5a190c2bb0291 0x236059808d085e 0x1f42059c0a10a91) (w 0xc5e004800f0026 0xc438488090901 0xacc389880a8647 0xc438483230567)) (q (w 0x188c3d443238216 0xcc601882f50cf6 0xcc428b831704d9 0x10ca136c0310646) (w 0x52412e82f50e26 0xc2191c26d0062 0x10cc18c4247848e 0x9b41918517062e))) (q (q (w 0x1f7c17882ce84db 0xc413687d9057e 0x1f7c17883330ffe 0xc413687d9057e) (w 0xafe03d848c84db 0xae405082470a9d 0x91e136810b0062 0x91c136c3d50a7d)) (q (w 0x972123c0310142 0x209c13642cf85ea 0xc4167810a85e3 0x13a448b85be859f) (w 0xb3c17843178b62 0x91e01880a1048e 0xa52167c0a10a8d 0x4c44041fb83f6)))) (q (q (q (w 0x9b214ac1d303a2 0x31a136c0310142 0x36c26542f18206 0x14b206bc0dd01ae) (w 0x80420740db82d2 0xbd43898709048e 0x9b4018825d0216 0x156c20e85568403)) (q (w 0x204172821110e6 0x2b43d2802500b2 0x96018825d05ea 0x91c45e86f11015) (w 0xbd438987090156 0x846018825d0216 0x98c108874f0049 0x1e9405582e30f36))) (q (q (w 0x97408582f5015a 0x9613682010062 0x1a22018c4f10b55 0x2042b7410b87fa) (w 0x7414c420180f6 0x20443f42118042 0x77c0f0830e848f 0x39421b811284bb)) (q (w 0xd141df426d804a 0x9940a040dd81ba 0xc661a387c48283 0xe7c1d081810281) (w 0x10620a0c81507ae 0x199c11b802505d6 0x64c44181ad03e6 0x1a242fd84050c6e))))) (q (q (q (q (w 0x1a3a198c77b0647 0x27c189410b8216 0xb42189c3230662 0x242c2fa40b18162) (w 0x26c49d43238e7a 0xd1636b85488663 0x10ac22d85370862 0xd8e01281ad07c2)) (q (w 0x151c2a681730a91 0xd8c041829903da 0x135c25e87a7014e 0x64c0d6858b0d76) (w 0x150c01282bf07c2 0x1a9403441738646 0x19942b8865b0cc2 0x5bc04d851e80d3))) (q (q (w 0x1aec25e8069057f 0x19943a081ad070e 0x9418983090bda 0x192a034c3e102e6) (w 0x1a618980690eda 0x1bf429e85830a91 0x1d040d682eb0db6 0x5ce01283e1064a)) (q (w 0x150217ec1df05f9 0xcc20b9c06902e6 0x1d0417586db0dfa 0x52198c025064a) (w 0xd8e01286eb0422 0x5ac32986030b15 0xf8413b89350cae 0xbac1b18331047e)))) (q (q (q (w 0xc943a08193035a 0x1a6012817300d2 0xbca0b9c085097d 0xb741ac82a906ee) (w 0x14e42a48547063a 0x129429e854d0a8a 0x6b41f086bb090a 0xd840a742dd804a)) (q (w 0x53e04183490312 0xd1c180889f011a 0x10bc1d787f507a6 0x23613e83af1126) (w 0xc7620184070be9 0x7fc44f8837029d 0x230c046830d092e 0xf4c3fa8347085e))) (q (q (w 0x1a61898069075e 0xb742a1408d815a 0xc4410a85410e7e 0x23417e882104fa) (w 0x236034809f05d6 0x5040c0886711bd 0x2341d7842f0fea 0x1a6189819300d2)) (q (w 0x1b0a046c2b90601 0x1c140464141853a 0x23618980690a86 0xa740d682eb12ca) (w 0x53e2a083e100d2 0x147c0b789570cbd 0x19942f68661056e 0x1a414e81ad0cba))))))) (q (q (q (q (q (q (w 0x53c18683090646 0x60601283e10626 0x60401283230281 0x1a40d682eb07c2) (w 0x5bc35a86508283 0x194c15b82370a3a 0x189c32b85eb0c96 0xc2418681410c9e)) (q (w 0x940348313029e 0x60621881bc8283 0x2360a0809f0119 0xf8414e81ad032d) (w 0x249c012808d00d2 0x15040a0809f011a 0x224a046c141013e 0x1c1424b41418502))) (q (q (w 0xaf4189814f032f 0xc3a034c069011a 0x76c0ee84630642 0x1a441c8294811b) (w 0x2582034c2870326 0x17820a7c7d70f5e 0x39427441ff80d2 0xa4c1e7421589fa)) (q (w 0x1aba149c13b0ff6 0x115436b42dd82d6 0x2354072816b05ba 0x17ec34185c50d1e) (w 0x42c35980190d12 0x2de2a780b7004a 0xc0c23b81730195 0x2dc09d80dd060e)))) (q (q (q (w 0x208205bc1ff0a9e 0x1afa065c27d0502 0x6941ce83731152 0x88404d82d11042) (w 0x153c065830f044a 0x2de05b825d03fe 0x37613e82851219 0x173417585830bb5)) (q (w 0x1b8c35d84850ba6 0x7cc3f280691106 0x1d9c063410b804a 0x16fa13ec8590132) (w 0xc62142c67d01ca 0x15ba168c8210732 0x9941b981031152 0x180a181c82105a2))) (q (q (w 0xb04181430782d2 0x199c2e283070a5a 0xbac34486370bf6 0x641108225016e) (w 0x32c187810b0d66 0x27c01281f304ba 0x161c2c140198a9e 0x21417883728217)) (q (w 0x53e0a782d108ee 0x53c149836d0da5 0xc3c110822504ba 0x2dc0f9801901ba) (w 0x1a43df401983fe 0x8ec01a843a816f 0x3762fa84ed0696 0x1afc222857f04f9))))) (q (q (q (q (w 0x2dc0d381a50fde 0xcd42d7414f8032 0x896079806a83ff 0x1cc212ec0cb1125) (w 0x205c417427d91be 0xaec1e988c3030e 0x53c1a483af016e 0xbf412e42938032)) (q (w 0x640a783af0526 0xda443688de84bb 0xebc3f9834906f6 0x9744178705092e) (w 0x2de00c80b7029e 0xad43f9885d088d 0xebc186891d092e 0x2dc03485350bae))) (q (q (w 0x2dc3f38019029e 0xa7435e86b88033 0x3940a486170dda 0x155c2f289150b22) (w 0x2400780130ff6 0xe7c1d383a50252 0x2630f81d303a2 0x52419780b10621)) (q (w 0x240ed81dd03b2 0x172c046839f075e 0x1a400c81d303a2 0x3e012828a8013) (w 0xca200cc0250659 0x9436f4069804a 0x2c6012832a811b 0xa4205bc025051d)))) (q (q (q (w 0x94146414f804a 0x97601286e683b3 0x8b2115c0250455 0x94114422d804a) (w 0x8be012822e8453 0x1ad2145c0250d85 0x9440e428d804a 0xa4601286ba851f)) (q (w 0x135a149c0250855 0x9426a42d1804a 0xc0e01286da85e3 0x210a183c02507f5) (w 0x9441e430f804a 0xc6601284928627 0x119a190c0250e71 0x943624323804a))) (q (q (w 0xcae01283908653 0x1ada196c0250915 0x944074331804a 0xb6601282d8868f) (w 0x1c021b1c0250831 0x943ea4377804a 0xe6e012857a8723 0x24021cec0251205)) (q (w 0x943a443bf804a 0xf3e0128898878b 0x1c7a1eac0250a45 0x9449d43f1804a) (w 0x101e01288fe87f7 0x255a000c0250001 0x94091440f804a 0x106601288d88247)))))) (q (q (q (q (q (w 0x12da083c025020d 0x9400a441d804a 0x10ae0128474802b 0x1e32012c0250da1) (w 0x11f405b41d383a6 0x8400d82068867 0x10de07285c4840f 0x11921fcc01d07f1)) (q (w 0x152a21fc2ab055e 0x2842a54445813e 0x2c410e8382888f 0x8f611e8485094a) (w 0x8ce11982ef0161 0xd7a177c2430081 0xf140de435f913e 0x118e39b80b0878b))) (q (q (w 0x2212233c09b0a95 0xd7a23ac0050aee 0xd7e1ec816301e2 0x11de22d841b1045) (w 0xd7e160817f06bd 0x8dc00c87370459 0xeac21e80c08903 0xeae1f1844a8183)) (q (w 0x1e403f87ef0abd 0xa943ca851287c7 0xec3cb84ed0982 0x179409c80c90bce) (w 0x1f2a21ec033050e 0x6b43de448b8ac6 0x6b43f385c6891b 0x171c1f186b28927)))) (q (q (q (w 0x1e3c3f843e3835a 0x10f42f685fb05ea 0xa1c0018005034a 0x6b42e383e30132) (w 0x6b42e38287005e 0x10f409d848a887b 0xf8c0d685c70132 0x1cdc20c443d8d66)) (q (w 0x17aa20cc2390162 0x1c74113443d887a 0x157a113c23b0ede 0x4042e343f587ea) (w 0xac04c448b835a 0x17c424588eb0f02 0x56c0d685c70bca 0x171c0d383e3091a))) (q (q (w 0x89c2f9448b835a 0x5f42fc82a70bea 0x40406f42278066 0x157c01d84ed044e) (w 0x2642f381a70056 0x124c2fb843d0be2 0x51c0d685c710b6 0x58c3ca851302ca)) (q (w 0x89e35983e30916 0x10f6040807b0abd 0x23b43b282831161 0x1542f288ef0132) (w 0x6b42e382270bd2 0x171c0d286b307c6 0x8841094227835a 0x88608887708427))))) (q (q (q (q (w 0xc7433084050bd9 0x14dc20285488507 0xf8e09685da863b 0xbde1db82f707d1) (w 0xede28980610b55 0xc72018c4310061 0x22ba141c2830142 0xc7603c800b000a)) (q (w 0x53a105c2910415 0xb7c1b9425584aa 0x9dc1bd86f507d2 0x5d407b813b11f6) (w 0xebc1cf83a10692 0x1d6a07bc42f0e76 0x4640868435082a 0xfdc07d859311fa))) (q (q (w 0x69c2d883df0b9a 0x18cc1ef85cd02ce 0x23ec1ae885f07b2 0xb5c10686310bce) (w 0x189c3f6862d0bfe 0x94407b863307ba 0x3dc31983df0b9a 0xf7c0d385cc85bf)) (q (w 0x189a218c0f70c66 0x1dfc31983dd05ca 0x189c16f843106d6 0x3de07b863307ba) (w 0x23d425288fd0f31 0x18bc1ba837b0702 0xa0c08c882f066a 0x164c1ab833b0bce)))) (q (q (q (w 0x3dc19d842f0e76 0xa4425240f78c62 0x46420b42df870a 0x10c648f85e68677) (w 0x1b9221ac11d0705 0x122e183820b0e9a 0x82a246c47d029d 0x225c17844938232)) (q (w 0x41608281a685e3 0x11602281930ad1 0x1b2a251c787085d 0x10ec05881f904e6) (w 0x90c11e82ef011a 0x10e437e84210806 0x7e608d81110d62 0x2c2177c0510285))) (q (q (w 0x8dc00c40b18486 0x90c43b80b08843 0xe9c1ba83c88163 0x129e3dc83e68793) (w 0x16aa25bc4710605 0xf742f54317862e 0xa8423244bf8bee 0x9840a144c1853e)) (q (w 0x10cc18144c784c6 0xc4c234443383de 0x3c0ea8253061e 0xf8439a8715025e) (w 0x7bc00c8329090a 0x2b4141412f835a 0x94e15c82b283ab 0x21603e80850955)))))))))) (q (q (q (q (w 0xace2ef816b0b8d 0x103215cc1190219 0x1772187c41b0336 0xf7c3df4469833a) (w 0x32234c4690997 0x1742006c37d07ba 0x5ac3be44d1834e 0x15f42cd85d089ab)) (q (w 0xfbc26a44d78ce2 0x2c432944d587ee 0x10e435886fd094a 0x69c32580fb021e) (w 0xfbc05480ad09ee 0xfdc3b884d707ba 0x2c625685d10066 0x2a427b811b0ca5))) (q (q (w 0xfdc3b884d707ba 0x1d4c0c740b18162 0x2c425f85b50066 0xf7432983f70ee2) (w 0xfaa0c7c16709ae 0x4041bd88e90426 0x193c256800d01fe 0x63c0a384d707ba)) (q (w 0xd6420b400d8ba2 0x13dc3e0823b0ca2 0x135c1ee83ef0076 0x1dc405884bf0232) (w 0x12bc1c140ff87ee 0x23a423b823b06ea 0x40c01c802d09ee 0x46407f80cf0c4e)))) (q (q (q (w 0xfdc3b8860707de 0x174405884bf0066 0x194c26b83dd0cae 0x135c1ee800d02fa) (w 0x5742e8813902ce 0x23b4063400d831e 0x69c09c86070206 0x174426b83dd001a)) (q (w 0x13dc3a981f8801b 0x24cc05380a30c96 0x43c35884530e86 0x15b4302864d0232) (w 0x12fc01983f70ee2 0x134407d800d0b6a 0x194c26b83dd0162 0x17440d284d707ba))) (w 0x1b 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,869295341987176495),(3,1026919682631073927),(4,133605495619799),(6,133055537864827),(7,1540279456911474758),(8,61578490273863),(10,1116993321895460961),(12,1585337444088873040),(18,316949526759176625789826744368),(19,13356040359),(23,8929210537654112149638),(24,1116998272919207993),(34,14362787926),(39,8929206035155875692742),(42,14429921343),(43,116560246309013),(46,626472924476817990714052501698),(51,981868841540862042),(52,1585337444088905816),(53,1139547611231355057),(57,100616656593031),(58,8412683683694915035271),(66,968374535333167216),(70,1585329197751664657),(72,118211594363033),(74,12214730815),(75,10035970054809536544776),(87,1253488),(89,1843312),(91,1540279456911376406),(96,4317051569788936413202),(98,873790146729820294),(99,873792345753075846),(100,873796743799586950),(101,995413729444692162),(102,26643038242),(104,986406528176251014),(105,12886352016),(107,2064613),(109,1134990673343619127),(110,3894579209321898417172067467517990),(111,1026919682631098536),(113,117660630597718),(116,11275657350),(123,9335174016364390080590),(126,54979474055202),(130,1026923531458715816),(131,136352395354240),(132,130304007536784),(133,1364652816010543183),(143,119859250684006),(145,316949526463988175018479968273),(146,133605428519127),(147,14765744267),(149,93694038682141518159069203),(151,1427402878581053886363715346576541825901019159),(160,76473561110661092758724764),(161,1089971177462849682),(162,1089973376486105234),(164,14497276099),(165,1103514962096447634),(167,1540278906820018198),(185,972895730502393991),(187,139103053766768),(192,792356585258758943291015151664),(194,136902151110825),(195,1121529912039489715),(197,1116998273120780440),(198,2064577),(203,1139532215182966941),(204,76473745663674069454094493),(213,6711361570),(214,516155),(217,12483739711),(218,106114751758504),(223,102262836715622),(230,990912328974655622),(233,16376553667),(234,1843329),(235,2596428235152164041324071425015822),(236,1540279456911474710),(242,123709354041488),(249,2064609),(250,139104932790485),(253,972895731106586825),(254,842273745699758214),(255,1589895470011703334),(256,138552894742666),(257,136903225057464),(259,8560262142083443318919),(261,4722915957762473525296),(262,139104932954293),(264,118761685377159),(266,819734300173066256),(268,139102918893680),(271,119860794843274),(272,1360121175547887630),(273,1135012666797334575),(274,1139547611231297705),(275,12885426239),(276,1504246261309063238),(277,1504246261309063182),(278,1504246261309030414),(279,1504245711217672206),(281,12987084341976249262157),(286,15200693639617891115056),(287,981890284366291008),(288,102262836715598),(290,8412728724089973784721),(291,968380584526274698),(292,12885426192),(293,15034097808),(294,13577348635934797389872),(296,1532077),(297,9335065932174034919618),(298,12618090910408099020822),(299,1139544311555875029),(300,916112505736416197344424771618),(302,1020099166546597742856454520880),(308,75264044968212307621019794),(309,1089988771796639890),(310,316949526094864129164793167886),(312,9335173998771600531624),(314,119859250684016),(315,119859250683982),(317,133055605555339),(318,76473745663674068514472104),(319,9150688575523980214422),(321,1572993),(322,100063074705447),(325,4722915975356673097790),(326,36574175471427284195803161),(327,38690127512476085635137558),(328,227057742069822),(329,237503102533694),(330,133603750527158),(345,9150449853946866901047),(346,9187505488733838868674),(347,8412692696941886718105),(348,91278068637833224842985510),(351,8264848476690272755769),(353,9187505493132019597506),(356,12322934001327489499150),(359,1843302),(360,230906032767038),(362,1121530462131069129),(363,626472924218563573681246240962),(364,36574175493945280184918033),(365,13651694112460438921266),(366,8539496120686536751460355525763110),(367,38690127742186056587919408),(368,120410079993939),(375,1089987120515678387),(376,38690127755702902918201394),(377,13577312604388730871887),(379,139104932815061),(380,16912924735),(381,9335169523761758757043),(382,1008927827197239452),(384,9335079445721964413122),(385,235304079278142),(386,3481903),(387,233105056022590),(389,1612380482799722566),(391,1072093252290401002710112796719),(393,8296332496021207130562548075782162),(394,34156139337732942140547119),(395,13577668429443907780662),(396,1504253408134668358),(397,100949106403997718168330257),(398,12282126480),(399,12618090910408166268950),(400,12323397936965059477583),(401,55497297287835200326191574136708972610),(403,111225344855148633803726895),(404,4722915975356404596798),(405,38690127755702903992107070),(406,4464634540575601393744),(408,4464634536726706651192),(411,4206303541455053012998),(412,13872496542762679066649),(413,316946806048744554688426737711),(418,1441237647028060207),(419,36574175471427282584936465),(420,1139547611231699126),(421,105562780344367),(425,1139547609419407541),(429,8929210522810436378758),(431,1121514516997415062),(433,4722915975356673032254),(440,1094495120068665522),(443,198094285300995605387404460046),(446,1089970077414260850),(447,767558189680284468151704805398),(452,62480977221478982315131242146811019302),(456,4169432588351825117201),(458,139102919409821),(461,549505679355207728),(462,4501550542872262606910),(465,36574175471422335386771481),(468,117660629655616),(469,2495018661804578811491340968804410),(470,111225898279994891748900881),(472,75264598415574913496293576),(473,1121529912375025817),(474,36574175471422335386845231),(475,7084369463005371957271),(477,1026923531660058792),(478,9298280542510085734567),(479,4501550542872531042366),(482,5131766576529663107396311068377136),(483,106665178751110),(484,931042139757982528365619109953),(487,38690127512471687051690022),(488,1008906378531954727),(490,38690127697123120131727374),(497,837732760126152755),(498,2064537),(504,255041945181199821217651351566),(506,7084391977708732596288),(508,1089990971020664967),(509,12987624804170586660956),(515,4501550551666811920431),(516,1751936541212688390),(517,316949223900415307494430392345),(518,91277699689437103546294314),(519,316949526759176625790363615288),(520,26039058466),(521,27448344610),(522,3449143),(523,316946806048744554688426737712),(524,38689205310393034637189134),(525,3547439),(526,38689795660256485415977008),(527,3481873),(528,12987084350772745011279),(529,3547409),(530,3547417),(531,1837536275583418426),(532,1116958682111197208),(533,38690127742182208834232382),(534,108202661326189092844003375),(535,1139547611231617208),(536,1116998272918601785),(537,316949526094981240349438492694),(538,111225898279994890608189457),(539,1135007168568090663),(541,2596428235151315378489095767769102),(542,968379483135492160),(543,123314123386405014953541657),(544,100615448510550),(545,1116976276981882958),(546,16241926258),(547,16242188402),(548,3547447),(549,14315123807345938333762),(550,3350841),(551,1531947),(552,80273610948675),(557,3547457),(558,9664471121),(559,837753101829955608),(560,34156139369243293977493518),(561,1508776250423607376),(562,15052993570294320398402),(563,16241598578),(564,16241868923),(565,15638003879),(567,3481935),(568,3514703),(570,118209782136979),(571,8782736489774992637549300444160014),(572,3449175),(574,3514711),(576,38689795628726339617996814),(577,9335151504965538259138),(581,2596450523211174855419866108117040),(582,1932092074401251350),(584,873801141846098054),(585,38690127742164614903169071),(586,67707852753721205614714937),(587,9335079443521531822237),(588,2941263),(589,3481959),(593,626472924476817982466171535513),(595,1139540460647653546),(596,9335079443522806939842),(597,80273610948720),(598,138554707230843),(600,1089991520709853330),(601,3449203),(602,136902151168176),(603,184176788586558),(604,75264635291046463315312792),(605,85771705991302),(607,1089990969476997184),(608,123314123386405015691821122),(611,8080642294215360282803),(612,100614844530774),(613,12483256435),(614,34155733486843123370377230),(615,15033966688),(616,133055538086011),(617,100949475365906288218857546),(618,37178933357979900538388518),(619,133055537700978),(621,316947410474810426097557692478),(625,12322929497728398778385),(626,31737992514565309171515426),(640,981886983012835344),(653,105563317329944),(663,9003105606939157643476),(664,1581102),(680,1089990971155439762),(681,864771402066083903),(687,864771402066083904),(690,1026919683100868776),(695,138548264124550),(697,873799495061913738),(703,118211594018951),(705,1585329197751697487),(708,9335074939373289644235),(715,1094495120403849355),(720,12885819455),(723,1089994267609227360),(729,9150404794861318774800),(733,9187505493132153921730),(743,8265105217604838694970),(744,133055538217083),(775,316949223900487379383126261798),(777,864790096045735999),(781,139104933011676),(798,16912957563),(799,864770297587687439),(840,1094495120471548102),(841,1008885488952279089),(842,24428519500),(843,105562780868657),(844,12322934001327489499206),(845,196819561537603),(847,1228815),(848,3383655),(849,2941249),(850,1117015860474355808),(852,2629935),(854,3449209),(856,3383599),(857,12886392895),(867,100065222320144),(868,79171683098705),(869,3689727158896883679266),(870,3023183),(871,111225640025575111036100625),(874,59930095222818),(875,1441214007528063023),(876,16308986003),(878,100617260548135),(880,12953534527),(884,8965991420966902775942),(885,14429905038),(887,7158178974346414997638),(888,118211527385238),(889,1089973926577488018),(891,995401077208334400),(892,1121523864993988761),(893,1139547611231568050),(894,3514721),(895,2892097),(898,2072805),(901,3383607),(902,2629943),(903,38688024552122086167093270),(904,2810167),(906,3383639),(907,133603012305043),(909,102262836715632),(912,76472970792326687528386754),(913,9150593984536427307062),(914,2892119),(915,9150593972441799458873),(918,1094500068475199638),(919,1139547061408858292),(921,139103322202322),(922,3383631),(925,1139547611231748312),(927,16644833409),(929,11806425149669825175577),(930,1089990963436904531),(933,842274297670213779),(934,3481969),(936,12550856851),(938,1794243),(940,12550873269),(943,1117015867252408409),(944,450396248902615046),(945,133605428519125),(946,968374534997680271),(947,12550594707),(948,1026923531458674856),(951,12322888959833724805134),(952,507950),(953,113643749955257344559865881),(954,14161502355),(955,13208332681418425950255),(956,8264825944947636494359),(960,873801144329126022),(961,111225898279992691517685777),(962,16979501165),(963,9187505488733100589209),(964,34154552728568326877552662),(965,139102919475357),(968,14362878038),(969,16980344941),(970,1253439),(971,963875878675734592),(973,9664208945),(974,79169199677487),(975,100615448510510),(976,100949475365900790123339790),(977,133605361377482),(979,3449191),(981,118211594215559),(982,100954456171466420648599599),(985,118211594494102),(986,1094502817254269129),(987,8412728726839155589314),(989,1013431425078870080),(992,133055537700942),(993,136903694032953),(995,14698561675),(997,100617260548230),(1003,1094477526070509718),(1011,16308986039),(1012,1094495120471548054),(1014,16980336845),(1015,1532043),(1016,139104597319899),(1018,136905573990569),(1020,968389926616694843),(1024,38689205292383034577305622),(1025,38689205292379186219532358),(1026,16980345005),(1028,15101288653),(1030,1116978479696191577),(1033,1585333595798102089),(1036,14765744203),(1037,13208413754460270772294),(1039,76472970792329437045653698),(1040,972895731106513090),(1042,9187577552375861928136),(1043,1121520017039089872),(1045,101167352135848),(1046,14430126230),(1047,139104933011692),(1048,1139547611231781084),(1049,1116994970424639603),(1051,8412683683694915371161),(1052,13087727702),(1053,26599578134329822517215302),(1058,1523775),(1059,490943492311810114),(1060,61146942257473754413815136910865662018),(1061,118207567044679),(1062,1139547610493149365),(1063,139104932823221),(1064,9335079442422691332290),(1065,1941691),(1067,12550856885),(1068,14429569159),(1069,842273746773524627),(1071,1121523865061089449),(1072,819738700903989271),(1073,12953534522),(1074,138550680191039),(1076,626472924476854024459007885506),(1077,12550815883),(1078,133603213615274),(1079,133605831155925),(1080,10268860558),(1082,1103514961828012178),(1084,15975159617400802197518),(1085,1026941126128058568),(1089,138553096355963),(1092,1094498968963571890),(1093,73450582456316567458594962),(1094,8265118731706551206032),(1095,5387070839942736633895),(1096,8929061901821495361670),(1097,9335151502766045298844),(1098,15369437304),(1101,11437499272096421175334),(1102,12953501750),(1104,11843088949288446083110),(1105,15033171984),(1106,91276814245717717129936913),(1107,14430036103),(1109,108202698242195238399959087),(1111,82473036890246),(1112,873796743665369222),(1113,123157516910655),(1114,8929061902373466046632),(1115,7158178974346951868550),(1116,1117015863091470423),(1117,1117015867252736089),(1119,963853889651286094),(1120,6752183951195412414550),(1121,1049457474863251650),(1122,8929061902373466046630),(1123,255044967790932805512935759894),(1124,8560298174177856389209),(1126,100062068351030),(1127,1139532216457936950),(1128,16912146503),(1130,138555109023849),(1131,1008885488952279121),(1133,846818694760842776950768074774),(1134,12148154512),(1135,124806650757288),(1136,8412557571359201657000),(1137,13872496542763753201720),(1138,1094495120471548039),(1139,1026923531660001448),(1141,68915671629080378624761991),(1142,101167351849095),(1143,968376736571383955),(1144,13208413754460270772262),(1145,968375087236694151),(1147,100615448510488),(1148,1532016),(1150,100060793004071),(1154,1597596),(1155,1116992771199459367),(1156,133603213631661),(1159,6863017558368784269427),(1160,13208337187768711438383),(1161,1135030265761964121),(1163,13577312602188029632529),(1164,1121529912375124149),(1165,74962330049162661013184601),(1166,139104933011629),(1168,139104060399773),(1169,864793391291850816),(1172,101167352037529),(1173,79170072092719),(1174,138554706968699),(1175,981886983549706264),(1176,79171682705455),(1177,1089990966792642584),(1178,981886985562972214),(1180,1135024764042879065),(1182,684603224963620951),(1183,981863889644150799),(1184,91281942809888468580556838),(1187,8965959893569615552647),(1188,968389380955103382),(1189,138544975323215),(1190,1094495670428688586),(1191,102816753836183),(1193,968389930844643440),(1194,133605361377430),(1198,963853890657984601),(1199,106115221594256),(1201,14429904911),(1203,133605361377419),(1204,1116971880478531599),(1205,12215066687)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577967,get4 s2577967 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577967 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x135c1ee80670131 0x362e887ef001a 0x193c2e8810111cd 0x15ca033c4d707ba) (w 0x181c033878101ce 0x17443f784d707ba 0x702033c5d1034e 0x4641e240b1836a)) (q (w 0x33e1fb83ef046e 0xfdc3a186a90571 0x57611b828c81ff 0x2a4325810b1281) (w 0xbac07f84bf015a 0x3449983eb0f82 0x1dc407284d101f6 0x194c03385b507ee))) (q (q (w 0x42e26b83dd095a 0x13dc35884a50759 0x192c08a8121021a 0x12fc05681c10162) (w 0x194c085837501fe 0x1dc41f7865101ca 0x16d4006893307ee 0x134408080fb00ce)) (q (w 0x362e884d707ba 0x1f02033c7670131 0x340b384bf019e 0x194c25683f70ee2) (w 0x8b2058c4d707ba 0x250411d8783069a 0x194405584f7127e 0x1ac432983f707de)))) (q (q (q (w 0x115c3a684530e6a 0x2c432581670dae 0x1dc425f86530232 0x135c1ee800d07ee) (w 0x27c2a0400d8f82 0x3626b83dd001a 0xe22058c3590ca5 0x33e1f7849f098a)) (q (w 0xca207fc2e90019 0x411b82a50aa6 0x182c05084ba8217 0x110447b80c90216) (w 0x182a085c79f0272 0x42c1418403015a 0x3240e881cf01fe 0x32430b813b0272))) (q (q (w 0x4e406485ff0272 0x7bc12a40ff80fe 0x4860d882268217 0x63e219874503b1) (w 0x6d614181210605 0x3fa0fcc95d0cc1 0x88c34440ff8fde 0x117446b86608427)) (q (w 0x3ac11288c48447 0xe261f0864a84ab 0x37a1d6c23b0459 0x2da1e2c0ed0eb2) (w 0x14c4113445d80c2 0x18a20d7c1af036e 0x4841f98001015a 0x6bc2c98121113a))))) (q (q (q (q (w 0x6be07f81628003 0x1b5a1f9c01f128d 0x1a224fc3f71142 0xa8c00c44ad8546) (w 0x57e0d7815e8977 0x5ca0d7c1e1103d 0x57a0b9c1eb056a 0xe7a25fc0e702fa)) (q (w 0x14068439f875e 0x10360db840c81a3 0x52210c4030841 0x79c24144c587fe) (w 0x7f600281fc83cf 0xae211ec4030479 0x7a40d742b98362 0x120e0a48820835f))) (q (q (w 0x20a4c1491185 0x100c20e44d1918e 0xec60f083b0883b 0x105a065c1e10195) (w 0xff40124417880a 0x37611380dc804b 0xc3a19dc4050675 0x100416e430f8362)) (q (w 0x10060d8847685bb 0x79a202c3c10989 0xff420741e783b6 0x7a60f483b087fb) (w 0x32a136c1b704d9 0x100c24040cb83ba 0x9c60ba827083bb 0x11d21d8c4030855)))) (q (q (q (w 0x1dc1af407d80fa 0x6c60d8833a80ef 0x30219dc3ef0ee5 0x22c0aa82790086) (w 0xfdc030816d0676 0x11fc2248425054e 0x102a021c715097a 0x1cfc083408b86b2)) (q (w 0x1c143b440c1815a 0x3040bc8254820f 0x12d4060425581aa 0xd7e01a84fe84f3) (w 0x1ac12a82711169 0x229212ac0c102f2 0x9e2207c4f90d26 0x215c082425584aa))) (q (q (w 0x9e412a815f01d6 0x3040bc83c1112a 0x12dc3d040c1831a 0x14440b785de81d7) (w 0x99409f83a4820b 0x5e615985a8827f 0x16fc2fa816b0d0d 0x9960b7828c84ab)) (q (w 0x17e4289815d0be9 0x9e62f685e70be6 0xe8a146c3b10d0d 0x18c428c86350886) (w 0x5b40ae42b38c5e 0x109621b868282bb 0x18c2215c1ef001d 0xf7c2e040118022)))))) (q (q (q (q (q (w 0x1e4407144378b52 0x110e38284a881c7 0x175a23ac3af03a6 0x7d223bc64f07c2) (w 0x125c18088930502 0xebc0e9847508ee 0x51c46f428188d2 0xd22180c39f0df6)) (q (w 0x9f4234817506c2 0xb0c217839f8fea 0xebc0e982fd06f6 0xa040f181df08d2) (w 0xe0408c877085fb 0x3c0a781f9076e 0x1274350847d094a 0xfdc1f781ef069e))) (q (q (w 0x3dc1a483350a8e 0x9f448c81750306 0x1ed418080e3049e 0x1cec21787f506ae) (w 0x3de0f18469075e 0x1c5424280690a85 0x184292406987de 0x10ac0ec85bd0307)) (q (w 0x1a6127853d00d2 0x11a406a884d0602 0xba2180c2f505d6 0x5f41a4836700d2) (w 0x38c25c830104fa 0xa7416582bd040a 0xebc175837b01ee 0xdd414081e308d2)))) (q (q (q (w 0x11a441782fd05ea 0x78c1cf819880d3 0xdec1d781d30502 0x3de234882f00d2) (w 0x3dc15e83610a5d 0xebc417806905fe 0x1a614081e108d2 0x3de2fa82370bcd)) (q (w 0x234407182bd0d21 0x74e441846903da 0x176a034c0690c79 0x1a417241e1846e) (w 0x35c3118787041e 0x16ec44141e39106 0xb32102c0d70c46 0x78c14382050ec6))) (q (q (w 0x78e23480691106 0x816441806905c5 0x11ec23784d30d11 0x93c40c86370856) (w 0xb1c333829d040a 0x78c34180691106 0x253410782b483c7 0x1a423481e301c6)) (q (w 0x78e06b86231106 0x8c4199894b0ccd 0x8240f180690452 0xcc04b42818c6e) (w 0xccc3b8834b0a0a 0x199c06080ab0132 0x18415280870b8a 0x11e40a7800f00b2))))) (q (q (q (q (w 0xa04239846d0846 0x78c09280e307ee 0x7ac0e9824f00d2 0x188c234820504be) (w 0x14b444180d7041e 0x1a0c1ab830a810f 0x78c0bf83d902c6 0x30c0e58336812f)) (q (w 0x1dc4341842d03c7 0x25c2e2806300ca 0x11e43d3814f00b2 0x74c043828108da) (w 0x814127825f03d6 0x38c06b838707ee 0x11a40348623024a 0xb944418637041e))) (q (q (w 0xc8a043c0691106 0x25e1148217038e 0x11a4034861b010d 0x18bc126863480d3) (w 0x21e1f78383046e 0x35e21087250855 0x1a42ef83e10cad 0xa8c47280e2829f)) (q (w 0xd640eb41d3853a 0xd408d83f083af 0x13a401a87a0840b 0x8ba10bc5bd0b7e) (w 0x1fd2114c30708de 0x186c2fc425f875e 0x17d41fe85f28503 0x97c13e42bd847e)))) (q (q (q (w 0xb1e11d843484fb 0x14da166c1190705 0x5b40b785330182 0x18d4146866485fb) (w 0xc063d18008851b 0x14c047814d0321 0x1e40b280ed0182 0xbf428340538e2e)) (q (w 0x3b6031812a811f 0x1c54385837f03b1 0x53615183288257 0x17ec37b82530665) (w 0x6462f682d30bca 0x3ec3b8826d0be5 0x89c14185ab034e 0x9b604c803307ba))) (q (q (w 0x1bba17ec1010789 0x9b41fc85e50056 0xae04c82d3070e 0x1bac00f87e706b5) (w 0xc2e2f883ba84db 0xb6405d83751241 0x7ac3788191064a 0x1fb40d785f50696)) (q (w 0x5ec2fc85130bf6 0x17942f8830b02fa 0x89c3b8816302ca 0x20c42d876509da) (w 0xac0d341658dd6 0x17dc0b2802b8bd6 0x17da0b2c0830fce 0xae04187e70056))))))) (q (q (q (q (q (q (w 0xae015826d02c9 0x23bc09c82fd0351 0x59400f802b0abe 0x442015c6eb0be2) (w 0x89c239841b0696 0xeb42fa416581ca 0xfe0f7803f02ca 0xea20b2c2c90be9)) (q (w 0x118c116417b8602 0xbac019828302f6 0x5ee2f684ed0472 0x13b40bd82090831) (w 0x17b417580330506 0x646374837082f7 0x17a415184cd0be9 0x9b62f8804d0e5a))) (q (q (w 0x17a40b284990859 0xb2621e872c82cb 0xe9419a85f302ca 0x17e413680530b56) (w 0xba4104819100d2 0xe42af877104ce 0x17c4113817b0076 0x17b417580330bca)) (q (w 0x5962f882c880a7 0x89c14187970451 0xba4104816502f7 0xec01c855f04ce) (w 0x14c0bd41918066 0x1eec10485e70066 0x1f9c034422985a6 0x8140eb85ab0bf2)))) (q (q (q (w 0x17d41a5823b01d6 0x17cc27682270506 0x99c2af87710076 0x89c11482e903af) (w 0x8a62f385e90066 0x89c11481d705c5 0x75e2f385e90066 0x75a029c2f500a5)) (q (w 0x3ac2fa41d78006 0x3ae11385e90506 0x11c411682390ded 0x5ec104830305ca) (w 0x89c14180330f2e 0x179c0c884ed05a6 0x5962cb816482f7 0xb94029c0530bf5))) (q (q (w 0x5940bd85e7005a 0x99c02982e2805b 0x179c0eb802d0abe 0x13b2016c16502f6) (w 0xde4418403f807e 0x10ec1ac85f904d2 0x17d41a580e50476 0x8fc1f985fb0b56)) (q (w 0x17cc2f882830066 0x89c3b880050bce 0xb4004803b09da 0x15fc010801d0532) (w 0xcc1a583d480a7 0x89c3b885f30506 0xa02029c0530076 0x15cc0b385fb057a))))) (q (q (q (q (w 0xa7402985ab0fae 0x179411380090532 0x7c010801d0006 0x8fc0754053805a) (w 0x17a401f85ab0fae 0x179c3b884ed00a6 0x89c019802d0076 0xb600f85f3003a)) (q (w 0x21b42b282250309 0xb0c25c403f834a 0x14e1d784a3085e 0x197a075c2390651) (w 0x59632086810976 0x82a0bdc7050cf5 0xe8c28f41918f36 0x89610d86d483af))) (q (q (w 0x174a114c1190839 0x9c14c42698712 0x484245839c804f 0x1082136c1190372) (w 0x88a140c6d70dfe 0x120a118c231104e 0x24f432f41fb83f6 0xb263668782857b)) (q (w 0x16dc28f840b0cc9 0x48406085c085b3 0x18ca17ec5a3036e 0x1b5c22c86fd0842) (w 0x11142fb816f0b46 0xc0629486850562 0x19c42be8413084d 0x1a2c034819305a6)))) (q (q (q (w 0x8f4365430b8602 0xa2c14882ab055e 0x19c430c857d0232 0x14a414185a305fa) (w 0x104a191c4450bee 0xc8c34243378afa 0xec4319430b8616 0xa4411e8413087e)) (q (w 0x18642be86850232 0xa0c2d182fd0ce2 0xc8e22285f70a52 0x201447581cd005d) (w 0x57c17586730d1a 0x217a017c16700d2 0x2014210837d053a 0x1a341ab86fd109e))) (q (q (w 0xbf436b841708b2 0x168c22285f70232 0x18cc175802f046e 0xabc1d5402f8d0a) (w 0xc9c210821d0556 0x11142fb86710c32 0x1d3437e86330b46 0x1a143a1845708b2)) (q (w 0x1a40c9802f0b82 0xc04345830b0646 0x17dc29485a305a6 0x8d4232402f888a) (w 0x10fc145832905da 0x73618186fd0466 0xbf430c8671066e 0x3431986550506)))))) (q (q (q (q (q (w 0xbe2228529005e 0xbe01784470cc5 0x2de0f782a3016d 0x82417584630455) (w 0xba119c2e905c6 0xdac1f5402f88ce 0xa2e0b68156846b 0x582155c2a708b9)) (q (w 0xb241d642e382fe 0xbb605085068593 0xba17ec2110079 0x222401743018692) (w 0xc8e239822c8617 0x20bc1a48369007d 0xfe12887050182 0x2b41ed82e90281))) (q (q (w 0x61407980f506d6 0x30408381a705de 0x422079c3e7013e 0x3540a381c10152) (w 0x3ce1f381a501e6 0x14009800b1161 0x3cc05481a510ea 0x4e01f82510182)) (q (w 0x4c01fc85307d5 0x146447e808a8027 0x18c42d8862f0c6a 0x19841ac82d88117) (w 0x1cfc33283d10cbe 0x149c03085be81e7 0x137c367852481eb 0x1b3c27441078a56)))) (q (q (q (w 0x41c03085c30b7a 0x1e14043410981ea 0x16f434089310676 0x200400881ef020e) (w 0x121c3a686ad0212 0x88c19480190912 0x1dc407980a90116 0x1cfc45d80c1008a)) (q (w 0x16f2045c0ad0026 0x2182079c59f036e 0x1cd407984d10636 0x8dc05484850d8e) (w 0x445980950842 0x22ec06080450116 0x16da009c013015a 0x8e4400408b8ef2))) (q (q (w 0xffc00c410783de 0x4e05280128213 0x1cba0a0c3a5005d 0x100c2a14147870e) (w 0x616141809f0a92 0x93c19a838f0281 0x6160ea81848283 0xb7a0eac23b0409)) (q (w 0x1f9c0064205830a 0x85401a88fc8507 0xb7e1af863085b3 0x512130c261005d) (w 0x4dc0174145870e 0xc6e1d0802e826f 0x6f2193c399005d 0xe1c0a141bd830a))))) (q (q (q (q (w 0x660c280188287 0xf2a19bc3af005d 0x6141e6433b830a 0x9ae1c3826a8693) (w 0xe0a133c267005d 0x6141c0434f830a 0x4ee09d802e86b7 0xe1209ec13d005d)) (q (w 0x614400435f830a 0xdc60c2880286cf 0xba147c185051d 0x1f5c017437b9062) (w 0x13e1c3804e86fb 0xa4212bc257005d 0x6141494291830a 0xb460c282d08527))) (q (q (w 0xc1a181c1850605 0x20bc0174307830a 0x17602e802e86ff 0xba1c0c18509b5) (w 0x222c017438390de 0xe261c38890870b 0x1c3a194c1850651 0xe1c1de438f830a)) (q (w 0xe7636c802e8733 0xcaa1cfc3870de5 0x6143c1432b830a 0xe8e472802e8743) (w 0x102a1b1c18506c5 0x21a401743a5830a 0xebe484802e8757 0xba1ddc72d005d)))) (q (q (q (w 0x10bc01743bd8c36 0x6660cc802e878b 0xf3a035c06b005d 0x6141ea43cb830a) (w 0xf3e0c283fa879b 0x22d21eac1850c1d 0xe1c13f43db870e 0x48e0c2812284ff)) (q (w 0xba1eec3871259 0xe1c2d343ef92aa 0x7a60f4802e87e7 0xfe200ac1850029) (w 0xe1c48d43f9870e 0x26004802e87f7 0xba0c0c1850301 0x61406e43fd8fce))) (q (q (w 0xffe48e802e81bb 0xba16ec2dd005d 0x61c0174295852a 0x9ee1c3827a830f) (w 0x1002105c1850415 0x1cec0174401830a 0x102e0c284328807 0x12b2097c185025d)) (q (w 0xe1c0c74419830a 0x494017418f830a 0x10761c38550824b 0xbc2006c3870019) (w 0xe1c25842f1830a 0x9f613e802e884f 0xb1a217c387086d 0x97c01742c7830a)))))))) (q (q (q (q (q (q (q (w 0x74e0e9802e84bf 0xba219c967005d 0x14c017413f827e 0x5960c2816480a7) (w 0x64221ac1850925 0xb40174191830a 0x9b60c2826c805b 0xba0e6c1850399)) (q (w 0x61416644378fd2 0x52e1c3814a859b 0xbba119c1850465 0x61407542ef870e) (w 0xb260c282c881d7 0x41a0a6c1850299 0xecc0174107830a 0x61634b8220805f))) (q (q (w 0xb341af821d09c9 0x19d430e85810e9a 0x3bc1ed421d8232 0x4f4026804b0126) (w 0x51409c815b0266 0x1bf400c404b86a6 0x4ce06a827081df 0x16fc0b4812d051d)) (q (w 0xc209ec5f50a4e 0x11e4168415b814e 0x2842994221863e 0xa3e46785c484e3) (w 0x13da166c9110be5 0x1bf446d831f011a 0x34016408d88fa 0xeb41a685f2863f)))) (q (q (q (w 0x81420d8471030a 0xd2c11382930606 0xd4e276823b0b1a 0x109c104844f06ed) (w 0xdf41a9800d0056 0x7c00e8033044e 0x13b411d858d0696 0x2ea015c5e70076)) (q (w 0xb9414c8075065e 0xddc1048395084e 0x69c2fd80fb0fda 0xc7c01682270be2) (w 0xd2c010801d0066 0xec276823b0b1a 0x11bc183401d8bce 0x741e685f2805b))) (q (q (w 0x16341a580330b56 0x761fa802b0076 0xe14185804d0775 0x13614781248057) (w 0x9c42db82370b7d 0x16dc14e83290b62 0x27c359407584e2 0x6aa03ac0750a66)) (q (w 0x16e403a828f87be 0x12cc16840758aaa 0xc7e01a84008617 0x6f2110c00d0441) (w 0x1234181432f82ce 0xe16489868e86a7 0xf2c14982d910f1 0x7ae0bd81ea870f))))) (q (q (q (q (w 0x1eda15bc17b056d 0x5ec41243b382f6 0xb0e0bd82c28777 0xb5a003c17b000d) (w 0x5ec15a42d782f6 0x1760bd805c856b 0x20da1e5c17b0f0d 0x5ec43d43f582f6)) (q (w 0x10f60bd87208877 0x91221fc17b10a1 0x5ec470424582f6 0x111e0bd88ea888b) (w 0x6621d5c17b0755 0x5ec06f419982f6 0x5ce0bd817281bf 0x14a13ec17b04f9))) (q (q (w 0x5ec015405382f6 0x5ee030828a8057 0x57a145c2eb0779 0x36606c8175088e) (w 0x5d60e581c50eed 0x14e207ec0fd0819 0x1a6430484478142 0x17f40ba849d08e2)) (q (w 0x163c0e381c50c22 0x2ac30441758c2a 0x2ac277444f89de 0x1a6401a844e88bb) (w 0x113e0e381c5045e 0x49222ec23b08b9 0xbfc29c446385ea 0xc2e185839688cb)))) (q (q (q (w 0xe5e0ba83fd0b59 0x12941af845d0bf9 0x71440d83590d42 0x178c08c86110396) (w 0x163c0ba85ad0182 0xbfc1de861c88bb 0xc1c24d85391036 0x18840d681cb038a)) (q (w 0x18441cb85c9033a 0xa941b8419d8c2a 0x71c0e28609046e 0x180404d85150c2a) (w 0x16b42fe85390dd6 0xb2223c44702ea 0xcc11783e1035a 0x71c0e285fd088e))) (q (q (w 0xe5c2e4819d0c0a 0xf6402a81bc805b 0xe8402083570112 0x16b406085e3023a) (w 0x11cc211845b02ea 0x7141178735094a 0x187430a829d038e 0x274277823906e2)) (q (w 0x1bac04d80330a2a 0x5d42d681c7038a 0x8e415883708113 0x14540e381c50112) (w 0x17f404e84ef0136 0x8e404e84ee8113 0x7240e381c51076 0x6762fe80890c02)))))) (q (q (q (q (q (w 0x674152809b0a29 0x22630480890c02 0xb40e481cb0615 0x2260448538833b) (w 0x1e9c1aa80830db9 0x7140ce82d10252 0x184406081210396 0x6760ba85ad0b1e)) (q (w 0x94c0fa817308a1 0x1174232861d024e 0x2243f680d10386 0x340ba85ad0c42) (w 0x34630a802d033a 0xf0c1ab83d30c39 0x1e9c007869b053a 0xcac168847d074e))) (q (q (w 0x7240e581c50606 0x5d42d680c10242 0x18042c78611005a 0xcbc10140d181a2) (w 0x7d423981eb08b6 0x18741618333089e 0x188422e880908ca 0x70c068800d0bfa)) (q (w 0x4640908089005a 0x16b406085e30c2a 0xcb2016c58f02ea 0x8dc1ac80d70716) (w 0x34612288268113 0xa3a003c4bf000d 0x26206bc6790b0a 0x67604081758076)))) (q (q (q (w 0xde41b4825703d5 0x341b6813e8387 0x4fc04080c6827f 0x10e20e2c6170206) (w 0xec089822301de 0x216433083f70066 0xfdc3b880fb050a 0x71414c83b3053a)) (q (w 0x185c08180c703e2 0xee14181df027e 0x70c2a4819707d5 0x34344803b0c2e) (w 0x1a240ea85c48077 0x3be31b86830a0a 0x2c002809d115d 0x104c0e6413f80f2))) (q (q (w 0x18c42188434832f 0xc5c05c83d08387 0x16f40128359046e 0x1d3408889070736) (w 0x70c08c8307060a 0x7160dc84350062 0x9411b80b90b6d 0xc408c85c30b7a)) (q (w 0x2e401841c78372 0x9cc10e41c98372 0x1c9c14682370b06 0x16cc0e384070392) (w 0xc1c21a81c5006a 0x6e40e183030dfa 0xb401b8408838b 0x6540d085da806f))))) (q (q (q (q (w 0x104401b811301f6 0x55c0a98129008e 0x15e42df828504aa 0x10540e181c50cda) (w 0x6e4183830505a2 0x65606085a08227 0x25ac28681b70a1d 0x6e604f88648343)) (q (w 0x6e20dbc1b70b85 0xcc03341b98182 0x69426381430466 0x405482230366) (w 0x257c06080ad1166 0x22c20e1c0550152 0xee40d28143000a 0x1fbc188889303b6))) (q (q (w 0xfc06580a9013e 0x2b406086e10386 0x51a01fc0c105f2 0x2a40e088dd10a6) (w 0x1b8417c803f00aa 0x4c0d9403f8182 0xfe0dc803f0182 0xe42065c1b70b49)) (q (w 0x1ac06583590562 0x4c02a81c1022a 0x1b1c0d08095007e 0x3cc05688b30152) (w 0x218c06082f90182 0x2ac275403f835a 0x2560bf892880d7 0x262065c7ef1089)))) (q (q (q (w 0x32c3cf855311da 0x21143a8803f0242 0x1e06c80068197 0xfc02a81210b29) (w 0xd6416440558196 0xfc1138001023a 0x21144a7809881b3 0x2ac27340f38196)) (q (w 0x40ee80d90b32 0x16940ca803f0242 0x32c080861302fa 0x4842cf81ef108a) (w 0x60008055007e 0x184c153817d0b49 0x15442281010002 0xcc06587950a36))) (q (q (w 0x1d6401f812101e6 0x21140d380cb108a 0x401f86b28003 0x4a41d3831a8003) (w 0x15615e8640807f 0x532065c2a30211 0x36600086350482 0x62079c0010525)) (q (w 0x4562838109854a 0x68a090c0010651 0xdac1f64147888a 0xff42198274829b) (w 0x1fbc38d4195810a 0x21604281950343 0x98401d83af028d 0xdf43e580e70f56))))))) (q (q (q (q (q (q (w 0xe0a01dc0850276 0x10f410781eb0b12 0x254c21b87b30886 0x185c01d868904ea) (w 0x1ecc21f403b810a 0x5340d340e78c2e 0x214107817304fe 0x185c45b8689001a)) (q (w 0xec38d81310342 0x1a24073825b05ca 0x5dc01d800d010a 0x69401d8689001a) (w 0x1a2201dc03b0e36 0x99c042c5490f16 0x146028808481cf 0x692042c13f0a91))) (q (q (w 0xa74190405180a2 0x16407a80eb0c86 0x4f427f86610446 0x18c404f809d0142) (w 0x1c6c000830308e2 0x1442ed8085015e 0x1982028c54901ce 0x19b42bc80a1032e)) (q (w 0x194c1f080af0a4e 0x4016863100a2 0x2742a440e78a92 0x2c002803d01d7) (w 0xe72098c07b0132 0x7e404280f50442 0x14432981310c86 0x407385db015e)))) (q (q (q (w 0x4072817a80a3 0x1460598050810b 0x43a057c0010221 0x408640e78002) (w 0x43e00081bc821b 0x55a088c00102a9 0x412e41318002 0x4f600081528277)) (q (w 0xa420a3c00102b1 0x4168414d8002 0x556000830282a7 0x21220abc001060d) (w 0xb42254159805a 0x5de016840882e7 0xe020bdc02d0625 0x43b841958002))) (q (q (w 0x6860008362832f 0xdda0d6c0010749 0xb43b041b38002 0x6e600083be836f) (w 0x48a0dec02d108d 0x420b41238002 0x71600083b08387 0x602012c0010049)) (q (w 0x410541818002 0x726000840a838f 0x4ba0e5c02d0981 0x40c7402d805a) (w 0x63e000840e825f 0x4aa0e6c00105e1 0x4076412b8002 0x76e000843481db))))) (q (q (q (q (w 0x8120c8c0010321 0x40c241dd8002 0x77e0008386830b 0x8820f5c00106a5) (w 0x408941f18002 0x3cc22481308003 0x44e2df8197050a 0x15320f8c2d303e1)) (q (w 0xd40734203811e 0x24e40834117822e 0x14b403081078c92 0x1a41c242058c92) (w 0x11bc24281570032 0x812105c3250e6a 0x1d2c064420587ca 0x9ec0bf82e311da))) (q (q (w 0x3429683850132 0x12140ab81090032 0x1924311873508de 0x1dba064c3fd064a) (w 0x8e4064820f8d3e 0x32610285c50c92 0x326064820b041d 0x82e324823900b2)) (q (w 0x82c083806f0191 0x8e432482050b8a 0x5ec18c81ca8193 0x442031c0630512) (w 0x41e0b5833b071a 0x14620bdc1e504d5 0x24120b6c63502da 0x7442b782e705fe)))) (q (q (q (w 0xaaa0e7c0c7039e 0x16fa0e8c5270022 0x6f41a741e587c6 0x82e3aa8246840b) (w 0x83e14c841d0535 0x149a0d4c20b0351 0xa7424a8519038a 0x82e0b383d90df2)) (q (w 0x8b210ec37906f5 0x179c07b81c51096 0x8860aa84710bda 0xa5a113c2ad02b1) (w 0x1212119c26300f6 0xabc10242398256 0x51c0948140840b 0x16f20a0c0e5085a))) (q (q (w 0x6562d885b5032a 0x762016c02d06cd 0x1ab420a8479020e 0x7c40978626820f) (w 0x6540a9806108f2 0x32431b412f801a 0x18d2064c6830a0a 0xeaa0cac5830832)) (q (w 0x76616583cb06f2 0x7c608e82430275 0x90e19f834106b5 0x65620c81950d0d) (w 0x91619f834105e5 0x89e25282a9044d 0x160c40982a902b1 0x5661228237038a)))))) (q (q (q (q (q (w 0x6ec126822506bd 0x1484284852506b2 0xfa20b7c16f0a4e 0x70a0ddc3eb0792) (w 0xb842154225823a 0x91e20281d30832 0x9362c182eb0249 0x5340e282270371)) (q (w 0x7860f085cc8373 0xf4a113c79308c1 0x98419b805d0292 0x59c0cc853c80bb) (w 0xd5c105425383b6 0x15d444d835102d2 0x1e9c20a80bd0186 0xe9c0e640bd82a6))) (q (q (w 0x682061c3e9049e 0x28c11141cd85d6 0x7bc1228096849f 0xa8414f82370b06) (w 0x73611181cc812f 0x2162122c2a30389 0x7fc015425587f2 0x5040f5402b849a)) (q (w 0x10b407681e300ca 0x3cc22480e503de 0x6820a0c1530f4e 0x1b2409041eb8516) (w 0x2034090405580aa 0x39405741ff8446 0x13842a380350236 0x81208dc53d0a92)))) (q (q (q (w 0x53425285191256 0x223c0a3420584e6 0xa5a12bc0590102 0x8cc0cb82570186) (w 0x30e09380f30892 0x22fc4ae809700a9 0x1bf416980c301c6 0xa74175814d094a)) (q (w 0x5542388535025a 0x2a411181a10242 0x8b202ac0a5013e 0x13c10281ed006a) (w 0x55423881f5032e 0x454071404f853a 0x1542a484e1009e 0x68409086fd03fe))) (q (q (w 0x88c04f80a502aa 0x5740df404f8152 0x90438d883308be 0x13e052804f00d2) (w 0x5b4030812b0671 0x13c2a740558a32 0x13e04f8543013e 0x151c2a6808f068d)) (q (w 0xb2047c4e10a0e 0x294047402d83de 0x27c2a480a9013e 0x2a40e6837a811f) (w 0x23c034830106c2 0x133c0c6804f0182 0x23e0088776809f 0x21604283590a4d))))) (q (q (q (q (w 0x2b4060804f1139 0x130c37e8420809f 0x179a061c3590692 0x248c2fa80f70372) (w 0x13c2f785f30bda 0x173426581b8822b 0x174c2ec85db03c2 0x40cb41218baa)) (q (w 0x4841ef812782a2 0x20cc0934115822a 0x45602781150bf2 0x171c36b82dd08a9) (w 0xd64027815102f2 0x13e2090c0e50bbe 0x112093c223044a 0xb204bc24d012e))) (q (q (w 0xac2f4815d8546 0xd6407281b9047e 0x17b42fa80f70bce 0x171c2ae85ef0be6) (w 0x127a015c151009e 0x394090840d033e 0x1b5c22986b10232 0x8dc12681648243)) (q (w 0x1bf4090862f023e 0x408a86d708b2 0x10ea0b6c151032e 0x1fe41d180810f66) (w 0x14425582750bb6 0x21438881d082f3 0xf5411180a30cfa 0x5e402281ef005a)))) (q (q (q (w 0x176c0b584ab03a6 0xa1433e80510af2 0x86413a863102a2 0x40b5816d04ea) (w 0x5440cb81150056 0x197c0908660810b 0xac0b58001010a 0xae0cb811502a2)) (q (w 0x123c25780970841 0x53c1f0830f08e6 0x18d42ef81510002 0x17e434381190d02) (w 0x65c0158665009e 0x13c2fd402b822a 0x56434140858056 0x129434486670c6e))) (q (q (w 0x65a04bc14d090a 0xf7434486830242 0xac042816b012e 0x1412015c02b0d1e) (w 0x8ec0e14085813a 0x176c08e806a812f 0xac02785c70736 0x226c01f813c80d7)) (q (w 0x11240a684bd11c6 0x3941a8833501e6 0x56c0a987a706b2 0xfe0a885f30bea) (w 0x28401f84070a91 0x65c015806b009e 0xd6408e8096807f 0x17642ed85cd09d6))))))))) (q (q (q (q (q (q (q (q (w 0x6b4053851280d7 0x3941ac8463008a 0x17cc2fa823f1246 0x23c204bc151009e) (w 0x5c02385db03c6 0x13540578131033e 0x1c2c35880e5081a 0x5ac08784530d42)) (q (w 0x1b5c22d80ce802f 0x1e72023c71b06b2 0x39402380170156 0x65c167809702d6) (w 0xac0f9802b007e 0xac050854c802f 0xb6c0a44017802e 0x9f2015c3d907ae))) (q (q (w 0x22017c3ff005e 0x87201fc3bd00ba 0x11e01783cb061a 0x3b405f8065036d) (w 0x176072840d028e 0x25e2ac80fd0bb1 0x4b402e857504b1 0x112420d8119012e)) (q (w 0x1760a984b301e6 0x76c0b380530779 0x59c015804480a7 0x4f40a3829d00c6) (w 0x4b407281c50b06 0x17b42fa85e701ee 0x171c2ae85ef0be6 0x5342428151009e)))) (q (q (q (w 0x55423880f30892 0x18e03481530966 0x2fe1a1833d0725 0x25c25080bd0199) (w 0xd6c1a0821b0d2a 0x544105835703ba 0x3cc20d814d094a 0x18aa05ec11900d2)) (q (w 0x17419f86691156 0x1d0c0ed80bd008a 0x53422983c102a2 0x18c03481530f4e) (w 0x336160802a817b 0x114076806502ed 0x59c0b48527019a 0x79444d81470822))) (q (q (w 0x15e433685db050a 0x11240a88063017a 0x1a40a984b301e6 0x17cc0a085e680c7) (w 0x5c034804f0b8e 0x14c1bc837e80cb 0x14c047867c80a7 0xcd401f804500ca)) (q (w 0x5440318301052a 0x1a40cb81530f4e 0x46404b4053802e 0x13c2ea85c70bb6) (w 0xaa031c0f30836 0x2e4276402b8576 0xac02281d5076e 0x39444d814702ce))))) (q (q (q (q (w 0x5442f985f50bce 0x54c25980f30892 0xac0224065825a 0x5440ed805d02ce) (w 0x54c25980bf0782 0x29c293402b80d2 0xac142889b02d2 0x13c031812d00ca)) (q (w 0x3cc224805302a2 0xae00b8069032e 0xd5c2a481db0599 0xef420181670612) (w 0x79c19a82c3078a 0xac19b8301052a 0x14c0cb81530f4e 0x5c0348151009e))) (q (q (w 0x153c01a80848057 0x1a0c1098637079a 0xac034804f032e 0xfc2fd4017802e) (w 0x17d412285e68057 0x41a029c5f90bda 0x27427f405d80c2 0x9ac3c540638a92)) (q (w 0xdd418a406585ee 0x2161de837f05d6 0x59c04281990a85 0x14da047c1db04a6) (w 0x5c2e24097816a 0x2e600b8270816b 0x54276807f02e9 0x17cc2fc85ed0d9e)))) (q (q (q (w 0x75a05ec04f0bea 0x2fe330865f1176 0x3360e5844d02e1 0x17ec02785e5007d) (w 0x1bc0fc81c8819f 0x1f0c0ee40ed80b2 0x1d407ec11903b6 0x65c466826d0b86)) (q (w 0x10bc2df804f0b56 0x28c2894075802e 0x17e40e2863f0562 0x13c2f389230442) (w 0x43e03a8083032e 0x3cc08ac9630801 0x43c08c80750106 0x882087c4cb032e))) (q (q (w 0x1a403a808312c6 0x45208ec04f021e 0x65c079811d0232 0x43c03480750106) (w 0x4562008322821f 0xb8c0b1804b0bf5 0xa94289817f00de 0x248c0e28053053a)) (q (w 0x38c03a804f0bce 0x93c159404b821e 0x43c071819701b2 0x2240df40538096) (w 0x226071883307f6 0x71413682a50851 0x14c11b808903b6 0x12c08780e3002e)))))) (q (q (q (q (q (w 0xf44384053832e 0x19404640898146 0x164037809d1192 0xf6c487816101e2) (w 0x14f4099813f028a 0x59c02781b50c6e 0x38c0cb806903b6 0x71408480cc80cb)) (q (w 0x90c0ed823d046e 0x23608c814d094a 0x1a40da86fd00ca 0x38c02580530782) (w 0x65c00b804f021e 0xd2c200404b80ea 0x14e04180330eca 0x17d403a80658dd6))) (q (q (w 0x1c6c0798051009e 0x1baa066c1970096 0x5d41c440d98eca 0x19f427184ff01da) (w 0x6d4238863100a2 0x33438d80e3009e 0x12e0258075032e 0x3cc20080351145)) (q (w 0x45203ac0830232 0x18a411184f9006a 0x76a066c6610232 0x63a076c543057e) (w 0x4cc48780e1013a 0x5c2db86290cc2 0x59c2a180ed0cca 0x199c07981db0836)))) (q (q (q (w 0x12c2f6866107e6 0x17ea025c04f032e 0x2142e240ed83d6 0x16c402689350002) (w 0x13600b804f0b56 0x98406181671291 0x17cc2f3823f03a6 0x129405e40c3809e)) (q (w 0x13c2fc80c3029a 0xaca05ec0150106 0x24414e81670502 0x20c13084371292) (w 0x13c03280f28123 0x9c0b14065832e 0x6c4039829d02ce 0x9941ac892f0452))) (q (q (w 0x9dc08f814f046e 0x5405e809100ca 0x12c026807d0106 0x13c0674027832e) (w 0x18da032c0270096 0x141403480f3063e 0xfc041854f013a 0x13401382871072)) (q (w 0x65c03281190096 0x2d40428722804f 0x16c446685bd005a 0x13c2d585a90aaa) (w 0x38c0cb804b002e 0x5742fc404d804e 0x15742f380f70be6 0x8a2032c04f0b8e))))) (q (q (q (q (w 0xa8c1ac80a30446 0x1ce31a82b30c5e 0x173c2ec83590451 0x28c4b440858bbe) (w 0x1602048c2a31176 0x244016822906b2 0x46403f81ef022a 0x26c0b7402d846e)) (q (w 0x1224140874d0a8e 0xb434081650546 0x1940398237010a 0x38c0cb804b002a) (w 0x3b2016c04d004e 0x1a4025804f01ee 0x23c31b404d805a 0x196034804b0bfe))) (q (q (w 0x13c0da86fd0119 0x1a40268065002e 0x9c071802d0782 0xb7c2004027832e) (w 0x13c2fa80eb0696 0xb600b85bf00fe 0x9bc117803702e5 0x3c10483190092)) (q (w 0x4412380b7032a 0xec13a80e30ebe 0x11fc24780f31026 0x19f400a802d08e6) (w 0x16fc318866d0af2 0x1a1c0cb804b002e 0xfc344400f804e 0x9c0258617001e)))) (q (q (q (w 0x11bc2718062802b 0x9c00a80e302ae 0x3e0078069032e 0x252414e81670769) (w 0x33200ac261086e 0x38c05f81ef0146 0x198402785ed002a 0x12c00b85b70c52)) (q (w 0x3c33281970cbe 0x9412780be802b 0x16dc00a826900ea 0x65c08c8629002e) (w 0x199402785ed0cc2 0x2fa00ac00f0cbe 0x199400a808300de 0x3c2f680170b6e))) (q (q (w 0x199a00ac197009e 0x17b4305804b011e 0x65c0078661009e 0x2e4007c01500d2) (w 0x1ac0538104802b 0x14f200bc00f0bbe 0x2ac00740278142 0x7a400480d0805b)) (q (w 0x6141a683ac806f 0xea437b81248077 0x18fc09182c907be 0xd64055834b09da) (w 0x17d42f385f30bf2 0xb4c192804f0b8e 0x9e013800e8093 0x1534270823b0049))))))) (q (q (q (q (q (q (w 0xd411340258142 0x153427082f506b2 0x3c012819b0a9e 0x151c02781970696) (w 0x2840248017004e 0x152400781970156 0x48a012c00f0142 0x2ac276863f0076)) (q (w 0x13c2fa85e70be6 0x314041827a804f 0x52c48781610046 0x1fc409982f5077a) (w 0x64405081670a9e 0x11bc01380ab063a 0x940348157060a 0x8e00a8197001e))) (q (q (w 0x8fc1ac81230491 0x17d42f385f30bf2 0x80c0ed4025809e 0x12ba013c0a70142) (w 0x2c449f89170802 0x47c1f0814f0a02 0x3c041802704ee 0x5c0cb804f0696)) (q (w 0x29c0b74015802a 0x1d3423787ad004f 0x65c007815703b6 0xb2201dc01501c6) (w 0x14040f78359127e 0x9dc08f83e1029e 0x5c00a80e30076 0x5602781970696)))) (q (q (q (w 0x55c0e3874d004d 0xd2c00a82750d0e 0x3c0278025005a 0x48a00ac023032e) (w 0xeb40578547069a 0x284270853d006a 0x11bc027834b001e 0x1a40168157060a)) (q (w 0x3c0598197002a 0x54050853a802b 0x42c292400f801e 0x3a00ac5190a3a) (w 0x69c00740178326 0x1e2c1b582fa8047 0x3c1ca81a505fe 0x9e07d8022804b))) (q (q (w 0x3a016c135001d 0x404007403b826e 0x12e081800e8093 0x3a026c1a3001d) (w 0x4e4007404f834a 0x1963ba800e80c7 0x3a034c7ef001d 0xe74007406b84a2)) (q (w 0x1ce1cf800e80df 0x3a03ac0170355 0x1244007408583fa 0x23e1fe800e811b) (w 0x3a048c86b001d 0x57c00740af894e 0x2ce07f800e8163 0x10a033c067001d))))) (q (q (q (q (w 0x4c0074017802e 0x7600e800e8027 0x3a003c007001d 0x23e40074043878e) (w 0x3e0d4800e816b 0x2de1ca82ff0469 0x199a05cc143009d 0x4a402740bd8192)) (q (w 0x30e07d804c817f 0x8a00bc0170555 0xa9409740b7816e 0x5602c806d002a) (w 0xeea062c061071d 0x2fc08840c985aa 0x179c3d084ec819b 0x8ac31440cf8be6))) (q (q (w 0x30e09480c281a3 0x38e0ab830501cd 0x132075c02701cd 0x94011404d86d2) (w 0x2c41ae846a804b 0x38a076c17d10be 0x4c2a740f1804e 0xad4119808c81ff)) (q (w 0x2302080c045033a 0x4042208175010a 0x264453803c810b 0x3a2038c07107ea) (w 0x25426480ed11da 0xf2c038804502fe 0x1fb403480850176 0x232038c00d016e)))) (q (q (q (w 0x1944164085833a 0x114034808500f6 0x1f603e80d880cb 0x2160e2829d01f9) (w 0x190c2f4863b046e 0x65c032807d0c4a 0x9c0ef406580e2 0x31a03ec34b004f)) (q (w 0x8c05b804b07f2 0xc7403b86eb0176 0x17a4042863a8097 0x1f402586250c86) (w 0x65c03880650446 0x19601980e28097 0xedc07b82a506cd 0xa1c2f683a90a26))) (q (q (w 0xba41b7802280e3 0x13c016804f05de 0x2e2016c069011a 0x8c213836b041a) (w 0x12c143802d000a 0x1c41e882b8805b 0x5d405180150a92 0x65c011808d01f6)) (q (w 0x3cc20d815508fa 0x3ec0324015801a 0x14dc08c802300ce 0xb4006801500a2) (w 0x274025819700d2 0xb6458804e802b 0x264103835d01bd 0x1b41e5820d05ae)))))) (q (q (q (q (q (w 0x1fb421380bb06d6 0x1240ef800d016e 0xb4002802301f6 0x12c143819700d2) (w 0x65c00a834b0496 0x10c0358006802b 0x2742a78007802a 0xd2c06b8026802b)) (q (w 0x560cb8015000e 0x1004029811900a1 0x17d2013c0330106 0x1bac01980270442) (w 0x14da013c0f30106 0x4fc0b08167068a 0x17d2024c06300f2 0x20aa025c401003a))) (q (q (w 0x2cc058839901aa 0xe41a2809902ce 0x17ec2b780bd013a 0x3cc22d8049004e) (w 0x65c003801501ae 0x17a406785f48073 0x5d4019834b0802 0x11c401c807f0132)) (q (w 0x35c0aa80f3004e 0x1e00a8007032e 0x23200ac0db0689 0x98c416402780d2) (w 0x4ac198403980f6 0xb405183b70062 0x17e406582a3090a 0x1c2f685ab01ee)))) (q (q (q (w 0x1ab402a40498016 0x114c22a86350b62 0x22e401881810502 0x2c04440538232) (w 0x16dc02e851e8017 0x60402984550cca 0x1c02481191172 0x2e0cb800b00a2)) (q (w 0x3401980010441 0x11403d80390132 0x65c01380510016 0x8e4198400b800e) (w 0x11445d80310196 0x26402c808100da 0x16ac07b85f9003a 0x7600285f50bda))) (q (q (w 0xadc02b80730125 0x6bc027801b0176 0x35c04c80250fda 0x6e0028081033a) (w 0x1ac431a81f109e5 0x26401980e70366 0x14c051806d0446 0x41a01cc01d0232)) (q (w 0x26405180591172 0x39c08b803309f2 0x1b5c22984550d62 0x18a433287270b6e) (w 0x11421382090072 0x65c00081190036 0x8c07d8007003a 0x152200dc00b000a))))) (q (q (q (q (w 0x1c00d8689004a 0x6c00680008037 0x1c0cb800b003a 0x223200dc0430017) (w 0x35c10888f3004a 0x189200ec00d003e 0x8ac00c86350546 0x3aa00cc473091e)) (q (w 0x64068401f8836 0x109c104801f08e6 0x5d4002800d003a 0x3c403f80990066) (w 0x5d4111834b0066 0x65c00d807f0132 0xb2003c00b000e 0x2e00380690152))) (q (q (w 0x50a009c0130319 0x13c03981c111ba 0x2c002819d0182 0x1e0038013000e) (w 0xf4033400b8156 0x2e01380690016 0xa62009c01504e1 0x229c12a88090766)) (q (w 0x5600580070102 0x77c006873301dd 0x65c022834b02f6 0x3ec00380150156) (w 0x5600580050046 0xbf410788090765 0x1cca00cc099000e 0xd2c025401b82f6)))) (q (q (q (w 0xcc00d800d01e6 0xc00c854f0132 0x8405080ab000a 0x2c00a807f0132) (w 0x1a001c197000e 0x17d2001c003015a 0x179c2f984ed03aa 0xc04740058b56)) (q (w 0xf9c01d804c800f 0xcdc1e2825f0312 0x79c161400b8602 0x560b482ec801b) (w 0x9e200cc0030055 0x11200dc0190062 0x1200dc01b00e2 0x65c00c8045012e))) (q (q (w 0x2ac06e40058036 0x65c2f980e506b2 0x6c2d585e70bea 0x1600380050bf2) (w 0x1f1c04081cf001d 0x3e130806f07de 0x1094296838f0b89 0x6e03482008033)) (q (w 0xc4168187009d 0x6e001803f0036 0x76180836d0045 0x140cb81190031) (w 0x17141f881828033 0x264019808b046e 0x65c08c801900b2 0x7431b8689000a)))))))) (q (q (q (q (q (w 0x66001801b008a 0x70c13981f70379 0xf3c11b8281010e 0x1bf422b874d0232) (w 0x6e00086d708b2 0x197c33286a505b9 0xc0cb85b707a2 0x7400d82b2803b)) (q (w 0x65c05a86d708aa 0x6600c8031000a 0x4600880170d0d 0x146429281d509bd) (w 0x33200bc0f500c2 0x2ac0cb8017002a 0x5410b85b0802b 0x4c229870b0e6a))) (q (q (w 0x3c16180450016 0x65c05588090142 0x4e0018019000a 0x3ec15c82d901cd) (w 0x2441ba821f06e6 0x1d340c38327069e 0x115c06481fb0d62 0x464413823108a6)) (q (w 0x2d401b80090e86 0x6400282ed0576 0x4e0098003032e 0xc19b800d0015) (w 0x14b408c80c48017 0x44a006c689084a 0x3200ac1db01ea 0x1400980450016)))) (q (q (q (w 0x1712006c1970032 0x2e00c800d0016 0x5c0c0870d0199 0x65c01880050696) (w 0xc00780450156 0xdca006c0190016 0x82405780f911be 0x3ec1ab83750052)) (q (w 0xe8416380410456 0x85411d8035022e 0x4e0cb811901c2 0x4c08680c3093d) (w 0x114c39a86b10232 0x1b5c22b841f0e9a 0x18d2009c805032e 0x34c009862f0376))) (q (q (w 0x115435680010156 0x2d436b84570e9a 0x23541a84001832e 0xe3c02d805f03c6) (w 0x1a8400084250d06 0x2d408c86d708a6 0xbb40018009032e 0x62c0188019000a)) (q (w 0x1e22000c00d0016 0xc0308011017e 0x1a8c455400d832e 0x149c29283590dae) (w 0x5400685190a56 0x140008045032e 0x64138800b0062 0xd940114001800e))))) (q (q (q (w 0xc007800907d6 0x3fc000809f0a9e 0xba000c001013e 0x764002c0010006) (w 0x372003c0010006 0x11a004c5f506b2 0x224a005c0010006 0x2c0038005058a)) (q (w 0x1600183370002 0x22003c0a30001 0x17cc2fc85e701ca 0x1a9409340098b56) (w 0x1ac408d400b8e4e 0x2c2a685330276 0xd2c000809b016a 0x140cb80090446))) (q (w 0xf940004005800e 0x23c00080a7000a 0x29400040038006 0xe2b080018006) (w 0x1d2000c60d0001 0x10006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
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
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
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
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h79 h80 h95 h111 h117 h123 h125 h128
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2577967 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u98 Z1836 98),(R u63 Z3271 63),Z4081⟩,⟨(R u79 Z556 79),(R u98 Z2154 98),Z3735,(R Z4156 u115 115)⟩,⟨(R u117 Z1058 117),Z2367,Z3915,(R u117 Z1058 117)⟩,⟨Z1433,(R Z2881 u55 55),Z4013,Z1433⟩⟩,⟨⟨(R u65 Z127 65),(R u98 Z1936 98),Z3397,(R Z4101 u62 62)⟩,⟨(R u80 (R u79 Z807 79) 80),Z2228,Z3813,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1225,(R u63 Z2396 63),Z3932,Z1225⟩,⟨(R (R (R Z1494 u77 77) u94 94) u95 95),(R (R Z2960 u123 123) u125 125),(R (R Z4030 u87 87) u120 120),(R (R (R Z1494 u77 77) u94 94) u95 95)⟩⟩,⟨⟨(R Z378 u16 16),Z2029,Z3574,(R Z4118 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2259,Z3861,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1282,(R u34 (R u18 Z2560 18) 34),(R Z3951 u14 14),Z1282⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),Z3071,Z4047,(R (R (R Z1654 u94 94) u95 95) u128 128)⟩⟩,⟨⟨Z522,Z2102,Z3635,(R Z4137 u120 120)⟩,⟨Z917,(R (R Z2323 u111 111) u125 125),(R Z3896 u14 14),Z917⟩,⟨(R (R Z1390 u95 95) u123 123),(R u119 (R u117 Z2727 117) 119),Z3990,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u98 Z1736 98),(R u63 Z3140 63),(R Z4064 u62 62),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1852,Z3317,Z4085⟩,⟨Z585,Z2179,Z3761,(R (R Z4164 u62 62) u120 120)⟩,⟨(R u82 Z1115 82),Z2371,Z3920,(R u82 Z1115 82)⟩,⟨Z1441,Z2917,(R Z4017 u87 87),Z1441⟩⟩,⟨⟨Z141,(R Z1979 u55 55),Z3489,(R Z4105 u103 103)⟩,⟨(R u80 (R u79 Z811 79) 80),Z2235,Z3829,(R u80 (R u79 Z811 79) 80)⟩,⟨Z1235,(R Z2458 u16 16),Z3937,Z1235⟩,⟨(R (R (R Z1499 u77 77) u95 95) u125 125),Z2968,Z4034,(R (R (R Z1499 u77 77) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z2060 u103 103) u120 120),Z3579,(R Z4123 u62 62)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2268,Z3866,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1322 82),(R u98 (R u82 Z2586 82) 98),(R (R Z3957 u14 14) u120 120),(R u82 Z1322 82)⟩,⟨(R u34 (R u1 Z1668 1) 34),(R Z3093 u59 59),Z4051,(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z541,Z2112,Z3670,(R Z4141 u115 115)⟩,⟨(R (R Z966 u87 87) u115 115),(R (R (R Z2328 u77 77) u111 111) u125 125),Z3901,(R (R Z966 u87 87) u115 115)⟩,⟨Z1400,(R u117 Z2733 117),Z3995,Z1400⟩,⟨(R u98 Z1742 98),(R (R (R Z3226 u94 94) u125 125) u128 128),Z4068,(R u98 Z1742 98)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u117 Z1898 117),Z3327,(R Z4091 u115 115)⟩,⟨(R u80 Z610 80),(R Z2196 u59 59),Z3765,(R u80 Z610 80)⟩,⟨(R Z1154 u55 55),Z2377,Z3924,(R Z1154 u55 55)⟩,⟨Z1446,(R Z2933 u59 59),(R Z4021 u87 87),Z1446⟩⟩,⟨⟨(R (R Z244 u70 70) u77 77),Z2011,Z3517,(R (R Z4110 u103 103) u120 120)⟩,⟨(R u80 Z815 80),Z2242,Z3835,(R u80 Z815 80)⟩,⟨Z1262,(R u80 Z2479 80),(R (R Z3943 u14 14) u87 87),Z1262⟩,⟨(R u63 Z1562 63),Z2994,(R Z4038 u103 103),(R u63 Z1562 63)⟩⟩,⟨⟨(R u65 Z452 65),Z2065,Z3613,(R Z4127 u115 115)⟩,⟨(R u82 Z903 82),Z2275,Z3880,(R u82 Z903 82)⟩,⟨Z1341,(R (R Z2616 u55 55) u59 59),(R Z3981 u87 87),Z1341⟩,⟨(R u98 (R u65 Z1694 65) 98),Z3117,Z4055,(R u98 (R u65 Z1694 65) 98)⟩⟩,⟨⟨(R u79 Z545 79),(R u34 Z2125 34),Z3686,Z4147⟩,⟨(R u82 Z1000 82),Z2356,Z3905,(R u82 Z1000 82)⟩,⟨(R (R Z1418 u20 20) u26 26),(R u117 Z2745 117),Z3999,(R (R Z1418 u20 20) u26 26)⟩,⟨Z1781,(R u63 Z3235 63),Z4072,Z1781⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u34 Z1916 34),Z3337,Z4097⟩,⟨(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111),(R (R Z2221 u111 111) u123 123),Z3787,(R (R (R u79 (R Z776 u77 77) 79) u95 95) u111 111)⟩,⟨Z1191,(R u63 Z2385 63),(R Z3928 u103 103),Z1191⟩,⟨(R u30 (R u13 Z1455 13) 30),Z2946,(R Z4025 u87 87),(R u30 (R u13 Z1455 13) 30)⟩⟩,⟨⟨(R u79 Z328 79),Z2020,Z3542,Z4114⟩,⟨(R u80 Z821 80),Z2254,Z3849,(R u80 Z821 80)⟩,⟨Z1273,(R Z2513 u53 53),(R Z3947 u14 14),Z1273⟩,⟨Z1606,Z3004,Z4042,Z1606⟩⟩,⟨⟨Z512,Z2089,Z3618,(R Z4132 u62 62)⟩,⟨(R u82 Z910 82),Z2284,Z3884,(R u82 Z910 82)⟩,⟨(R Z1367 u59 59),Z2652,Z3985,(R Z1367 u59 59)⟩,⟨(R u98 Z1730 98),(R (R Z3122 u123 123) u128 128),(R Z4059 u115 115),(R u98 Z1730 98)⟩⟩,⟨⟨(R u79 Z550 79),(R u34 Z2137 34),Z3719,(R Z4151 u62 62)⟩,⟨Z1021,Z2362,Z3909,Z1021⟩,⟨Z1427,(R u117 Z2787 117),(R Z4009 u120 120),Z1427⟩,⟨(R u34 Z1815 34),(R u63 Z3246 63),Z4077,(R u34 Z1815 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1837 98),(R u63 Z3272 63),Z4082⟩,⟨(R u79 Z557 79),(R u98 Z2157 98),Z3756,(R (R Z4157 u62 62) u115 115)⟩,⟨(R u117 Z1069 117),Z2368,Z3916,(R u117 Z1069 117)⟩,⟨Z1436,(R Z2883 u55 55),Z4014,Z1436⟩⟩,⟨⟨(R u65 Z128 65),(R u98 Z1937 98),Z3399,(R Z4102 u62 62)⟩,⟨(R u80 (R u79 Z808 79) 80),Z2229,Z3817,(R u80 (R u79 Z808 79) 80)⟩,⟨(R (R Z1231 u87 87) u120 120),(R u63 Z2399 63),Z3933,(R (R Z1231 u87 87) u120 120)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z2961 u123 123) u125 125),(R Z4031 u87 87),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z414 1),Z2031,Z3575,(R Z4120 u120 120)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2261,Z3863,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1285,(R u34 (R u18 Z2561 18) 34),(R Z3952 u14 14),Z1285⟩,⟨Z1659,Z3085,Z4048,Z1659⟩⟩,⟨⟨Z528,Z2103,Z3639,Z4138⟩,⟨Z934,(R (R (R Z2325 u77 77) u111 111) u125 125),Z3898,Z934⟩,⟨(R (R Z1392 u95 95) u123 123),(R u119 (R u117 Z2729 117) 119),Z3991,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u98 Z1737 98),(R (R Z3149 u53 53) u62 62),Z4065,(R u98 Z1737 98)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1854,Z3318,Z4086⟩,⟨(R Z588 u16 16),(R Z2191 u59 59),Z3762,Z4165⟩,⟨Z1135,Z2374,Z3921,Z1135⟩,⟨Z1443,Z2918,(R Z4018 u87 87),Z1443⟩⟩,⟨⟨(R u65 Z232 65),(R Z1982 u55 55),Z3491,(R Z4106 u103 103)⟩,⟨(R u80 (R u79 Z812 79) 80),Z2236,Z3830,(R u80 (R u79 Z812 79) 80)⟩,⟨Z1247,(R Z2459 u16 16),Z3938,Z1247⟩,⟨(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),(R (R Z2990 u26 26) u62 62),Z4035,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z2061 u103 103) u120 120),Z3582,Z4124⟩,⟨(R u82 (R u65 Z866 65) 82),Z2269,Z3868,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1323 82),(R u98 (R u82 Z2587 82) 98),(R Z3958 u14 14),(R u82 Z1323 82)⟩,⟨(R u34 (R u1 Z1669 1) 34),(R Z3094 u59 59),Z4052,(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z542,Z2114,Z3680,(R Z4142 u115 115)⟩,⟨(R u82 Z997 82),Z2329,Z3902,(R u82 Z997 82)⟩,⟨Z1401,(R u117 Z2736 117),Z3996,Z1401⟩,⟨(R u98 (R Z1745 u66 66) 98),(R (R (R Z3227 u94 94) u125 125) u128 128),Z4069,(R u98 (R Z1745 u66 66) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1900 u103 103),Z3328,(R Z4092 u115 115)⟩,⟨Z615,Z2200,Z3773,Z615⟩,⟨(R Z1155 u55 55),Z2378,Z3925,(R Z1155 u55 55)⟩,⟨Z1447,(R Z2934 u59 59),(R (R Z4022 u87 87) u103 103),Z1447⟩⟩,⟨⟨Z300,Z2013,Z3536,(R Z4111 u103 103)⟩,⟨(R u80 Z816 80),Z2250,Z3837,(R u80 Z816 80)⟩,⟨Z1264,(R (R Z2482 u111 111) u128 128),(R Z3944 u14 14),Z1264⟩,⟨(R u63 Z1566 63),Z2995,Z4039,(R u63 Z1566 63)⟩⟩,⟨⟨(R Z455 u77 77),Z2068,Z3614,(R Z4129 u120 120)⟩,⟨(R u82 Z906 82),Z2276,Z3881,(R u82 Z906 82)⟩,⟨(R Z1363 u59 59),(R (R Z2619 u55 55) u59 59),(R Z3982 u87 87),(R Z1363 u59 59)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z3118 u123 123) u128 128),Z4056,(R u98 (R u65 Z1695 65) 98)⟩⟩,⟨⟨Z546,(R u34 Z2128 34),Z3688,Z4148⟩,⟨(R u82 Z1007 82),Z2357,(R Z3906 u103 103),(R u82 Z1007 82)⟩,⟨Z1421,(R (R u117 Z2751 117) u125 125),Z4000,Z1421⟩,⟨(R (R Z1795 u103 103) u115 115),(R u63 Z3236 63),(R Z4073 u115 115),(R (R Z1795 u103 103) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u34 Z1917 34),Z3339,Z4098⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z2222 u111 111) u123 123),Z3789,(R u80 (R u79 Z804 79) 80)⟩,⟨Z1192,(R u63 Z2388 63),Z3929,Z1192⟩,⟨(R u30 Z1456 30),Z2948,(R Z4026 u87 87),(R u30 Z1456 30)⟩⟩,⟨⟨(R u79 Z331 79),Z2021,Z3543,Z4115⟩,⟨(R u80 Z829 80),Z2255,Z3854,(R u80 Z829 80)⟩,⟨Z1274,(R Z2538 u115 115),(R Z3948 u14 14),Z1274⟩,⟨(R u30 Z1617 30),Z3015,Z4043,(R u30 Z1617 30)⟩⟩,⟨⟨Z515,Z2091,Z3619,Z4133⟩,⟨(R u82 Z912 82),(R u13 Z2286 13),Z3885,(R u82 Z912 82)⟩,⟨Z1369,Z2653,Z3986,Z1369⟩,⟨(R u98 Z1731 98),(R Z3123 u128 128),(R Z4061 u120 120),(R u98 Z1731 98)⟩⟩,⟨⟨(R u79 Z551 79),(R u98 Z2145 98),Z3721,(R Z4152 u62 62)⟩,⟨Z1023,Z2363,Z3911,Z1023⟩,⟨Z1428,(R u117 Z2788 117),(R Z4010 u120 120),Z1428⟩,⟨(R u98 Z1826 98),(R u63 (R (R Z3247 u55 55) u59 59) 63),(R Z4078 u62 62),(R u98 Z1826 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1839 98),(R u63 Z3273 63),Z4083⟩,⟨Z558,(R u98 Z2160 98),Z3758,(R Z4162 u120 120)⟩,⟨(R u82 Z1103 82),Z2369,(R Z3917 u62 62),(R u82 Z1103 82)⟩,⟨Z1438,(R Z2884 u55 55),(R Z4015 u62 62),Z1438⟩⟩,⟨⟨(R u65 Z129 65),(R u98 Z1948 98),Z3439,(R Z4103 u103 103)⟩,⟨(R u80 (R u79 Z809 79) 80),Z2230,Z3826,(R u80 (R u79 Z809 79) 80)⟩,⟨(R (R Z1232 u87 87) u120 120),Z2435,(R Z3934 u115 115),(R (R Z1232 u87 87) u120 120)⟩,⟨(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125),(R (R Z2964 u123 123) u125 125),(R Z4032 u87 87),(R (R (R (R Z1496 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u13 (R u1 Z417 1) 13),Z2052,Z3577,Z4121⟩,⟨(R u82 (R u65 Z859 65) 82),Z2265,Z3864,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1286,(R u98 (R u82 Z2577 82) 98),(R Z3953 u14 14),Z1286⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3091,(R Z4049 u62 62),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z532,Z2106,Z3641,Z4139⟩,⟨Z935,(R (R (R Z2326 u77 77) u111 111) u125 125),Z3899,Z935⟩,⟨(R (R Z1393 u95 95) u123 123),(R u119 (R u117 Z2730 117) 119),Z3992,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u98 Z1739 98),(R (R Z3224 u125 125) u128 128),Z4066,(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1877 u5 5) u53 53),Z3322,Z4089⟩,⟨(R u80 Z597 80),(R Z2193 u59 59),Z3763,(R Z4166 u62 62)⟩,⟨(R Z1151 u55 55),Z2375,(R Z3922 u87 87),(R Z1151 u55 55)⟩,⟨Z1444,Z2922,(R Z4019 u87 87),Z1444⟩⟩,⟨⟨(R u65 Z233 65),(R Z1983 u55 55),Z3495,(R Z4107 u103 103)⟩,⟨(R u80 (R u79 Z813 79) 80),Z2240,Z3831,(R u80 (R u79 Z813 79) 80)⟩,⟨Z1248,(R Z2460 u16 16),(R Z3939 u62 62),Z1248⟩,⟨(R u63 Z1557 63),(R (R Z2991 u26 26) u62 62),Z4036,(R u63 Z1557 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z2062 u103 103) u120 120),Z3587,Z4125⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2271,Z3872,(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26)⟩,⟨(R u82 Z1328 82),Z2604,(R Z3959 u14 14),(R u82 Z1328 82)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z3096 u59 59),(R Z4053 u103 103),(R u98 (R u65 Z1689 65) 98)⟩⟩,⟨⟨(R u79 Z543 79),Z2115,Z3683,(R Z4145 u120 120)⟩,⟨(R u82 Z998 82),Z2330,Z3903,(R u82 Z998 82)⟩,⟨Z1404,(R u119 (R u117 Z2739 117) 119),Z3997,Z1404⟩,⟨Z1746,(R (R Z3228 u94 94) u125 125),Z4070,Z1746⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1905,Z3333,(R Z4095 u120 120)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R (R Z2217 u111 111) u123 123),Z3774,(R (R (R Z722 u70 70) u77 77) u94 94)⟩,⟨Z1182,Z2379,Z3926,Z1182⟩,⟨(R u30 Z1452 30),(R Z2935 u59 59),(R Z4023 u87 87),(R u30 Z1452 30)⟩⟩,⟨⟨Z310,Z2016,Z3539,(R Z4112 u103 103)⟩,⟨(R u80 Z818 80),Z2252,Z3842,(R u80 Z818 80)⟩,⟨Z1267,Z2488,(R Z3945 u14 14),Z1267⟩,⟨(R u63 Z1568 63),Z2997,Z4040,(R u63 Z1568 63)⟩⟩,⟨⟨(R Z509 u66 66),Z2076,Z3616,Z4130⟩,⟨(R u82 Z907 82),Z2281,Z3882,(R u82 Z907 82)⟩,⟨(R Z1364 u59 59),(R (R Z2620 u55 55) u59 59),Z3983,(R Z1364 u59 59)⟩,⟨(R u34 Z1723 34),(R (R Z3119 u123 123) u128 128),Z4057,(R u34 Z1723 34)⟩⟩,⟨⟨Z547,(R u34 Z2131 34),Z3706,Z4149⟩,⟨(R u82 Z1009 82),Z2358,Z3907,(R u82 Z1009 82)⟩,⟨Z1424,Z2753,(R Z4005 u115 115),Z1424⟩,⟨Z1799,(R u63 Z3239 63),(R Z4075 u120 120),Z1799⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u34 Z1922 34),Z3341,Z4099⟩,⟨(R u80 (R u79 Z805 79) 80),Z2223,Z3791,(R u80 (R u79 Z805 79) 80)⟩,⟨Z1202,(R u63 Z2390 63),Z3930,Z1202⟩,⟨(R u30 (R u13 Z1457 13) 30),Z2958,(R Z4027 u87 87),(R u30 (R u13 Z1457 13) 30)⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z2025,Z3561,Z4116⟩,⟨(R u18 (R u1 Z833 1) 18),Z2257,Z3858,(R u18 (R u1 Z833 1) 18)⟩,⟨Z1277,(R u34 (R u18 Z2551 18) 34),(R (R Z3949 u14 14) u103 103),Z1277⟩,⟨(R Z1631 u16 16),Z3016,(R Z4044 u115 115),(R Z1631 u16 16)⟩⟩,⟨⟨Z516,Z2093,Z3620,Z4134⟩,⟨(R u82 Z914 82),Z2297,Z3886,(R u82 Z914 82)⟩,⟨Z1370,Z2693,Z3987,Z1370⟩,⟨(R u98 Z1732 98),(R u63 Z3136 63),Z4062,(R u98 Z1732 98)⟩⟩,⟨⟨Z554,(R u98 Z2148 98),Z3722,(R (R Z4154 u115 115) u120 120)⟩,⟨(R (R (R Z1048 u5 5) u22 22) u53 53),Z2364,(R Z3912 u115 115),(R (R (R Z1048 u5 5) u22 22) u53 53)⟩,⟨Z1429,(R u117 Z2789 117),Z4011,Z1429⟩,⟨(R u98 Z1827 98),(R u63 Z3269 63),(R Z4079 u103 103),(R u98 Z1827 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1850,(R u63 Z3274 63),Z4084⟩,⟨Z574,Z2170,Z3760,(R Z4163 u120 120)⟩,⟨(R u82 Z1109 82),Z2370,(R Z3918 u14 14),(R u82 Z1109 82)⟩,⟨Z1440,Z2912,(R Z4016 u62 62),Z1440⟩⟩,⟨⟨(R u65 Z130 65),Z1959,Z3488,(R Z4104 u103 103)⟩,⟨(R u80 (R u79 Z810 79) 80),Z2233,Z3828,(R u80 (R u79 Z810 79) 80)⟩,⟨(R (R Z1233 u87 87) u120 120),Z2456,(R Z3936 u120 120),(R (R Z1233 u87 87) u120 120)⟩,⟨(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125),Z2965,(R (R Z4033 u62 62) u87 87),(R (R (R (R Z1497 u77 77) u94 94) u95 95) u125 125)⟩⟩,⟨⟨(R u1 Z420 1),Z2055,Z3578,Z4122⟩,⟨(R u82 (R u65 Z862 65) 82),Z2266,Z3865,(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),(R (R Z3955 u14 14) u115 115),(R u82 Z1316 82)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z3092 u59 59),Z4050,(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨(R u79 Z539 79),Z2109,Z3661,(R Z4140 u62 62)⟩,⟨Z951,(R (R Z2327 u77 77) u125 125),(R Z3900 u87 87),Z951⟩,⟨Z1394,(R u117 Z2732 117),(R Z3994 u103 103),Z1394⟩,⟨(R u98 Z1740 98),(R (R (R Z3225 u94 94) u125 125) u128 128),(R Z4067 u103 103),(R u98 Z1740 98)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u117 Z1886 117),Z3325,Z4090⟩,⟨(R u80 Z603 80),(R Z2195 u59 59),Z3764,(R Z4167 u62 62)⟩,⟨(R Z1153 u55 55),Z2376,Z3923,(R Z1153 u55 55)⟩,⟨Z1445,Z2932,(R Z4020 u87 87),Z1445⟩⟩,⟨⟨(R u65 Z239 65),(R Z1984 u55 55),Z3496,(R (R Z4108 u103 103) u115 115)⟩,⟨(R u80 Z814 80),Z2241,Z3832,(R u80 Z814 80)⟩,⟨(R Z1260 u26 26),(R u80 Z2474 80),(R Z3942 u14 14),(R Z1260 u26 26)⟩,⟨(R u63 Z1560 63),Z2992,Z4037,(R u63 Z1560 63)⟩⟩,⟨⟨(R u65 Z447 65),Z2064,Z3601,Z4126⟩,⟨(R u82 Z901 82),Z2273,Z3875,(R u82 Z901 82)⟩,⟨(R u82 Z1329 82),(R (R Z2615 u55 55) u59 59),(R (R Z3960 u14 14) u62 62),(R u82 Z1329 82)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3113,Z4054,(R u98 (R u65 Z1692 65) 98)⟩⟩,⟨⟨(R u79 Z544 79),(R u34 Z2122 34),Z3684,(R Z4146 u120 120)⟩,⟨(R u82 Z999 82),Z2331,Z3904,(R u82 Z999 82)⟩,⟨Z1413,(R u119 (R u117 Z2742 117) 119),Z3998,Z1413⟩,⟨Z1763,(R u63 Z3232 63),Z4071,Z1763⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u34 Z1910 34),Z3335,(R Z4096 u120 120)⟩,⟨(R u80 (R u79 Z755 79) 80),(R (R Z2219 u111 111) u123 123),Z3784,(R u80 (R u79 Z755 79) 80)⟩,⟨Z1190,Z2380,Z3927,Z1190⟩,⟨(R u30 Z1454 30),(R Z2938 u59 59),(R Z4024 u87 87),(R u30 Z1454 30)⟩⟩,⟨⟨Z319,Z2019,Z3540,(R (R Z4113 u62 62) u103 103)⟩,⟨(R u80 Z819 80),Z2253,Z3848,(R u80 Z819 80)⟩,⟨Z1268,(R Z2511 u53 53),(R Z3946 u14 14),Z1268⟩,⟨(R u63 Z1571 63),Z3003,Z4041,(R u63 Z1571 63)⟩⟩,⟨⟨(R Z510 u66 66),Z2077,Z3617,Z4131⟩,⟨(R u82 Z909 82),Z2282,Z3883,(R u82 Z909 82)⟩,⟨(R Z1366 u59 59),Z2647,Z3984,(R Z1366 u59 59)⟩,⟨(R u34 (R Z1729 u2 2) 34),(R (R Z3120 u123 123) u128 128),Z4058,(R u34 (R Z1729 u2 2) 34)⟩⟩,⟨⟨Z548,(R u34 Z2134 34),Z3716,Z4150⟩,⟨(R u82 Z1011 82),Z2361,Z3908,(R u82 Z1011 82)⟩,⟨Z1425,(R (R (R Z2778 u22 22) u53 53) u62 62),(R Z4006 u115 115),Z1425⟩,⟨(R u34 Z1813 34),(R u63 Z3240 63),Z4076,(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1932 98),Z3395,Z4100⟩,⟨(R u80 (R u79 Z806 79) 80),Z2224,Z3792,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1222,(R u63 Z2394 63),Z3931,Z1222⟩,⟨Z1465,(R (R Z2959 u123 123) u125 125),(R (R Z4028 u87 87) u115 115),Z1465⟩⟩,⟨⟨Z353,Z2028,Z3572,Z4117⟩,⟨(R u18 (R u1 Z836 1) 18),Z2258,Z3860,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1280,(R u34 (R u18 Z2557 18) 34),(R Z3950 u14 14),Z1280⟩,⟨(R u80 Z1649 80),Z3017,(R Z4046 u120 120),(R u80 Z1649 80)⟩⟩,⟨⟨Z520,Z2096,Z3632,(R Z4135 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2307,Z3895,(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R Z2696 u115 115) u120 120),Z3988,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u98 Z1735 98),(R u63 Z3137 63),Z4063,(R u98 Z1735 98)⟩⟩,⟨⟨(R u79 Z555 79),(R u98 Z2151 98),Z3724,(R Z4155 u115 115)⟩,⟨Z1057,Z2365,(R Z3914 u120 120),Z1057⟩,⟨Z1430,(R Z2880 u55 55),Z4012,Z1430⟩,⟨(R u98 Z1828 98),(R u63 Z3270 63),(R Z4080 u103 103),(R u98 Z1828 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
