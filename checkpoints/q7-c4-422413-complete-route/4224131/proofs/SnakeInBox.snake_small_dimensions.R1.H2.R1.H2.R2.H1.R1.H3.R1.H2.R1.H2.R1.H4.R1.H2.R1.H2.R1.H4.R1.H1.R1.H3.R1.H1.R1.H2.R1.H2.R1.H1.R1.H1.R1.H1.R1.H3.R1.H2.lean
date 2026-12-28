import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2084754 : Store4 := (node (node (node (node (node (lf 155655) (lf 101167352135830) (lf 1843419) (lf 85772107743256)) (node (lf 14295408787) (lf 106115489988768) (lf 110016382146554406048989228) (lf 105564793733166)) (node (lf 8043618172539944263826) (lf 1728595) (lf 1121530463204868280) (lf 15435874371)) (node (lf 860201) (lf 136904298930391) (lf 3547567) (lf 860201))) (node (node (lf 11208351879) (lf 12953526425) (lf 133606435250403) (lf 138548666662936)) (node (lf 47832447049751) (lf 1745097) (lf 843823) (lf 12214362166)) (node (lf 8117414157133615890572) (lf 8929206034056162730178) (lf 3293443) (lf 16107044942)) (node (lf 97318524510375) (lf 9150593986187843141784) (lf 3490135) (lf 97318524510375))) (node (node (lf 13624270987) (lf 103366643826842) (lf 128108608413863) (lf 133051376877596)) (node (lf 1253401) (lf 1663051) (lf 1666395090623021106) (lf 12482887738)) (node (lf 88521357631641) (lf 14564368533) (lf 3359007) (lf 128657491050586)) (node (lf 11289668611578869858322) (lf 53332555817045) (lf 3162467) (lf 11289668611578869858322))) (node (node (lf 5570453523) (lf 16980091067) (lf 7315742795) (lf 133051511095326)) (node (lf 50029859659787) (lf 893005) (lf 16980549875) (lf 123158187999296)) (node (lf 417827) (lf 14430134423) (lf 3359031) (lf 131956831289446)) (node (lf 1548473) (lf 139103053766869) (lf 3277173) (lf 1548473)))) (node (node (node (lf 1204359) (lf 35737953558569) (lf 1794207) (lf 102264782405656)) (node (lf 954848893111279762) (lf 614467) (lf 139104396091597) (lf 117659421818926)) (node (lf 1286173) (lf 63228026216531) (lf 1711436585663037500) (lf 16107724912)) (node (lf 129205167055019) (lf 136903762043033) (lf 3293509) (lf 129205167055019))) (node (node (lf 13356032135) (lf 1116998273120780440) (lf 827491) (lf 100066027552796)) (node (lf 118207768879251) (lf 56630687948871) (lf 925805) (lf 119858981978166)) (node (lf 157232243359766) (lf 5973385299) (lf 3514795) (lf 119861129461846)) (node (lf 96768768688294) (lf 1558296054712647706) (lf 3359067) (lf 96768768688294))) (node (node (lf 13691363466) (lf 35738222026797) (lf 127008761233574) (lf 100066161770526)) (node (lf 972865490711134356) (lf 50033081278475) (lf 134156727894194) (lf 12483076154)) (node (lf 123705863954585) (lf 1761367) (lf 3522847) (lf 138553095848026)) (node (lf 16308953267) (lf 68725718605909) (lf 3309929) (lf 16308953267))) (node (node (lf 12013723795) (lf 139101174472861) (lf 130307900334251) (lf 12482723875)) (node (lf 102815008792731) (lf 15906611405) (lf 16712114389) (lf 133053792796736)) (node (lf 1368103) (lf 53332287348821) (lf 3522871) (lf 131957099724906)) (node (lf 2007229) (lf 139103053766813) (lf 3408249) (lf 2007229)))) (node (node (node (lf 1597587) (lf 66524816023577) (lf 6510321753) (lf 117657945423896)) (node (lf 47830836387863) (lf 1663171) (lf 925803) (lf 126455514972206)) (node (lf 103914654638235) (lf 102158438020455122562727954) (lf 139104127525053) (lf 16912449603)) (node (lf 128654538793098) (lf 136904298930377) (lf 3342663) (lf 128654538793098))) (node (node (lf 2885902347) (lf 1414163272303001626) (lf 1892455) (lf 13087506460)) (node (lf 118207768879239) (lf 127008023060679) (lf 132506990739632) (lf 128655075131446)) (node (lf 88521357615247) (lf 5973385237) (lf 3277077) (lf 128657222615126)) (node (lf 132504104607919) (lf 14832853147) (lf 3539291) (lf 132504104607919))) (node (node (lf 1204243) (lf 35738221912093) (lf 136905372803303) (lf 13087522846)) (node (lf 972878685320454292) (lf 129207314768011) (lf 68727597867123) (lf 133053390143546)) (node (lf 123708011454621) (lf 1540279456911376406) (lf 3326245) (lf 133055940280416)) (node (lf 102816619585683) (lf 53332555767837) (lf 3162479) (lf 102816619585683))) (node (node (lf 14161436819) (lf 175926223011896) (lf 129758144512170) (lf 14630469667)) (node (lf 120407060603019) (lf 647239) (lf 1693419988130267192) (lf 1597518)) (node (lf 100617059360903) (lf 66526426882073) (lf 3506491) (lf 133057014022256)) (node (lf 1396146674501828646) (lf 123709890863261) (lf 3539321) (lf 1396146674501828646)))) (node (node (node (lf 2617434119) (lf 16711622839) (lf 15101272225) (lf 128653061865496)) (node (lf 47830836371475) (lf 1646787) (lf 876647) (lf 136351119769646)) (node (lf 6936696433977169445004) (lf 133604958691475) (lf 139104060407996) (lf 15033172046)) (node (lf 7315234859) (lf 9150593986187843240136) (lf 3277139) (lf 7315234859))) (node (node (lf 11476770955) (lf 103916399648923) (lf 6913024071) (lf 123155772080156)) (node (lf 100615985488007) (lf 1035937878814244998) (lf 64329148424243) (lf 138550679928886)) (node (lf 10671579287) (lf 14832804051) (lf 3375389) (lf 138552827412566)) (node (lf 16107700401) (lf 14698569883) (lf 3440993) (lf 16107700401))) (node (node (lf 1812127763) (lf 12953559227) (lf 131957033582792) (lf 123155906297886)) (node (lf 50029859676187) (lf 630859) (lf 139104933028083) (lf 13087801408)) (node (lf 1008911880453079192) (lf 14564384967) (lf 3326251) (lf 16241279077)) (node (lf 1515699) (lf 68725718556701) (lf 3391859) (lf 1515699))) (node (node (lf 1243039678521843730) (lf 175926223011896) (lf 1941613) (lf 16241279011)) (node (lf 120409073901723) (lf 794703) (lf 136905574121688) (lf 14631329882)) (node (lf 100067236438150) (lf 123709622509781) (lf 3408193) (lf 138554706460786)) (node (lf 101717107957911) (lf 9298167940976811344076) (lf 3391869) (lf 101717107957911))))) (node (node (node (node (lf 155659) (lf 101167352037526) (lf 1843415) (lf 86871619387416)) (node (lf 10537345173) (lf 106115221553312) (lf 139104396091627) (lf 11677491246)) (node (lf 8043618172539944263818) (lf 50033618231379) (lf 2072701) (lf 15436636262)) (node (lf 1400875) (lf 123709622509721) (lf 3178821) (lf 1400875))) (node (node (lf 13355835527) (lf 16711688377) (lf 128658297348290) (lf 86871887822876)) (node (lf 47832446984199) (lf 1745101) (lf 647215) (lf 13087719478)) (node (lf 1302559) (lf 8043744303020015894674) (lf 3326211) (lf 16241279054)) (node (lf 97318524510351) (lf 9150593986187708924056) (lf 3539287) (lf 97318524510351))) (node (node (lf 11476885643) (lf 103366643761306) (lf 127558852821190) (lf 136349911810076)) (node (lf 10330573028832560988180) (lf 50033081294923) (lf 134706483585203) (lf 117660227125306)) (node (lf 106113677910173) (lf 16443482325) (lf 3408159) (lf 131956025983066)) (node (lf 11289920815357025861650) (lf 53332555817037) (lf 3309923) (lf 11289920815357025861650))) (node (node (lf 10403094675) (lf 139100906021021) (lf 7315742763) (lf 136350046027806)) (node (lf 50031738740763) (lf 14832738507) (lf 16443662549) (lf 126456722931776)) (node (lf 811043) (lf 14430036119) (lf 3408183) (lf 133056342933606)) (node (lf 1515669) (lf 121510733455517) (lf 3309941) (lf 1515669)))) (node (node (node (lf 1597575) (lf 35737953558553) (lf 1761439) (lf 105563317338136)) (node (lf 1237015) (lf 680003) (lf 131957302051020) (lf 119858445107246)) (node (lf 10478164998020038606868) (lf 50033618214931) (lf 1711436585662906428) (lf 16241942642)) (node (lf 129204361715851) (lf 136904298930389) (lf 3342661) (lf 129204361715851))) (node (node (lf 204807) (lf 1531963) (lf 860261) (lf 102265050841116)) (node (lf 87421443301511) (lf 47834057990151) (lf 925801) (lf 123157516910646)) (node (lf 19193389082) (lf 6241820755) (lf 3547567) (lf 123159664394326)) (node (lf 96768768688270) (lf 1558296054712582170) (lf 3391835) (lf 96768768688270))) (node (node (lf 96217938911371) (lf 35738222026781) (lf 1908841) (lf 102265185058846)) (node (lf 7969822190145161576596) (lf 58829979607051) (lf 134156727763122) (lf 126456320278586)) (node (lf 123708011454623) (lf 48934106587159) (lf 3178789) (lf 126458870415456)) (node (lf 12550824083) (lf 68725718605901) (lf 3244397) (lf 12550824083))) (node (node (lf 14161207443) (lf 16980091037) (lf 130307900137643) (lf 1597475)) (node (lf 102814874558611) (lf 14832738445) (lf 16980549845) (lf 136352327729216)) (node (lf 30239724199943) (lf 66526426882133) (lf 3359035) (lf 133056611369066)) (node (lf 2007189) (lf 139103322218709) (lf 3424633) (lf 2007189)))) (node (node (node (lf 106662426919046) (lf 66524279021593) (lf 193520556802136) (lf 119856968712216)) (node (lf 47830433718279) (lf 1728707) (lf 925799) (lf 128654538260526)) (node (lf 121506840682651) (lf 133605092925651) (lf 139104597410012) (lf 16913031292)) (node (lf 128655344099466) (lf 123709622395033) (lf 3162443) (lf 128655344099466))) (node (node (lf 5033385995) (lf 1414163272302936090) (lf 7047274567) (lf 10469621788)) (node (lf 118209782161559) (lf 127007083520135) (lf 16175169712) (lf 131953610063926)) (node (lf 10805829787) (lf 6241820693) (lf 3375385) (lf 131955757547606)) (node (lf 12886352046) (lf 121510733439131) (lf 3318163) (lf 12886352046))) (node (node (lf 1543675923) (lf 68723839311917) (lf 132506789404873) (lf 10603839518)) (node (lf 1269787) (lf 981896882577490058) (lf 68727329415253) (lf 136351925076026)) (node (lf 123708011454617) (lf 1540278906820018198) (lf 3162407) (lf 136354475212896)) (node (lf 133603213631667) (lf 68725987057741) (lf 3285391) (lf 133603213631667))) (node (node (lf 7748434236364146507923) (lf 175926223011896) (lf 1062978719843958954) (lf 15033172003)) (node (lf 120409073885339) (lf 5302214727) (lf 1693419988130136120) (lf 14362001475)) (node (lf 127005875364007) (lf 66526963769429) (lf 3522875) (lf 136355548954736)) (node (lf 1396146674501828630) (lf 139103322218653) (lf 3187075) (lf 1396146674501828630)))) (node (node (node (lf 4764917767) (lf 106115288719513) (lf 123709823844512) (lf 131951596797976)) (node (lf 47832446984211) (lf 1679555) (lf 876623) (lf 138550143057966)) (node (lf 8117414157133615939732) (lf 133605361377491) (lf 3162371) (lf 827470)) (node (lf 7315365933) (lf 8265118743802991411352) (lf 3359063) (lf 7315365933))) (node (node (lf 13624254603) (lf 102816351084699) (lf 6912794663) (lf 126454307012636)) (node (lf 118209782145159) (lf 14564270279) (lf 1666395641519816786) (lf 105565599039546)) (node (lf 10671579279) (lf 16443416787) (lf 3391773) (lf 123159932829786)) (node (lf 1466419) (lf 14698504347) (lf 3490145) (lf 1466419))) (node (node (lf 3422740499) (lf 106115557187741) (lf 136355080093896) (lf 126454441230366)) (node (lf 50031738724379) (lf 6241755211) (lf 136905641320661) (lf 12885540928)) (node (lf 1008911880453062808) (lf 14564384919) (lf 3522863) (lf 16643981413)) (node (lf 1548467) (lf 68725718491165) (lf 3424627) (lf 1548467))) (node (node (lf 86321931657363) (lf 106115557171377) (lf 68727060930667) (lf 16643981347)) (node (lf 120409073868947) (lf 925775) (lf 136905574121656) (lf 15033172035)) (node (lf 126455515504774) (lf 136903762043093) (lf 3440961) (lf 138555109113976)) (node (lf 101717107859607) (lf 8265136760400524181660) (lf 3416479) (lf 101717107859607))))) (node (node (node (node (lf 9518817198302440800262) (lf 100617260679318) (lf 1843359) (lf 95667712540696)) (node (lf 117108525703317) (lf 1597507) (lf 132507057873101) (lf 13087653934)) (node (lf 8043618171440365453450) (lf 63227757764691) (lf 68727329235005) (lf 15704342595)) (node (lf 90068884478223274941366282) (lf 136903762043081) (lf 3195205) (lf 90068884478223274941366282))) (node (node (lf 11208417415) (lf 16711622809) (lf 133056343859394) (lf 10469269532)) (node (lf 87421443301523) (lf 116561924391106) (lf 13503521123394619293742) (lf 12214452278)) (node (lf 157232243359766) (lf 8929188018558074372242) (lf 3350935) (lf 16643981390)) (node (lf 97318524477583) (lf 1794139) (lf 3211609) (lf 97318524477583))) (node (node (lf 13624369291) (lf 102816283967642) (lf 127558852821158) (lf 138548935098396)) (node (lf 119307817394327) (lf 58829979623499) (lf 133605898215603) (lf 119859250413626)) (node (lf 123705863954589) (lf 14832803989) (lf 3440927) (lf 133055537627226)) (node (lf 12550856883) (lf 68725987057755) (lf 3342691) (lf 12550856883))) (node (node (lf 14161191059) (lf 12953559197) (lf 7181459531) (lf 138549069316126)) (node (lf 87421711769747) (lf 15906480331) (lf 139104933028053) (lf 128655746220096)) (node (lf 368681) (lf 972895731106496662) (lf 3424567) (lf 136354877866086)) (node (lf 2007225) (lf 139103053766861) (lf 3252619) (lf 2007225)))) (node (node (node (lf 1204363) (lf 66524816023607) (lf 123159933796510) (lf 13087473688)) (node (lf 47830433718291) (lf 811075) (lf 138554371817676) (lf 123156980039726)) (node (lf 1279072875734867994) (lf 102157552558725185994768402) (lf 1711436585126035516) (lf 16643981379)) (node (lf 129205167022219) (lf 123709622493337) (lf 3162439) (lf 129205167022219))) (node (node (lf 335897) (lf 33539064487963) (lf 893029) (lf 105563585773596)) (node (lf 100615985504407) (lf 56630687883271) (lf 132507057856689) (lf 12214640694)) (node (lf 19193389078) (lf 5704933397) (lf 3383707) (lf 14362124374)) (node (lf 96768768655502) (lf 1558295504352788506) (lf 3440987) (lf 96768768655502))) (node (node (lf 96217938911367) (lf 68723839311931) (lf 66528037642281) (lf 105563719991326)) (node (lf 972878684850667668) (lf 99740291179273090748661770) (lf 133605831098546) (lf 128655343566906)) (node (lf 106113677893785) (lf 1540279456911474758) (lf 3227941) (lf 128657893703776)) (node (lf 16308986035) (lf 68725718605853) (lf 3309933) (lf 16308986035))) (node (node (lf 12013756563) (lf 1581121) (lf 129207851638955) (lf 639011)) (node (lf 120407060603027) (lf 15906480269) (lf 2039929) (lf 138551351017536)) (node (lf 56628540203047) (lf 66526963769431) (lf 3391803) (lf 136355146301546)) (node (lf 1098981675520901268) (lf 123709890928797) (lf 3449251) (lf 1098981675520901268)))) (node (node (node (lf 319495) (lf 12953526455) (lf 15101305049) (lf 123155503644696)) (node (lf 47832447000599) (lf 1859779) (lf 925775) (lf 131953073193006)) (node (lf 121506572230805) (lf 118211795902611) (lf 139104597409980) (lf 14362001486)) (node (lf 1053944579064422538) (lf 136904298930329) (lf 3342667) (lf 1053944579064422538))) (node (node (lf 5033517067) (lf 1414162721943142426) (lf 7047274535) (lf 117658213859356)) (node (lf 100615985488019) (lf 127008023044231) (lf 16175136944) (lf 133053121708086)) (node (lf 10805829783) (lf 7852433429) (lf 3424537) (lf 133055269191766)) (node (lf 16107577518) (lf 121510733373595) (lf 3375457) (lf 16107577518))) (node (node (lf 1812111379) (lf 68723839311901) (lf 136904835915977) (lf 117658348077086)) (node (lf 17044376608779) (lf 1053954476615417994) (lf 13724918087124272316500) (lf 138550948364346)) (node (lf 1008894837821505688) (lf 14564384979) (lf 3309863) (lf 138553498501216)) (node (lf 133602945163411) (lf 53332555702301) (lf 3309935) (lf 133602945163411))) (node (node (lf 1220629) (lf 21475369020) (lf 129758144315562) (lf 15435874339)) (node (lf 102815008776339) (lf 6510207053) (lf 1693419987324829752) (lf 14362894422)) (node (lf 127005338427527) (lf 66526963769369) (lf 3350935) (lf 138554572243056)) (node (lf 1396146674501730326) (lf 139103053717661) (lf 3219847) (lf 1396146674501730326)))) (node (node (node (lf 4765048839) (lf 136902151184567) (lf 1859683) (lf 133051108442136)) (node (lf 30238650327047) (lf 1745091) (lf 876591) (lf 102266795671606)) (node (lf 8117414157133615939724) (lf 133605092909203) (lf 3187075) (lf 15435874382)) (node (lf 1433647) (lf 9150593986187843240088) (lf 3408215) (lf 1433647))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 128108608643271) (lf 128653330300956)) (node (lf 7895918115861830975622) (lf 15638012103) (lf 1666395641519816754) (lf 12482797626)) (node (lf 10671546511) (lf 14832836821) (lf 3490077) (lf 14630559834)) (node (lf 63225878470707) (lf 990912328639266970) (lf 3514795) (lf 63225878470707))) (node (node (lf 5570224147) (lf 139101174472891) (lf 136355549880520) (lf 128653464518686)) (node (lf 32437673615379) (lf 7315497035) (lf 16712114419) (lf 117660629778496)) (node (lf 319523) (lf 119311441649815) (lf 3162419) (lf 16912449637)) (node (lf 1466517) (lf 123709890978005) (lf 3506547) (lf 1466517))) (node (node (lf 10268876947) (lf 106115490054320) (lf 68727060930637) (lf 16912449571)) (node (lf 120409073868939) (lf 794701) (lf 136905573990584) (lf 15033983072)) (node (lf 126456052375686) (lf 119311441764505) (lf 3506497) (lf 126456052375686)) (node (lf 100617327796375) (lf 9298167940976811344028) (lf 3539325) (lf 100617327796375))))) (node (node (node (node (lf 1138823) (lf 1515577) (lf 1794263) (lf 100065759117336)) (node (lf 14295441557) (lf 581699) (lf 139104127639757) (lf 11677581358)) (node (lf 8043618172539877081226) (lf 63228026200147) (lf 1711436585663037532) (lf 15705071722)) (node (lf 102816082649227) (lf 119311441666201) (lf 3260741) (lf 102816082649227))) (node (node (lf 13355901063) (lf 136902151184537) (lf 133056612294850) (lf 95667980976156)) (node (lf 100615582834835) (lf 1630279) (lf 1974385) (lf 117659958689846)) (node (lf 157232243359766) (lf 1744981) (lf 3449251) (lf 16912449614)) (node (lf 96218744414351) (lf 1558296054712647754) (lf 3293529) (lf 96218744414351))) (node (node (lf 13624500363) (lf 1548349) (lf 127558852591782) (lf 95668115193886)) (node (lf 828750302635278484) (lf 58829979639883) (lf 134156727894226) (lf 123157785346106)) (node (lf 106113677910169) (lf 9003002018649834406036) (lf 3490079) (lf 136354072559706)) (node (lf 12282388627) (lf 53332555816989) (lf 3178857) (lf 12282388627))) (node (node (lf 10403111059) (lf 16980123837) (lf 7181262891) (lf 11677319203)) (node (lf 87421711769739) (lf 13758980237) (lf 16980582645) (lf 131954281152576)) (node (lf 1315106069726691362) (lf 1777753) (lf 3506487) (lf 138553901154406)) (node (lf 1548437) (lf 121510733389981) (lf 3375481) (lf 1548437)))) (node (node (node (lf 1597579) (lf 66524279136281) (lf 1843297) (lf 10201186328)) (node (lf 30238650343447) (lf 1630403) (lf 138554573168844) (lf 11677769774)) (node (lf 88521223397525) (lf 102158438002440724053245970) (lf 139104664527069) (lf 16644595832)) (node (lf 102266259726474) (lf 136903762026649) (lf 3211591) (lf 102266259726474))) (node (node (lf 1138699) (lf 1414163272303001642) (lf 958565) (lf 10469531676)) (node (lf 100615582834823) (lf 12027736546106338197510) (lf 16175169768) (lf 126456051843126)) (node (lf 157232243359766) (lf 7852466261) (lf 3178773) (lf 126458199326806)) (node (lf 96218677297294) (lf 14832853203) (lf 3490139) (lf 96218677297294))) (node (node (lf 86871016292486) (lf 68723570860061) (lf 13282160193960349040680) (lf 10603749406)) (node (lf 972878685320454294) (lf 129207314784459) (lf 2007157) (lf 131953878499386)) (node (lf 123705863938201) (lf 1540279456911474710) (lf 3309861) (lf 131956428636256)) (node (lf 16308920467) (lf 68725987057749) (lf 3342701) (lf 16308920467))) (node (node (lf 14161240211) (lf 175926223011896) (lf 129758144512202) (lf 14362001443)) (node (lf 102814874558603) (lf 647243) (lf 1693419988130267224) (lf 639043)) (node (lf 88859811084653856798556166) (lf 53332287348761) (lf 3440955) (lf 138554169589866)) (node (lf 1499191) (lf 139103322218701) (lf 3506553) (lf 1499191)))) (node (node (node (lf 581639) (lf 12416639129) (lf 15101304993) (lf 126454038577176)) (node (lf 30238650327059) (lf 1459221260487196738) (lf 925743) (lf 133052584837166)) (node (lf 121508719763613) (lf 133605361361107) (lf 139104597278908) (lf 14630469710)) (node (lf 4094009387) (lf 136903761928345) (lf 3162451) (lf 4094009387))) (node (node (lf 10403029131) (lf 103916399648939) (lf 57731273252903) (lf 119857237147676)) (node (lf 118209782145171) (lf 963880284776317062) (lf 1990771) (lf 136351656640566)) (node (lf 10805829775) (lf 14564368595) (lf 3522841) (lf 136353804124246)) (node (lf 131954281685166) (lf 14698569931) (lf 3408225) (lf 131954281685166))) (node (node (lf 3422724115) (lf 68723570745373) (lf 136905372803273) (lf 119857371365406)) (node (lf 32437673631771) (lf 1679437) (lf 13724936101522781798484) (lf 12885450816)) (node (lf 1008911880453079196) (lf 119311441748119) (lf 3309867) (lf 16107044965)) (node (lf 133603213598867) (lf 68725987057693) (lf 3359091) (lf 133603213598867))) (node (node (lf 1243039678253408274) (lf 21475369016) (lf 129207784521898) (lf 16107044899)) (node (lf 102815008776331) (lf 7584096335) (lf 136905641238745) (lf 14630469699)) (node (lf 127005875298439) (lf 12691900403601495457816) (lf 3375425) (lf 136355683172466)) (node (lf 1396146124410372118) (lf 139103053652125) (lf 3375485) (lf 1396146124410372118)))) (node (node (node (lf 10134610055) (lf 136901614297241) (lf 106993846205060452603936802) (lf 136349643374616)) (node (lf 47830836371463) (lf 1679561) (lf 843855) (lf 105565330604086)) (node (lf 8117414155484147122316) (lf 133605361344659) (lf 3260675) (lf 15704342606)) (node (lf 166029410254886) (lf 9150562459341049888920) (lf 3424599) (lf 166029410254886))) (node (node (lf 11476787339) (lf 103366643826858) (lf 128108608643239) (lf 131951865233436)) (node (lf 7896026205551422750854) (lf 15638143177) (lf 1666395641519685682) (lf 13087752250)) (node (lf 720663361889681550) (lf 16443449557) (lf 3522845) (lf 126458467762266)) (node (lf 63225610002451) (lf 1810525) (lf 3539297) (lf 63225610002451))) (node (node (lf 5570256915) (lf 12685107357) (lf 1925227) (lf 131951999451166)) (node (lf 32437673615371) (lf 761933) (lf 139104664576213) (lf 119859653066816)) (node (lf 352291) (lf 14430134471) (lf 3277107) (lf 128658296356966)) (node (lf 2007219) (lf 139103322218715) (lf 3539315) (lf 2007219))) (node (node (lf 117108257235091) (lf 106115490054304) (lf 68727060930605) (lf 100067235512366)) (node (lf 8043492070650799079562) (lf 925793) (lf 136904768684216) (lf 1597541)) (node (lf 7046897705) (lf 123709622509769) (lf 3522881) (lf 7046897705)) (node (lf 101167352135846) (lf 9298167940976811278492) (lf 3383707) (lf 101167352135846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1dcc3a982f70e49 0x124c24a871c8efb 0x1d8424b86908eff 0x124c25086948f03) (w 0x17fc2a047818f02 0x4a43c2c5770f07 0x1e262ff85768f0f 0x186a3c5c78504e9)) (q (w 0x1e363b9874f06ea 0x1b4c3c7c0e30251 0x15fa3c8c7470cc6 0x1e4e13b857f8a56) (w 0x151c13b85290af9 0x1e5e06982408f2b 0x15ec3ccc5ed0bd5 0x1e7613b84f10f37))) (q (q (w 0xa923cfc4210885 0x1e0c2f34387870e 0x17b42dc47a1825a 0x16d23d2c5eb0f47) (w 0x1ea609687a78f06 0x16d23d5c5ff0bcd 0x17fc2b547ad8bfe 0x1ebe2bd82768ad7)) (q (w 0x1ec627985eb0a4e 0x15823d9c5ed0af5 0xa5423747ab8f56 0x81c10047b58522) (w 0x1ee629485ee8f6f 0x6ba2a4c52b0a91 0x5c410147bb8312 0x74c11f47bd815e)))) (q (q (q (w 0x1d0c1e3863e8f7f 0x1f0e050878e8f83 0x18da3e2c24b0c7d 0x192a3e3c2730496) (w 0x1b3a3e4c6470312 0x1f3636387cb85fe 0x1d823e7c08b0401 0x4aa3e8c4910932)) (q (w 0x75c00947d381c6 0x15762f9855c8fab 0x9c23ebc20d03e1 0x91c3cb47d9849a) (w 0x1f6e047812c8f2f 0x8bc3eec56b0aed 0x1f8612682730fbf 0x12ba3f1c5450259))) (q (q (w 0x5cc22247e58906 0x1fa61c484fe8fcf 0x11ba3f5c4d90995 0x1e1409647ed8906) (w 0x174c2c347ef84ea 0x17ec2db47f18a62 0x115c27c47f38bf2 0x1fde13182408feb)) (q (w 0x4a3fcc14f0cb1 0x81c06847fb8dea 0x1ffe29685f68ffb 0x15f42ddc5bd0b75) (w 0x149e29385649003 0x15e22a0c7ff0a81 0x9d4401c5f90bf6 0x3b40788012900b))))) (q (q (q (q (w 0x3c62ff85a881db 0x14a42b845a98b6a 0x15b62fd856c900f 0x201c2d748098a86) (w 0x1afc07686c4900f 0x203637c80129017 0x202c07980eb01de 0x203e07885f69017)) (q (w 0x4a408c7130025 0x1bf400948138db2 0x205e35f8012902b 0x1de14b87f100ed) (w 0x154414b85250b15 0xfbc1f582a48fe3 0xdf61be83869033 0x4021c3c1730351))) (q (q (w 0x1582080c103001a 0x1eac0fa41038bfe 0x1ee63dc84f29037 0x15da40ec79b09e5) (w 0x20860fa881f8206 0x159a411c1bb0461 0x151c0fa88258a52 0x20a62f6859e904f)) (q (w 0x20b61a8882b8a8a 0x179c417c5ff0b35 0x20ce29385449063 0x156a41ac6a30025) (w 0x1ee42d0455b8a56 0x1a9c10687368f73 0x5cc10248378dba 0xf961f282a49073)))) (q (q (q (w 0x1aac353836d0d6d 0x20f641785b49077 0x151a41fc5fb0bf1 0xe2427e45298a52) (w 0x166e3c4859a8a8f 0x1aac370820d0ea5 0x210612c86c28f13 0xa5a421c82d024d)) (q (w 0x125432948458b06 0x14942a848478cbe 0xf40d7452582ce 0x212626c84fc8aa3) (w 0x8fa425c4dd09f9 0x9d2426c2410086 0x6240d4484f9002 0x214e0c4847490a3))) (q (q (w 0x11c242ac1b104f9 0x17ec2d548578842 0x133242dc59d10b3 0x20cc092485d8842) (w 0x1d9c228877490bf 0x218e2a4812490c3 0x219634d81b10ee9 0x219e39984510e5d)) (q (w 0x15962b285ed0fc5 0x21a634884510d29 0x4b2435c1db03fd 0x5cc435486d905a) (w 0x197c248865c90d7 0x21c60b9844690df 0x194a439c173035d 0x197243ac65b093e)))))) (q (q (q (q (q (w 0x21e632988778936 0x21ee126824b0c89 0x21f6320824b0da1 0x21fe31382550d35) (w 0x220631e82550edd 0x220e34084a30db5 0x221614782950891 0x211a443c7950259)) (q (w 0x90a444c87508a2 0x4a2a8c1870aa2 0x127c397488b8d0a 0x1bc4009488d8e2a) (w 0x18e406c873a911f 0x224e0c381aa9123 0x225624c84930ed1 0x225e12c81c5047d))) (q (q (w 0x226605381d10401 0x1a5244dc2bf0969 0x1a4a44ec769093a 0x227644e84970922) (w 0x227e346849d0e99 0x18e43aa83cd0e75 0x14b42bb82769143 0x176e2f685da9147)) (q (w 0x17fc2eb48a58ade 0x9ca453c5770bff 0x22ae28588a99006 0x1764456c5fb0ac5) (w 0x22c60dd823e915f 0x142c3ffc7ff0bad 0x22d617f87329167 0x22de0ec81e10481)))) (q (q (q (w 0x9ca2f4c83f0bd1 0x1f7411848b98aee 0x17cc28d48bb84e6 0x59c002854b117b) (w 0x22fe1ba84f28a97 0x902460c4d10cc5 0x17ec2ec48c3848e 0x23162ff85e68bb3)) (q (w 0x6ec29685d70979 0x11e4257452d8aee 0x49629481248baf 0x954463c57704e9) (w 0x1db410686e49193 0x230646086649197 0x146e28e851b0009 0x12d228ec1b11169))) (q (q (w 0x134425f48cd8362 0x7d43d584f4919f 0x23463ee82748f57 0x142a469c24d04e9) (w 0x64c0d748d5900a 0x7cc451856091af 0x82c106861e9147 0x236e3ee823291b3)) (q (w 0x215434648dd84e6 0x14ac2b948df8e9e 0x15ce268850a8a57 0x17da45fc20f117d) (w 0x11423b48e18ad6 0x51c30a48e38086 0x1d4c0f78789041e 0x239e17d874e91cb))))) (q (q (q (q (w 0x23a601f804108ed 0x1c82475c20d04ed 0x1e9427a48ed85fe 0x23c6241847091df) (w 0x145a479c1890355 0x144a47ac4cf048e 0x83432648f78906 0x1b64106870e91f3)) (q (w 0xf861f083e491f7 0x7ca1f2c8ed0e31 0x23fe04788fd90be 0x6c432f4901841e) (w 0x77c28b490385fe 0xefc2678516920b 0x14640f48512920f 0x242e0de82309213))) (q (q (w 0x9ca486c453095d 0x17cc2cb47b38f66 0xc34487c5830b2f 0x17cc2c9430d852e) (w 0x244613b860a8b27 0x13d2489c4d10e4d 0x97428b49158896 0x246610786ea922f)) (q (w 0x18b248dc2fb0dcd 0x206c278491d849e 0x247e22d84ae9037 0xdfe1bc837f0549) (w 0x16aa490c3910549 0x231425f48ad915a 0x13fa491c4d109e6 0x13ca492c4f903ca)))) (q (q (q (w 0x24a6268892786e2 0x13e2459c8b3097d 0x133c278492b88b2 0x24be0c581ae925b) (w 0x24c614181e10501 0x22f42c14933836a 0x9122c1c297000a 0x1fc40b348bd83a6)) (q (w 0x24d617d87328fe3 0x144a49bc2470a31 0x36c31a4939867e 0xaec15b493b8e52) (w 0x213e4278412927b 0xff61fe82a307fd 0x8021ffc1d30409 0x74c49fc24103c2))) (q (q (w 0x250e17d86949283 0xd0c26349458d0e 0x25263d38412928f 0x244094494b8252) (w 0x253e0e984cc929b 0x150a4a8c1c70401 0x202409549538bf6 0x22b40f949558462)) (q (w 0x22b618481bd0752 0x255e16182c90b05 0x7ca4acc8090465 0x78427e45658aca) (w 0x257612a827292b7 0x123240ec81d04e5 0x3e4120495f85d2 0x112c26784ee81f3))))))) (q (q (q (q (q (q (w 0x1aa418486a692c3 0x12d24b1c4090816 0x53413f496588a2 0x254e4a985aa92cf) (w 0x25a607183ab0f1e 0xc2e18583030b05 0x25ae1c9838d0549 0x24824b6c21104ed)) (q (w 0x3641d549218716 0x257c257496f858e 0x77c0f4823e92bf 0x25ce06b812892e3) (w 0x2534048836f1059 0x25d61e283aa905b 0xea42d4c5a90825 0x131c0ef84cc92ef))) (q (q (w 0x25ee0e484c892f3 0x131a4bec2f70d19 0x2606210897f89c6 0x7cc412c8250b41) (w 0x261617c868c9307 0x7ca4c3c2470485 0x20cc0f949898376 0x262e24f86909067)) (q (w 0x1e8e2cf87a30825 0x262c343498d86a2 0x4b24c0c981131f 0x264e1a789919056) (w 0x22f24cac0a11085 0x162c14b48bd831a 0x265e17c86868b17 0x104a4ccc26904fd)))) (q (q (q (w 0x17e62fc85fb0b6e 0x259a4cdc3c50a0e 0xefc209499d84b6 0x26860148444933f) (w 0x14322b0c7ad0ac1 0xbfc34a47ad9006 0x16862de85a09347 0x25724d2c18d0fa9)) (q (w 0x15a24d3c5bf0afe 0x87c27e45698b02 0x25f64be86869353 0x9fa4d5c24f0461) (w 0x1ecc2f549ad82a6 0x4a23d9c4f50bd7 0x167e2cf85ed0a8a 0x5ea4d7c56903ed))) (q (q (w 0x26c60ff8201004a 0x1e024d9c40112f9 0x1a144c082a5090a 0x260621089788f03) (w 0x25f434a47818f02 0x26d6050812892fb 0x135c2c485b30bc5 0x20a41a749b7852e)) (q (w 0x26ee03582009373 0x26f622480270409 0x25ea4dfc18f08ed 0x256c28b497b89ba) (w 0xa9419b833912b7 0x104a4e0c48709b2 0x16a41d349c38b6a 0x271626e84c88b53))))) (q (q (q (q (w 0x123a4e3c42100e2 0x100c4e383230546 0x263c1d289a30d1a 0x268e34287811382) (w 0x1a544d189b30d15 0x111401482b69347 0x270622589b38886 0x1e024e3c45d0885)) (q (w 0x11744d949c986be 0x268c4e386851392 0x1a2a4d1c98f0842 0x114427c49c98802) (w 0x273616989be9397 0xadc4e7c1790891 0x7240e689cd000e 0xc4c19d84c90842))) (q (q (w 0x268c24282a5062e 0x263c21087810d0a 0x268e26c85128f03 0x273626e81c90995) (w 0xa5a4e8c0e30755 0x243c14b45898b12 0x274e22584ae921f 0x7ca2d7c5bd0b5d)) (q (w 0x269c20949d58142 0x11bc02382d2934f 0xb0423749d788e2 0x276e123827c93b3) (w 0x9024eec0d30751 0x206428949df84b6 0x278e4c0898e93c3 0x4aa4f2c451095d)))) (q (q (q (w 0x16ae2d585fb0a86 0x189c06c89e78752 0x27ae06c812a93d3 0x27b6100802503fd) (w 0x10924f7c21d09f9 0xa4c1914425852a 0xade14782b68647 0xc82169c29105a5)) (q (w 0xa4c19243218526 0xae614782b8864b 0x24f216ac29105a9 0x57c0c2493d851e) (w 0x616215844e82bf 0xb32227c42f09ad 0x10bc26a42cd8512 0x70e0b081c289ab))) (q (q (w 0x12020b0c1610381 0xa2c18841c1885a 0xc3e145830e8623 0xaba0b7c15d02dd) (w 0x58c20f42af850e 0x1206025892e883f 0x255a13dc27b10d5 0xa2c18544d78512)) (q (w 0x148629080048617 0x12291c5230009 0x15340b340058a3e 0x59e2a781668a3f) (w 0xa5a2a6c585052d 0x175425242978b0e 0x12962e884a48a9f 0x14d229dc5fb0a75)))))) (q (q (q (q (q (w 0x16f429e45358bda 0x14de2c085368a7b 0x170229fc5810a7d 0x17cc2c645818be6) (w 0x154e2f985528b0b 0x1532252c5f30949 0x179428f454d8bea 0x162e980048a3f)) (q (w 0x169a14bc5d3052d 0x16cc29045878b66 0x16262d985888a43 0x148a2acc5750ab1) (w 0xa3420f45238aea 0xa54211441f8852 0x15d614a80128847 0x4a2c6c66b0025))) (q (q (w 0x1bfc0094285850a 0x16ce32880128b4f 0x4a2dec7030025 0x1c2400945c18e16) (w 0x174e31880128ba3 0x4a2eac70f0025 0xdac2c445e58e0e 0x17ce2bf82748bdb)) (q (w 0x1c400982b50645 0x17ee0f282008beb 0xadc264844902f2 0xc8c004806b00e2) (w 0x100c20082d30546 0x108442b846f008e 0x19ae3c089e3131e 0x26aa37fc56d0461)))) (q (q (q (w 0x1c4264478181b6 0x2532435c4c70646 0x92c139492f81c6 0x26ae17484b292af) (w 0x15924f1c48913c1 0x10c0c849f1811e 0x90402180fe93e7 0x13cc418834e93eb)) (q (w 0x27e6048812c93ef 0x13d237fc6ff0a85 0x26d24fdc5450f32 0xce44a349fd81b2) (w 0x132419d84cc928f 0x2806050856493ff 0x12ba501c49b0d25 0x3a4120448d891a))) (q (q (w 0x27c04c8522940b 0x203c1d54a07825a 0xf3406d8a098a1a 0x136c4e54a0b849e) (w 0x2e405a8574941b 0x1a4c24d8686941f 0x17cc2d8466b8cd6 0x2016402850c8be7)) (q (w 0xc8a4e0c41d1381 0x6cc4b24a1180d6 0x285629185c49427 0x15dc50bc7830255) (w 0x9dc3cd84f49433 0x286e257844b0f37 0x9fa50ec5770fb1 0xc042654a1f8442))))) (q (q (q (q (w 0x412511c1bb1443 0x3644a641058012 0x5443028627144b 0x16ac1d54a2782a6) (w 0x75405a82009453 0x13ec21f81fe9457 0x28be228895e945b 0x20123dbc1bb0f6d)) (q (w 0x201622884af08f2 0x26e62a283711371 0x276a518c25d0a31 0x28444349db840e) (w 0x28361c58a0c9467 0xea251ac4790a0d 0x216c1a74a37901e 0xdc404883a91473))) (q (q (w 0x11e44eb4a3b8612 0x17dc25d8507083a 0xea42d680f10bb6 0x27de04a89f6947b) (w 0xc2406c8a3d1405 0x101434486870c8e 0xefc34c84d10806 0xfb431383eb0d36)) (q (w 0x1a1415283dd0d16 0x263a1eec66b0d2e 0xd0c19e89451396 0xf761ee8685054a) (w 0x25344c7c9530751 0x54c323860501b2 0x28dc2854a3d8296 0xea251bc24f01b6)))) (q (q (q (w 0x28fe28587810972 0xd3c2cdc59b04ed 0x191c1b882110122 0x53c0a286810c0a) (w 0x6f447e414582a2 0xf3412a88d49483 0x98c28b48d589a2 0x29161ee841a9487)) (q (w 0x289c4dcc0911371 0x18140a586470612 0x2541a74a2782a6 0x29260108012948f) (w 0x27da525c1bb0f9d 0x2444c949f7841e 0x176425d4a4d86e2 0x12ec4e084ee949f))) (q (q (w 0x134447b869a9383 0x126c34886931382 0x20bc2ec85e7093e 0x191c048834f0b3a) (w 0xd9c34284050d0e 0x19ac34b86890612 0xde41c6833f0c0a 0xf7434282a5148a)) (q (w 0x135a1bcc9450d32 0xbcc1a9809f0132 0x151442c8829075a 0x189c06c812b0a86) (w 0x18140a4814f0c8e 0x266333868f06e2 0xe361d682f30699 0x150c2a288591052)))))))) (q (q (q (q (q (q (q (w 0x191c31380d90256 0x270604c8149029e 0x191c528c091069d 0x13cc2f38405105e) (w 0x13ca529c21109a2 0x15fc2f3827311ea 0x191a52ac5a3105e 0x29541a78091080a)) (q (w 0x18141088a530d36 0x289c34080991382 0x173204cc6870612 0x107a4e0c1c10b12) (w 0x100c3444a15942a 0x1a1415283270132 0xde4335869707ba 0xaa442140998d32))) (q (q (w 0x26604c89c886f3 0x27260f984b909e5 0x1e0c4b6c57712d9 0x294e06b812a944f) (w 0x1fc251bc3cd146d 0x291223ec47f08fa 0x1a1415280990716 0x29160f0851688ff)) (q (w 0x28f252bc4e512b5 0x28f60a88627079a 0x28f424f8a130d21 0x100c3448309128a) (w 0xe2c1ee8a570d36 0x11fc34282a50132 0x1a1c33586970d16 0x148c2c882ae8133)))) (q (q (q (w 0x11fe272851287bb 0x28fa04cc4010131 0x1a022c8c3cd01b6 0x142c123887f143e) (w 0xea430280f10bee 0x1a6c06c84d11476 0xefc1f888190c4e 0x1a5c18480990d0a)) (q (w 0xf341d4487f8cd6 0x21fc20d4a3d81b2 0x100c20286890c8e 0x2934302487f8d32) (w 0xf344f44a3f829e 0x7a447b46278c4e 0x1a4c24489e98a32 0x1a6c24a849b0d2a))) (q (q (w 0x191c1848a3f0c4e 0x105c20184050d12 0x1a5c34c86870132 0x21fe345887f0cd6) (w 0x259a51fc1bb0481 0x13ba52bc25b0436 0x274e2d6879913a6 0xe9c2e183c90b11)) (q (w 0xd3425d82f3083e 0x13bc2f3882f0bfe 0x12bc48f844b0862 0xb5c22f848513a6) (w 0x280c1e4c30909a2 0x1a3c2018689128a 0xd9c34380990d06 0x251634c866b0d2e))))) (q (q (q (q (w 0x26424384891139 0x1a6c04c83ef1212 0x26643f868b128a 0xc3a43fc2e308dd) (w 0xbc41a6489d921e 0xe9a487c5ad1052 0x243e487894585de 0x243a4e9c17f0309)) (q (w 0xfdc152490f8612 0x9ac28a4a5987ea 0x24e619e893894b7 0x141c285819b0381) (w 0x172e2e581c08337 0x297615884530885 0x141c2ebc44b0bad 0xc041d44a5f89de))) (q (q (w 0x298e2108a5c94c3 0x131a532c42108dd 0x13ba533c4df0626 0x13842644a69889e) (w 0xd4402e831094d7 0x94c3f8405d869a 0x13bc4e984f28fe3 0x1214167846e93a7)) (q (w 0x29be129827494db 0x142a538c4530fc9 0x20042094a738bf2 0x17340cd4a7584e6) (w 0x22c096419b8b12 0x112415e84448b9b 0x29e6050812c94ef 0x104a53dc24b109d)))) (q (q (q (w 0x143c2634a7d87ae 0x299417189d694ff 0x76c1214a818842 0xafc3f24a83848a) (w 0x2a1e0778242950b 0x110c3484a89831a 0x17ee2fd84c89517 0xa4035807102f2)) (q (w 0x114c53b879f0646 0x2a3615084211302 0x2a3e169800d0645 0x2a2a04cc4010131) (w 0x176425d849f083a 0x1814048834f0b3a 0xd9c1c982bb057e 0x1a640a286269517))) (q (q (w 0x1a2418482f90d1a 0x16c04f84d6828b 0xbcc1a6835306d6 0x3c42ff83a7097e) (w 0x11e428385f7105e 0x127c3488453095e 0x2a2c0a2841b077e 0x191c34583090132)) (q (w 0x1a5c26884050802 0x1a6c34c86670d1e 0x16e17c868d0d12 0x262c2298a8d0919) (w 0x16c335829f0802 0x16e4a182f90d1a 0x51614f84530919 0xdae41f879914bd)))))) (q (q (q (q (q (w 0xbe4346840300b5 0x189e244890880b7 0x1f944eb84530849 0x1a1450186678906) (w 0x100402d8099053e 0x2664a182f90d1a 0x1a4a347c1d303fd 0x127c24d869114e2)) (q (w 0x1a3404c866b0d23 0x16e4a1805b05f2 0x26624a86910d29 0xa92335c4831435) (w 0x27921f1c3e707c6 0x87413e43e78906 0x1a4e3f9850c8d23 0x144a34ac02902f1))) (q (q (w 0x1a5422146998912 0x7641014695888a 0x29c60bb8a5f840a 0xd9c27e4a8b8172) (w 0x2a461038276951b 0xdee1c2837b0549 0x2a4e22182bb1365 0x2a561cb838f0549)) (q (w 0x249254bc4511249 0x12142574a9988ae 0x13fa54ec37b1537 0x98428b4a9f844e) (w 0x110a551c4e71543 0x86427e4aa58896 0x2aa60e28240954f 0x11444c54aab84be)))) (q (q (q (w 0x262e4a1805b124a 0x21a624f849510d1 0x16a556c24d109d 0x2a6c4a14aaf90d2) (w 0x16c4c286851242 0x16e5018aaf1316 0x13324a1c4dd154d 0xf844d14985863e)) (q (w 0x268e12688049317 0x4a2501c7930b7d 0x280c2094aa7811e 0x2ac60e98240955f) (w 0x1374559c1cd0995 0x2ade26e84f8956b 0x1e4c2d84ab988ae 0x164612785909577))) (q (q (w 0x6c019805907b9 0xd3c1a683a70752 0x2af63c187da87bb 0xb3219dc33b0549) (w 0x291a2c9c8450b26 0x87c34a4a4786de 0x11fc1524abf89fe 0x354503447f87c2)) (q (w 0x121c48440d58256 0xf72560c2a5140f 0xdac2dc43dd8612 0x66a1b5c4130b6e) (w 0x104a0cdc50705c2 0xa841fd47a58f4a 0x2b1612e823e9587 0x12ac28385e909dd))))) (q (q (q (q (w 0x4aa563c4d10952 0x12e40f94ac981a6 0x2b3610e827e9597 0x2b3e2c485e309a9) (w 0x21aa45ec0fd1179 0x24e41524ad189ee 0xe62569c483150a 0x118c1174ad5857e)) (q (w 0xa02231c24d0a1a 0x75c1224ad78286 0x4be4a9812e95b3 0x16d441780f107b9) (w 0x157c0b043dd8826 0x10842288abe8abf 0x2b6e0dd84c0957f 0x177256ec5890bc5))) (q (q (w 0x92c13a4adf8b42 0x2b8e184834e95c3 0x2072572c3090699 0x1f541204ae789a2) (w 0x2bae184899295d3 0x289c0964aed8122 0xd4a578c09115df 0x1ec2579c3a710b6)) (q (w 0x201c11947b18422 0x2b0640c8ac095eb 0x13f202dc05b0d0d 0x139c28b4af789ce) (w 0x2bee047896895f3 0x145a57ec4870a25 0x293c2ce4aff89c2 0xa9417484ae9603)))) (q (q (q (w 0x144c27b84ae9607 0xf5c53945138912 0xb9e173804894e7 0x271a582c0db0751) (w 0x1ac0094b078842 0xbe43524b09804a 0x1a92586c6ab1617 0x2ab2587c6b10936)) (q (w 0xf1c53d4b11878a 0x2c4e17d86a494f7 0x269a58ac2f90d55 0xf5c42749a787ae) (w 0x84435b4b1784aa 0x2c6e0c482449633 0x11da58ec0430025 0x93c2864b1f8842))) (q (q (w 0x1136226847c9643 0x912591c7ad11a5 0x84453a418d831a 0x1e2c0954a7586ea) (w 0x37406f8522964b 0x93446d88d281bb 0xfc41f682a48a47 0x2ca60ed8244964f)) (q (w 0x2c52595c24b118d 0x1ec43034b2d8722 0x1a7c17c86ab0726 0x128c33f83670362) (w 0x1ae459686b709a2 0x1ad424a86b30fca 0x1abc24d86b10f3e 0x12d415f82bb093e))))))) (q (q (q (q (q (q (w 0x1a9415f84950d66 0x13441e2836a8727 0x2cb61e3897686d7 0x12ec277841d1549) (w 0x167441785d90bce 0x25ac3038091069e 0xc2424f83c90d5e 0x101435386a50c92)) (q (w 0x13441b586ab0806 0x1ab435086a30d6e 0xdae587839306ce 0x2a6c24f84510d5d) (w 0xf2635189210d4a 0x1a9c54ec4511539 0x1a8c24f890f0d5e 0x1aac1e286a506ce))) (q (q (w 0x1ad4587836b0792 0x1a942008b1486d7 0xdae1b586a90793 0x1a8c1c98ac11619) (w 0xdac35c84831272 0x127c352436b961e 0xcfc19b84c69273 0x24e649c86ae867f)) (q (w 0x1a940d084a30cfd 0xa9424284b310ae 0x24e42108449067e 0x2c3c1c986a306d6) (w 0x2a9658986b286d7 0x624121436b86d6 0x2c4e210833e9583 0x6ba597c3370645)))) (q (q (q (w 0xf142094b3182fa 0x2cd613585169667 0x2482436c09110d9 0x114458a8b379536) (w 0x1abc24d86b10d46 0x1a9424a86b3093e 0x1ae40f589e0962b 0x38c1038523018e)) (q (w 0xa8c34e839f1436 0x275c34f81830312 0xa421e81b1035e 0x1aa432480270046) (w 0x106415b84af0966 0x1a8c1ac8401080a 0x1ac41b5839306ce 0x19fc24f86af0936))) (q (q (w 0x1aac58a86b70946 0x1a9424a86b31616 0x6c43d8869e873f 0x8c01484d1035a) (w 0x2c4c15b86070d6a 0xa941bf896b0d72 0x1aac1cf84850906 0x19fc58a86b71616)) (q (w 0x128c35886af0d66 0x1a9424d849f092a 0xd9c351839306d6 0xdfe19b8a1086d7) (w 0xe4e1d6885b0699 0xb4a1cfc1cd047d 0x1ec623b847105ca 0xe761ce82a10741))))) (q (q (q (q (w 0x287a1d0cadd14d1 0x75c12049e184ca 0x29a6132827e9423 0xa9256ec48f14c9) (w 0x1f544c24b13857e 0x271258ac6a3106a 0x1b411f49c5839a 0x6c42594b398486)) (q (w 0x2cf609285709677 0x7d259fc1bd0979 0x133c10384bb115e 0x1eaa457c4f909fe) (w 0x110c224844b02d2 0x208641082769683 0x20825a1c0690025 0xbec38c48218416))) (q (q (w 0x13325a3c74f168b 0x61c541431b8636 0x2d2e22888cc9693 0x56a5a6c1730405) (w 0x914360415b8362 0x4325a7c1bb037a 0x2d4611885710a7a 0x145c28a82e907f5)) (q (w 0x2d560de84be96a7 0x152a5abc1bd03e1 0x11222a5c28d0852 0x13c25acc0210046) (w 0x17642604b5b89a2 0x7fc05c8b4296bb 0x17a42844b5f8406 0x2d86468822e8bd3)))) (q (q (q (w 0x8040ff80b902f5 0x76458984fa82f7 0x121c0ed851496c7 0x2d9e0ec84fa96cb) (w 0x131c5b2829316c5 0x2d9619f84d90992 0x2d945b4c1d909f9 0x11da5b2c4d90992)) (q (w 0x1b02172c47105ca 0xbe43a74b6b85f6 0xafc22c4b6d8e42 0x2dc6047888696df) (w 0xd3a5b9c0a10fdd 0xbdc3554b758142 0x2dbc5b34b778d66 0x2ddc3524b678992))) (q (q (w 0x1c49e89ce96df 0xd3438a4b77831e 0x2de62da882f092a 0x1b0432980d70c65) (w 0x197c06b863e96f7 0x35c31c4b7d8d9e 0x2df417b86c70cb2 0x2de453e4b7d96f6)) (q (w 0x2de617b87270c66 0x197c5ba882b1369 0x2df45a38b7910ce 0x5d422482a716de) (w 0x47c5bb818b0026 0xbb40ed81cd03ba 0x299456e84771526 0xee41d784010812)))))) (q (q (q (q (q (w 0x10c41aa886b076e 0x1c4180829316ca 0xcfc1b384c9098e 0x29b45b14b6596ce) (w 0xcfc5b2835510d6 0x2d8e26484c70526 0xb4c00382b7139d 0x13245b18b6896cb)) (q (w 0x2d9e500865896c7 0x2da6172848f08e1 0x29225bbc2fb0d9d 0x29260d581a9007a) (w 0x1b025bcc30912ed 0x2ce45244b7d85f2 0x17a42784b7f8486 0x5c405782048bd3))) (q (q (w 0x2e0e0f284c89703 0x4a5c2c04d1025 0x28da5c3c04b009a 0x12c5c24b8989a2) (w 0x2e2e17c86da970b 0x1e942794b8d8dc2 0x2e3e53b82b68f4b 0x11125c8c4210891)) (q (w 0xc2451b4b938842 0x2e560f0823e946f 0xc8a5cbc2a70891 0x2df43634b998672) (w 0x2e7617c87269737 0x1b1a5cfc2f90e45 0x5260a48ba185f2 0x2e525d1c2ed0091)))) (q (q (q (w 0xbe44764b9583b2 0xf141e3864491db 0x2e9e17c888e974b 0x18ca5d4c2fb0ba1) (w 0x2eb631f8bab85ee 0x1c5c5d7c2f70e85 0x1d1c1ba86129763 0x2dae5b586ce9767)) (q (w 0x18aa5dac1d90409 0x12c25dbc6c7078e 0x2e7c3a84bb98906 0x1c7c17c874c973f) (w 0x2ef617c873a9777 0x8125dfcb9d0ea9 0x23b44734bc182e2 0xbe438b43e587ca))) (q (q (w 0xdd417b860e9787 0x2f1e17c8724978b 0xf5c3a44bc5978a 0x1e365e2878c9793) (w 0x2f165d28bc90c6d 0x2b8a489c9130e45 0xb0c18547a38f46 0xbec30742c38592)) (q (w 0x2f26174848a8617 0x2f2e28b85150312 0x183a5e6c1e5172a 0x4fa5e7c61505f2) (w 0x18525e8c0f5014a 0x1ec0634bd385f2 0x46c175804897ab 0x6243d842eb8232))))) (q (q (q (q (w 0x2f660c4847697af 0x18fa510c4cf1441 0xbe438a4bdb85f6 0x2f7e5e1873a97bb) (w 0x2f863a182fb0e2d 0x22825f1c40507c9 0x1bc26548a1978a 0x2f2428b4a119422)) (q (w 0x2f3413f4bc98a2a 0xecc5cc4bcd84b2 0x100420183228767 0x2d640ba81ac97cb) (w 0x7c01281ac97cf 0x7fc5f5cb4317d3 0x12843234bed8406 0x2fbe0bb81710cb6))) (q (q (w 0x7a44b880430481 0xfc0c94bf183be 0x97413e4bf3835a 0x27a624189e897eb) (w 0x14525fbc4510961 0x196a5fcc4e704c2 0xfec19e89cb0932 0x424207865d074a)) (q (w 0x2fec40c865897f7 0xf8452c86570c46 0x139c32884b508ae 0x2fe42418aa305d2) (w 0x88c557864c97f7 0x13e427d8367040e 0x13e25fec3bf09ce 0x2ff432c88190722)))) (q (q (q (w 0x2a8c5fc8bfb095a 0x194a5fdc65109ce 0x126432e4bff85f2 0x139c27c4c0191ee) (w 0x301629d810c9807 0x92c06d82730af2 0xf8452c86570c46 0x88c3268517077e)) (q (w 0x139c328820703c2 0x120c28a4c0788ae 0x300c60384fc9813 0x300e5fd864b09ce) (w 0x278e32889e31241 0x114432d84f71801 0x99c53d864c9803 0x188c15284890a2a))) (q (q (w 0xf8452c833d0cae 0x13dc4f186591802 0x2fec325865108ae 0x12ba27bcc0306ce) (w 0x2ff432c49e38a22 0x145432884891242 0x13dc60184e713c6 0x145c0f084fa93c7)) (q (w 0x13de27b89e309ce 0x2cba4f1c2c70755 0xf1432b4bfb86f6 0x3006251865297fb) (w 0x300e15f82bb0f3d 0xb4c15185f512f1 0x17d62108651008e 0x25fa603c4a30c8d))))))))) (q (q (q (q (q (q (q (q (w 0x30361528c0b862e 0x16cc15985f5059e 0x11c2108651039e 0xadc00483228beb) (w 0xad418e85b2981f 0xa941678c0e9823 0x275c18f85b29827 0x3044609829f0566)) (q (w 0x11c2fa84cd13fe 0x17d6210865108d6 0x275e18f82d10b65 0x120c4234a8f951e) (w 0xacc54789789827 0x17d417282a10562 0xb946068a8f8842 0x303621086510bea))) (q (q (w 0x1c15b831312fd 0x2a3c1528c0d05a6 0x108432885f505ca 0xadc1af89788beb) (w 0x25e24bfc421000e 0x25e2547c4211822 0x63a606c421181e 0x2b7425681cd035a)) (q (w 0xa8c5ac847714ca 0x1172608c42113fe 0x11046068c110906 0x25fc54789b3056e) (w 0x17d453284210ca2 0x2a3e17d865e92ff 0x194460582a514da 0x25fe4bf84210ca6)))) (q (q (q (w 0x11dc329818b180d 0x25e22fac4210bea 0xdc44fb4c07863e 0x27dc10086489817) (w 0x194066860306e2 0x79418080711612 0x301c43584cf12f2 0x29dc32a85f50b66)) (q (w 0xa8415d82b10566 0x1084328866312fe 0x2d8a2fac4dd0567 0x10844bfc4c90392) (w 0xa92159c2b30bea 0x2b722fac48508a6 0x13842fa845d053e 0x13244ff84dd13ef))) (q (q (w 0x62c53289cf0392 0x10843288007008e 0x16ca603c2b30f3e 0x13240c7807102ea) (w 0x303626e89c5098e 0x7342d98175031d 0x304626384c900e2 0x303460884e313ed)) (q (w 0x1084224865108d6 0x27de60382b30f3e 0x46a323cc010c8d 0xefc1e286230ff2) (w 0x1fe61d683a701b6 0x32c32c81530c99 0x13c41b3836d041a 0x1fe42d6879909de))))) (q (q (q (q (w 0x195c32a8c0b0c06 0x16cc4eb831d00de 0x191c0ce81750f92 0xc0458482010c92) (w 0x7ac27089790cca 0x133c0ef81e903ca 0x19446068c110cc6 0x1e7c22584210892)) (q (w 0x29941608c070566 0x304c238464793ee 0x2da23fcc4210c8e 0x275e3fc84210c8e) (w 0x16cc01d8045023d 0x282c3118b6502ea 0x192c18983170cae 0x7340ed81dd098e))) (q (q (w 0x251c4ff84e30392 0x19944eb84530bea 0x1e7c22486510ff2 0x11dc16082e50566) (w 0x1084323847108f2 0x17d40e789fe8ff3 0x11c4159879f0ca2 0xace3fc84210c8e)) (q (w 0x123a3fcc1cf0ff1 0xacc3fc84c909c2 0x1084323847105ca 0x191e10e81fe8567) (w 0x1fe636983710c11 0x275e35b83710c0d 0x18524fbc21d09fd 0x1d4a5b2c36d06e2)))) (q (q (q (w 0x301e5b2861f06de 0x303639583750c21 0x1c52603cc070e6e 0x2db2608c60f06de) (w 0x7fa609cc1105ee 0x1ffc2844c1583be 0x1d341b78618982f 0x18741b787509833)) (q (w 0x307617b861a9837 0x307e5a3836f1822 0x307e60f88ed0e55 0xfe0d6803f0351) (w 0x48428c80371745 0x2b7c2604ba38236 0x224a610c30915c6 0x13fc60348938096))) (q (q (w 0x15642ca4c2386ce 0x30960c489708b2b 0x7b2613c08301a1 0x142c03a81bb099e) (w 0x15b441f810b0462 0x122614c24f0a76 0x30ae08d8121006e 0x342616c4eb0549)) (q (w 0xe6a22dc45b057e 0x109a617c29f0546 0xa4c5844427852a 0xd5e1ab837e9613) (w 0x21a201dc03b05cd 0x5344f042e78946 0x21a65b28c0c86ff 0x2f0204cc4a30131)))))) (q (q (q (q (q (w 0x58c2a549e18176 0x152e1498bfa82c7 0x2b3a44ec28b1139 0xa242c94acf885e) (w 0x11f6216847c8b27 0x1132333c2990ccd 0x11c169444d8856 0x28425b2c46f08e2)) (q (w 0xa7c33341d783ae 0x28460b88a5e8ccf 0x1ee657284d10f71 0x1e7c21089a1056d) (w 0xf1c06d8b789343 0x41600381049783 0x2fee014844102f9 0x303610a826704f9))) (q (q (w 0x6a2618c2f90c65 0x85413e4bf397e6 0x30d605a89509867 0x81248ac7991229) (w 0x292261bc0b503aa 0x29dc22e4c398086 0x23b45a24c3b888a 0x6ac021813e987b)) (q (w 0x203c2b94c3f8096 0x310e023818e9883 0x2992622c47108de 0x2662621c8571886) (w 0x50c53449998286 0x312622884fa988f 0x312e5af81710025 0x313605a80b90025)))) (q (q (q (w 0x802627c1e909f5 0x314e27d8c5183be 0x7fa62ac24f0ae5 0x2e3c2244c578392) (w 0x1cec571872a971f 0xeb262dc75118b3 0x134439c4c5d858e 0x27a43764c5f8e6a)) (q (w 0x1cc19b80cc98c3 0x203c285407f80fe 0x19c120480f947a 0x31964f9824098c7) (w 0x28c2633cbff0cb1 0x2cc1004a318906 0x31ae24184b298d3 0x28ea636c1d31705))) (q (q (w 0x1c8a637c0d9079a 0x12fa638c77105f6 0x13443b84c738ffe 0xf343a34c758eea) (w 0xf343a24c778c86 0x68413e4c798c82 0x1ada44bc259112e 0x11407f4c7b89a2)) (q (w 0x2b8a022cb390486 0x275c3534c7d8122 0x32060c48b7e98ff 0x8f2641c1c50489) (w 0x802642c25f038a 0x321e0e9868f004a 0x94644c1c50401 0x323617c86589917))))) (q (q (q (q (w 0x2b8a647c247047d 0xad42234c9186e2 0x55413f4c938846 0x8400f8202992b) (w 0x2b7e56f84be992f 0x321264cc171035d 0x68425a4c8581de 0x327605b82009937)) (q (w 0x15ca64fc17303fd 0x288428547ff8ffe 0x1fcc2b94a218752 0x124c32d47f38826) (w 0x328e07d8a489943 0x83c1b880950f55 0x32960de81f28f57 0xd6c27f81e51395))) (q (q (w 0x305c25e4ca788a2 0x32a61308240982f 0x200e13a88030ae5 0x1c1a655c4070e2d) (w 0x14543428483093a 0x32b606b86368d0b 0x1822657c12b0fa6 0x12745dd4cb195da)) (q (w 0x12b4280892100b6 0x1a1428a84830912 0x1a52342c27d10aa 0x139c3424bbb88a2) (w 0x176c2a2468584ce 0x32d626c84fa9967 0x32de38c82c70e75 0x1a12656c0e31959)))) (q (q (q (w 0xb1c4b446858446 0x32e60c181a8858f 0x27c43534cbb82d2 0x23c3084cbd8c22) (w 0x64c0d54cbf8142 0x36c07186229983 0x331606c862a9987 0x182432580910d85)) (q (w 0x181c04886a6998f 0x99c13f4cc9997e 0x33361b88aec9997 0x2a9a667c0a103e9) (w 0x7345354cd181ae 0x3356105827299a7 0x8bc118803102bd 0x2a4058801299af))) (q (q (w 0x336e251871899b3 0x318c0094cdd8d1a 0x80401281e917e2 0x337e0ef81e503fe) (w 0x28f2670c47910ad 0x22440948ce392a6 0x339639d89670c72 0x2d52673c4a10e95)) (q (w 0x128446f4b558612 0x21543a748df8926 0x227e3a6889f0922 0x142c20984cf1519) (w 0x1eb63d687d8951b 0x128c674c49d0e3d 0xa54149897899d7 0x9541e6880e99db))))))) (q (q (q (q (q (q (w 0x33be0e984ca901f 0x2902678caf50755 0x1f4a520c6a71992 0x15243e94cf38f06) (w 0x33de1e7858899eb 0x162a67cc57711a5 0x11da67dc3d3079e 0xf4c67b4cfd85a2)) (q (w 0x33fe170850699ef 0x34060bb80af0405 0x6466b816502dd 0x40c65281bd16ae) (w 0x317c59f41658ad6 0x4ac32a4cd78e6a 0x5be2a9816e9a07 0x23a42a9c18b0355))) (q (q (w 0x341e5ac8b8e9a0b 0x1952684c3d70c69 0x67a685c72901c6 0x2294117419f82d2) (w 0x343e07a87fa9a1b 0x1324688c4211119 0x345624d87149a27 0x237639480e311b9)) (q (w 0x6f436e824d16c1 0x345e3538b618e6a 0x1cc268cc39509f9 0x2740964d139a26) (w 0x1e0c2b5823301ba 0x9cc455857719f6 0x19bc39686f3106e 0x137436e824d0d4e)))) (q (q (q (w 0x346e0c18d13099e 0x2d8228fc51f0b95 0x172e0c186a71a36 0x2376126840111b9) (w 0x23725b0c5f50965 0x1b7426e88370306 0x172c3958d130caa 0x172e0c18d170caa)) (q (w 0x172a46ec0d70c69 0x1cba2e5c6c31a2a 0x15fc3ec4d138932 0x132426785090bfa) (w 0x93442b842108f2 0x346e36e8837111a 0x2d8a68ec9350e29 0x346c446842109ba))) (q (q (w 0x3742e24d1b8e62 0x8c466b8019083e 0x15ac2ff87d7194a 0x140c33786f30206) (w 0x287439a81bd049a 0x1a9c36e8737106e 0x15542ab81648b8b 0x25c018c0310a42)) (q (w 0x329411782310032 0x6f4081856b03e2 0x93433786f31172 0x59644684310e6a) (w 0x148624282cf08e9 0x13fc1e28a950e52 0x155637a8451100a 0x34722abc4950e29))))) (q (q (q (q (w 0x219a2aac24d0aaa 0x1cac1ca84ff0aae 0x81c10586110aaa 0x223421885c502ca) (w 0x59635387310dba 0x15560ce8d1b0caa 0x15522e2c0d30779 0x155636185cb1a2a)) (q (w 0x172e1268cf3118d 0x8c42b885290fa5 0x22aa66bc0e3143b 0x1ca4267872b078a) (w 0x108420484c9080a 0x13fa68dc24d111a 0x125421088671526 0x20dc38a888d093e))) (q (q (w 0x1b7437a8d1b040e 0x16400c803090cf 0x32945ab8231045e 0x9cc2bb81030ad6) (w 0x20143994019837a 0x1ca43958495078a 0x20dc20484050e2a 0x1a9c33786f30032)) (q (w 0x223421886dd049a 0x67439888670e6a 0x39409f40319a2a 0x27fc1914867814a) (w 0xbe43954d1b899a 0xc43614d1f8e2a 0x127c00c40318aaa 0x201468e40198936)))) (q (q (q (w 0x93439483c5111a 0x27fc2fa84b48aab 0x1ccc21088570362 0x1c5424d84950e62) (w 0x150c2b682330306 0x223407186f50fa6 0x11da690c6550e52 0xede1db87fb0316)) (q (w 0x6c42668be7063e 0x125439887330842 0x348438a888d0936 0x2152690c0310d86) (w 0x1cc439984211706 0x1c54446849b092a 0x34860188d21048e 0x288641f88591441))) (q (q (w 0x164a691c5490255 0x119c17782d9060e 0x8d44ba83a9006a 0x1f4c2a1856d10b2) (w 0x1a9c0de872d078a 0x6f450e4d2581c6 0x287636180e30d4e 0x9fc103837f1481)) (q (w 0x91c127863502a2 0x38c692872b143a 0x6c468e4a1d8d86 0xb8402980769a3b) (w 0x1434085812909a6 0x17f429e85290a16 0xf5c1188d230ae2 0x3041bf863501ae)))))) (q (q (q (q (q (w 0x7da03bc72d0de6 0x15b4293822f1976 0x33243ed85430a8a 0x1a9c0de80770c22) (w 0x1dc200872a80ef 0x287439486c31a3a 0x147439540778e6a 0xdfc1038cbc8a3b)) (q (w 0x1a9c39a81bd04fa 0x100428e4cbd8d86 0x91c1278635197a 0x1b0c50e872900ee) (w 0xc469086550e6a 0x287624d873080ef 0x1ca259ecb3d0465 0xc265ec0e30802))) (q (q (w 0x88c27e4d219a3a 0x1ca2692c4dd1a47 0x52c68f4d27879a 0x348403b80311262) (w 0x18d40a78d1e8063 0x764613407781ae 0x215c21084ad1526 0x126c24a87310e66)) (q (w 0x1bd403b8715111a 0x35c31a822f0306 0x9d42bb856b0462 0x1de0dd86dd049a) (w 0x3324690c20b03e5 0x15dc08180770c22 0x9340dd86a704ea 0x1de36180310dba)))) (q (q (q (w 0x1dc0c18d1502c9 0x9d42bb856b045e 0x93401881bb033a 0x1de32a86c30dba) (w 0x2f9c0e783b712f1 0x223424d87310842 0x6ec66b87290e2a 0x1b0c36e824d0062)) (q (w 0x345a03bc65500ee 0x1dc68a81650306 0x1de32a86c3033a 0x1cc20b2c09d0a35) (w 0x118c286818319c2 0x15e42b5883f045e 0x223441b82730aee 0xf1436e824d0aaa))) (q (q (w 0x1caa1dbc4090e52 0x1b0c0dd83b7080a 0x6203bc0770062 0x12543998c49106e) (w 0x77c0ec8715111a 0x19bc37980770e6a 0x934018819d0d4e 0x2d4200cc6c30dba)) (q (w 0x1de12780d707ae 0x1594103826504f9 0x332420786a70a3a 0x195403b863506fe) (w 0x6436180310376 0x32f437f8128876f 0x15560ec827e88c7 0x33242aa824708c5))))) (q (q (q (q (w 0x6ec361837f02a2 0x1cac32a80190062 0x35c4aa4019876e 0x6431a824f0caa) (w 0x6601881bb0d86 0x2152018c4051a3d 0x621dbc1db03b2 0x9d436e40198062)) (q (w 0x155668a873088c7 0x32f628a89558906 0x255600c89550e71 0x33860788a610995) (w 0x124c397842114d5 0xfdc4aa87330916 0x9ac27085170a2a 0x2c92245c0190e72))) (q (q (w 0x35c36e89558496 0x43268bc6550c6a 0x34a62bc853b01ae 0x122e361848b1a2d) (w 0x345e0f081e7018d 0x25ba695c0d712a9 0x840be496f92a6 0x9be3c3826e82fb)) (q (w 0x150a696c3c71609 0x27a43984c05980a 0x1c5424a849b0e66 0x2412697c0190e72) (w 0x53c20d490583b6 0x6f424587349a63 0x122e35386c30376 0x19541f48cd70e51)))) (q (q (q (w 0x18d4694846299af 0x118e1df865519ae 0xdda66bc0e31431 0x16d41d48413060e) (w 0x1f4c2a1878310b2 0x59c2c388490e6a 0x20dc1068209072e 0x1a9c337872d040e)) (q (w 0x9dc36e80e30182 0xfcc394872b19ae 0x92c31a83e914b2 0x1b7437a84630492) (w 0x9da124c3bf0caa 0x82c1f4872919ae 0x35c37f8cd088c7 0x184423186350496))) (q (q (w 0x1b0c2458d2f0492 0x1b7400c87390d4e 0x136428b42498caa 0x15dc2b5890a88c7) (w 0xc601882488917 0x83c13f81530c21 0x8844d64249840e 0x19be0f285168b0f)) (q (w 0x6439c826704fa 0x24ec52049ad8062 0x161c12481510caa 0x1cd428e84050802) (w 0x145c0f284e104fe 0x26b439b86a704ce 0x1b0c00c87390062 0x105c13382808493)))))))) (q (q (q (q (q (q (q (w 0x1ce41248d1d1a3e 0x22d2124c0310032 0xc4124872b0d0a 0x348a28ec0190e72) (w 0x1bd440c839109ce 0xc400c87390a3a 0x1c5200ccd2f0492 0x92634480318946)) (q (w 0x133c59f40198032 0x310c25686948a3b 0x25c0b248b58842 0x26b6111827e82cb) (w 0x3462520ccc90ca9 0x38c5104c43844e 0x60c2914d1d878a 0x34be2108b8e9a53))) (q (q (w 0x3472401c24d1005 0xdda68ec0e31046 0x1fba1bbc54d0b4a 0xfc5f545a58116) (w 0x2fae0b98b4d03fe 0x8c23d0c7a109e9 0x1e0c2b5878f1496 0x292e07182750aee)) (q (w 0x34ce0f281e10a29 0x11fa5f6c03f17d9 0x29c3fd447f94da 0x10840e48a6a9a6b) (w 0x34e604580cc9a6f 0x13c427a832f089d 0x76c0f081fe889f 0x10142008d0a9a77)))) (q (q (q (w 0x34f62bf88d29a17 0x340a67cc78319f1 0x15dc3c184051a16 0x347c36e86c311a6) (w 0x33cc3944d038e72 0x7560ea898499e7 0x1b744638cf30d85 0x347c20084050caa)) (q (w 0x24d42418a1c930b 0x18d41f985190e2a 0x347c36e86c30496 0x24d64c282471a06) (w 0x26c24c2c6671031 0x287610e84510362 0x128c3198b170e4d 0x1c92679c05b1106))) (q (q (w 0x1d7a681c76d0936 0x9ca3e8c7d1112a 0x126c3914d0b841a 0x126c3724d3f8ed6) (w 0x62413a8d418db6 0x15fc12381db048a 0x18a26a1c4130b7e 0x350458b8277041a)) (q (w 0x351620985bf0afe 0x351437688eb0d71 0x350c12181891a06 0x33cc20985bf0afe) (w 0x350e1b68bc699e7 0x33ce20488a119e6 0x1c9a6a2c309119d 0x32246794d478946))))) (q (q (q (q (w 0x35260ab8133026a 0x352e3bd83c50e8d 0x13ca6a6ca790c99 0x353e2f382730a0a) (w 0x27ea6a8c3490819 0x29e45ff49fb8896 0x2e2a6a9c5770f06 0x35565858d5311d6)) (q (w 0x2f1a6abc20d1465 0x8243f84d559aaa 0x28444387ef05fa 0x356618484be8fe3) (w 0x9da6adc54914f1 0x35526a9c20d1aa6 0x67a6aecd490282 0x22c12182030306))) (q (q (w 0x4ac096824701a6 0x15fc2ad854904ea 0x6c25082ae833f 0x1344282805d0fde) (w 0x112c2cc858f09de 0x223a00dc2970a9a 0x2fb40b88c83030e 0x3cc44c82f90de2)) (q (w 0x1c6c377801a80bb 0xf3c17c88ed096a 0x16fc2f8841307a6 0x17402d819f0b46) (w 0x2e2c6a88bff074a 0x5c45f6401b978e 0x6c5ce405d8016 0x14160c38a868037)))) (q (q (q (w 0xbe444781871909 0x6c0d987bd1132 0x156e01985928037 0x5046ae8d430035) (w 0x4cc679401b9a92 0x104a543cd550282 0x85c5434bed9a86 0xc04677401b8036)) (q (w 0x15dc3c18a78950f 0x90412382731907 0x2d9e5b381bb0cb2 0x2d9c06987951369) (w 0x1b8432c86ab0f12 0x2d9e12f82408f2b 0x177a642c173171d 0x134418484bf033e))) (q (q (w 0x1ef40dd87510d1a 0x12fe0578201190e 0x81c50cca1904ed 0x205439d84bf19e7) (w 0x34c07780eb01e6 0x50432c87951556 0x6c3aa87530dc2 0x11e40c48856897f)) (q (w 0x143402d874b0e9a 0x1d44251849f0936 0x22ac2bc84d1107e 0x9543a9878912ba) (w 0x31cc2b94d498dc2 0x74c3a884d10612 0x1cec6a4893f0376 0x4cc09a87191142)))))) (q (q (q (q (q (w 0x18e40ab82550812 0x1d543a986e1097e 0xd9c427401b8036 0x20fc54644bf89fa) (w 0x24fe3c185b50a86 0x2a36143828b06a5 0x13f43f780a106d5 0x31ce00d8b6703be)) (q (w 0x1fc24e1c3671385 0x5741e783c50e7a 0x16d40fb8a8d0826 0x15143c185271052) (w 0xef40aec0a114f2 0xec1b3838f064a 0x77c0e5811f09fa 0x6c1a48083039a))) (q (q (w 0x31cc5b382470376 0xc960ef84fc8077 0x2d9c01d87f186d6 0x33ec209403b8036) (w 0x33ec67f858a98e7 0xd9c0ae4cff86d2 0x3cc0dd81df09fa 0x3526104827682bb)) (q (w 0x35242928cff18e5 0x270267fc73d0ce2 0xda421684610952 0x25d4209850705b2) (w 0x133c5378cff078a 0x43c079815d03da 0x150c41f88590222 0x2a343c185b50aee)))) (q (q (q (w 0x34c4da85451052 0x11844e041118142 0x25d41d485070606 0xbf417f8859107e) (w 0x5761e281290a86 0x4a40ae8253127d 0x133c69c815d878a 0x1a84354836b09fa)) (q (w 0x3cc08781110d5a 0xee00d803b01a6 0x3282087c4a100b5 0x446437865f0566) (w 0x94e184836712ed 0x12a60a080f31aa1 0x332537c49d00b5 0x222427d4ca186ce))) (q (q (w 0x12a412f824103be 0xee0a0803b0036 0x12a605088331369 0xee00d82250075) (w 0x1fba419c24716e5 0xec5ce4cff848e 0x5dc250873e8077 0x2bc3de820300b6)) (q (w 0x57269cc899101a 0xd2c17e8759159e 0x104c14483030612 0x21642da89750752) (w 0xf1427685430f06 0x74c069821f1a72 0x133c0ae434b9592 0x13f440582850b4e))))) (q (q (q (q (w 0x80404580c5015e 0x34c07780f30696 0x57610f88990456 0x2aaa1a5c3c50a15) (w 0x57601d801b02ba 0x16cc0578bef0405 0x574555889901de 0x6c01d821f0282)) (q (w 0x5dc250876682bb 0x2bc3de820300b6 0x87c44c80ef1022 0x6c01d815d1556) (w 0x576184898e8077 0x2cba2d3c2550c65 0x10843b7480b80de 0x2b3e24f849b0ece))) (q (q (w 0x128c3b781890d35 0xacc43a469b8936 0x4cc0ab4bef90f2 0x29e26a4c03b1a73) (w 0x2a0a6aec247127e 0x30946244d5f8312 0x18ec31f863d00b6 0x127c24a849b0946)) (q (w 0x130c2628b629ac3 0x13160dd8a008987 0x358e01d812302ad 0x29ca6b0cd610c65) (w 0x13ec27f84cf06ce 0x1c74402872094e7 0x359625184a1092e 0x1c7225fc1df097d)))) (q (q (q (w 0x12646b3c72108a2 0x9140c4871f0922 0x359402d8a73097e 0x11443af44bf84aa) (w 0x90c27d81890ed2 0x1d7a539c1db03be 0x6240f487691892 0x126c53982450482)) (q (w 0x16c25f849f092a 0x12fe6b082551aca 0x29ce31184090c6d 0x6a6b4c4091785) (w 0x8946a4803b097e 0xf5c53944bf8036 0x358c25f8d49974a 0x252453c403b8076))) (q (q (w 0xee01d8b9c897f 0x8040f480c509f9 0x34e40e2821f0482 0x358e1038a009a73) (w 0x2b2201dc03b1715 0x24f24c7c0d3131e 0x13fc22381af0046 0x7dc228818902d2)) (q (w 0x16c3a5874f0e9a 0x127c24a849b0a4e 0x15942a282070946 0xd240dd871914f2) (w 0x8e35586590142 0x10340798cff0481 0x19640ab80a10046 0x1aac370801b0692))))))) (q (q (q (q (q (q (w 0x357c3a640238076 0x1c64251805b0936 0x8e01d80230266 0x288451e83090ea1) (w 0x22444fe854310b2 0x18e43aa88a10e76 0x3bc057881499ff 0x2d9e44c8b670402)) (q (w 0x6c10f803b038a 0x8c00d8d390046 0x1e0c4e18a9e8037 0x1c841eb8a7908a2) (w 0x125c31986a50e3a 0x16c6a384a30942 0xee24887428047 0x8e44e1c85511d9))) (q (q (w 0xd9c153898c953f 0x77c21384fd0892 0x6840c487d1039a 0x357413e824310aa) (w 0xf5c3f880a1153e 0x1fc60a682271ac2 0x12543ba825910a9 0x8c11387f10e4e)) (q (w 0x8dc0d447f1829a 0x51c3f88bfe846f 0x26366ad85be8fe3 0x2fb254fc36d0825) (w 0x1c8269cc5b507ae 0x2e726aec49b0922 0x35ae5f68c3107ae 0x26366b5898d1615)))) (q (q (q (w 0x19823f8c7f1029a 0x44632f8111158e 0x1fc60a387f117fd 0x2e7449f82471385) (w 0x1abc22886b2958f 0x2b1c53c8b0a9adb 0x96411f4ac7844e 0x35841eb87270d36)) (q (w 0x89c0a68023158e 0x8e0a38bff0fe2 0x534011898d17fd 0xbe438e4023828e) (w 0x263653c86b88fe3 0x223c251889700b5 0x31405789ef17e2 0x22640e2820103fe))) (q (q (w 0x225e00d80230436 0x2b1e25184a10e39 0x1ea46b54d6180b6 0x35c6100808b1adf) (w 0x35c24a5c0d91295 0x86c0a68897038a 0x2c7244bc01b0046 0x804120823f015e)) (q (w 0x225c12c8651038a 0x8c10d8899028e 0x8dc42a48978036 0x125402d874f0362) (w 0x149c0fb81690946 0x28438c8a790a8a 0x358c0dd86590d56 0x8de35586590376))))) (q (q (q (q (w 0xc243a5885d0ea1 0x227c67288df0602 0x1d5439d8cff048e 0x328c122489f8142) (w 0x1d343a781890362 0x128c24d849500b6 0x1aac44f87190dfa 0x51c44b82370cb2)) (q (w 0x6c110801b029a 0x205412c884c913f 0x86c44c8201015e 0x6c44b889f038a) (w 0xd9c25f836a8037 0x12fe00d83bf064a 0x355244bc36d0e49 0xbf42c144bf897e))) (q (q (w 0x237e0ef8c48913f 0x197443784990cb6 0x90c1158c010f92 0x6c0ab81170226) (w 0x834557486f897e 0x21bc331836d155f 0xefc25f864d0c92 0x10241fe44bf8036)) (q (w 0x44c120486f8282 0x33960ab8b1d822e 0x12fe00d886f097e 0x2c741fe83b1116d) (w 0x16fc2bf88ea99ff 0x12fc0ec8cfe9aab 0x21bc67281c50036 0x71401144bf8036)))) (q (q (q (w 0x9641204023897e 0xff41d8802319ff 0x8e00d84bf029a 0x12fe3a588df0e9d) (w 0x149c0fb816d092e 0x6ec3468a790a8a 0x126425f4d638142 0x358c0c4874d0922)) (q (w 0x196408b81130486 0x45e00d886f0046 0x12fe00d886f02ad 0x12fc08988b7022d) (w 0x71435541178036 0x1e5208bc023022e 0x714011801b10de 0x6c4378ce5022e))) (q (q (w 0x33fc0e28236822f 0x45c0a683fd0762 0x6e00d886f0046 0x8e20983c51785) (w 0xe6a08bc2f91821 0x13f427d833d057e 0x12fe675805a846f 0x1c823cac3c50f45)) (q (w 0x181a437c4a3092e 0x182a58cc8d91632 0x180a46cc8d91232 0x24661a48cc9012a) (w 0xf72672c49b0c31 0x1c5c39183c50942 0x1c9c67fc6ef0cda 0x183a6b1c05b0946)))))) (q (q (q (q (q (w 0x89427e4d718946 0x13644354d7389ce 0x27f41e389489aeb 0x13cc48384129293) (w 0x15ec2be87990b76 0x241e1b6820d11d6 0x67e2bf8a91033d 0x35de3b984830ed9)) (q (w 0x127432f84830cb9 0x337c28a4d79892e 0x85c1004d7b84c2 0x252e1e3894a9afb) (w 0x2d9e0e2821716cd 0x104c0708373113d 0x25c3c185bb0256 0x221c2bb857d013a))) (q (q (w 0xfa4551489f91d6 0x20ac53c4d7f82ae 0x360e2738bc89b03 0x902632cc65047d) (w 0x10326c2c5190762 0x35fe00d83491afe 0x33ac24b84830e41 0x2a546b94d878946)) (q (w 0x360c0c88489001e 0x120c4764d838486 0x6c5fc82611b06 0x16c66d8d7f0266) (w 0x2fb41e38c3097f3 0x1a9439287171aaa 0x336c5c58d5585f2 0x16c1a4840d0282)))) (q (q (q (w 0x77c1204bf997f2 0xfa413180f30a2e 0x360e53c865e9aff 0x10246c4cd7f02ad) (w 0x11d25fcc01b17f2 0x85c6444d8b85a2 0xd2420681351b1b 0x362400d4bf997f2)) (q (w 0x359a5fccbf90812 0x347a6b3c2ff0942 0x363e0ab8d898816 0x2f725fecbfd0cc9) (w 0x9543ba4d91880e 0x3643a14d938c7e 0xbe46b34d958c7e 0x103411287e900b6))) (q (q (w 0x336c5fc8d910282 0x359e5fc8d8f00b6 0x1bc15cc2b906c9 0x363e07f80090152) (w 0xf1444fc20d113d 0x1c94377866d0e36 0x1c9c32986a50db6 0x336c17c840b1956)) (q (w 0x101c68f4d919a3e 0x2fe46b38d909b2f 0x6cc5fb4d9180b6 0x12846c3886f0e3a) (w 0x2fde6c882f900b6 0x227c1df8d870a31 0x1c94377866d0e36 0x32ac32986a50db6))))) (q (q (q (q (w 0x35fc20682f9113f 0x36660ab805b04c6 0x2fdc6cc840b17b9 0x16c66d8d9117f2) (w 0x25be4b789ea97bb 0xf442c54bf7878e 0x71463443d587aa 0x2fe65fc8d1e8b17)) (q (w 0x36460e984210bf5 0x12f425d806102c1 0x107c6c8872309a2 0x33ac250849d0e3a) (w 0x1c9c39281ef0456 0xbf442285810aba 0x16fc2ef802306e6 0x1c6c3298727033e))) (q (q (w 0x102c20387250dde 0x336c02d80b305f2 0x361c6bd416180b6 0xbe402d8d998de2) (w 0x359c5ee816116ce 0x2e345fc840b02ae 0x364446a872282c3 0x1c9c67584a10e3a)) (q (w 0x2d9e3928cab0c66 0x1b1c5b9c24d16e5 0x1c9a5eec7550d56 0xbe435286c116e6) (w 0x1b025b9c93517ba 0x35244d14bdd8946 0x194c393871d0282 0x336c25184a110de)))) (q (q (q (w 0x14625fccb7317ba 0x128c6c386a51066 0x10340ab883387d2 0x21bc4f2871c9a93) (w 0x359e25184a11b0e 0x2fe60b0805b17f2 0x1c9c31983d71ac9 0x35245b94d658946)) (q (w 0x19626a4c9350246 0x336a6a9c6631aa6 0x354c0a084091aaa 0x18a453d86a89aa7) (w 0x192441d81410812 0x35246a986ab0d3a 0x2fe40b0893500b6 0x114439f4bf9971a))) (q (q (w 0x13fc0628c529a93 0x1284437871d08a2 0x2fe402d821f0946 0x1c5c06d863297f3) (w 0x35561268a4a9aa7 0x6cc0ff843f1771 0x9ac28a81df188a 0x4ac06e8c729773)) (q (w 0x15f404f87830b76 0x27e46987ef0aee 0xfa44f44c73849a 0x10340ab8c730e4e) (w 0x21bc6758b7d0246 0xdb438d866d0dde 0x2fe402d84a30e4a 0x13ba6c8c161126a)))))))))) (q (q (q (q (q (w 0x336a215c42f0856 0x1c5a217c05b1b22 0x504204863314f6 0x1c9432986c106da) (w 0x24d45fc842f05f2 0x2e3402d8cdb02c2 0x1c8c2ec8b3e885f 0x2afc20e8543099e)) (q (w 0x1c745dd87d31396 0x128443786a51956 0x2afe1c484a319d6 0x2afc10f832518d1) (w 0x23aa192c05b0712 0x1a943928cab19ae 0x2ee259fc2f9157f 0x361c2bb8277040e))) (q (q (w 0x172c3e987270f06 0x12844378cab0e3a 0x2cfc5dcc4a319d6 0x58402d8b7d064a) (w 0x336c217840b02ae 0xf1c086416180b6 0x32ac6a986330496 0x92c3c54b3f880e)) (q (w 0x150c29d8b3e97f3 0x2ffa59fc407195e 0x5846334cd78816 0x5865c6842f0816) (w 0x7dc13a81bb1185 0x15143c185270aee 0x230e22884fe885f 0x1aa2402c3c51009)))) (q (q (q (w 0x11126c8c7290142 0x27942288ceb08d2 0x90c392871d11da 0x91c106816902da) (w 0x29e43f78887085e 0x2aaa217c6a50142 0x3cc2178d9b81e6 0x16c091840d0e2a)) (q (w 0x36763c189ea885f 0xf542c483690825 0x824292816705fa 0x1fbc44385b504a2) (w 0x1a9453c80a10f06 0x1bbc336871b0c66 0x31220b3c42f0e2a 0x1284437871d19be))) (q (q (w 0x94602d821f0de2 0x15dc13a8d87126d 0xefc1ea80d50f06 0x16fc1288bed1ad6) (w 0x19b438d8633033e 0x10bc0b387150dde 0xa3c22140d580b6 0x207c6674167852a)) (q (w 0x9464d785a2833f 0x9da1eac1cd18c9 0x954393419f833e 0x346a217c6331aca) (w 0x14960e98c870aea 0x24de003800901fd 0x26be07e80fb111d 0x13f206ac2f901a9))))) (w 0x3545b944e589ca 0x16c091840d1066 0x419c0d5126a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(12,117660227911766),(13,9298167922281287983191),(17,1585386923991244888),(24,14362001455),(29,131956025942106),(31,96768768655499),(34,65893947393870761792094364),(45,1425454),(46,828762948562706567),(59,4612122900030191558685),(63,64382089098023535004270739),(76,139101711220815),(79,170157800778028178477796698958282528931871),(106,554661822031065739837338820639),(110,123615100291544634567647238),(118,986394981559394438),(120,3383643),(124,986391685037965471),(128,981886983952629915),(129,3383607),(130,981886983818403975),(135,1425511),(136,72541378911021522750210078),(139,117657945514073),(146,235847324745750),(151,190767348006934),(162,1135039612953878729),(164,6862913962381402562618),(173,72846045570359781772984472),(174,10588949062850072731674),(175,10994736874783114616842),(176,1008911881325519001),(177,3652653506969536118790),(178,117570471175457090184601610),(179,15571148995),(183,14352026281799475060742),(189,8486331036855090659487),(190,126456052375695),(194,1621357445551800360),(198,1058448728715903115),(205,7707625169460437423101979533148226),(207,3210026233591257939999),(224,13429734148749316948012),(225,1378164162030886930),(234,1094498968963309715),(235,1099011912359174291),(283,75264635291046463315312792),(292,14362722390),(296,1544764912113598486),(297,65588468902130333422116890),(311,2398346976348290105366),(317,8523265060698026549423),(322,80273610948675),(331,1805998431794724930),(343,1468229558850871302),(345,1094503917570736158),(347,117661167575174),(348,69521204589670402100478086),(353,247615514129579598823825883142),(355,32342160285471893740576790),(358,12175328513094859710474),(361,119860459298954),(362,128656552321162),(370,129207784546474),(371,136904835448911),(373,6936696433977169445002),(389,10201473048),(390,247615211861235712817831100434),(391,12470512451469814947858),(392,12470512453668838203410),(397,1094498968963571890),(400,1089990970954121427),(401,981902380739747986),(402,9187446918295021117471),(413,1103497920874348738),(415,133605831155925),(421,14020088509750865256508),(427,119861331779735),(437,14564114486),(443,297135835857889432578000699416),(444,31133086873890274500886550),(445,1121515618656944322),(446,977399330331181209),(447,12953297049),(451,1040432131049119914),(454,856757873700763987041237721114),(457,27506309415048039130251290),(462,1117015867454570648),(463,133603280773290),(464,62476231120297846563905720427876024386),(473,995413179554291858),(475,132504104624303),(484,14698332214),(490,1094503364929478830),(494,19109721485375914416294164928947306530),(496,1139532216458084546),(497,995415927595483293),(498,1966304),(499,1139547611097555175),(510,1135030266232520860),(511,1094477526070509718),(527,194620672491619),(529,15705358563),(530,16242229475),(531,16242262243),(533,206716307021912),(535,76171513816885218781962287),(550,309521583996843522005056110626),(551,113652751979878864227467320),(557,74961998034774437586477204),(561,1139547611231649980),(574,37783101318056363369496610),(575,5132066196709925290089924968120514),(576,1058442130840871051),(581,11843327642267988451354),(582,1135039612953886924),(594,14352071350785258668078),(596,3209985700644520189978),(607,1917102),(609,9187573052623585460403),(610,806192165813674015),(618,1675405039932162132),(619,247615514018881117781284241414),(626,1139547609419653304),(635,1139547611096924190),(642,846779546028187787),(649,9335174030110165246157),(653,14351864145614343323654),(654,13651694059682269716535),(655,277331515939669825595971534882),(656,1085496717511073962),(657,562985691508981786),(658,601704753445912548736354107530),(659,3449143),(660,3514655),(661,3547451),(662,1445753894462185570),(666,3449113),(667,3547417),(669,3416349),(670,3514653),(671,3547421),(672,3121439),(675,1121530462063755417),(676,3547423),(677,9187460452737296728210),(678,1769969634775760962),(679,14905473672996545216558),(680,846779546028261515),(681,1058442681200525451),(682,15705227350),(683,14362222678),(684,3350827),(685,32040223946947669793529883),(686,3186995),(687,1801471740409700370),(688,2892087),(690,252231819058208790),(692,3547447),(693,3383611),(694,3416379),(697,14020088512500852293692),(698,124804368777350),(703,3547457),(704,3187043),(705,247613398103490317664657686534),(706,3187015),(707,123708011675801),(708,1824012830304206914),(709,968376736571383961),(710,80273610948643),(712,940939013525403965817992208413),(713,32040223946947669793529866),(714,2711851),(715,3187027),(717,23018872888),(719,188568324751382),(720,3514711),(722,83017490464799),(723,702630266581557309),(724,3579082731499056414794),(725,23287029786),(727,3514715),(729,711649014735487006),(733,3514721),(734,1035908187906162790),(736,1089951383434608754),(738,990912328639266843),(741,562999985562935327),(742,19194372127),(744,1080944184179867760),(745,702641815480746012),(746,1116972981198831736),(747,16174129257),(748,3416435),(749,3449203),(754,1053922586415644778),(756,37783396497499936803749944),(757,207262304403512),(758,122408203798455938494070850),(761,23287308348),(762,72846525446946367144100034),(764,209463475404888),(765,1094498966547349654),(767,3383667),(787,139104395952333),(803,1121502422369714342),(819,9335142504913780293833),(821,76473450479681262095704120),(823,139102986404025),(834,139104932995265),(839,1094477526137757862),(840,1121502422705299632),(841,1589839395187032124),(842,1044962122311057582),(844,1139544862318362829),(845,1135009921911193679),(895,1292566082363998234),(958,136355549806712),(959,1884273),(960,11585118278274758623261),(961,3383583),(962,2629919),(963,176473696845846),(964,9150593972441799458873),(965,19260776508),(966,9150666047626010173529),(967,1288079525166702614),(968,86447346669393529881427990),(969,29058670648),(970,37783175050993312446734358),(971,102816283074587),(972,3449209),(973,544992735422586936),(974,544999333566095416),(975,1094503917638443206),(976,4464580488581227995158),(977,34760196396652087829258262),(978,4464634536726975152184),(979,2892063),(980,23689682966),(981,4464580488031405129753),(982,37782916774043986845720632),(983,28186255416),(984,1058470171877130378),(985,4464580488581832212536),(986,15839617219),(987,100615380738099),(988,309521584070549424160954171448),(989,1058448728514674830),(990,828762948495417479),(991,1094478076094898346),(992,8855419025868775497821),(993,10551947485560669921311),(994,8855139778499468304443),(995,96722109052197495596605496),(996,8670739917045080899614),(997,131953878376506),(998,131956429242426),(999,101167352135703),(1000,16108044518),(1001,157236270161951),(1002,8965991420966902775942),(1003,11437526296992653131814),(1004,1441220604597854264),(1005,157233854013465),(1006,2629947),(1007,1445688469694595114),(1008,4611978784842518511658),(1009,28185976854),(1010,139104396075240),(1011,1044962122311065775),(1012,1121523864993988761),(1013,1139547611231568050),(1014,1139543212648317130),(1015,35738154688534),(1016,15435874401),(1017,37783396492990289057349692),(1018,1121530463808848073),(1019,1139513522008596634),(1020,9150422813659485626426),(1021,963850593868234838),(1022,972865490711117881),(1023,13688047119174080364604),(1024,2892097),(1025,4612231017210392879163),(1026,616566985867709923647195455548),(1027,2842939),(1028,2580767),(1029,981904030141407387),(1030,981864992377716826),(1031,37783211917454912755327005),(1032,1134987379708313724),(1033,864771402066083904),(1034,1008886590141939808),(1035,837749804301860922),(1036,1139534415615557826),(1037,36574286156372784414244886),(1038,4464634531777360658488),(1039,2629943),(1040,292764214899187734),(1041,1414228693312036890),(1042,2810167),(1043,1292563883072208918),(1044,3449175),(1045,2810143),(1046,3579060201952221806617),(1047,3383639),(1048,3088727),(1049,37222724793056813529329900499908435999),(1050,819735405792378934),(1051,9150548936445525671993),(1052,1040432131183337622),(1053,9150593984536427307062),(1054,2892119),(1055,3416445),(1056,963876435813646394),(1057,3247018808625449877526),(1058,1747451636638908482),(1059,16107421726),(1060,1139547611231617208),(1061,136905506881720),(1062,103366643826827),(1063,436899747295928380),(1064,1058448728581857446),(1065,1062978718233223343),(1066,1085473625686343855),(1067,1094504467595583658),(1068,3416411),(1069,2842967),(1070,1094503917571162290),(1071,170976138706966),(1072,9298280537558256320614),(1073,238046348001302),(1074,9298028305192797995054),(1075,5903674262249740066958),(1076,1008923974476701785),(1077,9003105606939157643476),(1078,396364600662286361),(1079,1966127),(1080,1044962120432017583),(1081,1040432130981970062),(1082,15436333086),(1083,128653464297502),(1084,15704768542),(1085,1134992872366907451),(1086,8929061886975671803965),(1087,1062978719844114637),(1088,9298212941231439749181),(1089,12886327360),(1090,15503745190),(1091,35737886253078),(1092,136904835317790),(1093,783706608773414958),(1094,15436791894),(1095,80273610948686),(1096,8265123215508995563547),(1097,842269899086880907),(1098,16108044391),(1099,1116946039875231822),(1100,842274297670213779),(1101,132505715417264),(1102,34458075595187426402336786),(1103,42041865936651922363698571321595772975),(1104,1135030266030686301),(1105,292764765796057110),(1106,3039547),(1107,3039553),(1108,209461327659064),(1109,4612208486566060326968),(1110,2332704912893443004169322554933270),(1111,5050894460773731803735194545209366),(1112,103366643761203),(1113,37783212025546802511446066),(1114,601711705544336743432958910638),(1115,12550873242),(1116,226503757889592),(1117,2398346977999235465242),(1118,8966176086144348250251),(1119,13872496542762679066649),(1120,9298275992726473170974),(1121,1121528813870317752),(1122,3088755),(1123,27649384508),(1124,226507784462365),(1125,9150639008432972570679),(1126,132506721984687),(1127,13651153631026661179442),(1128,21139824700),(1129,175930249584699),(1130,4612231017210325770269),(1131,8633913992245169733770),(1132,1116998270905163831),(1133,1445688469694529562),(1134,7895909072372517560347),(1135,1121528813870055603),(1136,3121467),(1137,129207784136843),(1138,74961665682618988334882871),(1139,131956428505167),(1140,129207784038539),(1141,175929981149239),(1142,1966177),(1143,1589837195895308344),(1144,1139543212648317098),(1145,1058448728581857422),(1146,139102985822269),(1147,1139544862318485724),(1148,7084261359569871495198),(1149,1116999922856960055),(1150,2066283061724846440470),(1151,2066283061724846440473),(1152,4464359791307088150553),(1153,7121240445803802927134),(1154,16980345011),(1155,76471494611385897156354103),(1156,16980476124),(1157,11585073225236054728730),(1158,132506990731465),(1159,4243165518152600313935),(1160,1441257444075831320),(1161,1135040155125456974),(1162,1896143544348508216),(1163,1139544860908855483),(1164,6715326495140123959319),(1165,131954280882240),(1166,7084252354570109820987),(1167,1117025214578606280),(1168,1121520016837673154),(1169,37783396492985340583673906),(1170,16712007896),(1171,13872496542762007986201),(1172,113643639274792352479641625),(1173,9187577558973267247304),(1174,1693488158186733624),(1175,10551947485560669724697),(1176,12953452704),(1177,131954348769440),(1178,117660630597718),(1179,981871590655615111),(1180,15436529718),(1181,8043744272225300602907),(1182,119311374540934),(1183,86749614864629408065093692),(1184,1094477526070411414),(1185,136905506881719),(1186,1558296054712647759),(1187,133605831188693),(1188,29319808829440772280672285),(1189,3579078226246335963158),(1190,1288077324264357913),(1191,1094498968359362743),(1192,101167351906451),(1193,2842911),(1194,292766413452714010),(1195,1441187618846343197),(1196,1292566082363932698),(1197,1139547611298758872),(1198,1441220604597829661),(1199,1135039612953886941),(1200,1693488165703065688),(1201,819742551074037814),(1202,136905372786864),(1203,869298094524833945),(1204,3394610777814538117142),(1205,1013429226861772953),(1206,226507516026905),(1207,3948017612972643049501),(1208,16443203754),(1209,1288061931101593622),(1210,12765709902292852490266),(1211,3579082731499056414746),(1212,16309305554),(1213,136905506963639),(1214,131956429144110),(1215,1121530463943221474),(1216,133606435250386),(1217,1544765462205054998),(1218,626470808782878217314353496258),(1219,102815746965565),(1220,1396214294534086678),(1221,76473745663678469178458306),(1222,10552672617331841228831),(1223,698108525884882975),(1224,23018594326),(1225,396364601467592726),(1226,3247018808627060531226),(1227,11677737006),(1228,1139516820946149533),(1229,4612208495364301086808),(1230,869297544769020057),(1231,193528878342232),(1232,8966176093294126874824),(1233,75264524642054433703206971),(1234,73450914385104509913620614),(1235,4612122915974116999197),(1236,1121530462130856089),(1237,132505983885488),(1238,136902151209120),(1239,986391133134307406),(1240,1035929081647349934),(1241,8560329705974331408578),(1242,1288077325875011610),(1243,37481017459632091190362178),(1244,10588976081698453446681),(1245,950360688727310483),(1246,8523413676186859257991),(1247,8670987639222433071242),(1248,277331515939669829996165742636),(1249,869298094524981345),(1250,136905506963643),(1251,9150666051479267770566),(1252,7626953570371634206016490371997718),(1253,1121530463808970968),(1254,136905506832567),(1255,8523413684433464967302),(1256,12765561280205473407007),(1257,113652309244507547402813528),(1258,11437373169657520209951),(1259,9150404799260976144438),(1260,129758144512075),(1261,106114683740217),(1262,1558330689396105298),(1263,869297544366366874),(1264,968374537145409671),(1265,12765628834750780792858),(1266,136905372827879),(1267,414381199000330266),(1268,139104396075228),(1269,157236269932573),(1270,101167352135815),(1271,1121530462130938039),(1272,252231819058208793),(1273,128654538793115),(1274,539798683541831705747122258066),(1275,1121523865061171383),(1276,157236001497113),(1277,1292661194280861752),(1278,10551947485560401289245),(1279,133605831123122),(1280,391843957598208031),(1281,23689961528),(1282,846779546229530781),(1283,139103993299149),(1284,37782916774058281436413978),(1285,4612172457219889520669),(1286,9187573055923462873301),(1287,1022417731398590602),(1288,100617059221639),(1289,1121528813870121134),(1290,262474119589653374185372729350),(1291,27716214810),(1292,35737886253082),(1293,8892393559566422908984),(1294,75264524651099022461124785),(1295,106115489857689),(1296,1032515441575152628765896966170),(1297,134156726722611),(1298,10551947485558790660121),(1299,157788039290905),(1300,414381198463459354),(1301,1094475876803010707),(1302,75264635322574957228515506),(1303,9298280541963685781725),(1304,9335137998014611202235),(1305,391848905467682847),(1306,1711498158918238300),(1307,37783212025546253091168285),(1308,1562797455048327190),(1309,299616249518986732073845473305),(1310,12765709898993713274909),(1311,103366643630131),(1312,7896026205551489368087),(1313,1139544860908806301),(1314,139104597278905),(1315,12618009843415447429145),(1316,7158129430352400441490),(1317,55617339620467223978008607),(1318,544983389170819097),(1319,1878064824006230098),(1320,12617969311018800898073),(1321,157234122448925),(1322,103674724075314193145274424),(1323,869297544701911193),(1324,1139532215182966941),(1325,139104597409949),(1326,1085494518957662409),(1327,12282282134),(1328,1558361475721682970),(1329,8966203116541158547657),(1330,1094504467595583690),(1331,1139544311555875029),(1332,106115221422237),(1333,139104530219186),(1334,1085496717980950733),(1335,1425515),(1336,127005875159175),(1337,85767947010076),(1338,4464548965583463874585),(1339,127008761258150),(1340,157236001693727),(1341,3579078226248617910301),(1342,1585335794821431325),(1343,9335147006313780453586),(1344,73450951463264434129682626),(1345,12550750362),(1346,1139543212648243401),(1347,1099011912292032595),(1348,1058449279075721355),(1349,127005875232903),(1350,188022327369750),(1351,131951999180830),(1352,21476352065),(1353,8560329705974532849858),(1354,1121515617918664857),(1355,136905372786904),(1356,136905372664009),(1357,132506923630797),(1358,75264524660127114718798018),(1359,1585333595798208599),(1360,139104597278907),(1361,139104932823227),(1362,16107618358),(1363,1288059732078313497),(1364,103366643867802),(1365,102816619405466),(1366,4612122918174683832379),(1367,4464548965585007419447),(1368,1094478076094898330),(1369,134156727763131),(1370,136905506832571),(1371,136905507012824),(1372,1121529914053034185),(1373,23287308344),(1374,227052842377241),(1375,74961333735756721436450847),(1376,1058449279075868826),(1377,8265136760399987286172),(1378,1139516821147631786),(1379,1884207),(1380,19194404895),(1381,93696068076206599713513494),(1382,1121502422705299616),(1383,1135040711994867791),(1384,616567590404861637347895853268),(1385,9335137998014409965762),(1386,9150634522432981614804),(1387,869298093987979421),(1388,1094477525197996179),(1389,1666430276136091730),(1390,76171292834334579537576138),(1391,1544798451580682290),(1392,175926223003677),(1393,12618090910408166268950),(1394,12618090910408166268998),(1395,37783396492985339442855992),(1396,73449401725068866288173190),(1397,4243161012903637934102),(1398,4243161012903637934105),(1399,544971291120312342),(1400,544983388029968409),(1401,27808651550416138681237526),(1402,1562782060006162458),(1403,139104932790456),(1404,139104932823228),(1405,27808651491856697866313753),(1406,1139544861915709645),(1407,139104530170044),(1408,1544798451580813394),(1409,8892375600151817420994),(1410,12765561280206010277917),(1411,74962367014719950362837190),(1412,116009685147786),(1413,12214607926),(1414,15033876534),(1415,15704965174),(1416,4612122917624928018491),(1417,1049458024417689794),(1418,601707171482019217629267410998),(1419,563003285641371677),(1420,1116992773347090489),(1421,1058448728716075162),(1422,995398333932773533),(1423,1094503917571096746),(1424,14020088505352482938909),(1425,4612172457769041363003),(1426,35738154688538),(1427,1013431425616593053),(1428,103916399575194),(1429,226503757881373),(1430,3579078226249758515226),(1431,981904030141407378),(1432,8486322025257252274310),(1433,1585335794821455960),(1434,139104597278877),(1435,75264524660127665011499202),(1436,103366643761299),(1437,132506990420143),(1438,2213875024314985824278),(1439,64985518625329364691542047),(1440,571996609764109550677930729494),(1441,873796744135131270),(1442,15033311328),(1443,16107962464),(1444,102816082509963),(1445,1121528813870129327),(1446,1040432681274695830),(1447,6272586602631016144947),(1448,3394471157979148427290),(1449,76473561110659443088392348),(1450,111829918476942290041921591),(1451,11437499272096421175334),(1452,127008760782983),(1453,13872514559911175979064),(1454,1878064273109434418),(1455,7158165463547197513866),(1456,72846451650961772264308912),(1457,9187577560622870315190),(1458,1062978719844090060),(1459,41875712437177296537726538425863512111),(1460,1135039063265132714),(1461,16107651130),(1462,16107962480),(1463,131956429209654),(1464,292764765795901465),(1466,12617969311018801094687),(1467,131953878229050),(1468,34760196396652087829258266),(1469,837756402579128347),(1470,12483043386),(1471,7158183480145401471146),(1472,824256600088977543),(1473,133605830893746),(1474,7084337941660231131200),(1475,873794545648812175),(1476,37783396492986989851140125),(1477,12885696576),(1478,15033958464),(1479,1040455773099180166),(1480,1094503917571063974),(1481,1094503917638443174),(1482,12550873258),(1483,127008760971335),(1484,995415378779332754),(1485,15033909306),(1486,16912449633),(1487,16242180210),(1488,123157785206842),(1489,9335043396579886342292),(1490,1134992874514653275),(1491,80273610948705),(1492,1080944184179867727),(1493,85769491062812),(1494,131951865110556),(1495,1080983763846643791),(1496,131956025860186),(1497,9150566928848098377817),(1498,101717107851414),(1499,8264979100320718872634),(1500,35726897069932524595594082695007035423),(1501,9187564043226314096814),(1502,123159932780623),(1503,16913268860),(1504,34760196392146838867107869),(1505,14630527066),(1506,1135026963334570077),(1507,16643981409),(1508,1139544862251368636),(1509,76473561182700542774075563),(1510,9335133471323024908448),(1511,15033630744),(1512,6899802946929194852494),(1513,123155503505432),(1514,6789122481387425939603),(1515,8670987648018593210506),(1516,1058470170803527855),(1517,131951864963100),(1518,12482723887),(1519,15034171482),(1520,16107913306),(1521,1966239),(1522,123709286932626),(1523,1040455770549117063),(1524,96768768532615),(1525,8523269561548874842287),(1527,16308748318),(1528,16443203723),(1529,1053944579198673062),(1530,1139516821147680944),(1531,3948040130970779901981),(1532,157784281145373),(1533,128106460790951),(1534,9298140884736309698590),(1535,10603995166),(1536,10603585566),(1537,1094503917571219657),(1538,1292583674616979482),(1539,1117015867252736089),(1540,1139544862318485692),(1541,4464634531228745654297),(1542,139101174423728),(1543,8043744303020015943879),(1544,963853889651286094),(1545,8855446079355061280857),(1546,134702523932838),(1547,37783212025555599678210098),(1548,8634085116382599127127),(1549,8929233021562488823895),(1550,1080947479962837016),(1551,1080987070233772121),(1552,34760233285634986286137366),(1553,8560298174177856389209),(1554,134705946517679),(1555,972878685320487065),(1556,1032498819066493856497111638042),(1557,8117486230121018007700),(1558,1139545409590984898),(1559,1008925627905581208),(1560,10469777436),(1561,106115490046128),(1562,101167351980179),(1563,1094475325906346131),(1564,7158129430351393734795),(1565,1117024664487215270),(1566,16107962481),(1567,6494042131852153766027),(1568,12802603403636021887036),(1569,1121530462734917785),(1570,1062978719843827886),(1571,106115221414045),(1572,1121530463808970936),(1573,58639691477383589835980938),(1574,873798943695364234),(1575,136904768463032),(1576,134702523932822),(1577,1121523862913605782),(1578,114852565094406981989916701),(1579,133603012305062),(1580,846818694760842776950768074774),(1581,846824135148410040490903928854),(1582,12765628834200420999194),(1583,9298249001915302977622),(1584,8892389110399600918592),(1585,846779546229465235),(1586,1053945679448522926),(1587,15033679902),(1588,968375087236792473),(1589,139104396075184),(1590,1094498966815842487),(1591,309521584070549423607439925273),(1592,16242311282),(1593,20771215915286642880590417353238659103),(1594,9298249016208954138736),(1595,9150566931049000927325),(1596,8929206002164486258781),(1597,9150404784419448447030),(1598,103367400738063698075312153),(1599,9150548930945954291766),(1600,8670843516337842946223),(1601,176477455179807),(1602,8523413693229625106566),(1603,1094477526137757831),(1604,102816686727318),(1605,842274297670328455),(1606,123155906158622),(1607,102816283967549),(1608,103367622207080622914215958),(1609,8634121186418619629703),(1610,67706967188409581290356888),(1611,101167351849095),(1612,824254950485901447),(1613,1085495065290563751),(1614,968375087236792467),(1615,1040432681274720431),(1616,828746454143238233),(1617,66195846802871445708161179),(1618,11437499272096421175318),(1619,1121528813870309527),(1620,139100771729562),(1621,14429143118),(1622,981870484633411611),(1623,1288149350664855583),(1624,460559638038467831074751201311),(1625,3039519),(1626,1139547611231748280),(1627,1008926170479853643),(1628,96768768655403),(1629,96768767647783),(1630,9335151512111625502806),(1631,963853886832238615),(1632,8633913992795529527434),(1633,711654509138894875),(1634,6862891406993494630427),(1635,7896044219949998620695),(1636,963870386016215063),(1637,139101174431904),(1638,4464630029828476887065),(1639,11437373169657520111647),(1640,10551803352778528759833),(1641,139104530219195),(1642,1441187618913443865),(1643,14429200414),(1644,968380582781444234),(1645,15033172015),(1646,15033811040),(1647,134703195054263),(1648,124830593980791004710264858),(1649,10588994098295986184221),(1650,128653061644312),(1651,126458870366255),(1652,15704113199),(1653,1916975),(1654,1990851),(1655,1099011913835569335),(1656,27808651491857247890653210),(1657,101709187899418),(1658,238050374803487),(1659,14942425704640249831490),(1660,157788307726395),(1661,15053106169082507141186),(1662,1058470171944239243),(1663,599228870083415966316791185455),(1664,1040432681274515591),(1665,16644915320),(1666,1058470169058599051),(1667,1040455773099180175),(1668,7895909093815544946774),(1669,1441218405574606903),(1670,1670868451063119914),(1671,64684431147823790384267350),(1672,1094503917302759510),(1673,126458199367766),(1674,14362173526),(1675,103914587496598),(1676,1121530462734844057),(1677,8966135553199758000274),(1678,8458542304514273450104985848602655),(1679,15034138710),(1680,11437274089915626496022),(1681,136905573990593),(1682,136905506881729),(1683,8043744255183340355613),(1684,770184260119650330),(1685,35738087579677),(1686,12765583798204147130397),(1687,8966176092743229816966),(1688,1013430876934217881),(1689,16980476089),(1690,64684283546847403920375894),(1691,1139544312159985847),(1692,15201234078170245423133),(1693,12685074598),(1694,238052656554043),(1695,16242262130),(1696,15705047104),(1697,136345952133207),(1698,111830250545370408986271794),(1699,16912449583),(1700,9187564044325288198234),(1701,9298276025712023183453),(1702,10552402388157576249399),(1703,1020159311048953521966351392824),(1704,123159933337687),(1705,981870485908709403),(1706,55617339773603905295310879),(1707,544983388030165023),(1708,13651113095329869389874),(1709,238050106335263),(1710,1966187),(1711,129205167055002),(1712,1884334),(1713,76171255841733696218136663),(1715,16980582447),(1716,10671104090),(1717,12987642871347533324375),(1718,9187527987483609186358),(1719,76171476923397071966560278),(1720,10200932376),(1721,139104932790425),(1722,76473745663672971553325268),(1723,9335169524304802873450),(1724,1139541008456212510),(1725,1139540461117464759),(1726,100617260572822),(1727,139102919286941),(1728,188572083085343),(1729,10552618560941367943223),(1730,9335115471218233794738),(1731,16980484143),(1732,15033688150),(1733,1062978719373934731),(1734,102816619372694),(1735,38219726978965011523634722555657658506),(1736,8043744286519219970071),(1737,9298239962829606625341),(1738,8855419025868774957083),(1739,15034179670),(1740,1139513522343493679),(1741,120409074098333),(1742,227055258296349)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084754,get4 s2084754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b1a5b9c1b30965 0x21bc27f8bed88a2 0x1bbc02d8c7306ce 0x1c9c360871b0cda) (w 0x20cc10f80d5126a 0x21bc4f48cea9067 0x48c419840d07d2 0x20ce02d84a300b6)) (q (w 0x1b045bd89550c65 0x20cc02d81230946 0x9343f7483381aa 0x9341b6809e92ab) (w 0x361c5b9886e813f 0x1c9404f872700b6 0x1b04377866d0e36 0x20cc49a805b0946))) (q (q (w 0x8943f4409f81aa 0x128438e886f08a2 0x156a06ac05b0946 0xc041d383a905b2) (w 0x13443918421098e 0x104c1b9819b099e 0x3c438d86ef078a 0x16ec2bc883f0aee)) (q (w 0x27ac319455b8afa 0x1c9c44f883384c6 0x48c2bb87830ab6 0x32ac675849d092e) (w 0x128c39284a10e3a 0x1c94352820d04ee 0x3404447489f8946 0x156c13b82071132)))) (q (q (q (w 0x36645b387271512 0x32ac675849d092e 0x128c39284a10e3a 0x1c9a5b3c0b300b6) (w 0x15dc2ad87831066 0x125c5b3824704ea 0x1c746558ceb093a 0x16c25187250942)) (q (w 0x27c02d80d5113e 0x1b04192872481ab 0x27c06a805b0946 0x13b455f86c0864b) (w 0x16a2adc05b0946 0x2ee459f483397ba 0x156c41982f900b6 0x27e04f80d5064a))) (q (q (w 0x1fba06ac4a300b5 0x27b400943258f9e 0x27c66d455b909a 0x10745cb409f80b6) (w 0x20ce54085188f9f 0x227e32984090e2d 0x2cfe04f8abf85f2 0x2a2409f80ab111d)) (q (w 0x10bc5b3cbd101d2 0x10be2518ceb0d82 0x2d9c1b68b170c65 0x33ac38a87270e4a) (w 0xe942064b678946 0x1c7411288de96e7 0x4ec12084a310de 0x1a92217c4a1085e))))) (q (q (q (q (w 0x2d644d248df8946 0xc2449149a58842 0xdb410689a50e46 0x1bc4352871d0e4a) (w 0x128c2508ceb0e2a 0x4ec12082430376 0x265c5b9842f16ce 0x2f745ce8b3f02c2)) (q (w 0x128c44f442f932e 0x192420486a89247 0x2cfe6b38996934b 0x361c37888330e39) (w 0x1c92419c4a30942 0x2cfc2518715120e 0x10be2178b0b132e 0x248a483cd510ca9))) (q (q (w 0x3222491c907074a 0x248e10f8923015a 0x188c48380f31551 0x1994331836d162e) (w 0x2d9a483c9230caa 0x248c4838aa90276 0x248e05385b2920f 0x241c3288d791af5)) (q (w 0x241c0568d8c920f 0x2f740b0809f132e 0x30020b0c997085e 0x27c4cb81610816) (w 0x27c600899682c3 0x212e112884a885f 0x322483c3c50ecd 0x1c82554c33d068a)))) (q (q (q (w 0x265a23dc71f08f6 0x201438e4b1790de 0x91c25184a10e2e 0x2d9e12f8632900b) (w 0x265c6a384091009 0x8343924805962e 0xdb44274b178d4a 0x1c5438b8725078a)) (q (w 0x351c12384090946 0x10bc0b08997100a 0x2dce5d7889e900b 0x20140b0826116f9) (w 0x58404f8cd682c3 0xe3c04280ca82c3 0x32e24289e4810b 0x1c9c38e83c51345))) (q (q (w 0x128c250886f0e2e 0x5844cb88058812 0x175c3d64bb9885e 0xdb412683c50f66) (w 0x1c5c3938725162e 0x13022ebc4a310de 0x175a3d6c1bd0612 0x24d421784091772)) (q (w 0x175e4cb81610456 0x23145aa47b3967e 0xdb4267872309e6 0x1c9458b85151066) (w 0x361c67587170d4a 0x10242eb87b30946 0x8ac49a8997085e 0x114462945d782c2)))))) (q (q (q (q (q (w 0x194c437871d015a 0x265c10f84a30942 0x2c423d9c5d7013e 0x227c392872706da) (w 0x265c3d988c58946 0x5841158935013e 0x145410b8c508f67 0x1ecc21780ad1b0e)) (q (w 0x23122ebc9970bae 0xf143a047b3900a 0x1ecc49a48058ede 0x27c21789970456) (w 0x29ec319442f82c2 0x359c392836d04d6 0x8ac49a84a3113e 0x23160ec84c88f67))) (q (q (w 0x265c2eb87b3085d 0x27c66b8161013e 0x3c14889be813f 0x27c66e4161852a) (w 0x137427d409f971a 0x175e14f8b06885f 0x195a3d9c169172d 0x239a53dc6c5195e)) (q (w 0x194a583c7190d0a 0x294c3214b118fa6 0x2e5e1108cca967f 0x2ee60ed81e90991) (w 0x287a5e8c9eb14f5 0x225c67f4a1f84b2 0x1c9c38e8c49116a 0x6402d84a30942)))) (q (q (q (w 0x102466581e919b6 0x9fc02d84bf0816 0x1c7244bc09f0506 0x6f42508723116a) (w 0x1c9c329863300ee 0xbe402d86c10d4a 0x2e5c44b828306fe 0x16c66d809f097e)) (q (w 0x225c5a388ed112f 0x13844868424912f 0x2f4431543e187c2 0x1c8c28e8514916b) (w 0x311420e842104ce 0x270228ec6c10906 0x104c19782e10332 0xf5c285850d0466))) (q (q (w 0x16d428e8727049e 0x1e0c2b685d9107e 0x2dec38e812b0a86 0x1c6c35286530c66) (w 0x128443786c10dde 0x12fc22f84a3092e 0x16c44b8147029a 0x88402d8cdb013e)) (q (w 0xbec3ba42e1813e 0x14760a38a1e865f 0x90244bc14d0501 0x2fc422884571b1e) (w 0x1fa41c4825903be 0x151e4ce840d0a8e 0x96413f801b1a3d 0x14743428547080e))))) (q (q (q (q (w 0x15240958c008a8f 0x27042df84129383 0x3fc63180cd06ce 0x77c1208d8501a6) (w 0xefc66e8bf103d6 0x97424185190a2a 0x16c170899d0a3a 0xc3a5e8c09f097e)) (q (w 0x211400184d10b2e 0x104c19485930336 0x20fc2da89750752 0xbf42a1878310b2) (w 0x18cc65589eb01b2 0x1bbc38d87250e4e 0x228466d8bff05f2 0x9fc00d8d97081a))) (q (q (w 0x26742a38bd104b2 0xb8428e84a708be 0x88404f805b097e 0x802001c3e5013e) (w 0x51c056827f03b6 0x35bc38a401b8436 0x7a462484a30ca6 0x22c66d821b06fe)) (q (w 0x76c63482011362 0x6c02d821b04ce 0x23b40cdc09f0006 0x14520cdc19b168e) (w 0x18ca170c48303be 0x1b04329872700ee 0x1bfc657430f8946 0x22443aa8639049e)))) (q (q (q (w 0x151e18786c70cb2 0x6ec2a382e10369 0x6c02d840d18d2 0x66c13e8967097e) (w 0xb8604f80030436 0x311428c83e10a29 0x150a0b0c1610906 0x2dec09683d71852)) (q (w 0x1b0432987270c66 0x8040458cdb0946 0x16c170816112ce 0xc10d801b0336) (w 0x1bfa1f0c09f097e 0x151e127812d01ae 0xc3a2cbc8dd0d85 0x5841f08cdb0376))) (q (q (w 0x6c10d819b12ce 0x16c04f84bf0006 0x58602d886f05c2 0x222a0cdc58b0819) (w 0x90442689af0946 0x9640cd81c513da 0x86c0b088990a3a 0x2f22001c09f0006)) (q (w 0x125c3a7409f89c2 0x90442680fe82c3 0x66e11b851681ff 0x4aa10dc5b5133d) (w 0xdd439242e18b2e 0xf8617c830f8c1e 0xc10a82671929 0x1b4a2c5c40f033a))))))) (q (q (q (q (q (q (w 0xf84209459786ea 0x1c5c3d387d28dff 0xefc1f486c10dfe 0x1bc44f486851af6) (w 0x128c675886f1b0e 0x162c207819d0006 0x2bda2c5cb8b17fe 0xf7439148918432)) (q (w 0x1c544f48d37077e 0x19b4377889f1822 0x128c675886f0e3a 0xc091840b0942) (w 0x162e2c5840f033a 0x104c44cc3c50e4d 0x1b0458887830b6a 0xdd43bd48dd85f2))) (q (q (w 0xf8446e49678c42 0x2376207819d0006 0x182245ac8b50c95 0x128c18745978b2e) (w 0x267e207819d0006 0xbe44d7ccab0e29 0x301c2038bb29623 0xb8432a4bd1881e)) (q (w 0x1ce2170ca7b080e 0x103c45084071a12 0x16fc2a482e094f7 0x2532170ca7b0826) (w 0x25ca5f8c60f16f6 0x2fc444f4c518122 0xb842df85490946 0x103c0ce800317a2)))) (q (q (q (w 0x31ce4fc860085c3 0x325631983d70e4d 0x2ffc2a487d317b9 0xf145ce4bdd8b7e) (w 0x77c50e4cab8826 0xd9c47689ef13ee 0x2f7466bccab13ef 0x128c4d748dd91ba)) (q (w 0x4b40488d7097bb 0x2f745ff8cff8a92 0x16fc207819d0006 0x1344000831097bb) (w 0x166425089d3055e 0xa5c1a885c90b1e 0x293467b854d0122 0x1c9438d860f0dde))) (q (q (w 0x33fc2d185f105f2 0x103c0ce800317a2 0xf3c47684a705be 0x1bfc5ce8bff1622) (w 0x33de207819d0006 0x12841a8802b055d 0x1bbc42280910b0a 0xf3c17c871b0c1e)) (q (w 0x168c20982df173a 0x103c0ce800319fe 0x33dc5888bff13ee 0x85413e88dd17ba) (w 0xd246cd840c8057 0xc0aa840f1622 0x9fc015840f033a 0x1bfc1e2896691bb))))) (q (q (q (q (w 0xc6558cd713ef 0x9f446e840f033a 0x27dc65548dd842a 0x245648a84b493ef) (w 0x55455580d31381 0x270613f819d0006 0x2c4610089ed0179 0x16fc10a840f1381)) (q (w 0xb52015c02b11ba 0x19c24783bd188a 0x8dc1518337001a 0xd6c1cd840d017a) (w 0x13ec21f8c4908aa 0x8044d889ed13de 0xc0ed81e91a76 0xb56015840f033a))) (q (q (w 0x2f4420984a31929 0x2376207819d0006 0x23745d2899f0825 0x22d43c78c0091bb) (w 0x16fc1708549074a 0x76c100808b11ba 0x96416a802b04ca 0x1c5a015c2150056)) (q (w 0x1e3420942d58946 0x85462342e1881e 0x358c446478d8056 0x8040ef81c91892) (w 0x102c204827f026a 0x76c0bd48b5843a 0x87428584cf1892 0x2c7c0bd48dd848e)))) (q (q (q (w 0x60c160876f0ef2 0xeac4f183090376 0x36c58282310466 0x1b5439c86450e4e) (w 0xb5445a824711ba 0x16dc29580f1107e 0x67420985bf0b6a 0x103c3c688a10816)) (q (w 0x1e360158409043a 0x304245ac36f0c2d 0x674001878d0946 0x1e36015840f0816) (w 0x80412c813504fd 0xac10e878d038a 0x6746b180308f1b 0x4d40e4820091bb))) (q (q (w 0xa8c246499f84fe 0x1084265843f0646 0x34ec5dc81e902f6 0x28ac205840903b6) (w 0x1e3460388dd133e 0x103c205819d0006 0x21bc10a802b0812 0x1cdc62f850a8057)) (q (w 0xac5c5417b8e72 0x34c4a6402b8b16 0x162e274839a891b 0xaa3c6c54913f1) (w 0x20ac3c748dd84da 0xffa4e0cae3133f 0x2ecc01149f9803e 0x1d22011c9f70e92)))))) (q (q (q (q (q (w 0x1b125c5c6d501c6 0xd7449e4b9d976e 0x29c4a8435d804e 0x25462508616927b) (w 0x186259fcb3f0da5 0x1e3c31b4ba5893a 0xdbc3994bb392e6 0x30643984bdd8c36)) (q (w 0x24660f7891897ff 0x314a433c14110cd 0x1a46314c018432 0x10b6216851e9833) (w 0xe8228fc83319d5 0x108426343a18856 0x314e06d8b2c9067 0x1d2a631c2151995))) (q (q (w 0x3cc4ef4ccb8926 0xc2e185861a99af 0x58267bc293098d 0x1fe4361416191ba) (w 0x1b141e6862a99ff 0x1b5449787489a13 0x13ea68fc6650c42 0x8740ed81e9143a)) (q (w 0x1cc41b88618943b 0x18ec06d873e9a6f 0x167e06c859e9aa3 0x1b1a665cccb0e9d) (w 0x1c826b1c6c306da 0x35963bf8761093e 0x2f2002c0050abd 0x22145f5406980d2)))) (q (q (q (w 0x344c398455f82e6 0x359e41f8b209a27 0x35be3a5849f0e31 0x1d9c6bcc49f0e4d) (w 0x363e0d889309b0b 0xdb439c4d9780b6 0x5cc5f94d998eaa 0x1cfc24c87409b37)) (q (w 0x36861e2873e9b3f 0x3c41188a231609 0x35c1184a238ad6 0x223a6d2c24f1b47) (w 0x8545344ba99752 0x31561e68c5494d3 0x369e36289eb0c55 0x194a6d4c49b0e39))) (q (q (w 0xdb43a74dab97e2 0x32426d6c7730e66 0x358c369459f8b3e 0x330c65686569b5f) (w 0x196c4b9863a9b63 0x36d60d0823e9b67 0x3326dbc1c503fe 0x33b40094db980fa)) (q (w 0xf142fc834a9b77 0x36f61e387a28bf3 0x248a69ac0b31a69 0x3a42e94923815a) (w 0x84430e4dbf81ea 0x33f60c58cfc9b83 0x1e6a6e1c3130995 0x3dc2ea479b8956))))) (q (q (q (q (w 0x127c38b4dc581ea 0x1c7a6e4c73f1b8f 0x1d7a6e5c499093e 0x1c8a6d4cdcb1b52) (w 0xb4a6e5c763093e 0x289c3e94dcd85c6 0x22ce26888b29b9f 0x3746371849f0db5)) (q (w 0x374e365849f0d81 0x332038c0711375 0x127c31949bb8576 0x278c3294dd58c76) (w 0x251c1fc4dd78cba 0x15b41268d1c9bb3 0x376e24f87249a3b 0x8c22d5c5ab13c5))) (q (q (w 0x15f42b882730f6e 0x376e6ed87648f6f 0x142246dc8db15c1 0x61c1224ddd88f6) (w 0x137e26f8dc29bbf 0x18cc36083cd1641 0x242a23dc47b0e2e 0x6f448048a5914a)) (q (w 0x246648c8a409643 0x22aa022c04508ed 0x2a4a520c25509a2 0x3dc2e84dc388a2) (w 0x78c0674de181ea 0x120c5b24de38192 0x379e46c869e9bcb 0x37a66ae84950ed1)))) (q (q (q (w 0x254c6f5c0e30751 0x2bec32c4ded8f1e 0x1aac3a68615196e 0x32de476873a95f7) (w 0x33c606d824f19e1 0x2d026f7c223188d 0x23c3c34df1841e 0x208e4118a208f0f)) (q (w 0x37ce14f82a107f1 0x2efa6fac4dd1395 0x126c38b4df78806 0x34742bc4df98e82) (w 0x34742bc88d29bf7 0x10841748dd89a3b 0x15ac4114dd99502 0x38c46985770af2))) (q (q (w 0x102c12683bf18ce 0x100c5c648238806 0x100c5ef48239046 0x1cfa411c8231bfb) (w 0x2bd46f54dff893e 0x33a402d4af581c6 0xba448f4ce98362 0x380e1db84ca9c03)) (q (w 0x26ac1fc83390686 0x381e02d81b11c0b 0x2b1c7034e0999d6 0x100c4118e091bb2) (w 0x37a438f48239bee 0x37ac43c4d5d9aba 0x381e4118d5c9bef 0x3592704c20d0fb1)))))))) (q (q (q (q (q (q (q (w 0x208c70384031bb2 0x13f410387d89047 0x2272703c50b099e 0x34f42df4e0b858a) (w 0x383e58c82769c1b 0x1c643a6c49b0e99 0x14c198889c9c23 0x16ec0858bb30826)) (q (w 0x8cc2b8853d0a52 0x37dc1d58467058a 0x1c7c12585f31986 0x384417c871b0c66) (w 0x12dc1df8d4117de 0x14e20584030692 0x37aa162c8270251 0x22c1b283011576))) (q (q (w 0x38c58b86a5058a 0x111c43881690ca6 0xcc42298d5c8663 0x36a425f840b0562) (w 0x208c1df86db14b2 0x100c70882f900a6 0x1ec05480c88663 0xcc61988dfc88cf)) (q (w 0x10841748a6707f5 0x208c6b7853d9502 0x1c6453188e68be7 0x100c2f98a591ade) (w 0x2b0a2f9c3311046 0x120c48f4827853e 0x103c48fc827113b 0x208c207853d1aca)))) (q (q (q (w 0x3c46f58bb094cf 0x77406682e10b6a 0x13240ec830106c2 0xacc531850f1066) (w 0x102c1df8a810842 0x299c1fb83f5054a 0xace41183310be6 0x359424184e114b5)) (q (w 0x208c19885f314ce 0x288c45c42b38566 0x115c1f243318496 0xcc21fac3f314b2) (w 0x1cec37086391986 0x13e41df845111da 0x100c424820709b2 0x108c46243318816))) (q (q (w 0x136442483310be7 0x296422a85f28663 0x136427c88490662 0x34ca198c8230566) (w 0x14f449585f38906 0x100c26c8849104e 0x136427c833107ea 0x16a159c8230566)) (q (w 0xedc26f433190de 0x100c0d889ab07f6 0xfd641182b3097e 0x208c1fa853d1139) (w 0x2d1a1fac403104e 0xfd42018d5d14ce 0xc040788df687eb 0x2bec37f84cb0b6a))))) (q (q (q (q (w 0xa040a684e1076e 0x102c20183bf0362 0x208c15983f504d2 0x227628784ca829b) (w 0x35746fe814d097d 0x120c2708514829b 0x10841808a7e918b 0x2fbc6b28deb1502)) (q (w 0x2d1c17085b501e2 0x100c1bf8823077e 0x208c13488c50816 0x9a40a688c5196e) (w 0x100c159882307ea 0xb866618230829b 0x16a462c1b11819 0x534462851f8a3e))) (q (q (w 0x208c15983f504d2 0x348a0a6c40307ca 0x208c159814d09b2 0x209c29e8e00829b) (w 0xfd61f98e108567 0x35923e2c7c50dcd 0x24ae1d188c59806 0x14c29e82b31ac9)) (q (w 0x105419e83fb1046 0x332a029cdfd029a 0x296e7088a851806 0x132c0e48e0f1a81) (w 0xafc6ae84af0a1e 0xd9c20985bf0afe 0x29641fb837d14b6 0x53420a835500a6)))) (q (q (q (w 0x24aa52dc3bf1046 0x105419e8a5b150a 0x14c1fb837d14b2 0xa029c14d1046) (w 0xfec1d189ab0362 0x53419e8415104e 0x208c1fa892b80a6 0xfdc15943f59aba)) (q (w 0x100c38c88e715a6 0xace411814d07ea 0x33a21fac92b1ab9 0x296444d81b10132) (w 0x5341fa882300a6 0x299c15940539aba 0x231452c409980a6 0x14c04c83f715a6))) (q (q (w 0x288a029c14d1046 0x213c36f409981b6 0xfd63428bae8567 0x1b8406d8a23118d) (w 0x91c26c83810c72 0x264427862c918b 0xd9c46284130b6a 0x2c1a462c24709b2)) (q (w 0x2314473c68511da 0xd9c15948c58702 0x2d4c462873b048e 0xefc41184d9067a) (w 0xfd40a680530702 0x2d4c46287170e76 0x13641c0833d077e 0x29640a680531046)))))) (q (q (q (q (q (w 0x208c0a68053070a 0xa7420183f880a7 0x33b4029414d8536 0xa6e13a86da80a7) (w 0xff2159c5a70e4d 0x84430943818806 0xff606c8aa687eb 0x187c32186630d6e)) (q (w 0x18cc51e86528b4f 0xfc40a282a49047 0x73458e48c587da 0x2ba2462c8c51736) (w 0x14c462492b8a0a 0x100c5d048c58702 0x23ba4d5c0530d82 0x288e3928023061e))) (q (q (w 0x45444780b10191 0x902058c0ef01d6 0x296e5b38115839a 0x4242258a230162) (w 0x2c61c08b1712be 0x2c41b38a031955 0x350470882f9162e 0x2c620188c51356)) (q (w 0x2dc6dd81871729 0x5cc4f082050d1e 0x28bc4d580b103a6 0x231607580128163) (w 0x2c45ef495f81de 0x2312058c4bf0806 0x288e3df8ab10086 0x3812058c0b11b51)))) (q (q (q (w 0x1b32531c1b10806 0x14c533c6c10936 0x29fc12d83d494ff 0x2c61c080b114c6) (w 0x35721c0c0eb0ae9 0x5d422440b18162 0x23144954a63856a 0x3bc1c048c58a0a)) (q (w 0x3bc075888e8703 0x24ae0c3801281df 0x2c42018dd91ba5 0xb8c429405380a6) (w 0xd0c55942e385d2 0x100c17183f90672 0x37646b080530162 0x33ba029c0b10806))) (q (q (w 0x2ad2058c3390686 0x23c41043438672 0x18b44b786e487f3 0x2ace24d876c9043) (w 0x15ec2f08799089d 0x112c1b98277052e 0xb5c17484af1436 0x382a227c6ef0e36)) (q (w 0x4a41d483ab012e 0x9dc2bb878301e2 0x36422783fb064e 0x18cc38f8b170ca6) (w 0x1c6c38b86db0e4a 0x140c25b83490e32 0x100c029840b077e 0x100c17c8e10812f))))) (q (q (q (q (w 0x192204bcd5d012e 0x1aac314840b17ee 0x25c35286b10d52 0x100c29e40978806) (w 0x247c029432780a6 0x100c04b83271aca 0x113e24d8768812f 0x298c6498453013d)) (q (w 0x14f613188c502ea 0x26ac52c8da9097e 0xe7a2f0c053012e 0x178428f82630312) (w 0x14c04b89ab04c6 0x9744fa8ac4812f 0xa040d883d48a3f 0x102c201825d02aa))) (q (q (w 0x26ac04b825d013e 0x88442a45e180a6 0xc04f825d0ed3 0x26ac04b825d0bc2) (w 0x334a2f0c40300a6 0x178452c853d0846 0x9741ea80531356 0xf5602989ab012e)) (q (w 0x14f60c481cd1589 0x24dc18e8c190571 0x137c120851f0746 0x209c20581cd04ba) (w 0xc9c29e80030806 0x100c02989ab012e 0x11a469942b987aa 0x2c7413f832799a6)))) (q (q (q (w 0xae40e6825d158a 0x14c4d5809707aa 0xd0c1308b52812f 0x25c4d5840309b2) (w 0xfcc1f242b980a6 0xfdc1bd84f908ae 0x25c15c8a5909b2 0x221c329409780a6)) (q (w 0x10c3df42b98db6 0xba46bd43439562 0x2c420182e987f6 0xe8e04b8a7f00a6) (w 0x1efc1a189e10321 0x74c1d182631446 0x64604b805314fe 0x14c04b80b105d1))) (q (q (w 0xc9c64340b18806 0x2c41318a230f7e 0x25c02981911356 0x25e2418b3a80a7) (w 0xa4424d846f0e0d 0x534263850f052a 0x14c14a82930de2 0x2c6489872480a7)) (q (w 0x536393849b0edd 0x64662a88e10f01 0xba611888e10ae5 0x4a177c2ef1451) (w 0x2de10289e1016e 0x81410381bb1175 0x6ba193c173169a 0x7440fe8013003e))))))) (q (q (q (q (q (q (w 0xf5600f8c988747 0x192226fc29519ed 0x16a28fccc91232 0xf34678453d8362) (w 0x1efe26e886a8bc3 0xd4a45dc5490259 0x248455c482b9056 0x136426f83ef1032)) (q (w 0x1a9450086529227 0x25bc31549198e2a 0x247e36286c10d9a 0x2c124b7c04f0359) (w 0x106427e49ab900e 0x6a40be81aa93eb 0x1c5c184882282fb 0x3312411c7150e4e))) (q (q (w 0x150a514c1290f1e 0x6240224a4f949e 0x29fe17c8750808b 0x13f255cc2fb0ee1) (w 0x221a55dc219182a 0x71c64e4ac38116 0x115c19d4ac58026 0x312219dc4ff09fa)) (q (w 0x2f2574c219182a 0x160a57dc007001a 0x160a02fc32b00be 0xeaa02ac33300aa) (w 0x3dc0c642c38586 0xcae10686b4831b 0x2e7a199c00d1871 0x2b8c36f45838802)))) (q (q (q (w 0x2ee05d8812960f 0x32442688831124d 0x2a1e2678a869677 0x1b825d0c1730891) (w 0x3ec2064baf8056 0x14140224bb181ea 0x116200840517ae 0xd4a4dec1771379)) (q (w 0x149c41481f70f66 0xaa4223874a8f67 0x35c2544bdf854e 0x16845724bf7837a) (w 0x30e618483ac9807 0xd4a4adc4e712b5 0x22945aa4c559b02 0x13de27b8662914b))) (q (q (w 0x21b264cc9530759 0x21644ee4c9d854e 0x32644fe49dd8482 0xafc27d4cab81b2) (w 0x33162288166996f 0x1c1a665cb191bcd 0x59c4d947b58f6a 0x11fa674c4511367)) (q (w 0x139c4e5447f8906 0x33de18483a899e3 0x1b8436389570c71 0x2ecc51486c49a47) (w 0x109469988489453 0x35ee6788da90906 0x11fc69984570a01 0x11bc37888f71b9a))))) (q (q (q (q (w 0x23c40c584e70906 0x36a456386871af6 0x2e5427e447f99e2 0x67a6bdc4e719e3) (w 0x35940b986a5162e 0x2c5c667419f82d2 0x36060b481730d4a 0x5a40b98ccf0d49)) (q (w 0xfac287886a9b77 0x108420184011502 0x91c12e829a8a1f 0x2a0658b86da8537) (w 0x112528c37114a1 0x13a022c4211772 0x91c1038a89192e 0x295c36d87ef0572))) (q (q (w 0xa6c45842b98ca6 0x17642bb88230982 0x4a42a1878310b2 0x194c15c863301b2) (w 0x62438b87150612 0xae40458d8c8573 0x21cc0b98d07083a 0x267436d42b98312)) (q (w 0x3641038b170c66 0x15242b4812913aa 0x28418484c10bbe 0xa6c05848b18d4a) (w 0x1e0c2ec85770976 0x8fc06981290a86 0x107445881bb169e 0x183c18487bb1a0e)))) (q (q (q (w 0x1c940c48723199a 0xa6e38a86a50142 0x9640cfc19f0db5 0x67a458c86f0d0e) (w 0xae414d88b10b0e 0x1143918ccd0c1e 0x194c38a84010e2e 0x35742018725080a)) (q (w 0x67e43786871aca 0x6ba092c0e30249 0x60c14dc41d1a0e 0x7dc11a84c102d2) (w 0x4942b385710bba 0x1c5c0718309037a 0x100c38a80a10802 0x1ec215cc4050ca6))) (q (q (w 0x54c00682830342 0x83c0dd860f1a36 0x36ec0fb86db040e 0x28439284011b02) (w 0x101432984030e2a 0x30ec42f81690842 0x28415c87230842 0x357420187150d4a)) (q (w 0x38c43786871aca 0x1014329819f0d82 0x145a458c4010e2e 0x4bc6f583bf1a76) (w 0x177425d84cf0162 0x101432980e3024a 0x1c8c184841d02e6 0x1c5c20187150842)))))) (q (q (q (q (q (w 0x22c52f41258802 0x22c40b98c3b024a 0x3594343819f0d82 0x57a092c86f1aba) (w 0xd416d82cd0b2a 0x8c46f583ad032e 0x177429585af046a 0x65e07184c10bbe)) (q (w 0x1a920cfc219193d 0x6ec0cf82cd837a 0x1074213845f032e 0x1c5439183090ca6) (w 0xae4352419f833a 0x11245c7802714be 0x49438b8405033e 0x100c39186c10802))) (q (q (w 0x6f442f81f6833f 0x5a40b986a50142 0x194c36080e3033e 0x100c38a8723080a) (w 0x11620cfc4010e2e 0xae627e84fb0722 0xcc4390819f0efd 0x35742108d64833f)) (q (w 0x91c231872685b7 0x183a2cac2730fb2 0x26d44a686a5043e 0x1c9c1f9863290bf) (w 0x9cc3ec85950496 0x81c42f87830aee 0x217c11186da90bf 0x38c09284030e2a)))) (q (q (q (w 0x1c5c20286530d82 0x11ea42fc19f0802 0x10843938bf10a82 0x9fc435826704ca) (w 0x34944fa82b90716 0x100c38a840109ba 0x67c09284050ca6 0x137468c42b990be)) (q (w 0x67c09282b908f7 0x9346ee42b990be 0x2a4c26787270842 0x1bc427f84fb196a) (w 0x10fc62b86a48a83 0xe2c2ca886b0416 0x150426e84fd082a 0x1e0c41f85770efe))) (q (q (w 0x1c54390894d0a86 0x1b0407181250806 0x100438b84050ca6 0xae436d885f033e) (w 0x15061df8d308573 0x49415c847b0c1d 0x1c820cfc85f033e 0x24430742b98efe)) (q (w 0x11ee1b3839515c6 0x111c20e8169115d 0x107422245958886 0x176466784bb02d2) (w 0xd4c2d1859d0ad2 0x133c0508595054e 0xe5410f84f90d4a 0xc2410384050ca6))))) (q (q (q (q (w 0x1c5c20187150e46 0x123458d45958802 0x123643781bb0d0e 0x109c2a485d90982) (w 0x2a4c2d1859d083a 0x183c0f284f908f6 0x1bc439183090b2a 0x100c38a84010e2e)) (q (w 0x67c09284050ca6 0x26846ae45958572 0xae420183910eff 0x253242fc595024a) (w 0x15fc2a482730f2e 0xae42108d5c8f2f 0x165442f8ab6915f 0x2c0423d4595824a))) (q (q (w 0x1dfc391485f8612 0x2a4c267841d10be 0x165427f84fb0722 0x100438b86f10572) (w 0x101432984030e2a 0xe2c56842b9824a 0x1efa2cac4030802 0x13f426d84030802)) (q (w 0x49415c88af0b2a 0x105457e89208573 0x136e37884e709fa 0x11c4198c1890661) (w 0xb922cac19f1aba 0x123c0cf8d5d0662 0x4946ae84db0b2a 0x15242468c2089b7)))) (q (q (q (w 0x11ec30785a30122 0x194c27e8d1906ce 0x1c5c0cf8125080a 0x1c5415c87230802) (w 0x136c20e8d5d0806 0x21bc6128686824b 0x4966ae819f024a 0x4940cf83311729)) (q (w 0xefc1d441259aba 0xae6294812a833f 0x11ee0f481db0995 0x123612c8db704f9) (w 0x31ca26dc15114d1 0x327c02d459582a6 0x724343c4a3111a 0x2414343477f842a))) (q (q (w 0x217e10a8c63082e 0x9fc0c889f50e6d 0x7140ed81df0d86 0x136c31a82150376) (w 0x1cd442f87390d0e 0x48c20682150efe 0x22a40bd4687874a 0x5cc21f84fb106e)) (q (w 0x28223bfc6dd084a 0x11c423b84790582 0x1ce406983cd0efe 0x25c40ed8261048a) (w 0x21040c48247172a 0x3d4594477f8456 0x1954240804d0ff6 0x9d42bb878313d6))))))))) (q (q (q (q (q (q (q (q (w 0x624123877f035e 0x3d611588410dba 0x1dfe004800d009d 0xf641ed81bf0619) (w 0x3d40bd84bd0976 0x1bcc396873518be 0x15dc2ff87390e6e 0x91c1388579107e)) (q (w 0x97c13086351a22 0x1b7420e8189047e 0x1e2c09440f58362 0x6fe0f08c4e82f7) (w 0xa186c223085d 0x147c44343d982a6 0x1bc1dc832287b7 0x2ee412084cd13fe))) (q (q (w 0x101400144cd839a 0x121c16788529083 0xed61da8dcc90bf 0x22a613089710a29) (w 0x1ccc2aa818911e1 0x343a457c0190aae 0xfe411e865501ee 0x76425a86dd0342)) (q (w 0x18440b481bf0446 0x110c01484fb044a 0x8f639b8451088a 0x7a40ef8db50969) (w 0x11143538019047a 0x155c399873708a2 0x96441b85e8847b 0x112c2568b7f048e)))) (q (q (q (w 0x155c39986f50032 0x2f5a1fcc47909da 0x2b0431a88e301e6 0x20fc284824704aa) (w 0x1b7441b82770af2 0x11c423c84ed0362 0x155c39980190312 0x17a41fc84b48bd3)) (q (w 0x1ccc00c818908e2 0x317c39c85550aae 0x5f211ec8af047a 0x62468943f98312) (w 0x8f611e888c8bd3 0x20dc13b852d01e9 0x1ccc35381b10dba 0x14b600c841d0aae))) (q (q (w 0x2c6c4558ca31a4d 0x76c36e88370c6a 0x2dfc123825904be 0x1bd439c8c5f0a5a) (w 0x25c462487370e6a 0x155c3998425172a 0x6411e84270312 0x14b424188a88a5b)) (q (w 0x6411e84270312 0x1e7211ec5570e66 0x1e92296c4af0896 0x8f4124479d841e) (w 0x92607983bc847b 0x2e5445b848313e5 0x127434448a99a66 0x132c0eb83b2915f))))) (q (q (q (q (w 0x1384458cca9122e 0x132a4cec25d039a 0x75c0e681150766 0x8f42708cbc83af) (w 0x6413085570e66 0x10840ed84c88767 0x127439884a10e5e 0x96400c49f3847a)) (q (w 0x143423083aa9413 0xe5453e872a94af 0x82c27e861106ce 0xecc39c86a7106e) (w 0xeb439443b38dba 0x8f426583bb0602 0x6458d80d30582 0x9d4429857701e2))) (q (q (w 0x1ccc0be84ad03b6 0x282436e82470aae 0x16c68a87310312 0x2ee2394c01913e6) (w 0x8f439488378842 0x1ca60f48d150e62 0x108a4f9c1890aa9 0x1332504c23f0312)) (q (w 0x3194250872f0842 0x6411e819d039a 0x27cc11f4a698e52 0x1ca4534805b039a) (w 0x1552394c019047a 0x8f4266823d0842 0x6fc07a49f38032 0x73439486a71772)))) (q (q (q (w 0xecc11e8d150e62 0x91c13a857d0b76 0x97c31a81e90dba 0x1ccc0d881e10032) (w 0x17a411f40f58aae 0x8f40e689f301ea 0x1cc445780198032 0x1cbc210869481eb)) (q (w 0x3d400c8729047a 0x6600c86890942 0x1ca42ab84b50e65 0xc2462e40198032) (w 0x1ad435486a50d62 0x8f63e386de81eb 0x236a1d9c49b0d61 0x127c35745578496))) (q (q (w 0x1a2669481ae8bd3 0x1ec2353c2fd1089 0x5cc6b247298842 0x22be5b487d08f8f) (w 0x1f1c46dc1c50409 0x17446f08dde8f8f 0x17463e380b50172 0xfa4f9cac30cbd)) (q (w 0x31344f94a698372 0x29a43e382070e12 0x85437387c703f6 0x9640bd86e683f7) (w 0x914069865f048e 0x7143e3808b0ba2 0x6bc01e83a282f7 0x8fc121824583fa)))))) (q (q (q (q (q (w 0x5ee3e3870902f6 0x7ec121c1c503fd 0x7ec0b987d083f7 0x18f20bdc17b0312) (w 0x1aea0fdc76f079a 0x18f21d1c6d3041a 0x8f436245d181b2 0x1f1e12c8586847b)) (q (w 0x1f463a180e30d9d 0x27ce103827d0f11 0x20a427984b9069d 0x12a455385450f32) (w 0xff2254c371011e 0x20246d24a8999c6 0x123255bc1bd19a2 0x20946524ac3842a))) (q (q (w 0x2bf604a8ad186a2 0x1f62569cad308fd 0x230a40fcca5103e 0x83430e8777152a) (w 0x2c0638582070416 0x2ca607488b71331 0x145a5a7c20b16e1 0x2bc69a4b7192e2)) (q (w 0x315e10589f0989f 0x281262ec20d0d51 0x20bc5234a0584c6 0x31560508c5498bf) (w 0x49256fcadf069d 0x2c1c36e4ca38946 0x2f743a74b078dd2 0x2e3c1b1844897bb)))) (q (q (q (w 0x1b9c6c98274997b 0xe2e1c584e4999b 0x336a272cbfd0cb1 0x25f25fec05b11ba) (w 0x2374445416182c2 0x8044268c19102a 0x2b0c12c81c513da 0x101c029488b842a)) (q (w 0x131c1d7886a80a7 0x99c4e144c7928e 0x1e8c3a148dd842a 0xb641948592928f) (w 0x25a46f6894b0932 0x80464f808b0e5e 0xbc34380770376 0x1fec32a872d0c6a))) (q (q (w 0xedc4764329842a 0x190224cc21518d2 0x164e0dd81c90f02 0x188c330824f1441) (w 0x164c100808b0252 0x16dc18485490a56 0xdb420989770b7e 0xca666182150652)) (q (w 0x1de4343c1c91af9 0x25dc4a583090116 0x366433286450e72 0x126400d8cc30652) (w 0x2f1c1bf87bd127a 0x346a194c21511ba 0x1de439381c9159e 0x314c3328309186a))))) (q (q (q (q (w 0x1cb61a483a518a2 0x1914623892f0cc9 0x16fc2a482150e5a 0x38c177472d8826) (w 0x102c3328727125f 0x18844b3872d0e72 0x2d341db8d648e5b 0x8543c7808b0402)) (q (w 0x1ce620985bf0a92 0x211c43a83b7193d 0xca41f08739042a 0x30a423d873487c3) (w 0x93c2db83010fe6 0x24ec31a841312ee 0xf842058c4710d2 0xca410a83a5178e))) (q (q (w 0x4d46cb8d6487c3 0x164a434c201193e 0x311c43481bb1a8a 0x11ec330493b842a) (w 0x25dc61485910602 0x16fc2958cc30c46 0x16dc41f85b501e2 0x215408845918826)) (q (w 0x17fc49d859104ca 0x1ce42df85b50a56 0x1cb41f0836d0826 0x23745e382150652) (w 0xbfc432411180b6 0xf14450826504fa 0x237410a83a50222 0x21543e5411180b6)))) (q (q (q (w 0x16c088821504ca 0x22c51443299116 0x85444581c90402 0x11344f1842c87c3) (w 0x95c360817f05ba 0xc1c3d284ef0a0e 0xf8436884d10fe6 0x18ac51e80d90756)) (q (w 0x19a435e83a50652 0x16d407885bf0a92 0x16e43cc85b7107e 0x44436a83c50826) (w 0x222c02d88dd178e 0x24c0bf81628653 0x95c4bb84bb00b2 0xc24571892909de))) (q (q (w 0x17fc41784d10fe6 0x104c2dc87990b6a 0x7244344059878a 0x182401780590da2) (w 0x6c62586c30c56 0x192c2058c47186a 0x1afc5e382150652 0x16c46e81110daa)) (q (w 0x12646d7401b9116 0x16c088801b0b2e 0x51c141401b9116 0x60c16085e0805f) (w 0x35ba02cc47108de 0x85437e81b117d6 0x6844574111968e 0x724619842511ba))))))) (q (q (q (q (q (q (w 0x8045a683b703b6 0x58e10a81110406 0x4420bfc1b11ac9 0x37b212bc1b111da) (w 0x34e2194c309078a 0x1cbc1eb8783127e 0x1b2c3b3863b1b66 0x4a21f0c1111116)) (q (w 0x29f4319442d96f6 0x227c21687830b6a 0x22346bc836d093e 0x6744458bc70036) (w 0x91c13283e10222 0x4d40bf8c0d04fa 0xf8610a81630116 0xf844f780c502a9))) (q (q (w 0x7a41328163026a 0x31610a817f04fa 0x1d243a28bd10fe5 0x11ec4f78bc70036) (w 0xd841ad80b314f6 0x7a40628349080e 0x303413e824704ca 0x854088819d02fe)) (q (w 0x95c5f5401b82c6 0x85400d8173110a 0x9fc13d817e8037 0x6e10a801b0506) (w 0x6c0b040c597fa 0x86421f842e8037 0x58666287088223 0xdbc0b1c09506a1)))) (q (q (q (w 0x95e49084fe82ff 0x151a13dc4830d9d 0x191c10181bb0116 0x34ec13f43e1843a) (w 0x12e41a5442d842a 0x216441f82311bd6 0x1f4c07185430ada 0x2884391434b878a)) (q (w 0x183c5f88a3b0a86 0x54c12383cd0e4a 0x7a4393863313ea 0x136c4988c3303b6) (w 0x100c38a8215181a 0x1b04200871701c6 0x150a217c4050ca6 0x10bc062444d9ace))) (q (q (w 0x318c20b89e8885f 0x164c5104499818a 0x208c12783cd0e46 0x15b442c84990e4e) (w 0x294c24e85430e3e 0x6c402d84db0c66 0x1b0438b80e3085e 0x101420084030ca6)) (q (w 0x49400d442f818a 0x7144d8442f885e 0x87424644db843a 0x80460c855a891b) (w 0x1bc40e2821504b2 0x28842bc442f885e 0x164601089f88ab7 0x4c2ba8293129d))))) (q (q (q (q (w 0x29da2f0cc190b27 0xd0c2f0464782ea 0x100464f80028687 0x1b0e05789228bc3) (w 0x131a396c0f71b7d 0x85c49e44c780a6 0xcce00783328e73 0x38023f9c1671525)) (q (w 0xa4c19d4869853e 0x91611d82448677 0x17a2cfc0910b3d 0x33146e1405f8516) (w 0x22be52a834e9117 0x1e92458c25d1161 0x3f46ef48dd86da 0x24ee0ab80d09247))) (q (q (w 0x2a7a47cc8f90c91 0x10dc157493d9002 0x25a62678916886f 0x3124bec0db0c71) (w 0x6c406a49b18802 0xbcc1a849c3885e 0x17dc505808b105e 0x76c286864b0402)) (q (w 0x854619824704b2 0x12cc23c83cd085e 0x195c24c86651386 0xdc40a886231362) (w 0x180c33184030caa 0x21dc062814b02a6 0x2a3c21780c50296 0x21de062814b085e)))) (q (q (q (w 0x100c0a885950c69 0x11ec42a459593d6 0x327c57d8b091aca 0x8540e4820103fe) (w 0x16c201814b02a6 0x18d6062842f0946 0x1d9430b8c6f0ec5 0x22343b3863b0e7e)) (q (w 0x18fc2a386ce8ec7 0x2154432808b0376 0x34ec2af8b4d193e 0x1d8c0b982151586) (w 0x5440a989b10c6a 0x125424f840310ee 0x31421784a300b6 0x1d8e24c87328c6b))) (q (q (w 0x10bc17d84990ee5 0xbec21747658c6a 0x1ccc2cf877090cb 0x12643a1861b0c7e) (w 0x21dc0a881531362 0x1d9406284030c6a 0x25843cf459f90ca 0x1e6415387611066)) (q (w 0x151443683790602 0x16541b88091149a 0x54c3a18d950c36 0x167c3b1849902a2) (w 0x26c4217876510ca 0x18d4062840310ee 0x12661338afe86f3 0x854133885501a9)))))) (q (q (q (q (q (w 0x10bc1bc8de9085e 0x128c6cb42158c6a 0x10ba1bcc42f042a 0x5cc21645958946) (w 0x10b62ca805b1aca 0x35210ac379042a 0x197c1f0837982e6 0x10bc31f86cf0eea)) (q (w 0x10b40a8814b042a 0xf8621782fb1aca 0x8741f083790485 0x136a1bcc42f042a) (w 0xde41f08215091a 0x318c27389f486f3 0x6c1bc8215043a 0x2b3450e82828037))) (q (q (w 0xde600d8215043a 0x27d200dc9c30035 0x1a44062837903d2 0x6e10a821d0036) (w 0x31631f8bab0c71 0x32ba10ac3f50e8d 0x100c633421d8f16 0x126c2e843798816)) (q (w 0xbba1f0cdf905de 0x24145b443f581b2 0x4c0c588570bea 0xc4c2648a630f3e) (w 0x20cc210831d06be 0x374a216c4df00a6 0x10be5f781cd125e 0x34c0718b1b1ba5)))) (q (q (q (w 0xf1421782ef091b 0x1cfc3a588f70ece 0x100c203842d1aca 0x127c2058bef00a6) (w 0x2fba217c4a300b6 0x14c4f444db85de 0x136c0ef848c8b2b 0x1d2c2ca8767078a)) (q (w 0x100c2038d650e7e 0x16c24f840b17de 0x2da2246c42f0946 0x1e7c0c588570bea) (w 0x33b418e835f0026 0x298c27184e11302 0x10bc24684db8842 0xfd2217c4a300b6))) (q (q (w 0x145c135863d078e 0x452246c49b09c2 0x34c07186cd04be 0x126c6fc82ef07c2) (w 0x37e4708848d100a 0x100c203849b085e 0xf862058bef00a6 0xc0421f8cb915e9)) (q (w 0x96423d8bb90d82 0x2cca217c1b1048e 0xc3c103848d91de 0x340c217876904fa) (w 0x6c425a844b08a2 0x33ac02d8da91aba 0x22da217c14d078a 0x6a401f8193131e))))) (q (q (q (q (w 0x132c2648301087e 0x296a271c1e503b2 0x132a2cac0d301b2 0x15141808799125a) (w 0x7342ca812b13ce 0xf84203871717de 0x1144681844b0816 0x1f622cfcda91aba)) (q (w 0x2c5c2cf86c11bf6 0x12d422884e30abe 0x10bc36d814d078a 0x33ac02d8d5d1b52) (w 0x101c38b84030e32 0x138e1f0840b17de 0x33822adc55b04e9 0x9dc2968577099e))) (q (q (w 0x11442568d03162e 0x68405b8a631926 0xacc11f884d118a 0x7342ca855b048e) (w 0x1b6c2718d1d0d82 0x2fbc0a683c5085e 0x36a438c84070e2e 0x3574675805b0de2)) (q (w 0x10be205840307c2 0xf1c04c8b171171 0x1b0436d8849193e 0x99c0f083550c66) (w 0x132c123826b04c2 0x10bc27089050a2e 0x1c64203871700a6 0x16c1f08da90806)))) (q (q (q (w 0x27a4393409999d6 0x10be3e9871686ab 0x141c18084cf1c05 0x150c42c883f1bd6) (w 0x6c42598479085e 0x1c5c1e28d1d0db6 0x26436083550e32 0x100c0298bef07c2)) (q (w 0x1b6a1aac4070816 0xf1412382590ab6 0x7342ca8727047e 0x102c5f7805313d2) (w 0x100c1f087190e2e 0x2641aa8189080e 0x10be2478b6486ab 0xd546b284db0859))) (q (q (w 0x17ec35243558132 0x25e43d28361041e 0x13740ef8725061e 0x1084001860f099e) (w 0x27a439383c5158e 0x2641aa805b10de 0x1c64203871700a6 0x3112029c40307c2)) (q (w 0xc4c0e6879f0bea 0x14c41984c906be 0x108443783e10de2 0x2641aa805b158e) (w 0x188445f86b880a7 0x48204cc7550ef6 0x4060838101006e 0x41e30482110da5)))))))) (q (q (q (q (q (q (w 0xe9a1aac5290fb5 0x38c360436181e2 0x369a1f0c6530e2e 0x23e4331442d995e) (w 0xe8e1d1869c89b7 0x1acc373820d0ee5 0x12cc234817c89c7 0x1656294842c8ab7)) (q (w 0x1b522cfc0d314c1 0x174643d862b04aa 0x46a2fdc4e11669 0x226438b41018202) (w 0x1a461268b228c6b 0x8d22e3c5850b8d 0xc240de83ad100e 0x7dc41283528ec3))) (q (q (w 0x13040dd88388ec7 0x1d9625b841d084a 0x85c39c87bd0025 0x1f6e63c87788f17) (w 0x6219ec33d1605 0x25fa402c9350036 0x275432f480789ba 0x198a412c4e30d66)) (q (w 0xb82419c6030422 0x1982170c6230496 0x330c456486597de 0x6460de819090ef) (w 0x289243dc3091815 0x87443a489992a6 0x91c13084051ba6 0x6c46e884e10a2a)))) (q (q (q (w 0x120c6f2842518d6 0xfcc5638da900b6 0x8766b283df07de 0x1db2456c2670b0d) (w 0x22e637286b111d6 0x23163548bf70cad 0x3642475c24b0c79 0x10b4096808b1b1a)) (q (w 0x100c202865707e6 0x1f407f442d8802 0x91c477c0d103ba 0x9dc13a86c5040e) (w 0x195c31b86df1a56 0x105c21687830aee 0x100420283f3082a 0x60c44e8474885b))) (q (q (w 0x8cc0dd82c10cc2 0xeac18083091bae 0x2c1406d824b05c2 0xefc311864b0c9a) (w 0x18fa160c0f10ad6 0x18cc40c84950cce 0xb861f984010c62 0xb8444ec49b0c79)) (q (w 0xb861f98d9d0c66 0x18aa07fcc1901fd 0x34c06c8cc3116e 0x2f646f281b691ef) (w 0x34ac2d586bf0e0e 0xa5414886d90de2 0x23bc5bb45ab81b2 0x9d410382470496))))) (q (q (q (q (w 0x27ac3c1857704ee 0x10b41f98415082e 0x246c0928401080a 0x143c10e48f9824a) (w 0x1b6c41086670a1f 0x20641f983bf0802 0x7ac604891e8ccf 0x91c12580d111de)) (q (w 0x15dc13b8275040e 0x23e433389eb0f06 0xfbc1df84010b56 0x10142168415082e) (w 0xb1c31e43ef87e6 0x7ac045862b1812 0x91c06880cf11de 0xb1e13b8275040e))) (q (q (w 0x1e0c096808b1bc5 0x2f6a2d5c415082e 0x18b42d58577058e 0xefc20083ef0c66) (w 0x10142168415082e 0xb0459542c787e6 0xfbe32686230c96 0x16ae06881e711dd)) (q (w 0x378c0f081d901fd 0xb1c32a83ef0b56 0xfcc2008403080a 0xb1e2168415082e) (w 0x6ec0fc88a30c91 0x19346f1808b01fe 0x2a3a0fcc5ab040e 0x194c0fc85110966)))) (q (q (q (w 0x9cc03a87fc83f3 0x92c2bb85390216 0x7e432582c101b6 0x100c32a86230c9a) (w 0x105420b83bf0802 0xb1c1f98405085a 0x2fa42af80be80eb 0x145410e8d8700b6)) (q (w 0x33c0f381eb00fa 0x101420a841701a2 0x246a05fc403058e 0x221c36c86db0cce) (w 0x81c0f180c90116 0x10b420a8417017e 0x15dc4ab407580ea 0x193432582c1017f))) (q (q (w 0x330c31540d18c46 0xb8405f410b81b2 0x32b408586c4817f 0x1d6456807483f3) (w 0xc043258a391609 0x6c00c84cb1162 0x192c4ee859c8583 0x1984184887715c6)) (q (w 0x79433183710582 0x9fc103822303b2 0x188c301864904ce 0x147c00c83bf0cae) (w 0x4bc1d442c18036 0x6c28f83bf025f 0xfcc20b80750582 0xb1e20284030802)))))) (q (q (q (q (q (w 0x265442c82ab0585 0x18744da83710a86 0x1c8c3ac86790d6a 0x641df82c70612) (w 0x105c03a82c10036 0x1004202840307e6 0x1ddc0ae85a68557 0x6c00c83bf0556)) (q (w 0x99c13f88f70446 0x100c20080750582 0x57620283f3082e 0x5742658301058d) (w 0xfcc03a82c111ee 0x7940ec84050802 0x100c20b826704fe 0xc044dc8a2882bb))) (q (q (w 0x6c00c84cb1162 0x90406984a88557 0xaac3a288c50d8a 0x18dc35487470c26) (w 0x88c0ec81e502ba 0x64133827f040e 0x1d4160801b0a3e 0x100c20083f3082e)) (q (w 0x21f413a415d880a 0x15dc1d483090dd2 0x28a42a1878310b2 0xefc20188050216) (w 0x10041f9840502ba 0x125429388248217 0x8fc09481bb0a8a 0x2b040c480d31af6)))) (q (q (q (w 0x105409284a300b6 0x147c00c826102ba 0xaae201840500ea 0x30243da84e11309) (w 0xb0622f84010906 0xb0420282ab108d 0xcc411f42ab84c2 0x98416082ab038a)) (q (w 0xb0644e86328557 0x34fc184812f01b2 0x6428f8df910f2 0x319441c821c8587) (w 0x100c16181c501fe 0x1d420283bf0802 0x3fe155826107e6 0x98407f84e103ad))) (q (q (w 0x20e425f40ff8806 0x1ac03281ed0452 0x21ac21184cb0646 0x1e14707421d89c2) (w 0x147c5f78d411452 0x27c489821d0392 0xfcc03a840502ba 0xfac200840301fe)) (q (w 0x14444868d5c813f 0x100c4358423013e 0x137c40c83eb0802 0x34432b409f89c2) (w 0x137c287809e81a3 0x2fdc362409f89c2 0x42c31b87450d52 0x2bdc28f820701a2))))) (q (q (q (w 0x57420a84011122 0x20141f98075080a 0x87604f840301fe 0x1d143a384a90d51) (w 0x3440fc810b0c26 0x574200851f1996 0x20141f98075080a 0x87404f840301fe)) (q (w 0x28a43c2823c8453 0xfcc0ae84010216 0x180211ec09f01fe 0x331c309860b017e) (w 0x574200823d0122 0x20141f98075080a 0x2fe04f840301fe 0xea412585af0f6d))) (q (q (w 0x184c30586010612 0x20140458091198e 0x85436f423d83f2 0x101405f823d0216) (w 0x1d41f983bf0806 0x100404f80ff02ba 0x342085c229043a 0x180c32686630422)) (q (w 0x1ddc6e086e881a3 0x87406880bf0216 0x57407f8805013e 0x100c20283f300ea) (w 0x2b8432140758802 0x25343c18577020e 0x27e10881f9100a 0x2fe4028bf91299))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,15033811097),(2,163425616602532670644250820614),(12,14362787926),(13,1581239),(17,12987642871351694524513),(21,100611824025647),(23,869295894964723865),(24,14362001455),(29,131956025942106),(31,96768768655499),(34,8966176092743968186543),(41,1990871),(42,2028471240184499819158772492877830),(44,71335294344860006166781981),(45,1425454),(46,828762948562706567),(47,247616118444883903609112182790),(52,7896012694752607789190),(56,116010826260627),(58,16980386013),(59,4612122900030191558685),(63,64382089098023535004270739),(66,75263491412736369298186390),(75,1139543212648046767),(76,931007081019835655304376189044),(79,337596333789352311347601815013412049248281),(88,1135043461780512846),(91,64986920965243517535568010),(93,64986847178252377344000064),(95,529894554263097296918082175001),(98,131956428996636),(101,1121528814138876109),(106,1425487),(110,123615100291544634567647238),(118,986394981559394438),(119,842259452384034894),(120,3383643),(122,856727655831627946571497652250),(124,986391685037965471),(128,4462669911486872350414054800654482),(129,3383607),(130,981886983818403975),(131,9150422813657874776121),(135,1425511),(136,9187573050425635954855),(138,133603280773274),(139,117657945514073),(146,16107970638),(151,3394610782210705539094),(162,1135039612953878729),(164,6862913962381402562618),(166,16913350780),(173,72846045570359781772984472),(175,10994736874783114616842),(176,136904701403248),(177,12617969311017995788313),(178,117570471175457090184601610),(179,15571148995),(183,14352026281799475060742),(189,1080966727188471920),(190,1035927981665935530),(191,12618009843414642122777),(194,1621357445551800360),(198,1058448728715944075),(200,37783396492986988307603485),(203,19109802617489906538005272892369387551),(205,626472924513693461712236642456),(207,1558366973212639258),(223,16712007869),(224,13429734148749316948012),(225,1378164162030886930),(234,1094498968963309715),(235,9003105604190109925563),(252,8043618172539943247899),(253,9298212941231439978587),(269,226514227175512),(283,75264635291046463315312792),(289,102816686727334),(290,58639802157850232190361751),(292,8117553796212875288733),(296,1544764912113598486),(297,65588468902130333422116890),(299,9187523507529656582328),(311,2398346976348290105366),(317,9335119983613819355194),(322,80273610948675),(331,1805998431794724930),(333,8523359628592747429987),(343,1468229558850871302),(345,1134992873239355453),(347,117661167575174),(348,28789956634),(352,15704752156),(354,2066283055127776673814),(358,819718359335002163),(361,119860459298954),(362,14630469679),(365,16309420259),(369,1058467422225785007),(370,129207784546474),(371,136904835448911),(372,309521584070553912365539541018),(373,6936696433977169445002),(375,414381198799003674),(389,16107372568),(390,136905507012801),(391,1116976276981882958),(392,12470512453668838203410),(397,1094498968963571890),(400,1089990970954121427),(401,981902380739747986),(402,6789226075717821235231),(403,571983612963129057768741756954),(404,309519770017737215012013072406),(405,8929043853335708835897),(407,138554572243023),(409,96768768565387),(413,9187564034978970435768),(414,8892375600152152965314),(415,133605831155925),(417,8965964399369407094918),(421,37783175050993310567456799),(426,235848935399449),(427,119861331779735),(430,14564253847),(432,1860037229746470986),(437,14564114486),(443,297135835857889432578000699416),(444,1761310),(445,1121515618656944322),(446,977399330331181209),(447,12953297049),(448,1022419930287661190),(451,1040432131049119914),(453,1139547610023633080),(454,856757873700763987041237721114),(457,27506309415048039130251290),(462,1117015867454570648),(463,133603280773290),(464,7626493056676983223126425174900802),(465,9150449853955188408377),(473,128655074910262),(474,121509659238538),(475,132504104624303),(484,14698332214),(490,824254950485975175),(492,106114550341785),(493,64684246675877799494352927),(494,19109721485375914416294164928947306530),(496,981886983951990811),(497,995415927595483293),(498,1966304),(499,1139547611097555175),(506,414381198799003677),(508,8671005645374336925871),(510,10551947467966604615705),(511,1094477526070509718),(527,194620672491619),(529,15705358563),(530,16242229475),(531,16242262243),(533,206716307021912),(535,9298240006267967586508),(539,12027750056905220087814),(550,10588994107642506338333),(551,131957099724879),(557,74961998034774437586477204),(561,1139547611231649980),(563,7969961801733878522003),(573,16309174461),(574,37783101318056363369496610),(575,1139547611097399374),(576,1058442130840871051),(581,11843327642267988451354),(582,37783396443450693089165368),(588,139104530170049),(594,14352071350785258668078),(607,1917102),(609,9187573052623585460403),(610,806192165813674015),(611,134156727894237),(614,133605831131323),(618,1675405039932162132),(619,247615514018881117781284241414),(621,9150449851754554531870),(623,16376553667),(625,9150666030035837517881),(626,9298167939323516395550),(635,1139543207480066078),(642,846779546028187787),(649,9335174030110165246157),(653,14351864145614343323654),(654,106115422740633),(655,963870386419859479),(656,1085496717511073962),(657,562985691508981786),(658,601704753445912548736354107530),(659,3449143),(660,3514655),(661,3547451),(662,8892393559568301957176),(666,3449113),(667,3547417),(669,3416349),(670,132504104607790),(671,3547421),(672,1013428673951506525),(675,4611951758295274070038),(676,3547423),(677,9187460452737296728210),(678,1769969634775760962),(679,14905473672996545216558),(680,846779546028261515),(681,1058442681200525451),(682,15705227350),(683,292766414190911514),(684,3350827),(685,72846451637448772345528495),(686,3186995),(687,1040432681274704047),(688,2892087),(690,252231819058208790),(692,3547447),(693,3383611),(694,3416379),(697,14020088512500852293692),(698,124804368777350),(703,3547457),(704,3187043),(705,16242139250),(706,3187015),(707,123708011675801),(708,1824012830304206914),(709,75264672184532411711291544),(710,80273610948643),(712,1094477526070321287),(713,8965959893568273334406),(714,1932164099392897055),(715,9150422813660022513722),(717,23018872888),(719,1558361479949549659),(720,3514711),(722,83017490464799),(724,3579082731499056414794),(727,3514715),(729,711649014735487006),(733,3514721),(734,1035908187906162790),(736,1089951383434608754),(738,990912328639266843),(739,2957639),(741,562999985562935327),(742,19194372127),(744,1135009371148263485),(745,702641815480746012),(746,1116972981198831736),(747,74962367014719950362878150),(748,3416435),(749,3449203),(752,8523382151539559121049),(754,1053922586415644778),(756,126456051654710),(757,207262304403512),(758,122408203798455938494070850),(761,139104396075193),(762,72846525446946367144100034),(764,4612208489316584456252),(765,139104530170013),(767,3383667),(787,139104395952333),(794,1135026959375114318),(803,1040455772226838663),(821,76473450479681262095704120),(823,139102986404025),(834,139104932995265),(835,133602944950422),(836,52896629566752368890437658),(839,1094477526137757862),(840,563009333223759931),(841,1589839395187032124),(842,1044962122311057582),(844,1139544862318362829),(845,1135009921911193679),(851,1747451637511389250),(865,824242854582894622),(895,1585403418477600860),(916,8966176092743498285194),(918,842260551895662620),(924,12282175635),(934,128657893621839),(944,284753715308100463677694885914),(945,26297162157928486757777430),(946,111834013960417611940257874),(948,1085473625686270105),(958,136355549806712),(959,10604404879),(960,11585118278274758623261),(961,3383583),(962,2629919),(963,1445685719036280857),(964,9150593972441799458873),(965,873798944769122442),(966,238050106138649),(967,1288079525166702614),(968,86447346669393529881427990),(969,29058670648),(970,37783175050993312446734358),(971,1072112597870639041122626953241),(972,3449209),(973,544997683224911928),(974,36574286124867380446683161),(975,1094503917638443206),(976,4464580488581227995158),(977,34760196396652087829258262),(978,4464634536726975152184),(979,2892063),(980,23689682966),(981,4464580488031405129753),(982,111829881506892948957519927),(983,28186255416),(984,1058470171877130378),(985,1042415336882693115867868577814),(987,129361814882671981649944602),(988,309521584070549424160954171448),(989,1058448728514674830),(990,828762948495417479),(991,9187573047676253159636),(992,8855419025868775497821),(993,10551947485560669921311),(994,8855301932278463569979),(995,123708011667609),(996,8670739917045080899614),(997,131953878376506),(998,131956429242426),(999,127004733890631),(1000,8855419042361449373723),(1001,157236270161951),(1002,8965991420966902775942),(1003,11437526296992653131814),(1004,1441220604597854264),(1005,9298249004116675018845),(1006,2629947),(1007,1445688469694595114),(1008,4611978784842518511658),(1009,28185976854),(1010,139104396075240),(1011,1044962122311065775),(1012,1121523864993988761),(1013,1139547611231568050),(1014,1139543212648317130),(1015,35738154688534),(1016,15435874401),(1017,1044962122311344342),(1018,1121530463808848073),(1019,1139513522008596634),(1020,9150422813659485626426),(1021,963850593868234838),(1023,13688047119174080364604),(1024,2892097),(1025,4612231017210392879163),(1026,14362820694),(1027,136905507037410),(1028,2580767),(1029,981904030141407387),(1030,981864992377716826),(1031,37783211917454912755327005),(1032,1134987379708313724),(1033,864771402066083904),(1034,1008886590141939808),(1035,837749804301860922),(1037,36574286156372784414244886),(1038,4464634531777360658488),(1039,37783174906860530037088278),(1041,856730677555863145197710762062),(1043,1008927827197239452),(1044,3449175),(1045,1292580927314640918),(1046,3579060201952221806617),(1047,3383639),(1048,3088727),(1049,9150296712868308394014),(1050,819735405792378934),(1051,133606435250365),(1052,1040432131183337622),(1053,9150593984536427307062),(1054,2892119),(1055,3416445),(1056,11678245017),(1057,3247018808625449877526),(1058,1747451636638908482),(1059,16107421726),(1060,1139547611231617208),(1061,136905506881689),(1062,103366643826827),(1063,436899747295928380),(1064,1058448728581857446),(1065,1062978718233223343),(1066,1085473625686343855),(1067,1094504467595583658),(1068,3416411),(1069,2842967),(1070,1094503917571162290),(1071,9335110967619747274927),(1072,9298280537558256320614),(1073,238046348001302),(1074,10604134430),(1075,716158662683549838),(1076,1117025214175879373),(1077,9003105606939157643476),(1078,396364600662286361),(1079,1966127),(1080,1044962120432017583),(1081,1040432130981970062),(1082,15436333086),(1084,15704768542),(1085,36574286205931623916429337),(1086,8929061886975671803965),(1087,1062978719844114637),(1088,9298212941231439749181),(1089,12886327360),(1090,15503745190),(1091,35737886253078),(1092,136904835317790),(1093,9187564043226314383574),(1094,15436791894),(1095,80273610948686),(1097,842269899086880907),(1098,16108044391),(1099,869298093987963033),(1100,12802450262551355957273),(1101,132505715417264),(1102,128653330079772),(1103,6040436766),(1104,1135030266030686301),(1106,287236849089221411937397956634),(1107,3039553),(1108,1139543209426755758),(1109,4612208486566060326968),(1110,139103321989273),(1111,5131994359914411246737367526473750),(1112,76473561196225635710099634),(1113,37783396492987539606962226),(1114,8486186877131357364311),(1115,12550873242),(1116,11807033228537447759978),(1117,29058392086),(1118,8966176086144348250251),(1119,13872496542762679066649),(1120,9298275992726473170974),(1121,1121528813870317752),(1123,27649384508),(1124,226507784462365),(1125,9150639008432972570679),(1126,132506721984687),(1127,13651153631026661179442),(1128,21139824700),(1129,175930249584699),(1130,4612231017210325770269),(1131,8633913992245169733770),(1132,1116998270905163831),(1133,102816619479190),(1134,4464634536726975143992),(1135,12214255663),(1136,3121467),(1137,129207784136843),(1138,74961665682618988334882871),(1139,139104932856001),(1140,129207784038539),(1141,8633778846316418801723),(1142,1966177),(1144,1139543212648317098),(1145,1058448728581857422),(1146,139102985822269),(1149,1116999922856960055),(1150,2066283061724846440470),(1151,2066283061724846440473),(1152,4464359791307088150553),(1153,7121240445803802927134),(1154,16980345011),(1155,9298194897145512566875),(1156,16980476124),(1157,11585073225236054728730),(1158,132506990731465),(1159,4243165518152600313935),(1160,1441257444075831320),(1162,15533243974338782887992),(1163,1139544860908855483),(1164,7896026205546523066418),(1166,7084252354570109820987),(1168,1121520016837673154),(1169,986391134678147211),(1170,16712007896),(1171,13872496542762007986201),(1172,113643639274792352479641625),(1173,7158178969948368552070),(1175,414381198799233055),(1176,12953452704),(1177,131954348769440),(1179,981871590655615111),(1180,15436529718),(1181,554662426678488026638034608276),(1182,1445722007349723223),(1183,86749614864629408065093692),(1184,1094477526070411414),(1185,136905506881719),(1186,1558296054712647759),(1187,4868318081494279149040043335278614),(1188,29319808829440772280672285),(1189,3579078226246335963158),(1190,1288077324264357913),(1191,1094498968359362743),(1192,126454038126616),(1194,562985691508891670),(1195,1441187618846343197),(1196,1292566082363932698),(1197,139104932823256),(1198,1441220604597829661),(1199,873801142584434822),(1201,819742551074037814),(1202,136905372786864),(1203,9298275989428407902297),(1204,1139531664957333621),(1205,1013429226861772953),(1206,226507516026905),(1207,6494042135150621442182),(1208,16443203754),(1209,1288061931101593622),(1210,12765709902292852490266),(1211,3579082731499056414746),(1212,16309305554),(1213,136905506963639),(1214,8264843959346414444571),(1216,133606435250386),(1217,1544765462205054998),(1219,102815746965565),(1220,1396214294534086678),(1221,76473745663678469178458306),(1222,10552672617331841228831),(1224,23018594326),(1225,396364601467592726),(1226,3247018808627060531226),(1227,11677737006),(1228,1139516820946149533),(1229,4612208495364301086808),(1230,1139544310750388411),(1231,1544784703926820886),(1232,8966176093294126874824),(1233,75264524642054433703206971),(1234,100061598367774),(1235,4612122915974116999197),(1236,1121530462130856089),(1237,11621863147636018077725),(1238,136902151209120),(1239,6040502350),(1241,1044962122311319752),(1242,1288077325875011610),(1243,37481017459632091190362178),(1245,7416487435122425118868),(1246,1040455771018903687),(1247,8670987639222433071242),(1248,34759975017706603835285526),(1250,136905506963643),(1251,9150666051479267770566),(1252,7626953570371634206016490371997718),(1253,1121530463808970968),(1254,136905506832567),(1255,8523413684433464967302),(1256,12765561280205473407007),(1257,113652309244507547402813528),(1258,11437373169657520209951),(1259,9150404799260976144438),(1260,129758144512075),(1261,106114683740217),(1263,869297544366366874),(1264,968374537145409671),(1266,136905372827879),(1268,139104396075228),(1269,157236269932573),(1270,101167352135815),(1272,252231819058208793),(1273,74961665804228828026634297),(1274,1121530462734844065),(1275,12987642871347264888923),(1277,1292661194280861752),(1278,10551947485560401289245),(1279,133605831123122),(1280,391843957598208031),(1281,23689961528),(1282,1139513522008613021),(1283,139103993299149),(1284,8486524694388450672815),(1286,9187573055923462873301),(1287,1022417731398590602),(1288,100617059221639),(1289,1121528813870121134),(1290,262474119589653374185372729350),(1291,27716214810),(1292,35737886253082),(1293,8892393559566422908984),(1295,106115422748825),(1296,1032515441575152628765896966170),(1297,73449401725068868234485894),(1298,10551947485558790660121),(1299,157788039290905),(1300,10552519497145680912406),(1301,1094475876803010707),(1302,75264635322574957228515506),(1303,9298280541963685781725),(1304,9335137998014611202235),(1305,391848905467682847),(1306,1711498158918238300),(1307,37783212025546253091168285),(1310,12765709898993713274909),(1311,103366643630131),(1312,37783396492987538466078749),(1313,1139544860908806301),(1314,139104597278905),(1315,12618009843415447429145),(1316,7158129430352400441490),(1317,55617339620467223978008607),(1318,544983389170819097),(1319,1292596872448065618),(1320,12618117929806504124441),(1321,157234122448925),(1322,103674724075314193145274424),(1323,940939006552453628518105317402),(1324,1139532215182966941),(1326,1085494518957662409),(1327,12282282134),(1329,1040455773166362759),(1330,1094504467595583690),(1331,15704997946),(1332,1080969475430596747),(1333,139104530219186),(1334,1085496717980950733),(1335,1425515),(1336,127005875159175),(1337,85767947010076),(1338,4464548965583463874585),(1339,127008761258150),(1340,157236001693727),(1342,1585335794821431325),(1343,133055940280399),(1344,1116998272918601785),(1345,12550750362),(1346,1139543212648243401),(1347,1094477526070108243),(1348,37782289539703984942719001),(1349,127005875232903),(1350,188022327369750),(1352,21476352065),(1354,1121515617918664857),(1355,136905372786904),(1356,136905372664009),(1357,132506923630797),(1358,75264524660127114718798018),(1359,1585333595798208599),(1360,139104597278907),(1361,139104932823227),(1362,16107618358),(1363,1288059732078313497),(1364,995412626375909526),(1365,102816619405466),(1366,4612122918174683832379),(1367,4464548965585007419447),(1368,1094478076094898330),(1369,136355146301519),(1370,136905506832571),(1371,37783174879836731571675161),(1372,133057014022223),(1373,136903694672038),(1374,227052842377241),(1375,6510297118),(1376,1058449279075868826),(1378,7932973751190168879238),(1379,1884207),(1380,19194404895),(1381,93696068076206599713513494),(1383,1135040711994867791),(1384,284752808613717738307371589654),(1385,76473745654670719161221198),(1386,9150634522432981614804),(1387,869298093987979421),(1388,1094477525197996179),(1389,1666430276136091730),(1390,76171292834334579537576138),(1391,35063091916325800731099158),(1392,175926223003677),(1393,12618090910408166268950),(1394,12618090910408166268998),(1395,37783396492985339442855992),(1396,1121528813870047398),(1397,4243161012903637934102),(1398,4243161012903637934105),(1399,544971291120312342),(1400,544983388029968409),(1401,27808651550416138681237526),(1402,27808651527886044909617183),(1403,139104932790456),(1404,139104932823228),(1405,963857191877664907),(1406,284752808613717738307371589657),(1407,139104530170044),(1408,599235825318070393513273925687),(1410,12765561280206010277917),(1411,846824134927031085112714854422),(1412,116009685147786),(1413,12214607926),(1414,15033876534),(1415,15704965174),(1416,64684320575458384909893778),(1417,1049458024417689794),(1418,601707171482019217629267410998),(1419,1116992768381034553),(1420,1116992773347090489),(1421,1058448728716075162),(1422,995398333932773533),(1423,1094503917571096746),(1424,36574249060222102396944409),(1426,35738154688538),(1427,1013431425616593053),(1428,1139516821147476125),(1430,3579078226249758515226),(1431,981904030141407378),(1432,8486322025257252274310),(1433,1585335794821455960),(1435,75264524660127665011499202),(1436,103366643761299),(1437,309521584070549423609117614102),(1438,2213875024314985824278),(1439,10552654605134502756383),(1440,571996609764109550677930729494),(1441,873796744135131270),(1442,15033311328),(1443,16107962464),(1444,102816082509963),(1445,1121528813870129327),(1446,1040432681274695830),(1447,35737819144217),(1448,3394471157979148427290),(1449,76473561110659443088392348),(1450,111829918476942290041921591),(1451,11437499272096421175334),(1452,127008760782983),(1453,13872514559911175979064),(1454,1878064273109434418),(1455,7158165463547197513866),(1456,72846451650961772264308912),(1457,9187577560622870315190),(1458,1062978719844090060),(1459,103916398821404),(1460,1135039063265132714),(1461,16107651130),(1462,16107962480),(1463,131956429209654),(1464,1139531664621789354),(1465,1080983763846643742),(1466,12617969311018801094687),(1468,34760196396652087829258266),(1469,837756402579128347),(1470,12483043386),(1471,7158183480145401471146),(1472,824256600088977543),(1473,133605830893746),(1474,7084337941660231131200),(1475,873794545648812175),(1476,37783396492986989851140125),(1477,9298140900131283918875),(1478,15033958464),(1479,1040455773099180166),(1480,1094503917571063974),(1481,1094503917638443174),(1482,12550873258),(1483,139101174235289),(1484,995415378779332754),(1485,15033909306),(1486,8265123232005697019962),(1487,16242180210),(1488,1040455772025577647),(1489,9335043396579886342292),(1490,128653061382168),(1491,80273610948705),(1492,131951194357894),(1494,131951865110556),(1495,1008911881928704047),(1496,1008923976825790611),(1497,10552519480646496935958),(1498,101717107851414),(1499,8264979100320718872634),(1500,16309305533),(1501,9187564043226314096814),(1502,123159932780623),(1503,16913268860),(1504,34760196392146838867107869),(1505,14630527066),(1506,1135026963334570077),(1507,16643981409),(1508,1139544862251368636),(1509,76473561182700542774075563),(1510,9335133471323024908448),(1511,15033630744),(1513,123155503505432),(1514,6789122481387425939603),(1515,8670987648018593210506),(1516,1058470170803527855),(1517,131951864963100),(1518,8855446079355061403737),(1519,70125962426643834552836167),(1520,16107913306),(1521,1966239),(1522,123709286932626),(1523,1040455770549117063),(1526,136905372803119),(1527,16308748318),(1529,1053944579198673062),(1530,1139516821147680944),(1531,34759827313132582266462237),(1532,157784281145373),(1533,128106460790951),(1535,8634085150470546735193),(1536,136904768413846),(1537,15827824379233628250182),(1538,1292583674616979482),(1539,1117015867252736089),(1540,1139544862318485692),(1541,4464634531228745654297),(1543,8043744303020015943879),(1544,963853889651286094),(1545,8855446079355061280857),(1546,134702523932838),(1547,37783212025555599678210098),(1549,8929233021562488823895),(1550,1080947479962837016),(1551,1080987070233772121),(1552,34760233285634986286137366),(1553,8560298174177856389209),(1554,134705946517679),(1555,972878685320487065),(1557,8117486230121018007700),(1558,1139545409590984898),(1559,1008925627905581208),(1560,10469777436),(1562,101167351980179),(1563,1094475325906346131),(1564,12765664862997775466522),(1565,1117024664487215270),(1566,16107962481),(1567,6494042131852153766027),(1568,12802603403636021887036),(1569,1121530462734917785),(1570,1062978719843827886),(1572,1121530463808970936),(1574,873798943695364234),(1575,824242854582894678),(1577,3579078226249758760989),(1578,391858252256043039),(1579,292764215704543257),(1580,846818694760842776950768074774),(1581,846824135148410040490903928854),(1582,8043600137796039745593),(1583,15237447501882203758617),(1584,8892389110399600918592),(1586,1053945679448522926),(1587,15033679902),(1589,139104396075184),(1590,1094498966815842487),(1591,309521584070549423607439925273),(1592,16242311282),(1593,10552240255272455757852),(1594,9298249016208954138736),(1595,9150566931049000927325),(1597,9150404784419448447030),(1598,103367400738063698075312153),(1599,9150548930945954291766),(1600,8670843516337842946223),(1601,176477455179807),(1602,8523413693229625106566),(1603,1094477526137757831),(1604,102816686727318),(1605,842274297670328455),(1606,123155906158622),(1607,102816283967549),(1608,103367622207080622914215958),(1610,1134992874514653262),(1611,101167351849095),(1612,1292583126337929242),(1613,1085495065290563751),(1614,896264710197075993),(1615,1040432681274720431),(1616,828746454143238233),(1617,16107970607),(1618,11437499272096421175318),(1619,1121528813870309527),(1620,139100771729562),(1621,27506272499037494252396573),(1622,981870484633411611),(1624,460559638038467831074751201311),(1625,3039519),(1626,1139547611231748280),(1627,1121530462198112440),(1629,96768767647783),(1630,1040455769877831814),(1631,963853886832238615),(1632,8633913992795529527434),(1634,136905372786883),(1635,7896044219949998620695),(1636,963870386016215063),(1637,1116998272919207993),(1638,11807051246234491912304),(1641,139104530219195),(1642,1441187618913443865),(1643,986394433817034909),(1644,968380582781444234),(1645,15033172015),(1646,15033811040),(1647,134703195054263),(1650,128653061644312),(1651,126458870366255),(1652,9187564043226314358984),(1653,1916975),(1654,1990851),(1655,1099011913835569335),(1656,1121530462130888874),(1657,101709187899418),(1658,238050374803487),(1659,12765664863547799822362),(1660,157788307726395),(1661,15053106169082507141186),(1662,1058470171944280203),(1663,9150548933144977547322),(1664,1040432681274515591),(1665,16644915320),(1666,1058470169058599051),(1667,1040455773099180175),(1668,8043618171438351753274),(1669,1441218405574606903),(1670,1670868451063119914),(1675,103914587496598),(1676,1121530462734844057),(1677,8966135553199758000274),(1679,708177872841491411419981119575),(1680,11437274089915626496022),(1681,96722330575308749361905720),(1682,136905506881729),(1685,35738087579677),(1686,12765583798204147130397),(1687,8966176092743229816966),(1688,1013430876934217881),(1689,16980476089),(1691,8634040080387332194393),(1693,12685074598),(1694,238052656554043),(1695,16242262130),(1696,15705047104),(1697,136345952133207),(1699,16912449583),(1700,9187564044325288198234),(1701,9298276025712023183453),(1702,10552402388157576249399),(1703,1020159311048953521966351392824),(1704,8486484144393913065499),(1705,981870485908709403),(1706,55617339773603905295310879),(1707,544983388030165023),(1708,13651113095329869389874),(1709,238050106335263),(1710,1966314),(1711,129205167055002),(1712,1884334),(1713,8265105217604838694970),(1714,1966310),(1716,10671104090),(1717,12987642871347533324375),(1718,9187527987483609186358),(1719,15436873824),(1720,10200932376),(1721,139104932790425),(1722,76473745663672971553325268),(1723,9335169524304802873450),(1727,139102919286941),(1729,10552618560941367943223),(1730,16913318012),(1731,16980484143),(1732,15033688150),(1733,1062978719373934731),(1734,102816619372694),(1735,132504104591520),(1736,8043744286519219970071),(1738,8855419025868774957083),(1741,8634116660276856488111),(1742,227055258296349),(1743,128658297274458),(1744,8486484127351483146333),(1745,11584825526706189361181),(1748,1917158),(1749,86445059002895919177457742),(1750,9150666047630171045977),(1751,9150593984536695742522),(1752,981871590654828571),(1756,972878684850667667),(1758,34760196392146838866862102),(1762,9150427321111833264248),(1763,14630576218),(1764,15436824666),(1765,16242229362),(1767,4464521929141889785881),(1768,15436611648),(1769,15436562490),(1770,15436316700),(1773,16644882552),(1777,118757994471574),(1778,9335137998015014060236),(1780,16108044367),(1781,12765561280206010277919),(1782,3394610782212584628246),(1783,136902150971549),(1784,571996609764109550677863374870),(1785,1135030266232520905),(1786,1121529914053157080),(1788,15705260122),(1791,126458467663951),(1795,7708108006276379231926934898704443),(1796,11806479223652350386231),(1798,194072191443003),(1800,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084754 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe4421f851308b1 0x32d46ba8d3b1242 0x1b44068c4631092 0x1d420084030d7e) (w 0x34432040ff8716 0x1d407f80bf0c62 0x100404f838b03f2 0x27e10384050806)) (q (w 0x15dc3148ae10d39 0x2534105809f0f06 0x10040fc8403100a 0x255c369409f880a) (w 0x118c26789270c86 0x9cc123887d0a2e 0x15143cc8075013e 0x20144a687830aee))) (q (q (w 0x101420081f90806 0x49423f8724813f 0xeb41a9836705e6 0x2fe1848ae31922) (w 0x2fc31b8ae10d89 0x150c42c8091013e 0x1e0c2bb85451052 0x7e42018805129a)) (q (w 0x1b9a04fc4050802 0x1b6c6a0849513d2 0x27e03a809f01a3 0x125430c89e90c35) (w 0x27c07fc60f0936 0x327c352409f80ea 0x1c8c4f488a51b52 0x241420081250e2e)))) (q (q (q (w 0x327c358410b80ea 0x1d043b58da9114a 0x229464f86b282bb 0x120c3a187711aca) (w 0x42c24d849502ba 0x2014200890503ca 0x16c28b84cf0806 0x42e03a85191b0e)) (q (w 0x1f144f488eb1a81 0x1b6a0aec49b092a 0x57410ac6330496 0x1d420081f90216) (w 0x9ec366410b880a 0x42c360849b092a 0x18ca085c0750a32 0x36a20aec7171b3a))) (q (q (w 0xe54461421d93d2 0x10040ae88c68453 0x6f43d9856e82bb 0x2e3a11ec0a11216) (w 0x1ac40b98327015e 0x37e469f8309047a 0x201410e89e9084e 0x5cc69d423d848e)) (q (w 0x242c40489fc84f7 0x1d0c3b8827b0d66 0x16c11e8d650c7e 0x574251849b092a) (w 0x7e4201880500ea 0x91c04f84050802 0x27a4367410b8216 0x1b0424d84950d9a))))) (q (q (q (q (w 0x1d406880750216 0x34441b8d6481a3 0x34403a8aff1aba 0x2a0410683b28217) (w 0x35042ca857d04e6 0x33ac02d8c9f1a06 0x91c0f0896b0676 0x145c26f84cb0846)) (q (w 0x122448284e114d6 0x27c20080750906 0x1d4484810b01a2 0x211c4f48878813f) (w 0x42e03a840501a3 0x1d424c409f813e 0x83c392415d813e 0x183c3428bf7047b))) (q (q (w 0x49436087230d4a 0x6c20188050c66 0x9ce0ae810b013e 0x15b465289db1215) (w 0x9ee2a285270a86 0x9ca155c8ad013d 0x1d7a161c2ab0936 0x20a43d983530552)) (q (w 0x2a9c0de83090a8a 0xb0c30c876b0e82 0x2014200810b03f2 0x101404f801b0a3e) (w 0x109c15582730806 0x226407a42a982ba 0xaa430386a90c52 0x27c00d8403100a)))) (q (q (q (w 0x1014200810b03f2 0x275a07ac2ab02ba 0x20a41a7836712b6 0x18a451283090a8a) (w 0xaa630386b50d52 0x15b448588f516a9 0x120c55c42c38bb2 0x150c16182670a32)) (q (w 0x145c27387468587 0x242c6528247041e 0xaa416186130e8a 0x7e4402807501ea) (w 0x149c2a1856d02ba 0x147c1398a290a8a 0x42c15584030036 0x3d62028401013e))) (q (q (w 0x2b8c369836712b5 0x182436286d11922 0x28a42a2882901ea 0x574085880500ea) (w 0x27c00d851f0802 0x27e1558403080a 0x100469f80bf1bf1 0x150c42c8403100a)) (q (w 0x1dc207ac5451052 0x42e391849513d2 0x1c5c24a89e90e85 0x2014200810b017e) (w 0x20a42a188590806 0x2fe07a80750a8a 0x37e424a89e90fa1 0x1d405f83e101c6)))))) (q (q (q (q (q (w 0x2fe0968401080a 0xd4a07ac78f0c25 0x216441483ad05e6 0xc2407a85430a8a) (w 0x183c309861d01c6 0x100c4028401017e 0x3d61798ae4817f 0x1d405f809101fd)) (q (w 0x1d40688403100a 0x27c03a85fb080a 0x27c03a85fa817f 0x544337827e81a3) (w 0x82c36f40ff84d2 0xf9c367410b8c26 0x374c24d84950d9a 0x1b420aec0bf0d82))) (q (q (w 0x41c52a8ae301a2 0x1aec0ae87f90da6 0x1004362880500ea 0x101420180bf198e) (w 0x2fe04f807501fe 0x2fc0a780751745 0x2fc1358083013e 0x114c64d409f813e)) (q (w 0x2fe27582a514ee 0x24141308517047e 0x361c241805b084e 0x87431386f1013e) (w 0x1d44848075024a 0x109c38380be81a3 0x9844f48517047e 0x1d4313821d120a)))) (q (q (q (w 0x128c02d849b013e 0xbcc62a40bf81a2 0x2dc4131863f1956 0x5ec0c483090d66) (w 0x211c39987430ee2 0x128c02d80bf1aba 0x100c20280d1092a 0x2fe200809f00ea)) (q (w 0x27a068c9371505 0x29e4314409f84c2 0x2a0448c40ff93d6 0x2fc04f8afe820f) (w 0xdc4301407580ea 0x1614297409f8cc6 0x30c1968079055e 0x29342a280610a6a))) (q (q (w 0x27c2030c371025a 0x5c03040bf841e 0x5e107808f13e2 0x2912030c21f1a01) (w 0xbc41a8415d83ca 0x2c120bdc5451052 0x9ce1848ae310b6 0xd3a154c53d12c9)) (q (w 0xaae41781031596 0x1b1a161c52914a5 0x18e432c86e11a56 0xb860d98c6a858f) (w 0xcb6241887f1bc9 0x2d52198c259073d 0xf14630433b89a2 0x253430c438b877e))))) (q (q (q (q (w 0x18ea1c8c7310cba 0x198a1cfc76704aa 0x1ddc3a3861f18fa 0x1e143c743e78e6e) (w 0xfbe10383eb8fb2 0x346c037806b1281 0x2d321f9c1d3129e 0x5d461d44178166)) (q (w 0x20bc2bf8d4e885b 0xbe431c44638b46 0x2bc50844a98c66 0x143e43185de89d7) (w 0x1e3a288c8010fb1 0x11441f24535811e 0x165645a874a8a73 0x16a22d3c2111675))) (q (q (w 0x72468d45ab86de 0x2ac082813e8c4f 0x102c00c4105809a 0x9643b44631812a) (w 0x16d44fb8e108cbb 0x277c43c8ac90f06 0x199e281865d076e 0x34fa246c3750919)) (q (w 0x16e43cc8d0316b6 0x552337c50313ee 0x452333c65d0cce 0x2154103866f0266) (w 0x112c3338e1104b2 0x2152333c65d096a 0x24c433382590446 0xefc4f48d4a8ccf)))) (q (q (q (w 0x19e625187228cdf 0x1a5a35fc18916d1 0x100400146798cf2 0x10dc2e381848d2f) (w 0x5fc0fa848d02d6 0x15a404a820f005a 0x2a7c2da882f0b7e 0x56c0d6402d878a)) (q (w 0x5ae0d8866682b7 0x1eea2e3c7a9153d 0x2c6a333c025003e 0x1c2c2e08b4300ce) (w 0x7d22e0c6790cce 0x25c427d470b841e 0x31c2398c189172a 0x15642e747598362))) (q (q (w 0x1d420afc15f0382 0x1de43ed83d70802 0x150c29d810d0c82 0x294c3bc824f01ae) (w 0x70636886410cc2 0x7020b1c37102c5 0x1ba20e0cb9f080a 0x4ac33043d78a46)) (q (w 0x8cc2b88529080a 0x7060a881c08a77 0x14ec12387590501 0x140c11586790382) (w 0xcac3bb43d787ae 0x2c0464f86b48657 0x802281c2070cf2 0x97c368453b843e))))))) (q (q (q (q (q (q (w 0x2b0406c80e30c82 0x19e407186d11a7e 0x5ec096455981a6 0x1ad410b8b4c82f7) (w 0x22c04880a10c3a 0x160c3a245cf8cf2 0x97c56045598ab2 0x1ddc11288c28b07)) (q (w 0x103c1b38c1b06da 0x1d6617888428c3b 0x372c2ac85cf0c3a 0x187639184950ee2) (w 0xefc1e289e90ef1 0x1cd4203874505de 0x1dc469f85590c3a 0x1b4230ec723092a))) (q (q (w 0x19e40c1818907ae 0xa0c12c81c087af 0x81c28186e904fa 0x1ad40fb82c50376) (w 0x12cc0b48173090a 0x151429383d70352 0x1d43bc85590252 0x1c8c24a87711a7e)) (q (w 0x100c39a85cf0cf2 0x7066e5861d0ea2 0x17046448c490655 0x19043688505184a) (w 0x81c1238255049a 0x1cd42e788870fde 0x372c03a84030ef2 0x70433c81b10dd2)))) (q (q (q (w 0x31c469f872314fe 0x19842028b9e8383 0x76441c41c18382 0xcae0568b4c8507) (w 0x3202017c1b1005d 0x9640dc43d784c6 0x213c1e786a68a07 0xb740af43cf849a)) (q (w 0x1a441d58199006a 0xd6469857701e2 0x327a0afc20b110d 0x6240e28199972a) (w 0x21c41b18afa85bb 0x11d40dc84ad042e 0x5cc0d488390036 0x204c4398041193e))) (q (q (w 0xd8e00d8873170a 0x11d636f899f160d 0xd8c00680b5009d 0x1b8205ac83910e6) (w 0xef41df84010b8e 0x2e3c10c846d0dd6 0x2dc36e808b193e 0x204c033806b02e6)) (q (w 0x1b640c58c4d0c9a 0x19e00d8839016a 0x1b741b882190dd5 0x217423a43638036) (w 0xb7435d806706c6 0x5cc05b808b193e 0x1b64626864d00d6 0x62c40980a70c16))))) (q (q (q (q (w 0x19e00d8839016a 0x86437583710f41 0x193430586dd0896 0x2e405789e1088e) (w 0x22c1038067004e 0x5cc00d8839193e 0x1ae178886c80cf 0x2d600d86dd0db6)) (q (w 0x193424081d916bd 0x19c0b986d9016a 0x71c03340b58036 0xdc455d86ea8173) (w 0x1b740b980b506ce 0x2e434040b58036 0x22ec2ef40b98036 0x10741b1c4d1097a))) (q (q (w 0x30245c786eb0dda 0x2b4534864d15d2 0x297c00981db0116 0x5cc36c80b903be) (w 0x13ac0e080670376 0x6c34080b50c16 0x2e60ec855e816b 0x11ca23ac1c900cd)) (q (w 0x4c5348041095a 0x1b643f38a63038e 0x21cc03381730036 0x1bac1b186ec8083) (w 0x2d0c5348ae91812 0x297c64b864d0116 0x77c0ed81d9170e 0x6ec0b986d9038e)))) (q (q (q (w 0x6c23a81c100ce 0x1064398041083a 0x62c0e380bb14bd 0x19c0b9801b0082) (w 0x19c23a80b50172 0x3504020c01b0d02 0x72464f40678036 0x2e60a88600816b)) (q (w 0x70205dc24d1c0d 0xf0c42241c79722 0xc6c0e041db8782 0x8ec27088b08637) (w 0xcc412e827d116e 0xcc42708bca8477 0x8ee12e823b0362 0xcc614a829117b1))) (q (q (w 0x2b0447183b517b1 0x10321b1c91704ba 0x2b0407e80f700ea 0xf7c1f243b584ba) (w 0x5d43dd813101a2 0xd8c21283b50026 0x6240898b390662 0x97448b8bc91582)) (q (w 0x3460d88bcd0476 0x3572098c1b107c9 0x3460688c250362 0x57409983b10819) (w 0x9f41408075116e 0x2fd2068c25d01a2 0x1a1406881d9036a 0xd140318088836b)))))) (q (q (q (q (q (w 0x18c11181ec80c7 0x6d412089ad0226 0x18e551825d09ce 0x34402d84a10d5d) (w 0x25435940898036 0x254402d41138c36 0x25404441b581a2 0x6d600d8019036a)) (q (w 0x34403a8ce700b5 0x5e00b886c8477 0x13cc1b1c3bf12d1 0x16ec2f387250826) (w 0x8f40fa85670206 0x301c02d816d05f2 0x6d4068807500c6 0x254411d87f10476))) (q (q (w 0x22604480d100b6 0x1aaa0b6c01b0d49 0x5b400d82f900ea 0x6d6454893282db) (w 0x8ee43d83630f45 0x180c27b86590cae 0x5c5768746847b 0xd8e5758612802f)) (q (w 0x8f41b184a3002d 0x55402d81091afe 0x10c400d80d10032 0x18c603816d0112) (w 0x8ec31b40178382 0x86c48b40898c86 0x1d020aac4cf0556 0x1e9424e83bf1462)))) (q (q (q (w 0x36f43a3820f02aa 0x2ca40448dbd0d16 0x18046de86128113 0x28c2044cb290112) (w 0x90463280d3033e 0x15a442c81f30376 0x1cec2d1859d0612 0x6404488e518b6)) (q (w 0x5b400d80d104ba 0x5c0e08063180e 0x267400b8409133a 0x2265d28604802f) (w 0x3e40698b790c25 0x30241df81df0482 0x26740e080891462 0x5c28f80950c2a))) (q (q (w 0x34412e8019180e 0x5e0b6801b00c6 0xc2430983710e8d 0x5a031c35106a6) (w 0x34402d886f00ea 0x185404a8c5a802f 0x44c3e089468113 0x3440da40f98e9e)) (q (w 0x5e12e801704fe 0x5c11083d904fd 0x4a200bc25d01a2 0x6f42b240d184f6) (w 0x59e0b3870282ab 0x1eb20b6c3bf1bd9 0x67e05080e30a1e 0x7020dac2bb088d))))) (q (q (q (q (w 0x11540da421b8fd6 0x8ee2018cbe836b 0x2b0211ec37b15ed 0x53c321425d91c6) (w 0x9d417c82550ea6 0x187c3c180c70aee 0x1bac3bd8c570256 0x12543b983b71812)) (q (w 0x1adc0ef8b9503ba 0x6ec0c48725038a 0x175402686630cce 0xf4069823900da) (w 0x2c94375403d9abe 0x1dfc2818a4880db 0xf411f8d5f0e1e 0x1346e242398312))) (q (q (w 0x8e66af82390557 0x1dfc52481b100d9 0x91c069870f0472 0x198c0c4803d047e) (w 0x340c01ecd5f0556 0x8e656c81c080db 0x35046e880451105 0x1f0c23c844c8557)) (q (w 0x10435d8b650d3e 0x374425182ab0842 0xf3436d80530dba 0x1d437684010dbe) (w 0x18b45c6864d1a82 0x1b9c2fa80588083 0x125435d84211342 0x1b6402982ab1ba2)))) (q (q (q (w 0x1bb420086df0db6 0xa8c5c68d4100ea 0x1063168041053e 0x36460289eb0c79) (w 0x126c31e888103f6 0x216441f8a5680b3 0x1a940458b4c8577 0x25744fe8129040e)) (q (w 0x36415d85790a86 0xacc319871f079a 0x37e402d855500b2 0x14c6d48ceb029a) (w 0x2fbc03a84010082 0xaee6ce88c880b3 0xaec39f84011b8d 0x37545f784010082))) (q (q (w 0xd8e58d805a8577 0xaee03a82bb1b09 0x1d402085d11649 0xaec21083f303f2) (w 0x2fbc200805300b2 0x1c5c2e586c0876b 0x2d921efc4a30e4e 0xc8c21682a3095a)) (q (w 0x346c4bc8b930986 0x14c0048be702ea 0x12b40d5444d8842 0x62c47489c716ca) (w 0x21ac00982a10546 0x2fec21081df039e 0x2d8a239c0531a5e 0x11d6210847303be)))))))) (q (q (q (q (q (q (q (w 0x268415081df10d5 0x11d6029842108ea 0x268425a829f085d 0x1084200807500a6) (w 0x10842eb842e8903 0x12045fd8b61093b 0x3439481a10f7e 0x34bc23a89ff1a36)) (q (w 0x33b41ef805b089a 0x1084200807500a6 0x108402984cc88eb 0x14c26684748903) (w 0x2fbc15d83b50842 0x18ca020c04100b2 0x183c35286c1156e 0x249a15dc6530e4e))) (q (q (w 0x168c2f88a51150e 0x2cec0e081d30f2e 0x37421dac0910422 0x3cc169447580ce) (w 0xe7c5ec825d05ca 0x77c0e68c09084a 0x624123823f1582 0x9742be827484bb)) (q (w 0x16c6b2849b0ebe 0x5ea12ec49f0946 0x35ba1cfc09106de 0x215c0e044f785f2) (w 0x18c4420860e8a07 0x156621088068a1f 0x159605886350f49 0x1e922e0c4cf1811)))) (q (q (q (w 0x7022e3c0b1192a 0x7340e041c98392 0x73e0e781c0839b 0x70226ec4dd0381) (w 0x13240e044e189c2 0x132e26581c08993 0x702210c4210381 0x12dc21345cf8faa)) (q (w 0x136626c81c0884f 0x702189c3130381 0xc640e04317862e 0xc8625b83208633) (w 0x70218fc31f0381 0x74c0e0431d863a 0x109625b842483a7 0x7021ffc3ff0381))) (q (q (w 0x26040e045d7939a 0x187650681c08c0b 0x702316c79f0381 0x27fc0e046319456) (w 0x198653281c08c83 0x70233cc86b0381 0xcfc0e046819286 0x1a2e56e81c0867f)) (q (w 0x702353c9c50381 0x2e0c0e046b5962a 0x1b6663681c08da3 0x31d2374c9a10381) (w 0x321c0e04723896e 0x1a3e34781c08e6b 0x7023a2cced0381 0x2ad40e0475199de))))) (q (q (q (q (w 0x1dae4bc81c08ebf 0x7023b8c98b0381 0x21240e0477799a6 0x1dfe4bd81c08ef3) (w 0x7023c2cd1b0381 0x2c7c0e047979442 0x149629281c08f3f 0x7023d0cacf0381)) (q (w 0x7540e047a99772 0x1ece51181c083ab 0x70208ac1150381 0x130c0e047b59bea) (w 0x2c625b80b08987 0x7023dfc7bf0381 0x34940e044df89be 0x133626681c08f8b))) (q (q (w 0x702394c7290381 0xc340e04045808a 0x75e0eb81c0861b 0x7023eacab10381) (w 0x4440e0447b88f6 0x131e26381c08223 0x7022c9c5930381 0xd0c0e047db9282)) (q (w 0x16462c881c08687 0x70224cc4990381 0x201c0e045fb8bf6 0x14e02981c08fcf) (w 0xf9a313c6270381 0x22f40e043e7896e 0xfce1f981c08fd7 0x7023f7cc370381)))) (q (q (q (w 0x34bc0e040b5816a 0x22625b80888fe3 0x7023fec84b0381 0xaac0e046878d0e) (w 0x16602c81c08557 0x702226c44d0381 0x12740e0447388e6 0x120624081c0893b)) (q (w 0x702020c0410381 0x15640e042db85b6 0x156625b85648383 0x305225bc4b70b8d) (w 0x1254092456583ca 0x37e40b5814c8b8f 0x201e4b387549003 0x17962f2849b111d))) (q (q (w 0x36a2409c20d1481 0x13c240ccd5d08a2 0x208636d8b170162 0x1e02412cd6d1249) (w 0x62c59847819356 0x1b0241bc0070096 0x109c5c741498292 0x5cc424c18b1083)) (q (w 0x212e025800710e6 0x170242bc18b161d 0x176c11984bb048e 0x34b42d885ad0a56) (w 0x243452c862901b6 0x1aac196841d084a 0x120c4f4869d00ea 0xe940c186a30312)))))) (q (q (q (q (q (w 0x145c2448c2c90b7 0x12b422244898a32 0x2a7c41e8ae490bb 0x1d0241ec3c706da) (w 0x34b4321403b8076 0x124435948638ea6 0x384095486b8d62 0x21ce00b86b890e3)) (q (w 0x2f9243bc3950ff9 0x31ec51a406f80de 0xefc5938a97121a 0x1acc49c836b0d46) (w 0x1d435c86a5092a 0x25b441286b690fb 0x5440a7869f0c0e 0xdac2fb887d0836))) (q (q (w 0x24e435284950862 0x34c6af869c904b 0x20943c1812b0fa6 0x1ac433f84010d52) (w 0x1924352849b0946 0x81c443467f880a 0x127c3da86ae904b 0x2a9433f86a506d6)) (q (w 0x10143e9864890fb 0x1004354487f8d3a 0x1a7434f8cf910fe 0x1ac430286ae90ff) (w 0x293424d849f0602 0x100c00c837f0c0e 0x19fc202864910fe 0x21f6352887d0d6e)))) (q (q (q (w 0x21f643e80750d71 0x114c02284210d29 0x1a941d9849f0d5e 0x2a941b5841b164e) (w 0x11633f887d0d46 0x332c20183db0c91 0x53c0a8869f080a 0x1ed412e43b3808a)) (q (w 0x147c09685290832 0x101432486a50806 0x54434f814f10fa 0x2a9433f83b3008a) (w 0x97621086be808b 0xb066fc83c70581 0x192a1d9c78904e1 0x1b143638d631292))) (q (q (w 0xf6e0f780190c56 0x18ae2f884f51a05 0x122a33fc8630e8d 0x1b3406d89570496) (w 0x122e3a0863d0dca 0x218e12588d11215 0x1cea43ec7891a45 0x17ac278487f92fa)) (q (w 0x13c654087250db6 0x6f406d824b16a1 0x22461358af88bd7 0x260a44cc1cd0995) (w 0x26640de8ae3040e 0x197c367874317ba 0xbfc62c48a3802e 0x2e1c2a942ff8b42))))) (q (q (q (q (w 0x17a20bcc01302f2 0xa8437445538842 0x136454287f48bd3 0x37ca3fac4830ee2) (w 0x22a619e8b370fca 0x1c5c33686ef07b9 0x22c607c8495115b 0x3374456c4a31159)) (q (w 0x2d2c228805b1846 0x101421888a117c6 0x102c00d80190812 0x22d611181470286) (w 0x22f627382670335 0x10142058223116a 0x101447348b5828e 0x143c1df8272918b))) (q (q (w 0x18cc38b86c10d4a 0x21bc67584a313d2 0x102c00c840900b6 0x2d5c2b08a9e84e7) (w 0x340c5338e110582 0x56c04b820702d2 0x2f0438c450f90aa 0x1f3424a86330e2e)) (q (w 0x143c58748c781f2 0x6c00c88c7012e 0x5c0a18409026e 0x51c2058405180e) (w 0x2314603826704e6 0x102c00d8405002e 0x222139c1470286 0x143e2d085bb1ad6)))) (q (q (q (w 0x15c45ab89db045d 0x2e6c0de850f0ace 0x18a2462c01b0032 0x26944b186ab18a6) (w 0x5a40c188c50d3a 0x231c0d8815b0356 0x6420284090246 0x51c0a1840b0036)) (q (w 0xbcc41e415b826e 0x1adc31486070b56 0x26944b186a50d56 0x228420580190246) (w 0x20022d5c409080a 0x6c45881b111e6 0x24a43a946079142 0x181c3aa88e50c2a))) (q (q (w 0x56c2d5850f0bde 0x6420284090862 0x51c0a1840b0036 0x56e45a8273026e) (w 0x102c0ad88b5180d 0x1c920adc405028e 0x1c643078727005a 0xb625184970e2e)) (q (w 0x56c02d88b50b56 0x10c40a1814704e6 0x6c00c84050812 0x22c45a2415b8816) (w 0xb402d8d8f01f2 0x642188c070b56 0x22840ad840b0036 0x1d3a016c409080a))))))) (q (q (q (q (q (q (w 0x3e638c84951b1e 0x11440d881bf0501 0x641b78c11183a 0x363c45842738036) (w 0x6421880f904e6 0x6207cc8a10036 0x16c4508117115a 0xb407c805b19b6)) (q (w 0x56c205801b0862 0x302a016c409080a 0x304c45840f989a2 0x12dc39241178032) (w 0xa065de889e84e7 0x14fc5df824f0219 0xc2458280db0b62 0xc110802e821b))) (q (q (w 0x4345d64497880a 0x125c5a387cb16e6 0x48c450802d143e 0x56c2058019080a) (w 0x24c2016c4090036 0x4c6202815b0262 0x1c5c39280b110f5 0x35c446f84978946)) (q (w 0x4c402d8def0032 0x6c204802d06fe 0x14f4185402d8816 0x26641bf8d331b0e) (w 0x25da098c26915ae 0xf1c06d8309180e 0x185430986090446 0x99c5cb827f0c02)))) (q (q (q (w 0x6420484050262 0xb400b815b0036 0xbfc2b341318816 0x231c04a88a3194a) (w 0x16c0d887cd16de 0x88c6998c071b0e 0x24c4133827f040e 0x30400b801b0032)) (q (w 0x56c20284090246 0xb6098840b005a 0xbdc3668c090d9d 0x1b1c0f081e50936) (w 0x179a098c4050d82 0x1ee427982f306c2 0xc243698daf09a2 0x89436383c5100a))) (q (q (w 0x1b0430481310daa 0x81c20484050d8a 0xbc457241318816 0x56e4a285ad1052) (w 0xe9c04d80a309ad 0xc2408180f1194a 0x19ec3ec875b0aee 0x243c1b683691076)) (q (w 0x243a17fc4050816 0xb417f86eb06da 0x6f412688b285ff 0xbfc35586e10ea6) (w 0xb42028217044a 0x102c4028309040e 0x1dec1b6815a85ff 0xbfa0adc309044a))))) (q (q (q (q (w 0x101435586b9078a 0x34c452430b842e 0x78c3a9811b09a2 0x504126822503c2) (w 0xefc1e288a10dc2 0x2014016840905fe 0xbfe18584050816 0x1d842b882f31805)) (q (w 0x5d40d78183046a 0x34c072813b0026 0x48408d836d006e 0x8940f081e30ef6) (w 0x5041df8713037a 0x1d54001815b178a 0xc2c17f8409080a 0x2b9a01bc40b100a))) (q (q (w 0x934112874706da 0xdc39d86df0e92 0x2014103802d0812 0xcea01bc4050816) (w 0x268c47641218ffe 0x18d412681210e4a 0x1c6436d86a50e4e 0x102410b80370e2e)) (q (w 0x102c402802d080a 0x301c4d1861a806f 0x184c1e2890f092a 0x182c31086150c1e) (w 0xb42048405006e 0xde098840b100a 0x125430c85f30c35 0xdc11281218936)))) (q (q (q (w 0x1ac41b68ad082b7 0x22c24d8d031c22 0xa9c41381411bc6 0x109c22189b30fe6) (w 0x7946998c09095a 0x102c10b81e102ba 0x6e420282070812 0x11a461d42ff805a)) (q (w 0xce4190430b8352 0x11a422e89b286c3 0x4ec07281ab104e 0x1014205840900e6) (w 0xa6422e8166896f 0x5e405284b688bb 0x2f24185817508ba 0x5e620280030862))) (q (q (w 0x1cc0c9813b0355 0x1014001800d014a 0x4ec1998cc08617 0x215c24d848a8667) (w 0x64c0d3813f0282 0x1014001802d0812 0x2aa456a8166896f 0x6ac09b8b871bc6)) (q (w 0xccc2058431096e 0x2c3a0b3c4050006 0xe408c849b0916 0x4f409a81ab0326) (w 0x2fcc185833302ce 0x78c1b0817918d6 0x5740f281d91a66 0xc17f821703c2)))))) (q (q (q (q (q (w 0x81c0168409080a 0x56c090840b100a 0xf7201cc0370262 0x10c41df811986da) (w 0x1bbc33684090e2e 0x1c940ae84050e32 0x17aa090c40b100a 0x482098c633078e)) (q (w 0xdc01c860f044a 0xefc0ae88a0806f 0x38441298de28073 0x4e40c480390502) (w 0x64069813301d2 0x48c10b88b7172a 0x101400184090816 0x8644e581168243))) (q (q (w 0xe44bb8367180e 0x79445b80d301d2 0x1024202840b0862 0x185430986110612) (w 0x101420580370242 0xf1448740378812 0xd9c4618c068073 0x188417b861b0072)) (q (w 0x45e30886130c2a 0x1802090c4e70335 0x90450280d3165a 0x15fc665891082b7) (w 0x104c04585bf1912 0xefc48241678f46 0x484603815b02ce 0x184430983090c2a)))) (q (q (q (w 0xdc016860f022e 0x984204840b080a 0x1014205860f022e 0x3d208bc0370812) (w 0x104c2d485b5105e 0x1cc421340f58612 0x230c228888b0243 0x101400183e50816)) (q (w 0x32a42ff8ada82b7 0x16a406985b508ca 0xefc38f89770826 0x59e13085171812) (w 0x30943d28a050581 0x1c840b384cf03be 0xc241b685590f36 0x1c6436d8a810e4a))) (q (q (w 0xb420484050e2e 0x31a0b3c40b0032 0x7ac65481330272 0xd145a9417983be) (w 0x10142048a0503da 0x17520f1c2610a2e 0x12b427a889317ce 0x22c1a841ed8896)) (q (w 0x110c4d982a71376 0x16e4417879903da 0xcac00c84130b6a 0x7b620584050006) (w 0x640f6836d1565 0xcac0ad81670816 0x1d3421384050006 0xefc0f181cb03ba))))) (q (q (q (q (w 0x9840bc85170a2a 0xc195815b02ce 0xdb401c41ed880a 0x20342ea88151022) (w 0x3de07b8b4884a7 0x31c06780870731 0x1ac4409876c810f 0x126c3b7863d0dca)) (q (w 0x191c04381411142 0x1024213840b0156 0x1014001832b005a 0x1cc03f8320810f) (w 0x2ec4052807d0396 0x64204808704a6 0xcac0ad816701ee 0x1fe20584050006))) (q (q (w 0x21e00988fb1069 0x21c0ba885d17cd 0x7b428a81e30396 0xb403f826102f2) (w 0xc0ad832b01ee 0x1eea03fc427080a 0x2ec4009808782ea 0xcc40c48a830276)) (q (w 0xc07b840b00fe 0x45c20283e5080a 0x26c50a407f806e 0x176c1a987ad0146) (w 0x15bc16482f30b42 0xc2411a87610ae2 0x2ac009409b837a 0x50404180c7014a)))) (q (q (q (w 0x1b1c355809b10fe 0x1bec39d87190dfa 0x102c40284090ce6 0xc0c5845f0306) (w 0x1fb412940a3880a 0x4c4478291198a 0x102405280ab0aea 0x3de20280030316)) (q (w 0x69c683807d0ae9 0xc205813f018e 0x36c04d4117880a 0x2034142888f0ba6) (w 0x56e41a88170b1a 0xc19582f90145 0x10c401b807f080a 0xc246508c5282cf))) (q (q (w 0x59c38b86c10c66 0x45c0a0815b00fa 0x62c22f81830812 0xcac07b84310146) (w 0x201401b84050006 0x18ca07bc40b00fe 0x45e36d8d530aae 0x230c33d870d0135)) (q (w 0x4341b3836d10b6 0x117c1e380db18a6 0x6e400381930146 0xc2421880370656) (w 0x5d40d68141022e 0x60c2028003009a 0xb4205807f100a 0x28c0a08c310812))))))))) (q (q (q (q (q (q (q (q (w 0xc19580070326 0x10c401b807f080a 0x2b82051c07f0292 0x18dc0de824b0fbe) (w 0x28c35486df0d8a 0x1fc01684090282 0xc0c180370656 0x35a439d40a3880a)) (q (w 0x18fa086c4050812 0x232a08bc6cf18a6 0x59c213848b1116 0x10241b3836b022e) (w 0x1014001832b005a 0x20140868309006e 0x3040a0840b00fe 0x232c25b8b8e822f))) (q (q (w 0x59c46184270d62 0x1014001832b0816 0x4cc03f802d006e 0x45c06080a3026a) (w 0x10141f2849b092a 0x1b0409886a48147 0xcac01680a30db6 0x43401b84050006)) (q (w 0x28e0a080c100fe 0x21fc08bc49b0135 0x1bec38c86c70d56 0x92c34f41318ce6) (w 0x14ac11a8233037a 0x4d606d8d2d0b62 0x10c40c180a30261 0x1014001832b0812)))) (q (q (q (w 0x1fc402810d006e 0x28e0a0840b0182 0x1b020a4c8c30371 0xdb462985a905e6) (w 0x56e1e38309107a 0xd9c62980f50d81 0xc240ad8bc70292 0x56e61883c70356)) (q (w 0x1fc402802d006e 0x504086840b0182 0x101400181370146 0x18e443f88628147) (w 0x1b8436386ab02cf 0xb420481410146 0x1014001832b00fe 0xeca051c0c1006e))) (q (q (w 0x133c0dc85771892 0x1b8448588a50ad6 0x22a408d41798d56 0x312422888c303d2) (w 0x1bf470881b90106 0x1eb40b4829a8327 0x15dc08185ff0fae 0x64c3a9878904e2)) (q (w 0x6f4001817901a6 0x5e637086ab02ce 0x384420e88f10371 0x9da0f1c5ff0f5a) (w 0x1d540f185770f12 0x1b840518179049a 0x1b1c01b832b0d56 0x30403f8805021a))))) (q (q (q (q (w 0x102c202802d0006 0x5d440a41798812 0x4ec07380e5035e 0x1aac0b381790326) (w 0xcac20486e10d8e 0xb401b84050006 0x59e05180c100fe 0x168457183670291)) (q (w 0x52604581f70ace 0x5d45d380e7027e 0xc0d7886702d2 0x20140168037080a) (w 0x43420580c100fe 0x6e20bcc1670146 0xc820c9c1df1892 0x29403d8073010a))) (q (q (w 0x2e3a039c40b0812 0x13402581a50aea 0x5a40a440858816 0x1cc04281af027e) (w 0x28c086840b100a 0x1fc20280030326 0x1ce01680c1006e 0x1ce039813b02f1)) (q (w 0xc205815b1009 0x434060807f006e 0x526016840502ce 0x17742d78d2d1861) (w 0x6945c7841d0f5a 0xc20481050292 0x20140868309080a 0x28c20580c100fe)))) (q (q (q (w 0x2f54042410582ce 0x2162028003027a 0x10ba073c0e7174d 0xb9424a8d77095a) (w 0x1c94221845f08e2 0x1eb41b6841d1a06 0xa9c2d085d915c6 0x7dc3b185670ac6)) (q (w 0x5d4073813f0116 0x2140d7886702d2 0x10240de810500e6 0xc2401b84050006) (w 0x30403f8805021a 0x2c2c0b380a30816 0xdc20280030656 0x59c5be81670182))) (q (q (w 0x4a039c0c100fe 0x2e6a042c8851092 0x39e20280c100fe 0x177c57287cf0981) (w 0x6f411a852b0b46 0x33c184836706d6 0xdc195813f01a6 0x102c060807f100a)) (q (w 0x68c0d08183021a 0x212082c4050006 0x39c08280a50156 0xc20580730342) (w 0x309a039c0a3080a 0x39e05180c1006e 0xdac57181bd04a1 0x62c44e410586ce)))))) (q (q (q (q (q (w 0x4c409a86330ba6 0x340a0a4c1830612 0x5220adce1106da 0x1024218810501ce) (w 0x22c0868805005a 0x30401b832b00fe 0x294055808502d2 0x21620280030816)) (q (w 0x21440b818b14cd 0x101400180a50156 0x33a042c0c100fe 0x21406080370146) (w 0x5d403981ac814b 0xa1408b40ab809a 0x39e40b888f0b1a 0xa243198625022d))) (q (q (w 0x4161848761026a 0x4c40828b9d12ed 0x34c02180e701ca 0x2f52021c1830612) (w 0x2e7407a40e58282 0x18f2073c6c10d8e 0xbdc24d863f01ee 0x39c09881350c66)) (q (w 0xdac02181830612 0x201408680a506ce 0x1fc01b832b0816 0x10c4204802d0182) (w 0x15d207ac4050006 0x341c07a8c3f01ca 0x28c039813f034e 0xb420484310086)))) (q (q (q (w 0x434205807f100a 0x2941b58367010a 0xdc20280030656 0x101400180ab0182) (w 0x10c03981aa8087 0xbaa021c4050006 0x4ec0258d170106 0x10140018137027a)) (q (w 0x3146298b46810b 0x2964b283988147 0xd0407380a31136 0x33c402830906ce) (w 0x4f403980c7010a 0x1fc0868043026e 0x102420280c1006e 0x259460340438816))) (q (q (w 0x224105859a80e7 0x1fe00c86e10d56 0x19a042cc110e31 0x259460f40a3975e) (w 0x313410240ab980e 0x5cc2af803f03b2 0x33e4b283e4818b 0x18d2072c4051b11)) (q (w 0x19b437783dd18d6 0x21bc2518ceb0e2e 0x2ae0558cdb0862 0x265c0b988850189) (w 0x1bf4062868c81cf 0x394055840501ce 0x101402184090816 0x6242138d068157))))) (q (q (q (q (w 0x2492062c1a9035a 0x304a073c4050a72 0xefc45740f580e6 0xc2404a81190ab2) (w 0x1b6c30786a50e4a 0xbe438b866d0dde 0x10c407a80e71996 0x6420280430812)) (q (w 0x39e01680ab0816 0x2f7203fc07f0c29 0x1fc03980f585f6 0x10c20480e70e32) (w 0x102c0558405005a 0x1cc067839c80e7 0x1ce20280430816 0x1bbc1ee82e10c69))) (q (q (w 0x10c42518ceb0cda 0x2ae66d8abf033a 0x39405584a30109 0x102c091819d036e) (w 0x101401680430812 0x2a5c07a407380e6 0x10141b38c07010a 0x2102055c0430816)) (q (w 0x8442ac8c091516 0x2ba469d85650e4a 0x1c64204840b02e6 0x183c01686db080a) (w 0x166c52340cf8086 0xc2406786a50416 0x1c5c38c86db0c1e 0x101401680430812)))) (q (q (q (w 0x1cc02d8be30156 0x1fe17c807e819f 0x2214205884b16bd 0x24a43aa40e582e6) (w 0x15943cc8c090ea6 0x15ec7088ae91a76 0x81c01b827705f2 0x1fc051817301ca)) (q (w 0x10c204840b019e 0x2f8c0558405005a 0x3132016c07300b6 0x71469d8839109a) (w 0x1bd400c880502e6 0x102c039805b005a 0x16ec2098088805b 0x352c3a940378b42))) (q (q (w 0x1fe2488bdc80e7 0xaca055c3311901 0x2a62067c8810936 0x2492072cce91116) (w 0x247437640e788aa 0xf3467b40f58ba2 0x340c1548d5c81ef 0x24f4685410599d6)) (q (w 0x2c00880bc822f 0x4661268a74817b 0x4c61a7883109e9 0x4d63c780e31931) (w 0x3d607a85d10d75 0x1aa436f810b110d 0x1d2409a86d48217 0x4f633f86d2826f))))))) (q (q (q (q (q (q (w 0x24c20a4c0950e15 0x320c68541438286 0x27540dd8241048e 0xb7c02a80c282cf) (w 0x5e6481865880ab 0x64e4b88b950a01 0x90a0d1cc8d113d 0x1bba0d2c2191916)) (q (w 0xbe437741b78936 0x7b612f80aa83c7 0x1af20f1c1e30df5 0xeb406980e30b06) (w 0xf3442c86830c5e 0x2a34579859d0946 0x1c4437986f70142 0x1d420184010dde))) (q (q (w 0xa2c144828703c6 0x2aa0f1c1b70e0a 0x128c377420584b2 0x1c1421084cc8467) (w 0x78c327840b036e 0x78c205864e8487 0xf142fd871084a3 0x216431783a7077e)) (q (w 0xd341c9859d01b6 0xa1c3f3870d06da 0x1bec37b828b0512 0x94437984050812) (w 0x1c1421082430d7a 0xb40f1864f036e 0x25b206dc1e30c9e 0x127c37741b7905e)))) (q (q (q (w 0x36c121c70103c7 0x10843bb825c81b7 0x2d40e486d084a3 0x1c14341825d8842) (w 0x36c350849b0946 0xcfc33c42818dde 0xa061408242850b 0x78e0f18701005a)) (q (w 0x2d32143c24b1b45 0x1a840f1864f0b9a 0x1b5c548824301b6 0x1a0c06d86a10036) (w 0x177c2bf85490466 0xa2c14681bb0982 0x22c41242818502 0x193c1408839193e))) (q (q (w 0x1a8400d86d703c6 0x90c119868301b6 0x1d5400b86e081b7 0xb4c24089be83c7) (w 0x1e140ef86790546 0x71c0ba842100a6 0x11ca119c0070012 0x10843b587850986)) (q (w 0x2d8424e42438e8a 0x6840e781c10c82 0x1d14121800d0f62 0x10844e7805300ea) (w 0x73e11981c70c5a 0x26fc3d8846b1889 0x189a119c05307e6 0x10840298233001a))))) (q (q (q (q (w 0x71e0e381cf02e6 0xb4c00683230ed5 0xb943cf82a50562 0x73e0e3828f0842) (w 0xc4c1698007056d 0xa840e382e50f3e 0x73e3028421039e 0x15dc11782750d75)) (q (w 0x8be2a187830ada 0x303c15a831d0025 0x10845b2829f0c0a 0x198402381c7051e) (w 0xa8c5b24047839e 0x26fa023c421008e 0xa42568481035a 0xadc374800716b2))) (q (q (w 0x1a2c15081c700a6 0x11c23580750546 0x303a014c421039e 0xa40e3860500a6) (w 0xfcc006818e835b 0x6840ef86950f0a 0xac434584b50cf2 0x108414f8a77057a)) (q (w 0x11c2358075038e 0xa60d68029039e 0x2ccc180821b0dd9 0x14c36e836f148e) (w 0x16d40fb81bb037a 0x1e0c66585271052 0x23c29a82c50a8a 0x38c370860b0d3e)))) (q (q (q (w 0x63e0518dd0808f 0x11e35d86df008e 0x10320d6c25f0229 0x9144c341c780a6) (w 0x15dc0ff820304ea 0x4ac50c8783040e 0x22140ce80670312 0x13a415241cf82e6)) (q (w 0x2cf40c1817c8407 0x2d2c00d80d7049e 0x374a10dc08f0362 0x185c31d821b040a) (w 0x127c6c288750d5e 0x6c45a586850036 0x8ce0d882048437 0x156c0dd86410f7d))) (q (q (w 0x23c2a384030802 0x1b0430786a50c66 0x8cc15d8d8510ea 0x1a145a581b10436) (w 0x5440a9814b0036 0x36c44ac8a288297 0xc64152421b8456 0x11ec27e8457165e)) (q (w 0x8ce26e81e1037e 0x13409d82390025 0x4ee19888f30312 0x108a11cc0530509) (w 0xfcc0e98525031a 0x26da121c63100a6 0x91606d83c30782 0x104a140c0530999)))))) (q (q (q (q (q (w 0x1d544038099048a 0x26627680c10eba 0x3572060c32d13d1 0x7046b74285952e) (w 0xa262028e11080a 0x56a145c4cf0991 0x17a4191428d880a 0x1ec40d5800d095a)) (q (w 0x19e2006c40b0812 0xc6403280cd03ca 0x340c588151612 0x11343f88dad0c0a) (w 0x301c1b38d6f092a 0x64202828d0812 0x1fc46b740658816 0x13402587b1034e))) (q (q (w 0x13620484050816 0x1fc46d681a10965 0x11c46b78495089a 0xa34204804d00ca) (w 0x1362058019080a 0xa3402684211add 0x6420282f90512 0xb46b7404d8816)) (q (w 0x101417c804d00cb 0x1ff4392404d81aa 0x1c941128084819b 0x64202871906da) (w 0x93468642898816 0x1b040c181bd16aa 0x36a441b8bd70f62 0x102c00c86a50e4e)))) (q (q (q (w 0x35cc204802d084a 0x33414484fd099e 0x1c64001836d0e4a 0xd9c02680850db6) (w 0x4342058019080a 0x33612f87b2809b 0x95431e80e90721 0x34c4ba879708c2)) (q (w 0x15242db83c500a6 0x4362da80f10b7e 0x29bc05a82070f25 0x167c3a842558d9a) (w 0x93426782550faa 0x16fc2868507048e 0x16dc41f85b501e2 0x81c64f84be8513))) (q (q (w 0x4343ea824704e2 0xa242df857f03a6 0xf14207801b0146 0x4344698254821b) (w 0x15fc207801b0146 0x1ed403f410d8b7e 0x104c1b38bff180e 0xf142078053021a)) (q (w 0x4362ca872e80ff 0x35bc3a78b4b058d 0x1c642048003092a 0x10843d442558802) (w 0x28442a827b04e3 0x20142af86ab10fa 0x196431c86c701ae 0x1d3c3c185770812))))) (q (q (q (q (w 0x101c6b78719092a 0x348a13dc4011c22 0xa2620082070442 0xa2413d81b1058d) (w 0x15dc00184950e9e 0x1b1c06b812b0f06 0x1c6420486590c72 0x1daa12ac2550802)) (q (w 0x117467e8013063e 0x9ee2188421085a 0x952144c40107c9 0xb0c3db428d85f2) (w 0x1a9400d86db042a 0x101c402808b0142 0x18cc36083a5113e 0x8c214dc40916f6))) (q (q (w 0xc4428b84b9048e 0xabc4e98001099e 0x16642c7821d0862 0x162414b854d0b92) (w 0x35ac54f83bf07a2 0x1e6441485b5069e 0x150c2a287830ada 0xbf414d81291086)) (q (w 0x227c38d8289094e 0x2dec31986c1074a 0xa34392836d0812 0x36c203880504aa) (w 0x6ec14386da8003 0x22c352853b0036 0x15242958973136a 0x26a416684d4843b)))) (q (q (q (w 0x93c2858077099e 0x11fc2c48bbf0bc6 0x13b41b383690822 0x8c606d82fd0e36) (w 0xefc23f85131529 0x8c453e84130e4e 0x17f41f286f10c66 0x18cc5bd821d0b7e)) (q (w 0x20141d2889f0d82 0x9542008409080e 0x29ca000c28d0002 0x294c663421d98e6) (w 0x36ac10e8c8d025a 0x101c40283a5043b 0x8c620484010002 0x125402d8b4b0e9d))) (q (q (w 0x2fe43708d6f0946 0x100411882f90d8e 0x2fe434286da849f 0x1b044768a7d0e4e) (w 0x101c12787191822 0x1e0c2da80010802 0x8c620084a90462 0x1b1c31c80d70eb1)) (q (w 0x93e40280910e32 0x83c315801d086d 0x6c35289e90292 0x211436d85270b0a) (w 0x2fe42a285491086 0x36ac39283bf07a2 0xbf438d86c116f6 0xbe437f8d6b1862)))))))) (q (q (q (q (q (q (w 0x68c04883e5049e 0x301c2048805074a 0x101c20080010462 0x152410e41a381b6) (w 0x102440283a50b7e 0x87620384010002 0x100410e81a3179d 0x238c5a441a38002)) (q (w 0x36a402d821d97ae 0x132118c4250946 0x3544487810d06fe 0x1cbc3d881830136) (w 0x1abc33a840b106e 0x128c02d849b081e 0x36141e282310d96 0x10946d48d650182))) (q (q (w 0x196a04dc0db0e7e 0x36141e2809b125e 0x359411886cb0182 0x26e39f84251b52) (w 0x1ad418d81d50ff5 0x15dc66641d58b9e 0x197c136812b0f06 0x93e2008b6c8463)) (q (w 0x1d3c399839f0c35 0x37a4251836284ab 0xa26391877284db 0xa36105808f103d) (w 0x95632f82550e41 0xa1e4b98809050d 0x357214dc1730fdd 0x23b43a782a18052)))) (q (q (q (w 0x1d3a151cd65049e 0x3592154c8ed080a 0xabe12782a18542 0x186a158c2111431) (w 0x8ec0a886e702be 0x1d0c3e186ce82bf 0xaa42e5865e856f 0x1b9c367824f0e86)) (q (w 0x9b409242bb8036 0x74615d80eb03a2 0x744136c0750ee9 0x96c27184f283a3) (w 0x3ac03a811b0e46 0x20bc2a485e7056e 0xfc41848b750b46 0xe544b587330ee6))) (q (q (w 0x1d0c00883670706 0x1acc154865f049e 0x53c03d82af03a2 0x128c6af805a80f7) (w 0x3ac092811b889e 0xabc184816c81d7 0x74435980a10e86 0xaa432f80eb0d9e)) (q (w 0x1ec0a7841b049e 0x3ac233873281d7 0x1c8203dc14f00f6 0x4bc36780d30236) (w 0x1acc11d83bf1bda 0xaa432f807b03a2 0xabc20187330612 0x2bb2075c24f0e86))))) (q (q (q (q (w 0x1ccc075841b06ce 0xabc12787430806 0xaa432f807b0c36 0x1acc03d815e81d7) (w 0xaa432f80eb03a2 0x1d0c07b826c80f7 0x4a42a188590c7e 0x197c127807b1b2a)) (q (w 0x100c39940eb8552 0x3da075c0eb01ef 0xaa432f80eb0142 0x197c6ca823081d7) (w 0x6c373824f01ef 0x1ec07586b30552 0x91203dc2af00ea 0x16d427984131666))) (q (q (w 0x4a42a287830f32 0x46e06d85ec81d7 0x1622094c0db052d 0x36c422415f81b6) (w 0x74606d851a82db 0x372118c0db08f9 0x36c1d040dd81b6 0x96e06d8cfa8477)) (q (w 0xdda0b2c0db02c9 0x36c002426d81b6 0xa5e06d83ce800b 0x1520edc0db03b5) (w 0x9446ae405581b6 0x8ac40240db9aca 0x7e609181f884a3 0x28a020c4050081)))) (q (q (q (w 0x22439540a38036 0xde1a480368113 0xaa6050882b1369 0x152157c401177d) (w 0x7440b64055841e 0x8640388b2e856f 0x2ba215dc6810bae 0xb0e6c282bd82e6)) (q (w 0x1d9c5ca8189021d 0x53436a86d90842 0x74c1238325021f 0xb1e115801b0dda) (w 0x74c39a83430401 0x8ac163810f0593 0x44453a877a858f 0x91c06686211142))) (q (q (w 0x8041648243015a 0x74c389868f0e6a 0x14c1f9801b0dda 0x43c2028755055e) (w 0x14e16386650456 0x5ea087c20d1391 0x80a088c72706ce 0x2a5411284fd01ce)) (q (w 0xb1e014814c8487 0x8400f8bb5192d 0x2bc5268620803f 0x1dec1638a710612) (w 0x101420080750cca 0x19a010c403100a 0xb1e0bb805b0d12 0x674164c3df1105)))))) (q (q (q (w 0x1d400d80e3058e 0x2072163c01f0802 0x29c4361809f1066 0x198c432824d09a2) (w 0x6c01082c70c9a 0x100c4028405000e 0x13ac3fc8cb08043 0x299c251802900b6)) (q (w 0x1b0420188050802 0x8620280210c96 0x195c12685a514e1 0x843a486c50dbe) (w 0x101420080750036 0x3612163cac70043 0x6bc0c18dd10a46 0x38c163805b02e2))) (q (q (w 0x1d4200801b1b92 0x101443a8021003e 0x860108dd30042 0xb1e5088a711ac1) (w 0x111c22882e70249 0x841638025004e 0x195c07a821a859b 0x77461081010d8a)) (q (w 0x27d41b384150376 0x34ec2b28abb13da 0x235c0c180290432 0x112420e82cd035e) (w 0x1d400480070036 0x100c40284050802 0x9c0458021003e 0x10dc2c7004a)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,120409006768281),(1,15033811097),(2,17531416862474357566423046),(6,328071584858098060379814414612050560008306),(11,139102583791803),(12,14362787926),(13,1581239),(15,12282093703),(16,1117016415129755783),(17,12987642871351694524513),(20,1058472921126355058),(21,100611824025647),(22,15503450227),(23,8892199939422901493913),(24,14362001455),(26,20771459326486016481161409988254851098),(27,8701708382996231959396763923308599),(28,37783175050993312446734415),(29,131957100593242),(30,9150643509288452087928),(31,96768768655499),(32,123707944304754),(33,127004264570995),(34,123707273224246),(35,554663031141406837847166861343),(38,105565331382361),(41,1135009922716500082),(42,3122269041077113403329975746874620415483920390),(44,8634089641975949262962),(45,1425454),(46,828762948562706567),(47,247616118444883903609112182790),(48,1121523313090437255),(49,846825948315481241548315213846),(50,123155973562464),(51,127005874454574),(52,7896012694752607789190),(53,396364601266266137),(54,1116995523670302840),(55,123709286932635),(56,116010826260627),(57,9298276029017134923869),(58,2072801),(59,4612122900030191558685),(61,131956496031856),(63,579425760603833660335813566555),(66,1008923974476439630),(67,8671010148973494255751),(68,6937138747480824195424324179132471),(75,1139543212648046767),(76,62480855834061017775371594760746393625),(77,69521278227975675856035919),(79,9150296712869919252510),(81,127008626892864),(82,596756922666754781139208569008),(85,1058449279075877039),(88,1135043453391888462),(90,1040432681274695794),(91,64986920965243517535568010),(92,8301904116418267545624),(93,940931153109909574209830920251),(94,963877533245440151),(95,544965794837291033),(96,1139543212648317146),(98,69823362131478281614311539),(101,1121528814138876109),(102,7158178974345475440754),(103,1135035759427330109),(104,477898052143236709364611104790),(106,1425487),(109,131953946124402),(110,15089702383366206349318),(114,1121528813870399702),(115,136904701575369),(117,20106885878558996534003890481451450390),(118,986394981559394438),(119,842259452384034894),(120,3383643),(122,1135012671697158205),(123,76171182054748609246527553),(124,37783396492984790827851801),(127,10552357351062059540511),(128,4462669911486872350414054800654482),(129,3383607),(130,128658364178552),(131,74961296887361751136976946),(133,65893541538460295594500118),(134,8486511197880870289497),(135,7626953570371634206016490975977494),(136,9298136362444313059350),(137,8855256894083166822423),(138,103366643630194),(139,36573585126071831024336951),(140,37783396411922745173434393),(141,14942407690241203429452),(144,9187523508628027203699),(146,16107970638),(148,220458792943692),(151,3394610782210705539094),(152,36573843362474465589395478),(154,3357676757270472679446),(155,623987673119747942697870286870),(157,71031291777372783742369906),(158,856729468851422489244722987090),(161,106114684543133),(162,1135039612953878729),(164,11437526309087280939033),(165,75264524660123814572974241),(166,16913350780),(170,4243016880121228550166),(173,1117021365481447511),(174,16980345017),(175,222657816199244),(176,136904701403248),(177,12618117929805699014681),(178,14351814606019314769930),(179,6288010013254819122724426576486431),(181,596757829361011390874142089307),(182,213311967363148),(183,14352026281799475060742),(188,8265010637068486033438),(189,396364601266266134),(190,1035927981665935530),(191,12618009843414642122777),(194,1621357445551800360),(198,1058448728715944075),(199,123158188712000),(200,37783396492986988307603485),(201,1121523865061122218),(203,19109802617489906538005272892369387551),(204,8523238035801391882410),(205,626472924513693461712236642456),(207,34760233285634434651316255),(209,14698365084),(210,136901748514951),(214,102814874550386),(218,1121523315372531878),(219,188574364868633),(223,16712007869),(224,136904970133618),(225,1378164162030886930),(227,123159933337714),(228,12282388594),(230,12550824050),(231,71032915140395265203363866),(232,1751918947952836614),(233,102816619585650),(234,4584366846802286467535990459908150),(235,9003006521148272238706),(237,1747451637511463003),(241,8265105218154795892800),(246,1058448728581857437),(252,981886983817388059),(253,9298212941231439978587),(257,1121531011081502914),(258,1058452027854946479),(266,864776895597092923),(269,1040455221464457351),(270,1058470171877269679),(276,9187564043226247004313),(279,10589295891696346087466),(280,4612194985114301956130),(281,616566985388495456928368402546),(283,75264635291046463315312792),(284,1099002568523849842),(285,930968390707639553604299948108),(286,9335174015815440154808),(289,1121523314500059289),(290,37481017459632092062916699),(292,8117553796212875288733),(295,16107921520),(296,14362001467),(297,41875712459469585054825261708742418511),(298,8855446079355464384624),(299,9187523507529656582328),(301,1837537374155579485),(302,1058472918307430514),(310,36271464338121268625244184),(311,2398346976348290105366),(312,129208119959666),(313,623996738956549883844738269240),(317,74962256311735310139908210),(320,15168135282),(321,1040433231030509718),(322,136904903024856),(323,2398342469450127876118),(324,9298276037806449909872),(325,124256760275058),(326,37783174906860529969782809),(331,117270416639050752291512379),(333,8523220017003560591474),(336,131956496613490),(337,16107061360),(340,3210102802481504575514),(341,1013415481824919616),(343,16913227900),(344,544971291120320537),(345,1134992873239355453),(347,30226244885662377158197254),(348,28789956634),(349,1121516168345477234),(350,1121528813870047407),(352,1053962170041901149),(353,9298280541960262770812),(354,2066283055127776673814),(355,12282151047),(356,76170370280931170084839455),(362,14630469679),(365,16107987058),(366,1058472918575931567),(369,1058467422225785007),(370,129207784546474),(371,136904835448911),(372,309521584070553912365539541018),(375,414381198799003674),(390,136904768495730),(391,1116976276981882958),(395,120410819158130),(399,120410684416114),(403,571983612963129057768741756954),(404,309519770017737215012013072406),(407,138554572243023),(408,129205704024239),(413,916113412467674390415538610231),(414,8892375600152152965314),(421,37783175050993310567456799),(426,235848935399449),(427,119861331779735),(430,14564253847),(437,14564114486),(444,1761310),(445,1121515618656944322),(446,977399330331181209),(447,12953297049),(448,1022419930287661190),(451,1040432131049119914),(453,72846451466240512276258880),(454,856757873700763987041237721114),(463,436896997912600601),(465,9150449853955188408377),(474,3793263719720637203357147699863577),(475,132504104624303),(484,14698332214),(490,824254950485975175),(491,76473228934141082649092253),(492,106114550341785),(493,4543799557759496850596632258363447),(496,981886983951990811),(497,995415927595483293),(498,1966304),(499,6937198168602709920719459677266008),(501,37782289463144991978414102),(503,55917431253058330896359446),(505,8338910223695779127410),(506,414381198799003677),(508,8671005645374336925871),(510,10551947467966604615705),(511,842273746773524594),(523,8523364137141049614489),(527,194620672491619),(528,129208120270962),(529,15705358563),(530,15436898419),(531,15705333875),(533,206716307021912),(550,71032915280006303896887410),(557,74961998034774437586477204),(561,103670001262959567227592760),(569,337599158784320569502038539822862290698354),(570,105565397712942),(573,14094409842),(576,129208119943282),(580,9335137989766931824828),(582,37783396443450693088903193),(587,623996741243946143484949684249),(588,139102986444914),(594,14352071350785258668078),(607,1917102),(610,806192165813674015),(611,134155587002482),(613,134154512908402),(620,139104933027954),(621,9150449851754554531870),(622,16712114290),(623,16376160370),(624,16980549746),(625,9150666030035837517881),(626,9298167939323516395550),(629,100617059246215),(632,74960485185550224135405628),(635,15436873807),(641,1062978720179241074),(642,846779546028187787),(648,1589839392301080632),(654,106115422740633),(655,963870386419859479),(656,1085496717511073962),(657,562985691508981786),(659,3449143),(660,3514655),(662,8892393559568301957176),(666,10551947470167238500377),(667,3547417),(672,1013428673951506525),(676,3547423),(677,9187460452737296728210),(679,14905473672996545216558),(680,846779546028261515),(681,8670992131822111547446),(682,15705227350),(684,5111781304270628294481474390442040),(686,3186995),(687,1040432681274704047),(688,2892087),(690,16443170982),(692,3547447),(694,3416379),(697,14020088512500852293692),(698,124804368777350),(703,3547457),(704,3187043),(707,123708011675801),(709,75264672184532411711291544),(712,842273745229897842),(713,6899906522572792053874),(715,9150422813660022513722),(723,309521584070549423609721593878),(724,3579082731499056414794),(727,3514715),(729,711649014735487006),(733,3514721),(734,1035908187906162790),(736,1139543212648005749),(738,990912328639266843),(739,16107970673),(742,19194372127),(745,702641815480746012),(747,136903292018802),(748,3416435),(752,8523382151539559121049),(754,128652659474566),(762,72846525446946367144100034),(764,4612208489316584456252),(765,139102986150002),(767,3383667),(770,129208120131698),(782,9187564043226247241842),(787,8338910223695510388850),(789,15939103901042480971832),(790,1058473471284658290),(794,1135026959375114318),(814,1085473625619161241),(819,1058448728514551943),(821,76473450479681262095704120),(823,74962293205216304089014365),(832,136903694671986),(835,100615582826610),(839,842274297670320242),(840,563009333223759931),(841,1589839395187032124),(842,1044962122311057582),(843,14698266777),(844,1139544862318362829),(845,1135009921911193679),(851,136904365793394),(863,9298240006267967332527),(872,124257230536818),(895,1585403418477600860),(916,8671010166015588909170),(918,842260551895662620),(920,1121525515402305711),(924,12282175635),(930,1597554),(943,136903292051570),(946,111834013960417611940257874),(948,1085473625686270105),(952,76473745632143924662911090),(956,1139547609419415666),(958,136355549806712),(959,136904365760626),(960,37782326473739374294351901),(961,3383583),(963,1445685719036280857),(964,9150593972441799458873),(965,873798944769122442),(966,238050106138649),(967,1288079525166702614),(968,86447346669393529881427990),(969,29058670648),(970,37783175050993312446734358),(972,3449209),(973,544997683224911928),(974,36574286124867380446683161),(976,1135031908989550671),(977,34760196396652087829258262),(978,4464634536726975152184),(979,2892063),(980,15168151666),(981,4464580488031405129753),(983,28186255416),(984,1058470171877130378),(986,1121528813870317682),(987,129361814882671981649944602),(988,309521584070549424160954171448),(989,1058448728514674830),(990,828762948495417479),(992,8855419025868775497821),(993,10551947485560669921311),(994,136903694753906),(995,123708011667609),(996,8670739917045080899614),(998,131956429242426),(1000,8855419042361449373723),(1001,157236270161951),(1003,11437526296992653131814),(1004,1441220604597854264),(1005,842273745968218226),(1006,2629947),(1008,4611978784842518511658),(1009,28185976854),(1010,139104396075240),(1012,1121523864993988761),(1013,8670956105778502656114),(1014,1139543212648317130),(1016,8671010163816297185394),(1018,76473745654670720167854194),(1019,1139513522008596634),(1022,136903694426226),(1025,4612231017210392879163),(1026,14362820694),(1029,981904030141407387),(1030,981864992377716826),(1031,37783211917454912755327005),(1032,1134987379708313724),(1033,37783396492987538466070557),(1034,1008886590141939808),(1035,837749804301860922),(1036,16712024297),(1037,36574286156372784414244886),(1039,37783174906860530037088278),(1040,7626810007713313096615689295036494),(1041,856730677555863145197710762062),(1044,3449175),(1046,3579060201952221806617),(1047,3383639),(1049,9150296712868308394014),(1050,819735405792378934),(1051,8671005642625087955083),(1053,9150593984536427307062),(1055,3416445),(1059,16107421726),(1062,103366643826827),(1063,436899747295928380),(1064,1058448728581857446),(1065,1062978718233223343),(1066,1085473625686343855),(1068,3416411),(1071,9335110967619747274927),(1072,9298280537558256320614),(1074,10604134430),(1075,716158662683549838),(1076,1117025214175879373),(1077,131957100298294),(1078,396364600662286361),(1079,1966127),(1080,157236269932555),(1081,7896075761092322623542),(1082,15436333086),(1083,136904298406002),(1084,15704768542),(1086,792356586808465621361402019936),(1087,8265123215508995792923),(1089,12886327360),(1090,15503745190),(1091,35737886253078),(1092,136904835317790),(1093,9187564043226314383574),(1094,15436791894),(1095,80273610948686),(1096,139104932823197),(1098,16108044391),(1099,869298093987963033),(1100,134154512982130),(1101,132505715417264),(1102,128653330079772),(1103,6040436766),(1104,1135030266030686301),(1106,287236849089221411937397956634),(1107,3039553),(1109,4612208486566060326968),(1115,12550873242),(1116,11807033228537447759978),(1117,29058392086),(1118,76473745578097979885551768),(1119,13872496542762679066649),(1120,9298275992726473170974),(1121,1121528813870317752),(1126,132506721984687),(1127,13651153631026661179442),(1129,175930249584699),(1130,4612231017210325770269),(1132,1116998270905163831),(1133,102816619479190),(1134,4464634536726975143992),(1136,3121467),(1137,129207784136843),(1142,1966177),(1145,1058448728581857422),(1150,2066283061724846440470),(1151,2066283061724846440473),(1152,4464359791307088150553),(1154,16980345011),(1155,9298194897145512566875),(1156,16980476124),(1157,11585073225236054728730),(1162,15533243974338782887992),(1168,1121520016837673154),(1169,986391134678147211),(1170,16712007896),(1171,13872496542762007986201),(1172,113643639274792352479641625),(1173,7158178969948368552070),(1180,15436529718),(1181,554662426678488026638034608276),(1183,86749614864629408065093692),(1188,29319808829440772280672285),(1189,3579078226246335963158),(1190,1288077324264357913),(1194,562985691508891670),(1199,873801142584434822),(1202,136905372786864),(1205,1013429226861772953),(1206,226507516026905),(1207,6494042135150621442182),(1210,12765709902292852490266),(1211,3579082731499056414746),(1220,1396214294534086678),(1222,10552672617331841228831),(1224,23018594326),(1225,396364601467592726),(1226,3247018808627060531226),(1229,4612208495364301086808),(1233,75264524642054433703206971),(1235,4612122915974116999197),(1236,1121530462130856089),(1239,6040502350),(1241,1044962122311319752),(1242,1288077325875011610),(1246,1040455771018903687),(1247,8670987639222433071242),(1248,34759975017706603835285526),(1255,8523413684433464967302),(1256,12765561280205473407007),(1260,129758144512075),(1264,968374537145409671),(1266,136905372827879),(1268,139104396075228),(1270,101167352135815),(1272,252231819058208793),(1273,74961665804228828026634297),(1274,1121530462734844065),(1277,1292661194280861752),(1280,391843957598208031),(1281,23689961528),(1283,139103993299149),(1284,8486524694388450672815),(1287,1022417731398590602),(1289,1121528813870121134),(1291,27716214810),(1292,35737886253082),(1293,8892393559566422908984),(1295,106115422748825),(1299,157788039290905),(1300,10552519497145680912406),(1302,75264635322574957228515506),(1303,9298280541963685781725),(1305,391848905467682847),(1307,37783212025546253091168285),(1310,12765709898993713274909),(1311,103366643630131),(1313,1139544860908806301),(1315,12618009843415447429145),(1317,55617339620467223978008607),(1319,1292596872448065618),(1324,1139532215182966941),(1326,1085494518957662409),(1329,1040455773166362759),(1331,15704997946),(1332,1080969475430596747),(1334,1085496717980950733),(1335,1425515),(1338,4464548965583463874585),(1340,157236001693727),(1342,1585335794821431325),(1344,1116998272918601785),(1345,12550750362),(1348,37782289539703984942719001),(1354,1121515617918664857),(1355,136905372786904),(1356,136905372664009),(1357,132506923630797),(1358,75264524660127114718798018),(1359,1585333595798208599),(1360,139104597278907),(1361,139104932823227),(1365,102816619405466),(1366,4612122918174683832379),(1367,4464548965585007419447),(1373,136903694672038),(1374,227052842377241),(1375,6510297118),(1378,7932973751190168879238),(1379,1884207),(1385,76473745654670719161221198),(1391,35063091916325800731099158),(1393,12618090910408166268950),(1394,12618090910408166268998),(1395,37783396492985339442855992),(1396,1121528813870047398),(1398,4243161012903637934105),(1399,544971291120312342),(1400,544983388029968409),(1402,27808651527886044909617183),(1403,139104932790456),(1404,139104932823228),(1405,963857191877664907),(1406,284752808613717738307371589657),(1413,12214607926),(1414,15033876534),(1415,15704965174),(1416,64684320575458384909893778),(1417,1049458024417689794),(1419,1116992768381034553),(1420,1116992773347090489),(1421,1058448728716075162),(1422,995398333932773533),(1424,36574249060222102396944409),(1427,1013431425616593053),(1433,1585335794821455960),(1435,75264524660127665011499202),(1437,309521584070549423609117614102),(1438,2213875024314985824278),(1439,10552654605134502756383),(1440,571996609764109550677930729494),(1441,873796744135131270),(1445,1121528813870129327),(1446,1040432681274695830),(1447,35737819144217),(1449,76473561110659443088392348),(1451,11437499272096421175334),(1454,1878064273109434418),(1459,103916398821404),(1461,16107651130),(1463,131956429209654),(1464,1139531664621789354),(1466,12617969311018801094687),(1470,12483043386),(1471,7158183480145401471146),(1472,824256600088977543),(1476,37783396492986989851140125),(1477,9298140900131283918875),(1478,15033958464),(1479,1040455773099180166),(1482,12550873258),(1484,995415378779332754),(1488,1040455772025577647),(1492,131951194357894),(1496,1008923976825790611),(1497,10552519480646496935958),(1499,8264979100320718872634),(1501,9187564043226314096814),(1505,14630527066),(1506,1135026963334570077),(1511,15033630744),(1513,123155503505432),(1515,8670987648018593210506),(1516,1058470170803527855),(1517,131951864963100),(1518,8855446079355061403737),(1519,70125962426643834552836167),(1520,16107913306),(1526,136905372803119),(1529,1053944579198673062),(1536,136904768413846),(1539,1117015867252736089),(1540,1139544862318485692),(1547,37783212025555599678210098),(1554,134705946517679),(1557,8117486230121018007700),(1559,1008925627905581208),(1562,101167351980179),(1564,12765664862997775466522),(1566,16107962481),(1568,12802603403636021887036),(1569,1121530462734917785),(1572,1121530463808970936),(1575,824242854582894678),(1577,3579078226249758760989),(1578,391858252256043039),(1579,292764215704543257),(1582,8043600137796039745593),(1583,15237447501882203758617),(1587,15033679902),(1589,139104396075184),(1591,309521584070549423607439925273),(1595,9150566931049000927325),(1599,9150548930945954291766),(1600,8670843516337842946223),(1602,8523413693229625106566),(1604,102816686727318),(1607,102816283967549),(1610,1134992874514653262),(1614,896264710197075993),(1615,1040432681274720431),(1617,16107970607),(1618,11437499272096421175318),(1619,1121528813870309527),(1622,981870484633411611),(1625,3039519),(1627,1121530462198112440),(1629,96768767647783),(1630,1040455769877831814),(1634,136905372786883),(1636,963870386016215063),(1637,1116998272919207993),(1642,1441187618913443865),(1643,986394433817034909),(1644,968380582781444234),(1647,134703195054263),(1650,128653061644312),(1652,9187564043226314358984),(1653,1916975),(1656,1121530462130888874),(1657,101709187899418),(1658,238050374803487),(1659,12765664863547799822362),(1662,1058470171944280203),(1663,9150548933144977547322),(1665,16644915320),(1666,1058470169058599051),(1668,8043618171438351753274),(1669,1441218405574606903),(1675,103914587496598),(1676,1121530462734844057),(1679,708177872841491411419981119575),(1680,11437274089915626496022),(1688,1013430876934217881),(1691,8634040080387332194393),(1693,12685074598),(1694,238052656554043),(1696,15705047104),(1697,136345952133207),(1699,16912449583),(1700,9187564044325288198234),(1702,10552402388157576249399),(1706,55617339773603905295310879),(1707,544983388030165023),(1708,13651113095329869389874),(1709,238050106335263),(1710,1966314),(1711,129205167055002),(1712,1884334),(1714,1966310),(1718,9187527987483609186358),(1719,15436873824),(1721,139104932790425),(1729,10552618560941367943223),(1730,16913318012),(1731,16980484143),(1733,1062978719373934731),(1734,102816619372694),(1735,132504104591520),(1736,8043744286519219970071),(1741,8634116660276856488111),(1743,128658297274458),(1744,8486484127351483146333),(1748,1917158),(1749,86445059002895919177457742),(1751,9150593984536695742522),(1752,981871590654828571),(1756,972878684850667667),(1758,34760196392146838866862102),(1764,15436824666),(1767,4464521929141889785881),(1768,15436611648),(1769,15436562490),(1773,16644882552),(1781,12765561280206010277919),(1784,571996609764109550677863374870),(1788,15705260122),(1791,126458467663951),(1796,11806479223652350386231),(1798,194072191443003),(1800,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084754 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d41178a2910e9 0x10540dd81dd0202 0x86455d89f513da 0x2400d8d3b0aca) (w 0x84202840100ea 0x22c00f81af0306 0xb1c10d8d61004a 0x7e25180668013)) (q (w 0x3632010c01b0db6 0x1c92012c009015e 0x194c30783b5034a 0x1d40128d470946) (w 0xc40108009080a 0x9620082d50806 0x9c33384270891 0x9402d88db02ee))) (q (q (w 0x21e2012c1770012 0x9dc2bb8783024e 0x842028aab01a6 0x81c1ff808b0052) (w 0x2420081770d1e 0x8600d80250082 0x846d44025958e 0x1eec2128590804f)) (q (w 0x16c0b8802717ae 0x10040048021004a 0x1a446c24007800e 0x24a2004cdd11ba6) (w 0x25da010c7930be2 0x70c07083c30972 0x14c42ae81d10252 0x15c19a80790a5e)))) (q (q (q (w 0x14ca012c0c3002a 0x22fc0fa8025157a 0x27c41aa85ef0ace 0x183a012c375011e) (w 0x1b42013c725041e 0x3430240318842 0x62c02184210a06 0x10740cf400d8096)) (q (w 0x6244e740438842 0x19e3a2801280af 0x141a03cc28f0891 0x2a5c408870f09a2) (w 0x2ea405283bf07d2 0x1be42e98401077a 0x8d406980e301ae 0x7dc2b1856d107e))) (q (q (w 0x16cc23780a108f2 0x5a40d0802d0bca 0xa642ba818300f2 0x4c148829d0526) (w 0x205c41a8067037a 0x65203cc1ef0692 0x238411a40a5937e 0x11e41e280e30a0e)) (q (w 0x11bc40688150b66 0x134420384030816 0x33143f6870f1022 0x1e440285e51752) (w 0x15d40c181bd014a 0x1e600988170522 0x1e43518ba10149 0x4c148828f0aea))))) (q (q (q (q (w 0x128c447406780ce 0x15d41478ba100b6 0x15c2f240798026 0x19c009828f0aea) (w 0x127c447405780f2 0x362a02bc0570b7a 0x125414440798316 0x4402b40a58162)) (q (w 0x8f2057c0b713c2 0x2de1358af907ee 0x157c0c581d9015d 0x11a061c38702e6) (w 0x9f43e68169049a 0x7a461284470bf2 0x1fa41b38359099e 0x25941bc84ff09f6))) (q (q (w 0x1b6a023c403080e 0x2dac12680e305de 0x3574123827d0156 0x2142080c86f00b6) (w 0x2daa094c21d087e 0x11c08081290696 0x25946ae886f00b6 0x100c2058407038e)) (q (w 0xb64136404786f2 0x27446f58413060e 0x14a42d785bb0a6a 0x60c0de82350ae2) (w 0x1c6c071817d0d4a 0x40402e8ac48203 0x374c07182ef0de2 0x2b1c02d8d0517ae)))) (q (q (q (w 0xd240238da9084a 0x100c2058407038e 0x1cfa023c4ed06f2 0x125424f874312ca) (w 0x11e20380470e2e 0x1dd431f83d70fa1 0x40624a83f505de 0xff45b583d70c65)) (q (w 0x16fc2a4860f0a6a 0xd9c1c4836b0826 0x21bc02d8d5d06f2 0x1c9c57b840717c2) (w 0x357402383790202 0x2f84437805b0abe 0x1ec2080c40712ca 0x3c008833100ce))) (q (q (w 0x16c08082950016 0x101c4b28d5d10de 0x36140608d6480cf 0x11c0338da9084a) (w 0x100c2058407038e 0x12e457a8dc8808f 0x374c12688ab0fc2 0x1ec45eb8dd10306)) (q (w 0x16c6c28d050446 0x10945638d650182 0x11c4b282071b52 0x100c20581c706f2) (w 0x6f447f4067880e 0x38c17786a50c1e 0x78411280ab16d6 0x16c6ae82070432)))))) (q (q (q (q (q (w 0x11c0338be110de 0x100c2058407038e 0x57405b404786f2 0x1bc431a863300cf) (w 0x1f0205bc3bf080e 0x1254384877500ce 0xf1c1e283bf016e 0x19e023840717c2)) (q (w 0x18d46c2849f1b41 0x4066d489e9016f 0xefc203806712ca 0xcbc31a4047808e) (w 0x18ca033cbe1078a 0x32241b5412997b6 0x16fc2bf82770416 0xd6c1c484130c1e))) (q (q (w 0x30946d4417786ce 0x1b6c0bb8a9709fa 0x5de02388ed0362 0x9dc35287870c1d) (w 0x5dc1038219044a 0x11c1bc81b10db6 0xd9c0c9419591da 0x16d4257841308d2)) (q (w 0x1a9404781270f06 0x11446758c011776 0x183c653805b158e 0x65402d8003158e) (w 0x23b41bc840305de 0x5dc6248d608327 0x22dc5b3824103be 0x34c06c82f911da)))) (q (q (q (w 0x2a5a0bbc3790326 0x38c5338193953a 0x2be43934195998a 0xe1419e81bf1346) (w 0x11c0d88a970db6 0x67e4768451198a 0x33ac54b8cc51539 0xbbc360819f00b6)) (q (w 0x5dc4768379032a 0x1b6c01a8522832b 0x38c6c281b105de 0x374c22f80c100b6) (w 0x6546d48425158e 0x102c20381c702ee 0x129c02383790806 0x64c39f403591da))) (q (q (w 0x1be46fc8717093e 0x32c2134047880e 0x2a5c1ac837b0886 0x100c2058407038e) (w 0x4040bbc451198a 0x23b40238035077e 0x5dc3a74035880e 0xd438c8d6f092a)) (q (w 0x33d42ef40358806 0x2d5a023c41d097a 0x7a42b789f30a4e 0x2040c18347046a) (w 0xd7c0b488150f62 0x11146828a63054a 0x1bf40238a5d0886 0xd43a9875509a2))))) (q (q (q (q (w 0x6f41bc873b01c6 0x27a445081ed0d8e 0x1aac20581c7077e 0x12543a784070186) (w 0x1c64251805b1ade 0x25ba040c4031c22 0x10f422082b51a0a 0x236447e41018816)) (q (w 0xd9404580a901a2 0x6f401a8379062a 0x100c2058407038e 0x71c0238a628153) (w 0xde4201840b080e 0xfc21f8d04808f 0x40405480470026 0x1bf40408453054a))) (q (q (w 0xd43a9875509a2 0x6f41bc873b01c6 0x27a445081ed0d8e 0x1aac20581c7077e) (w 0x12543a784070186 0x1c64251805b1ade 0x12ca01fc4031c22 0x240430a4047890a)) (q (w 0x6f4023803f06fa 0x22840f686c701c6 0x102c0e383bf13d2 0xd43a986fd06f2) (w 0x101c06186ab0e76 0x16c6b784950e9e 0x100c70887190946 0x9341bf86e0807f)))) (q (q (q (w 0x6f40c882e90c72 0x11c6358754808f 0x38c0de89010c2a 0x1cec1bc840b038e) (w 0x100c06186ab080e 0x18e440986e0808f 0x31ac0f682590eaa 0xfc02386c70156)) (q (w 0x102c0e380c30d56 0x16c6b780350ea6 0x1d3c2038e110946 0xfe2018719092a) (w 0x34c50c81cf0f11 0x11e37081891506 0x8443c484170c29 0x1b1c0718a19040e))) (q (q (w 0xfc0d886e1008e 0x1254251874f00b6 0x1d4c38c873b1ade 0xde420184071c22) (w 0x1e9c011403f806a 0x101c04580b3024e 0x11e01f803506f2 0x2e2a040c2831699)) (q (w 0x2cc02380231c1a 0x34ec2b28c090102 0x100c20380a302e6 0x8ac01f803506f2) (w 0x8ac17c83e08047 0x9dc17c8b16808f 0xbba054ca170aee 0x2a436d86df0716))))))) (q (q (q (q (q (q (w 0x200c6c24047808e 0x376c6e880c1016e 0x71c0238023084a 0xde4201840b080e) (w 0x202011c03f006a 0x2c5a023c173197a 0x15dc13b88b90936 0x298c0718047142e)) (q (w 0x109c6fc8da91a82 0x101c0e381b10046 0xd41bc84030816 0x2a6476803e8047) (w 0xf8415840238046 0x1a92080c22b0946 0xf8408080a31642 0x128c563860f0e4a))) (q (q (w 0x71c011805b0006 0xde4201840b080e 0xaa011c22b006a 0xf8459086a50202) (w 0xc251860f0e4a 0xae11581c700b6 0x1b6c3928dcf0c1d 0x2046b241018036)) (q (w 0x31ac0408da8824f 0x14a43db824d0e4e 0x40405981270fa6 0x8c01589af0db6) (w 0x100c1bc8035007e 0x6c1a4840b080e 0x4066cd8da88167 0x1cfc06080b705dd)))) (q (q (q (w 0x49e24f84251aca 0x49c2af8cf30145 0x8ac0e380b30202 0xd401f80230056) (w 0x102c203840306f2 0x127c061873e8167 0x2cc07183e11bf2 0xfc011802b0456)) (q (w 0x101c2018379006a 0x2fc30940b38816 0x5b205fc6a90e8e 0x22ac0b2837307a6) (w 0x1344126881f15ce 0x1b7c1068c6b1716 0x1aa40de80bf06fe 0x1cf43388be10e8e))) (q (q (w 0x38c65680df1bf2 0x1f7468541018456 0x31ac3a441279216 0x1d220bbc127049a) (w 0xdfc133863700ee 0x2fc0bb86df0ed2 0x2f843a386a9037a 0xdfc37640779bf2)) (q (w 0x2fe4f486450c42 0x19c3e08269112d 0x1862033c6e70c36 0x2fc6a0863d06fe) (w 0x1222033c3bf00ce 0x35740a6870714ba 0x102c20381c7084e 0x76a05fc49b0806))))) (q (q (q (q (w 0x14a4438817782ca 0x6461e2867d0eba 0x15c43eb8cbb0469 0x19dc0bb41938ace) (w 0x6444388c6b0eae 0x91c05f81930a52 0x19c106812711fa 0x126c24a81bd1642)) (q (w 0xf141df849f0136 0x40403b82ef078e 0xd4011802b0166 0x100c20581c706f2) (w 0x1ac2033c03f080e 0x2fe35986b913d2 0x19c681866f0ee5 0xbbc1df83c5017e))) (q (q (w 0x40424a849b00ee 0xfc011802b0166 0x100c0e38379006a 0x64a033c40b080e) (w 0x6f439286db0572 0xc1c15b40778d4a 0x81c0b481f0817f 0x91c0c1827d0352)) (q (w 0x159c2b8890b046a 0x1dc15c8177837a 0x2cc08080670d4a 0x101c0e380230056) (w 0xd41bc84030816 0x3bc1204023807e 0xde2015cb670c66 0x4ac1bc40678572)))) (q (q (q (w 0xb6416580be80ef 0x150c42c83ab0752 0x102c20381c700ee 0xf1c336871b0806) (w 0x14401f8349135e 0x81c66c8db880a3 0x252c1628367061e 0x61c4958051013a)) (q (w 0x1bc401f803506f2 0xd2401186c1135e 0x342c6a0405182d2 0x25ba03bc24704b2) (w 0x1dc5bf818700a2 0x102c531821d0e3e 0x1b0401a87250de2 0x101c033857d0046))) (q (q (w 0x96468586da80a3 0x14421380ab048e 0x100c2058407038e 0x8c36080350e4a) (w 0x36a2028c0670afa 0x1b040f7805107f2 0x72c01540518046 0x109c6d48a631256)) (q (w 0x1445b380ab16fe 0x71c01186c10de2 0x14620384030816 0x90453181cb1255) (w 0x97c2138da916fe 0x34c06c863303da 0x71c1a489af0de2 0x19e20384030816)))))) (q (q (q (q (q (w 0x5cc0c381c5015d 0x34145eb4077870e 0x1dc04ecda9084a 0x71c03380510d4a) (w 0xde4201840b080e 0x1b6a028c0230d82 0x81c108824704fa 0x1c9c05885590bf2)) (q (w 0x21bc307830f18d6 0x14402d800319d6 0x71c1a489af0e4a 0xd4201840b080e) (w 0x34c6af4051807e 0x19e251805b05de 0x18dc36f88130e91 0x98445080670d52))) (q (q (w 0x23cc01e81ed04b2 0x19e251805b0156 0x9840fd83f50c79 0xbba059c49b04be) (w 0x904069895f0582 0x2cc5bf892b0396 0x109c6fc870714c6 0xd41bc807700ce)) (q (w 0x128c02d849b007e 0x100c20581c700a2 0x101c0e3809d080e 0x128c02d84030816) (w 0x1e74304406780a2 0x4b203bc6d30b2e 0x14a417a816d02ca 0x2742be8276813b)))) (q (q (q (w 0x1aec1d187a506e6 0x1b24334807706fe 0xbbc070869d0da6 0x2761358c0880ef) (w 0x1dc26784d11716 0x1de36986c505de 0xefc1e289e90da9 0xbbc03b81f88167)) (q (w 0x374c53380c30166 0x16c0338b6b0d8a 0x101c0e380510946 0xd41bc84030816) (w 0xfa028c023007e 0x684057406785f2 0x1c9c130823f109a 0x7144f0802b11aa))) (q (q (w 0x2df4201840b038e 0x101c01f802300a2 0x6c36d80350e4a 0x91c2e0855880ef) (w 0xc3c53a82110f4a 0x16c0018ceb0c1e 0x102c20381c700ee 0xd4392803f0806)) (q (w 0x23b4033801b0db6 0x10c42124077807e 0x67422f821d0a9e 0x3bc0ee893a815f) (w 0x2ce5418b95047e 0x55c58e85191041 0x1f4064844b095a 0x24ac66c84450396))))) (q (q (q (q (w 0x71c05981a1030e 0x1bc4201840b080e 0x1f653181b10e4a 0x91c13085730e4d) (w 0x2bc2138da900fa 0xd9c1b982fd02be 0x1e642dd84130dfe 0x15e42bd857d107e)) (q (w 0x6c454086db04ee 0x2df4201840b038e 0x101c01f802300a2 0xd403387250e36) (w 0x1f605484a700ee 0x9c047894b0049 0x1f4001860f061e 0x19b439280770d4a))) (q (q (w 0xde420180670e36 0x2f0c011803f006a 0x2862013c407007e 0x2a0c06981cf18ba) (w 0x1cfc0d881890dbe 0x1d1c251849f00b6 0x1de6fc871717c2 0x16c6ae818916e1)) (q (w 0xaa03ec5191b0e 0x24142138da914c6 0x361c02d807d0906 0x18d431982630a32) (w 0xefc03b83c700ce 0x8c0288b7d004e 0x101c0e38035007e 0x8e1bc84030816)))) (q (q (q (w 0x1b4a013c78b162d 0xae06980e31556 0xd60f281d90995 0xfe24a807b1751) (w 0xc14269836915bd 0x15a44c484ca80a3 0x104c46e85bf099e 0x104c2b0814880cf)) (q (w 0x50c5f982c102d2 0x5ba03bc1b1002e 0x540c081db086a 0x179c0a48a9f09ea) (w 0x168c41785690b6a 0x28fa03dc20f02c6 0x1b043198a0101e6 0x1c64105881f134e))) (q (q (w 0x8c38a80910802 0x23e00d81b280fb 0x17dc41185410a0d 0x12ec2ee85ff0b5e) (w 0x25ac0478695083a 0x1bc40ce8ceb1536 0xc2420280750e4e 0x8c38a84010e2e)) (q (w 0x4942578479096a 0x14140138276811f 0x17f4360857f16ce 0x106c1df85070d22) (w 0x1c9c3788a9b12d6 0x1b6c257847900ea 0x53c09284b50362 0x5144d940278c66)))))))) (q (q (q (q (q (q (q (w 0x1d401184271b52 0x183c04885a68153 0x6c436d880f004e 0x194c3938125096a) (w 0x100438b8309080a 0x2c439280230e2a 0x6c441402780ea 0x3e459d86a50422)) (q (w 0x2b1c047860f0122 0x1c94058802700b6 0x101432980750e4e 0x1c5420087170612) (w 0x9e09280a90046 0x248412b81e509f1 0x1bc40548a9b004e 0x6f40fb4027824a))) (q (q (w 0x1f8c35286c10a4e 0x11a40b4801b047e 0x2b1c07281b50366 0x24940df802300b6) (w 0xefc348408f895e 0x1b040d18c2b015f 0x6c439886db02b2 0x227c2048091011e)) (q (w 0x1c9c307899b0e2e 0x9c01187150e32 0x11e44928367037e 0x337c27e40b3895e) (w 0x201437a80bf8432 0x13f2061c0230032 0x1d7c26e83b9116e 0x2f7454b810c8193)))) (q (q (q (w 0xd9c0428495093e 0x2cfa042c023180e 0xdc44a687470056 0x18a015c023100a) (w 0x20a4184813505e6 0x2442a287470e4a 0x33fc200802b06e2 0x10140118805013e)) (q (w 0x81c137402b810a 0x22c57d8b4303fe 0x16c30b832702e6 0x38c251849f049a) (w 0x184c310860f0c16 0x6c003802b0c1a 0x27c67f840100ea 0x2142028023100a))) (q (q (w 0x4d417982a88057 0x1d1c392830901c6 0x1f0c659833a80c7 0x18c1b886130c42) (w 0x27c0158c7f0a3e 0x1d42008cff100a 0xae0118085080a 0x16c070c1890331)) (q (w 0x155444680f98946 0x4060e280230e2a 0x340c39280f91bb5 0x38469b40f9838a) (w 0x127c24d805b0c2e 0x3e41b8860f0946 0x38601181c50202 0x357c01e80870701))))) (q (q (q (q (w 0x128c321805b043a 0x1c946ed83091512 0xdc43a3877b1a06 0x293a01ec0230032) (w 0x34dc10e8a79083a 0x1344251849b00b6 0x184c310860f0612 0x6404f803d0c3e)) (q (w 0x1d401580e118fe 0x8c0428401080a 0xac1b380c28057 0x1b8c6aa8dd2807b) (w 0x127c173886102e6 0x21e00d8075092a 0x1c9c3608d550db5 0x21e00d8075010e))) (q (q (w 0x2f8438b88c31bfd 0x249410c8abb010e 0x222449240878802 0x802061c405013f) (w 0x86405f81c5017a 0x21420283670046 0x2141b380c3010e 0x11446e940878056)) (q (w 0x30e205ec0e30fa2 0x150c17980bf90b2 0xc2405e894d0552 0x35245f040bd892a) (w 0x125424f8d6d017a 0xaa421c8196817b 0xc240de8ac70e3a 0x1c5c36086a508a2)))) (q (q (q (w 0x117c05e83e1024a 0x249420084051032 0x6246128cf0817b 0x16c5f6886e8187) (w 0x38649288190186 0x27c01e8087017a 0xd9c04284050056 0x186c54b8616807b)) (q (w 0xf43078495093e 0x171a015c3670056 0xa46ed403d894e 0xa444640879a06) (w 0x2d3c02240bd8aaa 0x1f1434080411ba2 0xd9c1b880870f6a 0x2f420288650542))) (q (q (w 0x186207cc0230802 0x127c24d86170052 0x21420080f90c1e 0x127c3a5402b8056) (w 0x8c016888c810b 0x436011840c81f3 0xb7402d40f981f2 0x26bc2aa888d0946)) (q (w 0x8c40280f9074a 0x4ae0168dda81f3 0x290c0dd84cf1ab1 0xefc03986430fee) (w 0x1e8c6de879101a6 0x2442a4894d0bb2 0xf9c33185a30b3a 0x8c3a987470256)))))) (q (q (q (q (q (w 0x361209ac02b01f2 0x3040a1c0b70232 0x36a46b28dd31ba2 0x6c086802d084a) (w 0x7140c64135826a 0x2b1c6d4805b17ae 0x4d4086802d084a 0x1945768658826b)) (q (w 0xac07c81350e76 0x1c941cf8662826b 0x36a41538ba082af 0x120c1a8805b084e) (w 0x25b450d882f1b0e 0x56620481570422 0x5640b2c021055d 0x56620481570422))) (q (q (w 0x21d4251808100b5 0x5640458091113e 0x8c108879b04aa 0x4d42048157074a) (w 0x63a0acc02b01f2 0x112c5ef416f8036 0x168c2f8835109ea 0x128c02d81730f26)) (q (w 0x1c646b780910422 0x5bc0ac86590ea6 0xac07c81350812 0x6ec66589f081f3) (w 0x34c36987f7002e 0x190c03989b50f1e 0x168c4a487a30a92 0x4ac1f38663012a)))) (q (q (q (w 0x6401587470d6e 0x26a095c02301f2 0x83c2ac809b893e 0x36a46b289390182) (w 0x4ac086802d084a 0x222095c0f90056 0x1964355851f1322 0x3e4015812b00ca)) (q (w 0x1ac39240898046 0xbc4416412b8cc6 0x964314869d01ae 0x128c02d885504ca) (w 0x332c352864916de 0x10240958207041e 0x8c07c80190112 0x1ac36040d78056))) (q (q (w 0x4d40aa8b0a826b 0x6404484090a3e 0x35c015802301f2 0xa9c0db817e826b) (w 0x5646f88da882b3 0x1f20c0c66b084e 0x6041578ae7048e 0x1e6c1cf82550d4a)) (q (w 0x224204812b0a3e 0xac01180f90032 0x964640418181ae 0x16c35881878362) (w 0x2dbc34f84a30936 0x335a0c7c6a50d46 0x1b6c00b8273098a 0x4d40c0818f00d6))))) (q (q (q (q (w 0x8c07c80190056 0x2bf209ac0d70112 0x19ac0b2418185e2 0x5940c3864c82cb) (w 0x128c02d81810c96 0x1944329884710f2 0x4ac06b81350c92 0x22420480190056)) (q (w 0x78a06bc0f90046 0x1e642bb892904ee 0x1b1c53c85450f06 0x1d4c355820f02aa) (w 0x102428f80d70cb2 0x8c07c80190112 0x35e2888b328113 0x16c07cc29b0c4d))) (q (q (w 0x1c9468184a30842 0x4d601181c71bb6 0x71a0b2c2110cd5 0x59415141878112) (w 0x5720b2c2110f36 0xa6c05a80351732 0x5946758da900b6 0x3e205ac02b0046)) (q (w 0x46207cc4210046 0x46636087270c6a 0x5320a1c1431ba5 0x50c07c8df900fe) (w 0x2d408c84a300b6 0x16c0b8872c82bb 0x283c56383ff0fb6 0x5960e9818d0842)))) (q (q (q (w 0x5946d4807f1bf1 0xfcc05a8053134e 0x61c0b7821102ba 0x2240158023026a) (w 0x10844de81d480a7 0x1fac0e986f503de 0x1cda03fc023100a 0x1fc44640b582ae)) (q (w 0x2d457880230aaa 0x14c204816f10ca 0x16a029c0890046 0x1c646b784a304ba) (w 0x14e04480531c22 0x30203fc4211681 0x1df46ed80b58842 0x1b4c06b877b1a06))) (q (q (w 0x2c64044802b0e8e 0x424012413580a6 0x19a436483db0c96 0xa9c03d40258d3a) (w 0x426251807b9be2 0x374c36080950842 0x8c00c869d0d92 0x1a942a980c082af)) (q (w 0x1ea0b2cb6f02bb 0x359416d886f0eae 0x8c00c81650cd6 0x574089407b8f36) (w 0x8c00c807b012a 0x42203dc02b0f36 0x50c3d0875d012a 0x35c03d86b90232))))))) (q (q (q (q (q (q (w 0x8c00c802b02ae 0x10840ac8df08213 0x1aa424f80950e7e 0x22401581090e2e) (w 0x14c58c80230032 0xc0462f4109826a 0x19e20980670b6a 0x44e1df85fb0581)) (q (w 0x2c3c089809500cd 0x37e453380d7029a 0xac58c81350212 0x8c02980190112) (w 0x1ea4018827c8213 0x16c0d88031876e 0x1df46ed84a30842 0x612089c6eb0e4a))) (q (q (w 0x8ec2e484ab0866 0x2ccc18183c302be 0x20a42da834f0826 0x15143c1882d0f32) (w 0x1a74324878f01c6 0x83c10986ad0d52 0x3ac3cc842a8233 0x3ae3c780e30a8a)) (q (w 0x4d6219843b0f55 0x7d4209801500a9 0x37c29b85690b6a 0x5fc4ca85a3105e) (w 0x1abc1388854802b 0x1a94251849f00b6 0x81c1078ccb16de 0xc202ac0530112)))) (q (q (q (w 0x1abc018c1b10842 0x1a94251849f00b6 0x249a0a1c69f16de 0x104c599842b048a) (w 0x5fc41785b50bce 0x1434116897482b3 0x20fc23c82f303e6 0x12c438e856901e2)) (q (w 0x10cc2df85b50b6e 0x2dc2468b330896 0x16c0d880971b0a 0x1fc5638d651ba2) (w 0x2540ab8159054e 0x1cfa04bc0230032 0x128c24f805b0062 0x25c38b86df17c2))) (q (q (w 0xac08980550286 0x15608480530112 0x104c1df85fb00e5 0x252c3c186430b6a) (w 0x1d1c36986630f1e 0x15140d8891480e7 0x1ac4435878f14de 0x1aa434e869f0c92)) (q (w 0x193424c84e4812f 0x6408c802501d6 0x2fca012c3bf0046 0x2d04075c8cd087e) (w 0x5453782a70362 0x1b1401d87411b3e 0x19c439e86570dbe 0x46404b8067004a))))) (q (q (q (q (w 0x224015851f00e6 0x42401180530032 0xf140a6401580aa 0x254107806700ee) (w 0x33ac5878d4100b6 0x546fc8d031aba 0x224015810900aa 0x5601180530032)) (q (w 0x1e642dd8b330131 0x376a012c57b0afa 0x9413b403b8902 0xec58c802b00f6) (w 0x960298089002a 0x1c5c24f84810e7d 0x54044802500ab 0x5341308114804b))) (q (q (w 0x19c16083c501d2 0x37e46818b0f012a 0xac58c8025030e 0x8c02980190112) (w 0x21cc34f4025802a 0x14c044814280e7 0x20dc09d4077804a 0x35946e8805b0362)) (q (w 0xa9c03f81c7158e 0x1dc04a820f02b2 0x64044802b0076 0x9400a802300a6) (w 0x1cc0b58a6e8077 0x1ce34f86b110d6 0x29bc3bd816b0ee5 0x1bac3b680170922)))) (q (q (q (w 0x350400b814c80ef 0x1dc1078067078a 0xac01d8073012a 0x8c02980190112) (w 0x15200bc025002a 0x5400b8df90112 0x11340b487f0802b 0x128c2b4805b0292)) (q (w 0xa9c0b187190b46 0x6404a8d6f00fe 0x3844355820f0046 0x22401580150ea6) (w 0x327403f401580a6 0x5a42938148802f 0x6c453c81a90a8a 0xe7c35240258312))) (q (q (w 0x102443280230032 0x1fc09a871c8077 0x29e202ac20f054e 0x6c40754073944e) (w 0x2d046ae80731a82 0x33ac02d82a71b52 0x2194035886d00aa 0x147c01d812b041e)) (q (w 0x14c00c80150812 0x15601580890046 0x6b2039c4e11541 0x1540398c9501e6) (w 0x1ac1078067077e 0xac432812b0076 0x102428f80190112 0xee0298023002a)))))) (q (q (q (q (q (w 0x83c70880171add 0xec3a986ab0cb2 0xac00a84090a3e 0x8c02980190112) (w 0x640808804802b 0x1e342d140178046 0x374201dc3e70cc6 0x7e66586db003e)) (q (w 0x192435c8c6f0c51 0x7a029c0450d52 0x24a43a4401f8422 0x1562d185f115c6) (w 0x194a033cb3b0d89 0x1ce20284a3025a 0x1524039827708e9 0x1d400f80550afe))) (q (q (w 0x100420280170076 0x6c011802b002a 0x1934419802080e7 0x6c03980910cca) (w 0x1004011803b00a6 0x5400b840500ea 0x2bbc43240218056 0x24e400d8dd100e7)) (q (w 0x1de2008029080a 0x376c03b809110c9 0x101420080210052 0x3532010c015002e) (w 0x347a03bc20f04ee 0x6c4428406780ce 0x5a403b80671b06 0x15242b48ca50292)))) (q (q (q (w 0x16c10780550afe 0x8c24b803b007a 0x25420280750802 0xac00a80170042) (w 0x25420280728077 0x12d44fd8bb280ab 0x363c0d88dd302a2 0x2194563805b004a)) (q (w 0x83c02a8dd10542 0x25401d80291bb6 0x100401580170042 0x2cea010c015080a) (w 0x1d945d04025803e 0x179c153805b0bfe 0x8c2aa403b8946 0x37e4012814c80ab))) (q (q (w 0x24443c40259a06 0x2cea012c02500cf 0x14c6fc814d041e 0x340c012801b0a3e) (w 0x101403a84010046 0x9600a802100aa 0x9400a8401010d 0x3341f58a6680a7)) (q (w 0x37e443c814d1a82 0x1642008075000e 0x34c0b34073880a 0xfac4a6810314ce) (w 0x21946a08a2712da 0x1cc0228df9029a 0x1d43a28401003e 0x9402c805500a6))))) (q (q (q (q (w 0x19c0108015080a 0x54202802100aa 0x112c45d862a803f 0xa84675805b119a) (w 0x942008b0f041e 0x147c015802100a6 0x1014011801f0036 0x10140108879002a)) (q (w 0x327c58c4015802a 0x233c27981bb040e 0x20bc02d85d90bce 0x2b8c26884a30b3a) (w 0x127c30b80290612 0x35200fc6130c3e 0xec2794021969a 0x185c01082070f72))) (q (q (w 0xac184849f09a2 0x188401186110c3e 0x127c30b4021802a 0x147c0108029004b) (w 0x1884307801f0116 0xac309810d00ea 0x5430580230c22 0x862008bce803f)) (q (w 0x149c414810f069d 0x8400f403b8f32 0xb430b401f802a 0x92010c60f093e) (w 0xbdc30d80c10842 0x183c20286150812 0x9600a801f0042 0x127c02d80f90c2d)))) (q (q (q (w 0x84204860f0946 0x2cca029c015003e 0x332c01286211406 0x102430a861300a6) (w 0xac305801f080a 0x1d45e9401f802a 0x9600a860f002a 0x21646c78a3d0171)) (q (w 0x128c2ce861b00b6 0xa41848ae3007a 0x147c206849f0c2e 0x8c308802b0c06) (w 0x184c310801f0036 0x185a012c015004a 0x127c30d805b0062 0x8430a82f70946))) (q (q (w 0x5400f8025080a 0x7c2008bd2803f 0x339400a860f002a 0x5600a860f002a) (w 0x139c1d888b7046d 0x100400a80231546 0x30bc038854a803f 0x8c34085d70432)) (q (w 0x10847084021802a 0x1dfc0e48a2c804b 0x2c4a018c21909ba 0x86461784fb062e) (w 0x1c0c34084dd0bae 0x100400a80230062 0x156022804080a7 0x32da02cc0230575))))))))) (q (q (q (q (q (q (q (q (w 0xcdc1dc839b116e 0x8c26e80c90ebe 0x1b52033c401002a 0x327a038c6c50f2a) (w 0x372034c08100d2 0x20a41a8825b055a 0x540158545127e 0x1ce0c18b3d025a)) (q (w 0x16a03bc1230219 0x27046e4407b8592 0x86403d80691ba6 0xac03b8075000e) (w 0x20140488123002a 0x1fe00a80590046 0x1aa4362820b02a9 0x21e0488aed0dbe))) (q (q (w 0xdaa044c3011325 0x132c27e81bb1a42 0x20a41a78301006a 0x5426e802b0a4e) (w 0x5341f78df8812f 0xa46248d4114ce 0x15ec13c40998542 0x374c04b820b049a)) (q (w 0x15404c8dd11b0a 0x5426e807700ea 0x201403f80870122 0x1e8a03fc02b0046) (w 0x31244374087920e 0x58464f805b19be 0x540e2803d0432 0x2f5c57d82008133)))) (q (q (q (w 0x36a4563805b0432 0x8c0e28099084a 0x1fc0918077002a 0x31242c588c28133) (w 0xac576810a8173 0x8c04c8cc90032 0x20640548d5c8133 0x2c6c40580c28193)) (q (w 0x7343af86a70846 0x1bc3af40dd8046 0x248417681bf023a 0x331430e84510832) (w 0xa43da89e5145e 0x16a037c2a100ea 0x1040378ac701ba 0x5403f809900ee))) (q (q (w 0x9342e28b3c80ff 0xcdc360818308da 0xe6c5d0849507aa 0x8dc0cd8111036a) (w 0xd7412a8d5d00d2 0x8642b28d3b1576 0x28c0b98081057a 0x20142008123002a)) (q (w 0x1f436d40698046 0x1f941b582af00d6 0xac22881bf124a 0x8c402807f002a) (w 0x6f462b86da80d7 0x9545b787cd092a 0x109c445407d8246 0x1f4228806b124a))))) (q (q (q (q (w 0x1fc200801500d2 0x1a601188050122 0x2e425a81fd011d 0x1ac57482191802) (w 0x8c40280910802 0x21bc22884a319d6 0x5403f806900b6 0x114409080e480d3)) (q (w 0xeec541406b8046 0x3574247818910a6 0x284c437407d80d6 0x384617807d00b6) (w 0x100400a8023003e 0x1ca00fc07f00d2 0x1c74336871b0122 0x29b456982af049a))) (q (q (w 0xe7c3788da9084a 0x8c44684011ade 0x1fc00f8dd11aca 0x6aa034c0150432) (w 0x11c4256805d009e 0x16c67e812300d2 0x35946d48425158e 0x5410c807f003e)) (q (w 0x13a4059839a809f 0x13ec26781df03d6 0x8640278925096a 0x542128a6d15a6) (w 0x35bc1cf86f11b52 0x3594011888d0802 0xa34352807f003e 0x29b456982af1ba6)))) (q (q (q (w 0x1bc46d48015084a 0x22342008d6f073e 0x7c6b28dd10046 0xeec5ec404f80fe) (w 0x16c027805d9abe 0x7c2128da9158e 0x17ec157401f80fe 0x15141d787d91b56)) (q (w 0xe7c10580350af6 0x384458784fb012e 0x14c40c8d4114ce 0x48c00a84dd0382) (w 0x10c400f807f0802 0x19c01188050122 0x2c4201ac01f00fe 0x175c0e48219063e))) (q (q (w 0x3352027c0150046 0x13c35280970af6 0xabc12680910246 0x35bc1cf86f10fea) (w 0x54011888d0802 0x1b02027cda91aca 0x37441cf804f00ce 0x7c01a888d1ade)) (q (w 0x7e011807f0802 0x192c324820b0301 0x128c02d806b057a 0x195400a802b108e) (w 0x193401686530046 0x1cfa01ac01f005a 0x9d201cc49f0072 0xcc2608005045a)))))) (q (q (q (q (q (w 0x291c04680930872 0x2b8c57285a919ee 0x19b444f871d0612 0x20bc07885ff0072) (w 0x104c2df85b50afe 0x19406080b71b0a 0x37446b284050812 0xac43a888d1b52)) (q (w 0x8c01a8425003e 0x8c0188018800b 0xc400a4033802a 0x82c04b87ae8063) (w 0x7046a08b0f012a 0x1401880150066 0x8c34c82328063 0xce57c84dd09be))) (q (q (w 0xcc60481e1046d 0xce00a84dd0046 0x25c05d809506d5 0x16dc2dc857f107e) (w 0x361405b84130b7e 0x8406e8dd30066 0x1014204805b1ade 0x36a46e88d65158e)) (q (w 0x8c0188875111a 0x1400f80150056 0x222459b8846800b 0x7e0648405013e) (w 0x5401182231179 0xc603886c68043 0xce18681c11031 0x1400a810d005a)))) (q (q (q (w 0xa7c25180b2806b 0x133c0ef81eb00b6 0x2d2c05c8965084e 0x8c22880e51892) (w 0x13e01080150446 0x10240278c3d04a9 0xcc0028023006a 0x1cfa019c005002a)) (q (w 0x5da01ac74b010e 0x13f46d8836b006e 0x9640f488a10062 0xac42a81b104ca) (w 0x8400a82230032 0xc600d80230a3e 0x1dd43a183290d9d 0x225435f874f0cbe))) (q (q (w 0x128402d80310926 0x64015851f006a 0x8421280230036 0x2543d187168063) (w 0x24e46c28039016e 0xac010803100ca 0x8c002801b0032 0x9940d140218066)) (q (w 0x5f4111818910aa 0x3594563805b0362 0x6c00a80211b52 0x3582010c033000a) (w 0xafc22c823310aa 0xc341118c2f09be 0x5401187c509ba 0xc60108033000a))))) (q (q (q (q (w 0x226c1cd83170995 0x6c43e284dd076e 0xc46b28ac700b6 0x5401180330042) (w 0x2cdc4614021800a 0x2bb45f0403188a2 0x6c00c802b0062 0x7c0648023000a)) (q (w 0x84200803d02c2 0x1400a8223002a 0x16c0a58d8e8057 0xac6b28031958e) (w 0x8400280150192 0xce01481048057 0xa8401980311b51 0x13b401084010056))) (q (q (w 0x2f3c002c005002a 0x114459b8a968043 0x183400a803d0c36 0x127c30b849b0c32) (w 0x1600280210c1e 0x3ec07e81750025 0xcc40368d5f0f76 0x204045817a802b)) (q (w 0x8c4028daf0d82 0x52010c0050006 0x178200ac15b06da 0x8400281c5042e) (w 0x860168023081a 0x29a46048955055d 0x1e2c2b28d3b0116 0x5cc44280050102)))) (q (q (q (w 0x8c2758b8f084e 0x84015c173000a 0x103400280030146 0x2c34010c02d0046) (w 0x36bc0bd86c08063 0xec3d740338142 0x2840bd87251502 0x1b6a01ac0230032)) (q (w 0xc00a803502f6 0x284016840d000a 0x8c01080190062 0x846a18018806b) (w 0x5ec08340378046 0xee0de80190142 0xb401a8033006e 0x8c01080190062))) (q (q (w 0x1b843c488868067 0x6401880a10066 0x29a2010c0230042 0x327c4428b43057a) (w 0x87c0b98061169a 0xd9c54b4031800a 0x28424a817b0d9e 0x8c00c869d0d82)) (q (w 0x125454b824e8067 0xde0618284806b 0xd3c31983010491 0xabc41485b514fa) (w 0xb8c16785450f06 0x3572027ca7910be 0x13c029c42719d2 0xdac0bd86f1152a))))))) (q (q (q (q (q (q (w 0x1401b8367072e 0x1a9201bc0230032 0xda01ac36b006a 0x6401980350142) (w 0x28a018c0230062 0x103400280030056 0x305a015c02d0046 0x8242c08231083e)) (q (w 0x133c126881f02da 0x90c27e82af05ae 0x10c400282251ae6 0x117c54b8721037a) (w 0x284378866d0e36 0xce142802304a2 0x8c128836706d2 0xabc0288032806b))) (q (q (w 0x2840de80051ae6 0xaba019c02304a2 0x12142528909052e 0x10c4001819d094e) (w 0x1bc454a845f0e36 0xf8c01a83e5000a 0x6f41438633072e 0x103401982510142)) (q (w 0x14378802d0046 0x1a94019839700a6 0xc401582f90db6 0x8c20680050006) (w 0x2a52015c021005a 0x12543a78a970196 0xac37e87191c22 0xb463380050042)))) (q (q (q (w 0x20146278d8c8043 0x4ba015c0050046 0x2964448402d81b2 0x8c01580188063) (w 0xce3c580048057 0xd6212805d16f9 0x44148805708ed 0x1427580330023)) (q (w 0xec49c403399fa 0xd40198ddb06da 0x48c2068cfd0056 0xc01084250046) (w 0xae0108d6f000a 0x2a5427e8a990405 0xd600286f1044a 0xd2005c00b0021))) (q (q (w 0x10340158a6d09ee 0x8421280230246 0x2284004401187ca 0x11c409f84790282) (w 0xc025818b11c6 0x26011840d000a 0x1ce40048253111d 0x109420680c1015a)) (q (w 0x13ac01188050042 0xc01980050006 0x260108425000a 0x26c3928a810ab1) (w 0x8c206804d0182 0x35bc01084250012 0x102443a40098042 0x4401080090057))))) (q (q (q (q (w 0x223c0c582e48013 0xe40424033806a 0x77c4d483670066 0x2b41618201186a) (w 0x14001821f09d6 0x304011840d100a 0x27642d44033884a 0xd431a8309090a)) (q (w 0x1094060809b0e2e 0x1346b78023100a 0x8c010840d0066 0x84008802b0012) (w 0x1410e80028013 0x14001800900ba 0x846b28021084a 0x4605089c08013))) (q (q (w 0x2600480211b51 0x2f5c0e288e31635 0x8a426d40218802 0xe5454b402b840e) (w 0x39c593841a8067 0x150a01ac005072a 0x173420e81bb16ba 0x85c040804703fe)) (q (w 0xde002800702e6 0x1d439384a300b6 0x1a6c54140398012 0xbcc61c813701a6) (w 0x151442c882906a6 0x1ae44c680a10a86 0x100403a87270072 0xe600b83090012)))) (q (q (q (w 0x2aaa01bc0370011 0x2c4407863301de 0x1ec251802708a2 0x100401b805b1106) (w 0xe400b830900ea 0x29a201bc009000e 0x21bc01f805b02e6 0x240038037024a)) (q (w 0x31dc050802c806f 0x3fa016c6b70c86 0x134425d85df0a92 0x2fa01dc309005a) (w 0x357c2a182f301a6 0xc24369812d18aa 0xfe05084a300b6 0x12ec023cd5b0bbd))) (q (q (w 0x114021803f09a2 0x24200841d0076 0xdc01c80170612 0x46c0088628807f) (w 0x461e583cd1a12 0x170c0088c4119ed 0x7e407a8429083e 0x46184802d0076)) (q (w 0xb605080630da5 0xcec35d83a3110d 0x114050802d008e 0x1d401f821d0022) (w 0x10c400b80090802 0x16c01b803908be 0x2400280330946 0xacc1f68d308023)))))) (q (q (q (q (q (w 0x4c427885f506ce 0x2a0405887250a5a 0x1a9422584510142 0x4437886db004e) (w 0xc240048075000a 0x1b9a008c037002e 0xf435980a1110e 0xd2013c0170012)) (q (w 0x9c27180f7029e 0xdc00887090dce 0x101403a8401000a 0x3212008c009007a) (w 0x312013c023000e 0x206c53384ad02d2 0x284106881f0a5a 0x13442258027161e))) (q (q (w 0x3574681805b0152 0x324675814d1a82 0x1d40118011084e 0x292a008c0170012) (w 0x846e9824d042e 0x1d46c28425000a 0x36a4563805b1ba2 0x18a2010c0090022)) (q (w 0x2e24093802d808a 0x22940164035849a 0x89468c84cf101e 0x38c12680351bb6) (w 0x16c010821d1ba6 0x2b1c6d48d851ba2 0x141848011084a 0x5c00480750802)))) (q (q (q (w 0x12f445388d28023 0x15440dd84d10d8a 0x327c69d841d0e8e 0x5cc01382bd0f16) (w 0x1be436f8005042e 0x127c39f80750e92 0x2f8438b84a300b6 0x1d1a010c0090802)) (q (w 0x28cc103820d0452 0x127c39f80210d52 0x4436f8be10e2e 0x5c0048401000a) (w 0x177c69e864a8023 0x107469d84bb0aa2 0x143c5802702e6 0x195c18486650c9a))) (q (q (w 0x194400f88c1002e 0x194c251805b00ea 0x101400888750802 0x1f2464740218012) (w 0xcec28481bb0c96 0x15e42ff883f119e 0x14b423c82770aee 0x1401086490056)) (q (w 0x199443c864d10ea 0x5c32b8309108e 0x194400f88c10cc6 0x194c25180750802) (w 0x2600484050022 0x20ec6358bc512ed 0x6c00c83090d56 0x4ba008c0230012))))) (q (q (q (q (w 0x4405080d1176e 0x2400d80190612 0x1b12008c1f90046 0x443548d9101a2) (w 0x6c4102800103f2 0x14011837f1696 0x12000c0090036 0x41f2401186fe)) (q (w 0x140a98d8e8003 0x1dd451b86ce802f 0xf45f080a50252 0x642c381e91886) (w 0x1403a80230036 0x442008009002e 0x1200fc0010012 0x24000801f0f8e))) (q (q (w 0x2400881a28003 0xf9400480050cba 0x5c6ae401f80ee 0x60048001003e) (w 0x2c43608a370e4d 0xdfc25187170c66 0x8c00d80190066 0x1d434b800900b6)) (q (w 0x328c00280010006 0x14000800300b6 0x400483d9143e 0xdfc0d14001800a) (w 0x140048077003f 0x109402e8da88043 0x8403b80050006 0x5c6b240218002)))) (q (q (q (w 0x358401080090002 0x35cc33140018002 0x314c332836706da 0xc240de83c70f02) (w 0x195c324864b0c46 0x8c00d80190cb2 0x14004837f0002 0x8601783e48037)) (q (w 0xc00482210036 0x14004801f000a 0x6c28e80048037 0x21e200fc10d0012) (w 0x102412c81790156 0x14001801b003e 0x211a00dc0010012 0x2400d8405002e))) (q (q (w 0x432980d50002 0x7fa000c01b080a 0x140b982170392 0x137462440098002) (w 0x6e0008005044a 0x2dd40fa801d00bd 0xf4c06f810306a2 0x45c137857708c6)) (q (w 0x76106824d1c12 0x13ec21f81b917e5 0x137411281c10472 0xc000801b0ffa) (w 0x405a401f800a 0x854125889c804f 0x299c68182c1022e 0x9c015cd41161e)))))))) (q (q (w 0xc0048023100a 0xa2c277402d800a 0xa9c316844b08e6 0x1134180813d069a) (w 0x3c43cc84210c0a 0x16d42dc802b105e 0x1d1401688a10826 0x13401188050002)) (w 0x43400280030012 0x57 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,115),(1,15033811097),(2,152),(3,15100993671),(4,15503646895),(5,129207784464522),(6,72846451641923783126884491),(8,1581213),(10,5030609577711690525418784377479255),(11,132506252222639),(12,14362787926),(13,16712081639),(14,1393961288191071239509044737825249472721182742),(15,9187519003381212905658),(16,8265010640916776738969),(17,215),(18,1040456323525656672),(19,1139543212648358106),(20,1058472921126355058),(21,5030634338628281024411560781774945),(24,1139547608345755805),(32,123707944304754),(38,105565331382361),(42,1013415481489375286),(44,136903828889714),(45,1425454),(55,75264155680202495414739058),(58,2072801),(60,1062978719373975691),(68,950307905725521942),(78,1139544862318485661),(87,995364244373905467),(91,1135033564565086301),(94,1013429777288020054),(102,7158178974345475440754),(103,1135035759427330109),(107,37782510941183410327478328),(109,131953946124402),(118,986394981559394438),(120,3383643),(122,1135012671697158205),(134,15034171550),(139,36573585126071831024336951),(162,1135039612953878729),(166,16913350780),(209,14698365084),(214,102814874550386),(230,12550824050),(233,102816619585650),(235,9003006521148272238706),(311,2398346976348290105366),(317,74962256311735310139908210),(320,15168135282),(336,131956496613490),(341,1013415481824919616),(343,16913227900),(365,16107987058),(427,119861331779735),(454,856757873700763987041237721114),(484,14698332214),(496,981886983951990811),(498,1966304),(501,37782289463144991978414102),(505,8338910223695779127410),(528,129208120270962),(529,15705358563),(550,71032915280006303896887410),(557,74961998034774437586477204),(573,14094409842),(576,129208119943282),(607,1917102),(611,134155587002482),(613,134154512908402),(620,139104933027954),(622,16712114290),(623,16376160370),(624,16980549746),(654,106115422740633),(656,1085496717511073962),(713,6899906522572792053874),(765,139102986150002),(770,129208120131698),(814,1085473625619161241),(832,136903694671986),(835,100615582826610),(841,1589839395187032124),(916,8671010166015588909170),(930,1597554),(952,76473745632143924662911090),(956,1139547609419415666),(965,873798944769122442),(969,29058670648),(980,15168151666),(986,1121528813870317682),(990,828762948495417479),(1005,842273745968218226),(1016,8671010163816297185394),(1022,136903694426226),(1026,14362820694),(1047,3383639),(1063,436899747295928380),(1074,10604134430),(1075,716158662683549838),(1076,1117025214175879373),(1083,136904298406002),(1086,792356586808465621361402019936),(1087,8265123215508995792923),(1100,134154512982130),(1104,1135030266030686301),(1169,986391134678147211),(1180,15436529718),(1194,562985691508891670),(1205,1013429226861772953),(1268,139104396075228),(1283,139103993299149),(1284,8486524694388450672815),(1331,15704997946),(1334,1085496717980950733),(1345,12550750362),(1354,1121515617918664857),(1357,132506923630797),(1359,1585333595798208599),(1360,139104597278907),(1366,4612122918174683832379),(1367,4464548965585007419447),(1375,6510297118),(1379,1884207),(1413,12214607926),(1415,15704965174),(1421,1058448728716075162),(1427,1013431425616593053),(1449,76473561110659443088392348),(1472,824256600088977543),(1478,15033958464),(1496,1008923976825790611),(1540,1139544862318485692),(1554,134705946517679),(1653,1916975),(1662,1058470171944280203),(1665,16644915320),(1675,103914587496598),(1696,15705047104),(1707,544983388030165023),(1719,15436873824),(1730,16913318012),(1748,1917158),(1768,15436611648),(1769,15436562490),(1773,16644882552),(1788,15705260122),(1791,126458467663951),(1800,15705309280)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084754 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0xe3470883010c09 0x15dc43f882f01e2 0x21f438c873b0d8e 0x8c40280010056) (w 0x140018009009a 0x2abc587402b821a 0x9c1df8d411a06 0x24026802b0bf6)) (q (w 0x14001810d0002 0x4c0d38866804f 0x3422687f10e52 0x243a280050046) (w 0x83406b400d8002 0x5345878a671bf2 0x9c0068d411a06 0xac0018009009a))) (q (q (w 0x3842009c005021a 0x140018013001a 0x145a006c10d0056 0x43d484e1098e) (w 0x3600683e48027 0x400280ad0d0d 0xfec19c847a804f 0x13844f48c0910d2)) (q (w 0x45c49c402b8002 0x20146e88ddb005b 0x4340138023001a 0x3401588a101ea) (w 0xbe270809c8057 0x361405b824d0059 0x20146e88dd31bb6 0x43400680270046)))) (q (q (q (w 0x35bc000802b005e 0xf940068da9001a 0x4341108020801b 0x360028003001a) (w 0x213c6e8401f803e 0x2d4c5038247077e 0xe3c54a84230062 0x1ff4009804d072e)) (q (w 0x7c086800500b2 0x400684d909be 0x361405b8aac8027 0x1640268dd11ba6) (w 0x7c000800d021a 0x4e00f8d6f0026 0x11ec0f38357018d 0x51c113827f0ffa))) (q (q (w 0x4086800d0026 0x75c550400d800a 0x4011826109c2 0x2c3c06781168027) (w 0x10844508d411a06 0x3400082810026 0xc00480230032 0x40d64013800a)) (q (w 0x34086801301d2 0xa0400d82da8027 0x4e009800d0002 0x4e40998d17047d) (w 0x7342118b1b0312 0x43400080050502 0x14001800d0026 0x73412f8a088027))))) (q (q (q (q (w 0xa0200fc0010502 0x4c0068001004a 0x840098d6e8043 0x4c28e810c8027) (w 0x68c006c005001a 0x47c53680488027 0x33f41dc83af04f6 0x421086050f52)) (q (w 0x14041800d0006 0x340c6ab8b0e8043 0x201400088651a82 0x2400684090046) (w 0x4c01080050006 0x8400d83e48043 0x4c1f485fa8043 0x2a7a012c00d0002))) (q (q (w 0x2241de40278d26 0x9341b68027077e 0x20140068dd31bb6 0x443240278046) (w 0xb600684090057 0x8401680271ba1 0x11e46b7800d055e 0x3b404582d100f2)) (q (w 0x85c343878b0f7a 0x1d1401080050006 0x4c0068001004a 0xbe05083c8804f) (w 0x1b04392836d0039 0x2c2c17c871b0cda 0x2014016802f1ba2 0xabc01380210046)))) (q (q (q (w 0x846b7800d004a 0x2a542438770803b 0x13643bc84df072e 0x1162012c001000a) (w 0x2a540c584fb0a42 0x1a043c584dd072e 0x87c00680030002 0x3c0054027800a)) (q (w 0x84013400b852a 0x92005c00b003a 0x3e0068005044a 0xabc6e889551ba5) (w 0xbc010801d001e 0x3401188050016 0x34204800110ca 0x164a005c0211b52))) (q (q (w 0x2ec43ed400f8002 0x248c5c0800f014e 0xc000802303a6 0x1202007c00d000a) (w 0x133c44c401d8002 0x17c41a784f30602 0x8343c980218b46 0x2e345878d030142)) (q (w 0x140018001002a 0x3c0118019001a 0xe9455f800b003a 0x2c00e8e11001a) (w 0x400d80da801f 0x2c00780050006 0x2a0c1dc84ca801f 0x3400081cd184a)))))) (q (q (q (q (w 0x2c00280030312 0x36a005c00f1b52 0x4400080130cba 0xe00580050006) (w 0x2e00184050055 0x340c0a6820d07d5 0x2845338df91a82 0x1d400480550016)) (q (w 0x10040148023100a 0xa425f80010006 0x2600080030802 0x241ca87b50541) (w 0xc00280010802 0x11e4057841a8013 0x116c54d84af12d6 0x374c6c282170106))) (q (q (w 0x53c20082a11ba2 0x1d1400480050082 0x36a4000800300ea 0x37fc1f0400d8012) (w 0x934106826f07d6 0x37446e98ddb1b0a 0x3402a800b0142 0x101403a84010002)) (q (w 0x2401188050006 0x2443b80048013 0x2b1a004c0030002 0x5c02d8ceb0052) (w 0xc20080010542 0x332004c0090017 0x8c00383f3052a 0x1e00080030802)))) (q (q (w 0x106c3c983670041 0x1d146818b27041a 0x1d4014814500de 0x140a782ab0542) (w 0x10400380550142 0x100405e800b0012 0x1601180010006 0x14563801f00b5)) (q (w 0xc000800b0082 0x101400088650012 0x6 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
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
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h90 h95 h103 h123 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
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
  have u81 := (R u90 (R u82 Z903 82) 90)
  have u84 := (R u90 (R u82 Z907 82) 90)
  have u86 := (R u90 (R u82 Z910 82) 90)
  have u114 := (R u90 (R u82 Z914 82) 90)
  have u26 := (R u90 Z1288 90)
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
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2084754 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1390 u95 95) u123 123),(R u127 (R u111 Z2411 111) 127),Z3918⟩,⟨(R u90 Z495 90),(R (R Z1656 u95 95) u128 128),Z2776,Z4019⟩,⟨Z667,Z2064,(R Z3123 u128 128),Z4091⟩,⟨(R u18 (R u4 Z986 4) 18),Z2255,Z3620,(R u18 (R u4 Z986 4) 18)⟩⟩,⟨⟨(R u65 Z126 65),(R u90 Z1432 90),Z2525,Z3939⟩,⟨Z531,(R u98 Z1736 98),(R u63 (R u55 Z2824 55) 63),Z4036⟩,⟨Z723,Z2111,Z3325,(R Z4110 u103 103)⟩,⟨Z1156,Z2274,Z3722,Z1156⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),Z2630,Z3958⟩,⟨Z565,Z1852,(R (R Z2938 u59 59) u61 61),(R Z4053 u103 103)⟩,⟨Z804,(R u98 Z2158 98),Z3460,Z4128⟩,⟨(R Z1256 u26 26),Z2330,Z3765,(R Z1256 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),(R u90 Z1533 90),(R u55 Z2703 55),Z3978⟩,⟨Z633,(R u40 (R u34 Z1917 34) 40),(R u90 Z2998 90),Z4070⟩,⟨(R u18 (R u1 Z838 1) 18),(R u111 Z2209 111),Z3572,Z4154⟩,⟨(R u90 (R u82 Z1325 82) 90),Z2361,Z3847,(R u90 (R u82 Z1325 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1399,(R u127 (R u111 Z2424 111) 127),Z3924⟩,⟨(R Z507 u66 66),(R u34 (R u1 Z1666 1) 34),Z2793,Z4023⟩,⟨Z671,Z2076,(R (R Z3199 u61 61) u64 64),Z4096⟩,⟨Z1064,Z2259,Z3639,Z1064⟩⟩,⟨⟨(R u65 Z130 65),(R Z1445 u84 84),(R u34 (R u18 Z2551 18) 34),Z3944⟩,⟨Z542,Z1763,(R u55 (R u40 Z2862 40) 55),Z4040⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z2119 34),Z3337,Z4114⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2299 u47 47) u61 61),Z3733,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R (R (R Z296 u66 66) u72 72) u86 86),Z1502,(R (R Z2646 u119 119) u123 123),Z3964⟩,⟨(R Z613 u68 68),Z1867,(R (R Z2960 u123 123) u125 125),Z4057⟩,⟨Z810,Z2170,Z3467,Z4132⟩,⟨(R u90 Z1265 90),Z2335,Z3799,(R u90 Z1265 90)⟩⟩,⟨⟨(R u65 Z446 65),Z1542,Z2733,Z3985⟩,⟨Z647,(R u98 Z1948 98),(R u90 Z3007 90),Z4076⟩,⟨Z917,Z2224,Z3579,Z4158⟩,⟨(R u90 (R u82 Z1332 82) 90),Z2365,Z3859,(R u90 (R u82 Z1332 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1413,(R u40 Z2446 40),Z3929⟩,⟨Z519,(R u98 (R u65 Z1692 65) 98),(R u63 (R u55 Z2808 55) 63),Z4028⟩,⟨Z700,Z2089,Z3223,Z4101⟩,⟨(R (R Z1072 u81 81) u86 86),Z2266,Z3651,(R (R Z1072 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1470 u31 31) u61 61),Z2594,Z3948⟩,⟨Z547,Z1780,(R (R Z2907 u119 119) u128 128),Z4045⟩,⟨Z752,(R u34 Z2132 34),Z3417,Z4119⟩,⟨Z1217,(R u111 Z2306 111),Z3741,Z1217⟩⟩,⟨⟨Z406,Z1514,Z2678,Z3968⟩,⟨(R Z617 u68 68),Z1898,Z2966,Z4062⟩,⟨Z819,(R (R Z2195 u47 47) u59 59),Z3496,Z4138⟩,⟨Z1273,Z2342,Z3818,Z1273⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3997⟩,⟨Z653,(R u55 (R u40 Z1964 40) 55),(R (R Z3093 u59 59) u64 64),(R Z4080 u103 103)⟩,⟨Z960,Z2233,Z3595,Z4162⟩,⟨(R (R Z1363 u31 31) u59 59),Z2370,Z3864,(R (R Z1363 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u90 Z1424 90),(R u111 Z2468 111),Z3935⟩,⟨Z525,(R u98 Z1730 98),(R u63 (R u55 Z2817 55) 63),Z4032⟩,⟨Z718,Z2100,(R (R Z3227 u125 125) u128 128),(R Z4105 u103 103)⟩,⟨(R u18 Z1083 18),Z2270,Z3703,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z226 65),Z1479,(R u55 Z2606 55),Z3952⟩,⟨Z555,(R Z1795 u103 103),Z2922,Z4049⟩,⟨(R u111 Z763 111),(R u98 Z2148 98),Z3451,Z4123⟩,⟨(R (R (R Z1234 u72 72) u84 84) u86 86),(R u111 Z2315 111),Z3760,(R (R (R Z1234 u72 72) u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z417 1),(R u90 Z1527 90),(R (R Z2696 u84 84) u114 114),Z3972⟩,⟨Z622,(R u40 (R u34 Z1906 34) 40),Z2992,Z4066⟩,⟨(R Z828 u72 72),(R u111 Z2201 111),Z3525,Z4147⟩,⟨(R u90 (R u82 Z1316 82) 90),Z2348,Z3835,(R u90 (R u82 Z1316 82) 90)⟩⟩,⟨⟨(R (R Z484 u2 2) u26 26),(R (R (R Z1632 u16 16) u24 24) u64 64),Z2753,Z4011⟩,⟨Z660,(R u40 (R u8 Z2020 8) 40),(R (R Z3118 u123 123) u128 128),Z4084⟩,⟨(R (R Z964 u81 81) u84 84),Z2250,Z3615,Z4166⟩,⟨Z1370,Z2376,Z3874,Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z1392 u95 95) u123 123),(R u127 (R u111 Z2414 111) 127),Z3919⟩,⟨(R u90 Z497 90),(R (R Z1657 u95 95) u128 128),Z2781,Z4020⟩,⟨Z668,Z2065,Z3177,Z4092⟩,⟨Z1023,Z2256,Z3632,Z1023⟩⟩,⟨⟨(R u65 Z127 65),(R u90 Z1433 90),(R (R Z2537 u81 81) u114 114),Z3940⟩,⟨Z532,(R u98 Z1739 98),(R u63 (R u55 Z2826 55) 63),Z4037⟩,⟨Z724,Z2112,Z3327,(R Z4111 u103 103)⟩,⟨Z1158,Z2275,Z3724,Z1158⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3959⟩,⟨(R Z588 u16 16),Z1854,Z2948,Z4054⟩,⟨Z806,(R u98 Z2160 98),Z3462,Z4129⟩,⟨(R Z1260 u26 26),Z2331,Z3773,(R Z1260 u26 26)⟩⟩,⟨⟨(R u65 Z437 65),Z1536,(R u55 Z2704 55),Z3979⟩,⟨Z634,(R u98 Z1936 98),(R u90 Z3001 90),Z4073⟩,⟨(R u18 (R u1 Z840 1) 18),(R u111 Z2214 111),Z3574,Z4155⟩,⟨(R u90 (R u82 Z1328 82) 90),Z2362,Z3848,(R u90 (R u82 Z1328 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1400,(R u127 (R u111 Z2427 111) 127),Z3925⟩,⟨Z512,(R u34 (R u1 Z1668 1) 34),(R (R Z2802 u86 86) u114 114),Z4024⟩,⟨(R Z694 u16 16),Z2077,(R (R Z3200 u61 61) u64 64),Z4098⟩,⟨Z1065,Z2261,Z3641,Z1065⟩⟩,⟨⟨(R u8 (R u4 Z146 4) 8),Z1447,(R u34 (R u18 Z2557 18) 34),Z3945⟩,⟨Z543,Z1764,(R u55 (R u40 Z2865 40) 55),Z4041⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u34 Z2122 34),Z3339,Z4115⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2300 u47 47) u61 61),Z3735,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z340,Z1503,Z2647,Z3965⟩,⟨Z614,Z1872,(R (R Z2961 u123 123) u125 125),Z4059⟩,⟨Z813,Z2174,Z3488,Z4135⟩,⟨(R u90 Z1267 90),Z2337,Z3813,(R u90 Z1267 90)⟩⟩,⟨⟨(R u65 Z447 65),(R u90 Z1545 90),Z2736,Z3990⟩,⟨Z650,(R u98 Z1949 98),(R u90 Z3010 90),Z4077⟩,⟨Z934,Z2226,Z3589,Z4159⟩,⟨(R u90 (R u82 Z1334 82) 90),Z2367,Z3860,(R u90 (R u82 Z1334 82) 90)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z1414,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3930⟩,⟨Z521,(R u98 (R u65 Z1694 65) 98),(R u63 (R u55 Z2811 55) 63),Z4029⟩,⟨Z701,Z2093,(R (R Z3224 u125 125) u128 128),Z4102⟩,⟨(R (R Z1074 u81 81) u86 86),Z2267,Z3661,(R (R Z1074 u81 81) u86 86)⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1471 u31 31) u61 61),(R u55 Z2600 55),(R Z3949 u103 103)⟩,⟨Z548,Z1782,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4046⟩,⟨(R u111 Z754 111),(R u34 Z2135 34),Z3432,Z4120⟩,⟨(R (R (R Z1229 u72 72) u84 84) u86 86),Z2309,Z3756,(R (R (R Z1229 u72 72) u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z408 1),Z1515,Z2679,(R Z3969 u103 103)⟩,⟨Z618,(R Z1900 u103 103),Z2971,Z4063⟩,⟨Z822,(R (R Z2196 u47 47) u59 59),Z3498,Z4139⟩,⟨Z1274,Z2343,Z3823,Z1274⟩⟩,⟨⟨Z455,(R (R (R Z1629 u16 16) u31 31) u64 64),(R Z2749 u119 119),Z3999⟩,⟨Z654,(R u55 Z1970 55),(R (R Z3094 u59 59) u64 64),Z4081⟩,⟨Z961,Z2235,Z3596,Z4163⟩,⟨(R (R Z1364 u31 31) u59 59),Z2371,Z3866,(R (R Z1364 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1426,(R (R Z2487 u104 104) u128 128),Z3936⟩,⟨Z528,(R u98 Z1731 98),(R u63 (R u55 Z2820 55) 63),Z4033⟩,⟨Z720,Z2102,Z3317,(R Z4106 u103 103)⟩,⟨(R u18 Z1094 18),Z2271,Z3716,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1490,(R u55 Z2613 55),Z3955⟩,⟨Z558,(R u98 Z1827 98),(R (R Z2933 u59 59) u61 61),Z4050⟩,⟨(R u111 Z765 111),(R u98 Z2151 98),Z3452,Z4124⟩,⟨Z1235,(R u111 Z2317 111),Z3762,Z1235⟩⟩,⟨⟨(R u1 Z420 1),Z1529,(R (R Z2697 u84 84) u114 114),Z3975⟩,⟨Z628,(R u34 Z1910 34),Z2994,(R Z4067 u103 103)⟩,⟨(R Z829 u72 72),(R u111 Z2203 111),Z3543,Z4149⟩,⟨(R u90 (R u82 Z1319 82) 90),Z2349,Z3837,(R u90 (R u82 Z1319 82) 90)⟩⟩,⟨⟨Z486,Z1643,Z2755,Z4013⟩,⟨Z663,(R u40 (R u8 Z2021 8) 40),(R (R Z3119 u123 123) u128 128),Z4085⟩,⟨(R (R Z966 u81 81) u84 84),Z2252,Z3616,Z4167⟩,⟨Z1375,Z2377,Z3875,Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1393 u95 95) u123 123),(R u127 (R u111 Z2418 111) 127),Z3922⟩,⟨Z498,Z1659,Z2782,Z4021⟩,⟨Z669,Z2067,Z3196,Z4093⟩,⟨Z1046,Z2257,Z3633,Z1046⟩⟩,⟨⟨(R u65 Z128 65),(R u90 Z1436 90),(R (R Z2538 u81 81) u114 114),Z3941⟩,⟨Z539,(R (R u98 (R Z1745 u66 66) 98) u114 114),(R u55 Z2829 55),(R Z4038 u103 103)⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z2114,Z3328,(R Z4112 u103 103)⟩,⟨Z1161,Z2276,Z3726,Z1161⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3960⟩,⟨Z598,Z1860,Z2958,Z4055⟩,⟨Z807,(R u98 Z2161 98),Z3463,Z4130⟩,⟨(R u90 Z1262 90),Z2332,Z3774,(R u90 Z1262 90)⟩⟩,⟨⟨(R u65 Z441 65),(R u90 Z1538 90),(R u55 Z2712 55),Z3980⟩,⟨Z645,(R u98 Z1937 98),Z3003,Z4074⟩,⟨(R u18 Z890 18),(R Z2220 u123 123),Z3575,Z4156⟩,⟨(R u90 (R u82 Z1329 82) 90),Z2363,Z3854,(R u90 (R u82 Z1329 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1401,(R u111 (R Z2430 u103 103) 111),Z3927⟩,⟨Z516,(R u34 (R u1 Z1669 1) 34),(R (R Z2804 u86 86) u114 114),Z4025⟩,⟨(R (R Z695 u6 6) u16 16),Z2086,(R (R Z3201 u61 61) u64 64),Z4099⟩,⟨Z1069,Z2262,Z3642,Z1069⟩⟩,⟨⟨(R u8 (R u4 Z158 4) 8),Z1453,(R u34 (R u18 Z2560 18) 34),Z3946⟩,⟨Z544,Z1766,Z2898,Z4042⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u34 Z2126 34),Z3341,Z4116⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2302 u47 47) u61 61),Z3737,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z343,Z1504,Z2665,Z3966⟩,⟨(R Z615 u68 68),Z1875,(R (R Z2964 u123 123) u125 125),Z4060⟩,⟨Z815,(R (R Z2191 u47 47) u59 59),Z3491,Z4136⟩,⟨(R u90 Z1268 90),Z2339,Z3816,(R u90 Z1268 90)⟩⟩,⟨⟨(R u65 Z449 65),Z1606,Z2745,(R Z3993 u103 103)⟩,⟨Z651,(R u98 Z1950 98),Z3071,Z4078⟩,⟨Z935,Z2229,Z3591,Z4160⟩,⟨(R u90 Z1337 90),Z2368,Z3861,(R u90 Z1337 90)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u90 Z1421 90),(R u111 Z2462 111),Z3931⟩,⟨Z522,(R u98 (R u65 Z1695 65) 98),(R u63 (R u55 Z2814 55) 63),Z4030⟩,⟨Z704,Z2094,(R (R Z3225 u125 125) u128 128),(R Z4103 u103 103)⟩,⟨(R Z1075 u81 81),Z2268,Z3670,(R Z1075 u81 81)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z1473 u31 31) u61 61),(R u55 Z2601 55),Z3950⟩,⟨Z550,Z1792,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4047⟩,⟨(R u111 Z757 111),(R u34 Z2137 34),Z3434,Z4121⟩,⟨(R (R (R Z1231 u72 72) u84 84) u86 86),Z2311,Z3758,(R (R (R Z1231 u72 72) u84 84) u86 86)⟩⟩,⟨⟨(R u1 Z411 1),Z1516,Z2681,Z3970⟩,⟨Z620,(R Z1901 u103 103),(R Z2989 u26 26),Z4064⟩,⟨(R Z825 u72 72),(R u111 Z2197 111),Z3505,Z4140⟩,⟨Z1277,Z2344,Z3824,Z1277⟩⟩,⟨⟨Z459,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z4005⟩,⟨Z656,(R u40 Z2013 40),(R (R Z3096 u59 59) u64 64),Z4082⟩,⟨Z962,Z2242,Z3613,Z4164⟩,⟨(R (R Z1366 u31 31) u59 59),Z2374,Z3868,(R (R Z1366 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1427,Z2488,Z3937⟩,⟨Z529,(R u98 Z1732 98),(R u63 (R u55 Z2821 55) 63),Z4034⟩,⟨Z721,Z2106,Z3318,(R Z4108 u103 103)⟩,⟨Z1129,Z2272,Z3718,Z1129⟩⟩,⟨⟨(R u65 Z231 65),(R Z1494 u95 95),Z2623,Z3956⟩,⟨Z560,(R u98 Z1828 98),(R (R Z2934 u59 59) u61 61),Z4051⟩,⟨(R u111 Z768 111),(R u98 Z2154 98),Z3456,Z4125⟩,⟨Z1248,(R Z2327 u125 125),Z3763,Z1248⟩⟩,⟨⟨(R u1 Z421 1),Z1530,(R (R Z2699 u84 84) u114 114),Z3976⟩,⟨Z630,(R u34 Z1911 34),(R u90 Z2995 90),Z4068⟩,⟨(R u18 (R u1 Z833 1) 18),Z2205,Z3553,Z4151⟩,⟨(R u90 (R u82 Z1322 82) 90),Z2356,Z3840,(R u90 (R u82 Z1322 82) 90)⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z1654 u95 95) u128 128),Z2767,Z4015⟩,⟨Z664,(R u40 (R u8 Z2026 8) 40),(R (R Z3120 u123 123) u128 128),Z4086⟩,⟨(R (R Z967 u81 81) u84 84),Z2253,Z3618,(R (R Z967 u81 81) u84 84)⟩,⟨Z1381,Z2378,Z3879,Z1381⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1394,(R u127 (R u111 Z2420 111) 127),Z3923⟩,⟨(R u90 Z501 90),(R u34 (R u1 Z1663 1) 34),Z2787,(R Z4022 u103 103)⟩,⟨Z670,Z2070,(R (R Z3198 u61 61) u64 64),Z4094⟩,⟨Z1063,Z2258,Z3637,Z1063⟩⟩,⟨⟨(R u65 Z129 65),Z1439,(R (R Z2539 u81 81) u114 114),Z3943⟩,⟨Z541,Z1746,Z2859,Z4039⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z2117,Z3333,(R Z4113 u103 103)⟩,⟨Z1167,(R (R Z2297 u47 47) u61 61),Z3730,Z1167⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R (R Z2645 u119 119) u123 123),Z3963⟩,⟨(R Z612 u68 68),Z1866,(R (R Z2959 u123 123) u125 125),Z4056⟩,⟨Z809,Z2166,Z3465,Z4131⟩,⟨(R u90 Z1264 90),Z2333,Z3793,(R u90 Z1264 90)⟩⟩,⟨⟨(R u65 Z443 65),(R u90 Z1539 90),(R u55 Z2716 55),Z3981⟩,⟨Z646,(R u98 Z1938 98),(R u90 Z3004 90),Z4075⟩,⟨(R (R u18 (R Z900 u2 2) 18) u26 26),Z2223,Z3578,Z4157⟩,⟨(R u90 (R u82 Z1331 82) 90),Z2364,Z3858,(R u90 (R u82 Z1331 82) 90)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1404,Z2435,(R Z3928 u103 103)⟩,⟨Z518,(R u98 (R u65 Z1689 65) 98),(R (R Z2805 u86 86) u114 114),Z4026⟩,⟨Z698,Z2088,Z3220,Z4100⟩,⟨(R (R Z1070 u81 81) u86 86),Z2265,Z3644,(R (R Z1070 u81 81) u86 86)⟩⟩,⟨⟨Z194,(R (R Z1469 u31 31) u61 61),(R u34 (R u18 Z2561 18) 34),Z3947⟩,⟨Z546,(R Z1769 u36 36),(R (R (R Z2906 u104 104) u119 119) u128 128),Z4044⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u34 Z2131 34),Z3412,Z4118⟩,⟨(R (R Z1181 u95 95) u119 119),(R u111 Z2303 111),Z3739,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z1510,(R Z2670 u36 36),Z3967⟩,⟨(R Z616 u68 68),Z1886,Z2965,Z4061⟩,⟨Z816,(R (R Z2193 u47 47) u59 59),Z3495,Z4137⟩,⟨(R u90 Z1271 90),Z2341,Z3817,(R u90 Z1271 90)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R Z2747 u119 119) u125 125),Z3995⟩,⟨Z652,(R u55 (R u40 Z1961 40) 55),(R (R Z3092 u59 59) u64 64),(R Z4079 u103 103)⟩,⟨Z940,Z2230,Z3593,Z4161⟩,⟨Z1341,Z2369,Z3863,Z1341⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u90 Z1423 90),(R u111 Z2465 111),Z3934⟩,⟨Z524,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u55 Z2815 55) 63),Z4031⟩,⟨Z713,Z2096,(R (R Z3226 u125 125) u128 128),(R Z4104 u103 103)⟩,⟨(R u18 Z1081 18),Z2269,Z3697,(R u18 Z1081 18)⟩⟩,⟨⟨(R u65 Z225 65),Z1478,Z2604,Z3951⟩,⟨Z554,(R Z1794 u103 103),Z2912,Z4048⟩,⟨(R u111 Z759 111),(R u98 Z2145 98),Z3439,Z4122⟩,⟨(R (R Z1233 u72 72) u84 84),(R u111 Z2313 111),Z3759,(R (R Z1233 u72 72) u84 84)⟩⟩,⟨⟨(R u1 Z414 1),Z1520,Z2690,Z3971⟩,⟨Z621,Z1905,(R Z2990 u26 26),Z4065⟩,⟨(R Z827 u72 72),Z2200,Z3524,Z4145⟩,⟨Z1280,Z2345,Z3833,Z1280⟩⟩,⟨⟨(R (R Z483 u2 2) u26 26),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R Z2752 u119 119) u125 125),Z4009⟩,⟨Z658,(R u40 Z2019 40),Z3111,Z4083⟩,⟨Z963,(R Z2247 u36 36),Z3614,Z4165⟩,⟨(R (R Z1367 u31 31) u59 59),Z2375,Z3873,(R (R Z1367 u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1430,Z2511,Z3938⟩,⟨Z530,(R u98 Z1735 98),(R u63 (R u55 Z2823 55) 63),Z4035⟩,⟨Z722,Z2109,Z3323,(R Z4109 u103 103)⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2273,Z3719,(R (R (R Z1150 u7 7) u24 24) u31 31)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),Z2624,Z3957⟩,⟨Z564,(R u98 Z1839 98),(R (R Z2935 u59 59) u61 61),Z4052⟩,⟨(R Z771 u95 95),(R u98 Z2157 98),Z3458,Z4127⟩,⟨Z1251,Z2329,Z3764,Z1251⟩⟩,⟨⟨(R u1 Z424 1),(R u90 Z1532 90),Z2700,Z3977⟩,⟨Z632,(R u40 (R u34 Z1916 34) 40),Z2997,Z4069⟩,⟨(R u18 (R u1 Z836 1) 18),(R u111 Z2207 111),Z3559,Z4153⟩,⟨(R u90 (R u82 Z1323 82) 90),Z2358,Z3841,(R u90 (R u82 Z1323 82) 90)⟩⟩,⟨⟨Z489,(R (R Z1655 u95 95) u128 128),Z2768,Z4017⟩,⟨Z666,(R u40 (R u8 Z2031 8) 40),(R (R Z3122 u123 123) u128 128),Z4089⟩,⟨(R u18 Z985 18),Z2254,Z3619,(R u18 Z985 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z2379,Z3881,(R (R Z1389 u95 95) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
