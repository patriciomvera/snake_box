import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2577747 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 175926223011896) (lf 134156727894194) (lf 12214640694)) (node (lf 87421510402190) (lf 6510207053) (lf 3326245) (lf 126458467762266)) (node (lf 15906218155) (lf 12765570287955625001034) (lf 3539303) (lf 15906218155)) (node (lf 66524816023577) (lf 893029) (lf 126454307012636) (lf 66524816023577))) (node (node (lf 47830836387863) (lf 1745091) (lf 66527500640313) (lf 133053390143546)) (node (lf 434217) (lf 1089988771796639938) (lf 3522875) (lf 16108003440)) (node (lf 106114751783081) (lf 53332555816989) (lf 3424627) (lf 106114751783081)) (node (lf 33539064422427) (lf 1908841) (lf 10604027934) (lf 33539064422427))) (node (node (lf 1269787) (lf 1035941177416278210) (lf 25636356158) (lf 14362001475)) (node (lf 127005875314855) (lf 12617996333166656897094) (lf 3440975) (lf 133057014022256)) (node (lf 7852204085) (lf 121510733389981) (lf 3539325) (lf 7852204085)) (node (lf 35738222026781) (lf 130307900137643) (lf 13825761358) (lf 35738222026781))) (node (node (lf 119857371906203) (lf 7315497035) (lf 3449251) (lf 119860592590926)) (node (lf 58827831877675) (lf 66526426882073) (lf 3539291) (lf 58827831877675)) (node (lf 101717107859607) (lf 1843297) (lf 128653061865496) (lf 101717107859607)) (node (lf 4362592315) (lf 9298240007367613317292) (lf 16912769148) (lf 4362592315)))) (node (node (node (lf 2885902347) (lf 1597507) (lf 68727597867123) (lf 136351656640566)) (node (lf 123705863954585) (lf 7584096333) (lf 3408175) (lf 136354072559706)) (node (lf 1360121175480811558) (lf 121510733439179) (lf 3359083) (lf 1360121175480811558)) (node (lf 106115288719513) (lf 1941733) (lf 136349911810076) (lf 106115288719513))) (node (node (lf 47830836371463) (lf 1745101) (lf 1693419987324829752) (lf 113262583201856)) (node (lf 1482915) (lf 6241853525) (lf 3440961) (lf 16644874360)) (node (lf 1466419) (lf 68725987057749) (lf 3252619) (lf 1466419)) (node (lf 11584834533905444192282) (lf 13282196222757368004648) (lf 133051511095326) (lf 11584834533905444192282))) (node (node (lf 32437673615379) (lf 15638143177) (lf 2072769) (lf 1597541)) (node (lf 1035927981128999074) (lf 119311441748167) (lf 3195219) (lf 138554706460786)) (node (lf 12685090997) (lf 9298167940976408625308) (lf 3441023) (lf 12685090997)) (node (lf 68723570860061) (lf 129207784521898) (lf 15033172003) (lf 68723570860061))) (node (node (lf 1302559) (lf 14832738507) (lf 3383707) (lf 133054732320846)) (node (lf 129205167038635) (lf 123709622509781) (lf 3375457) (lf 129205167038635)) (node (lf 101167352135830) (lf 15101272225) (lf 138548666662936) (lf 101167352135830)) (node (lf 4228341815) (lf 16175145137) (lf 123156980039726) (lf 4228341815)))) (node (node (node (lf 113811198828687) (lf 811075) (lf 112434676557187076642734132) (lf 113262180548666)) (node (lf 319523) (lf 63228026216531) (lf 3326259) (lf 128657893703776)) (node (lf 97318524477583) (lf 990912328639266970) (lf 3244397) (lf 97318524477583)) (node (lf 106115288703129) (lf 1612345848116297766) (lf 100066161770526) (lf 106115288703129))) (node (node (lf 118209782161559) (lf 1630279) (lf 2072701) (lf 12885729344)) (node (lf 1026919682631073954) (lf 16443416787) (lf 3547567) (lf 131956831289446)) (node (lf 102816619602099) (lf 105181121517887267174711324) (lf 3449251) (lf 102816619602099)) (node (lf 846779546229620890) (lf 136904835915945) (lf 12214255651) (lf 846779546229620890))) (node (node (lf 50031738740763) (lf 99739700883462732043010058) (lf 1974497) (lf 15705071722)) (node (lf 11879653543) (lf 972895731106496662) (lf 3473751) (lf 11879653543)) (node (lf 31339772796967) (lf 6510338079) (lf 85772107743256) (lf 31339772796967)) (node (lf 106115557187765) (lf 68727060930637) (lf 15435874339) (lf 106115557187765))) (node (node (lf 10551960982613777399830) (lf 1695823) (lf 3440927) (lf 14362124374)) (node (lf 1053944578930204834) (lf 123709622509721) (lf 3514795) (lf 1053944578930204834)) (node (lf 35737953558581) (lf 106993846205060452603936802) (lf 10469531676) (lf 35737953558581)) (node (lf 4228309023) (lf 64329148424243) (lf 102266795671606) (lf 4228309023)))) (node (node (node (lf 15944596496403) (lf 1859779) (lf 2039929) (lf 12483076154)) (node (lf 1368227) (lf 133605092925651) (lf 3522871) (lf 15436914790)) (node (lf 96768768655502) (lf 1810525) (lf 3457393) (lf 96768768655502)) (node (lf 9150449853405299277976) (lf 127558852821190) (lf 113260301500446) (lf 9150449853405299277976))) (node (node (lf 117659959230615) (lf 127007486189767) (lf 1711436585662906428) (lf 133053792796736)) (node (lf 56628540203047) (lf 1761367) (lf 3293509) (lf 131957099724906)) (node (lf 1089971177462849698) (lf 123709890977949) (lf 3375485) (lf 1089971177462849698)) (node (lf 102816283967642) (lf 59930565173323) (lf 12886237248) (lf 102816283967642))) (node (node (lf 120407194837147) (lf 981897982156300482) (lf 3162371) (lf 16643981379)) (node (lf 15637815465) (lf 1777753) (lf 3391835) (lf 15637815465)) (node (lf 11437260579666835849238) (lf 6376054863) (lf 105563317338136) (lf 11437260579666835849238)) (node (lf 139100906021037) (lf 110016824881924623227781164) (lf 16241680498) (lf 139100906021037))) (node (node (lf 87421577519247) (lf 113813011087502) (lf 3178789) (lf 136353804124246)) (node (lf 7315365933) (lf 123709622395033) (lf 3359079) (lf 7315365933)) (node (lf 66524279136281) (lf 8929260084949279064226) (lf 119857237147676) (lf 66524279136281)) (node (lf 1441187619047702584) (lf 1666395641519685682) (lf 113261912113206) (lf 1441187619047702584))))) (node (node (node (node (lf 1589410) (lf 12953559225) (lf 134156727763122) (lf 126456051843126)) (node (lf 88521357631641) (lf 7584096335) (lf 3211559) (lf 128657491050586)) (node (lf 12685025453) (lf 12765570287955625000986) (lf 3211625) (lf 12685025453)) (node (lf 106115288719541) (lf 958565) (lf 128653330300956) (lf 106115288719541))) (node (node (lf 47832447000599) (lf 1679561) (lf 1693419988130267224) (lf 136351925076026)) (node (lf 10773348927599370633250) (lf 1089990970819895490) (lf 3350935) (lf 16241279077)) (node (lf 132503030849705) (lf 68725718605909) (lf 3506547) (lf 132503030849705)) (node (lf 11584834534455804051498) (lf 66528037642343) (lf 126454441230366) (lf 11584834534455804051498))) (node (node (lf 32437673631771) (lf 1035945575462789314) (lf 2072825) (lf 14362894422)) (node (lf 127005875364007) (lf 12617996333166656897046) (lf 3457359) (lf 136355548954736)) (node (lf 12416622771) (lf 139103053766813) (lf 3359103) (lf 12416622771)) (node (lf 68723839311931) (lf 129758144512202) (lf 14362632278) (lf 68723839311931))) (node (node (lf 10478164998020038606868) (lf 761933) (lf 3482023) (lf 123159127523406)) (node (lf 58827831894059) (lf 66526963769429) (lf 3244381) (lf 58827831894059)) (node (lf 100617327796375) (lf 1585320401457348696) (lf 131951596797976) (lf 100617327796375)) (node (lf 4362592311) (lf 1974385) (lf 102266258800686) (lf 4362592311)))) (node (node (node (lf 5033385995) (lf 581699) (lf 66528306159669) (lf 138550679928886)) (node (lf 123708011454623) (lf 794701) (lf 3457327) (lf 138553095848026)) (node (lf 166030416928810) (lf 121510733439131) (lf 3391851) (lf 166030416928810)) (node (lf 101717107875993) (lf 2007269) (lf 138548935098396) (lf 101717107875993))) (node (node (lf 47832447049751) (lf 1876173) (lf 16712114393) (lf 117660629778496)) (node (lf 1417385) (lf 7852499029) (lf 3473729) (lf 16912449637)) (node (lf 32439284441139) (lf 68725987057741) (lf 3375481) (lf 32439284441139)) (node (lf 103916399648923) (lf 13282196226605860028456) (lf 136350046027806) (lf 103916399648923))) (node (node (lf 50029859659795) (lf 1663051) (lf 2040049) (lf 1876163)) (node (lf 3825541159) (lf 119311441748119) (lf 3359063) (lf 138555109113976)) (node (lf 16443187381) (lf 6510338139) (lf 3473791) (lf 16443187381)) (node (lf 68723839311925) (lf 1941613) (lf 15033720928) (lf 68723839311925))) (node (node (lf 10551960982613777399830) (lf 15906480331) (lf 3522845) (lf 136353267253326)) (node (lf 129205167055019) (lf 136903762043093) (lf 3408225) (lf 129205167055019)) (node (lf 101167352037526) (lf 123709823844512) (lf 10940022812) (lf 101167352037526)) (node (lf 4228341807) (lf 132506990739632) (lf 131953073193006) (lf 4228341807)))) (node (node (node (lf 13825720463) (lf 1630403) (lf 136905641320629) (lf 117660227125306)) (node (lf 352291) (lf 63228026183699) (lf 3359031) (lf 131956428636256)) (node (lf 96218744414351) (lf 120960977617050) (lf 3309933) (lf 96218744414351)) (node (lf 106115288604825) (lf 1612345848116068390) (lf 102265185058846) (lf 106115288604825))) (node (node (lf 118209782210711) (lf 56630687948871) (lf 68727329366077) (lf 126456722931776)) (node (lf 1368103) (lf 14832836821) (lf 3178821) (lf 133056342933606)) (node (lf 133603213615283) (lf 123709890978005) (lf 3539321) (lf 133603213615283)) (node (lf 103366643826858) (lf 9150634525732254580904) (lf 12215148598) (lf 103366643826858))) (node (node (lf 50031738707987) (lf 120410416455883) (lf 1974465) (lf 16107044931)) (node (lf 12416524455) (lf 118761685926038) (lf 3490135) (lf 12416524455)) (node (lf 30239992635415) (lf 6376087639) (lf 10939990040) (lf 30239992635415)) (node (lf 139101174472891) (lf 68727060930605) (lf 15436374118) (lf 139101174472891))) (node (node (lf 88521357615255) (lf 1504253957890457670) (lf 3473695) (lf 126458199326806)) (node (lf 1053944579064422562) (lf 136903762043081) (lf 3539297) (lf 1053944579064422562)) (node (lf 35737953558569) (lf 106994141352965631956762658) (lf 13087506460) (lf 35737953558569)) (node (lf 4228243487) (lf 63228563054643) (lf 105565330604086) (lf 4228243487)))) (node (node (node (lf 116560313417877) (lf 1459221260487196738) (lf 66528306077785) (lf 126456320278586)) (node (lf 1400995) (lf 133605361361107) (lf 3359035) (lf 15704342629)) (node (lf 96218677297294) (lf 53332555817045) (lf 3482023) (lf 96218677297294)) (node (lf 1531963) (lf 127558852821158) (lf 117658348077086) (lf 1531963))) (node (node (lf 1253401) (lf 127008023060679) (lf 1711436585126035516) (lf 136352327729216)) (node (lf 88858040197222780681601030) (lf 52232775721043) (lf 3342661) (lf 133056611369066)) (node (lf 1089973376486105250) (lf 139103053766869) (lf 3391869) (lf 1089973376486105250)) (node (lf 1548349) (lf 1630362445917470794) (lf 1597475) (lf 1548349))) (node (node (lf 120409073885339) (lf 1053955576194228418) (lf 3187075) (lf 16644595832)) (node (lf 15637881001) (lf 66526426882133) (lf 3440987) (lf 15637881001)) (node (lf 11437260579116744491030) (lf 6376054815) (lf 13087473688) (lf 11437260579116744491030)) (node (lf 139100906021021) (lf 139104396091627) (lf 16643981347) (lf 139100906021021))) (node (node (lf 87971601793174) (lf 13893189774) (lf 3195173) (lf 138552827412566)) (node (lf 11879686315) (lf 9150593986187708924056) (lf 3408231) (lf 11879686315)) (node (lf 35737953542169) (lf 8929278099347788546210) (lf 123155772080156) (lf 35737953542169)) (node (lf 1441187619047702584) (lf 1666395090623021106) (lf 117659958689846) (lf 1441187619047702584))))) (node (node (node (node (lf 2617434119) (lf 12953526449) (lf 133605831098546) (lf 128655075131446)) (node (lf 123705863954589) (lf 794703) (lf 3162411) (lf 131956025983066)) (node (lf 15906250925) (lf 12765570287955624935450) (lf 3309929) (lf 15906250925)) (node (lf 101717107974297) (lf 1876195) (lf 131951865233436) (lf 101717107974297))) (node (node (lf 47830836371475) (lf 1745097) (lf 1693419988130267192) (lf 138550948364346)) (node (lf 1384611) (lf 1089990970954113218) (lf 3375425) (lf 16242221170)) (node (lf 132504104607919) (lf 68725718605901) (lf 3309941) (lf 132504104607919)) (node (lf 11584834534455804051482) (lf 66527500754985) (lf 128653464518686) (lf 11584834534455804051482))) (node (node (lf 50029725442067) (lf 14564270279) (lf 2072817) (lf 14631329882)) (node (lf 819750800968704162) (lf 12617996333166656798742) (lf 3490127) (lf 138554572243056)) (node (lf 12685058227) (lf 123709890928797) (lf 3383707) (lf 12685058227)) (node (lf 68723570860085) (lf 129758144512170) (lf 14630469667) (lf 68723570860085))) (node (node (lf 103914386186381) (lf 893005) (lf 3514795) (lf 15369617486)) (node (lf 90067113590792198824411146) (lf 66526426865689) (lf 3211615) (lf 90067113590792198824411146)) (node (lf 828762948696850582) (lf 15101305049) (lf 133051108442136) (lf 828762948696850582)) (node (lf 4362592303) (lf 202317723697256) (lf 105564793733166) (lf 4362592303)))) (node (node (node (lf 5033517067) (lf 614467) (lf 112434528969722038816768052) (lf 105565599039546)) (node (lf 123705863938201) (lf 925793) (lf 3522863) (lf 15033213024)) (node (lf 166030416928806) (lf 120410684874907) (lf 3457387) (lf 166030416928806)) (node (lf 136901614297257) (lf 1892455) (lf 10603487262) (lf 136901614297257))) (node (node (lf 100615985504407) (lf 1876181) (lf 16712114361) (lf 119859653066816)) (node (lf 1482921) (lf 14564368595) (lf 3506497) (lf 16913309820)) (node (lf 63225878470707) (lf 68725987057693) (lf 3408249) (lf 63225878470707)) (node (lf 103916399583387) (lf 136905372803303) (lf 138549069316126) (lf 103916399583387))) (node (node (lf 32437673615371) (lf 58829979639883) (lf 2040033) (lf 15436636262)) (node (lf 7046766631) (lf 118211661586583) (lf 3408215) (lf 7046766631)) (node (lf 16443220149) (lf 6510338135) (lf 3506559) (lf 16443220149)) (node (lf 68723839311917) (lf 68727060930667) (lf 1335397) (lf 68723839311917))) (node (node (lf 1288081174635470874) (lf 15906611405) (lf 3359007) (lf 138552290541646)) (node (lf 837765199746654370) (lf 123709622509769) (lf 3440993) (lf 837765199746654370)) (node (lf 100617260679318) (lf 1859683) (lf 102265050841116) (lf 100617260679318)) (node (lf 4228341791) (lf 1990771) (lf 136351119769646) (lf 4228341791)))) (node (node (node (lf 1812127763) (lf 1663171) (lf 139104664576181) (lf 119859250413626)) (node (lf 417827) (lf 102157552558725185994768402) (lf 3408183) (lf 136354475212896)) (node (lf 96768768688294) (lf 120960977551514) (lf 3342701) (lf 96768768688294)) (node (lf 136902151184537) (lf 1612345298024710182) (lf 105563719991326) (lf 136902151184537))) (node (node (lf 100066162573463) (lf 47834057990151) (lf 1711436585663037532) (lf 128655746220096)) (node (lf 56628540153895) (lf 16443449557) (lf 3195205) (lf 136354877866086)) (node (lf 133603213631667) (lf 123709890977997) (lf 3187075) (lf 133603213631667)) (node (lf 103366643826842) (lf 9150666052578913616040) (lf 12482723875) (lf 103366643826842))) (node (node (lf 50031738707979) (lf 129207314784459) (lf 1843393) (lf 16107724912)) (node (lf 15637749927) (lf 118761685827734) (lf 3539287) (lf 15637749927)) (node (lf 11437260579666835947558) (lf 6376087631) (lf 100065759117336) (lf 11437260579666835947558)) (node (lf 103916399665309) (lf 110016382146554406048989228) (lf 15704809578) (lf 103916399665309))) (node (node (lf 88521357615247) (lf 113813078204559) (lf 3490079) (lf 128657222615126)) (node (lf 4094009387) (lf 136903762043033) (lf 3162467) (lf 4094009387)) (node (lf 35737953558553) (lf 133606435250403) (lf 113260167282716) (lf 35737953558553)) (node (lf 1581121) (lf 1666395641519816786) (lf 12214362166) (lf 1581121)))) (node (node (node (lf 1237015) (lf 1646787) (lf 66528306077753) (lf 128655343566906)) (node (lf 1466531) (lf 133605361377491) (lf 3391803) (lf 15705350250)) (node (lf 106114751783085) (lf 53332555817037) (lf 3359091) (lf 106114751783085)) (node (lf 33539064487979) (lf 127558852591782) (lf 119857371365406) (lf 33539064487979))) (node (node (lf 972865490711134356) (lf 127008023109831) (lf 16980549821) (lf 138551351017536)) (node (lf 100617059377319) (lf 48934106587159) (lf 3244363) (lf 136355146301546)) (node (lf 7852171315) (lf 121510733455517) (lf 3416479) (lf 7852171315)) (node (lf 35738222026805) (lf 1630362445917470762) (lf 1335363) (lf 35738222026805))) (node (node (lf 120409073901723) (lf 1053962173263995074) (lf 3293443) (lf 16912449603)) (node (lf 1400875) (lf 66526963769431) (lf 3473755) (lf 1400875)) (node (lf 101717107957927) (lf 6375989279) (lf 119856968712216) (lf 101717107957927)) (node (lf 9298010295745849426076) (lf 139104127639725) (lf 16644333688) (lf 9298010295745849426076))) (node (node (lf 87971601793166) (lf 13893157006) (lf 3227941) (lf 123159932829786)) (node (lf 12684992683) (lf 1794139) (lf 3424615) (lf 12684992683)) (node (lf 66524816023605) (lf 827491) (lf 10469810204) (lf 66524816023605)) (node (lf 175926223028284) (lf 133605898215603) (lf 119858981978166) (lf 175926223028284))))) (node (node (node (node (lf 4765048839) (lf 869298094524989600) (lf 2007157) (lf 131953610063926)) (node (lf 106113677910169) (lf 925775) (lf 3359023) (lf 133055537627226)) (node (lf 1433647) (lf 12765570287405265141786) (lf 3342697) (lf 1433647)) (node (lf 136901614297269) (lf 1908965) (lf 133051376877596) (lf 136901614297269))) (node (node (lf 30238650327047) (lf 1876169) (lf 1693419988130136120) (lf 13087801408)) (node (lf 1417379) (lf 7852433491) (lf 3408193) (lf 16643981413)) (node (lf 1080961229026328744) (lf 68725718605853) (lf 3342709) (lf 1080961229026328744)) (node (lf 11584834534455803985946) (lf 13282160193960349040680) (lf 131951999451166) (lf 11584834534455803985946))) (node (node (lf 50031738724379) (lf 15638012103) (lf 2072801) (lf 15033983072)) (node (lf 1035923583082487970) (lf 12617996332616565440534) (lf 3162451) (lf 136355683172466)) (node (lf 16443154611) (lf 123709890863261) (lf 3408255) (lf 16443154611)) (node (lf 68723570860077) (lf 129758144315562) (lf 14631067738) (lf 68723570860077))) (node (node (lf 121508719730843) (lf 7315628109) (lf 3547567) (lf 131955220676686)) (node (lf 102816082665643) (lf 66526963769369) (lf 3318163) (lf 102816082665643)) (node (lf 101167352135846) (lf 15101304993) (lf 136349643374616) (lf 101167352135846)) (node (lf 4362592287) (lf 16175177905) (lf 13087653934) (lf 4362592287)))) (node (node (node (lf 11544002701) (lf 680003) (lf 112434676543674628493180980) (lf 13087752250)) (node (lf 1335331) (lf 1728595) (lf 3162419) (lf 126458870415456)) (node (lf 1360121175480811558) (lf 120960977617098) (lf 3506539) (lf 1360121175480811558)) (node (lf 136901614297241) (lf 1612345848116297798) (lf 10940039198) (lf 136901614297241))) (node (node (lf 118208171548823) (lf 1026937276964864194) (lf 16712016089) (lf 123158187999296)) (node (lf 1482925) (lf 14832804051) (lf 3522881) (lf 128658296356966)) (node (lf 92484965266054652776169490) (lf 105180088500219139439820828) (lf 3424633) (lf 92484965266054652776169490)) (node (lf 102816351084699) (lf 132506789404841) (lf 11678277678) (lf 102816351084699))) (node (node (lf 50029859659787) (lf 58829979607051) (lf 2040001) (lf 15704342595)) (node (lf 7046897705) (lf 118761685926086) (lf 3424599) (lf 7046897705)) (node (lf 1499191) (lf 6510338127) (lf 3539327) (lf 1499191)) (node (lf 68723839311901) (lf 68726792478765) (lf 1876131) (lf 68723839311901))) (node (node (lf 1288081174635470870) (lf 1062970472097464460) (lf 3408159) (lf 119861129461846)) (node (lf 1053937981860438178) (lf 136904298930391) (lf 3490145) (lf 1053937981860438178)) (node (lf 1515577) (lf 63229100089443) (lf 105563585773596) (lf 1515577)) (node (lf 4228309039) (lf 64329148555315) (lf 138550143057966) (lf 4228309039)))) (node (node (node (lf 5570453523) (lf 1728707) (lf 9298276040562678857908) (lf 123157785346106)) (node (lf 811043) (lf 120410953392339) (lf 3424567) (lf 138553498501216)) (node (lf 96768768688270) (lf 120410617757850) (lf 3375473) (lf 96768768688270)) (node (lf 9150418326558640242840) (lf 128108608413863) (lf 13087522846) (lf 9150418326558640242840))) (node (node (lf 117658348617879) (lf 118211393167559) (lf 1711436585663037500) (lf 131954281152576)) (node (lf 30239724199943) (lf 16443482325) (lf 3227973) (lf 138553901154406)) (node (lf 837769598330101922) (lf 139103322218715) (lf 3219847) (lf 837769598330101922)) (node (lf 103366643761306) (lf 1925227) (lf 12483584058) (lf 103366643761306))) (node (node (lf 102815008792731) (lf 129207314800843) (lf 1135043461647171776) (lf 16241942642)) (node (lf 12416589993) (lf 118211594469526) (lf 3359067) (lf 12416589993)) (node (lf 11437260579666835947542) (lf 6376087583) (lf 102264782405656) (lf 11437260579666835947542)) (node (lf 103916399599773) (lf 110016824868412175078228012) (lf 16107462768) (lf 103916399599773))) (node (node (lf 88521357582479) (lf 13893189830) (lf 3522847) (lf 133055269191766)) (node (lf 7315234859) (lf 123709622493337) (lf 3342691) (lf 7315234859)) (node (lf 66524816023607) (lf 8634112179769926238370) (lf 117658213859356) (lf 66524816023607)) (node (lf 35738356260921) (lf 1666395641519816754) (lf 13087719478) (lf 35738356260921)))) (node (node (node (lf 30238650343447) (lf 1679555) (lf 66528305946681) (lf 131953878499386)) (node (lf 1859747) (lf 981902380739748034) (lf 3473723) (lf 16107044965)) (node (lf 132503030849709) (lf 68725987057755) (lf 3391859) (lf 132503030849709)) (node (lf 33539064487963) (lf 127008761233574) (lf 123155906297886) (lf 33539064487963))) (node (node (lf 972878685320454294) (lf 963883583378350274) (lf 778303) (lf 13826023502)) (node (lf 127005338443943) (lf 52232775721031) (lf 3408207) (lf 138554169589866)) (node (lf 4094107701) (lf 139103053766861) (lf 3441021) (lf 4094107701)) (node (lf 35738222026797) (lf 1630361895557480490) (lf 1597603) (lf 35738222026797))) (node (node (lf 102265185861787) (lf 630859) (lf 3350935) (lf 16913031292)) (node (lf 32438747504683) (lf 53332287348761) (lf 3490139) (lf 32438747504683)) (node (lf 101717107957911) (lf 105784551419033653416149022) (lf 123155503644696) (lf 101717107957911)) (node (lf 9298023808193998979228) (lf 9298240007368016167084) (lf 16912449571) (lf 9298023808193998979228))) (node (node (lf 87971601760398) (lf 113813011087502) (lf 3309861) (lf 14630559834)) (node (lf 11611234445) (lf 50033349713947) (lf 3457383) (lf 11611234445)) (node (lf 66524816023593) (lf 860261) (lf 15369207836) (lf 66524816023593)) (node (lf 175926223028280) (lf 134156727894226) (lf 123157516910646) (lf 175926223028280))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf5a366c29d059d 0xa0c33546cf8702 0x1b4e36186950da3 0x11b227cc54509f1) (w 0x1b56252846d8a8a 0x12ba36bc5450949 0x1b660ff84af88ce 0x11d40ff84650959)) (q (w 0x1b76298852e8db7 0x1b8621286df8952 0x14430b46e383fe 0x1b9e1ba83988dcb) (w 0x13b2243c545090d 0x1bae29786e98a62 0x13a2376c3a30845 0x153422046ef88da))) (q (q (w 0x1bc23a84650a9b 0x11a42a184408de3 0x14aa37ac52b0de7 0x15142a146f78a8a) (w 0x14aa37cc44109d2 0xe8c376838f09f2 0x126e2a2849a8df7 0x13fa37ec28d0b4d)) (q (w 0x1bfe1ca84ff88c6 0x124a380c6f50dd9 0x95c18746f78dee 0x1c1616682768e07) (w 0x5a2383c23104ed 0x8f413b470982de 0x1c3606a83b48e17 0x11da387c5450a2d)))) (q (q (q (w 0x14a4288447788ce 0x46a1ebc3d708fa 0x2e4084451181d6 0x1c4e14686848e23) (w 0x11ce245851b08e5 0x185c38ac28d0c3d 0x1bd637a84268e2f 0x1b22f2c1eb0bc9)) (q (w 0x7842f1471980a2 0x27400145e383ca 0x123e29a848e8e37 0xeca38ec0330101) (w 0x7e21cbc247072e 0x52c20b43b38386 0x1c7e0a181368297 0x1fa390c49b0949))) (q (q (w 0x14a425b47238116 0xcbe197821b09c6 0x13aa392c0c30735 0xa393c53b0a7a) (w 0xa2e1c6430b86 0xa2d9c5f70b66 0x7f22f0c5e10cbe 0x13c4277472983c2)) (q (w 0x130a256c4ad09df 0x13c4262472b8a36 0x125e2308496898b 0x1cb629d853d094d) (w 0xd4c2ce472f83fa 0x13a42a284d68e63 0x1cd629e849c8e67 0x16dc001473788de))))) (q (q (q (q (w 0x171c00145b78c1e 0x16e400145c78c8a 0x191c00145b98c4e 0x117c25d460f8b96) (w 0x110239cc4810436 0x94c18a45498a92 0x118c245473b867e 0x1cfe255810d0e7b)) (q (w 0x1d06307834d0b85 0x21c03d8743805e 0x173e2e78002810f 0x85c1874745845e) (w 0x15142494747842a 0x1d2e36f84268e93 0x5643a6c7490949 0x1d4629884ce8e9f))) (q (q (w 0x11c2265c5450995 0x7b42ca4753892e 0x146c2a5475583c2 0x434245c4410916) (w 0x1236233848c8eaf 0x8ba3acc0c302d9 0x14f429d433f867e 0x119623284748eb7)) (q (w 0x17fc31781770d29 0x1d7e259821a8ebb 0x117e051845f0901 0x1206307834b0b8d) (w 0x5b23b0c4ad03f9 0x171a3b1c099013a 0x85c16b476580ba 0x78c2d947678426)))) (q (q (q (w 0x8023b5c5b90ed3 0x44040476d8e9e 0xf5e1eb80a28edf 0x56c0d287350929) (w 0x1dc629e84d8892b 0x13fc26844cd899a 0x1dd610982428ee7 0x19ba2cdc7310b35)) (q (w 0x166e2cd835b06ae 0x1cc60e181c10b15 0x11040fe86d70a85 0x18e23bbc1cf0daf) (w 0xe7a3bcc62d0522 0x1a223bdc2130432 0xe4a3bec5ab06ae 0x1b6c037477f8746))) (q (q (w 0x179c001478183ce 0x1d8c00145af8b5e 0xa3c1c7670ec7 0x16922e0c63f0b82) (w 0x163a3c2c5a906de 0xffa2e5c5cb06a2 0x31a3c3c3850716 0x118c28c40c78132)) (q (w 0x1a5c193867c88c7 0x151428445198af6 0x7fa3c5c52b0f13 0xc5a39fc43f0e7e) (w 0x1cfa3c6c24b051e 0x12940ff473f8172 0x14c4290478f88d2 0xf9438785088a43)))))) (q (q (q (q (q (w 0x1c3e21f81fe8a13 0xb4228ec5450a39 0x9da168c213042e 0x7ea3c8c213042a) (w 0x1e4e21c872d8e5a 0x10a23cac297045d 0x118429f47978a56 0x6d2230c52f0872)) (q (w 0x14b20a4c1430292 0x109421a852d8eb6 0x7ec39081a48a5f 0x1e6e29a84588f33) (w 0x1e76051800108f2 0x16aa3cfc2e7084d 0x14f428f47a18812 0x1e9628e852a8f47))) (q (q (w 0x13ee28f853d09f5 0x18d228fc3fb072a 0x16b23d3c6bd02ee 0x4a40b247a18f42) (w 0x116c22c80008f53 0x116e20483f888b3 0x124c23484a50e1d 0x3c23d6c1590f57)) (q (w 0x1e3c24947af81f6 0x5dc2b3449382ae 0x119c250456782ea 0x12860bc879e88cf) (w 0xde604f838506f1 0x10e40d2849b0a71 0x1e3e14386928937 0x199a3cfc17703fd)))) (q (q (q (w 0xe8c21447b1851a 0xf6e1ed83c48f67 0x4b421f81c10f31 0x1ede14685628f6b) (w 0x9ea3dcc1770b29 0x5dc32d47bb80ea 0xcec19f47bd8c4e 0xcfe3d886628677)) (q (w 0x165a3dfc43f0e21 0x172c001860f06a2 0x7ec3a681568b97 0x1f0e09285a68f83) (w 0x45a3e2c51b0a19 0x14f428547c781a2 0x183c1a785c08a17 0x1f2623381a2869f))) (q (q (w 0x1f2e10a8217062d 0x19b2263c535098d 0x196c00147cd8812 0x1f4600885ae8f9f) (w 0x10ea3e9c0b302b1 0x5e431d47d5879a 0xbb411b82d48faf 0x1f6e14386368fb3)) (q (w 0x5a227ec53109f9 0xc52063c0c701a6 0xcd411747dd866a 0x1f8619a830e8fbf) (w 0x9ea3f1c1c90add 0xbb411747e58022 0x1e9421347e785d2 0x1f7e19987de8f4b))))) (q (q (q (q (w 0x9fa3f4c36700f9 0x84c13b47eb8022 0x171c1a985c28fdb 0x31e063816c8fdf) (w 0x154e2ad85530005 0x11a623485390875 0x86c000879b0965 0x29605280028967)) (q (w 0x156e2e383550b81 0x170a3cdc13502d9 0x6e23f8c5c106b2 0x1ce405147f3826a) (w 0xf34193843a8e73 0xdde1c283768feb 0xb4a3b0c76106c5 0xadc1ff47f7853a))) (q (q (w 0x9da15bc29b0626 0x9a418947f984ae 0x4d42024269862e 0x1ff629e846e8ff7) (w 0xd8a3ffc4090de9 0x1dc42a346f98df2 0x200e22083011003 0x7ea402c34b063e)) (q (w 0x1d2c0fd4807839e 0x202602e81b48e97 0x11a6180846909ad 0x1aa26bc3cd0775) (w 0x1362405c05103da 0xbdc11744d98ffa 0x145c1f242f785f2 0x146c26e45458a8a)))) (q (q (q (w 0x14361df83010a1a 0x1ff60f6804300d5 0x46a406c23d05ad 0x111c0ef47c78f8e) (w 0x1ccc1b1480f88aa 0x4d420047338606 0x204e02c807c9023 0x133c29884c104e5)) (q (w 0x1d4e3a981568a63 0x133e26786e906c5 0x1c6278847500e1 0x11d606083af0735) (w 0xd8a25dc4bb0435 0x1ba629d853d09d6 0x1be240ac5470881 0xc7c37c4817865a))) (q (q (w 0x14ec29e85469033 0x151e21a853b8882 0x110240dc539086d 0x13c4269481d8a96) (w 0x6a4233854e89a7 0x130c13941a98882 0x1262261c54b0a36 0x55c2a784998962)) (q (w 0x15142a1451b8882 0x130c22045438882 0x151612082ce8987 0x9da2a5c2d9059d) (w 0xa342f442438486 0xac03545e98bd6 0x12e4273852480d7 0xe3a2f5c21b081e))))))) (q (q (q (q (q (q (w 0x1d44161481f8746 0x3041cd44ed89da 0x12de25b821a9043 0x1c361cc870d073d) (w 0x127624e853d1029 0x9543f0453d834e 0x208e02883048fc3 0xb3c16b803105f5)) (q (w 0x12e625c821a904b 0xffc2028147082d 0x20a60c081fa904f 0xe3c1ca80cd0755) (w 0xeae27884de819b 0x69226fc02b02ad 0x2004181449d893a 0x8f416744f18882))) (q (q (w 0x20ae0ba81fe9003 0xdda1bcc21906f1 0x27409d4377813e 0x31604c80c48277) (w 0xdea14fc217053d 0x84c11f437b813e 0x4e604e8138847f 0x3b2151c2170545)) (q (w 0x26c07840ed8136 0x3be04d80ee81e3 0xa8212cc21504b1 0x85c15242a1842e) (w 0x32604c80c8854b 0x9021cbc387072d 0x27409b42418426 0x52e1c5814a826f)))) (q (q (q (w 0x3ca20bc38b082d 0x85412e40f38136 0x96e10a825a84bb 0xf821dac3870769) (w 0xe241ef43e18712 0x27604e871e8713 0xe9a1efc09b0f5d 0xe0c20743a786fe)) (q (w 0x8361068250881f 0x1042128c37f0751 0xe0c20643a98706 0x25604a812e881b) (w 0xf6205dc0910175 0xe041ea412f8702 0x83e107829487ab 0xdca072c09301c9))) (q (q (w 0x25c1b84295812e 0xdce1ab880a86e3 0x1f3a1d9c1e10765 0x7c403543d98bba) (w 0x10460f4849480d7 0x1cca24ac34b1031 0x29c001434b8696 0x622e8000814f)) (q (w 0x28a22ec4790145 0x11f4051447988f6 0x28e23f80a288f7 0xd7a10dc4b50435) (w 0x153c220435f89ca 0x11ae258846a8883 0x121223ec53509e9 0x14dc264447f8a6a))))) (q (q (q (q (w 0x11e629b8478890b 0x11ea10dc5370435 0x14a425b447b8a52 0x627380008963) (w 0x124225ac4e70971 0x26400144918946 0x2a605480028133 0xa04fc09f0005)) (q (w 0x26c001408f811e 0x128e2de80028137 0xa25bc5cd0005 0x174c00144b98b1e) (w 0x13962ec80028993 0xa273c5d70005 0x175400144f58ad6 0x2c62df80b08007))) (q (q (w 0xdc214ac2110529 0xdf414a43718422 0xdc61be8370852b 0xdda294c64b0b9d) (w 0xe141bd43778432 0xe5e06a839686f7 0x23a04fc219013d 0x824251408f8b76)) (q (w 0x128e32484b68413 0x12e2058c64b0161 0x193426444b78b2e 0x132632b84e48973) (w 0x13d2272c65509cd 0x194400144e78ae6 0x1ae1ad806a8007 0xe6a16dc2db0969)))) (q (q (q (w 0x1dc425f44f58132 0x2760af809c8a6b 0x7ea29bc1c30e51 0x14b4376454f8382) (w 0x15ae1d287388a5b 0x6e40da80fd01dd 0x163e37984a48ae7 0x10122ddc2530485)) (q (w 0x9da158c4010562 0x73422f45bd84ba 0x17362c781fe8b7f 0x11b42e7c4a50e51) (w 0x1c6038854c8ba7 0x17560ff86df0851 0x1c222ebc0e10e71 0x14d418045d98252))) (q (q (w 0x177625781fa8a6b 0x10d2324c58f03f5 0x1d6c18083f50772 0x150425782008773) (w 0x192e08083e08a83 0x109a36fc3c30792 0x102419381cf08c2 0xf5425a851288c3)) (q (w 0x140c1d343d581f2 0x1bb43c584d68a27 0x1ce2376c40906de 0x1b7a384c3d307a2) (w 0x10403546df84ae 0x73c39787f48e3f 0x934401472f887e 0x1ce606783a68e67)))))) (q (q (q (q (q (w 0x14523c5c02f05a5 0xf3421a47af88be 0x1fd601782d48f9f 0xf0a401c375104d) (w 0x504207480b86ea 0xb520a0c4230852 0x1054200440f8062 0x108c39c8426882b)) (q (w 0xcc2281c5030e73 0x83a198c4b109c6 0x83e1fb83f5002e 0x8c416a44b18a3a) (w 0x141e22f850689c7 0x1f3a374c6e90871 0x91c1cd48198812 0x7640774247873e))) (q (q (w 0xac03740ef8372 0x13b62768362905b 0x105a3b0c1c10ec1 0x51409c414d829a) (w 0xdaa417c1b9036e 0x163c394483185b2 0x8cc16048338386 0x107e20f8438906b)) (q (w 0xf241e180e907c1 0x4a414783f8906f 0x20ee12583149073 0x59a41ec25b0629) (w 0xcf4117483f826a 0x9b432543418682 0x4ea136c3c30792 0x50e0b6816b0286)))) (q (q (q (w 0xbae17982eb045d 0x6ca179c2a1061d 0x11fc072464b8272 0x14841fa40e588ba) (w 0x1e2426b447f8a92 0x20d614888348f13 0x7ea420c1350369 0x92c38348438396)) (q (w 0x9b411482f28e0f 0x8f41cc426d8dbe 0x9dc1228242908b 0x1c0e1568702908f) (w 0x3b2179c25305e5 0x95c13648498202 0x212e1a0831484db 0x9da159c2b30e05))) (q (q (w 0x95c38547038472 0x1c9e3938438909b 0xd8a427c4090871 0x2d41c846eb8dd6) (w 0x8c41c740b5874a 0x214e3e8808090a3 0x103625a85250819 0x1c2a164c2c904ed)) (q (w 0xac1b9485584ba 0x88c11b85bc90af 0x149625a852490b3 0x1f0242dc1290801) (w 0xab4151485d825a 0xe64124870c90bf 0x218e269852290c3 0x1d2a432c2910585))))) (q (q (q (q (w 0x1c6c0da48678812 0x21ae11b86cc90d3 0x12ea436c12902cd 0x1ba2248c0950922) (w 0xdd438646e9865a 0x21c6146860690df 0x17fc22882870c0d 0x42a439c5f9050a)) (q (w 0xa0c303487581ba 0x21e60c0860890ef 0x1ca243dc0eb0371 0xdd41e4487d8382) (w 0x2206186827e90ff 0x210a43bc44510ed 0xd14117484382fa 0x5ec0fd4345868e))) (q (q (w 0x17418b417b837a 0x6dc0a281b8868f 0xad415683fe9107 0x221607581b6856b) (w 0x46a15ac3750569 0x46a443c7c70192 0x1c9a1efc11907be 0x2fc1cd47278812)) (q (w 0x15c042807c9113 0x2236008827c9117 0x20d2265c4cb0f2d 0x962298c2330a62) (w 0x9661e483c504d6 0x17520a0c5250281 0x104c20045258746 0x2fc08a44138266)))) (q (q (q (w 0x1d7417a855e8bab 0xa342cf455f82ea 0x223e19d8312906b 0x12f227dc4fb07e9) (w 0x1234087447b88f6 0x10fc0ba87c0821f 0x40c0a281de897b 0x1f060e084bc8207)) (q (w 0x1eae0ba87ab02ad 0x7fa249c1750925 0x51c09b474f8e9e 0x10da448c40507fe) (w 0x5d43a743cf879e 0x7040ba876c8e9f 0x9141204893887e 0x101244ac2d705a6))) (q (q (w 0x51c2024897853a 0x1e720a3c29d07fe 0x4dc202479d81ea 0x1eaa09bc29d028e) (w 0xcc3c14147887e 0x2266061816a8f57 0x1db621f85670ed9 0x226e04d80990235)) (q (w 0x1fae10982150fd5 0x1fac44ec0111135 0x22862e5834f113f 0xe641cf80d50189) (w 0x157e2af85fe818b 0x6dc0dc81d10271 0xf2442483c283a3 0x128437b81569093)))))))) (q (q (q (q (q (q (q (w 0x17841ec840902f2 0x4b42db4179887e 0x741f681d102f2 0x13220e8c5b3089e) (w 0x228e04f84a1826e 0x7440dc88a58e82 0x120430780790892 0x1f2c38d809b0b96)) (q (w 0x7462e5848100f2 0x229e2e580330e81 0x12e4454c23d073d 0x1d0404f80990e7e) (w 0x5d4455c5cb0fa2 0x1f2c0e885b9115b 0x229c2d9848100f2 0x154a0e8c5cb069e))) (q (q (w 0x7462e581d10e86 0x5dc1ec82f5007d 0x1d043b388ab02de 0x724196849a807f) (w 0x139c1ec8409025a 0x16422788a50b6e 0x21c2f0804100ba 0x16cc01f85b90892)) (q (w 0xd3c3078481087e 0x154c3c181d10b96 0x81a01fc1d10e82 0x113c0ee8127032e) (w 0x22b42dc844908a6 0x1e0c2d9805d00b2 0x29405380a900f6 0xfc01d87410ece)))) (q (q (q (w 0x22842e5834f03a2 0x1fc2e5403f8902 0x11240bc4087807e 0x132417585b9025a) (w 0x16dc09b82cf1126 0x204c02e830d09ce 0x94c25c80b900fa 0x27c2d9827f073e)) (q (w 0x7242f041278132 0x4b42dc84110892 0x17427385b71126 0x132403e88130082) (w 0xb3425c84050172 0x154c00e8127047a 0x27c01985b3005e 0x9e2093c5af0e36))) (q (q (w 0x49c0bcc213042a 0x21c3a0834f0a52 0x183c24088a10b96 0x8f4062403f807e) (w 0x49e22485e0810f 0x65e0e081c90b72 0x74600182570791 0x127c27f839506de)) (q (w 0x27c21f8197034a 0xb5a0cbc0b9025a 0x65c25c41dd9102 0x13240ee8231047a) (w 0x26c3c185b3026e 0x16bc273809f0b6e 0x1d9c020805d00b2 0x228401f80730902))))) (q (q (q (q (w 0xdbc1fa41378b96 0x776146860e832f 0x552103c7a307f1 0x211434c4279825a) (w 0x31216bc385070e 0x16ba175c23d013e 0x16e40e1876d0172 0x112c22985b70bc2)) (q (w 0x12e427281b9088a 0xbc175871b0136 0x16cc3e58081003a 0x4dc0ee84810e3a) (w 0x4de1a785cb1142 0x1e8c1df878d07f5 0xdbc3df84890a16 0xbae16c84e283bb))) (q (q (w 0x10920eec0e303b9 0x8ec16a44118812 0x122614684e48477 0x4b40ee449b8c1e) (w 0x12e42db88a503a2 0x1f442d980870372 0x1e0c38d809f0136 0x1dc3b380751142)) (q (w 0x172c09b834f007e 0x3bc0da403f8902 0x121c43a81b8810f 0x20ac0a384a50252) (w 0xfc3a040ef887e 0x4de38d8166807f 0xe6a0a3c2af0541 0x7140d141d1875a)))) (q (q (q (w 0x171a095c1e90256 0x115401f41a386a6 0x776223803e838b 0x14921a7c12d0f81) (w 0x120621f818105c2 0x66022801900c5 0x1161e2826b0791 0x18a2031c2870c21)) (q (w 0x1a4a135c62f0506 0xa0c3174487850a 0x138e01582c2893f 0x17fa292c2550fb9) (w 0x172e2fc86070506 0x169c2cc82830b3d 0x9ae13586368d27 0x18dc38ec28d0c5d))) (q (q (w 0x70c3e484408e83 0x1db602e81b88e87 0x1e362d981e90b6d 0x26c3dfc0990229) (w 0xb741a547c18162 0x1f2614286108697 0x6ca3eec2870b81 0x4e2409c09b0e36)) (q (w 0x85c11081b3104e 0x27c3e0881301ce 0x184209cc5af0a52 0x4e43c647c18506) (w 0x112410185b303de 0x6440ca8193040a 0xabc15141398312 0x15043ea41898616)))))) (q (q (q (q (q (w 0x18a20c8c1cf064e 0x4e42dc4193850e 0x65625b81e70273 0x80e20082b10295) (w 0xc2e25b81e70b71 0x18a22a0c4510c5d 0x1bac213478d850a 0x17962f2860c8dd7)) (q (w 0xe7a3eac247047d 0x8c41cf482b86ea 0xd2e148834a90eb 0x185a440c6ff09b9) (w 0xa1433648938f92 0x229614286689143 0x19ac453c2870d85 0xf761ee83c49157))) (q (q (w 0x183a456c2850c2d 0x170403d8089050a 0x7940ca80810fa2 0xb42d948af8272) (w 0x4e40f18195115e 0x1da63b48138915f 0x162a3d8c2850f61 0x1702458c31f0642)) (q (w 0x22403f48b3850a 0x22d63f588b280ff 0xb403f860f1136 0x22ca03fc1950ed2) (w 0xa1c27248b38022 0x22e6223865e916f 0xf432b82d908c2 0x15c3fd801b09ce)))) (q (q (q (w 0x16dc10b82210eca 0x183c04f80a707b2 0x5bc03f80751166 0x614457813903c2) (w 0x6543b4802d031e 0x6e09c81e50b5e 0x61400d80b10ec5 0x6543b4802d0316)) (q (w 0xf6058809a8037 0x26a03ac0e70b5d 0xa0c342407f8ece 0x178c2f241398cc2) (w 0x62e031861e830b 0xb3a0c7c7ab0b65 0x88422a844f05f6 0x26c10e82170426))) (q (q (w 0xc5c134825a832b 0x1743e5809a84b7 0x1186142864685f7 0x1e3a2f1c7830ed5) (w 0x183a2f2c33f0f62 0x442e0828508aa 0x1eac0ca876a8ec7 0x81408b41958036)) (q (w 0x1daa0cac763032a 0x16ba0cac1950f56 0x6da102c5b903ca 0x14741fc476380ba) (w 0x10fc29a827287f3 0x1da614286608a6b 0x1e3e2d781ef0b65 0x1a2a3d8c2850cd5))))) (q (q (q (q (w 0x22be4588579065a 0x1f3614287cd0cd1 0x1e3a375c43f0dd5 0x21920cac1950f56) (w 0x115441a44cf899e 0x20d645a860e8f1f 0x22c622984550935 0x3ac12c48b38ed6)) (q (w 0x22d60f185b884b3 0x226a45dc0eb0791 0xa1c2c248bd8fa2 0xa1431f48bf8aea) (w 0x17f40f1862c9183 0x1a8414386649187 0x18f40f1860a8ccb 0x14664578518918b))) (q (q (w 0xb4a457c3cd0b49 0xe8c1f248c7806a 0x232e29083fa9193 0xe3a182c24d0609) (w 0xc7c2ce438f89f6 0x92412286e689f7 0x1b9e1d8839a8493 0x2fc1cd80d90231)) (q (w 0x233e228859e919b 0x2072468c48f08b9 0x155237fc36f0dfe 0x16ca469c60905c2) (w 0xb841ec41e983d2 0x1e0c2e148d58aa6 0x4ee09d81668f07 0xfea46bc09902d5)))) (q (q (q (w 0x218e148886510c6 0x976111825d04f5 0x26213dc1e10ec1 0x18fa391c723106a) (w 0x139430787eb0506 0x220418347618132 0x20d621f824d06de 0x8cc41a82590ca1)) (q (w 0x30c32b84b90522 0x1fac31f85b30ff6 0x27c2e181e3042e 0x1d942dc85e30132) (w 0x178e059804100ba 0x1702391c7230102 0xdea440c0990fd6 0x85c04c437b8432))) (q (q (w 0x236e01985c291b3 0x138a411c3571045 0xd4c43244e386b6 0x1c661ab871890cb) (w 0x20b20bdc1e102f5 0x7d42af482d86b6 0x157e3c3882683eb 0x16ea206c3830819)) (q (w 0xe0438445bb8446 0x209e0f088328e13 0x15aa3a1c1e10e85 0x7943a7456b86fe) (w 0x130e1ae84c28e9f 0x1c62419c0b10e35 0x7c4416471983da 0x1cce1aa8732905b))))))) (q (q (q (q (q (q (w 0x10021acc3590a61 0xc4a20bc2b1082e 0xdbc1c845318632 0x237e142857491bb) (w 0x45c1e0810101e1 0xf063c680110fca 0xe5e1cb888d0f19 0xe5c08c80110f19)) (q (w 0x112c31783c107d6 0x6143aa81e108a2 0xd620c2c19b08a6 0xc7c1a54359849a) (w 0x90612082d48697 0xe5e31e83cd0779 0x1dd20f0c1e10b71 0xed212ec88d04ba))) (q (q (w 0x1f721e0c39b048e 0x26c25b84e50fd6 0xfae08a818503da 0x8cc1d184cb0589) (w 0x1e3c0f044cb887e 0x1dd60f681850b4e 0x1e3635b83a30d95 0x121e3338455090d)) (q (w 0x1dd41f584550ec1 0x1ba21f5c18503c2 0x11540f046678812 0x1d8622a859e8dd3) (w 0x17a23bac02d00f5 0x7ac1f581850dd2 0x9462838250830b 0x4da0f5c1eb0b5d)))) (q (q (q (w 0x227c2e043eb8132 0x1d52283c1eb050e 0x7b414685070ec2 0xf1402283e08a0f) (w 0x1acc1d186c68bd3 0x1abc1d186bc8dd3 0x1e3e058889a8ec3 0xe7a08ec11d0242)) (q (w 0x1fac1f541218faa 0x170c46d87668fab 0x1f9612683068fbb 0x238633b84090cf5) (w 0x1f52471c24d077d 0x7ac008811d0306 0x121c0f081e9030a 0x7ac0c281e1024a))) (q (q (w 0x1f0c3aa411d8a0e 0x6140f58507023a 0xd2c2f0411d83da 0x4d410141838992) (w 0x78614883f4830b 0x1aa435284090d59 0x178420484c883d3 0xa1c33441eb87b2)) (q (w 0xd2e143866c83db 0x1b02243c1311065 0x7b2283c6c50812 0x19a61a581ed8812) (w 0x1822072c0f501c9 0x234c2fd40f58812 0x1d563f688468bf7 0x1efa3e1c3a30849))))) (q (q (q (q (w 0x87c41b47d581d6 0xffa3f6c219042a 0x75c24343ff853a 0x6ca423c1b9036e) (w 0x1e8c1fb48d3826a 0x17a408283c491cb 0x239e1258316820b 0x14c2474c0c302cd)) (q (w 0x14ec4274531851e 0x1c9e39383628a77 0x95c3fc82130485 0x23ae01988988487) (w 0x4da476c12d02ad 0x114401f48ef81b6 0xb3c184827691e3 0x1eb621f87ac8613))) (q (q (w 0x171a0e9c1d30365 0x23ce273860f0642 0x166213cc11d04f1 0x1c6247ac35506ae) (w 0x11ce08e810b08e6 0x11ca087c10f0881 0x47440e447381c6 0x127608e849c91ef)) (q (w 0xf7220ac1330829 0x10b440840e981d2 0x5d40fd43dd830a 0x20460f384b6885b) (w 0x17320f9c1f3096d 0x8842af48f982ee 0x1f247dc219042e 0x11dc38c48fd8116)))) (q (q (q (w 0x240619484b491ff 0x1fea2dfc1cb0b7d 0x20c2481c83f11b2 0xca425d48318632) (w 0x101c42d49058656 0x4de061813690b7 0x240a483c8d9107d 0xcac4804903830a)) (q (w 0xebe1d788888657 0x1c9406188ef0781 0x109421983e491df 0x234646880948867) (w 0xef2396c72d086d 0x5bc43649018f8a 0x44c391486d8186 0x13602684589213))) (q (q (w 0x1922373c0bf0dcd 0x11b438c464986a2 0xa7a2e7c1c30b9e 0xbca485c4050562) (w 0xea2179c229066a 0x95c42442a7854e 0x38c08e810a8753 0x1174024804c921b)) (q (w 0x13623e83708093 0xdc41fb82a707f5 0x117422f847d0a4e 0x149e05c8756854f) (w 0xfea3abc20302d1 0x36c410490f86de 0x4be3d7812e9043 0x1ebe2c384090b15)))))) (q (q (q (q (q (w 0x1a223d8c2dd0f61 0x1b12488c6cb063e 0x1ec41b1428d851a 0x244e0dd86d68f63) (w 0x6d40dc80fd03bd 0x1294236882c922b 0x24660b981fe922f 0x1d4e015875300d5)) (q (w 0x228248dc1cf0ae9 0x1ec63d888df065a 0x15521cec3b10739 0x15621d8c56710f2) (w 0xc0a2aac5670fae 0x153403883ab057a 0xa0c36142bd8df2 0x159e0f285b88607))) (q (q (w 0x16b23ebc7db0c51 0x73c36244fb89f6 0x14415e47db8b0a 0x21e60e188a0857b) (w 0x108a060c0c10275 0x5aa09dc38306fe 0x4340ff80b302de 0x12e02584b29143)) (q (w 0x10d421c826507a9 0x864109839887ab 0x247618f85e08967 0x17c248fc5bf1209) (w 0x4b424e492180a2 0x2496141861e9247 0x19aa493c2830cd9 0xf62494c5f902ee)))) (q (q (q (w 0x24b62d9892b82ee 0x2497c2dd0df1 0xdbc28f400180aa 0x14c00040558466) (w 0x14e190856e8003 0xc1a24fc49f0c6d 0xf2127c04f049e 0x2e446e40fb81f6)) (q (w 0x24c6419890a8a3f 0x24ce31180e30d79 0x24d631287190b59 0x1b1249bc02d02d5) (w 0x24c249cc66d050e 0x4044054931813e 0x238421c480b90fe 0x50221cc67b0cf2))) (q (q (w 0x24d434541418556 0x1894028868a926b 0x189407186be9277 0x218446c8800927b) (w 0xf041c6823d05ae 0x1b4636886c29003 0xe62060c0ad0181 0x2c404c493f870e)) (q (w 0x1e5e37987968163 0x1c0429582890281 0x5061d186f30df2 0xf22144c0990781) (w 0x8541f549418136 0x9dc10983ea9287 0x1d9c1f549459286 0x133c2e349478066))))) (q (q (q (q (w 0x133e00e84c911b6 0x154a4a4c079096d 0xb42a9494b805e 0x69608e81a4929b) (w 0x1ff20d3c11d034d 0xd5c127435186a2 0x16ee10f85ba849f 0x10b23fec11d0de5)) (q (w 0xcc25b442d83c6 0x25460f281fe929f 0x94248cc1e31231 0x24c072425186fe) (w 0x1d4e0f8875281cb 0x23e2293c1ef0a4d 0xe04097495383de 0x212e3e5884a825f))) (q (q (w 0x23e20d4c11d0351 0x47429e48f983c6 0xd361a687b08a7b 0x137a3d8c11d11d9) (w 0xd5418241f183e2 0xd4e1a98862860b 0x17821aac1e70c91 0x132427383d90cce)) (q (w 0x19263e686ea89bf 0xa8415782291079 0x1c6c0dc42a184b6 0xabe02e87cb0136) (w 0xee63b887a30771 0xc4a333c73d1219 0x243435f47cd80be 0x1e3420486e8907b)))) (q (q (q (w 0x1e3606183c08dd3 0x184e30982dd0c2d 0x1fb607587ed0f7d 0x218e061877b026d) (w 0x19ee34b82dd0cf5 0xae43ee819507d5 0x84c11088248fbb 0x10941d184b891db)) (q (w 0xf920f5c4e503d6 0x35440047098e12 0x692400c8451152 0x7260e489558086) (w 0x188a45bc8b70b81 0x27c40046138c26 0x240e04f890292af 0x23b24acc0e70079))) (q (q (w 0x17a2476c21d042e 0x213c2b245e98136 0x256e0c081f70ad2 0xe3a4aec0a903bd) (w 0x10241b78231051e 0x16fc36b495f8746 0x5fc37c8961920a 0xb4c41c80c692c7)) (q (w 0x18e431584090062 0xc43c140c78c7a 0xb7416c80c68c73 0x20e627c8850818f) (w 0x21463ee82dd0b85 0x1cee11b873b045d 0x139a4b2c02d096d 0xc64276496780ae))))))))) (q (q (q (q (q (q (q (q (w 0x13b618b8315051e 0xb6416e82d30b85 0x18e631c855292d3 0x294054803b0331) (w 0xae4476863907d6 0x14e029862c8077 0x21a231cc3430625 0x1f9431448ed83b6)) (q (w 0x15aa3f2c6350c5a 0x20a40bd8797037e 0x5ee37984a50302 0x17623cbc91310d1) (w 0x1c41aa849d003a 0x20c3ba449d823a 0x7942c789508107 0x89415682408b1f))) (q (q (w 0x8c42de42418546 0xa4c13284908547 0x72c1dc854707ee 0x205421c867b11c2) (w 0x1bcc29c85490a42 0xa4e33b86710c82 0x31e17380c70ab1 0xa4a156c8b10409)) (q (w 0x24bc2e1429386de 0x12521dcc36111e6 0x1782063c63d018e 0xc7c1494439892a) (w 0xa4e33986770cea 0x10e416e82e30cf6 0xd84458814f018e 0x243a248c5490a42)))) (q (q (q (w 0x4a425c85598522 0x21c32186510cae 0x66c1dc849111da 0x148445883610076) (w 0x1e5a043c2ad0a92 0xf521dcc4950cbe 0x190433888e1063e 0xee416e82e30cf6)) (q (w 0x15242908361018e 0xedc22286f30a72 0xab424483e3010e 0x21e45883610076) (w 0x16e427381cf09bd 0x1922063c8b10bc2 0x13ac3b7875b12b6 0x79c25b8363099e))) (q (q (w 0x12dc0638083123a 0x214445885b903ce 0x22c42dc81e7096e 0x31e2448087088a) (w 0x1c6a1dcc8511021 0x3ac0dc83c9042a 0x19ec149862a8923 0xd8421c82dd05c6)) (q (w 0xde424880c7088a 0x21c0a788b10336 0xd84458803b0912 0x21c2228902810f) (w 0x258c3ff40878912 0x66e222868a818f 0x2252043c0870b8d 0x5fc0ff42418482))))) (q (q (q (q (w 0x15a404189348527 0x12520bdc51902f6 0xc740bd44cf823a 0x153437c84650636) (w 0x1adc31e85df0cba 0xf6c20b417b899e 0x27c04d80a90e36 0x7de0fb86ea899f)) (q (w 0x22c408e836102f5 0x21c2db8489088a 0x22c401d85c305ba 0x209c0cd417b86c2) (w 0x1854458819b8c5a 0x2f408a44df8912 0x5ec26f44eb8246 0x66c30a4087810e))) (q (q (w 0x66e45885b882f7 0x12da26fc1810f49 0x66c04381e7055e 0x132406385e0855f) (w 0x14ac09d808f0412 0x31e0cd82af0de6 0x1b5a157c8b10075 0x1f2c43481bb0772)) (q (w 0x1114063819b010e 0x209c31040c78912 0x25a401885528773 0xb9e16e85c305ce) (w 0x17662db88270bc1 0x7de20481f70e4d 0x20c1fa84df0aad 0xcb4189856d051e)))) (q (q (q (w 0x10241b781f70632 0x1884312861d096e 0x20e08e81e70c36 0x11fc04b821112c1) (w 0x5fc09d8313051e 0x1be43ff852b0632 0x20c108c4090de6 0x5fc09743b98772)) (q (w 0x102c0ce80e103f6 0x11fc1fd83bf0776 0xc4c18a828f0496 0x1484285831904c6) (w 0x205437c836f094a 0x189435f86f30a92 0xee435b85df0d92 0x1f22041c3e30106))) (q (q (w 0x7dc18c831504ae 0x38608e86210c4a 0xc6418a82571149 0x20c07082110df2) (w 0x21c06385e10b72 0x170a041c8b10912 0xd8404182dd0076 0x20e24484451162)) (q (w 0x16da063c5d90b71 0x1c6c3ab40e1823a 0x134c161801d013e 0x170c07087cb0a9a) (w 0xa742e182dd1206 0x21c0418313051e 0x170c14e82e6825f 0x21c04186f905ba)))))) (q (q (q (q (q (w 0x382043c12f0632 0x111404180871206 0x60c2e140838912 0x22c401d80410b8e) (w 0x14ea043c08306c2 0x16e40e7832d03ce 0x139c25b84c90bc2 0x139a097c05b00ba)) (q (w 0x60e02c85e1102e 0x22c4043812f018d 0x1d1c4a040878106 0x12242228086818f) (w 0xac401d829e810f 0xd8445881350ff6 0x10e2097c377010e 0x170c16e844501c2))) (q (q (w 0x4bc24488b102f6 0x1272097c361055e 0x16e425b85e10386 0xb7407081830b6e) (w 0x240c02088b10b86 0x4bc04384450106 0xd84458803b0912 0x111447d84ce8077)) (q (w 0xee043803b0912 0xd74330408387b2 0x69a043c8f50b3a 0x15a2097c87d0e42) (w 0xe3a0bdc6cb0902 0x16e20c1c2bb057e 0x35c4ac41a788aa 0x219a0fbc1190236)))) (q (q (q (w 0xd5c2d14211839e 0xd5c2d642af8d02 0xd6c25b42bb8d16 0x1f3c00142bf8b86) (w 0x2512173c4e50bc2 0x1004223844d0296 0x1c6c1bb803f0562 0x1b7a0a5c7f10f22)) (q (w 0x16ec01f8447013e 0x157a0a5c7f10296 0xc3c19b8333089a 0x101401f815f1286) (w 0x1d9c38d415f853a 0x57e14e840502be 0xcb625b835d0b81 0x52e0a5809f02bd))) (q (q (w 0x57e25b83570b8d 0xd6e34283570b4d 0x145c295843303f1 0xd7628084f9095e) (w 0x52c3f7803302bd 0x52c0d18782871f 0x12bc387414b871e 0x142426b438f8a66)) (q (w 0xee61b783cd0746 0x152a205c705061d 0x65c2118231051e 0x13e428e86dd103e) (w 0xe8c1b785390a7e 0x102c12583b8832f 0x65c17383190f06 0x13942f082b90812))))) (q (q (q (q (w 0x11341ec42e78006 0x132425c832d05ce 0x77415f814b007e 0xcdc1f042e782be) (w 0x26c080821f0e8e 0xcb412b83c90786 0x52c1bc8101807e 0x2062173c15f05ce)) (q (w 0x1ab40f486a9032e 0x1a6435086a50d3a 0x1aa40cb843487c3 0x1ab41e686a503d2) (w 0x1a1c1ab85a8832f 0x1bb412587548817 0x1c1c37d443385b2 0x1a740f4836f0dda))) (q (q (w 0x84c16744398d4a 0x1c3c2dc42cf842e 0x12e421984c8893b 0x178427283d90006) (w 0x5b401681988867 0x29404c871b07d6 0x1d1c0e281998152 0x60c29644df85ce)) (q (w 0xf3421a83a306de 0xc25c84c90812 0x178427285c307b2 0xde40ee826d0307) (w 0x1eac26f83190296 0xb9c3d587f105ce 0x52e3f7803f089a 0x52e0a587ab05cd)))) (q (q (q (w 0xe8c1c982eb0f65 0x12a436e84a509f2 0xfc228814a84db 0xb9e49f88608297) (w 0x66410e82130e19 0x1154226809f0a52 0xfc228814b007e 0x22a21c9c2bf05d7)) (q (w 0x85421ac099013e 0xcb41c9814b0e16 0x2084060414b85d6 0xbae21f885c8183) (w 0xfe21c9c43f0e59 0x109c3f0852b051e 0xfe601f82d90fce 0xb4c28e828f08b5))) (q (q (w 0xbac0fd801d094a 0x10fc09681c307f2 0x16ba0fdc1770812 0x94c3f342eb81d6) (w 0x2e43d643f9842a 0xb2418744df82ee 0x13244af80028593 0x17841ec84b909ca)) (q (w 0x231a280c30f04ee 0xee400145098296 0x178425c84e50992 0xcb421a803f08a2) (w 0x2a440743b98e8e 0x1c6c04d81b3014e 0x14b63a3803f0f9a 0x140412583b907b1))))))) (q (q (q (q (q (q (w 0x10d42238451089a 0x4043a3803f065a 0xfc228843506f2 0x40615f8747065a) (w 0x52c2c883570bf9 0x16e40bb86e286af 0x255c15783a308aa 0xfc21f845106b6)) (q (w 0x10241ab80870b36 0x40415d840b0efa 0xfc223803f089a 0x1424046852c810f) (w 0xfc19683f906d6 0x21c14e830f0f0e 0x16ba043c15f057e 0xb3c21a410190f6))) (q (q (w 0x8bc36f83e0855f 0xc24157823706f2 0x11342288365059e 0xccc19a83370632) (w 0x21c19682bb807e 0x1f9c435822e8613 0xb3a187c29d0f0e 0xcb418788fb05de)) (q (w 0xccc19a83370612 0x21e15f803f010e 0x57a15fc365007d 0x84435b4087810e) (w 0x1d2a0afc6b30b02 0x10fc108c5070fb6 0x21c04585b9010a 0x1744344309807e)))) (q (q (q (w 0x6ec39881cf0c4a 0x19a43a5432d810e 0x8441968337887e 0x84616c88bf087e) (w 0x16403d82cb04d1 0x8463a380870422 0xfc10886650fcd 0x27c2af42118e8e)) (q (w 0xba44558211053a 0x16e42aa855b007e 0x114422a85b306d2 0xfc178814b088e) (w 0x9bc07f800e8423 0xafc108400f878e 0x52c0bb85b281ff 0xcda108c1c50b72))) (q (q (w 0x9a6184834b039e 0x83c1b784f50d61 0x99c1d0875f098e 0x141c42784250726) (w 0x1b04329869f0d72 0xafe1bd82fd0572 0xf341b8820f0d75 0x1d7c1c9847d098e)) (q (w 0x83e1bf841b0746 0x83a0f6c1ed0849 0xe4c1e683d10c9e 0x1b7415f81ed0836) (w 0x129c254851d0eb6 0x10fc40381cf094a 0xb9449c82fd0572 0x10241c941ed84d2))))) (q (q (q (q (w 0x1594107c3cd039e 0x7b42b085690ac6 0x7b601f80870112 0x1fdc039c0730625) (w 0x21445f81ed053a 0x21c01f836b08a2 0xb3c10881c50b72 0x7a43c941ed81fe)) (q (w 0x15fc1ff8269839e 0x8bc1c2838b0d5a 0xc6419a83330672 0x16e401f843f03da) (w 0x3fc1678211038a 0x229a0f6c03f088e 0xafe335803f08a2 0x1e5418941ed83da))) (q (q (w 0x7ec30f805d0a4a 0x21c01f86a10d82 0x19a41c942cb8e8e 0x3e12a800e85cb) (w 0x1ce043807305a5 0xb941e5800f0e89 0x2143a38211039e 0xb2c1b58073052e)) (q (w 0x11440a580870b66 0x7142dc81ed007e 0x1742b6400f81fe 0x161c11781fb0a4a) (w 0x7142dc800f0afe 0x2140a585b30e8e 0xdac0398297010e 0x3e07f81ed007e)))) (q (q (q (w 0x10402e87b50c49 0x1b242c5822f0a4a 0x7142dc800f0d5a 0x52c2d987470422) (w 0x1cc14b8087010a 0x3fc0f6803f06d6 0xfc1b58073053a 0x9a42bf400f81fe)) (q (w 0x7142dc843f0d5a 0x741a7894a83f7 0x1d942db84e70b66 0x8bc16886570f96) (w 0x16e4043814b03f6 0x15120e2c2fd038a 0xa7447d87871006 0xcd41998339038a))) (q (q (w 0x7b401f800f0632 0x77415f80ff0422 0x62403d400f8ab6 0x1fc207fc02f0f16) (w 0x2a420b400f801e 0x7413641898e36 0xec440341c589be 0x52c01f843f0112)) (q (w 0x64434341ed810e 0x1ebc20485070d76 0xf341d1852e83f7 0x73c3ed85830b02) (w 0x84621f81fb0f26 0x9563c8889d010d 0x9a601f845109c9 0x1a0435b81910b01)))))) (q (q (q (q (q (w 0x21c45e85ae84db 0x7144a842bf8f22 0x16e40a585b30172 0x1aba0e2c03f08aa) (w 0x111c13481c504da 0x2242aa80850b72 0x11540a580870b66 0x9a63c8803f086a)) (q (w 0x1af42c4872f0d85 0xafc13486890d96 0x11542dc8451088e 0x3c01f8087010a) (w 0x846193821084d3 0xafe2c286c50d0a 0x7ee0fd838f0849 0x1c3c44688390949))) (q (q (w 0x7ec36485ef06de 0x21c13683a3038a 0x114422a85b9057e 0x1a0a0e2c03f088e) (w 0x7142c186bf0422 0x11542dc8451088e 0x64436141c5807e 0x1a2436586bd0b12)) (q (w 0x27c0c44191838a 0xfc2238791038b 0x21a108c00f03f7 0x15540c840ff81fe) (w 0x1e441b5834501fe 0x16e40a585b3088e 0x3c400826908aa 0x8441bd803f08a2)))) (q (q (q (w 0x10a4374850681ff 0xfc2288447084e 0xfc22a849c8323 0x20040c88533095e) (w 0x16cc2aa837b08a2 0x9b601f84550296 0x9b435a873f0bd9 0xb6417882550aaa)) (q (w 0x8441bd880101fe 0x52c2d98451001e 0x3fe01f84550b72 0x7ec1f088310871) (w 0x1ab416b86a110aa 0x9a407f822b0d52 0x3c01f844708a2 0x7ee05385e881ff))) (q (q (w 0x114421a81c506f2 0x84601f8791088e 0x1d1207fc00f01fe 0x71414b850104a6) (w 0x1f7c1b58073086a 0x111c07f87910422 0x1ce007803f08a2 0x14ac154836f0961)) (q (w 0x65c21c86a503d2 0xffc001884503d6 0x1ab435086df125a 0x8ac1c386a905ae) (w 0x12140a583850716 0xd8413882fd06be 0x21c03482b9007e 0x1cc1fc82c8832f))))) (q (q (q (q (w 0x11542dc81970fbe 0x1e4407f844708a2 0xc52039c00f007e 0x224207fc0870f76) (w 0x52c14d82b700ba 0x2941e04197810e 0x13220f4c099038b 0xf6400184e50dda)) (q (w 0x7a425c88d50bc2 0x94c117809f032e 0x22407f824b04ae 0x1e443ef8451088e) (w 0x1cc2e181a3007e 0x7a20f5c087001e 0x65c11741e9813e 0x7a412185bb06ee))) (q (q (w 0x68c01f879108a2 0x65e00780730b86 0x8bc15981e90865 0x7ac1b5819705e6) (w 0xfc22884470fbe 0x170c0d1800f0f22 0x16f2007c52900e6 0x88c2e182370422)) (q (w 0x1ce2ad81a3001e 0x65e01f8451116d 0x1f620d1c09f03f5 0xfc043827d00ee) (w 0x1de0078197046e 0xc3c03b82bb06d5 0x88c10e803f05da 0x65c039800f044a)))) (q (q (q (w 0x15dc240858080ef 0x16e404281cf0fb6 0x7ae01f80870116 0x5ee35b817b0d89) (w 0x7ac25e885b0e95 0x16e421f802305c2 0xfc22884470116 0x52c04385b30b86)) (q (w 0x16e41d880770aa6 0x27c0a580890116 0x1144007821d03d2 0x5ea0f5c087007e) (w 0x21c04585b90112 0x7ac1ec417b807e 0x3c10e81e902f6 0x1dc2e18451088e))) (q (q (w 0x223406241eb807e 0x3c043814b0472 0x120418441fb832e 0x21421f82e102be) (w 0xfc043808b0b72 0x158c107855082bf 0x2140af85610aca 0x21c04585b90112)) (q (w 0x1e24252415f807e 0x1af436181ed06de 0x57c36385890d6a 0x7ac1bd81fb02f6) (w 0xd9c07f824b04ae 0x1cc22384510b86 0xec40428077032e 0x21c044808b0b72)))))))) (q (q (q (q (q (q (q (w 0x7ea045c14b007e 0xddc0c440ff813e 0x68c07f800f043a 0x3c10e803f088e) (w 0xe3c0c8415f91e2 0x1dc2e182e101fe 0x3bc2f6417b82be 0x188c02e807d0022)) (q (w 0x1b1c2c48023069e 0xec40bd86790c12 0x1dc0cb80870296 0xfc19c815f0116) (w 0xfc0d3855300e6 0x3fc3fc84328047 0xfc011836b048a 0x1dc0cb8073001e))) (q (q (w 0x8e0af88f10116 0xc641bc86df0305 0x8c17b836b03d2 0x22c478815f03ba) (w 0x89c039819700ee 0xfc007821d0446 0x2242007c03f089a 0x17ca011c219042e)) (q (w 0x3c378403f8aaa 0x1de14186c480e7 0x209a043c2830c2d 0x1d6c20f408b801e) (w 0x3c40a86f906aa 0x3fe181869481df 0x17920a5c1770765 0x22bc2d3415f889a)))) (q (q (q (w 0x60e141869682f7 0x135a0c4c00f0df1 0x23e42fe4191849a 0x69e0078362832f) (w 0x42a0eec91b0cd9 0x39c41941eb8916 0x7ac2d741ed8266 0x7b40da41eb801e)) (q (w 0x65c34441ed836e 0x21c30f4197801e 0x2fc1ce40878c22 0xee007803a83f7) (w 0x181c107c00f11f1 0x254a108c6c30c6e 0x60c3364227801e 0x8ae00787808307))) (q (q (w 0xcfc24f820f01fd 0x17e443b85fe81ff 0x8e600784f0846f 0x5b40b781290f31) (w 0x1ba121c0c31132 0x3c160406f801e 0x1b6007806c848b 0xb1212ac00f0601)) (q (w 0x3c1634269801e 0xace00782c284db 0x9ca15bc00f060d 0x3c3bb4273801e) (w 0xaee00784688573 0x146a15fc00f0ffd 0x3c37942c1801e 0xb1600786f48587))))) (q (q (q (q (w 0x1102163c00f0a85 0x3c2a442c9801e 0xb4600788148597 0x207216bc00f0a99) (w 0x3c0d442e5801e 0x1c600780708353 0x1432174c00f0ff9 0x3c3a142ed801e)) (q (w 0xbde00786fe85e7 0x9ea180c00f08fd 0x3c380427b801e 0xc260078546860f) (w 0x23da187c00f0a75 0x3c36b432d801e 0x43e007810e8667 0x149a15ec00f0579))) (q (q (w 0x3c29e4335801e 0xcfe0078922866f 0x1c9a0a0c00f0281 0x3c2c74345801e) (w 0xd3e00787e48697 0x13b21abc00f0b99 0x3c041435b801e 0x20e1d582d6801f)) (q (w 0x9ca1afc4d304d1 0xd9626883638e56 0x1f2a1b3c36309b9 0x1b54036436980be) (w 0xe16021806c86ff 0x2400280cb0f39 0x1b4086810b002a 0x4fc23b848d00de)))) (q (q (q (w 0x38c29b86ce800b 0xf940678250802b 0x7fc00281fc80df 0x12344504005895e) (w 0x1d6c1684251895e 0xe2e0f28332870f 0x42a1c7c0e30351 0x9b20f9c06903e6)) (q (w 0x112c31d436586ca 0x106401d85408727 0x4f446843938726 0xe7608e83fb07ea) (w 0x8e21dcc0c3073d 0xa4415b42398522 0xf8626c82b6878f 0xfa1d6c3ad0965))) (q (q (w 0x1314139403f8762 0x1c621fac50f0763 0x9b21f0c05107c2 0x24a431443f98522) (w 0xb8401082b287ff 0x102e269826c8043 0x1b2002c0050591 0xb4220dc2d708ca)) (q (w 0x93c0254207840e 0x1dc41928323056e 0x130c1688733046a 0xdf4180404b849a) (w 0x25c1df42358706 0x82c02540978126 0x25c14884c3046a 0x12e12682d10a16)))))) (q (q (q (q (q (w 0x69a04bc5dd0591 0x1f14172420b863e 0xf34161881a846b 0x107e0648114849f) (w 0xada1a7c779069d 0x17e43028291049a 0xe1c21d44338bfa 0x4be0e0812e870f)) (q (w 0xe1a1afc35f05ad 0x102418443878386 0x1a4408854e8613 0x10ee18582d08873) (w 0x183211ac235077d 0x16521dfc62302ee 0xb9221fc30b06ae 0x4b40d444418cce))) (q (q (w 0x1ec43a683b28353 0x11f647f82c888d3 0x5cc0df804900d9 0xccc23b802702e2) (w 0x9e164807306ae 0x1442024c37f03f9 0x346075811701a2 0x16521bfc073096d)) (q (w 0x47c419447f8666 0x4c427581150903 0x22c4185837e8263 0xb7c1a9437f803a) (w 0x11343e5860f0b8e 0x4a43bd84b906de 0x132438d8163003a 0x236c4a68079026a)))) (q (q (q (w 0x112c221883685bf 0x85404f82df0006 0xb7e1bf871b043e 0x113427282830c1d) (w 0x9fc1bfc5c10896 0xb7c38d82150426 0x62429882b284ff 0xf9216fc2cb0ea2)) (q (w 0x5ee2d385ad02f6 0xb5a1fcc23307f1 0x13ec2cf44858ace 0x127622585e48917) (w 0x168c3c288e50875 0x3ac1e2449f8b52 0xe1608e8384878b 0xaf2258c7910c7d))) (q (q (w 0x52401e42bd863e 0xeb432a40d381a6 0x12f644f84b6875b 0xab2261c4510c3d) (w 0xc2a25ec5c1097a 0x12f403484c59162 0x131e3a882ca897b 0x91213fc27f02d5)) (q (w 0x3f40694245851e 0x10f41ee40d38fe6 0x1fea07ec1350802 0xf7604d809f042e) (w 0x3f4483443d91a6 0x3f621e809f0ff6 0x5a40b680d31081 0x6b43df40d3826a))))) (q (q (q (q (w 0x10f616e81a6835b 0x223a13fc27f02cd 0x1c4214bc225052e 0xb3c04c41ef83de) (w 0x136614284bc89a3 0x42226fc5350979 0x8b414b410983ca 0xa5e1678544845b)) (q (w 0xc2a275c2870979 0x132c25e44ed8bc6 0x13c6109873a8997 0x12f21c3c11d070d) (w 0x4412e44f5906a 0x5607b801484bb 0x942121c11d0485 0x106401d41e583ca))) (q (q (w 0x3be0f380ee8077 0x10f20f3c7b90b21 0x71c1e74251895a 0xadc1f988e2838f) (w 0x155c0c08622879f 0x13ee0ed8812895b 0x36644480d90ba9 0x166433080510c21)) (q (w 0x79e0f385aa8a03 0x1b0a1dfc3bf0be1 0x141e303863702ee 0x1654316847d0c19) (w 0xfd447145098616 0x143618f866c87eb 0x1cc42b681cf0c49 0x146e10786ca8a1f)))) (q (q (q (w 0x1202286c50d0cc1 0x51c18b41238246 0x22042884147862a 0x1c6c04f8404862f) (w 0x24140d34481853a 0xcbe133832e8a3b 0x18d4302879f0d79 0x149e0ca830a8a4b)) (q (w 0xb92296c0830609 0x207a1b1c24d06c6 0xd3a297c23306de 0x24842fe434f8106) (w 0x11fe185847e8a63 0x1a0c337852f0d01 0x11c09745358d12 0x237c1908768808f))) (q (q (w 0x9941dd412f8312 0x32c1c8425f84be 0xdbc30d40cb819e 0x4444340cf8c3a) (w 0x7be07181ee8777 0x21ea29bc3ed105d 0x1264164453b8e36 0xbe617c836a8a7b)) (q (w 0xb9e1cc842f05cd 0x8be15a8249045d 0x832124c90d0c69 0xe0413080f908f6) (w 0x1a8c0f08670841b 0x7861c1837d0cfe 0xf1c34582b90af1 0xad61a585ae84c3))))))) (q (q (q (q (q (q (w 0x185c15cc08b0d2d 0xecc36a83728697 0xe0609a890a86d7 0xe6a1ccc4b10135) (w 0x36c1e0442f87d2 0x135427140db8736 0x1084384439b8db2 0x742210c17d02fe)) (q (w 0x4820e8c0b1013e 0x149c475447b8186 0x12f413880c30242 0x159c26285af0963) (w 0x16e40f185b3013e 0x12c61bd84b089ab 0x1ec04284d90c1d 0x136626280e100ae))) (q (q (w 0x1324126829106c9 0x9641c082330006 0x136400e809f11b6 0x3843ee84bd04e2) (w 0x6e21b2c2fd098a 0xd9425c44d99212 0x8021b2c4d51166 0x148400c839d0196)) (q (w 0x136c257846b09fe 0xaec07b84e109ba 0xc9c0f182ed04aa 0x9341b785b9039e) (w 0x2243ba4019897a 0x13f40c880cc8197 0x12fc26085050a16 0xd641708273096a)))) (q (q (q (w 0x137c191832506de 0x12f412682330522 0x3de276816c819b 0xc26482910031) (w 0x23c25182590702 0x12e404f88db129a 0x135425e827105fa 0xd9427384c50fba)) (q (w 0x148c1d582548033 0xc2ac8291049a 0x4a425c85c30992 0x5940898080811f) (w 0x23c0dc89150292 0xbf4069837904b2 0x13143ee84bd04e2 0x96404780f682cb))) (q (q (w 0x594276809f0f36 0x135425e827105fa 0x10c426287dd06ca 0x1542047c3270032) (w 0x137c06685190196 0x15f421884c505fa 0x93414882330ae2 0x161c12c8583097a)) (q (w 0x9c417e80d306f2 0x160426287dd0aee 0x640478967097a 0x16cc1b284d5098a) (w 0x130a00cc5b903c6 0x22b408e801909d6 0x81408e8019097a 0x5c41d940199162))))) (q (q (q (q (w 0xbcc1f7840c811f 0xcb43e2812b077a 0x93c15582c908ce 0xe1c131811d0386) (w 0x5cc13185d7079a 0xaac16484af0766 0xe1c08e81c3049e 0x1a9c32c85db079a)) (q (w 0x12bc04786230d7a 0x23e311811d0592 0x32e07581050fd9 0x3360c082e10995) (w 0x55a082c26507ad 0x126400f8071033e 0x5d404b401f8592 0x72439b83848257))) (q (q (w 0x16fc0bb809682cb 0x72644c803a8303 0x1c404b819f0581 0x78e204824e839f) (w 0x13220c8c36f0321 0xc743af424f9056 0x225c26442558636 0xaee230863e84e7)) (q (w 0xbb610c82151175 0xa442ae82e10d11 0x170a134c26904da 0x10142644323905a) (w 0xcb6259864c864b 0x1ca14bc2ef052d 0x78c31b43598056 0x10fa1b2c63d0c6a)))) (q (q (q (w 0x1d8435c41e783ce 0xa442048300870f 0x1440e181a4873b 0xa7614e84c8834b) (w 0x1322099c1330991 0x100c26443bd8802 0xdd61ba84c887af 0x13221bdc3ed06f5)) (q (w 0xa6426443ef87fa 0xa6e14d84c88533 0x1322152c3ed0549 0xfb41bc4135826a) (w 0xff63fd84c886f3 0x1322200c55f0991 0xac426444039006 0x101636684c88563))) (q (q (w 0x1322206c86f0991 0xfb40a1443f90d6 0x104e20984c88287 0x1322101c2030991) (w 0x105c2644185830a 0x118641f84c8882f 0x1322233c8fb0991 0x1054264446b9122)) (q (w 0x128e48584c8882b 0x132225fc87f0991 0x133c26444c19016 0x9061f682408987) (w 0x302262c9030991 0x7b426440c187da 0x8e01184c883db 0xa82265c7f30991)))))) (q (q (q (q (q (w 0x24c426442a187da 0x13561f6864a899f 0x132207ec0fd0991 0x34c26443dd87ba) (w 0x136e1f6885e81a7 0x51a24fc3ed093d 0xfb41a7414787da 0x120624084c8869f)) (q (w 0x12c2117c22f0991 0xfb40f044b187da 0xe061c084c883c3 0x23121f6c34b0c5d) (w 0x238a264c8c30032 0x9341e744dd86de 0x4940e980ca879f 0x3ac3df871b013e))) (q (q (w 0xbb429d41d385da 0x114c44f85e489bf 0x23f400888b689c3 0x14b2008c45309c2) (w 0x1040938019064e 0x74c001876512ce 0x46008889f0b82 0x1dac1478083056d)) (q (w 0x10400887ab064a 0xc3b285c1049a 0x27c02e889f04b2 0x1dac09541d38e36) (w 0x9044a7894b0b66 0x17444f85b900d2 0x4ae00881bb03a6 0x111409584430781)))) (q (q (q (w 0x27c02b801103be 0x29c04c80a50152 0x4ae04d871b0366 0xb9a03cc0790ecd) (w 0x221c25982cf07d2 0x84c04f8079022e 0xf3a03cc7ab0256 0xb9416083ab0f8a)) (q (w 0x744a5817505ae 0x3740d78767064a 0x17042dc804100f2 0x227c12c80030eca) (w 0x4ac10b809f00ba 0x443d585b3116a 0x5d43e9839e80f3 0xdbc00e894b0972))) (q (q (w 0x26c11a82130ece 0x1e4126853701ba 0x125c04f85b9029e 0x22d444f85c10596) (w 0xbec29b41178022 0x53c03c81170b8e 0x74249894a822f 0x4ae094871b0ece)) (q (w 0x6e419282170135 0x22d403c81170256 0x4604f80110b72 0x1e400884df0005) (w 0xccc3a04011831e 0xb941b7890080f3 0x4ae1d188dc822f 0xb0208ec11d0881))))) (q (q (q (q (w 0xcbc21b41d3825a 0x2192120c409109e 0x13c03642b7898e 0xa40c4825508b2) (w 0xb5c23282b7004a 0xa6222860a804b 0x32a027c12907ad 0x7bc35a425586ea)) (q (w 0x39c20f42b78c46 0x101c02742fb8156 0x3d42828738809f 0x18242fa86010656) (w 0xed419640298052 0x1ef42d940f5843a 0x14441bd432b8152 0xcbe0df82a6865b))) (q (q (w 0x1a52090c09f0241 0x1f4409043cf9222 0xdec0e243e98a22 0x110c222877b07d2) (w 0x3d404c41c58b5e 0x111422181c5017e 0x170207ac5af071a 0x1d941e38003049a)) (q (w 0x20e04181c58082 0xb5a0fcc17703f1 0x20c040440b8816 0xa44103441f8e46) (w 0x178415085c70812 0x227c09042078106 0x6c409482068243 0xbb43ea41b18106)))) (q (q (q (w 0x26414383ac840f 0x81c0d883d90b82 0x44408987630992 0x1efa0d8c0c30b86) (w 0x7e4305420785da 0x81c0418882875b 0x6c40a2876d0992 0x44c08885c30162)) (q (w 0x227c09080bf0186 0xa8205fc8b101ea 0xc9c316805d10f6 0x18f431d856f061e) (w 0x6ec0ea81450666 0x1e2088c89f0ed6 0x1e3c068837b075e 0x6ec08881df1116))) (q (q (w 0xd9431d40798ed6 0x16e4496809681a3 0x26428840978ed6 0x14f40ac411185da) (w 0xcac00e80b30b66 0x4443b585c3083e 0x183c16e82be8243 0x5162f083d90656)) (q (w 0x170a0acc87506bd 0x9a20a2c76b028a 0xb04094880910ea 0x1d4401f81590bf6) (w 0x1f20acc5c30596 0x5140ac80890106 0x4441bd876b0b86 0x774126868880fb)))))))))) (q (q (q (q (q (q (w 0x10cc292820f04c2 0x10402e8057069e 0x12bc16887710102 0x7403e40838592) (w 0x4443b585c30106 0x23343c7407d8242 0x4441bd809700fa 0x22c405f889f00f2)) (q (w 0x227c1bf407981ea 0xcb423d407980f2 0x227c05f80790186 0x1f8c31e40798b5e) (w 0x9440fc407d8a1e 0x2261e681168107 0x16e204bc3a50849 0xce43a340f5841e))) (q (q (w 0x259401b411180be 0x9c425e8072806f 0x1b2a08bc4b7003a 0x143c30641218cf6) (w 0x85c21a407d80fa 0xb2c09688ca828b 0xc25c85b706de 0x6c649e81f282b3)) (q (w 0x75622384510345 0x12e41d1835d0a3d 0x7a42d7892d082e 0x16e4001809f07b2) (w 0x1784272871b0152 0x85c13884bd113e 0x113422881d5022e 0x85c22a85b3088e)))) (q (q (q (w 0x85c226819883bb 0x77608b81dd1162 0xad20f9c16f02cd 0x85c38d81f3113e) (w 0x7ce08b88d90336 0x7413884bd0815 0x7cc01c4207851e 0x16bc05c874e8073)) (q (w 0x252c44f85b30972 0x85c00e85b9086a 0x94601c811703e6 0x9861148253053d) (w 0x227c2d9857302b1 0xa7418681450e36 0xa3c10b8271097a 0x49a0a2c11703e6))) (q (q (w 0x49e30785c7100a 0x7741478271097a 0x94401c81450496 0xe412b81268073) (w 0xa3c13884bd04a2 0x133a01cc24b03ba 0x29605380a50152 0xbc10b8257054a)) (q (w 0x102a093c1170072 0xa3c13884bd0546 0xbc13085c3003a 0xbe09381170072) (w 0x16bc3b6890d0b6d 0xb24246809b113e 0x49c10b871b0006 0x9c425e8117005e))))) (q (q (q (q (w 0x170c1188206805f 0xbe0178277059a 0x1c3201cc5290675 0x14a420141178a52) (w 0x5162948340824f 0x223a0acc5290819 0x14a442541dd8a52 0x81e29484f083e7)) (q (w 0x8ba128c5290fbd 0x245c0fc422f8a52 0x9a6394859484c3 0xea2151c1c303f1) (w 0xbbc15742a586ea 0x36405883c0856b 0x3ac221841501d2 0x23ba06cc37504aa))) (q (q (w 0x7044aa40e986ea 0xabc26d880c84ab 0x89414f8126859b 0x1134173815909a2) (w 0x111c127837508a2 0x49c10981d4824f 0x56636d806c824f 0x185202fc05f0629)) (q (w 0x83c30541d58116 0xc7418d85ea844b 0x8bc11d424f8412 0x187a11dc7670e8a) (w 0x18dc30386c30546 0xa64169429f8d8a 0x8be3b3822f0476 0xdd4117807f0089)))) (q (q (q (w 0x1fe1ff8356808b 0x185a117c20f0d85 0x179c1f5423b888e 0x12c214cc8b10ace) (w 0xc2c14c80c307d2 0xa6607088b10ace 0xa6409a88e90b5d 0x251c07088b10ace)) (q (w 0x16ba14cc8b10616 0x159c18582a38022 0xa82173c0e11162 0xc2c25e827100ba) (w 0x1912177c0e11162 0x13b412d80550522 0x2cc09481350006 0x85c321864d05da))) (q (q (w 0x9c446b816b02d2 0xab41738299097a 0xfe202ac8b101c2 0xdbc32283950ee6) (w 0xc1fe825b0466 0x236446d84b907d6 0xc2c00e84bd04e2 0x21ec1bb80b31162)) (q (w 0x1540b180e1055a 0x13d432841638532 0x9641fe82330522 0x236446d84b907d6) (w 0x10402e8765013e 0x12f413880b302c6 0x15407082ad0532 0x13920b1c8b10616)))))) (q (q (w 0x253425c8131019a 0x16e40d783d911b6 0x15400e82ad0532 0x38413f88b10616) (w 0x19120b4c16302ce 0x194412d836f06a6 0x12e424888d5042e 0x12f4138871b11b6)) (w 0x154016801d055a 0xde413f88b10616 0x4a414c80e108c2 0x1560b4816302ce))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,122407096840672632358789126),(1,1917034),(2,30225580753351522822406175),(7,136354878382177),(8,118210050777247),(10,901317066687058527838989049899),(12,8389353535),(13,12416393279),(15,18740600972546912804921369),(16,12618117929806504124441),(17,107214867447922),(18,19109680920556404770813433789320282143),(19,247607957531455681559630463007),(20,511825890805472140856077722201193181806646),(23,14161666199),(27,963870936175665182),(28,1139532216458084546),(29,126456119107681),(30,98967590625448),(31,1116998272919207993),(34,1058472920454709362),(35,409863304178384925),(36,292768064666329114),(37,309519770386672096487546535967),(38,213862125977699),(39,115456573587507),(41,8043645193034236928064),(42,12349530175),(47,8117553791813754798236),(49,113262180835386),(53,1288077325875011610),(54,157234323775514),(55,7464223873909382567510261274869794),(56,34086941048854),(57,4161003542),(58,102815948431406),(59,1135039055814991951),(60,69823362131476081516896302),(62,1135012671697158205),(63,74961001739456566415335486),(65,299610809352780439751502561335),(67,1080987069697179706),(68,37783175123059703584112682),(69,8389140539),(71,614088988508747883508341940279),(74,11289668611578937106450),(75,13872496542763081728041),(76,1589415),(77,1589419),(78,102266997989527),(79,227),(81,14905419600110310195234),(82,119861130313842),(83,1589421),(84,1589429),(88,98967590600871),(90,13208413748962376736809),(93,10846928735012546469894),(95,4685766513304089212805740812460078),(96,8523413677836462268531),(98,1040455772025569454),(99,1058470172011749578),(100,126456052383911),(101,9298240006267967332527),(102,299615645461887267889878343702),(103,8634112156672665083962),(104,5111781310923889613309658511425596),(105,842273745968218226),(108,8855495628299160641650),(109,9150666051479267647654),(112,1523775),(114,247606446115881703097323814922),(116,614090803705735646922770079858),(118,102266259734699),(119,37783396411922745173442591),(120,128655344107691),(121,128655344124075),(122,12885893175),(123,475425499119963077404219588671),(125,98967926169768),(126,12550856818),(127,9150666047629634830391),(128,1058448728715903022),(129,9298023808193931911324),(130,307042076882518938999410982946),(132,1360122824748253222),(135,34088014921766),(136,8302021228702559617179),(139,9150666051479267770566),(142,7181131823),(144,9298276029016866521177),(145,1085466478256726191),(147,1058472921126355058),(149,108203325485551235583762470),(151,8043708243429020074046),(152,72844680538322124993282214),(153,102816485367922),(154,102816619585650),(155,1040438178900009135),(156,1080983771161567322),(157,206716307021912),(160,20605488388512722794080815482061471806),(161,837770147146154099),(162,995415927595483293),(163,986405979695562867),(164,102816753819802),(165,11806479223652350386231),(166,1135043461982617789),(172,292768064397893658),(175,16712073422),(178,562982392370028573),(188,13893132430),(189,111230473644551597720403998),(192,8295815049477050233388489333080098),(193,1135030265225117809),(194,76171477238698530483658866),(196,53332488683582),(197,131955221282874),(199,14429708342),(200,896306371617738378730550288463),(201,113262583488576),(202,118209916428351),(203,1117012566569861185),(204,1116999373102178463),(205,64),(209,138554573152450),(210,94905288935630121780789279),(211,193520556802136),(212,517946396431958042),(214,7158187983745028841627),(216,91283197593862228012294175),(226,856725236946831424957145047127),(227,14020088509751536082989),(228,6789226074074258546785),(231,19647332230746032105054230),(232,9187564043223227007144),(233,4243030392569445408790),(234,981886981737496641),(238,9335038905077571535002),(240,1666451723256750181),(241,37783396492999086156791868),(242,1950159254032228399),(243,1116998272919257118),(244,136355549864130),(245,11677450282),(246,6936818041063652671602),(247,11142315362309506523183),(248,11437373169657520209951),(249,986399382491603098),(250,67707852753721205614714937),(251,6899915548466227757198),(252,11806461178467314008119),(253,1121523314097250473),(257,9298276030114432434290),(258,12886327359),(259,76472638732920062094139546),(260,67),(261,1585335794821455960),(262,2211005499581924213504224828604426),(263,8120705079),(264,1117024661869609072),(269,1769969634775760962),(274,1135007169977983041),(275,66524816007215),(277,35737886253078),(278,9335038907827223019674),(279,1117024656499941431),(282,481939041164967978),(283,1139533864852963382),(284,4243165518152533000218),(285,139100703948858),(287,117661570236615),(288,517249969361716922252418954640480748929052),(289,571983612963129057768741756954),(290,1540347076943732806),(291,127008761258150),(292,11142887368390785589295),(295,307044495029306098179413598260),(296,1013431426891710658),(298,11584848044704326213661),(300,8670987648019868377263),(301,1053962723422486682),(302,70730646931632093517963423),(303,199018786078797),(304,36573216069579422663368735),(308,11806780985168013778974),(309,1080987069697228864),(310,1540278906820018198),(313,1017933926738837618),(316,11437499272096421175334),(317,3579082729848245280797),(319,1121499123901980838),(324,9150666051479267721384),(326,138554572243041),(329,1441218405574623273),(330,194621209362531),(331,75264118786712700272099528),(333,120410819158130),(334,120410953375858),(335,6490995069910590485377454237941822),(336,8634062632476034154611),(337,118210050646062),(338,71032915284523648158122098),(339,4125806661722910743014263376384913609589063714),(342,1425471),(343,127008090284239),(344,124259109585010),(345,1540279456911474710),(346,1121523315909517519),(347,747790745615525802462866235439),(348,1135030257842659387),(349,15034073283),(350,37782510941182860370337823),(351,4612231017210124419128),(352,279253966913945622),(353,3383358),(354,544999332492329016),(355,62129655578686),(356,3539006),(357,3440702),(358,8523377664983972364403),(359,14497276099),(360,3407934),(363,3506238),(365,122408203798455938494070850),(367,66194370657973198062600214),(370,3473470),(372,3383355),(373,129205167022126),(374,129205704024239),(375,1053962723690176575),(377,562985691509047338),(379,4243233078742872473638),(380,1013430875927609497),(381,8486344547104082747565),(384,522480785270915134),(385,1117024657037074511),(386,12765628834750780792858),(387,4464634545523806371902),(388,4612231017211466842174),(389,12886196287),(391,4612231017210392854588),(395,8670811983991746445390),(401,157244524519455),(402,124258908258418),(407,276878198151856822737083150989925393887339331652485154),(408,307039356319764441765379588124),(409,4362584124),(410,6912663599),(411,32989308600346),(415,517946946456313882),(418,37783396492990289057349692),(419,986403780672577695),(421,1135030263882711105),(422,106394770402106484743479383),(424,10551974491763392094230),(426,436884902009831455),(427,4362584120),(428,47832917008415),(429,66196141802114400809312278),(433,481935193209880638),(434,5111761502068322471545551217737788),(435,190770569625670),(436,986395533261389980),(437,37782289463144991978414102),(440,194620672491619),(441,1288079525166702614),(442,129208120270962),(443,15705358563),(444,15436898419),(445,15705333875),(448,8338910223695779127410),(450,157234122448925),(451,9150666053128802877545),(452,1135039063399415980),(453,4362567727),(455,481917599077490714),(457,1085493966919884864),(459,896344757853309730557782392874),(460,1400910),(461,217903744076362342719560278047),(462,37783396492990838746046526),(467,1621357445551800360),(468,8670987648569691291822),(469,3514715),(470,792357794184452453282332786748),(472,235850546364486),(473,1441220604597854264),(474,1117024664621220008),(476,1040455772025577647),(477,8486434619096563007647),(478,134155586650226),(479,9150449853955188408377),(482,1062978719843836079),(483,12765664862997775466522),(487,9298276029017134923869),(490,7707625169460437423101979533148226),(491,134154512908402),(492,2031736),(493,1139543212648317098),(494,102816619520114),(495,1053944579131490446),(496,409872651033993247),(501,13020627127),(502,1135030264286101600),(503,124808731189362),(506,32342381646400779262148650),(508,103367400792108542871592982),(512,9298276030116244635762),(514,986407080079966322),(517,391858252256100374),(519,972895730301067417),(520,13872514559911175979064),(521,1121520564580032626),(523,9298276030114096889970),(525,4161003546),(528,61147023406922231557743041756325683234),(534,1441187618913443865),(535,1085494518957351078),(538,127008023109826),(540,11806208973589243486237),(541,27918860446),(542,1585333595798208599),(543,8080646800015688802418),(557,13651153631026661179442),(558,14315123789751604543522),(559,15089887040847405711394),(561,3481969),(562,3514655),(563,138555109695602),(564,37783174906860530037088278),(565,1017928976990388338),(566,3383583),(569,481935191867514911),(570,1085494518957400233),(571,3547423),(572,14499591230488700059682),(573,8523413693231168676015),(574,50031940296735),(575,105563719958558),(576,120410953236594),(578,28724166703),(579,842273747646120104),(580,1966177),(581,9298167939323516395550),(582,3547439),(583,3186995),(584,1058470169796796570),(586,563003285842886718),(587,3449143),(588,3547447),(589,1966304),(590,16711942350),(591,579425458704447166655320440862),(592,8338914727845095194738),(593,1017933376915914866),(598,9150422813657874776121),(599,3547457),(601,15571148995),(602,1824012830304206914),(603,1294366),(604,1884262),(605,1837523629186318402),(606,639039),(607,1058472919582457970),(608,1058472919582482546),(609,1117025214511202418),(610,1135043458090066034),(613,842273747041992818),(614,2842967),(617,3514711),(618,6936818044912748806259),(619,13356005721448725102666),(620,463043378348817688168171225151),(622,109412029908202684592807978),(626,1966192),(627,1277980),(631,3514721),(636,3383655),(637,139101241565341),(638,3449191),(639,3481959),(640,8043708259925788049435),(641,118488602818776422807289944),(643,9150666030035837517881),(644,981890284366577728),(645,3416427),(646,9298140911124588765262),(648,1058448728514674830),(649,1765472633627656232),(653,1135043453861240887),(654,123323420671525002857349186),(656,3449203),(658,96723216208178772049739838),(663,886401642377635721902182555727),(664,8043618185727237677083),(666,59487983428382150590640564383324520527),(667,842273197286178931),(669,1058452577610752154),(681,1245208),(684,111829881547431942942285874),(691,12885418031),(693,2454431560583041301546289728946210),(727,1425454),(729,1490998),(731,1523770),(732,1572928),(735,123617277192009961460531234),(736,1687630),(737,1753174),(739,1785946),(741,1080987069697146934),(743,562999985562935327),(745,157784281153595),(752,2064508),(754,16107962574),(775,1835104),(777,9150593984536695742522),(796,1139531116342124698),(841,1080987069696950302),(872,1117024662808625249),(873,1117024664017289336),(876,238048629997624),(878,3449209),(880,1445722008624889912),(882,8264979067335235330075),(883,1121523315976298665),(887,2892063),(891,3088695),(894,131951999328286),(897,127007486197961),(901,127008023109834),(905,131956025860186),(906,131953878376506),(907,131956429242426),(908,157236270161951),(909,1589427),(910,123158188138560),(911,1288114711418036255),(914,1044962122311065775),(921,3948017612972844769342),(922,3416379),(923,2580767),(926,3481903),(928,131956429291584),(930,116561924391106),(931,14765744323),(932,3383607),(936,3449175),(937,3209985700644520189978),(940,1040432131183337622),(941,3416445),(942,9150593972441799458873),(946,102815008776282),(947,14430003350),(950,986391134678106271),(952,3416411),(957,15503745190),(959,13208413754460270542886),(966,74962256293718160435437736),(967,810744151738220686),(968,1695939),(969,37783211921949166332772408),(976,9298275992726473170974),(977,3416435),(979,9150639008432972570679),(980,828762947891413043),(987,131951596675096),(991,106664440488106),(992,927843785403801658),(993,13872496542763753201720),(994,3481963),(995,96218677321870),(997,14698438810),(1000,113810124955694),(1003,131955221332032),(1012,1013431422864801934),(1013,113812541137055),(1018,972895730300870809),(1024,9150666051479267893455),(1026,4612122917624525439038),(1030,1040449725517127830),(1039,13208413754460270772294),(1041,12765561280205473407007),(1042,614085967264501865862003212471),(1046,157236001693727),(1053,120960977158219),(1054,11142968456277848973359),(1057,11806479223652350410805),(1058,1044962122311327951),(1059,6899906535768945041562),(1060,1058470170803519662),(1062,1058472920723677391),(1065,932332544376094766),(1066,8634116677871190270156),(1067,10551947485560669921311),(1068,1053962174002225353),(1073,127005942538415),(1075,309521584070535900716010537016),(1076,106665245892762),(1078,1040432130981044275),(1080,131953609941046),(1081,13825916982),(1084,9298086808003528859707),(1090,1058449279075868826),(1097,123159128260666),(1101,13020553358),(1103,13892968607),(1105,986406528377864306),(1108,1040455773166624934),(1112,193),(1113,1491007),(1115,1966286),(1116,15101091964),(1117,1058470170803527855),(1120,13826023521),(1124,1657391190910009447),(1127,132501755133982),(1139,120410617364555),(1143,74962256293718161173700783),(1158,166033436925999),(1164,175926222970921),(1166,138544975421531),(1167,2535548817784198396374167327146018),(1170,1080966171660509242),(1171,1135020364117450849),(1173,136343804387383),(1177,9150639005135377129515),(1178,10552672637127211860092),(1179,828762947891486873),(1180,138554572914812),(1181,9298140900131283918875),(1188,85222285762590),(1192,175926222979119),(1198,9298032817043125141660)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577747,get4 s2577747 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577747 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe041fc84cd0389 0x252404f87650a22 0x12f4138801d02c2 0x17402a819500d2) (w 0x58e458830b01c2 0xc0e2824d06cd 0xc2c07082710eca 0x96425e82331162)) (q (w 0x38402e827106f2 0x12f41c688b10616 0x59c09a80f682cf 0x81407088b102c6) (w 0x11ec25c40f79162 0x65425e8271013e 0xab4458830b00aa 0xc2c0ca85c301ee))) (q (q (w 0x170a07bc0551162 0x22c41858055032a 0x59e1ee80e082c7 0x96c2e3824d07e9) (w 0x12e410b836f0466 0x12f4138809b0006 0x2fc06e816301ee 0xc2c02a81950ace)) (q (w 0x38407580e71162 0x52407040bf82ce 0x2fc0fb80f700aa 0x14ba05fc05501c2) (w 0x10a4069852b09f2 0x12f406683a3003a 0x5bc07088b10b72 0x58c17080f700aa)))) (q (q (q (w 0x2fe05f82ac819b 0x6543e5853b05dd 0x132c458830b00aa 0xab407b80e1017e) (w 0x196c0c6848681a7 0x12e42f080cd03b2 0xbb4328847b0032 0x1c6c2a9809f0b8e)) (q (w 0x6e40db813109ca 0xc2c0ca84bd04e2 0x2fc02a801b1162 0x34c15680f701c2) (w 0x22c426c830a8033 0x15400c816102ba 0x22cc15680f701c2 0x4a420383bc8033))) (q (q (w 0x15600c83628037 0x7fa05fc01906ad 0x641ac40cd8032 0x38600c839a81a7) (w 0x200207bc4a50199 0x16ba098c2af05ea 0xe12085c0190216 0x1bbc21e41498ba6)) (q (w 0xbdc0a9826c82bb 0x9d41ef41538032 0x1ca0b0c3b90186 0x640f540738032) (w 0x42e083810a82c7 0x9520b3c4470d89 0xb0a0b4c3510e6e 0x6411c416b8032))))) (q (q (q (q (w 0x6be00c8260832b 0x16ba0dbc0190589 0x7161048019000a 0x69c105813d049d) (w 0x11b436e84e9084e 0x4f6035875308e2 0x7f2086c0190219 0x6403641d98032)) (q (w 0x55e00c815680db 0x56a0aac01902a9 0x640c4415b8032 0x7ae00c88048313) (w 0x12520fbc019057d 0x6416041fd8032 0x81600c82c683ff 0xb2a11cc0190591))) (q (q (w 0x6416842558032 0x9b600c82d684c3 0x1cca14cc01905c9 0x82416d42ad8032) (w 0xb061048330857f 0x12ea161c2090969 0x82410d42c58412 0x1c600c80708437)) (q (w 0x210a163c0190f25 0x6443342c98032 0xb46104856a8597 0xc1a16bc0190601) (w 0x6418742db8032 0xb9600c833285c3 0xf52087c019021d 0x82400042e78412)))) (q (q (q (w 0x82400c81408003 0xbbe00c83088283 0x9a149c0190525 0x12a013c2090032) (w 0x6411a404b8032 0xb7e00c82de846b 0x12215ec0190579 0x6409740498032)) (q (w 0xbde00c847c825f 0x1492180c2090a39 0x82400243078032 0x82421040058032) (w 0xc2e00c86d88613 0x106a00fc019003d 0x82448f430d8032 0x73e00c81ce861f))) (q (q (w 0xd92195c0190739 0x640f1432d8032 0x60600c818083c7 0x7e2041c0190105) (w 0x6404441f98032 0x90610482408113 0x74a198c0190815 0x6406841d38032)) (q (w 0x82400c802481a3 0x82600c83ac804b 0xa7a0acc01902b1 0x6403f429f8032) (w 0x1fe09481568033 0x13e0db804f03fd 0x6620ffc01d00e5 0x16d400241999162)))))) (q (q (q (q (q (w 0x22c2d643338c32 0x7640d0810a8677 0x12341a7c06d0683 0x121411c8465095e) (w 0xd4e48685ae86a3 0x1af2055c0ab0191 0x181431a861d0296 0x27c06340c98d7e)) (q (w 0xd5e14e8312818f 0x42a1acc28f07c1 0x55a1aec239091a 0x55e0bb842707e2) (w 0x11721afc24d0cd9 0xb9405f81cd02fe 0xd8e0b584a50592 0xd9614c873d0219))) (q (q (w 0x11aa063c257018d 0x3ac062436786ea 0xdfe011809a81d7 0x7401580810b2d) (w 0x2043b385c28103 0x10424b815b003a 0x4b406e81a904aa 0xe7c08980b30b6e)) (q (w 0x20604f809b0426 0x2040d4c84901e5 0x20604d8215013e 0x2042fb83b90351) (w 0x26c10a8213013e 0x3cc26080ec8103 0x27c040837f0772 0x20604d82150426)))) (q (q (q (w 0x16bc3bd80b3021d 0x37404f82130772 0x27c08b40ed8136 0x8741098443088a) (w 0x35405840f38136 0x314259839f01ce 0x11441da40b18426 0x2c425980ad089a)) (q (w 0x1d1c02d8349043a 0x87c110809f0f96 0x26c04080f301da 0x39e099832481ab) (w 0xfcc3b3801d02b5 0x95411a85c3092e 0x934073804b055a 0x2cc08981790b82))) (q (q (w 0x2c4062839f0006 0x85c04f80dd01d6 0x16cc040809b0426 0x171c307831f01da) (w 0x43e07985e101aa 0x39e10b80e70161 0x1d9c16782f10069 0x170402585c302f3)) (q (w 0xe7c001811304fa 0x178410980eb018a 0x39c06a85c701e6 0x27c04d808101da) (w 0x1e2025c10f00d2 0x31405781070022 0x39c02585970162 0x20404d8213013e))))) (q (q (q (q (w 0x3740b1404b81da 0x1b402087ca8103 0x3c405583de815f 0x2c608887ca8157) (w 0xcdc0e088b10c4d 0x1f2c020805909ce 0x85c06e83470b6e 0xda2062c09b042a)) (q (w 0xe6206ac7470686 0x10403640e7850a 0x9b423280ae80db 0x2be04d80c5096e) (w 0x31611983b104d9 0xa5c0c7814b0cb5 0xcc2075c217043a 0x170c11980c505fe))) (q (q (w 0x21403d801d01d6 0xcdc02080510b2e 0x9c40b584a50386 0x440bc407b8972) (w 0x137406283dd0b86 0x3741768003049a 0x191c14c87c50b8e 0x26c04080af01ce)) (q (w 0xe02584b90732 0x11c273807b1171 0xc22a85b70b72 0x2bc2e380e70c8e) (w 0x37404d804b0732 0x4643185ae8007 0x105a023c0b302b5 0x9ba025c09f0e36)))) (q (q (q (w 0xf7c2d7407b84ea 0x46c06b80fa8103 0x1f419f40858232 0x39e16c82ae81af) (w 0x12a047c08f0d95 0x12941a0404b8152 0x3ae11c848d02d6 0xe9a03fc07f07ad)) (q (w 0x8d2076c2c30a0a 0x16ba004c0090016 0x7ec2d7400b823e 0x3ce18584f281e3) (w 0x125c3a881570565 0x3642d740fb8dba 0x3ce079820a81b3 0x19f2087c8bb0b5d))) (q (q (w 0x3043c641118dca 0x46e19781d88233 0xe8421486f704f1 0x9e01385fe82af) (w 0x920adc20f0b55 0x9616e820b0bbe 0xf220b1c2dd03f9 0xbea001c2150006)) (q (w 0x754345411f823e 0x63e16e814082f3 0x57618f815d10ad 0x182209ec1770279) (w 0x6a630186010282 0x8d405f87a70c09 0x7ee015887283ab 0x85e141843d0cd5))))))) (q (q (q (q (q (q (w 0x1a9a0adc15b0b29 0xa14088413b8276 0xefc05f421f861a 0x11404e82028443) (w 0xee4123823f06ea 0x1161ba80c310c6 0x2fa04ec20f0be1 0x741214203895a)) (q (w 0x87e228821e847f 0x1cd41b5886d0349 0x70c11f837308de 0x140418641a580a2) (w 0x170a11fc21f00d2 0xc7c0c480e781ce 0x188c3128617004a 0x9b427782f70c32))) (q (q (w 0x962288445047e 0x188c1df81f70c49 0x90e2288696847f 0x91e31a85cf0d7d) (w 0x19b204cc0991151 0x87c30886290b9e 0x119c261421f888a 0x9d6228861684df)) (q (w 0x114430b86130415 0x209213ec30b09e6 0x88c114824b06b2 0x114411e88550e16) (w 0x94222821f04de 0x28428942238b6e 0xc6c18e824f0436 0x1a5c2138429034e)))) (q (q (q (w 0x114435586cb0242 0x69418584f30a66 0xe34431819b02de 0x11cc12340a187c6) (w 0x16dc11180a10b5e 0x286012844504de 0xefc13a82d901e5 0x208a079c60d0c4a)) (q (w 0x11bc3b8860f123a 0x1144385824b0e32 0x87c22282af01e6 0xefc13e40f38142) (w 0x284222860d0c4a 0x1a5c09e860a834b 0x4f636586ab0242 0x17fa0d3c2bd0d29))) (q (q (w 0xac1b5421b857a 0x4f40d3821b02ee 0x574317413d80a2 0x4f42f9863d0c76) (w 0x2842e1844508a2 0x9601280f3034a 0x94316844502f1 0xb640598156804b)) (q (w 0x28615788a9108a 0x1d62079c1af0b85 0x22c336413d803a 0x576223866c82af) (w 0x5e616c82af0c25 0x2fc2d7816f10c5 0x6962da8619000a 0x7640e184470d15))))) (q (q (q (q (w 0x14220d3c239095e 0xc6c16141af80d2 0x111c365421b8146 0x30c3bd80e8843f) (w 0x88e1a885ae81d3 0x1c4c114c2f70349 0x69c33e4025804a 0x961148615004a)) (q (w 0x940cb82f70442 0x30c0a14025835e 0x224c11181ff0287 0x69e0458224832f) (w 0x224c0cb82850cd6 0x1d6c12041af888a 0xb2c16384a70552 0x1024096814b02ca))) (q (q (w 0x1a5c2ff875d0386 0xc320b2c68d0d2a 0x6bc0b240eb81d6 0x9417e8893088a) (w 0x21e0438165832e 0x65e141816509c9 0x6405f816f07d5 0x9403480d5032e)) (q (w 0x65e04586ca8033 0x6600c816508ad 0xdb400281190b5d 0x15ec31c828f07f6) (w 0x704020819f0d2e 0x17240ec830d0386 0x9c17484a50d1a 0x1724346843b0f46)))) (q (q (q (w 0x1a40b280870032 0x1140e24005804a 0x111411085b50c32 0x6630b8925000a) (w 0x88a043c0410619 0x142228019008a 0x1140fd8072808b 0x111423384810b86)) (q (w 0x88a022c005004a 0x11400c800501d2 0xd9c14780e082cb 0x170c16e86070a0e) (w 0xa0c01283750942 0x1402281650606 0x172407481c481c3 0x1a3402280270d1a))) (q (q (w 0x1400c80e10b92 0x1040a340198b82 0x70c42682570092 0x9e31184450d96) (w 0xc640a2807d0689 0x5140634045818e 0x17c18c827a8093 0x11431280490b16)) (q (w 0x213422285c305ba 0x11612b870300d2 0x185c0e181490af5 0x111402286970092) (w 0x95c01387030f22 0x462013c019004a 0xd441994045813e 0x9c022805f8b5e)))))) (q (q (q (q (q (w 0x5a40248588804f 0x213409685c30056 0x196c31186090d2a 0x9412b8703004e) (w 0x11c438f40458032 0x170c01580fb06b6 0x95c0bc85f1109a 0xe601c80c68093)) (q (w 0x4b40bb80410ea5 0x70c03e860b03e6 0xd14041860a81c3 0x31a041c0e105ba) (w 0xe42e180830632 0x9c0248791109a 0x6401282570e06 0xac2344045808a))) (q (q (w 0x213401c85c30d2e 0x185c32385ff0eba 0x6412b8703008a 0x3ea013c027004a) (w 0xe6425f40398056 0x641388257004e 0x34c2e14019804a 0x6600c85b8804f)) (q (w 0x22c0ae404588a2 0xac0bb81ce8093 0x11422381a28107 0x1a401280190162) (w 0x31c38182508033 0x34c304404584ae 0x10f410b86c28163 0x1d7401581d2818f)))) (q (q (q (w 0xb14171830081a7 0x140cd40e18502 0x188c2228196800b 0x108c0bf80ec81d3) (w 0x189420481f70652 0x5e40c48263088a 0xf8c1c686190c2e 0x1afa076c16b0a56)) (q (w 0x91418840fb8116 0xc340b082310082 0x51613684d30772 0xb7421e83190446) (w 0x3a4076816b09d2 0x143c880990b86 0x51e012801906f6 0x28c23c82bf0a05))) (q (q (w 0x71c21b817f04ce 0x10241d982c905c2 0x1a3422286970386 0x170c0a386910b92) (w 0xe343c880ed0132 0x8e425783e306f6 0x3a40b585390a56 0x28204cc019000a)) (q (w 0xa2050c5b302ee 0xe3421e82dd0072 0x14ac274825507c6 0xdec05085c302d6) (w 0xa406985fe8053 0x26404e80a10b86 0x1400c837b01d2 0x16bc1a881a48053))))) (q (q (q (q (w 0x641bd80290232 0xb7401c88708133 0x4b40f8403984aa 0x2c401c85ff0eba) (w 0x95424b80990442 0xdec01488010b86 0x162dc80050032 0x11140b7887906a9)) (q (w 0xd44449402990c6 0xa644980290b5e 0xa401cc4450571 0xfbc09e40299126) (w 0xc64020831305be 0x23ba04cc189061a 0x88c03480d5013e 0xa44498457004a))) (q (q (w 0xd0c41d82348053 0x10c0ec857b0342 0x5ac18684a50082 0x191c34888ef06da) (w 0xf6410785b28143 0x10416f40298052 0x218c111407180e2 0xaac16040b182de)) (q (w 0x2c40db84390766 0x129429582630276 0xb7417e816b0312 0x1e4421a85c30b6e) (w 0xe430b40b1804a 0x2c61ec80290162 0x62418c80990289 0x24604881088133)))) (q (q (q (w 0xb7438a80990445 0x9400c84350b86 0x34e06a84668133 0x1401480690132) (w 0x26605883d9004a 0x70c34b80a106a5 0x8e4252848d03b2 0x264348861702d6)) (q (w 0x26601280190162 0x5dc406801d009d 0xabc2d9829d05b2 0xac0d385f0809f) (w 0x13c2e182dd00e2 0xf640128005088a 0x170a050c0990052 0x1fa027c04f0106))) (q (q (w 0x2034213801d080e 0x3cc157829d05b2 0x129425487490dba 0x111434b81c30296) (w 0x28430b85ff0eba 0x141ec80990052 0x1fe04c8871004a 0x1fc01582dd00e1)) (q (w 0xf6404c88a30b86 0x17fa038c025000a 0xa40388617009e 0x9400283d90132) (w 0xa622880058336 0x4642d780eb0665 0x13e00c802906f6 0x66a038c6e10401)))))))) (q (q (q (q (q (q (q (w 0x111c002404f809e 0xce403e81d880ff 0x1d6203ec16b094a 0x10418983ef03fe) (w 0x1a4069830d11de 0x1fc228807d00be 0x66c012804f000a 0x9604586c4800b)) (q (w 0xa7c2d9820f011d 0xa40b584a500fe 0x23a002c0050032 0x6605f850702ee) (w 0x562002c0050b71 0x83c301402982ee 0x183c2228488809f 0x7f417182e680bf))) (q (q (w 0x25c0c0407d863e 0x38401d85f1077e 0x189430d86110812 0x13a430c85b50c46) (w 0x1402f816b0a56 0x1fc142815680ff 0x1fe02f834b00be 0x1f2041c1970c45)) (q (w 0xc3a03ec16b0a72 0x7e421282ef074a 0xf0c2f883bf0796 0x1f430a82570076) (w 0x16d4312861b0812 0x12941db83790c32 0x69a047c16b0a56 0x20c04780978076)))) (q (q (q (w 0xf8c02f834b000a 0xc24212407f80fe 0xb6c28b852b05c6 0x186c1d1840902d6) (w 0x16d4311861f0c4a 0x22c32f81a2811f 0x17c03f8005011e 0xd8a03fc05f0696)) (q (w 0x97c168408f891e 0x8fc21281cd05c6 0x2540a7817703f2 0xb241fb8017011e) (w 0x12bc29585210a16 0xb5c0b582550876 0x186c06782390812 0x16d4311861d0c4a))) (q (q (w 0x25c36540178c32 0x1402f807f002e 0x1fc00b808b00d2 0xd2c034800500be) (w 0x17e10f801780be 0x41203fc451002d 0x5f40bf88c901f2 0x5ac28b808f817e)) (q (w 0x5e2238016812b 0x177c35580950d6d 0x17c17283b70d8a 0x25e03f8017000a) (w 0x11e424181b10175 0x8e4246817702fe 0x6f400385df0d56 0x4ac05f8625037e))))) (q (q (q (q (w 0x1adc35f836f103e 0xb94362825509fa 0x17c0028017012e 0x22c311400780fe) (w 0x116c05987a8802f 0xb4c118828f0efe 0xafc2e18031081e 0x5fc1e883d30146)) (q (w 0xb240b783bf095a 0x13f42908425040a 0xe8c16c84a50a56 0x187c16d816b04aa) (w 0x102430c85b50c36 0x1403f80170116 0x272003c5b9000e 0x8ec00286230076))) (q (q (w 0xec29840179276 0xc60288689041e 0x442028c08f0715 0x24ec00b8031088e) (w 0x81c3e04017800a 0xb643098405045a 0x18643e583610282 0x187c11d86250c46)) (q (w 0x14312861b088a 0x130c1bb4031800e 0xa741ab833d0802 0xec305405f8f96) (w 0x170c09082df0056 0x90c020836100be 0xf6402184450b16 0x1c00b80410062)))) (q (q (q (w 0x10fc2ba405f800a 0x16140c4828305b2 0xd5c31c81dd0632 0x141a03fc7cb053a) (w 0xd3c2d781c90352 0xb0415581b702de 0xb7c131801d0056 0x170c16e843d0276)) (q (w 0x129402182fd00fe 0x11940b5852b09d2 0xf6411c848d04da 0x1c00b80410062) (w 0x183a03fc05f000a 0x1d1203fc07f088e 0x314336825305f2 0x170c0108569011a))) (q (q (w 0xd5c147829b0496 0x1a5c19c8313062a 0x1fc35b858b051a 0xf6413684d300be) (w 0x5c3e580310086 0xc340208007000a 0x1404585b6800b 0x179422580058b72)) (q (w 0x5e17986b6800f 0x45a010c20b0271 0xc610c821d0426 0x39a021c3350c35) (w 0x9b42778189087a 0x1f6204807c80bf 0x1fe1ec81630b8d 0xf3c16e802100ed)))))) (q (q (q (q (q (w 0x10f2010c0c70a1a 0x43203bc66b0a1a 0x239c11a408d8172 0x95429083fb051e) (w 0x25e05e85ae811f 0x16ba04cc1150b5d 0x30c2d7409d824a 0x2c608985ae8143)) (q (w 0x16ba05dc7c70b5d 0x1fac2d740bd9136 0x3163df85ae8187 0x16ba063c2590b5d) (w 0x1c942d740d384ba 0x39e08383a881ab 0x16ba074c4910b5d 0x1b9c2d740eb83da))) (q (q (w 0x3ce3c785ae81db 0x16ba07cc8850b5d 0x6b42d74105878a 0x44644f85ae821b) (w 0x16ba089c1370b5d 0xc5c2d741158246 0x4661dd85ae822f 0x16ba090c53b0b5d)) (q (w 0x47c2d740cb8196 0x21604285ae823f 0xa92055c0ab0b5d 0x50c2d74107820e) (w 0xe10c80028247 0x56a07bc2e901ed 0x1d02092c8b1000a 0x4de107812b9162)))) (q (q (q (w 0x4dc35a83350221 0x22c41354137824a 0x4dc3698137041e 0x83c0cd4137888a) (w 0x18ec09b80828273 0x20e22388b10272 0x1f0c13c801b02a9 0x8e424c816b0a56)) (q (w 0xe8c05c839106da 0x18ea00dc25509fa 0x188c04186cb0116 0x110c041c1391162) (w 0x2342e882a6826f 0x4fc021812d037e 0x12941c58919017e 0x148411c848d02d6))) (q (q (w 0xdf41fb408d84aa 0x22c04641398706 0x95429081390832 0x22c2f0413b825a) (w 0x1c5c0cd8137027b 0x16b40e18268826f 0x20c2268136827f 0x10b2041c0830896)) (q (w 0x16b42b48175003e 0x183200fc16b094a 0xc40f441378442 0x53c09b41438106) (w 0x176c08d41379162 0x3dc0bb817302e2 0x129429081390116 0x66c09682e904aa))))) (q (q (q (q (w 0x20c1c683b70b6e 0x53c45882108237 0x8c26181e8828b 0x8e0a780830236) (w 0x112c00181a30886 0x5c419740238046 0x20e05f838b1232 0x1a08dc8b10fad)) (q (w 0x110c0d141479162 0x110c09e85b88293 0x49409ec8b10e2e 0x1f440558118824b) (w 0x1ad2055c023029e 0x2ac2f2404f809e 0x16406b40ab824a 0x11a02cc8b10082))) (q (q (w 0x1f444298081003a 0x111c05540478046 0xb940e580e481af 0x189404484d7001a) (w 0x183430f891901ae 0x186430d80cf0c3a 0x142c0b584a51162 0x13a006c02304c2)) (q (w 0x1e82067c14f089a 0x1134072c8b1000a 0x954290836f07ee 0x3ec05580cf025a) (w 0x3401180d70336 0x33c02c8046819f 0x3409682390932 0x20b409f400d81ae)))) (q (q (q (w 0x22c400c40478b86 0x113400cc023029e 0x3405587d700b3 0x33a006c0d71162) (w 0x7e41ec40cf8222 0x18d208cc16b094a 0x18dc314862d0322 0x2aa092c6330c7a)) (q (w 0x34067812500b2 0x35c45882610a16 0x10e021800d8046 0x16631981ef0c69) (w 0x148409681390119 0x954006804300b2 0x22c40118239091a 0x16411386bd0832))) (q (q (w 0x8e4246800d0086 0x13a046c8b10046 0x16404681ef0886 0x12340a788b10086) (w 0x10c400680230472 0x22c402c860c809f 0x340118239091a 0x22c409d80c880b3)) (q (w 0x8c0b584a5029e 0x10c0278059001a 0x38c0f78016811b 0x13c021808d025a) (w 0x8e4246800d00b2 0x5e2218136801b 0x7d2021c92b01ed 0x13e15781310f6e))))))) (q (q (q (q (q (q (w 0x66c00b84430085 0x1415a8062802f 0x164c38b83231162 0x8e423b800d0c3e) (w 0x1d0415a819280b3 0x1654002882d0b86 0x11dc00688b10c6e 0x51c19d40638472)) (q (w 0x2340278046811b 0x12941bd814f1162 0x8c11c847702d6 0x18c07b8175002e) (w 0x10c226800d00b2 0x4da023c05900c6 0x60a027c717089a 0x16e401281110116))) (q (q (w 0x13c02380171162 0x66c2268042804b 0x18d2012c04f004a 0x10e458860d023a) (w 0x242023c023004a 0x110c1df40598126 0x18340b584a512a2 0x73403740639162)) (q (w 0x5c40318625079a 0x187c4a8838b044e 0x22c42da861d0c1a 0x1294006838d029e) (w 0x8c012816b0a2e 0x236223812a80c7 0x12940a7811d060d 0x1294041409182d6)))) (q (q (q (w 0x1484096813902d6 0x8e4246805904aa 0xe340488419121a 0x2342188239091a) (w 0x8c012800d1162 0x243407d400d80c6 0x1234031800d008e 0x3601280230472)) (q (w 0x1b4a012c20f0d79 0x4440ad4047841e 0x66c02388b1000a 0x18e1178636808f) (w 0xb642e182310fe9 0x5040c7877f007e 0x18bc31d80b90036 0x10c40a786310c66))) (q (q (w 0x9200dc25509fa 0x3400d8227056e 0x8c11c848d009e 0x140a7804703ce) (w 0x6e45880631162 0x75400480010419 0x2dc0a88295071e 0x42403780a309ee)) (q (w 0x5c40df845f0506 0x246435386951266 0x89c05f838b060e 0x145c246812b00b2) (w 0x11c0b58239094a 0x13c0068023029e 0x51400d838d1162 0x2617a82ae8003))))) (q (q (q (q (w 0x1c72000c4430001 0x5ac252829f0032 0x664588001029e 0x340a784a11269) (w 0x1a411c847706ee 0x11dc19180230002 0x4ac027808b0472 0x6e08885ac801b)) (q (w 0x1b144938001001a 0x13c095808b0002 0x7c0048026801b 0x13c4588069000e) (w 0x4095800d0032 0x1b1449380010036 0x13c095808b0002 0x4ac000804f0572))) (q (q (w 0x22c246883c800f 0x402780098472 0x6003812b0046 0x6000844d0285) (w 0x202003c8b10491 0x70c28d400d8fa2 0x22c42db85b90232 0x6000844b002e)) (q (w 0x5e4588005096d 0x16442d5803b0b3d 0x44445880050002 0x6e00085b28033) (w 0x2fc00fc16f0225 0x42c885970b2a 0x44400c88b1000a 0x12241f640198886)))) (q (q (q (w 0x4fa00cc0191162 0x164c11c84af088e 0x6445880050b2a 0x8c22680188047) (w 0x22c4101860c8033 0x6608880188047 0x6a012c2e501a1 0x22c400285ab0076)) (q (w 0x644588005119e 0xfe08880190896 0x48a023c0c30985 0x6c01f884d006e) (w 0xb1c228848a806f 0xdc00f85ad0386 0x1dec0cd859301ca 0x111445880050142))) (q (q (w 0x44400d803f0032 0x70c0b78070803f 0x11142d680e507d6 0xe843bd819b0032) (w 0x28400f837b01aa 0x164c2d5803f0036 0x2043e888b1000a 0x6c01f80a1003e)) (q (w 0x12da00fc0190896 0x3400b4037808e 0x2844588005006e 0x6c00c803f003e) (w 0xe2a006c0190896 0x16542d1808b012a 0x16ac2c9858d0b42 0x6645880050b4e)))))) (q (q (q (q (q (w 0x6200fc08b00a1 0x6c00683b70332 0x47430240038006 0x6600680010be2) (w 0x4742d240378006 0x3445880050b26 0x7c35740058006 0x145c34d861d0d72)) (q (w 0x8e4246805902d6 0xc021800c803f 0x7e00f86bc807f 0x2434011802d03c9) (w 0x7c0028239091a 0x340018037007e 0x6c45883930007 0x188c01d8274800b))) (q (q (w 0xe200fc01b0006 0x1400f8003001e 0xe00184510036 0x10741f282650029) (w 0x13dc28a837107ee 0x1484085845f033a 0x5fc2528517091a 0x8e412a81bd037e)) (q (w 0x161c580bf02d6 0x16c42f888b10be6 0x86a007c0010c02 0x37c0de817f04c6) (w 0xd741c580bf00be 0xe3400781070bfa 0x17c445885f3076e 0x3400086010b62)))) (q (q (q (w 0x430386090bfe 0x1e440cc40018006 0x6000800f802e 0x3407382190331) (w 0xcc1664015802e 0x7e00a80170006 0x8e00d8199002d 0x1114011807f0cbd)) (q (w 0x6c00f85c3002a 0x9ba00ac60f0002 0x640008015088a 0x1341b14001801e) (w 0x183431286150656 0x3e45885b50c32 0xcac1b680c10511 0xc4458862d0c7a))) (q (q (w 0x1aac00240158006 0x54272808b0bbe 0x10d402285c3001e 0xedc1c6800d0062) (w 0x6c0018001088e 0x49a002c00108a2 0xc0068005020e 0x24dc25640038002)) (q (w 0xd9405f80b302de 0x32002c8b10c1a 0x12340028009000e 0x111c001800d0472) (w 0xe00b801b0002 0x188c0008447032d 0x600188b10c76 0x4f400040038896))))) (q (q (q (q (w 0x6000844d0006 0x40c540038bca 0x1e000811a800b 0x1c00280010091) (w 0x22c0b382870006 0xe0018007000a 0xec30740058896 0x14011400787b2)) (q (w 0x261198054800b 0x1432380011181 0x12da000c00308a2 0xe000853700da) (w 0x412b809f021d 0x1ad404486ca800b 0xe1c3d38410801b 0x14ac30286bd0d7e))) (q (q (w 0x34361400f82d6 0x78c104832c801b 0x5e29b8000802b 0x1ada00cc0890b59) (w 0x4cc000401b86de 0x8e1758000803f 0x2016c05b0001 0x6ac000403180ba)) (q (w 0xde02b80008067 0x201cc1b30001 0x76c000403b836a 0x10e0dc8000807f) (w 0x2022c1350001 0x75c000404780ea 0x13620980008093 0x2027c8690001)))) (q (q (q (w 0x6140004051818e 0x15e423800080ab 0x202cc4c50001 0x3ac000405b81d2) (w 0x17e265800080bb 0x2031c4d50001 0x404000406981f2 0x1be082800080db)) (q (w 0x2038c0fd0001 0x9fc0004075821a 0x20608b800080ff 0x2041c1210001) (w 0x1db400040898196 0x23627d80008117 0x2048c11f0001 0x1e400040938546))) (q (q (w 0x606c800080f3 0x17ca04ac0bb01e5 0x11dc00140a385ca 0x1fa001c09b0472) (w 0x31204bc18d012e 0x126c1bc806f07ce 0x27c1ed406f815e 0x17cc03585948157)) (q (w 0x1ae257847703b2 0x1d404e80ab12b9 0x2ae01c8043005a 0x7e00f81150189) (w 0x126c048806f0156 0xa42d9406f815e 0xf6404e84b70b72 0x2bc00b80c50082))))))))) (q (q (q (q (q (q (w 0x1ac11c40298936 0x1d402085c3013a 0xe402182730376 0x1bc014801f06ee) (w 0x126a00fc49b015e 0x1a00fc01f0896 0x7e00f849b0896 0x181a014c1bb0071)) (q (w 0x10a00ac01503f2 0x1ae04d80438e36 0x1ac020830d0df9 0x1d638d803880df) (w 0x24633085350d09 0x1bc03580870b3d 0x1cc01580a280df 0x216403d87448057))) (q (q (w 0xbc1c4809505aa 0x19c03280490856 0xef419284a30562 0x10c03a803300c2) (w 0x8c00b4033809a 0x1961bc80508093 0x1ba028c09f00a1 0x3d41ec4067888a)) (q (w 0x16fa039c06f08a6 0x3bc16284af0526 0xa2c11c85f305c6 0x182c22981fd063e) (w 0x18042c886090bfa 0x19c03780730b62 0x183c037844b003e 0x38405a85be803f)))) (q (q (q (w 0x1a0c34581f906de 0x1a242e2867f0d02 0x8e425785fd0cc2 0xa6427f816b09d2) (w 0x7e003801e80cf 0x7e00f844b0911 0x2c401e818700fd 0x183a037c097008e)) (q (w 0xc4024401f803e 0xb7c16e83d88093 0xc42e18853003a 0xc4150801f0126) (w 0x183c00f80930092 0x9c43e880808093 0x34c032c06500e7 0x1ee00f80930092))) (q (q (w 0x1b442e5820f04d5 0x18b2040c449088a 0x1f435f406780ce 0x7ac2f0407d8d7a) (w 0x19c148807d049a 0x1dc01083e308a6 0x5ac27485c30102 0x19412a852103c2)) (q (w 0xa440a940678126 0x1a4433182330ab2 0x19c2ff868f0cfa 0x1ec12a87510a42) (w 0x24c02480650b86 0x24c0694049803e 0xbc38d832480cf 0xc4041837710a6))))) (q (q (q (q (w 0x172a03bc01f0092 0x12c224844501fe 0x7a024c04900ee 0x146024805100e6) (w 0x19e00f804900ce 0x6ec21e81f900a5 0x170c027808d07b2 0x13a425284490092)) (q (w 0x24c033823702d6 0xb740974053803e 0x1624190830480e7 0x1cc34486bd0cd6) (w 0xeac0298041006e 0x12404985c304da 0x14e00f805100ce 0x19f434880090cc5))) (q (q (w 0x24c2e180530d1e 0x1440338049003e 0xf640fc85b88013 0x114c252804f0376) (w 0x5ac27485c30042 0x12403380930012 0xdc1a64021803e 0x13a42e185b30042)) (q (w 0x24c033800902d6 0x1e003860f003e 0x1a004c111003d 0x22a003c009093a) (w 0x5a004c09b0e36 0x54068401f8136 0x23c22d801a802b 0x540dd803b0252)))) (q (q (q (w 0x5ac252800f001a 0xef2006c2550a42 0x11440444015829a 0x861bc84470037) (w 0x169201dc447000d 0x21c2d385a30032 0x8c06e806b0076 0x126043806a8033)) (q (w 0x12da010c021000d 0x5401c40498092 0x1fa40178312802b 0xbe01887d110a6) (w 0x37414784510019 0x111c017801704b6 0x1c018802108aa 0x78c1ec400d8092))) (q (q (w 0x13c49c81bb09ca 0x1240328455001e 0x5e003844708a2 0xf1c273832706bd) (w 0x5c0208037032a 0xeac27f81110122 0x111c007826d0532 0x34032845508a2)) (q (w 0x12404985c3000e 0x260048048801b 0x3402480930149 0x26003844d0012) (w 0x8c01c803f00c1 0xde438d805b0036 0x24003800500e2 0x1400980bc800b)))))) (q (q (q (q (q (w 0x22c42238024800b 0x14003804f0376 0x1c226800900e2 0x162006c00708a2) (w 0x1144004803b0032 0xa4012400f800e 0x3c002803b1162 0x5e3d0849e8027)) (q (w 0x4a400b80870019 0x22c4002803b0026 0x1141588014801b 0xddc004803b001a) (w 0x1c228800f000a 0x22002c007089a 0x1c22680050332 0x1e1cb8634800b))) (q (q (w 0x12a004c1e90009 0xe0018009088a 0x27c05080db0021 0xf2006c0050006) (w 0x11c1bd84750152 0x14001800d0046 0x26404f842e801f 0xc00680a1001e)) (q (w 0x27c02a400f800a 0x34222800f0022 0xd2001c0050006 0xa006c2cd0262) (w 0x113c0ef400f8292 0x110c0168063014e 0x16cc01384b68023 0x3c1bd8005001a)))) (q (q (q (w 0xc04d801f0022 0x21c349400d8152 0xc00f800d089a 0x6ec227802a801b) (w 0x170c0dd844f08fe 0x1400180f1047a 0x460af8002801f 0xf4027800f02bd)) (q (w 0x3e0218003008e 0x77c016809f0065 0x113c221871b0072 0x3400080a70006) (w 0x3604d800f000a 0x42007c1df00e9 0x1c31b400d801a 0x1e14c82e50f8a))) (q (q (w 0xc22580a90019 0x1a402b8102801b 0x5b2008c8b100da 0x5ec115801d0e36) (w 0xe8406684ab08c6 0x17c008837b01aa 0x5bc04b819b0886 0x61c042806f0132)) (q (w 0x14050800300fe 0x56425b4011801a 0x5bc0cd80110082 0x34050800300fe) (w 0x2c0e84011800a 0x21403780990022 0x28404b807f030e 0xe0028003001a))))) (q (q (q (w 0xc04980a700f1 0x6ec003400b800a 0xdb406e804f000f 0x113c221803d01da) (w 0x1400580010012 0xdb4003400d808e 0x34056804d00ba 0x24227844301ba)) (q (w 0x10c002800b0002 0x26c054800e8003 0x113c0008037014e 0x600180090886) (w 0x2c222844b0095 0x26c01c40018002 0x1c6c000838b0376 0xe10980018336))) (w 0x2002c2150001 0x645b84510576 0x14000800304ed 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h67 h69 h73 h95 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577747 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z2960 u123 123) u125 125),Z4042⟩,⟨(R (R Z776 u95 95) u111 111),(R u40 Z2013 40),Z3496,Z4127⟩,⟨(R u82 Z1109 82),(R Z2297 u61 61),Z3792,(R u82 Z1109 82)⟩,⟨Z1413,(R u34 (R u18 Z2560 18) 34),Z3955,Z1413⟩⟩,⟨⟨Z519,(R u98 Z1732 98),Z3091,Z4062⟩,⟨(R u18 Z891 18),(R Z2114 u73 73),Z3596,Z4146⟩,⟨Z1213,Z2333,Z3837,Z1213⟩,⟨Z1455,Z2647,Z3973,Z1455⟩⟩,⟨⟨Z618,(R Z1795 u67 67),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4081⟩,⟨Z952,(R Z2191 u59 59),Z3683,Z4162⟩,⟨(R u18 Z1303 18),Z2364,Z3879,(R u18 Z1303 18)⟩,⟨Z1503,Z2736,Z3994,Z1503⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R u34 Z1911 34),Z3333,Z4104⟩,⟨Z1032,Z2233,Z3741,Z1032⟩,⟨Z1375,Z2435,Z3935,Z1375⟩,⟨(R u63 Z1557 63),Z2805,Z4016,(R u63 Z1557 63)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z1659,Z2966,Z4048⟩,⟨Z810,(R u40 Z2025 40),Z3538,Z4131⟩,⟨(R (R Z1151 u24 24) u55 55),Z2307,Z3801,(R (R Z1151 u24 24) u55 55)⟩,⟨Z1426,(R u98 (R u82 Z2586 82) 98),Z3959,Z1426⟩⟩,⟨⟨Z530,(R u98 Z1739 98),(R (R Z3096 u59 59) u64 64),Z4067⟩,⟨(R u82 Z903 82),(R u34 Z2128 34),Z3616,Z4150⟩,⟨Z1235,Z2341,Z3854,Z1235⟩,⟨(R Z1473 u61 61),(R Z2671 u36 36),Z3978,(R Z1473 u61 61)⟩⟩,⟨⟨Z630,(R u98 Z1839 98),(R u128 (R u127 Z3294 127) 128),Z4089⟩,⟨(R Z967 u67 67),Z2198,Z3699,Z4166⟩,⟨(R u82 Z1325 82),Z2381,Z3883,(R u82 Z1325 82)⟩,⟨Z1510,(R (R Z2752 u119 119) u125 125),Z3999,Z1510⟩⟩,⟨⟨Z724,(R u98 Z1936 98),Z3341,Z4111⟩,⟨Z1058,Z2250,Z3758,Z1058⟩,⟨(R (R Z1390 u95 95) u123 123),(R u128 Z2480 128),Z3939,(R (R Z1390 u95 95) u123 123)⟩,⟨(R u63 Z1566 63),(R u128 Z2903 128),Z4025,(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨Z346,(R u34 (R u1 Z1669 1) 34),Z2991,Z4053⟩,⟨(R u18 (R u1 Z833 1) 18),Z2076,Z3561,Z4136⟩,⟨Z1161,(R Z2324 u111 111),Z3813,Z1161⟩,⟨Z1432,(R (R Z2616 u55 55) u59 59),Z3964,Z1432⟩⟩,⟨⟨Z548,Z1746,Z3177,Z4071⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2151 98),Z3620,Z4154⟩,⟨Z1262,Z2354,Z3861,Z1262⟩,⟨(R Z1494 u95 95),Z2682,Z3983,(R Z1494 u95 95)⟩⟩,⟨⟨Z634,Z1874,(R u128 (R u127 Z3298 127) 128),Z4094⟩,⟨(R u82 Z997 82),(R Z2218 u111 111),Z3721,(R u82 Z997 82)⟩,⟨Z1343,(R u63 Z2392 63),Z3918,Z1343⟩,⟨Z1527,Z2767,Z4005,Z1527⟩⟩,⟨⟨(R Z750 u7 7),Z1958,Z3463,Z4116⟩,⟨(R Z1074 u69 69),Z2256,Z3763,(R Z1074 u69 69)⟩,⟨Z1395,Z2511,Z3947,Z1395⟩,⟨(R u63 Z1572 63),Z2922,Z4034,(R u63 Z1572 63)⟩⟩⟩,⟨⟨⟨Z460,(R u98 (R u65 Z1695 65) 98),Z3071,Z4057⟩,⟨(R u82 (R u65 Z859 65) 82),Z2093,Z3579,Z4142⟩,⟨(R (R Z1180 u95 95) u119 119),Z2329,Z3829,(R (R Z1180 u95 95) u119 119)⟩,⟨Z1446,(R (R Z2641 u119 119) u123 123),Z3969,Z1446⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z1778,(R (R Z3200 u61 61) u64 64),Z4076⟩,⟨Z935,Z2170,Z3639,Z4158⟩,⟨(R Z1285 u73 73),Z2359,Z3873,(R Z1285 u73 73)⟩,⟨(R (R Z1499 u95 95) u125 125),Z2706,Z3988,(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z648,(R Z1900 u69 69),Z3317,Z4099⟩,⟨(R u82 Z1009 82),Z2223,Z3735,(R u82 Z1009 82)⟩,⟨(R Z1366 u59 59),(R u63 Z2399 63),Z3925,(R Z1366 u59 59)⟩,⟨Z1535,Z2779,Z4012,Z1535⟩⟩,⟨⟨Z761,(R (R Z2006 u104 104) u111 111),Z3488,Z4122⟩,⟨(R u18 Z1094 18),Z2267,Z3784,(R u18 Z1094 18)⟩,⟨Z1404,Z2538,Z3951,Z1404⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z2935 u59 59) u61 61),Z4038,(R (R Z1628 u24 24) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73),(R u128 Z1645 128),(R (R Z2961 u123 123) u125 125),Z4044⟩,⟨Z804,(R u40 Z2019 40),Z3500,Z4128⟩,⟨(R u82 Z1113 82),(R Z2299 u61 61),Z3794,(R u82 Z1113 82)⟩,⟨Z1421,(R u34 (R u18 Z2561 18) 34),Z3956,Z1421⟩⟩,⟨⟨Z522,(R u98 Z1735 98),(R (R Z3092 u59 59) u64 64),Z4063⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z2115 u73 73),Z3613,Z4147⟩,⟨Z1215,Z2335,Z3840,Z1215⟩,⟨(R Z1469 u61 61),Z2652,Z3975,(R Z1469 u61 61)⟩⟩,⟨⟨Z621,(R Z1796 u67 67),(R u128 (R u127 Z3291 127) 128),Z4082⟩,⟨Z961,(R Z2193 u59 59),Z3684,Z4163⟩,⟨(R u82 Z1316 82),Z2365,Z3880,(R u82 Z1316 82)⟩,⟨Z1504,(R (R Z2747 u119 119) u125 125),Z3996,Z1504⟩⟩,⟨⟨(R Z694 u16 16),(R u40 (R u34 Z1916 34) 40),Z3335,Z4105⟩,⟨Z1038,Z2235,Z3745,Z1038⟩,⟨Z1381,(R (R Z2458 u16 16) u64 64),Z3936,Z1381⟩,⟨(R u63 Z1560 63),Z2859,Z4018,(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R u34 (R u1 Z1663 1) 34),Z2969,Z4049⟩,⟨Z813,(R u40 (R u8 Z2026 8) 40),Z3540,Z4132⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),Z2309,Z3803,(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨Z1428,(R u98 (R u82 Z2587 82) 98),Z3960,Z1428⟩⟩,⟨⟨Z531,(R u98 Z1740 98),(R u128 Z3109 128),Z4068⟩,⟨(R u82 Z906 82),(R u34 Z2134 34),Z3617,Z4151⟩,⟨Z1236,Z2343,Z3858,Z1236⟩,⟨Z1479,(R Z2673 u36 36),Z3979,Z1479⟩⟩,⟨⟨Z631,Z1852,(R u128 (R u127 Z3295 127) 128),Z4090⟩,⟨(R u18 Z972 18),Z2200,Z3716,Z4167⟩,⟨(R u82 Z1329 82),(R u63 Z2385 63),Z3884,(R u82 Z1329 82)⟩,⟨Z1513,Z2753,Z4000,Z1513⟩⟩,⟨⟨(R Z747 u16 16),(R u98 Z1937 98),Z3458,Z4112⟩,⟨Z1064,Z2252,Z3759,Z1064⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z2483 u104 104) u111 111),Z3942,(R (R Z1392 u95 95) u123 123)⟩,⟨(R u63 Z1568 63),(R (R Z2908 u104 104) u119 119),Z4030,(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u72 72),(R u98 (R u65 Z1689 65) 98),Z2995,Z4054⟩,⟨(R u18 (R u1 Z836 1) 18),Z2083,Z3572,Z4137⟩,⟨Z1167,(R (R Z2325 u111 111) u125 125),Z3816,Z1167⟩,⟨Z1437,(R (R Z2619 u55 55) u59 59),Z3965,Z1437⟩⟩,⟨⟨Z557,Z1763,Z3195,Z4073⟩,⟨Z917,(R u98 Z2154 98),Z3632,Z4155⟩,⟨Z1268,Z2356,Z3864,Z1268⟩,⟨(R (R Z1495 u95 95) u125 125),Z2697,Z3984,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨Z637,Z1880,(R u128 (R u127 Z3299 127) 128),Z4095⟩,⟨(R u82 Z998 82),(R (R Z2219 u111 111) u123 123),Z3722,(R u82 Z998 82)⟩,⟨Z1355,(R u63 Z2394 63),Z3921,Z1355⟩,⟨Z1530,Z2768,Z4006,Z1530⟩⟩,⟨⟨Z751,(R (R Z1984 u7 7) u55 55),Z3464,Z4118⟩,⟨(R Z1075 u69 69),Z2257,Z3764,(R Z1075 u69 69)⟩,⟨Z1399,Z2512,Z3948,Z1399⟩,⟨(R u63 Z1573 63),Z2932,Z4035,(R u63 Z1573 63)⟩⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3085,Z4059⟩,⟨(R u82 (R u65 Z862 65) 82),Z2096,Z3589,Z4143⟩,⟨(R (R Z1181 u95 95) u119 119),Z2330,Z3830,(R (R Z1181 u95 95) u119 119)⟩,⟨Z1447,(R (R Z2642 u119 119) u123 123),Z3970,Z1447⟩⟩,⟨⟨Z565,Z1780,(R (R Z3201 u61 61) u64 64),Z4077⟩,⟨Z938,Z2171,Z3641,Z4159⟩,⟨(R Z1286 u73 73),Z2361,Z3874,(R Z1286 u73 73)⟩,⟨Z1500,(R (R Z2721 u55 55) u61 61),Z3990,Z1500⟩⟩,⟨⟨Z654,(R Z1901 u69 69),Z3318,Z4100⟩,⟨(R u82 Z1011 82),Z2226,Z3737,(R u82 Z1011 82)⟩,⟨(R Z1367 u59 59),(R u63 Z2401 63),Z3927,(R Z1367 u59 59)⟩,⟨Z1536,Z2781,Z4013,Z1536⟩⟩,⟨⟨(R (R Z773 u95 95) u111 111),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3489,Z4123⟩,⟨(R u82 Z1103 82),Z2275,Z3786,(R u82 Z1103 82)⟩,⟨Z1406,Z2539,Z3952,Z1406⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z2938 u59 59) u61 61),Z4039,(R (R Z1629 u16 16) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u128 Z1650 128),(R (R Z2964 u123 123) u125 125),Z4045⟩,⟨Z807,(R u40 (R u8 Z2020 8) 40),Z3517,Z4129⟩,⟨(R u82 Z1115 82),(R Z2300 u61 61),Z3799,(R u82 Z1115 82)⟩,⟨Z1423,(R u98 (R u82 Z2577 82) 98),Z3957,Z1423⟩⟩,⟨⟨Z525,(R u98 Z1736 98),(R (R Z3093 u59 59) u64 64),Z4064⟩,⟨(R u82 Z901 82),(R Z2116 u73 73),Z3614,Z4148⟩,⟨Z1217,Z2337,Z3848,Z1217⟩,⟨(R Z1470 u61 61),Z2656,Z3976,(R Z1470 u61 61)⟩⟩,⟨⟨Z625,(R u98 Z1827 98),(R u128 (R u127 Z3292 127) 128),Z4084⟩,⟨(R Z964 u67 67),(R Z2195 u59 59),Z3686,Z4164⟩,⟨(R u82 Z1319 82),Z2368,Z3881,(R u82 Z1319 82)⟩,⟨Z1507,(R (R Z2748 u119 119) u125 125),Z3997,Z1507⟩⟩,⟨⟨Z705,(R u40 (R u34 Z1917 34) 40),Z3337,Z4107⟩,⟨Z1044,Z2239,Z3752,Z1044⟩,⟨(R Z1388 u95 95),(R u128 Z2473 128),Z3937,(R Z1388 u95 95)⟩,⟨(R u63 Z1562 63),(R (R (R Z2881 u24 24) u55 55) u64 64),Z4019,(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R u34 (R u1 Z1666 1) 34),Z2989,Z4050⟩,⟨Z816,(R u40 (R u8 Z2031 8) 40),Z3543,Z4133⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),Z2320,Z3806,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨Z1429,Z2594,Z3961,Z1429⟩⟩,⟨⟨Z544,(R u98 Z1742 98),(R u128 Z3110 128),Z4069⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3618,Z4152⟩,⟨Z1248,Z2345,Z3859,Z1248⟩,⟨Z1481,Z2678,Z3980,Z1481⟩⟩,⟨⟨Z632,Z1866,(R u128 (R u127 Z3296 127) 128),Z4092⟩,⟨(R u18 Z974 18),Z2211,Z3718,(R u18 Z974 18)⟩,⟨(R u82 Z1332 82),(R u63 Z2388 63),Z3885,(R u82 Z1332 82)⟩,⟨Z1515,Z2755,Z4003,Z1515⟩⟩,⟨⟨(R (R Z748 u7 7) u16 16),(R u98 Z1948 98),Z3460,Z4113⟩,⟨(R Z1070 u69 69),Z2254,Z3760,(R Z1070 u69 69)⟩,⟨(R (R Z1393 u95 95) u123 123),Z2488,Z3945,(R (R Z1393 u95 95) u123 123)⟩,⟨(R u63 Z1569 63),Z2912,Z4032,(R u63 Z1569 63)⟩⟩⟩,⟨⟨⟨(R u1 Z417 1),(R u98 (R u65 Z1692 65) 98),Z2998,Z4055⟩,⟨(R u18 (R u1 Z838 1) 18),Z2086,Z3574,Z4139⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2326 u111 111) u125 125),Z3817,(R (R Z1177 u95 95) u119 119)⟩,⟨Z1439,(R (R Z2620 u55 55) u59 59),Z3966,Z1439⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z1764,(R (R Z3198 u61 61) u64 64),Z4074⟩,⟨Z926,(R u98 Z2157 98),Z3633,Z4156⟩,⟨Z1274,Z2357,Z3866,Z1274⟩,⟨(R (R Z1496 u95 95) u125 125),Z2699,Z3985,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨Z638,Z1886,(R u128 (R u127 Z3300 127) 128),Z4096⟩,⟨(R u82 Z1000 82),(R (R Z2221 u111 111) u123 123),Z3724,(R u82 Z1000 82)⟩,⟨(R Z1363 u59 59),(R u63 Z2396 63),Z3923,(R Z1363 u59 59)⟩,⟨Z1532,Z2776,Z4008,Z1532⟩⟩,⟨⟨Z752,Z1997,Z3465,Z4119⟩,⟨(R u18 Z1081 18),Z2259,Z3765,(R u18 Z1081 18)⟩,⟨Z1400,Z2525,Z3949,Z1400⟩,⟨Z1606,(R (R Z2933 u59 59) u61 61),Z4036,Z1606⟩⟩⟩,⟨⟨⟨Z512,(R u98 Z1730 98),Z3086,Z4060⟩,⟨(R u82 (R u65 Z864 65) 82),Z2102,Z3591,Z4144⟩,⟨Z1210,Z2331,Z3833,Z1210⟩,⟨Z1452,(R (R Z2645 u119 119) u123 123),Z3971,Z1452⟩⟩,⟨⟨(R Z613 u68 68),Z1789,(R u128 Z3216 128),Z4078⟩,⟨Z948,Z2174,Z3665,Z4160⟩,⟨(R u18 Z1297 18),Z2362,Z3875,(R u18 Z1297 18)⟩,⟨Z1501,(R (R Z2722 u55 55) u61 61),Z3991,Z1501⟩⟩,⟨⟨Z660,(R Z1903 u69 69),Z3325,Z4101⟩,⟨Z1023,Z2229,Z3738,Z1023⟩,⟨Z1369,(R u63 Z2402 63),Z3930,Z1369⟩,⟨Z1551,Z2788,Z4014,Z1551⟩⟩,⟨⟨(R (R Z774 u95 95) u111 111),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3491,Z4124⟩,⟨(R u82 Z1107 82),Z2276,Z3787,(R u82 Z1107 82)⟩,⟨Z1407,(R u34 (R u18 Z2551 18) 34),Z3953,Z1407⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z2958,Z4040,(R (R (R Z1630 u16 16) u24 24) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),(R Z1653 u95 95),Z2965,Z4046⟩,⟨Z809,(R u40 (R u8 Z2021 8) 40),Z3536,Z4130⟩,⟨Z1129,(R Z2302 u61 61),Z3800,Z1129⟩,⟨Z1424,(R u98 (R u82 Z2583 82) 98),Z3958,Z1424⟩⟩,⟨⟨Z529,(R u98 Z1737 98),(R (R Z3094 u59 59) u64 64),Z4066⟩,⟨(R u82 Z902 82),(R u34 Z2125 34),Z3615,Z4149⟩,⟨(R Z1231 u72 72),Z2339,Z3849,(R Z1231 u72 72)⟩,⟨(R Z1471 u61 61),(R Z2670 u36 36),Z3977,(R Z1471 u61 61)⟩⟩,⟨⟨Z628,(R u98 Z1828 98),(R u128 (R u127 Z3293 127) 128),Z4086⟩,⟨(R Z966 u67 67),(R Z2196 u59 59),Z3697,Z4165⟩,⟨(R u82 Z1323 82),Z2370,Z3882,(R u82 Z1323 82)⟩,⟨Z1509,(R (R Z2750 u119 119) u125 125),Z3998,Z1509⟩⟩,⟨⟨Z707,(R u34 Z1922 34),Z3339,Z4110⟩,⟨Z1051,Z2242,Z3756,Z1051⟩,⟨(R (R Z1389 u95 95) u123 123),(R u128 Z2477 128),Z3938,(R (R Z1389 u95 95) u123 123)⟩,⟨(R u63 Z1563 63),(R u128 Z2900 128),Z4021,(R u63 Z1563 63)⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R u34 (R u1 Z1668 1) 34),Z2990,Z4052⟩,⟨Z830,Z2064,Z3553,Z4135⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z2323 u111 111) u125 125),Z3808,(R (R Z1155 u7 7) u55 55)⟩,⟨Z1430,(R (R Z2615 u55 55) u59 59),Z3962,Z1430⟩⟩,⟨⟨Z545,(R u98 (R Z1745 u66 66) 98),(R u128 Z3114 128),Z4070⟩,⟨(R u82 Z910 82),(R u98 Z2148 98),Z3619,Z4153⟩,⟨Z1256,Z2351,Z3860,Z1256⟩,⟨Z1490,Z2680,Z3982,Z1490⟩⟩,⟨⟨Z633,Z1872,(R u128 (R u127 Z3297 127) 128),Z4093⟩,⟨(R u18 Z985 18),(R (R Z2217 u111 111) u123 123),Z3719,(R u18 Z985 18)⟩,⟨Z1341,(R u63 Z2390 63),Z3886,Z1341⟩,⟨Z1516,Z2762,Z4004,Z1516⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R Z1955 u104 104),Z3462,Z4114⟩,⟨(R Z1072 u69 69),Z2255,Z3762,(R Z1072 u69 69)⟩,⟨Z1394,Z2499,Z3946,Z1394⟩,⟨(R u63 Z1571 63),Z2921,Z4033,(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u1 Z426 1),(R u98 (R u65 Z1694 65) 98),Z3017,Z4056⟩,⟨(R u18 (R u1 Z840 1) 18),Z2091,Z3575,Z4140⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2328 u111 111) u125 125),Z3826,(R (R Z1179 u95 95) u119 119)⟩,⟨Z1444,Z2630,Z3968,Z1444⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z1777,(R (R Z3199 u61 61) u64 64),Z4075⟩,⟨Z934,(R u98 Z2160 98),Z3635,Z4157⟩,⟨(R Z1282 u73 73),Z2358,Z3868,(R Z1282 u73 73)⟩,⟨(R (R Z1497 u95 95) u125 125),Z2700,Z3986,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z647,Z1892,(R u128 Z3316 128),Z4098⟩,⟨(R u82 Z1007 82),(R (R Z2222 u111 111) u123 123),Z3733,(R u82 Z1007 82)⟩,⟨(R Z1364 u59 59),(R u63 Z2398 63),Z3924,(R Z1364 u59 59)⟩,⟨Z1534,Z2778,Z4010,Z1534⟩⟩,⟨⟨Z755,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3467,Z4121⟩,⟨(R u18 Z1083 18),Z2262,Z3774,(R u18 Z1083 18)⟩,⟨Z1401,Z2537,Z3950,Z1401⟩,⟨Z1607,(R (R Z2934 u59 59) u61 61),Z4037,Z1607⟩⟩⟩,⟨⟨⟨Z518,(R u98 Z1731 98),Z3087,Z4061⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z2112 u73 73),Z3594,Z4145⟩,⟨Z1212,Z2332,Z3835,Z1212⟩,⟨Z1453,(R (R Z2646 u119 119) u123 123),Z3972,Z1453⟩⟩,⟨⟨(R Z616 u68 68),(R Z1794 u67 67),(R u63 Z3246 63),Z4080⟩,⟨Z950,Z2175,Z3682,Z4161⟩,⟨(R u18 Z1299 18),Z2363,Z3876,(R u18 Z1299 18)⟩,⟨Z1502,(R (R Z2726 u55 55) u61 61),Z3992,Z1502⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R u40 (R u34 Z1906 34) 40),Z3328,Z4102⟩,⟨Z1025,Z2230,Z3739,Z1025⟩,⟨Z1370,Z2404,Z3931,Z1370⟩,⟨Z1552,Z2801,Z4015,Z1552⟩⟩,⟨⟨(R (R Z775 u95 95) u111 111),(R (R Z2010 u111 111) u119 119),Z3495,Z4125⟩,⟨(R u82 Z1108 82),Z2294,Z3789,(R u82 Z1108 82)⟩,⟨Z1412,(R u34 (R u18 Z2557 18) 34),Z3954,Z1412⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R Z2959 u123 123) u125 125),Z4041,(R (R (R Z1631 u16 16) u24 24) u64 64)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
