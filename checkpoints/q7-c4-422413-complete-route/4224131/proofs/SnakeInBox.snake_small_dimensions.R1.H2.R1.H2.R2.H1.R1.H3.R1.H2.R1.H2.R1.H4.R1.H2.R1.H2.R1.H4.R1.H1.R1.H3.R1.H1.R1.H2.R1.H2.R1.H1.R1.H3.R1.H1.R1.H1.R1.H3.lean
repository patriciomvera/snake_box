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
private def s2573322 : Store4 := (node (node (node (node (node (lf 1161964990027153418) (lf 15906480331) (lf 3424627) (lf 1161964990027153418)) (node (lf 88521357615247) (lf 12765570287955624935450) (lf 11677728814) (lf 88521357615247)) (node (lf 1360121175480811558) (lf 1630362445917470762) (lf 15705350250) (lf 1360121175480811558)) (node (lf 103366643761306) (lf 3473695) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 30238650343447) (lf 925793) (lf 3473791) (lf 30238650343447)) (node (lf 1482925) (lf 68725987057693) (lf 119859250413626) (lf 1482925)) (node (lf 133602945179827) (lf 1990771) (lf 133602945179827) (lf 133602945179827)) (node (lf 4228341815) (lf 3522871) (lf 4228341815) (lf 4228341815))) (node (node (lf 10330573028832560988180) (lf 16443416787) (lf 100066027552796) (lf 10330573028832560988180)) (node (lf 11879653543) (lf 106993846205060452603936802) (lf 15369617486) (lf 11879653543)) (node (lf 30239992635415) (lf 112434528969722038816768052) (lf 30239992635415) (lf 30239992635415)) (node (lf 680003) (lf 3490127) (lf 680003) (lf 680003))) (node (node (lf 120407194837147) (lf 118761685827734) (lf 126454441230366) (lf 120407194837147)) (node (lf 128654538801323) (lf 1612345848116297798) (lf 14630559834) (lf 128654538801323)) (node (lf 12416639145) (lf 3195139) (lf 12416639145) (lf 12416639145)) (node (lf 15503909063) (lf 3309923) (lf 15503909063) (lf 15503909063)))) (node (node (node (lf 1368215) (lf 1504253957890457670) (lf 3375481) (lf 1368215)) (node (lf 87971601793166) (lf 120960977617098) (lf 113261912113206) (lf 87971601793166)) (node (lf 96768768688294) (lf 129758144512170) (lf 983141) (lf 96768768688294)) (node (lf 33539064504349) (lf 3309861) (lf 33539064504349) (lf 33539064504349))) (node (node (lf 47832447049751) (lf 102157552558725185994768402) (lf 86871619387416) (lf 47832447049751)) (node (lf 30239724216359) (lf 6510338135) (lf 128655343566906) (lf 30239724216359)) (node (lf 133053122248883) (lf 1666395641519685682) (lf 133053122248883) (lf 133053122248883)) (node (lf 4228309023) (lf 3473723) (lf 4228309023) (lf 4228309023))) (node (node (lf 17044376608779) (lf 1761367) (lf 10469769244) (lf 17044376608779)) (node (lf 1400875) (lf 128658297356515) (lf 133054732320846) (lf 1400875)) (node (lf 11437260579116744491030) (lf 1693419988130267192) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1745101) (lf 3424599) (lf 1745101) (lf 1745101))) (node (node (lf 119857371906203) (lf 66526963769431) (lf 10604216350) (lf 119857371906203)) (node (lf 11879686315) (lf 127558852821190) (lf 133055537627226) (lf 11879686315)) (node (lf 33539064487963) (lf 3350935) (lf 33539064487963) (lf 33539064487963)) (node (lf 1663051) (lf 3424615) (lf 1663051) (lf 1663051)))) (node (node (node (lf 5033385995) (lf 13893157006) (lf 3219847) (lf 5033385995)) (node (lf 10805829785) (lf 1810525) (lf 15369420854) (lf 10805829785)) (node (lf 11879702701) (lf 68727060930667) (lf 15436021862) (lf 11879702701)) (node (lf 68723570810909) (lf 3408175) (lf 68723570810909) (lf 68723570810909))) (node (node (lf 12282175639) (lf 133605361377491) (lf 117657945423896) (lf 12282175639)) (node (lf 11745435815) (lf 6376087631) (lf 12483264570) (lf 11745435815)) (node (lf 12416622771) (lf 134156727894194) (lf 12416622771) (lf 12416622771)) (node (lf 1548449) (lf 3547567) (lf 1548449) (lf 1548449))) (node (node (lf 32437539397643) (lf 52232641372183) (lf 95668115193886) (lf 32437539397643)) (node (lf 58827831894059) (lf 860261) (lf 14362083414) (lf 58827831894059)) (node (lf 101167352135830) (lf 1711436585663037532) (lf 101167352135830) (lf 101167352135830)) (node (lf 56630687948871) (lf 3490139) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 1302559) (lf 53332287332377) (lf 786467) (lf 1302559)) (node (lf 12685025453) (lf 127008761233574) (lf 1876064) (lf 12685025453)) (node (lf 11584834534455804051482) (lf 3514795) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 129207314800843) (lf 3457387) (lf 129207314800843) (lf 129207314800843)))) (node (node (node (lf 113811198828687) (lf 7584096335) (lf 3359103) (lf 113811198828687)) (node (lf 811043) (lf 53332555816989) (lf 12214796342) (lf 811043)) (node (lf 63225610018867) (lf 68727060930605) (lf 16241279088) (lf 63225610018867)) (node (lf 12685107357) (lf 3162419) (lf 12685107357) (lf 12685107357))) (node (node (lf 14429708439) (lf 7852433491) (lf 10201464856) (lf 14429708439)) (node (lf 127005875364007) (lf 6375989279) (lf 983107) (lf 127005875364007)) (node (lf 9002857885867424759956) (lf 68727597867123) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1450145) (lf 3342661) (lf 1450145) (lf 1450145))) (node (node (lf 32437673615371) (lf 12617996332616565440534) (lf 117658348077086) (lf 32437673615371)) (node (lf 129204361732267) (lf 1908965) (lf 133055269191766) (lf 129204361732267)) (node (lf 66524279136281) (lf 778303) (lf 66524279136281) (lf 66524279136281)) (node (lf 127008023060679) (lf 3440993) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 1288081174635470874) (lf 119311441666201) (lf 1015843) (lf 1288081174635470874)) (node (lf 1360121175480811558) (lf 66528037642281) (lf 16241279072) (lf 1360121175480811558)) (node (lf 103916399583387) (lf 3490077) (lf 103916399583387) (lf 103916399583387)) (node (lf 1679437) (lf 3457393) (lf 1679437) (lf 1679437))))) (node (node (node (node (lf 1237135) (lf 13758980237) (lf 3473779) (lf 1237135)) (node (lf 88521357582479) (lf 12765570287405265141786) (lf 11677859886) (lf 88521357582479)) (node (lf 97318524510375) (lf 1630362445917274154) (lf 917605) (lf 97318524510375)) (node (lf 846779546229620890) (lf 3490079) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 47830836387863) (lf 1728595) (lf 3506559) (lf 47830836387863)) (node (lf 1876141) (lf 121510733455517) (lf 12483035194) (lf 1876141)) (node (lf 133603213615283) (lf 64329148424243) (lf 133603213615283) (lf 133603213615283)) (node (lf 4228341807) (lf 3359035) (lf 4228341807) (lf 4228341807))) (node (node (lf 972878685320454294) (lf 14832836821) (lf 113260167282716) (lf 972878685320454294)) (node (lf 15637749927) (lf 106994141352965631956762658) (lf 126457662455886) (lf 15637749927)) (node (lf 11437260579666835947558) (lf 112434676543674628493180980) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 811075) (lf 3277139) (lf 811075) (lf 811075))) (node (node (lf 120409073885339) (lf 118211594469526) (lf 128653464518686) (lf 120409073885339)) (node (lf 128655344107691) (lf 1612345848116297766) (lf 126458467762266) (lf 128655344107691)) (node (lf 12416639129) (lf 3260675) (lf 12416639129) (lf 12416639129)) (node (lf 14564270279) (lf 3342691) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 1630359) (lf 13893189830) (lf 3424633) (lf 1630359)) (node (lf 87971601760398) (lf 120960977617050) (lf 117659958689846) (lf 87971601760398)) (node (lf 96768768688270) (lf 129758144315562) (lf 1876088) (lf 96768768688270)) (node (lf 68723570860085) (lf 3326245) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10671562903) (lf 120410953392339) (lf 100065759117336) (lf 10671562903)) (node (lf 56628003282983) (lf 6510338127) (lf 12483166266) (lf 56628003282983)) (node (lf 133053390684339) (lf 1666395090623021106) (lf 133053390684339) (lf 133053390684339)) (node (lf 4228243487) (lf 3506491) (lf 4228243487) (lf 4228243487))) (node (node (lf 32437673631771) (lf 52232775721043) (lf 10469900316) (lf 32437673631771)) (node (lf 32438747504683) (lf 133056343867619) (lf 13825409102) (lf 32438747504683)) (node (lf 101717107957927) (lf 1693419988130136120) (lf 101717107957927) (lf 101717107957927)) (node (lf 1876173) (lf 3490135) (lf 1876173) (lf 1876173))) (node (node (lf 51129237069845) (lf 53332287348761) (lf 12214255651) (lf 51129237069845)) (node (lf 12684992683) (lf 127558852821158) (lf 14630715482) (lf 12684992683)) (node (lf 33539064422427) (lf 3416479) (lf 33539064422427) (lf 33539064422427)) (node (lf 58829979639883) (lf 3457383) (lf 58829979639883) (lf 58829979639883)))) (node (node (node (lf 11745353871) (lf 113813011087502) (lf 3375485) (lf 11745353871)) (node (lf 10805813401) (lf 53332555817045) (lf 126456051843126) (lf 10805813401)) (node (lf 11879702697) (lf 68726792478797) (lf 15436054630) (lf 11879702697)) (node (lf 68723570745373) (lf 3440943) (lf 68723570745373) (lf 68723570745373))) (node (node (lf 14429659287) (lf 119861130461395) (lf 119856968712216) (lf 14429659287)) (node (lf 12282306727) (lf 6376087583) (lf 14630469699) (lf 12282306727)) (node (lf 12685058227) (lf 134156727763122) (lf 12685058227) (lf 12685058227)) (node (lf 12416589985) (lf 3178821) (lf 12416589985) (lf 12416589985))) (node (node (lf 50031738724379) (lf 12617996333166656897094) (lf 100066161770526) (lf 50031738724379)) (node (lf 58827026554891) (lf 893029) (lf 126458199326806) (lf 58827026554891)) (node (lf 101167352037526) (lf 1711436585663037500) (lf 101167352037526) (lf 101167352037526)) (node (lf 1468220762757849154) (lf 3318163) (lf 1468220762757849154) (lf 1468220762757849154))) (node (node (lf 1288063580369010710) (lf 66526426865689) (lf 15704342563) (lf 1288063580369010710)) (node (lf 15906250925) (lf 1908841) (lf 15435874400) (lf 15906250925)) (node (lf 11584834534455803985946) (lf 3547567) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 119860593524939) (lf 3539307) (lf 119860593524939) (lf 119860593524939)))) (node (node (node (lf 1220629) (lf 794703) (lf 3383707) (lf 1220629)) (node (lf 10773348927599370633250) (lf 68725718605853) (lf 12214829110) (lf 10773348927599370633250)) (node (lf 63225878470707) (lf 130307900154029) (lf 983152) (lf 63225878470707)) (node (lf 103916399599773) (lf 3359031) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 118209782210711) (lf 7852466261) (lf 10201530392) (lf 118209782210711)) (node (lf 15503581351) (lf 1585320401457348696) (lf 117661569302606) (lf 15503581351)) (node (lf 1499191) (lf 66528306159669) (lf 1499191) (lf 1499191)) (node (lf 103366442483872) (lf 3211591) (lf 103366442483872) (lf 103366442483872))) (node (node (lf 50029859659787) (lf 119311441748167) (lf 119857371365406) (lf 50029859659787)) (node (lf 129205167038635) (lf 1941733) (lf 14362280022) (lf 129205167038635)) (node (lf 66524279119897) (lf 25636356158) (lf 66524279119897) (lf 66524279119897)) (node (lf 127008023109831) (lf 3490145) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 1288081174635470870) (lf 119311240331416) (lf 102266258800686) (lf 1288081174635470870)) (node (lf 1360121175480811558) (lf 128108407095464) (lf 983136) (lf 1360121175480811558)) (node (lf 102816351084699) (lf 3359007) (lf 102816351084699) (lf 102816351084699)) (node (lf 630859) (lf 3482023) (lf 630859) (lf 630859))))) (node (node (node (node (lf 1368207) (lf 15906611405) (lf 3539315) (lf 1368207)) (node (lf 87421577519247) (lf 121510733439179) (lf 11677958190) (lf 87421577519247)) (node (lf 97318524510351) (lf 1630361895557480490) (lf 1876080) (lf 97318524510351)) (node (lf 102816283967642) (lf 3522847) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 47832447000599) (lf 63227623530515) (lf 3539327) (lf 47832447000599)) (node (lf 125356406571176) (lf 121510733389981) (lf 12483076154) (lf 125356406571176)) (node (lf 133603213631667) (lf 1666395641519816786) (lf 133603213631667) (lf 133603213631667)) (node (lf 4228341791) (lf 3391803) (lf 4228341791) (lf 4228341791))) (node (node (lf 1269787) (lf 16443449557) (lf 117658213859356) (lf 1269787)) (node (lf 15637815465) (lf 106994141370980030466244642) (lf 128656685744206) (lf 15637815465)) (node (lf 11437260579666835947542) (lf 134705476960436) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 1459221260487196738) (lf 3342675) (lf 1459221260487196738) (lf 1459221260487196738))) (node (node (lf 120409073901723) (lf 1777753) (lf 10604118046) (lf 120409073901723)) (node (lf 1417261) (lf 1612345848116068390) (lf 128657491050586) (lf 1417261)) (node (lf 101717107875993) (lf 3293443) (lf 101717107875993) (lf 101717107875993)) (node (lf 15638012103) (lf 3359079) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 1630375) (lf 113813011087502) (lf 3449251) (lf 1630375)) (node (lf 87421510402190) (lf 120960977551514) (lf 119858981978166) (lf 87421510402190)) (node (lf 96768768655502) (lf 129207784521898) (lf 1876092) (lf 96768768655502)) (node (lf 33539064438813) (lf 3309867) (lf 33539064438813) (lf 33539064438813))) (node (node (lf 100615985504407) (lf 133605092925651) (lf 102264782405656) (lf 100615985504407)) (node (lf 56628540153895) (lf 6510338079) (lf 133053390143546) (lf 56628540153895)) (node (lf 7852171315) (lf 133605898215603) (lf 7852171315) (lf 7852171315)) (node (lf 12685090977) (lf 3522875) (lf 12685090977) (lf 12685090977))) (node (node (lf 50029859676187) (lf 52232775720983) (lf 10469965852) (lf 50029859676187)) (node (lf 58827026571307) (lf 133056612303075) (lf 13825441870) (lf 58827026571307)) (node (lf 101717107957911) (lf 1693419987324829752) (lf 101717107957911) (lf 101717107957911)) (node (lf 125358554317000) (lf 3359067) (lf 125358554317000) (lf 125358554317000))) (node (node (lf 1279072875734867994) (lf 66526426882073) (lf 12482723875) (lf 1279072875734867994)) (node (lf 11611234445) (lf 1044962122311188646) (lf 14630748250) (lf 11611234445)) (node (lf 32439015923739) (lf 3449251) (lf 32439015923739) (lf 32439015923739)) (node (lf 99739700883462732043010058) (lf 3359083) (lf 99739700883462732043010058) (lf 99739700883462732043010058)))) (node (node (node (lf 13892837519) (lf 6510207053) (lf 3391869) (lf 13892837519)) (node (lf 352291) (lf 53332555817037) (lf 128655075131446) (lf 352291)) (node (lf 97318457409704) (lf 68726792478765) (lf 15704391786) (lf 97318457409704)) (node (lf 12685107381) (lf 3457327) (lf 12685107381) (lf 12685107381))) (node (node (lf 118209782161559) (lf 133055269994707) (lf 10201333784) (lf 118209782161559)) (node (lf 127005875314855) (lf 6376054863) (lf 786499) (lf 127005875314855)) (node (lf 16443154611) (lf 133605831098546) (lf 16443154611) (lf 16443154611)) (node (lf 1515697) (lf 3195205) (lf 1515697) (lf 1515697))) (node (node (lf 32437673615379) (lf 12617996333166656897046) (lf 102265185058846) (lf 32437673615379)) (node (lf 90067113590792198824411146) (lf 958565) (lf 128657222615126) (lf 90067113590792198824411146)) (node (lf 100617260679318) (lf 1711436585662906428) (lf 100617260679318) (lf 100617260679318)) (node (lf 1468229558850871362) (lf 3375457) (lf 1468229558850871362) (lf 1468229558850871362))) (node (node (lf 1288081172555055126) (lf 66526963769369) (lf 917539) (lf 1288081172555055126)) (node (lf 15906349229) (lf 66528037642343) (lf 15704342624) (lf 15906349229)) (node (lf 11584834533905444192282) (lf 3383707) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 128656686547147) (lf 3285391) (lf 128656686547147) (lf 128656686547147)))) (node (node (node (lf 1237015) (lf 925775) (lf 3408255) (lf 1237015)) (node (lf 1417385) (lf 68725987057749) (lf 113262180548666) (lf 1417385)) (node (lf 92484965266054652776169490) (lf 130307430383788) (lf 1015920) (lf 92484965266054652776169490)) (node (lf 12685058205) (lf 3408183) (lf 12685058205) (lf 12685058205))) (node (node (lf 14429905047) (lf 14564368595) (lf 10201563160) (lf 14429905047)) (node (lf 15503646887) (lf 1859683) (lf 119860592590926) (lf 15503646887)) (node (lf 34638441930803) (lf 68727597867093) (lf 34638441930803) (lf 34638441930803)) (node (lf 581699) (lf 3342663) (lf 581699) (lf 581699))) (node (node (lf 50031738740763) (lf 118761685926086) (lf 10603986974) (lf 50031738740763)) (node (lf 129205167055019) (lf 2007269) (lf 14362312790) (lf 129205167055019)) (node (lf 66524279021593) (lf 3162371) (lf 66524279021593) (lf 66524279021593)) (node (lf 14430101703) (lf 3514795) (lf 14430101703) (lf 14430101703))) (node (node (lf 10551960982613777399830) (lf 50033349713947) (lf 113261375242286) (lf 10551960982613777399830)) (node (lf 166030416928810) (lf 1925227) (lf 1015904) (lf 166030416928810)) (node (lf 103366643826858) (lf 3408159) (lf 103366643826858) (lf 103366643826858)) (node (lf 761933) (lf 3359091) (lf 761933) (lf 761933))))) (node (node (node (node (lf 1630351) (lf 1695823) (lf 3309941) (lf 1630351)) (node (lf 87971601793174) (lf 120410684874907) (lf 102266795671606) (lf 87971601793174)) (node (lf 97318524477583) (lf 129758144512202) (lf 16242221170) (lf 97318524477583)) (node (lf 1548349) (lf 3178789) (lf 1548349) (lf 1548349))) (node (node (lf 30238650327059) (lf 63228026216531) (lf 85772107743256) (lf 30238650327059)) (node (lf 1368103) (lf 6510338139) (lf 126456320278586) (lf 1368103)) (node (lf 102266796671155) (lf 1666395641519816754) (lf 102266796671155) (lf 102266796671155)) (node (lf 4228309039) (lf 3440955) (lf 4228309039) (lf 4228309039))) (node (node (lf 17044376608787) (lf 16443482325) (lf 119857237147676) (lf 17044376608787)) (node (lf 15637881001) (lf 133606435250403) (lf 13825343566) (lf 15637881001)) (node (lf 11437260579666835849238) (lf 1693419988130267224) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1679561) (lf 3359063) (lf 1679561) (lf 1679561))) (node (node (lf 102265185861787) (lf 53332287348821) (lf 10604183582) (lf 102265185861787)) (node (lf 7315234859) (lf 1612345298024710182) (lf 14630649946) (lf 7315234859)) (node (lf 1531963) (lf 3326211) (lf 1531963) (lf 1531963)) (node (lf 15638143177) (lf 3408231) (lf 15638143177) (lf 15638143177)))) (node (node (node (lf 2885902347) (lf 13893189774) (lf 3187075) (lf 2885902347)) (node (lf 10805829789) (lf 120410617757850) (lf 12214599734) (lf 10805829789)) (node (lf 96218677297294) (lf 1941613) (lf 15435956326) (lf 96218677297294)) (node (lf 68723570860061) (lf 3359023) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 118208171548823) (lf 133605361361107) (lf 113259898847256) (lf 118208171548823)) (node (lf 56628540203047) (lf 6376087639) (lf 12483231802) (lf 56628540203047)) (node (lf 7852236853) (lf 134156727894226) (lf 7852236853) (lf 7852236853)) (node (lf 1548473) (lf 3350935) (lf 1548473) (lf 1548473))) (node (node (lf 32437539397651) (lf 52232641470487) (lf 10469998620) (lf 32437539397651)) (node (lf 32438747488267) (lf 827491) (lf 119861129461846) (lf 32438747488267)) (node (lf 101167352135846) (lf 68727329366077) (lf 101167352135846) (lf 101167352135846)) (node (lf 1630279) (lf 3391835) (lf 1630279) (lf 1630279))) (node (node (lf 8117414157133615939724) (lf 66526963769429) (lf 14630469667) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 127558852591782) (lf 827488) (lf 15906218155)) (node (lf 11584834534455804051498) (lf 3482023) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 129207314784459) (lf 3391851) (lf 129207314784459) (lf 129207314784459)))) (node (node (node (lf 13892968591) (lf 7583948877) (lf 3416479) (lf 13892968591)) (node (lf 417827) (lf 68725987057755) (lf 12214730806) (lf 417827)) (node (lf 1466419) (lf 68727060930637) (lf 15704490090) (lf 1466419)) (node (lf 12685107373) (lf 3522863) (lf 12685107373) (lf 12685107373))) (node (node (lf 12282224791) (lf 133055538430163) (lf 126454038577176) (lf 12282224791)) (node (lf 12282355879) (lf 6376054815) (lf 917571) (lf 12282355879)) (node (lf 16443187381) (lf 2007157) (lf 16443187381) (lf 16443187381)) (node (lf 1515681) (lf 3293509) (lf 1515681) (lf 1515681))) (node (node (lf 50029859659795) (lf 12617996333166656798742) (lf 113260301500446) (lf 50029859659795)) (node (lf 102816082665643) (lf 1876195) (lf 14362214486) (lf 102816082665643)) (node (lf 1515577) (lf 1711436585126035516) (lf 1515577) (lf 1515577)) (node (lf 118211393167559) (lf 3408225) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 10551960982613777399830) (lf 119311441764505) (lf 983075) (lf 10551960982613777399830)) (node (lf 1433647) (lf 66527500754985) (lf 917600) (lf 1433647)) (node (lf 103916399648939) (lf 3522841) (lf 103916399648939) (lf 103916399648939)) (node (lf 128657491853515) (lf 3375473) (lf 128657491853515) (lf 128657491853515)))) (node (node (node (lf 17044108140563) (lf 7584096333) (lf 3441023) (lf 17044108140563)) (node (lf 1482921) (lf 68725987057741) (lf 117660227125306) (lf 1482921)) (node (lf 102816619602099) (lf 202317723697256) (lf 1015928) (lf 102816619602099)) (node (lf 12684992669) (lf 3424567) (lf 12684992669) (lf 12684992669))) (node (node (lf 1253401) (lf 14832804051) (lf 86871887822876) (lf 1253401)) (node (lf 1384489) (lf 63229100089443) (lf 13825212494) (lf 1384489)) (node (lf 31339772698647) (lf 68727597867061) (lf 31339772698647) (lf 31339772698647)) (node (lf 614467) (lf 3342667) (lf 614467) (lf 614467))) (node (node (lf 102815008792731) (lf 118761685926038) (lf 15369224222) (lf 102815008792731)) (node (lf 102266259734699) (lf 1892455) (lf 14630518874) (lf 102266259734699)) (node (lf 12416639157) (lf 3187075) (lf 12416639157) (lf 12416639157)) (node (lf 15503843527) (lf 3539297) (lf 15503843527) (lf 15503843527))) (node (node (lf 88521357615255) (lf 12765570287955625000986) (lf 117659421818926) (lf 88521357615255)) (node (lf 166030416928806) (lf 1630362445917470794) (lf 15436914790) (lf 166030416928806)) (node (lf 103366643826842) (lf 3440927) (lf 103366643826842) (lf 103366643826842)) (node (lf 14832738507) (lf 3391859) (lf 14832738507) (lf 14832738507))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x132a290c23104b9 0x148e28d84fb0432 0xdea1f2c41b07c9 0x10341c9437b8836) (w 0x13cc17a84fa8a4b 0x13dc13a84388a4f 0x103420545298a36 0x14b600182108a57)) (q (w 0x994297c1dd04c2 0x14ce02e84a28a63 0x98a29ac2c705d1 0x9e40e6452d8a5a) (w 0xe3e20d838e8a6f 0x102e205840d07b1 0x129a29cc2f5068d 0xf5229dc4e300ba))) (q (q (w 0x108c1ad453d86f6 0x14fe1c183710847 0x10641ad454180f6 0x1516204854386ea) (w 0x10622a3c41b0811 0x10661ad83d50836 0xe8a2a4c3e50811 0x88423243a38836)) (q (w 0xfae1b783ea8a97 0x14108454d85ce 0x151429c454f85e2 0xe6e2a3839a8aa3) (w 0xa222a3c0030425 0x15141a4455383e2 0x155e0ed820a8aab 0x14522acc0c305f5)))) (q (q (q (w 0xdcc1c2455b8442 0x157606e810e870b 0x5422afc0af01f5 0x2dc0a94561824a) (w 0x112a2b2c0310ac7 0xe022b3c4e70532 0x12aa1c0c39507f6 0x15ae25185698442)) (q (w 0x4022a2c5450695 0xaa4267456d8346 0xabc26f456f854e 0x1e22b7c56f09a2) (w 0xab422d457180ba 0xacc22e4573854e 0xe622b9c57309be 0xec0464399881e))) (q (q (w 0x97c122832e8aeb 0x4dc1a24577845a 0xcfc0c58352826f 0x15e617c831e8317) (w 0xbaa2bdc1b70115 0x64044457d8172 0xf6e1ee83da8aff 0xe7a1e0c3dd0781)) (q (w 0x106c1e6436d86da 0xeaa2c0c3d5079b 0x105c1d2458386e2 0x160e2c183d08b0b) (w 0xe2c0e283690771 0x107e20f835a8b0f 0xe5229bc2770a6d 0xad4268458986de))))) (q (q (q (q (w 0xe3c20942b58556 0x12fc00c8480871f 0x11fc15484808b17 0xf2620683c88b1b) (w 0x10241e3c41b078d 0x16461b6837e8b1f 0xd6c1ca83fb0841 0xdcc1cb439581fe)) (q (w 0x164e20b8414872f 0x7121b8c3710705 0x143405245958766 0x26c1b4838a8b2f) (w 0xadc154845c86d3 0x128c154849e8717 0x16662c2839c893f 0xf3a2cdc2c70611))) (q (q (w 0x1644039459d882e 0x16460ed821080e7 0x11ea1cfc525073d 0x1152228c451034a) (w 0x114622881ab0346 0x116222ac2f505c9 0xe2e1c584d1055a 0x11ee27982ad08c1)) (q (w 0x117e22f82ad09e1 0x1496224804d09bd 0x167e16b82dd065d 0x6ac07f838100f5) (w 0x65408f817c8b43 0xdbe1b783f88b47 0x112427e829b09bd 0x3ac07a830a87f3)))) (q (q (q (w 0x169619c834a81eb 0x10242d3c41b07d9 0x16ae0ef82108b53 0x16b60c780d102e5) (w 0x19403084a30892 0xa3a2d7c359008a 0x10022d8c1e90446 0x106c1fe4401881a)) (q (w 0x16ce0ee82108837 0x7742dac0170421 0x16e620d83f68b6f 0x16ee1ff84170739) (w 0x135a2dec4090699 0x2c10845bf8442 0xe7e1cf81008b83 0x170e25f82b109bd))) (q (q (w 0xd2a207c40f06b9 0x105c1ff45c584ea 0x172620d84088b8f 0xe741a5824d0289) (w 0xffc1ba836b0812 0xd2a126c35907fa 0x93c12581450736 0x92e1ac824d0652)) (q (w 0xf9a126c1590869 0xcac17383ff082e 0x10ba127c24f04a2 0xd7400042518122) (w 0xfb418042e786be 0x34108435d86ea 0xdae19c832886bf 0x5221bac5c10119)))))) (q (q (q (q (q (w 0x3a4071439d8b32 0xe9420b839087cf 0xff61af810e87db 0xffe27c82ab0991) (w 0x132624782ab0911 0x166627d82ab0995 0x172e26682ab09f9 0x12f22e6c0650515)) (q (w 0x170e2e182a70556 0x173e1ac811b02e9 0x17121b9c3730759 0xb5c16543ad82b2) (w 0xe8e1d184128597 0xd422e2c0150115 0xc3c18445d18542 0x5640488434861f))) (q (q (w 0x7c410945d389f6 0x50c2dd83288bab 0x175e10e84f68b77 0x12ea125c3390495) (w 0x7c42ecc4bf0552 0x131a2edc2b50ade 0xbd41a645dd8442 0xaac15684568bbf)) (q (w 0x12fc15c845c8bc3 0x15cc0f885e18bc2 0x179611084388bc7 0x17622f3c5dd097d) (w 0xd642af42b5856a 0x1ce03981448abf 0x118e27a82ad08c5 0xea41f8c3fb07e1)))) (q (q (q (w 0x17662e7830507f7 0x3c607580f10215 0x5ca2f4c0c10215 0xfba1fdc30307f6) (w 0xdcc0b743ef882e 0x127415584a28bd7 0x17be00a85c28bdb 0x130a2f8c2210a31)) (q (w 0x9422f9c4f30556 0x16642e981590556 0x17d6188835684a3 0x17de00a80090119) (w 0xfa22fcc231051d 0x3413143e9881a 0x90c0e6440d8012 0x17f600c820e8bf7))) (q (q (w 0x98a2ecc2bf0bb1 0x172419445ff83ba 0xb8a2e4c3390696 0xd2a2a4c5df0a92) (w 0xfc418145df84da 0x3f41c783568c03 0xe3e1ac80d10622 0xeca301c0190425)) (q (w 0xece0e28001081e 0x26a207c12502a9 0xe7c0a445878b0e 0xb220a4c0af06b2) (w 0xaac27a42c985ae 0xaac240439f898a 0x8c412f460588fa 0x91e123832e8c0f))))) (q (q (q (q (w 0xa2a304c1f10415 0xdf2305c28f03fe 0xce42a2437d882e 0x183e20c82ba8c1b) (w 0xa222cec59d0839 0xc4417f461183ea 0x1740d280768c27 0xdf61be83ce8c2b)) (q (w 0x43a1e7c1db04c5 0x160415d45e98bd2 0x184044458184fe 0xf741c1807c8c2f) (w 0xe0e1dc81c480fb 0xd6a1dcc53f0c29 0xa843074615883a 0x2cc0b281528c33))) (q (q (w 0x59614b860e8167 0xd6c20a84170839 0xbaa20ec351082b 0x10841ad461b801a) (w 0xf2e1ee83ca8843 0xd6c0ba83730849 0xe861d883a08c3b 0x187e1ad8145084a)) (q (w 0x97612e800b04bd 0x188610780070415 0x151e2ff81dd0a8d 0x542311c18f02e1) (w 0x1202312c14f0012 0x1da313c4830442 0xf4c20346298052 0xd0e0e28343076e)))) (q (q (q (w 0xbc2315c2f505c1 0x18522acc2e90ab2 0x153a1d2c3a5082e 0x1740ba441783be) (w 0xede1db81c48a9f 0xcbc19a81350689 0xec20681528c5b 0xf461ee83d08c5f)) (q (w 0x22a318c0290289 0xe940b84633800a 0x18d60f88620874b 0x9fa2a3c1f10a8d) (w 0x8422cec35b0b3a 0x6640bf4637802a 0x18ee05382e28c73 0x4da31ec58f04a5))) (q (q (w 0xb741a2413785ba 0xbee16c82fa85bb 0x15ca18ec2db0639 0x6fc0f643458bde) (w 0x7b616a8340837f 0x8a208ec0970239 0x25406a41c18382 0x7560de81d481ab)) (q (w 0xb0a0e9c1bd03a5 0x26416042298132 0xb0e04c82c48583 0x1782018c0310165) (w 0x6a431440b384a2 0x596153816484a3 0x2162c2a70b01 0xd9c000434186ca))))))) (q (q (q (q (q (q (w 0xd861b0800086cb 0x26a000c3630001 0xe2404d4363870e 0x7161da81c48137) (w 0xde21adc42506b5 0xec41bb436787ba 0xd86208836086ef 0x20e2c4110389)) (q (w 0xf4c1a0400187ea 0xde61e983b68683 0x8a21b2c3af06c9 0x70c16042298386) (w 0x70e0e182c28583 0xb02114c2cf0451 0xb3c0e142c1859e 0xb0e16b82cc8387))) (q (q (w 0x16b2128c2b704a1 0x18f429c42cd8346 0xe260298622870f 0x5fc075c0eb01c1) (w 0x542d943af830a 0xd2c2c782548763 0xede011807a876b 0xcd2123c23f048d)) (q (w 0x82a120c3310482 0x542d543d383ee 0xfd600a859087bb 0xcca03ec07d0845) (w 0x78413144118446 0xed601283b4884b 0x9fa2c0c3cd04fd 0xc8e1aa83890646)))) (q (q (q (w 0xc342c7c0ef0639 0x5641da45ad860e 0x14e42d48612876b 0x22a2d4c339057e) (w 0x184e00a85ef8072 0x22a311c0370115 0xc5c2c345c18b82 0x7c42d643178632)) (q (w 0xa6c02983228633 0x16b600382628647 0x18b2314c31106a1 0xf4212463d858e) (w 0x18fe0e78260884b 0xcc2314c3390c51 0x7941754641866e 0xa403d464385e2))) (q (q (w 0x191e15082ba8c8b 0x4a2324c1e104c1 0x4a60c281810266 0x53a325c1f50519) (w 0xaf4320464d824a 0xa9415181cc8c83 0xc34102858e8547 0xe41304205860e)) (q (w 0x54c098812a854b 0xdc05e812b82aa 0xc3418d80de8263 0xf4324431b860e) (w 0x193e00e85408b1f 0xc8a328c1250c49 0x76c1744323831e 0x154e11e85528ca7))))) (q (q (q (q (w 0xa32077c0ef01bd 0x75412946558546 0x94e121855283ab 0xaea2a9c33906a9) (w 0x7141dd440b8816 0xbdc05682e2838b 0xbde0228078815b 0x7b232bc0150119)) (q (w 0x17ea0f6c379080e 0xbcc17741ff83fe 0x4bc11d81ec880f 0xf4a097c35706a2) (w 0x84a0ebc1c703ae 0x77429641ed83be 0xf4e11e823686af 0xba617481e70ab1))) (q (q (w 0x53a296c22704a9 0x4f408e4659822e 0xb041928327044a 0xda41b183e30732) (w 0x6440c782f9062e 0xcfc19e8316823b 0x14e40c9811c827b 0x18a41a8834b068e)) (q (w 0xf5420d833906aa 0xf6429583d70b26 0x646029827e823b 0x2320c9c2c70ab1) (w 0x86c24442258072 0x9821a8c48f064b 0x884247439983ba 0x12260b2849a87af)))) (q (q (q (w 0x5921ebc3d7092d 0x324085455984ea 0x15402c83648c53 0x60409981848cb7) (w 0x197603181808267 0x916122823d065d 0x43a32fc00d021d 0x8421f3c10d07ce)) (q (w 0x48c0be46618032 0xc2410081f28cc7 0x1c13041f3861a 0x13415980788ccb) (w 0x1194110845c8ccf 0xb341d185f48cd3 0x29c07f42cd831e 0xe2c1ab85e08747))) (q (q (w 0x19ae004826086af 0x82a121c2430515 0x96c2b985e1050e 0xa32336c3570716) (w 0xba22f1c5730bc6 0xd5c1c5825b08be 0x13ec2d484fc88bf 0x13e42f0820b03d2)) (q (w 0x11ec231825b04ca 0x19a415682c308be 0xe2c2b983570462 0xab427b866d0bc6) (w 0x14bc2f0420b8cd2 0x402105c20b0716 0x18842f0425b872e 0x15cc1ab820b050a)))))) (q (q (q (q (q (w 0x3dc10e858a8417 0xab6009820a850b 0x432121c2430399 0x22c20683578372) (w 0xab410582b50072 0xdb405981428717 0x42c06485cf074e 0x13240a1c11b0372)) (q (w 0xffc1ab80a7016e 0xe4045838b0462 0xd6402280650946 0x82c15685c3056a) (w 0x82c15682b5044a 0x6e431485ce844b 0x128c03283748717 0x117e10582ad044a))) (q (q (w 0x117c231c5b30add 0x98222fc225055a 0xe42b7447b87a6 0x82c045808900ca) (w 0xab423145738946 0x176c1f34463844a 0xe400580090c06 0x117c0b3858b8416)) (q (w 0xe722d4c2ad044a 0x46c15f838b049e 0x4d4093424f86b2 0x13e41c5c335065e) (w 0xb2420684d1049e 0x180c0f8828709ea 0x2dc00684f3091e 0x1141ab80a70176)))) (q (q (q (w 0x82c2d4808d0116 0x117c0b38225055a 0x63c27e422588c6 0xad42f7820a849f) (w 0xe761058013055b 0x13dc22fc21d097d 0xcbc09a833488c7 0x49c19a41358462)) (q (w 0xffa09ac231026a 0x29c20682310286 0x1141ce835906ae 0xe40468065093a) (w 0x170c00982a90976 0x50e11282ab0416 0x1692121c60b0485 0x6022d2c5990166))) (q (q (w 0x2dc1ab45a98362 0x13241ce820b0102 0x4c2ba439d8286 0x82c0a184c9073a) (w 0x89415482ab0976 0xe7605c81528287 0x82c2f0c01906e9 0x176426c45e38286)) (q (w 0x38c0508127066a 0x38e26a848b0192 0xb2407181b90215 0x134c0f481f1050e) (w 0x2dc00680bb0c06 0x894154849f06ae 0x1942c5808b008a 0x82c0a180190bc6))))) (q (q (q (q (w 0x17fc14386028177 0x1942c580bb03ba 0x82c0a180190bc6 0x38e00c85b28177) (w 0x2ec267820b0286 0x2ee11282a9054e 0x82c01c83450115 0x5431141278ade)) (q (w 0x89600a820a8287 0x1322153c2bd0609 0x45c08d834582aa 0x136601c808689a7) (w 0xfb607e83ed02dd 0x136610584d90569 0x5d42e781170689 0x34407e83910b0a))) (q (q (w 0x11405d848106b2 0xffc00280650946 0x21400382630462 0x49c10582ad09b2) (w 0x63c2e54175856a 0xc340778306868b 0x100419582bd01df 0x46c1a28171074e)) (q (w 0x5d427a812b0992 0x88c143823107fe 0x1124002800704c6 0x19403080850946) (w 0xad415684d9008a 0x82c09380bb06b2 0x84a042c22500c3 0x7c4042808b0016)))) (q (q (q (w 0x216030820b024e 0x22c005820d00c1 0x18041d441758416 0x13f427b85af0622) (w 0x15cc068817503d2 0x2ec24081270112 0x5404284f50416 0x1772030c20b00c2)) (q (w 0x5d603080858556 0x5d2106c1db05e1 0x82a0bac20b002a 0x127a112c1750116) (w 0x19415084d7059a 0x135404484dd008a 0x49c105821303e2 0x2ec23f82b502ea))) (q (q (w 0x1112143c0610552 0x82c00582870c2e 0x1841548175024e 0x82c1128039044a) (w 0xeac1b3806c80c3 0x74a093c17100db 0x13fa0bac1bd038a 0x6f616b82d90ca6)) (q (w 0x71626082ab09e1 0x7960f381e504c1 0x21427b85b308bd 0xaac22440858b66) (w 0x82c0c7808f0886 0xd641f6422580c2 0x2ec30280d1050f 0x142694225844a)))))))) (q (q (q (q (q (q (q (w 0x1840428083044a 0x16c419542258416 0xe441f785c7060a 0x4a2155c2bf0abe) (w 0x20426482ab0192 0x18141058061010a 0xaae2e183ff0176 0x60400281ad02a5)) (q (w 0x8942f682ab0102 0x18410580830b96 0xab61ff85f3010a 0x166216cc5530b31) (w 0x99416c834f0696 0xa3413081570522 0x29c0f4800702a6 0x32408083050602))) (q (q (w 0xfc42048413055a 0x1014201841b072e 0x2041ac82ab0656 0x16b411180bb0c0a) (w 0x214030820b0106 0x8942f685f3057e 0x4062e185cb07fe 0x17b40808117075d)) (q (w 0x20405d83ff044a 0x172c1058061010a 0x814146410185fa 0xe4c29585a4844b) (w 0x132413282ab8abe 0x14003815504c2 0x20408b81850192 0xffc2f980bb0c0a)))) (q (q (q (w 0x20c2d682310b96 0x170c04280610416 0x181415584c8855b 0x172c1ff85f30176) (w 0x82c04185ad0462 0x9942e1808500c2 0x55c2e485988557 0x98413282ab02a6)) (q (w 0x88c0648005000e 0x16b411885cb07fe 0x214030820b0106 0xd4a155c2ad0b86) (w 0xca420d8413061e 0xb2c1ff82230672 0x6040c382ad0b96 0x8c4080839f0556))) (q (q (w 0x2042e180830b5a 0x16641058061010a 0x46c05985ba8203 0x18140308359015e) (w 0x1409540b38176 0x166419c80b28557 0x4042f682ab0992 0xffc11185f30b96)) (q (w 0x82c04185ad0462 0x2ce2e1808500c2 0xbc2080c2650c7d 0x90a156c005000e) (w 0x90e131825f03b2 0xbbc0f2809104f5 0x192400380050456 0x170c04081c50486))))) (q (q (q (q (w 0x82c04280830166 0x82c042801500c2 0x2ce1328260810b 0x71604280bb0b19) (w 0x21415a85db041d 0x2142d582b483cb 0x90e01b808c8457 0x82c047824f0891)) (q (w 0xad2127c22100c2 0xa3216cc085041e 0xb64040838f0522 0x2142b780610416) (w 0x17d2040c24f038a 0x104c020817300d6 0xfcc2d3837706e6 0xc4404081e90606))) (q (q (w 0x93c0e2835901a2 0x18410585d3004a 0x88426884fb04da 0x46c125406b810a) (w 0x149c05785488103 0x71415e82c709e6 0x18410585d309f6 0xc6c18c424b8442)) (q (w 0x20427c824b05b3 0x9b403584f50bb6 0x10d427e84fb0ba6 0x82c04780910892) (w 0x15bc15a80610176 0x59c042822109a2 0xad2035c221091e 0x13d42ed80850c42)))) (q (q (q (w 0x8840e2808501a2 0x20c0db81508103 0x114121820b00c2 0x45c1c8858502e6) (w 0x7141ac828701fa 0x204105806b049e 0x5bc053865880d7 0x2061cb837301f6)) (q (w 0x17dc041c03702a5 0x127c1058065056a 0x3ee042856f00d6 0x19415a814d0cad) (w 0x536042856f0416 0x3ec0a681ad02fd 0x127c105806500c2 0x3ee042856f00d6))) (q (q (w 0x21410580150569 0x1940758184829b 0x3ac0bb85a881d7 0x5340f280610176) (w 0x82c035849f00ca 0x13ca030c0850ade 0x45c06481490456 0x74030817f0302)) (q (w 0x3ec247814d011a 0x884035849f00ca 0x714042856f0416 0x135c15484f680c3) (w 0x13ca030c061010a 0xac2e2406b815e 0x2ee1888352810b 0x3ae087817b02a9)))))) (q (q (q (q (q (w 0xc3207dc2bf064d 0x13da0a4c3090402 0x123a0a6c4c70436 0x69c313406b80d6) (w 0x115c10c845c82df 0x17ac1ad417388ca 0x3541a0838c82ef 0x6b628380a481ab)) (q (w 0x71608981110149 0x79601580130115 0x80608580050211 0x4de1988241026d) (w 0x1412105c40b0695 0x86c266422b8442 0x92e009808c8487 0x3c606b80f10301))) (q (q (w 0x112a127c21b0bb9 0xa6422742878442 0x86427342b5852e 0x9d421342f1897a) (w 0x9d42194307889a 0x68c2b5430d89d6 0x6dc04580130c4e 0xc3e0d083d70076)) (q (w 0xf8c11443198ad2 0xc64251422986d2 0x3423d430f861e 0x182c0fa4319881a) (w 0x2dc0aa41f5851e 0xd1610d84f08637 0x179c1a7c24f0bad 0x6dc00985ee86cf)))) (q (q (q (w 0x1c23d85ac871b 0x69c1eb438f80ca 0x86c26543918c4e 0x111c15084ec8727) (w 0x88428d42b5856a 0xe9e1ac820a873f 0x8f411b840f0721 0x1c1c6826304c2)) (q (w 0x21c032808b000a 0x8de18781b70072 0x79421c82210869 0x6a433441e58722) (w 0x794187c3d7047b 0xe44009808883cb 0x7ca1d4c05f071b 0x2404541f381ba))) (q (q (w 0x43a1d7c0130aba 0xcdc20843ed8026 0x131410e851487e7 0x4c045800b0422) (w 0x4e21d7c391075e 0xddc19b80410036 0xaec0ac83df074e 0xd6413582990726)) (q (w 0x110c10e844a8037 0x86c25d401b8036 0x137a00dc4630036 0xfb40bd801b05e2) (w 0xe400580090422 0xf5c0da808b003a 0xe3403283a903ca 0xe440e281950026))))) (q (q (q (q (w 0xd142fe84c08037 0x19400d81cb03ee 0xe441d782fd071a 0x242bd81ba8037) (w 0x6c100810d02f2 0x6e1c88013071a 0xc3a020c2b507f1 0x24086401b8036)) (q (w 0xbd418f41398006 0x72e0f5828082f3 0xbea0f2c0630515 0xc020f5c0c703ce) (w 0x78c29a41f781a2 0x9b41da41e783ce 0xcc412082dc8503 0xafc2a6842085bb))) (q (q (w 0x6860d083d6868b 0xd66134826d0869 0xd6421d826b09f5 0x134413a843086ef) (w 0xe461bb84db071b 0xe9e217826b0975 0x1ba021c02d0085 0xd641c642038406)) (q (w 0xabe157852c86b3 0x15c218dc03d0635 0xadc32242b38566 0xe362cf862c856f) (w 0x16b206ac09501a9 0xb4c18b43a98006 0x4f6169813c862f 0xaca040c1a30101)))) (q (q (q (w 0x6a415b42b3834a 0xebe148828a856f 0xed629a82c70c35 0x110a1f6c1f1041d) (w 0x57c05243f98436 0xbea201c16107ff 0x5ca175c2eb0c86 0x4340d28013002e)) (q (w 0x68c31381a1016e 0x101606f830885f7 0x37e2cd80e901bd 0x120c10c814308f9) (w 0x59c22881b90902 0x50e17d81a10346 0x22c0d980b70105 0xbec0d08013006e))) (q (q (w 0x88422e81438286 0x4840a74167834a 0xc240a4831c8343 0x68e28580a48293) (w 0x13e426f82af09a1 0x59c0a184648367 0x3842d14143834a 0x49409b40a18142)) (q (w 0xb7405a82c882cf 0x100a0d2c1250c9a 0xce428642af85ae 0x29417dc50b0a0e) (w 0x100e16b80a4863b 0x1462205c11f0149 0xc7a206c51d0672 0xafc17a83270b72))))))) (q (q (q (q (q (q (w 0x109e17a83488823 0x8020f6c01703d9 0x5c1fe443b81ba 0xcbe118832e888b) (w 0xd92226c23104b9 0xa32023c049008e 0x66c205404980c6 0x5f20c2c1850302)) (q (w 0x1c059419b824a 0x98c0f185fa8167 0xc0a9444f84be 0xc442084451800a) (w 0x524079830888af 0x11ee0f4828e8613 0xd521d7c223075d 0xf44209827f07e6))) (q (q (w 0x54a1f9c4230a86 0x46c0a2447d807a 0x120628080a488ff 0x120e0b0840305b9) (w 0xfee0a180d107f5 0x10c601480210861 0x10c421580230915 0x3f41c082b28863)) (q (w 0x13c405243818286 0x127e27f80a48917 0xe0212dc25b06b5 0x113c145438181a2) (w 0x1082227c2310c16 0x50c1d244bb8286 0x36e06d819a874b 0x13060d7815f0906)))) (q (q (q (w 0x2260448003010d 0x22404681b708a1 0x142bd44c9806e 0x134e01b815102aa) (w 0x7da26ac1ab0cd1 0x52c08444d98622 0x29c175417d82fa 0x2c6058810c89b7)) (q (w 0x1342296c3850565 0xc2410045358442 0x18cc0a9420181ba 0x135a016c02d0a93) (w 0xa741c145358a6a 0x4e41ce429d853e 0xbac06280c7053f 0x1022063c57d0172))) (q (q (w 0xfc4180435d86ba 0x114405b810c8a9b 0xc442a684ba8abf 0xeac1b882b28adf) (w 0x15c60f485fc8757 0x8ce19a82410465 0x63c02582a1024d 0xa640c841278286)) (q (w 0x6360c683628483 0xcd6068814301f9 0x7de0fb864106a5 0xb8a2b9c02705cd) (w 0x3440bb457b8386 0x3442b641778286 0xe5605783948adb 0x26c160833b064d))))) (q (q (q (q (w 0x10c422c409b87c2 0x741d181528583 0x3cc185407b80f6 0xafc195430b81d2) (w 0x147c14b84ea8677 0x162e1c282b68afb 0x942177c1cf05dd 0x88428e425186e2)) (q (w 0x166600b810c8b1b 0x90a1aac29706a9 0x146a121c3f90542 0x166e15d822104d2) (w 0x10840a985890745 0x9421443a3803a 0x199a124c2490862 0xa5c273459f86e2))) (q (q (w 0x13427345a38a3a 0xe8c2a0404d8896 0x99e13383828747 0xd1a2d2c1170749) (w 0x1232168c2d505a2 0x121a267c4cf0052 0x86425545a780ba 0x48e091817e8b53)) (q (w 0x16b62628311098d 0x161a2d4c5a90939 0x161e23a8503096e 0x16be053801d028d) (w 0x12ba2a7c0d10a9d 0x109e25384ab084e 0x16c625580d10a29 0x29216dc2db0149)))) (q (q (q (w 0x9d426545b98a0a 0xacc27345bb885e 0x17425745c38956 0x9d425745c989d6) (w 0x10f413a851e8b97 0x172e2e5842c8b9f 0x175e28e82a10895 0x13322d1c2210b45)) (q (w 0x176618f82190b5a 0x13a20a5c14b05d5 0x13b423784e7023a 0x47625984eb088e) (w 0x111e01184d50a81 0xa34147832d0409 0xa36122838c840b 0xb241c682450899))) (q (q (w 0x9141188546848b 0x93c2df8231084a 0x168c15d4245888e 0x12c402e84ec851f) (w 0xfc11085288967 0xba6174826089d3 0xa3a2a3c4510421 0x91426a841909d2)) (q (w 0x1600285b2848b 0x120a20cc1c904f5 0x8842e1448382be 0x1474306851889d3) (w 0x76c0de82e88b7f 0xe7c11085be837b 0x34428b42e982ae 0x2417545178962)))))) (q (q (q (q (q (w 0xb660f882d88013 0xd7a0dec2df0379 0x54a095c12b0556 0x14d4174864f000a) (w 0x91422384d5049e 0x7ec00883b2800b 0x1e413081cf0412 0x16ec2a0801d003e)) (q (w 0xfc1c8827104ca 0x9d428484770972 0x82432783988413 0xe4421183710782) (w 0xfc26a800504ca 0xfe2a185bc800b 0x52c09b420985ea 0x52e1188424826f))) (q (q (w 0x59a002c0050a95 0x179206dc0db0592 0x8842dc4245800a 0x8842d8825a84e3) (w 0xaae3278153014e 0x147425581270895 0x193c0a881170442 0xaae26a82aa824f)) (q (w 0x15bc12d82bd09b5 0x45c0fb42e981a2 0x18540bb841307de 0xb6c20241f78a86) (w 0x6740cf82db8806 0x49e26a8126833b 0x14fc12781f109d1 0x6740dd81150616)))) (q (q (q (w 0x1354018809301ee 0x54a093c127048a 0xc220cfc261001a 0x6740dd811501d2) (w 0x189409082da8617 0x304327815285b7 0x49e09382aa8733 0x146428a840d01f5)) (q (w 0x2ee19c80ba81f7 0x1792093c1270a95 0x16002812702c6 0x1072093c2190985) (w 0x8842eb42ab8622 0x9a429a43c18c1e 0x24c0dd44038782 0x9940cf44058332))) (q (q (w 0x67e20183c1006a 0x28c07482f70309 0x3dc0b18405022a 0x108c1b88163033e) (w 0x1354002839f048a 0x58c1cc84048147 0x91405184d5000a 0xe7c1228163033e)) (q (w 0x4aa002c54b09aa 0x50c2b440a3806e 0x10e413584d68257 0x67e2fa84e6830b) (w 0xa1a122c211049d 0xe441e0426b8c32 0x96e28b825a85ef 0xc3412085830711))))) (q (q (q (q (w 0x93c31a84e68483 0xdc2a4439982ca 0x1096002808f0807 0xe662c682210731) (w 0x181c11181170481 0xe4401d862f02a2 0x9942e783070b96 0x90621280050732)) (q (w 0xe6600283dd049d 0xc341c485830321 0x1042b4826b060e 0x29c111823104b6) (w 0x5440a9838d022e 0xbdc164803b0aee 0x1421282410732 0xec2a4412b8256))) (q (q (w 0x14051824e8323 0x2f404140a38256 0x4ae19c85508107 0x28c016c0910059) (w 0xb1c09b40a3800a 0xdc2e2824e826f 0x96e19682ec8483 0xea2051c1b70145)) (q (w 0x28c120426b8462 0x4ec12440a3800a 0x5c60a181708483 0x150a124c1430711) (w 0x49426042ed8286 0x69e0d3839485ef 0x1502183c1430c39 0xaa42cd42b98572)))) (q (q (q (w 0xc360a183228553 0x47204fc09f0349 0x50c23f411d89c2 0xc8e0d48630834b) (w 0x153a0e5c2b10395 0x6ac15c42b18286 0x21c1c7808a8573 0x1fc0d8817e865b)) (q (w 0x1fe0db812502a2 0x143a0d8c4c90009 0x88407dc51b01f6 0x8fc0e4864a8713) (w 0x17c20fac1f5046a 0xaec08e82c5044e 0x24429a83910782 0x194020807f008a))) (q (q (w 0x1404780a30362 0x135c20685de823b 0x3820d8c4390a36 0x194044423581d2) (w 0x1408e8402847f 0xe3e02f8088858b 0xf6429582210361 0x58c1c88157051e)) (q (w 0x28c08e823f058a 0x494269411d800a 0x4760518005023a 0xc620d8c4510ae9) (w 0x54c0d8803b00ca 0x140d8c1b70076 0x28c196811d0146 0xa3e002811d0076))))))))) (q (q (q (q (q (q (q (q (w 0x120c0cb80bd01b5 0xa3c092840f02a2 0x14051811d0076 0x9940218390800b) (w 0x13d2021c39102c6 0x182426f40a38622 0xafc11384bf09ea 0xb8c194821d039e)) (q (w 0x10241f2841b05ca 0x13ec29384f3068e 0x54c08b80a70106 0xce401b81b702a2) (w 0x13441bb84fd09f2 0x13dc00284fb0122 0x57418b411d800a 0xd3418f833f067a))) (q (q (w 0xc440fb428f868e 0x13d2162c143031e 0xbcc29382c5076a 0x107c1b7852b051e) (w 0x1fc25181430976 0x23c22484f7023a 0x11c421a84fb096a 0x13f4268809106ee)) (q (w 0x162419a407f800a 0xb160b1807a823b 0xd6c1c283b70869 0xd6c2c48385058a) (w 0x134422e80050842 0x1403f84d5058b 0xb8e031863880ff 0x1e4092804b0945)))) (q (q (q (w 0x108c00e837102a2 0x19c14542e58a82 0xbce1d1845c80cf 0x742e2431989aa) (w 0x7441e384bf0366 0x89c29c83870812 0x10c27c84d109be 0x10e27b84fb047e)) (q (w 0x15441c881630059 0xce402184a30286 0x13dc27d84f909fa 0x10240228580805b) (w 0x20c0ab85df0112 0x10c1c780408087 0x13f419c807f086a 0x134426f822709f6))) (q (q (w 0x58c0414043800a 0x13cc27c823f0086 0x10e002807f005a 0x1fc016813109e5) (w 0x137a016c0050086 0x66432e4043861a 0x22600283188107 0xb426a80050589)) (q (w 0x95c1778526805b 0x12d41c88435051e 0xf24018847109f6 0x150c20f836f0812) (w 0x128c00e81430976 0x13f427b864d02a6 0x6ec29a80c50182 0xb403f800502c2))))) (q (q (q (q (w 0x62c16782288183 0x31618884d90af2 0x19a20c5c1b50ca1 0xfbc30a81ab09a6) (w 0xaf427a83110602 0x62c0dd816705ee 0x13f4092819b0192 0x5e42794167800a)) (q (w 0x50c27d831105d2 0x62e27b84bb06de 0x8740e78547097d 0xc2427982bd0c56) (w 0x45407980e901be 0x3dc0da818b09ea 0x128c25d83eb09f6 0x1427b802d09fa))) (q (q (w 0x4dc06284f481bf 0x39401f852705ea 0x55c0b183ff0722 0xfc420980df0376) (w 0x50c25d854306de 0x13f427b81670946 0x1427d84f108e2 0x304016832100fe)) (q (w 0xd64293803e80ff 0x65404f848a8183 0x7da04fc1af032e 0xc4404f84a30286) (w 0x1427e818709ea 0x15440188390813f 0xb1c2798179027a 0x12d404080c90292)))) (q (q (q (w 0xdbc0a1847109f6 0x27427e84f70976 0x50c1ad8187017e 0x13dc04f86510946) (w 0x14016807f035e 0x2060f8845e8063 0x45c07a824909be 0x13dc07b862505b6)) (q (w 0x50c27e86150b0a 0x92426f409d8946 0x67404e8448817f 0x13dc04f86510062) (w 0xb400280f7035e 0x17c427c402d80fe 0x141422b84fe8063 0x102c17d850d0a0e))) (q (q (w 0x2c122407f822e 0x102c03f8500813b 0x27e150858c80ff 0x15aa062c0b905d5) (w 0x4ac27940df8286 0x3a627e84f909ee 0x3ce18882bf06b9 0x3d60cb80dd0291)) (q (w 0x137208ac2e508b9 0x53a095c4fd04d2 0xfdc08b83e50c76 0x13f405d84f4827b) (w 0x135205dc4f909ee 0x149c2aa4167846e 0x13dc27d84fd0672 0x28416e418b89f2)))))) (q (q (q (q (q (w 0x127a050c1250592 0x16e418e834905ea 0x104409e8178832f 0xce415f82f50622) (w 0x12b425584a9094e 0x112209ec1430962 0x15ea021c4f90086 0xde41b483e10156)) (q (w 0x85c1a4833f0706 0x150c13983eb0812 0x11c410480e50976 0x10d429384bf096a) (w 0x2ae27984ef0916 0x56c1398317063d 0x23c17940e582ba 0x30c004415b800a))) (q (q (w 0x26329820d037a 0x128c0c784150175 0xa2205dc4fd0892 0x1040f480c38462) (w 0xc4416683fb0522 0x117427a818f0096 0x5c20aec4490946 0x1922025c18f0096)) (q (w 0x22c03283a907a6 0x13da0b8c03b010e 0x26a0aec4fd02ba 0x32c0b682f90682) (w 0x3f403c8349019e 0x171c0ab801f066a 0x15041cb83850812 0xd6c2a186150746)))) (q (q (q (w 0x52c26f401f8672 0x13e204dc4f50702 0x12d42388435003e 0x7e31384a309de) (w 0x7840f5825b02a9 0x22c1d48649017a 0x13f2065c03b0322 0xe32067c485000a)) (q (w 0x19e1188067048e 0xcc426f81170561 0x14ac1a48337065e 0x149c1ad841f06e6) (w 0x13dc27d84f508ba 0x13da0a5c2c90946 0x55628d84d704d2 0x54c0e780a708a9))) (q (q (w 0xd601a816304c2 0x6c40b6c02d0c4d 0x39607284348337 0x66c31381b70111) (w 0x62a0cdc1b70ca2 0x3920b3c15702ce 0xfa41b78035806a 0x3a420f842104ca)) (q (w 0x59c0c884d50316 0x13ec25a84710a4e 0x39600284f709e6 0x5b40cd80cf0c4e) (w 0xd2c132858e833b 0x107c295808902ae 0x13ec19c817109aa 0x66c067800509f2))))) (q (q (q (q (w 0x5c6313819d02da 0x28417b803d0ac1 0x103a050c16d02e2 0x5b4050803d017a) (w 0xb6423140a182e2 0x3940ad80430176 0xf4401682cb02ce 0x164c1ad83730846)) (q (w 0x128c0a184fb0c2a 0x33c0508627000a 0x12ec2c4807a8087 0x128c0a1842306e2) (w 0x50c00f407b800a 0x117403d81630946 0x13ec02182df0262 0x284313800509ee))) (q (q (w 0x8c405f401f819e 0xec0a8862f022e 0x56c2248115036e 0xdcc00f802d036e) (w 0x14251814306b6 0x10e06780a10c4e 0x22c0ab80b30411 0x189a01dc03b0322)) (q (w 0x14bc055407b8112 0x8240a5826505fa 0x55c0af816302c2 0x13cc021803b00f6) (w 0x50c27b84fb005a 0x28431380050946 0xee00f8321019e 0x54408b83ab0095)))) (q (q (q (w 0xb1c03384df007a 0x128a025c15d0892 0x12c25140678136 0x10c065845d019e) (w 0x14016803b003e 0x189a025c0a10c4e 0x2d4185407b80ce 0x1ec163803d02a6)) (q (w 0x10c065845d0096 0x14016803b003e 0x19a01ec0a10c4e 0x117401e8161026e) (w 0x7c01d80430196 0x2843138005005a 0x6e40db855e800b 0x102c03f850a803f))) (q (q (w 0x2dc0888113029e 0xc240dd402d8272 0x7c01680f501ba 0x142b180050596) (w 0x165c0798196803f 0x68c2dc8481093e 0x5f406480d7035a 0x6d40b081af0876)) (q (w 0x1400f815702be 0x6bc06d8482803f 0x7e00f81250ca2 0x53c14f811f0389) (w 0x35c0be402d8172 0xb40da81af055e 0x1400f80c705ae 0x50c09e84ae803f))))))) (q (q (q (q (q (q (w 0x18542e38388805b 0xf600f803b805a 0xf418481050139 0xf608b82cb000a) (w 0x54c08181490075 0xb2c00f80050222 0x91201ec117007a 0x9a4021c257039e)) (q (w 0xb41cf84230796 0x7408381030292 0x14d401e8151029e 0xb2c00f80050222) (w 0xc24081847c807b 0xee16581170076 0x40c0a4802d0a81 0x5440a7801d0cd2))) (q (q (w 0xb2c01e81910076 0x1408881b9003e 0x4440908270805b 0xf2c021403b8226) (w 0x54406f801d0846 0xb401d814f020e 0x14d41348005003e 0xec18d403d873e)) (q (w 0x157c002802d007a 0x15941c8402d800a 0x13ec251814301d2 0x2dc0d081c48077) (w 0x13c4002803b0abe 0xd201dc02d003e 0x12d4074818b04ca 0x150c1fb852708e2)))) (q (q (q (w 0x13dc0a1841f07d2 0x7c25184fb09e6 0x4840e2403589fa 0xec01a831b0abe) (w 0xb6002802d09e2 0x141ce84510139 0x171c30a4035805a 0x13e40a18339064e)) (q (w 0xd427e84a309f6 0xaf416b81c50242 0x53c063829f022e 0x7c002802d0172) (w 0x43400b824e805b 0xb400281b5016e 0x4e4332810c806b 0x8240608265016e))) (q (q (w 0x6d40ab800509e6 0x13ec27b802d02c6 0x7c01a84a30286 0x3642b784f48077) (w 0x31408482bd0192 0x128c245803b0172 0x58401a84fd09ee 0x7c016815f036a)) (q (w 0x97c29a4005800a 0xcaa00fc26504d2 0xcea016c0970132 0x77c1654035844e) (w 0xee0f885d501de 0xdaa01ec66b0c85 0x90416040438446 0x19e1cd81a48097))))) (q (q (q (q (w 0xdd203dc0150b81 0x774152407f802a 0x25e0cf84e48113 0xe003800304c1) (w 0x1472003c0610a81 0x864251409b8432 0x50c2d283f2813b 0x2860c7805300c2)) (q (w 0x183a051c0a309ed 0x34415340ab80c2 0x2d603082ba8167 0x12aa05cc08f071d) (w 0xc0204ec49d013a 0x2ee26684c50b5a 0x125a051c0a309f9 0x161a05ec50f015e))) (q (q (w 0x1842ce40bf84de 0x1603080048183 0x1da062c0610415 0x18403c407780c2) (w 0x1d6030807480f3 0x95a063c06104fd 0x18412c40cb80c2 0x3660308254819f)) (q (w 0x168206dc0610505 0x18430640e580c2 0x3be030861e81d3 0x1512079c0610a85) (w 0x1841ad40f580c2 0x416030841e8207 0x108a083c0610c29 0x184210410980c2)))) (q (q (q (w 0x4460308280821b 0x1f208ac061060d 0x184176407d80c2 0x48603081d4823f) (w 0x1072092c0610689 0x1841d2413180c2 0x4e6030856e826f 0x69a09ec06102ed)) (q (w 0x184104414980c2 0x53e03082aa8297 0xfa0a8c0610c8d 0x18430c403f80c2) (w 0x18603083b882a7 0x4220adc59f0211 0x12c229415d87a2 0x34408a404b8862))) (q (q (w 0x21e048808681a3 0x3f208ac1e30c11 0x177a0afc07109aa 0xdf406d41618672) (w 0x58e08d84aa81b7 0x36e02e80db0565 0x362063c227018d 0x282011c26d0046)) (q (w 0xdc403c40a18536 0xa5c05a41678212 0x5c60cc818082db 0x1e20bbc3f10219) (w 0x7ec0df4047808e 0x60619c813082fb 0x83c10881e303fd 0x5de0bb83048317)))))) (q (q (q (q (q (w 0x646273805d0955 0x2aa08ec11d0219 0x14b40814197853a 0x57e064815e8337) (w 0x3620cec53d00ed 0x4141e480ab075e 0x32e01280ca833f 0x4ec00d800d06ad)) (q (w 0x19a406f80190cc2 0x141eb816f0bce 0x4ee002830e81bf 0x117206fc0df00e2) (w 0x9a405a40e581ca 0x68610d80de82df 0x1820d1c21d01bd 0x6a402340618286))) (q (q (w 0x69606e810a808f 0x92a058c0170161 0x77c2da402b8056 0x3160ac80c4834f) (w 0xd3a0d4c0530891 0x90c05541ab840e 0x42e184810a835b 0x1174234855908cd)) (q (w 0x12320d7c42908b6 0x13320d8c4330042 0xf9a0d9c4bd052e 0x1784032801906be) (w 0x19820dac01907da 0x6de00c808b0016 0x2d2006c00d0ab9 0x1b412441bb853a)))) (q (q (q (w 0x5760ae81ca80db 0xb820dec5a70919 0xa64178417582ea 0x97a0dfc0ab07f2) (w 0xf20e5c22d04ee 0xf616381d903ce 0x75625482bf094d 0x7320ecc01907f9)) (q (w 0x4a208ac253022a 0x65409141298642 0x6560ca86628247 0x9720efc2870891) (w 0x3ac04641e3851a 0xde01b8013016e 0xb2a017c02f010d 0x6940e2810b032a))) (q (q (w 0x68427b408781ba 0x57425f40b78346 0x9a40a840eb89ea 0x5760ac81468217) (w 0x84a065c26d0195 0x6560f881dd002e 0x10da0d0c5af0115 0x63c09b41a38292)) (q (w 0x69615484fa826f 0x123c035802901c9 0x2f611080bc81cb 0xd9a0e2c2b70a69) (w 0x111429141e783e2 0x7de014800683d7 0xc20fdc2310061 0xb1c01841ff8666))))) (q (q (q (q (w 0x82e19082c28413 0xc2106c22f0061 0xc84165420f8bf2 0x85e1c680308423) (w 0xc210ec63d0061 0x14840184229848e 0x64e0c98030845b 0xc209ac1350061)) (q (w 0xc84206422f889a 0x8de1c580308463 0xc211fc6070061 0x8cc0184241889e) (w 0x81610280308467 0xea07dc32101f5 0x30c018403b8642 0x28605080308187))) (q (q (w 0xc20fac32103e9 0x48c018403d807a 0x72e0e580308247 0xc20f1c1e30061) (w 0x4dc27e403184d6 0x38e0718366826f 0x10e4121c2190869 0x43415f854c848b)) (q (w 0x12a409284a6848f 0x4760a1811c8493 0x1062068c11b01a1 0x45c0ff424b838e) (w 0x6a60d484de849f 0x126c09d819d02a1 0x1734220804508a6 0x98c00e81e50516)))) (q (q (q (w 0x8b4247826503f6 0x7ec10b413b826a 0x7741a8419d8452 0x9ea09dc19d0276) (w 0xb240f082630066 0x4ec0e381c903de 0x6760fd822f0186 0x71e10485ab0c21)) (q (w 0x71c16481f10649 0x7ec01880c30276 0x93a061c19d091e 0xc40c5413b866e) (w 0x8bc1a880c30922 0x123c05b84888063 0x13ec19c81108187 0x62e1d384be8223))) (q (q (w 0x91a0cec57d09f5 0x8ac27841c78622 0x4ae095851e8393 0x732035c0bd00d5) (w 0x72429b40bd8392 0x7760e4821c839b 0xa8a052c1c90149 0x7240c941ef8392)) (q (w 0x85e0e482408327 0x21a10ec1c90ca9 0x72408a40878392 0xb9c0c4818c822b) (w 0x46c028804f027a 0x572027c0a901a2 0x6841f34051804a 0x128c0a1810506da)))))))) (q (q (q (q (q (q (q (w 0x3aa068c005091e 0x19426f8041036e 0x114002801b00be 0x34414284f681d7) (w 0x15fc23140d181d6 0x15c418140d181a2 0x51c053810f0192 0xfbc0718535004a)) (q (w 0x28c082810706da 0x24421a8005091e 0x81c06f801901a2 0x123a00cc36709ea) (w 0x6600c80050ba6 0xc7c1b383dd0a4d 0x13dc05180f307ee 0x50c00d84a281a3))) (q (q (w 0x66002801901a2 0x5e427981a706cd 0x3cc1fb80a309f6 0x123c00c823d09ee) (w 0x5bc22e4019800a 0x3460fd81e28037 0x37e25a8221096d 0x195a075c1f1041d)) (q (w 0x5942c6410f8072 0xa541498342827b 0xf40c9414381be 0x39c06a403d83c2) (w 0xafc13e817705fe 0x15c02d810707de 0x2dc0fb405781be 0x39e06f83b281ab)))) (q (q (q (w 0x139a039c0b700e5 0x2dc27b8265027a 0x7bc101821c827b 0x664049813d00c6) (w 0x131a09ec1cd04f2 0x13dc10d80030b66 0x3f43134003827a 0x31427b40fd816e)) (q (w 0x31614882650a36 0x2dc0928141019d 0x1e05b8006819f 0x145207ec0f701f9) (w 0x2dc0794125857e 0x14a42b380b481e7 0x2dc0578050827b 0x3d605b80f482bb))) (q (q (w 0x2d40b6812d0285 0xdec29583d50696 0x2dc03b807306fe 0x1de05b80fe80e7) (w 0x1e207cc0b701f1 0x2dc0a24079816e 0x4b605b814681ff 0x3a2055c0b70155)) (q (w 0x2dc0b240e9816e 0x3be05b80ee8287 0x412081c0b70205 0x2dc0834105816e) (w 0x42605b8108820f 0x2086c0b70219 0x37c1b2400181be 0x51e06f8594828b))))) (q (q (q (q (w 0xd820b2c0df0705 0x2dc03e417981be 0x4be06f812e80fb 0x4c20c4c0df0cb5) (w 0x37c14e4131816e 0x64e06f8572831b 0x53a0a5c0b70295 0x2dc01f414f816e)) (q (w 0x54e05b8152807f 0x11a060c0b70181 0x2dc0c0404781be 0x56e05b815a8303) (w 0x5da0d0c0df04cd 0x2dc0cf4177816e 0x6b605b81ac833f 0x66a0dbc0b7037d))) (q (q (w 0x2dc0d7419b816e 0x6ee06f81ba835f 0x65e06f80b7032d 0x71a0b3c0b702cd) (w 0x2dc12341bf816e 0x72605b8248838f 0x142027c0df009d 0x2dc02b4051816e)) (q (w 0x1342b380c080af 0x53205bc00309ce 0x1472060c1fb0bfe 0xdec1ea84f702a2) (w 0x994060801d00ea 0x1142258069045e 0x564039406980e2 0x125c281851b0a52)))) (q (q (q (w 0x84038c439000a 0x139c27b80030872 0x1424b806900c6 0x4f427b4003808a) (w 0x19408483db0172 0x532034c00308ca 0x11940348091010a 0x88c05b40038006)) (q (w 0x11940d584c70bfe 0xcc27b8003005e 0x18e408b80ee805f 0x5640108071009a) (w 0x125c21c84e70a36 0x43c0db404d800a 0x14a402684650172 0xbe017800309ee))) (q (q (w 0x7fc1d0811701fd 0x31405a833707be 0x10e427b851b02b2 0x99400e80330522) (w 0x7ec11782170516 0x1424b8003005e 0xbe2db86268007 0x13607a813b01dd)) (q (w 0x4a2034c01d000d 0x39422e4071800a 0x1d615b845c80e7 0x2de229814908c1) (w 0xdc433482b707ad 0x7ec14540c18212 0x52c0808454818b 0x40c1cb80fc81bf)))))) (q (q (q (q (q (w 0x3be104823681cb 0x1e207ac3a10205 0x92c08a40fd808a 0x58c24b40ff8a5e) (w 0x43e01080068203 0xeea08ac1a70c4d 0x74096413b82f2 0x602057c0af01be)) (q (w 0x47425140df8542 0xcc2ff412d89ea 0x3c0088176827b 0x4606b8626801f) (w 0x123a06bc0f10c4d 0x14cc26f40f181aa 0x3c6078845c829b 0x132a0b1c19b09bd))) (q (q (w 0x14220d3c21902de 0x9bc0b241ab85a2 0xa401e8534836f 0x7860c98362839b) (w 0x14d20f1c04502cd 0x83407740d581aa 0x5bc0d3851a81df 0x59413781ba834f)) (q (w 0x1140624165842a 0x74055807d0522 0x14bc0fd8265079e 0x7be10b85348377) (w 0x9a403e8045033d 0x7fe29a802903ef 0xfb2101c19b0919 0x10c145420d802e)))) (q (q (q (w 0x6041a9829102d2 0x14d2021c0450672 0x7ba011c2230046 0x85a0b4c01d0052) (w 0x62403c406980d2 0x11cc09c847883df 0xbc204ac0950132 0x64313409982da)) (q (w 0x13b40f781648273 0x66c275846f09c2 0x4241b880f307aa 0x1410184868337) (w 0xcac15e800883df 0x741e782230236 0x39a101c1050802 0x80c250805b0526))) (q (q (w 0x414200802d004e 0x2ac0fe83cf0446 0x4241b88079029a 0x14d42978265003a) (w 0x10240d583670052 0x14d4297826501e6 0x82a016c3670052 0x164401682ad0c12)) (q (w 0xd9c014853503b6 0x141eb402d800e 0x482016c02d01cf 0x62414583bd0446) (w 0xa4403c8207008a 0x11ac16f826902de 0xf2c1b880f307aa 0x7bc002848f0212))))) (q (q (q (q (w 0x1424c848706ce 0x7b431341218a6a 0x88c06d838103d2 0xf41e7848d092a) (w 0xd9c00e81210062 0xf60028487005a 0x1f40de81f7091d 0x123203ec4990a6a)) (q (w 0xf403e803100c2 0xf60028487005a 0x422030c535056e 0x132030c06106e2) (w 0x6ec27d8033049a 0x742978265007a 0xd9c01681fb079e 0x101c01f404d80c2))) (q (q (w 0x2cc313407d814e 0x155c0f485b7055a 0xfbc0e685910ab6 0xf40168107000e) (w 0x1340b1836700c2 0x9940a184b0805b 0x12841b380610a5e 0xb4251802d009a)) (q (w 0x56403383ac805b 0x13ac21984ed0672 0x156c27a403d8362 0x186313811d009b) (w 0x62033c65f0425 0x1424b80610442 0xc4402185108167 0x3cc209802d0a26)))) (q (q (q (w 0x702021c1050802 0x36e19583270472 0x6241e28043057e 0x17408284010052) (w 0x1c04a811b00aa 0x414200811b01f6 0x4d406a4043805a 0x13416480050086)) (q (w 0xc0a021c02d0166 0x25c10c816b02fa 0x3cc20983bf031a 0xc44270810707de) (w 0x644259846f0312 0x13402e80590086 0xdc403c80610032 0x7c409340438212))) (q (q (w 0x143c0228211044a 0x7fc075812680ab 0xb400284930a22 0x14ec287804500aa) (w 0x10c01684f3005a 0x1140f3822480ab 0x166021802d0422 0xcc111801f068d)) (q (w 0xf417a836b0672 0x47c20480550b92 0x46c00281050802 0x17402c84b30322) (w 0x7c2678006803f 0x7e002805d00b2 0x6f411281f106a1 0xb40028211003e))))))) (q (q (q (q (q (q (w 0x35200fc0450086 0x9bc0ba403380d2 0x6241f181970386 0x11bc08283e90336) (w 0xbd410f805d09c2 0xf40d08196807b 0x13842e4821f0312 0xcc0c884b308de)) (q (w 0x15402e804505fa 0xd4200fc043003e 0x1400f81bd0c6a 0x204112401f8086) (w 0xce10884f7008a 0xdc401980690389 0x7c247814d0212 0x114021802d000a))) (q (q (w 0x74c0e4401f82ce 0xcac02b80da8067 0x27410380330282 0x40bc83c30776) (w 0x129c2368029004e 0x3c0828401090e 0x1400384a903aa 0x607b801f005a)) (q (w 0x12c40a181b7095d 0x7c25084a3094a 0x16a40eb80bd03f2 0x12840e5805b028a) (w 0x5a40138535085a 0x11b400e80290042 0x7c00284a3090e 0x1e40038001008a)))) (q (q (q (w 0x74a000c10906e2 0x3e01480270276 0x121c0168149094d 0x43138005004f) (w 0x7c0134001803e 0x3c22a4027800a 0x1282007c10507d2 0x3c019c05b032a)) (q (w 0x129c2368207095e 0xa429a84ab005a 0x189c00f8005090e 0x7c04e8001004e) (w 0x3e084837100f2 0x51c0c9803300f1 0x109c0a5823b043e 0x129c23684a5095e))) (q (q (w 0x3cc20484ab0946 0x14d4016810906e2 0x401386270052 0x7c243800f027e) (w 0x1c00f809d000a 0x3e027856c8003 0x152a00fc22102a9 0x13ca013c00100f6)) (q (w 0x52c01f81cf080e 0x1440ac80cb014e 0x21429a8359086a 0x117427d84f70c26) (w 0x40c1e583a1004e 0x19a2013c0010212 0x9c1eb402d8002 0x26a013c367000a))))) (q (q (q (q (w 0x6cc0ce82690132 0xe5c0074033834e 0x5401d400f8206 0x1b201dc02d041a) (w 0x1474273818f00a6 0x88425581010896 0x23c002803b056a 0x3a201dc027005a)) (q (w 0x3fc27d85d30722 0x4da01ec09109fa 0x112408d803d0352 0xb4047803b0946) (w 0x994044403b804e 0x884225851d02a6 0x14740c28152807b 0x24401e82870442))) (q (q (w 0xf6013802d011e 0x112400c800f0c4d 0xf427784a308e2 0xec026802d011e) (w 0x54a007c367004e 0x884225851d0a52 0x9c0168091011e 0x137c01c823e805b)) (q (w 0x52c13283910142 0x13dc25184f309fa 0x13ec04784490122 0xe6000845d0ba6) (w 0xe44111802501b1 0x3bc09a81dd0a6a 0x42405083cb09be 0x1401c820909fa)))) (q (q (q (w 0x112404884350946 0xb4000845d011e 0x189a000c00f004e 0x40168019025a) (w 0x6b410d818a8003 0x88c23d8176801f 0x6608284010656 0x189a012c5310721)) (q (w 0x5c313402781ba 0x4e0098626802f 0x189a016c0f701c1 0x17a431340398226) (w 0xf60f986268077 0x189a01fc0f70469 0x2c4313402b8056 0x13e0da86268087))) (q (q (w 0x189a006c00d0c4d 0x804313405383b2 0x15e043862680ab 0x189a01bc0370c4d) (w 0x7ac31340598b32 0x176222862680b7 0x189a030c0e30c4d 0x4073406780ce)) (q (w 0x1a60e7807c8003 0x143a036c1490a25 0x1a4065407b824a 0x40c1d0815900a2) (w 0x232028c1090796 0x1a60cf801d0026 0x12fc22181530999 0x7c400b806680fb)))))) (q (q (q (q (q (w 0x19e1b38001004e 0xc0c14881e90091 0x144428983110302 0x45c07d8019057e) (w 0x4341f8806305c6 0x6600081050802 0x7a40e780170425 0xfac15f81770c56)) (q (w 0x37a024c0c9021a 0x12602485130622 0x20628881bf0a3d 0x2fa024c0c90092) (w 0x4641898087862a 0x3ec0e38151015a 0x143c28d851d00f6 0x640ef8049092e))) (q (q (w 0x3cc1ea804d0272 0x414200810d07d6 0x86405d40498192 0x49c08683f1057e) (w 0x147402381648113 0x11d428184c708ca 0x3cc1ea8089092e 0x146a023c103070a)) (q (w 0x77c02380818102 0x32402681390032 0x28c0e340198092 0x20c000404789e6) (w 0xfdc17a85d88093 0x1742041c12701e6 0x5440568119010e 0x1ec07d8231042a)))) (q (q (q (w 0x125c263850f0a3a 0x3cc20983d50106 0x414200810d07d6 0x17402481df0726) (w 0x19c00c804d0272 0x17609480008033 0x2023c04709e9 0x18c0004027804e)) (q (w 0x196032800080c7 0x203dc17b0001 0x664000405f80be 0x21e0c180008107) (w 0x2044c17f0001 0x1c400040118022 0xf601e800080e3 0x2046c0d70001))) (q (q (w 0x1014000408f83ca 0x25e05c8000812b 0x204cc1710001 0x48c000400d801a) (w 0x15602a80008137 0x202bc0570001 0xdc000409d85c6 0x2860998000806f)) (q (w 0x292000c0030001 0x10a001c08d0076 0x4404d80a50072 0x126c08584408023) (w 0x30429a40398932 0xb24068402f805e 0xc9200cc01900ce 0x40c29a86690b16))))) (q (q (q (q (w 0xbc00c853501e2 0x8840234019800a 0x5c1af8058805f 0x154c0ad84ec8077) (w 0x19a404182b503be 0x10e0798413030e 0x45c07d80c9005d 0x15408284010112)) (q (w 0x13404080430422 0x15406480470032 0x61c043402f8422 0x3ec28e8355022e) (w 0x4e411084e70462 0x104c02d821100aa 0xbc082840101e6 0xa008c0110032))) (q (q (w 0xd9c00880a1002e 0x1140b3854a8007 0x78c22e40118006 0x172001c0110006) (w 0x84401e4011804e 0xb541698130802f 0x4603280108033 0x7d4013c04f0005)) (q (w 0xc030801100ca 0x5400686368023 0x6e4045400d802e 0x5431b803b0016) (w 0xcc29a40178006 0xbe03080f307aa 0x74401a8227019d 0x13cc26f84f5097e)))) (q (q (q (w 0xf24200802f091e 0x3429a8017020a 0x3600180610022 0x194030802b0721) (w 0x194030853500d2 0xac21a40118006 0x14d408283c90196 0x13ec247800300c2)) (q (w 0x4427984bf03a2 0x1940308535004e 0x4c02b40118006 0x1ec11940138006) (w 0x18400586570592 0x4400980530c6e 0x440178003001a 0x2e00981390006))) (q (q (w 0xe00580370005 0xe001811506cd 0x3e2005c039091d 0x324086858900d6) (w 0x126a006c05d0006 0x2a40f0401180da 0x1dc00380cd01a6 0x4e086858901ca)) (q (w 0x4241b880fd0019 0x1c2006c003016e 0xc081839702be 0x4241b88079008a) (w 0x50403b401782e6 0xf3c15e82230656 0x7401485350012 0x41400383970802)))))))))) (q (q (w 0x3400b80030206 0x2600283d70cd2 0x1ac03b400d80fe 0xd9a00bc103072e) (w 0xd9a00ec0090762 0x244042400d801a 0x13ac0ac8160804f 0x31c24684ed0866)) (w 0xf541ec83cd0a56 0x1429a8391016a 0x53 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14429339760),(1,46),(2,183),(3,253974),(4,1294451),(5,1585367134862237750),(6,1261683),(7,963883580425175137),(8,126456052023343),(9,32342455271232642295808031),(11,15436529711),(12,8389435484),(13,12987219463159277084702),(14,1761395),(15,14362091609),(17,12618536832744187748377),(18,13892780121),(19,13892837529),(20,65894353060071209498804250),(22,128654404575279),(24,986406528108871734),(31,128654740119599),(32,14631010397),(36,14698234013),(37,963870386419859479),(38,1917034),(40,8522940745993075220505),(47,10671595675),(49,14698127515),(50,14698143899),(57,8486322015906436931631),(58,1288116361289719863),(60,19193389082),(62,113260167364686),(63,13892837530),(65,1548445),(71,120960977617053),(74,101166882201753),(75,1302685),(76,11409793178),(78,14698299549),(79,6510321693),(85,6510313560),(87,7261870225915882372859095769604143),(97,100061665755190),(98,990912328974418034),(104,124259512541298),(114,385066),(121,413),(122,311),(129,432),(130,420),(131,416),(132,428),(133,12987070844371909402653),(135,3691241497),(136,37783175046487513393192985),(149,14362312793),(151,7707625170669437038700102800842828),(158,118211594543257),(161,68725987041368),(167,563013732679901276),(169,68725987016733),(170,14362214489),(174,93696215596118192817561625),(182,1585335794821455960),(185,13825720350),(207,8080367511959618904086),(209,1035911480870297624),(210,193522100306007),(215,119857371873310),(221,69823546725036846612226079),(239,1277980),(253,120410953375858),(258,8670956114024571551858),(260,129208120270962),(289,83570467659800),(290,10201194520),(296,1932092072588992538),(348,43433863667734),(356,15705358563),(401,11437373169657520209951),(424,13825916982),(435,206),(438,3449143),(440,3514655),(456,14362542169),(464,3547447),(472,14430101663),(484,3449175),(491,1490998),(493,3514721),(494,15503843487),(500,3449191),(502,129207314800782),(506,127008023109791),(523,15503999183),(536,963870386016215063),(657,1687672),(658,981870487116439579),(666,1753174),(709,238050106335263),(710,1015905),(713,3416445),(721,14630527069)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2573322,get4 s2573322 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2573322 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x137c21a82270221 0x14d401484fd091e 0x17c0138041000a 0x74006804500ca) (w 0x312004c00906ce 0x840d1400d80c6 0x36148800c803b 0xfb200ec01d000d)) (q (w 0x3d40ae4015802a 0x90c01082b88053 0x8600180090002 0xc010804b0571) (w 0x43c2174021800a 0x5cc00283510042 0x2410484168043 0x10cc0dd84308057))) (q (q (w 0x10f421a816d000e 0x1407983d5021e 0x1e0048021004a 0x2ac22c800d087d) (w 0x11740d7805102a6 0x1c214846708d2 0x1e0048021004a 0x18c29a804b033d)) (q (w 0x54c24684410062 0x1c247849b0186 0x840028009004a 0x13cc0a184e2800f) (w 0xa006c513004a 0x200ec007003a 0xdb41f48459015e 0x119c082802902b2)))) (q (q (q (w 0xc00e842908c2 0x8a003c0070012 0x1104246808f0062 0x2ac0a981430522) (w 0x123c08283c904ea 0x114c21584990936 0x1e0028009000e 0x564057401d8762)) (q (w 0xd9a010c43509f6 0x144122401d803a 0x25c1ee852300fa 0x741c88535000e) (w 0x13cc01484fa8047 0x25c0074025886a 0x1c00a800f800e 0x5402080aa802b))) (q (q (w 0x14d41c88023004a 0x1c04b8003003a 0x241108000802b 0x1c1fa8366803b) (w 0x3400e80208053 0xb241b3800101a2 0xfa41b680090052 0x360018015020a)) (q (w 0x104032807f001d 0xe4401180250156 0x25c001800d0a6a 0x1e00283d7000e) (w 0x87c1888019025d 0x2ac0aa812b04d2 0x41c2c98535009a 0x3600483670056))))) (q (q (q (q (w 0x1c00481fb0279 0x10fc2c58440801f 0xa840084015800a 0x32008c0050006) (w 0xd9c00781df013e 0xdc41ed800b00ea 0x3c00285350212 0x42c0d2400b86ce)) (q (w 0xf6c00a858d0022 0x2c03981090206 0x14001800f0a6a 0xcfc0a7400b86ce) (w 0x123c27e84fb0026 0x88422e84ef08e2 0xc02080050002 0x24005802b009a))) (q (q (w 0x1494128400186ce 0x34084845d091e 0x10400280010a6a 0x5c00140018016) (w 0x6a000c0050002 0xa441eb81a50646 0xf6c1d0815700de 0x424081809501da)) (q (w 0x20c001803f005a 0x14d403180490126 0x1c0028367001e 0x16000809d022e) (w 0x18c00281f10409 0x41b38009013a 0x7400f80aa800b 0x11404c40098b46)))) (q (w 0x3941b880c900f2 0xc004845d0212 0xd9c01380050002 0xe) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h6 h7 h8 h16 h24 h55 h59 h61 h67 h69 h73 h95 h96 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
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
  have u126 := (R u128 (R u127 (R u96 Z3294 96) 127) 128)
  have u124 := (R u128 (R u127 (R u96 Z3297 96) 127) 128)
  have u120 := (R u128 (R u127 (R u96 Z3299 96) 127) 128)
  have u112 := (R u128 (R u127 (R u96 Z3300 96) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2573322 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u3 3),(R u98 Z1937 98),Z3837,(R (R (R u1 Z18 1) u2 2) u3 3)⟩,⟨Z752,(R Z2300 u61 61),(R Z4025 u112 112),Z752⟩,⟨(R (R Z1155 u7 7) u55 55),(R (R Z2722 u55 55) u61 61),Z4144,(R (R Z1155 u7 7) u55 55)⟩,⟨(R (R Z1497 u95 95) u125 125),Z3464,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z518,(R u40 (R u8 Z2031 8) 40),Z3884,Z518⟩,⟨(R u82 Z910 82),Z2345,Z4055,(R u82 Z910 82)⟩,⟨Z1265,Z2912,Z1265,Z1265⟩,⟨(R u63 Z1566 63),Z3579,(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩,⟨⟨(R Z588 u16 16),(R u98 Z2151 98),Z3944,(R Z588 u16 16)⟩,⟨(R u82 Z997 82),Z2511,Z4107,(R u82 Z997 82)⟩,⟨Z1355,Z2989,Z1355,Z1355⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3686,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩,⟨⟨Z648,(R (R Z2221 u111 111) u123 123),Z3975,Z648⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2615 u55 55) u59 59),Z4125,(R (R Z1072 u69 69) u81 81)⟩,⟨(R u96 Z1425 96),Z3319,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u67 Z1792 67),Z3773,(R u67 Z1792 67),(R u67 Z1792 67)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z128 65) 67),(R (R Z1984 u7 7) u55 55),Z3858,(R u67 (R u65 Z128 65) 67)⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z2323 u111 111) u125 125),Z4038,(R (R Z774 u95 95) u111 111)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2748 u119 119) u125 125),(R Z4149 u124 124),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1506,Z3495,Z1506,Z1506⟩⟩,⟨⟨Z531,Z2086,Z3919,Z531⟩,⟨Z922,(R u63 Z2388 63),Z4060,Z922⟩,⟨(R (R Z1285 u73 73) u81 81),(R (R Z2935 u59 59) u61 61),(R (R Z1285 u73 73) u81 81),(R (R Z1285 u73 73) u81 81)⟩,⟨(R u63 Z1572 63),Z3594,(R u63 Z1572 63),(R u63 Z1572 63)⟩⟩,⟨⟨Z620,Z2170,(R Z3952 u112 112),Z620⟩,⟨Z1023,(R (R Z2537 u81 81) u97 97),Z4111,Z1023⟩,⟨(R Z1367 u59 59),(R (R Z3093 u59 59) u64 64),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨(R u98 Z1739 98),Z3719,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z2229,(R Z3980 u126 126),(R (R Z666 u69 69) u73 73)⟩,⟨(R u82 Z1103 82),(R (R Z2641 u119 119) u123 123),Z4130,(R u82 Z1103 82)⟩,⟨Z1453,Z3328,Z1453,Z1453⟩,⟨Z1852,Z3787,Z1852,Z1852⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3868,(R u1 Z212 1)⟩,⟨(R u96 Z809 96),Z2329,Z4043,(R u96 Z809 96)⟩,⟨(R u96 Z1210 96),Z2755,(R Z4156 u124 124),(R u96 Z1210 96)⟩,⟨Z1519,Z3538,Z1519,Z1519⟩⟩,⟨⟨(R u67 Z546 67),Z2102,Z3929,(R u67 Z546 67)⟩,⟨(R u67 Z949 67),(R u63 Z2396 63),(R Z4064 u126 126),(R u67 Z949 67)⟩,⟨(R u82 Z1316 82),(R (R Z2960 u123 123) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R u128 (R u96 Z1648 96) 128),Z3620,(R u128 (R u96 Z1648 96) 128),(R u128 (R u96 Z1648 96) 128)⟩⟩,⟨⟨Z626,Z2188,Z3963,Z626⟩,⟨Z1038,(R u34 (R u18 Z2557 18) 34),(R Z4115 u112 112),Z1038⟩,⟨(R (R Z1390 u95 95) u123 123),(R (R Z3198 u61 61) u64 64),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩,⟨Z1763,Z3739,Z1763,Z1763⟩⟩,⟨⟨Z724,Z2236,(R Z3999 u112 112),Z724⟩,⟨(R u82 Z1113 82),(R (R Z2646 u119 119) u123 123),(R Z4134 u112 112),(R u82 Z1113 82)⟩,⟨(R Z1470 u61 61),Z3337,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z1892,Z3806,Z1892,Z1892⟩⟩⟩,⟨⟨⟨Z346,(R u40 Z2019 40),Z3880,Z346⟩,⟨(R u18 (R u1 Z840 1) 18),Z2333,(R Z4048 u124 124),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1239,Z2768,(R Z4162 u120 120),Z1239⟩,⟨(R u96 Z1529 96),Z3553,(R u96 Z1529 96),(R u96 Z1529 96)⟩⟩,⟨⟨(R u67 Z556 67),(R u34 Z2125 34),(R Z3936 u120 120),(R u67 Z556 67)⟩,⟨Z961,(R u63 Z2402 63),(R Z4099 u124 124),Z961⟩,⟨Z1337,Z2966,Z1337,Z1337⟩,⟨(R u128 (R u96 Z1652 96) 128),Z3641,(R u128 (R u96 Z1652 96) 128),(R u128 (R u96 Z1652 96) 128)⟩⟩,⟨⟨Z632,(R Z2196 u59 59),Z3970,Z632⟩,⟨Z1053,(R u98 (R u82 Z2583 82) 98),Z4121,Z1053⟩,⟨Z1404,(R u63 Z3246 63),Z1404,Z1404⟩,⟨Z1780,Z3760,Z1780,Z1780⟩⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z2258,(R Z4015 u126 126),(R (R Z748 u7 7) u16 16)⟩,⟨(R (R Z1150 u7 7) u24 24),Z2665,(R Z4138 u112 112),(R (R Z1150 u7 7) u24 24)⟩,⟨Z1481,Z3456,Z1481,Z1481⟩,⟨Z1905,Z3829,Z1905,Z1905⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z125 65) 67),(R u98 Z1938 98),Z3839,(R u67 (R u65 Z125 65) 67)⟩,⟨Z755,(R Z2302 u61 61),(R Z4030 u120 120),Z755⟩,⟨Z1156,(R (R Z2724 u55 55) u61 61),(R Z4145 u120 120),Z1156⟩,⟨(R Z1498 u125 125),Z3465,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨Z519,Z2064,Z3885,Z519⟩,⟨(R u82 Z912 82),Z2362,(R Z4056 u112 112),(R u82 Z912 82)⟩,⟨Z1268,Z2922,Z1268,Z1268⟩,⟨(R u63 Z1568 63),Z3589,(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩,⟨⟨(R Z616 u68 68),(R u98 Z2154 98),Z3949,(R Z616 u68 68)⟩,⟨(R u82 Z1000 82),Z2512,Z4108,(R u82 Z1000 82)⟩,⟨(R Z1363 u59 59),Z2990,(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3703,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩,⟨⟨Z654,(R (R Z2222 u111 111) u123 123),Z3976,Z654⟩,⟨(R (R Z1074 u69 69) u81 81),(R (R Z2616 u55 55) u59 59),Z4127,(R (R Z1074 u69 69) u81 81)⟩,⟨(R u96 Z1426 96),Z3323,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u98 Z1827 98),Z3774,(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z129 65) 67),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3860,(R u67 (R u65 Z129 65) 67)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2325 u111 111) u125 125),Z4039,(R (R Z775 u95 95) u111 111)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R Z2750 u119 119) u125 125),(R Z4150 u124 124),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1507,Z3496,Z1507,Z1507⟩⟩,⟨⟨(R u67 Z543 67),Z2091,Z3923,(R u67 Z543 67)⟩,⟨Z924,(R u63 Z2390 63),(R Z4061 u120 120),Z924⟩,⟨(R (R Z1286 u73 73) u81 81),(R (R Z2938 u59 59) u61 61),(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R u63 Z1573 63),Z3595,(R u63 Z1573 63),(R u63 Z1573 63)⟩⟩,⟨⟨Z621,Z2171,(R Z3957 u120 120),Z621⟩,⟨Z1025,(R (R Z2538 u81 81) u97 97),(R Z4112 u124 124),Z1025⟩,⟨Z1369,(R (R Z3094 u59 59) u64 64),Z1369,Z1369⟩,⟨(R u98 Z1740 98),Z3722,(R u98 Z1740 98),(R u98 Z1740 98)⟩⟩,⟨⟨Z678,Z2230,Z3983,Z678⟩,⟨(R u82 Z1107 82),(R (R Z2642 u119 119) u123 123),(R Z4131 u124 124),(R u82 Z1107 82)⟩,⟨Z1455,Z3331,Z1455,Z1455⟩,⟨Z1866,Z3789,Z1866,Z1866⟩⟩⟩,⟨⟨⟨(R u67 Z343 67),(R (R Z2010 u111 111) u119 119),Z3873,(R u67 Z343 67)⟩,⟨(R u96 Z815 96),Z2330,Z4044,(R u96 Z815 96)⟩,⟨(R u96 Z1213 96),Z2761,(R Z4157 u126 126),(R u96 Z1213 96)⟩,⟨Z1520,Z3539,Z1520,Z1520⟩⟩,⟨⟨(R u67 Z547 67),(R (R Z2112 u73 73) u97 97),Z3930,(R u67 Z547 67)⟩,⟨(R u67 Z951 67),(R u63 Z2398 63),Z4083,(R u67 Z951 67)⟩,⟨(R u82 Z1319 82),(R (R Z2961 u123 123) u125 125),(R u82 Z1319 82),(R u82 Z1319 82)⟩,⟨(R u96 Z1649 96),Z3632,(R u96 Z1649 96),(R u96 Z1649 96)⟩⟩,⟨⟨Z628,(R Z2191 u59 59),Z3964,Z628⟩,⟨Z1039,(R u34 (R u18 Z2560 18) 34),Z4118,Z1039⟩,⟨(R (R Z1392 u95 95) u123 123),(R (R Z3199 u61 61) u64 64),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩,⟨(R (R Z1768 u3 3) u36 36),Z3756,(R (R Z1768 u3 3) u36 36),(R (R Z1768 u3 3) u36 36)⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z2239,Z4007,(R (R Z745 u7 7) u16 16)⟩,⟨(R u82 Z1115 82),Z2647,(R Z4135 u112 112),(R u82 Z1115 82)⟩,⟨(R Z1471 u61 61),Z3339,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z1900 u69 69) u97 97),Z3809,(R (R Z1900 u69 69) u97 97),(R (R Z1900 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z459,(R u40 (R u8 Z2020 8) 40),Z3881,Z459⟩,⟨(R u18 (R Z900 u2 2) 18),Z2339,(R Z4049 u126 126),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1248,Z2789,(R (R Z4163 u120 120) u124 124),Z1248⟩,⟨Z1534,Z3572,Z1534,Z1534⟩⟩,⟨⟨Z557,(R u34 Z2131 34),(R Z3938 u124 124),Z557⟩,⟨(R u67 Z962 67),(R (R Z2458 u16 16) u64 64),Z4103,(R u67 Z962 67)⟩,⟨Z1341,Z2969,Z1341,Z1341⟩,⟨(R u96 (R Z1653 u95 95) 96),Z3644,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩⟩,⟨⟨Z633,Z2198,Z3971,Z633⟩,⟨Z1058,(R u98 (R u82 Z2586 82) 98),(R Z4122 u124 124),Z1058⟩,⟨Z1410,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z1410,Z1410⟩,⟨Z1789,Z3762,Z1789,Z1789⟩⟩,⟨⟨(R (R Z749 u7 7) u16 16),(R (R Z2275 u112 112) u124 124),Z4018,(R (R Z749 u7 7) u16 16)⟩,⟨(R (R Z1151 u24 24) u55 55),(R (R Z2699 u120 120) u124 124),(R (R Z4139 u112 112) u124 124),(R (R Z1151 u24 24) u55 55)⟩,⟨Z1490,Z3460,Z1490,Z1490⟩,⟨(R u40 (R u34 Z1906 34) 40),Z3830,(R u40 (R u34 Z1906 34) 40),(R u40 (R u34 Z1906 34) 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z126 65) 67),(R u98 Z1948 98),Z3841,(R u67 (R u65 Z126 65) 67)⟩,⟨Z761,Z2307,(R Z4033 u126 126),Z761⟩,⟨Z1158,(R (R Z2726 u55 55) u61 61),(R Z4146 u120 120),Z1158⟩,⟨(R (R Z1499 u95 95) u125 125),Z3467,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨Z522,Z2074,Z3886,Z522⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2364,Z4057,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨Z1274,(R (R Z2933 u59 59) u61 61),Z1274,Z1274⟩,⟨(R u63 Z1569 63),Z3591,(R u63 Z1569 63),(R u63 Z1569 63)⟩⟩,⟨⟨Z618,(R u98 Z2157 98),Z3950,Z618⟩,⟨(R u82 Z1009 82),Z2513,Z4109,(R u82 Z1009 82)⟩,⟨(R Z1364 u59 59),(R (R Z3017 u124 124) u126 126),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨(R (R u34 (R Z1729 u2 2) 34) u36 36),Z3706,(R (R u34 (R Z1729 u2 2) 34) u36 36),(R (R u34 (R Z1729 u2 2) 34) u36 36)⟩⟩,⟨⟨Z660,Z2223,(R Z3977 u120 120),Z660⟩,⟨Z1076,(R (R Z2619 u55 55) u59 59),Z4128,Z1076⟩,⟨Z1428,Z3325,Z1428,Z1428⟩,⟨(R u98 Z1828 98),Z3784,(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u67 (R u65 Z130 65) 67),(R (R Z2006 u104 104) u111 111),Z3861,(R u67 (R u65 Z130 65) 67)⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2326 u111 111) u125 125),Z4040,(R (R Z776 u95 95) u111 111)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2752 u119 119) u125 125),(R Z4152 u126 126),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1508,Z3524,Z1508,Z1508⟩⟩,⟨⟨Z544,Z2093,Z3924,Z544⟩,⟨Z926,(R u63 Z2392 63),Z4062,Z926⟩,⟨(R u18 Z1297 18),Z2958,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R u96 Z1644 96),Z3596,(R u96 Z1644 96),(R u96 Z1644 96)⟩⟩,⟨⟨Z622,Z2177,(R Z3959 u124 124),Z622⟩,⟨Z1027,(R (R Z2539 u81 81) u97 97),(R Z4113 u126 126),Z1027⟩,⟨Z1370,(R (R Z3096 u59 59) u64 64),Z1370,Z1370⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3733,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩⟩,⟨⟨(R (R Z695 u6 6) u16 16),Z2233,Z3985,(R (R Z695 u6 6) u16 16)⟩,⟨(R u82 Z1108 82),(R Z2644 u123 123),(R Z4132 u126 126),(R u82 Z1108 82)⟩,⟨Z1464,Z3333,Z1464,Z1464⟩,⟨Z1874,Z3801,Z1874,Z1874⟩⟩⟩,⟨⟨⟨(R u67 Z344 67),(R u40 Z2013 40),Z3874,(R u67 Z344 67)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2331,Z4045,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1231 u72 72) u120 120),Z2762,(R Z4158 u120 120),(R (R Z1231 u72 72) u120 120)⟩,⟨(R u96 Z1527 96),Z3540,(R u96 Z1527 96),(R u96 Z1527 96)⟩⟩,⟨⟨Z548,(R (R Z2114 u73 73) u97 97),(R Z3931 u112 112),Z548⟩,⟨Z952,(R u63 Z2399 63),(R Z4085 u112 112),Z952⟩,⟨(R u82 Z1323 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1323 82),(R u82 Z1323 82)⟩,⟨(R u128 (R u96 Z1650 96) 128),Z3633,(R u128 (R u96 Z1650 96) 128),(R u128 (R u96 Z1650 96) 128)⟩⟩,⟨⟨Z630,(R Z2193 u59 59),Z3965,Z630⟩,⟨Z1044,(R u34 (R u18 Z2561 18) 34),Z4119,Z1044⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z3200 u61 61) u64 64),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩,⟨(R (R Z1769 u3 3) u36 36),Z3758,(R (R Z1769 u3 3) u36 36),(R (R Z1769 u3 3) u36 36)⟩⟩,⟨⟨(R (R Z746 u7 7) u16 16),Z2242,(R Z4009 u120 120),(R (R Z746 u7 7) u16 16)⟩,⟨(R u82 Z1120 82),Z2652,(R Z4136 u112 112),(R u82 Z1120 82)⟩,⟨(R Z1473 u61 61),Z3341,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z1901 u69 69) u97 97),Z3823,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z512,(R u40 (R u8 Z2021 8) 40),Z3882,Z512⟩,⟨(R u82 Z906 82),Z2341,Z4053,(R u82 Z906 82)⟩,⟨Z1256,(R (R Z2805 u120 120) u126 126),(R (R Z4164 u120 120) u126 126),Z1256⟩,⟨(R u96 Z1538 96),Z3574,(R u96 Z1538 96),(R u96 Z1538 96)⟩⟩,⟨⟨(R u67 Z558 67),(R u98 Z2145 98),(R Z3939 u126 126),(R u67 Z558 67)⟩,⟨(R u67 Z963 67),Z2488,Z4104,(R u67 Z963 67)⟩,⟨Z1342,Z2977,Z1342,Z1342⟩,⟨(R u34 (R u1 Z1663 1) 34),Z3651,(R u34 (R u1 Z1663 1) 34),(R u34 (R u1 Z1663 1) 34)⟩⟩,⟨⟨Z634,(R (R Z2217 u111 111) u123 123),(R Z3972 u112 112),Z634⟩,⟨Z1064,(R u98 (R u82 Z2587 82) 98),(R Z4123 u126 126),Z1064⟩,⟨Z1414,Z3317,Z1414,Z1414⟩,⟨(R u67 Z1790 67),Z3763,(R u67 Z1790 67),(R u67 Z1790 67)⟩⟩,⟨⟨(R Z750 u7 7),Z2294,Z4022,(R Z750 u7 7)⟩,⟨(R (R (R Z1153 u7 7) u24 24) u55 55),Z2700,(R (R Z4140 u112 112) u126 126),(R (R (R Z1153 u7 7) u24 24) u55 55)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3462,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,⟨(R u40 (R u34 Z1916 34) 40),Z3833,(R u40 (R u34 Z1916 34) 40),(R u40 (R u34 Z1916 34) 40)⟩⟩⟩⟩,⟨⟨⟨⟨(R u67 (R u65 Z127 65) 67),Z1958,Z3848,(R u67 (R u65 Z127 65) 67)⟩,⟨(R (R Z773 u95 95) u111 111),Z2320,Z4034,(R (R Z773 u95 95) u111 111)⟩,⟨Z1161,(R (R Z2747 u119 119) u125 125),Z4148,Z1161⟩,⟨Z1500,Z3488,Z1500,Z1500⟩⟩,⟨⟨Z524,Z2076,Z3918,Z524⟩,⟨Z917,(R u63 Z2385 63),Z4059,Z917⟩,⟨(R (R Z1282 u73 73) u81 81),(R (R Z2934 u59 59) u61 61),(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u63 Z1571 63),Z3593,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩,⟨⟨Z619,(R u98 Z2160 98),Z3951,Z619⟩,⟨(R u82 Z1011 82),Z2525,(R Z4110 u120 120),(R u82 Z1011 82)⟩,⟨(R Z1366 u59 59),(R (R Z3092 u59 59) u64 64),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨(R u98 Z1735 98),Z3716,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2224,(R Z3979 u124 124),(R (R Z665 u69 69) u73 73)⟩,⟨(R u18 Z1083 18),(R (R Z2620 u55 55) u59 59),(R Z4129 u120 120),(R u18 Z1083 18)⟩,⟨Z1447,Z3327,Z1447,Z1447⟩,⟨(R u98 Z1839 98),Z3786,(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R Z2008 u104 104) u111 111) u119 119),Z3866,(R u1 Z211 1)⟩,⟨(R u96 Z806 96),(R (R Z2328 u111 111) u125 125),(R Z4041 u112 112),(R u96 Z806 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2753,(R Z4154 u120 120),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1510,Z3536,Z1510,Z1510⟩⟩,⟨⟨Z545,Z2096,Z3928,Z545⟩,⟨Z935,(R u63 Z2394 63),(R Z4063 u124 124),Z935⟩,⟨(R u18 Z1306 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u128 (R u96 Z1645 96) 128),Z3613,(R u128 (R u96 Z1645 96) 128),(R u128 (R u96 Z1645 96) 128)⟩⟩,⟨⟨Z624,Z2183,(R Z3960 u126 126),Z624⟩,⟨Z1037,(R u34 (R u18 Z2551 18) 34),Z4114,Z1037⟩,⟨(R (R Z1389 u95 95) u123 123),Z3195,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩,⟨Z1746,Z3735,Z1746,Z1746⟩⟩,⟨⟨Z721,Z2235,Z3997,Z721⟩,⟨(R u82 Z1109 82),(R (R Z2645 u119 119) u123 123),(R Z4133 u112 112),(R u82 Z1109 82)⟩,⟨(R Z1469 u61 61),Z3335,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z1886,Z3803,Z1886,Z1886⟩⟩⟩,⟨⟨⟨(R u67 Z345 67),(R u40 Z2014 40),Z3875,(R u67 Z345 67)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2332,(R Z4046 u120 120),(R u18 (R u1 Z838 1) 18)⟩,⟨Z1235,Z2767,(R Z4161 u126 126),Z1235⟩,⟨(R u96 Z1528 96),Z3543,(R u96 Z1528 96),(R u96 Z1528 96)⟩⟩,⟨⟨(R u67 Z555 67),(R (R Z2115 u73 73) u97 97),Z3934,(R u67 Z555 67)⟩,⟨(R u67 Z960 67),(R u63 Z2401 63),(R Z4095 u120 120),(R u67 Z960 67)⟩,⟨(R u82 Z1329 82),Z2965,(R u82 Z1329 82),(R u82 Z1329 82)⟩,⟨(R u128 (R u96 Z1651 96) 128),Z3639,(R u128 (R u96 Z1651 96) 128),(R u128 (R u96 Z1651 96) 128)⟩⟩,⟨⟨Z631,(R Z2195 u59 59),Z3969,Z631⟩,⟨Z1051,(R u98 (R u82 Z2577 82) 98),(R Z4120 u120 120),Z1051⟩,⟨Z1394,(R (R Z3201 u61 61) u64 64),Z1394,Z1394⟩,⟨Z1777,Z3759,Z1777,Z1777⟩⟩,⟨⟨(R Z747 u16 16),Z2253,(R Z4013 u124 124),(R Z747 u16 16)⟩,⟨Z1129,Z2656,(R (R Z4137 u112 112) u120 120),Z1129⟩,⟨Z1478,Z3439,Z1478,Z1478⟩,⟨(R (R Z1903 u69 69) u97 97),Z3826,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩⟩⟩,⟨⟨⟨Z513,(R u40 Z2025 40),Z3883,Z513⟩,⟨(R u82 Z907 82),Z2343,Z4054,(R u82 Z907 82)⟩,⟨Z1262,(R (R (R Z2881 u24 24) u55 55) u64 64),(R (R Z4167 u124 124) u126 126),Z1262⟩,⟨(R u96 Z1540 96),Z3575,(R u96 Z1540 96),(R u96 Z1540 96)⟩⟩,⟨⟨Z565,(R u98 Z2148 98),Z3940,Z565⟩,⟨Z970,Z2499,(R Z4105 u112 112),Z970⟩,⟨Z1349,Z2978,Z1349,Z1349⟩,⟨(R u34 (R u1 Z1666 1) 34),Z3670,(R u34 (R u1 Z1666 1) 34),(R u34 (R u1 Z1666 1) 34)⟩⟩,⟨⟨Z647,(R (R Z2219 u111 111) u123 123),Z3974,Z647⟩,⟨(R (R Z1070 u69 69) u81 81),Z2594,(R Z4124 u112 112),(R (R Z1070 u69 69) u81 81)⟩,⟨(R u96 Z1421 96),Z3318,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨(R u67 Z1791 67),Z3764,(R u67 Z1791 67),(R u67 Z1791 67)⟩⟩,⟨⟨Z751,(R Z2299 u61 61),Z4023,Z751⟩,⟨(R (R (R Z1154 u7 7) u24 24) u55 55),(R (R Z2721 u55 55) u61 61),Z4142,(R (R (R Z1154 u7 7) u24 24) u55 55)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3463,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,⟨(R u98 Z1936 98),Z3835,(R u98 Z1936 98),(R u98 Z1936 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
