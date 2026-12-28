import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s1640157 : Store4 := (node (node (node (node (node (lf 1204359) (lf 132506990739632) (lf 1204359) (lf 1204359)) (node (lf 8486322021408760414342) (lf 3424599) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 136902151184565) (lf 16644423726) (lf 136902151184565) (lf 136902151184565)) (lf 14832804051)) (node (node (lf 43433863553039) (lf 9298276040563618513076) (lf 43433863553039) (lf 43433863553039)) (node (lf 15906250925) (lf 3416479) (lf 15906250925) (lf 15906250925)) (node (lf 106115557187741) (lf 14362869846) (lf 106115557187741) (lf 106115557187741)) (lf 1558296054712582170)) (node (node (lf 963870386017198226) (lf 136905641238713) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 132503030849705) (lf 16107372568) (lf 132503030849705) (lf 132503030849705)) (node (lf 1745097) (lf 16644784218) (lf 1745097) (lf 1745097)) (lf 1908965)) (node (node (lf 88521156264080) (lf 3522847) (lf 88521156264080) (lf 88521156264080)) (node (lf 8929043885775664726162) (lf 1966110) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 15906480331) (lf 15839543466))) (node (node (node (lf 89070240874630) (lf 1666395641519685682) (lf 89070240874630) (lf 89070240874630)) (node (lf 15637881001) (lf 3391835) (lf 15637881001) (lf 15637881001)) (node (lf 9150418326558640242840) (lf 117659958689846) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 14564368533)) (node (node (lf 97317584773263) (lf 2040023) (lf 97317584773263) (lf 97317584773263)) (node (lf 1360113478899417126) (lf 9664315408) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 139100906021021) (lf 1966272) (lf 139100906021021) (lf 139100906021021)) (lf 120960977551514)) (node (node (lf 50031738724379) (lf 139104597410012) (lf 50031738724379) (lf 50031738724379)) (node (lf 106114751766673) (lf 10469621788) (lf 106114751766673) (lf 106114751766673)) (node (lf 1876181) (lf 2064613) (lf 1876181) (lf 1876181)) (lf 1612345848116068390)) (node (node (lf 1859747) (lf 3506479) (lf 1859747) (lf 1859747)) (node (lf 12685090997) (lf 11678277678) (lf 12685090997) (lf 12685090997)) (lf 1504246261309063238) (lf 16980517101))) (node (node (node (lf 11476787339) (lf 16309313715) (lf 11476787339) (lf 11476787339)) (node (lf 12550791339) (lf 3457383) (lf 12550791339) (lf 12550791339)) (node (lf 1414163272302936090) (lf 16644489270) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 1540279456911474710)) (node (node (lf 12013756563) (lf 1990839) (lf 12013756563) (lf 12013756563)) (node (lf 96218744414351) (lf 16912613392) (lf 96218744414351) (lf 96218744414351)) (node (lf 139101174472861) (lf 1966158) (lf 139101174472861) (lf 139101174472861)) (lf 139103053766861)) (node (node (lf 121506840682651) (lf 3449251) (lf 121506840682651) (lf 121506840682651)) (node (lf 132504104607889) (lf 1335326) (lf 132504104607889) (lf 132504104607889)) (node (lf 14564335817) (lf 16242311282) (lf 14564335817) (lf 14564335817)) (lf 132506789404873)) (node (node (lf 1482925) (lf 3473719) (lf 1482925) (lf 1482925)) (node (lf 1499191) (lf 14362632278) (lf 1499191) (lf 1499191)) (lf 1712209) (lf 16980484269))) (node (node (node (lf 918820095555379338) (lf 139104664576181) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11879686315) (lf 3473779) (lf 11879686315) (lf 11879686315)) (node (lf 103366643761306) (lf 16107651130) (lf 103366643761306) (lf 103366643761306)) (lf 5973401625)) (node (node (lf 30238650343447) (lf 16712114393) (lf 30238650343447) (lf 30238650343447)) (node (lf 1450033) (lf 10201186328) (lf 1450033) (lf 1450033)) (node (lf 106115490054304) (lf 16107880534) (lf 106115490054304) (lf 106115490054304)) (lf 995415378645057692)) (node (node (lf 157232243326990) (lf 3408159) (lf 157232243326990) (lf 157232243326990)) (node (lf 102816619602099) (lf 639006) (lf 102816619602099) (lf 102816619602099)) (node (lf 14698520779) (lf 16913416306) (lf 14698520779) (lf 14698520779)) (lf 9150634525732254580904)) (node (node (lf 1368103) (lf 3522875) (lf 1368103) (lf 1368103)) (node (lf 1515577) (lf 2064547) (lf 1515577) (lf 1515577)) (lf 114912656949392) (lf 132507057856721)))) (node (node (node (node (lf 1335431) (lf 132506990543024) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 3473751) (lf 15637749927) (lf 15637749927)) (node (lf 106115288604825) (lf 16912859182) (lf 106115288604825) (lf 106115288604825)) (lf 16443416787)) (node (node (lf 43433863667727) (lf 9150688575524852891828) (lf 43433863667727) (lf 43433863667727)) (node (lf 15906349229) (lf 83572547584016) (lf 15906349229) (lf 15906349229)) (node (lf 139101174472891) (lf 14631305306) (lf 139101174472891) (lf 139101174472891)) (lf 121510733373595)) (node (node (lf 963870386017198214) (lf 1121530463204868280) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 106114751783057) (lf 16644243480) (lf 106114751783057) (lf 106114751783057)) (node (lf 1876169) (lf 15436914790) (lf 1876169) (lf 1876169)) (lf 1941733)) (node (node (lf 1368227) (lf 3408175) (lf 1368227) (lf 1368227)) (node (lf 12416622771) (lf 16241279006) (lf 12416622771) (lf 12416622771)) (lf 14832771277) (lf 15839346858))) (node (node (node (lf 11208351879) (lf 16443662563) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 3490139) (lf 1400875) (lf 1400875)) (node (lf 1531963) (lf 15369420854) (lf 1531963) (lf 1531963)) (lf 16443482325)) (node (node (lf 114909770817679) (lf 2039991) (lf 114909770817679) (lf 114909770817679)) (node (lf 1360113478899417102) (lf 15369109520) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 106115557138589) (lf 16241918066) (lf 106115557138589) (lf 106115557138589)) (lf 120410617757850)) (node (node (lf 50031738740763) (lf 139104597409980) (lf 50031738740763) (lf 50031738740763)) (node (lf 132504104607917) (lf 119857237147676) (lf 132504104607917) (lf 132504104607917)) (node (lf 125358554317000) (lf 16108011622) (lf 125358554317000) (lf 125358554317000)) (lf 15638257891)) (node (node (lf 1417385) (lf 3522863) (lf 1417385) (lf 1417385)) (node (lf 16443187381) (lf 12215148598) (lf 16443187381) (lf 16443187381)) (lf 1504246261309063182) (lf 16175177933))) (node (node (node (lf 13624270987) (lf 2007157) (lf 13624270987) (lf 13624270987)) (node (lf 11745452171) (lf 3506535) (lf 11745452171) (lf 11745452171)) (node (lf 102816351084699) (lf 16912924726) (lf 102816351084699) (lf 102816351084699)) (lf 1540279456911376406)) (node (node (lf 14161240211) (lf 1892567) (lf 14161240211) (lf 14161240211)) (node (lf 96768768688294) (lf 10200793112) (lf 96768768688294) (lf 96768768688294)) (node (lf 106115557171377) (lf 2031694) (lf 106115557171377) (lf 106115557171377)) (lf 139103053766813)) (node (node (lf 121506840682637) (lf 3482023) (lf 121506840682637) (lf 121506840682637)) (node (lf 8855234388183685070992) (lf 12214255646) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15638077641) (lf 2031856) (lf 15638077641) (lf 15638077641)) (lf 132506789404841)) (node (node (lf 1876141) (lf 3506487) (lf 1876141) (lf 1876141)) (node (lf 1396146674501828630) (lf 15436374118) (lf 1396146674501828630) (lf 1396146674501828630)) (lf 5436465169) (lf 139104396091597))) (node (node (node (lf 1171471) (lf 139104933028053) (lf 1171471) (lf 1171471)) (node (lf 12684992683) (lf 3506547) (lf 12684992683) (lf 12684992683)) (node (lf 1548349) (lf 16644522042) (lf 1548349) (lf 1548349)) (lf 136903762026649)) (node (node (lf 47830836387863) (lf 16712016089) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 117657945423896) (lf 106114751783085) (lf 106114751783085)) (node (lf 106115489988768) (lf 16644751446) (lf 106115489988768) (lf 106115489988768)) (lf 1859683)) (node (node (lf 106113677893785) (lf 3440927) (lf 106113677893785) (lf 106113677893785)) (node (lf 102816485367955) (lf 14362001438) (lf 102816485367955) (lf 102816485367955)) (node (lf 119860459298954) (lf 2064632) (lf 119860459298954) (lf 119860459298954)) (lf 15906660523)) (node (node (lf 56628540203047) (lf 3408207) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115288719541) (lf 12886327342) (lf 106115288719541) (lf 106115288719541)) (lf 1728595) (lf 132507057856689)))) (node (node (node (node (lf 1335435) (lf 132506722107568) (lf 1335435) (lf 1335435)) (node (lf 12416589993) (lf 3490135) (lf 12416589993) (lf 12416589993)) (node (lf 136902151184553) (lf 12886392886) (lf 136902151184553) (lf 136902151184553)) (lf 14832836821)) (node (node (lf 79174434898054) (lf 2040051) (lf 79174434898054) (lf 79174434898054)) (node (lf 8707709976289488486540) (lf 9663922192) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 139100906021045) (lf 1876160) (lf 139100906021045) (lf 139100906021045)) (lf 120960977617098)) (node (node (lf 1269787) (lf 139104664527037) (lf 1269787) (lf 1269787)) (node (lf 132504104607919) (lf 16912678936) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745101) (lf 1966309) (lf 1745101) (lf 1745101)) (lf 2007269)) (node (node (lf 1400995) (lf 3440943) (lf 1400995) (lf 1400995)) (node (lf 12685058227) (lf 2031646) (lf 12685058227) (lf 12685058227)) (lf 15906513101) (lf 129757540335786))) (node (node (node (lf 7305658333200028598407) (lf 134706483716275) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745468587) (lf 3539291) (lf 11745468587) (lf 11745468587)) (node (lf 1414163272303001642) (lf 126456051843126) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 14832803989)) (node (node (lf 97317584773257) (lf 1990887) (lf 97317584773257) (lf 97317584773257)) (node (lf 1360113478899384334) (lf 16107307024) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 139101174472885) (lf 2031808) (lf 139101174472885) (lf 139101174472885)) (lf 1810525)) (node (node (lf 120409073885339) (lf 139104597278908) (lf 120409073885339) (lf 120409073885339)) (node (lf 106114751733905) (lf 16107405340) (lf 106114751733905) (lf 106114751733905)) (node (lf 56630687948871) (lf 16644882534) (lf 56630687948871) (lf 56630687948871)) (lf 1908841)) (node (node (lf 1482921) (lf 3408183) (lf 1482921) (lf 1482921)) (node (lf 16443220149) (lf 1573027) (lf 16443220149) (lf 16443220149)) (lf 1504246261309030414) (lf 16175177901))) (node (node (node (lf 13624369291) (lf 139104933028083) (lf 13624369291) (lf 13624369291)) (node (lf 12550758539) (lf 3539303) (lf 12550758539) (lf 12550758539)) (node (lf 103366643826858) (lf 12482887738) (lf 103366643826858) (lf 103366643826858)) (lf 1540278906820018198)) (node (node (lf 14161436819) (lf 1892535) (lf 14161436819) (lf 14161436819)) (node (lf 96768768688270) (lf 10939990040) (lf 96768768688270) (lf 96768768688270)) (node (lf 106115557105825) (lf 2064462) (lf 106115557105825) (lf 106115557105825)) (lf 139103053717661)) (node (node (lf 157232243359766) (lf 3514795) (lf 157232243359766) (lf 157232243359766)) (node (lf 1466419) (lf 12482723870) (lf 1466419) (lf 1466419)) (node (lf 15638143177) (lf 2064624) (lf 15638143177) (lf 15638143177)) (lf 136905372803273)) (node (node (lf 1876149) (lf 3391803) (lf 1876149) (lf 1876149)) (node (lf 1396146674501730326) (lf 1966243) (lf 1396146674501730326) (lf 1396146674501730326)) (lf 132505178579089) (lf 139104396091565))) (node (node (node (lf 25840603766799) (lf 139104933028021) (lf 25840603766799) (lf 25840603766799)) (node (lf 15906218155) (lf 3539315) (lf 15906218155) (lf 15906218155)) (node (lf 106115557187765) (lf 16912957498) (lf 106115557187765) (lf 106115557187765)) (lf 136903761928345)) (node (node (lf 47832447000599) (lf 16712016057) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 119856968712216) (lf 132503030849709) (lf 132503030849709)) (node (lf 106115221553312) (lf 16913186902) (lf 106115221553312) (lf 106115221553312)) (lf 1089997568963535010)) (node (node (lf 106113677893777) (lf 3473695) (lf 106113677893777) (lf 106113677893777)) (node (lf 133603213615283) (lf 14630469662) (lf 133603213615283) (lf 133603213615283)) (lf 14027432139) (lf 15906463915)) (node (node (lf 100617059377319) (lf 3457359) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115288719529) (lf 15369355310) (lf 106115288719529) (lf 106115288719529)) (lf 63228026216531) (lf 132507057660081)))) (node (node (node (node (lf 1335443) (lf 1666395641519816754) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 3539287) (lf 15637815465) (lf 15637815465)) (node (lf 136902151184537) (lf 12214452278) (lf 136902151184537) (lf 136902151184537)) (lf 16443449557)) (node (node (lf 88520417992845) (lf 2040039) (lf 88520417992845) (lf 88520417992845)) (node (lf 1433647) (lf 12886081552) (lf 1433647) (lf 1433647)) (node (lf 139100906021037) (lf 15436611686) (lf 139100906021037) (lf 139100906021037)) (lf 120960977617050)) (node (node (lf 32437673631771) (lf 139104127525053) (lf 32437673631771) (lf 32437673631771)) (node (lf 132503030849681) (lf 10469228572) (lf 132503030849681) (lf 132503030849681)) (node (lf 1876173) (lf 2031845) (lf 1876173) (lf 1876173)) (lf 1612345848116297766)) (node (node (lf 1466531) (lf 3457327) (lf 1466531) (lf 1466531)) (node (lf 16443154611) (lf 2064414) (lf 16443154611) (lf 16443154611)) (lf 15906611405) (lf 15168258218))) (node (node (node (lf 10403045515) (lf 134706483585203) (lf 10403045515) (lf 10403045515)) (node (lf 12550774955) (lf 3514795) (lf 12550774955) (lf 12550774955)) (node (lf 1414163272303001626) (lf 16107618358) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 1761367)) (node (node (lf 10403094675) (lf 1990871) (lf 10403094675) (lf 10403094675)) (node (lf 1360112928808026126) (lf 16644177936) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 139101174472877) (lf 2064576) (lf 139101174472877) (lf 139101174472877)) (lf 139103053766869)) (node (node (lf 981870491076804746) (lf 139104060407996) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 132504104607913) (lf 16644276252) (lf 132504104607913) (lf 132504104607913)) (node (lf 126458200129735) (lf 16913317990) (lf 126458200129735) (lf 126458200129735)) (lf 136905372803303)) (node (node (lf 1876137) (lf 3424567) (lf 1876137) (lf 1876137)) (node (lf 9002857885867424759956) (lf 1335374) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1504245711217672206) (lf 16980484301))) (node (node (node (lf 13624500363) (lf 139104664576213) (lf 13624500363) (lf 13624500363)) (node (lf 6862972516324592599178) (lf 3482023) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 103366643826842) (lf 15369453626) (lf 103366643826842) (lf 103366643826842)) (lf 1777753)) (node (node (lf 954848893111279762) (lf 16712114409) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 96768768655502) (lf 100065759117336) (lf 96768768655502) (lf 96768768655502)) (node (lf 106115490054320) (lf 15369683030) (lf 106115490054320) (lf 106115490054320)) (lf 139103053652125)) (node (node (lf 157232243359758) (lf 3547567) (lf 157232243359758) (lf 157232243359758)) (node (lf 63225878470707) (lf 1572894) (lf 63225878470707) (lf 63225878470707)) (node (lf 1663051) (lf 16644980850) (lf 1663051) (lf 1663051)) (lf 136905372803241)) (node (node (lf 1026919682631073954) (lf 3506491) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1396146124410372118) (lf 2031779) (lf 1396146124410372118) (lf 1396146124410372118)) (lf 132505178546321) (lf 9298240007367613317292))) (node (node (node (lf 43432789811215) (lf 139104664330421) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685025453) (lf 3449251) (lf 12685025453) (lf 12685025453)) (node (lf 106115557187757) (lf 1572942) (lf 106115557187757) (lf 106115557187757)) (lf 1558296054712647706)) (node (node (lf 47832447049751) (lf 136905641238745) (lf 47832447049751) (lf 47832447049751)) (node (lf 106114751783081) (lf 126454038577176) (lf 106114751783081) (lf 106114751783081)) (node (lf 1679561) (lf 16107913306) (lf 1679561) (lf 1679561)) (lf 1876195)) (node (node (lf 106113677861009) (lf 3490079) (lf 106113677861009) (lf 106113677861009)) (node (lf 133603213631667) (lf 1875998) (lf 133603213631667) (lf 133603213631667)) (lf 14832738507) (lf 15839543498)) (node (node (lf 8486322024707362447522) (lf 3490127) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115288703129) (lf 16107552814) (lf 106115288703129) (lf 106115288703129)) (lf 1089988771796639890) (lf 132506990739664)))))
set_option maxRecDepth 65536 in
private def p1640157 : Prog := (q (q (q (q (q (q (q (q (w 0x9921aec1510295 0x94c1484265853e 0x98612b826084a7 0x972148c07b0151) (w 0x15a133c267052e 0x4c0f1435f8096 0x99c02b4361816a 0xd9601c805886c7)) (q (w 0xd9e04d809d0495 0x77a1b4c1e903fd 0x3fc03b436b83d2 0x9f614b827c86db) (w 0x9fa14bc0cf0279 0x9ba134c269051e 0xa8413a425184a2 0x221b7c25904ff))) (q (q (w 0x40c1b642ed85da 0x70c0e2824886db 0xa0614f828086e3 0xdce0c9829f84b6) (w 0x221bac25104b5 0x95c13542eb85d6 0x4bc05d813a84d7 0xde60d8814a86ef)) (q (w 0xdb212ac25504bd 0x47c091834905f2 0xcdc178807684bf 0x194033811485e3) (w 0x70c0e2824a866f 0xcde19b836d06f7 0xbe61a482f900ed 0x3fe07f8103066e)))) (q (q (q (w 0x47c09b80990229 0xd2609181168207 0xa22136c27f04d9 0x9f412e42898542) (w 0x996132826e86db 0x9be09780cb0275 0x221b9c37300b1 0xbbc00442e985d2)) (q (w 0x2b4133805885df 0x8040a981d886fb 0x2fc05b437f8406 0x1c4084407d80fa) (w 0x994057438180d6 0x43413680f68707 0x18c03f426d81ae 0x95e12b827880ff))) (q (q (w 0x9e603481bf0379 0x804101815302f1 0x4400981e6870b 0xe1e0f481e08023) (w 0x6f21c4c1e90491 0x6f21c5c227044a 0xde20dec231046a 0x35c0874379835e)) (q (w 0xe3e07e8136871b 0x93a0e8c1d103fd 0x21c0ec43918316 0x2a20ecc1ff0406) (w 0xa8413d40a984ca 0xad4004426584ea 0x4e4042810884eb 0x47c08c427b8276))))) (q (q (q (q (w 0x61e0c382488543 0x152054c0a901ed 0xdbc08842b58076 0xad602382b506df) (w 0x4e21c9c0cf0401 0x734102439580b6 0x39c0768114872f 0xe6e02380548733)) (q (w 0x3ca0f7c1ef03bd 0xa7c02c437586ea 0xa121cfc191073b 0xfc02a4285851e) (w 0x22c0ab81e28743 0xa2e147828a8747 0x7840ef801702b5 0xe9608d8136851f))) (q (q (w 0x88a1d3c1cf03fd 0x19c0704223838a 0x25e032809681c3 0x882040c0630101) (w 0x70c0fb4221838a 0xe2e034838a83ef 0x3fa0dec0690379 0x18c00440ff84be)) (q (w 0x1a6034800880c7 0x22032c0650011 0xb44004406780ce 0xb46179800884bf) (w 0x22179c2f50011 0xc03b400985ee 0x1600280768007 0xcda003c00700ed)))) (q (q (q (w 0xc03340778246 0x59c1014067800a 0x1c00182e885eb 0x48c12742e9800a) (w 0xcde07c83a485ef 0xbf4080810505d1 0x60e0c1824c874b 0x18a04ec09d03ed)) (q (w 0x7a414741f78016 0xeae10d82488753 0x5ee0bd81570349 0x93a1d6c1ed0401) (w 0x3b411143af81da 0xba21d8c249049e 0x6dc0a542e985fa 0x6140c341b5836a))) (q (q (w 0x80c0a98200830f 0x7ac0ac81de836f 0xed60d181168767 0x45a1dbc1230231) (w 0xda2107c24d041e 0x5fa0aac15102aa 0x272019c1a90066 0x2760ef81e702ce)) (q (w 0x52a0b3c1d506d1 0xd720cdc19d0336 0x6920cec18502c6 0x5640f740338066) (w 0x7c4093824e834b 0x874092824c83df 0x46401880e086bb 0x87417440e1822a)))))) (q (q (q (q (q (w 0xeee01c80548773 0x52a1dec1f50495 0x7c412543bf8436 0xde41d5814a8783) (w 0x4bc09682e88757 0xf160a081b88787 0x4e21e3c03f00b1 0x61c0a543c980ba)) (q (w 0xe4a0aac1e902aa 0x7cc1d8418783a6 0x5f40c843b1828a 0xec0be839e8323) (w 0xf2e1e18138873f 0x75c11f83c30495 0xc0417d836903d2 0xefa1e6c30305fe))) (q (q (w 0xf0c127824d03e6 0xefe17e81d503ae 0xe94174821d0485 0x7fc10281f5019e) (w 0x92c06583b8879f 0x4da1dcc3c30406 0xee40fa81fb074a 0xf341e781d70786)) (q (w 0xc0c17f830105f6 0x93c1c983c28773 0xbf40ce83bf03d2 0xc0c17f830105f6) (w 0x62c0a543cd8772 0xefc1e181630496 0xbf40a981f903ae 0xba410e824a82a7)))) (q (q (q (w 0x8041c980cb0786 0x90c122813685fb 0xbf40fe81f5074a 0xbec1dc83cd02a6) (w 0x54e18182ff0602 0x5fa10cc2190495 0x1240cf4035806a 0x1c00282ea85f7)) (q (w 0x93217ec0030616 0xec1b940e581ca 0xc0606e811485ff 0x20217ec30b05f9) (w 0xc408a43038106 0xde40d340318232 0x1ac05e837e8617 0xdfe0ae817886e7))) (q (q (w 0x5fa104c0d70411 0x60c185417f8302 0xe5a0a0c141035e 0x5840f3418182e2) (w 0x8c152416183c2 0x7415441838042 0x5b20c1c18305b2 0xfc1be42a5829a)) (q (w 0xb6402382c88553 0x7b40f042c9862a 0x19403180b283db 0x12031c0050006) (w 0xb7c00142d985be 0xc2c16c825e8617 0x2cc00781f685b3 0x18a007c031016a))))) (q (q (q (q (w 0x3c08c4063800e 0xb7c00382d8801f 0x92c0c5822283ef 0xbb2185c24f05b3) (w 0xc940018005000e 0xc56074811485db 0x49c0f882d903dd 0x49e09380e083df)) (q (w 0xdca111c3910445 0x38c18a42d983ea 0x8861118220862b 0x8020b9c1730661) (w 0x854125422383d2 0xdce0488314864b 0x4f21c8c09103cd 0xdcc09c4397820a))) (q (q (w 0x2f40fb4373823a 0xde40dc40bd8182 0xe960c581b502c6 0xe221dcc123026d) (w 0x93a1d7c1e9075e 0x8021d2c24b074a 0x49412541cf839e 0xda21dfc1e9043a)) (q (w 0xb5a1e1c2df033a 0xf360eb8223019e 0xee21e7c1d70445 0xf340fb43d1820a) (w 0x25a1dfc3bf079b 0x77c1118017017a 0xb7c1c581e903c2 0x2f61df81d700da)))) (q (q (q (w 0x3a41e9c1e90495 0xf4a074c21d0486 0xa3412b810f0236 0xb1c0be804905f6) (w 0x6b41bc81b505ba 0x35c1c482e305be 0x89416982db05c6 0x3a40ea822b0452)) (q (w 0xb5405e81f7043a 0x8fc1c440bd877e 0x92c09682d681d3 0x3a40c2814b03e6) (w 0x75c0ea823f03ee 0x2f2074c0bd05be 0xe2205ec0e90786 0x2f605e83cd043a))) (q (q (w 0xf4a074c1770295 0x1340d3410f824a 0x69e13480ac830b 0x66619d81990585) (w 0x2da049c09306c1 0xe2a0dac0870106 0x6fc0de41f3837e 0x19e0038066837b)) (q (w 0x7ba0fbc07305b1 0x5240a041ef80e2 0x10400080428283 0x10607d81368003) (w 0x2da021c14d0391 0x8020a4c01b00f2 0x25a0e4c1c10386 0x5e0f081df002e))))))) (q (q (q (q (q (q (w 0x22146c1330495 0xd1c0018005000e 0x3e048800e8013 0xe3a075c0eb021d) (w 0x8841de410f819e 0x1c03441f583ea 0x1a60df8003000a 0x4da06cc0d900cd)) (q (w 0x13a110c105017e 0x560188119002a 0x23c0f780df0229 0x68c00a4031823e) (w 0x460088024802b 0xeb2012c0d701e5 0x49408b404f8196 0x1c001806481bf))) (q (q (w 0x49606783ce81e7 0xb2a0f7c3a50405 0x15c1af82c7808e 0x196032838680af) (w 0x1a400380050006 0x4941e981c5043a 0x192165c1370196 0x4b4097806580d2)) (q (w 0x2f400e82a885ab 0x7fc06881788553 0x51c0e081c30392 0x4b400181438286) (w 0x120a3c2cb025e 0x4bc09682d50286 0xaa20a1c1470596 0x31415583cb00f6)))) (q (q (q (w 0xd0c05c80d1026a 0xbf40a180070392 0x8a4115822705e2 0x494165812d025e) (w 0x4d602582c6824b 0x1920a1c1230229 0x1960928101020a 0x1a40858097070d)) (q (w 0x29c0928101020a 0x42e091824a812f 0xc0e28097062e 0x494082810100ca) (w 0xa34111406583d2 0x19400281c50382 0x494080810503d2 0x704099822280cb))) (q (q (w 0x4040828065000e 0x1c0e2824b024a 0x41408081e900ca 0x7240314065824a) (w 0x40403282e9018a 0x88a032c125020a 0xe415d40978482 0x25c1254133807e)) (q (w 0x19409780cb024a 0xec184406583d2 0x4e201dc133056e 0x9a40b54097825a) (w 0x1ec1a641258156 0xfc07a41338622 0x51e02383ba81eb 0x88a0e0c17d0411))))) (q (q (q (q (w 0x7a40db41d383a6 0x9060db83788413 0x932134c00b0605 0x224111424d842a) (w 0x57401583848113 0x6de0db81ee851b 0xcf419d80650671 0x40409c41ef8642)) (q (w 0x80e0f482028553 0x2aa155c03b05b5 0x5d407442bb84ce 0x226060808881d3) (w 0x30602c8267015d 0x99e01f83750741 0x28e051809f039d 0xaca0b9c1730559))) (q (q (w 0x63e0c7803b007a 0xab2079c00501e5 0x69c15241cf83d2 0x22c05741a780f6) (w 0xb1e0738066815f 0x7240dbc1e9036d 0xb2e1c180f68393 0xbca021c07b0085)) (q (w 0xe0028003000e 0x1608a80d501ed 0x7d2003c09901e5 0x4b403441f5825e) (w 0x1c40694069825e 0x32c09b42d580da 0x61e0f4818685b3 0xd2a001c3450005)))) (q (q (q (w 0x3cc0a142db829a 0x3f607e829685bb 0xbfa14bc1310791 0x741cf42df829a) (w 0x7d603881f485c7 0x9e4174c1e9002d 0xb7a0fac23503ea 0x1940fa42df8046)) (q (w 0x45c0a0803483eb 0xd602681b3030a 0x16402a80230591 0x506066806080ab) (w 0xf02164c12f05b1 0x28406942d9825e 0xae601182b881a7 0x2aa0fac23103e9))) (q (q (w 0x47409b42f186c6 0x56404e803285e7 0x3c40c74033828a 0xd60948034813b) (w 0xca00ac0150231 0x19c16e40338766 0x25e07d809680cf 0x77a020c12d0081)) (q (w 0x1f40f48203051a 0x3c60af815a80fb 0x3ee1c3809b05d1 0x392094c2470481) (w 0x27415540e581ce 0x3ce06580f2813b 0x90a0a2c22501c1 0x12c0cf415981f2)))))) (q (q (q (q (q (w 0x56e06783968097 0xf120c7c16305e9 0x32c004413f827e 0x1ec187419f819e) (w 0x33c07942418696 0x7a41d281d881e7 0x1941ac41d986f6 0x274169428d86a2)) (q (w 0xa7c0ca409d8076 0x2060058080853f 0xaae082810100c5 0x9a605982690169) (w 0x5b216ec01f00b1 0xaec02c416d86da 0xe9a174c01d0577 0xa341ab42f583d2))) (q (q (w 0x5dc0ba83aa851b 0x35c023826685f7 0x2f605e82e485fb 0xa140b4817b0329) (w 0x9c6138827304fa 0x5b600f816d05b9 0x1d4037807305d9 0xa1618a80e080e7)) (q (w 0xcb4197823b06d1 0x8e4124423b8652 0xcbc039819d03fa 0x7f611d832d0652) (w 0xca4197817502a9 0x88a0aac0730476 0x5e40b28249047e 0xcb419781fd02aa)))) (q (q (q (w 0x544039819d0652 0xfc0b641558476 0x5b60f981de82cb 0xcbc0b181f30751) (w 0xcbc1018329065a 0xcba0b1c329018e 0xe220bac3290406 0x58c0ba80e90436)) (q (w 0x7c0a982a7018e 0xcbc03982d70046 0xc820b1c32d0652 0x56407a41758452) (w 0x3a413881f90436 0x80c01f817105f6 0xc9c1908079029a 0x89c11480b7060a))) (q (q (w 0x31c039801b0456 0x8c0a9801f054e 0x554196816305ae 0x8120aac329065e) (w 0x6bc1bc80e903aa 0x54c15380c702aa 0x1cc16b8023003e 0xcb4194832f02c6)) (q (w 0x6bc0b3814a803f 0xcb419480730362 0x5340b240c7865e 0x8a418283270642) (w 0xb5c196822b044e 0x31c0b88177054e 0x6c40d780730296 0xcb2039c32f0652))))) (q (q (q (q (w 0x89c19340c78456 0xf1c12e827d054a 0xcb40b880c7060a 0x5ba0aac2d7003e) (w 0xa0413e819502f6 0xf1c01f825b04ba 0x564063830482b3 0x55417a8327029a)) (q (w 0x1cc00f832d0652 0xcb40ba82d7065e 0x5f40a6829e80e7 0xc1419083c7007e) (w 0x894195822b0452 0x1cc19182d7003e 0xc7c1968227064e 0x1ce0f483a4803f))) (q (q (w 0x31e0ef815d051d 0x20605a80810165 0x26405083250509 0x5660f981e082ab) (w 0x7b20aec21f0215 0x214003409b8136 0x50a003c13b0272 0x82c108810b03b6)) (q (w 0x80c0438368810b 0x4960458124810f 0xdf207fc0ff0729 0x19419a4163803a) (w 0x14400a41678666 0x48c0a183b701ca 0x9bc04b800881cb 0x49a04bc06501fa)))) (q (q (q (w 0xa3400f40fd80e2 0x50e0b3801e824f 0x3fa04bc097003d 0x8ac0a240ff8242) (w 0xce0d280328243 0x18a04fc09f02a9 0x7dc0de804100fa 0xd6c04b8235018a)) (q (w 0x1f6132810c8083 0xd1c02081f506b5 0x1440d1813e8083 0xebc0f481d903be) (w 0x36411880df04f2 0x48c08780310012 0xd6c11a80970082 0x19a018c353068e))) (q (q (w 0xc2020c12306f6 0xdbc02b40318456 0xe40604057826a 0x97c13a807b0046) (w 0xe617582d105de 0x19e0d4817f0355 0xd2a04bc2db0661 0x61206cc331034e)) (q (w 0x4c07840df841e 0x9419b838c8027 0x96c128825904fe 0x46406e8006804b) (w 0x47418040dd822e 0x1ce039836881e3 0x43e156801d05c1 0xd9208cc22903dd)))))))) (q (q (q (q (q (q (q (w 0xaa400341358046 0x3840728372828b 0x55601880910722 0xb02007c123001d) (w 0x59e16282c300ca 0x2ec020809101e1 0x552007c00f017e 0x89c1a940f18246)) (q (w 0x31400780f104f2 0x4dc048828481e3 0x3c091803101e2 0xc3c12082ca801f) (w 0x3f2078c153021e 0x4da047c031011e 0x26410a80fd8702 0x556091803106ce))) (q (q (w 0x4e409d809f04f5 0x27e03881230062 0xbdc12680d301f9 0x3f603581230062) (w 0x354188826705c9 0x3e40838045022a 0x7bc09c80dd000e 0x23c038812306f6)) (q (w 0x8b409940dd8062 0x16412d825101ea 0xb94157803f003a 0x7bc07c81070622) (w 0x3c0188153011e 0x79207ac0dd00be 0xbdc1258015041a 0x40c1dc80990142)))) (q (q (q (w 0x48c06e805b01ea 0x1440304015811e 0xee416480c901fa 0x554150809f001e) (w 0xb6202dc08f002a 0x5402d8109042a 0xc4038806b011e 0xd2406a80f0802b)) (q (w 0x89c018806100a2 0x22c007809d00ca 0x5402083d1019a 0x89401880e1000e) (w 0x1e10e812306f6 0x22c066822701e1 0x89402080e107a2 0x54018809d001e))) (q (q (w 0x16e06a80650246 0x4fc0a7800d0071 0x77404a811300ce 0x79a000c0010116) (w 0x89c03f800101ca 0x34c02e8029005a 0x38c06d83b90272 0x7cc112805b00da)) (q (w 0x42c007803102a6 0x60328123000e 0x360c6802f006d 0xf42014c10101dd) (w 0x3401480410282 0x45c08a814500a2 0x48c1bd80070002 0xba41704001802a))))) (q (q (q (q (w 0xd74070808b055a 0x19401881530246 0x894018800f013a 0x1041e880cd0172) (w 0x600a800106ba 0x38414282d50771 0x12003c1230062 0x30412d808b04a2)) (q (w 0xd4a002c07b00b2 0xc404e400d8002 0xbe0008332805b 0xa1c13081350179) (w 0xbc1a6814d0326 0x6640068153002a 0xb400781ef0002 0xacc15c8004805f))) (q (q (w 0x54c091802f057e 0xc1a016c02d001e 0x6640a982d305be 0xadc000800f03de) (w 0xb6018802d061a 0xbe06681d306a5 0x6e201bc1dd01c9 0x5740af80e7076a)) (q (w 0x48c01b82f70496 0x3440758136806f 0x48c0178041001a 0x360168001002a) (w 0xbe15782e30681 0xa8c0c8801d0739 0xb92017c02f057a 0xbc09340398002)))) (q (q (q (w 0x66401681ef045a 0x54c018803b0002 0xb60068039001e 0xd402681b301bd) (w 0x48c0068061005a 0x9ec0758352801b 0x3409c80010062 0xdc0ef40018246)) (q (w 0x3fc067804103d2 0x5403b81390772 0xb82006c0010246 0x484045818305e2) (w 0x11405c815306a6 0x341dc805f05aa 0x48c00a80770272 0xb92006c001001e))) (q (q (w 0xe64045818305e2 0x2e40a9824b0616 0x1dc09c805f0772 0x40078123002a) (w 0x7a40ed8006805b 0x3404281f3005a 0x5403b813900be 0x114000800f0246)) (q (w 0x43c01f82ba800f 0x22c0a98031061e 0x3605c82e1076e 0x3407980e707a5) (w 0x17c00383b70692 0x403b83b90272 0x48c1bd800f002a 0x8406c400183de)))))) (q (q (q (q (q (w 0xbe2003c30f055a 0x3600f811f023a 0xc4a007c167003d 0xb9a00ac01f0062) (w 0xb1a016c015007e 0x8c19a402f838a 0x74158403585ce 0x4bc0968008803b)) (q (w 0x8bc0004037803e 0x8c1724039803e 0x10c05c81808077 0x9f412980ad054a) (w 0x1ec143828304d6 0x10e179801e8083 0x77c0f081570249 0x7c1198000809b))) (q (q (w 0x534020819280a3 0x8e01181428083 0xb9a02cc1010005 0x13c00f405b82c6) (w 0x9f41528142809f 0x5c401183c704ba 0xd3c0f782e7002a 0x8e00f8065044e)) (q (w 0x7c082810105f1 0x34402d82b080bb 0x7bc09b802d0172 0x89c1a7807b0452) (w 0x5411b804f00ba 0x81202dc01f00ca 0x3b417c80cf0046 0x19411b804f00b6)))) (q (q (q (w 0x7fa011c229003e 0xce0f58033018e 0x62405480d50051 0x3403a814b005a) (w 0xbe405c81510116 0x8040ff8159002e 0xd3c03d80a70726 0x7bc1218015044e)) (q (w 0x8a411281f30066 0x7c032802300ba 0xcd401a80408053 0xf40cb8227069e) (w 0xa40e1819b001e 0x90c11281f30066 0x8c02e822903de 0x8e00f8065002a))) (q (q (w 0x152012c0470049 0x4dc139812b04aa 0x5c06b81fb01ee 0x1ec053801f063a) (w 0x72014c015069e 0x34021800501a2 0xd3c00a801f0052 0x7bc01682e705f2)) (q (w 0x89411481f3024e 0x174113802303ae 0x4da002c01f00ca 0x7c00280cb0136) (w 0x14027823d03e6 0x7c0828058800b 0x5cc0038330801b 0x7bc00280b90192))))) (q (q (q (q (w 0x1e00f80310452 0x4dc07c82fd05c1 0xc40f7830f000e 0x49c11480010632) (w 0x6cc16682d9042a 0x7c09781f1049e 0x1e113800506aa 0xa6c145804b05c1)) (q (w 0x1c19f817d0382 0x8541278127035a 0x4bc16c81f10426 0xc6401881ef061e) (w 0x7c1aa82290002 0xa5c1664007800a 0xc641e3839b021e 0x1c00683550002))) (q (q (w 0x1418782e1007e 0x7c018822903de 0xfc07b827304aa 0x49c06b81ef05c2) (w 0x8a40008319044a 0xc4002830f06aa 0xc3c1a5807b003e 0x89c00f80050062)) (q (w 0x1cc0e5836a8003 0xf4c0c5814b02be 0x61c01b824f06f6 0xd6c1a981e9003e) (w 0xe8c0b540058002 0xa64135827d0156 0x7440b880b9053a 0x6dc00281430076)))) (q (q (q (w 0x61c01b81e906f6 0x41a9835b003e 0x35c028831a800f 0x84c0188311040e) (w 0x2410c812707a6 0xdc1bd81b70196 0xd6c0f4801f030e 0x1e003800106a6)) (q (w 0xec00381bb0099 0x140e881710286 0xdc1bd81b70172 0xd6c0f4801f030e) (w 0xd02002c00106a6 0xa2402281a30342 0xbc00b82630692 0x2e406580cf0522))) (q (q (w 0x93c0db83d3035a 0xc418880a706f6 0x141a681e9003e 0xdac0ab83870116) (w 0x1e000835b06a6 0x7c003812301f5 0x41ad8353014e 0x5e00082ce800f)) (q (w 0x12408883a30341 0x6fc0d681290682 0x46c13c80390636 0xa2c14a8257019e) (w 0xe4c0e681c70526 0x1ec1a981e900d2 0x1c0dd80310622 0x4c400b8005069a))))))) (q (q (q (q (q (q (w 0x5e00f800106b6 0xdfc01080af03c5 0x85c07482af0286 0xa5413580170712) (w 0xe4c10481cd038e 0x7a403480cf010e 0xd3403d835306b6 0x7c01880010622)) (q (w 0x1c13c81bf0376 0x8640cf4017800a 0x6fc13c8017036e 0xd6c0f48005000e) (w 0x600f800106a6 0x54c1a980c50391 0x32002c01f0002 0x7c002800780ca))) (q (q (w 0xb840b28330801b 0x7c01881ef061e 0x54c061809702e6 0x89c00f81ef0002) (w 0x8741258229039e 0x40a981370186 0x7c0028065001a 0x1403282210006)) (q (w 0x160008153003e 0x14c013815f0031 0x29404981e3049e 0x2ec04681f1016a) (w 0x40a9800506ee 0x5b41a94005803e 0x14123818f02be 0x5e1c28352801b)))) (q (q (q (w 0x66002812906a5 0x5e0028247002d 0x7bc06b807d0549 0xc640b983310696) (w 0xc41138229061e 0x19400281230236 0x5c1128127003e 0x36045800d0036)) (q (w 0x5e002824702d9 0x534086826502d1 0xcc41a581ef01ae 0x8a4187831902e6) (w 0x55c1128127044e 0x46c0188065002e 0x22c00f80050246 0x640378008802f))) (q (q (w 0x7c002812d025e 0xd4c0da82228033 0x14096812f0012 0x760008153003e) (w 0x4a006c00d002e 0x78c0f081f30032 0x40a98247016a 0x6c02b4013800a)) (q (w 0x6400e831b05ca 0x22c09181310236 0x5e002801f0026 0xb3417082b50231) (w 0x3c00b80650632 0x4c045800d00be 0x7c09181310236 0x4bc003400d800a))))) (q (q (q (q (w 0x7c006813d000a 0x240448352800f 0x54c006813d000e 0x14096812f0002) (w 0x5941724007803e 0xc41888143029a 0xabc0b88353003e 0xec40bc40098056)) (q (w 0x7ba006c2090406 0xac006822f0012 0x2240c3813d069a 0x18c00e83530406) (w 0x54c097800706e2 0x7c002812d0002 0x9541e382e08013 0x2cc045810d04ee))) (q (q (w 0x40a980650236 0x7c11481ef000a 0x89409380d70036 0x66c030400d8012) (w 0x5640b082450486 0x4c400680b10106 0xaac0968063072e 0x14097800706e2)) (q (w 0x7c0f9800102a6 0x19409183190012 0xc3c004801f000a 0x2400f80650062) (w 0x2740128146801b 0xc6416682e1001e 0x4c4018805f061e 0x3e00f80050246)))) (q (q (q (w 0x8a40f7803f05c1 0x4c13683188027 0x2dc03c81230236 0x3c00680b50116) (w 0xe5c1148225024e 0x4bc003837100c6 0x240328005025a 0xc3c0008153003e)) (q (w 0x7c00480650062 0x31405f8002800f 0x4bc0008153000e 0xe00f8005025a) (w 0xc1aa400586b6 0x260518080800f 0x81401581f30021 0x2c002803104d2))) (q (q (w 0x54c06280b50166 0x14113801f0002 0x56c004805c8017 0xc4005813d0276) (w 0x7c06280050006 0xc1aa800102a6 0x40a9808d0013 0x3611280048017)) (q (w 0x9541e3814904d9 0x22c06b810d04ee 0x54c00f80c50012 0xc00a803f0002) (w 0x3c048831c801f 0x34093822903de 0x2c02e81370236 0x7c06280090006)))))) (w 0x14003800102a6 0x305ce 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1640157 : (runProg 5 (evenMask 217) (s1640157,get4 s1640157 0) p1640157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h16 h31 h48 h55 h59 h64 h79 h95 h97 h103 h112 h117 h123 h125
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u82 := Z884
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u61 := (R u64 (R u63 Z3232 63) 64)
  have u47 := (R u64 (R u63 Z3235 63) 64)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u62 := (R u64 (R u63 (R u48 Z3267 48) 63) 64)
  have u60 := (R u64 (R u63 (R u48 Z3270 48) 63) 64)
  have u56 := (R u64 (R u63 (R u48 Z3272 48) 63) 64)
  have u32 := (R u64 (R u63 (R u48 Z3274 48) 63) 64)
  have u66 := Z3894
  have good : Claims4 f s1640157 := ⟨⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2907 u119 119) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z967,Z3719,Z967,Z967⟩,⟨Z1433,(R Z4032 u60 60),Z1433,Z1433⟩,(R u98 Z2148 98)⟩,⟨⟨Z310,Z3013,Z310,Z310⟩,⟨(R u82 Z1115 82),Z3875,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1529,(R Z4068 u32 32),Z1529,Z1529⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R Z561 u79 79),Z3112,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1215,(R Z3936 u56 56),Z1215,Z1215⟩,⟨(R u98 Z1736 98),(R Z4131 u60 60),(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u98 (R u82 Z2583 82) 98)⟩,⟨⟨(R (R Z825 u79 79) u112 112),Z3467,(R (R Z825 u79 79) u112 112),(R (R Z825 u79 79) u112 112)⟩,⟨Z1285,(R (R Z3977 u56 56) u79 79),Z1285,Z1285⟩,(R u98 Z1937 98),(R (R (R u117 Z2748 117) u119 119) u125 125)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R Z2935 u59 59) u61 61),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R u82 Z1011 82),Z3735,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z1444,Z4039,Z1444,Z1444⟩,(R u98 Z2158 98)⟩,⟨⟨Z387,(R u127 (R u123 Z3050 123) 127),Z387,Z387⟩,⟨(R (R Z1151 u31 31) u55 55),(R Z3906 u103 103),(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1536,(R (R Z4075 u32 32) u56 56),Z1536,Z1536⟩,(R (R Z2326 u111 111) u125 125)⟩,⟨⟨Z628,(R (R Z3224 u125 125) u128 128),Z628,Z628⟩,⟨Z1222,(R Z3949 u103 103),Z1222,Z1222⟩,⟨(R u98 Z1742 98),(R Z4152 u62 62),(R u98 Z1742 98),(R u98 Z1742 98)⟩,(R (R Z2619 u55 55) u59 59)⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z3542,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u82 Z1325 82),Z3982,(R u82 Z1325 82),(R u82 Z1325 82)⟩,(R (R Z1979 u47 47) u55 55),(R u117 Z2781 117)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R u123 Z2953 123),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u117 Z1064 117),Z3789,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z4048 u60 60),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R (R Z2193 u47 47) u59 59)⟩,⟨⟨(R u65 Z449 65),(R u127 (R u123 Z3057 123) 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1167,(R Z3917 u62 62),Z1167,Z1167⟩,⟨Z1542,(R (R Z4110 u56 56) u103 103),Z1542,Z1542⟩,Z2363⟩,⟨⟨Z701,Z3333,Z701,Z701⟩,⟨Z1228,(R Z3962 u79 79),Z1228,Z1228⟩,⟨(R u98 Z1836 98),(R Z4162 u56 56),(R u98 Z1836 98),(R u98 Z1836 98)⟩,Z2679⟩,⟨⟨(R u82 Z910 82),Z3577,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1341,Z3996,Z1341,Z1341⟩,Z2011,(R u117 Z2788 117)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z2998,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u82 Z1103 82),Z3839,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1497 u95 95) u125 125),(R Z4061 u56 56),(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩,(R u48 Z2230 48)⟩,⟨⟨Z518,(R u123 Z3100 123),Z518,Z518⟩,⟨Z1182,(R Z3928 u103 103),Z1182,Z1182⟩,⟨(R (R Z1655 u95 95) u128 128),(R Z4120 u56 56),(R (R Z1655 u95 95) u128 128),(R (R Z1655 u95 95) u128 128)⟩,(R Z2377 u112 112)⟩,⟨⟨(R (R (R Z749 u16 16) u31 31) u47 47),Z3462,(R (R (R Z749 u16 16) u31 31) u47 47),(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1262,(R (R Z3969 u79 79) u103 103),Z1262,Z1262⟩,⟨(R u117 Z1886 117),(R Z4166 u62 62),(R u117 Z1886 117),(R u117 Z1886 117)⟩,Z2697⟩,⟨⟨Z917,Z3596,Z917,Z917⟩,⟨Z1394,(R Z4016 u62 62),Z1394,Z1394⟩,(R (R Z2059 u103 103) u112 112),Z2897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z2909 u119 119) u128 128),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1000 82),Z3721,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1437,(R Z4033 u62 62),Z1437,Z1437⟩,(R u98 Z2151 98)⟩,⟨⟨Z320,Z3015,Z320,Z320⟩,⟨(R u82 Z1120 82),Z3895,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z1530,(R Z4069 u32 32),Z1530,Z1530⟩,Z2311⟩,⟨⟨(R Z563 u79 79),(R Z3123 u128 128),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1216,(R Z3938 u60 60),Z1216,Z1216⟩,⟨(R u98 Z1737 98),Z4142,(R u98 Z1737 98),(R u98 Z1737 98)⟩,(R u98 (R u82 Z2586 82) 98)⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z3538,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1316 82),(R Z3978 u79 79),(R u82 Z1316 82),(R u82 Z1316 82)⟩,(R u98 Z1942 98),(R (R (R u117 Z2750 117) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u123 Z2940 123),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,Z3739,Z1023,Z1023⟩,⟨Z1447,Z4043,Z1447,Z1447⟩,(R u98 Z2160 98)⟩,⟨⟨Z388,(R u127 (R u123 Z3051 123) 127),Z388,Z388⟩,⟨(R (R Z1153 u31 31) u55 55),Z3911,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1538,(R Z4076 u32 32),Z1538,Z1538⟩,(R (R Z2328 u111 111) u125 125)⟩,⟨⟨Z634,(R (R Z3225 u125 125) u128 128),Z634,Z634⟩,⟨Z1223,Z3951,Z1223,Z1223⟩,⟨(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z4154 u56 56),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u98 (R (R Z1745 u66 66) u97 97) 98)⟩,(R u123 Z2622 123)⟩,⟨⟨(R u82 Z906 82),Z3543,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u82 Z1329 82),Z3984,(R u82 Z1329 82),(R u82 Z1329 82)⟩,(R (R Z1982 u47 47) u55 55),(R u117 Z2782 117)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z2965,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u117 Z1065 117),Z3791,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1490,(R Z4049 u62 62),Z1490,Z1490⟩,(R (R Z2195 u47 47) u59 59)⟩,⟨⟨(R u65 Z450 65),(R u127 (R u123 Z3061 123) 127),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1177 u95 95) u119 119),(R Z3919 u79 79),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1643,(R (R Z4112 u60 60) u103 103),Z1643,Z1643⟩,Z2365⟩,⟨⟨Z712,Z3335,Z712,Z712⟩,⟨Z1231,(R Z3964 u79 79),Z1231,Z1231⟩,⟨(R u98 Z1837 98),(R (R Z4163 u56 56) u60 60),(R u98 Z1837 98),(R u98 Z1837 98)⟩,Z2680⟩,⟨⟨(R u82 Z912 82),Z3578,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R (R Z1364 u31 31) u59 59),Z4006,(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩,(R u48 Z2020 48),Z2793⟩⟩,⟨⟨⟨Z300,Z3003,Z300,Z300⟩,⟨(R u82 Z1107 82),Z3840,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1500,(R Z4063 u60 60),Z1500,Z1500⟩,Z2265⟩,⟨⟨Z519,(R u123 Z3105 123),Z519,Z519⟩,⟨Z1210,Z3929,Z1210,Z1210⟩,⟨(R (R Z1656 u95 95) u128 128),(R Z4122 u60 60),(R (R Z1656 u95 95) u128 128),(R (R Z1656 u95 95) u128 128)⟩,Z2488⟩,⟨⟨Z815,Z3463,Z815,Z815⟩,⟨Z1267,(R Z3970 u79 79),Z1267,Z1267⟩,⟨(R (R Z1900 u97 97) u103 103),(R (R Z4167 u60 60) u62 62),(R (R Z1900 u97 97) u103 103),(R (R Z1900 u97 97) u103 103)⟩,(R u117 Z2733 117)⟩,⟨⟨Z935,Z3682,Z935,Z935⟩,⟨Z1421,(R Z4019 u32 32),Z1421,Z1421⟩,Z2064,Z2898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z2910 u119 119) u128 128),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u82 Z1007 82),Z3722,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨Z1438,(R Z4035 u32 32),Z1438,Z1438⟩,(R u98 Z2154 98)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u127 (R u123 Z3045 123) 127),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1126,(R Z3897 u79 79),Z1126,Z1126⟩,⟨Z1533,(R Z4072 u32 32),Z1533,Z1533⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z618,Z3221,Z618,Z618⟩,⟨Z1217,(R Z3939 u62 62),Z1217,Z1217⟩,⟨(R u98 Z1739 98),(R Z4146 u56 56),(R u98 Z1739 98),(R u98 Z1739 98)⟩,(R u98 (R u82 Z2587 82) 98)⟩,⟨⟨(R u82 (R u65 Z862 65) 82),Z3539,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨(R u82 Z1319 82),(R (R Z3979 u60 60) u79 79),(R u82 Z1319 82),(R u82 Z1319 82)⟩,(R u98 Z1943 98),(R (R u117 Z2751 117) u125 125)⟩⟩,⟨⟨⟨Z139,Z2947,Z139,Z139⟩,⟨(R u117 Z1053 117),Z3741,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R (R Z1469 u31 31) u61 61),Z4044,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u98 Z2161 98)⟩,⟨⟨Z396,(R u127 (R u123 Z3055 123) 127),Z396,Z396⟩,⟨(R (R Z1154 u31 31) u55 55),(R Z3914 u56 56),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨Z1539,(R (R Z4077 u32 32) u60 60),Z1539,Z1539⟩,Z2329⟩,⟨⟨Z654,(R (R Z3226 u125 125) u128 128),Z654,Z654⟩,⟨Z1225,(R Z3957 u56 56),Z1225,Z1225⟩,⟨Z1763,(R Z4156 u60 60),Z1763,Z1763⟩,Z2647⟩,⟨⟨(R u82 Z907 82),Z3574,(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u82 Z1332 82),(R Z3988 u32 32),(R u82 Z1332 82),(R u82 Z1332 82)⟩,(R (R Z1983 u47 47) u55 55),(R u117 Z2783 117)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z2992,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u117 Z1069 117),Z3792,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z1495 u95 95) u125 125),(R Z4053 u103 103),(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩,(R (R Z2196 u47 47) u59 59)⟩,⟨⟨(R u65 Z452 65),(R u127 (R u123 Z3062 123) 127),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1179 u95 95) u119 119),Z3921,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1646,(R (R Z4113 u62 62) u103 103),Z1646,Z1646⟩,Z2374⟩,⟨⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z3337,(R (R (R Z747 u16 16) u31 31) u47 47),(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1235,(R Z3965 u79 79),Z1235,Z1235⟩,⟨(R u98 Z1839 98),(R (R Z4164 u56 56) u62 62),(R u98 Z1839 98),(R u98 Z1839 98)⟩,Z2690⟩,⟨⟨(R u82 Z914 82),Z3591,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R (R Z1366 u31 31) u59 59),(R Z4010 u56 56),(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩,Z2053,Z2794⟩⟩,⟨⟨⟨Z308,Z3004,Z308,Z308⟩,⟨(R u82 Z1109 82),Z3841,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z1527,(R Z4064 u62 62),Z1527,Z1527⟩,Z2269⟩,⟨⟨Z522,(R u123 Z3106 123),Z522,Z522⟩,⟨Z1212,Z3930,Z1212,Z1212⟩,⟨(R (R Z1657 u95 95) u128 128),(R Z4123 u62 62),(R (R Z1657 u95 95) u128 128),(R (R Z1657 u95 95) u128 128)⟩,(R Z2538 u97 97)⟩,⟨⟨Z817,Z3464,Z817,Z817⟩,⟨Z1268,(R Z3971 u79 79),Z1268,Z1268⟩,(R u98 Z1932 98),(R u117 Z2736 117)⟩,⟨⟨Z948,Z3684,Z948,Z948⟩,⟨Z1425,Z4027,Z1425,Z1425⟩,Z2076,Z2901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2934 u59 59) u61 61),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1009 82),Z3724,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1439,(R Z4038 u103 103),Z1439,Z1439⟩,(R u98 Z2157 98)⟩,⟨⟨Z381,(R u127 (R u123 Z3049 123) 127),Z381,Z381⟩,⟨Z1129,(R Z3903 u32 32),Z1129,Z1129⟩,⟨Z1535,(R Z4073 u32 32),Z1535,Z1535⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨Z621,Z3223,Z621,Z621⟩,⟨Z1218,(R Z3940 u79 79),Z1218,Z1218⟩,⟨(R u98 Z1740 98),(R Z4150 u60 60),(R u98 Z1740 98),(R u98 Z1740 98)⟩,(R (R Z2616 u55 55) u59 59)⟩,⟨⟨(R u82 (R u65 Z864 65) 82),Z3540,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨(R u82 Z1323 82),(R (R Z3980 u62 62) u79 79),(R u82 Z1323 82),(R u82 Z1323 82)⟩,(R u98 Z1948 98),(R (R (R u117 Z2752 117) u119 119) u125 125)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z2948,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u117 Z1058 117),Z3763,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1470 u31 31) u61 61),(R Z4046 u56 56),(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2170⟩,⟨⟨(R u65 Z437 65),(R u127 (R u123 Z3056 123) 127),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z3916 u60 60),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1541,(R (R Z4078 u32 32) u62 62),Z1541,Z1541⟩,Z2361⟩,⟨⟨(R Z666 u79 79),(R (R Z3227 u125 125) u128 128),(R Z666 u79 79),(R Z666 u79 79)⟩,⟨Z1226,(R Z3959 u60 60),Z1226,Z1226⟩,⟨(R (R Z1793 u97 97) u103 103),(R Z4157 u62 62),(R (R Z1793 u97 97) u103 103),(R (R Z1793 u97 97) u103 103)⟩,Z2678⟩,⟨⟨(R u82 Z909 82),Z3575,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1337,(R Z3994 u103 103),Z1337,Z1337⟩,(R (R Z1984 u47 47) u55 55),(R u117 Z2787 117)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z2997,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1070,Z3830,Z1070,Z1070⟩,⟨(R (R Z1496 u95 95) u125 125),Z4058,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩,Z2223⟩,⟨⟨(R Z507 u66 66),(R u123 Z3099 123),(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R (R Z1180 u95 95) u119 119),Z3923,(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1654 u95 95) u128 128),Z4117,(R (R Z1654 u95 95) u128 128),(R (R Z1654 u95 95) u128 128)⟩,Z2375⟩,⟨⟨(R (R (R Z748 u16 16) u31 31) u47 47),Z3339,(R (R (R Z748 u16 16) u31 31) u47 47),(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1248,(R (R Z3966 u32 32) u79 79),Z1248,Z1248⟩,⟨Z1852,(R Z4165 u60 60),Z1852,Z1852⟩,Z2691⟩,⟨⟨(R u82 (R Z916 u66 66) 82),Z3595,(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z4014 u60 60),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩,Z2056,Z2805⟩⟩,⟨⟨⟨Z309,Z3010,Z309,Z309⟩,⟨(R u82 Z1113 82),Z3861,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z1528,(R (R Z4067 u32 32) u103 103),Z1528,Z1528⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨Z531,Z3111,Z531,Z531⟩,⟨Z1213,Z3934,Z1213,Z1213⟩,⟨(R u98 Z1735 98),(R Z4129 u56 56),(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u98 (R u82 Z2577 82) 98)⟩,⟨⟨Z820,Z3465,Z820,Z820⟩,⟨Z1274,(R Z3974 u79 79),Z1274,Z1274⟩,(R u98 Z1936 98),(R (R (R u117 Z2747 117) u119 119) u125 125)⟩,⟨⟨Z965,Z3686,Z965,Z965⟩,⟨Z1432,(R Z4030 u56 56),Z1432,Z1432⟩,(R Z2114 u97 97),(R (R Z2906 u119 119) u128 128)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1640157 ok1640157)
