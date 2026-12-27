import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2387277 : Store4 := (node (node (node (node (node (lf 155655) (lf 1098979476296319124) (lf 6510338139) (lf 3244397)) (node (lf 936845490254913678) (lf 1630279) (lf 9150666052578913616040) (lf 10201374744)) (node (lf 120957017759892) (lf 12322848423038629232654) (lf 1121530463204868280) (lf 11677417518)) (node (lf 8486322024707295297670) (lf 16443416725) (lf 3506487) (lf 126458199326806))) (node (node (lf 9597689991) (lf 35737953558553) (lf 123709890961617) (lf 3277173)) (node (lf 117108525703317) (lf 127008023109831) (lf 70926084186217) (lf 1876124)) (node (lf 35736342700049) (lf 62128917192777) (lf 3162371) (lf 131953610063926)) (node (lf 94569476931722) (lf 972895731106496662) (lf 3293509) (lf 131956428636256))) (node (node (lf 13624270987) (lf 483379) (lf 1908965) (lf 3506559)) (node (lf 47832447049751) (lf 14564335817) (lf 1085497268139327664) (lf 15033171998)) (node (lf 1466531) (lf 123709085524113) (lf 3244303) (lf 548928)) (node (lf 96218677297294) (lf 119311441764505) (lf 3424599) (lf 16107044970))) (node (node (lf 113809185431687) (lf 4362543137) (lf 66528037642343) (lf 126453501706256)) (node (lf 119307280507029) (lf 7315497035) (lf 66528306077785) (lf 13825761358)) (node (lf 56628003266567) (lf 14228807826) (lf 3162407) (lf 16107044931)) (node (lf 1080961229026295952) (lf 51133398278219) (lf 3342691) (lf 1080961229026295952)))) (node (node (node (lf 1335431) (lf 11437260579666835947558) (lf 6376087631) (lf 3375473)) (node (lf 188435) (lf 56630687948871) (lf 1630362445917274154) (lf 131951596797976)) (node (lf 120957017759892) (lf 114363102478478) (lf 16443613405) (lf 15369355310)) (node (lf 15637749927) (lf 48934106488855) (lf 3309885) (lf 15033172058))) (node (node (lf 13355835527) (lf 1405189058262908952) (lf 123709823778976) (lf 3375481)) (node (lf 1237015) (lf 1035941177416278150) (lf 13577380161132188991568) (lf 1278066)) (node (lf 88521223381137) (lf 132505178595533) (lf 3227907) (lf 548922)) (node (lf 129754184655018) (lf 53332287348821) (lf 3293511) (lf 15436914790))) (node (node (lf 25840603766799) (lf 2588736) (lf 57731273252903) (lf 9663922192)) (node (lf 100615582834835) (lf 15638012041) (lf 1666395641519685682) (lf 868382)) (node (lf 1417379) (lf 8265082710607389065360) (lf 3277083) (lf 15033172032)) (node (lf 62125695688721) (lf 136903762043081) (lf 3391835) (lf 16643981426))) (node (node (lf 783705509597364358) (lf 581699) (lf 13282160193960349040712) (lf 10470227992)) (node (lf 7969714099905612644488) (lf 14027432139) (lf 13872528070710125199416) (lf 15033720928)) (node (lf 10847144912192639614982) (lf 7852433491) (lf 3359023) (lf 13825163342)) (node (lf 63225878470707) (lf 12765570287955625001034) (lf 3457383) (lf 63225878470707)))) (node (node (node (lf 89070240874630) (lf 101717107859607) (lf 6375989279) (lf 3539313)) (node (lf 10134659219) (lf 98530627489893313900199942) (lf 1639370194860933196) (lf 1277987)) (node (lf 86441664369572614550765582) (lf 53331750412365) (lf 778303) (lf 113261912113206)) (node (lf 15637749897) (lf 12617996333166656798742) (lf 3473729) (lf 868442))) (node (node (lf 7305658333200028598407) (lf 136901614297257) (lf 106993846205060452603936802) (lf 3187075)) (node (lf 30238650343447) (lf 5973286983) (lf 132507057856721) (lf 11677319198)) (node (lf 88521156264080) (lf 114912858284177) (lf 3326211) (lf 15033172026)) (node (lf 11142112670088899641358) (lf 66526426882073) (lf 3342667) (lf 933989))) (node (node (lf 43432789794823) (lf 4362592287) (lf 1612345298024710182) (lf 100065222246416)) (node (lf 118209782161559) (lf 58829979639883) (lf 1675403390463279188) (lf 11678277678)) (node (lf 1876137) (lf 63227757764691) (lf 3490079) (lf 868416)) (node (lf 132503030849709) (lf 123709622493337) (lf 3318163) (lf 132503030849709))) (node (node (lf 88520417992841) (lf 11953940565911115726914) (lf 132506789404873) (lf 100065759117336)) (node (lf 7969822190145161560200) (lf 15906513101) (lf 136905641238713) (lf 868387)) (node (lf 127005875314855) (lf 14832804051) (lf 3522863) (lf 126457662455886)) (node (lf 100617462112403) (lf 1567303803656110156) (lf 3309929) (lf 100617462112403)))) (node (node (node (lf 4764852231) (lf 828762948696850582) (lf 53332287299617) (lf 3506547)) (node (lf 14161207443) (lf 127007486189767) (lf 132507057627309) (lf 13825704014)) (node (lf 53328528793625) (lf 62128917192783) (lf 8658034753) (lf 12214640694)) (node (lf 1342104577880973346) (lf 118211661586583) (lf 3178821) (lf 15033213024))) (node (node (lf 756688309946753158) (lf 833265998702641304) (lf 860261) (lf 3383707)) (node (lf 47830836371475) (lf 14027399367) (lf 132506990739664) (lf 548894)) (node (lf 417827) (lf 132506252353741) (lf 3514795) (lf 868410)) (node (lf 96768768688294) (lf 53332287234073) (lf 3490127) (lf 15435907174))) (node (node (lf 9961593105863934074886) (lf 4228309039) (lf 1044962122311188646) (lf 9664413712)) (node (lf 963853893275631750) (lf 13691871370) (lf 136905641074869) (lf 1335354)) (node (lf 1026919682631073954) (lf 102157552558725185994768402) (lf 3227941) (lf 14362001475)) (node (lf 132503030833297) (lf 136904298930329) (lf 3490145) (lf 132503030833297))) (node (node (lf 114910844690577) (lf 1745101) (lf 136905372803273) (lf 113259898847256)) (node (lf 6107389971) (lf 44535523106831) (lf 136905574121656) (lf 1335410)) (node (lf 127005875298439) (lf 16443449557) (lf 3359031) (lf 136353267253326)) (node (lf 16443154611) (lf 123709890863261) (lf 3441003) (lf 16443154611))))) (node (node (node (node (lf 1161964990027153414) (lf 1499191) (lf 6510338127) (lf 3309933)) (node (lf 7674638256168252850312) (lf 47834058006599) (lf 59930565173291) (lf 15369175064)) (node (lf 120957017759892) (lf 114912858267791) (lf 2007277) (lf 11677466670)) (node (lf 11879653543) (lf 9003002018649834406036) (lf 3522871) (lf 14362165334))) (node (node (lf 11208302727) (lf 66524816023607) (lf 123709890896033) (lf 3309941)) (node (lf 117110136316053) (lf 118211393151111) (lf 62129722695761) (lf 15436316774)) (node (lf 53328528744465) (lf 53331750363153) (lf 3187075) (lf 12214747190)) (node (lf 11879686315) (lf 118761685827734) (lf 3342661) (lf 15033319520))) (node (node (lf 13624500363) (lf 483371) (lf 1941733) (lf 3539327)) (node (lf 47832446984199) (lf 15638077641) (lf 64329148424243) (lf 827422)) (node (lf 1859747) (lf 132505178546321) (lf 3162391) (lf 13825065024)) (node (lf 1450033) (lf 123709622509769) (lf 3473751) (lf 16643981418))) (node (node (lf 113811198713999) (lf 4362477601) (lf 62129454243913) (lf 9664544784)) (node (lf 101715631349911) (lf 6241787981) (lf 66528306077753) (lf 737315)) (node (lf 56628540137479) (lf 14363025554) (lf 3211559) (lf 933955)) (node (lf 1080961228892078224) (lf 6241869907) (lf 3359079) (lf 1080961228892078224)))) (node (node (node (lf 1204363) (lf 11437260579666835947542) (lf 6376087583) (lf 3457393)) (node (lf 3422740499) (lf 47834057990151) (lf 1630361895557480490) (lf 10201481240)) (node (lf 2214846487) (lf 114363102445710) (lf 16376496348) (lf 131953073193006)) (node (lf 12416589993) (lf 47834326425623) (lf 3350935) (lf 827482))) (node (node (lf 11208417415) (lf 101717107974297) (lf 123709555343520) (lf 3424633)) (node (lf 17044108140563) (lf 1035945575462789254) (lf 13577380161132188991536) (lf 16644276344)) (node (lf 123705863938201) (lf 114912858316945) (lf 3252619) (lf 13825065018)) (node (lf 1433647) (lf 53332287348809) (lf 3342663) (lf 1876074))) (node (node (lf 43432789811215) (lf 4362592315) (lf 1612345848116297798) (lf 9663963152)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 1666395090623021106) (lf 16107044894)) (node (lf 1482915) (lf 8855378520966094717072) (lf 3359007) (lf 827456)) (node (lf 62126769446929) (lf 119311441666201) (lf 3490139) (lf 62126769446929))) (node (node (lf 927820697673220230) (lf 614467) (lf 13282196222757368004680) (lf 10200793112)) (node (lf 7969822190145161576596) (lf 14832738507) (lf 13872528070710125068344) (lf 1876131)) (node (lf 100617059377319) (lf 6241853525) (lf 3440943) (lf 123159127523406)) (node (lf 63225610002451) (lf 1810525) (lf 3506535) (lf 63225610002451)))) (node (node (node (lf 1105927) (lf 828762948696850582) (lf 1843297) (lf 3391859)) (node (lf 12013707411) (lf 98531217785703672605851654) (lf 1639371844329701452) (lf 12215091254)) (node (lf 1318945) (lf 62127843434573) (lf 210015311609918) (lf 117659958689846)) (node (lf 8560118009301034123400) (lf 12617996332616565440534) (lf 3506497) (lf 16107044954))) (node (node (lf 84122371432583) (lf 136901614297241) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 47830836387863) (lf 7047028807) (lf 132507057856689) (lf 12214255646)) (node (lf 123156108083344) (lf 132506252353743) (lf 3350935) (lf 827450)) (node (lf 11142112669538808283150) (lf 66526963769429) (lf 3408207) (lf 1876082))) (node (node (lf 43433863536647) (lf 4228341815) (lf 128108608413863) (lf 9664151568)) (node (lf 118209782145171) (lf 12175256455500821782594) (lf 1675405039932047444) (lf 12214255651)) (node (lf 1482925) (lf 63228026200147) (lf 3522847) (lf 16107044928)) (node (lf 97318524493969) (lf 136903762026649) (lf 3375457) (lf 97318524493969))) (node (node (lf 97316511015049) (lf 1679561) (lf 132506789404841) (lf 10201022488)) (node (lf 3959676947) (lf 15906611405) (lf 136905641107641) (lf 1335402)) (node (lf 100617059360903) (lf 16443416787) (lf 3211569) (lf 13825294414)) (node (lf 98968060313746) (lf 15101305045) (lf 3342697) (lf 98968060313746)))) (node (node (node (lf 2617434119) (lf 101167352037526) (lf 106390194929471084095537184) (lf 3539315)) (node (lf 14161436819) (lf 113812943986823) (lf 15906480301) (lf 1278042)) (node (lf 35736342749201) (lf 53331750412305) (lf 8657969249) (lf 15369420854)) (node (lf 1342130966965346338) (lf 118761685926086) (lf 3195205) (lf 15369764960))) (node (node (lf 900812294115631238) (lf 1116994424628740264) (lf 893029) (lf 3408255)) (node (lf 47832446984211) (lf 14564270279) (lf 132506990739632) (lf 13825064990)) (node (lf 811043) (lf 123709085556881) (lf 3547567) (lf 16107044922)) (node (lf 792729753094504590) (lf 66526963769369) (lf 3539279) (lf 131956831289446))) (node (node (lf 96216999387275) (lf 4228309023) (lf 127558852591782) (lf 123154966773776)) (node (lf 963870385950048390) (lf 13826089098) (lf 16443416757) (lf 524323)) (node (lf 1368103) (lf 118211795902611) (lf 3260709) (lf 737347)) (node (lf 132503030800529) (lf 136903761928345) (lf 3514795) (lf 132503030800529))) (node (node (lf 792721505079378056) (lf 1876173) (lf 136905372803241) (lf 117657945423896)) (node (lf 155035032076306) (lf 12322848423588720623686) (lf 136905573990584) (lf 16643981347)) (node (lf 6715398561535624495238) (lf 14564368533) (lf 3408183) (lf 14362034262)) (node (lf 12416622741) (lf 15101304989) (lf 3457387) (lf 12416622741))))) (node (node (node (node (lf 1138823) (lf 31339772796967) (lf 6510338079) (lf 3342701)) (node (lf 936845490254913672) (lf 56630151028807) (lf 1630362445917470794) (lf 126454038577176)) (node (lf 14765260957) (lf 114363102478534) (lf 2007261) (lf 113261375242286)) (node (lf 12416524455) (lf 1761367) (lf 3277113) (lf 131955757547606))) (node (node (lf 10134610055) (lf 66524279136281) (lf 123709823844560) (lf 3342709)) (node (lf 117110136348821) (lf 127007486173319) (lf 62129722695729) (lf 1278058)) (node (lf 53330676293657) (lf 62128917192721) (lf 3195139) (lf 136351656640566)) (node (lf 15906218155) (lf 118211594469526) (lf 3162439) (lf 136354475212896))) (node (node (lf 1171471) (lf 3959840811) (lf 2007269) (lf 83572547584016)) (node (lf 84022336846697872777953286) (lf 14027399305) (lf 1666395641519816786) (lf 1875998)) (node (lf 19596607522) (lf 132506252353681) (lf 3277079) (lf 14362001472)) (node (lf 35737416622097) (lf 136904298930391) (lf 3490135) (lf 16107061360))) (node (node (lf 113811198697611) (lf 35737953509409) (lf 66527500755017) (lf 131951059927056)) (node (lf 101715631349897) (lf 7315529805) (lf 66527500640313) (lf 1335386)) (node (lf 10846928735012479320070) (lf 1744981) (lf 3162411) (lf 16643981379)) (node (lf 1466419) (lf 6241869899) (lf 3408231) (lf 1466419)))) (node (node (node (lf 1335435) (lf 11437260579666835849238) (lf 6376054863) (lf 3482023)) (node (lf 5570224147) (lf 56630151012359) (lf 1941613) (lf 136349643374616)) (node (lf 2214846479) (lf 113813011087502) (lf 1056863) (lf 12214288438)) (node (lf 15637815465) (lf 12617996333166656897094) (lf 3375425) (lf 1876058))) (node (node (lf 13355901063) (lf 136901614297269) (lf 1859683) (lf 3449251)) (node (lf 47830433718291) (lf 1646665) (lf 13577380161132188794928) (lf 286750)) (node (lf 123705863938193) (lf 123709085573321) (lf 3260675) (lf 14362001466)) (node (lf 11142112670088899674150) (lf 66526963769431) (lf 3162443) (lf 16107044965))) (node (node (lf 43433863553039) (lf 4362592311) (lf 1612345848116297766) (lf 10939924496)) (node (lf 100615582834823) (lf 1663051) (lf 2007157) (lf 933918)) (node (lf 1417385) (lf 8855446076609772716176) (lf 3440927) (lf 1876032)) (node (lf 1369155862660497424) (lf 136903762043033) (lf 3195229) (lf 1369155862660497424))) (node (node (lf 927837190347636870) (lf 680003) (lf 13282196226605860028488) (lf 10200834072)) (node (lf 7969822186296669536392) (lf 15906480331) (lf 13872528070709319761976) (lf 15435874339)) (node (lf 127005338443943) (lf 7852499029) (lf 3457327) (lf 13825253454)) (node (lf 63225878437907) (lf 53332555817045) (lf 3211625) (lf 63225878437907)))) (node (node (node (lf 1543626759) (lf 101167352135846) (lf 53332555800657) (lf 3424627)) (node (lf 14161191059) (lf 98531217821732469624815622) (lf 16175177933) (lf 1278010)) (node (lf 18144022437905) (lf 53331750412361) (lf 8658034801) (lf 12214550582)) (node (lf 1400875) (lf 119311441748119) (lf 3522881) (lf 933978))) (node (node (lf 92919001391241) (lf 136901614280857) (lf 15302680738) (lf 3416479)) (node (lf 47832447000599) (lf 7047094345) (lf 132507057660081) (lf 475166)) (node (lf 319523) (lf 123709085573265) (lf 3449251) (lf 1876026)) (node (lf 97318524510375) (lf 53332287332377) (lf 3440975) (lf 16643981413))) (node (node (lf 43433863667727) (lf 4228341807) (lf 127558852821190) (lf 9664200720)) (node (lf 118209782145159) (lf 12175328519691929477186) (lf 16712114389) (lf 12215148598)) (node (lf 1876141) (lf 63228026216531) (lf 3178789) (lf 933952)) (node (lf 132503030849705) (lf 136904298930377) (lf 3440993) (lf 132503030849705))) (node (node (lf 97317584773263) (lf 1745097) (lf 136904835915977) (lf 10201071640)) (node (lf 6107160595) (lf 1062970472298815690) (lf 136904835801273) (lf 16107044899)) (node (lf 127005875364007) (lf 14295916693) (lf 3309875) (lf 131955220676686)) (node (lf 12416622771) (lf 123709890928797) (lf 3359083) (lf 12416622771)))) (node (node (node (lf 4764917767) (lf 100617260679318) (lf 106390194929471084095471648) (lf 3178869)) (node (lf 86321931657363) (lf 127008023060679) (lf 1080994217999302828) (lf 15033663584)) (node (lf 53328528793617) (lf 62127843434513) (lf 8657969217) (lf 126456051843126)) (node (lf 96218878664843) (lf 972895731106496662) (lf 3227973) (lf 126458870415456))) (node (node (lf 900812294652502150) (lf 1116994424494424216) (lf 958565) (lf 3441023)) (node (lf 30238650327047) (lf 15638012103) (lf 132506990543024) (lf 14362001438)) (node (lf 1368227) (lf 132505178579089) (lf 3383707) (lf 933946)) (node (lf 96768768688270) (lf 123709622509781) (lf 3277139) (lf 15435972710))) (node (node (lf 113809185431691) (lf 4228243487) (lf 127008761233574) (lf 9664503824)) (node (lf 1253401) (lf 1679437) (lf 1117027413064843444) (lf 1335360)) (node (lf 30239724199943) (lf 14363033811) (lf 3309861) (lf 15033172035)) (node (lf 797232803100295312) (lf 9150593986187843240136) (lf 3539297) (lf 797232803100295312))) (node (node (lf 936836693155233928) (lf 1876181) (lf 8855486620552901755048) (lf 10201284632)) (node (lf 155037179559954) (lf 12322848423588720623630) (lf 1121530463204868280) (lf 16644333688)) (node (lf 8486285992611741450374) (lf 16443482325) (lf 3424567) (lf 123159664394326)) (node (lf 16443187381) (lf 14832803997) (lf 3506539) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 30239992635415) (lf 6376087639) (lf 3285391)) (node (lf 1204243) (lf 56630687899719) (lf 1630362445917470762) (lf 10201415704)) (node (lf 14765236372) (lf 936862535504150670) (lf 1941725) (lf 11677679662)) (node (lf 11342766217) (lf 48934106587207) (lf 3244349) (lf 136353804124246))) (node (node (lf 11208351879) (lf 66524816023577) (lf 123709823844512) (lf 3252619)) (node (lf 954862087519248530) (lf 963883583378350214) (lf 62129454063665) (lf 16107405424)) (node (lf 53330676293649) (lf 123709085573325) (lf 3219847) (lf 524346)) (node (lf 15906250925) (lf 1777753) (lf 3211591) (lf 15435874405))) (node (node (lf 17043571204103) (lf 2588730) (lf 1892455) (lf 10470162448)) (node (lf 84023517438318590189256710) (lf 15638143177) (lf 1666395641519816754) (lf 15435874334)) (node (lf 1384611) (lf 8855446076609906966728) (lf 3162395) (lf 737344)) (node (lf 62126769446959) (lf 123709622509721) (lf 3539287) (lf 136355548954736))) (node (node (lf 113811198697607) (lf 96718788228421268019740704) (lf 66528037642313) (lf 136349106503696)) (node (lf 6789122479188201341064) (lf 7315628109) (lf 13872528070710125199448) (lf 15033172003)) (node (lf 10847144907794593103878) (lf 6241820755) (lf 3309867) (lf 117661569302606)) (node (lf 32439284424723) (lf 6107586635) (lf 3424615) (lf 32439284424723)))) (node (node (node (lf 1335443) (lf 11437260579116744491030) (lf 6376054815) (lf 3506545)) (node (lf 679955) (lf 56630687883271) (lf 62129722712141) (lf 1277982)) (node (lf 2080563215) (lf 1712209) (lf 1056831) (lf 12214337590)) (node (lf 15637881001) (lf 12617996333166656897046) (lf 3440961) (lf 15435874394))) (node (node (lf 13356032135) (lf 101717107875993) (lf 63229100089443) (lf 3473785)) (node (lf 17044108140551) (lf 5436416071) (lf 13577380161131920359472) (lf 1335326)) (node (lf 123705863905425) (lf 132505178595529) (lf 3293443) (lf 737338)) (node (lf 11142112670088899674126) (lf 53332287348761) (lf 3293515) (lf 16108003440))) (node (node (lf 25840603750407) (lf 4362592303) (lf 1612345848116068390) (lf 95667175669776)) (node (lf 118207768879239) (lf 58829979623499) (lf 66528306159701) (lf 16643981342)) (node (lf 1482921) (lf 1728595) (lf 3473695) (lf 15435874368)) (node (lf 97318524526737) (lf 136904298930389) (lf 3244381) (lf 97318524526737))) (node (node (lf 1187857) (lf 811075) (lf 136905372803303) (lf 10939990040)) (node (lf 7969822190145161576584) (lf 14832771277) (lf 136905641238745) (lf 15436374118)) (node (lf 100616656707719) (lf 14564368595) (lf 3506479) (lf 15369617486)) (node (lf 11289668611578869858322) (lf 53332555817037) (lf 3260777) (lf 11289668611578869858322)))) (node (node (node (lf 2617368583) (lf 101167352135830) (lf 53332555800609) (lf 3473779)) (node (lf 12013723795) (lf 118211393167559) (lf 16175177901) (lf 1278016)) (node (lf 35736342749209) (lf 62127843434569) (lf 8658034785) (lf 123157516910646)) (node (lf 58827831894059) (lf 119311441649815) (lf 3547567) (lf 16643981402))) (node (node (lf 110511187435657) (lf 136901614182553) (lf 827491) (lf 3359103)) (node (lf 30238650327059) (lf 7047159881) (lf 132506789224625) (lf 524318)) (node (lf 352291) (lf 132505178595473) (lf 3482023) (lf 15435874362)) (node (lf 97318524477583) (lf 66526963769417) (lf 3457359) (lf 16644874360))) (node (node (lf 9961593097067841052678) (lf 4228341791) (lf 127558852821158) (lf 113259361976336)) (node (lf 819738705199775878) (lf 113813212455051) (lf 16712114357) (lf 475171)) (node (lf 1876149) (lf 63227757748243) (lf 3195173) (lf 16643981376)) (node (lf 132503030849681) (lf 123709622395033) (lf 3473761) (lf 132503030849681))) (node (node (lf 114910844559497) (lf 1876169) (lf 136904835915945) (lf 10201096216)) (node (lf 6107389983) (lf 1695823) (lf 136905574121688) (lf 16107462768)) (node (lf 127005338427527) (lf 14832836821) (lf 3326259) (lf 13825359950)) (node (lf 12148170901) (lf 15101305037) (lf 3391851) (lf 12148170901)))) (node (node (node (lf 4765048839) (lf 1515577) (lf 106390194929471083827036192) (lf 3228021)) (node (lf 99516339658901) (lf 118210990497927) (lf 1974385) (lf 1278053)) (node (lf 53330676293663) (lf 62128917192781) (lf 8657838145) (lf 12214681654)) (node (lf 95669055742114) (lf 118761685926038) (lf 3260741) (lf 15033253984))) (node (node (lf 11476787339) (lf 3959840811) (lf 1876195) (lf 3473791)) (node (lf 47830836371463) (lf 13490512009) (lf 132506722107568) (lf 737310)) (node (lf 1400995) (lf 132506252353737) (lf 3211535) (lf 16643981370)) (node (lf 96768768655502) (lf 136903762043093) (lf 3359063) (lf 136354877866086))) (node (node (lf 96216999387271) (lf 4362543153) (lf 1908841) (lf 15369109520)) (node (lf 48932092846103) (lf 6241755211) (lf 2039929) (lf 13825064995)) (node (lf 56628540203047) (lf 117661972979858) (lf 3326245) (lf 15435874371)) (node (lf 1080961229026328720) (lf 8265118743802991411352) (lf 3162467) (lf 1080961229026328720))) (node (node (lf 936845489248256136) (lf 125358554317000) (lf 9150634525732254580904) (lf 123155503644696)) (node (lf 10738704532) (lf 12322848423588720590862) (lf 136904768684216) (lf 100067235512366)) (node (lf 8486322021408760414342) (lf 14832803989) (lf 3473719) (lf 14362124374)) (node (lf 16443154581) (lf 14832738461) (lf 3178861) (lf 16443154581))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1c0a3e5c43b0921 0x19523e6c1c90396 0x193e3e6864f038e 0x1f3618c840305f5) (w 0x1f3e134826f0895 0x1f4609a813b0899 0xc223e9c2c104fd 0x178a3eac30d0572)) (q (w 0x18e42a547d78c72 0x1f6607b87368a97 0x1f763c787db8d8e 0x1e922b5c62d0ad5) (w 0x1a123efc79d08c2 0x3dc39f47e18776 0x16523f1c7970d9e 0x1f9613385958a76))) (q (q (w 0x1f863df87e10f39 0x154413385390b25 0x1f9e316862a8b27 0x99c274858f8b1e) (w 0x1fae1e5827e8fd3 0x1bfa2b4c6390ad1 0x175237fc24f049a 0x13ac20f862b0c5a)) (q (w 0x47c202841e8bab 0x1fb623084e68c57 0x144a3f7c7d90f1d 0x18a229ec53d0c6e) (w 0x18e431b47f18c72 0x1fd628985d30fe7 0x1f5c31447f7883e 0x1b2c19286488ff3)))) (q (q (q (w 0x16842e8855c8ff7 0x17a23fec271028a 0x200622887ff8a6e 0x1982401c0f70d95) (w 0x1fcc31448058092 0x1fb63f685130fe7 0x12023f8c7f10af1 0x9418548078312)) (q (w 0x202e17487d29013 0x18e4304480d8616 0x12bc31bc637101f 0xcc413f48118a26) (w 0x15740a248138656 0x205604e81088abb 0x180240bc53b0aa5 0x9c4248859d0c4e))) (q (q (w 0x14ac2c382468923 0x6b2123c1450ab2 0x71c133452b82be 0x161e32085128ab3) (w 0x154c289853b0c85 0x15b4306854e8aa7 0x206e140830a9033 0x85a40ec0f70d81)) (q (w 0x200c3c9481f8152 0xc94091841e9007 0x208606783a28247 0x208e125824d0e19) (w 0x1afa406c80d0619 0x1b02200c401080a 0x100620087890816 0x1ad4412c197035d))))) (q (q (q (q (w 0x46c32d48278d62 0x13942574829823e 0x1824133841f1057 0x822416c58d0ba6) (w 0x114c23f482f8446 0xb5c1824831857a 0x12fc17884ba9067 0xae416083a2906b)) (q (w 0x178e40785e2906f 0xae4154832904fd 0x46405881109073 0x5d422b483b84b6) (w 0x1c3c3a7846f107b 0x20fe3ab87530e06 0x10aa420c3cd09fd 0x176c2ec48438666))) (q (q (w 0x16de30685b6908b 0x1ada423c33f0855 0x212e36088498a3e 0x213633a851f0cfd) (w 0x15bc427c5db0b71 0x214e28f869c90a3 0x14d42be48558d2e 0x215e20386be8a6b)) (q (w 0x1cc2129c2530d69 0x1d1a42cc7270a3e 0x4242dc7890a3e 0x1b7400846e58dca) (w 0x1ba637480108dbb 0x9fa36cc6d90021 0x10ac1fb83f3065a 0xa84182485d884e)))) (q (q (q (w 0x18f631e851290bf 0x9fc1fb83270851 0x218642e83d707a2 0x218e1fb83f304fd) (w 0x15b23f5c3c10fd5 0x83438748658a6e 0x21a6193827e90cf 0x1d9a435c74d0e86)) (q (w 0x1af2436c6bb081e 0x21b64368411081a 0x1bae13f86eb0021 0x16022bcc6390af1) (w 0x18b42e0486f8a72 0xe442a6c54d0b83 0x18a431c85be90e3 0x92c12b86b68b7f))) (q (q (w 0x1b5636a801090e7 0x144c2b6860d0c7d 0x15c243bc1b110eb 0x17042da45718a76) (w 0x21ee0ba821c90f3 0x13ea2a8c5390aa1 0x88c3d2487d879a 0x107243fc7170e92)) (q (w 0x9c2440c5390bb2 0x14cc2af48838b32 0x50410e4533828a 0x964381455f827a) (w 0x221e19f8862910b 0x1b2a2e4c6350b91 0x1b3a443c6c5110e 0x1092444c6b70a32)))))) (q (q (q (q (q (w 0x11e4431827f0672 0x222e27d84ff09aa 0x1d5a446c5190f0d 0x1aea447c5150a3a) (w 0x16dc2a7489185fe 0x1d2428b87569127 0x147c28c87a4912b 0x1941854895912a)) (q (w 0x15ae2b5857c912f 0x153c2dc81111121 0x15b42b785370a72 0xc1402080688a73) (w 0x21c4088456d8616 0x1ac412b87008adf 0x97412a86b48afb 0x16d22bec57d04ab))) (q (q (w 0x215c35e45b98c5a 0x103c205877a90af 0x5d40e0485790ae 0xc24155804310e3) (w 0x1e3a448c0650616 0x1d523dec7bd06aa 0x1e5a44cc74706aa 0x113a44dc6cf0816)) (q (w 0x164c088489d88c2 0x1b44008459384a2 0x157e2af80108da3 0x1b22370c6e10021) (w 0x2286366889f885e 0x442451c42f0f3d 0x229612e81b11032 0x41a41cc839097d)))) (q (q (q (w 0xd6c1cf48a787fe 0x5f2455c3c11153 0xb0c23f417d827a 0x7ca456c4bd0976) (w 0x176c32048af83f2 0x154e2a981108c83 0x22c6220844509f1 0x22ce13b827d07b9)) (q (w 0x22d616082c7097d 0xd3245bc5370c15 0x17d21a6c27504f2 0x71413346398c72) (w 0x22ee31686149173 0x186a2fac80f0be9 0x62c0ee453b8a76 0x203e15180308c37))) (q (q (w 0x22f638a815f0f1d 0xc2a45fc62909d9 0x18c429048c1861e 0x51400185551187) (w 0x231e26784ea918b 0x149629385250005 0x6ca293c6350c25 0x14840014613832e)) (q (w 0xae415545218a46 0x2326016830a8a47 0x232e10687f109d9 0x148e18685230611) (w 0x1a32466c1a30341 0x9fa467c2210446 0x14dc2bf48d1865e 0x2356111826691a7))))) (q (q (q (q (w 0x164246bc46109d9 0x1ada29bc60b0a6e 0xde426e45918446 0x17ee30685fa8c17) (w 0x17a2306c1830379 0x114410485e991a6 0x65c24448d38a22 0x17de31a85f691b3)) (q (w 0xcbc18546358af6 0x185431685f891b7 0x237626284850c2b 0x12e246fc6150915) (w 0x70c25f48e188e2 0x16b631885ac91c7 0x6fa472c3330849 0x71433248e78386))) (q (q (w 0x1c2e0d581c70e16 0x1d5a46bc50d11ad 0x102c35b48e9844a 0x7f428548eb8e8e) (w 0x18b631685e691db 0x21ae3a1832d10d5 0x132a477c37704fd 0xe7a29dc5830a76)) (q (w 0x54c0f148f18576 0x12f40c6847e91e7 0xf0c13f48f58972 0xa8c1d248f7877a) (w 0x23ee1ea827e91f3 0x8f247ec1e50439 0x1fe422648ff829a 0xdc413f47f991ae)))) (q (q (q (w 0x240e1d884ea9203 0x77a473c8e7095d 0x1d420efc1e1029a 0x8e20f0c74f085e) (w 0x63c23e49058316 0x1222483c4f709f6 0xcb443449098bf6 0x242e199830490d3)) (q (w 0x87410b818502f9 0x19be3378010921b 0x9c400188c30b31 0xe7c1b884268b33) (w 0x51e0a380109187 0x109a487c33f04fd 0xa9a488c42b05de 0xc9420f49138576))) (q (q (w 0x183e2ed860e922b 0x13ea410c7eb1041 0xe9248bc4f7031e 0x7c410b48f191e2) (w 0x144c3f984ea9233 0x1fd63fa841a8fe7 0x144c1f485c90c75 0x24761e2839e9237)) (q (w 0x1094213812d0695 0x132a48fc27904ea 0x12fa490c48b048a 0xf4413f492388de) (w 0x117c25f492587ae 0x99c27681c3124f 0xf3c47d4929844e 0x243e19c890e91f7))))))) (q (q (q (q (q (q (w 0x5b4008819d02b1 0x126413f492b82ee 0x702496c8b50976 0x9c2b6460d8c1a) (w 0x183c2ec492f8616 0x183e43785c48bb3 0x1534088486f8416 0xc64254454d871e)) (q (w 0x5c423984569263 0x24d618a841e9267 0x5f249bc0f70d61 0x19042e249398306) (w 0x24ee1c886418a26 0x86a31dc63b0a25 0x9c249ec16f045e 0x12c427b45a38b46))) (q (q (w 0x12a42f1844a927f 0x17162ed85c48bc7 0x24ee060825b1275 0x190c2c1c5970b05) (w 0xe7a2cbc5130416 0x1fd24a0c39b005a 0xa41824943824a 0x9418649458612)) (q (w 0x25261998944928f 0x252e4a082a90735 0x253618289450555 0x241a4a7c3190959) (w 0xf142124951878a 0x85c015817c92a7 0x24fc2124955842a 0x18de31b851292af)))) (q (q (q (w 0x85a4acc4610895 0x61427f495b8132 0x115a4aec47708ae 0x258623b895f82e2) (w 0xa9a2cec59d04e1 0x258e22a8457005e 0x1172152c2a508b9 0x13da403c455100e)) (q (w 0x9c185496588de 0x25a60c4847c92cf 0x252a2d0c5a104e1 0x176c2e5496b878a) (w 0x176e060820a8b97 0xbea2dcc5b90bcd 0xa243e645e78512 0x25be150839a92db))) (q (q (w 0x99a4b8c46f0971 0x5040f949738442 0x5ee09e817a83e7 0x13720c0c13d0301) (w 0x50c21a44dd888a 0x67e09f819e886b 0x5fa0d0c13f0341 0x1104418417f827a)) (q (w 0x1276221849c9063 0x120223ec44108f9 0x110423f44818882 0x22be0a088ae88ff) (w 0x2332305c4450c15 0x10e423448cd827e 0x134621e84d088d3 0xa52315c51f0c55))))) (q (q (q (q (w 0x9ac16a429584d2 0x9ae13582d285ab 0x11aa0cdc1370335 0x10e423642d38872) (w 0x11b621e84d288d7 0x5920f7c13903dd 0x10ec2494165826a 0xd6613683588927)) (q (w 0x5a20ccc1370331 0x4d40b34169826a 0xa4e134829282cf 0x10ca148c2690521) (w 0x4ec21844338276 0x134e202883a8863 0x24f241dc0cb1155 0x146c09148ab819a))) (q (q (w 0x20be126882e8247 0x247a48ac51b1229 0x4fc495491f87ea 0x209e2be88269257) (w 0x222a49ec1371189 0x1464416488b9162 0x14be2978002905b 0xa298c5310005)) (q (w 0x14b400145298a52 0x14b62aa81448007 0x5122aac5570289 0x166c13841458ab6) (w 0x9c62cf82708aaf 0x144a2adc6430a25 0x18c42ef45138c7e 0x167e31885a48b37)))) (q (q (q (w 0x151a2a1c6310a85 0x18c42b045478c62 0x159631885648ac3 0x15522d2c6330b99) (w 0x18cc2ab45558c66 0x1736313861e8aaf 0x1672294c6270a51 0x181c2f7459d8c4e)) (q (w 0xe30380028bbf 0x9c20a2c6070289 0x17442d442718c0e 0x16be2e885ae8b53) (w 0x1682297c5d10a5d 0x162c2bb45a18ba2 0x14c62c585308aef 0x4209ec13d0021))) (q (q (w 0x50c008414b8296 0x4fe09f80108287 0x420a0c1410021 0x1abc00841498292) (w 0x174637780108b17 0x422f7c6f90021 0x1bf400846078dee 0x189e37980108c3f)) (q (w 0x562008c64d0021 0x340ac40098012 0x3e0078158801b 0x10c20acc26f0865) (w 0x10dc0ac443184de 0x10c621b843082b3 0x20c2219c43f0869 0x1444844358312)))))) (q (q (q (q (q (w 0x18ce207893a8c63 0xc1231fc2eb0849 0xb442f346438502 0x193649b87008bcf) (w 0x2432232c4650ff9 0x1632357c0070132 0x14bc2ba46ef8a7a 0x13ac2df838e8aeb)) (q (w 0x16fe24a88f489d7 0xc14379c04105b1 0xa0c2cc46f78616 0x2641af42838516) (w 0x1bf609684288df3 0x99a380c3f90676 0x163c27648318dde 0x70c22f858f84ce))) (q (q (w 0x1b42448c4bd0972 0x1b46006800f0012 0x13aa49bc1830429 0x172c2f544eb816a) (w 0xb44144844b07d2 0x14155830a8bd7 0x25d616c893b8082 0x2a41d14977929a)) (q (w 0x25ee05a838e92f3 0x1312275c22509d5 0x16842f8497d899a 0x15542f684688be3) (w 0x12142fd85c288d3 0xb44144842f071a 0x11440d45ed86aa 0x1934383481b8722)))) (q (q (q (w 0x1c1c20586b08c9b 0x14c42d582928d63 0x1c1e23789628b57 0x12ba4bfc93f0a15) (w 0x1aba29bc2670a6e 0x38408046af8136 0x260e01483a49303 0x12124c2c45f0971)) (q (w 0x1c2436849878926 0x1c26168891a8da3 0x9fa14ac0190529 0x181248dc3fd07fe) (w 0x7fc08449898a66 0xe6c04c83609317 0x11c422a498d8746 0x11524c8c29d131f))) (q (q (w 0xae425c4993853a 0xb0c25d4995857a 0xa5417d4997897a 0x54180429585fa) (w 0x412145c28b0722 0x1344273499987d6 0xb8c16f82fa89a3 0xbfc00a85309337)) (q (w 0x16742e783f0933b 0x173e16a82fa8b3b 0x12422d4c5a90ab9 0x1184254849185ce) (w 0x268614083a2933f 0x268e17382df0909 0x64a2f9c5330be5 0xaf422b49a5806a))))) (q (q (q (q (w 0x261422549a788ba 0x26a62c68266930b 0xe324d5c90f0851 0xef421349ad8512) (w 0xae44c649af9356 0xa744c649b184ea 0x14cc312429d84ea 0x26d614f83a29367)) (q (w 0x5ea440c8810b0d 0x26de22b8455005e 0x87410d81f503e5 0x26ee15b87fc9373) (w 0x87c4dec3a709f5 0xd5c05c8392937f 0x270e23c827e9383 0x27161e483bf04fd))) (q (q (w 0x264a4e3c47508a9 0xaec4b1499388ea 0xf4c13f49c988aa 0xbbc3e949cb87b6) (w 0x114c10d47d386ee 0x273606884ff0746 0x273e26b822d09f1 0x16c24e8c56302cd)) (q (w 0xbfc2e780510a62 0x6622d8c2891382 0x13122e7c52d0aca 0x164a4e9c63d1176) (w 0x117c22a49d58096 0xd441ab859893af 0x276611884fe86af 0x276e17482eb12a5)))) (q (q (q (w 0x4124eec375020d 0x123428549df8226 0x26b61aa89ac93c3 0x22ec31e46418c82) (w 0x27960ec84c093c7 0x1152321c2cd0c85 0xaec4a649e78542 0x15542b949e9860a)) (q (w 0x20241d141cd839a 0x135448345738546 0x11b4262480984ea 0x27b626a827e93d7) (w 0x25ea4f7c12901fd 0x74149497b875e 0x26324f8c38f071a 0xc224f9c275052e))) (q (q (w 0x155c2d349f5807e 0x16a62d4829093ef 0x23ba4fcc0c10221 0xaf418248ef85d6) (w 0x27f6069839e93f7 0x12fa468c32911a1 0x1bcc18549ff8316 0xf72379c2a110be)) (q (w 0x1bda500c27304f2 0xbac4804a03852e 0x28162d086229203 0x12a4503c5d9083d) (w 0xa960bc82a49413 0x25ba505c36f06c1 0x283615083a30132 0x13ea507c1290205)))))))) (q (q (q (q (q (q (q (w 0x13544bf4a118422 0x115416388069427 0x285e1bd8100942b 0x142a50cc4cd0a15) (w 0x8dc27f4a1b8962 0xa644e34a1d88ee 0x287e0c1817a938f 0x107c27684a704cd)) (q (w 0x14f442287e70b1a 0x12ba510c5870c7a 0xd541c745d98bb2 0x289605081029447) (w 0x12ba513c3550719 0xd542a64a2988c2 0x13bc285454d8166 0x28b624a8a2b8972))) (q (q (w 0x28be13982bb0ded 0x15de0f785770b45 0x142a518c4d709f5 0xf544314a3389ae) (w 0x12e251ac42b0852 0x112a51bc27f05e6 0x11bc22a45e98bd2 0x28ee19388fa9473)) (q (w 0x4f251ec52f0c45 0xe8a51fc02b0132 0x15940cd4a418546 0x89c3924a438a5a) (w 0xe8c1b7880c948b 0x14c2523c8f90546 0xfd413f4a4981e6 0x29362128a4b87f2)))) (q (q (q (w 0x1c6c007800d0da9 0x29461fc8692949f 0x287e01381b7143d 0x293a529c0f70e19) (w 0x17c0df4a4f8012 0x295e07b86b294ab 0x1aca52cc1d10379 0xc32529c71514a6)) (q (w 0x5fc0e04a5b80ca 0x3dc38a4a5d8c1a 0x23340e04a5f8e1a 0x4ac3494a61837e) (w 0x29960d081b894c7 0x6fa2b7c0b30add 0x5b422b4a6783ae 0x1be61b786f894d3))) (q (q (w 0x1342535c2e905b1 0x1c6c52744d1940a 0x281619a84288e37 0x293e128851f0b0d) (w 0x163e0e384610b1d 0x19fa536c18902fd 0x29be110887f079a 0x11324c2c7ff1309)) (q (w 0x133427e4a718c5a 0xe6c51f83a294e7 0x5340e888ac94eb 0x29e60ad81c094ef) (w 0xc2a53dc0970281 0xaec1544a6b94d6 0x86a53ec3a5073e 0x4f40e04a7f82ea))))) (q (q (q (q (w 0x6240bd4a81827e 0x19f20bdc45508ba 0x29bc38b4a83824a 0x23e41b783a294df) (w 0x10b42454a858546 0x2a26150845c950f 0x5ea545c2bf01d1 0xd3c265417b8542)) (q (w 0x6140f98216951b 0x2a3e4dc817d029e 0x194a0b0c1611189 0x7a42644a918392) (w 0x2a5645887b69527 0xa4613489f70521 0x6b24fbc5270991 0x7a41044a978ae2))) (q (q (w 0x11044f387a89533 0x71c4b94a9b887e 0x110c25c87ae92e7 0xaf41d14a9d8882) (w 0x9c4dc4a9f858e 0xe9c4d04aa1951e 0x9c014845c9343 0x9cc41b8a029547)) (q (w 0x280e0af879c906f 0x115a46dc29b11b5 0x56c0d64aa588de 0x249e1878926954f) (w 0x109c21583f510d1 0x2aae434842a9553 0x2ab642e8a3b1469 0x1a6a557c29910c5)))) (q (q (q (w 0x56c47e4ab187f6 0x2ad617582d89567 0xaaa55bc2bd0555 0x10bc2634ab98576) (w 0x2af623c84b89577 0x2afe02680550c91 0x2afc35d80490cad 0x10041e2886c957f)) (q (w 0x2b0618e84ae90db 0x1bfe37f88850e1d 0x221628d83191411 0x1c5a504c0550aa5) (w 0x3041c74a039406 0x1adc08e86549587 0x21bc4bd4ac58e92 0x1a9c442869c92f7))) (q (q (w 0x62c27c4ac78d32 0x2144148ac49593 0xc6417e4acb8226 0x24c628d8930959b) (w 0x2b3e3a180550d6d 0x1ecc00680090bdd 0x3400486d88bdf 0x94c3594ad18e6a)) (q (w 0x4fc09e81b884a7 0x1c32569c00d0012 0x95e129825b04ae 0x162a569c00f15a5) (w 0x3c3628009001a 0x3c36e4ad58d8a 0x2b5e3a68009001a 0x1d1256cc9a7054d)))))) (q (q (q (q (q (w 0x6e256dc74f0512 0xd7a56ec18b030a 0x125c53b4adf86e2 0xc6c192877494ef) (w 0x1e5c1dd867c95c3 0x2b9654f847e95c7 0x3ea573c90f097d 0x2b5a07dc0030a92)) (q (w 0xbea125cad10496 0x5cc10e454985a2 0x2b5c12786d095a3 0x2bae217871c95d3) (w 0x1c6a576c09f01fd 0x35a577cad7049a 0x162a578c39f1282 0x115a579c05f00b6))) (q (q (w 0xd0413f4af58866 0xac0df4af78676 0x74456a4af9804a 0xb1c4b44afb83aa) (w 0x107257ec4f909f6 0x1b144314aff8632 0x6fc01f81a09603 0x62c0c2814d15ba)) (q (w 0x2c0e23084aa95bb 0x76c56a4b05838e 0x21e417d4b0783b2 0x11bc25d4b09871a) (w 0x2c3648d868e9617 0x18f4587c8bb0995 0x62c2804b118a3e 0x11ec25c84bf0a12)))) (q (q (q (w 0x1b14431888707aa 0x11ec4ff4501893e 0x2c5628f87f69627 0x131a58bc90f0849) (w 0x1b1c0f488a113c6 0x61411884570d66 0x133423d84ff0866 0x94c42486b50d9a)) (q (w 0x104c200847b13b2 0x135448b4849922e 0x1b0428086c5162e 0x135c27b45019092) (w 0x278e4ab850a9093 0x2a341c14b1990c6 0x228413f88bb03d2 0x142c24a863d0d9a))) (q (q (w 0x1b0428f8b0d0d8a 0x21cc3598b190802 0x1b140fd822d0d6e 0x11e426b89650d8e) (w 0x2b5426b884909f6 0x142a280c6b50a02 0x23ec4318a8d892a 0xd545884b198d8a)) (q (w 0x80435f86b703ca 0x1af41bd86cd1142 0x142c24a89c504fe 0x1b0420084f50d8a) (w 0x1b1c27784791632 0x2b544398b0d08de 0x1ad4362847b08f2 0x141c25c42018a02))))) (q (q (q (q (w 0x140436287d3161b 0x140c5644b118402 0x2c52564c4b9097e 0x243c43686c1024e) (w 0x1adc27c84d511a2 0x2bec0c586490afa 0xc3c1d386c5160e 0x4943fb486d9592)) (q (w 0x2b742be86b70a3e 0x100436084d509f2 0x272c47d827f0cd6 0x1b1443684bb092a) (w 0x2b24160830f074e 0x21b6100850115aa 0xd5405a81e912f5 0x1afc3598253043e))) (q (q (w 0x1ad44e784f90d9a 0x19ac360840109ae 0x27144e588fb0d7a 0x2c444368a33092a) (w 0x80636285010402 0x9fa129c2d10d7d 0x70c3f245018686 0x21b62dc844a8fcb)) (q (w 0xd844c680070551 0x63c163848092f7 0x65c2434ac989ea 0x2c5623b84569623) (w 0x13aa58cc8510361 0x18c18444eb8762 0x13fc3674b1b866a 0xaac17586f6963b)))) (q (q (q (w 0x246c2854b1f929a 0x147c11088309643 0x20042894b23824a 0xec43394801885e) (w 0xb0c2404b258e7e 0xeb41d8867e964f 0x1a341d787a49653 0xeec33d4b299652)) (q (w 0xeec3354b2b8efa 0x7e404d81f2965b 0x11f425b81bc965f 0x9e41a54b318586) (w 0x2cac3c3434b84ea 0x7e410a47879652 0x2cae069858a9653 0x2cce1cd82bd1295))) (q (q (w 0x7ca59ac03f0371 0x2cde10d8215012e 0x9e41f9849d0a15 0x2cd659a81be9673) (w 0x2cee1398925108d 0x2cf61998345157d 0x2cfe0c68189037d 0x2cc655b8b310615)) (q (w 0x1f5613982d90fa9 0x9f422083df09ed 0x1b025a0c277088a 0x20a64148649024e) (w 0x3c25a1c8f70855 0x2d1623f82c70592 0x1be25a3c38510ad 0x11044b446f9872a))))))) (q (q (q (q (q (q (w 0x2b164148ac492d3 0x2b0a5a4c32f1579 0x101c5114ac3881e 0x29de0aa8a769447) (w 0x179a568c0d515a1 0xb044d845e78812 0x26b620489ac9363 0x28ba4e0c40f1381)) (q (w 0x103c4fc4a2f8582 0x10162028a4e93f3 0x2bfa442c4031109 0x14545824a4f8a36) (w 0x202613e880895ff 0x25ca320c4090c81 0x22c457e4973849a 0x2c160aa8b2095fb))) (q (q (w 0x24b23f6c5150fd9 0x1034145492d82aa 0x1536205854c8517 0x11920b0c13502c1) (w 0x103c2b744658872 0x15be2068b08881f 0x163a584c24d1645 0x147c4a1458f849e)) (q (w 0x17ae20685ea9287 0x2242563c401158d 0x146449448918a32 0x16c620885b09253) (w 0x27ca513c407144d 0x96c4fc4b218792 0x2b362018acc93f3 0x25ca527c403149d)))) (q (q (q (w 0x102438449738a3a 0x17b620685ec8e13 0x2cc22c7c51d0b1d 0x14544cf460d8c1a) (w 0x12760d2849c933f 0x1620f7c57503dd 0x260a02cc5290a82 0x5cc4dc4529804a)) (q (w 0x15d60eb8ae68a83 0x1ff24c1c42f0899 0x114c5364b23891e 0x6940d04a6d805e) (w 0x2cc25a5c0431663 0x113a598c1b9166a 0x56c0df4b4d8512 0x1c0be4b4f808a))) (q (q (w 0x110c25d4b5183e6 0xa242b74b538882 0x2d5e15483a296ab 0x2d660ba816b1159) (w 0xaaa57ec17515f9 0x10c29147d58faa 0x115c4d3848096b7 0x2d7647784288903)) (q (w 0xb4a5afc56302c9 0xc743b542d38be6 0x1942c545f38cb6 0x29ec10a4b6180ce) (w 0x2d960f8821496c7 0x187a5b3c00f1501 0x1edc004800d001e 0x2b6656c845c8c3f))))) (q (q (q (q (w 0x1e8c3c48a230ef9 0x2dae168848a96d3 0x5945b6c5550ac5 0x2dc643986b496df) (w 0x1aa5b9c373073d 0x2dd60df8b35004a 0x1fa164c2c90079 0x34410b4b7780c6)) (q (w 0x2dee1aa84c496f3 0x50a5bec3f911ed 0x10fc004800d001e 0x2e060ba848096ff) (w 0x27ea5c1c00f0279 0x13a24fdc47d0586 0x75c0de4b8588c2 0x2e26016821a970f))) (q (q (w 0x288a5c5c4250d81 0x2b445954b8d8762 0x9c012821a9657 0xb0c16084fe971f) (w 0x2e4e068866a9723 0x19225cac527098d 0xd542f54b978392 0x2e6606982168bd7)) (q (w 0x232a5cdc2890d75 0x232e11283b1016a 0xc025cec1e90415 0x19aa5cfc587109e) (w 0x19ba5d0c67d0816 0x24341800d001e 0x2431346838d06 0x1eae3d5800f001a)))) (q (q (q (w 0x2e8e0078009027d 0x3c00680090dc1 0x57c38846e18ede 0x3dc34d4ba58ee2) (w 0x17ae21785ea974f 0x10bc5888615098d 0x11bc4db461583d2 0x2eae217878e9753)) (q (w 0x2eb643982590e19 0x57c58886350411 0x18d60f48259085e 0x11ac17083690be1) (w 0x122c26584c70566 0x65c31a844d08a2 0x15fc2fd87ff085e 0x7a4104857b0a4e))) (q (q (w 0x19ea2bdc25902be 0x22022bfc0c10162 0x2437445f18a2e 0x1fda31ac00d001e) (w 0x21cc54c467b8a2e 0x9c0d081bc9533 0x3dc3474baf800a 0x102420586ba9763)) (q (w 0x2ed65d886949767 0x19cc35a80b30e59 0x19c40598712976f 0x1a84431457f8afe) (w 0x1e6c31a471387f6 0x3c00485d08c6b 0x2a623d4c7a9001a 0x65c0af81ad0ad6)))))) (q (q (q (q (q (w 0x1c5c398879f0f3a 0x17ba2b5cbad0f46 0x57c45245ef801e 0x1cdc35a80b10092) (w 0xbf2452c6730ca6 0x1cc25d6c1af10a2 0x156a5dcc789103a 0x57c3df4a97952e)) (q (w 0x23c2654bbb8e4a 0x3dc3644bbd82c2 0x2f0607b86cc977f 0x83a5e1c0c10419) (w 0x10f42ae41e783ce 0x2f1e26b8894978b 0x1daa5e4c0f70f11 0x17145b44bcb80aa))) (q (q (w 0x2a4e1aa8a92979b 0x26f25e7c25116e1 0x110427b49bd899a 0xb443dc4bd1888a) (w 0x2f4e17f82fd0512 0x2f56385864f0ea5 0x209438f815f0f71 0x14643e34bd78362)) (q (w 0x88c4184bd98a3a 0x2f6e14482fe9063 0x24d247fc15311fd 0x33410d4935876e) (w 0x2f7e23385a297bb 0x6b40d7801702d1 0x2f8e00d816697c3 0x2cfe22b8b3f0901)))) (q (q (q (w 0x2f825f2c0f70ef5 0x59a5f0c52d0ac2 0x121a5f3c52d0ac2 0x121a5f4c23f094a) (w 0x1940de4beb8bf6 0x2a8e5518ad897db 0x13e2033c06714c1 0xf6427d4bef88de)) (q (w 0x2c560b68b1497e3 0x10aa5f9c3450979 0xfd457b4bf5866a 0x1c04492842b084e) (w 0x2fe60e58ac097ef 0x10aa5fdc045037d 0x2f42904bfd95ee 0x3006193892497ff))) (q (q (w 0x36a601c09d01fd 0x21a42124c05813a 0x30261b4846c980f 0x2f9635e8be50e59) (w 0x109a573c47915cd 0x2bda605c9ab079e 0x285e2138429142e 0x109c21483d115ed)) (q (w 0x303e28a8b84981b 0x113422882b308d5 0x22d4179827e8567 0x43c10742f3897a) (w 0x3cc290446b8366 0x2ffa609c52d1823 0x23ec21540b7816e 0xfd61fa83f910d2))))) (q (q (q (q (w 0x10a421583f911f5 0x2ffe08f86bc87f3 0x132a60ac4d511a1 0x10c4604c4c71812) (w 0x14b4299859b0c4a 0x3066027852e982f 0x1af237ec3450df9 0xddc1794c1b8afe)) (q (w 0x307660c855c85e7 0x109a60fc333097d 0x30861fd83d90256 0x6ba611c863084d) (w 0x12644e148199032 0x140224cc4bd097e 0x270e24c8501867a 0x85459a8af914f5))) (q (q (w 0x1fda612c17514fe 0x132a613c929061e 0x2cd45324c29885e 0x11f416384fa94cb) (w 0x257a615c9cf09ae 0xd0c470495f831e 0x26264c4849291c3 0x30b6588848b05c2)) (q (w 0x12fa617c2e10925 0x3022238c4710686 0x2042618c1ed0c4a 0xf6c27f481188c2) (w 0x122a1edc23308ea 0x30ce217863b0bee 0x142a61ac8730a79 0xb4446c41f983f2)))) (q (q (q (w 0x30de0b58b3691b3 0x2a9e0cb8aa708ad 0x303261cc8fb084d 0x71446a4c0d825e) (w 0x1c6c23d87209877 0x9a413683928e37 0x30fe0df864c987b 0x1992620ca090d31)) (q (w 0x2b8657086570632 0x12fa621c04b0aa5 0x311619b847b03b6 0x19c64678a450ce1) (w 0x233e46788e90ce9 0xe142bf80b50cd5 0x2cc02a811091d3 0x2e8e0068ba2948b))) (q (q (w 0x311e26b823509f5 0x21da624c3670b39 0x60c4db487782be 0xa4e2d382929897) (w 0x1fd42e283e3071d 0x1ecc2f745a78b0e 0x199c11186508bdf 0x253e0e3894e989b)) (q (w 0x195209ec13d0429 0x1d3a627c743009a 0x1d0c3a387510bce 0x314e0e38ace98a3) (w 0x1df63be851f0e89 0x1a5262acba70d29 0x3dc35b4c5781ee 0x196262dc74718b3))))))))) (q (q (q (q (q (q (q (q (w 0x1b5c1234c5d81ee 0x5c459b4c5f8e66 0x318e5e4873098c3 0x139e21e843909cd) (w 0x1c9a632c0f710b5 0x11bc27f4c5b98b6 0x1dec060871498cf 0x31ae07a859898d3)) (q (w 0x1ea636c1d90101 0xcdc6364c6f8066 0x31c648d810098db 0x39a639c4d509f5) (w 0x50409e4c75813e 0x50607b8796827b 0x317a63bc0bd1825 0x71c4184c7981ee))) (q (q (w 0x57c5a64c7b8a32 0x88c1d684ec969b 0xa242284c7d8a3e 0x1c44111877898ff) (w 0x2400786069903 0xd542654c83801a 0x1d6c3fe4c8583d2 0x202643c78b0dc6)) (q (w 0x14ba644c1c3008a 0x275c4984c8b81f2 0x3dc39349d78502 0x323e24a8970991b) (w 0x1ada085c10b1445 0x68c5d14c91991a 0x32560af89829927 0x325e3978ba70d7d)))) (q (q (q (w 0x1ce264cc15b1531 0x3dc35d4bbf977e 0x327608e86469937 0x1f025cbcb970d95) (w 0x1a3a64fc73b032e 0x2f0439e4c9d993a 0x1cac02a86b49943 0x2a46548873a9947)) (q (w 0x1a54652cba70d1d 0x2efe5df8790994f 0x2c42654c3290979 0x50439f4cab885e) (w 0x32be5d3872e995b 0x32c608f81190ce9 0x32ce08f81250cd5 0x19cc65ac0f70cd5))) (q (q (w 0xebc05985a6996f 0x3400486e48b4f 0x1ebc6414cb9801e 0x32ee62e86529907) (w 0x1cec65ec0f70f25 0x32e63c68cb8997f 0x1da2660c3bb0e7d 0x33163958cc381ee)) (q (w 0x28c2646cc8d0e8d 0x33043394a31845a 0x154c2e0881a9983 0x206e3fb830f0c7a) (w 0x1342620c2551881 0xc8417187e706da 0x1fd431e84610fda 0xc643fb44d18cf6))))) (q (q (q (q (w 0x33260838c54998f 0x332e108839908b9 0x333608880491975 0x1bcc42f82ed0979) (w 0x1cac64d8768999f 0x114e22984be9937 0x2a6c50a829d100d 0x2a3a50ac4470542)) (q (w 0x334635789b9005e 0x2632630c14f18c1 0x334e150896f06e6 0x1e3a66ac2a10745) (w 0x245c14cd781ee 0x14f445f4b83801a 0x1546618ca2917f 0x22fa661c2550222))) (q (q (w 0xa844064cd988c2 0x337607b873c99b7 0x2dce3058b7309b9 0x244a497c92f1511) (w 0x288a66fc02d072e 0x32448c4ce18b8a 0x338e07b867c9233 0x18de0e486371581)) (q (w 0x2cda560c02f02f9 0x25525a8c95516a2 0x63422b4ce588f6 0xebc3c24ce782e2) (w 0xebc3964ce98d12 0x1343bc4ceb8ce6 0x6441644ced8cce 0xb260d58bd48323)))) (q (q (q (w 0x23a25e2c1351789 0x21cc41248e98406 0x2f562068bda904b 0x2fe22a4c4090a91) (w 0x14742ac4bdb8a3a 0x100e20189348ab3 0x22e249ac5151605 0x2d4c45648b9849e)) (q (w 0xb4e21c82d2915b 0x2b9a2e7c1370b9d 0x10ec2484ae784ea 0x2c0e0948bf68923) (w 0x30ea206c40d1489 0x96443b4a45849e 0x2fde12c8c7a90ef 0x20e24c4c43b1311))) (q (q (w 0x145c2ea483996a6 0x2f5e4398bd68bab 0x20c2203c40717a5 0x55424c4831849a) (w 0x270e0aa89c28933 0x2e7a504c4111411 0x97423544098812 0x2cee13b8b3a88d7)) (q (w 0x2e725cfc25b1785 0x93c2ac4b9d90e6 0x100e28b84028ab3 0x253a2edc25b0bb5) (w 0x974206494f8a3a 0x291628c8a44881b 0xbca418c5191061 0x7644e142f396a6)))))) (q (q (q (q (q (w 0x282612e8a089387 0x9a43b18a270eb1 0x24d649a87928ec7 0x1b1a5e1c1a51745) (w 0x2c943964b9b9736 0x2f4e6708586964b 0x2fe633481150c8d 0x109c4d5c3d11355)) (q (w 0x31ee144878e9877 0x2f52670c3911446 0x30f43ac4cef863a 0x1cb41d687308eb3) (w 0x30f664e869c8e5b 0xa420c4c18914c9 0x25e2148c44d003e 0x53c61b49798502))) (q (q (w 0x2bdc47b88c2986f 0x15c4412433b8676 0xa84199892e9187 0x1e3c49a8796925f) (w 0x209e41386c8926b 0x1a3a49bc93712a9 0x1cb439f495597f2 0x2bc055853097f3)) (q (w 0x3276401873a8157 0x33c6140815b1139 0xa042658ab308a1 0x2ace1cf83a3069e) (w 0x5ac59a4cf3885e 0x33de18c8bd499eb 0x32c66588cb30d6d 0x6ca0c3c18702f9)))) (q (q (q (w 0x19ca629c1ad18a6 0x157a67cc727024a 0x3446794cfb81a2 0x1fb41b687fc99e7) (w 0x33f623087cf0fa2 0x33fe10e809b1371 0x34064398bcf0e4d 0xfbc190804f18d5)) (q (w 0x1fd433d8553099e 0x152c0884c6b8fda 0x71c18c8055105a 0x1a04635868a8a97) (w 0x1a2e33e86770cda 0x1b3435e8bd30d7d 0x89c345866a97a7 0x32d4571458f8b1e))) (q (q (w 0x163c1dd868b9982 0x34043268c5b0fba 0x206c662458f8152 0x316c1d68bd30a96) (w 0x2a42c780d117ca 0x12ba2a5cd010c9a 0x10ec3fe458f940e 0x2bfc18f87cf0fa2)) (q (w 0x18f4304882d0c5a 0x281e23081c70a7a 0xdc635c91b0209 0x152c5474cb580fa) (w 0x289413f454b8016 0x32d4198832b1236 0x20443634cb580ba 0x1b1465a86bb0632))))) (q (q (q (q (w 0x47c6588ac50d1e 0x19342098c5b038e 0x152e680854b0226 0x1fb265ac03718e1) (w 0x10ec1d984d1099e 0xc8457f87cf140e 0x18f440886090c5a 0x134623081c70a7a)) (q (w 0x39e04e812901cd 0x316c3ee84d10c99 0x27465a44d19a02 0x1b1434780c901ce) (w 0x87c2c58cb1158a 0x11840898413117e 0x47c36388110832 0x152c62d81c709a2))) (q (q (w 0x1fa268cd010c9a 0x2f920c3c939030e 0x152e1d383ad073e 0x33f2268c4d11939) (w 0x18a4273863d0c5a 0xc843ee8a078a7a 0x2bfe33d87f5063e 0x26e2345c0d10d15)) (q (w 0xa043ee889d02b6 0xeec5f2868b0746 0x2c57f83a7075a 0x32d6680863d0c5a) (w 0x1fd418f8321140d 0x33c467f4a078cf6 0x3306069854b0746 0x3304678ccfb0cdd)))) (q (q (q (w 0xe9c1d683bb17ca 0x281e31e862d140e 0x1a8c0e589ef0cc1 0x2e642c6821f04ce) (w 0x152c04a809b0a7a 0xeb43f08be501a2 0x281c3a785d115fe 0x1f8665a8d010826)) (q (w 0x51c0a580dd0479 0x1a3a0a3ccf1027a 0x3fc11ec697023e 0x7cc0fb89ef8226) (w 0x2f4c08f8898940f 0x1aea44cc3ad071e 0x226257fc743023e 0x336410f8a07103e))) (q (q (w 0x161c2e28be5075a 0x22663a68c6a903f 0x226408f86c518d5 0x113c14083a30796) (w 0x34411e811302b6 0x70c59a48999962 0x87c66c8419095e 0x207c06888990436)) (q (w 0x14f431e86090c5a 0x1b1a40fccb108c2 0x207c635c74f023e 0x1b7408f858a903f) (w 0x31c240fc81f196b 0x39c07580371166 0x2f941d68cd9043e 0x86a073c09d0826))))))) (q (q (q (q (q (q (w 0x22ce65880c91132 0x336444c8cff0a95 0x18b407388b3043e 0x104c56284610c7a) (w 0x44c65880c9047a 0x1344680881f18d6 0x119445f40e78fc2 0x39c64e44d1844e)) (q (w 0x1f864d98c0881cf 0x1b3a073c0e70fc5 0x1bbc45c481f823e 0xdbc5ab4899849e) (w 0x132a1b7c36104ea 0x14c409cc1390276 0x2fc05c82870b46 0x22ce1aa8a23144e))) (q (q (w 0x2e1a4d9c04313e9 0x33cc33a49f580b6 0x2d5e3a787550ea2 0x15de26582af0aed) (w 0x1d42614c3551851 0x31c63a787551002 0x1bbc13381c31071 0x2a454746ef98e2)) (q (w 0x1714650800b1446 0x34045f283ad0b0e 0x26b445986ba9073 0x32444948cb69983) (w 0x163431e87e701a2 0x2a3c33d830f0a7a 0x2a3a65bc0e70016 0x20e465b83bb0d16)))) (q (q (q (w 0x29f241ccd010016 0xa0444b436f86de 0x1b2436688011982 0x17144598cdc912f) (w 0xfb431e88bb0b0e 0x702459c7f507de 0x33040ad80651366 0x171445986cd112e)) (q (w 0xfb431e88bb0b0e 0x1f6c18787f507de 0x17143f3876309ce 0xeb42c3863d0cf6) (w 0x134433547db97ca 0x19ca44bc6ad0d72 0x324444b80f71252 0x18f43f380d10fba))) (q (q (w 0xfbc1f6853d0b1a 0x225e33d830f0fea 0x1a9435488010d45 0x85c0f981f7020e) (w 0x70c6388267043e 0x56c18581bd0502 0xdbc4dc80651366 0x19ec1f5830f112e)) (q (w 0x16343ed800b0fea 0xfbc23248978a7a 0x6f44d9830f0be2 0x9bc27282670386) (w 0x18b4228844f0276 0xecc29e858d0c7a 0xa040ad87dd00ca 0xe8c5ab836f1372))))) (q (q (q (q (w 0x225c1d383bb0d16 0x2c31e862d1176 0x20e40738d010fb6 0x1146099810284df) (w 0x33d2272c5bf04fd 0xe9c55945bf83aa 0xd542bb8a268fb7 0x18f445d85870b8a)) (q (w 0x139441d86728aef 0x1abc53e88371252 0xc3c2bb8be501a6 0x106c20f83ed07de) (w 0x18a42e9858d0406 0x1cd4393857d0a7a 0x10bc04387290e66 0x20e607387370e72))) (q (q (w 0xeec5fc868b1565 0x18b42098839074e 0x1b642be863d1176 0x1cf439b8739085e) (w 0x24a436d85209073 0xabc4418543018a 0x139c5118a27003a 0x2f4a44bc763061e)) (q (w 0x3dc44b48b381ee 0x2a454780871782 0x107c2c682031166 0x106c1f783ed0c52) (w 0x17145f2853d0ba6 0x9bc41c857d0b0e 0x20ec272441b81ce 0x225e07b86c50cd6)))) (q (q (q (w 0x28bc44b89291921 0x34c357839f14fa 0x18a42c6841b028e 0xc3c073826f1072) (w 0x15f429e85d3083e 0xe8c668854a8837 0xeb41dd8be50d16 0x162a20dc41b074e)) (q (w 0x10bc2bb483981ee 0x1b6439e8739010e 0xbb447a45778e6e 0x1bdc182827304f6) (w 0x2d5e2738cc09167 0x22cc5ab86ed0a41 0xa0400e82af1106 0x139c1878a23144e))) (q (q (w 0x15dc41c8bc1010e 0xfb41f784e70ec6 0x1fdc31485c51176 0x14f42c3863d0fea) (w 0xeb468080e70406 0x1392043c26f17ca 0x24a4339883b0796 0x18b445d830f1566)) (q (w 0x18f43fb858d0c52 0x1ce42178bcf0a7a 0x1c9c39a87370e7a 0x139e073814701a6) (w 0x15de0698837112d 0x87c57288e304cd 0x26c67f8b9902d6 0x34c494857714fa)))))) (q (q (q (q (q (w 0x18a41878c5910e6 0x21cc29e87f70b1a 0x21c073814709ce 0x139220dc26f0836) (w 0x1ce2273c2790652 0x1cdc39e8bcf1002 0x1bba2bbc2810e4e 0x10d410f857710e6)) (q (w 0x33fc1408b9902b6 0x152c1d1835b0136 0x51c069841b074e 0x21e073826f010e) (w 0x7ca0a3c2271205 0xa243b441f983f2 0x117c55b844b060a 0xb34246878f0972))) (q (q (w 0x65c2178c33090e 0x1e4431685f7061e 0x1e3c31e863b0fee 0xeb43ca872f10e6) (w 0xc8c2d08bc484df 0x27d42328659089a 0x12341a88487032a 0x7940fc84cb098e)) (q (w 0x18b4371878b0eb6 0x18ec2fb863d1176 0x1e54217872f10e6 0x1afc40d87688647) (w 0x161c2e280a919c2 0xa2445987688837 0x84c0ad88010502 0x19f411583230836)))) (q (q (q (w 0x29dc4948cb90f22 0x18a41f582e3061e 0x14f43fa87f70b1a 0x1cbc439878f0e8e) (w 0x1b942df83ad0f2a 0x39c5f2826f0c9a 0x7540b581b88427 0x7c411582168647)) (q (w 0x19f40648323001e 0xc3c53b89290342 0x14f43fb858d0c52 0x1cbc439878d0e8e) (w 0x84c0058be5075a 0x39c5f2826f0c9a 0x24a433e4213810e 0x1cbc4398a8f01a2))) (q (q (w 0x18a42c687f7061e 0x1d1c39788730a7a 0xbdc135426f81ce 0x1a2c441836f0b5a) (w 0x9bc1dd83b3076e 0x17dc245848705c2 0x65c21788730c76 0x1e2c3c787950f22)) (q (w 0x9ae397864d0eb6 0x2acc53e8a2f11e9 0x1fdc18780d30d5e 0x39c31e88bb0c5a) (w 0x123413580d30fb6 0x1e440cb842f090e 0x18ec31688bb0bee 0x1e3c3c6864d0c7a))))) (q (q (q (q (w 0x9ae3ca872f10e6 0x2acc41b84e70fd5 0x309a137c0d106de 0x10bc137867d15c6) (w 0x18a431688bb0f22 0x39c29e863d0b1a 0x21cc3c7878d0e8e 0x134433e426f8f2a)) (q (w 0x87c11589a3118e 0x7c41d382170fea 0xc8c2178cb91566 0x17dc53b81a10f22) (w 0x18ec314862d1176 0x1d6c3a3853d0c7a 0x1cbc439878f0dc6 0x9ac13780d30016))) (q (q (w 0x1cbc07387950426 0x26c4ad4087810e 0x9ae56d87428427 0x1d3c3aa86410e85) (w 0x106e3f285dc84df 0x1d3c3938cab0ea9 0x2ffc3a244358ea2 0x47c137874689a3)) (q (w 0x1f415f82aa84df 0xafe19b805d1166 0x1b1c36686410d75 0xafc137c26f0d7e) (w 0x39c0898413158a 0x15f45f283ad010e 0x2a2a15fc087196a 0xcdc45982ab0576)))) (q (q (q (w 0x32404e83ad04de 0x2b1411e857d09a2 0x39c20982bf1962 0x2b5a137c0870226) (w 0x104c5628b07023e 0x8ac5038218857f 0x2040c38035057e 0xcdc02e8c6d00fa)) (q (w 0x2b140898cb506de 0x61e65880d10826 0x9bc0c3809d13dd 0x21c0738cb1047a) (w 0x8662178b6a830f 0x1d543a387510e86 0x22845b586ba84df 0x9bc08f86bf0d92))) (q (q (w 0x340419b863b0bee 0x27d402d81950102 0x2b140eb8c6b0226 0x300c65a426f8826) (w 0x44c658823d04de 0x21e0738187010e 0x61e362811f0e99 0x1da2137c0870fc5)) (q (w 0xafe5d986bf0822 0x19e2033c17300cd 0x10cc22e4411822e 0x1e3c20586c689a3) (w 0x1c1b088f88a97 0x35415f8577950a 0x102c3c645ad90ae 0x102c37245bf8d8a)))))))) (q (q (q (q (q (q (q (w 0x102c365468b8b16 0x89c29b46ef8f26 0x1f6e43184248e7b 0x102c36447e58802) (w 0xf0c4f9481b8f22 0x1e5420586cc906f 0x202443487e49073 0x225e1e2883b8802)) (q (w 0x85c0ad821f0ff1 0x1be41b0809b19fe 0x10041de83a708c2 0xe94069868a8df3) (w 0xafc42b85ad1066 0x235c11388ea8ff3 0xa044ac87d70c52 0xafc47b88690ff2))) (q (q (w 0x2e841de83a70b7e 0x10bc37c8401078e 0x215c2a588391036 0x12142fa84a88df3) (w 0x118416689e10a1a 0x20e440d842f061e 0x21a41cd83730a96 0x16fc20082bf084a)) (q (w 0x17d642b86ef0df2 0x296c475864f0e79 0x3443458ba10bea 0x144428683a301a6) (w 0xcd4187846110ae 0x44c2d682bf084a 0x100437786f9084e 0xdcc28545f58a96)))) (q (q (q (w 0x2a4462e8b968e7b 0x136c28541c98392 0x5ac0ce800d09b7 0x7243268b35037a) (w 0x1cf41cf80d30d16 0x123430484af0386 0xc0c4ac85e30fae 0x206c21785f50502)) (q (w 0x118441c88570a1a 0x21a419a830f0a96 0x16fc2d682bf084a 0x218c20086ef0df2) (w 0x215c15f88370b7e 0x225c44d41c98802 0xafc2df88370392 0x13da0e4c40110ae))) (q (q (w 0xf0c27245e38a0a 0x17d619983c5077a 0xccc2fa89f30fc9 0x16fc42b81c90802) (w 0x110422184b88393 0x7260e482be8883 0x2a22345c2bd0551 0xa845068a750286)) (q (w 0x333c03a892e8287 0x201c4d78a8902ea 0xf141e188ef0866 0xa8418580410286) (w 0x16b42008a9b10be 0xafc42b81c9088e 0x100419982be8b5b 0x332c27d46f98b5a))))) (q (q (q (q (w 0x10cc39ec96f142a 0xa8447b83a319a6 0x1be40e484471536 0x10042d682bf064e) (w 0x257c63041c990ae 0xbb450f84bc8b5b 0x217c5448cdb0de6 0x1acc20587148df3)) (q (w 0x102c35a47e58392 0x88c475440b8e5e 0x38c06b47f98fca 0x2a241d184fb0056) (w 0x7241508cd3141a 0x215c20083c5057e 0x10cc37c8a14900f 0x20ce2fa84008df3))) (q (q (w 0x70c25782af0b51 0x122c21d81950372 0x1ac418282cd090a 0x56c0af81630502) (w 0x22dc3e8844d12b2 0x18a431787d70c72 0x20cc37788d708c2 0x1fe437c854b085e)) (q (w 0x143421283a7077a 0x16fc42b8b470392 0x1f9415f82f71072 0x254c44d881b0802) (w 0x1ac20e4c8570802 0x56c0af860911ce 0xc0c4ac88d30fae 0xc3c3f2850d0502)))) (q (q (q (w 0x100419986ef08c2 0x14ec105450d857e 0xe8c1cd80a9069e 0x144420581e90a1a) (w 0xc9c47b87f90fca 0xafc20085bf10ae 0x152c41c881b085e 0x226c2198857142a)) (q (w 0xafc20081c90666 0x102c403883a8817 0xcb419388f710ba 0x215c21981c90666) (w 0x72620085bf057e 0x1bca205c8e91835 0x218a286c85f05d6 0x7242008511906e))) (q (q (w 0x7262df82bf10ae 0xb6214bc29710c5 0xa7c1ce42bf800a 0x19445ed8720873b) (w 0x11bc4e444018e22 0x152e64c84568a77 0x21722d4ca13121d 0xb6418645bf91ee)) (q (w 0x18e615c839a8c5f 0x1c3a328c7af04fd 0x2cc425e46b1919e 0xa401283a28ddf) (w 0x1be608d86468de7 0x3dc2a9804b0cb1 0x27523d7ccc50392 0x194c0e580b10442)))))) (q (q (q (q (q (w 0x4ac09687270ce6 0x1b123ebc1c90226 0x1daa3f2c78d01ee 0x47c3a847f995fe) (w 0x47c3a348078f3e 0x1d0c09386569037 0x206c35f48338ed6 0x201e40386c89037)) (q (w 0x1d1a41bc1170cd1 0x21d40d948399506 0x1e2241dc1c902be 0x11ec4ec48579036) (w 0x225e1198b7890eb 0x1e4a44dcbd1120d 0x10aa463c7690632 0x235e1a088d3825e))) (q (q (w 0x238e3a185190ef1 0x1aae34b85190d55 0x239e3cb85190e8d 0x1d4a355c3fb0d55) (w 0x2082447c88f17b2 0x8f434e429f853e 0x27406580e8847b 0x222607b88889043)) (q (w 0x23ae35d83190d95 0x3544da48f981ee 0x146c28f87529207 0x24be1e18862920f) (w 0x1a3a4adc67104cd 0x295241bc697106e 0xf1c215495f82ee 0xdc41bb894a936b)))) (q (q (q (w 0x1eec0af872093ab 0x207e40f87a493b3 0x27be38b811f0d65 0x1a3a129c2530d91) (w 0x27544bd46f98df2 0x56c0dd49f39296 0x44410681c3008a 0x165440b858304ce)) (q (w 0x34c09f41bb8392 0x4424fac21d15a2 0x7241c641118392 0x107e0e4841e871b) (w 0xfa2091c1c90245 0x72420e43e98392 0xe460e48390883b 0xe3a1c9c1c90725))) (q (q (w 0x724416438f8392 0xbf60e482fc905b 0xbea17fc1c905fd 0x72418042fb8392) (w 0x14e60e485388603 0x164a2a9c1c90aa5 0x7243fa45938392 0x24560e489148feb)) (q (w 0x14f22cbc1c90b2d 0x7243f9453d8392 0x156e0e4855a8fe7 0x18ea31ec1c90c79) (w 0x7242c3463b8392 0x144e0e485128b0f 0x13aa14ac1c90529 0x7244ce44eb8392))))) (q (q (q (q (w 0x266e0e4899a933b 0x27c2503c1c91869 0x7243fb49f18392 0x20060e488008fef) (w 0x17524e9c1c913a5 0x7244a145d58392 0x28360e48b089287 0x1fb2440c1c91101)) (q (w 0x7245d647ed8392 0x22960e488a494ab 0x19ea418c1c91061 0x7242f8467b8392) (w 0x2a0e0e48c328be3 0x21da542c1c9152d 0x72462148778392 0x169e0e485a69517))) (q (q (w 0x3362547c1c917ed 0x72431b4a918392 0x2a5e0e48ccc8c6f 0x310245fc1c9117d) (w 0x7246614ab38392 0x1d660e4875895a3 0x21a2c7c1c90b1d 0x72444c40878392)) (q (w 0x39e0e480e69133 0x288256dc1c9198d 0x7244084a218392 0x7260e4826e9023) (w 0x25d2137c3fb0d51 0xccc25e894d05da 0xf54137842495c7 0x1f6e3d987da84df)))) (q (q (q (w 0x1f6c572ca2d11f5 0x9be3d9826f10c6 0xf3c19f8a4b1425 0x9bc35487b3121e) (w 0x1ece2e2839084df 0x102e2bf840b0d65 0x15fe287886f071d 0x243a3edc8a50e19)) (q (w 0xbc5c4443f887e 0x21b4180486f8616 0x45432a486d8512 0x241648284c0914b) (w 0x2c7c4a680051569 0x2bfe0cb8790956b 0x1e0a2bfc0b50afd 0x1c523c1c2d1080e))) (q (q (w 0x2c263c7877b169a 0xbfa58fc04b0221 0xee42d1497992f2 0x7f411c4b47876a) (w 0xb440cb8a54969b 0x2d5e19c8c8e94ab 0x2ca61168b2909f5 0x257c5bcc43315b1)) (q (w 0x174185495f839e 0xbce179842a9713 0x22a25ccc1f11731 0xb9c25648a981a6) (w 0xc7c2e98609083a 0x290606a8a40863f 0x10725d0c05505fd 0x11f25d6c31107de))))))) (q (q (q (q (q (q (w 0x62c61b4a9f953e 0x206640c81109767 0x2f06002800b01b1 0x23e1b3808f0b31) (w 0xd9e044801b1189 0x205c2b881110362 0x11cc11789a48b33 0x13544b2417182e2)) (q (w 0x25c40d38922845f 0x1f2e0cb87ca934b 0x41a5e7c05d00f9 0xc843fe4bd386f6) (w 0x9fc1bc84f88ffb 0x11dc22b89c7030a 0x2f66439872688ef 0xc325fbc1150ce9))) (q (q (w 0x21e44d64a6b94d6 0x5d422e487997aa 0x18564c4861497ff 0x1b3a601c5c5144d) (w 0x10cc4e44c1b8402 0x30ce0d8864c984f 0x2d9e006800916cd 0x30d656b851f0c69)) (q (w 0x310616b850505e9 0x310e40e851f18b1 0xccc47284410a21 0x14444724c61912a) (w 0x2f1c61a451197a2 0x11e4636c49709ee 0x310c42d4c719692 0x31842888c4390b2)))) (q (q (q (w 0x181c28e86dc9923 0x15cc18583050082 0x32661cd83a30132 0x241c3d0851d0e91) (w 0x2f444348c98920f 0x109414b8907111e 0x223c5e8890710d2 0x54c59c42979922)) (q (w 0x245c219873d0472 0x217426a84fb01c6 0x202466a827d120e 0x15ec387473d911e) (w 0x1d043a787510eaa 0x15ec38b4b398e96 0x1d743ce879f0f46 0x147c59c457b8f32))) (q (q (w 0x2cd4326857b8af6 0x2164116814b02fe 0x12cc2588c350ae6 0xd6c1b8850b092e) (w 0x13dc28884df093e 0x135427d821f122e 0x2ce639e8c61045e 0x17a621785e91739)) (q (w 0x1d3c3a887550e1e 0x1e8c2f487169923 0x324428f879d0f3e 0x87c27b845f10b2) (w 0x21522f4c0a909f6 0x8b461a8497160a 0xe7c1cd82810bd2 0x8bc48b84fb1672))))) (q (q (q (q (w 0x1cf4630851109aa 0x2e9a14bc29704ea 0x13bc4e2850b07fe 0x241c3cd88d10972) (w 0x147c36083c5077e 0x319435b4511878a 0x144614b83c50a22 0x55c0a881551869)) (q (w 0x271424a85108bd3 0xa5c1e285e9120e 0x144614b83c510b2 0x142a268c1b709a1) (w 0x13440ee81530c16 0x125425e84b908e6 0x218c13f82a119b6 0xef41e1844109ca))) (q (q (w 0x144444a888f0666 0x14643934297852e 0x14643e443c38e7e 0x1aac47244d18eaa) (w 0x1942288c88f112a 0x13da355c86b0a3a 0x1aac483473d89aa 0x140328b5a8d57)) (q (w 0x1d3a3e4c19f0342 0x142a435c79d0a3e 0x14743aa4b5b892e 0x14743534c618f8a) (w 0x2abe55786f698cb 0x324622083330bd1 0x32663cf851f0ea1 0x24fc285891b10a5)))) (q (q (q (w 0xcbc194827f09aa 0x246c34b83331922 0x9fc26a893f0a16 0x1444648832f0652) (w 0x125423c897690a7 0x24fe25e8923097e 0x12cc2788ab50a15 0x25de49f847908de)) (q (w 0xa5c4bb8c6d0971 0x2ad628888531626 0x239443185071691 0x2ad62888c91156a) (w 0x10d4217851f0f45 0x32640cb886b090e 0x147c387443590b2 0x12cc27f4b138e2e))) (q (q (w 0x1e8c30a871698db 0x321230ac51f0dce 0x1d54387842f11be 0x19345a881970c2a) (w 0x133426b8c3503a2 0x326443584fb10b2 0xbac212877d10b6 0xb3449d82d905ba)) (q (w 0x25c425c894d08f6 0x24fc55a8c6d1692 0x144414b849f10a6 0x320c28e8ad685d7) (w 0x185663286968a23 0x316c175851d1939 0x1e8c28f875485d7 0x223c1ea890690a7)))))) (q (q (q (q (q (w 0x1f0c28c875091bf 0x187c28c8ad6956b 0x319651782ea8c3f 0x218c13f849505e9) (w 0x320e20786b698db 0x44c022850f0cea 0x1a3420786ce996f 0x31b41e88cb70a32)) (q (w 0xa0417583a70a1e 0x44c18480451216 0x324463288630852 0xa5c5f288950666) (w 0x25345ab827e87a3 0x2bd2485c333079e 0xde45f7861b036e 0x25c44d2849504fe))) (q (q (w 0x2534184893f08de 0xbac6328c9107a2 0x10cc22a4af5852e 0x147c41f4c6d88de) (w 0x2ea454c81ab0e2e 0x137c24f822d10b2 0x30d241fc21f088e 0x171c2c1883f16b6)) (q (w 0x11dc22b8a2702b6 0x31b4140843310a6 0x1df41d3846f17de 0xca43e9885b052e) (w 0xbac64888d106f2 0xbac1bc8b5a88ef 0x20fe00e8a3c8b8f 0x5fa50dca1b09f1)))) (q (q (q (w 0x6f461a8027045a 0x30d20bfcadd1662 0x19342bd8231045a 0x12d442c87c902fe) (w 0x171c50d821f0a16 0xde43e984df093e 0x242c57a847711a2 0xa5c1758c651922)) (q (w 0xc9c355417f87a2 0x12d648382f707a3 0x194428e874d04fd 0xa040228c828b8f) (w 0x1d1433a83050612 0xe9c14b850f0a3a 0x9ec51a811307b2 0xbac1e785c7096a))) (q (q (w 0x5fc4838c65111e 0x11420786ca8ca3 0x44c18283090502 0x28d432887850d12) (w 0xf6425a85c704f6 0x5fc4478907079e 0xbac1d382970a1e 0x7407d417f98ca)) (q (w 0x289c0cb80b3015a 0x17ec2e2848b1446 0xc1621786170c32 0x10bc1828a190989) (w 0x19d41768c6106aa 0xe9c48383d911f6 0x1d143a086db059a 0x1d344778747052e))))) (q (q (q (q (w 0xc1663282eb02fe 0x103e17583291459 0x23bc2078bd304fd 0xbac0bf8c650e9a) (w 0xc163a783050d2e 0x12d6273833312e9 0xc1430bc895111e 0x1d340bf8c65052e)) (q (w 0x112c2508484860b 0x29ac3ff85fb0502 0x15341c780450b86 0xd5421786b70166) (w 0x19d449d811318c2 0x1d4c1ec8a3b0852 0x1d1416683a7120e 0x23bc3a78747052e))) (q (q (w 0x1d4463282eb02fe 0x2b92250c50f0e9a 0xbac0bf88ef0666 0x1536250874d18ca) (w 0xb6461a84951465 0x24fc49d81d103aa 0xbac0bf88ef052e 0x1d44182864d18ca)) (q (w 0xc162a684a10e9a 0xf4c09981010d2d 0x1534182880b06f6 0x3194175817f11de) (w 0xa5c3a686170e9a 0x12d2182c17f18ca 0xa5c44a888f0f6e 0xc1428c817f18ca)))) (q (q (q (w 0x3194477840e8943 0x5fc25082eb11f6 0x2a74182851d193a 0xf4225ac3050a3a) (w 0xf3c25a83d18666 0x128463282eb05ee 0x27ac056883e896b 0x170445d8a23144e)) (q (w 0x278424240ad86aa 0x214c21780ad0bf2 0xd941bc83d30cfe 0x146416683a71016) (w 0x216c14b877d0942 0x23bc373875d10d6 0x1e7c63282eb02fe 0x12d4182851f0bd2))) (q (q (w 0x24ec20782d8815b 0x241c2f488ef015a 0xbac14b84a1096a 0x2162056c17f18ca) (w 0x9fc1bd81071762 0x11dc4b888ef092a 0x225448385e910b6 0x2b40bf8c6505d6)) (q (w 0x239c44483c282ff 0x5fc17583cf052f 0x1cec28e8726860b 0x1d1c28e879286f7) (w 0x1b2c28e86b6881f 0xdec20780f708ef 0xbac47d8b570943 0x2b60bf8297015a)))))))))) (q (q (q (q (q (q (w 0x5440aa84410a21 0xf42056c0ad02ae 0xc140bf8c6505ee 0x2d5c30a40ad815a) (w 0x10a4096842511f6 0x4b430a417f815a 0xcd448342eb815a 0xc2a182c0ad066e)) (q (w 0xf4625e899500ea 0x28d225ac88d0e89 0xf3c2e3827b05d6 0x241c447830511be) (w 0x13dc15e86f684f7 0x2f4428283f710c6 0x223c483827b084a 0xf44431427b860a))) (q (q (w 0x87c2bd42eb97ea 0x137c4b884fb045a 0xbac44a8859186a 0x6340ec81d70c9a) (w 0x141c28284bd0972 0x324424f8305015a 0x2f1c28542eb84f6 0x311425e81d9186a)) (q (w 0xc141758425112a 0xe0a1e8c27b015a 0x13ec4bb81fb1672 0x140c61a827f09ee) (w 0x31c41e88497092a 0xbac2128895188a 0x9ec6488305015a 0x26dc2fd843485d7)))) (q (q (q (w 0x12cc2e1864d139e 0x1df449f8a2703ae 0x30d437b89c50502 0xc142468497092a) (w 0xbac1d38c910866 0x2254622885310b6 0x27a21e8c27b015a 0x1bdc4e28ab9057e)) (q (w 0x22541e88a2a857f 0xf46175827b060a 0xb642738c550401 0x2b8c4f481d91276) (w 0x32441758a2f0bea 0xc14214812d04f6 0xa5a056c0ad07a2 0xc141e880ad02fe))) (q (q (w 0x2152056c27b1922 0x28bc05688631236 0x2b613d8c9105d6 0x2b43a1851f0ed5) (w 0x12344c285c282ff 0x10bc14485ed135a 0x17341228c0884f7 0x149c5b584930c02)) (q (w 0x137c22585e50bee 0x5fc483849f112a 0x322c3014245885e 0x2dac09b82eb8926) (w 0xbaa182c5e50bee 0x9a414683050fa2 0x5fc483849f048a 0xdb446e4245885e))))) (q (q (q (q (w 0x17e445d83e313d6 0x147c3a54269890a 0x9a41f442eb8f32 0x14c431285a306a6) (w 0x112c00f828501f2 0x172c3e787d1089a 0x12142fc85fd0c5a 0x125425c845f048a)) (q (w 0x9ec3be89c505ba 0x17a448383a7085e 0xb44175889509be 0x326442d885302fe) (w 0x309a07cc85910d6 0x11bc4b88495138a 0x241c44a80ad01f2 0x147c32d40f98bd2))) (q (q (w 0x5fc056804d189e 0x326452a885a848b 0xc3c42c817f0a1e 0x216a134c0f90386) (w 0x2c2c435885310f2 0xc3c0bf8907112a 0x17dc46c885884f7 0x216c16882fd0b66)) (q (w 0x123464c830f02fe 0x14041df877d04f6 0xe9c2f48269112a 0x20d213dc0f9120e) (w 0xbc4175c50b09de 0x2b4134827b0692 0x17a43e98907112a 0x21aa134c0f90582)))) (q (q (q (w 0x15bc14082891472 0xc3c1d3885306aa 0xb4444a83bf0efa 0x3e464c850110b6) (w 0x10cc0bf89070bd2 0x916134824504f7 0x7440ea8a331869 0x1132134c907112a)) (q (w 0x1140ad82fd0b72 0xbaa0dec1bd0372 0x9ec1a482f104d2 0x1f4c16082450c9a) (w 0x225448385e901f2 0x2d3c17e40f9815a 0x17f4316884f089a 0x9162178b6b0bf2))) (q (q (w 0x9a607c88fb1569 0x238a122c2d10489 0x9ee07c80ad11f6 0x10bc12281950379) (w 0x9bc26841bd85a2 0x146447d87be848b 0x239a175c0f90e9e 0x9a412281bd11f6)) (q (w 0xce45a9827b061e 0x7a42bf430581f2 0x19c4392868d0693 0x1ac41a443538a32) (w 0x2d641a9870f0cea 0xd542b7828108ba 0xb4447b892517ca 0xbac23788e70786)))))) (q (q (w 0xc142198269048a 0x2d4c25d845f04f6 0x3e419c830f074e 0x15bc14482ea860b) (w 0x10cc1aa82d11392 0x9a45f288e7048a 0x238c30f815711ee 0xce418783a7015a)) (w 0x34981f2 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(44,193138595101796551330933891078),(51,932345739924816007),(67,74961887142613322904313953),(71,247616118444883924502450552838),(85,15089733908563597926423),(86,1695873),(91,14351864157160289329175),(115,74962256289190918019350625),(124,15034163329),(125,2435231445201759387654),(133,103367400738063698075328543),(136,10551816850933027094542),(145,12987016787981636935697),(156,203417369329699),(158,828762946549137542),(159,94018043199622),(160,136347495391263),(161,8523368657784717525126),(162,26911473698),(163,113643749955257344492838937),(164,95117554827398),(165,99515601338502),(172,194621209362531),(176,3800479675433942835218),(178,1324087980348203014),(179,1324114368627269638),(180,1324114369164140550),(184,72846303851798961763590289),(189,69823804979453883109982342),(190,1035923583082487942),(191,15033442382),(192,1035927981531652230),(195,15368724513),(196,1049435481946030249),(200,128103306305670),(204,163831125229611),(205,163834346553387),(207,11678351531),(208,11544125578),(221,589398139817799778671457837507354992828438),(222,3570137404017009263294285739589711),(228,9150620989088540393569),(230,4132521059414798778384),(239,131953275027600),(240,126451555524672),(243,93694038682141518159069203),(247,19949416089176351397003270),(249,12081062034),(252,129757137494162),(256,136905372303390),(265,116010826260627),(268,109412029908202684592807978),(279,1121528813870317781),(286,15033663521),(290,132506251698290),(291,6711361570),(293,810742502202163263),(297,5302214686),(298,516143),(299,1491007),(308,1026940025743351914),(309,1035945575864393792),(311,136905372737650),(312,14794739153262386675778),(317,1026940025743351886),(321,2028456387322359838346025126608914),(325,103375480398456633684475911),(328,487301631484064890391735115939970007236679),(329,14462706763836066160646),(330,827042477460455760500823244872),(331,2031745),(334,127008090284233),(335,8412683683695116361863),(338,1040455772629557383),(345,108816532174566936611143718),(351,75264118800224598531629260),(356,131951059410991),(361,540489686490611746),(362,1486246157188956235),(373,8486529213932137095270),(377,8892344074954157195424),(381,1504246261309063238),(382,1504246261309063182),(383,1504246261309030414),(384,1504245711217672206),(386,72846488472380228601503873),(399,124524082295749764014538784),(401,1085468127255675049),(413,68917073721255861844885649),(420,614091105826447043988622213249),(421,1080981022584717456),(422,1080987070167130256),(427,2332724718724998253256492586385414),(428,12470404365078758055954),(435,450396249238290455),(439,8486470661086043586694),(445,16107184186),(454,1540279456911474758),(455,1540279456911474710),(456,1540279456911376406),(457,1540278906820018198),(462,7969961829224621981831),(481,16644055098),(493,1121523314298642585),(500,1558296054712647754),(506,75264044999739703767072925),(508,9187505493131415257245),(512,911196412064095052748571549750),(513,12987052816778052313120),(514,235301998436383),(515,100953791849970842697588750),(516,38688983890914605919617038),(517,117659959230487),(518,86441406191725022686732313),(519,16107184218),(520,7600743148397011410975),(525,106694234304889608441626656),(526,12987084341976316379168),(527,12987084341976047943712),(536,194620672491619),(537,227),(543,1085492319867273425),(544,16175112400),(552,8265132223261765173392),(553,8892371089404491858087),(562,36573880323514957749043234),(564,4132543606553617956898),(565,767614100285683728870908674079),(566,204517216788564),(568,1085494517279621265),(571,16107184158),(574,1080992019110232232),(575,1117020816129196200),(576,9150666051479267508390),(584,4021867640762111950914),(588,9187564032779745624237),(590,131957301805227),(592,1966209),(602,136353804197974),(617,10551974489564368805902),(621,129757137772725),(622,136355885252788),(626,74962293182703809685225672),(627,74962293182703809349656776),(629,38690090862199362336251929),(640,1085492868750647441),(646,1040453024387563727),(649,28455206974),(656,1751936541212688390),(657,8486466158039661658246),(658,1769950939722170374),(659,3416435),(660,118211594018951),(661,91277699689437103546294314),(662,26039058466),(663,1823994135250616326),(664,1842008533760098310),(665,27448344610),(666,3449143),(667,2596428235151315392007591835336736),(668,750253926438444937845818966030),(669,75264524642109967430238414),(670,27717009470),(672,824254949143756935),(673,3186967),(675,3186971),(676,12322906976431257542726),(677,767592950577887057725067034679),(680,3514655),(681,4722645723640808783886),(682,26374602786),(683,14499591248083033849922),(684,11806425149669892284448),(685,28992077886),(686,27112800290),(687,824241204979908742),(688,3186983),(690,3186987),(692,3383599),(693,69521499588894111922782255),(694,7674777888649368436870),(695,26599578134329822517215302),(696,3547439),(697,972895730972352647),(698,72846340947976033335107729),(699,118211392749703),(700,3383607),(702,1425471),(705,3547447),(707,28723642430),(709,80273610948638),(711,316946806048821128527683649568),(712,66524279136286),(713,316932297167877614730114940942),(714,3547457),(715,4722645736836559159318),(716,71946493676245762094934293854143373326),(717,3187043),(718,30226576990133590396829762),(719,3187015),(720,14942313105852063088706),(721,15052993570294320398402),(722,3219805),(723,316941969865882273801390252057),(724,75264524628598618993656017),(725,252563344724350999822212415494),(726,127008761110697),(727,3318091),(728,31243321878943707634555287773012210295862385197087),(731,3481935),(735,8412728725739107090592),(736,3449175),(738,3514711),(740,3416411),(741,3514715),(743,54979474079787),(744,1035908187906162790),(746,36574286124865180886564896),(748,13023977838920633810992),(749,11437373169657520209951),(751,3285353),(753,136904768725208),(755,100949254004974105169363023),(756,15369764993),(757,284758551638698843234070356047),(758,284758853980834210783664201807),(759,98967590600818),(760,4464548965584470523936),(761,8265069165717538734161),(763,3416427),(765,3481963),(771,1080944184179867760),(773,136355885293748),(774,576949579437753854169768378502),(775,2810167),(777,91277847263391892178780174),(781,833263249520951440),(787,80273610948714),(789,12986944725439260139551),(790,3449191),(791,932357286340444298),(792,64685206127272410331078795),(793,4722762847470307696671),(794,1008905284121591904),(795,38689795660246588066226193),(796,972895731106586825),(797,27918336062),(798,28186771518),(799,1013428677374484683),(800,316947410474810426097557692478),(801,114363101438023),(806,1425454),(807,95667176218673),(823,684627416971264024),(824,1116992773347090489),(829,4464548963385447268384),(833,810742502202212376),(837,1049465170840576134),(855,1035943925054292115),(856,1116992773347082297),(872,810743601982406702),(874,819735405792378934),(876,80273610948666),(878,80273610948672),(880,927840490828922958),(882,80273610948698),(884,1008886590141939808),(885,7822338331537795268742),(887,1085481871218172070),(889,118761685377159),(891,114363102494918),(892,85771571175457),(894,1085491220019650705),(895,12215238719),(896,123708816728209),(899,75264524642109967228846280),(900,38689574245281106435366974),(901,1080943079768596527),(905,15101305032),(909,75264229273503114548084790),(918,1008923972396064826),(926,136904768684245),(940,188030850195478),(945,1540348726412509251),(958,123159664664662),(961,827013467372878199909706719246),(963,1117015867252736089),(980,1035926881885814886),(981,98967590600810),(983,510074822237728538393011544086),(985,1932092624492609558),(990,126450683011155),(997,13429720619805338624043),(998,12322934001327489499206),(999,196819561537603),(1000,196819561537571),(1001,125359158403281),(1002,69521130766659259036942470),(1003,4563940824969337033143906304712735),(1004,126450683043871),(1005,569507429804526140724150132768),(1006,1884262),(1007,9150621011627119288416),(1008,111830066050899828258783266),(1009,2031736),(1010,1876027),(1011,3449209),(1012,2596448045819606860651415803920416),(1013,1026940026482163865),(1014,4464634545523806371902),(1015,15435874335),(1016,3088695),(1017,4722911482202137542712),(1018,4722803382616941117472),(1019,4722803380417380991008),(1020,123159127375905),(1021,1080943081916342302),(1022,279804675603033005060243603490),(1023,3481959),(1024,38689869460746876463071270),(1025,16107044923),(1026,8486150848330982481935),(1027,15033253921),(1028,1121528264047395029),(1030,8412692695292820635790),(1031,64987400504012844940984455),(1032,38690090848697359413002288),(1033,1026937277300465809),(1034,990879889489076371),(1035,3547423),(1036,153519073715405641344901890062),(1037,6510297121),(1038,123151745507387),(1039,1117015860943790113),(1040,65289927079803932852248712),(1041,12214345791),(1042,11142315338119512449038),(1043,1360182748198977550),(1044,123154966519841),(1045,911162559004888571988586995760),(1046,8356652372349728709480075435048992),(1047,11437526296992653131814),(1048,544971292731113504),(1049,1008919575892967457),(1051,10470228001),(1052,83569394008097),(1053,38689426536200734379425806),(1054,1044962122311065775),(1056,1121523864993988761),(1057,1085491219751624864),(1058,3514721),(1059,1085491219751575712),(1060,136904768684213),(1061,15033442334),(1062,123155503915032),(1063,3514703),(1064,2744623),(1065,15033442418),(1067,15033122849),(1068,15033442362),(1069,15033442394),(1070,1026944424595808416),(1071,1040449725382910154),(1072,1026944423991443609),(1073,125359426871496),(1074,3481903),(1075,93698465923241056087097366),(1076,1026944424327389391),(1077,126458870636646),(1078,31435871780660140250316814),(1079,7674777880953391005831),(1080,1040432130981970062),(1081,516155),(1082,1121528812863414441),(1083,4722830383871055749134),(1085,1040432131183337622),(1086,1121530462063755417),(1087,1117015865104793657),(1088,4722803382616404246560),(1089,14315123807345938333762),(1090,34156139369260888915304480),(1091,1013431426219900958),(1093,1121528813467664568),(1096,4888645085047202400040100240490528),(1097,2744607),(1098,16644833409),(1099,1121514516997619865),(1100,4722659247634904252433),(1101,9187577558973267247304),(1102,13208413754460270542886),(1103,63228831621150),(1104,6913024030),(1105,1008869545362612320),(1106,648553532928286745),(1107,13758603412),(1108,972895731307700371),(1109,100616656593031),(1110,9150670557827942449320),(1111,16443138194),(1112,16711983288),(1113,9150670554527931424966),(1114,132505715417264),(1115,3481969),(1116,96718788228417968880746513),(1117,3449203),(1118,1035927975893524519),(1119,4722911475605067776056),(1120,113812742193233),(1121,15975362285431414972430),(1122,450396248902615046),(1123,1080977166776877137),(1124,936862532081139847),(1125,316949223900415307494430392345),(1126,11879669898),(1127,136349642858551),(1128,1085492868750647503),(1129,1013428677374058641),(1130,792320315233275877971072516128),(1131,1013428676904296593),(1132,109411771653779054783848495),(1133,1085481323139809415),(1134,35063092006408789468790858),(1136,1085497268072161425),(1137,136353267327054),(1138,1085491220020134095),(1139,16644055130),(1140,83568722632727),(1141,1080977166776803358),(1142,129757137543349),(1143,1026942225639629000),(1144,118211594494102),(1145,1080963428250878096),(1146,74962293209726508034818248),(1147,1026944424662982860),(1148,8855364950236244615227),(1149,1121521666642092236),(1150,100616455241779),(1151,136351858401432),(1152,1026942225236975816),(1153,972895730502393991),(1154,596758434119136656263451410584),(1156,1914089222441615402),(1158,8486326530506415587462),(1159,1085492869623087313),(1160,123709555318944),(1161,977398780709625990),(1162,12987016787981636993041),(1163,136905573990569),(1164,828762948898070675),(1165,125359158263965),(1166,1121520016703504534),(1167,8855450584058294812829),(1168,916185041101089603360561643579),(1169,1121528813870252208),(1171,132502963167313),(1172,62480206769714182103696266515259326489),(1173,69823878608786598065922194),(1174,8892375597952793968813),(1175,1026944424931434711),(1176,13577312604388730871887),(1177,1085494518957400233),(1178,111230326070596805665177648),(1179,8486331036855090684078),(1180,1035925232752582790),(1181,69521130771167260804972683),(1182,450396249506594822),(1183,9187564033879257505968),(1184,118761685926023),(1185,3579082729848245305369),(1186,114363102478471),(1187,932356186828890247),(1188,1085491219147604103),(1189,8486475169637500305608),(1190,8486466158589753508040),(1191,111225344855148633803726895),(1192,616567892894588977933727752392),(1193,1121520017039089872),(1194,85772108693537),(1195,75264635367616453812125912),(1196,13208413754460270772294),(1197,6490985146439753263439996122431520),(1198,1121523315976634537),(1199,69823362217046124644319377),(1200,1121523315976364201),(1201,8560329705974331457736),(1202,1121530463808970968),(1203,936862535235461255),(1204,1080992019110232231),(1205,75264118786712700272099528),(1206,100949475365906288218857546),(1207,1040450275608510671),(1208,1121528814205984976),(1209,96718234826095207838384153),(1211,75264524651110569011175609),(1212,100953275899579284265820174),(1213,69521204589671502350762184),(1214,1666466560019808338),(1215,9187577559522351972561),(1216,8117544761522809675927),(1217,13208386729564038815782),(1219,110025605532102609328504906),(1220,61579966644258),(1221,1103502867132842141),(1222,118761685942470),(1223,1085494518957547718),(1224,1085494518957662409),(1225,1121523315976626377),(1226,132506990485703),(1227,132506990485680),(1228,10738704477),(1229,1504253408134668358),(1230,8296332496021207130562548075782162),(1231,500915750973232424705161973518060919259202),(1232,118207567044679),(1233,1630361895557636173),(1234,1121528813870252205),(1235,127008761258150),(1236,124524082079557739037982752),(1237,72846193360509896332935321),(1239,8892357587952868188320),(1240,14430118089),(1241,114363102224523),(1242,1013428127618302105),(1243,8560329705972183711912),(1244,100616455241874),(1245,31737992514565309171515426),(1246,136901546647641),(1247,136905572950073),(1248,12618090908207934595091),(1249,1121528812594897041),(1250,1121521666105204940),(1251,1121523315976560841),(1253,1121521666105114777),(1254,75264155639668449299849369),(1255,136904768413877),(1256,1765467132109578246),(1257,4722888963654916128830),(1258,8486497687635838484680),(1259,911193692718559914615343013959),(1260,8855473083357954695207),(1261,1121520016703463627),(1262,120960574972061),(1263,14765236257),(1265,9187577559522687549656),(1266,8892393620597372199057),(1267,1044962122311327951),(1270,1121531012692148424),(1271,1008906376451637281),(1272,846849518089030855946956030024),(1273,8486497688185728516296),(1274,64986515114354248252702858),(1275,1878064824006098994),(1276,10551929453568162258958),(1277,8855486620551492485288),(1278,972895731106373779),(1279,1085495067505270953),(1280,1117015867454570701),(1281,8486511180284925698087),(1282,1013430876330262673),(1283,27717009467),(1284,4722722293080878473238),(1285,14564352146),(1286,436884901674221593),(1287,990878239953158289),(1288,9187577545775973195927),(1289,9187564037178329309393),(1290,9150666051479267893455),(1291,8412728728484731658385),(1292,15839494261),(1293,9187577559522351915192),(1294,1121523315305160857),(1295,100067437764751),(1296,2596448044912654345107853088849952),(1297,12618090910408166268950),(1298,990909026748571801),(1299,12618090910408166268998),(1300,111225898316026437949849648),(1301,9187564045974690799824),(1302,9187564037178396377293),(1303,14564319433),(1304,136903694672053),(1305,136905037152437),(1306,1121521666642018464),(1307,72846340947973834312122568),(1309,9187505493132019638479),(1311,116009685147786),(1312,972895730905047175),(1313,477436539975327778),(1314,96718529974000387191210001),(1315,8412683685340961161351),(1316,15089733922307694649350),(1317,1026944424931295389),(1318,8412728726288929980573),(1319,12987016787981905813536),(1320,1013431425952038966),(1321,1490998),(1322,2170443156859309931684232843091982),(1323,100061665517622),(1324,1085463729074946190),(1325,932356186829086859),(1326,8486322025257252274310),(1327,12214255647),(1328,96218408665226),(1329,1013409982522269750),(1330,96768768704678),(1331,1085463728604979342),(1332,1044962122311000233),(1333,113812742193290),(1334,128106460790951),(1335,67707852753721205614714937),(1336,1896072624640639014),(1337,1121523865061097589),(1338,972895730300936330),(1339,1117025214175502509),(1340,96218677100583),(1341,98416425255046),(1342,8486470663288824971398),(1343,1040432681274695830),(1344,788210208669253766),(1345,38689869460746876731506730),(1346,4722645732437975711782),(1347,1630427866859126826),(1348,1040455773166624934),(1349,38688541092472550863323153),(1350,134156593627341),(1351,4464621008333423632416),(1352,38690090848697359949873208),(1353,111829918476942290041921591),(1354,15369437304),(1355,86443509043988231910318102),(1356,11437499272096421175334),(1357,125908511481958),(1359,8855486620552029077654),(1360,8486326528305781686415),(1361,8523413693231168536719),(1362,1121528813870399654),(1363,6125862174304837377465023587549231),(1364,8412728726288862544029),(1365,8412728726289198473376),(1366,1121521666642010272),(1367,69823878811473872548389068),(1368,15101304922),(1369,62265435670790992851886102),(1371,1049465171377447046),(1372,1035947225669755014),(1373,13651113095330943262770),(1374,1121528814205796553),(1375,113259361722383),(1376,1035937327380496551),(1377,12617969311018801094687),(1378,15033565217),(1379,594278926303642130476176179232),(1380,131957033476281),(1381,8265078190510522507295),(1382,12322934001327489499150),(1383,113253993013263),(1384,10552465377525772836886),(1385,8412526042313250930856),(1386,98967590600734),(1387,98967590600768),(1388,8523413693231168536710),(1389,38689795628726339617931296),(1390,12416573609),(1391,121510397894802),(1392,1080977169931051089),(1395,9187564041576979701936),(1396,810743601982406719),(1397,8486321992267675230262),(1398,99516541018265),(1399,819754099772031039),(1400,7969961829223346929810),(1401,788210208870621214),(1403,1026944424327389329),(1404,96768768532615),(1405,1085466478122491934),(1406,75264635363083714307678375),(1407,49481983057963),(1408,123709890822174),(1409,1026944420635943057),(1410,1099008064873668765),(1411,1085466478122246174),(1412,886434589258986293865833160751),(1413,1121528814205984944),(1414,132506722214096),(1415,1896078671618916402),(1416,13355929156955920621615),(1417,123157517180982),(1418,1121523315976298665),(1419,8892357587952868196564),(1420,12359597778953730048014),(1421,1013423729169260689),(1422,1044953873154768926),(1423,86441110967250403264217105),(1424,136903627759817),(1425,279807396055134078693114658850),(1426,1117010365533331514),(1427,1117024664621293736),(1428,1121515066753458342),(1429,64986515114354246910296094),(1430,684613670324084766),(1431,16443400371),(1432,130303940485286),(1433,8597218685024632193230),(1434,96768768655499),(1435,101167352152230),(1437,1085491218744606873),(1438,1085491219280551951),(1439,74962256293718159898493070),(1440,1121522216330772632),(1441,8412728725739174199456),(1442,614088687900872197106937569428),(1443,123314123386405014953541657),(1444,1121528814205788361),(1445,15906463915),(1446,1103483625746530456),(1448,8486331036855224877224),(1449,16175112368),(1450,31133086873891927057096778),(1451,1121528813870391501),(1452,614091105974070521880817033383),(1453,134156593627309),(1454,68917073730262514229903520),(1455,1765440743830511622),(1456,932341339932188702),(1457,6789226069126523469958),(1458,828762948898177171),(1459,8412526041763293757582),(1460,12618581870388051640342),(1461,13355924648408021327914),(1462,19797934114),(1463,3689592034413173293062),(1464,516126),(1465,1117027412192166038),(1466,7600851288121161212048),(1467,7674777876554807648392),(1468,1040449175492542598),(1469,13651113095330339184727),(1470,8412728729038313152669),(1471,124806650757288),(1472,74962256293718160435437736),(1473,1026919682631073959),(1474,113643749955257346237980728),(1475,1085463728873414798),(1476,936862535235281035),(1477,990910679236739102),(1478,103367622207080622914215958),(1479,101167351849095),(1480,136903225057464),(1481,968374535332282392),(1482,1878064824006230066),(1483,1080943078694838302),(1484,968375087236817043),(1485,1035941169831927838),(1486,11437499272096421175318),(1487,11437373169657520111647),(1488,12322785372643577421855),(1489,1026919682631098536),(1490,8486430115490425069607),(1491,10469466143),(1492,75264524642109965081100456),(1493,1035891143395270746),(1494,106390194929469433955590176),(1495,792729753228730503),(1496,10469728315),(1497,100617193644201),(1498,1278043),(1499,117657945194519),(1500,1835104),(1501,9150620988537844391975),(1502,7504776310693683339604203655258151),(1503,106),(1504,117657945956491),(1505,1067478468093370536),(1506,27112939559),(1508,123151745245215),(1509,8265069139324829949967),(1510,15828315339213513621526),(1511,7674777867756701311112),(1512,16711983320),(1514,12322888959833724805134),(1515,91282385702865980080119822),(1516,524351),(1517,13577312602188029632529),(1518,828762947891437703),(1519,1010195646232350740450671951938),(1520,6125540270296251815459789973307426),(1521,1324114368627269655),(1522,1753174),(1523,3763586176290870542342),(1524,896302744545095595915898937393),(1525,1914089222441812010),(1526,932341891634380939),(1527,1121530463808970936),(1528,1121530462734844057),(1529,1085497267669303441),(1530,1013428677307007121),(1531,684582329947250705),(1532,1117015867252219962),(1533,96768768655375),(1534,8412728726289198088337),(1535,1040455772025577647),(1536,8412728726838752960665),(1537,15827824379233628250182),(1538,64684246671374755394920582),(1539,8412728728488490205391),(1540,13726043988680449474610),(1541,9187564041576979857568),(1542,1026944424863801489),(1543,13872496542763753201720),(1544,14351864159359312584710),(1545,3689646084755191750662),(1546,9187582063122516156623),(1547,916111901088998416896095567906),(1548,122406174417886809864421391),(1549,132502694854686),(1550,30225580672271335293075471),(1551,1085495068646301872),(1552,136904298438809),(1553,1026944424595751072),(1554,1040432681274704047),(1555,1044962121707339982),(1556,111829881547431942942285874),(1557,75264487744095128357609640),(1558,7342509607433160083541756932866082),(1559,200118633341003),(1560,123324084731801904668434451),(1561,11142617080943813640206),(1563,101167352111273),(1564,9187505493132220924064),(1565,8892357587952867737753),(1566,123155772473377),(1567,96768164479022),(1568,9039967559992842231947),(1569,1835137),(1570,1121528812259319953),(1571,136903694655641),(1572,30226576990133040641015874),(1573,70126220951324129169359015),(1574,9150404794861318774800),(1575,927820692370874383),(1576,12323460982407812481088),(1577,91281499948403716933369894),(1578,1277983),(1579,10469728287),(1580,6107430971),(1581,64),(1582,79168796876816),(1583,58),(1585,15033171999),(1587,1121528813870317752),(1588,963870381855465495),(1589,126450683093025),(1591,6493974574008512921735),(1593,136903694917816),(1594,55617266144289887205113992),(1595,30225580726326075895046167),(1596,745503),(1597,1035877398157582407),(1598,113643491624268673533354039),(1599,13208332681419566997542),(1600,9150512902143969075257),(1602,111829881506892948957519927),(1603,49483661017160),(1604,936836693154471951),(1605,14942272563558670942214),(1606,524319),(1607,1121528813870252237),(1609,1026919682966642856),(1610,108203104088588605979025455),(1611,1278042),(1612,15033442410),(1613,1687630),(1614,1966192),(1615,131948911910955),(1616,933979),(1617,113253590360079),(1618,1278011),(1619,156),(1620,1085497266461581488),(1621,109412029912708484048576559),(1622,16643981343),(1623,10469720095),(1624,10201341985),(1625,83569393803297),(1626,657601420891791393),(1628,98967590600794),(1629,9663930384),(1630,131948912009247),(1631,16107044895),(1634,13825064991),(1636,14765162527),(1639,8892371093253386789040),(1642,1040450275608486038),(1643,126450682781727),(1647,119310837670039),(1649,83566843387928),(1650,616566985941969825737838313646),(1651,1040455771018895529),(1652,8855401009271242760281),(1653,963853889651286074),(1654,9150512881256066572303),(1655,100949475365900790123339790),(1659,100949475365906288218857486),(1660,83569393745953),(1663,116010759012502),(1664,63)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387277,get4 s2387277 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387277 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea4168835516a9 0x1b8429d87ab1972 0xf3c5198be5087e 0x7541a4826f078a) (w 0x2b418284b703a2 0x3e4210830f074e 0xc1422188fa860b 0x309a1a4c0f90672)) (q (w 0x110c47b84b1015a 0xd4e07c8339060a 0xbac12285ed0969 0xd2447b88e706a6) (w 0x110c246827b04d2 0x3e419c83a7060a 0x71458c82fc860b 0x143c28c866719da))) (q (q (w 0xbf442881b28693 0x56c0cb8349189e 0xa24175845d0786 0x12d41aa856f0502) (w 0x9a421988e705a2 0x9f41de83cf04f6 0xce418783a7015a 0x143c182864d068a)) (q (w 0x3e2122c0f9048a 0x7745a94269921e 0x9a20eec15102aa 0xd1418281dd048a) (w 0x2d438741dd81f2 0x19c435842458cea 0x3e447d829684d3 0x9ec1fb8a2c84f7)))) (q (q (q (w 0x77407c82970882 0x3e407b837a81f3 0x10320eec0f908ee 0x774207427b822e) (w 0x14743ba40f981f2 0x109a0eec0ad0e86 0x1a9a13ec3fb025a 0x2cda175c6890256)) (q (w 0x1424482430589e2 0xd4e59984f68693 0xd221bdc8471845 0x222c4878b1709e2) (w 0x135426b80f917a2 0xd764bd835c8693 0xa3464543c389aa 0x188c22587d10f9e))) (q (q (w 0x23742fc846d0c5a 0x2164429842f090a 0x11bc13f886b06ca 0x17a4250845f08f2) (w 0x3264168889509be 0xf8e26684f687a3 0x103e4b88445121d 0x218c23c85750c8d)) (q (w 0xa5c22083fb07e6 0x12c32684230942 0x125c55e442180aa 0x10843628c1b10c6) (w 0xa5c26f84a10846 0x9fc26a8b5a8843 0xce426f86c51836 0x43c1c94339867e))))) (q (q (q (q (w 0xa242f385b50b82 0x10d43838660886b 0xce4025865906aa 0x1094187833f068a) (w 0x3e405684330842 0x128414b826f070a 0xce402586628843 0x218a21ac425068a)) (q (w 0x110433181d715ce 0x108c02a804b0c9a 0x3e421084350d92 0xdea210c4a1052e) (w 0xd14443804b0cbe 0x3e4210842b084e 0x1952210c4a1093e 0x310a21fc65b0a3e))) (q (q (w 0x6f442944218842 0x13dc4358c9908be 0xc3c28084d5045e 0x75c14b85e901f2) (w 0xd3c1e8446d8942 0x12f4599848d092a 0x3e40568923097e 0x75c23682970942)) (q (w 0x154025864d087e 0x1284425885b0efa 0x11e42f143d18842 0x6f2210cbd110c6) (w 0x13dc330845f096e 0x196448784d5045e 0x193419c804b0cbe 0x10d41878345167a)))) (q (q (q (w 0xf441378421084a 0x6f614b84a101f2 0xce665881170e91 0x30121e8c84b109a) (w 0x64c07880ef0056 0x76c11b80351082 0x101a0c9c47b10ea 0x27e4187854f0b6e)) (q (w 0x1e3c3c0871d084a 0x3e443a81bd10d6 0xa5c250814d0402 0x2c4c5318426880f) (w 0x143c08889f90816 0x80407c8875037a 0x108614b84a1029a 0x109442d82d11931))) (q (q (w 0x16dc5ea8301061e 0x3e414484210a9e 0x10cc4ae4421837a 0x2f942108406886b) (w 0x101e07c8297086a 0xb4408888930601 0x216c5898c990162 0x263458b884d0502)) (q (w 0x245c27f84d5046e 0x5440de850f080e 0x11ec0a6820110ea 0x101e14b80f90942) (w 0x27cc27f89b113fd 0x216a210c43508f6 0x16dc17e87830692 0x102c18781110a9e)))))) (q (q (q (q (q (w 0x14240c582370982 0x6f4287891709fe 0x534100887508f6 0xa5c2038421086a) (w 0x8de05680f90942 0x2b1411e819307a1 0x44c14b84a101f2 0x8dc089837b046e)) (q (w 0x54625080f902a2 0x125c58284d51385 0x11e419f84b88327 0x128424b82971886) (w 0x142c26a8b16846f 0x310c14b80f90693 0x218c250849702aa 0x8de0aa8c43046e))) (q (q (w 0xf4625888490f55 0x10941e88bd10691 0xf461fd86a48693 0xfec62b43498692) (w 0x255a203c443162e 0xa5c62184d507e6 0x80420380f90942 0x128414b8c43046e)) (q (w 0xf8c262440781f2 0xc0422f85b30a4e 0xb44217828910da 0x8bc20743e386aa) (w 0x8043ec840f92ca 0xa5c6218407046e 0x802210c0f90942 0xa5c250823701ee)))) (q (q (q (w 0x2f9419f896a887f 0x10841f1840f084a 0x54411b8349080e 0x1284621826f015a) (w 0x6f607c8297037a 0x6f4285833f0785 0x10fc34a83fb084a 0x3e40568407081e)) (q (w 0x6f625082971886 0x13da11bc4d713c5 0x135c11b886308f2 0x310c0de878d052e) (w 0x2af211bc0f90942 0x1e341bd88630846 0x54411b8cb9092e 0x3e425082971886))) (q (q (w 0x2c14657426f837a 0x109458b833f09aa 0x8dc65c849704de 0x310c0de878d0d7e) (w 0x3e4250829702a2 0x238c2d4842482a3 0x7740bf80ad0ede 0x2af20dec0f902a2)) (q (w 0x6f443184230a0e 0x5fc3b780f906f6 0x5440ee80ad11c6 0x10cc5538772815b) (w 0x22e42c685690e56 0x70c0e88705049e 0x103c58586571066 0x1d0c37084971386))))) (q (q (q (q (w 0x10d4237822f015a 0x319c10f896509ae 0x12544e386ea81f3 0x2dfc007800d0012) (w 0x3e446889a512e2 0x8bc21a844509ae 0x14f44d440f992ca 0x12e428184f682a3)) (q (w 0x112c321848482ff 0x18f431d862d0bee 0x17bc2178ad315d2 0x125c25987ab0f52) (w 0x117c22080ad091a 0x18d20dec17f08f6 0x44c09281dd90ba 0x87c11982670d06))) (q (q (w 0x11340af871b027a 0x14f431e858d0c5a 0x117c05686d115d2 0x2b5c004800d001e) (w 0x80211bc5ef085e 0x131c10282670236 0x163431688bb089a 0x1c6c577853d0c7a)) (q (w 0x2b427d84cd027a 0x17bc2178ad708be 0x3400780090c4e 0x81624f844108f6) (w 0x49e089812703b9 0x87c093824b02a1 0x8dc0eb8011040a 0x2456b87a90c4e)))) (q (q (q (w 0x127c056800f001a 0x70c0bf847b0882 0x542004c1bd097a 0x13c42858863158a) (w 0x49e23c80ad043e 0x77626a8c4104fd 0x70c0ee812709f5 0x12f40e8857d03b2)) (q (w 0x11e40de80090292 0x1c9a093c44102fe 0x1242898865104a 0x49c35b86550ea2) (w 0x70c056857d0c9a 0x12f400481d103b2 0x27f44bb4127837a 0x12f449c8b370d5e))) (q (q (w 0x2f5c0a8872683bb 0xc2407480450226 0x32c1cf8901012a 0x13c411c89770a16) (w 0x11ec23c8441043e 0x144c43284bd0386 0x7a438e4205815a 0x2efc26284c9085e)) (q (w 0x3b44aa87db0d52 0xe7c1a78095114e 0x1cdc43b870c812b 0x2a5c347423797ae) (w 0x2a40488ac5114e 0x9fc1858ab7012a 0x13ec44584cd09aa 0x11ec01d8441040a))))))) (q (q (q (q (q (q (w 0x154431e88bb08f2 0x219411b80450b0e 0x77437f864d0a26 0x5fc0ec81d1024e) (w 0x6f425e81c30012 0x10bc391403b815a 0x246227844b02be 0x2efc04888050d8d)) (q (w 0x8dc022830b0502 0x18f4289862d10ca 0x117c05686ff0c9a 0x7440ec81c302fe) (w 0x2560de8009097a 0x15cc0e88977126d 0x1c04a81f3097a 0x5fc0de80090076))) (q (q (w 0xee2288c548013 0x1fc01d409580ba 0xd6c0a58201012a 0x141c49f88e50706) (w 0x9fc25981fb02a6 0x13ec2208479092a 0x24623819109ae 0x544646403b82fe)) (q (w 0x80441b80ad00ff 0x142c0e1891b04ae 0x25dc2b9803b097a 0x8b410f8c4702a6) (w 0x11e400484d709f6 0xe4a004c44102fe 0x3e4004403b86aa 0x2b4440869c8013)))) (q (q (q (w 0xcdc1998ac5061e 0x246c50940959a02 0x2545e8832f11a2 0x111460a40958012) (w 0x2541f5897f01f3 0x22ec31e40098012 0x2464d4095898e 0x12bc29e8608824f)) (q (w 0x5fe0e385368297 0x6464b182b908a9 0x1d0a0dec2870895 0x22dc41541dd9902) (w 0x1620f9c51302a2 0x99c07a828f0396 0x45c1c981110ab2 0x4ac08440598166))) (q (q (w 0x92e2e28392840b 0x18ea137c78305f9 0x4ec245428793ee 0xcdc25e4297826e) (w 0xe0e48485128693 0xe4e59d8a4b1875 0x12fa1e1c58d0ab1 0xdfc05343e388e6)) (q (w 0x13dc5a684fe814f 0x10862fd8512880f 0x218c211c3d711ad 0xc6420f443f981a) (w 0x114622f8bda888b 0x6fc25f830308b1 0xe4e095839288b3 0x1fa2236c84f0b0d))))) (q (q (q (q (w 0x12f425c81c308be 0x11ee50f830a88ef 0x1c3a1c1c2d10705 0xeac2d144018802) (w 0x11b42f343a98752 0x163431489288927 0xc5c18985a28943 0x12ee3d98586896b)) (q (w 0xaec47744d18512 0xe2284c3090616 0x614038802101ca 0x13fc165845b0616) (w 0xf5423a82990856 0x34c06a86068043 0x2b4680863a8073 0x396210848a80e3))) (q (q (w 0x289c1c88c690d7d 0x1cfc11187268533 0x2b40a886b68597 0xf5c5ae44219a02) (w 0x22b2245cbf5066a 0x6b2287c14d092e 0x183c5ce4511838e 0x304a2a6c0b50722)) (q (w 0x31dc2a9454f80a2 0x11c609456f815a 0x153e2a7856e8aeb 0xd1a12dc25b16e1) (w 0x1ccc1234347923e 0xfec0958428848f 0x15fe43087888af7 0xc022d4c0790211)))) (q (q (q (w 0x206c2bf430180aa 0x18f22bfc78d0226 0x2fc406c45b394e2 0x221436040d9878a) (w 0x25621780948b6b 0x1dcc3b88c290ecd 0x1b022dcc7690eee 0xce6658867f0672)) (q (w 0x30e22e1c8a30f39 0x171e5258701025a 0x20222e6c2890075 0x1e422f2c8691476) (w 0x17b63ca85e99576 0x17be05682550b0d 0x17b22facce90f41 0xd82264c4c906aa))) (q (q (w 0x16d436545ed86e6 0x282c2f684fa8b6b 0x17f61e78c728bf3 0x8f206cc0d909f5) (w 0x61c3cd46018202 0x2b842f987a0830f 0x180e2198a888be7 0x1b1c4508b9500e1)) (q (w 0x8cc5a046078d9a 0x1f9c31e46159162 0x18665e88bfc8c2f 0xfe230fc31d05fd) (w 0x13fa321c12d066a 0xf7a328c23307b2 0x248c1bc88b5121e 0xde65a98bef18ce)))))) (q (q (q (q (q (w 0xebc1c8c0b50721 0x199e47d84fe87bf 0x2992338c3971571 0xc2a0b5cad302d6) (w 0x259a174c30d05d2 0x218a0bec17d1582 0x110442e8429145e 0x3dc3c846838666)) (q (w 0x104620886ba8d1b 0x1d143aa8c290e8d 0x1d52355c7510e9e 0x2b43a8874f012a) (w 0x9fc45a8b16812b 0xbdc4e280088d5f 0x1b462218bc28d63 0x327a370cb890ad9))) (q (q (w 0x5bc0be46eb838e 0x1c1637c86968dff 0x2462010c32d0041 0x76c0b847078456) (w 0x14ae12c852a82e3 0x21a222c51b0889 0x9cc14f40878a2e 0xf3e1e7873c853f)) (q (w 0x218218fc51b063d 0x93c288471b825e 0x110622088f48a23 0x2a5a391c93b1299) (w 0x146c2c7473d84ba 0x1d0613a89d48b1f 0x20623b3c87314a9 0x26c1cf425d84ba)))) (q (q (q (w 0x11a621c84688137 0x169a370c0050dc1 0x147429b41198232 0x169e28a88108a6f) (w 0x23a3b7c25518a5 0xe1414c408f84da 0x9b613683568533 0x2521a3c275068d)) (q (w 0x147c510409597b2 0x5fe28e817e86af 0x16620ddc24d0375 0x146423b424d84a2) (w 0x166128805888ef 0x21a128c02d0ce1 0x9dc14f408789be 0xa7e28a8a9084ef))) (q (q (w 0x26a12cc2591075 0x8b46154097812e 0x145628d8ada8137 0x5fa1a3c279068d) (w 0x1644359417f849e 0x14660e18bfa849f 0x9bc17f8c7b0ef5 0x146e4cc83e884df)) (q (w 0x16ca28ec04d0cc9 0x147e3ce87a30b86 0xa1c29384c90f79 0x2afc1378c9a8993) (w 0x33e4398426f909e 0x35406981488b23 0x19f405887148b33 0x19cc113873e8b67))))) (q (q (q (q (w 0x1dde11287f28ce3 0x1aa16dc04105b5 0x2202035c0070016 0x8f208ec11d0636) (w 0x1d5a3bec113020a 0x93c3674781903e 0xb2e165870c8f07 0x1c843a982230f8d)) (q (w 0x1b1c5c286ce8f47 0x95c36587830c2e 0x1ea628a87c68c2f 0x1eae36581cb0c91) (w 0x1fac41047b38d6e 0x1ef65e586c08f6f 0xe32269c04509a5 0x71432c47c98512))) (q (q (w 0x1c7406086c68f9f 0xddc3e98a368fa3 0x1d4c18c87428fb3 0x1fa618c873a8fb7) (w 0x201633582270d9d 0x202e0e781d315a9 0xd061fc83410b8d 0x31ba245c48b1635)) (q (w 0xd141a345c780be 0x2d0c47b833515ee 0xf645fa43478e02 0x204608986f9106e) (w 0x2fc2275c35509d5 0x12dc23e48198466 0x153c397482b8586 0x1e2c35f87150ed2)))) (q (q (q (w 0x20ce68086e30eb6 0x13fc10f807f0841 0x340405681c31056 0x5d4182883c80ff) (w 0x1374219814d00fe 0x1fe0ef815304f2 0xa9c03585ed15e1 0xa622e81c10052)) (q (w 0x1b2c3ba854f0e75 0x12bc3ac87ad0dea 0x18f445b85c10802 0x29b44c6840b0a26) (w 0x101c22f882b0052 0x3404653812b00fe 0x10cc0d1814d0386 0x13741398113061e))) (q (q (w 0x2b4193815304f2 0x3142014c07903be 0x340428981510b6e 0xa4213407f97ca) (w 0xa60d384250a16 0xa9e36487670d7d 0x53416189ed164d 0x102c43342c382aa)) (q (w 0xc16056826912b6 0x44c182812b1769 0x17b40958c968bdb 0x156c2ca8583060a) (w 0x115c4b7815b015a 0xdcc08984330386 0x142c01482c3079e 0x109c03c834b1a02)))))))) (q (q (q (q (q (q (q (w 0x3152182c1a7084a 0x2e343ab45ed8256 0x102c33a87470eaa 0x44c30b85ed12b6) (w 0x17b65f280ad1a02 0xe6c4a0830314b9 0x18f42ca85c10bda 0x68c0e180ad0ab6)) (q (w 0xb0c1e78373099a 0xd2c680850b0052 0x69c212842700f2 0x109c03c81df060a) (w 0x23543e141a3884a 0x329a182c7510e3e 0x137433382390256 0x5540a681530346))) (q (q (w 0x109401482c3084e 0x1fa0d1c1a70a16 0x21a433389b1043e 0x5540a984dd04fe) (w 0x1d5a03fc0ad061e 0x5443a9874f170a 0x8e6056853d0c52 0x1d4c3a78a290ead)) (q (w 0x2c8c3e145ed815a 0x118423186fb0eca 0x185e25784ad0872 0xbae3e3822705d5) (w 0x1efc299848f17bd 0x10e43af86ed0f72 0xbac25784ad0c2e 0x144c45b82390bda)))) (q (q (q (w 0x1fc1b283cf1a02 0x68c05681df107a 0x13340e180290586 0x44c18784330a16) (w 0x69c212842700f2 0x252c13785ee8053 0x14e40d8407f8c9a 0x56c5b980a9157e)) (q (w 0x115422b89630502 0xf3c2be864d00fe 0x74419f833306e6 0x70c0148b17096e) (w 0x10cc285815502a6 0x109c03c8113061e 0x274a014c1a7084a 0x55413f407f815a))) (q (q (w 0x11d401483f307ee 0xfec37b86988347 0x1a8a0d3c02907ee 0x117c1fd81a70bd6) (w 0x68c43182bd1056 0x554014814d07d6 0x2ac401483fb0d4a 0xa41fd86a90052)) (q (w 0x69e4c68be48347 0x55443182bd0346 0xa42f1802907e6 0x2b40a887468053) (w 0x77e1fd8ca68347 0x8e607781fb01d1 0x19a2137c73510c5 0xec425042c3881a))))) (q (q (q (q (w 0xf3e0598ce285d7 0x1962138c2dd04e1 0xea1f9c7470236 0xee35f86cd1736) (w 0xb24332811b0499 0x1d4c37a87ad0ec2 0x1e5c0a3867c8a73 0x51e056877b0e8e)) (q (w 0x15f63a1840d0ce9 0xb4428985fb0909 0x178e05687470ea2 0x1e4c3e08c290f75) (w 0x12b22f5c7850f8a 0xec433544ad838e 0x1040a146178d9e 0x50e2b9885f0616))) (q (q (w 0x1d0a148c2910895 0x1ea43d244118822 0x281c32945738ef2 0x79e05d81e68d53) (w 0x1d6658582f11245 0x1d9e39c842f0e6d 0x1fda3bdcaeb0e3d 0x65c2954785875a)) (q (w 0x2c2c0c18ba88f53 0xccc16447c5954a 0x46c36547c7866a 0x2f72332c7530cca) (w 0xe4c5fb482b8466 0xe4a41ac74d0caa 0x45c08d86450cbe 0x2d640df465f906a)))) (q (q (q (w 0x1b740308a6a906b 0xbc01689b89077 0x2d4241dc6dd1076 0x22ac11984fb09b2) (w 0xebc1d686750eae 0x1d2456287f7074e 0x2b4680833311a2 0x193226cc30f0e9a)) (q (w 0x2fdc2a9483f80ce 0x26e405680a9019a 0x211e68086b70092 0x2a140be84d90591) (w 0x211c0ad817902de 0x2b468081ab032e 0x20fc3a887270caa 0x13663a2883b0dba))) (q (q (w 0x1d160e280490499 0x1e2c3d88b7b0efd 0x1afa3bfc43d086e 0x28ec21343f387e6) (w 0x18ea3d8c3f907ea 0x30a436444c98992 0x2f3241dc6c70d7e 0x1f7a41fc5870fee)) (q (w 0x71c0a585a718d6 0x1e823efc81f015a 0x1f7e3ef86cb023e 0x156a033c00500cd) (w 0xe0413f47458e8a 0x272c0768b9109f6 0x3340be82e90c2a 0x5e401380670466)))))) (q (q (q (q (q (w 0x20ac011802f02de 0x14b460886ca8047 0x1d843d686f50e76 0x4c0568151038e) (w 0x18443740278c9a 0x1fdc091830f0ca6 0x1cec339873119d6 0x17bc4228023015a)) (q (w 0xbe68080670c9a 0x1b9c2968c110d81 0x3b6009875d0f32 0x34043fb830f10dd) (w 0x29241d44123815a 0x1a0433686770cd6 0x14f42fa83af063e 0x5bc5c7812282df))) (q (q (w 0x136400980ad04be 0x34045f28005000e 0xbc01380ed0046 0x19c002800709b2) (w 0x87c013402f9a02 0x1400384d9005e 0xe3a017cd0100ce 0x10cc15240ed8b8a)) (q (w 0x8cc06682168247 0x1c1198bf1115e 0xa963f2873482df 0x179218fc0070a81) (w 0x94016830b0666 0x33922a0c2a50246 0x99c25c81f9043e 0x23ec47781c3092a)))) (q (q (q (w 0xccc004893f07aa 0x2b417b8d011292 0x1c26c82a50246 0x85a2fac067000a) (w 0x23ec47782ed03f2 0x10920fcc00707aa 0x87c4a281f903be 0x16542fa80270bca)) (q (w 0xa9409180ad0ab6 0x19c002800709b2 0x20da013c5411a02 0xa9401381130f62) (w 0xf14520402782de 0x944644027804e 0x8c40be89b882df 0x5bc03380070246))) (q (q (w 0x5f437f821a82fb 0x48e033812302de 0xce420f821f0835 0x1d343cd88b116a6) (w 0x29041d389c5079a 0xc3c01380ad1a02 0x196a0b7c1230652 0x22e4354417d9132)) (q (w 0x2b42ee85d30b2a 0x1c26c8123066e 0xce4033864d000a 0x7e6013816f0046) (w 0x107c1d788990c89 0xc3c056817d03f2 0x1c26c8123066e 0x19c3268be5000a))))) (q (q (q (q (w 0x9c0b780230672 0xbdc1d3812682fb 0x246c07c8a1a83f3 0x7e43fb832f0d3a) (w 0x2d0419c817d043e 0x48c187816f0046 0x48e01380ad1a02 0xbc0b7c0d50aed)) (q (w 0x156a017c123004e 0x2902091c0ad1a02 0xbc19c8023079a 0x8ac63a4023804e) (w 0x3a41bb85a8804f 0x1ec03e88130142 0x5f614d83dc805f 0xcc11e8187005d))) (q (q (w 0x3340898ac500c2 0x7e646888b2805f 0x1d2432a89150ea5 0xbb60e3858e8537) (w 0xcea017c02f0671 0x1c14089842b0d42 0xcbe11e8837078e 0x8f4350843f106d)) (q (w 0x71c0a8433b8e0a 0xf760a788f287ab 0x71c12a81f30cf5 0x115c0c7848083e7) (w 0x956066831e831f 0x106e2148c01084d 0x136633181cb0ea1 0x15065c18b7f1549)))) (q (q (q (w 0x279c54484b708f5 0xba413f447b8542 0x163e1e2842a8aef 0x15da2d4c6391295) (w 0x1bc22bbc2a11536 0x17d609b813b16d6 0x30422ecc5d90839 0x11e4398111008e)) (q (w 0x285a1a3c12d068d 0x32843ca461587f6 0xfb41f787fc8c73 0xfb418a85a28cb7) (w 0x2eb45a387f50fee 0x10a2336c587108a 0xeec1ab42f385e6 0x5b40ea84588cef))) (q (q (w 0x894106416d88e6 0xe461d8839088b3 0x6221d8c5090855 0x8cc10b4189829a) (w 0xbfe1c482fe842f 0x11ce4d2846f0321 0x14c20fac1f510f5 0x29aa340c05101ea)) (q (w 0x21a350c30d0086 0x1152354c17302ea 0x9042cb46ff8606 0x32447f4735815a) (w 0x2622064c1a10292 0x1ffc4c18a85094a 0x10bc07282e10a26 0x1d360db864c8293))))))) (q (q (q (q (q (q (w 0x19123aec1b90c99 0xf9417e4761838a 0x11b623685488f2b 0x19ac33e80f70ce5) (w 0x1f961fd84268f63 0x1ff60258979163d 0x207e1f683ef1105 0x19fa415c1c70f51)) (q (w 0x19ec36048479966 0x107a424c6cf16e2 0x16d435d441f8a2e 0x19fc05a8b688a2f) (w 0xdec49789ae8b6b 0xdec43189aa8cff 0xb1c586484b9676 0x2c605887b0909b))) (q (q (w 0xc22428cb2f073d 0x10cc4db48538666 0x9d415e81f890ab 0x312c22b42bd88fe) (w 0x216e0848c5490b3 0x2c9a42ec04b19dd 0x218e22a830b096e 0x1eae35b87ab0841)) (q (w 0xfdc55748678f06 0x2cec5808c0c90d7 0x2d4423824490db 0x52e056814a848b) (w 0x211e32481170c89 0x211c090811b0cd5 0x1cec4ac8736908f 0x147628e877490df)))) (q (q (q (w 0x99a43ccb2d0d9d 0x2b42764267815a 0x13a605684e889db 0x12aa254c0ad0951) (w 0x2b420e44ab815a 0x12be05684ae883b 0x164a2a9c0ad0aa5 0x2b43fa4593815a)) (q (w 0x165e05685968feb 0x14f2319c0ad0c65 0x2b43f9453d815a 0x156e056855a8fe7) (w 0x18ea31ec0ad0c79 0x2b42c3463b815a 0x144e05685128b0f 0x1902384c0ad0e11))) (q (q (w 0x2b45034641815a 0x1fde05687f6910b 0x2202400c0ad1001 0x2b44654881815a) (w 0x10260568408910f 0x2a12444c0ad1505 0x2b445c488d815a 0x21de0568876911f)) (q (w 0x2a2a449c0ad1411 0x2b408c4895815a 0x18de05686368233 0x2aca450c0ad117d) (w 0x2b444c48a3815a 0x39e05680e69133 0x9620e4c0ad0391 0x2b40dd4259815a))))) (q (q (q (q (w 0x1ebe05687ae8377 0x2eb23ebc0ad0fad 0x2b40a848a7815a 0x8de056823682a3) (w 0x162268c0ad09a1 0x2b40724059815a 0xe0e056838281cb 0x12ea249c0ad0925)) (q (w 0x2b428f44bb815a 0xa1e05682868a3f 0x13aa3bbc0ad0eed 0x2b418244eb815a) (w 0x1d160568744860b 0x17621eac0ad07a9 0x2b408e45d9815a 0x7ce05681f2823b))) (q (q (w 0x19b2264c0ad0991 0x2b4256466d815a 0x20fe056883e895b 0x5223c2c0ad0f09) (w 0x2b42364149815a 0x11b63278c32815b 0x26ea327cc4d0ca9 0x22dc25684af05ce)) (q (w 0x71c3da87650df6 0x22ae0948a248ecb 0x1e4c3c881970a21 0x20343b948ad8e5e) (w 0x52c241804505f2 0x71c28881b10956 0xa042898865116e 0x3441e6885085f3)))) (q (q (q (w 0x120e119887d112e 0x32406c3a709f9 0x9fa006c1d3039e 0x246c05281ff151a) (w 0x144c2178bea83a7 0x34043b8877303ff 0xe0c5d5848690a3 0x1e5a44bc5130bf6)) (q (w 0x225a458c789075a 0x65424688979a02 0x22d6246819510a2 0x2efa45cc35d1295) (w 0x2ca45c048b5916a 0x26e41cb86d10966 0x20f45ff85ad037e 0xfc005843302ea))) (q (q (w 0x115a45fc1a5033e 0x2a62259cb310966 0x1e5c38a85830446 0x41a464c3830ab6) (w 0x232434c40a5814a 0x1cac1c1872e9197 0x26444438be491ab 0x41c04f81d30cf2)) (q (w 0x232446587110ef2 0x123462d882311aa 0x56c2838bbf032a 0x10cc259892b02ea) (w 0x22d40d2819f0886 0x27140c841d38016 0x74c237892312ca 0x110c24a84b3036a)))))) (q (q (q (q (q (w 0x6940cf88b50866 0xcbc56341b58a06 0x7ec1d38397020e 0x123422a84f909ee) (w 0x10cc58a86d10a06 0x254c0d2819f116a 0x6d424e82f10a0e 0xe941e680d683a7)) (q (w 0x140e98a6d131a 0x6d424e827906c2 0x67c45a81750016 0x94c35d41d3834a) (w 0xcbe0f4820f0182 0xcbc38a83830e21 0x144c2c185fb0912 0x2f9412b88d50ab6))) (q (q (w 0x12340ad817503a6 0x67c5df88b5032a 0x3dc46a41d3834a 0x311c578432f8a2e) (w 0x1df4419832f074e 0x2b6445f89531a02 0x123458a86d103a6 0x2efc45a8433032a)) (q (w 0x141c0d2819f000a 0x127413c836105e2 0x1d1a0e9c00b036a 0x2a62178c7691192) (w 0xbc41c1871103ba 0xbc646a855b0b06 0x2cfc0ad81751a02 0x65424681b503a6)))) (q (q (q (w 0xfc5df88b50866 0x329a01fc1a5033e 0x24ac28381fb020e 0x22d422b800b0886) (w 0x117c0d2819f0866 0x13e417841b5807e 0x115c0ad8d01036a 0x140c01f845f107a)) (q (w 0x6940ca848d033e 0x6845df88b50866 0x31a201fc639034a 0x1cda0cfc0a910f6) (w 0x2c420d2c7391002 0x6d636386c9113e 0x7a42cb82230e8d 0x18e43cb871503a7))) (q (q (w 0x321a0fdc72f10e6 0x7942f482f1899e 0x1e22197c639042a 0xe9c08984190856) (w 0xcbc10f84ed0346 0x12bc157815b061e 0x118424789591306 0x2e043c78935085e)) (q (w 0x1e4421981c31766 0x144c3ff88b70f26 0x18f43f3863b0a4e 0x1cbc43986390f2e) (w 0x2cd406481b88347 0x2d8a064caf90422 0x11844c1815b166a 0x2be40648c250f1e))))) (q (q (q (q (w 0x1ffc3c987910346 0x21cc31c87970a26 0x32605481fb0e5e 0x12043c7842f1779) (w 0x2cdc10a814f03ca 0x149c3c5875b0866 0x1d1c456815b0c76 0x32432680a903f6)) (q (w 0x18e42ad85710f22 0xbc20d1c72f10e6 0x303c2478959055e 0x1e3c49a842f0b4e) (w 0x56c0d1821f031e 0x32432688ad038e 0x1e4c3c884330e8e 0x1ffc45b855b0ae2))) (q (q (w 0x1e5c31e87e70a26 0x32639788730c72 0xe2426588fd03f5 0xa041d18be5070e) (w 0x10bc14f8959074e 0x1e44219818f0f1e 0x149c28987ff0f26 0x21cc31c87970c76)) (q (w 0x63e10f80c90e5e 0x1e3c0d1c4611305 0x1d1c456864d1702 0x56c0c28a990e2a) (w 0x1e44219821f031e 0x156c2c185710f26 0x18e43cb85130ffe 0x19320c7c72f10e6)))) (q (q (q (w 0x56c0ba8747115a 0x65c23586be85e3 0x7a44178746865f 0x68c3c782f10e2a) (w 0x15c43c9879102b6 0x144c3ff855b0b06 0x1cbc43986390f2e 0xe1e532864c8707)) (q (w 0x115c0a6818d065e 0x10cc0d1878f0902 0x160c2b887930f22 0x1e5c28987ff0ab6) (w 0x86c38a81e910e6 0x18e40c780c90706 0x86c0fd83670e5e 0x1d6c064818f0706))) (q (q (w 0x1afa064c78b0dc6 0x71c2ac81af021a 0x1afa086c5710b2a 0x4343a3418f821e) (w 0x436439855b032e 0x111c3c586e317cd 0x2a64105801b021a 0x160c0f487930f22)) (q (w 0x1cbc43986390ab6 0x9842b786be821b 0x1e2c371875b0e8e 0x63e397818f10e6) (w 0x1d6c2968c110d7d 0x83c0ae878b0dc6 0x7ee439855b0b06 0x98400b856f01f9))))))))) (q (q (q (q (q (q (q (q (w 0x15840b380010e8e 0x83c0fd852d0a8e 0x1d6c223810d031e 0x160c0f4878b0dc6) (w 0x1cbc43986390ab6 0x3f60c681888003 0xb1c64a847d0c9a 0x1e4427c84fb08be)) (q (w 0x133428987ff0192 0x7a4000878f0bd2 0x1cbc439863b0a4e 0xe2c5f2410d8c72) (w 0x2a422f8a9f0896 0xe2c1d28be482cf 0x626054834f0502 0xd644e282710b79))) (q (q (w 0x112c231829917ca 0x59c27b83a70312 0x22f4046864d15ba 0x43410f8a990416) (w 0x17a426584cd06d2 0x149c000878f085e 0x18ec2c185c50ffe 0x7a42ad85870a26)) (q (w 0x1d6c3c686390406 0x21cc3c987910f16 0x1962000c0c90e5e 0x4843c4869b0682) (w 0x1f82086c1131072 0x10bc26f878b0dc6 0x432090c7910c72 0x43633e87470f1a)))) (q (q (q (w 0x144c2fd8be904cd 0x1414081416790e6 0x13fc27c80e1047a 0x43411982170ca2) (w 0xd442d040e18226 0x199c1e282dd17ca 0x1fdc1718c488313 0x8a40c487891286)) (q (w 0x1fc0a2855d0b0a 0x13fc27c83a7099a 0x7940708167043e 0x1e3422f84630242) (w 0x1e4c3c586e30eb6 0x1c543a380c909be 0x16343c8842f0002 0x18e431d8527110a))) (q (q (w 0x26a070c72f10e6 0xf545b74121829e 0x2cdc10f8233021a 0x112c0ad801f0242) (w 0x144c3ff80e11306 0x1b8c31c8447085e 0x21cc3c987910f16 0x1c543a380c90e5e)) (q (w 0x2c1434d40e18002 0xf540e1864d1662 0x13c4397887302a2 0x1d1c3c98457134e) (w 0x16b41168cb9043e 0x43421980e10f1e 0x32400087150466 0x15a41e1864c82cf))))) (q (q (q (q (w 0x4340b382f102ea 0x3243c9821f0466 0x1e3c00087150e8e 0x2194289410d81c2) (w 0x1cbc43982f102cf 0x3843c780010e2a 0xe5c25d8be48313 0xa040548b29074e)) (q (w 0x62422e821b166e 0x1c54070878f021a 0x1cbc43980c90002 0x34042c340018866) (w 0x289c086c5c501c3 0xe9c219845d0502 0x6260008be50c72 0x3f616380fd08f9))) (q (q (w 0xd543b38d0100fd 0x13240f4877a831b 0x63459b887300fe 0x18e41aa84cd09ae) (w 0x52c02288c0831b 0x2b0c41d418f846e 0x22ec3bd81fb83d2 0xd542c385c50c7a)) (q (w 0x2f941d386390002 0x7b40b08982842f 0x3214265871f0e3a 0x1d8c3168355042e) (w 0xe9c00085870b8a 0x2f9431e88bb0efe 0x325438641ed8c72 0x7b410bc7390e6e)))) (q (q (q (w 0x2cdc12b863d0c5a 0x3f423e864d029e 0x63427c845f058e 0x18e45f280010312) (w 0x1c3456186b48313 0x22ec0fd418d86aa 0xd542c385c50c7a 0x7b65f283a70c72)) (q (w 0x161c2e28a570319 0x17140c681ed0c72 0x2f941d380010b0e 0x2cc41d418d8c72) (w 0x2a410e81e50d0a 0x16441d41ed8c72 0x7b421786410d0e 0x8740f284cb0276))) (q (q (w 0x18e41aa838f0152 0x8740f285eb0d56 0xe3c054818d0466 0x171445d85950ec6) (w 0x161c31e855b0aa2 0x45f28355074e 0x6245648457043e 0x16668086390866)) (q (w 0x4944a1865b0fed 0x63624d8b048313 0x8c4326882b0e2d 0x7b63cf873115ba) (w 0x26c38b81e90fc1 0x1a740c681ed0c6a 0x1b9c3cc85c304fe 0x18e43cd87310f42)))))) (q (q (q (q (q (w 0x15c431e88bb09be 0x32ac3e0409b8ab6 0x2cc432683d50e76 0x70c1f5850b091a) (w 0x144c0a887f50bf6 0xf241d386390136 0x3404279821f077e 0x1641e683c50672)) (q (w 0x1fdc32d87f48137 0x1d7c3dd879d031b 0xce404d86ed0f4e 0xf141e683a70002) (w 0x316404dc0591a02 0x26e04d87270002 0x25638781e90129 0xce20f6cc950e1d))) (q (q (w 0x2ee20fdc3c5079a 0x133403f83e10fea 0x1eea10ecd010c72 0x1e9c3af86850312) (w 0x188460441898dda 0x8de0908b368453 0xc8450684a70521 0x19cc393870d0a2a)) (q (w 0x1ccc39d87370ece 0x1fdc171863d0c5a 0x181a138c2570fea 0xa42178c1e901ee) (w 0x121428a83210946 0x1c643bd8721043a 0x2540c482f10e3e 0x1fd417183ed04e2)))) (q (q (q (w 0x42668bb90fee 0xf141e68385074e 0x18f4316805903f6 0x8dc12b85130bf6) (w 0x1d4210ec6390136 0x113a0f6c74f03da 0x57c3e0844d05f2 0x18f43168639192a)) (q (w 0x6260c4879c84e3 0x71c140818f1749 0x1c5c04889830a2a 0x624138871f0e42) (w 0x117c07e864d03da 0x18b42b8821d09f2 0x412b863d0ab6 0xefc1e283cd074e))) (q (q (w 0x1640fd84df152a 0x24631c809b046e 0x1cec39885150e55 0x26c40e80008137) (w 0x3f61d382570672 0x95c00088f90fed 0x95c19c809b01fa 0x2a245648cdf0436)) (q (w 0xf14048845708ba 0x10cc1d38059079a 0x2460f4859680b3 0x9e433f85bf123d) (w 0x6261fb8a0081fb 0x18f20c7c5150e41 0x13020fdca230b82 0x148440f421d88be))))) (q (q (q (q (w 0x2fc33d87f5055e 0x137212bc1fb0172 0x1c3a084c1090702 0x277c34983fb13de) (w 0xd0c4f242718d26 0x1cfc39687f28523 0x3ac054859703d2 0x80c0a9823b04b6)) (q (w 0x288c0a3423b829a 0x16042bc85c50c52 0x16443c38245173a 0x80c5f281130476) (w 0x51e089815506f6 0x8ee4cb81d91589 0x76425e4245892e 0x9fc5828c3d067a))) (q (q (w 0x125c0aa815309ba 0xdfc1c0850a85e3 0x125c0a3824505e2 0x51e089815506f6) (w 0xdec24b8b050479 0x51c266811302aa 0x125c0aa837b0476 0x2c3428541478226)) (q (w 0x125c58282c70582 0x9fa11dc1530c16 0x1f4c1bb8189109a 0x51c305850b02aa) (w 0x1c4a0a3c49702a6 0x51c31c4189867e 0x44c0aa867e828f 0x26544c64245828e)))) (q (q (q (w 0xbe61fe891b0583 0x8ec17c81090a15 0x5540a981d9187a 0x1802084c4970226) (w 0xbe6089850b0702 0xbc417c83fd0479 0x42624b8109132e 0x4220a3c147048a)) (q (w 0x42608981550cfe 0x7ec168815901c9 0x1d440ca84d10b36 0x7743a586db0a5a) (w 0x47c06083ad0352 0x1e0440d81d90692 0x96c24b8ac50f06 0x51c43f810917ca))) (q (q (w 0x554467884b0406 0x28d2084c1470226 0x51e0898c0b0312 0x125c0c984790521) (w 0x42411e8ac502b3 0x4260aa8109028e 0x13544878a2b162d 0x125c0aa83fb0a16)) (q (w 0x1e7c3d4879c828f 0x156c3fb85710e62 0x70c0e8864d10aa 0x13bc515892d061e) (w 0x4240a68203074e 0x125c28584d504b6 0x64e4d888b88313 0x1ce439784930e6d))))))) (q (q (q (q (q (q (w 0x64c5f284c903d2 0x2ea20c9c30f05ee 0x5360a68b0b03a2 0x19345848a93042d) (w 0x22e40e8845f17ca 0x12f425c862d1176 0x5340c9863d157a 0x10cc0c4812705ee)) (q (w 0x80c28584cd09aa 0x51c24b863904b6 0x55455e891a8313 0x69a0c9c189092e) (w 0x1e7405685e70502 0x22042db87890f3e 0x49c1fe83eb0a26 0x69c2828964834f))) (q (q (w 0x96c0848193061e 0x16d20c9c189028e 0x2f9431e87f50b82 0x64c1d389c51396) (w 0x51c0c483eb07fe 0x51e084815504b6 0x26544c741898476 0x64c0aa891a8327)) (q (w 0x93a0d3c4970866 0x96c101859701ee 0x2b20d4c0a903d2 0x1ce43958477061e) (w 0x80c0d487270596 0x1cba0d4c96f04b6 0xe7c05481a903a6 0x2fe42ea41a984b6)))) (q (q (q (w 0x11dc1c9830f0e62 0x74e39382cb0ce6 0x13ac0e981e9050d 0x4240aa820306aa) (w 0x142c0a384cd04b6 0x74e1c28497034e 0x1da435f840b1129 0x9f447283930cb2)) (q (w 0x1e241d685d48477 0x88c23b830f0476 0x80c1c281d30e8e 0x62412d810902aa) (w 0x125c0d3850b099a 0xe6c14081a882ab 0x624084815517ca 0x54c26e8373099a))) (q (q (w 0x125c0d3850b028e 0x1efa0aac1470fc6 0x1d3a0c4c73f0f52 0x62441887270f52) (w 0x156c2ca8571060a 0x29dc287864d0386 0x424101825b02aa 0x4266538639028e)) (q (w 0x51e5cf8a990d69 0x8220aac19d17d9 0x1e720c4c20b17c6 0x125465441a798d6) (w 0x2bec4768b648353 0x2ffc2598303097a 0x74e2198b6102ea 0x22441d383ad1715))))) (q (q (q (q (w 0x115c35b824f096e 0x6de23d81b717ca 0x6dc25e84db11a1 0x306c0b68ad50d8a) (w 0x1bfa0b6c6b30212 0x114c37b41b78962 0x12542598a1f036e 0x1a0c56241b78866)) (q (w 0x74c0db816d0226 0x5b6680843300c6 0x15ac45083ad17c9 0x87c115864d0736) (w 0x75c22f82c70f02 0x12e455e8b450386 0x14040c98995132e 0x55c0a783611236))) (q (q (w 0xff421985071a02 0x44c11e8339013e 0x31f40f641b7958a 0x1934314862d0ad6) (w 0x74e5c3853d0c7a 0x74c0fc81d700d9 0x1e0410f898d17ca 0x2d140e1845f058e)) (q (w 0x26544cb84b9157a 0x14040d082710326 0x1c00587071236 0xce41fe809f036e) (w 0x141c5628433047a 0x54c0a781130c72 0x212005cd0102ae 0xdc565406d83b2)))) (q (q (q (w 0x2b5a0a7cac50672 0x47c0a781db0016 0x2b1419c803700da 0x2bb431a414f8226) (w 0xdc0368acb03b6 0x14040a781130672 0xff41ff827f158a 0x2c583406d847a)) (q (w 0xce42808037010a 0x1b413f8113158a 0x61c11e83fd07fe 0x1b62c482488017) (w 0x187c224845b0e9d 0x15c4427845f08da 0x2f642ad85870296 0xc74381849f0592))) (q (q (w 0xdb403f40858caa 0xad40de407f86a2 0x54e1aa89f0829f 0x1c5a0abc2810c3d) (w 0x61e1388711031e 0x15020c7c2611739 0x744633896503fa 0x10d4203419383aa)) (q (w 0x6f61ea87a0836f 0x21a0e9c30f0951 0x35418f41d580ce 0x7e6119884083b3) (w 0x1740feccb50dd1 0x404347420b958a 0x91604c83628477 0x1ad421283fb1949)))))) (q (q (q (q (q (w 0xa94122839510d2 0x87c06c88048493 0x96e680815081b3 0x211c3d980d90841) (w 0xdc44728425066a 0x34435b824906e6 0x26412283951482 0x226c508860281b3)) (q (w 0x1b3c40286768493 0x1adc68086cb0492 0x34419c86c11726 0xe5406c827506e6) (w 0x4cc11d4291848a 0xdc41ba80d101b2 0xcdc5c440d9848a 0x29042c5839901b2))) (q (q (w 0xa4404c8245072a 0x154a06cc09906c2 0x17436e866f022e 0x2a4680830d008a) (w 0x3441ca8a410132 0x340402285528477 0xa466808552848b 0xa940898aab1589)) (q (w 0x8ec1ca80a90522 0xa42163c04501b2 0xbc602280d90152 0xbc408981010e09) (w 0xdc41ba80d90476 0x70c2c9423b858e 0xb1e09e81b9043e 0x1ec211dc23b0619)))) (q (q (q (w 0x1c2178c847114a 0xdd443442f98b92 0xfac28d81070266 0xa941a783e918aa) (w 0x15d4088410785f2 0x1e2c397855b102e 0x3404083875b0dc6 0x34465d830b05e2)) (q (w 0x2a406c823b059a 0x1b741638068820f 0x1140208a3f027e 0x26405482f1020e) (w 0x3441ca8a4101b2 0xf5401c40418476 0xc2c54083370c9a 0x290436e821f1a02))) (q (q (w 0x45c1228099072a 0x26405486dd0cde 0x3441ca8a4101b2 0x10ac19c40398082) (w 0x1cec1ea8726820f 0x7240de8748827f 0x193419c83731136 0x204c19b83310c06)) (q (w 0x340418581c1066a 0x87c06883951482 0xe4020805d0422 0x8ec01c8043054a) (w 0x170c40480e68073 0x79431e88bb0996 0xd3c6808603042a 0x6f631c83951482))))) (q (q (q (q (w 0x1e843ce84610a3d 0x25a427e81c90f4a 0x92450a41e582b6 0x290468081bd03ca) (w 0xcc42198373072a 0xc2c19a8813066e 0xa94020805d0072 0xe545208039027a)) (q (w 0x332406c40398132 0xe41af837515be 0x92c2c340398132 0x1762d68b808083) (w 0x2a4680804117c9 0xe41cc8281069e 0x36608f87528073 0x1242f6864f02a1))) (q (q (w 0xccc19a830f0f8e 0x126680853d0c12 0x18ba080c3710201 0x36c012802d000a) (w 0x2641af82790072 0x36e35081c0805b 0x227c26581e90d69 0x18f445d834f0d9a)) (q (w 0x340401c86b30d8e 0xd345078ca6837b 0x79423d8bec83cb 0x35c0bd8b610d42) (w 0xdc45448a750056 0x50c4c6843306ea 0xe5401c8099037a 0x2fb20a1c02d0732)))) (q (q (q (w 0x5ec23d80650d42 0x88c39a41bd8866 0x79607b87970e8e 0xb2c39381bb0ab5) (w 0x29720ddca5f03ca 0x6f40c080650d42 0x283c62a418194ea 0x1bdc0c0834d037b)) (q (w 0x50c01c802b01ae 0xdc41ba82790132 0xb41ca8399131a 0x60603280da8057) (w 0x216a0dec1bd0e79 0x161c2a881bd0226 0x1406b81810c9a 0x2640a180a91a02))) (q (q (w 0xe644c6837106ea 0xe4016802b072a 0x18f40f48b0e8287 0x189c2e886d9085e) (w 0x50c16c89470daa 0x9e404c834f1a02 0x2a241ca8399131a 0xe4219802d0056)) (q (w 0x46c36e402b8c72 0x18c5b080110aa6 0x2a46808045004a 0xb41cc8a6b0132) (w 0xc1c31f82d88023 0x50c193862e8287 0x1a419a88d28287 0x440a1802501ae)))))))) (q (q (q (q (q (q (q (w 0xe641ca80390132 0x154a008c02b005a 0x10cc433817b0092 0xccc19a8d010c9a) (w 0x1adc3c183d4804b 0x44c01240498d96 0x144348371084e 0xe6405486e1054a)) (q (w 0xe5401580390022 0xe643704025805a 0x109a034c02d0022 0x21a41b885f901c6) (w 0xb41ca802500d2 0x4400280d70056 0x9615280990072 0x219a034c2050e09))) (q (q (w 0x109c071887d0376 0x24041ba837300d2 0xcb419a88690666 0x19452d830b0086) (w 0x4400280d7004a 0xb41ca83990056 0x2640548d010072 0x65c12c4011854a)) (q (w 0xae1528346804b 0x9fa016c27906c1 0xa944304039854a 0x26615287ea80d3) (w 0x243a06bc2a510d1 0xa944a840e3854a 0x5ee15288fa8287 0x2712007c2a5001d)))) (q (q (q (w 0xa943e94181854a 0x6f615289ca8377 0x246a0f2c2a51499 0xa945234205854a) (w 0x8ee1528af68423 0xfd2122c2a516b1 0xa946064249854a 0x96615283f88497)) (q (w 0x2e8a13fc2a51605 0xa9427242c7854a 0xbe615284e685e3 0x292a182c2a516f9) (w 0xa942804307854a 0xcbe1528b66864f 0xdea15fc2a5057d 0xa941c9433d854a))) (q (q (w 0xd0e1528508867f 0x10fa1a3c2a51685 0xa946494349854a 0xd661528812869b) (w 0x5aa1afc2a50c85 0xa945c1416b854a 0xd9e15285e486c7 0x1ac21b8c2a51559)) (q (w 0xa943ec4373854a 0xd06152834086eb 0xec21bbc2a50915 0xa942a0437b854a) (w 0xe061528c0686ff 0x1c6a1c1c2a51069 0xa9420d4385854a 0xe4e15286148717))))) (q (q (q (q (w 0xaf21cac2a50d5d 0xa9443642bd854a 0xec6152886a872f 0x3f2006c2a50019) (w 0xa9455440fd854a 0xf2615287b68787 0x11620c9c2a50325 0x116c36342a5816a)) (q (w 0x56c140844908be 0x89415283911142 0x17142ad85830cd6 0x1af430b8b710b0e) (w 0x4466a42a589be 0xe460c0801192de 0x11021f0c0f70d71 0x290c29543ed932a))) (q (q (w 0xfe61e2801087eb 0x10921f0c3e10eb5 0x146408843fd8762 0xffe2ca881704ce) (w 0x1ca2203c0450b25 0x2ae05583e187c2 0x19b405586810aa5 0x1b6c3a586750672)) (q (w 0xf845ec86b70e92 0x7ec26689be8817 0xb1a20dc2870b2e 0x46c0a8422b8456) (w 0xd3c1d041518396 0xb1e22584cb0502 0xe3a1d0c46909d9 0x45435b408f811e)))) (q (q (q (w 0x45642386750caa 0xa04150863317c9 0x1dd40ee83d48843 0x92c528803883bb) (w 0xd9450184238846 0x118425a83190802 0x1c6438e85330b4e 0x6c409a8bbb1062)) (q (w 0x71c2898865116e 0xf841ea826903ba 0x1c5c1b284228803 0xc4c18c83170b42) (w 0x1c9438e85a70aba 0x9a40e386d30e32 0xd24134431387c2 0x293c1b5876484d3))) (q (q (w 0x9a443f85730632 0x1346268313151e 0x211428983d50802 0x1482134c1dd0b0e) (w 0x2da029c3e100a6 0x8fc39d431387c2 0x22c29680530366 0x27643d1820d0412)) (q (w 0x9a43d686f50e42 0x219431e853503ba 0x642d540538a26 0x154c02083ab01ea) (w 0x7761f0835503f6 0x4d409d8c7f0dd9 0xc5e1d6841e84d3 0x100668087850d9d)))))) (q (q (q (q (q (w 0x1fd418a80b7103d 0x2de68083e10fee 0x105440f82b10159 0xa0a20ac3e11a02) (w 0x2d9459b428387c2 0x441e68a14883f 0x2e8442785ee8847 0x1f040b38824887f)) (q (w 0x184a0b3cd010c9a 0xf842898865183a 0xf5c18344439a02 0xe2e095838b0786) (w 0xd1e1a383f70851 0x6c21e1c2d1130d 0x34040d741b19a02 0x6b668081ac835f))) (q (q (w 0x99a0d9cd010365 0x340408842679a02 0x836680820c8223 0x8221fbcd011059) (w 0x340410742099a02 0x11261f0893c841f 0x165a226cd010fe9 0x340429e44539a02)) (q (w 0x116e68087f288b3 0x144a231cd010c79 0x340438444699a02 0x11b6680889088d7) (w 0x14ba001c3e10005 0xf84298447787c2 0x11f61f0899e88f3 0x1682245c3e10b39)))) (q (q (q (w 0xf84441449387c2 0x12761f085a28937 0x1482251c3e10aad 0xf8429244a787c2) (w 0x12d61f0899c8963 0x1902260c3e10b61 0xf8452444c99a02 0x139668087f689b7)) (q (w 0x11920b0c3e102c1 0x3404400446587c2 0x13ae680888089cf 0x2312277cd010fd9) (w 0x340420444f187c2 0x13ce680867a8813 0x306227ecd010be1 0xf84608450187c2))) (q (q (w 0x141668088888a07 0x2232248c3e10921 0x340444a45079a02 0x46668081188a13) (w 0x3ea289c3e11915 0x340414f40fb87c2 0x145e6808be0853f 0x228228ccd010c6d)) (q (w 0x340429b451b9a02 0x145668085148a3f 0x169a1abcd0106ad 0x34043d745219a02) (w 0x9361f0824c8a4b 0x304a297cd01163d 0x3404250453187c2 0x134668084d08943))))) (q (q (q (q (w 0x14de1f08d010a9d 0x3921d4c3e10751 0x340425d40e59a02 0xa1e68082868977) (w 0x1dda29ecd010bc5 0x34040f345419a02 0x34041f0874483cf 0x153e68087de8a8f)) (q (w 0x4721eacd0107a9 0x34040a5411d9a02 0x7be1f081ee8297 0x11a2a9cd01107d) (w 0x34040a4404787c2 0x155e1f0881e8293 0x2b22adcd010e69 0x34043c240ad9a02))) (q (q (w 0x15a668087fc8ac3 0x122175cd0105d5 0x340402040499a02 0x24668080908083) (w 0x26a0fdcd0103f5 0x34040ff409b9a02 0x15ae680861283ff 0x23520d2cd010349)) (q (w 0x34040c4456f9a02 0x61e68081868313 0x95e1f08d0104ad 0x4fa03fcd0100fd) (w 0x34040c6413f9a02 0x34041ff418d87c2 0xffe680841a87c3 0x14a0a8cd0102a1)))) (q (q (q (w 0x34040ee40539a02 0x106e07a84a683bb 0xd9a2b9cbaf14c9 0x205c09143678666) (w 0x15c412181ae8aeb 0x71441342438246 0x161632686b70c92 0x161e562865f0e09)) (q (w 0x20da0f1cbb303c5 0x44c11e870506ee 0x1626253849a86ef 0x164614f89a11139) (w 0xa142cbc5330939 0x166e530864c850b 0x1360e2804d035d 0xe2425a899b0751))) (q (q (w 0x130c07641af8176 0x2d42a0845301c2 0xdec21440ed844a 0x5d40eb86ee844b) (w 0x1ad413d867286f7 0x7dc081427b8e56 0xee01d86bc83ef 0x191202fc05f14cd)) (q (w 0x2edc2e640b38166 0x12d6397872b0e6e 0x1a2206ac0d50421 0x47c08b87a104fe) (w 0x1d4c36586a70cca 0x9fe25385568423 0x1ad206cc0d90d95 0x63a261c727023e))))))) (q (q (q (q (w 0x7fa0c7c4630a6a 0x56c27345418292 0xe9c22f8b1c8b3b 0x14540a583f7043e) (w 0xb4a1fbc45904b6 0xade2e98445056e 0x13aa0fac1f514fd 0x213c18882fd05be)) (q (w 0x76c1f142d381c2 0xade15b84ae83b7 0x253c1da83b90921 0x17743088445083a) (w 0xc6402a81c7049a 0x10761d9859687c7 0x9fa248c79509f9 0xbec17e80190562))) (q (q (w 0x20c213fc0f507ca 0xecc24d42fb839a 0x48a05bc313016e 0xc1408242fd849a) (w 0xf96280855c860b 0x57c2c880a90419 0x1cc446181228b43 0x1bcc03e45a38f3e)) (q (w 0x2b122d3c1130066 0x41c08985a70856 0xb429441078226 0x44c019807d000e) (w 0x41c1e38ac50132 0x130e261873080fb 0x1f419c8305106d 0x109a03ec113020e)))) (q (q (q (w 0x2b1438283c7060e 0x1f41628113022a 0xce40158836820f 0x41e0838033058b) (w 0x45411d83bd01f9 0x3f603e8113106e 0x6fc0e0818b0699 0xc1c1b0839c8317)) (q (w 0x3a400380a1084e 0x44c07e83c7019e 0x29c213423b820e 0xf1c11c80e90476) (w 0x1c08980fd019e 0xb401c40a7820e 0x28400382771282 0x41c08980cf01d2))) (w 0xb6053823d0672 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1966170),(1,220454363217926),(4,1121528812863610958),(5,132506185343009),(6,810745251450986635),(7,98967590600851),(8,127008090284239),(16,1121523315909451977),(17,136903090692231),(18,3948067134974747598862),(19,55315034689386229911437448),(20,1121520016770343085),(21,123709487816849),(22,118761685311521),(23,1008920128266493985),(28,14228750536),(29,12618608891993197363222),(31,15906488491),(32,47834259308566),(35,963203790936997240536834424849),(36,9150666024529219026974),(38,11142189240628413808657),(41,614090803521155609590000640032),(44,136905305563302),(46,9150666051479267631279),(47,1085463728604979335),(51,113811735830663),(52,123708950970521),(53,113259563843727),(54,3309632),(56,416),(62,118211459735585),(63,517967839459205205),(66,490276849955131438174774493198),(67,1035928528602734689),(71,56826525291048965618868181507036594182),(72,517946396499173398),(74,8486321992817967628347),(75,118761685672083),(76,119311441690777),(77,8855446074952719482912),(82,120960574726301),(83,123709487636513),(85,1841990941372784663),(86,481935193277063238),(88,83566574952471),(89,5608458764584881414160),(91,1349331213576606419231832020547063060069867543),(100,16644964442),(106,968387731620216967),(107,123709286916303),(108,131948912320545),(109,932353986262253710),(112,428),(113,132506252378321),(114,58830449360938),(115,9150666050926625734753),(118,4464630028179209642009),(124,1121531013564604623),(125,261227472098574342),(128,959382729845350548),(132,16174653495),(133,103367400738063698075328543),(134,343),(136,1288047087694561294),(138,10201727009),(140,436899197472727065),(142,436899746691670033),(144,1121528264047124661),(145,432),(147,136905372663886),(156,203417369329699),(158,828762946549137542),(159,1080895800164605984),(160,136347495391263),(161,75264635363109005894017224),(162,26911473698),(163,11437499287489583964198),(164,284759156212289090248614658082),(165,62129386946608),(166,75264524664630714949877933),(167,13208332681419567013961),(168,508942495779119121),(169,6937391256114866212516770131591240),(170,932341891634405515),(171,12323321319691535917070),(172,1121528809977520273),(176,463925740354986002),(178,1324087980348203014),(179,8855220843292358213646),(180,1324114369164140550),(181,824257699667894444),(182,72846304018449190809100318),(183,118211393020039),(184,8892371075658583056529),(189,136904298930380),(190,614085967338297850456077557895),(191,34155991687204313848209440),(192,136903762043084),(195,8855446074959027961910),(196,93702598165047054264844334),(197,833264898855452814),(198,34155844189827213635633184),(199,4243043903368260231190),(200,8560329705974331482318),(201,9187564043225642967215),(204,163831125229611),(205,163834346553387),(207,69823362090945329506803735),(208,11544125578),(209,108203325485551235583762470),(210,1035891140911906854),(211,126458870415393),(212,132505044361392),(214,1360113478899417126),(215,454633859523945113938808465196839636058135),(216,1360113478899384334),(217,1360112928808026126),(218,109416272695371181439967262),(219,9187523510828996673688),(221,14832836817),(222,136903761952921),(228,1117019163707097185),(230,4132521059414798778384),(233,1657439569421631592),(234,8486434619646318420065),(236,118209782341767),(237,1085494517749325969),(238,19109721485375612037220243545558081558),(239,1843421),(240,126451555524672),(241,8855261411430918094992),(242,1013428677374443677),(243,11437373171306787553299),(246,108207347177501578609819695),(247,2140065534970014351366),(249,36574175444396339576037408),(250,1040432131384664214),(251,990891435837620381),(252,1121523864993980569),(253,517963990832963606),(254,1008886590141939745),(255,517973337956999210),(256,136905372303390),(258,14832697501),(260,1396146674501828646),(261,8265073670418691309601),(262,1396146674501730326),(263,1396146124410372118),(264,16107044897),(265,116010826260627),(267,108207347177501578609770543),(268,109412029908202684592807978),(270,1085497266528452713),(274,1013424279260496014),(276,14759061656808184365106),(277,6826119560573819879577),(279,1121528813870317781),(283,9187559539074112348326),(286,15033663521),(289,32438814629902),(290,74962293209700666021634215),(291,475170),(292,9187491980133442781341),(293,123709823328401),(294,8782530966035846037480816169443342),(295,100063678767134),(296,126458401448087),(297,5302214686),(298,100617059246215),(299,164715775270654772721044123433512034631711),(300,1121520016233332893),(301,35737886392352),(302,14508844018487257410486286),(307,1441187618644951072),(308,1612415116274950179),(309,1035945575864393792),(310,284756435391235138336973930502),(311,123709890822202),(312,12214255649),(317,86445796845599330805432367),(318,123709554925713),(319,55497297305169081365154438718316363807),(321,247614305093061503704348508178),(322,31133529582237247668281378),(323,63779392602162),(325,103375480398456633684475911),(328,17594266599438),(329,14462706763836066160646),(330,827042477460455760500823244872),(331,199018785882147),(332,12618392664777339625542),(333,106394327572128235233214496),(334,127008090284233),(335,544997684231733304),(338,963853891261620254),(339,24181431243594999051567118),(345,108816532174566936611143718),(347,560846487607681651636061303842871993188384),(350,9150670556178675261608),(351,9187514495932623872204),(352,8892393611801749258441),(353,708148856186404542789261197343),(354,118207701721121),(355,61484056442545548688442607980019204146),(356,131951059410991),(357,136351656132665),(361,436892599731879950),(362,1486246157188956235),(365,13826089103),(372,113813212414094),(373,1020135437826175645975857856537),(374,279805884528870633537433624608),(376,9150670554528199868616),(377,1085491219214500000),(380,9150670554527864299720),(381,2454448890836195861297776973578256),(382,247607654672743911656362598414),(383,100948589850123809736286222),(384,12322780866295170981919),(387,123709890822301),(393,1751930493898842135),(395,12987052816778589241376),(399,100617059221639),(401,1085468127255675049),(403,132505379938449),(407,810744151738220686),(412,15033630753),(413,1277985),(414,132506252411040),(415,132506251927705),(416,1121520013012082833),(417,995414828620832910),(419,123709488234656),(420,15100747921),(421,1080981022584717456),(422,98967926169768),(425,75264635318065312367788238),(427,36574175444400737622622240),(428,116562259992721),(430,8486475167988299972808),(431,1121520016166199441),(433,98967590600871),(435,1121522766153654479),(439,8486470661086043586694),(440,136904298848416),(441,1121528812796502220),(442,1085495068377948360),(443,113811198804001),(444,75264524642103368145567896),(445,8892371089403418108049),(447,9187564043223227007144),(448,1013430876934668495),(449,74962293209700666021634190),(450,123708950913169),(451,96768567328814),(453,123708950945945),(454,1540279456911474758),(455,1540279456911474710),(456,1121523315238363340),(457,123705796829329),(458,8892344074404670046384),(459,8892344041415361306654),(464,930967483681179397312951549986),(468,15052993577442018517068),(472,1040455223813472463),(481,901329760518984575620118863948),(484,64987289796530653948436616),(487,684594976075800599),(488,15101304938),(490,508942495779250208),(493,1121523314298642585),(494,131953543487632),(495,12618009843414642122777),(496,1072108970650359255324858507286),(497,153825244147689480232232929977148278824985),(498,3689560502618174930959),(500,1558296054712647754),(502,9150670557827942711495),(505,9664413729),(506,6125550174724662433780809840582690),(507,279803768281456468786128617502),(508,1121523315909517519),(510,1040455223477928143),(511,616528899539132577154924429334),(512,9150021957557917319198),(513,12987052816778052313120),(514,235301998436383),(515,43221496380180544797007894),(516,409871001766641678),(517,1008889885522255936),(518,86441406191725022686732313),(519,9187564045975429062872),(520,113259898847265),(522,960673812940915499691307376719),(525,1751950285108142086),(526,36573695829055371668422690),(527,101167352037523),(528,8523328116583991533599),(529,8855477611153751400601),(536,194620672491619),(537,227),(538,136904701575337),(543,360331405596942367),(544,9150670557827942711496),(545,264949393729489235330996625426),(546,12987016787981637378080),(548,54978467217414),(550,53332488683552),(552,13577853039091116417041),(553,30790016974870),(556,413),(557,66528238829624),(561,420),(562,4464585000429071990818),(564,424),(565,481935743771099215),(566,596758433233301074223644999712),(568,1085494517279621265),(569,75264524642109967228846253),(571,222653386473478),(572,224852409729030),(573,72846304045475188767637681),(574,61146942257474661218891842470466420808),(575,1117020816129196200),(576,9150666051479267508390),(577,136903627563161),(581,3689767698990916796488),(584,826980519827755588016660545550),(585,1824012830304206920),(588,9187564032779745624237),(589,1747451636638908488),(590,1837523629186318408),(592,1020135437826175646525613670425),(593,1769969634775760968),(595,213857293451270),(596,1657386792527921232),(597,1657386792527921200),(598,13577312604387119996975),(599,1657386792259289136),(600,216056316706822),(601,8892398123648451731622),(602,846820508001962237850074931258),(605,48384350666774),(608,3813882065300745560858799776979029577131376671),(609,15032860705),(612,4243215057748501389391),(616,463919145969901590),(617,10552181678238582693913),(620,79172421369905),(621,1842004685469507590),(622,136355885252788),(626,53332220182560),(627,517972787932479526),(628,1693419988130267192),(629,53332488618016),(630,1693419987324829752),(631,544999334170386520),(632,54977863237638),(633,544988887132012576),(638,544988887400448032),(640,14942074387581001416719),(641,1751932692922097670),(642,517972787932512298),(643,26391433527334),(644,355801964828868625),(646,1040453024387563727),(647,1117025214175510701),(648,11142342363015744405542),(649,1824007880823816198),(650,508960090113040416),(651,747746615026361894596247896098),(652,508963937799495697),(653,66527433523256),(654,8855364976076176875535),(655,34155991687204313848217632),(656,544997684231667760),(657,8486466158039661658246),(658,7600707109152417374230),(659,3416435),(661,11142297321521979711530),(662,26039058466),(663,10551893412126692392977),(664,450392400612024326),(665,27448344610),(666,3449143),(667,30226060341671992343396383),(668,130875075059018910893596686),(669,75264524642109967430238414),(670,59380205215808),(672,34760565381048965578145826),(673,3186967),(675,30225543778783187941187601),(676,12322906976431257542726),(677,767592950577887057725067034679),(678,284752808613717738307371589657),(679,614090803521236618308200292385),(680,3514655),(681,8265105163726017003542),(682,26374602786),(683,14315123814493904920648),(684,11806425149669892284448),(685,32439351566358),(686,27112800290),(687,824241204979908742),(688,544988887064903712),(690,3186987),(692,6775032974612055878588697816588305),(693,11142315338119445266446),(694,7674777888649368436870),(695,927800904047345706),(696,3547439),(697,96768768704647),(698,287),(699,69823399137573463825432678),(700,3383607),(701,123709018054809),(702,708163967759149717407607816223),(703,113809721868321),(705,3547447),(706,1360182754641428494),(707,132500815093791),(708,30226244885683268952932358),(709,80273610948638),(711,1121520016703488160),(712,886430053425704782943010357286),(713,19647110820264355939139598),(714,3547457),(715,450406147326279714),(716,968374536809668746),(717,91268995694638),(718,752164366870962246),(719,3187015),(720,7261870225915882372859095769604143),(721,1008859096310734862),(722,3219805),(724,8486475169637500330190),(727,3318091),(729,819738701105192983),(731,3481935),(732,13651626560120932646962),(736,3449175),(738,3514711),(739,6494042131851751071879),(741,3514715),(742,103367400792108542871592982),(743,54979474079787),(748,34155991763780352531103776),(749,11437373169657520209951),(751,3285353),(756,13651113095330674720818),(759,3506223),(761,1080987069696835665),(762,199017712181283),(763,3416427),(766,136904298897592),(771,126451622232094),(774,576949579437753854169768378502),(775,2810167),(779,1116976276444995614),(780,9187491977384999256209),(781,833263249520951440),(789,12986944725439260139551),(790,3449191),(792,64685206127272410331078795),(796,114),(806,1425454),(824,1116976274834145337),(833,132506252337312),(837,1049465170840576134),(838,7114022943),(852,824254950284402785),(853,1666458320326098994),(882,80273610948698),(885,1080899647985541163),(887,1085481871218172070),(891,114363102494918),(892,85771571175457),(894,1085491220019650705),(896,123708816728209),(898,10470162465),(899,100617461899411),(901,1080943079768596527),(905,15101305032),(913,8486466158589753491595),(928,1035949424760234190),(934,97317987409966),(940,1121528813870227632),(942,96768433111086),(944,5608458752491461664792),(947,126451555524666),(951,11142761224169368928294),(957,1035927977571672118),(958,15034187809),(959,24832032869),(960,136354475212833),(961,136351656124446),(963,1117015867252736089),(980,91277847448039477437923375),(981,1080943079164477470),(984,1245208),(985,131951059410974),(990,1008919572671488015),(994,75264524664630714949877934),(996,12618036865563303231567),(997,13429720619805338624043),(998,12322934001327489499206),(999,648567828727078959),(1000,1035927976699158551),(1002,69521130766659259036942470),(1003,557121682735447201866181959711),(1005,1080977166776803392),(1006,1884262),(1008,111830066050899828258783266),(1009,2031736),(1010,123709554950301),(1012,1080917242319331386),(1015,15435874335),(1016,3088695),(1020,123159127375905),(1021,1080943081916342302),(1023,3481959),(1025,16107044923),(1026,1116976274834137118),(1027,15033253921),(1028,1121528264047395029),(1029,810745251450986526),(1030,1121530463204606041),(1031,64987400504012844940984455),(1032,9187491972433438056481),(1034,990879889489076371),(1035,3547423),(1036,1121530462734835865),(1038,123151745507387),(1040,65289927079803932852248712),(1042,11142315338119512449038),(1043,1360182748198977550),(1044,123154966519841),(1047,11437526296992653131814),(1048,544971292731113504),(1051,10470228001),(1053,13651626505687120887838),(1054,1044962122311065775),(1057,1085491219751624864),(1058,3514721),(1059,83572547919905),(1060,9150593915260349186078),(1063,3514703),(1064,8486430078658799058986),(1065,1085491219147604110),(1067,15033122849),(1068,8560329705972183736494),(1070,100949475365900790123454481),(1071,1040449725382910154),(1073,614088083290492036487918715022),(1074,3481903),(1075,9150666024535728586782),(1079,108207716328559133046915130),(1080,1040432130981970062),(1082,1121528812863414441),(1083,463901001410535438),(1084,1116976276981882910),(1090,3383355),(1093,1121528813467664568),(1095,11806208971939372072977),(1097,355810211233259542),(1099,8486020247244350545962),(1100,292764765259038737),(1101,9187577558973267247304),(1102,13208413754460270542886),(1103,63228831621150),(1105,7600761145750876053526),(1107,12986944727088460570656),(1108,972895731307700371),(1109,990909026547212433),(1111,16443138194),(1112,1117015858930720855),(1113,9150670554527931424966),(1115,3481969),(1117,3449203),(1123,1080977166776877137),(1126,11879669898),(1132,109411771653779054783848495),(1133,1085481323139809415),(1136,1085497268072161425),(1138,1085491220020134095),(1140,83568722632727),(1141,1080977166776803358),(1144,118211594494102),(1153,972895730502393991),(1158,8486326530506415587462),(1160,123709555318944),(1161,977398780709625990),(1162,12987016787981636993041),(1166,1121520016703504534),(1168,916185041101089603360561643579),(1169,1121528813870252208),(1171,132502963167313),(1176,13577312604388730871887),(1177,1085494518957400233),(1183,9187564033879257505968),(1186,114363102478471),(1189,8486475169637500305608),(1190,8486466158589753508040),(1193,1121520017039089872),(1196,13208413754460270772294),(1199,69823362217046124644319377),(1200,1121523315976364201),(1202,1121530463808970968),(1206,100949475365906288218857546),(1209,96718234826095207838384153),(1214,1666466560019808338),(1216,8117544761522809675927),(1217,13208386729564038815782),(1221,1103502867132842141),(1222,118761685942470),(1225,1121523315976626377),(1229,1504253408134668358),(1233,1630361895557636173),(1234,1121528813870252205),(1235,127008761258150),(1241,114363102224523),(1242,1013428127618302105),(1244,100616455241874),(1246,136901546647641),(1248,12618090908207934595091),(1251,1121523315976560841),(1254,75264155639668449299849369),(1255,136904768413877),(1256,1765467132109578246),(1259,911193692718559914615343013959),(1261,1121520016703463627),(1262,120960574972061),(1267,1044962122311327951),(1273,8486497688185728516296),(1274,64986515114354248252702858),(1276,10551929453568162258958),(1277,8855486620551492485288),(1282,1013430876330262673),(1285,14564352146),(1286,436884901674221593),(1292,15839494261),(1294,1121523315305160857),(1295,100067437764751),(1298,990909026748571801),(1299,12618090910408166268998),(1302,9187564037178396377293),(1303,14564319433),(1304,136903694672053),(1305,136905037152437),(1314,96718529974000387191210001),(1319,12987016787981905813536),(1321,1490998),(1324,1085463729074946190),(1327,12214255647),(1328,96218408665226),(1330,96768768704678),(1332,1044962122311000233),(1333,113812742193290),(1335,67707852753721205614714937),(1337,1121523865061097589),(1339,1117025214175502509),(1340,96218677100583),(1341,98416425255046),(1342,8486470663288824971398),(1343,1040432681274695830),(1347,1630427866859126826),(1348,1040455773166624934),(1351,4464621008333423632416),(1353,111829918476942290041921591),(1356,11437499272096421175334),(1360,8486326528305781686415),(1361,8523413693231168536719),(1362,1121528813870399654),(1372,1035947225669755014),(1375,113259361722383),(1377,12617969311018801094687),(1378,15033565217),(1382,12322934001327489499150),(1383,113253993013263),(1384,10552465377525772836886),(1386,98967590600734),(1388,8523413693231168536710),(1398,99516541018265),(1401,788210208870621214),(1405,1085466478122491934),(1406,75264635363083714307678375),(1407,49481983057963),(1408,123709890822174),(1411,1085466478122246174),(1416,13355929156955920621615),(1418,1121523315976298665),(1424,136903627759817),(1426,1117010365533331514),(1428,1121515066753458342),(1429,64986515114354246910296094),(1434,96768768655499),(1435,101167352152230),(1444,1121528814205788361),(1445,15906463915),(1451,1121528813870391501),(1455,1765440743830511622),(1456,932341339932188702),(1462,19797934114),(1463,3689592034413173293062),(1466,7600851288121161212048),(1467,7674777876554807648392),(1468,1040449175492542598),(1475,1085463728873414798),(1478,103367622207080622914215958),(1480,136903225057464),(1483,1080943078694838302),(1484,968375087236817043),(1485,1035941169831927838),(1486,11437499272096421175318),(1488,12322785372643577421855),(1491,10469466143),(1492,75264524642109965081100456),(1496,10469728315),(1499,117657945194519),(1500,1835104),(1503,106),(1504,117657945956491),(1506,27112939559),(1508,123151745245215),(1511,7674777867756701311112),(1514,12322888959833724805134),(1517,13577312602188029632529),(1522,1753174),(1527,1121530463808970936),(1529,1085497267669303441),(1532,1117015867252219962),(1535,1040455772025577647),(1537,15827824379233628250182),(1540,13726043988680449474610),(1543,13872496542763753201720),(1547,916111901088998416896095567906),(1549,132502694854686),(1551,1085495068646301872),(1552,136904298438809),(1554,1040432681274704047),(1556,111829881547431942942285874),(1558,7342509607433160083541756932866082),(1559,200118633341003),(1560,123324084731801904668434451),(1563,101167352111273),(1567,96768164479022),(1570,1121528812259319953),(1578,1277983),(1579,10469728287),(1581,64),(1582,79168796876816),(1583,58),(1585,15033171999),(1587,1121528813870317752),(1596,745503),(1598,113643491624268673533354039),(1602,111829881506892948957519927),(1604,936836693154471951),(1606,524319),(1607,1121528813870252237),(1613,1687630),(1614,1966192),(1617,113253590360079),(1618,1278011),(1622,16643981343),(1629,9663930384),(1630,131948912009247),(1631,16107044895),(1634,13825064991),(1639,8892371093253386789040),(1643,126450682781727),(1651,1040455771018895529),(1659,100949475365906288218857486),(1663,116010759012502)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387277 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb403e81bb0ef9 0xd64184402d814e 0x29e089842a80fb 0x1f92067c02b0675) (w 0x45438283c70226 0x20541b040cf819e 0x201a074c27905de 0x1fe41878281015a)) (q (w 0xe9207ec0cf10ae 0x26411e811301d2 0x8f408989810672 0x33c19c81bb01fa) (w 0x44c080839a81d3 0x3a41b0839a8203 0x284080410781fa 0x3f4074823d020e))) (q (q (w 0xe8a080c0cf0672 0x3f407481010196 0x142a074c0cf0672 0x303c24684cd040a) (w 0x116430486290952 0x1e04073878308c2 0x69c06c811f047a 0x2074008802d1012)) (q (w 0xcc41ac809918b6 0x130c42b832b066e 0x3a41878339158a 0x35c1838a2481b3) (w 0xcd419681150e0a 0x36608980e901b2 0x44c08a89b51589 0x29e06c80a681d3)))) (q (q (q (w 0x87207ec0630c99 0x2d2c5c34101891a 0x2332083c0630882 0x18c0df81c11366) (w 0x22740ad80d901d2 0xc2c14081070422 0x118c31680630612 0x69c3c080d901d2)) (q (w 0x21c40e4107814e 0x25e04b890c8377 0x84404b85a104e1 0x1cc10f847f097e) (w 0x27441080eb006a 0xb4089820b0196 0x18b40918583047a 0x69c3c080e908c6))) (q (q (w 0x6ec13840738c9a 0x20440381c30f52 0x15c4083864d00e6 0x3a401681130246) (w 0x1e0442b84c301b2 0x7f2039c0a7034e 0x9cc01b8bcf0792 0x44c053823d00e6)) (q (w 0x1ce06c80e9005a 0xb442b81bb0985 0x20603983c70f02 0x201c3d48c890ad5) (w 0x15c4040827102be 0x130c089864d0246 0xf1c06c80e9034e 0xd0c082408180e6))))) (q (q (q (q (w 0x3a4089808100c6 0x1cc1e3823d01b2 0x1ce06c80e9058a 0x44c040c3470671) (w 0x9d4160409781b2 0xb6c53c409d8882 0x81410882f50346 0xf041e5809905e2)) (q (w 0x16c06581fc8133 0x56c14081c10746 0x27410881a312b2 0x65c246864d0132) (w 0xb4410c8485032a 0x8f40168807085e 0x17dc3c08857158a 0x69c231862d00e2))) (q (q (w 0x36406784c30ff2 0x1ce31c809700e6 0x163c11e8b210409 0x24413840978226) (w 0x13fc05480d1043e 0x26341e4868b06de 0x27cc3a08273006e 0x8f40168639012e)) (q (w 0x163c19c83cd158a 0x130c11e81050226 0x1cc08980d90b1e 0x8f414e8204805b) (w 0x2732016c02d014e 0xb43be40378466 0x75c326402d814e 0xf2c102877c80e7)))) (q (q (q (w 0x20401683c7047a 0xbf2016c11301b2 0x104c4034081838e 0x25e427827e8123) (w 0x146a04cc05109b5 0x305a04ec4e5124e 0xfbc2cb40a783d2 0x5c00c84e68197)) (q (w 0x3660f4820e819f 0x2ffa074c1d10c99 0x70c53240eb8502 0x101412b8c02820f) (w 0x64171808e832b 0xa4422685c5055e 0x154c3c480e10976 0x23e0fd86e30f16))) (q (q (w 0xabc0a9859f0aad 0x113427285c5144e 0x132435f415381c2 0x6ee35e86c70d76) (w 0x19320e0c4b113a1 0x9b43e441fd94b2 0x17042db899b062a 0x11a422684e5017e)) (q (w 0x82e14484d108c6 0x105c1d482cf07d1 0x13b43f88a98843b 0x3dc42b423988be) (w 0x95e07b84c28477 0x130206cc0c101b1 0x25b4527831905be 0x9de0e1809c84eb)))))) (q (q (q (q (q (w 0x1b3c3c183570d95 0xeb43f1429d8d6e 0x6543a842af97ca 0x1e4a160c7910de2) (w 0xb163a986f5032a 0xb142778bc50345 0x10bc03f814f0926 0xb8c231862d0582)) (q (w 0x126a03fc44d09ca 0x14422584a70872 0x266c4e08bd5085e 0x293c144831904ea) (w 0xc84272414f84d2 0x87623c821c84eb 0x93432a81570109 0x56c070884f0a72))) (q (q (w 0x15c432682c90362 0x12c414940858246 0x7ec02080190562 0x6ca00cc35501ea) (w 0x318a020c137026a 0x4e452f80c103ba 0x2f941aa80710a4e 0x7ee0c58a7e82af)) (q (w 0x62211dc23b0985 0x1bac0d8418996da 0x7d40fd41b18366 0xdec32941b382ea) (w 0x1ce4056830f0636 0x10cc0758c6301ee 0xc6c1bd865881d7 0x266c24541f5861e)))) (q (q (q (w 0x7d427984fd0766 0x213c2198bff0502 0x38442284030f16 0x3ae63180eb0f2e) (w 0xa441d980510b11 0x100c0e180b7013a 0x1b5c165873f04b6 0x3d452f88a70e66)) (q (w 0x21146318c8d01ee 0x1c5205bc0eb01c2 0x1b8c3c5872f0a6e 0x2de11d80eb016e) (w 0xb44224801d0811 0x12f424687390ade 0xc3c075c73305ee 0x1cfc12684910386))) (q (q (w 0x318c64680f50e66 0x154417b8ad101ee 0x15402080e1109e 0x48c2b880b70c9a) (w 0x6c27841f584ae 0xb5400e830083f7 0x15ac2ae85af08ee 0xb4c56880f303f6)) (q (w 0x1e2c3c488570e5e 0x193402a804103ea 0x15444278571016e 0x7617b80e10246) (w 0x1024338810f07c1 0x2ffc62a8281067e 0x2f9205bc12302ea 0x2e3432981f58056))))) (q (q (q (q (w 0xcfc05886730a12 0xb4405b870d18aa 0x3842e284330e72 0xd1407540b78e7e) (w 0x93407a86530386 0x193402a88930a8e 0x48c36b8733016e 0x2de07b801d0e4e)) (q (w 0x10ac2e283a70215 0x2f942c3834501c2 0x7405b8113005a 0x286427440b78c72) (w 0x12cc33e845f044e 0x10cc19f83fb107a 0x1164314817518aa 0x1a6c19f85b281d7))) (q (q (w 0x1c540f4822308a6 0xbca085c7470e5e 0x19640e18345025a 0x1542a3824d174e) (w 0x1e2c37180eb0c9a 0x19f2075c1230e5e 0x1d1c34d8117067e 0x1d1c075810a83f7)) (q (w 0x2dc3cb863903f6 0x1ac4dc401d803a 0x6e44af822a80d7 0x75c0ba8171184a) (w 0x3ae00e8cc4816f 0x8141d388e517f1 0x171462a80f7144e 0x2a241408be501c2)))) (q (q (q (w 0x42e0ba8bff134e 0x143443180750209 0x5c619b82a1199e 0x6e65f28bf90329) (w 0x151c34a865302e2 0x1b5c393873f0e62 0x42c32689330e66 0x5c607b843301d6)) (q (w 0x19cc0fdc3490ca5 0x116425085470457 0x1ccc36b87270e7e 0xec421283a701ee) (w 0x42c32681710666 0x318a075c43301d6 0x333c187810b89ca 0x55c008847b074e))) (q (q (w 0x11720abc433088e 0xc2c24a84bd143e 0xe9c52984210dee 0x33140ab833307fa) (w 0x3ae00e80eb0866 0xe0c53084b71365 0x18e20abc17510e2 0x101c53040eb81d6)) (q (w 0x5c637786310386 0x6b419b81c3199d 0x151c0cb85710cb2 0x2ffc0ad864d0246) (w 0xa8421987911512 0x5c20d6c78b0dc6 0x3c10f81f1033e 0x1bbc37281d1083e))))))) (q (q (q (q (q (q (w 0x269c0ab830300ca 0x24cc5ff883d0966 0x6b40ba80670866 0x1142b5400f8e5e) (w 0x55e22e830b02b6 0x5a42b185a507e1 0xe341a882030886 0x2e405f81570502)) (q (w 0x11342b0808f05c6 0x19f41c28789055e 0x19642e2833705d6 0x48c2a385ef0ae2) (w 0x1934219879108b2 0x111c0d68be5001e 0x1d1c397878b0dc6 0x7407587690f2e))) (q (q (w 0x56c11c400f8c72 0x4454489e7074e 0xc5c15a83a0811f 0x1b8c3c488b118fa) (w 0x19f205cc7970446 0x2e4199833f05d6 0x16042bc88450c52 0x23c5f2869b0bb6)) (q (w 0x1da424f84470866 0x1d1c3cb8223003a 0x1cbc007871503d2 0x1a62007c63901d6) (w 0x23e20887f9067e 0x23c089868318c5 0x3234007811f003a 0x38404b84ea801f)))) (q (q (q (w 0x25e0968392803b 0x2c45c681f518ad 0x32205cc3490ce6 0x2cda007c00f18f2) (w 0x87c0ba8c2507ba 0x194c2a381510c9a 0x32639d86d70e66 0xe9c1d6801117c9)) (q (w 0x47e08f8c6281d7 0x5a610a81f7166d 0x19320b8c319056d 0x10ec255419f8366) (w 0x65c28b41ad8872 0xea20f8c1c703a3 0x2bb45e041f78a66 0x6fc53081b3001a))) (q (q (w 0x18e031800d82ea 0x6ca0dfc3fb1409 0x159a035c17500d6 0x18240b841b388ee) (w 0x204027853082e3 0x7ce18c81f28473 0x14c202ec05d0c99 0x2ffc32642578082)) (q (w 0xad61cc8cfe8527 0x14c215bc7bd0101 0x266a160c55b017a 0x24c2165c2e713ae) (w 0x4f2167c4390876 0xb560ba813d883e 0xade3cc86e7056d 0x1bd205ec0bd0221))))) (q (q (q (q (w 0xa4216dc1350a22 0xbfc28440998132 0x213c39586530096 0x15404042df81c2) (w 0x1cec651808085c7 0x2afa173c7330dae 0x154408888a30056 0x281408a42f181c2)) (q (w 0x17fa17ac1130716 0xf0c07a8013094e 0x1c343b388a7010e 0x1cac39f87310e72) (w 0x11642e9872f0dae 0xbfe0ec808685fb 0x1e5c3c483058c9a 0x2772183c0f715a2))) (q (q (w 0x1c481836113e6 0xc565e4839f0392 0x1104246889710a1 0x282c32688f1032e) (w 0xc3c0e48007063e 0xc5463183a709ca 0x154434683070152 0x82c3b441c981c2)) (q (w 0xabc07b86e30f1e 0x2f9423188bb0efe 0x3c0e48c63001e 0x17dc62a82fd14be) (w 0x72624f800f00e2 0x12c08e82d30915 0x17a417d8403099e 0x1b8c3c587970f1e)))) (q (q (q (w 0x22ec22c85d301ee 0x9208ec1e908c6 0x4743c7879100aa 0x317c6628c6301ee) (w 0x127c0e48025801e 0x7262b08be4823b 0xc24186830f0546 0x1446d82f905b2)) (q (w 0x3dc3e78242800b 0x1934002804500c2 0x3c0a0808700ce 0x2f2452f8c5f023a) (w 0x1384163400598be 0x3dc3c785e9085e 0x2745f283a7177e 0x22ec0e180a90182))) (q (q (w 0x118c418855b0c5a 0x3c0a0822303d2 0x166318c5f000a 0x6e206ac0d5010d) (w 0x1cc439f86d70e66 0x326c0f98cbe823b 0x145436f81948373 0x15841d688c7058a)) (q (w 0x118c45d8be50efe 0xecc18c847c832b 0x61c3908a4f0806 0xbfc38e87110e32) (w 0x32b40dc864d032a 0x116430485d3000a 0xb3c2964187801e 0x6c64d8cbf0a06)))))) (q (q (q (q (q (w 0x88c417855b026a 0x140c381e90282 0x118c29a84590c12 0x56c10f85908283) (w 0x29f41b78cff0426 0x504631418783b2 0x140c3c5852c8283 0x156c09a801b01ee)) (q (w 0x7ce0f48223105e 0x1e9c37685370e39 0x6e432642138ee2 0x3c656819505fe) (w 0x943904195800a 0xc4c04c4025800a 0xa3424d849d16de 0x10bc09a844b1346))) (q (q (w 0x84c0d183b308c2 0x941678515149e 0x32b42018c5f0282 0x174c0ca8053198a) (w 0x118c31684590c12 0x3c00280710bee 0x14e08e872e804b 0x14c07b807f0f2d)) (q (w 0x2f943bf87dd055e 0x118c45d80e702de 0x297c012800f000a 0x14d462f8cad03e6) (w 0x742002cc6308c6 0x963dc87a70dda 0x7a41118a8f0311 0x1eec3d386ed0e3a)))) (q (q (q (w 0x1932029c4630a6a 0x30bc072407f83aa 0x1894604823f090e 0x118c45d85330c0a) (w 0x9046044099885e 0x118c45d85330c4a 0x1f0c0a0c42f023b 0x1ed437d87bf0e7e)) (q (w 0x2bc298416f801e 0x11e29681cd008e 0x3152057c0b11739 0x6563d880b1867e) (w 0x6520dcc3490c8d 0x19a20cac005044e 0x736348869f008e 0x12541fd80a50729))) (q (q (w 0x5ac5328245014b 0x127c05781cd14a6 0x118c29a80e10aa2 0x29dc0d5825b0386) (w 0x65c61640b18162 0x1a4434f81cd885e 0x7320e8c6a50d46 0x198c330864b0cba)) (q (w 0x7140e883fb0dfa 0x65412d80b10c9a 0x17dc24f816f000a 0x2c662f800f00e2) (w 0xd24329854716dd 0x1b5c39986710446 0x1cbc05c8164832b 0x54432985550ac6))))) (q (q (q (q (w 0x21bc00f8195027e 0x1cec39c87670346 0x1439986d70e6e 0x3842e280b102de) (w 0x2e600784630c5a 0x6e2023c70b008d 0x74a09fc6a702a2 0x151c0b24195891a)) (q (w 0x256400f86470ac6 0x10bc0d183490aaa 0x1a8c35286910d3e 0x88c231862d0d4e) (w 0x12ba0b2c2270f62 0xc3c66b8cbf08c2 0x97c3d881650af6 0x59622c8609044e))) (q (q (w 0x1554225801f16bd 0x11842ac81a3085e 0x1a8c35286910d3e 0x25c023401f8d4e) (w 0x11e37a87ad0d12 0x142a0d1c0970cc1 0xe9c2668425032a 0x68c230829f181e)) (q (w 0x7c1fd804702a2 0x18a4304858d015e 0x14d4070855108b2 0x59412d84630c5a) (w 0xe9c14f8cbe803f 0xfec095842719ae 0x2e40b2801f027e 0x3c058816f000a)))) (q (q (q (w 0x9fc5274005991a 0x1431c401f8632 0x11e060855a800b 0x2be19281cb0a3d) (w 0x12033c0670c99 0x46c11540b1823e 0xd2433e40b9822e 0x45c05c80f707e6)) (q (w 0x12ba002c0050162 0xe9c187829f04ca 0x44c1fd87e50852 0x1464640b188c2) (w 0x6041178038800b 0x4cc0828c548173 0x28cc1b1814d03f2 0x323c24a82ef0306))) (q (q (w 0x11bc4c980b90eb2 0x186a05cc005154a 0x14ec4918c670326 0x2e4237819108e6) (w 0x2ea205cc0050866 0x76c1bf81d7139e 0x45e23789a51246 0xc9c0c883bf045d)) (q (w 0x2e408bc46f022e 0xe205cc0050866 0x2b432b411f89aa 0x12bc0e584d90cb2) (w 0xa0409fc4590c12 0x14920a6c45f131a 0x139409f82df0712 0x13ec26a814c82cb)))))))) (q (q (q (q (q (q (q (w 0x5d40c5414d800a 0x2bc65d416f9462 0x5945f2814d043e 0x195a057ccbf08be) (w 0x213c26c86590a92 0xa04070825b02a2 0xb7a0a6c21f131a 0x2f94272815118ba)) (q (w 0x13dc10f84d5029a 0x2ee465f80af09fe 0x2be00280b90be6 0xe9c05c85f30215) (w 0x10412640af815e 0x10cc41e40418ae2 0x32fc18c8c9a8217 0x14dc38b414d8172))) (q (q (w 0x5360a68c6282cb 0x10cc551818b166d 0x1620c1ca3102ea 0xadc3d0419182ea) (w 0x166408385928327 0x11402d839f0152 0x62c22e82b5043e 0x41e0ba8433166e)) (q (w 0xf8c06f819704b9 0x1e4c176817f038e 0x1cbc371878b0cfa 0x37e01b805518f2) (w 0xee41da80cb0bb1 0x1b7c33c82ed038e 0x37c3b4876d0eea 0x156465f4037806e)))) (q (q (q (w 0x326c5d085bb0b2a 0x87c26a898d0502 0xdc22f84ff09ee 0x28c4083864d18c6) (w 0x145c30287ca806f 0x15436f86790156 0x12b421c80411946 0xb7465f81c705da)) (q (w 0x205c45b8ad10302 0x18ac2ee85d70ae2 0x193463183cd074e 0x80c22380370322) (w 0xe245d08c9a806f 0x1544568884f09ca 0x1060c98be501c2 0x10432681910305))) (q (q (w 0x7404d4037806e 0x7639986d70e5e 0x3dc371878b0a6d 0xdc00e804194be) (w 0x2e400280af029a 0x5943b5401d9936 0x7439886e70f32 0x2e4057814d006e)) (q (w 0x1fa4395401d800a 0x14602880bc806f 0x129c0cc828d0601 0x229c1e185ff0aca) (w 0x174c42780e50bee 0x384168807101ea 0x1cac3b3873908b2 0x3dc055c6d70e6e))))) (q (q (q (q (w 0x8b45cc40af893e 0x7405786388173 0x137c04c8790817b 0x1e2c371872f093e) (w 0x1403885f70f1e 0x2f631c80bd003a 0x13ac20a828d0835 0xdc39c84e5015a)) (q (w 0x1ccc36b87370e56 0xaa4404898c806f 0x3dc01b40cb855a 0x122a01bc0bd003a) (w 0x140ec878b0196 0x2f941d5814e8197 0x1e4421789a30196 0x18b42fb82e30c9a))) (q (q (w 0xe9c1b5884f0b8a 0x38423180710ba6 0x1e4c22c84e509d6 0x1b8c3c588c70ed2) (w 0x2f400e80370f1e 0x26a01bcc630c72 0x1cbc395873b003e 0x11642e987330dae)) (q (w 0x1da200fc0e1109e 0x7c07b80418082 0x127c055872e803f 0x26c05780408137) (w 0x18e401b801d003e 0xad422e401f98c6 0x1061188c36806f 0x1cac14880bf04ad)))) (q (q (q (w 0x26e3b681230ae2 0x25f2055c433022d 0x2be4a5889b069e 0x83c07981350381) (w 0x2fe07b8000817b 0x15da05ec1e90179 0x32e2238011077e 0x24641280910b45)) (q (w 0x3fa06fc0ed0ce5 0xedc13a40938126 0x1504147844881db 0x57c10781a503d6) (w 0x1c3439b86d70e66 0x3fe23185350e72 0x1cdc39785cd0e55 0x522086c10d022f))) (q (q (w 0x17dc36381b502be 0x5360cb86ad00e2 0x9b20a7c8eb0801 0x2f9467b83ab019e) (w 0x132c266834f06a6 0x227c1d389a3098e 0x1b2c0f48515149e 0x1ab435a86bb0d8e)) (q (w 0x384422884f0d86 0x1c42fb84631176 0x5260a48b1082cb 0x1b1c266889f098d) (w 0x22ec59080111136 0x2a4163417f88c6 0x160c44f81e9173a 0x118c45d862d0246)))))) (q (q (q (q (q (w 0x2e5c55f88268323 0x37c39f41938c9a 0x5cc32640df964a 0x5de0bb864c82e7) (w 0x19320bac1750c99 0x16c326406580ca 0x6560e7864c80b7 0x15b20ccc19d0c99)) (q (w 0x18c4326419d8356 0x6d60d58aa08347 0x19320dcca770c99 0x2cd432641cb95f6) (w 0x73e5b0864c839b 0x19320e8c2450c99 0x2ddc32641d3970e 0x75e438864c83ab))) (q (q (w 0x19320edcafd0c99 0x20f432641f38c1a 0x84e2b9864c83f3 0x1932113c1ab1751) (w 0x6ac413422d9656 0x8c6191864c845f 0x1932120c6ef0c99 0x27d43264245962a)) (q (w 0x95e197864c849b 0x193212eca690c99 0x2bcc326416b82d6 0x9b62e3864c84cb) (w 0x1f1213ac80b0c99 0x954326427f8356 0xa360d5885884ab 0x1932147c6a90c99)))) (q (q (q (w 0x554326416d82da 0xa8e259864c82ab 0x19320b3c1ab02cd 0xddc32641e383c6) (w 0xabe0d585848553 0x1932042c1ab0109 0x17c326418b8316 0x42e085864c80bf)) (q (w 0x1932083c1070c99 0x104326406b80d6 0x60e0c1864c8083 0x19320b7c16f0c99) (w 0x36c3264187830e 0xad65ba864c81b7 0x193215bc2d50c99 0x76432640b7816e))) (q (q (w 0x18e031864c83b3 0x64a006c00d0c99 0xb45f241938356 0xb161aa83fe8357) (w 0x47e23a811f09f5 0x1a3a163c0bb09e1 0xa7c3d583a704fa 0x1f9419d427d8d96)) (q (w 0x97c0b842cf8226 0x4dc06184f085ab 0x57c295820f03ce 0x604404803885bf) (w 0xfd439b42e39642 0x1bb460b42ed8dae 0x71c17681e905be 0x22ec09185830ae2))))) (q (q (q (q (w 0x10dc26342df88c6 0x30c25342ed887a 0x6ca0f3cbe503ce 0x5409b819b0116) (w 0x14ac54c8209041a 0x29a00ac15f10ee 0x71c00a87370dda 0x52053c2610117)) (q (w 0xc742b44015838e 0x1eac1a488e88337 0x48c2c18047173a 0x5c09a8530808f) (w 0x19aa0d9c9f901b2 0x6cc104c68f1842 0x160c40b80470442 0x22ec0f482ed0246))) (q (q (w 0x1c0441b404788c6 0xb3c1ec817b022a 0x7a417680a6859f 0xa1c22f8a72814f) (w 0xe7c140834f089e 0x160c10780a90746 0xbbe231862d0246 0x118c45d82ed0581)) (q (w 0xf3417742c183d2 0x195217ccbe505df 0x66e1e2802b0336 0x54217dc12d0681) (w 0xe2c32986730442 0xd04329415186be 0x44c35a86950236 0x44c12482f48237)))) (q (q (q (w 0x46e08d87268493 0xa720f3c2ef03cd 0xbbe36786c1075a 0x62214ec29d0d81) (w 0x48c2c18a99026a 0x7a423188bb05da 0x2ec0e081468313 0x48c22985830186)) (q (w 0x93c0d5814783d2 0x70635a86ad0406 0x93e061815d041d 0x13fa106c60f0419) (w 0x12aa08fc1bd023e 0x1c4c21242f5838e 0x1c9c00f86b485fb 0x287411a837e85ff))) (q (q (w 0x1a5a180c1bd18ce 0x92415443078492 0xe9c23081908553 0xbbc14e86cb17ca) (w 0x1b3c36386b50f06 0x1b220c8c203000a 0x5960c886c102ca 0x7a417684df0281)) (q (w 0x1fbc14ec4631176 0xf9c37142ef8d1a 0x1a341778139052e 0x1c42fb84631176) (w 0x5fc1d3818c852f 0x1afc356883b17ca 0x64414b86c10d96 0x22ec62f81e905da))))))) (q (q (q (q (q (q (w 0x7c646417f88c6 0x215a0b2c17f02ca 0x69c261842f190a 0x22ec0b281ab100e) (w 0x14c3df416588c6 0x5fe3118c0880a7 0x2f941e288090701 0x5943648005008e)) (q (w 0x1a141c586a2808f 0x1dca0c6c1890442 0x2f920c8c6c90a6e 0x14dc3b842978366) (w 0xbb409d842f0d8e 0x4ee23188bb03d2 0x13345f28b210285 0x31520a1c4c71852))) (q (q (w 0x1cec393800502a2 0x8620a8c1650d6a 0x17dc0a8872b0b9e 0x1ce439b873300e2) (w 0x50c00241518e5e 0x1adc3a3875103c2 0x86623188bb0e9e 0x7a410c83d1008d)) (q (w 0x6fa023c16502a2 0x219c34781bf825a 0xa72177c203000a 0x10bc17781430dc6) (w 0x22ec10c818d008e 0x5440f4816508c6 0x50e1e28352808f 0x50c3ab828512b1)))) (q (q (q (w 0x1334247834f06d2 0x25429e86ab0996 0x1d4c3a1875103c2 0x18b410186db0e9e) (w 0x118c45d81e905da 0x6363788190812b 0x14367878304f9 0x9a429b41918406)) (q (w 0x18b45f285b91076 0x118c45d81e905da 0x80c0c880528433 0x14c0a1821880a7) (w 0x132c263834f099a 0x7a4176818d0276 0x11c04a84631176 0x37a023c16502a2))) (q (q (w 0xb4089811b00d2 0xb3c00240538356 0x6ac02981e91076 0x69204ac4631176) (w 0x1cac1448c29040e 0x1cdc39c872f021a 0x6ac002883a81bf 0xb3c0f484631176)) (q (w 0x118c45d809501be 0x11e02381ab02ca 0x11240a281eb0451 0x11840d88511019e) (w 0x1ce4393873b02be 0x1ccc39b8767042e 0x48c2b882030dae 0x11c23188bb0c5a))))) (q (q (q (q (w 0x1ea42528b10812b 0x1d4c3a881e103da 0xbe2067c2030e9e 0x1a1c16f815f043e) (w 0x160c3e087b90116 0x33c45d81e905da 0x1c42fb8047012a 0x48c2b884630c5a)) (q (w 0x2a3c4b987c309be 0x33c22c858d0f82 0x1c42fb8047012a 0x48c2b884630c5a) (w 0x1ea412f8a988117 0x144c00040df82be 0x1eec288855d02ba 0x22c0cb82db01be))) (q (q (w 0x2540f482ed019e 0x18b409185830ae2 0x1c42fb84631176 0x33c393408b808e) (w 0x118c31681230ae2 0x25602380710bee 0x30c05d84490a21 0x1cdc39d80ff02be)) (q (w 0x48c2b882030e66 0x52067c095008e 0x1f043dc80a70446 0x22ec09185830ae2) (w 0x33c04a804708c6 0x63a00ac08b0356 0x33c00a80df0fa2 0x15c4101808b0356)))) (q (q (q (w 0x25402381230b06 0x11e00786b6802b 0x3f414d408b802a 0x25600880cb074e) (w 0x3044fc80170179 0x2f9435b80a781b2 0x111c4e38095017b 0x160c40b84590ba6)) (q (w 0x2b400040958246 0xb4400040ad8562 0x2067c447052a 0x33c0d780d9858a) (w 0xb2c056849b0b3e 0x1f6c2228a4f06d6 0x1b6c3a480950e86 0x18242e981e90e96))) (q (q (w 0x1d4c070884f08b2 0x111c1fc80bc812b 0x2b60918583102e 0x205c35b819b0d2d) (w 0x1d0c070884f0246 0x2f43a98095015a 0x5422384330116 0x48c2c188170e4e)) (q (w 0x30406c408b8ea2 0x11c0d581e90d6e 0x11e00a87270116 0x22e00a800f0d69) (w 0x108c06584d30ce5 0x5421986b505fe 0x264c3988123102e 0x25604580150866)))))) (q (q (q (q (q (w 0x30417b81dd0001 0x5422386b505fe 0x2545f287310dae 0x1ad43eb8694812b) (w 0xf14213872b0e76 0x10cc4c983f904de 0x22e04a808b002a 0x111c17b80190001)) (q (w 0x7ac27840198dae 0x14bc11582210bb6 0x27e400c872b00a2 0x160c40b80150182) (w 0x2f9439986d70246 0x25400cc08b0d6a 0x3c3c14051808e 0x22e22381890406))) (q (q (w 0x1a2407e89150c89 0x108c06583a714de 0x1b2a008c9930022 0x1ab435d86c105aa) (w 0x174c1018011003a 0x624110822308b2 0x1440458433088e 0x54a008c015008e)) (q (w 0xbdc35f8a93137a 0x118c45d81e905da 0x7dc222401d97ca 0x47c16e801d0d76) (w 0x1ab436086cb0cd6 0x174c0088be5014e 0x48c2c1881708b2 0x118c45d81e905da)))) (q (q (q (w 0x111c0c48221043e 0x5402380510116 0x29c1ec866a8023 0xfe406b8be507fa) (w 0x4fc35340ad888e 0xa1c1a7839b0502 0x4ac18784cd08be 0x13ec27f84270692)) (q (w 0xf143d88713084a 0x2f60f484331326 0xd2427f84510c91 0x1b2c33586bb07b2) (w 0x2b405e8be5014e 0x160c40b84590c12 0x442fe82210246 0x1440c4821f0116))) (q (q (w 0x4600a8447008e 0x2b0c14580bb01f5 0xfac21383a7071e 0x1cbc168835507d2) (w 0x1ce426180530e56 0x213c0d581130dae 0x14607085cb0b8a 0x3c3c186ad028d)) (q (w 0x6ac00a84470406 0x6aa029c01100a2 0x22ac1ac40ad843a 0x2b414c82810616) (w 0x30406180bb0d82 0x15fc1aa82c50272 0x3f402989c7040a 0x201c414823d0672))))) (q (q (q (q (w 0x11c00a84330406 0x3842e585c50356 0x4402881e905da 0x1b3a023c4631176) (w 0xaa4056c00f0382 0x4400a8447008e 0x1f341658282808f 0x3dc05d836d0d82)) (q (w 0xb142fa82d108d6 0x84442b83551526 0x10cc40380530ff2 0x116430481ab002a) (w 0x1c42fb80e1109e 0x4402881e905da 0x11e02384631176 0x111c02382cf0159))) (q (q (w 0x12008c011002a 0x11e26186b50236 0x14639380bf0d6d 0x72007c00f0091) (w 0x3dc360866b0846 0x25422384330002 0x25cc1018015001e 0x11642c68559043e)) (q (w 0x1aea00ec0510022 0x7c35686c102e2 0x116422381c7003a 0x4400784df00a2) (w 0x2544018203002a 0x7400c8050803b 0x12609b82da8033 0x16344b982390411)))) (q (q (q (w 0x22ec0f482ed08b2 0x3c00c880308c6 0x12400e8203002a 0x44091857100a2) (w 0x1d1c289806c801f 0x1c9c0f4824f0db6 0x6ac00881230b06 0x1241234015801e)) (q (w 0x440918571002a 0xbb4163818e8033 0x7a412784631176 0x640d581230b06) (w 0x48c2b880150092 0x3e31c800f0022 0x1b2a008c36d08c9 0x94c5664015800a))) (q (q (w 0x1435b4019808a 0x150c1d680c6803b 0x20c40e1852d013a 0x160c417801b000a) (w 0x3c0f484530246 0x6c41d81aa8037 0x1b1c21784cb011a 0x1b0c35686c90d82)) (q (w 0x22ec101878308a6 0x7400286cf08c6 0x9da028cc5f03d2 0x1440928a0d0776) (w 0x317c007801d0116 0x1b3c10187830d82 0x70c1c34051800a 0x20bc418805382b6))))))))) (q (q (q (q (q (q (q (q (w 0x1bec04c87be80db 0x42424f806d0f86 0x17dc0918583003a 0x118c45d82ed00e2) (w 0x22c0078c5f03d2 0xcfc347406d98be 0x1b3c036802d054a 0x18e4028800f000a)) (q (w 0x2741dd801a80a3 0x1ab43678b9d0112 0x1ad409185830d86 0x80c3c1825b0386) (w 0x18e400e8005001e 0x10cc2a5814c8037 0x18e436481230b06 0x6c0d58c7d08be))) (q (q (w 0x80c3c1801d0d82 0x116431486b50d9e 0x1bf200dc00500a2 0x1924347806d87f6) (w 0x222045ca450113 0x44c34186bb009a 0x16342b8801b0116 0x1b240cb84590246)) (q (w 0x3c00286b50d9e 0xde200dc051003a 0x10d40c2811f0302 0x9fc113828d092a) (w 0x1f8200ec46f08ae 0x78436d82ed09be 0x6c23188bb03d2 0x129c30e8c08809b)))) (q (q (q (w 0x2a645ce8163011a 0x1b6c091858309be 0x118c45d81e90996 0x13462f40518036) (w 0x2a6409a82c0809b 0xa5a044c1230b06 0x7c29b8009079a 0x160c40b86f10d0e)) (q (w 0x22ec0f482ed0246 0x306c044822108c6 0x6c26f8c5f0212 0xbb40a0408b801e) (w 0x25623188bb03d2 0x7c1e682f70011 0x205c34280a717ca 0x22411081230b06))) (q (q (w 0x137c62f81091836 0x226026800f0036 0x4d431085df0565 0x22421780951812) (w 0x18b426f849f0116 0x6c00784631176 0x1360268c5f03d2 0x42454c805304b5)) (q (w 0x14e00781230b06 0x2fba026c04d0c71 0x56c26b8a99043e 0x10cc122845706fe) (w 0x18e4044c46f0212 0x317c0918583009a 0x522026c01b001e 0x1d3c0f0819702be))))) (q (q (q (q (w 0x1c42fb86db0ea2 0x256289878e8117 0x4d40af815d0aba 0xbb409185831532) (w 0x13423188bb03d2 0x79c29640a798be 0x37c10786f10d0e 0x48c2c1857102be)) (q (w 0x118c45d81e905da 0x252056c221043e 0x15744128507002e 0x1ee4376819704be) (w 0xbb404580a7015a 0x22ec091857103d2 0x13400d8c5f08c6 0x10cc00e40958c72))) (q (q (w 0x3c101804d012a 0x8341ef404d8036 0x2563988673016a 0x15342c08c030cf9) (w 0x6045f280950112 0x8d41ba8a33092a 0x2fbc1d382bb043e 0xa041bf84d712ca)) (q (w 0x7422a825d02b6 0x424101843308ae 0x226007801b08de 0x317c3a781e100a1) (w 0x1a8a028cc5f00a6 0x223c0af866100da 0x3c54c80510116 0x160c22c858d009a)))) (q (q (q (w 0x1f82028cc5f0246 0x22ec17686db03c2 0xf14445405388c6 0x160c40b81b28117) (w 0x22ec0f482ed0246 0x22c5f2820108c6 0x87c026800f0212 0x18e400d8c5f00a2)) (q (w 0x5ec18081b680a3 0x134028846f16ae 0x6c00781090406 0x802028c4c3009b) (w 0x160c00781090bb6 0x1340d5801b0246 0x14a045c05103d2 0x1440f4808b04c2))) (q (q (w 0x146026801b09be 0x13402882cf0035 0x5dc48940518c72 0x7422a8683067a) (w 0x80c219808908ae 0x11bc026802d0226 0x18e4007801b00a2 0x6e0748498801f)) (q (w 0x761a2807305e5 0x1b02026c33f0e09 0x3c35986cf00fe 0x1743594051800a) (w 0x14e002800f0866 0x137c08e407f80a2 0x3c38c86d30e1a 0x226007877b00fe)))))) (q (q (q (q (q (w 0x4cc1ac819503a9 0x62c59b408b820a 0xba414081a502b6 0x4cc1028104812b) (w 0x120c04a80fd18aa 0x2240908b2105c6 0x76c59b409580fe 0x131433984cd0466)) (q (w 0x2545f283550232 0x409087310ece 0x1fc23188bb0112 0x9e4102808a812b) (w 0x25605f80948117 0xb8c241803d0115 0xf602080231642 0x17dc23188bb1241))) (q (q (w 0x1eaa045c35500e2 0x27ec07e84f9043e 0x133404582cd0a46 0xf45f28355098a) (w 0x1b2456a889f0d1e 0x22ec04a86c70d6a 0x484020802308c6 0xf6044807f0002)) (q (w 0x18e2044c15502d5 0x3c529403d807a 0x29e06486b4812b 0x3f405380f70f55) (w 0x28c459b821f02de 0x5d403f800100b2 0xf601e809518b6 0x1dc03c83d301e1)))) (q (q (q (w 0x78c1ac82330146 0x6644d98bc1069a 0x67c0eb859b187e 0x5d42198a890082) (w 0xe4413980ca80ef 0xb34045885680f3 0x69c07e842f0a46 0x6ac017802d158a)) (q (w 0x130c403863900ff 0x22e007803d04e2 0x44c56280630479 0x18e0078271005a) (w 0x1c1201ec03d0116 0xe2c347408b8162 0x36c07e87ab100a 0x260c225815b0502))) (q (q (w 0x118c230842f0c5a 0x1adc36486c70d96 0x28e01e80050d9e 0x5ec16c80290111) (w 0x9cc4ed82aa8053 0x95c18583090052 0x19c01e812106ce 0x254c5db40298082)) (q (w 0xa4434a812b07f6 0x22635a837106ce 0xf14590836705f9 0x107c26681da814f) (w 0x73c217821f098a 0x22ec36486c70f56 0x2f941aa846301ee 0xf40008089014e))))) (q (q (q (q (w 0x28c01480fd008a 0x1f545354001812a 0x600086388053 0x226365808b0d6d) (w 0x22419a80fd0449 0x1b3c36384590c12 0x408982a9000a 0xf3c0884001807a)) (q (w 0x28e02980008117 0x13d40f281310855 0x19418182b70466 0x1dc14981f901fa) (w 0x8404a80670866 0x6000803d0146 0xb34242848d07d9 0x8619988530616))) (q (q (w 0x7fc11f84e30c0d 0x112c0e1848d04ce 0xaf41408c1f0972 0x6e40d082311166) (w 0x163419986b70d9e 0x118c31686b5110a 0x1c42fb802100ca 0x14436486c7085e)) (q (w 0x860028001012a 0x1a5415f82051459 0xe9c39884e5061e 0x8417b8009145e) (w 0x273c1b1403d8002 0x10c06d81fd03e6 0x19c29180291572 0x2e42af40298002)))) (q (q (q (w 0xc24128825705ae 0xefc19482e90036 0x19c000802906e6 0x22c27286c08037) (w 0x6f45f2830f0aea 0xf41d38373057e 0x4004801b008a 0x254010804105ee)) (q (w 0x1d3427a813c8053 0x6a4194803d8972 0x6c0328029092a 0x2404a804100ce) (w 0xa617b80210002 0x24fc39184950079 0xccc05382bf0036 0xbdc0048a2f0052))) (q (q (w 0x84020800100ce 0x1e1a00dc639012a 0x72c23687130e0e 0x412082a302da) (w 0x5d44d38a8918b6 0xa4c18180050d9e 0x162c10f801b012a 0x10cc033859b056e)) (q (w 0x1400d809502ea 0x73425b81a28043 0x2a244d380210053 0x5d4000843303f2) (w 0x2a92010c0950036 0x4010803d8866 0x6e04a801b02ea 0x8601780870d81))))))) (q (q (q (q (q (q (w 0x10a442383d71601 0x1adc199801d1086 0x6c089800100a2 0x2c04214402f800a) (w 0xa42cd830300c6 0x10cc14981f9134e 0x4002802f02ea 0x6c138802d0226)) (q (w 0x1fc4034029801e 0x9c401480470552 0xf2017c00f0036 0x4014802f02ea) (w 0x18e4007801b04e2 0x84058833a8003 0x1b2c36786b70d8e 0x1400786b28037))) (q (q (w 0x3bc1b2817c8053 0x203c094849d0062 0x1fec0768033019a 0x15ec02286c101ce) (w 0x14cc0ad8825091e 0x15c417a830f0d1e 0x87c40285070c12 0x116409184610a42)) (q (w 0x1b1c0e383d5032e 0x1ab436186c90d6e 0x1436586cf0d6a 0x6a017c0290002) (w 0xa401784590c12 0x7d4324401b800a 0x2014335889905d6 0x1435b86cf067e)))) (q (q (q (w 0x4199868f08b2 0x12342204029800a 0xc3c4a282cd0912 0x35446d8be50ac2) (w 0x1b0404380710bee 0x1acc367801b0052 0x43648197001e 0xaba017c0050d6a)) (q (w 0x21c017804500c2 0x48c2b880290d82 0x400786b30d9e 0x82017c01b000a) (w 0x6c00286cf0d06 0x3c01782710226 0x52c17287ca8037 0x10c426384e305ea))) (q (q (w 0x14cc11f85e10c0a 0x18242b888bb0a2e 0xf5422c812308c6 0x15c428b4021838e) (w 0x1b2c017c1c70246 0x65c36186ad088e 0xb3454340318d92 0x65c150885f02ae)) (q (w 0xbdc0a986be807b 0x2f9431c86c3088e 0x15c42fb830f007a 0x1b24091807109e6) (w 0x6c07580010d6a 0x1b0201ec0050d9e 0x4018803d0052 0x1adc35a800f0036))))) (q (q (q (q (w 0xc2a24029800a 0x6fc41b4003818a 0xc60898069022a 0x117c041830f0295) (w 0x120422b8ce7006a 0x52c23384a2806b 0x15c18783650a7e 0xb34170830900fa)) (q (w 0xd421680e51622 0xbdc19c8ac500de 0x17dc08986c30d9e 0x1140ad81c700e2) (w 0x65c3658511002e 0xc409185710d6e 0x6c36581c7045e 0x48c2b886b70d6a))) (q (q (w 0x1acc01480010d92 0x55a00bc005001e 0xc62198a270502 0x17140d586bf0c72) (w 0x1b24091857101c2 0x1b040758ac5066e 0x435a86cf0036 0x1a0c00b80050052)) (q (w 0x5e0148113002e 0xba00dc197005d 0x43c0ee4029888e 0x3241af8c54806b) (w 0x316c00b80950d6a 0x14040f7817e807b 0x20429380f5009e 0x1ad43b3872f00e2)))) (q (q (q (w 0x3c36b87330e76 0x106000801709be 0x116430481ad07c9 0x32fc00081c70486) (w 0x48c2b8804901e6 0x10e62d80410002 0x149c2998c3102c1 0x71c0cb850700e2)) (q (w 0x1b2c363889f0d92 0x10402186ad0d86 0x400b84df18b6 0x1cba023c6390087) (w 0x11403c8be5006a 0x1ccc39d87310102 0x15c4024844705ee 0xd600b80010246))) (q (q (w 0x6b407b8aff005d 0x111c000800f038e 0xd465e84590c12 0x409185710092) (w 0xd60238c8d0c72 0x1adc365801b0d91 0xd435a86ad0d86 0x40078047088e)) (q (w 0x940a08bbe8037 0x149c2b8877f0092 0x29c02080710246 0x6c00b84df001e) (w 0x960008c5b038e 0x6c01280bf0079 0xa200dc639193a 0x3c02186c30d5a)))))) (q (q (q (q (q (w 0x1b240cb86cb0d6e 0x1b3400d86b50002 0x56c59b401b8036 0x92411d801a804b) (w 0xa600d80170676 0x25419c8233046d 0x1b240cb850702b6 0x71c00b801b0d6a)) (q (w 0xa400086b70d96 0x10640188856806b 0x115c22f814b061e 0x17142b8815b006a) (w 0x10cc07081230a0e 0x1b2c0e3801b0356 0x436481970d6e 0x18e401486c10d6a))) (q (q (w 0xd612488108063 0x6c01486b70062 0x28b415f401b802e 0x113427283eb061e) (w 0x5c00d8009074e 0xc6631802985ee 0x125c4d280f90a15 0x10cc552896106c6)) (q (w 0x244e78a2f06ea 0x25401ec46f05ee 0xc600b801b0062 0xf401880290d81) (w 0xa600d8095002e 0x2ae417480750339 0x1a0c053893f02f6 0xa419982f70012)))) (q (q (q (w 0x5c04a80230036 0x5c04a803d0002 0x2d244a640098036 0x7fc282848d059a) (w 0x69c40381970c72 0x8e5628337005a 0x2fbc1ba898b06fd 0x11bc4d283db18ce)) (q (w 0x8cc19b8c450046 0xce411e8ac50986 0x5c00d8001012a 0xc1a000c0090226) (w 0x5c0048001006a 0x260ad85068003 0x1aca00bc00f0d25 0x4007870f003e))) (q (q (w 0x8e0e383f68037 0x53c02e830517c9 0x165a014c0010d9e 0x227c4d180af055a) (w 0x1b2436186ad0d8e 0x8b2018c36b074e 0x73401ac39f14f6 0x70c0188175006e)) (q (w 0xfdc2fb8527074e 0xc64038851509d6 0xa436580010d76 0x7c36081d90866) (w 0xc600d800118b6 0x2e6c119802509cd 0x28c40c1866b0d8e 0x2f9428a83a7075e))))) (q (q (q (q (w 0x1b2436586bb0062 0x316c00f86c10052 0x6e00d84330002 0x5d40ec80370069) (w 0xc64011801a8053 0x7c35d86cb0d82 0x1d5200dc00118b6 0x1b3400d8001003e)) (q (w 0xd2430b401b8036 0x6c0c38be50376 0x192404a84690ffe 0x1aec367846117b6) (w 0x1ad436388850c12 0x1435b86cb0002 0xec015868e8047 0x2f6c32480230152))) (q (q (w 0x38423086090b8a 0x1adc35d86cb110a 0x6c36386cf0d6a 0xf42011c0050002) (w 0xae40ad895309ce 0x33fc1ad835d0502 0xf1448e836f0746 0x4011809503b2)) (q (w 0x77c4a9402b8036 0x34c40483610b52 0xf1400080950056 0xae3ee801b0046) (w 0x1b7c3b681410ee5 0x48410f80248063 0x1b243d58b9b09ce 0x7ec5db40258002)))) (q (q (q (w 0x1ad4395811710ba 0x171423485b717ca 0x315201ac00101c2 0xee00d803785f6) (w 0xec35f82fb1761 0x317201dc0230036 0x137c000803110ba 0xec01284690b6e)) (q (w 0x2f9400d8095006a 0x32743ee80230056 0x201430b829e8047 0x8c31c40258d9e) (w 0x417386b48047 0xb2455f82428057 0x20141a486488063 0x1b2c23083d50a32))) (q (q (w 0x1b3c36386b70d76 0x8c00d8001000a 0xac0008030806b 0xbec65240318046) (w 0x316c015801b0062 0x59a011c023006a 0x14c01140318a3a 0xa402d818a806b)) (q (w 0x2ca40c18b37020e 0x5d400080590866 0x2cda014c02318b6 0x70c1ee825b043e) (w 0x5d4000806b056a 0xa4011809518b6 0x1b32014c035012a 0x111c01781970042)))))))) (q (q (q (q (q (w 0x1ad435b86c30d5a 0x8c002800f0d9e 0xb2401840218052 0x1b2a018c73b0002) (w 0x212010c0050042 0x1d0c567869705f6 0x6c36d874b0d6e 0xd600080290042)) (q (w 0x65c11f8c170c71 0xac02481ad005e 0x111c0078035038e 0x219445b84df0046) (w 0x8423188bb08d2 0xbec35340238052 0xa401080230062 0x9d4136401b8036))) (q (q (w 0x9c40668033004e 0x39c2a78113001e 0xce411e8ac511d6 0x6c00782710d82) (w 0x8600280010d6e 0x9445b83490111 0x6c36781ab08d2 0x8400286c70d6e)) (q (w 0x44c00c800c8043 0x16dc00782710d76 0x4002802d08d2 0x11a443281f10036) (w 0x3c360823d100e 0x1b0c35686b50036 0x8422380050d6e 0x6c04b8836801b)))) (q (q (q (w 0x42a006c00d0692 0x52c432845f0326 0x1ecc324831d08d2 0x435d8021001a) (w 0x14007801b04e2 0x2034268400d802a 0x107c22f80a9115e 0x56c225821b042a)) (q (w 0x8cc40384e7085e 0x1ffc3fc82890672 0x40d581a708d2 0x3c00d8271001a) (w 0x3340b9821a802b 0x5600a86388033 0x2064125837d0c31 0x861a0883707b2))) (q (q (w 0x9c40068113002a 0xe200ac00f0036 0x8cc1a58b911222 0x1c1408a825907b2) (w 0x340898001158a 0x8e007801b04e2 0x40ba801916f1 0x8cc0118015005a)) (q (w 0x3c00d82710672 0x2bb459b4015801a 0x201c0cb876f02b6 0x8cc261823d0226) (w 0x5400782710672 0x844000846910ca 0x8c010800d0036 0x6c138800d0226))))) (q (q (q (w 0xa3c02f400d801e 0x2c1c0da807a802b 0x3340138007001a 0x5400786b30066) (w 0x1b0400786b3010e 0x14367800d067e 0x9340498264800f 0x1d7405b8c3f039a)) (q (w 0x1b3c000828f00e6 0x3400780050d66 0x27c05084dc8033 0x238410281030a16) (w 0x1b2435f88d9091a 0x6400086bb0d6a 0x34002833f0d82 0x1e00380710bee))) (q (q (w 0x116c28d83110021 0x1ab43678849089a 0x1b0443c80118d82 0x435d86c7012e) (w 0x1435b8007100a 0x1b0443c809c8033 0x70c23882050dfa 0x6e40286cf04b6)) (q (w 0x1400686b70032 0x443634007800e 0x1adc40280010d76 0x1409686c110f2) (w 0x8c0070252 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,207),(1,16321753078515690612342790),(2,2031647),(3,1116980679055384608),(4,91812442529834),(5,132506185343009),(6,240),(7,55),(8,1117019161962356768),(10,72844532793208556596502574),(11,1491100),(13,5030634338625808863442261650964510),(14,1085491215993020462),(15,1008919570590990367),(22,1761313),(27,136904298340383),(31,15906488491),(38,1085491215523250209),(53,8523323604192432619566),(54,132506251927697),(56,416),(57,132503030603822),(67,1035928528602734689),(69,86443804304489999017173006),(71,132504976212001),(72,91282163787988294017753102),(74,182),(76,7342529416892083051269772156559394),(77,62262889794928839565238286),(82,8892398120346896957597),(85,1121528813870235793),(89,5608458764584881414160),(91,596756922297770343022726357038),(112,428),(113,132506252378321),(128,1085481871217631337),(133,127558852468782),(138,10201727009),(145,432),(147,136905372663886),(172,1121528809977520273),(180,8117396155380094206109),(181,824257699667869742),(186,127005875298350),(189,136904298930380),(211,126458870415393),(213,704545),(228,963836847220981792),(232,74962293209700666021568558),(233,1085460978416599086),(236,118209782013998),(256,136905372303390),(261,19109741775214669350266416369177460767),(265,96768567074862),(286,15033663521),(289,32438814629902),(298,100615582703662),(301,35737886392352),(307,1441187618644951072),(309,1035945575864393792),(312,12214255649),(317,86445796845599330805432367),(339,24181431243594999051567118),(346,7600851283172352196654),(353,708148856186404542789261197343),(359,16711950369),(361,436892599731879950),(376,68010010381041950093729814),(381,136904298438801),(412,15033630753),(415,132506251927705),(439,8486470661086043586694),(447,9187564043223227007144),(451,96768567328814),(459,8892344041415361306654),(517,1008889885522255936),(518,86441406191725022686732313),(519,9187564045975429062872),(526,36573695829055371668422690),(537,227),(543,360331405596942367),(564,424),(577,136903627563161),(602,846820508001962237850074931258),(609,15032860705),(616,463919145969901590),(647,1117025214175510701),(653,66527433523256),(658,7600707109152417374230),(680,3514655),(692,6775032974612055878588697816588305),(696,3547439),(702,708163967759149717407607816223),(707,132500815093791),(718,752164366870962246),(731,3481935),(738,3514711),(759,3506223),(763,3416427),(796,114),(892,85771571175457),(944,5608458752491461664792),(996,12618036865563303231567),(1023,3481959),(1026,1116976274834137118),(1027,15033253921),(1035,3547423),(1051,10470228001),(1060,9150593915260349186078),(1063,3514703),(1082,1121528812863414441),(1090,3383355),(1093,1121528813467664568),(1100,292764765259038737),(1108,972895731307700371),(1193,1121520017039089872),(1234,1121528813870252205),(1255,136904768413877),(1321,1490998),(1375,113259361722383),(1378,15033565217),(1388,8523413693231168536710),(1416,13355929156955920621615),(1428,1121515066753458342),(1435,101167352152230),(1451,1121528813870391501),(1514,12322888959833724805134),(1522,1753174),(1529,1085497267669303441),(1578,1277983),(1606,524319),(1613,1687630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2387277 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x44006801b0d6d 0x1e00280070252 0x1acc3608255010d 0xcfc00286cf001e) (w 0x2943604011801a 0xe1c0b5808703a2 0x96c0e1850f0426 0x1b3c0068011100a)) (q (w 0x1435b800f0d66 0x21241db841c8023 0x1b0c35686cf05a6 0x1aec00cc6c10636) (w 0x140008649157e 0x8640288988037 0x34008801b067e 0x1400386490d6e))) (q (q (w 0x4068806a8023 0xc6c0e4800f0d66 0x1aec367833f0d82 0x3400386490002) (w 0x1aa00dc011000a 0x413381c3056a 0x3c35981750d6e 0x1444286b48047)) (q (w 0x6c40280230b1a 0x1400880070d6e 0x3419f80188023 0x440008abf0d76) (w 0x8400280070c92 0x1adc00386490022 0x540434007800a 0x5609783968023)))) (q (q (q (w 0x1a3a008c0110d82 0x2b12003c005000e 0x340088019809a 0x3c00286b30d9e) (w 0x7408a4011800e 0x6e089800d0672 0x640068001016d 0x1acc006801b0022)) (q (w 0x1c016800f000a 0x1f2404680028023 0x3c2f784d10b8a 0x21c1d680130356) (w 0x3c35986cf0d82 0x6ac00086bb0d5a 0x143638011000e 0x5437c400381ba))) (q (q (w 0x340018013867e 0xe00380050d6e 0xce408a806d106d 0x1c0068003002b) (w 0x65c0048ad88007 0xb400088070866 0x240bc84568013 0x98428d845f0866)) (q (w 0x1acc35b86b504c6 0x6ac36083ad001e 0x3400980050d9e 0x4400380050d6e) (w 0x3400380150006 0x56c5948b368007 0xe9c27f845f089e 0x1d5423487ff0416))))) (q (q (q (q (w 0x8cc2418be504d6 0x1d0c38787490e9e 0x400786db0e96 0x1e000801e800b) (w 0x8cc4454005800a 0xf64006833f002e 0x1d1a002c003000a 0x400287430816)) (q (w 0x49c0064009800e 0xfec4a94011878a 0x1494054836e8027 0x15a445481d90ca6) (w 0xbec009830f01c6 0x205c1e2800d0002 0x315423485b70246 0xc00480950022))) (q (q (w 0x5e0008c9a802b 0x665f280010969 0x2fca00fc0b30a49 0x7c0e98073007e) (w 0x6404580450096 0x3842e28001002e 0x345f28123102e 0x5400480050c72)) (q (w 0x1e0038c8c8013 0x10fc62a830f0025 0x2a41d182810022 0xf14004800105e2) (w 0x15f2008c003000e 0xbec55f40138002 0xc00086990136 0x90c17d8760802b)))) (q (q (q (w 0x154402a82c3081a 0x4c13d80150bde 0x1400185ef0aa2 0x2f9400380010012) (w 0x26436440058022 0x1b0c35684df093e 0x1ad403885f70d9a 0x14001800d0d8e)) (q (w 0x3c0858a52800b 0xdfa004c00d08de 0x5ec43a840f092e 0x25423789cf16ae) (w 0xc002800d000e 0xc3c0e282a6800f 0x2ac4d28649157e 0x1adc35a800d0402))) (q (q (w 0x1400480010d76 0x201a002c0070006 0x3400581690b3a 0x8f400782710226) (w 0x34000808f0512 0x9c411981a70356 0x44c00d801d001e 0x3400285870006)) (q (w 0x70c080844a800f 0x201c048842f1622 0x2f5418784c3001a 0x17bc42781a70512) (w 0x11a43ff80710bee 0x1540d581230ae2 0x1c0068005011e 0x342c380370002)))))) (q (q (w 0x802003c0050006 0x3411e8ac502b2 0xb3c0018005000e 0x2aa003c0050006) (w 0x3400380030002 0x1e1678ac48003 0x1400380010c71 0x6)) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h6 h13 h20 h22 h26 h30 h55 h59 h62 h79 h95 h96 h97 h125 h126 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u13 (R u6 (R u1 Z199 1) 6) 13)
  have u70 := (R u6 Z247 6)
  have u77 := (R u13 Z618 13)
  have u14 := (R u30 (R u13 (R u6 Z679 6) 13) 30)
  have u18 := Z883
  have u82 := Z884
  have u94 := (R u30 Z1500 30)
  have u34 := Z1712
  have u98 := Z1713
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u121 := (R u127 (R u126 (R u125 Z3151 125) 126) 127)
  have u117 := (R u127 (R u126 (R u125 Z3152 125) 126) 127)
  have u109 := (R u127 (R u126 (R u125 Z3153 125) 126) 127)
  have u93 := (R u127 (R u126 (R u125 Z3154 125) 126) 127)
  have good : Claims4 f s2387277 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z1337 u94 94),(R u63 Z2385 63),Z3813⟩,⟨(R Z403 u70 70),Z1746,Z2699,Z3932⟩,⟨(R (R Z719 u70 70) u77 77),(R Z1984 u55 55),(R Z3123 u128 128),(R Z4018 u93 93)⟩,⟨Z969,(R u98 Z2163 98),Z3578,Z4118⟩⟩,⟨⟨(R u65 Z115 65),Z1400,Z2472,Z3847⟩,⟨Z498,Z1789,Z2870,(R Z3954 u14 14)⟩,⟨Z794,Z2028,Z3317,Z4046⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z2220 u123 123),Z3639,Z4137⟩⟩,⟨⟨(R u65 Z233 65),(R u30 (R u13 Z1453 13) 30),(R u98 (R u82 Z2583 82) 98),Z3885⟩,⟨Z531,(R u98 Z1836 98),(R Z2911 u128 128),(R Z3972 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2055,Z3385,(R Z4065 u96 96)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2253,Z3719,(R Z4158 u117 117)⟩⟩,⟨⟨Z333,(R u30 Z1618 30),Z2652,Z3912⟩,⟨Z595,(R u34 Z1911 34),Z3085,Z3994⟩,⟨Z936,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3498,Z4095⟩,⟨(R Z1233 u96 96),Z2281,Z3774,(R Z1233 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1363 u59 59),(R u63 Z2396 63),Z3826⟩,⟨(R u13 (R u1 Z417 1) 13),Z1763,(R (R Z2724 u55 55) u61 61),Z3936⟩,⟨(R (R Z723 u70 70) u94 94),(R (R Z2008 u111 111) u119 119),(R u126 Z3220 126),Z4027⟩,⟨(R u82 Z1000 82),Z2179,Z3603,(R Z4124 u109 109)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1418 u20 20) u26 26),(R (R Z2485 u111 111) u128 128),Z3858⟩,⟨Z512,(R Z1795 u97 97),(R Z2880 u55 55),(R (R Z3958 u14 14) u121 121)⟩,⟨Z814,Z2040,Z3321,(R Z4051 u93 93)⟩,⟨(R (R Z1126 u70 70) u94 94),Z2224,Z3649,Z4142⟩⟩,⟨⟨Z308,(R (R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30) u62 62),Z2604,(R Z3897 u79 79)⟩,⟨Z541,(R u98 Z1841 98),(R (R Z2935 u59 59) u61 61),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u82 Z902 82),Z2059,Z3446,(R Z4070 u96 96)⟩,⟨Z1192,Z2257,Z3735,(R Z4165 u121 121)⟩⟩,⟨⟨(R Z347 u79 79),(R u34 (R u1 Z1663 1) 34),(R Z2670 u20 20),(R Z3918 u14 14)⟩,⟨Z613,(R u98 Z1932 98),(R Z3093 u59 59),Z4000⟩,⟨(R Z941 u20 20),(R u34 Z2125 34),Z3536,(R Z4104 u109 109)⟩,⟨Z1248,(R Z2297 u61 61),Z3789,Z1248⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1375,(R u63 Z2402 63),Z3832⟩,⟨(R u65 Z434 65),Z1768,(R (R Z2778 u22 22) u62 62),(R Z3941 u14 14)⟩,⟨Z749,Z2013,(R u63 Z3246 63),Z4038⟩,⟨(R u82 Z1012 82),(R Z2195 u59 59),Z3617,(R (R Z4128 u109 109) u117 117)⟩⟩,⟨⟨Z139,Z1429,Z2511,Z3866⟩,⟨Z518,(R u34 Z1801 34),Z2897,(R Z3963 u79 79)⟩,⟨(R (R Z824 u79 79) u96 96),Z2044,Z3327,(R Z4056 u93 93)⟩,⟨(R Z1154 u55 55),Z2233,Z3670,(R Z4147 u121 121)⟩⟩,⟨⟨Z318,(R u63 Z1563 63),(R (R Z2620 u55 55) u59 59),Z3901⟩,⟨Z548,Z1866,(R (R Z2990 u26 26) u62 62),Z3982⟩,⟨(R u82 Z909 82),Z2067,Z3465,(R (R Z4074 u96 96) u117 117)⟩,⟨Z1212,Z2262,Z3756,Z1212⟩⟩,⟨⟨Z384,(R u34 (R Z1729 u2 2) 34),Z2679,Z3923⟩,⟨Z617,(R u98 Z1943 98),Z3112,(R Z4007 u117 117)⟩,⟨Z952,(R u98 Z2148 98),Z3543,Z4108⟩,⟨Z1264,(R (R Z2354 u14 14) u62 62),Z3799,Z1264⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1391 u123 123),Z2453,Z3840⟩,⟨(R u65 Z447 65),Z1778,Z2795,(R Z3949 u14 14)⟩,⟨Z784,Z2019,(R u63 Z3271 63),Z4042⟩,⟨(R (R Z1044 u5 5) u22 22),Z2211,Z3632,Z4133⟩⟩,⟨⟨(R Z188 u66 66),(R Z1441 u96 96),(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨Z525,(R u98 Z1826 98),(R (R Z2906 u119 119) u128 128),(R Z3967 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,Z3337,(R (R Z4060 u93 93) u117 117)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2241,Z3686,(R Z4153 u117 117)⟩⟩,⟨⟨(R Z323 u5 5),(R u63 Z1571 63),(R Z2643 u119 119),(R Z3908 u109 109)⟩,⟨(R Z560 u79 79),(R (R (R Z1903 u97 97) u109 109) u117 117),Z3007,(R Z3986 u93 93)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2086,Z3491,Z4081⟩,⟨Z1224,Z2268,Z3762,Z1224⟩⟩,⟨⟨Z399,(R u98 Z1739 98),Z2690,Z3928⟩,⟨(R u13 Z637 13),Z1965,(R (R Z3119 u123 123) u128 128),(R Z4012 u121 121)⟩,⟨Z963,(R u98 Z2157 98),Z3572,Z4112⟩,⟨(R u82 Z1323 82),Z2370,Z3805,(R u82 Z1323 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1341,(R u63 Z2390 63),Z3816⟩,⟨Z404,Z1751,Z2707,Z3933⟩,⟨(R (R Z720 u77 77) u94 94),Z1991,(R u126 (R u125 Z3208 125) 126),(R Z4019 u96 96)⟩,⟨(R u82 Z997 82),Z2166,Z3579,(R Z4119 u117 117)⟩⟩,⟨⟨(R u65 Z117 65),Z1401,Z2476,Z3848⟩,⟨Z501,Z1790,Z2871,(R Z3955 u14 14)⟩,⟨Z795,Z2029,Z3318,(R Z4047 u121 121)⟩,⟨(R u82 Z1103 82),(R (R Z2221 u111 111) u123 123),Z3641,(R Z4138 u121 121)⟩⟩,⟨⟨(R u65 Z239 65),(R u30 (R u13 Z1455 13) 30),(R u98 (R u82 Z2586 82) 98),Z3886⟩,⟨Z532,(R u98 Z1837 98),Z2922,(R Z3973 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2056,Z3422,(R Z4067 u96 96)⟩,⟨Z1182,Z2254,Z3721,(R Z4160 u117 117)⟩⟩,⟨⟨Z336,(R u30 Z1620 30),Z2653,(R Z3913 u117 117)⟩,⟨Z597,(R u34 Z1916 34),Z3086,(R Z3997 u109 109)⟩,⟨Z937,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3500,(R Z4097 u121 121)⟩,⟨(R Z1234 u96 96),(R u13 Z2283 13),Z3784,(R Z1234 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1364 u59 59),(R u63 Z2398 63),Z3829⟩,⟨(R u1 Z420 1),Z1764,(R (R Z2726 u55 55) u61 61),(R Z3937 u121 121)⟩,⟨(R u13 Z725 13),(R (R Z2009 u111 111) u119 119),(R (R u126 (R Z3229 u94 94) 126) u128 128),Z4030⟩,⟨(R u82 Z1007 82),Z2185,Z3613,(R Z4125 u109 109)⟩⟩,⟨⟨(R u65 Z128 65),Z1423,(R (R Z2486 u111 111) u128 128),Z3860⟩,⟨Z513,(R Z1796 u97 97),(R Z2881 u55 55),(R Z3959 u14 14)⟩,⟨Z816,Z2041,Z3322,(R Z4053 u93 93)⟩,⟨Z1129,Z2228,Z3651,(R Z4144 u117 117)⟩⟩,⟨⟨Z309,(R u63 Z1557 63),(R (R Z2615 u55 55) u59 59),Z3898⟩,⟨Z542,Z1850,(R (R Z2938 u59 59) u61 61),(R Z3977 u79 79)⟩,⟨(R u82 Z903 82),Z2060,Z3460,(R Z4071 u96 96)⟩,⟨Z1202,Z2258,Z3739,Z1202⟩⟩,⟨⟨(R Z348 u79 79),(R u34 (R u1 Z1666 1) 34),(R Z2671 u20 20),(R Z3919 u79 79)⟩,⟨Z614,(R u98 Z1936 98),(R Z3094 u59 59),Z4004⟩,⟨Z948,(R u34 Z2128 34),Z3539,Z4105⟩,⟨Z1251,Z2329,Z3791,Z1251⟩⟩⟩,⟨⟨⟨Z88,(R Z1388 u95 95),Z2435,Z3835⟩,⟨(R u65 Z440 65),Z1769,(R (R Z2779 u22 22) u62 62),(R Z3944 u14 14)⟩,⟨Z777,Z2014,(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4039⟩,⟨Z1021,(R Z2196 u59 59),Z3618,(R Z4129 u109 109)⟩⟩,⟨⟨Z172,Z1430,Z2512,Z3868⟩,⟨Z519,(R u34 Z1802 34),Z2898,(R Z3964 u79 79)⟩,⟨(R (R Z828 u79 79) u96 96),Z2045,Z3328,(R Z4057 u93 93)⟩,⟨(R Z1155 u55 55),Z2235,Z3682,(R Z4148 u121 121)⟩⟩,⟨⟨Z319,(R u63 Z1566 63),Z2630,(R Z3902 u93 93)⟩,⟨Z554,(R Z1874 u5 5),(R (R Z2991 u26 26) u62 62),Z3983⟩,⟨(R u82 Z910 82),Z2070,Z3467,(R Z4075 u96 96)⟩,⟨Z1214,Z2265,Z3758,Z1214⟩⟩,⟨⟨Z385,(R u98 Z1735 98),Z2680,(R Z3924 u93 93)⟩,⟨(R u13 Z630 13),(R u98 Z1948 98),Z3113,(R Z4008 u117 117)⟩,⟨Z960,(R u98 Z2151 98),Z3546,(R Z4109 u117 117)⟩,⟨(R (R Z1286 u93 93) u121 121),(R u126 Z2367 126),Z3800,(R (R Z1286 u93 93) u121 121)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1392 u95 95) u123 123),Z2458,Z3841⟩,⟨(R u65 Z452 65),Z1779,(R u126 Z2799 126),(R (R Z3951 u14 14) u109 109)⟩,⟨Z785,Z2020,(R u63 Z3272 63),Z4043⟩,⟨(R (R Z1048 u5 5) u22 22),(R (R Z2217 u111 111) u123 123),Z3633,Z4134⟩⟩,⟨⟨(R Z190 u66 66),(R Z1442 u96 96),(R u34 (R u18 Z2560 18) 34),Z3882⟩,⟨Z528,(R u98 Z1827 98),(R (R Z2907 u119 119) u128 128),(R Z3969 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2052,Z3339,(R Z4061 u93 93)⟩,⟨(R Z1178 u119 119),Z2242,Z3688,Z4154⟩⟩,⟨⟨Z329,(R u63 Z1572 63),(R (R Z2645 u119 119) u123 123),Z3909⟩,⟨(R Z564 u79 79),(R (R (R Z1904 u97 97) u109 109) u117 117),(R u126 Z3010 126),(R Z3987 u96 96)⟩,⟨Z917,Z2094,Z3493,(R Z4083 u109 109)⟩,⟨Z1227,Z2269,Z3763,Z1227⟩⟩,⟨⟨(R Z400 u70 70),(R u98 Z1740 98),Z2691,Z3929⟩,⟨(R (R u13 (R Z639 u5 5) 13) u14 14),(R Z1979 u55 55),(R (R Z3120 u123 123) u128 128),Z4013⟩,⟨Z964,(R u98 Z2158 98),Z3574,(R Z4114 u109 109)⟩,⟨(R u82 Z1328 82),(R u126 Z2371 126),Z3806,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1343,(R u63 Z2392 63),Z3817⟩,⟨(R Z405 u70 70),Z1752,(R (R Z2721 u55 55) u61 61),Z3934⟩,⟨(R (R (R Z721 u70 70) u77 77) u94 94),(R (R Z2005 u111 111) u119 119),(R u126 (R u125 Z3209 125) 126),Z4022⟩,⟨(R u82 Z998 82),Z2170,Z3585,Z4120⟩⟩,⟨⟨(R u65 Z125 65),Z1404,(R (R Z2482 u111 111) u128 128),Z3849⟩,⟨Z504,Z1791,Z2872,(R (R Z3956 u14 14) u117 117)⟩,⟨Z796,Z2031,Z3319,Z4048⟩,⟨(R u82 Z1109 82),(R (R Z2222 u111 111) u123 123),Z3642,Z4139⟩⟩,⟨⟨Z300,(R u13 Z1464 13),(R u98 (R u82 Z2587 82) 98),Z3895⟩,⟨Z533,(R u98 Z1838 98),(R (R Z2933 u59 59) u61 61),(R Z3974 u79 79)⟩,⟨(R (R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22) u26 26),Z2057,Z3427,(R Z4068 u96 96)⟩,⟨Z1190,Z2255,Z3722,(R Z4162 u121 121)⟩⟩,⟨⟨Z342,Z1623,Z2655,Z3914⟩,⟨Z608,(R u34 Z1917 34),Z3091,(R Z3998 u109 109)⟩,⟨(R Z938 u20 20),Z2117,Z3517,Z4099⟩,⟨Z1235,(R u13 Z2285 13),Z3786,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z1366 u59 59),(R u63 Z2399 63),Z3830⟩,⟨(R u1 Z421 1),Z1765,Z2753,Z3938⟩,⟨(R u13 Z726 13),(R (R Z2010 u111 111) u119 119),(R u63 Z3235 63),(R Z4034 u93 93)⟩,⟨(R u82 Z1009 82),(R Z2191 u59 59),Z3614,(R Z4126 u109 109)⟩⟩,⟨⟨(R u65 Z129 65),Z1424,Z2488,Z3861⟩,⟨Z516,Z1799,(R Z2883 u55 55),(R Z3961 u79 79)⟩,⟨Z818,Z2042,Z3323,(R Z4054 u93 93)⟩,⟨(R Z1151 u55 55),Z2229,Z3661,Z4145⟩⟩,⟨⟨Z310,(R u63 Z1560 63),(R (R Z2616 u55 55) u59 59),Z3899⟩,⟨Z546,Z1852,Z2965,(R (R Z3978 u79 79) u121 121)⟩,⟨(R u82 Z906 82),Z2063,Z3463,(R Z4072 u96 96)⟩,⟨(R (R Z1205 u20 20) u22 22),Z2259,Z3743,(R (R Z1205 u20 20) u22 22)⟩⟩,⟨⟨(R Z352 u79 79),(R u34 (R u1 Z1668 1) 34),(R Z2673 u20 20),Z3920⟩,⟨Z615,(R u98 Z1937 98),(R Z3096 u59 59),Z4005⟩,⟨Z950,(R u34 Z2134 34),Z3540,Z4106⟩,⟨Z1254,Z2330,Z3794,Z1254⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1389 u95 95) u123 123),Z2446,Z3837⟩,⟨(R u65 Z441 65),Z1770,(R u126 Z2793 126),(R (R Z3945 u14 14) u93 93)⟩,⟨Z782,Z2016,(R u63 Z3269 63),(R Z4040 u109 109)⟩,⟨Z1023,Z2200,Z3619,(R (R Z4130 u109 109) u121 121)⟩⟩,⟨⟨Z184,Z1436,(R (R (R Z2539 u97 97) u117 117) u121 121),Z3875⟩,⟨Z522,(R u34 Z1811 34),Z2901,(R (R Z3965 u79 79) u93 93)⟩,⟨(R u18 (R u1 Z833 1) 18),Z2046,Z3333,(R Z4058 u93 93)⟩,⟨Z1156,Z2236,Z3683,Z4149⟩⟩,⟨⟨Z320,(R u63 Z1568 63),(R (R Z2641 u119 119) u123 123),(R Z3903 u96 96)⟩,⟨Z558,(R Z1877 u5 5),(R u126 Z3003 126),Z3984⟩,⟨(R u82 Z912 82),Z2076,Z3488,(R (R Z4076 u96 96) u121 121)⟩,⟨Z1215,Z2266,Z3760,Z1215⟩⟩,⟨⟨Z387,(R u98 Z1736 98),Z2681,(R Z3925 u96 96)⟩,⟨(R u13 Z631 13),(R Z1955 u70 70),Z3117,Z4009⟩,⟨Z961,(R u98 Z2152 98),Z3560,Z4110⟩,⟨(R u82 Z1316 82),Z2368,Z3801,(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z1393 u95 95) u123 123),Z2459,Z3842⟩,⟨Z486,Z1780,(R Z2802 u117 117),(R Z3952 u14 14)⟩,⟨Z786,Z2021,(R u63 Z3273 63),Z4044⟩,⟨Z1052,(R Z2218 u111 111),Z3635,Z4135⟩⟩,⟨⟨(R Z191 u66 66),(R Z1446 u96 96),(R u34 (R u18 Z2561 18) 34),Z3883⟩,⟨Z529,(R u98 Z1828 98),(R (R Z2909 u119 119) u128 128),(R Z3970 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2053,Z3341,(R (R Z4062 u93 93) u121 121)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2250,Z3703,(R Z4155 u121 121)⟩⟩,⟨⟨Z330,(R u63 Z1573 63),(R (R Z2646 u119 119) u123 123),Z3910⟩,⟨Z565,Z1905,(R Z3015 u121 121),(R Z3988 u96 96)⟩,⟨Z934,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3495,Z4085⟩,⟨(R Z1229 u96 96),Z2270,Z3764,(R Z1229 u96 96)⟩⟩,⟨⟨(R Z401 u70 70),(R u98 Z1742 98),Z2696,(R Z3930 u109 109)⟩,⟨(R (R u13 (R Z640 u5 5) 13) u14 14),(R Z1982 u55 55),(R Z3121 u123 123),Z4014⟩,⟨Z966,(R u98 Z2160 98),Z3575,Z4115⟩,⟨(R u82 Z1329 82),(R u126 Z2374 126),Z3808,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1355,(R u63 Z2394 63),Z3823⟩,⟨Z406,Z1754,(R (R Z2722 u55 55) u61 61),(R Z3935 u117 117)⟩,⟨(R (R (R Z722 u70 70) u77 77) u94 94),(R Z2006 u111 111),(R u126 (R u125 Z3211 125) 126),(R Z4024 u109 109)⟩,⟨(R u82 Z999 82),Z2172,Z3601,Z4122⟩⟩,⟨⟨(R u65 Z126 65),Z1413,(R (R Z2484 u111 111) u128 128),Z3854⟩,⟨(R Z510 u66 66),(R Z1794 u97 97),Z2878,(R Z3957 u14 14)⟩,⟨Z797,Z2039,Z3320,(R (R Z4050 u93 93) u96 96)⟩,⟨(R u82 Z1115 82),Z2223,Z3644,Z4141⟩⟩,⟨⟨Z305,(R (R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30) u62 62),Z2594,(R Z3896 u14 14)⟩,⟨Z534,(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),(R Z3975 u79 79)⟩,⟨(R u82 Z901 82),Z2058,Z3441,(R (R Z4069 u96 96) u109 109)⟩,⟨Z1191,Z2256,Z3724,Z4163⟩⟩,⟨⟨Z345,Z1631,Z2664,Z3916⟩,⟨Z612,(R u34 Z1922 34),(R Z3092 u59 59),Z3999⟩,⟨(R Z940 u20 20),(R u34 Z2122 34),Z3524,Z4103⟩,⟨Z1247,(R u13 Z2294 13),Z3787,Z1247⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1367 u59 59),(R u63 Z2401 63),Z3831⟩,⟨(R u13 (R u1 Z424 1) 13),Z1766,Z2756,(R (R Z3940 u14 14) u79 79)⟩,⟨(R u13 Z735 13),Z2011,(R u63 Z3236 63),(R Z4035 u96 96)⟩,⟨(R u82 Z1011 82),(R Z2193 u59 59),Z3616,(R Z4127 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1428,Z2499,Z3862⟩,⟨Z517,(R u34 Z1800 34),(R Z2884 u55 55),(R Z3962 u79 79)⟩,⟨Z821,Z2043,Z3325,(R (R Z4055 u93 93) u109 109)⟩,⟨(R Z1153 u55 55),Z2230,Z3668,Z4146⟩⟩,⟨⟨Z317,(R u63 Z1562 63),(R (R Z2619 u55 55) u59 59),Z3900⟩,⟨Z547,Z1860,Z2968,(R Z3979 u79 79)⟩,⟨(R u82 Z907 82),Z2064,Z3464,(R Z4073 u96 96)⟩,⟨Z1211,Z2261,Z3745,Z1211⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1669 1) 34),Z2678,Z3921⟩,⟨Z616,(R u98 Z1942 98),Z3111,Z4006⟩,⟨Z951,(R u98 Z2145 98),Z3542,Z4107⟩,⟨(R Z1256 u26 26),Z2331,Z3797,(R Z1256 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1390 u95 95) u123 123),Z2448,Z3839⟩,⟨(R u65 Z446 65),Z1777,(R u126 Z2794 126),(R (R Z3946 u14 14) u96 96)⟩,⟨Z783,Z2017,(R u63 Z3270 63),Z4041⟩,⟨Z1038,Z2205,Z3620,(R Z4131 u109 109)⟩⟩,⟨⟨Z185,Z1440,(R u34 (R u18 Z2551 18) 34),Z3880⟩,⟨Z524,(R u34 Z1813 34),Z2904,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2047,Z3335,(R Z4059 u93 93)⟩,⟨Z1161,Z2240,Z3684,Z4150⟩⟩,⟨⟨(R Z322 u5 5),(R u63 Z1569 63),(R (R Z2642 u119 119) u123 123),Z3906⟩,⟨(R Z559 u79 79),Z1882,(R u126 Z3004 126),(R Z3985 u93 93)⟩,⟨(R u82 Z914 82),Z2080,Z3489,(R Z4077 u96 96)⟩,⟨Z1218,Z2267,Z3761,Z1218⟩⟩,⟨⟨Z398,(R u98 Z1737 98),Z2682,Z3926⟩,⟨(R u13 Z634 13),Z1958,(R (R Z3118 u123 123) u128 128),Z4010⟩,⟨Z962,(R u98 Z2154 98),Z3561,(R Z4111 u121 121)⟩,⟨(R u82 Z1322 82),(R u126 Z2369 126),Z3803,(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1394,Z2460,Z3845⟩,⟨Z497,Z1781,Z2859,(R Z3953 u14 14)⟩,⟨Z787,Z2025,(R u63 Z3274 63),(R Z4045 u117 117)⟩,⟨(R (R Z1071 u93 93) u117 117),(R (R Z2219 u111 111) u123 123),Z3637,(R Z4136 u117 117)⟩⟩,⟨⟨(R u65 Z232 65),(R u30 Z1452 30),(R u98 (R u82 Z2577 82) 98),Z3884⟩,⟨Z530,(R u98 Z1829 98),(R (R Z2910 u119 119) u128 128),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2054,Z3384,(R Z4063 u93 93)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2252,Z3716,Z4156⟩⟩,⟨⟨Z332,(R u30 Z1617 30),Z2647,Z3911⟩,⟨Z575,(R u34 Z1910 34),Z3071,Z3993⟩,⟨Z935,(R (R Z2112 u97 97) u109 109),Z3496,Z4091⟩,⟨(R Z1232 u96 96),Z2271,Z3765,(R Z1232 u96 96)⟩⟩,⟨⟨(R Z402 u70 70),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2697,Z3931⟩,⟨(R (R (R Z718 u70 70) u77 77) u94 94),(R Z1983 u55 55),(R (R Z3122 u123 123) u128 128),Z4017⟩,⟨Z967,(R u98 Z2161 98),Z3577,Z4116⟩,⟨(R u82 Z1334 82),(R u126 Z2375 126),Z3810,(R u82 Z1334 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
