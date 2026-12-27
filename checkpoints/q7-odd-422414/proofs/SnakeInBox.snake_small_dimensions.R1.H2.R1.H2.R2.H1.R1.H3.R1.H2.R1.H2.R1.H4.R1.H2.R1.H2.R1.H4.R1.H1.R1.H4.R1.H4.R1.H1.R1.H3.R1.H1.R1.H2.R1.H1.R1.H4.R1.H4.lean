import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s1314897 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15436914790) (lf 155655) (lf 155655)) (lf 12148170901) (lf 123709890977997) (lf 3162419)) (node (lf 5570207763) (lf 1876173) (lf 1908841) (lf 3211625)) (node (lf 1400995) (lf 15906611405) (lf 65428794531939) (lf 10469212184)) (node (lf 8707709976289488486540) (lf 1089990970819895490) (lf 1711438234393477180) (lf 16643981347))) (node (node (node (lf 80396297311661228071944203) (lf 136355683172466) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 11584834534455804051482) (lf 12913153249393756454942) (lf 3195205)) (node (lf 1261056277933662228) (lf 4899528713) (lf 136905372803273) (lf 3506545)) (node (lf 10847144904496058220550) (lf 114363102478534) (lf 16309313715) (lf 16241279000)) (node (lf 96768768688270) (lf 9003002018649834406036) (lf 3187075) (lf 13087752250))) (node (node (lf 1171471) (lf 4094074909) (lf 106994141352965631956762658) (lf 3178833)) (node (lf 120407060603019) (lf 58829979623499) (lf 15772442795) (lf 3187075)) (node (lf 15637749897) (lf 53331750363153) (lf 1103514964915290292) (lf 286750)) (node (lf 132503030849705) (lf 16711885013) (lf 3457297) (lf 15435874371))) (node (node (lf 95667176464522) (lf 614467) (lf 65427989127267) (lf 3375457)) (node (lf 8117414155484147122316) (lf 8043708269824413548682) (lf 1080994217999302828) (lf 9663873040)) (node (lf 8633859947400709554314) (lf 132505178546321) (lf 16712106200) (lf 11677319203)) (node (lf 11289920812058490978322) (lf 14832853195) (lf 3178789) (lf 136353267253326)))) (node (node (node (node (lf 13020446858) (lf 16242221170) (lf 13020446858) (lf 13020446858)) (lf 1098981675319574676) (lf 123709890928797) (lf 3375413)) (node (lf 1220629) (lf 56630151012359) (lf 66527500755017) (lf 3391851)) (node (lf 1417379) (lf 1695823) (lf 64329148555315) (lf 11677319192)) (node (lf 25841409253391) (lf 7852433491) (lf 1056831) (lf 13087653934))) (node (node (lf 11476787339) (lf 12685107379) (lf 12987084341976450695256) (lf 3342661)) (node (lf 32437673631771) (lf 7047159881) (lf 9150666052578913616040) (lf 3424627)) (node (lf 1035923583082487970) (lf 113813011087502) (lf 8121131123) (lf 95667980976156)) (node (lf 26941189365777) (lf 1728711) (lf 3293443) (lf 15369453626))) (node (node (lf 25840603766799) (lf 12685107373) (lf 8929260084949279064226) (lf 3277139)) (node (lf 119857237680266) (lf 58829979607051) (lf 62129722712141) (lf 3416479)) (node (lf 32438747488267) (lf 123709085573325) (lf 7986896999) (lf 548894)) (node (lf 11879686289) (lf 136904298930389) (lf 3375385) (lf 16107724912))) (node (node (lf 26939175854093) (lf 1663171) (lf 13208400238713586335814) (lf 3490145)) (node (lf 10551960982613777399822) (lf 6241755211) (lf 13577380161132188991536) (lf 95667175669776)) (node (lf 3020251149) (lf 8855446076609906966672) (lf 1990843) (lf 1597603)) (node (lf 1089973376486105250) (lf 990912328639266970) (lf 3309861) (lf 128657491050586)))) (node (node (node (node (lf 22541666230281) (lf 131956831289446) (lf 22541666230281) (lf 22541666230281)) (lf 66524279021593) (lf 1008927827197264028) (lf 3473723)) (node (lf 10182981059645553156114) (lf 127007486189767) (lf 108807456308923179341512744) (lf 3260781)) (node (lf 1876137) (lf 43435743043599) (lf 13651122103080490647602) (lf 13825064984)) (node (lf 11142112670088899641358) (lf 7852499029) (lf 1720445434319323198) (lf 11677769774))) (node (node (lf 13624500363) (lf 12550824091) (lf 123709890961617) (lf 3162443)) (node (lf 32437539397643) (lf 14564335817) (lf 58830516477995) (lf 3342709)) (node (lf 7046766631) (lf 53331750412361) (lf 8121131061) (lf 119857237147676)) (node (lf 62125695688721) (lf 53332287332377) (lf 3449251) (lf 133053390143546))) (node (node (lf 43432789794827) (lf 12684992669) (lf 860261) (lf 3359067)) (node (lf 51129237069837) (lf 120410416455883) (lf 7584194637) (lf 3539325)) (node (lf 90068884478223274941366282) (lf 132505178595529) (lf 66528440295481) (lf 15033171998)) (node (lf 16174686377) (lf 50033349713947) (lf 3490077) (lf 119860592590926))) (node (node (lf 10035244958226898321416) (lf 11953940565911115726914) (lf 128108608643239) (lf 3228003)) (node (lf 1843357) (lf 7315628109) (lf 132507057856689) (lf 119856431841296)) (node (lf 11879686315) (lf 63228026200147) (lf 133056612221114) (lf 15033720928)) (node (lf 3557187605) (lf 6241869909) (lf 3326251) (lf 15033213024)))) (node (node (node (node (lf 1812062219) (lf 133056611369066) (lf 1812062219) (lf 1812062219)) (lf 34638576115755) (lf 6510338079) (lf 3277117)) (node (lf 14228553877) (lf 1646665) (lf 132506789404873) (lf 3408241)) (node (lf 1026919682631073954) (lf 12322848423588720590862) (lf 16443662547) (lf 1875992)) (node (lf 97318524477583) (lf 16443449557) (lf 8658034801) (lf 131953073193006))) (node (node (lf 24740957921293) (lf 4094124085) (lf 123709823844560) (lf 3440975)) (node (lf 50031738740763) (lf 15638012041) (lf 1630361895557480490) (lf 3424633)) (node (lf 11879653543) (lf 62127843434513) (lf 134706483601589) (lf 128653330300956)) (node (lf 11879702701) (lf 66526963769369) (lf 3383707) (lf 15033172035))) (node (node (lf 96216999387275) (lf 4228243487) (lf 1908965) (lf 3490139)) (node (lf 12684861595) (lf 129206375243915) (lf 132507057873069) (lf 3441023)) (node (lf 129204227498123) (lf 132505178595473) (lf 113643749955258445145505848) (lf 15704342558)) (node (lf 32439150206995) (lf 12765570287405265141786) (lf 3440927) (lf 126457662455886))) (node (node (lf 14026940559) (lf 1679561) (lf 127558852821158) (lf 3408231)) (node (lf 352291) (lf 15906480331) (lf 132506990739632) (lf 128652524994576)) (node (lf 11879686285) (lf 12470512450370236071954) (lf 7315628093) (lf 15704809578)) (node (lf 7852236853) (lf 6510321693) (lf 3457327) (lf 131956428636256))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15705350250) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 16443154611) (lf 123709890977949) (lf 3277107)) (node (lf 3422773267) (lf 1026937276964864194) (lf 66528037642343) (lf 3309929)) (node (lf 1466531) (lf 14832738445) (lf 65428794531923) (lf 245784)) (node (lf 1433647) (lf 1744981) (lf 1711431637323710524) (lf 16644333688))) (node (node (lf 9597722763) (lf 11584834534455803985946) (lf 1843297) (lf 3227973)) (node (lf 1261056277933662216) (lf 5973352521) (lf 136905372803241) (lf 3539313)) (node (lf 11745435815) (lf 936862535504150670) (lf 16309182643) (lf 16643981336)) (node (lf 96768768655502) (lf 14564352199) (lf 3195139) (lf 113262180548666))) (node (node (lf 25839664226315) (lf 4094009373) (lf 106994141370980030466244642) (lf 3211601)) (node (lf 120409073885339) (lf 58829979639883) (lf 1062978719843958954) (lf 3219847)) (node (lf 1400875) (lf 62127843385361) (lf 1117027413064843444) (lf 1335326)) (node (lf 11879702673) (lf 15101272265) (lf 3490065) (lf 15436636262))) (node (node (lf 113259362508938) (lf 680003) (lf 57731273482311) (lf 3408225)) (node (lf 1288063580369010702) (lf 8634058123378647646346) (lf 1974385) (lf 85771570872336)) (node (lf 8633913990596238000266) (lf 132506252353681) (lf 16712007896) (lf 11678277678)) (node (lf 12550840499) (lf 14832853147) (lf 3195173) (lf 123159932829786)))) (node (node (node (node (lf 4764852231) (lf 16643981413) (lf 4764852231) (lf 4764852231)) (lf 1466535) (lf 123709890863261) (lf 3522869)) (node (lf 15944596496403) (lf 12027628456416746422278) (lf 66527500754985) (lf 3441003)) (node (lf 1482915) (lf 44535523139655) (lf 64329148424243) (lf 12482723864)) (node (lf 11142112670088899674150) (lf 5704933397) (lf 974943) (lf 113261375242286))) (node (node (lf 13624270987) (lf 12685107371) (lf 12987084341976450695248) (lf 3211591)) (node (lf 50029859676187) (lf 99135754527527676485877768) (lf 1925227) (lf 3473779)) (node (lf 1384489) (lf 1712209) (lf 7852679253) (lf 102265050841116)) (node (lf 62125695688749) (lf 14497235142) (lf 3326211) (lf 126456320278586))) (node (node (lf 43432789811215) (lf 12685107357) (lf 8929278099347788546210) (lf 3293523)) (node (lf 119859250954395) (lf 99739700883462732043010058) (lf 62129722712109) (lf 3441021)) (node (lf 58827831894059) (lf 132505178595533) (lf 2039929) (lf 1597470)) (node (lf 16174686381) (lf 136904298930377) (lf 3424537) (lf 16241942642))) (node (node (lf 44533509398543) (lf 1728707) (lf 13208400238713586335782) (lf 3514795)) (node (lf 1288081174635470862) (lf 6241787981) (lf 13577380161132188794928) (lf 102264245534736)) (node (lf 7315234859) (lf 8855446076609906933904) (lf 1925339) (lf 13825761358)) (node (lf 1482805) (lf 1810525) (lf 3326245) (lf 131956025983066)))) (node (node (node (node (lf 40133852274697) (lf 133056342933606) (lf 40133852274697) (lf 40133852274697)) (lf 1531963) (lf 995415378645057692) (lf 3506491)) (node (lf 117110136348821) (lf 15503794375) (lf 108807751456828358694338600) (lf 3309933)) (node (lf 1482925) (lf 12322848423588720623686) (lf 13651122103080490516530) (lf 14630469656)) (node (lf 11142112669538808283150) (lf 14832804051) (lf 1056889) (lf 15369355310))) (node (node (lf 7453250302387237781643) (lf 846779546229620890) (lf 15101305049) (lf 3244363)) (node (lf 50031738724379) (lf 15638077641) (lf 1630362445917470794) (lf 3252619)) (node (lf 3825606697) (lf 44535523123217) (lf 112434528969722038816768052) (lf 123155772080156)) (node (lf 62125695672337) (lf 66526426865689) (lf 3482023) (lf 136351925076026))) (node (node (lf 25840603750407) (lf 851282596235411612) (lf 893029) (lf 3391835)) (node (lf 10478164980977407000588) (lf 129206509478091) (lf 7584194605) (lf 3359103)) (node (lf 96218878664843) (lf 114912858284177) (lf 113643749955258445950943320) (lf 827422)) (node (lf 16174686353) (lf 12765570287955625001034) (lf 3522845) (lf 123159127523406))) (node (node (lf 10035389090457605750796) (lf 1646787) (lf 128108608413863) (lf 3309923)) (node (lf 1843345) (lf 7315496973) (lf 132507057660081) (lf 123154966773776)) (node (lf 12684992683) (lf 63227623530515) (lf 8657936445) (lf 1335397)) (node (lf 7852171315) (lf 6241869853) (lf 3359023) (lf 15369764960)))) (node (node (node (node (lf 5033287691) (lf 136355146301546) (lf 5033287691) (lf 5033287691)) (lf 34638576050203) (lf 6376087631) (lf 3350935)) (node (lf 48932092846101) (lf 5436416071) (lf 132506789404841) (lf 3441009)) (node (lf 1368103) (lf 12322848423038629232654) (lf 16443662515) (lf 15435874328)) (node (lf 96218744414351) (lf 14564368533) (lf 8658034785) (lf 133052584837166))) (node (node (lf 42333143965709) (lf 33539064438813) (lf 1859683) (lf 3457359)) (node (lf 50031738707987) (lf 1663051) (lf 15906726115) (lf 3449251)) (node (lf 11342766217) (lf 62128917192781) (lf 136905641074869) (lf 131951865233436)) (node (lf 132503030849709) (lf 66526426767385) (lf 3424519) (lf 15033983072))) (node (node (lf 113809185431691) (lf 1548465) (lf 1941733) (lf 3539291)) (node (lf 14832345237) (lf 129207314800843) (lf 132507057627309) (lf 3473791)) (node (lf 102816082649227) (lf 132506252353741) (lf 136905641238745) (lf 16107044894)) (node (lf 63225878454323) (lf 121510733439179) (lf 3473695) (lf 128656685744206))) (node (node (lf 14027202705) (lf 1745097) (lf 1044962122311188646) (lf 3424615)) (node (lf 417827) (lf 14832771277) (lf 132506990543024) (lf 131951059927056)) (node (lf 15906250925) (lf 14698586323) (lf 1711438234930479196) (lf 16107044899)) (node (lf 7852171285) (lf 6241820701) (lf 3506479) (lf 133055940280416))))) (node (node (node (node (node (lf 1335435) (lf 16107044965) (lf 1335435) (lf 1335435)) (lf 16443220149) (lf 121510733455517) (lf 3309875)) (node (lf 5570256915) (lf 1630279) (lf 62129454243913) (lf 3342697)) (node (lf 1859747) (lf 15906480269) (lf 65428794531891) (lf 286744)) (node (lf 26941189349391) (lf 5973385299) (lf 1056887) (lf 102266258800686))) (node (node (lf 11476770955) (lf 11584834533905444192282) (lf 53332555800657) (lf 3260741)) (node (lf 1269787) (lf 7047094345) (lf 8855486620552901755048) (lf 3359091)) (node (lf 15503532199) (lf 114363102478478) (lf 1099011914909499570) (lf 10469228572)) (node (lf 96218677297294) (lf 1777875) (lf 3227907) (lf 119859250413626))) (node (node (lf 17043571204103) (lf 11658617006051033448476) (lf 133606435250403) (lf 3162451)) (node (lf 120409073868939) (lf 50033081278475) (lf 1941613) (lf 3375485)) (node (lf 32438747504683) (lf 62128917192721) (lf 8121147507) (lf 11677319198)) (node (lf 16174686383) (lf 16711950553) (lf 3522833) (lf 15705071722))) (node (node (lf 113261375783055) (lf 811075) (lf 65427989127239) (lf 3440993)) (node (lf 1288081172555055118) (lf 1679437) (lf 62129722695761) (lf 9663922192)) (node (lf 1417261) (lf 8265082710607389065360) (lf 1990891) (lf 12482723875)) (node (lf 16308936883) (lf 14698569931) (lf 3227941) (lf 15369715802)))) (node (node (node (node (lf 9666409167489381498887) (lf 16644874360) (lf 9666409167489381498887) (lf 9666409167489381498887)) (lf 1458342) (lf 1008927827197329612) (lf 3359035)) (node (lf 29139004497941) (lf 12027736542807803314182) (lf 66528037642313) (lf 3457387)) (node (lf 1417385) (lf 44535523106831) (lf 65428660052019) (lf 548888)) (node (lf 11142049619144025096206) (lf 7852466261) (lf 974911) (lf 119858445107246))) (node (node (lf 11476885643) (lf 12685107355) (lf 12987084341976450662480) (lf 3342663)) (node (lf 32437539397651) (lf 14027399367) (lf 59930565173323) (lf 3539315)) (node (lf 3288670247) (lf 53331750412365) (lf 7852679221) (lf 13087506460)) (node (lf 26941189333009) (lf 1777753) (lf 3350935) (lf 128655343566906))) (node (node (lf 43433863553039) (lf 103916399665309) (lf 1876069) (lf 3342675)) (node (lf 1286173) (lf 99740291179273090748661770) (lf 7315742797) (lf 3473789)) (node (lf 58827831861259) (lf 114912858316945) (lf 66528440393833) (lf 13825064990)) (node (lf 132503030833297) (lf 1117015867454554312) (lf 3522841) (lf 16643981379))) (node (node (lf 44531361882121) (lf 1859779) (lf 13208400238713586106406) (lf 3539297)) (node (lf 1286289) (lf 7315529805) (lf 13577380161131920359472) (lf 13087408144)) (node (lf 4094042157) (lf 8855446076609772716176) (lf 1925307) (lf 14631067738)) (node (lf 3825639475) (lf 6510321755) (lf 3211559) (lf 133055537627226)))) (node (node (node (node (lf 13423149193) (lf 136354877866086) (lf 13423149193) (lf 13423149193)) (lf 34638710399027) (lf 6510338139) (lf 3522875)) (node (lf 12080873621) (lf 15503843527) (lf 108807751488355205353373736) (lf 3285391)) (node (lf 1876141) (lf 100948774286038799349235726) (lf 13651122102529593851954) (lf 15033171992)) (node (lf 97318524510375) (lf 16443416787) (lf 1056881) (lf 126455514972206))) (node (node (lf 1155085) (lf 1548349) (lf 15101305041) (lf 3359055)) (node (lf 32437673615379) (lf 15638143177) (lf 1630362445917470762) (lf 3375481)) (node (lf 7046832169) (lf 62128917192783) (lf 136905641320661) (lf 15369207836)) (node (lf 62125695639569) (lf 66526963769417) (lf 3514795) (lf 13826023502))) (node (node (lf 43433863536647) (lf 4228341807) (lf 958565) (lf 3440987)) (node (lf 10478164998020038606868) (lf 113813212455051) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 129204361732267) (lf 132506252353743) (lf 113643749955258445950943288) (lf 1875998)) (node (lf 8855234388183685070992) (lf 12765570287955625000986) (lf 3359007) (lf 13825253454))) (node (node (lf 10035389090457605750792) (lf 1679555) (lf 127008828350631) (lf 3342691)) (node (lf 15033663632) (lf 14027432139) (lf 132506789224625) (lf 15369109520)) (node (lf 15906218155) (lf 63228026183699) (lf 7852630109) (lf 15435874339)) (node (lf 4094107701) (lf 6510321749) (lf 3408175) (lf 126458870415456)))) (node (node (node (node (lf 2885902347) (lf 133057014022256) (lf 2885902347) (lf 2885902347)) (lf 32439015923739) (lf 6376087583) (lf 3547567)) (node (lf 48932092846089) (lf 5973286983) (lf 136904835915977) (lf 3457393)) (node (lf 56628003282983) (lf 114912858300615) (lf 134706483585203) (lf 15704342552)) (node (lf 792729753094504590) (lf 16443482325) (lf 8657969249) (lf 136351119769646))) (node (node (lf 112709673787531) (lf 4094124077) (lf 63229100089443) (lf 3490127)) (node (lf 50031738707979) (lf 50033081294923) (lf 15906726059) (lf 3506553)) (node (lf 15637749927) (lf 62127843418129) (lf 1117027414004498644) (lf 133051376877596)) (node (lf 11879702697) (lf 12691900407449987481672) (lf 3391755) (lf 1597541))) (node (node (lf 113811198713999) (lf 1540272) (lf 2007269) (lf 3211615)) (node (lf 12684861581) (lf 120410416439435) (lf 1080994218402152620) (lf 3506559)) (node (lf 129204361715851) (lf 132505178579089) (lf 136905574121688) (lf 16241279006)) (node (lf 63225878437907) (lf 14832853203) (lf 3490079) (lf 131955220676686))) (node (node (lf 7674638247921714299016) (lf 1876169) (lf 127558852591782) (lf 3457383)) (node (lf 811043) (lf 15906513101) (lf 132506722107568) (lf 133050571571216)) (node (lf 12684992653) (lf 16309199059) (lf 1711438234930479164) (lf 16107462768)) (node (lf 93091568025198314593337364) (lf 6241755165) (lf 3522863) (lf 136354475212896))))) (node (node (node (node (node (lf 1597579) (lf 16108003440) (lf 1597579) (lf 1597579)) (lf 16443154581) (lf 121510733389981) (lf 3326259)) (node (lf 5570453523) (lf 56630151028807) (lf 62129454243881) (lf 3359083)) (node (lf 10773348927599370633250) (lf 8707854109071898132620) (lf 64329148555347) (lf 1335320)) (node (lf 34637770743847) (lf 6241820755) (lf 1056863) (lf 11677491246))) (node (node (lf 10403045515) (lf 103916399648939) (lf 106390194929471084095537232) (lf 3293509)) (node (lf 17044376608779) (lf 5436416009) (lf 9150634525732254580904) (lf 3391859)) (node (lf 15503581351) (lf 114363102445710) (lf 2007157) (lf 10940022812)) (node (lf 1450033) (lf 1777863) (lf 3260675) (lf 123157785346106))) (node (node (lf 43431850270727) (lf 12685107381) (lf 8634112179769926238370) (lf 3227987)) (node (lf 102265051635850) (lf 58829174300683) (lf 7584194667) (lf 3391869)) (node (lf 58827831877675) (lf 101553901350691461298487368) (lf 8121147495) (lf 12482723870)) (node (lf 132503030849681) (lf 16711885001) (lf 3277077) (lf 16107044931))) (node (node (lf 1187857) (lf 1630403) (lf 65427854647335) (lf 3473761)) (node (lf 1288081174635470874) (lf 5436448843) (lf 13577380161132188991568) (lf 10939924496)) (node (lf 3288703019) (lf 8855378520966094717072) (lf 1990875) (lf 12483584058)) (node (lf 16308986035) (lf 14698569883) (lf 3260709) (lf 126458467762266)))) (node (node (node (node (lf 13745036271623) (lf 128658296356966) (lf 13745036271623) (lf 13745036271623)) (lf 66524279119897) (lf 1008927827197329564) (lf 3391803)) (node (lf 46731190542357) (lf 13893181639) (lf 66528037642281) (lf 3539307)) (node (lf 1482921) (lf 52232104534087) (lf 13651122103080490647634) (lf 1597464)) (node (lf 11142112670088899674126) (lf 5973385237) (lf 778303) (lf 123156980039726))) (node (node (lf 13624369291) (lf 12550824107) (lf 12987084341976316444752) (lf 3424585)) (node (lf 50029725442067) (lf 15638012103) (lf 59930564976683) (lf 3309941)) (node (lf 3825541159) (lf 44535523155985) (lf 8121131093) (lf 113260167282716)) (node (lf 62125695688745) (lf 66526963769429) (lf 3416479) (lf 131953878499386))) (node (node (lf 25840603750411) (lf 12685058205) (lf 827491) (lf 3277145)) (node (lf 33537051025421) (lf 99740291233316286277107722) (lf 7315742765) (lf 3506557)) (node (lf 90067113590792198824411146) (lf 123709085573321) (lf 66528440295513) (lf 14630469662)) (node (lf 11879653521) (lf 1794139) (lf 3391773) (lf 16644595832))) (node (node (lf 44533509398541) (lf 696393) (lf 13208400238163494748198) (lf 3162467)) (node (lf 15100780689) (lf 5436448781) (lf 132507057856721) (lf 113259361976336)) (node (lf 7315365933) (lf 1728595) (lf 1794235) (lf 15033172003)) (node (lf 4094074931) (lf 53332555816989) (lf 3244331) (lf 136354072559706)))) (node (node (node (node (lf 1138699) (lf 131957099724906) (lf 1138699) (lf 1138699)) (lf 33539064422427) (lf 6510338127) (lf 3244349)) (node (lf 14228357269) (lf 1035941177416278210) (lf 136905372803303) (lf 3375473)) (node (lf 1876149) (lf 12322848423588720623630) (lf 16443662563) (lf 827416)) (node (lf 97318524510351) (lf 14832836821) (lf 1056865) (lf 128654538260526))) (node (node (lf 15944059559947) (lf 33539064504349) (lf 15101272273) (lf 3408207)) (node (lf 32437673615371) (lf 14564270217) (lf 1630362445917274154) (lf 3408249)) (node (lf 7046897705) (lf 53331750412305) (lf 136905641320629) (lf 126454307012636)) (node (lf 11215841098488869093392) (lf 53332287234073) (lf 3547567) (lf 14631329882))) (node (node (lf 43433863667727) (lf 4228341791) (lf 1876195) (lf 3473755)) (node (lf 10478164998020038606860) (lf 120410282221707) (lf 132507057873101) (lf 3408255)) (node (lf 102815948431499) (lf 123709085573265) (lf 113643749955258445950812216) (lf 15435874334)) (node (lf 1466419) (lf 12765570287955624935450) (lf 3408159) (lf 15369617486))) (node (node (lf 11879456911) (lf 1745091) (lf 127558852821190) (lf 3359079)) (node (lf 319523) (lf 14832738507) (lf 132506990739664) (lf 126453501706256)) (node (lf 12685025453) (lf 12470404363979179180050) (lf 7852630077) (lf 15436374118)) (node (lf 7852204085) (lf 6510321741) (lf 3440943) (lf 128657893703776)))) (node (node (node (node (lf 5033517067) (lf 136355548954736) (lf 5033517067) (lf 5033517067)) (lf 11584834534455804051498) (lf 6375989279) (lf 3178821)) (node (lf 1261056275853246472) (lf 7047028807) (lf 136904835915945) (lf 3482023)) (node (lf 56628003266567) (lf 114912858267791) (lf 16309313747) (lf 16107044888)) (node (lf 96768768688294) (lf 16443416725) (lf 3162371) (lf 12482797626))) (node (node (lf 95118293049483) (lf 4094124061) (lf 106993846205060452603936802) (lf 3539279)) (node (lf 102814874558603) (lf 58829174317131) (lf 15772442827) (lf 3539321)) (node (lf 15637815465) (lf 62128917192777) (lf 1117027414004498612) (lf 136349911810076)) (node (lf 97318524493969) (lf 15101272277) (lf 3375377) (lf 1876163))) (node (node (lf 113811198697611) (lf 581699) (lf 1892455) (lf 3318163)) (node (lf 14832607389) (lf 129206509461643) (lf 1067481769849749676) (lf 3539327)) (node (lf 8633913991695816810658) (lf 132506252353737) (lf 16712106216) (lf 16643981342)) (node (lf 11289668610479358230546) (lf 121510733439131) (lf 3522847) (lf 133054732320846))) (node (node (lf 3422724115) (lf 1745101) (lf 127008761233574) (lf 3539303)) (node (lf 1368227) (lf 14027432077) (lf 1990771) (lf 136349106503696)) (node (lf 15906349229) (lf 16309248211) (lf 1711438234930348092) (lf 16241680498)) (node (lf 12685058227) (lf 123709890978005) (lf 3244337) (lf 15435874405))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e3a411c37f0755 0xc4a412c6f30362 0x11a2413c335082e 0x11aa414c25f04ca) (w 0xa0a415c0f701fa 0xab4192482d8562 0x151c234482f8652 0x20ce36a86769063)) (q (w 0x1ff241ac6d50ba9 0x1c6a41bc7f50906 0xee438f48398772 0x18241dc81f0ff2) (w 0x20e43fa483d8052 0x1aec35c4839902a 0x1ae435d869a907f 0x210e15883cc9083))) (q (q (w 0x17ca422c44508ed 0x1aec33245f38daa 0x151c2a946b98d72 0x20d433048478906) (w 0x1642425c0eb1093 0x1982426c5b90da6 0x1b54369484f8daa 0x214e2c8866110a3)) (q (w 0x20cc35a4855885a 0x120c423846910af 0x1b5430648598a8e 0x1bda42dc6610c1b) (w 0x19f242ec811068a 0x2186237885f8b66 0x1644428c8510d69 0x219609e84a890c7)))) (q (q (q (w 0xc9c433c2f51059 0x21ae36a869690d3 0xd4c141486d8da6 0x16dc2ef486f869a) (w 0x170e33585c290e3 0x1642439c5f30d2d 0x16dc36f48758dba 0x176a2efc5df0b22)) (q (w 0x10b243bc5f90d3e 0x2e40744879868a 0x21a6434832890f7 0x21f620a84190e9d) (w 0x21f43f1841d0ea1 0x21fe0a5818e90fb 0x1f9a440c7450e8e 0x11143f34883852a))) (q (q (w 0x11162a285470fda 0x1784300c6c10c01 0x129a442c10703c2 0xc82443c2af08e6) (w 0x222e1a5888985aa 0x164c29882390af9 0x13f417e84f88473 0x6bc24784e8911b)) (q (w 0x19de4358676835f 0x131c241846d09ce 0xa0a447c5470b26 0xab414b88918696) (w 0x225643b80e89127 0x11e244bc49709f1 0x1b243314899824e 0x16e4362489b8d8e))))) (q (q (q (q (w 0x227633586688b73 0x18f231dc69f0c75 0x16e42ea463d8cd6 0x2286424842a913f) (w 0x22451c41901ca 0x1b5432848a58182 0x184a453c6610ca3 0x1b2430748a98b6a)) (q (w 0x1962456c5d71157 0x22943d248a99152 0x22452c7a10ece 0x2fc3b6c7b70eda) (w 0x1b12061c8a50186 0x1eec00448a58ca2 0x1d9c00448af8ee2 0x10ac3a847678f42))) (q (q (w 0x9c42d686289163 0xa5419048b38bd6 0x1b6636c8590916b 0x71445bc127033d) (w 0x17e62d985f89173 0x175245dc3490505 0x16dc35145d590d6 0x1a7c36d48bd89da)) (q (w 0x23062db85fc917f 0x1b1a461c1530341 0x16d42ee48c58d92 0x231e09e81188b6b) (w 0x9c2464c1b90231 0x16b42f548cb8c3e 0x6f446445ad820e 0x117429b88c68bd7)))) (q (q (q (w 0x231e07f85610ac6 0x972464c5f30cc1 0x16e431a48cd838a 0x234636a8634919f) (w 0x235618c88d38cc2 0xc9a46bc6c90ca5 0x7143ce48d9852a 0x236e2ca8593103e)) (q (w 0xc6446ec63b0bb5 0x165c2c987fc91bf 0x3fc081820c91c3 0xc84015806091c7) (w 0x7fc10648e5864e 0x1004065803291cf 0x95c3c248e985ee 0x9543a348eb8e8a))) (q (q (w 0x17aa476c8eb04b2 0x17ae471812711ce 0x238e3c5841f0e89 0x692477c12708f9) (w 0x9b423f48f1824e 0x10743f748f384ce 0x120c23648f58ebe 0x23e63ab875b11ef)) (q (w 0x23ee3af841f0fc1 0x23e447ec67709d9 0x23e63ab875b0906 0x1d8e3b187890011) (w 0x1dae3da876b0011 0x23fe3fa84190ead 0x24063ae843d0eb1 0x1fec481c43d0fed)))))) (q (q (q (q (q (w 0x1fca482c9010832 0x1d0a483c7550832 0x23e23b8c7710832 0x1f8a47cc75f0a8e) (w 0x682484c7330156 0x3aa485c05f02b6 0x243612c819110ee 0x129a094c0ff0251)) (q (w 0x243e27d84f90566 0x2446101851b03d1 0x244e09181bd0345 0x1eac3ab80a90e6d) (w 0x177433586dc922b 0x1b762ef80ea8bbb 0x245e22c845d0abd 0x246615882b509f9))) (q (q (w 0xca415882f506d9 0x16cc34e491b864e 0x1ccc1f987e28b67 0x116c17e84e08d3b) (w 0x9ec13f836c923b 0x248636a8686923f 0x52c11149238d6a 0x21cc2744925847e)) (q (w 0x1aa635d86a8924f 0x1a92343c86b0d0d 0x248436249298daa 0x24b649486969257) (w 0x15622dcc5b90d49 0x1a1c25b46a58d6a 0x116c26f468789d6 0x24c6360859e925f)))) (q (q (q (w 0x24ce08380030bc2 0x1a9a49ac5290ebd 0x24a435a46a78d92 0x16842cf8002926f) (w 0x10be1dc842e8b3f 0x15f22d0c8c50d31 0x1b242fa49398a4e 0x97249ec60f1277)) (q (w 0x43c0e8893f84a6 0x52c3ce4941821a 0xd4414149438f66 0x16de2db8614928b) (w 0x15fa30ac23f0e61 0x251e2c383f9047e 0x112608284570891 0x15f24a4c60d0d89))) (q (q (w 0x6c4276494b898a 0x18d24a6c587068a 0x10643a6463590d6 0x107c3a8486b882e) (w 0x1c52435c86b0fa6 0x63a4a7c7030832 0x161c3c78825124e 0x10643a549278b1e)) (q (w 0x1dc63b88009115e 0x17824a8c1c50eb5 0x254e08386450d82 0x25563c784190e89) (w 0x255e3fb84190eb1 0x1844346c69f0d19 0x5cc0bb81a092b3 0x257609c81a092b7))))) (q (q (q (q (w 0x1a224afc14b096d 0x256425a49618d92 0x183c11149598446 0x87a307c5af046a) (w 0x21cc0c749638b6e 0x24ee49d868890e7 0x25962c784b9031e 0x19124b3c4c509ed)) (q (w 0x25a630f86458d82 0x187c318c6c10c61 0x10e24b5c2710596 0x131c2c0496d86aa) (w 0x12e4187846e92df 0x16bc2d886890cf6 0x52c0c985f50bee 0x16be2c7858b087a))) (q (q (w 0x19ea2d8c4c709d5 0xa54194467b8d76 0x25c620082828d13 0x25ce1df83ff0871) (w 0x129a4bac28f0641 0x25de27b84fb027e 0x25e61df83c30505 0x25c24bdc3cb0505)) (q (w 0x163c4ac497d87fe 0x25fe18e83aa92b3 0x260624085270ab9 0x11b24c1c4810ac5) (w 0x162c2c384ed0cee 0x261e0ae81a4930b 0xc8245dc34f1175 0x22f42fe498986aa)))) (q (q (q (w 0x1c3c38380088bfb 0xc498861e8e0f 0x4c007861f84e2 0x284051808f0116) (w 0x22f61af82828e1f 0x41a498c14b12b1 0xfcc2c048b39166 0x111a4c5c587098e)) (q (w 0x9fc208444788ae 0xbc194440f881e 0x263633586a08823 0x1f24c7c2db0641) (w 0x6824c8c2fb0606 0x212421449938386 0x88a4cbc0e7132b 0x11d42244999847e))) (q (q (w 0x266e36485d688eb 0x155a4cec1270419 0x14a4428c59110a2 0x214c214499f8a8a) (w 0xf4c46b86d690a7 0x165c1f689a18b22 0xb1430f49a3882a 0xc0426f42bd857a)) (q (w 0x12e410e851489bf 0xea41d383a0843b 0xc5c4698426934b 0x131c25949a7866a) (w 0x2e412b80e69353 0x266e4cd86529357 0x26b605c83d71356 0x26be0d3848109f9))))))) (q (q (q (q (q (q (w 0x22f24bdc3c912f5 0x2ac1eb48bd86b6 0x137a4d9c2c31363 0x26d627e84f702f6) (w 0x26de2b585650701 0x39a4dcc8490859 0xf5a4ddc2570152 0x25740d249bd87da)) (q (w 0xbc013832492bb 0x27064538428937f 0x17762c885dd01d1 0x139a334c98d0cd1) (w 0xc4a4c6c485067e 0x39a4e1c42d11a6 0xee421449c59372 0x272619a8798938f))) (q (q (w 0x16424e5c1390251 0xfe442949cd8dae 0x27461f68852939f 0x164436386c90dad) (w 0x9c236bc57b0d8f 0x22fc33e46298c52 0x104075467d8b22 0x1b4c4278426917f)) (q (w 0x139c33b8468909f 0x211c42084e693a7 0x1ca24eac4831083 0xcac21c49d7847e) (w 0x276e11f822093b3 0x27762738669084d 0x11e24efc1d104b9 0xa5c1d549e1824a)))) (q (q (q (w 0x27961d683aa93c7 0x10e24f3c3c50ac1 0x218c42349e9878a 0x27b6094820c93d7) (w 0x27824f7c1e711d9 0x229c21549e1893e 0x27ce1ca856093e3 0x27d618082fd0871)) (q (w 0xd9a436c86d0b21 0x20c24fbc43901e6 0x188c13848318906 0x27e62d0857a8c47) (w 0x219423f49fb89ce 0x125c2ae486588ee 0x27fe330842a93fb 0x27fa500c0b90449))) (q (q (w 0x1644369c6d30daa 0x1292501c3ed0dab 0x281e2b18a05827a 0xf5a504c5270af5) (w 0xf341d54a0b8172 0x189e3138270941b 0x2832507c41d0b21 0x1ae42a94a11850a)) (q (w 0x11bc09884948d73 0xf144f1413188d2 0x213e4278590892b 0x12c18b88d30855) (w 0x28560e986e89427 0x10b24b4c96904e1 0x19ac32c48d591aa 0x151c4f587988cb3))))) (q (q (q (q (w 0xd544bb49eb8f2a 0x1e544188798942f 0xfb43698a0e9433 0x283e11a825c8da7) (w 0x10b24ccc1431331 0xa541d54a1b8656 0x287e08d846a943b 0x3a402580f30dd1)) (q (w 0x194e32986c90bae 0x2ac510c04b01d1 0x289602586dc9447 0x237e02588df01d1) (w 0x1122513c04b0dd1 0x4ec00a444984da 0x11d613384748277 0x7a2223c105088d))) (q (q (w 0x117429e41e98206 0x150622e85408a7b 0xe02225c1050895 0x4040af438184d6) (w 0x58e080816282bf 0xb820b0c10102c1 0x116444342e184d2 0xa5e1338296910f)) (q (w 0x150a29fc45d0a7d 0x9a4171454388ba 0x219e134886685c7 0x12a2252c4590949) (w 0x116c27044a988b2 0x137622d84dc89c3 0x2442253c459094d 0x9ac4db49118206)))) (q (q (q (w 0x54607c8150936f 0x1242423c599108d 0x97c146449188a2 0xb3e13082ce851b) (w 0xb2a166c2610599 0x114424942cb84c2 0x14ce22a85328927 0x77a0f0c0fb03c1)) (q (w 0x114c26a41df81f6 0xdde131837689ab 0x53a1bcc26306f1 0x3dc090414f81f2) (w 0xa2e12f828a8243 0x10fa220c0fd0881 0x3f4221443f81fa 0x26ae20e89aa8887))) (q (q (w 0x21e24dec4151379 0x16640d748798b3a 0x224e1338892835f 0x221242cc59910b1) (w 0x16744d3488581f6 0x22064768880934f 0xaf2474c40b11d1 0x105c4e142bd84c2)) (q (w 0x274620a89d09387 0x27724e2c4191389 0x107c46f49dd8b3a 0x23e647c875691bf) (w 0xa369c4190da5 0x16ac00145a98b52 0x168e2d180028b57 0xa2d2c5a50005)))))) (q (q (q (q (q (w 0x16ec00640038b4e 0x862de8020801b 0x41a2d3c5e1020d 0x179408345bb8bc6) (w 0x17862f381068b7b 0x7f2083c5e9020d 0x182c0fe45e38c12 0x1796310827083fb)) (q (w 0xaaa138c62504e1 0x197421042ab8c5e 0x179e36f85908843 0x173a2c8c6db0b21) (w 0x1b2401045cf8d92 0x172e35d85ca8043 0xaaa006c6bb0019 0x1a7c2e042ab8d76))) (q (q (w 0x174633585d08b83 0x17322e2c61d0b89 0x18742e945cd8c3a 0x7f630e81fc8ba7) (w 0x168a2f4c6c10cdd 0x1b0c2dd45a38d86 0x179636185e48b77 0x191a304c6b30ce1)) (q (w 0x1acc2d2460b8d66 0x16f635985bc8b4b 0x1a4230ec6b30c45 0x1a5400146218d2a) (w 0x178634a85e08007 0x192a138c69504e1 0x197c2d446238cbe 0x189632f86268b53)))) (q (q (q (w 0x181a2f8c61b0be1 0x186c2d546078c36 0x3fe07f80088b57 0x22085c10b0011) (w 0x4040044105820a 0x40e08180088203 0x22084c1090011 0x1d0c004461b8ee6)) (q (w 0x18be3bb80088c4f 0x22323c77f0011 0x1c9c004464b8efa 0x197e3c180088cbb) (w 0x22335c7790011 0x1408c40098dce 0x4663b48118800b 0x10fa220c2650881))) (q (q (w 0x994221443f84ca 0x110622784408887 0x110a21fc44f087d 0x9b42234443889e) (w 0x112e22b844a8cdf 0x412338c13d110d 0x1ef430d410584da 0x4663df81188c37)) (q (w 0x18ba313c74b0c4d 0x1f2c323462f8f86 0x192e3e4864a8c8f 0x197a32ec72d0cb9) (w 0x1f14335465f8f9e 0x2637680088cd7 0x269a348c2551249 0x10744d64695882e))))) (q (q (q (q (w 0x1ace18188e88d3f 0x1b4a35dc59713a1 0xa1419046c18b2e 0x1b2626384e68d87) (w 0x1b4e2b287970906 0x13f236dc8d70c6d 0x24bc0bd810d094e 0x276a373c9770dbf)) (q (w 0xf242b046ed8166 0x1e642628a168e4f 0x2734362898b0b02 0x8fc11088ab0c1a) (w 0xfac20487290166 0x1e543ce85470f26 0x1a8c43889aa8e5b 0x1e6436987450e87))) (q (q (w 0x1cb421c896d0656 0x1e542b287970f3a 0x278c4f7856103ae 0x1e343c98283077e) (w 0x111c2b487850a4a 0x1e72396c5650f12 0xa0c39685930e4e 0x23b2393c7890f26)) (q (w 0x10743a2472d8ad2 0x139c34b884d0ed3 0x25b43cc8483098e 0x164c195872d13c6) (w 0xe743ce84390a8e 0x1e5439383990a6a 0x1e343c487930506 0x1ca2393c5650f2e)))) (q (q (q (w 0x1dde1f9877381e2 0x1e4c141837d0e4d 0x40a393c5670f12 0x1b4c3cc4779800a) (w 0x1dca369c32b06b6 0x1da44e688ab0dda 0x14942b481d70f0a 0x15943c68789088e)) (q (w 0x1df63ca85470e5a 0xaec16183230f15 0x2e407483d90082 0x2cc394477f8e8a) (w 0x1e0e1f5840b07aa 0x1e0c21c83a30efd 0x16cc2da86590da6 0x15943cb859110ea))) (q (q (w 0x1da41b7879d0a8e 0x1e743be85690f0a 0x1cb43c687270f2a 0xc0427d46d393ce) (w 0x164c4f3879c8efb 0xa8c45946d38da6 0xe3c0b481330eff 0x139c27485550aa6)) (q (w 0x20fc06a80d70446 0x1b2c2e985b70b66 0x131c2bf86d10d9a 0x1e6411f80b30906) (w 0x102c17d89b50e52 0x1e1c3c8879307d6 0x151c3cb82e50ec2 0x10e41a489e282d3)))))))) (q (q (q (q (q (q (q (w 0x7ac2538169071f 0x1cb42a18785021e 0x9fc3ca87890ad2 0x1e7429385650e4e) (w 0x27ac20d878a82d3 0x27aa3dec35b0692 0x1efe1d6878d0ed2 0x1f0e244848b1165)) (q (w 0x15ec2a9823d07e2 0x213446286b50afa 0x13143b48547139a 0x23b43de87bf12ee) (w 0x15a42a1878503d6 0x1e4c3ce8169075a 0x1e543b087870f22 0x1e3439382e504fe))) (q (q (w 0x18120b4c6d30a4e 0xfc60f083790c46 0x1fc32887830716 0x354376876903e2) (w 0x1b4436285d30b6e 0x1ca4059823f0afe 0xe3c3c683eb0816 0x1c9c27f87890e5a)) (q (w 0x15a43c286d30a4e 0x1b4c28c8169078a 0x5a643684ea80ff 0x1e720f8c217096d) (w 0x161c4dd42178b26 0xf5c2578582871f 0x22ac46b88c50446 0x175c1c787448a87)))) (q (q (q (w 0x1ca4059823f0a86 0x149c3cb83eb0816 0x27a43c285890b0e 0x16543cc835b0ad2) (w 0xe3e3938565042e 0x1fa302c99b01d1 0x1fe3c686d3071e 0xd6c1c7c5950f31)) (q (w 0x1fe2b3807e8da7 0xc6c393c8dd01d1 0x1ca402580ab0e5b 0x1e0e07980f10dd2) (w 0xb8a3dec0e90e89 0xc9c19087bf8056 0x23a650e878a910f 0x13dc27e817b125d))) (q (q (w 0x26a43468590924b 0x15ea4c5c7970f32 0x1d123bbc6c50eee 0xb0c3c283eb0d3e) (w 0x26b645283d6934f 0x8fc1f980b30b02 0x276e142886493a3 0x21c44f7c9ab0e89)) (q (w 0xeac14283130c7e 0xefc21c832b06fa 0x1e5c3c582c3134e 0x1e243c982830aca) (w 0x159c3c685690f0a 0x285e1be8a1c934f 0xa0c03f89a7077e 0x23a24d3c7890f26))))) (q (q (q (q (w 0x269c1be841b077e 0xa0c03f85670f1a 0xc5a474c7890f26 0x269e1958363144e) (w 0x26ca513c3f31365 0xfac3a280ab0ca6 0x19d2329c40b0e52 0x15f2514c4410b56)) (q (w 0x28b62758a2b8b42 0xaec16188b50f15 0x28c60028762945f 0x12c19c8727062d) (w 0x1dca519c0b90e4f 0x1e2c26382c313a2 0x23a41ad83490f32 0x15a43c285650f2e))) (q (q (w 0x159451787968ee7 0x1a7a3b9c77300fe 0x3c43a2872907e6 0x1dce2b487850ee6) (w 0x5a251ac4971369 0x4e41064169898e 0x28e62b3878c946f 0x1da43c647738ee6)) (q (w 0x1dce3b985671477 0x1e642c98a350f39 0x1fc2b287930b2a 0x28f63b988e90da6) (w 0x28fe2c983c50f39 0x23a43698a3d0872 0x16d407346d38ee6 0x139a51ec8750ee7)))) (q (q (q (w 0x23142bf4a418b42 0x18e635486389487 0x11e02382890631 0xf5c15ec3750579) (w 0x19e2522c41b07aa 0x28642bd8a47918a 0xf5250cc43d098e 0x233c1894a49914a)) (q (w 0x233e26382c30af6 0x233a521ca430bad 0x1e243cb844b13b6 0x1e6c3ce85290f26) (w 0x29242bf48cf8f32 0x21324edc23f0166 0x8fc2bf86c511da 0x15b43c24a4b8f0a))) (q (q (w 0x14a450c4a4d8f2e 0x292a50cc7950f32 0xa1450c87970ada 0x293e29485450756) (w 0x294607983390dd1 0x1b4c476856d119e 0x131c52648cf8f32 0x29362bf857b047e)) (q (w 0x28743c588cf1099 0x29343628545149e 0x1e6c3ce85290f32 0xe5c3b483eb0da6) (w 0x1e3420487290726 0x1e243c9828307fe 0x137c08684a6919f 0x1e12527c977124a)))))) (q (q (q (q (q (w 0x293c529c56d13de 0x13142bd86d110e2 0xfac4f1835512ee 0xffc3c68393072e) (w 0x1b4c3cd879d0a52 0x233c3c487930506 0x143c256857a919f 0x292a527c8c507a6)) (q (w 0xc6a525c5290a8a 0x195c0258a558c76 0x1d140798a270dd2 0x292c2b687970586) (w 0x28741d5878b050a 0xe4c1cb83eb119e 0xffc3c684090e52 0xa0c369879b0f3a))) (q (q (w 0x1e343b487890f26 0x1e243c9828307fe 0xa0c1cb839d0ac2 0xf523b4c7890f26) (w 0x233e2bf86ed0a16 0x273436288ab11ae 0x295e059823f109a 0x296627386350625)) (q (w 0x1d1252dc2330ae1 0x123c4594a5d81ce 0x123c0b688b294bf 0x13ac2be8239091a) (w 0x298634b86c509ce 0x1d8a531c6250d05 0x248c4d44a658056 0x248e294843d108e)))) (q (q (q (w 0x269a533c37b13c5 0x2882534c8750c7a 0xd8c37489a711ba 0x15b41f98a4a94d7) (w 0x18ec18a82c30f2e 0x12c05580e50bb6 0x3c437487290e8a 0x1e2c1d5828501e6)) (q (w 0x1e5c1f98a18862b 0x2ac51e88ed0ada 0x151407887290e8a 0x25b41d58285143a) (w 0xc5621c832b062a 0xb0c51386db134d 0x269e476856d0f2e 0xd9c3948745144a))) (q (q (w 0x151407980f10dd2 0x1e6c3b4879d0872 0x293250cc78b0da6 0x2ac29483f31492) (w 0x1e6407887290e8a 0xc541b78a1912da 0x1da4369879b0f3a 0x1d140548a20862b)) (q (w 0x3cc07886e90e52 0x179c524c8711433 0x15f2536c5451497 0x213436280f113ae) (w 0x1e2c4b68799098e 0x1e14476852914da 0x1e342b5856f0f2e 0x1e742a28769062a))))) (q (q (q (q (w 0x276a18ac6d30f36 0x134445949d787e6 0xefc18a44d189a6 0xc563c487930506) (w 0x10f44e949db9476 0x1e643ca84c70906 0xa14471896d143a 0x10e4195837b0756)) (q (w 0x15ac3cb83bf0a8a 0x1e6c3ce831513b6 0x1e243c982830da6 0x149c2b043158ed2) (w 0x21b643684e693b7 0x289c536c99b01c9 0x1bb44a4857e94df 0x14361f9850d0a06))) (q (q (w 0x1d12376c5490f29 0xd9c0788729134e 0x27da4d3c78b01e6 0x1e243c982830792) (w 0x1e2a4fbc3150ed2 0xf2421c89a71496 0x1da43c487930506 0x125c2b14a4b862a)) (q (w 0x1e542a48a4a94e3 0x1e6c2b6878514e2 0xa0c1e489f70da6 0x292e18a87890f26) (w 0x1e52534ca690e89 0xb0c534854914e2 0x1e6c4fb8a4b0f2e 0x10e44d3878b0da6)))) (q (q (q (w 0x1e243c982830792 0x27ea4d3c3150ed2 0x15841f984810a4e 0x131c07887290ac6) (w 0x23b4525c56d0f2e 0x276c4eb4a698656 0xfcc11f8a570a1a 0xf24539c0f10e52)) (q (w 0xfcc05988ce94eb 0x29d45258784919f 0xf243cc8a690656 0x1b4c3cd89a712da) (w 0xa0c1e487690872 0x269e18a87890f26 0x158c43a84970dd9 0x1e2c4fb8a190b6a))) (q (q (w 0x1e4c14183c911da 0x1b4c3cd83150f12 0x269c3c6856f0f0a 0x27de51584e68ddb) (w 0x158411f84810a4e 0x131c07887290ac6 0x1e14376896d0f32 0x1e342b5856f0f2e)) (q (w 0x1da421c832b134e 0x1e4c14183150792 0x260c4e946ed8f12 0xeac3ca8285087a) (w 0x1e5c263837b143a 0x10e4195858b0ad6 0x28ec1e4896d0f32 0x1da418a86ed11c6))))))) (q (q (q (q (q (q (w 0x1e6c3c487930506 0xfcc1ea43158da6 0xe044f146ed8156 0x1d1451186e88ed3) (w 0x15142f380f310e2 0xc4a4d3c0f10e52 0x131c142877711a2 0x1e4c3cc88650672)) (q (w 0x1b4c3cd85290586 0x2ac53647778f3a 0x1ca43a2804b144e 0x1ddc1ad84390816) (w 0x1ba43cb844b0ed2 0x1e2447680f30ada 0x1b4c3c5831504fe 0x1e343c589a70f1a))) (q (q (w 0x1da6369879b0f3a 0xde23bbc48109ed 0x18b4326828d04de 0x2c00c80850b56) (w 0x193641383d307ae 0xde24d3c7931461 0xb0c4d0496992d2 0xa36005828c9343)) (q (w 0x1242427c335109d 0x21442a98137826e 0xcdc50a84fa8923 0x151443a48518656) (w 0x13b40998554942b 0x131c2bd4a23891e 0x292e1dc87089463 0xdbc1d54a69885a)))) (q (q (q (w 0x29d61e98a6d850a 0xcd450a889d14d1 0xe041d54a698f3a 0x15fc0b784d494ef) (w 0x126423b416f8af6 0x292c3ce4a798526 0x15ec240896694f7 0x20fc2948a7d8aa6)) (q (w 0x15144e688c50db2 0x285444e84270656 0x29a43cc879d14f6 0x29a621f8510942b) (w 0x1ba250ac3ed1429 0x11da53fc33701da 0x15943cb4a818526 0x2a1632483789507))) (q (q (w 0x2a1e27d82b309f1 0xa3618b828d0625 0x1e5c161864d0d29 0x198446886510aca) (w 0xcd442784270a8e 0x1e6c3ce87610f0e 0x13f2326ca7b142a 0xe242bd4a8983a6)) (q (w 0x29ec4294389898a 0x2c0428a289517 0xf5c1e984b30032 0x19444908313062e) (w 0xb0c213866111a2 0x2a3644e84289453 0x25a41c48a8f8d9e 0x1e441eb83d3010a))))) (q (q (q (q (w 0x24921c4c9c10f0e 0xe2224cc2790932 0x13145148331065a 0xb0c53d87610f0e) (w 0x1e742a385650f2e 0xe2650a879b1516 0x18ac1bc826f0519 0x21400185a30c92)) (q (w 0xf5c1e980190016 0x23443288313062e 0x2144146c4270cc2 0x15943cb82c30712) (w 0x19343cc8a8b0a8e 0x1e743b0878714f6 0xe261f68a150f36 0x12422d1c5670f35))) (q (q (w 0x179434086d9107e 0x1244198842c8923 0x4dc2ab464d8a52 0x4de2f286810aa6) (w 0x134c275816d0af9 0x10fc28881ed020e 0x154c24686250ce6 0x1aa4294899f1446)) (q (w 0x273446286d9107e 0x912340c5910b66 0x15f453081f502da 0xdda428c529133e) (w 0xdde288850f010e 0x124e0c0c10ec5 0x1e443264a15849e 0x138c43a889d0f0e)))) (q (q (q (w 0x1e343ce85a308be 0x19361fa83f70712 0x28a61fc8a7f0e51 0xc64189801b059d) (w 0x28a41bb8463087a 0x187446586330c8a 0x1e4429485530912 0x1b6441f86a90f0e)) (q (w 0xfd41fb88750c7a 0xcc419a84911453 0xfd41fb87870f22 0x28a43ca44918a52) (w 0x159c3cd879d0c9a 0x13aa326c3890f1a 0x1874263861710a2 0x1e64423848d0d02))) (q (q (w 0x14a42a984910c9a 0xfdc1fa85670f36 0x1d843c3879107f2 0x21341c4878d0f3a) (w 0x273446286d9107e 0x168a248c5910b66 0x1e7424885a38a8a 0x1e7452583890f1a)) (q (w 0xbc417484b28923 0x1246248885285d3 0x124230bca8f0afd 0xe243c6879d0b46) (w 0x1894349816e8713 0x12462b5878c82df 0xe222d1c5291461 0x11e21c4c79d1496)))))) (q (q (q (q (q (w 0x11a2326c47f055e 0x228407346818eee 0x7c60f883d68d27 0x10e41af835b0629) (w 0x9ec1498a768eef 0x1da4200877690a3 0x15bc3c24769862a 0x28a643a85b51432)) (q (w 0x1e3c3ce879b0a8a 0x20fc53e4a318712 0x28842eb85d9118a 0x28c43c683f30156) (w 0x3c437487290e8a 0x1e6c294854501e6 0xeb418a835b0f3a 0xc241c4878f0ed2))) (q (q (w 0x3c451484128ed3 0x9e413d83c30eee 0x15141c4878f0ed2 0x29323b4c79d0f36) (w 0x1e34078872907e6 0x273446285291462 0x1e742a287690f32 0x1da61c4878f0f36)) (q (w 0x1bb2514c0f10825 0x28841b785d711ae 0x1e3415680ab0756 0x1b4c1e185670872) (w 0x28c42b384129463 0x3cc39487450dd2 0x1b4c13c827b01e2 0xe261c4878f0ed2)))) (q (q (q (w 0xc5a3b4c1e70419 0x10141414a3191ba 0x149c2af4407880e 0x16f42f7815094c3) (w 0x29fe157856294fb 0x124a545c6311195 0x15d42594a6394c6 0x2a4e44d85809523)) (q (w 0x2a561fc823f0856 0xcd454bca350f31 0x1ca254cc7930656 0x53c14c8a95080e) (w 0x1a142f782c70926 0x16b42de89a9096a 0x4d40b6852d0a02 0x139c275857b0b02))) (q (q (w 0x1e443c98789098e 0x16cc33089210ec2 0x10ac33188c50cce 0x1284141449387d6) (w 0xf1c1e082828d0b 0x2a7624e84769537 0x1502540c49d1501 0xbec4164a9f8406)) (q (w 0x12842b1482d872e 0x2a8e26b84f69543 0x1582552c49d0ac5 0x260c2734aa78a82) (w 0x2aae42686971553 0x3b4374804b01d5 0x298a556c6a310e2 0x139c27582a9026a))))) (q (q (q (q (w 0xfd41fb8729155a 0x1e44215842d07f2 0xcd422f854b0f0e 0x16cc55441358712) (w 0x1e6419a81350cce 0x1e64263838914e2 0x11da09ac38914e2 0x4d41c48497074e)) (q (w 0xaa63cb87890896 0x270c15d89c107d1 0x1ca423b82850746 0x1e142738a950902) (w 0x10b4333856f0b66 0xaa43cc8335098e 0x1e242258135075a 0x1442cf41358f2e))) (q (q (w 0x14636e8a3d0106 0x1b7451e83110439 0x258436c86a9087a 0xeac1b78549139a) (w 0x158c2408469050a 0x10f41c4856f0f0a 0x1e542a486d90cf6 0x1e5c3cd878f026a)) (q (w 0x14b40ed8510843b 0x1e442f885ad029e 0x14ac2bd414f8ec2 0x121c0a7862907ea) (w 0x12d427384eb02ce 0x131c16382bf131a 0x1e443cc898b066a 0x1b1434b843d0f0e)))) (q (q (q (w 0x258436c86a9109a 0x53e3cb8549139a 0x4c41858a9106ed 0x189446586830c8a) (w 0x214c198832d07ea 0x2134330843d085a 0x258436c86a90cf6 0x8741d68549139a)) (q (w 0x4d43ca814f09c6 0xe242a587870f22 0x1d143c7878d0f36 0x2aaa098c4910f2e) (w 0x29c43cc8493098e 0xe242a5845f1532 0x14209ac7970f36 0xcc423488cb0512))) (q (q (w 0x10ac295848105ca 0x143c28a85630506 0x2a844f1836f0726 0x1b64330867b0d52) (w 0x152421e814f109a 0x1e4c3c481350f2a 0xc243b087870f22 0xfac3cb879b0712)) (q (w 0x21342498a9680a3 0x117c54c84270cc2 0xfac3cb83890a96 0x1e243c9882d075a) (w 0x1e542a48852826b 0x1441d68135029f 0x124409883eb0f36 0x1463a2878f0f1a))))))))) (q (q (q (q (q (q (q (q (w 0x1e62098c49f0ac5 0x4d624084a109ce 0x1a8a0b3c2b30ac5 0x158c24084e71492) (w 0x1e5c263856f0f0a 0x10e43cc832b0922 0x1e3402883890eee 0x29442638134843b)) (q (w 0x1e5c2b18aa10f32 0x1e6c2a4884d0d2e 0x100418a8aa50f2a 0xe24028878d043a) (w 0x143a09ac78d0ad6 0xe2210ec6d90d52 0x1460288135078a 0xf441d58285104d))) (q (q (w 0x2604273413586de 0x231433385b30af6 0x14ec2b042a98cc6 0xcb610285408623) (w 0x1a4a249c0a51479 0x1e6419a87450172 0x1441f6838914e2 0x17c62b687850f1e)) (q (w 0xdbc3cc8aa113c5 0x2e450183d5066a 0x152443a86590e8a 0x15b43c285f10f2a) (w 0xe24184878907da 0x17c63c7879b00a2 0x1a0e13d827f0629 0x1e6c2b68a730f09)))) (q (q (q (w 0x17c62f8838900a2 0x1dde252810f0a81 0xcd4263850713f5 0x268416187991316) (w 0x1e5c3cd805107da 0x74266861e8a0f 0x12e42598289050e 0x125c3ca843d08d2)) (q (w 0x19ec4b089bd0a0e 0x27341b883750cb2 0x1e444d088750db2 0x1e6c1c487610f0e) (w 0x1441f687970586 0x24844d4401d8902 0x27ec34b85010a0f 0x1e6419a84c709ce))) (q (q (w 0x742a48795092e 0xb0c3cd83890902 0x7602883ed0f2e 0x74280c5630711) (w 0xf4a30fc5f10f1e 0x296209ac3d7026a 0x29dc4f482850656 0x125c3cc84c70ca6)) (q (w 0x2a942b183150902 0x17c43cb82c3079e 0x187c341838900a2 0x209e1428a768ca7) (w 0x19ec413898308d1 0x1e542a4843d0db2 0x1e5c3cd83cf0ca6 0x1a0c1c480510be2))))) (q (q (q (q (w 0xdc415e45f18c3e 0x17c41d686ba857b 0x7d4048461f80a2 0x1d1405580a3013e) (w 0x140c507857e8123 0x2314330865107a6 0xfb419a84270cc6 0xf4452e4653834e)) (q (w 0x260605c874487a3 0xf441ea856d0f0a 0x16cc276865307a3 0x198433388710ca2) (w 0x1e6419a84270cda 0xeb4240801d092e 0x1e6c30f805107da 0x24200ec5f10712))) (q (q (w 0x15fc2e388cb0542 0xdc41ba80030b3e 0xf4c00580190a06 0x23141898317137a) (w 0x198c2e688d10ca2 0x1e44213866d0cc2 0x661f687610f0e 0xcdc3cc8a890dd1)) (q (w 0x1e6a048c32b066a 0x294a00cc3ad0032 0xeb4213866d10e2 0x24400c82c30f2e) (w 0xb94384801d07da 0x187c3c487931536 0x6602885f10712 0x139c350889d0859)))) (q (q (q (w 0x10a445383d6803b 0x6600c878e8543 0xeb4281c6bb0f1d 0x1e543cd85490be2) (w 0x2a8a00cc0510032 0xf1400c4051917a 0x159400cc3890be2 0x17c629b85608b8f)) (q (w 0xcdc27d81cd0dd1 0x125c4e441cd8656 0x1d843c38795051a 0x194e26389dc8c3f) (w 0x26041eb49c1866a 0x73421386610ca2 0x14940f289a709b6 0xeb41d285690f0a))) (q (q (w 0x187c22f8447039b 0x13fc3c987891536 0x128c2ad82c30032 0xfb424089c10f32) (w 0x187e1c48797075a 0x1d843c380910519 0x1982048c01909fe 0x270421384610a0e)) (q (w 0x14dc0e6428d866a 0x22340e581d1134e 0x1e243c98a9b0032 0xa343cc83ed0712) (w 0xb0c1d683ed0122 0x1e24048845f088e 0xfb41d687970586 0x2463c785c70c3e)))))) (q (q (q (q (q (w 0x1a5c46886510269 0xb0c19a84c709ce 0x14642b0413587da 0x1e24146c9e3039b) (w 0x1e6424b84a10612 0x1e5c1c48019026a 0x19a421541358902 0x24409a8500888f)) (q (w 0x6451c85c70f1e 0x4d61d685030123 0x28e2230c3350d91 0x259a09ac019026a) (w 0x1b14213857b0656 0x149c42683ed0cc2 0x213c3cc849713fa 0xfb409a80910712))) (q (q (w 0x118454145018f1e 0x21343cc86970a07 0x641c48481092e 0xc4a283c78f0122) (w 0x2144b48331053a 0x268426689bd070a 0x15ec2b287970586 0x18f432c855d0a4e)) (q (w 0x1e4442688750d8a 0xe2400c84ff0f0e 0x1e3c1f681350122 0x278a198c5070a02) (w 0x14063cb89a106de 0x1a5c3c785030f31 0x642408091109a 0x12842b285008a07)))) (q (q (q (w 0x6418487890a06 0x1e3c1f681350712 0x4d42b180910662 0x24600c8a390712) (w 0x3bc3a28a330dd1 0x1e143cb84130586 0x9e42b485650872 0xf2c34183cf0da6)) (q (w 0x6404886d30566 0x3be00c8a390712 0x27b209ac24904b9 0xf2c2b1433183ce) (w 0xe2400c80910da6 0x2a843cc40ef81de 0x1b4c1e580ef0a03 0x661c480910032))) (q (q (w 0x110c048c5e90b4d 0xe264c089bc81df 0x1984438865107a2 0x1e1419584270cda) (w 0xa542b682d30642 0x1e242a487951536 0x1e2c1d6879b0f26 0xaec36143d18032)) (q (w 0xeb41e886ba8a07 0x141e11f88ce87a3 0x1d8a1e8c3d10921 0x1e5414a84919112) (w 0x1e343cd86bb0a92 0x1e622e3c0190f16 0x171c195834b0ca6 0x1e2c3c987891536))))) (q (q (q (q (w 0x1e5c24083ad0032 0xcac32945c787a2 0x1e5424b88b50f32 0x2a6c16888530a92) (w 0x643c587930f12 0x1e5c2e38481075a 0x171e3cd878f07a2 0x1d1230fc5490d75)) (q (w 0xa0a329c04110f6 0xa5423b46c389ae 0x643c5814f0d93 0x1e241e8844b075a) (w 0x7c4b5414f8f36 0x1e3c2e3814e87a3 0x171e02087bc829f 0x287414a89f314ed))) (q (q (w 0x1e6c2a487950f7b 0x223621e8468909f 0x22d4467c2850f2a 0x233c1d549678642) (w 0xaec4d1836f143a 0x194c19248cf92ce 0xe22329c0190f16 0x15b43c286530576)) (q (w 0x1e5c43a86590b6a 0x643c588cf0713 0x1e6c36c867b0902 0x72c18889a68cb3) (w 0x1e642638388919f 0x1b142bd84c509ee 0x19642ae8527109a 0x19661ca82828713)))) (q (q (q (w 0x213c1c4832b0da9 0x53c00c878b079e 0x18c416643898f1e 0x125c094484f9196) (w 0x212c215496b8946 0xc84194832b0082 0xa543b182dd0e8a 0x643c585490f2a)) (q (w 0x268e0d3825c9343 0x260c4b382dd0ec5 0x10ac195879b0f2e 0x213436c86610cf6) (w 0x268400c878b0ad6 0x10aa4d0c79b0f1a 0x75c10649bd868a 0x1e3c1c489a09383))) (q (q (w 0x2994193414f829e 0x13aa1c4c295116a 0x14a44f549a18cd2 0x5bc176842a9387) (w 0xa3c53b416f8af6 0x151442942ed84f6 0x27f6294857e9393 0x1e7452589c90f39)) (q (w 0x179431549c98f36 0x53c4e4878e8c57 0x13a24e4c565029f 0x157c12e8481034e) (w 0x1e7411a84c71407 0x149c2c086670b66 0x131c33188c50af6 0x3b43944a338f2e))))))) (q (q (q (q (q (q (w 0x15a43c2823f1473 0x189435785329493 0x272451984288d5f 0x28ba4e4c7990f1e) (w 0x15340f889dd0656 0x2134462857b0b02 0x198433186511242 0x27763cc8429098e)) (q (w 0x27743ca85470d75 0x15943c2878d0f2e 0x53c3c785690ace 0x292437449c99392) (w 0xaa446283450b02 0x15943cb84c70cc6 0x1b444388a5c93bb 0x1ba452489810b02))) (q (q (w 0x15a43c2842b068a 0x1e5c26385670f1a 0xeb43cc89dd0aca 0xe3435749818f3a) (w 0xabc19041f983f2 0x1abe16f8324871b 0x7e62c081f90af5 0x27240a789810f1d)) (q (w 0x1e3c52589c89303 0xbe427b49819302 0xd2c24b88b51393 0x2a6c1d3849093bb) (w 0x2a6c1a587890f26 0x643c587930f12 0xd2c4a244919302 0x28be29a8560928b)))) (q (q (q (w 0xa0c1a884a11249 0x1d144ca887a9467 0x159c192878d0082 0x28cc1a5876305aa) (w 0x15a43c28565145e 0x12443c787930f12 0x643c5814f1302 0x25d61a889748923)) (q (w 0x7e404384af0449 0x10ac1c282a312d2 0x231433083d507ae 0x175c41a88ab11ae) (w 0x1043a280b910f6 0xb942b383250f1a 0x1d8c3c28a3305aa 0x1e443c98569145e))) (q (q (w 0x1e5c3c484ff0f0e 0x1e2c1d6879d0aca 0x28bc51941f98032 0x1e242b281f90696) (w 0x1e7400c878b0f26 0x53c3c78491075a 0x214a0fcc9810f3a 0x9fc1e642e58a8e)) (q (w 0x12460fc854b04f2 0xa5445a87bf064d 0x29262a3884c8f7f 0x10a433087bf0f2a) (w 0x1e3c2b385650922 0x7e400c878b029e 0x27bc3c64491875a 0x21c42b485670f0a))))) (q (q (q (q (w 0x124419584270cda 0x12461d6814f0f1e 0x28741c4837d1289 0x194a4f7c7930f12) (w 0x13142c081f10576 0x1e4c215832b12ee 0x27344b088d70a96 0x1e542a385e710e2)) (q (w 0x9e4147888683e3 0x1b1421581f10656 0x1e343cb884d0cc2 0x15a42b385650f0a) (w 0x1e2c4f787950a8e 0xbe436f41f18032 0x1b7e4e489248ca7 0xca2329c65312ed))) (q (q (w 0xabc49249c98576 0x9e42b38565110e 0x12440f8435186a2 0x7e44c0814f0f1e) (w 0x7c630181de829f 0x12041c4832b0039 0x26341e8401d8d92 0x262c4b085b3096a)) (q (w 0x152421e89cd0b22 0x131c00c87870f22 0x22fa0fcc7970f32 0xf94351832910e2) (w 0xeb421283ab09ce 0xa54364801d0902 0x643c5814f0f1e 0x12dc00d80e8803b)))) (q (q (q (w 0x1e5200dc14d016e 0x1e6426381f9003a 0x15ac3cb83f707ea 0x1e3c0a783ed0f1a) (w 0x7e624b86c8803b 0x15142a4879d0f2a 0x11a4240892487a3 0xc9c192828505a2)) (q (w 0x109402086dc884b 0xcac0fc8795087a 0x213433d8661085a 0x741e887970db2) (w 0xfb43c6856b0896 0x1e6c3c4878f029e 0x12ca248c0190f16 0x18c421e801b0596))) (q (q (w 0x13dc4658137098a 0x10b424082a50656 0x20fc43886610aa6 0x1b642f3884d12c2) (w 0x1e7429484e3139a 0xfd43c387910922 0x1e5c2b7878507ee 0x15ac225801d07a2)) (q (w 0x1e3c0a783ed0f1a 0x643c5879b0f12 0xdec4bf83e88037 0x294212834b1466) (w 0x19ec36e8a3d0082 0x7e43ca843d0db2 0x112c1e887970f26 0x1e2c3cd87890ad6)))))) (q (q (q (q (q (w 0x6c1d68a7b0032 0x15ac225801d07d6 0x1e3c0a783ed0f1a 0x159c3a2879b0f12) (w 0x53c3c783ed0f1a 0x11dc15a88648037 0x4de35c842c803b 0x2a720a7c33f091a)) (q (w 0x2942e342918522 0x10962d984e687a3 0x21e4248c66909d9 0x15a43cd45c7868a) (w 0x22fe078801a8d73 0x219419082d30895 0x25dc4e1497f84f2 0x22ec1e282950f3a))) (q (q (w 0x643c5801b0d06 0x26061d687890f26 0x22ec4f5829512fd 0x643c5801b0d06) (w 0x25fe3ce87890f26 0xbe427d807711c9 0x1b5a4c5c3270642 0x25fc4c58981098a)) (q (w 0x25e43ce85450a52 0x1a0c45d83c50786 0x1e4c00c878b0036 0x1e341f984ff0f12) (w 0x25fe1d688bf0e52 0x168c4b389830f39 0x19ec462856d0f2e 0x295c36c89cd0f0a)))) (q (q (q (w 0x1ca43c683f30f32 0xbdc45a87950a92 0x25fc21c88bf0826 0x1e243c986831176) (w 0x260600c878b0036 0xfcc2b68a570f09 0x22ec45a87950a92 0x1e243c9801b0d06)) (q (w 0x259a4c5c0190f16 0x12044c587970cfa 0x1e542a4898109ee 0x27d43c68729116a) (w 0x10e445f841305ee 0x1e4c34188bb12fe 0x6c00c878b0f12 0x22a645482228cfb))) (q (q (w 0xe8c1f485df07a1 0xb442a28321064a 0xf144bc879d0802 0x1e2c00d86831176) (w 0x19f43c487930032 0xc841ed83aa87a3 0x1e2c34188bb051e 0xc543c487930032)) (q (w 0x22ec21c801b0802 0x1e2c3c487930d06 0x19f41e8801b0032 0x104c1e1843887a3) (w 0x643c586831176 0x9e445f87890f26 0x6c1e8879b0da6 0x661e8879b0ace))))) (q (q (q (q (w 0x1e3a00dc28f0755 0x28fc00c43d18b2e 0x22ac4cc87848cfb 0x1e5c2eb856d0986) (w 0x1e0c05582c31442 0xa0c3a2872905ee 0x10e4467882701e2 0x13ec0e986e90cfa)) (q (w 0x1e2c3c687930f12 0xf4403f84490946 0x164c3ce84970942 0x1e0e00c85950f32) (w 0x27d414183930929 0x12843c1867d0872 0xf443c98789092e 0x164c3ce85950f32))) (q (q (w 0xf142b147838032 0x1e741e88783104f 0x29123c1c0190b26 0x175c144828711ae) (w 0xfcc0558a2111be 0x1e4407887450e52 0x1e3424b87950ec2 0x22f41c1832b0f16)) (q (w 0x164c3ce87930f12 0x23a43cd83630dd2 0xf443c1835f06b6 0x22fe00c85950f32) (w 0x164c3ce83c90ac5 0x1e0c45e88bf0032 0x1e4c3c485950f32 0x289a1e8c01907a2)))) (q (q (q (w 0x16dc11146058c0a 0x22fe2cb80188f07 0x19f645f867d0f1d 0x18426189bf14b5) (w 0xbdc1018325107a 0x72c20989a70ac2 0x233e27d825b119e 0x104c474c39d0ac1)) (q (w 0x1fc22488cf13ea 0x1e7424b84a10946 0x3c4079896d0b26 0x16543cc83550cfa) (w 0x22fc3c7801907a2 0x19f42c9879d0ac6 0xa54472407f8032 0x22fe24b847687a3))) (q (q (w 0x1e72467c34912f5 0x16542c987991542 0x10e41ff84010506 0x1e4c3c485970f1e) (w 0x259e33e807f0032 0x88446581dd0b3d 0xa1c14482c7057e 0x237c53587951156)) (q (w 0x28640548a710bae 0x15ac3c28797047e 0x1d843c387910ade 0x1ba41c1832b0f16) (w 0xd7c369879b06c6 0x22f43a280f10e52 0x1e4c3c485950f32 0x1e3c33e807f12ce)))))))) (q (q (q (q (q (q (q (w 0x6410b80190b2e 0xa0c2ca8500857f 0x1e2421c83ff0802 0x14062cb878f0f26) (w 0x1e3c2808355071d 0x19f415f82170b2e 0x23b200cc01900fe 0x131c3cb807f8ada)) (q (w 0x198c4628581042f 0x642c483ed0852 0x23b215fc3ad0f32 0x28e21c7c0190ade) (w 0xd142bb86e9149a 0x9740d384ed09d2 0xafc280c589046a 0x199c33185b3118a))) (q (q (w 0xe3c3c683ed0852 0xeb43cc80190b12 0x92c47642bf8902 0xfe454984288b3f) (w 0xafe15f878e8cfb 0x1e1609a8247134d 0x29324b3c07f0031 0x25fe2c4855f0a4e)) (q (w 0x157c4c0c3990a81 0x3b40ea81131317 0x25fc3cc498d84ba 0x10a433188c50032) (w 0x16244c6872907f2 0x13aa4bfc019075a 0x21e433385b3042e 0x25fc0e786e9068a)))) (q (q (q (w 0x69c1d687990b12 0x21e210bc01904ba 0x269a4bfc3451342 0x25fc37481cf0392) (w 0x14dc2b28797098e 0x1e642c482170abe 0x6412e81a7075a 0x15fa10bc2bf0f1e)) (q (w 0x157a4c6c8c514c2 0x26343314999840a 0x167c39483f90852 0xeb411a80190b12) (w 0x185e1fc8616931b 0x85a4d0c5891459 0x85e15f878f131a 0x123c29782431165))) (q (q (w 0x15ec2c0833b067e 0x16cc46284eb09d2 0x7ac21486670cc6 0x72439489a707f2) (w 0x25fc37481cf01da 0x16243b087870f22 0x1e5a15fc1a70032 0xafc4b3c4c712ce)) (q (w 0x1e741d6878f04ba 0x23144b38580857f 0x1ca41fc84290cc6 0x162415f82350b3e) (w 0xafe1d6878f0032 0x18641fa82450afd 0x288c10785e109a2 0x16cc462883f0aae))))) (q (q (q (q (w 0x95c33386630cca 0x1c243a2834510f2 0x1e4406680ed0dd2 0x53c26987610f0e) (w 0x642c4858d0a52 0x14441b981de848b 0x19d4300843f0a1e 0x123c26885ad0b4e)) (q (w 0x154c4238241047e 0x24a4462883f0afe 0x10a433086630cca 0x53c122872907f2) (w 0x1d843c387910a52 0x131c00c858d0b12 0xafc3cc414f89a6 0x14bc26841df842e))) (q (q (w 0x7b453442178a62 0x131c46584d10bd2 0x15f41fa83f7091a 0x15fc2ab8553108e) (w 0x24a42c685890a52 0x20fc33188c50cc2 0x53c2bd42458cca 0x53e00c85890a52)) (q (w 0x162424782110ab1 0x14042bf42bf8b1a 0x1584240852706e7 0x231433385b30ac6) (w 0x642c484290cc6 0x1e740a786b8887f 0x198c46288ed087e 0x1e6400c85890852)))) (q (q (q (w 0xf520a7c78f03be 0x23141b9443f8166 0x162433386630b66 0x8341c4812886e7) (w 0x1ba40e489a703c6 0xcac19a83450f16 0x4fc29383730856 0x23b42b185610902)) (q (w 0x97453d80190b12 0xe26114820c86e7 0x1e142b1848d827a 0xdcc12d801911da) (w 0x77c3cc814f14f6 0xe3c3c6414f8f1e 0x53e3c7814f07da 0x16aa0efc23f0b01))) (q (q (w 0x68205ac0b5016e 0x102414140b780ba 0xe3e21c83738816 0x682205c5491099) (w 0x6ec0d044f389e6 0x155e02f83288a03 0x67a2cfc39712e1 0x1444bd45e982c6)) (q (w 0x12f427d40518792 0x156442b846c8c03 0x1ae605986908c33 0x3a23c2c1a70b61) (w 0x69242bc0ab083a 0x25c64aa89678236 0xa5419480270ee1 0x248c47f498d90d6)))))) (q (q (q (q (q (w 0xeb454d875f10ca 0x21ac15d831d0756 0x241c141837b0eb6 0x159c225875d12ae) (w 0x270e3a5887d0ad6 0x24d44c689d511fd 0x20b454d83e90ebe 0x21f44838587075a)) (q (w 0x1d7a4c6c32b0e96 0x274c24084830ac6 0x287414288ff120a 0x131c4e1898d0756) (w 0x15ac2b389570eba 0xd64141875b06f6 0x161c195834d06a6 0x21f443589070b16))) (q (q (w 0x24ac25a498d8e96 0x8fc263814b12de 0x159c3a38957120a 0x21f42c3856f0ad6) (w 0x24c611f89309257 0x8fc348894912dd 0x21ac02d83249293 0x217c340498d931a)) (q (w 0x1a444988611098a 0x15ac2b38957120a 0x1dc2308c87d0b16 0xb743b84681931a) (w 0x21ac43e8681131b 0x270e08d81908d03 0x2756435898d10f9 0xca4416802707d1)))) (q (q (q (w 0x1dc44f5c2dd0642 0x21f4435890713df 0x24d250cc3ab0e96 0x23144a385270ac2) (w 0x10bc4a74a238cf2 0x1b3c4da889d0656 0x24d424189470eb6 0x11a424085630ebe)) (q (w 0x162c2c383a71446 0x101c39283eb050a 0x241c43e886b051e 0x24143ae87510e96) (w 0x28642b3856f0e8e 0x149c4d2442f90fa 0x1b1406a89470112 0x184c30688930ba2))) (q (q (w 0x255449586910eb6 0x288c237811b034a 0x117c483858b074e 0x8fc2b3875d050a) (w 0xfe443e856f0e8e 0x9c48287250ea2 0x29406089bf005a 0x1dc421783e90ace)) (q (w 0x28644ab887d10d6 0x1ddc2b0442f93aa 0x24b427345d18ac6 0x24d4241850f0c1b) (w 0x1dde2c585870ebe 0x1742449c05f0ee1 0x1ddc1bd845f074a 0x1b941a28957098e))))) (q (q (q (q (w 0x24143ad87510d02 0xdbc43e837f0eba 0x59c190492b885e 0x1ddc495828f078e) (w 0x21ac3ad8345098e 0x255c34086e50ea2 0xdfc482875d06de 0x59e217887d07ca)) (q (w 0x19ec44089af08d1 0x162c347868b1182 0x1a2c26284b48d17 0x8c4aa83070296) (w 0xa14020877100be 0xa0c1a58321064a 0xf943a3816712ea 0x21ac483856f07ba))) (q (q (w 0x24141bd89570e96 0x59e43e842f06fe 0x59a217c56b10f9 0x18ca0b3c87d0ad6) (w 0xb2c0f9868b8b7a 0x145408e84c90996 0x62c25a84b90a1e 0x1a5c46089211252)) (q (w 0x13262c5858f0d46 0x3fa265c9ef1439 0x15ac22545158e96 0x1d2c28a868f88fe) (w 0x1d5c2b3886b052a 0x1a3a28ac87d02ce 0xa5443e85670e96 0x1dde43581670eae)))) (q (q (q (w 0x1a5c445894d0eb5 0x120415985f30506 0x112c0a584770326 0x15bc2b5874712ae) (w 0x1b943a589070b1e 0x159c02088b50d02 0x17c4aa887d0ea2 0xa544ea83290a2a)) (q (w 0x46c43581670eae 0x27ac50e46818eee 0xa5428a868106f6 0x241c3a581670eae) (w 0x132a0b3c87d10d6 0x59c20c87bb052a 0x132e435890710fa 0xeac43e89ef10d5))) (q (q (w 0x59c20c87bb120e 0x1a062b3887c8a2b 0x1dde08681bb121d 0x10142bf823f0e65) (w 0x13d40d0488b87d6 0x4f450281291257 0x9c01689bf041a 0x14440eb888b07d2)) (q (w 0x1dc416e87fb0b0e 0x241c43e886b051e 0x231435381670832 0x241424084690cf2) (w 0x162c28a82850d02 0x158c4ed84cb11fe 0x101439949478782 0x253605280a907d2))))))) (q (q (q (q (w 0x25542d987850341 0x131c2be89310d9a 0x11ba3c2c23f0b0e 0x16dc419869112e2) (w 0x253e2c586d10d8a 0x51c0ed848b12a5 0x88c110846906ee 0x8fc2db88331252)) (q (w 0x222c39986d10d8a 0x162c2c78587080a 0x1dbc3f8887d079e 0x14a41c181670832) (w 0x52c0248964880b 0x69c31889550596 0x46c27c88cb034a 0x11a423784810912))) (q (q (w 0xf3c43583090b16 0x10643f887b910fa 0x7140d0488b82ce 0x19fc2db869112aa) (w 0x15f417884c51116 0xd64379894f0afe 0xcac11f87850ff2 0xb406089bf0e66)) (q (w 0x14a420283e9004e 0x1e9c4a689470ffa 0x1dc400b82dd0ade 0x21f42c38957120a) (w 0x145414284cb11fe 0x106434087fb10d6 0x21f42b5838302ce 0xfa40608770880b)))) (q (q (w 0x101414182d1080e 0x1eec4838515051e 0x21f443581670832 0x11a4523857c880f) (w 0x17443fe88370a52 0x161c3fc84c7074e 0x255c3fd82850b16 0x23fc340856b120a)) (w 0x101c399823f0996 0xa3c202856f0f4e 0x106443e886b0a2a 0x68182ce))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073931),(4,9664806928),(6,15532473782929018912775),(12,95663820357678),(13,118761350357193),(14,74962256293719262833090758),(16,126033247002113479417102347),(35,100949106390483070995275783),(40,616566986015765833424005963970),(63,15772008511),(72,13097638680886774136866),(90,123615100291544634567647238),(91,932341891634380945),(97,86322065391674),(119,282282369181081190045405478946),(127,13020487818),(128,13020520586),(129,13020586122),(130,1859722),(131,14905419600110310195234),(132,13020536970),(133,13020602506),(140,107214464712872),(144,1324114368224616454),(148,126455515512999),(152,136904701575337),(154,12550799533),(155,2596448046424512667976128891912272),(157,13423141001),(167,1080987067548942382),(168,10994736874783114616842),(175,1053944579064430763),(176,1053937981860438154),(177,1053944578930204810),(179,15033163806),(180,316948317538182079435732664368),(183,34714588992007733638362148760872782241240764186690),(215,13577348635934796931113),(230,136905506881747),(239,14020102016151365050397),(240,1378164161628233746),(244,133053390684339),(248,1801471740275482642),(252,1121528813870399695),(254,130870499888155476302905364),(267,2454461274167221145002836253540386),(270,316948317648898574874971881534),(284,1711434386102509621),(290,3936246243316189318008076415308504236787302434),(312,14794739153262386675778),(325,1468216364308684806),(326,75264598424577164344623298),(328,1121523315976560841),(331,126457663258823),(336,316941969976585272188461465626),(340,874060931337319447469392363600),(341,127243279833567804797796360),(350,2332724719933924086383570313297926),(351,113643491664796120766554137),(357,12175256455500821782538),(358,12175328513094859710474),(359,12175328519691929477130),(368,981897982156300426),(369,1053962173263995018),(370,316949223863566872937954476094),(372,1630361895557636173),(374,1089990971088298185),(392,136903694917813),(394,8301953677456122576942),(406,134706416484541),(408,1094501165839007912),(424,133606837706953),(441,8412728729037172129949),(443,916177787656892921771339759700),(444,1522279351851835410),(448,133055538430163),(452,12685107366),(454,1049453076279804105),(455,68917073725758914401157277),(488,1040445877024833680),(504,4206235996807699521554),(514,123159598219359),(515,123159396458591),(517,15237587128865224638526),(519,123160135155868),(520,932353984919879819),(528,14462679751585358790686),(530,15680308985535077875792),(535,15772418143),(543,104575551798932480008347677),(544,194621209362531),(545,194621209395299),(546,8670992151613790937178),(547,13614273640482575450192),(548,16242229475),(549,133056612294850),(560,111225898279994342463250511),(570,133056142303399),(582,128105789743273),(584,13023977838920633810992),(585,5719067188479759204383),(586,75264118786709951224545474),(588,1085496168560591049),(594,1080992019110232232),(595,1117020816129196200),(596,1117024664621220008),(612,18530709355376693593958971821864864532544799645059920813113354),(613,127008627114079),(616,2292182186367447838471540521107490),(618,13429734148749316948012),(622,131957302050988),(623,1067481769849888940),(624,131957301805228),(633,8892398111550401233038),(640,1085463729074946190),(641,114363101438023),(643,63145348290971401981518527232611934237),(646,2596443093756738729945536026599453),(650,123159396794463),(665,13724918087124272185396),(670,136355885498580),(671,136355885498548),(672,134706416484532),(673,69288362304750345027323214729816006682),(683,932356186829086859),(712,1909596618668884030),(719,68917073748282960992862402),(720,3121521),(721,114852675774871425656905820),(722,14647012050793696149510),(723,14315123789751604543522),(724,14942159955973048975366),(725,15089733908562725388294),(726,15089887040847405711394),(727,2332742054721694262400277683683342),(728,13577380161132121686064),(729,3481969),(730,3514655),(731,3547451),(732,3121523),(733,14499591230488700059682),(734,14647165183078376472610),(736,3481873),(737,3514641),(738,3547409),(739,316946806048821131826755403793),(741,3449113),(742,3547417),(743,3416349),(744,75264561576132710451806408),(745,3547421),(746,3023135),(750,38689980082641980958654478),(751,1292603469719126078),(752,14794739135668052885538),(753,124523639335178673135697940),(754,14499591248083033849922),(755,1945625415687847998),(756,70729023428980979902234762),(757,1040456870933176495),(760,136905506881717),(761,3383599),(764,3481903),(766,11179303431549678649392),(768,1085496716772638891),(770,2170450587824091647890718030249998),(771,3350835),(772,3252579),(773,3252563),(774,13688060625574446301264),(775,15385435771892159299610),(776,40047537147785998333172081351995924506),(778,981870486714032187),(779,38689906309194081014087709),(780,2596448046424069941609810822103078),(781,1130597),(782,14647165200672710262850),(783,4243215061047237607486),(784,3285357),(785,3318099),(786,14942313105852063088706),(787,1130526),(788,15052993570294320398402),(789,12064621030353373036610),(791,15436169318),(792,3187019),(794,3023183),(796,3039567),(797,3481935),(798,3514703),(802,3187027),(803,16241475698),(805,16107257968),(806,127008761258150),(808,3383643),(809,614091105900292577526392905928),(812,9039931532844889342146),(814,10470113308),(815,16644128888),(820,3023201),(821,15704604778),(823,15705358563),(824,136355079839911),(827,3023207),(829,3449191),(830,38689611161288901661261853),(832,131956429439071),(833,1013427025824710702),(834,75264524651118265860980930),(835,316946806196440112715184603178),(836,127007486197902),(837,12212194965348715659298),(838,3481963),(839,8929264583599157952678),(840,11585037195888474431514),(841,316941969976585266139402330138),(842,34155733486843123370377230),(846,1008926173768187997),(847,414381198463688735),(850,124524082331790107717861432),(851,3416435),(852,3449203),(855,1058460275534053515),(857,68010231737543660301041803),(860,11585037213481465929757),(861,531478088451293246),(864,4353868500592457400351),(865,72846525446943617089863874),(867,1715941834691952702),(868,127558852821199),(873,1094498417932353582),(874,38689980096170376120893502),(875,38689980181746465756643390),(876,1891582220159402046),(877,2842959),(878,4722897959306882441230),(879,1085496168627699915),(883,614091105900292577526392914120),(886,12765570287405264789533),(899,1130520),(903,381132868086438622484051445136945460682762),(915,279802861550175750018283290641),(918,232756606401022289577106423822),(929,202866002714655),(945,11678072878),(947,12483379258),(948,16308986022),(949,13825556558),(950,14630862938),(952,15033516127),(953,1932095921349451802),(955,74962293209726508034547885),(956,8412589094907325808808),(958,1085489020191482032),(959,16617155289764583561958767352223170594),(961,15975159623998677270554),(990,9187568546825404874959),(991,8634116677870720508108),(993,20106703344301110340738612848971055138),(1041,133605361385670),(1042,8264925050529462878257),(1043,16712007905),(1044,1612353544764842051),(1045,1612353544764842019),(1046,1026942225639678146),(1047,113813011112078),(1048,13208413754460270772294),(1049,3383655),(1050,3383583),(1051,9150621011627119288416),(1052,1117019166458298457),(1053,1117024664016519257),(1054,95668988412047),(1055,3449209),(1056,2596448045819939095722619451408464),(1057,1117015867454554321),(1058,1094503917638443206),(1059,13872496542763753201752),(1060,2892063),(1061,1589822349669294094),(1062,1860057022767808574),(1063,2150183031385254387290908018622474),(1064,1089998118048170185),(1065,38689980096170376120959038),(1066,38689980096170375852458046),(1067,10551947471814895312910),(1068,36574286196931022469922886),(1069,2892091),(1070,8855473062466563088465),(1071,3481959),(1072,15680263944040574664742),(1073,1697927436182470718),(1074,74962256293719262832951494),(1075,1026940026280878283),(1076,68916778559838786648817806),(1077,15034073183),(1078,316948317538186588533857845310),(1079,8412670175645416308881),(1080,3547423),(1081,13613976375965979590670),(1082,1927611017178366014),(1083,2482463),(1084,12987016787982040104977),(1085,86441664500193498298048526),(1086,15034171487),(1087,91277847263391892245962766),(1088,91280762353385084899541006),(1089,981898531575742554),(1090,34458075442046894512341010),(1091,8634058125577939419334),(1092,936862535705477259),(1094,108203214805083494590242886),(1095,36574175489444981240283174),(1096,72846193301957053192405186),(1097,1008920127729688671),(1098,11179150281119902154766),(1099,1121528814205984944),(1100,127558852821167),(1101,3121505),(1102,3514721),(1103,3121439),(1104,10589007612394208985168),(1105,38689205310393581507395598),(1106,3121499),(1107,2892123),(1108,12802319643320634392602),(1109,3416379),(1110,2580767),(1111,15033516128),(1112,106393736843944824777867294),(1113,2028448957264014187371642338213922),(1114,127007553347786),(1115,127005405601962),(1116,132506654728362),(1117,8412728724089973891266),(1118,8892357587952331268290),(1119,1121528813870399686),(1120,3547439),(1121,792729753295634571),(1122,3416445),(1123,1121529912374952103),(1124,2892079),(1125,14315123807345938333762),(1126,16174776495),(1127,75264044999737504878420162),(1128,3383631),(1129,2892111),(1130,316941969976567251742034018318),(1131,3416411),(1132,127007553347726),(1133,136351321169966),(1134,2744607),(1135,24181431293142290460262417),(1136,16644833409),(1137,113261375381550),(1138,936862535235518608),(1139,12685058214),(1140,136904030486741),(1141,102266258841646),(1142,12483674175),(1143,127558852591791),(1144,127005338452110),(1145,15503745190),(1146,136354072559711),(1147,108203325499062034197168166),(1148,5030631862442428602321373407526942),(1149,136353267253343),(1150,13245338767805148430384),(1151,126458870415455),(1152,1089999759597133854),(1153,8634085096041432768608),(1154,8929278097140443013215),(1155,15369764959),(1156,8265123215508995563547),(1157,932347939015483531),(1158,3468204084480583131150),(1159,74962293209726508034556072),(1160,16443195571),(1161,11745435790),(1162,1035930179346415643),(1163,2040037),(1164,132505715417264),(1165,72543814295617704243101838),(1166,131957301846188),(1167,1080987070167130256),(1168,3383659),(1169,36574249303445074409619530),(1170,1085496168627699916),(1171,37221913377809567285519144020150140942),(1172,3383667),(1173,8892380097151891751054),(1174,3039601),(1175,130307833036972),(1176,267427390867306543559053910042),(1177,2028404384168011861222355525255174),(1178,136347294523422),(1179,3088755),(1180,1711502557166010428),(1181,2973999),(1182,2580783),(1183,837768498549981340),(1184,132503634780316),(1185,9150422825756194070571),(1186,8892357580805304344770),(1188,316946806159479059026670755866),(1189,1711498159119564860),(1192,97318524026910),(1194,123156980031534),(1195,128657893703775),(1196,267427390867306544109615136794),(1197,103915594293390),(1198,96218677321870),(1199,13355929156954310008879),(1200,3416427),(1201,15975159623998677336106),(1202,264948790594866604011866636302),(1203,96218677100583),(1204,282280555201983913344918634514),(1205,1121528814004191399),(1206,1085491220020134095),(1207,14020102018901151023164),(1209,123709756711120),(1210,132505044336841),(1211,74962293209726508034818248),(1212,1026944424662892738),(1213,9187505493132019597506),(1214,8412728729038447247554),(1215,316946806196395084416431816721),(1216,134706416525492),(1217,16711876713),(1218,279805884750263087619675389990),(1219,1058442130840731787),(1220,1085491219147604166),(1221,1121529363693248692),(1222,1008926726947430495),(1223,1058466322915647686),(1224,8154384215269987958920),(1225,96218677125262),(1226,10589007612394208985176),(1227,316941969976585270537448841242),(1228,136904768463029),(1229,2842911),(1230,15503605935),(1231,38690090857699611402289208),(1232,35063018219417648874618928),(1233,1540145),(1234,1098999269653274772),(1235,810743601982406702),(1236,1630365194696540234),(1237,157236270161951),(1238,14056842373115293548570),(1240,104575551798932479471247389),(1241,856686849419560108616812060701),(1242,8892384613399460028624),(1243,15772319955),(1244,10589007612394208952400),(1245,1288081174434144285),(1246,106390195001530327535157265),(1248,1359923),(1249,11142585555746422120462),(1250,38689205292379185078329370),(1251,106390195037559124554121241),(1252,113812742193227),(1253,126455716888743),(1254,1873567821649920062),(1255,38689980096170375852310557),(1256,38689611147776452572176413),(1257,2596440617272824533274312479211590),(1258,15034048607),(1259,38689906295681632461873181),(1260,123709823844433),(1261,16711876725),(1262,1121528813870244045),(1263,16174776489),(1264,136904701657257),(1265,8486475166888452751554),(1266,14094483545),(1267,16712106209),(1268,136904298954960),(1269,564566854609590104025751634059),(1270,126455783997608),(1272,12802616901239355179088),(1273,136903694917843),(1274,130307229155533),(1275,38689906381259372707315772),(1276,1661898639029403740),(1277,38689906381259372707414096),(1278,14020102023299734405180),(1279,15200693630821596889168),(1280,94904034426425421198606367),(1281,111230362982076263191945324),(1282,8855486620552901755047),(1283,75264487744119319828168871),(1284,1711502557166010460),(1285,104575551798932479471476767),(1286,9150593983438795636934),(1287,1441853),(1288,9150593983438795636807),(1289,2596388618048186500223332623048721),(1290,8412566572510404124811),(1291,1094501717541298383),(1293,12987449150588899278936),(1294,127008090243279),(1295,13208620922791976034402),(1296,86441664446150300890513425),(1298,38689980082651328887906321),(1299,104576031423285595509874717),(1300,1013431426824700108),(1301,1661898639029403708),(1303,136905506881749),(1304,10588854480660022771726),(1306,75264524655623515829674192),(1307,11946827945),(1309,119858445148206),(1310,4722897959306882441242),(1312,14056995507048637333584),(1313,1292603469584891964),(1315,3121511),(1316,15237587132163759521854),(1319,4650209049288385172251914334521745915045961810),(1322,15680155844453767626766),(1327,164715443065075300034506988143020549177378),(1331,69521315274640093655662786),(1334,14496194631),(1335,264947581521495545444095442958),(1336,136905372786904),(1338,104580052813494214753599559),(1339,1089990971088339142),(1340,132506655146185),(1342,2150183021712667094620374800023562),(1343,136903694819527),(1344,136904701657289),(1346,1801502528748806162),(1347,132506990485680),(1349,12212194982943049449538),(1350,15827882929327721644120),(1351,14056995498251604688984),(1354,38689611161288901124382749),(1357,1121521666105114818),(1359,134706416484531),(1360,136905372664009),(1362,136904701575369),(1363,1121529362619465908)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1314897,get4 s1314897 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1314897 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc94308889312a9 0x1ccc05486810696 0xb442b787a7080e 0xa1414784050506) (w 0x21f443589070a2a 0x23fc0b384190f76 0x17f40c844058996 0x20942c78587080f)) (q (w 0x17c4aa44cb8306 0xc841a6832b0996 0x46c54d877105a2 0x11dc23f801d0902) (w 0x21ac48388690082 0xdec0b384190f76 0x138c20283a310fa 0x241c44988688997))) (q (q (w 0x59c20c87bb10d6 0x10141d1887d06f6 0x16c40a584c88a2b 0x20942b7832b0f4e) (w 0x5c16e805b0642 0xf3c43583090b0e 0x1fec1b7876f0fe2 0x255c28a89550746)) (q (w 0x112c26588ff120a 0xdfc0b384190f76 0x1dc4217887d080a 0x1eec435890710d2) (w 0x21f41bd81670832 0x2242264c4050746 0x1fe44ea832112ea 0x21ac48383a30992)))) (q (q (q (w 0xdec0b384190f76 0x21ca1d1c87d080a 0x1e9c264c5b10296 0x255441289570ade) (w 0x1043b8805f085e 0x21f42c785870652 0xd2c3fc834d0656 0xea40b3841910d6)) (q (w 0x21f4202837b0506 0x59c20c87bb120e 0xd2c1d483208697 0x249a1a5c40510d6) (w 0x1e9c41b84c70296 0x112c2b785630d92 0x17c217895512ae 0x10415983530ee2))) (q (q (w 0x25d419483210ff2 0x1eec435834b051e 0x10141bf81670832 0x21ac4c683a310fa) (w 0xbd41b2416790fa 0x40407f81a48697 0x101649e82228747 0x15ac3d3814b0fed)) (q (w 0x24f410f442f8ade 0x145649d84b68997 0x24ca2fec29508fd 0x143a308c11f023a) (w 0x6c43754681887a 0x1dc614785d08edf 0x12042938a2b09d1 0x20323c2c5630ac2))))) (q (q (q (q (w 0x18ac145486b922e 0x1b24400462b84be 0xc92439c45708b2 0x113c499487d85aa) (w 0x72c09a426584ca 0x224602681909117 0x2702265c4cb0325 0x62c10f88938236)) (q (w 0x62a47fc8c10b6e 0x62e23c81a70236 0x24162f28643068d 0x1a02483c9190d85) (w 0x131c2be46818b16 0x24ee2928570924f 0x24ce01b80391265 0x2be057808b01a9))) (q (q (w 0x1b9249ec43d0a21 0x1bba4a3c04d00ae 0x25364a3874d0092 0x59a4a7c8e30031) (w 0xce42764953878a 0x255e02b86dc92ab 0x1e8c3a680a90e5d 0x1d6c054873a92e3)) (q (w 0xfe4214498d8f5e 0x26fe19a8316935f 0xf5a4eac9630bcd 0x163c2c483ef13e2) (w 0x27c60e186fc93df 0x286640480050c8d 0x1de2511c1bd0372 0x58a515c1bd0372)))) (q (q (q (w 0x143b34a2d82e6 0x1b6c18b4a338f52 0x67a36dc58f07ae 0x464002810101fe) (w 0x67c01380fe9473 0xb0c4f74a3f8342 0xf7c1c98380948b 0x1d5400286269497)) (q (w 0x16c431a8316949b 0x25ba528c3390586 0x163c2c482c3135a 0x163c2c48a50935b) (w 0x13f417e892e94a3 0x9044594a5389f2 0x2966419846a94af 0x296e19b83450fb9))) (q (q (w 0x243a52ec44709d9 0x1c02530c11509b2 0x1c4a531c73f0772 0x13f2532c7ef0772) (w 0x444994a69917a 0x162419b88d49267 0x29ae1dc88d58b1e 0x16b62d686750881)) (q (w 0x291233ac2c30625 0x295432b4a45866a 0x29ce207830694ab 0x29ee1f683f90e61) (w 0xf5a541c5290df9 0x13b252ac58f14aa 0x23443508319053e 0x4c03a85bf0b86)))))) (q (q (q (q (q (w 0x16fe19c858f0b12 0x1a1a544c1bd0231 0x1a1e2c482c30672 0x2a4613c827b0825) (w 0x1d6234eca7b0d39 0xee44bf4a7b898e 0x7040dd8a4c9527 0x130c2b28448952f)) (q (w 0x158415a8a049533 0x9ec5034a9d8abe 0x281e54e85410732 0x4cc0fa82eb0efd) (w 0x15f42bd84e702da 0xdaa0fac59509d2 0xd921b4c36904f2 0xcd4215436584fe))) (q (q (w 0x1dfe24184e886d7 0x9ec13988bd0931 0x2a8e25185628933 0xf5a554c8bd0871) (w 0xd841414aab8586 0x131411a858086c3 0x2abe02f8102955b 0x49c558c1a3041a)) (q (w 0x1d14161874d0e96 0x2ace36885b70d72 0x22c255ac05f0c4d 0xc94463832b078a) (w 0x1b3c44e8ab512b6 0xd541ac80f49163 0x1d6c55cc4fb156f 0x2ac44588aad12de)))) (q (q (q (w 0x33415d82c30e9a 0xf3c2b883f3047e 0x163c2c4874b0956 0x22c612e821311da) (w 0x27bc2b084370ea1 0x13ec2bf832b0a4e 0x131c328875b0d8a 0x22c44e883d7098a)) (q (w 0x2cc11f85890b1e 0xe5445d48b187e6 0x2aee2b6875893df 0x22f42e84abd898e) (w 0x14ec2b6893e957f 0x1d2c3aa855b157e 0xacc252813f021a 0x27ec2638759019a))) (q (q (w 0x1654293832b07e6 0xeaa55fc75b0902 0x240426389d3050a 0x2afc3a7856b0eb2) (w 0xe542ad84810656 0x15241aa875b0b2a 0x1d2c45d85350eba 0x1c9255fc7570eaa)) (q (w 0x274a55fcabf01e2 0xe541c04ac1898e 0xacc1e7874b092a 0x131c4364abf957e) (w 0x52c25a486d8b2a 0x2b161f6874e9587 0x4e00980111165 0x1d3c563c56b0eb1))))) (q (q (q (q (w 0x2932565c4c71593 0x94a566c1c9027e 0x12361028a4d091a 0x9ec1ca8a1d0949) (w 0x287414784a4959f 0x2b3c2a085190756 0x13ec3ad836b0e9a 0xcac246810d02fe)) (q (w 0x15fc367889d0856 0x1d44392859707f2 0x2b3407980ed02ce 0x156c1028527046a) (w 0x1d4407986e4891b 0x1184568c339159f 0x9e415788870e9a 0x1654273832b094a))) (q (q (w 0x12043ad8759098e 0x1d1c55989d095a7 0x1d642b3874f0ad2 0x9443924ab38aca) (w 0x131c2ca81771566 0x1d32559c5650eb2 0x2b4c559841b143a 0x131c2be86cd0b66)) (q (w 0x43411a875b0b2a 0x15943ac85670e9e 0x13ec4a289e29567 0x14645598a87092e) (w 0x149c3aa874b0a6a 0x2ace2ad817702fe 0x40c569c0ff0419 0x10f4430859095ab)))) (q (q (q (w 0x2b5e15984a890c3 0x2b6608a817f121d 0x1476101851d03d1 0x10e455482b31409) (w 0xacc49584a495b7 0x9ec13f83669257 0x32c06c825c95bb 0x13b41f6844695bf)) (q (w 0xd143af85630902 0x1d6c07887510772 0x16241d687030196 0x2b7c0e281a70b1e) (w 0x1b92223c21304ae 0x2b7c2238ae18386 0x832223c2570426 0x111c3a74adf8406))) (q (q (w 0x264c07a444784ae 0x189c060802d004e 0xeac157828295c7 0x10e44b983df0802) (w 0x23c44ae892a87bf 0x189c016802707be 0xf7e3aa874b0ac6 0x131c142832b13a5)) (q (w 0x24043ac83ab0872 0x159c2b583e707c6 0xf8e0e2875b0906 0x208c419890108d5) (w 0x223c27382850d2e 0xf9e2418759098e 0x23c43ab83e30341 0x31c3af802d004e))))))) (q (q (q (q (q (q (w 0x111c57180f107be 0x16342c48213075a 0xf9c3ad43df84ae 0xf7421c8aa90656) (w 0xdec3aa874b0ad6 0xf8e08d81270eae 0x10921f3c5b90af9 0x1d6c3558483098e)) (q (w 0x10e4554850f0656 0xf7449a87591202 0x1d2c2c685890ad6 0x1d741b7875f0eaa) (w 0x1a3c3ab442584ae 0xdec1d483e3084a 0x1d2c2c6858906fe 0xfa21f1c2570ebe))) (q (q (w 0x274a212c40105ae 0x240424184c70672 0x24943ab874d0eb6 0xab414982af051e) (w 0x692149c759050a 0xffc1f480310056 0x159c2b582930506 0x1d7c21287550e96)) (q (w 0xfa2156c0f30dca 0xa0c4f183ff05ba 0x49c2b3856b0526 0xf8c1d58425055a) (w 0x1d4407986e50c4e 0x16241d6875f0772 0x1d543a583df0b1a 0x1252149c2570e06)))) (q (q (q (w 0xc74018802b11e2 0xa0c1ff843907d2 0x158c1d58425055e 0x49c1ee8ada855b) (w 0xab41bd851d041a 0x15843aa874b0c4e 0x95c10982ad8ac6 0xeac15789e287c7)) (q (w 0x15fc1788270888f 0x86410a8649096a 0x1a9c462851106ee 0x2404235867912c2) (w 0x83408d81270eae 0x15ac488875d0eb2 0x1d441db83b10ace 0x158c293848107c6))) (q (q (w 0x1d4c38182930ac2 0x162410983ad0e92 0xf3c1ef82570b1a 0x866523846a842b) (w 0x6e4149c95b04b9 0x23344ad8a3885e3 0xf7e48b8a07038a 0x70c372834514b9)) (q (w 0x233412e875b034e 0xd1424686e48b73 0x5fc51c448d8856 0x12343ad84a309f6) (w 0x1b3c44e842b0656 0x8d412d82050afe 0x149c3aa83ed0b72 0xa40cf45b98902))))) (q (q (q (q (w 0x158c2dc87508d1f 0x1d441dc875f0ac2 0x16e63a78703075a 0x1a4268829d0631) (w 0xce44aa89fb036a 0xb32034c58f0b12 0x13b426381b50d16 0x1e1214ec58913f6)) (q (w 0xa8c037884f098e 0x23441d68069053a 0x15fc36685b30d8a 0x14d455f40698b12) (w 0x94c0bf84fb117a 0x7144668497040a 0x2341c580690eb6 0xf5c01d80370072))) (q (q (w 0x194406b80d5087e 0x15fc36886c50ba6 0x162410983f3047e 0x1d043aa874b0b1e) (w 0x1c9405987530e92 0x1a6240852704ae 0x158a037c1e90419 0x1c0c1d6856100d2)) (q (w 0x3cc37280f10e9e 0x16242c782150b72 0x48c526406984ae 0x297c2aa429d80de) (w 0x35c04d803b0072 0x1b2c2e9883f01aa 0x1d0449a89fd0da2 0xecc1dd87530e92)))) (q (q (q (w 0xdf4292438b8ebe 0x82409380970cde 0x1d740f28565041a 0x1c94466875b0716) (w 0xc92345c1eb0e06 0xdf415d805f1176 0x26b429289d10e9a 0x15943ac866f098e)) (q (w 0x16342c4838b0eba 0x8fc3aa874b0b1e 0x1e1612b80b307e6 0xec01c87c30aa9) (w 0x35406b89350136 0x15942e9883f0eba 0x2ab449786d10d96 0x1e143ad890f13ea))) (q (q (w 0x83409380ff0eae 0x1634345825b03fe 0x1d243a087550e96 0xfcc11f83b30ea6) (w 0x2cc1d680f30dca 0x1d7c3a780f10e4a 0x8542dc870300d2 0x43c2c4858f04ae)) (q (w 0x25a2345c1eb0226 0x2bc06b843f0076 0x1d6c2e986510716 0x15fc46686d10d8a) (w 0x7ac3458527040a 0xeec3a987490b1a 0x1d7c11f83f30766 0x1d3c05980690e06)))))) (q (q (q (q (q (w 0x3c439280f30dca 0x16242c782150b72 0x2a1421f403b84ae 0x174c3288271015e) (w 0x274436886c50582 0x15943ac84c712de 0x1d242c785890eba 0x8fc1f982570ea6)) (q (w 0x2340ed81fc887f 0x27f41c586d1041e 0x16342c4843f126a 0x1d7c1d983bb0166) (w 0x7f612b823f07e6 0x5fc0cf8127121d 0x2334129810d02e6 0xec0fe875b038a))) (q (q (w 0x1b94381875500d2 0x16e4078872501e6 0x1d3c10985890b1e 0xf6201dc21504ae) (w 0x2344328831314da 0xec47640698b1e 0x93c526403b8426 0x1a3c0d141fd84a2)) (q (w 0x7440e58a4c842b 0xd541b1894c8627 0x15142b2875c8717 0x157c1cc89068b73) (w 0x1ba345c56314a6 0xb8c41743898712 0x128c52942e384f2 0x1e1653f83aa8d1f)))) (q (q (q (w 0x241e4238a490d69 0x2240eb85270411 0x231406a82210afe 0x22611f85cf1156) (w 0x13e314804f0b55 0x3fa225c26d0895 0xe74196495d84d6 0x137e22d84de92e7)) (q (w 0x282a4d6c4591409 0x16542d849d1883a 0x27f62c989fc8b63 0x26ca4b7c59512dd) (w 0x107437649b38836 0x281620f8a208ddb 0x21ea505c41b144d 0x59c0a7487b883a))) (q (q (w 0x3f607e8264829f 0x1e12132c59d06d5 0x98c4b4436b878e 0x11862ce846084c7) (w 0x25223c2c261109d 0x245c54e484f8b2a 0x25a60868a609293 0x241a347c10d0d1d)) (q (w 0x164c4cf49078b32 0x27ee2ca89fa933f 0x1432393c41f0e4d 0x114c268450d8b0a) (w 0x25fe2ce897e89a3 0x27aa10bc453042d 0x3dc30849eb800e 0x114622887c281ef))))) (q (q (q (q (w 0x2a4a09bc59b026d 0x165415446118b36 0x95612a88fe8553 0x21ea3bcc1190ef1) (w 0xf1c17647c384ae 0x23fe20b89be90f7 0x168a132c41704c9 0x4543bb45a38b32)) (q (w 0x143611f850c8eef 0x21824dfc5971529 0x165426448618a92 0x28862da80e88993) (w 0x269a513ca2d0339 0x13ec22c817f1472 0xfe45464a2d89fa 0x163c2c4867c948f))) (q (q (w 0x58a524c23f0cfb 0xec524417582ea 0x67c10a81749493 0x29762b3874e82eb) (w 0x48c52fc1fd04b9 0x84c476817514c3 0x95c2628a490e4a 0x48c25e819e94db)) (q (w 0x29243928a6d14be 0x84c47684fb098a 0x94a536c2570656 0x158253fc25d11ce) (w 0x2a44554497b92f6 0x12f40d0498f931e 0x2a3612b8626950b 0xad4554856b1521)))) (q (q (q (w 0x1c4bd84a704f6 0x43c53f8127151a 0x135c12e8253040a 0x13f412b875509b2) (w 0x29fe10988ed09f6 0x129a546c279125d 0x24bc13c89f5078a 0x48c12e8a9382fe)) (q (w 0x84c4768175024e 0x29b43a880f114fe 0xcac27d84fd04ae 0x2a560ff81e894db) (w 0x2a7622c845b09f1 0x5fc0b988b70eed 0x49c091890e8eef 0x2ab610a8626916f))) (q (q (w 0x5d256dc755116e 0x23b456d819f097a 0x143a0bac21304ae 0x15ac231874f057a) (w 0x1d3418b8319008e 0x122427e8a5306aa 0x24a441f85530902 0x15f436286cb11a2)) (q (w 0x16342c4875d126a 0x1d7c3a987410076 0x1b940938757046a 0x163c4df875101e6) (w 0x297c3928adb098a 0x9743bb81750246 0x95c536821311da 0x159449744638082)))))))) (q (q (q (q (q (q (q (w 0x2a342534ae385fa 0x49c27e8a7f151b 0x13142c789bf0ea2 0x48c52f872515b6) (w 0x23b412e877702ea 0x5d612b8a6d0426 0x24bc57184631509 0x1ddc56d817505fa)) (q (w 0x84c476825704ba 0x18c01383e282eb 0x2afc1c483df0e9e 0x15842518497040a) (w 0x3cc1aa84370ac6 0x97410988ed04ae 0x1e407a42fd82ea 0xa74149825107bf))) (q (q (w 0xbf412e821311da 0x574313429d84ae 0x1e423581a11202 0x125c08d80f50eae) (w 0x93c2af820d0902 0x20cc14e820503fe 0xbf43a8842d0cc2 0xec2c7858d0b12)) (q (w 0x84c476825714da 0x2a4a14ec17504ba 0x1c94524875114fe 0x128c24b84c514be) (w 0x97412b84fd09f6 0x2acc12942fd82ea 0x10dc2b185610be2 0xf7c14943e381e2)))) (q (q (q (w 0xf8c25181fd149a 0x23b412e82fd053a 0x118e0ba82570426 0x13e42af84c51271) (w 0xe9429249398b12 0x46c235843b14bf 0x8140ff85f1041a 0x120424b84630eae)) (q (w 0x198c41988c51272 0xf8c3a8842d0cc2 0x97411a82fd053a 0x16342c48a6d02ea) (w 0xec12b82130b1e 0x163c2c4861682eb 0x1d64458874e853b 0x7f439285650ace))) (q (q (w 0x23b412e8aad0246 0x252217ec2570426 0x84c47643e3824e 0x185e102898088c7) (w 0xf8c0938205140d 0x9744358463155a 0x152c0ba825705fa 0x1408c80fe85fb)) (q (w 0x24e60168a3e9163 0x12a251fc4c10895 0x23ba254c4790c9a 0x832326c481050a) (w 0x23cc536c2150206 0x2a1612b8aac94ff 0x3ba549c33515a1 0x20fc423824503ee))))) (q (q (q (q (w 0x162430c40ef8cca 0x163447b41f78b1a 0x95c5308a84848b 0x1a416187588c33) (w 0xdf43a789b70166 0x1d72332c25706fe 0xe9433248f7926a 0x10ec29388f70a4a)) (q (w 0x20cc41f846b108e 0xec2c686970d36 0xbf43af84830236 0x1d6c54981270eae) (w 0x95c30c872502ea 0x68230cca850416 0x1d640ae8a990056 0x186427384c5098e))) (q (q (w 0xbf43af84830b12 0x2a4c54281270eae 0x95c3a681750eb6 0x1d3a30cc2570c4e) (w 0xc9a332c3f30ad6 0xcac3728a6180ba 0x22742168879155b 0x15640fb86bd050a)) (q (w 0x95c2c7858d0b12 0x2ab20fbc4830076 0x9142168879050a 0x1ad435e8833113a) (w 0xec12b858f0b12 0x19840778a588d7b 0x292421484c709a6 0x16342c4823f07f2)))) (q (q (q (w 0x134e241803b0b1e 0x1af426982bf0e05 0x1d4c3a087490076 0x3ba269c1f704ae) (w 0x139c0d984c70aee 0x20cc2d9846b09da 0x84409b86610cce 0x1b94381834510f2)) (q (w 0x1624269872501da 0x1d2401d858f0b1a 0x120c12b87530e82 0x16041a18a4081df) (w 0x1d3c26383f3087e 0x23dc2b285670eb2 0x120c2c489350a5e 0x1c9407986e50e06))) (q (q (w 0x1d4412e823501e2 0x49c3ab861901de 0x5d43ad82fd0ebe 0x10fe12b8a850236) (w 0x15fc2be83f31595 0x162442386b7118a 0x25ba269c03b04ae 0x10fc269457787e6)) (q (w 0x3c412e8725046a 0x1d7c08d80ef0ea2 0x2a14093875705fa 0x186412b81750eb6) (w 0x1d642bb874e81df 0x134c47b85650ace 0x23140788725047e 0x15640fb86b70ea2)))))) (q (q (q (q (q (w 0x1d5c241861901de 0x46c093875b0ebe 0x95c2c68589150a 0x23b417e81750076) (w 0x5c38740ef8426 0x7de225847682eb 0xa8217ec4970abd 0xd1457042a187de)) (q (w 0x10fe23180ef04ae 0x134e37983390fa5 0x156619282dd0c4d 0x24ea2bbc0f11521) (w 0x69421c839d0416 0xa541d3866f0506 0xb5401883a9051e 0xc942ac800705be))) (q (q (w 0x1d3455a8627064e 0x1d440e186e50672 0x84c195843f0eaa 0x10fe23180ef04ae) (w 0x158c018896711f1 0xa541d38627094a 0x69c12b8589051e 0x3bc0de843f09c6)) (q (w 0xc9c192828508c6 0x156612b8463156a 0x186612b8ab508c5 0xec2c785890859) (w 0x65416c84c28d6f 0x131c224820d0eb2 0x158c29b82031536 0x1d5c241875f0abe)))) (q (q (q (w 0x1314276848111de 0x21e4333897f0b66 0x163c2c48627000e 0x1d5421f81a70076) (w 0x6e452681c30dca 0x95c0778463037a 0x261c0f2844a85b3 0x1d5c0938479041a)) (q (w 0x12042b1875f0906 0x23542d9804109da 0xa141d388790cce 0x163c2c482d90c4e) (w 0x1b9421f81a70076 0x6f40dc8a4d0386 0x1af612b80ef08c6 0x231446ac23f13f9))) (q (q (w 0x10e418c83eb0c6e 0x261c3af83a70082 0x1d74225855f0e4a 0x79410180f10c4e) (w 0x11e4477820d050a 0x6e4526858f024e 0x95c0778463037a 0x120c413875e8c6f)) (q (w 0x1d4421f86370eae 0x95c2ac874d0d7a 0x79410646378902 0x1634236811b11ee) (w 0x118c0de81b9149a 0xf6249dc25701de 0xdbc16186870436 0x14943a78759042e))))) (q (q (q (q (w 0xafc21d85670aca 0x83408d870308d6 0x1d242c7858d03ca 0x29340e186e50e82) (w 0xa1c29386510372 0x211c23181bd1276 0xec34d883f0ebe 0x69c27686971066)) (q (w 0x18dc2c4843f01de 0x23dc12b85590e9a 0x20fc01d875f108e 0x69c31b84ed0d36) (w 0x10fc12b80ef0b12 0x29dc52582ac842f 0x129429d836b055e 0xf142b185610be2))) (q (q (w 0x84c22f821713d2 0x6f40dc8a4d09c6 0x1d3435e875108c6 0x85e07782570ab2) (w 0x279c3af89350aa5 0x8340f282030eba 0x20fc10b8757024e 0x1d4431b84ed0d36)) (q (w 0x16242ac874d0d7a 0x10fc0d3803b0b1a 0x118c0de81b9149a 0xc6210bc25701de) (w 0x1d3402085110c72 0x112c14a8987126a 0x75c0f281030eba 0x23bc106843b050a)))) (q (q (q (w 0x163409388f30952 0x6e4526843f0b1e 0x85c2718ad704ae 0xa1e0778463037a) (w 0xb0c343821b00d1 0xe941be88bb0e9a 0x1b943aa843f034e 0x118c07782170386)) (q (w 0x131c12b874f04d6 0x14942b385650eb2 0x83408d846b0876 0x149c49a875d03ca) (w 0x1a6c419883f0aa6 0x1d5c24184ed0d2e 0xec2c68589050e 0x6e4526843f034e))) (q (q (w 0x1d7c0778463037a 0xa1416c403b84ae 0x1a608d812711f2 0x69c2c481e5041a) (w 0x6e4526843f09c6 0x1d440778463037a 0x1a210dc2570076 0x118c07781a70b12)) (q (w 0x1a612b843f09c6 0x95c3a8843f0d6d 0x112c4c38626850f 0x13b424187570952) (w 0x1a414386670b66 0x10fc0d385890c32 0xda43a881bd0ebe 0x138c07781c30076))))))) (q (q (q (q (q (q (w 0x86c12b8463042e 0x1d441d382d88077 0x6544958563086e 0x85c1068199024e) (w 0x3bc23181bd0076 0x19a4143406984ae 0x1584240843709da 0xec03482030abe)) (q (w 0x293421f81a70b12 0x3bc23181bd0372 0x1fba01dc21704ae 0x141d140698ad6) (w 0x85e0dc81bd0232 0x6f40dc80050c5d 0x2034002865e8437 0xab6263897e850f))) (q (q (w 0xa8215fc5390a49 0x2542150c58f0b12 0x95c07784630076 0x67c113820c8077) (w 0x91c52680ef8246 0xec3a388cd026a 0x48c1064257838a 0x3941618a3085b3)) (q (w 0x10fe1ca84468747 0xd6c21b88bd12f6 0x1c02f812701ea 0x1d9c0cf84f900f2) (w 0x5cc0bf8251145a 0x43412482930eee 0x2a740c1803b0226 0x15fa03cc8cd038a)))) (q (q (q (w 0x14a41f986ed114a 0xdf41bd87b10f4a 0x25ec1d587b306de 0xd5421b88bd052e) (w 0xec2c4835f06b6 0x24bc4db83aa8527 0x129c13c827b1232 0x13f427d89e70ce2)) (q (w 0x1c11a8a9d0526 0x93c3958205024e 0x1d9c10a81231466 0x95c4668079038a) (w 0xae400a42578076 0xa0c1e085608527 0x1f4159835d094e 0x5740128a530526))) (q (q (w 0x2a7407a80590342 0x8540938123000e 0x8141278257038a 0x1d9c10a81231466) (w 0x1e446681c50076 0x91c0778a3884af 0x2a74466807904ae 0x91c51c4079838a)) (q (w 0x48c46680ef8492 0x158c30b855e84af 0x118e0e884a304ba 0x245c0f181e70ef2) (w 0x1e447685399116 0xe642b485408ab3 0x91c2b1855f0c2f 0x9644d3461984ba))))) (q (q (q (q (w 0x74444586378626 0x1564106896b0c32 0x112a31cc07911da 0xe9c23b86698ada) (w 0x74409486390a6e 0x25ac2b1855f0c32 0x1e44768559041a 0x186612c86268ab3)) (q (w 0x1a0c1ce80e101e9 0x3d2103c2070a7a 0x29aa31cc6830126 0x3c4506878f050a) (w 0x82431c80970702 0x1e743c5804b040e 0x162412c87090dd2 0xecc10888b2840f))) (q (q (w 0x12042a985550c73 0x1334195833309ee 0x12dc18b84c5099e 0x17ec4b0883f0c7a) (w 0xb0c0c685f50bee 0x1d7c3a7894d126a 0x1d3438187590dca 0x1d043a987450eba)) (q (w 0x9434482070e92 0x50c41e8031005a 0x7ac2c7858d0b12 0x4a42258a790236) (w 0x18e2103c10f041a 0x15ec2a9855502d6 0x20fc3628481031a 0x194419784771182)))) (q (q (q (w 0xa1414d865b0caa 0xfcc52a83d70db6 0x1c944a689350586 0x1d64372875f0e9e) (w 0x1d143ae874d0e06 0x16243a487410ea6 0x636225858f0b1a 0x1a0c04b853d0411)) (q (w 0x1a2407a818d04b2 0x294013802f017e 0x7ac2c482070466 0x23b408781290236) (w 0x18643b1418d841a 0x15a42b7818c840f 0x74c0d3855900fe 0x78c123820704ba))) (q (q (w 0x19f20c6c07911da 0x74431b42078772 0xcbe0c680790396 0x293203fc07900fd) (w 0x23b409a89a704b2 0x14f6197818d00f2 0x294c2acc13d0711 0x97408685690bef)) (q (w 0x1e4476807f0a7a 0x15f203cc32f031a 0x1624263843d0432 0x120423d407f8b1a) (w 0x16cc18c84e7050a 0x15f436286cd11a2 0xcc409c8768831b 0x203429488088433)))))) (q (q (q (q (q (w 0x197c2948a18865f 0x412198c32f000a 0x12a223dc457000a 0x78c3bc453d824e) (w 0x18de0dc81348c33 0x207231cc3950a81 0xfcc3f746558a52 0x24b427446878e7e)) (q (w 0x162421e84830a22 0x6f412e46b78b1a 0x1b6e1ce85d08d7b 0xe3625282b30719) (w 0x26f23bbc4830aa9 0x1d1a3c7c58f0b12 0x1d6a452c03b0ada 0x16842d848ef80f2))) (q (q (w 0x68247bc96f0b43 0x78c11941c7838e 0x78c515424d849a 0x16cc2d88aba91f3) (w 0xd14215892b8cce 0x1d142c785890362 0xec3a380790eb6 0x7240e78618925b)) (q (w 0x254607686e49277 0x24b437249b7925a 0x92c05f82331276 0x24b63aa803b0e8e) (w 0x1b943c783451255 0x1d5401d87471276 0x1e3e0d380790eb6 0x4a43448a450e99)))) (q (q (q (w 0x1d6407a81cf041a 0xbc013856d0e9e 0x1e3c11980a5018a 0x1e43ad803b0e8e) (w 0x1d44313892d0e4a 0x2af43ad40c584b6 0x1e3e01d874700f2 0x1d7c2b1848d0ac1)) (q (w 0x1b3c1d683b9113a 0x8d43c785810cfa 0x1e43ad858f0b12 0x97438187510e4a) (w 0x3163a889b7018a 0x16241dc8a8f0b45 0xaa4132448d8b1e 0xc1c3a68a9b066a))) (q (q (w 0x3b403d8689081e 0x1c0188029004a 0x4a40b084dd03aa 0x97410681710272) (w 0x1d443aa848d0ebe 0x8bc115856f0e06 0x131c2b4875d018a 0xec3a3856d0eb2)) (q (w 0x158a062c0790eb6 0x18641064161875a 0x15bc3a7448d8eaa 0x130c3ac82c30f1f) (w 0x5ec4a683170576 0x44c09a8acd02e2 0xc2401d87470b1e 0x1e4549875a9257))))) (q (q (q (q (w 0x25c07681d4925b 0x91c104825d0736 0x1e401d8747149a 0x25fc1e28750812f) (w 0x4d456681a70dca 0x1d1c2c780970226 0x15841d6875b0076 0x25e03c855f027a)) (q (w 0x23943a6892d1255 0x1a5c3a888d1086e 0x72427486e512fe 0x25c30c8135034e) (w 0x1d544a48473027a 0xec3a3858f0b12 0x15841d680790eb6 0x25e3a2855f0902))) (q (q (w 0x112c495c3a708fd 0x129401d87470ada 0x1d1c3b4813f00f2 0x9742b082b50076) (w 0x24b601d87470492 0x3cc39283f90ea1 0x1c31349b781da 0xacc1588562937b)) (q (w 0x28b61f6878e8563 0xec3a38751018a 0x79c0f185409463 0xec30b87469483) (w 0xe9c434874c948b 0x9c39282a10586 0x1d643a780a5017e 0x8142b6856f0466)))) (q (q (q (w 0x157c1cc8a41148a 0x189c1d689bd0eaa 0xec3a383c50ea2 0x26f61c4825c8543) (w 0x2a5c0cf4a45827e 0x129409f819e9493 0x127c5264a4b856a 0x156c524892d1496)) (q (w 0x1d1c10681e30542 0xf14518492d8076 0x22943ac492d925a 0x1d6c2388097098e) (w 0x4f42ad896b0252 0x93204bc2a1125a 0x1e41f1424d817e 0x24b415080970ab6))) (q (q (w 0x4fc3b489bc812f 0x1d1c150c10f027a 0x229604b85630076 0x1c9427483f313f1) (w 0x1d643a780e1098e 0x5e42b6856f0462 0x9241ce839f034e 0x8342468a41026a)) (q (w 0x1d6c01d87470b12 0x12042b0852700f2 0x8c645280970ac6 0x1d1c124820b0465) (w 0x91c119448d8076 0x1d542468a4d0c32 0x1236452803b0e8e 0x231439283f30af5))))))))) (q (q (q (q (q (q (q (q (w 0x13a43138699017e 0x1234116825d034e 0x15bc3ac874f098e 0xec3a385890ada) (w 0x158429380790eb6 0x8c404b85630902 0x8b626386b6812f 0x1d5c03fc48300fd)) (q (w 0x91c3ad8a4d024a 0xec3a380790492 0x8c6294811b046a 0x1d7203fc52900fd) (w 0x8a410687590462 0xec3a3856d0ad2 0x23ba118c0970ebe 0x123604b875f0906))) (q (q (w 0x20cc0d3869709d1 0x46c263846b04ba 0x15b410687591202 0x8c42b4858d0b12) (w 0x1ada452c03b0e8e 0x15b43ac84c71346 0x15a43ae80970ebe 0x75c01d87470462)) (q (w 0x123403c875b114a 0x22960d886e4891b 0x120419c86c90e99 0x1b342d984e909d6) (w 0x1c9437283f30b46 0x69c51880f101e6 0x25c3af858904ba 0x112c24687570eba)))) (q (q (q (w 0x15bc3a782310ad2 0x1d6401d8747098e 0x67c09f84a88463 0x138c11881271132) (w 0x112c2468757012e 0x15b401d87470ad2 0xec3a380790eb6 0x25c2b4875d126a)) (q (w 0x294a04bc03b0e8e 0x26dc0624231951a 0xc92062c1d501e6 0x972014c0290062) (w 0x4e40624031844e 0x8bc115820d04ba 0x189c0ab815b00f2 0x25e01d8747012e))) (q (q (w 0x3162c986c713f9 0x1236480848308d5 0x158a477c35509f9 0x1514062492d9316) (w 0x127c4c58130818b 0xf9e1f385109317 0x1c6638c80050e0d 0x26de40180050cd5)) (q (w 0x27e63eb80050ed5 0x1cc2475c8eb0031 0x3a43e18a318152 0x52c28a887e9493) (w 0x1456945158076 0x2b4a525c7790232 0x152c43580050ef2 0x1aa42ec4a558232))))) (q (q (q (q (w 0x52c05487388d53 0x175c455821f0442 0xb0c3f14a599492 0x2e45184a6b8fa6) (w 0x2a16161869e9463 0x22ba546c59b0da9 0x166c42a4a8f800a 0x2cc05c87248b37)) (q (w 0x106c20e874c9527 0x2ab6055872a952f 0xec0c788770f85 0x2a3e3f98a8e9567) (w 0x2aca55aca9513d9 0x1243e14abb8092 0x2afe0a58aba957b 0x208a565c35909f9))) (q (q (w 0x212a566c2af056a 0x1cb2568c26500ae 0x16542c8472d883e 0x15c48645918076) (w 0x2b6e4cd86ec95a7 0x1ac2570c259012d 0x7cc0f085330c0e 0x117422c855c83e7)) (q (w 0x15762638ac28a67 0x181e2ca833902d1 0x1722358c8a907ad 0x12407445c9906a) (w 0x1552571c0b91153 0xfd43124ae590c6 0x14c42d64ae787ee 0x1a3425a45ad8a52)))) (q (q (q (w 0x2bae1f6842a95d3 0x2572326c64d0631 0xb741924aed85ba 0x131c574859095df) (w 0x1e0e3c185e695d3 0xf5a578c45108d5 0x264a257c581095e 0x16cc2c849938286)) (q (w 0x16541a28aea95e7 0x8843b9861295d7 0x106401d823f0152 0x2e41f686928ee7) (w 0x2bd62cb84190076 0x26ca57bc1ff1199 0x2bee5028af99336 0x2812534c4a114d1))) (q (q (w 0x21c45024afd8bbe 0x2464180828295ff 0x74c5654b0189f6 0x2c0e1f6857e9597) (w 0x275601d814b13a9 0x2552580c3971601 0x21dc0c74b058d2e 0x2c2616189d0960f)) (q (w 0x13ec27e84db0d09 0x1a141ae83608d0b 0x1a160a5821e86c3 0x2ba2585c12714d9) (w 0x8542f44b0d887a 0x2c3e2a684e88bd3 0x257a588c0570f85 0x48c037495f8586)))))) (q (q (q (q (q (w 0x52c202887e9627 0xfb44ca8ae2880b 0x13e258ac5970076 0x21c44dd468b8d16) (w 0x7144f64b178cda 0x212c2164b19892e 0x3ac43b81929637 0x5fc0bb889690ef)) (q (w 0x1bbc19a86fa82ef 0x128c30c489794b6 0x2ac4cb4a5b9116 0x2c7e1ce8a40963b) (w 0x1fe24b9c9730ac1 0xcdc3e84b218b2a 0x2c8e214842d07da 0x68a592c05701d5))) (q (q (w 0x4020d1c1bf0246 0x13a080c119000a 0xdd41c282e700a6 0x21c41ea83d710ae) (w 0x179c42988d70546 0x2ac1f789cd0daa 0x1e0439f8821009f 0x2c720dfc7cd1016)) (q (w 0x15142f34b1d87de 0x13e2a2804e964f 0x2ca619a849104c9 0x1faa595c3ed0de1) (w 0x215a596c73b0156 0x215a57cc3ef15f2 0x2e451e4b2f90e2 0x2cce092806e9663)))) (q (q (q (w 0x2cd6136826708ed 0x1cf259bc61913d9 0x3043b54b3987f2 0x250e4a1881a9677) (w 0x1f7a59ec2cb096d 0x9843964b3f8a8a 0x2fc457425f84be 0x224e449819084c3)) (q (w 0xf525a0ca410ac1 0x18ba15ec3d7057a 0x131c3ee4b43800e 0x1432e4b458fb6) (w 0x2d26002864a968f 0x1dec40287c71165 0x2d361f687e89697 0x28025a7c5370abd))) (q (q (w 0x5fc27c4a018296 0x2cbe597865a96a3 0x1eb43ac8ae30df1 0x1d3457186ee96a7) (w 0x1d3c02b8a4896ab 0x1eca5abc7a50fa2 0x1dde3d587af0eee 0x22861f788a110ad)) (q (w 0x2d66375814b0df1 0x3a4452c8a50eb5 0x2d6e46088710322 0x206c39f86b90fdd) (w 0x2a43484b5d8f66 0x1ecc39f875f16bf 0x2d8e42b8b5696c3 0x2d963d1887f0fb5))))) (q (q (q (q (w 0x2d9e3d7814b102d 0x1bcc269804d0991 0x2cbc5054b698fa6 0x19b40a58962965f) (w 0x43c08981d492c7 0x1f6c569875896d7 0x1e8c02b874696db 0x1d1c264875a96df)) (q (w 0x132e0a584ca96e3 0x2b423b7c76f0f5d 0x15244074b7387f2 0x1f740d886ee96eb) (w 0x2dde03c814e8ddf 0x29245b1cb630e55 0x2a3619b8a8c96f3 0x11f25bdc64506f1))) (q (q (w 0x1fa25bec4810236 0x10f45614b5396a6 0x2e060e5825c96ff 0x1b725bbcb770031) (w 0x143b64b838092 0x1fbc58e873e970b 0x9740e980f4963b 0x2d264038b48970f)) (q (w 0x2e2638883b90fc1 0x2e125bccae116f1 0xee43d94b858fca 0x2e361dc82869717) (w 0xcdc37f83b90dc1 0x2e3e214842b1712 0x2d8a5c8c87101d5 0x1c2a5b1c74716de)))) (q (q (q (w 0xfe439f4b6f9716 0x2e4e1fc872e9717 0x1cba5cac3ed0851 0x19b44388b11162e) (w 0x2e5e1f68b8e962f 0x2e6633188c51605 0x4e409f87691259 0xcd441d4769821e)) (q (w 0x108c214842b1712 0x2e760d881909737 0x26aa5cfc8e700dd 0x1de24cac3ed132a) (w 0x15e459e4ba190d6 0x52c44082550086 0xf3c0c1856b0eb2 0x10e46087470612))) (q (q (w 0x114427b823d1295 0x2542228c5530902 0x267c3ae4579868a 0x154a440cae10ace) (w 0x1b6441f86d709ca 0x9441278b8489cb 0x1e8c4ca87d09297 0x253444b8b1a92a3)) (q (w 0x3b449f499595c2 0x1fac0d882ac9637 0xab61f68b2b169a 0x2b844ab89711479) (w 0x39c02b8970967b 0x6c42644ba381d6 0x725d2c049068a 0xa5450e89eb020a))))))) (q (q (q (q (q (q (w 0x9740e780f4974f 0x2ea6086810f04a6 0x2eae2af83c70949 0x26ac5ab4bad8ac2) (w 0x2d5e336887116c6 0x3825b1c3ed15a1 0x2ebe128825d02f2 0x108c34e8b571735)) (q (w 0x2bd45324b5795c2 0xaec34f4bb196de 0x2e5459186f09767 0x2c8a5cac8350cc2) (w 0x2e3c5cb8b2b14ca 0x19844e38b5c972f 0x1a742eb88351156 0x212c5cb49c78846))) (q (q (w 0x25425aecae1129a 0x3b45ae4bb59712 0x14641d28560976f 0x157c23885248a33) (w 0x243412889a29773 0x11da5ddc94d01ea 0x158a5dec3ab0ab6 0x145c5de83a708e6)) (q (w 0x2ee628c820d1772 0x146c2b0820b1255 0x2de2495cbb90a42 0x2edc4e38bb500ae) (w 0x72c5a8825c9773 0x159c4958bb896a3 0x2c5c3d04bbd8aca 0x3d421483610f6e)))) (q (q (q (w 0xf0412e82510d3a 0x15845d681cb075a 0x27b40f2851b1742 0x108c0c1854b122e) (w 0x2ee21b0cbbd0ace 0xd861b085650ace 0x24ac58bcbb71751 0x7443474bb78846)) (q (w 0xeac1d689951773 0x159428c836b052e 0x2edc2118ba901da 0x2ede0768ba88a33) (w 0x108c1b08519162d 0xedc13143618ace 0xf5421480870762 0x22ac46b86611402))) (q (q (w 0x2bd42eb883505ce 0x2e41f689ab0d3e 0xab6156842884c7 0x1bc43758a010df1) (w 0x21c42db80eb0092 0x2ae228cc2ad0cda 0x9741288b1782fe 0x146c5d68bbd8396)) (q (w 0x24ac4f681e50ef2 0x1bfa5dfc183122e 0xee441d881b174a 0x2f06211851916de) (w 0x26dc519844d04c5 0x298a226c779170a 0x2c725e1cb6f1376 0x39c48a8bc305ca))))) (q (q (q (q (w 0x822172c69d138e 0x9b428b89450126 0x93c12e84f50d92 0x13d423d86c88127) (w 0x2bd4519447b8396 0x974128894b163b 0x11ee195809308f6 0xca43788bb30dd5)) (q (w 0x271c07580410092 0x28724a5c4230d3a 0x247c36488430a3e 0x21cc4a5847b15ae) (w 0x27b422f829511ca 0x2b842b384230306 0x2d4223dc3610aca 0x17f45e08351094e))) (q (q (w 0x7941058521089a 0x159427f847b03ae 0x159c1b08ae1177e 0x22d417c84fa889b) (w 0x11ee1ac81d30f7e 0x1fa23dfc24f1161 0x10ec4d487ad15ea 0xcac1a9892110ca)) (q (w 0xca419386610576 0x2f0c0208b2d0852 0x1a744e380eb01ce 0xa54439847b01da) (w 0x108c0c189ed08be 0x17f407682e486a7 0x11341a9820b0a42 0xd842118565177e)))) (q (q (q (w 0x23921a9cae10ace 0x113614a847d15ae 0x21e442e8547103d 0x2bac37f4843885a) (w 0x108c1dc8a651076 0x26a605280e09297 0x10324e3cb1d1709 0x108c1724b1d85f6)) (q (w 0x147c43242e595c2 0x2ece4a582ac8a3f 0x212a5a9cae116a5 0x246c1568bbf8082) (w 0x231c1d683a70d1e 0x434211820d0272 0x146c2b04bc18aca 0x75c5dc8519075a))) (q (q (w 0x1db228cc5651782 0x186c335876704c6 0x1bc457a86ea84c7 0x19b443880eb0092) (w 0xc741d583ad085a 0x286a30dc6530656 0x286e1d588e5075a 0x2d3434283ed0f49)) (q (w 0xc7c27d84c50b02 0x22ac46286611436 0x10407585d7106a 0x75c291861b0066) (w 0x36409e849b041a 0x974529823501ba 0x44457081d106a2 0x57c2118bb71752)))))) (q (q (q (q (q (w 0x3660c1810d0aca 0x12437880b90dd5 0x21c406ec0eb01ce 0x98c06c8bb30cda) (w 0x159c27f8ae10a32 0xd4c5db83610aca 0x254206cc5690846 0xeb412e81a715a6)) (q (w 0xbf44968563040a 0x2d8c325415f892e 0x972131c76d0ed6 0x75407a8351849e) (w 0xec43c243538226 0x254457a833b067e 0x1f443ea87dd0d3e 0x141458143618f46))) (q (q (w 0x175c11f8773118a 0x1fac40e87af0e76 0xd8402b8ad116f2 0x2b84211869d167a) (w 0x2eec1a989c686c3 0x5c1b080ed112e 0x108c0c1815f04c6 0x57e08d80d915c2)) (q (w 0x27742b1826d1535 0x22d20fcc49703f2 0x1db41348af50656 0x2eba136c76701fe) (w 0x3d4002809905f6 0x9c1a9836d123e 0xb7c45a868900b6 0x57c43d81f904da)))) (q (q (q (w 0x36421184ab0ad6 0x60c4f6820d122e 0x22fc1d3856282bf 0x15c43b4361892e) (w 0x1d9c3b5866b0296 0xd4c5dd80048a0b 0x213c39745198306 0x1e8c3ee8b9312e2)) (q (w 0x186e5b68ad30a47 0x1f6c40b8b730e71 0xcac05289c48d3f 0x10a23c2c30707d2) (w 0x1e141f58991177e 0xe9454d82d7007a 0x9741028561075a 0xb5e003811309ba))) (q (q (w 0x17e40c9846116cd 0x15c07585db0b66 0xb5c49684810a46 0x3b430d81a70d3e) (w 0x541b085050a32 0x245c57084231502 0x112c08d818313da 0x27aa16bc20d0ae2)) (q (w 0x150407f8561074a 0xd4c1b6891f04ea 0x2a442744dd91ca 0x19ac32e851987f2) (w 0x1a22291c7670c96 0x3b429182dd00b6 0xa441b0829509ba 0x57c225857105ae))))) (q (q (q (q (w 0x108c0c1820d13da 0x29ca0afc91701b2 0xd4c01e807b01da 0x42c54d84bf0976) (w 0x245c479847f05fa 0x3aa01ec56b0ac2 0x13d4472894d172a 0x15ac01e8bad03a6)) (q (w 0x2b842118183074e 0xf62b083ad0abe 0x63c216833716b1 0x17e43308b650217) (w 0x253407585db106a 0x2eb40e984f511ca 0xf422583a708fe 0x15842af81a7075a))) (q (q (w 0x7a40ff820304ba 0x2b840c1815f0416 0x141c410403d81b2 0x2dbc1dc8a6514c6) (w 0x235c46286610852 0x3ac2eb88351156 0x2ed407680570d3a 0x57e570842316ba)) (q (w 0xcac0758bb11371 0xb5e34488b50082 0x15ac0af826d05be 0xf40c1820d13da) (w 0xb5a136cae101b2 0xb5e2b585fd097e 0x20e4410854912ad 0x186e21183b91712)))) (q (q (q (w 0x204a3c2c5451431 0x285245fc5450a8e 0x2a7412e80f504a2 0x25464a6890d034e) (w 0x206a4c8cae11745 0x2ce421449b996c2 0x19844dc83b90a8a 0x26442eb88351156)) (q (w 0x14144a880ed167a 0x141606c8ae10846 0x97455c82510f7d 0x21cc47284f509de) (w 0x112c0c182950d92 0xc82277c45f01b2 0x11cc0bf892f05a2 0x74c56584fb04ba))) (q (q (w 0x15c428284ef06b2 0x141608d803d01b2 0xd4c4ca8bbb1719 0x20723dfc4230306) (w 0x10b42a28b93066a 0x22ac33089b91736 0x2cf44c885d7106a 0xee44558b60925f)) (q (w 0x1a7c4c8892f0bae 0xf457087bf01da 0x22d234fc11b01b2 0x741d58ad707ca) (w 0x15c414a86c910e6 0x27b422f85050d3e 0x112c01e8183041a 0x17f2136c0d904da)))))))) (q (q (q (q (q (q (w 0x15245c145058896 0x1a7e41c88210dfe 0x151c37f47bf8772 0x21d4216884310ba) (w 0x210e41a85b50cc2 0x2c324a8c5491041 0x1b0c4bb49c78a92 0x2394133828f134a)) (q (w 0x10a421683eb0656 0x20842a488748d87 0x198436183b91072 0x37416b88350b6a) (w 0x60c0e9856b02be 0x2d5a16bcae10846 0xb7c08146c38ad6 0x3b4361832504d2))) (q (q (w 0xb5c1a9807b00ee 0x45c01e84230306 0x239c12e82010406 0x9b406c81e90416) (w 0xc6c15d83e885af 0x40c14283a90182 0x42a361c8f308fe 0x2e3c1f586c30c36)) (q (w 0x17e431d866116ca 0x253407585db106a 0x112c1058ae102be 0x3041f4410b81b2) (w 0xa3c1d481030ca6 0xfac19588e504ce 0x1bfa0afc429085a 0x124361c6fd0a8a)))) (q (q (q (w 0x1984438884d01d6 0x1efc0af49a58cda 0x42c2828571134a 0x108c0c18b8703a6) (w 0x9740d3811715c2 0x3640f4820b11ce 0xee445589b88217 0x57e4c8892f0bae)) (q (w 0x57c2fe8aef05c9 0x1ec03b80ed0a46 0xb5c225810b06a6 0x82c0f488e704ba) (w 0x108c0c1803d04da 0x2c5437f403d81b2 0x1faa085c7b30fde 0xd1402487af0f86))) (q (q (w 0x57e214842d1656 0x9b633088bf1099 0x57e421810b02be 0x10a421683351725) (w 0x214457688b485af 0x744328ad7143a 0x117c14a88730d92 0x271c40f401d8952)) (q (w 0x208440a881b1286 0x43c59942e58f66 0x10b4136810a8a47 0x13f4529832b0ad6) (w 0x2b84037813d125a 0x364291810d021e 0xf40e88423176e 0x1bac2638b7e8217))))) (q (q (q (q (w 0x9b637c86fb0dfa 0x12443c8b670325 0x2274460896104da 0x21d42f389cd10ba) (w 0x15ac17288bf0b36 0x108c5db8a0702be 0x148c085811115c2 0x43c037811b0306)) (q (w 0x1a7a085c03d01b2 0x43c037813d0ac6 0x2b845db83ad0a46 0x108c01e810b0772) (w 0x212c214403d81b2 0x1fbc3f083ed00ae 0x91c3c288528217 0x4d4076825d0d3a))) (q (q (w 0x57e0e9856f0846 0x112c1b0810b16ba 0xf42b6856f01b2 0x15c57c426d95c2) (w 0x11ec4d2842885cb 0x1a7e57087ef07da 0x3642b684ef0a09 0x1a7c0af84ef807a)) (q (w 0xd842b78ae104da 0xf406c856d0896 0x245c4458b3682bf 0x2e1445f86ba84db) (w 0x27b444581e3050e 0x254440a450584da 0x15bc282469f917e 0x364570818302be)))) (q (q (q (w 0x24ec09a415f807a 0x2ac3e845058c32 0x3ac07380570e5e 0x1a74214866d10e2) (w 0x108c4ca80ed0ade 0xbfc4d4478595c2 0x92c4e2809905f6 0x3d4195891f06da)) (q (w 0xbfe211835311ca 0x2a6c14189f31439 0xc9c194834d04d2 0x19b443880eb0082) (w 0xbfc076869d0852 0x1e14148856f052a 0x60c48b856d0896 0x207217fcae10846))) (q (q (w 0x214c2a287df15a2 0x3b42b7810b0d3a 0xbfc57089950846 0x42e06c803d02be) (w 0xdb62b6844b0039 0xf406c82ff0216 0xad4553410b82be 0x78c49684a504f6)) (q (w 0x211c400478593da 0x2d2414386190662 0x2a0c42347bf83c6 0x210e37f885d0df6) (w 0x27b43df81150a09 0x1a7c42686b50f0a 0x15bc15645058f0a 0x1a7c43a889d0a0a)))))) (q (q (q (q (w 0x42c0c1856d0f0a 0xf406c8ae102be 0x43c09283888217 0x1a720afc1d104ba) (w 0x108c42982ad8ade 0x1a7c0e8825d0496 0x1416570815f08c6 0x1efe40e8545103d)) (q (w 0x2c92425cb3f0fc1 0xb5c336884b10e2 0x2e4c42942d78f7e 0x97412582d712ae) (w 0x17f45708995039e 0x4944c5856d0896 0x152440842d7821e 0x15243ef4851903a))) (q (q (w 0x281c4de48658fb2 0x446088810f0ed2 0x97245fc50505ae 0x92c156491f8452) (w 0x12442181cf04ba 0x214c42a84230dba 0x22fc34f884d0d6a 0x42c2828ae105ae)) (q (w 0x2e5a085c0d9007a 0x298c2b780ed134a 0x29945c4805715f2 0xee42b6881b0ade) (w 0x73c23d84ee839f 0x15b42b7844b06c2 0x364085803d15c2 0x20f41268286839f)))) (q (q (q (w 0x13f419281cb00c2 0x129c1958acb0ca6 0x299417681bf0d82 0x203430d856d0ade) (w 0x60c0e7826d0d3e 0xeb401e80d915c2 0x25520dfc10b0772 0x11cc53b41cf8b66)) (q (w 0x1864002820d0a76 0xb5e2b08563122e 0xe7c07a80bf01c1 0x15040e48179073a) (w 0xb5c0898249026a 0x2b84211856f04c6 0x29920bcc3ad0ac2 0x98e56883ed0ade))) (q (w 0x2b840bc881f1712 0x42c1dc803d01b2 0xe5453b42d7837e 0x15bc277c295143a) (w 0xb5c1b685610a0b 0x42c1d6803d01b2 0x2d7837e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14794586003383372562438),(2,1026919682631073931),(4,9664806928),(6,15532473782929018912775),(9,16617053857904990317674203731435069449),(12,95663820357678),(13,118761350357193),(14,74962330121229603584991400),(16,126033247002113479417102347),(20,114363102224523),(24,102816351125675),(29,516155),(30,56219773415463970324865049),(33,4828604119184278615431952191761028888962252817),(35,100949106390483070995275783),(39,11693362450278240549535038001344704704110951391261),(40,616566986015765833424005963970),(52,136355213410394),(55,133053390684326),(60,1974335),(63,299616250293822049561925353510),(68,8458230324886133988179460195852314),(72,13097638680886774136866),(73,4929222290610170205720263557267613),(75,516126),(87,85837127803408787347546131),(90,123615100291544634567647238),(91,932341891634380945),(97,86322065391674),(98,4464630031478080127036),(108,73446966344972436064428057),(110,708167595791243879979822735391),(119,8412566580757278351528),(123,2089335797133173826439968242941962),(126,29922832695026112912244742),(127,13020487818),(128,1026919682631098536),(129,13020586122),(130,1859722),(131,14905419600110310195234),(132,13020536970),(133,38689205319405179882430489),(136,9187568551774012268713),(140,107214464712872),(144,1324114368224616454),(148,126455515512999),(152,136904701575337),(154,12550799533),(155,299617157098853710880727302224),(157,13423141001),(167,131956429144110),(168,10994736874783114616842),(175,133057082089641),(176,16712007769),(177,1053944578930204810),(179,1835103),(180,316948317538182079435732664368),(183,34714588992007733638362148760872782241240764186690),(186,381139348316336702776378328410316899295249),(187,1121528813870096557),(188,2776772210429767669807568860733425368221212703),(197,747785909949321007411742761002),(198,2576043713274060849420863381236705144171102222),(209,96218610016398),(215,13577348635934796931113),(223,596737878542780490640416563225),(227,1085463728873414798),(230,136905506881747),(231,128453091209501157257248785),(239,14020102016151365050397),(240,1378164161628233746),(244,133053390684339),(248,1801471740275482642),(249,4427745561524495081490),(250,4237642502641024136902981601790237691821367330),(251,1089999768255258822),(252,1121528813870416079),(254,103915124400158),(259,36573990976946256295993369),(266,96768768655499),(267,1026919682966675598),(268,1094501165839032494),(269,8486529193589360418918),(270,316948317648898574874971881534),(278,2454458798891753089544430339637296),(280,614091106010991057464523587752),(284,1711434386102509621),(290,108203325476538536287526950),(294,842272647530389643),(298,15975150616248928559146),(299,8892357567059194142887),(303,2914887338908084027406),(304,1008909131405549664),(305,41209860959732043720397643548471975967),(306,1585329197751697487),(310,9187564042673940971688),(312,14794739153262386675778),(323,1116991675178483832),(325,1468216364308684806),(326,75264598424577164344623298),(328,1121523315976560841),(329,15637741705),(331,126457663258823),(334,4280081522647210885149),(336,15637897385),(340,106696891032379381192032336),(341,127243279833567804797796360),(342,123157852946525),(344,16711819465),(350,470969905499491962500187657180306317983750),(351,8966135550450710519986),(357,12175256455500821782538),(358,12175328513094859710474),(359,12175328519691929477130),(363,571979077757072885142434078745),(364,11946811561),(368,981897982156300426),(369,8634058125027780444298),(370,264948488215860273459614703645),(372,1630361895557636173),(374,1089990971088298185),(376,11745468558),(382,136905574195431),(383,2776772210429767622760103494506279536643399711),(392,136903694917813),(393,132503232192542),(394,8301953677456122576942),(406,134706416484541),(407,136355684065397),(408,9150675030637351862389),(421,8265082710607321956496),(424,12148146333),(425,8855446061214596399248),(432,136905372786914),(434,8265100726655300206736),(436,1080987069898670224),(437,16711827657),(441,8412728729037172129949),(443,916177787656892921771339759700),(444,1522279351851835410),(448,133055538430163),(452,133053592010918),(453,1085491219280551951),(454,8855486620551492485288),(455,68917073725758914401157277),(465,264947581521500075432136097806),(488,1040445877024833680),(495,123159329341583),(497,1121530463741403303),(499,316948317648898580372798275634),(504,4206235996807699521554),(514,264937908971150433195214979086),(515,2596428235151315378489095767769102),(517,15237587128865224638526),(519,123160135155868),(520,932353984919879819),(528,14462679751585358790686),(530,8302021236950171861131),(535,1008926719497068587),(543,74055303670081061448696002),(544,194621209362531),(545,194621209395299),(546,8670992151613790937178),(547,8597218685024296616130),(548,16242229475),(549,16242262243),(550,614090803558053596945913790608),(552,19084694329225582801136254401421434409698751250447630795702306),(560,13577312603838975057999),(561,136905439977641),(570,133056142303399),(573,8892384612849033011345),(582,7261701871812937226834696917532702),(584,13023977838920633810992),(585,5719067188479759204383),(586,75264118786709951224545474),(588,8892384612849704247497),(594,1080992019110232232),(595,1117020816129196200),(596,9150666051479267508390),(599,63145347830451359732031829871780257818),(612,279806790595928940866865324046),(613,264937908971150434294726705166),(616,279807395206457740615961870370),(617,8265069165717538734161),(618,13429734148749316948012),(622,22747317947840158655727797582747452600381869449360),(623,130307833176236),(624,131957301805228),(626,21270102396309608108088329310923530302),(631,9039994594235728462031),(633,8892398111550401233038),(640,1085463729074946190),(641,114363101438023),(642,9039994594235594170555),(643,63145348290971401981518527232611934237),(646,35969786294545371128881181),(650,32644945066125572801159182),(652,34156102444226650631823389),(654,134704335896755),(655,614091710584567817325323550918),(657,133056410632361),(665,16711983320),(668,136905372426419),(670,9150666051479267565736),(671,136355885498548),(672,134706416484532),(673,69288362304750345027323214729816006682),(683,932356186829086859),(684,1089999215613345961),(686,13355951674954057474095),(699,123709890969801),(700,707127270414360606),(712,1909591120775200827),(717,36574359911844774796722238),(719,68917073748282960992862402),(720,1715933587616432176),(721,14020070494803673833564),(722,14647012050793696149510),(723,14315123789751604543522),(724,14942159955973048975366),(725,15089733908562725388294),(726,299616854350871959857212489762),(727,2332742054721694262400277683683342),(728,1657386792460615728),(729,3481969),(730,3514655),(731,3547451),(732,129200737411102),(733,14499591230488700059682),(734,14647165183078376472610),(735,279798327856941718981478326286),(736,3481873),(737,3514641),(738,3547409),(739,316946806048821131826755403793),(740,2351385),(741,3449113),(742,3547417),(743,3416349),(744,75264561576132710451806408),(745,3547421),(746,3023135),(750,38689980082641980958654478),(751,1292603469719126078),(752,14794739135668052885538),(753,124523639335178673135697940),(754,14499591248083033849922),(755,1945625415687847998),(756,8633913992795529773222),(757,1040456870933176495),(760,136905506881717),(761,3383599),(763,599235825428683340252454420649),(764,3481903),(766,127008761307302),(768,1085496716772638891),(770,2170450587824091647890718030249998),(771,292188005373780471724066078737),(772,3252579),(773,3252563),(774,13688060625574446301264),(775,15385435771892159299610),(776,299615645646399760565159534609),(778,981870486714032187),(779,134704738558132),(780,1026923531391565992),(781,2765621836168460110119715179091922339104022553),(782,14647165200672710262850),(783,4243215061047237607486),(784,3285357),(785,3318099),(786,14942313105852063088706),(787,1130526),(788,15052993570294320398402),(789,30226244894692669781499910),(791,15436169318),(792,3187019),(794,3023183),(795,12550791341),(796,134706416476340),(797,3481935),(798,3514703),(802,3187027),(803,16241475698),(805,16107257968),(806,827013768165550123909087092750),(808,3383643),(809,614091105900292577526392905928),(810,1090003059340124272),(812,9039931532844889342146),(814,10470113308),(815,16644128888),(818,129198857633821),(820,16242204859),(821,15704604778),(823,15705358563),(824,136355079839911),(826,100949253964441708053258310),(827,3023207),(829,3449191),(830,3984933617467858059293),(832,111829918476951087208980562),(833,1013427025824710702),(834,94904624722236330264117295),(835,1117012564825276509),(836,127007486197902),(837,75264524646614665025421484),(838,3481963),(839,1121528814071316649),(840,11585037195888474431514),(841,316941969976585266139402330138),(842,34155733486843123370377230),(846,123159933321309),(847,136355684073591),(850,124524082331790107717861432),(851,3416435),(852,3039519),(855,1058460275534053515),(856,1906774311216278323433512003518490),(857,68010231737543660301041803),(859,20106926480521241346459497879342301232),(860,11585037213481465929757),(861,531478088451293246),(862,12617900201),(865,1117025758159495184),(867,1715941834691952702),(868,127558852821199),(873,1094498417932353582),(874,38689980096170376120893502),(875,38689980181746465756643390),(876,1891582220159402046),(877,616568195199875894981376540872),(878,4722897959306882441230),(879,1085496168627699915),(883,614091105900292577526392914120),(886,1558295504352436253),(887,8855364976073895190575),(899,1130520),(903,381132868086438622484051445136945460682762),(908,98967590600728),(915,34155069322977379661070353),(918,23879015370797896071069710),(929,202866002714655),(945,11678072878),(947,12483379258),(948,136901748465833),(949,13825556558),(950,14630862938),(951,8855274904080005603375),(952,616567288431679164021198151879),(953,436881602803654685),(955,62478746433753490595119764931848126520),(956,1026919683100868776),(958,1085489020191482032),(959,111225898316026438285582384),(961,316948316837003123958430908442),(962,75264561576132708505338024),(967,12550094878),(990,9187568546825404874959),(991,1117025764601946224),(993,1288079525166702606),(1041,133605361385670),(1042,8264925050529462878257),(1043,16712007905),(1044,1612353544764842051),(1045,1612353544764842019),(1046,1026942225639678146),(1047,113813011112078),(1048,13208413754460270772294),(1049,3383655),(1050,3383583),(1051,9150621011627119288416),(1052,1117019166458298457),(1053,1117024664016519257),(1054,95668988412047),(1055,3449209),(1056,2596448045819939095722619451408464),(1057,62478746438708274690195847138108907536),(1058,1094503917638443206),(1059,13872496542763753201752),(1060,2892063),(1061,1117025762320244814),(1062,1860057022767808574),(1063,34156102421708652494954522),(1064,1090003066655006832),(1065,38689980096170376120959038),(1066,38689980096170375852458046),(1067,10551947471814895312910),(1068,36574286196931022469922886),(1069,2892091),(1070,8855473062466563088465),(1071,3481959),(1072,316947410622438425180156444710),(1073,1697927436182470718),(1074,1089997567486255182),(1075,1026940026280878283),(1076,68916778559838786648817806),(1077,1876088),(1078,35667481124734560054673470),(1079,8412670175645416308881),(1080,3547423),(1081,15369625702),(1082,1927611017178366014),(1083,28412044368901200370982926),(1084,12987016787982040104977),(1085,1121529362753642697),(1086,936862535705018507),(1087,91277847263391892245962766),(1088,66193153159353532269584414),(1089,981898531575742554),(1090,34458075442046894512341010),(1091,8634058125577939419334),(1092,936862535705477259),(1093,16174768301),(1094,108203214805083494590242886),(1095,36574175489444981240283174),(1096,91276814245717717129936913),(1097,11142112671738234265614),(1098,11179150281119902154766),(1099,1080977169931051089),(1100,127558852821167),(1101,3121505),(1102,3514721),(1103,3121439),(1104,2596388618048149606725836469411854),(1105,38689205310393581507395598),(1106,1080943078694838302),(1107,2892123),(1108,86441664369580860888006673),(1109,3416379),(1110,2580767),(1111,15033516128),(1112,1026919682631073959),(1113,2028448957264014187371642338213922),(1114,127007553347786),(1115,74962293209725405033259175),(1116,132506654728362),(1117,8412728724089973891266),(1118,8892357587952331268290),(1120,3547439),(1121,792729753295634571),(1122,3416445),(1123,1121529912374952103),(1124,2892079),(1125,14315123807345938333762),(1126,16174776495),(1127,75264044999737504878420162),(1128,3383631),(1129,2892111),(1130,14020070494802264154141),(1131,3416411),(1132,127007553347726),(1133,136351321169966),(1134,2744607),(1135,24181431293142290460262417),(1136,16644833409),(1137,113261375381550),(1138,936862535235518608),(1139,12685058214),(1140,136904030486741),(1141,102266259095598),(1142,12483674175),(1143,1085495068646301872),(1144,127005338452110),(1145,15503745190),(1146,136354072559711),(1147,4169446096401391386672),(1148,8412589098755616546991),(1149,136353267253343),(1150,13245338767805148430384),(1151,12322934001327489499150),(1152,1089999759597133854),(1153,8634085096041432768608),(1154,2271877492634163252127011237855298),(1155,36574286196931022201487422),(1156,8265123215508995563547),(1157,932347939015483531),(1158,3468204084480583131150),(1159,74962293209726508034556072),(1160,16443195571),(1161,11745435790),(1162,1035930179346415643),(1163,2040037),(1164,132505715417264),(1165,72543814295617704243101838),(1166,131957301846188),(1167,12550824112),(1168,3383659),(1169,36574249303445074409619530),(1170,1085496168627699916),(1171,14020102020550821240892),(1172,3383667),(1173,16712098023),(1174,136905439903924),(1176,267427390867306543559053910042),(1177,136123913954110099019494177768791812939782),(1178,136347294523422),(1179,3088755),(1180,873795096478441611),(1181,1026923531391606929),(1182,111829992268435379989569586),(1183,837768498549981340),(1184,132503634780316),(1185,9150639005139001606187),(1186,8892357580805304344770),(1187,79170139185167),(1188,1121530463741853863),(1189,7140022271288466143711349229428761),(1190,113259361722383),(1191,113261375111214),(1193,16711884895),(1194,111225898279992691517685777),(1195,38689980082651328888037407),(1196,267427390867306544109615136794),(1197,103915594293390),(1198,14161338506),(1199,109411771653779054783848495),(1200,3416427),(1201,106691651463478964717502511),(1202,264948790594866604011866636302),(1203,96218677100583),(1204,9150670557278186635437),(1205,1121528814004191399),(1206,1085491220020134095),(1207,1711429987989159996),(1208,927843788289327131),(1209,1121529362955043005),(1210,132505044336841),(1211,74962293209726508034818248),(1212,1026944424662892738),(1213,9187577552375861838018),(1214,8412728729038447247554),(1215,34156139337734042256015377),(1216,134706416525492),(1217,16711876713),(1218,279805884750263087619675389990),(1219,1058442130840731787),(1220,1085491219147604166),(1222,1080966175620202523),(1223,2687559699735407727595811342090747176046575772),(1225,96216999378987),(1227,316941969976585270537448841242),(1228,136904768463029),(1229,2842911),(1230,15503605935),(1231,4464630031477811691576),(1232,35063018219417648874618928),(1233,1540145),(1235,810743601982406702),(1237,157236270161951),(1238,1080992019110232231),(1239,12987084341976450662429),(1240,104575551798932479471247389),(1241,104576031414278396255133725),(1242,8892384613399460028624),(1243,1053941280395296874),(1244,94909827478753528008081455),(1245,1288081174434144285),(1247,3984933620767533785117),(1248,1359923),(1249,11142585555746422120462),(1250,38689205292379185078329370),(1252,113812742193227),(1253,126455716888743),(1254,1873567821649920062),(1255,38689980096170375852310557),(1256,12765561280205473407007),(1257,2596440617272824533274312479211590),(1258,316948317316762585062955171887),(1259,38689906295681632461873181),(1260,123709823844433),(1261,16711876725),(1263,16174776489),(1264,136904701657257),(1265,8486475166888452751554),(1266,14094483545),(1267,16712106209),(1268,136904298954960),(1270,126455783997608),(1271,74055119180119577168830658),(1272,1089968428347703312),(1273,136903694917843),(1274,130307229155533),(1275,38689906381259372707315772),(1276,927840490828922958),(1277,4280153591239116816464),(1278,1711434386572542012),(1279,15200693630821596889168),(1280,777458686794480180998057615391),(1281,111230362982076263191945324),(1282,10551893428619366842385),(1283,75264561576132711256850599),(1284,1711502557166010460),(1285,12765628834200219279389),(1286,9150593983438795636934),(1287,1441853),(1288,9150593983438795636807),(1289,2596388618048186500223332623048721),(1291,1094501717541298383),(1292,1089970077414260850),(1294,127008090243279),(1295,13208620922791976034402),(1296,15827729787694709161998),(1297,1089970077749862514),(1298,38689980082651328887906321),(1299,579413066993516285054074077322),(1300,1013431426824700108),(1301,8412589094907325849775),(1302,102810847518750),(1303,136905506881749),(1304,981870484633411611),(1305,837768498281513018),(1306,75264524655623515829674192),(1307,11946827945),(1308,8412526042313250930856),(1309,119858445148206),(1310,4722897959306882441242),(1311,16242204843),(1312,134704403013811),(1313,1292603469584891964),(1314,1089999215009276070),(1315,15827882929327721611293),(1316,708167594684214037983493611534),(1317,125356406571176),(1318,98967590600734),(1319,4650209049288385172251914334521745915045961810),(1320,279806791001833873881163767822),(1321,1085496168627437740),(1322,136901278662824),(1323,16617053857906804222989026431294783517),(1324,318540520065172190396865577981446235349006),(1325,9187564044325959983283),(1326,16308191262),(1327,1099011914909556914),(1328,936862535235526801),(1329,1116978476005138460),(1331,69521315274640093655662786),(1332,616566985757479882396976824496),(1333,8265123242997524987979),(1334,106664440488102),(1335,264947581521495545444095442958),(1336,136905372786904),(1338,104580052813494214753599559),(1340,132506655146185),(1341,128650444644382),(1342,2150183021712667094620374800023562),(1343,127005405601958),(1345,1089950282781990928),(1346,3948017612972643278879),(1347,132506990485680),(1348,878300895263449260),(1349,12212194982943049449538),(1350,299617156397832397333704720401),(1351,1008905284121591904),(1352,121510666248348),(1353,85768014356507),(1354,133053592060083),(1355,13825204315),(1356,1062978720112394410),(1357,1121521666105114818),(1358,16175112368),(1359,134706416484531),(1360,136905372664009),(1361,136905372663977),(1362,136904701575369),(1364,72846193360509896266252482),(1365,104576031423286146071388186),(1366,6862891406993494630427),(1367,932351787507507343),(1368,932351787306180774),(1369,27505239328232134907518990),(1370,8929260063506050695336),(1371,132505178595484),(1372,1085497266461343900),(1373,27505239328232134907518993),(1374,10551947470166701629457),(1375,32342123247851515010080785),(1376,2596440617272787639786165060108358),(1377,13355929156955920621615),(1378,119853277749278),(1379,14697709598),(1380,7114276894),(1381,132506722099345),(1382,133606300934345),(1383,6442696720),(1384,279803768798023857342672920607),(1385,3468343696619391467551),(1386,1589386),(1387,1117024664621293736),(1388,74962293182682366792278184),(1389,1292583126337576989),(1390,1080981022584717456),(1391,16443154598),(1392,516143),(1393,708130115585585138058687406097),(1394,316949224417054769039853207608),(1395,14942313113000029519938),(1396,35667481124731261519618090),(1397,12987016787982040129553),(1400,3991998106810773545229533037847680853813280802),(1401,1661893141269823547),(1402,436899197003194399),(1403,132503299317935),(1405,2170445636063934506369618433753105),(1406,316948316837079686249728655377),(1407,15975236186289975017489),(1408,72846193342493847952310448),(1409,14020102020549747367996),(1410,124524082295753612439453713),(1411,10588710347877613125646),(1412,104576031414278396255363103),(1413,127006613569711),(1415,911162559004915608981729017904),(1416,10551947481162623344671),(1417,1089973376486072489),(1418,240188780735828487737130082321),(1419,8892262992566530973852),(1420,9187564044322604458152),(1421,837768498549981329),(1422,1008927827197329617),(1423,134705006993587),(1424,131956428775520),(1425,871575681714711783272266530833),(1426,10551960991961706782751),(1427,15938563406965527789630),(1428,38689795660256485684404272),(1429,981863890114289680),(1430,8855419025868774957083),(1431,32342123337931203065126926),(1432,38689980082657925957902367),(1434,15571148995),(1437,986401578629161038),(1440,1121515068699664563),(1441,15436636262),(1442,1080992567254687822),(1443,8412526040113757782044),(1444,1080962878159519856),(1445,594245071879327059109264850984),(1446,1053962166686457949),(1447,136905507012789),(1448,16175136941),(1449,708172432675303137889026293807),(1450,5801279221465361221805131197538351),(1453,8782877613124828049362637042171918),(1455,11585037195888474447901),(1459,8855491099955487432747),(1460,37222562414916884102043174693639684143),(1461,1080963428250927248),(1463,1116994968679555130),(1464,4868238850912732496202295064903694),(1466,1053968764628787306),(1467,123156980023342),(1469,1751962932847730706),(1470,127006881423399),(1472,16174776493),(1473,38689980082641982032437265),(1474,981883686357368922),(1475,132506185072796),(1476,1117005963795832910),(1477,1116978477548707933),(1480,1950110319858933774),(1483,871584749101432057371845992542),(1484,13023977840569431580732),(1485,871584749913088787816892842076),(1486,91278068624314179019481102),(1487,133053592060070),(1488,810746350761476216),(1490,279806791223118239372922839057),(1491,74962256293719262363271375),(1493,9187577558973267255464),(1498,5030577385829285166401681713905695),(1499,123157785944209),(1500,136905372811433),(1502,16174932141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1314897 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11bc275833b0c55 0x131c25a8189030a 0x15b440d4185887a 0x202c36e8053030a) (w 0x25844268697103e 0xc2436c867b139a 0x20e4410869f0c36 0x6fc16b878500a7)) (q (w 0x36457084230306 0xee41db83b1007a 0x131455c41858216 0x1b145c5861b0b02) (w 0x97442682350496 0x57c23181d10d3e 0xee401e80d915c2 0x17f20c4c1850216))) (q (q (w 0x207c13187e10cd2 0x6fe1d681250262 0x14a131cb751031 0x6140c481bf0222) (w 0x42c1d883b70772 0x2b8421180d9007a 0x14e42686a4807b 0x4e412e40d98906)) (q (w 0x21a2085c20d13da 0x44614a868904d2 0x184a0c2c6bb14b9 0x7f43428725148e) (w 0x794189825d046a 0x2b840c189ed03ae 0x2c8a0c4c5650eb2 0x1d3c11a85271732)))) (q (q (q (w 0x159c12e855f0dca 0x6240e884a3176e 0xf43a384231256 0x6444648b22837f) (w 0x46c2b586e5129a 0x11f422581a703a6 0x2d441d383610d16 0x1d5457084970ac6)) (q (w 0x3b439242d78e96 0xcdc1fc86e50677 0x15241b6c85510a6 0x6fc3ae82d70eae) (w 0x6fe01e874d15c2 0x1541c18a110635 0x19cc31185a906f2 0xdbc21d844114f2))) (q (q (w 0xf4c25c80bd0176 0x234432889211556 0x2b1416184290cc2 0x108c22f85670e9e) (w 0x52c27f87410e92 0x1d5c2a3818480ab 0x2b842b2875900aa 0x1d340df875f0e8e)) (q (w 0x15141b64055807a 0x6fc3af80550eba 0x15601e874d15c2 0x16c44df833b1149) (w 0x24b205dc75b098e 0x13b41a980bd8902 0x7f412e81a701da 0x15ac3a785070e4a))))) (q (q (q (q (w 0x1d742a487570a46 0x60c05d87590aca 0xcd43a38ae10846 0x61601e874d0eb6) (w 0x6bc22081ab0121 0x131c2ae85b10472 0x151c2a285b90eb2 0x16cc46281850ebe)) (q (w 0x198c2db86511242 0x215433686610cce 0x1543ad8335085a 0x1d1c3a9874115c2) (w 0x278a02ac03d0e9a 0x128424b89ed0a3a 0x2b1c56240918946 0x22944a68b2916e2))) (q (q (w 0x1d343ad833515c2 0x16cc4628184837f 0x199c33185b70ca2 0x99436a866d0cc2) (w 0x2443ad833515c2 0xee43af85630ac2 0x60c3a58055075a 0x6fa0c2c03d0e9a)) (q (w 0x6141fc872501da 0x158c2b080910902 0x1541d683b90ebe 0x15601e81830e96) (w 0x2462b28bb90311 0x1b9402183411515 0xfd44b080ed034e 0x2e1c12e874f07ee)))) (q (q (q (w 0x215442985e7139a 0x15244f68a950d76 0x1d5c048875d08c6 0x2b84211818303f2) (w 0x1d1c3a987490eaa 0x1c92021c055007a 0x16cc35c80bb0af2 0x10a433686670b6e)) (q (w 0x159c3ac874f158a 0x171a048c75b0aca 0x22943728353017a 0xf43ad84230306) (w 0x25bc2838ac88177 0x198c2db8651118a 0x8fc214866d0cc2 0x2ec076872507f2))) (q (q (w 0x2b84048875d0a46 0xf4021875b0e8e 0x22944bf86e48123 0x258c21440bb8eb6) (w 0x1c940eb83f9047e 0x2ec5db80ed13da 0x2b842118183098e 0xf4021875b0e8e)) (q (w 0x187c3a740438122 0x1d642b2856b0eba 0x2b8404887570086 0x24444f64043807a) (w 0x15842b181f90946 0x22d41a684dc8123 0xdec1f2820d0506 0xa542778a1d1222)))))) (q (q (q (q (q (w 0x158c098849d1256 0x2972098c0910ac2 0x102c44e875d15d6 0xd1427686970d42) (w 0x120457088a50dca 0x1d5c048875b0ac6 0x15402183ad0262 0x60c21187550e96)) (q (w 0x14741b54185807a 0x6145db89ed094a 0x158c2b080910262 0x108c0c18043075a) (w 0x15401e874b0eaa 0x23940f280928087 0x1d540fe825d0626 0x126c5294091852a))) (q (q (w 0x1c94048810d03a2 0x10a433685b70d72 0x159c3ac874f158a 0xee43a381830aca) (w 0x15401e80430ebe 0x166c19583d08123 0x60c048875d0a8a 0x10c3af83b915c2)) (q (w 0x11ea048c055007a 0x154a049c5650ace 0x1d7449a854510c6 0x24456584810126) (w 0x1d7c1dc805515c2 0x1142048c03d0086 0x22043ae820f126a 0xfd435a86c50ace)))) (q (q (q (w 0x2134195874f07ee 0x151c2cd86bb10a6 0x1d2457080910eae 0x1d7c1dc87470e82) (w 0x16b2048c03d0086 0x6bc4b7857b047a 0x24842d988c50aba 0x10a433086670cc6)) (q (w 0xdfc5d34093898e 0x1d640498ac50263 0x1d4c3a087550aca 0x24e22f875b0ebe) (w 0x13442be823d020d 0xcfc1fa86c515ce 0x214c4268211041e 0x24d42a2899f0b36))) (q (q (w 0xee43a987410e92 0x6ac08341858ebe 0x1a5c108877f15ce 0x14c2988575067e) (w 0x241c2cd8853109a 0x24c3ab85470906 0x1d2457081850eba 0x1d7c1dc87530e82)) (q (w 0x139421340538eb6 0x14a049c875113a 0x1d1c02a80430122 0x151435d4043807a) (w 0x15bc1b0874f0ebe 0x149c11a8a0280a7 0x16cc462857b12de 0x10a402ac6670cc6))))) (q (q (q (q (w 0x131c076872507f2 0x151451680928123 0x2ec048875f126a 0x2b84029875b098e) (w 0x1d642b4844b0eba 0x14e01e80430ada 0x2462938a2d0af5 0x16cc23085050e99)) (q (w 0x1d6c26380910d9a 0x158c2b08481092e 0x14c1d683b90ebe 0x10c2b4856d0eb2) (w 0x1aec3c74053807a 0x24e231826c8123 0x158c04982a10f09 0x2441d683b90ebe))) (q (q (w 0x1d7402987570a92 0x10c57081830ad2 0x3b4380403d807a 0x2e9437085190087) (w 0x1c2c38e80538e3e 0x157a05dcae10123 0x2c5438941858a36 0x14c0e985670dc2)) (q (w 0x14e2b2871d04ba 0x2e4214885b0445 0x159c389418987da 0x14c11a8189037f) (w 0x2b84385871d0296 0x265a029c565007a 0x1c2c38983ed0172 0x6262b5803d15c2)))) (q (q (q (w 0x292439580ab0f49 0x62c52941f981d2 0x23042a9848116a2 0x151442685e70d6a) (w 0x52c1b087230a52 0x2b8438587210e3a 0x624029803d0896 0x2b8401e81890122)) (q (w 0x175c307825c80a7 0x52c55f8ae3034e 0xb945c440918172 0x1b84076847b14c6) (w 0x1c2c38e87130122 0xf42b2856715c2 0x62602983ad14e2 0x20d4462866102dd))) (q (q (w 0x5be1f68ae30bae 0x1b84076804f14c5 0x14a41d783b502de 0x1c2c39087230e26) (w 0x2b8438b87050e1a 0xf4255856b09c6 0x62402983ad14e2 0x5be02480ea809f)) (q (w 0x1b840768b5f14c5 0x179c2da85b702de 0x1c8c38e854510ea 0xf4570870b0e42) (w 0x62402983ad14e2 0x22ac348404f809e 0xd1445140538bae 0x3b438f86e10092))))))) (q (q (q (q (q (q (w 0x15ac38983ed0172 0xb7c383416f8e16 0x3b43704189916a 0x13c0b7418b9706) (w 0xcac0c4416f807a 0x2a456886930e22 0x1c7c0b7870107f2 0x13c01e8ae10e16)) (q (w 0x2dac102825c82df 0x13c0b780ba8313 0x177c571404f807a 0x15ac39087130a92) (w 0x119c18c40bb8aca 0x2304468884d0322 0x6c44aa86a30d2e 0x1b8405d871a82df))) (q (q (w 0x2ee01e8ae10e16 0x8f6086813f127d 0xa8648b8a0700dd 0x10a05dc04f0175) (w 0x2edc4f681d70ee6 0x60c05d84230e16 0x1c02021c04f007a 0x7a44f640bb9376)) (q (w 0x1b8404881be83d3 0x10c38e870b15c2 0x14a048c0ed007a 0x14e38080bb0152) (w 0x24439085490315 0x1c2c38e871b00a6 0x13c021803d15c2 0x1bec263877e8087)))) (q (q (q (w 0x195449e404f8df2 0x249a029c81d102e 0x204c40780918a52 0xf438140bb9022) (w 0x1cc2021c0430317 0x28720dfc9bb1356 0x15040bc82d7872a 0x1b844bf83ad0ac2)) (q (w 0x3b40d38b6b0ed2 0x1c7c263824b04ba 0x60c2b4844b06c2 0xf4021856d0e3a) (w 0x2b84568871082f3 0x15a422583610e3e 0x1c041fc80430ada 0x1ef20bcc03d02f2))) (q (q (w 0x15bc4f082ff075a 0x15b4225836102f2 0x1c720bcc0430ad2 0x1c041fc856d12de) (w 0x97436282350496 0x1c7c2a48769109a 0x15a404987210f0a 0x60c39181790e36)) (q (w 0x24e021803d15c2 0x1b720bcc4c70dad 0x15a439082e58a8a 0xbfe07686e10092) (w 0x5e411a8b870e3d 0x1c842948545018a 0xbfc38083f90ad2 0x2b84211856d0e3a))))) (q (q (q (q (w 0xf601e80930086 0x10e092813f08f1 0x2d1a17fc895031d 0xf40c5431b8e6a) (w 0x9a416f8ad4807b 0x9a416e8ad48317 0xcfe29489068677 0x1cc439c895f0e5d)) (q (w 0x208428387ee8683 0xa4a1a9c7b30e7e 0xec11041418282 0x88e01d82228443) (w 0x87a112c03b0449 0x9f424c421f8076 0xdb601d887e8527 0x19d210dc8010435))) (q (q (w 0xec286437f8836 0xec601d840a875f 0x2c621dac41f15a5 0x16643bf43b78946) (w 0xf4e20a8aea87a3 0x296a1f2c03b0809 0x2a7448743f588b2 0x101601d84c887ef)) (q (w 0x1ac2205c03b1491 0x9ec53444278076 0x106620c86928883 0x2b42228c59d0b8d) (w 0x3cc0b34417882e 0x11f620f895688cf 0x228224cc03b0f05 0xec2a14415882a)))) (q (q (q (w 0x12ae01d85068937 0x2bf225cc917140d 0xec5b444c9883e 0x139604b8b7089bb) (w 0x222029c54700a5 0x2a7434540898076 0x141e5708b5a8a0b 0x2c0a286c03b14b1)) (q (w 0x106c55545198b2e 0x150e01d86848a3b 0x2ca2220c2730881 0xec50045758b3a) (w 0x105e12c84168af3 0x2c020b4c59502d1 0x96423e4599953a 0xaf620d82bc88fb))) (q (q (w 0xd9220dc337062d 0x14c408436584f6 0xd144214053903e 0xd1426386f88b37) (w 0x9722d6c4ed09d2 0x131c3fb45c796d6 0x183e2b387e28bbf 0xec2f385b70d72)) (q (w 0x235c3538a4e8c37 0x1fdc30d87a68c3f 0x1f4c56586f28c47 0x1d3a334c0570092) (w 0x15ac1a946738956 0x1a1607686f28ceb 0x159c3a386b90e9d 0x61c235468b8ad2)))))) (q (q (q (q (q (w 0x1a720c3c43d096a 0xfac4ec46938ace 0x1ac62b786f08d4b 0x125c028c05114e1) (w 0x1c160d8890c8d83 0x1be2386c23f07c9 0x1c460a58b670362 0x1c4e02481b107c9)) (q (w 0x20cc49081871099 0x61e26383d10d2e 0x168a38bc4ab0fc5 0xfcc06247698b42) (w 0x1dfe2d983d08ee7 0x1e0e3d283f30e55 0x3123c7c02b07d1 0x210e3fe87fb0d3a))) (q (q (w 0x1cf442dc04910ad 0x2b843ae86fd0fda 0x924123828690c7 0x9241238a1890ff) (w 0x7f425587249103 0x24b20fec74f0e8e 0x102a44ac10f027e 0xf42450c8750b6a)) (q (w 0xce420248a3898e 0x20c2278884917f 0x52c111855d0472 0x213a11cc4c713aa) (w 0x48c1c448c98166 0x24be4e083e6921f 0x14a4263843d0236 0x1e5c3ca893d80fe)))) (q (q (q (w 0x1e6c3cc80190f3a 0x201c1168800927f 0x75c30c832f1012 0x1fd2116c6191006) (w 0xcfe3fd87f9067e 0x2ea001c00303e1 0x235439041f1847e 0x17542d847018e02)) (q (w 0x25461dd84d091ab 0x23ac1238249134d 0x257e0938a7e92af 0x1caa118c23107ed) (w 0x19f601d87a70cfa 0x273c42e80ed0e6d 0x1a944b7485d90aa 0x159c3f546a590da))) (q (q (w 0x1fd24b1c7f90d76 0x159c343485d90ba 0x2b64118498b83be 0x26460e288cd1282) (w 0x294c118813d0bd1 0x264412888cc932b 0x15a447581c5132a 0x20dc0c349978aca)) (q (w 0x1fe43fa87fd0fee 0x1be24cfc69f0ff6 0x1d7a4d2c6dd0092 0x269e57086ff1706) (w 0x1d6c4d4cb830df5 0x2e0c3ab49bd95c2 0x1d624e3cae10dee 0x13c5c1875d030e))))) (q (q (q (q (w 0x269c4de89c70906 0x3cc570884d0d2e 0x13e34f803d133e 0x75c4198a1f0419) (w 0x13a435b81878d2e 0x120c294843d098e 0x1e743ca879b0f2e 0x1a7c02787990032)) (q (w 0x2443fb4795834e 0x1be2048c7fb0ff2 0x26a40d88a83124e 0xf404880f3114a) (w 0x2b8442686c5009e 0x6c437f499f8d3e 0x267c3fe881f01e6 0xf4027825d046a))) (q (q (w 0x283c49f404f8f2a 0x13e3ca804f0d3e 0x1ff4294883715c9 0x1e5634f87fb0ff2) (w 0x1d42aa809d0aa5 0x1a8c34d85c5107e 0x12c04ec33912aa 0x15a42b6804e906f)) (q (w 0x99c13b8a0c927f 0x2fc56a895d05c6 0x8340cc81950466 0x78c1168ba085c7) (w 0x70c12d80f505c6 0x3d2171c1a7037a 0x974125822b016e 0x2de31b856f05c6)))) (q (q (q (w 0x191c32583ed0ed1 0x2fc06188970cd6 0x8340ca823304c2 0x30e0d38213045a) (w 0x1fbc130c04b14a1 0x207c40d87e10dfe 0x96c07a856f0186 0x25c0d381bd0386)) (q (w 0x81a061c0b70c6e 0x1c6418d8207898e 0xc6e3bf86cc85c7 0x197433582070e0d) (w 0x81e091819d00b2 0x81a171c2e3136d 0xb8c091820d044e 0x81e1258247046a))) (q (q (w 0x195439d883b0539 0x81e1258235040e 0x10f42638123125d 0x1fd43fb8a8f0a52) (w 0x1a7c10387fb0ff2 0x2e6a103c247046a 0x206c5c5896f1136 0x3d410387fd103e)) (q (w 0x30c12e82350496 0x2de49f8637016e 0x220c39b83f30ed1 0x30e142888f1026) (w 0x203c24188fd0489 0xca419582850186 0x12c3ef40c3864a 0x394235843d0dfa)))))))) (q (q (q (q (q (q (q (w 0x1a8c34b88711066 0x1f9a103c48307a2 0x81c3ec86f704c2 0x120c41b4207898e) (w 0x1c743ed86f90a52 0x30c1038819101e 0x11400140c38d3e 0x187c0728053010e)) (q (w 0x19fc33c88710d4e 0x1f1c3bd881d0d3e 0x12c5374003902e 0x11bc14283290fba) (w 0x10f40f583f30006 0x1cec37d8b490fd6 0x207432a88171022 0x32400b802f0186))) (q (q (w 0x6640ca8233014a 0x84c116820d0236 0xe0d380970d3e 0xa142d8867708dd) (w 0x21e19283290656 0xbc04382610fc1 0x46c0cc81950466 0x10f430c820d0cbe)) (q (w 0x205440d86ff0fde 0xc410880d103e 0x69c0de825b0ade 0x24fc31b80970d3e) (w 0xe05b80f101e6 0x2b5403f88010009 0x48c08c89b71432 0xf9a03fc20d0236)))) (q (q (q (w 0x1fa05bc529087a 0xe8a03fc2350452 0x243c5a440c38156 0x243c43f407f80fe) (w 0x974123807f0193 0xe49f86370006 0x86c4db88a31691 0x1d5a03fc1bd034e)) (q (w 0x8ca08cc75b091a 0x46412382078926 0x78c106811b032a 0x19ec426869700fe) (w 0x672109c6370db2 0xcc4493421b80b2 0xe2409189b71692 0x84c12e8235048e))) (q (q (w 0x18dc34f884d0d8a 0x186443f82068427 0x322103c80d037a 0x50c103825d048e) (w 0x1d7c21e84c7096a 0x208440f88151036 0x258449f86370426 0xe34f8003139a)) (q (w 0xa03fc1b900fd 0x7a2001c56d0ad2 0x1fa064c06f0272 0x6f45198b4915e6) (w 0x61c1e8407f8372 0x10f424184c70d6e 0x1ebc3d687ab0a52 0x21720c3c03b0f62))))) (q (q (q (q (w 0x16b42ef42079072 0x1a5c103848307a2 0x7c439b4213909a 0x26ec3ac41f18f56) (w 0x131c3d68739045b 0x84c07881f107a2 0x1b1434b85e710e2 0x14c109c69f109a)) (q (w 0x91634f89cd0d4e 0xc0e181a703ae 0xa7c316828a84c3 0x289402280b508d6) (w 0x1bec3d7843d10c2 0x20743e388171022 0x28f436e86d90cf6 0x46c08c80fb0426))) (q (q (w 0x70c130820d048a 0x61c36c867b009e 0x11634f8003034e 0x15c431983cf0595) (w 0x51c0a684870b7a 0x1a3427484b3067a 0x181c0f58ae90d2e 0xec2c884c702d2)) (q (w 0xa1c37f843d0762 0x207c40a87b31036 0x11441087811016 0x69c0de81c30372) (w 0x116001804f0d3e 0x1ebc3d6893d0f55 0x1ce205ac03b0f62 0x1eb44db89bb04a2)))) (q (q (q (w 0xa6c297862a830f 0x21b42be82eb061a 0x84e00584c712de 0x61c4dd824f0e71) (w 0x1b7422782130f5a 0x48c08c846b08da 0x120c54a820d0236 0x213436285e710e2)) (q (w 0x8d405a86d90cf6 0xe1c08d8af08233 0x75c0ed821d041a 0x15f426684cf087a) (w 0x205c02987af018a 0x20743bd87c70caa 0x1a9c33d80bb0232 0x21344e686d90d8a))) (q (q (w 0x14e11a869f016a 0x11ac24384851165 0xba40a38b9f0236 0x160425a852d0a56) (w 0x1b1442f868d0afa 0xec42c884c7087a 0x207c40a87b31036 0x20843c087cd1016)) (q (w 0x1a7c12e823500a6 0x1160228003009e 0x1e84027c12314d9 0x19f41dc87a680a7) (w 0x1e9205ac03b0e16 0x1e8c2b383390186 0x674081804100be 0x1e0a05dc7a1041a)))))) (q (q (q (q (q (w 0x26c2061c5810ace 0xc843d287830576 0xcac19c87a30ace 0x16cc23684e7050a) (w 0x1b1436686511066 0x1bac05d811b0186 0x1cac05a80f3012e 0x14c519817304a2)) (q (w 0x11403f825d046a 0xec3d684c70906 0x1e8a029c00311da 0x2ac50583d71392) (w 0x3c43d2872b0f06 0x20cc3d3846d050a 0x1bac34b86110ca2 0x69c0e1819907a2))) (q (q (w 0x1fe08d84c70906 0x1b141b786510dd9 0x81439580c30a4a 0x1fc12e8235049e) (w 0x159c10687a5012e 0x19bc385805303ca 0xec3d684c7008a 0x1dba029c00311da)) (q (w 0x8d411c80c301da 0x6bc0d381ab04ba 0x1fe27f84c707a2 0x1fdc079856716a5) (w 0x16dc438807f007a 0x213436286970bce 0x6da03fc9cd12c2 0x41c2ff86250686)))) (q (q (q (w 0xeb406c81330b7a 0x94c34e81650d4a 0xe44241886d05d6 0x15f4298845512de) (w 0x2caa05ac4c7046a 0x1ac07540bb868a 0x3c405d86f30ea2 0x120c43680b501da)) (q (w 0x1a92035c23512de 0x93c292869d074a 0x149c2b3806b03ca 0x97411a896f0afa) (w 0x120c26383d1034e 0x179c438822c80d7 0x1fdc1dc8878816b 0x3b4078871d0df2))) (q (q (w 0x1ac3d680b50e72 0x19ec414882b00fe 0x21c433086970d8a 0x14c2f3884d0db2) (w 0x114001866f0906 0x1f9c4d5875680a7 0xec2f388710ace 0x11400180530f56)) (q (w 0xfcc2b387e680a7 0x18443fa406b83be 0x3b4078871b0dee 0x2d60a5825480ff) (w 0x1ac03fc07f0e6d 0x69c26385470f56 0xcf40ba862e8177 0x640e186f70e36))))) (q (q (q (q (w 0x1f043ba823f016a 0x1fc2e681a70ffe 0x13a42d8854f0aa2 0x2ec36886cd0b66) (w 0x131c3d5858d034e 0x1f9a03fc547101e 0x3c42b387f507da 0x131c035896f0e6e)) (q (w 0x1eac4dd875680d7 0x21e43fa40b58e6e 0x3b407888390dee 0x1b3c438889d016a) (w 0x97411a806b0da2 0x151c3d5880f00fe 0x14e022800300a6 0x21c439d89bb0eb5))) (q (q (w 0x1ae3d7803b0bce 0x1ac078883b12c5 0x20443d785470076 0x14e022800300a6) (w 0x1ae1dc83450dc1 0x1cfa03fc0f1040d 0x26ec3af40b59316 0x1b4443887b30e7e)) (q (w 0x207c40d84c7016a 0x22744a540b58f66 0x16c44bf86a10ace 0x1bfc1a284c7034e) (w 0x13c14340bb903e 0x2ec12e8251049e 0x1d7c04987230f3a 0x1f3c07880ed0ffa)))) (q (q (q (w 0x24e024875e809f 0x14c40d804f0169 0xf4a022c003008a 0x70c37583450922) (w 0x2dbc14e404f834e 0x13c12e8235018a 0xfe4475856b0f4a 0x120c3d88529007a)) (q (w 0x23ac4768b82809f 0xc92029c6eb0e8e 0x1e8c0c58a99032e 0x69c27689550656) (w 0xdc41088950816b 0x20fc3768777108e 0x2d434b869b0ca2 0x14a43b2879f098a))) (q (q (w 0x1e943d787ab0906 0xc6c2bd40b58ad6 0x6f451981eb016a 0x1eac3d781a70372) (w 0x26c42340b58a52 0x174c41f80d50eee 0x8d44fe86d10d96 0x1e0c05580b504ba)) (q (w 0x1bac029856b0f4a 0x1e9c079870b0e8e 0x1cac34f8045009e 0x1eac3d787b10a52) (w 0x1c5c399404f8006 0xee4380409b8ff6 0x15ac34e809b0852 0x19842f385b7008a))))))) (q (q (q (q (q (q (w 0x273446b884d0d8a 0x26e34f804f0076 0x94a05acb6b0191 0x2a544f6810f021a) (w 0x286205ac0b504ba 0x12ac1f980b30112 0x26ec3a740bb91ae 0x26ac39240bb8176)) (q (w 0x6f405d40c38e62 0x1d7205dc25b0372 0x2e7c09181bf03fa 0x15ac06180bb04ba) (w 0x179c2db8871016a 0x273446b884d0d8a 0x11404d80f30076 0x13e02780030d3e))) (q (q (w 0x1d6c4c68a050df5 0x1142b2804e8137 0x2ee0aa81a0809f 0x4da04dc0f30135) (w 0x14a424183b9068a 0x1eac38587a70dd6 0x43c58940c98f62 0x1c641dc890681b3)) (q (w 0x6e412e41198662 0x1ac2cd413784a2 0x93c12e81a709da 0x23ac06c81370232) (w 0x213435a8483007a 0x13440fa406b8d3e 0x84410783bb0766 0x1fc438a833f0a52)))) (q (q (q (w 0x20ac03587950ff6 0x217c24186c51052 0x164403f884d0b66 0x3c407680c90076) (w 0x1ae001804f0d3e 0x20ec2b586bb0fd5 0x1a7c02280f10ff2 0x1ac00187af0076)) (q (w 0xaec019404f809e 0x1594027406b806a 0x19d4022404f808a 0x213436285e70b6e) (w 0xec34f89cd11ae 0x1fe02780030f66 0x1ff437f83d300d1 0x1fc034c0f101da))) (q (q (w 0x11434f884d0cc2 0xc3d9803b103e 0xe0228565009e 0x14a42a282ad02f1) (w 0xf42b687f70ff6 0x17f409e801c808b 0x181c3a6401d8d92 0x1b743ac88a50dca)) (q (w 0x2354075404f929a 0x20643ae81b10672 0x13c2a286c31096 0x114027c0f3129a) (w 0x15b4225801d15c2 0x90c52b40458006 0x1da44d083fb07fa 0xce429484c70b7e))))) (q (q (q (q (w 0x97411a818c80ff 0x4ac092807f034e 0x32619c8529098e 0x69c04e848f00fd) (w 0x12c064895704ba 0x14a438487450dd2 0x1e1c3c5858d01e6 0x1ca43cd87910ec2)) (q (w 0x1143cb8019029e 0xc2b6844b003a 0x1fe2b78b2c808b 0x1bec2f38871140a) (w 0x1fe40798ae10eb6 0x1efc3ee8799007a 0x15b4225801d008a 0x10c58540458006))) (q (q (w 0x114093853d11e6 0x10e001856d0896 0x8fc2a286c70121 0x13c39987fb0f4e) (w 0x11601e844b003a 0x1ccc3d3823f1085 0x23044528190809f 0x16e2048c5e70dba)) (q (w 0x46c04886c30e0a 0x12fc3448041089a 0x19cc3924091803a 0x1b1446b875d013b) (w 0x21344e688a10b6e 0x2552064c0530bce 0x23142d9857f0a9a 0x8fc2eb85db07e6)))) (q (q (q (w 0x1cf443187ed0362 0x1514361884b0f62 0x244475894d0192 0x1142b5804f01e6) (w 0xf400188ed0a46 0x22fa022c04311d6 0x2743a340918362 0x144435480e4813b)) (q (w 0x1cac3d285290156 0xec2c680970f62 0x235c04e875c8193 0x273436e85b70d8a) (w 0x175a04ec5e7109a 0x26ec1f980b30112 0x16e422287b10e7a 0x276225809d0a8a))) (q (q (w 0x27208cc8ad0441 0x1bc10681d70192 0x23c40cf80410bd6 0x115c22584c10ad6) (w 0x114093853d0876 0x11600180430a46 0x1d6c37d80490bb9 0xf43fc80f3131a)) (q (w 0x2763d7803b11d6 0x2243ad85d70f85 0x17ac1f980b300de 0x23c40cf87eb0082) (w 0x14f422584c10ad6 0x1ebc39d809d024e 0x148c02288070f7e 0x1cca021c0030086)))))) (q (q (q (q (q (w 0x1a2c39240458c46 0x14c2b38b53037e 0x21c42db804501e6 0x23ac01e85650bce) (w 0x2a4349884e808b 0x1ccc3d387510fee 0x1d3419c84e480a7 0x25343ac88a50dca)) (q (w 0x1ce426383408113 0x8fc0548220813b 0x1d3c1f988c88193 0x4ae3a387590e4a) (w 0x23142d98b0f0af5 0x12442b85d70bb6 0x1bac3c187a5098e 0x59639587ad0ede))) (q (q (w 0x10dc1a7851f1439 0x117c14a887311ca 0x46c5ce86f882eb 0x14340eb820d0d22) (w 0x175c455823f0152 0x27420585db0bf2 0x253420585d712c2 0x159c095816502ea)) (q (w 0x23b4022805301e6 0x15942b488eb007a 0x22a2022c0030086 0x3cc30986fb0b6a) (w 0x26343ad87f90d22 0x1143d7873b102e 0x15a4475803d11da 0x12a2022c0430aca)))) (q (q (q (w 0x8345858521037a 0x11404ec12711e6 0x1d3a021c0030086 0x1163ae87250ee6) (w 0x5963a38725047e 0x181a029c0530ff1 0x1fe43798545104a 0xf43fd87f70fa6)) (q (w 0x3c4076814f15c2 0x15b42b4844b003a 0x1f8a0bac0430006 0x1fdc26e8abf0262) (w 0x12417287fb0aca 0x1fe43798ae1104a 0x3b43d387510fe6 0xf4021800301e2))) (q (q (w 0x13220bac17511d6 0x13743fb41798172 0x6f458541878f4e 0x1b94546874c8317) (w 0x63604b85b90ea2 0x19842ba88d10c99 0x65e5cb8897176a 0x1f4c01d854502f1)) (q (w 0x1e9c37987fb0fc6 0x2e44e24179832e 0x1fac01d8197912e 0x5e43d787f91076) (w 0x8c07083eb031a 0x414100805f004e 0x70c078820d00de 0x67c02081a704b6))))) (q (q (q (q (w 0x13042b6856b11e2 0x62c29e80430896 0x5d4001812711e6 0x10e0018175013a) (w 0x1cc06880cf11ed 0x1a8c43885c5140a 0x1bfc0d883390b62 0x1cfc3af8ae1129a)) (q (w 0x743f080f101e6 0x207c2b6844b1036 0x231433a40cf8f3a 0x250c2eb88ab11ae) (w 0x6c404982ff01d2 0x1cfc3af86ff0152 0xec40f80f101e6 0xf43fe80cf0f66))) (q (q (w 0x33e02180030f3a 0xcac15d88b50fc1 0x24c20285150122 0x1bfa0bac4c70362) (w 0x206c3d9817501e6 0x1ff406785650ad2 0x207c001879d007a 0x1a41a940cf8086)) (q (w 0x22ac46b88c50cc2 0x1d7c3e185d7106a 0x1ecc3f780410076 0x28fc2b6856b11e2) (w 0x49c254881f0896 0x33c02187cf0316 0xc067809d0006 0x2ddc01e87508007)))) (q (q (q (w 0x74409e8a528087 0x15b444589ed041a 0x24d4480851103ae 0x273435387570eba) (w 0xc03c869f0ada 0x277c2ac84fc80d3 0x1bd204ec10f03a2 0x2744f686191706)) (q (w 0x1e400c869f156e 0x1b72067c0031116 0x1a7c00c80cf129a 0x1a6034800300f2) (w 0x10c01e8b830de5 0x1a4078807916ee 0x3aa034c0030d3e 0x27b4106813d0cd2))) (q (q (w 0x16d4353851103ae 0x21d44e68529087a 0xf43fa87fb0fee 0x1e45bb80438086) (w 0x15b434f806901e6 0x10c47540698006 0x10f44d2404380f2 0x1a9c29485111202)) (q (w 0x3243ae40cf939a 0x271c067873d0f62 0x16dc4a089ed03ae 0x33e03c88eb0bce) (w 0x1ec440c8b5f0eb9 0x3c406741758e7a 0x1bca021c04301e6 0x21c407680cf957a))))))))) (q (q (q (q (q (q (q (q (w 0x1fec3f18b27009e 0x3720bcc7a70ea2 0x59447588750b6a 0x3c403c80430ad6) (w 0x10c2b5817901e6 0xf400180790d3e 0x2062021c06911d6 0x1a639e87b116be)) (q (w 0x2a43f7856f0f65 0x24c2da80e910ae 0x1e43af86ff10ea 0xc07880f30e7e) (w 0x10c3ce803d0ffa 0x151451e40438d3e 0x3763a887fb1212 0x1041c588d91299))) (q (q (w 0x8340d389c282f3 0x11430c823504ba 0x230444586dd0eaa 0xa544c4418d8bce) (w 0x1f7c0d7c2bb0357 0x2ac46b89b307ae 0x218c3f685d707e6 0x151439e88190eba)) (q (w 0x3740798179031a 0xf42b6856f02be 0x376001804300f2 0x1bcc0afc5451705) (w 0x3c407687510ff6 0x1e400c803d01ba 0x10bc24c40dd8006 0x8fc05487a7009e)))) (q (q (q (w 0x1d443fd87330a8a 0x13e475803d0f4e 0xa1400783bb0555 0x16a4312832b0902) (w 0x41c27d84f908fe 0xfec1fe84c50236 0x6b404181db0162 0x15f40c981a70352)) (q (w 0xdb44ea8691018a 0x1d64372823f0296 0x1d4c3a087490e06 0x1b1436c87470e4a) (w 0x179c2db88c1109a 0x3cc0bc86dd0a52 0x16dc225817500f2 0x592041c0790bce))) (q (q (w 0x16d4041856b03f2 0x3cc0bc807910ea 0x14bc29883f08107 0xfcc05786ed0afe) (w 0x1a4064856b0fda 0x173c45588d7118a 0x8fc05480e90bae 0x1c8439e87b10eba)) (q (w 0x1a42a2808280d3 0x1e402780f302f2 0x37447580030086 0x1bcc03c815e809f) (w 0x3c407687510ff6 0x374475803d009e 0x6bc3f0404f8006 0x175c46b8a0b07ae))))) (q (q (q (q (w 0x1fbc34380ab10ae 0x1cfc2b6856f1036 0x231433a89b880d3 0x3a42eb88ab11ae) (w 0x5e403487b30152 0x3cc39f80790ebe 0x1e7401e87fd01e2 0x10e0018043009e)) (q (w 0xffc20082930505 0x151c30d404f8ad6 0x1e9c3fa87330fee 0x1262034c8eb007a) (w 0x151c11f814b1526 0x1d5c39287590e9e 0x216c37540838e8e 0x6fc058c7a50e56))) (q (q (w 0x1e407988750b6a 0x22b455e40c58006 0x1bdc3f3869101bb 0x203c3d58737122a) (w 0x3cc04180c50a8e 0x23ac2b280690ace 0x183a034c0430ad2 0x151c43a85b5157a)) (q (w 0x1fd43a886f300f2 0x1a407880ed0f4e 0x10c2b488eb007a 0x24c51040698006) (w 0x1d7c37f80a90c26 0x3c4079873f1372 0x1a43d987fd0076 0x15a4475803d0aca)))) (q (q (q (w 0x11ec06740698086 0x109c3098a6b0b6a 0x24240a5823f0d72 0x1ccc3fb87e30d3a) (w 0x23ac01e87a70ea2 0xb0c0d58b548107 0x184c21385b50576 0x8fc3458a9307e6)) (q (w 0x1c943ac874f0296 0x6bc3d140938e8e 0x175c46b8a0b07ae 0x1cac3d680b10156) (w 0x482062c7a50f06 0x16ec44285ed0002 0x114c561400181f6 0x7bc0968001089e))) (q (q (w 0x15e4111819302da 0x180a000c14b06da 0x7ec0f084d50c42 0x16042bf814505e6) (w 0x88c06b80d5015e 0x1c7411f80c907e6 0x33e00080af8e72 0x33c3f486910e61)) (q (w 0x258446285f91462 0x175c2ed85cf1156 0x5e404980c50816 0x13fc271808301e6) (w 0x159403c88eb08be 0x25842fc80008107 0x2af42eb85db1156 0x1f8c37980b90092)))))) (q (q (q (q (q (w 0x3b43d387510fee 0x13fc03c808301e2 0x23ac01e845f0aca 0x10c03485690ace) (w 0x8a416c40018006 0x71454e88cd01de 0x1d7a021c0030002 0x10411a86dd008a)) (q (w 0x15ac25e81a104ba 0x25041fb80791322 0x1a7c0018001038a 0x4dc4ca40458086) (w 0xd4451c4069838a 0x2a74022806909b2 0x71402180d907ee 0x60c4cb80030002))) (q (q (w 0x7144af80030002 0x27b2000c0030002 0x229c28e4003946e 0x10e05983ef04ca) (w 0x1ebc01d80f10135 0x1a60588746808b 0x49c10688f91615 0x24e09182148107)) (q (w 0x2a64192817b1239 0x57416f805f0342 0x1e8c59887d08137 0x2ce02d86ae8163) (w 0x71a067c39f01c1 0x13cc26140ef80b2 0x57416f805f064a 0x24e0e0809281f7)))) (q (q (q (w 0x9e414082f912ed 0x67a083c8870642 0x2ca090c1c10246 0x107c3e840b386b2) (w 0x892096ca970e9e 0x8dc45580f703ba 0xf9416385f50476 0x52c21e896506da)) (q (w 0x107c3eb415f8b5e 0x107c3ec41658eaa 0x107c3ee416d8eae 0x112c23f41758eb6) (w 0x1f9c20e875682f7 0x1d5420e87e4831b 0x189c20f876a8353 0x189c20e876c8357))) (q (q (w 0x83454889ac835b 0x1d6a0d7c0f10ac6 0x1c4a0dbc7eb083a 0x1e343d286f11462) (w 0xc820e0c41d0fd2 0xefc1d381c79176 0xac19341df82ce 0xdf41d481c683c3)) (q (w 0x18543d241c782ce 0x3cc095841d0382 0x4ae51d816701e2 0xea400381e1038d) (w 0x1c0b3837d1176 0xe9c44489788383 0x17c09541c7800e 0x69409541e1825a))))) (q (q (q (q (w 0x104c1ce85250416 0xa3c1c781e10d66 0xa40e383ab0872 0x15942b4800702ce) (w 0x4b40d681a90382 0x85c4618004838f 0x7be0f282be83c3 0x6a4095891303c1)) (q (w 0x25e41d5831f03de 0x7040e383491176 0x6a42b485650cde 0x4b40d68007036e) (w 0x2792095c56702ce 0x1a042a9828506de 0x20cc494883f1062 0x162c2c386c50d96))) (q (q (w 0x1d620e0c483087a 0x1bc20e3c7e9083a 0x7042d141ef883a 0x200c197880d03eb) (w 0x1f7a0fcc8071012 0x107c3ed41fb883e 0x7ec3ae41fd8eb2 0x8061b7868083f7)) (q (w 0x211a103ca670ba1 0x23ec2948681126e 0x84e0b383ad078a 0x2d20fac52903e9) (w 0x876095816701e6 0xeaa112c3c305d9 0x10743ae42018402 0xb440ef422d8fda)))) (q (q (q (w 0x8e60b3823792f2 0x10f4491850310b1 0x8ee4048803065e 0x91613382690641) (w 0x15ac11d82558472 0x131c420425b875a 0x120c2c38803065e 0x38c2ea84e684c3)) (q (w 0xfa42638041014a 0x99c3e2874b0652 0x98445d886704d6 0x161c241825b0656) (w 0xefc1d6856b0b1e 0x1f3c11b425b82ce 0x8de0b3825b101a 0x99c2cf823b1019))) (q (q (w 0x8dc1f084310642 0x59c1e183ad0ad6 0x8ee003864a846f 0x201c11d88bb04a9) (w 0x8de0b383bf046e 0x22ec12288010471 0xefc11b88011686 0x31a11bc12b02ce)) (q (w 0x1a0a063c16701e2 0x1a4434142398342 0x6943d8873d0b6e 0x139c08d843d0d46) (w 0x161c263888f13a6 0x8ee24181670b16 0x8e212ac58713ed 0x59c2c381a70362))))))) (q (q (q (q (q (q (w 0x38c02486828473 0x1a8c08d8871034a 0x1be411c84ed130a 0x161c241823b0eb2) (w 0x15ac2b781670b1e 0xeec1088b4a8477 0x15540f6816b099a 0x324111857d0aa6)) (q (w 0x20cc2db88c50d6a 0x161c234867f0cf2 0xdda0b5c23f0b16 0x51c2f089290c92) (w 0x15f44ac81db0d8a 0x10f42c58587016e 0xddc49485e2816f 0x191410781db011a))) (q (q (w 0x133c26688cb1696 0x5ac2458489016e 0x20743d7823f087a 0x1c7c40b875b0caa) (w 0x1cec3bd87c7100a 0x31c060802d0476 0xc7418f83e9014a 0xe0c1bd83ab050a)) (q (w 0x15bc1e7812b0b16 0x10e41ab832b0ad6 0x1cd205bc23702ce 0x131c12a823f01e2) (w 0x200c3d4832f0906 0x22ea063c167100e 0x10e419580c7016e 0x15bc2b5823702ce)))) (q (q (q (w 0x99c1d540b78256 0x7e414140c784d6 0xffc1ee83ab051e 0x15ac0b383eb0802) (w 0x259c3414147818e 0x1cfc11c8931010e 0x3c418f80a5005a 0xb741bd83ab07d2)) (q (w 0x1bfc45d84c7087a 0x206c41087b30cbe 0x2dc1ab880d103e 0x162c2c381470872) (w 0x15ac2b7812b02ce 0x1682043c237018e 0x30401681f10472 0xdec1d583e9063e))) (q (q (w 0xcac1ab88bb0dee 0x15bc0b385870872 0x15ac4078801018e 0xa0a016c2dd1022) (w 0x10041ff83dd0036 0x2054400862f005a 0x59c11b80c7010e 0x8fc397401b8256)) (q (w 0xaec1f487a31676 0x2164491836f061e 0x14a421e83ad0426 0xa144948200805b) (w 0xcac27389d30d2e 0xfac2be802d0872 0x14a40fa84c70382 0x7ec47d8483087a))))) (q (q (q (q (w 0x6c0b6817503fa 0x4ac0b3858b0b0e 0xa8200dc56b0ade 0x22ec4f3802d8a76) (w 0xf144f48533018e 0x6c2b7812b02ce 0xf143b883aa810f 0x59c04383ff07ba)) (q (w 0x81a043c01b0256 0xf7422340b7818e 0x2dc15885630872 0x6c0438953018e) (w 0x6b200dc12b02ce 0x6b2043c12d1112 0xe9c04340b7800e 0x59c1df89791176))) (q (q (w 0x21e05b81a9025a 0x1384089810d03d1 0x26c194883d1532 0xd241ab857105be) (w 0x59c09680870872 0x1a020a3c12b0036 0x5ae2c384c70c1a 0x71c2b683a9028d)) (q (w 0x120c1b781ad02d6 0x21c21c832b031a 0x8b42948167036e 0x22920a3c12b0036) (w 0x5ae0db81b103de 0x15c404d80f10169 0x59c096843906ae 0x6c0958087035a)))) (q (q (q (w 0x71c21e8ac0816b 0xeac14280b50ada 0x21c21c832b028e 0x8b40b3858b0b0e) (w 0x6340db84830256 0x10cc0b340878036 0x6b404d821c816b 0x71c2b680b5071e)) (q (w 0x2dc04383eb03ea 0x6a41168167044a 0x6c0c6812d036e 0x8fc06140b58256) (w 0x21c4462806913fa 0x5ac27686a30d32 0x10240d6809b1476 0x2d419583571176))) (q (q (w 0xfac0fa81c70ada 0x163c2c38483010e 0x8b40d481b7031a 0x2dc0b3812b025a) (w 0xb42e840878036 0x4ac096822513ce 0x59c04388f5078a 0x2f44e9402d8036)) (q (w 0x15b40e3843d098e 0xeac1958285005a 0xe741ca853b13d2 0x23d41e289e70ba2) (w 0x6dc1168225010e 0x161c00d818d025a 0x6e09581670b16 0x1b7a016c2b106cd)))))) (q (q (q (q (q (w 0x1b9a043c65308b2 0xc0405ac92508b2 0x30e083828f12ee 0x21c140827503bd) (w 0xd541e283c3016a 0x21e2b5801b02ce 0x24944ba84590505 0x31c20083ff07c2)) (q (w 0xd542b5808712da 0x77a043c01b02ce 0xd541e1897705f2 0x6c0b38979078a) (w 0x2d604380b70352 0xe3c209839d12f5 0x2dc4b689b50942 0x41e0d4816706aa))) (q (q (w 0x158410683f51221 0xedc28d8a9e8257 0x9fc4fa84fb0ac2 0xd5406189b5020e) (w 0x2d44b680870352 0x1082061c1670036 0x16ec042837501c6 0x47c08e844f01fa)) (q (w 0x144c28880f9028a 0x24a40c7819100d2 0x1b4436288c110e2 0x75c0d385290af6) (w 0x25ec106825d11ea 0x141ce81eb11ce 0x136402081290826 0x28ec04e84c509ae)))) (q (q (q (w 0xb7c07d84c3064a 0x6b400b80b30052 0x1124112822d071e 0xfac06185650ada) (w 0x6a405b80b512da 0x163c2c38087031a 0xd5418484230b16 0x13da00bc01b02ce)) (q (w 0x38a042c45908b6 0x25c43488087915a 0x2763a6872f0f46 0x1092019c1990065) (w 0x57c3a340b3874a 0x107c3a987490e4a 0x2534118809d034e 0x6c2c780f31282))) (q (q (w 0x7ec0fe816d02ce 0x238c00b812d0ace 0x2cc05280c11322 0x1c0b289790036) (w 0x5c09681670356 0x25dc26b84db0ade 0x27a421c83c312f2 0x1c0b281670036)) (q (w 0x2ce00b812d0356 0x15ac1ee84471369 0x1c059840112f2 0x6c0b2812d0356) (w 0x299a059c01702ce 0x6ac00388bd12f2 0xd7c00b8165025a 0x59c00d80b306b6))))) (q (q (q (q (w 0x3fc08285fc802f 0xc9c134802b0037 0x2ce00b88b5052a 0x1cbc377870d0f45) (w 0x5d4044841f12e2 0x6aa044c94d03fa 0x14f44a740b5800e 0x112c2b785230112)) (q (w 0x163c07880f30ace 0x30e059801702ce 0x38e3d1841f0e8d 0xa0a061c56b0185) (w 0x3ee20083ff154a 0xf1429989e9018e 0x4b400b81670186 0x3243d140c38166))) (q (q (w 0x64a07ec74d0e5e 0x1afc4a6814b1182 0x46c093855311c6 0xe9c23b847f0902) (w 0x7f422580e301e6 0x163c2c3856f0ad6 0x10e429483ad0b16 0x27a447d812d002e)) (q (w 0x159c05981fb02ce 0x2d402780b3025a 0x2cc0618085025a 0x27f2027c01702ce) (w 0x8fc039869101a2 0x1b9445588c50b86 0x107c2fa85fb0e4a 0x52c04e81a70326)))) (q (q (q (w 0x238c5a88a530716 0x163c08d812708e6 0x15bc07183ab0656 0x29c447d856b03fa) (w 0x4b41af828306f6 0x2d41ad897906c6 0x59c1aa801702ca 0x2e7c12e409d809e)) (q (w 0x7ec04e847909ea 0x5c2b5844b0ade 0x13c0b38355025a 0x4b42b3816701e2) (w 0x276027816706aa 0x2b5c10689110ac1 0x253c093889901b2 0x27400b858f0112))) (q (q (w 0x10dc2b5844b0ade 0x3c40968167009e 0x4b42b3816708ce 0x31c1bd88ba8113) (w 0x112c00e83c5143a 0x27402781670ad6 0x22400b845f10e6 0x762b0801c8167)) (q (w 0x16cc0c88b7d09d9 0x161c35686ab1182 0x13c19580170b1e 0x14a44bd88f4816b) (w 0x28ec0b580b50a1e 0x12fc34485570082 0xdbc00e843b0896 0x25e450e84ef0036)))))))) (q (q (q (q (q (w 0x2cc0db80b7045a 0x117c2c58873052a 0xd241ab8017013a 0x760b3804f0112) (w 0x59c09883c51045 0x117c439801d013a 0x2760448017052a 0x2dc45d8979142d)) (q (w 0x5c22f8873013a 0x59c02780890692 0x1f3c1414017803a 0x761e283c3101a) (w 0xc8a027c3c5018d 0x1b6c2b0408987b6 0x2460268090813b 0x284051808d0025))) (q (q (w 0x22604483aa8027 0x1cbc398851d0e71 0x22ac46b8223047e 0x5c51881bf0bae) (w 0x1dac542876c8147 0x2ce2b286270cd6 0x1d7c05ac5930001 0x2bc3f440b7802e)) (q (w 0x253c4a1814b0b26 0x129a057ca310076 0x231405780931172 0x175c0a185cf1156) (w 0x13fc05b81bf0146 0x138c05985690aca 0x28d41464093802e 0x28e21a8565010a)))) (q (q (q (w 0x159404289b50126 0x24e1f584351522 0x2be2c98595103d 0x6ba059c0170002) (w 0x2cc49585610a36 0x2d43d940938126 0x28e05180170ad2 0x16542bd89db0165)) (q (w 0x1b1405187af098e 0x1eb439589b30ca2 0x24c3a387a50f46 0x2a442b4856507d6) (w 0x1b7402586f08127 0x5c05880171662 0x5c05c83d48147 0x24e07880928163))) (q (q (w 0xdfa061c3651639 0xb0c468865114ea 0x73422340d1802e 0x159404289b5146a) (w 0x416470800081c7 0x5c04980c301c6 0x2e140a58ab28187 0x7440d38313136e)) (q (w 0x103c07680c281c7 0x3444ff40c38126 0xaa405940d1802e 0x10ac06887eb098e) (w 0x225a083c0170b2e 0x1f4457a811d81da 0x23aa08fc7d30e9a 0x2c4425b80411326))))) (q (w 0x21c434686f30f86 0x2e432d86570e4e 0x29ac3a884c713a2 0xec3fc87e30fee) (w 0x12d802e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16644046942),(1,126455784022190),(2,1026919682631073931),(4,9664806928),(6,15532473782929018912775),(9,3122240455364267479428002563906189049081307153),(11,95),(12,95663820357678),(13,127007486132362),(14,1013429227398725752),(16,126033247002113479417102347),(20,114363102224523),(22,9187559527530716823696),(24,102816351125675),(25,500181277295937707954779816075),(29,516155),(30,70375254507567),(33,34156102444244244965580829),(34,10552618597779973734479),(35,100949106390483070995275783),(39,16711950531),(40,616566986015765835073474797762),(41,601711403275956826429109043247),(42,106696890636062613983551580),(52,708167595791297950663141965871),(53,6272586617478516924429),(55,133053390684326),(60,1974335),(63,8855279414280326471707),(65,1040456871268802735),(66,16175112400),(67,1418667969562755086),(68,66801232180504429300596878),(72,4169446089253156413457),(73,73450545571837270575136962),(75,516126),(77,8855495627750747005067),(78,75264561576132710787383496),(81,4422075381112613579992871844929567),(87,16644964481),(88,12765561280206010277919),(89,2031856),(90,16643989598),(91,2031646),(93,1058442681200779406),(94,136905439477865),(97,73451135867647629280788674),(98,22016477913943249282705007915008834201371040669727),(99,1769667),(100,1414162721943052317),(103,74054823978158554413744268),(104,534828786545552078411353686095),(108,133053390643369),(110,11621858626441855623185),(113,4888640136311536924235461814509582),(119,1085463728873414795),(123,2089335797133173826439968242941962),(125,616563963442930850773050523842),(126,11585483122077887742002),(127,13020487818),(128,1026919682631098536),(129,13020586122),(130,16644833374),(131,594277113283626907576744673359),(132,13020536970),(133,126456455119022),(136,8523422702080093708430),(140,1292566082363998234),(142,1080977170803466321),(143,72543814300120751362654267),(144,132502896591017),(148,126455515512999),(149,1121528814004535462),(150,39881586512057762335909056591799377979),(154,12550799533),(155,11745468573),(157,13423141001),(160,1908873),(167,131956429144110),(168,10994736874783114616842),(176,16712007769),(177,1053944578930204810),(180,35667481124729061556863024),(183,174243349318586598070527673520972848308238),(187,1121528813870096557),(188,8892371098746648649743),(189,1089999768187879590),(194,136905507012787),(195,4746638506658633277096109250314287),(196,1103513862249234576),(197,127006613561513),(203,39881018406491248950716958495130214431),(209,96218610016398),(223,10552519480648845975583),(231,128453091209501157257248785),(240,8412526041763025109131),(244,8929260061856380600488),(249,4427745561524495081490),(251,1089999768255258822),(266,96768768655499),(267,1026919682966675598),(268,1094501165839032494),(269,6494042137350181625995),(271,1414163272303001642),(272,1414163272303001626),(273,1414163272302936090),(280,74962293200719305290121384),(286,1049440979839688860),(290,13960339651),(294,842272647530389643),(299,8892357567059194142887),(303,2914887338908084027406),(305,1089999768120123498),(310,9187564042673940971688),(312,14794739153262386675778),(323,1116991675178483832),(328,1121523315976560841),(331,126457663258823),(336,9187568551774012260532),(340,106696891032379381192032336),(344,16711819465),(350,57491443542417847953778846112267059206),(357,12175256455500821782538),(358,12175328513094859710474),(359,12175328519691929477130),(363,1103508916796039375),(368,981897982156300426),(376,11745468558),(382,136905574195431),(383,232751467506954641783671439374),(392,136903694917813),(394,8301953677456122576942),(406,134706416484541),(413,14698537163),(421,8265082710607321956496),(432,136905372786914),(436,1080987069898670224),(437,16711827657),(438,11142315338119512449038),(441,8412728729037172129949),(444,1522279351851835410),(447,12322906976431257542726),(448,133055538430163),(452,133053592010918),(454,8855486620551492485288),(455,68917073725758914401157277),(471,4390843053533370474525),(472,15237587128865224638523),(474,355810761995763743),(475,1121528814004224177),(489,1585329197751689233),(495,123159329341583),(497,1121530463741403303),(515,2596428235151315378489095767769102),(519,123160135155868),(520,932353984919879819),(522,316941969865850748603931533326),(523,4169401060405050466335),(524,38689205310393583587811354),(525,100948885029553636389298190),(543,74055303670081061448696002),(544,9187564041576979701936),(545,194621209395299),(547,8597218685024296616130),(548,16242229475),(549,16242262243),(552,34155991763781452579602449),(560,13577312603838975057999),(561,136905439977641),(570,133056142303399),(574,576525628791447583),(586,75264118786709951224545474),(589,8458052039154094851968165726347290),(594,1080992019110232232),(595,1117020816129196200),(597,7708172398800219968447085843800093),(599,63145347830451359732031829871780257818),(604,9187568551774012211367),(613,264937908971150434294726705166),(617,8265069165717538734161),(623,130307833176236),(640,1085463729074946190),(642,9187564043773922377900),(643,1072128614883401853247521243150),(652,1711431636585504828),(654,12765628834750780792858),(665,16711983320),(668,136905372426419),(671,136355885498548),(672,134706416484532),(673,11585037196439035723823),(683,932356186829086859),(686,13355951674954057474095),(698,4169432588352093806640),(699,123709890969801),(716,8892326058356624605360),(722,14647012050793696149510),(723,14315123789751604543522),(725,15089733908562725388294),(728,1657386792460615728),(729,3481969),(730,3514655),(736,3481873),(738,3547409),(739,1080967276810059920),(740,2351385),(741,3449113),(743,3416349),(744,75264561576132710451806408),(751,1053965465691201632),(754,14499591248083033849922),(755,1945625415687847998),(756,8633913992795529773222),(760,136905506881717),(761,3383599),(763,599235825428683340252454420649),(764,3481903),(766,127008761307302),(768,1085496716772638891),(770,2170450587824091647890718030249998),(772,3252579),(773,3252563),(779,134704738558132),(782,14647165200672710262850),(787,1130526),(788,15052993570294320398402),(789,30226244894692669781499910),(791,15436169318),(792,3187019),(794,3023183),(795,12550791341),(796,134706416476340),(797,3481935),(798,3514703),(803,16241475698),(805,16107257968),(808,3383643),(812,9039931532844889342146),(814,10470113308),(815,16644128888),(818,129198857633821),(821,15704604778),(823,15705358563),(824,136355079839911),(829,3449191),(833,1013427025824710702),(834,123155839189008),(835,1117012564825276509),(836,127007486197902),(839,1121528814071316649),(840,11585037195888474431514),(842,34155733486843123370377230),(846,123159933321309),(856,102814001610768),(862,12617900201),(864,75264524660127115457077442),(868,127558852821199),(873,1094498417932353582),(874,38689980096170376120893502),(875,38689980181746465756643390),(876,1891582220159402046),(878,4722897959306882441230),(886,1558295504352436253),(887,8855364976073895190575),(903,381132868086438622484051445136945460682762),(904,594281947880267333963476230187),(915,34155069322977379661070353),(918,23879015370797896071069710),(929,202866002714655),(945,11678072878),(947,12483379258),(949,13825556558),(951,8855274904080005603375),(956,1026919683100868776),(958,1085489020191482032),(961,981886983817895994),(962,75264561576132708505338024),(967,8117553796209653702795),(990,9187568546825404874959),(993,1288079525166702606),(1042,8264925050529462878257),(1043,16712007905),(1046,1026942225639678146),(1047,113813011112078),(1049,3383655),(1050,3383583),(1058,1094503917638443206),(1060,2892063),(1064,1090003066655006832),(1065,38689980096170376120959038),(1066,38689980096170375852458046),(1067,10551947471814895312910),(1072,316947410622438425180156444710),(1074,1089997567486255182),(1076,68916778559838786648817806),(1077,1876088),(1078,35667481124734560054673470),(1079,8412670175645416308881),(1080,3547423),(1082,1927611017178366014),(1083,28412044368901200370982926),(1084,12987016787982040104977),(1085,1121529362753642697),(1086,936862535705018507),(1087,1116996623987441784),(1088,1089975026223218802),(1093,16174768301),(1094,108203214805083494590242886),(1096,91276814245717717129936913),(1097,11142112671738234265614),(1098,136905439453353),(1099,1080977169931051089),(1103,3121439),(1109,3416379),(1110,2580767),(1111,15033516128),(1112,1026919682631073959),(1114,127007553347786),(1115,74962293209725405033259175),(1117,8412728724089973891266),(1118,8892357587952331268290),(1120,3547439),(1122,3416445),(1123,1121529912374952103),(1126,16174776495),(1127,75264044999737504878420162),(1128,3383631),(1129,2892111),(1131,3416411),(1132,127007553347726),(1133,136351321169966),(1134,2744607),(1135,24181431293142290460262417),(1136,16644833409),(1138,936862535235518608),(1139,12685058214),(1140,136904030486741),(1141,102266259095598),(1142,12483674175),(1143,1085495068646301872),(1145,15503745190),(1151,12322934001327489499150),(1153,8634085096041432768608),(1154,2271877492634163252127011237855298),(1156,8265123215508995563547),(1157,932347939015483531),(1158,3468204084480583131150),(1160,16443195571),(1161,11745435790),(1162,1035930179346415643),(1163,2040037),(1164,132505715417264),(1165,72543814295617704243101838),(1167,12550824112),(1168,3383659),(1174,136905439903924),(1177,136123913954110099019494177768791812939782),(1180,873795096478441611),(1181,1026923531391606929),(1184,132503634780316),(1185,9150639005139001606187),(1186,8892357580805304344770),(1187,79170139185167),(1188,1121530463741853863),(1190,113259361722383),(1191,113261375111214),(1194,111225898279992691517685777),(1195,851275998359699502),(1197,103915594293390),(1199,15503589551),(1200,3416427),(1204,9150670557278186635437),(1205,1121528814004191399),(1206,1085491220020134095),(1207,1711429987989159996),(1208,927843788289327131),(1209,1121529362955043005),(1211,74962293209726508034818248),(1213,9187577552375861838018),(1214,8412728729038447247554),(1215,34156139337734042256015377),(1216,134706416525492),(1217,16711876713),(1219,1058442130840731787),(1222,1080966175620202523),(1223,2687559699735407727595811342090747176046575772),(1228,136904768463029),(1229,2842911),(1230,15503605935),(1233,1540145),(1237,157236270161951),(1238,1080992019110232231),(1239,12987084341976450662429),(1242,8892384613399460028624),(1243,1053941280395296874),(1244,94909827478753528008081455),(1245,1288081174434144285),(1247,3984933620767533785117),(1248,1359923),(1249,11142585555746422120462),(1252,113812742193227),(1253,126455716888743),(1256,12765561280205473407007),(1259,38689906295681632461873181),(1263,16174776489),(1265,8486475166888452751554),(1267,16712106209),(1268,136904298954960),(1270,126455783997608),(1271,74055119180119577168830658),(1272,1089968428347703312),(1273,136903694917843),(1276,927840490828922958),(1277,4280153591239116816464),(1282,10551893428619366842385),(1284,1711502557166010460),(1285,12765628834200219279389),(1289,2596388618048186500223332623048721),(1292,1089970077414260850),(1294,127008090243279),(1297,1089970077749862514),(1298,38689980082651328887906321),(1299,579413066993516285054074077322),(1300,1013431426824700108),(1301,8412589094907325849775),(1303,136905506881749),(1304,981870484633411611),(1305,837768498281513018),(1306,75264524655623515829674192),(1308,8412526042313250930856),(1310,4722897959306882441242),(1312,134704403013811),(1313,1292603469584891964),(1314,1089999215009276070),(1317,125356406571176),(1318,98967590600734),(1320,279806791001833873881163767822),(1321,1085496168627437740),(1322,136901278662824),(1327,1099011914909556914),(1328,936862535235526801),(1333,8265123242997524987979),(1336,136905372786904),(1341,128650444644382),(1342,2150183021712667094620374800023562),(1347,132506990485680),(1348,878300895263449260),(1351,1008905284121591904),(1352,121510666248348),(1356,1062978720112394410),(1357,1121521666105114818),(1358,16175112368),(1360,136905372664009),(1361,136905372663977),(1364,72846193360509896266252482),(1366,6862891406993494630427),(1367,932351787507507343),(1368,932351787306180774),(1370,8929260063506050695336),(1371,132505178595484),(1373,27505239328232134907518993),(1375,32342123247851515010080785),(1377,13355929156955920621615),(1378,119853277749278),(1379,14697709598),(1382,133606300934345),(1383,6442696720),(1386,1589386),(1389,1292583126337576989),(1390,1080981022584717456),(1391,16443154598),(1392,516143),(1402,436899197003194399),(1403,132503299317935),(1405,2170445636063934506369618433753105),(1407,15975236186289975017489),(1410,124524082295753612439453713),(1411,10588710347877613125646),(1412,104576031414278396255363103),(1413,127006613569711),(1416,10551947481162623344671),(1419,8892262992566530973852),(1421,837768498549981329),(1423,134705006993587),(1424,131956428775520),(1426,10551960991961706782751),(1430,8855419025868774957083),(1431,32342123337931203065126926),(1434,15571148995),(1440,1121515068699664563),(1442,1080992567254687822),(1444,1080962878159519856),(1445,594245071879327059109264850984),(1446,1053962166686457949),(1447,136905507012789),(1448,16175136941),(1459,8855491099955487432747),(1461,1080963428250927248),(1469,1751962932847730706),(1472,16174776493),(1474,981883686357368922),(1480,1950110319858933774),(1487,133053592060070),(1488,810746350761476216),(1493,9187577558973267255464),(1502,16174932141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1314897 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103c1f5811d01a1 0x1fac19a8106823b 0x41e2cb83eb023a 0x1fa440b833515e9) (w 0x47c09681070eb2 0x103c2b4856507d6 0x34619a80d0820f 0x41e04980c3020d)) (q (w 0x165c06180d10f5d 0x1e9c3d287a30f5a 0x15941f58093020e 0x30e21980938ad2) (w 0x2e43798aff0cb5 0x29ac3a880ed13a2 0x103c3f187d30fee 0xec2b283eb0186))) (q (q (w 0x600b80008187 0x156c06d81e50411 0x2534071824f079a 0x16640e581c5129e) (w 0xec2b280ed136a 0xbec1408279081e 0xe5c0618423081a 0x268c27540d18126)) (q (w 0x3b433388970b66 0xeb41f5842901be 0x2d142cb8423081e 0x1d6a06dc0170fba) (w 0x16c2071c7eb1612 0x37c07688971346 0x194407186670b66 0xfac1d684290cc2)))) (q (q (q (w 0x3b437c40df802e 0x1d643f480b9140a 0x10a4336887101be 0x5c01d83ad07d6) (w 0x103c068859701b6 0x24c2b280c30846 0x3461e280b28187 0xf141b980c512ed)) (q (w 0x26d42cc84f1056a 0x31600b87a9105a 0x165c20d88d30851 0x253c02580c50f4e) (w 0x1e40e981c50dd6 0x20b41d683eb0b32 0x1eb43d282c30f52 0x24c3d187470aca))) (q (q (w 0x31600b80c30ad2 0x1a5402580ed0dd5 0x1ebc068840f0f4e 0x1eb41618747018a) (w 0xeb406187a50f46 0x15a42b283eb0126 0x30e2c980008127 0x31c206801d078a)) (q (w 0x76049827704ea 0x1472049c0170209 0xbec3be40c59336 0x36e515819e81a3) (w 0x1f8206fca7b0eb5 0x1fe205ac017016a 0x2c443a840e38bbe 0xcd43ad41058fc6))))) (q (q (q (q (w 0x2ac57d41078e9a 0x1d1c56d8068823b 0x9b2034c7a50e56 0x181208fc5630946) (w 0x5c40b875b165a 0x1f742ca857a825b 0x12c0964131968a 0x5c19b8a12825b)) (q (w 0x5c06280e8828f 0x57e2cb87d2818b 0x278a0b2c0bf0ed5 0x2c820b3c393072e) (w 0x59c1c0416b8b2e 0x39a0b3c01d13c6 0x5c07540e7802e 0x5b600b842c81d7))) (q (q (w 0x3a20bac0170851 0x5c07240e9802e 0x63600b887881cb 0xf520d4c01707ad) (w 0x5c21541ab802e 0x6be00b83d8835b 0xc620dbc017062d 0x5c36e41c1802e)) (q (w 0x73600b890c838f 0x26ea0edc01710a5 0x5c4eb41df802e 0x7be00b85e683db) (w 0x21d20f8c0170db1 0x5c51e41f5802e 0x7ee00b849a83f3 0x11a0fec0170955)))) (q (q (q (w 0x5c4df4047802e 0x81e00b83b08403 0x25fa00cc0170031 0x5c42a4209802e) (w 0x84600b886c841f 0x1b52109c01710c1 0x5c36b421d802e 0x8b600b88ea844b)) (q (w 0x12ba11bc01708a1 0x5c0b44239802e 0x8ee00b8a2482d3 0x141a12ac0171721) (w 0x5c17f425b802e 0xf600b803c84c3 0x21da0b7c01702dd 0x5c20d4265802e))) (q (q (w 0x6fe00b81be84d7 0x255a13ac017135d 0x5c5924281802e 0x196c43880e6802f) (w 0xa2e2c482bb0352 0x19ec236811b0255 0xa1402088570bb2 0x2ac1458321064a)) (q (w 0x158c40984810eba 0xd542c4858514e2 0x1fb41b9873d07d6 0xf1440487cb12fa) (w 0x2a82095c35513d2 0x59a095c12b0796 0x2a84538816792fa 0x1f2c40483c513d2)))))) (q (q (q (q (q (w 0x1582146c12b0517 0x13e41e487cb087e 0x28640bb817f0256 0x22f41e48aa30622) (w 0x72c3e58809051a 0xf2455183111432 0x1f2c404828d117a 0xc445c08a188257)) (q (w 0x202445e83c91546 0x4ae146812b0f96 0x97421b817f09f5 0x7945d0428d8396) (w 0x128c1468a5f0527 0x19bc146c54b0abe 0x293214ec2fd0aca 0x1b4c004814b1576))) (q (q (w 0x2e144db8a33000a 0x69c0e981d1038a 0x15942b48b5114a6 0x14dc22e83cb0ace) (w 0x2aa2002c29d0ab6 0x160028533018e 0x4ac00283c9145d 0x1cdc11f87aa800b)) (q (w 0x2a8c2998a4a853b 0x28a214fc12b0be2 0x14d414f81cb01a2 0x159c09580050ac2) (w 0x156c146429f8256 0x21451a89b50cde 0xa7c218812b0aca 0x11644964005800a)))) (q (q (q (w 0x9b455a412b822e 0x1427f812a84db 0x87c2b98ac28257 0xdb42fa88ab12c2) (w 0x7a210fc43d0296 0x29c42b089ed0406 0x118c2b783c503d3 0x25b2146c00509fe)) (q (w 0xd5412283c512fa 0x9c3c7429f8882 0x15844ad839500c6 0x3cc1888a3904ba) (w 0x13fc231897d1552 0x71414f8441000a 0x1582095c12b051a 0x9dc12e82ab865a))) (q (q (w 0x71400284ff0256 0x10e2095c3c5051a 0x26ac556427792e6 0x344209428d81ce) (w 0xe02068c0c71552 0x4ac156c3a513e6 0xa5a15fc00509fe 0xf141d58aa114e2)) (q (w 0x23a40684297857e 0x25b41aa8085038a 0x3c423181e90256 0xf1400284ff052e) (w 0x34602580ea810b 0x1bec3ee812d0fd5 0x16242ca873b0eb6 0x112c07f85fc8257))))) (q (q (q (q (w 0x4b616e87cb05b6 0x6b214bc87101a1 0xf1453842bf9092 0x22f44f9849485a3) (w 0x1f2c404835505b3 0xb6e16883c51542 0x47e551811f03d1 0x6a415d832500be)) (q (w 0x39c32385d711ae 0x1cf43f6875d0156 0x27a41c783eb12fa 0xf1455082db0516) (w 0x16343e5880905a2 0xa2e43d85d083d3 0x2912168c05b0c8d 0xb6e2b184a5135a))) (q (q (w 0x62416d827b0a81 0x191a16dc3c50ac2 0x7a416882db00be 0x22d44f988ba85a3) (w 0xb4450e801b0056 0x6e1e287cb1012 0xf14344812d0f79 0x29141c6412d8036)) (q (w 0xeac18e85630972 0x22ec4f3853b072a 0xf140f487cb1012 0x22443d42d1825a) (w 0xf144f4809d051e 0x7a400d812d05a2 0x6c458580188037 0x270c3cd4089834e)))) (q (q (q (w 0x9745858881173e 0x1582096c58d0f96 0x73c2ed41b195be 0x12c2af80eb0902) (w 0x8340d389f10406 0x20c0938b0b00de 0x16342c287cb1012 0x17cc2408b04839f)) (q (w 0x2dac0c4812d0abe 0x16143e580670112 0x4b6087881d0b1a 0x15c09680f30df9) (w 0x7a440e81cf0f36 0x4b63ae801b0fbe 0x73e4aa82970d45 0x1bf43e58089017a))) (q (q (w 0x6c3ef812d01e6 0x16142c681e9103a 0xf744f440bd8eba 0xaac35e84a50566) (w 0xe541c0856303d2 0x1bf2096c3c50ac2 0x97407981a7039e 0x7a440e858d0b0a)) (q (w 0x158c24087df0eba 0x1bf2147c3c50036 0x9dc079832b02de 0x4b43cd8057051e) (w 0x1f2c2b18481088e 0x7a440e858d0b0a 0x204c00d87df0eba 0x174200dc0bd078a))))))) (q (q (q (q (q (q (w 0x6c00040bd8562 0xc440f0412d8b0a 0x2a6c1418647023e 0x128424b87cb1012) (w 0x6c208fc4fd0946 0x50403e413b8276 0x13f427d811f060a 0x50602c8646823f)) (q (w 0x1f409d82b90ac5 0x191c0a980251432 0x4ee0a081a30342 0x158c2b084a10cb1) (w 0x1bf44f8813a8283 0x16cc276832b068a 0xf400c80eb0bb6 0x163409687fb0b0a))) (q (q (w 0x8da09dc5630902 0x1bc101855f0902 0x20c10681a713e2 0x1f2c40481271616) (w 0x1fec2c2803d0032 0x19b2041c58d025a 0x246c0c687df052e 0x8340e189f10332)) (q (w 0x64102820304ba 0x138c2c68585007a 0x26041d6812d0ff6 0x12942af83a70eba) (w 0x138c1d68083078e 0x18e448584468107 0x1f2c3238a230542 0x1fec2c2803d0032)))) (q (q (q (w 0x158c2b0858d025a 0x6345118b0a831b 0x161401e80190f96 0x6362c6812d0ff6) (w 0x4ec02583270fbd 0xabc0d389f10332 0x49c4d6825d017a 0x6340d882050622)) (q (w 0x161401e80190eba 0x138c2c6812d0ff6 0x3d205ec5630ac2 0x92c08182270436) (w 0x6f406c86bd041a 0x1f2c05e80830246 0x1fec2c2803d0032 0x2041c58d025a))) (q (q (w 0x20e04180bd8b0a 0x2a6c07a835d023d 0x2864102824f0ac2 0x1f2c404819b02e6) (w 0x9742318881173e 0x64041881d038a 0x4b43fd8585007a 0x3fa08fc0bd0b1a)) (q (w 0x3be12780f501de 0x4ee0bf83df09f5 0x6840778a19026e 0x9744408b9f023e) (w 0x20740e280bd08c6 0x1f2c01e80190106 0x4b43fd858d0b0a 0x2f605480e88107))))) (q (q (q (q (w 0x47e0248b0701d5 0x2096cadf05f9 0xadc00a418d8ac6 0x66e31a81b6802b) (w 0xcdc0d688d304d5 0x16cc23041a38b12 0xeb424081750cce 0x6ba0f4c5610abe)) (q (w 0x64400c41af9336 0x1fdc55f87508437 0x125c59a42278de6 0x6dc46e8a048497) (w 0x2e40d787c284d7 0x9de4568222835f 0xa360df828d0f49 0x244c091821500c5))) (q (q (w 0x51e1618146842b 0x1e843db80430cb9 0x1f243da87bb0f8a 0xa3e1d682a88087) (w 0x5b2154c3450359 0x164c3af416d866a 0x64c388876e8557 0xb9c16542b78322)) (q (w 0x9ae025826a8573 0x20407385c90141 0x158c057408186f2 0x2ba050c433055e) (w 0x284141839d0ac2 0x201c3e4843305ee 0xb2e03f898c8143 0xf1405742d18eb6)))) (q (q (q (w 0xc9419380a10872 0x3cc37d804b0fba 0x286020832b0eb6 0xb6e047838701a5) (w 0x4c008813300e1 0x904121808f1696 0x1dec3e380d701a6 0x15bc3d74011900a)) (q (w 0x1c63f5823f0027 0x1cec099c1a901ae 0x53400942e381e2 0xfcc3f5856b102e) (w 0xdc3ad80a705c6 0x3cc37d80f10e76 0x175c2e788d70042 0x1624053803701d2))) (q (q (w 0x3cc37d875b0142 0x4e3fc80f10e76 0x23c0d4807101a9 0x1c7c078873b07f6) (w 0x3a42eb88d70b9e 0x863ad80a10b12 0x12742d582891021 0x25f404f85630116)) (q (w 0x6a400887eb00da 0xef44f483c507d6 0xcac40387c90ef6 0x3c439d80f30df6) (w 0x173c009854b0e3e 0x17642e585d711ae 0x18a407485db0b82 0xd1c39682710c9e)))))) (q (q (q (q (q (w 0x2bc01085e50c86 0x1d6c2c488050f8e 0x1faa009c7f90142 0x27a41f5897d0352) (w 0xcac40387c90532 0x8607485d711ae 0x4c17582ef0265 0x175c2e788d70042)) (q (w 0x1d6c050858901d2 0x2bc3fc80f10e76 0x90412185a68027 0x1d6c16580128043) (w 0xb42009c7f901e2 0x158a038c7f901e2 0xcac21c8577159a 0x223440840a78796))) (q (q (w 0x158c1858481093a 0xb9c1e782b9059e 0x29c548881d0796 0x19ec00980f10b0a) (w 0x162403880e90bb2 0xcac21c875b0142 0x29e3fc80af0796 0x4ce4f483c502cd)) (q (w 0xcac40387c90612 0x53605387f9015e 0xb6c1c2806d013d 0x2dec010406d811e) (w 0x12b4097808b0b06 0x11b4234870f013e 0x241415282a3054e 0x13fc1d5828500da)))) (q (q (q (w 0x149c0d5809d06de 0x27a41e289e707d6 0x20440a682b9059a 0xcac402877b0f8e) (w 0x1cec07986fb0b0a 0xb9c057871f01e2 0x231446b85cf0026 0x176433d85cb0bae)) (q (w 0x2842c4807101d2 0x1b605387f90eb6 0xccc045c8b50fb9 0xcac045414d8656) (w 0x59e03680130576 0xe4097808d1695 0xef4008870f013e 0x3c00682710c9e))) (q (q (w 0x6ac40e82bd06e2 0xfac4be87eb003a 0x59c184830b13d2 0x1f1c053806d029a) (w 0x201c3e488050ef6 0x1cec07986fb0656 0x2bc2a5871f01e2 0x173c00982e70576)) (q (w 0x17642e585d711ae 0x1c407485db0b82 0x1fe43ad80a10b12 0x15b407d812a801b) (w 0x8fc3d789e9078a 0x23c1fd830901aa 0x1f1c0a6861d068e 0xcac40387c9100a))))) (q (q (q (q (w 0x3c439d80f30df6 0x4c17382bb0e3e 0x1c407485d70b9e 0x1fe43ad80a10b12) (w 0x2bc31886410c66 0x4cc2b78a90801f 0x35411f87af13d2 0xccc30e808f07f6)) (q (w 0x1f2440287c70612 0x173c39d832b100e 0x2842c480e90bae 0x160c09780208023) (w 0x110c0d584ad0102 0x25f429384ff0fd6 0xf144f383eb013a 0xa6c236846913d2))) (q (q (w 0xa6413782a50546 0x3c4088011068e 0x18c4304860b0c82 0x1f24402877b0c66) (w 0x1bec2c2832b100e 0x1c7c078873b01e6 0x235c00982e7015e 0x176433d85d7118a)) (q (w 0x2842c4807101d2 0x205a007c7f90eb6 0x25f42b287eb0592 0x23c4828299013a) (w 0x27a41e283eb01a6 0x201c3e488050f8e 0x173c17380af0e3e 0x162403880e90bae)))) (q (q (q (w 0x1cec01b875b0142 0x3c00686fb01e2 0x4c3fc80f30656 0x1fac2b588168023) (w 0x4400ec2c5058e 0x46007800d0026 0x34008801d0115 0xcac00982bb001e)) (q (w 0x231411c8222801b 0x1f0c2eb88ab11ae 0x15a440b87af047e 0xb0c135400f8aca) (w 0x1bec40b87dd112e 0x201c3e480da8023 0x8340f1864b02b6 0x1f7414285568027))) (q (q (w 0x235c33d8a0b08de 0x174200ec5d70bb2 0x1f742ab882f074e 0x10f400e80e50096) (w 0x29401787eb0df6 0x1cec0cc81c3102e 0x8cc40e88510ade 0x14dc126825d0ada)) (q (w 0xf8c5a482470a76 0x49c09188110c6e 0x1d6c009811b0416 0x4e059864b02b6) (w 0x7600981df0f5d 0x209a010c9490165 0x5ac235802f8902 0x742ec81f90cf6)))))))) (q (q (q (q (q (q (q (w 0x204400987af0076 0x76059811b10a2 0x1f7423588691305 0x7c411d82850cf6) (w 0x10f440387c90426 0x1cec4c6801c806f 0x1bec01b816b01e2 0x81412e81990386)) (q (w 0x2cc15083e30a76 0x214400987af0076 0x46c408881d087a 0x23040f7401d902e) (w 0x1fac05c87ae806f 0x1b60bf84de8073 0x21a038c8ad0191 0x20a040c0c90152))) (q (q (w 0x1540ba40878a92 0x129202ac4c70b3a 0xa842af810f056a 0x207400288208117) (w 0x13aa002c5950b26 0x1240e6408d8336 0x158c09f891e811f 0x18e450e8784813b)) (q (w 0x18dc445893b00ca 0x158404e8779026a 0x27648b81e303ce 0x15b41d3817b0f09) (w 0x79c3bc86371116 0x27448b820b03c6 0x27444a891e813b 0x21c0e3409d83ce)))) (q (q (q (w 0x9ec15a8b40813f 0x78c0f3892d094a 0x29e2cb803c8143 0x1d8c069c04f115e) (w 0x8bc0d240d58206 0x35604e820b01aa 0x1d6a06dc9030fe9 0x3ee3ac874d08c2)) (q (w 0xc651580310339 0x1c941f980df13f5 0x2902095c74f0eb6 0x246a067cb1f019e) (w 0xc2097c327086e 0x245c003820b03c6 0x53a018c09d01aa 0x642c48a410d06))) (q (q (w 0xc429c814f13ce 0x205c06287ea8063 0x3143f1414d8eb6 0x5342ba87510fee) (w 0x1d6c2ba8750818b 0x31657080c500ae 0x76c13181e910a1 0x11f20a6c561075a)) (q (w 0x5343a887f5010e 0x2820a6c16b15c2 0x14e4105813f08fe 0x59e0f181e7125a) (w 0x1f4a0abc1570301 0x127c0a6886503b6 0xc040b381570ef2 0xeb454d83a70606))))) (q (q (q (q (w 0x1c1f58b1f0ac2 0xc4570891701aa 0x14e40b581e3125a 0x2620a6c1e70896) (w 0x33c07085610736 0x4fc12e409983c6 0x33e0f381e3125a 0x38659684171211)) (q (w 0x41e3a881070255 0x31607089a30189 0x2ac098889f01cd 0x41c06287d10e5e) (w 0x15842b785270d3a 0x11fc2408ae1074e 0x262062c44b125a 0x28406280bf007e))) (q (q (w 0x79c0a680cf0ef2 0x14e406a820b03c6 0x7e2018c031122e 0x15b4018403f810e) (w 0x24ec01689e88063 0x2c7c48b853904ba 0xf142b08a4104fe 0x112a016c2290062)) (q (w 0x2842fe868905be 0x24b4114825d027e 0x274016853903ce 0xb60f1820b01aa) (w 0xc63a8803f0fe9 0xfe0a780790031 0x10444b82bf01d5 0x23a04cc98700be)))) (q (q (q (w 0x1f8a047c6f3104a 0x25340e6409d844e 0x31612287b4817f 0x17c2067c53705f9) (w 0x3560f2853714be 0x1f22070c55b14bd 0xb743b340e78496 0x22ec43e41078076)) (q (w 0x1e243c98683062a 0xb04242862a8257 0x11ac237800b06e2 0x20cc07281ab0352) (w 0x1b4436288710ca2 0x10f439783f30262 0x1f7c3e880a502ca 0x15a42b782330a4e))) (q (q (w 0x15b412380210fb6 0x48c31b87d913f2 0x1f543c587dd024e 0x46c03c82590b1a) (w 0xe9c097400b812e 0x6640e1828b0043 0x2daa098c001024e 0x4c20a6c14f01e6)) (q (w 0x40a683e30a76 0x91c2b4856f04ba 0x4aa0a6c0790b12 0x49c0a78763004e) (w 0x449684b9093a 0x9642c4814d0ad2 0x82c005809700f2 0x4f409382808017)))))) (q (q (q (q (q (w 0x91c000892d0972 0x162400585690466 0x82c04b807904b2 0xa2013c22b0017) (w 0x1e240ea8ad500f6 0x4e40ca81710f16 0x964005802704ba 0x2005c09700f2)) (q (w 0x832013c589005a 0x1e9a005c0270016 0xeb42408237078a 0x70c0d8855f0dd6) (w 0x2ac45158911034e 0x1ebc3d487a1041a 0x23b401d87a300f2 0x9e2c480010016))) (q (q (w 0x14ec29b81070261 0x1e41f1820504ba 0xc9447685890002 0xf8c102825d0332) (w 0x23b42c4800100f2 0x17441d3891a8053 0x70c01482b11176 0x14ec102825d0332)) (q (w 0xec3d487a10a6e 0x162400083e3024e 0x392014c07911da 0x131c055857b113e) (w 0x1043d687a50f06 0x1cac4ad85650ace 0x6e409b825d0542 0xf8c29380291466)))) (q (q (q (w 0x401381270246 0xec3d180790f5e 0x25c2c4800b11da 0x104040874c8017) (w 0x2c0eb820b033a 0x159c0df874c804f 0x149c2be86d110e2 0x2d14013820d07c6)) (q (w 0x1cbc11a81730aca 0x4dc4af825d0542 0x1e8c00081130372 0x1f4c44b8168804f) (w 0x1cbc2b580f10fb6 0x1f743d181df0146 0x1d3400581f50b6a 0x14dc0d381c3010e))) (q (q (w 0x1f644fc820504ba 0x4093812307c6 0x65c3e94029804e 0x15ac3e883c50e9a) (w 0xad4252847f0896 0x80c1d683a70abe 0x6f451582930362 0x245c2a5800b0386)) (q (w 0x396000820d0f6a 0x225c57a85670fa1 0x3b4078874d0fa6 0x239c5cf87a304a6) (w 0x9c01480e504ba 0x48c2f440278f46 0x13c07f40299472 0x3a027c00101ea))))) (q (q (q (q (w 0x1fac596873b07e6 0x13a007c5670eb6 0x256c0cf805d00be 0x354014813702e6) (w 0x257c48b85650cde 0xa82027c00104ba 0x13c5cf83e3040a 0x13e000895f04ba)) (q (w 0x634098833b0719 0x664150853b0042 0x70c000812707c6 0xa54097405d837a) (w 0x80c04588f3155e 0x174106806f0362 0x85a02ec1c30002 0x8341f181990a6e))) (q (q (w 0x6f40dc805d0526 0x245c2a58027009e 0x840c640278002 0xa0c16a832908e6) (w 0x8600089170212 0x13e13382690651 0x17619482f5064d 0x14d428b82910041)) (q (w 0x297a010c04f0002 0x842b0855f08e2 0x4ba010c20b0002 0x42b0855f08e6) (w 0x3961cc811080bf 0x11cc02e82d70505 0x3940c6805d893a 0x4e445881c900be)))) (q (q (q (w 0x82c00089170006 0x1742b040e5809e 0x40278917031a 0x17c010854080bb) (w 0x22c402e80f30792 0x860008917024a 0x23c03e834d1535 0x46c01e80210ea2)) (q (w 0x5412e817d009e 0x39448b88b100ba 0x8600c81250002 0x1bec2a08049001d) (w 0x3cc1e4875b00be 0x94402e80210ff2 0xf448b81251162 0x4072825d0032))) (q (q (w 0x1fe4412809c801f 0x3c42b285670f4e 0x4f4129892d01da 0x97400789ed021a) (w 0x6401e800101ca 0x62402f400f8416 0x11cc1e088688043 0x13c48b85610abe)) (q (w 0x14ec43788d880bb 0x13c000891700ba 0x3c08781290042 0x1fe40478750801f) (w 0x43412980f10032 0x6401e810b13da 0x1d42010c20b0236 0x13e3fc8825039a))))))) (q (q (q (q (q (q (w 0x279c45a89ef1439 0x1c015804f078a 0x10408d891700c2 0x2524102802080bb) (w 0x6401e805d0216 0x3cc45740218416 0x3c010805b007a 0x40a007c0190002)) (q (w 0x16e02d802181a6 0x159407980ed00a5 0x444252405380de 0x2a6c2af827904fe) (w 0x14c08781b10406 0x16c48b8021000e 0x86000803d041a 0x1fdc0a5811f0ea1))) (q (q (w 0xf43d386f300a7 0x77a02dc25d034e 0x24444f3405f80e2 0x1bc2b2805b00c3) (w 0x4106825d16d6 0x16e00c800f0042 0x14a038c0610001 0x1e9c37987f9104a)) (q (w 0x16c5cf856500e2 0x3c010820d007a 0x4fc0c2400f8032 0x46c2b2806e8043) (w 0x52c2fc87db0322 0x253405e82610bb6 0x3c4397874d12e2 0x1bbc01e87d30f46)))) (q (q (q (w 0x2c0138019001e 0x253408c80bc80a7 0x8d4397874d12e2 0x1e8c005825d01e2) (w 0x16c5b5805280b7 0x3c01e87d303ae 0x14e00580270032 0x83408d80bf0e99)) (q (w 0x6400786ef00a6 0x1f4c079800b004e 0x9c00c803d001e 0x3cc0b5400f8016) (w 0x3c41294027801e 0x434087813904ba 0x94c010825c80a7 0x43c037810d01e2))) (q (q (w 0x3c0b58053041a 0x3a010c00f015e 0x11cc4e4405b815e 0x1fac49683f313a2) (w 0x27b42b5856500ba 0x1a440eb8817041a 0x175c45588d70192 0x1bec00c804901d2)) (q (w 0x175c1f981fa811f 0x159c07488170fd6 0xa8402085270aca 0x257c558895b1292) (w 0x8fc04781b904ba 0x3c439d875b131a 0x165c3e487af0226 0x26c325408f82d6))))) (q (q (q (q (w 0xf8c0938537003a 0x8340eb805e803b 0x233c23988e48137 0x6242b0855f1292) (w 0x245c3ad809b003a 0x2d24078873b0f92 0x1f743d7816b011e 0x84013800f0016)) (q (w 0xad44d6401d80b6 0x7942f88b4f041a 0x3c2ca801c8043 0x2a641698a9a801f) (w 0x47c10f81430fee 0x1fec3fa87510092 0x3142cb86f30f4e 0x74c27884f5010a))) (q (q (w 0x239c0f2825d034e 0xbf40eb89170016 0x834488855f0ac2 0x2ef45d0401d801e) (w 0x152c106801d004f 0x3743f7401d801e 0x164c3d986ff1372 0x16e15585650ace)) (q (w 0x175c45589c10191 0x1bfc39f8049017a 0x3c407985930f66 0xa1a047c8e10556) (w 0x74047409d8b26 0x152c013401d8016 0x1240e340278002 0x1fd43798751010e)))) (q (q (q (w 0x79412e81d300e2 0x244417e802711ce 0x74000803d041a 0x239200ec00f0016) (w 0x14ec48b8945074e 0xc0738a7105fa 0x9e27181d30416 0x7fc10282fd13d9)) (q (w 0x22c2013c02704ba 0x2d42024c9ed02ee 0x9740248ba112d6 0x22c2038c9170a96) (w 0x9c48b80710396 0x19c43648128804f 0x3c402d88e508ea 0x23841aa801903a6))) (q (q (w 0x239202dc0270002 0x16c477867101e6 0x9c00088e106aa 0x3c0058019003a) (w 0x118c2b2868e803b 0x25040e880f10126 0x27b200ec00f003a 0x1a440eb87db0d82)) (q (w 0x2f42eb88ab01fa 0x25043a68971129a 0x2d407980f10e5e 0x1ed40058019001e) (w 0x9e00e87a30fae 0x9c3e9815f0079 0x760058019003a 0x884058850b0a31)))))) (q (q (q (q (q (w 0x175c45588d7118a 0x9e1f687c30172 0x684300832b0831 0x1d3405c80270082) (w 0x15ac3ef87d107da 0x8d43e9800b0aca 0x9e0e2815f04ba 0x13ec020832b0829)) (q (w 0x4dc0bf895b0e5e 0x1f442b880d51472 0x9743e98a9d0016 0x257c3d180270cde) (w 0x740e2815f0002 0x4dc529405b801e 0x7e423589710902 0x7c421e811b0cf6))) (q (q (w 0x159c43287df173e 0x1f6412e800b00b6 0x1f6c0e2815f12be 0x3c00e87a3004e) (w 0x128c28240278e9a 0x57c0008027021a 0x1ed4007801d038a 0x16e10289e6804f)) (q (w 0x400e81c504ba 0x15c2038c027001e 0x50454c83e90a6a 0x10d449c802b0ac2) (w 0x18c45e843706b6 0x5fc0b9895b09f6 0x3c44a080711472 0x412e895f01e6)))) (q (q (q (w 0x3c00e81c5153a 0x2d2038c0270f6a 0x1c4013800f010a 0x2adc53080f4804f) (w 0x8141278561074e 0x2c5a038c093119a 0x2a740388a39026e 0xe22038c1c5119a)) (q (w 0x43409180290aca 0x233454e8071021e 0xabc4c74071838a 0x25ec253827b1232) (w 0x13ec4778a9d09ae 0x3842b8408586aa 0x19bc118829f0ac2 0x28e457b8205010a))) (q (q (w 0x31427d817f1282 0x1c41aa88ef01e2 0x2a7401388cd12be 0x3e007801d038a) (w 0x7612780ed0b8d 0x42c10c88950141 0x4f4496402784ba 0x8a41238a8f041a)) (q (w 0x1c62b480930492 0x75403b807b11b1 0x11cc20880fe80ef 0x5c4496805d0466) (w 0x83403b81130392 0xb412e8895004e 0x1eec3e9856900e2 0x5ac0058019007a))))) (q (q (q (q (w 0x89202ec00f0126 0x21943e884c707da 0x29401881310fb6 0x14ec0ca856f0466) (w 0x22c4123825d0042 0x48c1f181270a4e 0x15b431b802d041a 0x5ac48b805d0026)) (q (w 0xc6007800b0126 0xf14156836b0ba1 0x22c4010853b0ade 0x83409183e3024e) (w 0x17648b8637005a 0xb410684731359 0xab42b183ab06d6 0xc4059856f078a))) (q (q (w 0xb41064031801e 0x3c2b4803080ef 0x1ee2b4800e8063 0x2334001844b06c1) (w 0x22c4123825d0ada 0x222c016807b08c6 0xc4007891700ee 0x21fa042c09300f7)) (q (w 0x5e40e6408f8b26 0x69c106810b0236 0x23c04e825d03c6 0x28600082ab1116) (w 0x43c4ef81d10bed 0x2c00c856d0142 0x222c04280f300f6 0x482042c031001e)))) (q (q (q (w 0x214466808f0456 0x1ec0008031001e 0x2aa2007c00f0ad2 0x1102018c2831232) (w 0x165c13a407b84fa 0x5e12c8016810b 0xaa2047c0071271 0xec05e40a18b3a)) (q (w 0x2ce2ce816c814b 0x2a05ac03b0995 0x31c22340bd8346 0x2e528800a817f) (w 0x29f2062c25904c9 0xec04040d381f2 0x3560f28a5e8103 0x1a206ec33902dd))) (q (q (w 0x118c136406995c2 0x39607788cc81c3 0x13e4073c4710985 0x1364280802b1532) (w 0x3be0dd8155033e 0x37206ac53701a9 0x6f410a40dd809a 0x41e24b850481fb)) (q (w 0x15c4a380f30ea1 0x29405482768217 0x8fc21182ab0216 0x1cfc2b787b31286) (w 0x162400780190186 0x30e04980010806 0x25f4543806d1199 0x30c0e28a9d0f9e))))))))) (q (q (q (q (q (q (q (w 0x164c0498001015e 0xc2036c56b0002 0xac26d83e906f6 0x22dc0318231011e) (w 0x50c0cf81a1024e 0x26e4111879d11b6 0x29405485d71156 0x15bc3d98941047e)) (q (w 0x1cfc37f804b0ad6 0xc2407880f30556 0x4057806d001e 0x164c3e7880d0126) (w 0x47440d402b8002 0x1cfc37f87ef0d0e 0xac00780318b26 0x2dc04980f301e2))) (q (q (w 0x1fba036c0010b12 0x2ec00c408f8b26 0x1ba05dc04100ae 0x6bc15d84c308e2) (w 0x5641b7801900d2 0x25408483a101de 0x10d405d80c7117a 0x14fc27d856d086e)) (q (w 0x159426c896909f2 0x44c08a81cb00da 0x24c07980f1001e 0x23c0578589016e) (w 0x6a2034c02b0002 0x197c05580d700d6 0x50c2c9873f0d0e 0xc240c180c500ca)))) (q (q (q (w 0x235c2e780cb011e 0x1962c480eb0bae 0x324376850b0b05 0x164c39f86870f66) (w 0x19400c88b7098a 0x175c45588d7118a 0x8d4473811b01d6 0x2dc079800f04ba)) (q (w 0x45c015808f0b12 0x24c0788941013a 0x19600080af00d2 0x22ac2fc88930191) (w 0x1ecc42b85d70bb6 0x71400c85930e7e 0x23c2c480b7034e 0x24c07880af0056))) (q (q (w 0xc2032c0650002 0x3c400780650ada 0x162405b809301e6 0xc2032c02b0002) (w 0x3c03280050aca 0x2dc04980f301e2 0xae01580010b12 0xaa018c5930dfd)) (q (w 0x3cc00080310096 0x605b800f0126 0x4f4413402b94aa 0x11403f80e88063) (w 0x3c07986fb0096 0x33416540658eb6 0x2d22034c5950eb6 0x4d412e82470062))))) (q (q (q (q (w 0x46c00c8191034e 0x162400080770026 0xc61e280008027 0x1d403980471265) (w 0x49c0ee81a71022 0x8140c4800504ba 0x1f1c01581eb118e 0x170438f877b100a)) (q (w 0x26c018856100a6 0x17e400987af0192 0x176c31d85d71156 0x12c2c480cd00ca) (w 0x3c3ad80f30df6 0x16540b58597001a 0x6e410d40058002 0x205a023c589034e))) (q (q (w 0x204423584b10aca 0x161400081270972 0x165c006800f036e 0x39c5b3406b8236) (w 0x5fc035801913da 0x14089804704ba 0x50c01885630902 0x88c08d805303ae)) (q (w 0x1ebc11f809b0192 0x6dc15d80690026 0x22ac33d85f90c76 0x1942eb85d90bb6) (w 0x343ad86fb0096 0x3c0b5859701e6 0x165406685890002 0x1cec078816a800b)))) (q (q (q (w 0x8f2002c0050b2a 0xacc2e884a50042 0x158c007830915ba 0xfac521400d8002) (w 0x1d5c4f4829d140a 0x1692009c6f7122a 0x54406985ef03b2 0x88c11080f9003e)) (q (w 0x114c263825d046a 0x139c0d381b50366 0xa2445585b312aa 0x97c46f85d70bb6) (w 0x12c19c8a050e4e 0x27a00fc00f01ba 0x7c0788a310ace 0x158c240800f0096))) (q (q (w 0x2b34043401f8002 0x27a40fc89ad1522 0x7c37180a90136 0x149c00680130ac6) (w 0x3cc07880310ac2 0x4e0078001000a 0x4cc05f83dd1521 0x4c3a5801f93d2)) (q (w 0x158c184854b10d6 0x3cc0788031001a 0x27a009c00f0002 0x27a40998a91159a) (w 0x21ac1e2818d001a 0x3cc00280010a96 0x12c007830901e2 0x1bac3d587470063)))))) (q (q (q (q (q (w 0x3cc00780130f42 0x158c006801e8027 0x4c01d87a1078a 0x3cc000854b10d6) (w 0x36007830901e2 0x20443ad803b0061 0x343e487af0df6 0x7b2006c0f3001e)) (q (w 0x1fac00d8527075e 0xf142b585650ac2 0x8b41118b6703f2 0xec2eb81271156) (w 0x1d6c4c6823f0136 0x3c39d87af008a 0x340788001000a 0x15fc33280de8027))) (q (q (w 0x344392823f0afa 0x1a8c34c8871118a 0x224293848112aa 0xf1406385610ac6) (w 0x3c40028001001e 0x73a00dc013001a 0x1e840448005005e 0x1d1c00680010026)) (q (w 0xf140d84013801e 0x4e00d8012803f 0x447680611339 0xfcc1d780b08037) (w 0x15ac2b286f10106 0x196c2ed85f9056e 0x8b44a6825b014a 0x26c0fc811b024e)))) (q (q (q (w 0x1b8c3758acf0152 0xc24006801b0026 0x3cc2118005001e 0x2cbc358400d81e2) (w 0x25342b6800f0df2 0x1b8c56786e915c2 0x3cc211800f0612 0x3403b812701e2)) (q (w 0x15b400640138002 0x158c0c486168037 0x403b81270abe 0x1a5c4aa8064805f) (w 0x6442fd85f30b6a 0x4c08d80f1000a 0x644a6802f0902 0x40068077024e))) (q (q (w 0x66007830901e6 0x4d412e82470055 0x15bc005878c805f 0x25c3cc87970096) (w 0xbc0d3801915c2 0x49409380130036 0x40068077001e 0x402e80268017)) (q (w 0x12e2009c00b001a 0x2c00982470ad2 0x2e000800d00ee 0x3637988251121) (w 0x2c0a7803d115d 0x2443424013800a 0x7403785650fee 0x1d4402b80810e66))))) (q (q (q (q (w 0x83403b81d70f4e 0xf43fc8001001e 0x660058005029e 0x49c4ce88f30205) (w 0x80c5d581b08037 0x4c00d82a101b2 0x760008077041a 0x403b8a2704b9)) (q (w 0x1160dc8a888063 0x80403180ed0cb9 0xcd426380450062 0x22bc3b3864b0cd6) (w 0x74010856515aa 0x4007830900ee 0x76009800b0036 0x4dc2b3804315a9))) (q (q (w 0xbc10280290972 0x152c435819904ba 0x2524091800f0612 0x4c005801b003a) (w 0x131c10040298002 0x84178802a8063 0x6c00e81230002 0x1742010c0290026)) (q (w 0x9cc2638209075a 0x22bc325866b0012 0x9740d381c301fe 0x8425c82050a76) (w 0x4005801b1292 0x28a004c013003a 0x1d9c31380870076 0x3c18480050c5e)))) (q (q (q (w 0x81412e81c30ad6 0x242b2856d0542 0x400d801d1292 0x1404f40098026) (w 0x29ac05c826a8027 0x159c01d83090fc6 0xec00985650fee 0x1fd426987510096)) (q (w 0x2c3fc86f30f4e 0x1a8a00dc00f0612 0x9740d385b104aa 0x4c0188737049e) (w 0x225c00085670542 0x12c01d801b0612 0x159c009401d801e 0xec00e880f0043))) (q (q (w 0x762b5800f0096 0xec0098af50fcd 0x3c184801b112e 0x3c14b863e8053) (w 0x158c24084608063 0x2cc05083ad169a 0x176c41a85b30cc2 0x74014856501d6)) (q (w 0x12c01d801b0002 0x1594008401d801e 0xc2401487eb0072 0x3c025803b0036) (w 0x744088021003a 0x4601d800f0096 0x844107848102c1 0x159c043401d8002))))))) (q (q (q (q (q (q (w 0x225c37c801d0043 0x1400d800f0612 0xa62b586f70df6 0x440148af50de1) (w 0x6c0078309112e 0x11941bf40118076 0x16cc2b280fb0eb2 0x1984333808711a2)) (q (w 0x2b143a781ad043a 0xa6002800f0612 0x2b1a010c0210ead 0x1d5c0148021003a) (w 0x1401d80110eb6 0x3c184801b112e 0x1eb416187a48023 0xc42b2856711fe))) (q (q (w 0x1eac3d7801b0026 0x1d1c00786eb0096 0x282404540138022 0xab454c83ab098a) (w 0x7042b2815d050a 0x234446282bb0f5a 0x198433180bd028e 0x43d283d307da)) (q (w 0x1401e814f0012 0x3c02587af0016 0xa3c02a401d8e8e 0xca010c4c7035a) (w 0xaec0d880350286 0x2341d68073096a 0x1a8c34b85c51242 0x9740d385b10412)))) (q (q (q (w 0xfe439580c1049e 0xa843d8843d0042 0x3c00480010ace 0x2c002803d029e) (w 0x1eb43d784c70f56 0x12c009801d0ad6 0x225c00886eb0e8e 0x4600783090036)) (q (w 0x53c01e894d009d 0x2c002800f0612 0x400880770236 0xac12680f48027) (w 0x4c0ad86370246 0x4403b800b0012 0xf403840118002 0x2c002814f004e))) (q (q (w 0x70c01740138002 0x403b80130246 0x8140f040138022 0x152c43589490246) (w 0x70c12e800900b2 0x94a00dc0110002 0x6c473819d02a6 0x70c02c825d01da)) (q (w 0x6e00980110012 0x3b4567805f0e65 0x1e9c033820d03ae 0x43c0868b1a803b) (w 0xf400e81291396 0x44009801b029e 0x72008c00b000a 0x2552009c00100ee))))) (q (q (q (q (w 0x1bcc3a887e30e86 0x26200dc7f90f4e 0x15d43d7875b0076 0x8c18383eb0036) (w 0x12fc2b589871536 0x120423f844b0976 0xda40d8855f074e 0x70c51589110526)) (q (w 0x257c0c581a70372 0xc2410680770032 0x42a5886b001e 0x24003800b000a) (w 0x21144c040098022 0x157c2b182850312 0x101c31e84810382 0x61c006804d0bf6))) (q (q (w 0xc2441286f309a6 0x1fe4007811b0002 0x53c01e87a70076 0x140088009024e) (w 0x7f43f1400d8016 0x23142b2856b0ff6 0x2942eb88ab11ae 0x1e9c007875100ae)) (q (w 0xf400680ed0e66 0x440048127029e 0x7ca00cc0050016 0x15f405683fb0a12) (w 0x1a442a1855d12de 0x8fc4558961118a 0x64c02b87508037 0x1fdc0a5801b0bea)))) (q (q (q (w 0x3b4399801901c6 0x152c3d3803b001a 0x1fe4007811b0002 0x24093814f007a) (w 0x3600580050022 0x15c597856f0fc5 0x15b43fb800f04b2 0x14093814f007a)) (q (w 0x3400880090016 0x1a5c26985b08033 0x64439985f301da 0x2b843a880570032) (w 0x15b401787f7034e 0x53c01e87f9001a 0x2408d8125024e 0xc24002800b0022))) (q (q (w 0x69c5294005801e 0x60c4b58751076a 0x1dc08d856d001e 0x2600080051116) (w 0x152c43581c504ad 0x2e0008077000a 0x2c01f80a70011 0x2e0bb81068013)) (q (w 0x974002856501c2 0x1a3c024400d8002 0x152c435896b1332 0x46000825d000a) (w 0x1d443d380570169 0x3c00881d70fee 0x29c12e82350306 0x32008c0090236)))))) (q (q (q (q (q (w 0x60c05380110f76 0x3c2b581048023 0x7da00cc0090f4e 0xedc53880cf074e) (w 0x74401580010006 0x82c00dc0050396 0x6442fd85b50032 0x1e9c379803b009a)) (q (w 0x46c00781830012 0x4400281d3034e 0x7441494011814e 0x14000854b0396) (w 0x16d400b8750803b 0x97411a85430c26 0x1e9c10681d7003a 0x3c05380110012))) (q (q (w 0x21c10f8036802f 0x4b40d387f506da 0x2e7c03787fb04ba 0xec10681d7002e) (w 0x1bcc02680090f4e 0x4400080050026 0x6200bc00f014e 0x29c00b87f70bb6)) (q (w 0xdd40d787508033 0x52426180f70576 0x6440c78143028a 0x112427880190bf2) (w 0xbf42af81eb0fea 0x1bc3fd81a70fc6 0x1594006856b1222 0x1bcc02680170fee)))) (q (q (q (w 0x1eec3d380130076 0x83405387f10f72 0x400781830022 0x2b52006c009000a) (w 0x2e7c3dd80e502ba 0x8b400288cd0aca 0xd2a008c009001a 0x13ec26182e106ba)) (q (w 0x128426c815501de 0x3c184892d0056 0x159422484630ad6 0x8b400281c512be) (w 0x440008009001a 0x21c40ef87508023 0x21c06d846b0cfe 0x12042b080d50ff6))) (q (q (w 0x2664102811b0e66 0x1e9c46688e7049e 0x257c008866f0fea 0x341168005038a) (w 0x256a009c0010012 0xac00bc1370276 0x2334008868f0026 0x24006822d038a)) (q (w 0x2332008c001000a 0x3411681c5002e 0x1972009c0050012 0x3ac41a8661010a) (w 0x16402080110c4e 0x8142b083ad01ea 0x3411688cd04a6 0x1403c80010012))))) (q (q (q (q (w 0x3f401540178026 0xc2400b80ed049e 0x3411688cd001e 0x5e00980050012) (w 0x9454d835d00f9 0x81c3ae4019800e 0x21c414687470eae 0x1a740ba866d0cc2)) (q (w 0x640b185650ad6 0x15841d6801501ea 0x4042cb824f040a 0x4c00b81a11226) (w 0x23342a5886b00f2 0x3411681c512be 0x4400080050012 0xf1416c81328013))) (q (q (w 0x1ec4af8063000e 0x3c18481c501e6 0x24002854b10d6 0x92c02840078002) (w 0x21ac00183b70036 0x71400480010a96 0x82c00f4003800a 0x7440e5802b0002)) (q (w 0xe00180050012 0x5cc00280070a01 0x2003c00304ba 0x240008061005a) (w 0x2e125800a801b 0x142b1843709f9 0x3e00080030012 0x3c251805b0055)))) (q (w 0xc12e8009000a 0x1c4f640098002 0x340058009021a 0x4002800304ba) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h55 h62 h75 h80 h91 h92 h96 h107 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u107 (R u91 (R u75 Z548 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z554 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z557 75) 91) 107)
  have u67 := (R u107 (R u91 (R u75 Z558 75) 91) 107)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u61 := (R u125 Z3124 125)
  have u126 := (R u62 Z3177 62)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1314897 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z1322 82),Z2357,Z3553⟩,⟨(R u1 Z415 1),(R u98 Z1740 98),Z2647,Z3794⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1948 98),Z2914,(R Z3918 u76 76)⟩,⟨Z1126,(R Z2115 u73 73),(R u62 (R Z3201 u61 61) 62),Z4013⟩⟩,⟨⟨⟨Z218,Z4165,Z218,Z218⟩,(R Z1470 u61 61),(R Z2404 u43 43),Z3633⟩,⟨(R (R Z588 u11 11) u16 16),(R u34 Z1803 34),Z2690,Z3831⟩,⟨(R Z941 u27 27),(R (R Z2005 u111 111) u119 119),(R u125 Z2956 125),(R Z3937 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2166,Z3318,Z4052⟩⟩,⟨⟨Z300,(R u62 Z1519 62),Z2512,Z3689⟩,⟨Z653,Z1860,(R u125 Z2744 125),Z3866⟩,⟨(R u82 Z1012 82),Z2029,(R Z3016 u126 126),(R Z3961 u79 79)⟩,⟨Z1215,(R u107 Z2252 107),Z3395,Z4091⟩⟩,⟨⟨(R (R Z347 u67 67) u79 79),(R u34 (R u1 Z1666 1) 34),Z2596,Z3758⟩,⟨Z722,Z1900,(R Z2805 u126 126),(R Z3895 u76 76)⟩,⟨Z1072,Z2056,(R (R (R Z3120 u92 92) u123 123) u128 128),Z3981⟩,⟨(R Z1259 u27 27),(R u125 Z2310 125),Z3488,Z4112⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),Z4148,(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73)⟩,(R Z1337 u92 92),Z2368,Z3563⟩,⟨Z459,Z1765,Z2655,Z3803⟩,⟨(R u82 Z902 82),Z1958,Z2921,(R Z3922 u76 76)⟩,⟨Z1141,(R u34 Z2125 34),(R u63 Z3236 63),Z4021⟩⟩,⟨⟨(R u65 Z232 65),(R u125 Z1480 125),(R Z2458 u16 16),Z3641⟩,⟨Z621,(R u34 Z1813 34),Z2699,Z3837⟩,⟨(R Z966 u67 67),(R (R Z2010 u111 111) u119 119),(R u62 Z2966 62),Z3943⟩,⟨Z1185,(R u107 (R u75 Z2211 75) 107),Z3325,Z4058⟩⟩,⟨⟨Z308,(R u96 Z1528 96),Z2538,Z3703⟩,⟨(R (R Z666 u73 73) u79 79),Z1872,Z2756,Z3875⟩,⟨Z1037,Z2039,(R u63 Z3029 63),(R Z3967 u79 79)⟩,⟨(R u96 Z1222 96),Z2261,Z3432,Z4096⟩⟩,⟨⟨Z356,(R u98 (R u65 Z1692 65) 98),(R Z2615 u55 55),Z3762⟩,⟨(R Z748 u16 16),(R u34 Z1910 34),(R Z2881 u55 55),Z3900⟩,⟨(R u18 Z1082 18),Z2061,(R u127 (R u125 Z3163 125) 127),Z3992⟩,⟨(R Z1286 u73 73),(R Z2324 u111 111),Z3495,Z4128⟩⟩⟩,⟨⟨⟨⟨Z158,Z4154,Z158,Z158⟩,Z1414,(R Z2379 u126 126),Z3594⟩,⟨(R Z484 u2 2),Z1778,Z2670,Z3814⟩,⟨(R u82 Z909 82),Z1971,(R Z2934 u61 61),(R Z3928 u76 76)⟩,⟨(R Z1154 u55 55),(R u34 Z2134 34),(R u63 (R (R Z3247 u55 55) u61 61) 63),Z4026⟩⟩,⟨⟨(R u65 Z239 65),(R u125 Z1492 125),Z2472,Z3661⟩,⟨Z626,(R u98 Z1836 98),Z2719,Z3849⟩,⟨(R u18 Z974 18),Z2016,(R u62 Z2978 62),Z3951⟩,⟨Z1192,Z2236,Z3333,Z4062⟩⟩,⟨⟨Z315,(R u96 Z1540 96),(R u34 (R u18 Z2557 18) 34),Z3733⟩,⟨Z680,Z1880,(R u62 Z2767 62),Z3879⟩,⟨Z1046,Z2043,Z3080,(R Z3972 u79 79)⟩,⟨(R u96 Z1226 96),Z2294,Z3456,Z4104⟩⟩,⟨⟨(R Z374 u16 16),(R u34 (R Z1729 u2 2) 34),Z2624,Z3769⟩,⟨(R u96 (R u80 Z819 80) 96),(R u34 Z1922 34),Z2898,Z3908⟩,⟨(R u82 Z1103 82),Z2070,(R (R u125 Z3175 125) u126 126),Z4000⟩,⟨(R u18 Z1296 18),(R u62 Z2335 62),Z3525,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),Z4159,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1458,(R u63 Z2392 63),Z3602⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1799,Z2679,Z3827⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z1983 u55 55),(R u125 Z2944 125),(R Z3933 u76 76)⟩,⟨Z1161,(R u98 Z2157 98),(R u63 Z3269 63),Z4030⟩⟩,⟨⟨Z261,(R u62 Z1507 62),(R (R Z2482 u111 111) u128 128),Z3683⟩,⟨Z634,(R u98 Z1841 98),(R (R Z2726 u55 55) u61 61),Z3860⟩,⟨(R u82 Z997 82),Z2021,Z3001,Z3956⟩,⟨(R u96 Z1210 96),Z2242,Z3341,Z4085⟩⟩,⟨⟨Z329,(R u63 Z1573 63),(R u98 (R u82 Z2583 82) 98),Z3739⟩,⟨(R u80 Z700 80),Z1888,Z2783,Z3883⟩,⟨Z1059,Z2047,Z3096,(R Z3976 u79 79)⟩,⟨Z1241,(R Z2302 u61 61),Z3463,Z4108⟩⟩,⟨⟨(R u80 Z388 80),(R u98 Z1735 98),(R (R Z2642 u119 119) u123 123),Z3786⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1937 98),(R (R Z2907 u119 119) u128 128),Z3913⟩,⟨(R u82 Z1114 82),(R Z2088 u43 43),(R u62 Z3197 62),Z4008⟩,⟨(R u18 Z1306 18),(R u62 Z2345 62),Z3540,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4144,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1323 82),Z2359,Z3559⟩,⟨(R u1 Z423 1),(R u98 (R Z1745 u66 66) 98),Z2652,Z3799⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1949 98),Z2915,(R (R Z3919 u76 76) u79 79)⟩,⟨Z1129,Z2117,(R u62 (R Z3202 u61 61) 62),Z4014⟩⟩,⟨⟨(R u65 Z221 65),(R Z1471 u61 61),Z2435,Z3635⟩,⟨(R (R Z590 u11 11) u16 16),(R u34 Z1810 34),Z2691,Z3832⟩,⟨(R u91 Z948 91),(R Z2006 u111 111),(R u125 Z2957 125),(R Z3938 u76 76)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u107 Z2198 107),Z3319,Z4053⟩⟩,⟨⟨Z303,(R u62 Z1520 62),Z2513,Z3690⟩,⟨Z654,Z1866,(R Z2749 u119 119),Z3868⟩,⟨Z1023,Z2030,(R Z3017 u126 126),(R Z3962 u79 79)⟩,⟨(R u96 Z1216 96),(R u107 Z2254 107),Z3397,Z4092⟩⟩,⟨⟨(R (R Z348 u67 67) u79 79),(R u34 (R u1 Z1668 1) 34),Z2597,Z3759⟩,⟨(R (R Z745 u11 11) u16 16),Z1903,Z2859,Z3896⟩,⟨Z1074,Z2057,(R (R (R Z3122 u92 92) u123 123) u128 128),Z3982⟩,⟨(R u91 Z1262 91),(R u125 Z2312 125),Z3489,Z4124⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4149,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 (R u75 Z1381 75) 91),Z2370,Z3570⟩,⟨Z460,(R Z1768 u43 43),Z2656,Z3805⟩,⟨(R u82 Z903 82),Z1959,Z2922,(R Z3924 u76 76)⟩,⟨(R Z1151 u55 55),(R u34 Z2126 34),(R u63 Z3242 63),Z4022⟩⟩,⟨⟨(R u65 Z233 65),(R u125 Z1482 125),(R Z2459 u16 16),Z3644⟩,⟨Z622,Z1824,Z2700,Z3839⟩,⟨Z970,Z2011,(R u62 Z2971 62),Z3945⟩,⟨Z1186,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3327,Z4059⟩⟩,⟨⟨Z309,(R u96 Z1529 96),Z2539,Z3704⟩,⟨(R (R Z667 u73 73) u79 79),Z1874,Z2757,Z3876⟩,⟨Z1038,Z2040,Z3071,(R Z3968 u79 79)⟩,⟨(R u96 Z1223 96),Z2266,Z3434,Z4098⟩⟩,⟨⟨Z363,(R u98 (R u65 Z1694 65) 98),(R Z2616 u55 55),Z3763⟩,⟨(R (R Z749 u11 11) u16 16),(R u34 Z1916 34),(R Z2883 u55 55),Z3902⟩,⟨(R u18 Z1083 18),Z2062,(R u127 (R u125 Z3164 125) 127),Z3994⟩,⟨Z1288,Z2329,Z3496,Z4129⟩⟩⟩,⟨⟨⟨⟨Z159,Z4155,Z159,Z159⟩,Z1447,(R Z2380 u126 126),Z3595⟩,⟨Z504,(R u107 Z1780 107),Z2671,Z3816⟩,⟨(R u82 Z910 82),(R Z1979 u55 55),(R Z2935 u61 61),(R Z3930 u76 76)⟩,⟨(R Z1155 u55 55),(R u98 Z2148 98),(R u63 (R u62 Z3265 62) 63),Z4027⟩⟩,⟨⟨Z244,(R Z1494 u95 95),(R u80 Z2474 80),Z3665⟩,⟨Z628,(R u98 Z1837 98),(R (R Z2721 u55 55) u61 61),Z3854⟩,⟨(R u18 Z981 18),Z2018,Z2989,Z3952⟩,⟨Z1198,Z2239,Z3335,Z4063⟩⟩,⟨⟨Z317,(R Z1551 u126 126),(R u34 (R u18 Z2560 18) 34),Z3735⟩,⟨(R Z693 u16 16),Z1881,(R u62 Z2768 62),Z3880⟩,⟨Z1052,Z2044,Z3092,(R Z3973 u79 79)⟩,⟨(R u96 Z1228 96),(R Z2297 u61 61),Z3458,Z4105⟩⟩,⟨⟨(R Z377 u16 16),(R u98 Z1730 98),Z2630,Z3773⟩,⟨(R u96 (R u80 Z823 80) 96),(R u34 Z1924 34),Z2901,Z3909⟩,⟨(R u82 Z1107 82),Z2074,(R u62 Z3192 62),Z4003⟩,⟨(R u18 Z1297 18),(R u62 Z2339 62),Z3536,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z207 1),Z4160,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1461,(R u63 Z2396 63),Z3613⟩,⟨Z581,(R u34 Z1800 34),Z2680,Z3828⟩,⟨Z917,(R Z1984 u55 55),(R u125 Z2945 125),(R Z3934 u76 76)⟩,⟨Z1167,(R u98 Z2158 98),(R u63 Z3270 63),Z4031⟩⟩,⟨⟨Z262,Z1508,Z2488,Z3684⟩,⟨Z637,Z1852,(R u125 Z2731 125),Z3861⟩,⟨(R u82 Z999 82),Z2025,Z3007,Z3957⟩,⟨Z1212,Z2243,Z3343,Z4086⟩⟩,⟨⟨Z330,(R u96 (R u80 Z1646 80) 96),(R u98 (R u82 Z2586 82) 98),Z3741⟩,⟨(R u80 Z710 80),Z1892,Z2795,Z3884⟩,⟨Z1063,Z2051,Z3111,(R Z3977 u79 79)⟩,⟨Z1242,Z2307,Z3464,Z4109⟩⟩,⟨⟨(R u80 Z399 80),(R u98 Z1736 98),(R Z2644 u123 123),Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1942 98),(R (R Z2909 u119 119) u128 128),Z3914⟩,⟨(R u82 Z1115 82),(R u107 Z2091 107),(R u62 (R Z3198 u61 61) 62),Z4009⟩,⟨(R u18 Z1308 18),(R u62 Z2348 62),Z3542,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4145,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1332 82),Z2362,Z3560⟩,⟨(R u1 Z424 1),Z1746,Z2653,Z3800⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1950 98),Z2916,(R Z3920 u76 76)⟩,⟨Z1132,(R u34 Z2119 34),(R u63 Z3233 63),Z4018⟩⟩,⟨⟨(R u65 Z226 65),(R Z1473 u61 61),Z2446,Z3637⟩,⟨Z618,(R u34 Z1811 34),Z2696,Z3833⟩,⟨(R u91 Z952 91),(R (R Z2008 u111 111) u119 119),(R Z2962 u123 123),(R Z3940 u79 79)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u107 (R u75 Z2200 75) 107),Z3321,Z4055⟩⟩,⟨⟨Z305,(R Z1521 u32 32),Z2525,Z3697⟩,⟨Z664,Z1867,Z2753,Z3873⟩,⟨Z1025,Z2031,(R u63 Z3019 63),(R Z3963 u79 79)⟩,⟨(R u96 Z1217 96),(R u107 Z2255 107),Z3399,Z4094⟩⟩,⟨⟨(R (R Z351 u67 67) u79 79),(R u34 (R u1 Z1669 1) 34),Z2602,Z3760⟩,⟨(R (R Z746 u11 11) u16 16),Z1905,Z2871,(R Z3897 u79 79)⟩,⟨Z1076,Z2059,(R u127 (R u125 Z3161 125) 127),Z3985⟩,⟨(R u91 Z1265 91),(R u125 Z2319 125),Z3491,Z4126⟩⟩⟩,⟨⟨⟨⟨(R Z113 u11 11),Z4150,(R Z113 u11 11),(R Z113 u11 11)⟩,(R (R (R (R u91 Z1389 91) u92 92) u95 95) u123 123),(R Z2376 u126 126),Z3589⟩,⟨Z471,(R Z1770 u43 43),Z2664,Z3806⟩,⟨(R u82 Z906 82),Z1965,Z2928,(R Z3926 u76 76)⟩,⟨(R Z1152 u55 55),(R u34 Z2131 34),(R u63 Z3243 63),Z4024⟩⟩,⟨⟨(R u65 Z237 65),(R u125 Z1483 125),(R Z2460 u16 16),Z3651⟩,⟨Z624,(R u98 Z1826 98),Z2706,Z3841⟩,⟨(R u18 Z971 18),Z2013,(R u62 Z2972 62),Z3948⟩,⟨Z1188,Z2223,Z3328,Z4060⟩⟩,⟨⟨Z310,Z1532,Z2541,Z3706⟩,⟨Z671,Z1875,(R u62 Z2761 62),Z3877⟩,⟨Z1043,Z2041,Z3073,(R Z3969 u79 79)⟩,⟨Z1224,(R Z2275 u76 76),Z3439,Z4099⟩⟩,⟨⟨Z366,(R u98 (R u65 Z1695 65) 98),(R Z2619 u55 55),Z3764⟩,⟨(R u96 (R u80 Z817 80) 96),(R u34 Z1917 34),(R Z2884 u55 55),Z3905⟩,⟨(R u18 Z1087 18),Z2063,(R u127 (R u125 Z3165 125) 127),Z3998⟩,⟨(R u18 Z1290 18),(R u62 Z2332 62),Z3500,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z4156,(R (R (R Z191 u66 66) u67 67) u76 76),(R (R (R Z191 u66 66) u67 67) u76 76)⟩,Z1448,(R u63 Z2385 63),Z3596⟩,⟨(R (R (R Z506 u66 66) u73 73) u76 76),(R u107 Z1789 107),Z2673,Z3823⟩,⟨(R u82 Z912 82),Z1980,(R Z2938 u61 61),(R Z3931 u76 76)⟩,⟨Z1156,(R u98 Z2151 98),(R u63 (R u62 Z3266 62) 63),Z4028⟩⟩,⟨⟨Z247,Z1500,(R u80 Z2476 80),Z3680⟩,⟨Z630,(R u98 Z1839 98),(R (R Z2722 u55 55) u61 61),Z3858⟩,⟨(R u18 Z983 18),Z2019,Z2994,Z3954⟩,⟨Z1201,Z2240,Z3337,Z4080⟩⟩,⟨⟨Z319,(R u63 Z1568 63),(R u34 (R u18 Z2561 18) 34),Z3737⟩,⟨(R Z694 u16 16),Z1882,Z2776,Z3881⟩,⟨Z1053,Z2045,Z3093,(R Z3974 u79 79)⟩,⟨Z1231,(R Z2299 u61 61),Z3460,Z4106⟩⟩,⟨⟨(R Z378 u16 16),(R u98 Z1731 98),Z2636,Z3774⟩,⟨(R u80 (R (R Z825 u76 76) u79 79) 80),(R u98 Z1932 98),Z2904,Z3911⟩,⟨(R u82 Z1109 82),Z2083,(R u62 Z3194 62),Z4005⟩,⟨(R u18 Z1299 18),(R u62 Z2341 62),Z3538,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z211 1),Z4162,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1464,(R u63 Z2398 63),Z3620⟩,⟨Z585,(R u34 Z1801 34),Z2681,Z3829⟩,⟨Z924,Z1985,Z2948,(R Z3935 u76 76)⟩,⟨(R Z1176 u95 95),(R u98 Z2160 98),(R u63 Z3272 63),Z4032⟩⟩,⟨⟨Z277,(R u62 Z1509 62),Z2499,Z3686⟩,⟨Z638,Z1854,(R u125 Z2735 125),Z3863⟩,⟨(R u82 Z1000 82),Z2027,(R Z3012 u126 126),Z3958⟩,⟨(R u96 Z1213 96),(R Z2244 u43 43),Z3363,Z4089⟩⟩,⟨⟨Z336,(R (R u96 (R (R Z1654 u92 92) u95 95) 96) u128 128),(R u98 (R u82 Z2587 82) 98),Z3752⟩,⟨(R u80 Z711 80),Z1893,(R Z2801 u126 126),Z3885⟩,⟨Z1065,Z2053,(R (R Z3118 u123 123) u128 128),(R Z3978 u79 79)⟩,⟨Z1254,(R u125 Z2308 125),Z3465,Z4110⟩⟩,⟨⟨Z402,(R u98 Z1737 98),(R (R Z2645 u119 119) u123 123),Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1943 98),(R (R Z2910 u119 119) u128 128),Z3915⟩,⟨(R u82 Z1119 82),(R u107 Z2093 107),(R u62 (R Z3199 u61 61) 62),Z4010⟩,⟨Z1311,(R u62 Z2349 62),Z3543,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4146,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1334 82),Z2364,Z3561⟩,⟨(R u1 Z426 1),Z1752,Z2654,Z3801⟩,⟨(R u18 (R Z900 u2 2) 18),Z1955,Z2920,(R Z3921 u76 76)⟩,⟨Z1140,(R u34 Z2122 34),(R u63 Z3235 63),Z4020⟩⟩,⟨⟨(R u65 Z231 65),Z1478,Z2456,Z3639⟩,⟨Z620,(R u34 Z1812 34),Z2697,Z3835⟩,⟨(R u91 Z961 91),(R (R Z2009 u111 111) u119 119),Z2965,Z3942⟩,⟨Z1182,(R u107 (R u75 Z2205 75) 107),Z3323,Z4056⟩⟩,⟨⟨Z307,(R u96 Z1527 96),Z2537,Z3701⟩,⟨(R (R Z665 u73 73) u79 79),Z1868,(R u62 Z2755 62),Z3874⟩,⟨Z1032,Z2032,(R u63 Z3023 63),(R Z3965 u79 79)⟩,⟨Z1218,(R u107 Z2257 107),Z3417,Z4095⟩⟩,⟨⟨Z353,(R u98 (R u65 Z1689 65) 98),Z2614,Z3761⟩,⟨(R (R Z747 u11 11) u16 16),(R u34 Z1906 34),(R Z2880 u55 55),Z3899⟩,⟨(R u18 Z1077 18),Z2060,(R u127 (R u125 Z3162 125) 127),Z3986⟩,⟨(R u91 Z1274 91),(R u125 Z2321 125),Z3493,Z4127⟩⟩⟩,⟨⟨⟨⟨Z146,Z4153,Z146,Z146⟩,Z1410,(R Z2378 u126 126),Z3591⟩,⟨Z472,(R u107 Z1777 107),Z2665,Z3809⟩,⟨(R u82 Z907 82),Z1969,(R Z2933 u61 61),(R Z3927 u76 76)⟩,⟨(R Z1153 u55 55),(R u34 Z2132 34),(R u63 Z3246 63),Z4025⟩⟩,⟨⟨(R u65 Z238 65),(R u125 Z1491 125),(R Z2461 u16 16),Z3654⟩,⟨Z625,(R u98 Z1828 98),Z2710,Z3848⟩,⟨(R u18 Z972 18),Z2015,(R u62 Z2977 62),Z3949⟩,⟨Z1189,Z2235,Z3331,Z4061⟩⟩,⟨⟨Z314,(R u96 Z1538 96),(R u34 (R u18 Z2551 18) 34),Z3729⟩,⟨Z679,Z1877,(R u62 Z2762 62),Z3878⟩,⟨Z1044,Z2042,Z3079,(R Z3971 u79 79)⟩,⟨(R u96 Z1225 96),Z2276,Z3452,Z4100⟩⟩,⟨⟨Z369,(R u34 Z1720 34),(R Z2620 u55 55),Z3765⟩,⟨(R u80 Z818 80),(R u34 Z1918 34),Z2897,Z3906⟩,⟨(R u18 Z1094 18),Z2064,(R u127 (R u125 Z3166 125) 127),Z3999⟩,⟨(R u18 Z1293 18),Z2333,Z3521,Z4131⟩⟩⟩,⟨⟨⟨⟨Z194,Z4158,Z194,Z194⟩,Z1455,(R u63 Z2390 63),Z3601⟩,⟨(R (R (R Z507 u66 66) u73 73) u76 76),(R Z1795 u67 67),Z2678,Z3826⟩,⟨(R u82 Z914 82),(R Z1982 u55 55),(R u125 Z2943 125),(R Z3932 u76 76)⟩,⟨Z1158,(R u98 Z2154 98),(R u63 (R u62 Z3267 62) 63),Z4029⟩⟩,⟨⟨Z249,Z1506,(R u80 Z2479 80),Z3682⟩,⟨Z632,(R u98 Z1840 98),(R (R Z2724 u55 55) u61 61),Z3859⟩,⟨(R u18 Z985 18),Z2020,Z2995,Z3955⟩,⟨(R Z1203 u32 32),Z2241,Z3339,Z4084⟩⟩,⟨⟨Z320,(R u63 Z1569 63),(R u98 (R u82 Z2577 82) 98),Z3738⟩,⟨(R Z695 u16 16),Z1887,Z2782,Z3882⟩,⟨Z1057,Z2046,Z3094,(R Z3975 u79 79)⟩,⟨Z1235,(R Z2300 u61 61),Z3462,Z4107⟩⟩,⟨⟨(R u80 Z387 80),(R u98 Z1732 98),(R (R Z2641 u119 119) u123 123),Z3784⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1936 98),(R (R Z2906 u119 119) u128 128),Z3912⟩,⟨(R u82 Z1113 82),(R Z2086 u43 43),(R u62 Z3195 62),Z4006⟩,⟨(R u18 Z1303 18),(R u62 Z2343 62),Z3539,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z213 1),Z4163,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1469 u61 61),(R u63 Z2402 63),Z3632⟩,⟨(R (R Z587 u11 11) u16 16),(R u34 Z1802 34),Z2682,Z3830⟩,⟨Z936,Z1991,(R u125 Z2955 125),(R Z3936 u76 76)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3317,Z4051⟩⟩,⟨⟨Z281,(R u62 Z1510 62),Z2511,Z3688⟩,⟨Z652,Z1855,(R u125 Z2743 125),Z3864⟩,⟨(R u82 Z1009 82),Z2028,(R Z3013 u126 126),Z3959⟩,⟨Z1214,(R u107 Z2250 107),Z3392,Z4090⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1663 1) 34),Z2594,Z3756⟩,⟨(R u80 Z713 80),Z1894,(R Z2804 u126 126),Z3886⟩,⟨Z1071,Z2054,(R (R (R Z3119 u92 92) u123 123) u128 128),(R Z3979 u79 79)⟩,⟨(R Z1256 u27 27),Z2309,Z3467,Z4111⟩⟩,⟨⟨(R u1 Z414 1),(R u98 Z1739 98),(R (R Z2646 u119 119) u123 123),Z3792⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1944 98),Z2912,Z3916⟩,⟨(R u82 Z1120 82),(R u107 Z2102 107),(R u62 (R Z3200 u61 61) 62),Z4012⟩,⟨(R u82 Z1319 82),Z2356,Z3547,Z4141⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
