import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 8120639543) (lf 66528306159701) (lf 141838208024582)) (node (lf 10403094675) (lf 1035945575462789254) (lf 3293443) (lf 10403094675)) (node (lf 15100797073) (lf 423386749323591750) (lf 102266258800686) (lf 15100797073)) (node (lf 96218744414351) (lf 15504007367) (lf 96218744414351) (lf 96218744414351))) (node (node (lf 1812062219) (lf 103916399648939) (lf 1892535) (lf 1812062219)) (node (lf 30238650343447) (lf 14832738507) (lf 3252619) (lf 30238650343447)) (node (lf 96218610196615) (lf 123709622509721) (lf 136351656640566) (lf 96218610196615)) (node (lf 132503030849705) (lf 15906463915) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 25840603750407) (lf 103916399599773) (lf 8255332411) (lf 25840603750407)) (node (lf 7896026202252887867526) (lf 62128917192783) (lf 86871619387416) (lf 7896026202252887867526)) (node (lf 15637881001) (lf 139103322218701) (lf 133054732320846) (lf 15637881001)) (node (lf 133603213615283) (lf 1135039063399170220) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 113811198697607) (lf 70372905418800) (lf 1007727) (lf 113811198697607)) (node (lf 121506572230805) (lf 132506252353681) (lf 123155772080156) (lf 121506572230805)) (node (lf 12684992683) (lf 576514084926357584) (lf 131956428636256) (lf 12684992683)) (node (lf 279253966913945638) (lf 132506990739664) (lf 279253966913945638) (lf 279253966913945638)))) (node (node (node (lf 9799024774) (lf 8120639513) (lf 139104933028053) (lf 9799024774)) (node (lf 12013756563) (lf 14564270279) (lf 3309861) (lf 12013756563)) (node (lf 15100747921) (lf 1777753) (lf 123156980039726) (lf 15100747921)) (node (lf 96218677297294) (lf 1044962122311188646) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 11476787339) (lf 103366643826858) (lf 576527280542384216) (lf 11476787339)) (node (lf 87421443301523) (lf 15906611405) (lf 95667175669776) (lf 87421443301523)) (node (lf 127005875364007) (lf 136903762026649) (lf 1523770) (lf 127005875364007)) (node (lf 797232803100295312) (lf 129757540335786) (lf 797232803100295312) (lf 797232803100295312))) (node (node (lf 113809185431691) (lf 1135011022429913260) (lf 4722929499901061201980) (lf 113809185431691)) (node (lf 1269787) (lf 132505178595533) (lf 117657945423896) (lf 1269787)) (node (lf 102816082665643) (lf 139103053652125) (lf 123159664394326) (lf 102816082665643)) (node (lf 1089971177462849682) (lf 7449927759) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 7600842263877932630150) (lf 1745097) (lf 909375) (lf 7600842263877932630150)) (node (lf 423372451913875478) (lf 133055269994707) (lf 138548935098396) (lf 423372451913875478)) (node (lf 15906349229) (lf 123709823844560) (lf 133056342933606) (lf 15906349229)) (node (lf 101717107957927) (lf 1990771) (lf 101717107957927) (lf 101717107957927)))) (node (node (node (lf 11208351879) (lf 136901614280857) (lf 2040051) (lf 11208351879)) (node (lf 86321931657363) (lf 15638143177) (lf 3260741) (lf 86321931657363)) (node (lf 160532187676712) (lf 53332287348761) (lf 138550143057966) (lf 160532187676712)) (node (lf 3288719377) (lf 132506789404873) (lf 3288719377) (lf 3288719377))) (node (node (lf 13624500363) (lf 1548349) (lf 16712114409) (lf 13624500363)) (node (lf 118208171548823) (lf 114912858300559) (lf 1179664) (lf 118208171548823)) (node (lf 1035927981531652230) (lf 9150593986187843240136) (lf 133053390143546) (lf 1035927981531652230)) (node (lf 1080961228892078224) (lf 1639371844329504812) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 96217938927759) (lf 516143) (lf 139104597410012) (lf 96217938927759)) (node (lf 102814874558611) (lf 114912858284177) (lf 133051108442136) (lf 102814874558611)) (node (lf 12550791339) (lf 6510338127) (lf 138552827412566) (lf 12550791339)) (node (lf 12685058227) (lf 62129856716849) (lf 12685058227) (lf 12685058227))) (node (node (lf 1187857) (lf 56630687948871) (lf 8658067569) (lf 1187857)) (node (lf 10671579279) (lf 16443416787) (lf 117658348077086) (lf 10671579279)) (node (lf 61026184060967) (lf 1892455) (lf 136355683172466) (lf 61026184060967)) (node (lf 12282388647) (lf 67627683438643) (lf 12282388647) (lf 12282388647)))) (node (node (node (lf 13356032135) (lf 67624059232283) (lf 1990887) (lf 13356032135)) (node (lf 117108525703317) (lf 113263389532298) (lf 3318163) (lf 117108525703317)) (node (lf 12081004712) (lf 123709622509781) (lf 1490998) (lf 12081004712)) (node (lf 7583703057) (lf 132506789159081) (lf 7583703057) (lf 7583703057))) (node (node (lf 25840603766799) (lf 4094009373) (lf 136905641238745) (lf 25840603766799)) (node (lf 100615985488007) (lf 114363102478478) (lf 133050571571216) (lf 100615985488007)) (node (lf 15637749927) (lf 68725987057741) (lf 1687630) (lf 15637749927)) (node (lf 11289920815357093109778) (lf 16980484301) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 113810124955787) (lf 4228309023) (lf 1056891) (lf 113810124955787)) (node (lf 711654513434574986) (lf 132506252353741) (lf 102265050841116) (lf 711654513434574986)) (node (lf 1417261) (lf 6375989279) (lf 1982578) (lf 1417261)) (node (lf 16443187381) (lf 132507057856721) (lf 16443187381) (lf 16443187381))) (node (node (lf 114910844559501) (lf 118211393151111) (lf 1056889) (lf 114910844559501)) (node (lf 10671595665) (lf 14832803989) (lf 131951999451166) (lf 10671595665)) (node (lf 4058562945784431853582) (lf 495452590436827174) (lf 4058562945784431853582) (lf 4058562945784431853582)) (node (lf 1515577) (lf 16443662515) (lf 1515577) (lf 1515577))))) (node (node (node (node (lf 1138823) (lf 66524279136281) (lf 66528306159669) (lf 1138823)) (node (lf 12013707411) (lf 1646665) (lf 3350935) (lf 12013707411)) (node (lf 10537345169) (lf 423386749323493398) (lf 113261375242286) (lf 10537345169)) (node (lf 96768768688294) (lf 15504007335) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 2885804043) (lf 103916399583387) (lf 1761463) (lf 2885804043)) (node (lf 47830836387863) (lf 15906480331) (lf 3187075) (lf 47830836387863)) (node (lf 127005338443943) (lf 119311441666201) (lf 138550679928886) (lf 127005338443943)) (node (lf 132503030849681) (lf 15235375275) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 43433863667727) (lf 139100906021037) (lf 68727731888189) (lf 43433863667727)) (node (lf 1253401) (lf 53331750412305) (lf 95667712540696) (lf 1253401)) (node (lf 8560118009301034123400) (lf 123709890863261) (lf 136353267253326) (lf 8560118009301034123400)) (node (lf 102816619585683) (lf 7584211047) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 113811198828687) (lf 70372905386032) (lf 1007711) (lf 113811198828687)) (node (lf 14832607389) (lf 8265082710607389065360) (lf 126454307012636) (lf 14832607389)) (node (lf 15906218155) (lf 576514084926324816) (lf 136354475212896) (lf 15906218155)) (node (lf 279253966913945622) (lf 132506990739632) (lf 279253966913945622) (lf 279253966913945622)))) (node (node (node (lf 11208302727) (lf 101717107974297) (lf 139104933028021) (lf 11208302727)) (node (lf 14161240211) (lf 15638012103) (lf 3326245) (lf 14161240211)) (node (lf 86871888822416) (lf 53332287348821) (lf 126455514972206) (lf 86871888822416)) (node (lf 1450033) (lf 1908841) (lf 1450033) (lf 1450033))) (node (node (lf 13624270987) (lf 103366643826842) (lf 576527280542384184) (lf 13624270987)) (node (lf 100615582834835) (lf 1695823) (lf 100065222246416) (lf 100615582834835)) (node (lf 127005338427527) (lf 136904298930377) (lf 123157785346106) (lf 127005338427527)) (node (lf 1080961229026328744) (lf 15839346858) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 87420906365063) (lf 1135011022027194524) (lf 4722929499900524331068) (lf 87420906365063)) (node (lf 32437673631771) (lf 114912858316945) (lf 1245208) (lf 32437673631771)) (node (lf 11745468587) (lf 1008927826794610844) (lf 126458199326806) (lf 11745468587)) (node (lf 1089973376486105234) (lf 7449927727) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 7600842271574581174410) (lf 1745101) (lf 778303) (lf 7600842271574581174410)) (node (lf 423372451913875470) (lf 133055135768722) (lf 95668115193886) (lf 423372451913875470)) (node (lf 8707709976289488486540) (lf 1859683) (lf 136354877866086) (lf 8707709976289488486540)) (node (lf 12416639155) (lf 67627817787475) (lf 12416639155) (lf 12416639155)))) (node (node (node (lf 13355835527) (lf 136901614182553) (lf 2040039) (lf 13355835527)) (node (lf 99516071190675) (lf 15638012041) (lf 3342661) (lf 99516071190675)) (node (lf 1417385) (lf 66526426882073) (lf 102266795671606) (lf 1417385)) (node (lf 7583703087) (lf 132506789404841) (lf 7583703087) (lf 7583703087))) (node (node (lf 7453250302387237781643) (lf 4094124061) (lf 16712114393) (lf 7453250302387237781643)) (node (lf 100615582834823) (lf 114912858267791) (lf 123154966773776) (lf 100615582834823)) (node (lf 11879653543) (lf 9150562459341049888920) (lf 136351925076026) (lf 11879653543)) (node (lf 1466419) (lf 16980517101) (lf 1466419) (lf 1466419))) (node (node (lf 113810124972175) (lf 516127) (lf 139104597409980) (lf 113810124972175)) (node (lf 102814874558603) (lf 132506252353743) (lf 136349643374616) (lf 102814874558603)) (node (lf 11745452171) (lf 6510338079) (lf 1835104) (lf 11745452171)) (node (lf 12148170901) (lf 4722875450107926216784) (lf 12148170901) (lf 12148170901))) (node (node (lf 9731956873) (lf 118211393167559) (lf 1056893) (lf 9731956873)) (node (lf 10671546511) (lf 14832836821) (lf 1294366) (lf 10671546511)) (node (lf 61026184060943) (lf 61029808136231) (lf 138554706460786) (lf 61026184060943)) (node (lf 12282388631) (lf 549502933931933746) (lf 12282388631) (lf 12282388631)))) (node (node (node (lf 92919001391241) (lf 4501284810151336230954) (lf 1990871) (lf 92919001391241)) (node (lf 117110136316053) (lf 7315529805) (lf 3162467) (lf 117110136316053)) (node (lf 1368103) (lf 119311441764505) (lf 123157516910646) (lf 1368103)) (node (lf 97318524526737) (lf 1080992019110232232) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 43432789811215) (lf 8389107741) (lf 1121530463204868280) (lf 43432789811215)) (node (lf 118208171532423) (lf 114363102445710) (lf 136349106503696) (lf 118208171532423)) (node (lf 12416589993) (lf 68725987057693) (lf 123159127523406) (lf 12416589993)) (node (lf 102816619602099) (lf 16980484269) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113811198697611) (lf 4228243487) (lf 1056879) (lf 113811198697611)) (node (lf 837755303000948874) (lf 132505178579089) (lf 113260167282716) (lf 837755303000948874)) (node (lf 7315234859) (lf 1843297) (lf 2031736) (lf 7315234859)) (node (lf 12685058197) (lf 132507057856689) (lf 12685058197) (lf 12685058197))) (node (node (lf 11879456905) (lf 127007486173319) (lf 8657969249) (lf 11879456905)) (node (lf 15100797085) (lf 16443416725) (lf 133051511095326) (lf 15100797085)) (node (lf 4058562945784431820814) (lf 15638257891) (lf 4058562945784431820814) (lf 4058562945784431820814)) (node (lf 3825655861) (lf 16309313715) (lf 3825655861) (lf 3825655861))))) (node (node (node (node (lf 1204359) (lf 8120639541) (lf 139104664576213) (lf 1204359)) (node (lf 10403111059) (lf 5436416071) (lf 3178789) (lf 10403111059)) (node (lf 15100780697) (lf 14430036119) (lf 117659421818926) (lf 15100780697)) (node (lf 96768768688270) (lf 127008828350631) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 13624254603) (lf 102816351084699) (lf 1117025763931635894) (lf 13624254603)) (node (lf 47832447000599) (lf 14832771277) (lf 85771570872336) (lf 47832447000599)) (node (lf 100616656707719) (lf 136904298930389) (lf 113262180548666) (lf 100616656707719)) (node (lf 132503030833297) (lf 15839543498) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 87420906365067) (lf 139100906021021) (lf 4722929499901061333084) (lf 87420906365067)) (node (lf 12416393367) (lf 62128917192721) (lf 100065759117336) (lf 12416393367)) (node (lf 1400875) (lf 139103322218653) (lf 138552290541646) (lf 1400875)) (node (lf 133603213631667) (lf 7584211023) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 6420178585566483398790) (lf 178126521466952) (lf 1007679) (lf 6420178585566483398790)) (node (lf 8117414155484147122316) (lf 8855446076609772716176) (lf 131951865233436) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 15101305041) (lf 138553498501216) (lf 12685025453)) (node (lf 279253966913847318) (lf 132506990543024) (lf 279253966913847318) (lf 279253966913847318)))) (node (node (node (lf 13355786375) (lf 101717107875993) (lf 1135043461982863540) (lf 13355786375)) (node (lf 14161436819) (lf 14564335817) (lf 3162411) (lf 14161436819)) (node (lf 123155906789520) (lf 53332287348809) (lf 131953073193006) (lf 123155906789520)) (node (lf 3288719405) (lf 66528037642343) (lf 3288719405) (lf 3288719405))) (node (node (lf 11476885643) (lf 103366643761306) (lf 576527280542253112) (lf 11476885643)) (node (lf 87421443301511) (lf 4058707078566841466894) (lf 102264245534736) (lf 87421443301511)) (node (lf 1035923583082487942) (lf 123709622395033) (lf 126456320278586) (lf 1035923583082487942)) (node (lf 1080961229026328720) (lf 15168258218) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 96216999387271) (lf 516155) (lf 139104664527069) (lf 96216999387271)) (node (lf 87421711769747) (lf 123709085573321) (lf 123155503644696) (lf 87421711769747)) (node (lf 12550774955) (lf 1135028616360984732) (lf 133055269191766) (lf 12550774955)) (node (lf 3825639475) (lf 7449731119) (lf 3825639475) (lf 3825639475))) (node (node (lf 7600842271574581174406) (lf 14228750536) (lf 576527829895462974) (lf 7600842271574581174406)) (node (lf 423372451913842702) (lf 14564368595) (lf 100066161770526) (lf 423372451913842702)) (node (lf 1433647) (lf 23757373539) (lf 138553901154406) (lf 1433647)) (node (lf 12416639143) (lf 67627817787443) (lf 12416639143) (lf 12416639143)))) (node (node (node (lf 11208417415) (lf 1116994424628740264) (lf 2040023) (lf 11208417415)) (node (lf 117108257235091) (lf 13893214411) (lf 3277145) (lf 117108257235091)) (node (lf 1482921) (lf 66526963769369) (lf 113261912113206) (lf 1482921)) (node (lf 7583703085) (lf 136905372803273) (lf 7583703085) (lf 7583703085))) (node (node (lf 918828891648401546) (lf 8389107771) (lf 16712016089) (lf 918828891648401546)) (node (lf 100615985488019) (lf 113813078204559) (lf 126453501706256) (lf 100615985488019)) (node (lf 12416524455) (lf 1810525) (lf 138550948364346) (lf 12416524455)) (node (lf 63225878470707) (lf 16175177933) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 113811198713999) (lf 4228341791) (lf 139104597278908) (lf 113811198713999)) (node (lf 102815008776339) (lf 123709085573265) (lf 138548666662936) (lf 102815008776339)) (node (lf 12550758539) (lf 6376054863) (lf 1884262) (lf 12550758539)) (node (lf 16443154611) (lf 4722875450107926216752) (lf 16443154611) (lf 16443154611))) (node (node (lf 11879456911) (lf 113812943986823) (lf 8658034801) (lf 11879456911)) (node (lf 87421510402190) (lf 16443449557) (lf 123155906297886) (lf 87421510402190)) (node (lf 61026049777679) (lf 495453140528414758) (lf 138555109113976) (lf 61026049777679)) (node (lf 12282290327) (lf 16443662563) (lf 12282290327) (lf 12282290327)))) (node (node (node (lf 110512261243017) (lf 4501284810151336230938) (lf 1990839) (lf 110512261243017)) (node (lf 954862087519248530) (lf 7315628109) (lf 3244397) (lf 954862087519248530)) (node (lf 56628540203047) (lf 123709622509769) (lf 126456051843126) (lf 56628540203047)) (node (lf 132503030849709) (lf 1117020816129196200) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 43433863553039) (lf 103916399665309) (lf 8389615731) (lf 43433863553039)) (node (lf 118209782210711) (lf 113813011087502) (lf 138548129792016) (lf 118209782210711)) (node (lf 11879653513) (lf 139103322218709) (lf 126457662455886) (lf 11879653513)) (node (lf 100617462112403) (lf 139104396091597) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 96217938911367) (lf 576494841190875184) (lf 1056863) (lf 96217938911367)) (node (lf 837756402512576650) (lf 132506252353737) (lf 117658213859356) (lf 837756402512576650)) (node (lf 7315267629) (lf 53332555800657) (lf 2064508) (lf 7315267629)) (node (lf 16443220149) (lf 132507057660081) (lf 16443220149) (lf 16443220149))) (node (node (lf 14027202705) (lf 1035945575865450695) (lf 1056881) (lf 14027202705)) (node (lf 10671562897) (lf 9003002018649834406036) (lf 136350046027806) (lf 10671562897)) (node (lf 97318524510375) (lf 15638257863) (lf 97318524510375) (lf 97318524510375)) (node (lf 3825655849) (lf 2007157) (lf 3825655849) (lf 3825655849))))) (node (node (node (node (lf 1204363) (lf 8120639529) (lf 139104664576181) (lf 1204363)) (node (lf 12013723795) (lf 14027399367) (lf 3227941) (lf 12013723795)) (node (lf 15100780689) (lf 972895731106496662) (lf 1425454) (lf 15100780689)) (node (lf 96768768655502) (lf 15503777959) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 10403045515) (lf 846779546229620890) (lf 2039929) (lf 10403045515)) (node (lf 47832447049751) (lf 15906513101) (lf 86871082516496) (lf 47832447049751)) (node (lf 100617059360903) (lf 123709622493337) (lf 117660227125306) (lf 100617059360903)) (node (lf 132503030800529) (lf 15839543466) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 96216999387275) (lf 851282596235411612) (lf 4722929499901061333052) (lf 96216999387275)) (node (lf 7969822186296669536392) (lf 123709085573325) (lf 102264782405656) (lf 7969822186296669536392)) (node (lf 1342104577746755594) (lf 139103053717661) (lf 1753174) (lf 1342104577746755594)) (node (lf 133603213598867) (lf 7584210991) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 7600770206283894702214) (lf 1679561) (lf 909407) (lf 7600770206283894702214)) (node (lf 1302559) (lf 118211795902611) (lf 136349911810076) (lf 1302559)) (node (lf 15906250925) (lf 15101272273) (lf 131956831289446) (lf 15906250925)) (node (lf 279253416822489110) (lf 132506722107568) (lf 279253416822489110) (lf 279253416822489110)))) (node (node (node (lf 10134610055) (lf 136901614297241) (lf 1117027414004367540) (lf 10134610055)) (node (lf 7748434236364146507923) (lf 15638077641) (lf 3309875) (lf 7748434236364146507923)) (node (lf 123155772539024) (lf 66526963769431) (lf 136351119769646) (lf 123155772539024)) (node (lf 3288719401) (lf 136905372803303) (lf 3288719401) (lf 3288719401))) (node (node (lf 13624369291) (lf 102816283967642) (lf 576527279736946744) (lf 13624369291)) (node (lf 100615985504407) (lf 114912858300615) (lf 117657408552976) (lf 100615985504407)) (node (lf 1035927981128999046) (lf 136903761928345) (lf 131953878499386) (lf 1035927981128999046)) (node (lf 1080961229026295952) (lf 1941613) (lf 1080961229026295952) (lf 1080961229026295952))) (node (node (lf 113809185431687) (lf 516151) (lf 139104127525053) (lf 113809185431687)) (node (lf 102815008792731) (lf 132505178595529) (lf 126454038577176) (lf 102815008792731)) (node (lf 102816082649227) (lf 6510338135) (lf 136353804124246) (lf 102816082649227)) (node (lf 12416622771) (lf 1974385) (lf 12416622771) (lf 12416622771))) (node (node (lf 7600842271574514024582) (lf 1630279) (lf 8658067577) (lf 7600842271574514024582)) (node (lf 10671579287) (lf 14832804051) (lf 102265185058846) (lf 10671579287)) (node (lf 61026184060971) (lf 16242229475) (lf 136355548954736) (lf 61026184060971)) (node (lf 100617327796375) (lf 64329148555315) (lf 100617327796375) (lf 100617327796375)))) (node (node (node (lf 13355901063) (lf 1531963) (lf 2039991) (lf 13355901063)) (node (lf 99516339658901) (lf 13893197963) (lf 3342681) (lf 99516339658901)) (node (lf 1482925) (lf 103971162662587912732344344) (lf 117659958689846) (lf 1482925)) (node (lf 7583703081) (lf 136905372803241) (lf 7583703081) (lf 7583703081))) (node (node (lf 1171471) (lf 68723570860061) (lf 16712016057) (lf 1171471)) (node (lf 118208171532435) (lf 114363102478534) (lf 131951059927056) (lf 118208171532435)) (node (lf 11342766217) (lf 68725987057749) (lf 117661569302606) (lf 11342766217)) (node (lf 63225610002451) (lf 16175177901) (lf 63225610002451) (lf 63225610002451))) (node (node (lf 96217938911371) (lf 4228309039) (lf 139104060407996) (lf 96217938911371)) (node (lf 102815008776331) (lf 132505178595473) (lf 95667980976156) (lf 102815008776331)) (node (lf 837765199746654346) (lf 6376054815) (lf 1966192) (lf 837765199746654346)) (node (lf 12685090997) (lf 4722875450107657584688) (lf 12685090997) (lf 12685090997))) (node (node (lf 14026940559) (lf 127008023109831) (lf 8658034785) (lf 14026940559)) (node (lf 10671595673) (lf 16443482325) (lf 126454441230366) (lf 10671595673)) (node (lf 4058562945784431853606) (lf 495453140528185382) (lf 4058562945784431853606) (lf 4058562945784431853606)) (node (lf 828762948696850582) (lf 16443662547) (lf 828762948696850582) (lf 828762948696850582)))) (node (node (node (lf 900812294115631238) (lf 4501284809600976371738) (lf 1892567) (lf 900812294115631238)) (node (lf 1237015) (lf 14027432139) (lf 3285391) (lf 1237015)) (node (lf 100617059377319) (lf 136904298930391) (lf 131953610063926) (lf 100617059377319)) (node (lf 97318524493969) (lf 15906660555) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 25840603750411) (lf 139100906021045) (lf 8389615675) (lf 25840603750411)) (node (lf 118209782145159) (lf 1712209) (lf 85772107743256) (lf 118209782145159)) (node (lf 15637815465) (lf 123709890928797) (lf 131955220676686) (lf 15637815465)) (node (lf 102816485367955) (lf 139104396091565) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 113810124955783) (lf 70372905418808) (lf 1056831) (lf 113810124955783)) (node (lf 14832345243) (lf 132505178546321) (lf 1277980) (lf 14832345243)) (node (lf 11879686315) (lf 576514084926357592) (lf 126458870415456) (lf 11879686315)) (node (lf 1499191) (lf 132506789224625) (lf 1499191) (lf 1499191))) (node (node (lf 3422773267) (lf 1035941177416278150) (lf 1056865) (lf 3422773267)) (node (lf 15100797081) (lf 1761367) (lf 138549069316126) (lf 15100797081)) (node (lf 97318524510351) (lf 128108608413863) (lf 97318524510351) (lf 97318524510351)) (node (lf 3825655833) (lf 68727597867123) (lf 3825655833) (lf 3825655833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15de0cc81930951 0x15e61e183c50a79 0xae22bdc28d04d9 0x142a2bec2bd050e) (w 0x14322bfc567078e 0x15fe2bf83c30796 0xde22c0c19104c5 0xc542674379823a)) (q (w 0x161601480648b07 0x157a2c3c2cb0571 0x98a2c1c56b0b06 0xc8c13645898332) (w 0x162e10482628647 0x11b22c6c25301d9 0x8040f0458f8786 0xa7c2bd4591849e))) (q (q (w 0xb4413645938576 0x5440c442cb8596 0x165615f83d685a3 0x13922cbc19304c5) (w 0xb141b145998466 0x154c1a785468b37 0x164e2c982bc8b3b 0x167e2a9835309e5)) (q (w 0x1406128824d0a01 0x3d22d0c1c70011 0xe341bb45a3817a 0x169e1c6842e8b4b) (w 0x16a60c2802b0755 0xe922d5c3b307c1 0x94c13045ad8766 0x16c612682608b5f)))) (q (q (q (w 0x222d9c47f0aa5 0x14a42dac0d101a6 0x16e613b82b68b6f 0x16ee1a0833d04d9) (w 0x14e218dc31b0645 0x151a191c50700c6 0x16429d45bd86aa 0x18c28445bf8012)) (q (w 0xb1c13645c18a76 0x1716100854e8b87 0x11222e3c2010ac5 0x120c24545c9887a) (w 0x93c27644838222 0x172e06a80088917 0x5440c145cd81ae 0x35c02b80f48b9f))) (q (q (w 0x174e0a883aa8ba3 0x13f22eac06301e9 0x11e42b145d788f2 0xac03245d988fe) (w 0x151a2edc2bb056e 0x13a22eec4f306ae 0x11b22efc2350466 0x8cc27145e1887a)) (q (w 0x94427545e38a5a 0x38404e44eb84a6 0x152a070c08105f2 0x2722a5c5370792) (w 0x96c0bd409d83a6 0xf8c147839c84b7 0xa441f345e587ca 0xc3c28745e7851a))))) (q (q (q (q (w 0xa9c1e045058a0a 0x9a413582e48bd3 0x17b61ff842c8bd7 0x97a13dc27b0575) (w 0x11742c045ef8476 0x6d410e45f188d6 0x11ac22e8262843b 0x36a2fac18b0be7)) (q (w 0x4ec0d445f7800a 0x14c2f884b08bf3 0x17ee1a885390646 0x17f619d823b0b91) (w 0x17fe28c811d0aa9 0x10b22fec45d0bf9 0x9e415e4601862a 0x2ec05b80088c07))) (q (q (w 0x73c0eb822a8c0b 0x173402584b08c0f 0x182e21185188c13 0x153620884150a99) (w 0x15342b8841b0a9d 0x15c620d85588a9b 0x6440bc460d8b3a 0x1846305859c8c1f)) (q (w 0x1802309c2870501 0x5c15d46018406 0x185e10181e48c2b 0x184e15e86130571) (w 0x97a30cc18b04c1 0x62c131461b8462 0x7fc10084d28c3b 0x154c1a885388c3f)))) (q (q (q (w 0x180630084ca86a3 0x9b2310c2030859 0x8d42ae4623859e 0x11ac23181b50436) (w 0x17f426f4625828a 0x10542ad83ff019e 0x3d410085fa8bfb 0x2c620a855b0162)) (q (w 0xffc2fe86018c02 0x10542ae855b0a52 0x167c22e86250b3a 0x111a312c60d0c22) (w 0x11742fe8529046a 0x10542ad83ff08c6 0xe9c1ff83af0c02 0x105420f836f0ab6))) (q (q (w 0xfa42ce855d0c22 0x11742cf86250c1a 0x12cc2e385f08bfb 0x171e07a80530b82) (w 0x18142df82970579 0xaac18280bb016e 0xb401783ac8b7f 0x17f62fe85528c03)) (q (w 0xa6014802b0759 0xe9a312c20104c5 0x16fc2e346278766 0x167420a84230a36) (w 0x17ea2e3c3510556 0x181426580f50406 0x171c308855b0162 0x167420a8351052e)))))) (q (q (q (q (q (w 0x46c0a281888163 0x118c0f0821f0b8f 0x8cc12f462988d6 0x612315c46b08ba) (w 0x8fc08c462d82a2 0x18c60da81e08c5f 0x18a2319c2c507ad 0x6240a88529036a)) (q (w 0x18a608d811d0a0e 0x18c2319c38d0c65 0xecc228463588d6 0xbbc17885eb0c6f) (w 0xaec18d830705d6 0x3540678279021e 0xc6e078841b0b9a 0xa5418d86350a51))) (q (q (w 0x3c420f85550c52 0x1814308860d0192 0x16742cf80b1005e 0xf5a18dc3510bfa) (w 0xb5c2ab838d0326 0x9e428382bb057e 0x18ac29485cd0c5a 0x17d418d80f909be)) (q (w 0x11741a8855b0aaa 0x167420f841508ce 0x2c62cf80b101e2 0xc6e30882010ab5) (w 0x2c62ce84150162 0x17ae209841106dd 0x17d620e842106dd 0xc6e2ce84150635)))) (q (q (q (w 0x173426f862b0a51 0xc1417280f501f2 0xaf415c827904e6 0xd442cf831b0bf6) (w 0xdbc1d283b90766 0x2c42ce841f0836 0x18ac27043058bfa 0x242e680cd0a56)) (q (w 0x3c401682bd04f2 0xeb41a8859f0636 0x106c058841f06de 0x12ca058c3050b3a) (w 0x3d42e080530be2 0x16fc155831b0162 0xc142ce83510b3e 0x33617a840e8163))) (q (q (w 0x1142182c1b503c5 0x61218dc45703ba 0x6120b1c16302ce 0x6121a8c16102ca) (w 0x5409744b38266 0x16760c281890266 0xf822cfc2cf0575 0x8c413045bf8722)) (q (w 0x17ee17b84568b83 0xda22fec3ff0a89 0x17c004460d85a6 0x11ac22e85888c23) (w 0x14340c884b68b13 0x18d60b681930c53 0x169a2bbc5770c51 0xff421545a788ba))))) (q (q (q (q (w 0x17c00a80f48c53 0x18ee13982b68c73 0xe7231ec1170361 0xe761f083e5027e) (w 0x18fe18c831d04d9 0x9b2320c32b04d9 0xebc22246438512 0x19161ff842a888b)) (q (w 0x6b60d781130359 0xdda0d7c2b301e9 0xe341ea42b38716 0x170e16685c286ef) (w 0x9b2323c2d3056d 0x16f429c464985ba 0x7160e2822e8c97 0x16c2326c2f508a1))) (q (q (w 0x116412f464f8466 0x28c074465188ca 0xe141b7465386ae 0x106c20f836e870b) (w 0x195e06586528cab 0x97a2f7c4730bdd 0x11f4236465988f2 0xcb4193826c8cb7)) (q (w 0x190619286408cbb 0x8a2324c2d90c91 0x3a232fc1d503ba 0x10ba330c2550196) (w 0x622331c38d062a 0x9c15c44b38966 0xf342364665805e 0x19a6104842e8ccf)))) (q (q (q (w 0x19ae14a83b90749 0x3a2336c0a50605 0xd8a337c259014e 0xcd41af46718586) (w 0x19d619d835e8ce7 0x99204dc09b018d 0x4c15b44938926 0xc4c31040138572)) (q (w 0xadc00982808cef 0x19e618f83688027 0x4a33dc4eb08d9 0x9b42e1867d852a) (w 0xe3423a84288cff 0x1a0601a80e48853 0xe9c1d280310531 0x101419e84508d07))) (q (q (w 0xe3e1c783e08d0b 0x98a343c2090cb1 0x20c04e468983fe 0x16602c8610813b) (w 0x195a23dc47b0b35 0x11fc1af425584aa 0xd4e1a980e88b37 0x198a2f0c4730bc1)) (q (w 0xc44336461188ee 0x624080008caf 0x442240c4850221 0x12240884485890e) (w 0x99624882648223 0x1232243c4a30935 0x128424244898946 0x99624f8264890b))))))) (q (q (q (q (q (q (w 0x19ba000c4990001 0x364115448d86ae 0x126611a85b08923 0xe72247c001091d) (w 0x18741f2449b877a 0x128605380ec893f 0xc251c2810575 0xebc1e9461d8056)) (q (w 0x2e405a80088cc7 0x19be12284548cdb 0x22331c66308a1 0x186c22a468b8022) (w 0x10a2346c2f10c37 0x7c063468f87fe 0x1a4e10485888d23 0x103a34ac1dd08ad))) (q (q (w 0x776228845703ba 0x9b234bc2a10749 0x115a1a3c3470692 0xbcc326434982ca) (w 0xec234cc1dd0c9b 0x107c1ce43b1893a 0xa2c14383e0893b 0xf9414783e2850f)) (q (w 0x1a6e2828362851f 0x10a234ec3b3050d 0x7440e443eb87d6 0x8bc34fc22d0853) (w 0xa3414885aa8d43 0xe940a683c08d47 0x53411646a5875a 0x1aa61de81dc8d4f)))) (q (q (q (w 0x16ac341839106dd 0x15dc13146ab8766 0x1abe1da83a48d5b 0xcbe197832904d9) (w 0x15ee17982a50af5 0x115a358c3b507c1 0x1152359c3bb0486 0x72235ac40b047e)) (q (w 0x1ade114822d0112 0x16aa35cc15f0351 0x192435846bb8c92 0xd4e04f83528d63) (w 0x9b235ec3bf08a5 0xff421d46bf852a 0x5c00680c687fb 0xee40ee400d8502))) (q (q (w 0x193419846c184da 0x1aba198c3b30d46 0xffc2e446af852a 0x1b16134834a8d87) (w 0x6560ca81970905 0x161a0cbc2970571 0xa8c1f04587852a 0x188e16486228d8f)) (q (w 0x19f231dc2cf0c75 0x1934136467d84ce 0x1b261d986a30c9b 0x1aa20e3c1c7045d) (w 0x11ec25446a984d6 0x1b3613a82ba8d97 0x1400782eb060d 0x104c33f45db8bb6))))) (q (q (q (q (w 0x1b062dd86c08d9f 0x16aa219c43308a1 0x10e422846d1872a 0xf5a369c3bd07c2) (w 0x55411646d58582 0x1b660a281788daf 0x8ba290c2090a41 0xc5423d46db82a2)) (q (w 0xc441a783628dbb 0x1b860aa822e8dbf 0x5e2371c19904c1 0x64c13046e58086) (w 0x6340c784808dcf 0xd0c19f826c831b 0x8ba1a1c369031f 0x1112374c22d03a2))) (q (q (w 0x68c0c2444587fe 0x1bb60a8822c8dd7 0x622377c3dd0309 0x1152378c4b3025e) (w 0x640c446f383a2 0xe161f483848deb 0xaea37bc1a3030d 0xa8c14c46f980c6)) (q (w 0x190a37dc3ad074e 0x190e15c82bb0542 0x4ba37ec055030d 0x48c0c146ff8272) (w 0x8b404482288e03 0x1c160b283e48e07 0xbc61fb82f1081d 0x17921fbc1d50391)))) (q (q (q (w 0x17c2383c113033a 0x7fc12f45f183fe 0x92a384c46b08ba 0x1c360b2870b83a2) (w 0x22384c2330e11 0x53c350470f810e 0x11ac22e86888e23 0x114c154834a8e27)) (q (w 0x1224240471588aa 0x12260c986888903 0x5e238bc1690781 0x1c06047198326) (w 0x46c0bb40c18006 0x1c7611d86588e37 0xaea2cfc2750b3d 0x17c4265471f8516))) (q (q (w 0x2c408080ff0962 0x2b400445f18bba 0x29430b47218152 0x1c8e02f827a8c2f) (w 0x156a392c19104c1 0x11ac22e84170b16 0x64407f84cb0b17 0x2c42ee81010962)) (q (w 0x1c9c2f885188e4f 0x1c9e33685dc8be3 0x128a394c3ff0ab9 0x128e05882d3072a) (w 0xa02395c28b0501 0x11ac2f7472d8512 0x1c2436d85288e5f 0x1c3c393851901de)))))) (q (q (q (q (q (w 0x16f419182bb002e 0x3ec26f80ff0996 0x17c428380b10bba 0x6416847098c96) (w 0x1c9e07a82bb0b9a 0x156c1c384a307cd 0x66410481870aae 0x1174327825f0316)) (q (w 0x3fc26584b108d6 0x137c29482330576 0x40439380db000a 0x3d405880fb0c96) (w 0x141c2de83230e12 0x3021c3c5dd0be2 0xc407a818903ea 0xc8c15c8387005e))) (q (q (w 0x192c2f885070b7a 0x3062ee80b101fe 0x132c389858b0a31 0xb4c2ab819901fe) (w 0x404258864b0182 0xf82060c5dd0162 0xa8c1d64323872a 0x10c07642a3874e)) (q (w 0x128e0c985ae870f 0xd322c5c3b7074d 0x8b22d7c36901be 0x16f615183a70e2e) (w 0x4401387030011 0xd822f8c1850306 0x8b2327c46b08be 0x9c34545f18be2)))) (q (q (q (w 0x8b2345c1850306 0x94c245470981ae 0xbbe17782ea8917 0x1c4e22982f7081d) (w 0x7ac114471788ae 0x464277815f02ca 0x1c9c0f681828e4f 0x93427781190292)) (q (w 0x122c106820b09d6 0x35407a41ed84a6 0x70c115448b8152 0x1cc62fa86fa8e4f) (w 0x60a399c1d70451 0x1aca39ac13b026a 0x1c4e12183bb0e26 0x103a39bc2430d6d))) (q (q (w 0x52c0c445fb8bf6 0x9c416182ac8e73 0x14b4256852b0a4a 0x1cee23584690a4e) (w 0x8bc39ec1490231 0x108421180630e76 0x8ba39dc0f5006e 0x140408c872702c2)) (q (w 0x7ac07e80ff0e76 0x834105824d03da 0x1cee1dd83a68e4f 0xd44116473f8296) (w 0x15c00447418292 0x1c9c0f680f500ba 0x11ac22f869a8e87 0x3fc28482c30846))))) (q (q (q (q (w 0x3f425480590a06 0x94439381ed041e 0x14640f680f50e86 0x1cca02cc0c5049e) (w 0x93c28c40c5839e 0x17ee2fd840c8a07 0x1a6e28181270311 0x12b2393c5cd0a55)) (q (w 0x14cc297852d0c66 0x18ce126846908be 0x4a407f87270452 0x62c0ce819b03d2) (w 0x1a6c0c2818906a2 0x140c1078059049a 0x7b402c80f103da 0x83e128850683d3))) (q (q (w 0x834105811903d2 0x52410741e98a06 0x82c10681e90232 0x1740c3469b8a06) (w 0x57c34d8501024e 0x140c105820d0232 0x14a2280c1e903da 0x14042e5869b849a)) (q (w 0x1640f4802d03da 0x156c18a84ca80b3 0x7b632483e683d3 0x1406235845f0ce1) (w 0x142c28486110a19 0x14ba287c50f0986 0xecc1f146118c22 0x19c6078822c87c7)))) (q (q (q (w 0x1c3e387806901e9 0x1c9e26f833b0ab9 0xd7a2fec5fd0a81 0x54437d47338e4e) (w 0x1d16127851c8e87 0xd3613382690699 0x4623a3c7270aa5 0xd2a3a4c1a1033a)) (q (w 0xbdc1a382a50b76 0x1d360a5858a8e97 0x13ba3a7c3c707ad 0x64c1bb47518b62) (w 0x69c08c43778796 0x1a5431b4753834a 0x1d2c22b46958766 0x8fc229474b88a6))) (q (q (w 0x2c42cd47558816 0x19241b4475786b6 0x1d6e1d984528eb3 0x14223aec2df04d9) (w 0xc4c26645058a0a 0xc442b14509861e 0x1322284c50909a6 0x111a2a4c549062a)) (q (w 0x15242a7475f875e 0x54c2d445098a12 0x3d40c0822e8a93 0x3d22a7c0b50386) (w 0xbfc06045a98b9a 0xbbe04582ee8ec3 0xc8a3b1c4730931 0x11bc3614323859e)))))))) (q (q (q (q (q (q (q (w 0xd5e1ab84a08d87 0xdda250c1170e25 0xd3c32b437788ea 0x11be23785ec869f) (w 0x190a23ac4150939 0x93c244449d85e6 0x17b612887188913 0x5e2321c4730891)) (q (w 0x93c344417984a2 0x1a2623b83628caf 0x127a389c2510b2d 0xc036476588f2) (w 0x9641ab406b80d6 0xd5e2bd849c80db 0x122224ec0070e21 0xf1c2f6471188fa))) (q (q (w 0x1aae13386aa8bdb 0x1c4a24cc47f0931 0xfec1b7471388fa 0x8ec32147678706) (w 0x17de00185f68ed3 0xdfe00c837f0dfd 0xa6211bc2370d85 0x1084096476b853e)) (q (w 0x47c2f2412d822a 0xc4309476d8252 0xe9401881568edf 0x17c2cf4031874e) (w 0x1dce02d80088ee3 0xf061d382a30781 0x1dd600182970c25 0x60a3bbc08501b1)))) (q (q (q (w 0x9c03347798296 0xf9415883a48ef7 0x1dfe042822a8efb 0x17ee1df85fb0d79) (w 0x4623c0c00501b1 0xb1432747838376 0x8b401780d88c9f 0x5442f847858e06)) (q (w 0x49609281f68f0f 0x89e11e81bb044d 0x89a207c417081d 0x70c11440d381a6) (w 0xf040b383a6844f 0xc4e189846e8f13 0x1da2237c23f0455 0x32c26f476987fe))) (q (q (w 0x1e2e01c825a8197 0x18c210ec4410439 0x13223c6c257023a 0x18c23c7c0a70142) (w 0x28c28b4631849a 0xf9a3c7c78f098a 0x29c0f2479185ae 0x1cee0a6873a8f27)) (q (w 0x96a3cac14502ed 0x11b23cbc3cd0086 0xe42c647998796 0x1e7612984f28f37) (w 0x15ba3cfc13b0355 0xab23d0c47d08f2 0x61a156c2710792 0x62c3b147a38242))))) (q (q (q (q (w 0x8e01181468f4b 0x51e19c83370925 0x8e0bb802302f5 0x5de0308127030d) (w 0x11cc0bdc24d04bd 0x12141d84337846a 0x1216126846c8763 0xed43d3c2950755)) (q (w 0x1eae10083368f53 0xa3a3d6c39307c5 0x4437f428f8766 0x1ebe22084848dff) (w 0x8720f6c39503d9 0x8cc0bd421d849a 0x5c60b8863082f7 0x6d410dc24d0435))) (q (q (w 0x1ec620486228c63 0x6020803f0001 0x13c201fc3b307c9 0xc241b444f18f1e) (w 0x1ed616983e68f67 0x114a3aec2db0eb9 0x4640ecc1d903ae 0xdde1d783768f6f)) (q (w 0xf9a3cac11b0f29 0xe7216fc39105be 0xe6413643918e3e 0x1ee621e85588e3f) (w 0x18920dcc48f0371 0xe4c3c8448f8322 0x8bc0b0824a8727 0x1fc0dc47918456)))) (q (q (q (w 0x6e611d84da80ff 0x622138c27106f1 0x1ee42ae437980c2 0x14f61e5853c89b7) (w 0xcec32747b9879a 0x1eee187855a8c9f 0x14f623686670a79 0xb0e1b182c30a71)) (q (w 0xb5c1cb81a707cd 0x187c29084c48ccf 0x1e3c05284c0898b 0x94426144c185fe) (w 0x14861dc87a68987 0xe92307c1450c1d 0x90c31746bf8d7e 0x1e9e10085968c5f))) (q (q (w 0x1ef616b81a7007d 0x14fa36cc6d90451 0x12aa3dfc3cd078e 0x644255c4bb0402) (w 0xb8a25dc26104be 0x9c06c47c1854a 0x1f163b184fe8f87 0x15723e3c13f0351)) (q (w 0x29c28c47c9887e 0x5140bc47cb8a8e 0x11fc12982628f9b 0x110e22186588f9f) (w 0x3723c0c0030f01 0x11b206ec003000a 0x1f1c1f047d189b6 0x8043e747c787ca)))))) (q (q (q (q (q (w 0x1f4e11984a48f9f 0xe4a3d3c4790f4d 0xc3c21741a7834e 0x4621c9c47f0402) (w 0x150a120c241047a 0x982217c5150402 0xee435f47d584a2 0xef41c747d784da)) (q (w 0x1f6e0af81188fb3 0x1f2429447dd827e 0x110421f85728f93 0x14d421e8530887f) (w 0x11042ac443f887e 0xc5429945318a52 0xecc0184315898e 0x1dd601487748063))) (q (q (w 0x15523efc4210afd 0x1f8e23687e18796 0x7a625881e90585 0x14b2161c1550759) (w 0x164a308c5330c22 0x10fc236427784ee 0x1f9e33084de8fcb 0xeb23e8c57f0fa1)) (q (w 0x184426347e98f0a 0x13060ef84c08c23 0xab210fc24d043d 0x3fc05842ad86aa) (w 0x21e043877e86ab 0x9c22c0c2510b01 0x45c2fd42718792 0x153e06a854e8bf7)))) (q (q (q (w 0x123a0f6c26903d9 0x95c3d3448f84a2 0x10b623b842c84af 0xe1a312c24f0c49) (w 0x9643c9438786b2 0xc16126830484b3 0x1892247c479091d 0xa941ce462588f2)) (q (w 0x114c17b834b04ce 0x4b40fb42a588ae 0x5a41e0412d83a2 0x1dfe0e180088697) (w 0x12460fb80ab0921 0x14bc256847b0a55 0xf0c2aa4793849a 0x149c187852a8f4f))) (q (q (w 0x159c1e4853e8a4f 0xf242a2453f8af2 0x6141d086128af3 0x159418785508c27) (w 0xeac0bf82b88aa3 0x14ac36e84ac8fd7 0x15e42b646dd898e 0x14bc1e1852c8af3)) (q (w 0x149e29385328fdb 0x15aa3f7c0cb09e5 0x14ba3f8c56f0786 0x152236ec5330dba) (w 0x8243894549875e 0x944104850e8fe7 0x143e3e884c306b6 0x70c05a854f03ed))))) (q (q (q (q (w 0xdbc0a885bc8a9f 0x5443c4868a8feb 0x1c0a3fac36f0fea 0xe9c1e087f782d2) (w 0x143c1b787f502a2 0x19d407c84d88a1f 0x94c29a86dd09e6 0x143c1ad8509049a)) (q (w 0x1b763d385568ceb 0x143c21f867508da 0x17a2287c423083a 0x6141d582b902ce) (w 0x59e0a9829700b6 0x135c288864f0a19 0x3f407b82510952 0x174400444a989d6))) (q (q (w 0x16405784d78a9e 0x12a4057c79d00b3 0x94428244a98a1e 0x1f42282c35b0846) (w 0x18042de44a98952 0x1fdc0044511829e 0x14440a883a70782 0xf0620e836f0952)) (q (w 0x3f425681990c65 0x14bc12984f30953 0x1e9c2364511849a 0x143c1e08511087e) (w 0x108c2a343c18aae 0x10741e0450f861e 0xe3433484c28783 0x13aa261c2510a16)))) (q (q (q (w 0x94426186cb01fa 0x7bc0c444c38a0a 0x174406b8057045e 0x14408744eb829e) (w 0x35411580f5048a 0x13ac00481c3016a 0x13cc02c835b021f 0x16428444eb84a6)) (q (w 0x130a02cc42306b6 0x1842261c3c109d6 0x13ae12684c70412 0xd6c27580fd0f25) (w 0x13ae261825309e6 0x13cc12684a90629 0x12a626184eb04a6 0x143427980af021d))) (q (q (w 0x12a4297825104a6 0x2be1e0835b049a 0x141c38982090995 0x12a63e6822e821f) (w 0x141c0c985c10dad 0x1dfc11544c3815e 0x141c0c985c109d7 0xeaa261c0af0986)) (q (w 0xb4017850706ee 0x1242282c4c30aaa 0x3640e182270f2a 0x1c4c0fc85b70326) (w 0x17342e082170a0e 0x130c28285070326 0x155c08780af0afe 0x12c40248196821f))))))) (q (q (q (q (q (q (w 0x14c2024c2bf058a 0x15fc2368197883a 0xb92087c0af021e 0x15f401983b900f2) (w 0xeac02d81850572 0xce29f8153052e 0x12616080490a71 0xf5c1e9818b0a91)) (q (w 0xcc2aa8049071a 0xce08783c106b6 0xeb2024c0af08d9 0xb4017841d06de) (w 0x70c117402d8066 0xf44131402f82a2 0x1e9c024403386c6 0x2401781968093))) (q (q (w 0x1e6016810f0092 0x7da019c03308d9 0x90c08c811f0e6a 0x2240a88703047e) (w 0x1240048197010a 0x43c1e0802d00f2 0xbc004402d8aae 0xb6016855a8093)) (q (w 0x175203cc0570b45 0x162c38540af816a 0x554313822f045a 0x7a2087c41d06de) (w 0x3dc07c836f0eea 0x13cc016841d021e 0x39c33d41978846 0x6120f4c5070f72)))) (q (q (q (w 0x34c08c81e90342 0x55401487750b16 0xdbc0cb802d021e 0x4b2069c423083a) (w 0x1404258410f8c0e 0x2d429c80f500a2 0x13cc2838059015e 0x141a028c25304a2)) (q (w 0x242aa80510f32 0x146069804901a6 0x16c15c86ef0751 0x9b202cc153052e) (w 0x5842fd40af8936 0x61a069c0310c4e 0xa640d0811f0efa 0xe9434a86a90232))) (q (q (w 0x65e339812d8766 0x7a6294824d0fc5 0x14e2113c4850a51 0x2411383c900b2) (w 0x7a4283836f0aaa 0x47c0c14059805a 0xedc38342538342 0x1bf435780348583)) (q (w 0x9240d0811f01ca 0xd600381bd0232 0xbb40638103003d 0x23c08f82e904d2) (w 0x1d1c048803503ee 0x132c0558449066a 0x8d432c81f90412 0x9341ad855d07fe))))) (q (q (q (q (w 0xb040cb85590a52 0x1c11383c90a72 0xc3c0f4850700b2 0x1442aa802d0a8e) (w 0xd620e842306de 0x23c10480ab0995 0x77417882fb0cb2 0xc3c2cd83350c6e)) (q (w 0x70c118823f0a8e 0x55400484eb0846 0x14c426d86270766 0xc2028c46506de) (w 0x142018c62702c2 0xd60168035083a 0x14629683c90a49 0xada02cc1d50de5))) (q (q (w 0x344399408f8c46 0x2ae19d86428123 0xdbc30080910011 0x24418785468123) (w 0xd2048c0350846 0x1f8a072c36f0c02 0x1a6c3f24161887e 0x5f4309876c832f)) (q (w 0x1d7c1d3417d8302 0x19640fc81f702fa 0xf241ff82350a72 0x15542ac855d0a52) (w 0xdbc0b08507032e 0x22434d843f005a 0x2440728009010a 0x22042c423006a)))) (q (q (q (w 0x88c15240918c02 0x3441b783b30c4e 0xb41ad836f0122 0x19ca048c085006a) (w 0x108c2a3812d061e 0xecc06986010e0e 0xb4042836f006a 0xa62016c41d0122)) (q (w 0x15437540358562 0x246016855a810b 0x39627983590a71 0x61c0c4813b0e79) (w 0x5862bb85f2825b 0xda20bec4230181 0x65e05881818b76 0x97c2c487d30959))) (q (q (w 0x15543478558837b 0x11740de41d58aae 0xc7405741bd88d6 0x776169831f0632) (w 0x8ba0f4c1510351 0x17bc26f422783e6 0xa960c887d48493 0xc7c31f82a70d31)) (q (w 0xe9c111845685cb 0xbb6050830485d3 0x132a178c17d0a31 0x183418483210c42) (w 0x3942ee80b108ba 0x15642ad83ff05e2 0x107c3d981d485f7 0x156c2ee80b105f6)))))) (q (q (q (q (q (w 0xbee14a863e83ab 0x16e41ce83b50c7d 0xc26306831d05f6 0x17720eac1d50ab9) (w 0x804178431f883e 0x11741d4c42b06b3 0xffc18f8555071a 0x155c2ad85590aba)) (q (w 0x39405881d505a6 0x1b020eac5dd082a 0x19e41b48319063a 0x117433143198162) (w 0xc7c2aa838d08ce 0x2c416985570ab6 0x3940ea8319057e 0x15541c686290bba))) (q (q (w 0x11742ad8359063e 0x177418c82d30aae 0x105407280b103aa 0x130427841d58bba) (w 0x75420d85dc8633 0x11d4222855c83ab 0xcd4231845d0b76 0x3942ee82d303aa)) (q (w 0x5443e3431f8162 0x14a411683a1029a 0x38c0838643046a 0x15742d7834d07fe) (w 0xb4c0ea833508c6 0x18ec13480b10c7e 0x176a071c0e50bba 0xfc313817f00ea)))) (q (q (q (w 0x9a413982bb01c6 0xb4c357863f063e 0x19542ac80e50162 0xffc1d440e38bba) (w 0x2c422e85bb0aba 0xc7e2ab838d03aa 0xd6422e86450ab9 0xe9c22787848753)) (q (w 0x117421543c182a2 0x1e3417843d1871a 0xf5414d83d687a7 0x125424b8265032a) (w 0x169c08580c3062e 0x1d841ad846708ba 0x10040ea83450506 0xe341d483d10806))) (q (q (w 0xf4c28380550aae 0x9cc15d80b106b2 0x107c2aa80e3063e 0x3942ee855b0ab2) (w 0xfbc0f040c38a52 0x119c235811d06ea 0xf04283419585e2 0xd141e880c3032a)) (q (w 0x9cc15b83590752 0x3940ea80b1063e 0x155c1c686550ab2 0x177420f855501c6) (w 0x75405883650ab6 0x177420a85dd0836 0x1394315852e8187 0x6f405880c301f6))))) (q (q (q (q (w 0x11ac38e855c81c7 0x11ac1de876481cb 0x6f62c48556832b 0x137c2ad80e5032a) (w 0x187c08084b101f6 0x30c190817d0a32 0x137a072c0b10c7e 0x3fc26241958e5e)) (q (w 0x30c0be80b103ab 0x11ac1a1824884cb 0x5f428c82010162 0x65e0cb855d0ab6) (w 0x13142f740e581ca 0x5f4058846b01fe 0x2c407d84dd0186 0x92607287610186))) (q (q (w 0xd5419982f50c35 0x15742dd85c508d6 0x5f428c80b10492 0x3943b0845d0186) (w 0x106c35540e5832e 0x30c1b480fb069a 0x192c05880e5063a 0x30c08084b1037a)) (q (w 0x4620cbc0b104ca 0xe64115846f0486 0x23435685ab01a6 0xc1c20d865505d6) (w 0x3cc07884c5069a 0x1be415d80fb0202 0x117418e827306d2 0x65c134817d08d6)))) (q (q (q (w 0x39405880c301fe 0x1314131408d8182 0x3ce20a864a81cb 0xf8409f815f03d1) (w 0x3020cbc3e5074e 0x2c2046c08d082a 0x30a0dec08d06ca 0xb9c18341e986aa)) (q (w 0x9960a786f08493 0xa0e10180a50609 0x157214dc1ff0b11 0x5f428c8203032a) (w 0x156c06180b101f6 0x55400441958996 0xade0be8429045e 0x302079c0f30329))) (q (q (w 0x59c0b040c18836 0x23407982d505a6 0x240be80b1098a 0xe9408b85e882c3) (w 0xc1c17e82af081a 0x36c07780810116 0xd943b0854705a6 0x2341b380c301f6)) (q (w 0x17c07a408b8162 0xc1a05dc0bb01b7 0x58405b82e7035e 0x151c07980c30176) (w 0x2c404683670ec2 0x584300808a82c3 0x195413680c101e6 0x2c407982cd058e))))))))) (q (q (q (q (q (q (q (q (w 0x10543b08547011a 0x922045c7610a8e 0x18b20b0c0c3016e 0xac435681510f12) (w 0x195420a86a5098a 0xb1c0be846b08ba 0x23405882d305aa 0x12ba045c08b01e6)) (q (w 0x132428b85570536 0xb54169817d0116 0x1d8404680b101e6 0xecc341408b83d2) (w 0x1a4c2ab82d901e7 0x23432a84150ab6 0x404258864b0116 0x7a426580b10186))) (q (q (w 0xb5416980e282cf 0x30c07d808d02ce 0x10540be84c50162 0xba404540e383d2) (w 0xabc3468306832b 0x170c235845d075a 0x1054172817d098a 0x30c04680ef03d2)) (q (w 0x2c40b3808b0caa 0xe84301800881df 0x3c406a819501de 0x59c32a80c30c02) (w 0xadc157816081df 0x1954046822d075a 0x3c606181670176 0x2405b81af02c1)))) (q (q (q (w 0x3bc05d80f102aa 0x30c17285c301c6 0x6f40608167011a 0x145a045c0b10116) (w 0x12bc16985570536 0x2c40b3808d05aa 0x30c1aa84c902fa 0x11b4045c7610116)) (q (w 0x2c604587e6811b 0xf92060c08b06bd 0x22c24240c38f4a 0x14e41e4855481c7) (w 0x3c60cc84b481df 0x3a20b0c4790ab5 0x99c36240e98116 0x5f60dc854482cf))) (q (q (w 0x15720cac2510dcd 0x22c07541af88e6 0x6e60d087a281d7 0x3aa0dec08b06c1) (w 0x8c42f841e98192 0x174a124c25f0316 0x14f214dc2a90542 0x92413142a98116)) (q (w 0x158c12b85608493 0xecc3a5839c856f 0xb362fe8542858f 0xc02076c08b01d9) (w 0x22c1b142e58116 0xba6045847a85cf 0x1632175c08b0605 0x22c2f042f18116))))) (q (q (q (q (w 0xc06045866085fb 0x1a22181c08b0f5d 0x22c3cd43178116 0xc7e045865a863b) (w 0xb2190c08b0b1d 0x22c019402d8116 0x22e04580908067 0x7bc004800f0311)) (q (w 0xb7436840918386 0x1b4c32043438b76 0xd66239857286ab 0xd6e195860d0686) (w 0xb4c32084350d8d 0x18342dd835886bf 0x104c1ad801306be 0xda21adc2d3082a))) (q (q (w 0x194a1a1c32b0686 0xd540c0435f88be 0x6061ac83430b76 0x104c2b482ad0a99) (w 0x109c07d84fb0076 0x12e415f835b0a82 0x4b4283403b85c2 0x4d41568037007a)) (q (w 0x10ec0eb8119048e 0x114422a83d9077e 0xafc2a084270a9a 0x16ec20484130ad2) (w 0xb8425c82dd06b6 0x60401d8649064a 0xc64276403b86b2 0x9bc175403d8f1e)))) (q (q (q (w 0xee208803a825b 0x138c27b82550a59 0x440974135899e 0x1bfc0c24011830a) (w 0x5443f4412f8306 0x28605082f08303 0x652123c3350379 0xb643ec42558462)) (q (w 0xb661df8704855b 0xc7a16ec0d70dc1 0xa7c01a42e184a2 0xc663d6836e806b) (w 0x622170c3c705c1 0x7d405c866d0ede 0x49c16841f58842 0xd0e1bc8772863f))) (q (q (w 0x70c00481f106f1 0xd660f5822e83e3 0x4621adc1510de1 0x49c2d443618e82) (w 0xe6615f831686c7 0x1d0a1d4c3650575 0x1c7c35d43c18caa 0xf4e0d0850687a3)) (q (w 0xa621eac17f0d71 0x11f42b042998542 0xf541d343d788fe 0xaec1d983d1051e) (w 0xcf41a085bb04e6 0x1e8416981dd0c1a 0x195420f84150bb2 0x11e42994273835e)))))) (q (q (q (q (q (w 0x10ec09d87b687ab 0xf7c1ee86230812 0x11f42ab415f82be 0x9b41c7867c87b3) (w 0x16ca1c7c3230c46 0xe3c20486370b76 0xecc13981610646 0x60a139c1af07b2)) (q (w 0xecc0d740118022 0xc6c16c811887bf 0xe9a18dc1af08ae 0x11e426943ef8bd6) (w 0x190415683d88803 0x9da156c369035e 0xef41f2833300ea 0x193213bc26704d6))) (q (q (w 0x1d42c943bd8b7e 0x9b416f82890807 0x32c1af840085bf 0x115411f854707aa) (w 0xefc08c82df05ea 0x69c13b863f077a 0x6bc15687a10bae 0x424083810106d2)) (q (w 0x9ac364427784e6 0xab61b487a1035e 0xccc14484030bcd 0x6bc3d081dd055a) (w 0x9dc139810906d2 0x7741aa83d883bb 0xc6a0eec1af06d2 0xf5c33381af0766)))) (q (q (q (w 0x7760ee85d904e6 0x9cc16b82d507ad 0xa261ef83d684ef 0x18741b781570c4d) (w 0xc8c3aa80130822 0x68c08c84130512 0x9dc0d7803f034a 0x176413983d70cce)) (q (w 0xaea0abc5d9082a 0x6961f2828700ea 0x55c13985bb0766 0xf640d7827703ba) (w 0x6bc21a85aa82af 0x10ca0eec3d70bb2 0xf5c0d7857b07ba 0x1b22139c1dd0bb2))) (q (q (w 0x7741eb81af05b6 0x114421c83e284ef 0x9cc13b82e3054e 0xf5c2ec8157035e) (w 0x7760ee828d0af6 0x8cc10e427386ce 0xa261a086a884ef 0x16ac21c85bb0c6d)) (q (w 0x5841958273035e 0x11341f041dd83ba 0x7760ee83d884e7 0x1d62146c4090875) (w 0x1024218864904e6 0x9cc1b2863684e7 0x6bc0ee83d902c2 0xda435585ba84e7))))) (q (q (q (q (w 0x6bc0ee815704e6 0xf640b0803b07d2 0xd94355403b8b66 0xe541f341578b76) (w 0x6be01c80ea82c3 0x14a20eec03b0119 0x1754279803d0162 0x1cac00b800d0bee)) (q (w 0x1d54018817f0576 0x9b431382f90232 0x114c150834705b2 0x10dc1ed801308a2) (w 0x105c1ca83970862 0x16ac20a803f0bd6 0xec12f40318826 0xec0de85528163))) (q (q (w 0x1d2a12fc2d3057e 0x1ec431b42738766 0xc6018825f066a 0x97e1d2829f0d05) (w 0x922018c0310a71 0xb5c1f2424982a2 0xa9e19a8756853f 0xab608a81170355)) (q (w 0xde216fc2c50379 0x197c22942e38256 0x54431342f5847e 0xc8e197843a8637) (w 0x4541d984130e2d 0x80c216433386de 0xd561008658868f 0x141a1afc3b303b1)))) (q (q (q (w 0x7f424043658f0e 0x8e08e82630046 0x17ac1ce839f0025 0xc3424940138caa) (w 0x10642ce430b8616 0x392186c14f093a 0xec17340e58076 0xc0e01d830286cf)) (q (w 0xe9a1bcc3b30ba5 0x174168439586de 0x6240138090873f 0x804299409183de) (w 0xb740aa869e83df 0xc862388320877b 0xc21dfc1a10e01 0xed41c740318d92))) (q (q (w 0x30618780c0871f 0xf5614b81530759 0x4fe01f813f0b55 0x5440c2813305a1) (w 0x119422c82608267 0xf5e22c85c0830b 0x9ca1ecc4170d6d 0xf7e01f8273851e)) (q (w 0x6840ce82f50231 0x14c40a884db0766 0x116419a82de8803 0x9c0f8873085bf) (w 0x11540d883f70266 0x136c16f81f18d66 0x54438182290dda 0x14c43c384010aae))))))) (q (q (q (q (q (q (w 0x7c43c342df80e2 0x54438182290dda 0x197c20783f683e3 0x100e0a887030452) (w 0x4f435b8091018d 0xeec0d881150e6a 0x197404e840308a6 0x7c41a28341067a)) (q (w 0x136c03882df0aa6 0x10040a882290dda 0x13ca038c5310f0e 0x40c0b3409186a6) (w 0x31c07e809083e3 0xbcc2a980c908ca 0x74c08481f104da 0x16414d86ed018a))) (q (q (w 0x12c40cf819b0232 0x8a426d878700e2 0x12c403d853102a2 0x1c6298878700e2) (w 0x11c380836f0e85 0x4cc0a8819f00aa 0xf8c3718556808f 0x119422c81830272)) (q (w 0x11c258823102a2 0x1c411f82430232 0x8c430c853109b6 0x1c6232845900e2) (w 0x1ee26d862f0a61 0xf8c25881990aad 0x60c03d8139008e 0x54426d818b0f0e)))) (q (q (q (w 0xf642ad40478a62 0x98413182310412 0x5442328459022a 0x11c03884cb0a62) (w 0xdbc2108518808f 0x18427987430142 0xdc013800900ba 0x1c0c37680710996)) (q (w 0x14c40a8804700f6 0x4a41b7873e8123 0x7fc0f040a18f06 0xb4408d80a10a32) (w 0x1ec11481b30122 0x54426d8465008e 0x11e03884cb0a62 0x37c038c0890f85))) (q (q (w 0x1ec35381188123 0x1c4c28340a18a62 0x5041f18557008e 0x72404480a10276) (w 0x7ac0e781f909b6 0x46e38985568143 0x1cc402781af0961 0x141c06480270012)) (q (w 0x6542ab404f88ca 0x11642fa86270273 0x136c027822d0462 0x14c40e180470a0e) (w 0x17b42ab404f89e6 0x88420b87170766 0x5060dd8037028a 0x136c0238507009e))))) (q (q (q (q (w 0x8c4392404f8a62 0x1734022822d0962 0x141c29884590012 0x1cc2022c465008e) (w 0x13c022800300be 0x136c29881c30282 0x19c2022c0470a0e 0x13e02285310852)) (q (w 0xdbc3b3837b0285 0x1c3c37d807300ea 0x14c15284b080e7 0x1c0c118807b00e6) (w 0x13c00280070112 0x11c283853108b2 0x1164251404f8142 0x14c3de855680a7))) (q (q (w 0x194037823100f6 0x14c400280070e06 0x13cc023850709b6 0x24402c4053809e) (w 0x14c21481c9045a 0x11426d8531009e 0x12c31a8178809f 0x11841fb80090eb6)) (q (w 0xdc023850709b6 0x8840aa8145008a 0x1c62025c531009e 0xdc232850708c2) (w 0x14e023804f028a 0x1d6c38b87b104bd 0x155c1d98333027e 0x12c0df811900a6)))) (q (q (q (w 0x13c110814d09b6 0x1c642ab404b8a62 0x161403b813f00a7 0x118400281bf0232) (w 0x1194023850709b6 0x14c4027814d028a 0x14a025c0370096 0x88402583f70eb6)) (q (w 0x1184022804f028a 0x11c28384db0a62 0x1b62022c03708ca 0x14c4025c46108ca) (w 0x141c0c98045006e 0x141c22c8255008e 0xac01a404f808e 0x5e40c587ac806b))) (q (q (w 0xeac1d2814506de 0x118403d813f006a 0xecc01b80470a0e 0x188c035405389b6) (w 0x62c02540658eba 0x1d6c17b8065007e 0x141c298805308ae 0xecc0228037008e)) (q (w 0x13e26d804f0aae 0x118423281e90951 0xcb436040658326 0x183c304406b864e) (w 0x1184232822b0452 0x14c09c406f806e 0x114027806f0462 0x11c283853108b2)))))) (q (q (q (q (q (w 0x155c18c8626808b 0x13e1eb818b0326 0x141c03d85310446 0x14e26d8465008e) (w 0x1b9a037c72101e9 0x1092039c46508b2 0x62c3d683e3072e 0x3d40c286050cda)) (q (w 0xb7402980730aae 0x8c402280470a0e 0x14e26d853100f6 0x14c40298221009d) (w 0x1194023850700f6 0x554384404f89b6 0x189c174855680a7 0x3fc2a984db0bea))) (q (q (w 0x156a039c0fd0962 0x154c03984170a1e 0x91c02c407381fe 0xfdc3ad8557058a) (w 0x116411480730392 0x12c407f855309b6 0x114245804f01fa 0x8c2aa40598a62)) (q (w 0x7ec11c855b0826 0x11641318261091e 0x12c40c8846108ca 0x141c06784df042e) (w 0x13c029806f01fa 0x8e02380450a62 0x1ce106820b0231 0x1464039871b03ed)))) (q (q (q (w 0x5140a682250046 0x3f4258819100b2 0x141c230806f0e42 0x14c0228465008e) (w 0x1daa011c531009e 0xb1c1d28765059e 0x8243f985570766 0x141c26d84170ab6)) (q (w 0x8c2658465008e 0x13c029842106de 0x1c442ab40598a62 0x1d622c859680df) (w 0x78c22c83ed0ced 0x107c1018547014a 0x132c23284130ab6 0x156402c85190046))) (q (q (w 0xa643b886be80ef 0x115c3ad83a505ee 0xdbc03780530766 0x11c28384db00ee) (w 0x16428c80230996 0x14c402780530012 0x16604380f48047 0x14c4022802301aa)) (q (w 0x1d6c1564023809e 0x1c0c35b83f7009f 0x13c0e4406f8452 0xbcc38a404f87ee) (w 0x132c06381030212 0x11542ab81ad0e22 0x11c28384db0eb6 0x161c1c3853880ef))))) (q (q (q (q (w 0x33420a832f0f96 0x6b438884cb018e 0x119402385070aae 0x8c2798519008a) (w 0x97c2bd815e8123 0x115c09f83330e2e 0x4f403b80910766 0x21c0df80830fb6)) (q (w 0x11c0378519009e 0x127a027c53109b6 0xb5c3aa855b0402 0x10c25885390ea6) (w 0x14c422c804b0072 0x13cc23280470a0e 0x136c1d9818b0046 0x37c3bb80908097))) (q (q (w 0x8c229845701c2 0x4f4156822b02aa 0x1464027804b0356 0x136c023806f029a) (w 0x1f415c40778a62 0x20c37285388107 0x1194023850708c2 0x62c01184f3008a)) (q (w 0x12c0d680770742 0x1bc0a28519009e 0x12e29884db008e 0x1e7c2fc835f0ea5) (w 0x11c037814d0096 0x62c2e0853109b6 0x12c2025c46508b2 0x84c0a1801b0f16)))) (q (q (q (w 0x1ad41ab843a8037 0x4440ac81190816 0x7ec0fe81b70002 0x1f2c12c825b03ce) (w 0x118423284150a8e 0x1cec08c82110a32 0xeac01282988003 0x5341dd86b302d6)) (q (w 0x102c1dc8322804b 0x462027c2110eaa 0x11403d8001004a 0x13c0c9837106de) (w 0xf8c2ab84890996 0x47401184f30096 0x146422c80470a0e 0x629884db0ab2))) (q (q (w 0x161c165832f0519 0x96c01c84b10576 0x79c1f882710a72 0x84c20a85470f96) (w 0x64c24484cb0002 0x118422c83e30aae 0x12c01184f3008a 0x11940238507023a)) (q (w 0x626d85590a32 0x11940f383f106e9 0x1f2a012c11d08c2 0x41c58025082a) (w 0x11c283802309e6 0x1602000c5590a32 0xa7c341402588b2 0x46c1d9803f05b6)))))))) (q (q (q (q (q (q (q (w 0x156c10080250962 0x136c1b8836f0002 0x12c28c80470a0e 0x804209855a8003) (w 0x11c2838713004b 0x1be28c80010aaa 0xa3c3d6807b0e95 0x1bc2ab83b3007e)) (q (w 0x12c26d80010aaa 0x97c15783a48003 0x1d2c03d87ad06de 0x136c1d9803f051e) (w 0x141a037c0010096 0x1bc2ab804704aa 0xbe4006407788b2 0x10241098455082a))) (q (q (w 0x156c1bb87168107 0x1f5c19480828123 0x15541b785570122 0xacc00d4083822a) (w 0x20c13f80190122 0x12c26d8461022a 0x132c0c9800104de 0x11c283811d0912)) (q (w 0x1bc2ab802309e6 0x155403b851908b2 0x4640a6873680ef 0x9bc23085a48107) (w 0x11c283811d0002 0x24628c806f0aae 0x13c098801b0105 0x14c4230828b04ea)))) (q (q (q (w 0x132c000804b09b6 0x2442ad84590912 0x155408e87970a72 0x1bc2ab81930a32) (w 0x8c27980470a0e 0xe6c02780828003 0x132c26d853100ee 0x155c02385070912)) (q (w 0x156c28c845900de 0x600085550122 0x141c03780750aad 0x14640128465008e) (w 0x6e20b80018002 0x2012c5f50001 0x4240cb404b8842 0xecc14480f305a6))) (q (q (w 0x1ec1108124809f 0xa62037c5310002 0x1bc16384570b3e 0x11642a9802d0166) (w 0x1284039855b008a 0xecc1d280010036 0x136c012862702aa 0x94027804b0a62)) (q (w 0x9600d84db0a62 0x118422c859506d1 0x12e2ab838d0326 0x16ec02584210aa9) (w 0x42ad80470a0e 0x136c00d806b004a 0x740f980c6809f 0xd14032809d0f06))))) (q (q (q (q (w 0x1554258804b0072 0x13c13484210212 0x156c01184f300d6 0x136c00d84a100e6) (w 0x942ab80010a62 0x1b5200ec0470a0e 0x12e0c9846108b2 0xaec13783eb05c9)) (q (w 0x151c187874f057e 0xe3402585390846 0x742a984210aaa 0x6c2ad804508b2) (w 0x942ab81930002 0x6e02385070ab2 0x156a00ec46501d9 0x11c28384170fe6))) (q (q (w 0x9600d84cb0002 0x76011801d09e5 0x16ac3aa84210721 0x14e414f82d70ea6) (w 0x14c401c80430962 0x13cc02280470a0e 0x155c1d980010046 0x2012c4db004a)) (q (w 0x28c00e40018846 0x132c01280010a8e 0x601184f30036 0x15fc046401b811a) (w 0x135421e84d0803b 0xec128808c8047 0x10e0a883a6804b 0xb2404783810025)))) (q (q (q (w 0x99c13586af052a 0x170c366867e8027 0x11e1b182d0808b 0x12e03180bd03e9) (w 0x9342948063008d 0x53c113404f8096 0x13c281406581ae 0x6c2027c20f09e6)) (q (w 0x11c292406b87ba 0x13cc1078503049a 0x1b6c107406f809e 0x13c29280d50386) (w 0x242798503049a 0x83c279806f00ba 0x149410784f30ba2 0x22037c24d009e))) (q (q (w 0x1bc05c80b500ca 0x83c281804f0a4a 0x1e72027c24d09e6 0x234027c04f01ce) (w 0x1be08b873680cb 0x1ac2039c39707cd 0x11dc016407584d6 0x1de1698308805b)) (q (w 0x12ea03dc2d70349 0x1c1de408384a2 0xce23f8032811b 0x13b2016c4270059) (w 0xc44265408f8402 0xa4099409185ce 0x1f741f0409d8e86 0xa8c1da825f07ca)))))) (q (q (q (q (q (w 0x131c10485328143 0x2f60a580108147 0x3ca066c1ef0a25 0x1e7405840a18142) (w 0x136411d853481c3 0xf242b540ed8bbe 0xd0c0c441038a86 0x35400c80088223)) (q (w 0x684039411b85a2 0x496208800080e7 0x4ac0c441318ab6 0x5061e580248273) (w 0x3c20a1c41f0a8d 0xf0c2ab40f18786 0x56634e827c8297 0xb4c2dd828b0b55))) (q (q (w 0x155c17f815902bf 0x3cc20d836e82b3 0xf3c0ac815f0a96 0x5663d385570682) (w 0x8c4234845b04c1 0x62c08c840708a6 0xf44208803f0582 0xecc079836f0c92)) (q (w 0xd0419e87b90a0e 0x1af41fa862682bf 0x6a435c81650bf6 0xb4c09f803f0df2) (w 0x27c178875082d7 0x24c22980c70462 0x241fa81d905ea 0x189c08c810b06de)))) (q (q (q (w 0x141c030817f033a 0x1ec0b585550796 0x1b2401882930316 0xecc14b80370b76) (w 0xaec2d5803f027e 0x57c15582d30c8e 0x56422d8341068a 0x1c4114407b8dba)) (q (w 0x32c2944071845a 0x32e0ff84ca8127 0x10841dd814d0729 0x1d431f414d883a) (w 0xc9419586ce80eb 0x57e135838e82b3 0x586136862302c1 0x6a20b5c17f0a0d))) (q (q (w 0x1b6a0bcc03f027e 0x1a5c07941858b42 0xb4c31a40f38766 0x354017419385aa) (w 0x1d14128850b0f3a 0x1744004824d0a5a 0x93429682510a16 0x174023402f8f3a)) (q (w 0x14b4128850b005e 0xbe3a2879d049a 0x61a023c30f0731 0xc3c18b41958eda) (w 0x66e030831e832f 0x6a0cfc72907e5 0x1074210803b0fc2 0xaac027819b0a0e))))) (q (q (q (q (w 0x68600786148337 0x6960fb841d0395 0x9920d5c41d0001 0x9202dc00300b6) (w 0x45431e41ad879a 0x6de1c68392835f 0x50a0ddc34b074d 0x1e243c34143814e)) (q (w 0x191a0dfc1510376 0xd240bc41c38742 0x17ea0e4c3b3007e 0xb420bcc17905b2) (w 0x1d3200ac015001e 0x8c41ef41cb8706 0x5240a6806e839f 0x49c094802c829b))) (q (q (w 0x61c1bf82ba8253 0x76601d865683a7 0x74c1f341e18316 0x78e153869483a7) (w 0xa2c3ac82bb02ad 0x189c2d586a302fe 0x4ba0f4c269007e 0x105c1ce41eb87b6)) (q (w 0x7a61b783b303d2 0x15620f7c4190ab1 0xfe41fb41f18822 0xb4c15c40898112) (w 0x7d61fa855883e7 0xd82101c1450435 0x82e0a886e90266 0x15e20e3c1c70ab1)))) (q (q (q (w 0x14fc118823507be 0x8460ce8778841b 0x192071c03b01c5 0xec15440658076) (w 0x886166842c8427 0x1562115c41d0ab1 0xfec2ac41c18382 0x91e01d82628473)) (q (w 0x1562126c03b04b9 0xec2254255880a 0x96e01d844684b3 0x10920dec03b0379) (w 0xec2d8425d87d2 0x98e01d85c884c3 0x1562132c3e906dd 0xec33b42678d0a))) (q (q (w 0x9be1f4849c84d7 0x1d3a138c3e905dd 0xfa425042758076 0x9fe01d858084fb) (w 0x34a146c3e9087d 0xec04540d387d2 0xa261f482888117 0x1ada0e2c1c50ab1)) (q (w 0xfa40ab428f87d2 0x5ee01d817a82af 0x1b7a041c03b0105 0xec12442938076) (w 0x2361f4808c8493 0x242060c03b0181 0xfa400040918076 0xa6e1f486a08003))))))) (q (q (q (q (q (q (w 0x1ba011c3e90045 0xfa400d406f87d2 0xec00e401b8076 0xee1f48178803b) (w 0x5320bcc1850ab1 0xfa40f4414d87d2 0x7a61f48220830b 0x88628c82010261)) (q (w 0x1be40b1807d00d5 0x48431687430086 0xc32a839f0032 0x14fc0ee401980ba) (w 0x35c00c85ca8243 0x54414d8178853f 0x660ef829f0032 0x2dc14f85d50781))) (q (q (w 0xc3200cc60b0032 0x6403c85d100ae 0x54c3784019853e 0x154a02bc00300ae) (w 0x9c42b840798f76 0xebc12d40b7860e 0x8de19d823682a7 0x19210ac1d70429)) (q (w 0x1bb428340658556 0x44c0a48010853f 0x8763f7821c8293 0x982152c24f06a9) (w 0xffc13542618462 0xaa61e2851e84d7 0x4e2156c0d704dd 0x7fc13f413980ba)))) (q (q (q (w 0x3543748118855f 0x48c09581510012 0x932091c421055a 0x1c0c118824f0402) (w 0x242ad81510316 0xab42e781510272 0x48c21085190826 0xd5429141238a0e)) (q (w 0x80418780328273 0x1960d58064849b 0x15d2156c2970011 0x62c0e742b38aa2) (w 0x73e100824706aa 0x14fa05ec1130179 0x72089c7b907a6 0xffc12d401d82da))) (q (q (w 0xb0618985328573 0x189a079c0f30d29 0x135c34d42cb82aa 0xb36107879d00ba) (w 0x1a6c0c4822503ed 0x1e7416680f5041e 0x1a6c3ce82cd06c6 0x53c3364225841e)) (q (w 0x1e7434d820f044e 0x89405c85cd044a 0x1d0a0a7c69b0f3a 0x1a6c06b82ab04ca) (w 0x8ac02783710f3a 0xba027c2510a0e 0xbe3ce80b90842 0xbc3ce85cd0d35))))) (q (q (q (q (w 0x54434d402f809e 0x53c34d8359041e 0xbe1278519005e 0x3cc050404f83ba) (w 0x6e017801a8143 0x123401b80c90415 0xbc090414f80da 0x7760ff82ec8243)) (q (w 0x91a074c02f01d1 0xbc07541ff805e 0x79601781e481d7 0x79a058c02f0161) (w 0xbc17e41e7805e 0x8960178658841f 0x185a123c02f0ec9 0xbc019424f805e))) (q (q (w 0x39601780e48067 0xc82124c02f0491 0xbc3434251805e 0xb560178442859b) (w 0x932109c02f0425 0xbc09c424d805e 0x73e01781ce8273 0x56200ec02f0039)) (q (w 0x46c105402f882a 0x5660e582108237 0x13a0e5c125009d 0x62c0ff42d98af2) (w 0xb7e028804e85b7 0x6a0d6c0010359 0x13437b42e58f72 0xc2fa8742809b)))) (q (q (q (w 0x18409042e780c2 0x892090c0010842 0x6c0288103041a 0x105c08a81a503f2) (w 0x40c10682b885d3 0x6c000857900a2 0x28417485e5075e 0x105c398817f0242)) (q (w 0x49c002800304ca 0x3c173842100c2 0x4ec08c400f8456 0x13a081c187034a) (w 0x42408381350296 0x1ce408181af0202 0x151c2108187000a 0x400782d10846))) (q (q (w 0x97a090c1270456 0x15e209ac2d307ba 0x402780510ec6 0x8ac0c384210316) (w 0x4ee093800f05a2 0x7cc2cf83a10739 0x99409a813b0297 0x8ac2108417030e)) (q (w 0x3c09381890242 0x62409a814b01e6 0x99439c8103030e 0x48411584170842) (w 0x49c00782d1000a 0x105c05182c081e7 0x28e2a384c70a6a 0x49c00782db030d)))))) (q (q (q (q (q (w 0x135410485748207 0x28c08184170ec6 0x62c07980bf0166 0x49c00782d1030e) (w 0x44c34a81188147 0x98422b40bf8a7e 0xaf416983a10fda 0x6c03d80bf0576)) (q (w 0x62439c80a30842 0x3cc00b81870316 0x8ac093800f05a2 0x28e1e5801a801f) (w 0x2fe29c83c50aad 0x3ce2c885c7043d 0x131a081c2350449 0x44e2998315068e))) (q (q (w 0xb92090c7bf009d 0x2142834127883e 0x4d602a8506810b 0xaea09dc1a30a0d) (w 0x4b615f835d025a 0xc2c175828506cd 0x141a0a3c339028e 0x4cc283414b8e82)) (q (w 0x53e0a785068267 0x93a098c131009d 0x924283417f86e6 0x68e1058506830f) (w 0x155a039c0730a0d 0x1fb4027420b849a 0x5260ce8148841b 0x132a0cec2550c45)))) (q (q (q (w 0x146210fc55b059a 0x93611a8249854a 0xffc11a81530185 0x54e20f85268187) (w 0x54c06680330a55 0x54e0cc81fe8067 0x80420f87cb0609 0x1084294855b0a32)) (q (w 0xa34027424f83de 0xa1616a80c084ab 0xa9209cc6c30271 0xaa428a42b981da) (w 0xce019852e8553 0x141a160c7ab0ac9 0xb842b74195832a 0xb5613280a0859b))) (q (q (w 0x78c08c42db849e 0x1e401680610372 0x108c2a3855b0aa6 0x146413280d30e9a) (w 0x34e0e7855a80f3 0x1e616d824f00f2 0x93c0dcc6dd0035 0x78e12a807980f2)) (q (w 0x157212ac24f01de 0x74434042db80f2 0x6940fb804d012e 0x141c09480130422) (w 0x137c19a83cb0166 0x1b0c2aa821f03f2 0x1406e8103046e 0x93411a802d0006))))) (q (q (q (q (w 0x156c12780e705b6 0x154c294825503c6 0x13636e804e8027 0x4c03c828d049e) (w 0xda4306825e8027 0xa24364804f00f6 0x4c12782650766 0x25e32e80c680f3)) (q (w 0x93c02680790ab9 0x1e6107804d8002 0xec2059c43d0185 0x96c131829d02ba) (w 0xffc1e7843d0ec6 0x8140268529046a 0x14a4081855b040e 0x15ba061c04d0ab6))) (q (q (w 0x37621e856b04a2 0x3c2073c43d0419 0xf0c26787630212 0x40c06e82090aae) (w 0x30c06e80e700f2 0x4e1278013009a 0x884328404d8ae2 0x4c29482190456)) (q (w 0x54c2564079809e 0x167c15f839c8187 0xe7206ec02d032e 0x39e1d985ab0516) (w 0x8ac07485710f95 0x141a03cc0790026 0x99c3ac40f182ee 0x11c123412980f6)))) (q (q (w 0x5761008518808f 0x57402381cf0a35 0x151c009822b0766 0xa440574047809a) (w 0x99c09486490d76 0x93c023804d8766 0x156c36e80790026 0x11e2ae824f00f2)) (q (w 0x4c2ad822b0499 0x156a009c529008e 0x11e1f9855d07fe 0x150a03cc7bf0035) (w 0x1bc2057c56f078a 0x74a094c2bd0dea 0x2ac2d700aa 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1007731),(6,569517707961641409315949715604),(7,123707340480647),(8,8486322025807343861928),(9,16644522015),(10,102816082485383),(12,118210050777247),(13,942190),(14,131956831371311),(17,1134990677236408344),(18,8188182575),(20,15167774859),(22,1035928528602734689),(23,136904298930383),(24,1139547611097301070),(25,614090803558130164737588019258),(26,14027415695),(29,76473708761167726321467507),(30,963870386419859479),(31,139104395854000),(33,129757540212911),(34,69521536626561229226360967),(35,9298275972935129514034),(36,6899906538516784431238),(37,932345739924988055),(38,76473708761179824371679343),(39,999534),(40,1035941176476033082),(41,103366643671179),(42,8892262988718240293009),(43,1035927981598695563),(44,6936818032266620067982),(45,8486434621845811880075),(50,13893034094),(53,8744698040578771058832),(54,47832447049742),(55,9334894774494520754291),(56,6936818038314202529935),(57,1121528812326428718),(58,1085495068646383831),(59,9150670551779957727439),(60,131955220701231),(61,1139537164663234671),(63,34456525915544701768908806),(65,1116992772810178607),(66,1085481321059459118),(67,103366643605651),(68,134702389682331),(69,1117019163707097185),(70,6899902026121064046707),(71,819742001720664094),(72,83569393983568),(73,102265050619931),(75,68009604453651418717520008),(77,65289853400927223210492040),(78,1017926778034184361),(80,139104396001486),(81,7718363183),(85,4612235521360111566877),(87,1117024662808625263),(88,491576),(89,8892267460978094792763),(91,8154433776309922652310),(93,968387730009702535),(94,1035927981665935533),(95,16107815023),(96,66526963794007),(97,837748703111888952),(98,102816753819818),(101,10201014327),(102,1116994974383554617),(105,139104865886263),(109,932332544376094855),(110,41210956514424091527693804407192559703),(112,10603692088),(113,8188182587),(114,136351656902704),(115,9335169526511208890567),(116,2080587798),(117,2080587790),(118,138550948626493),(119,15436726383),(120,932345739991900206),(121,433321935118029937529722388506),(129,68727597391928),(135,467997858884264306003884032134),(136,932341341542989970),(137,74960263689513350329745463),(141,7342646410684658729098),(144,131955220758575),(145,8523238029752802369582),(146,2039931),(147,118211325354031),(148,69520872489714885332385934),(150,62567150477274290288467990),(151,8597218666330316988586),(152,983150),(153,102815679758382),(154,113809185431598),(156,9297978734809967198268),(157,132503030603822),(159,139104395853993),(160,8188125231),(161,126997284249623),(163,15053106167432971214870),(164,8892366574258851537069),(165,842268248410013742),(166,1139513521807401075),(167,842220962765455391),(169,7583760401),(171,9335137992517120278643),(172,132506654728365),(175,1121528812729393357),(176,9187564032779678744752),(177,130303873360014),(179,123160135016604),(181,97318255845422),(184,34760712756848120325087279),(188,6899870498173819601010),(189,3959881757),(190,1135020366264647741),(191,36574101684445491195469849),(192,8338775100862745526428),(194,626470506145549898690776653939),(195,12549816366),(198,213308745850927),(199,123709890822301),(201,1013424829015400495),(202,74962293209700666021363758),(203,66526963753040),(205,113812004331655),(206,9335156015710917484658),(207,9297708518832325017650),(208,114363102060679),(209,102814673125422),(211,1085494517682217105),(213,1499259),(214,7718166575),(215,131953543487632),(219,4464621029226963460151),(220,16108011635),(221,1135039062660849834),(222,6510313552),(223,1135039062660833455),(224,102816485367922),(225,8892398120348641968299),(226,842273747041992818),(227,842266599142613106),(228,9335137989767468531856),(229,2039918),(231,139104395141175),(234,1117016414861123641),(236,3691380761),(238,517946396431867929),(240,11878719513),(242,30790016876566),(243,30239925518358),(244,5111781300643850835637586866323512),(245,72846525437937515333279914),(246,1121528813467541680),(247,1892466),(248,2039922),(249,1085491219147604110),(250,16443531378),(255,458800),(257,770182610516664370),(261,8854986661062087729207),(263,8389550190),(264,132502896615590),(265,126457662619695),(266,1116996623853338792),(269,549472143847866410),(270,5829873752060033720375),(272,12214820921),(274,8120664120),(275,842273747041992855),(277,1499250),(284,15235178610),(288,103916399558813),(291,1085497266528002104),(292,12214804540),(295,136354945515551),(297,1085468127255675049),(299,66528037232687),(300,563017030879117372),(301,563017031416119356),(302,1117019165787865203),(304,12684058672),(306,15436898419),(307,1139540463198052466),(309,4612231017210057252889),(311,6899902034917157068915),(312,121510196109427),(313,1139543210903175344),(314,508963937866612783),(315,517946396431851546),(317,1040445877024571527),(318,1139547057717354611),(319,3758481425),(321,4464630027627574779929),(322,4612240027708518228024),(323,132506990485703),(326,138550948356211),(327,6936818044912748806259),(329,53332153073689),(332,121509860958346),(333,6899902032168378056819),(335,103366643630126),(337,15168282794),(338,8120664119),(339,14831853656),(340,1080977172481302582),(342,113813077770374),(343,30239724085265),(345,9298276029016866521177),(347,9150666047622251733039),(348,1135009371148722231),(352,9298167885993041420343),(353,124258371461259),(355,9335169526511208825020),(357,1139543212044017803),(358,1117024657171480623),(360,102816082608270),(362,1139543212312608883),(364,1135033563760001146),(366,102816283877515),(367,1035941176476123194),(369,1040445325121503367),(370,126457662562351),(376,2080555022),(378,1139540460647653546),(381,1013429227600077003),(384,32437673631766),(385,7718420539),(386,517946396499173398),(397,1139543212044017839),(398,25840603807761),(407,136903761952921),(408,9335169526510806311126),(411,8389091384),(422,138553297805468),(423,436896997308817433),(424,103915594293390),(429,8486344547104015368326),(434,103366643810350),(444,1139543210433405103),(450,124807925784691),(462,9150670557827942711496),(468,1013431426086387854),(479,1085494515534741673),(489,132503030800430),(490,124258706907275),(503,16712040618),(510,1121523865061097589),(535,1117005969499996217),(577,224853617901608),(579,3187043),(582,47832447049754),(583,66524144853009),(588,68725986779184),(597,1116992772810154000),(601,96218677321870),(610,136351656902713),(629,6936818045460759527558),(644,1117015867252736089),(656,139102114128042),(696,1761394),(703,131956831797359),(705,9150621011629736509529),(716,1080949679992578107),(726,139104396001482),(727,76170628643448889009602715),(730,102814874558598),(742,102815008776326),(746,932341340804694166),(753,1035930179346415677),(757,2040035),(762,1859767),(763,102265051635847),(764,833263249520951440),(767,126456051392551),(768,15167873163),(770,118208171532426),(774,1085491220020134095),(783,136349642858551),(785,132505379938511),(786,8120623152),(787,139104396001450),(790,102816149790862),(791,139100906021032),(792,4501523500931586908202),(794,131951059410991),(795,139104597450972),(796,932336942758183047),(800,136904298930380),(804,132506252378321),(810,1859799),(814,123709622419609),(818,114363102093451),(821,139103389212877),(823,1139544860908806301),(837,792729753094414482),(840,4381495706021261461097490666356870),(842,139104395952309),(857,139102986395821),(868,139104395927756),(877,102816284008602),(878,16108011631),(884,102816485294234),(888,8486322025257252274310),(892,936862535235526815),(896,1040428282691272873),(897,103366643761299),(901,1135011021960085660),(902,1135011021960126620),(905,7583760431),(912,87421443301514),(913,1040445877024710791),(915,138548934877277),(918,1035947225669755014),(922,101716571013289),(925,139103389049005),(929,1017926778034184330),(931,138553498763357),(932,132503232192687),(933,1139540462124204220),(939,6510313560),(945,8389091376),(947,15235178663),(948,4612235524110098858013),(952,1085481323139948679),(955,711654513434615946),(957,7600770212331275804806),(959,842273747645841542),(960,86871888846983),(962,7490224873471770607772),(968,9298001285247925452954),(978,11879292987),(980,132505044361386),(981,68727597391927),(982,1139543212379472041),(986,1085495068646301872),(988,126457662529583),(992,8265136755452319170704),(994,1134993971475775518),(996,16912957563),(999,544988884917157919),(1007,131953677680751),(1008,15435948079),(1013,8707800065326412341423),(1014,1080990366889271354),(1016,1117024664419237999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x1fa0aec17f069d 0x1040f381e5039a 0x11a010c021023a 0x160a020c1b50002) (w 0xa0c2ba4047883e 0x11c284407f89aa 0x47608f8506808f 0x141a08fc1510a0d)) (q (w 0x4ac283406180c2 0x17602e85068257 0x141a034c16d00d1 0x5b40d441518306) (w 0x5fe0c4850682ef 0x141a0c1c16d0afd 0x5b42fc406380c6 0x58e0b185068313))) (q (q (w 0x141a0d2c3510a0d 0x1bc428341a98966 0x7461378506839b 0x141a0e9c7010a0d) (w 0x1a2c28341e38e92 0x81639a850683cf 0x141a103c7430a0d 0x1754283420985a2)) (q (w 0x86637c8506841b 0x141a10fc7eb0a0d 0x5b4087423784a6 0x1260248506821f) (w 0x141a097c12f0a0d 0x1b6c28341818302 0x10e0218506849b 0x141a128c31b0a0d)))) (q (q (q (w 0x44283425387aa 0x9561bc85068023 0x141a12fc3bf0a0d 0x18b4283426385c6) (w 0x12e025850684df 0x141a04ec09d0a0d 0x46c28341118222 0x7260b681c88237)) (q (w 0xea0acc1590a0d 0x5e4283403b82da 0x16e02d850682f3 0x141a0dfc1bf0a0d) (w 0x5342834015802a 0x6160c28506829b 0x141a0f5c1eb0a0d 0x52428342118422))) (q (q (w 0x15e02b85068293 0x141a00cc0190a0d 0x2f4283428386b6 0x5b60b687de817b) (w 0x141a007c00f0a0d 0x4a4283405580aa 0x3ce07985068253 0x6e2144c01309e5)) (q (w 0x155a0dcc55b039e 0x15c42a38555036e 0x4c20dbc5530372 0x862098c1b70fe2) (w 0x73c09840e781ce 0x32407941318ab6 0x6d40318605041a 0x5ec27440f38a6a))))) (q (q (q (q (w 0x4b406041b78402 0x3dc26a80a50526 0x18c0798547036e 0x57426a40f38a6a) (w 0x15c42a381b701ee 0x4c429a856d01e6 0x13c0ef828900ae 0x3cc3d5852881e7)) (q (w 0x4b60a0856c81e7 0x4b43d581410a59 0x4c43e4813101e6 0x1eac09882d901e7) (w 0x4c43e480f305be 0x3cc160852a81e7 0x39a079c55b0262 0x1fb4028812d85a6))) (q (q (w 0x14614480f3009e 0xf0c07d817b09c9 0x178c15241318402 0xb52098c13101f6) (w 0x13c098804d025a 0x13614480f300a2 0x1ee408082d30391 0x134027807b0306)) (q (w 0xae2026c28901e6 0x3cc144804d01f6 0x146061852e809b 0x166411981530949) (w 0x3ec08080510162 0x14610080f30512 0x8841338649048d 0x77c02883b30002)))) (q (q (q (w 0x1343e4804d01e6 0x1460e5804d8ab6 0x19ac018407b8dba 0x87c1f240b18556) (w 0x30e1da82c9052a 0xaea079c4150099 0xafc1f783e502d6 0x4b612c81bd075e)) (q (w 0xe9c12d81eb07f9 0x120c318814502b6 0xcbc006812d028e 0x154c26f84cb0132) (w 0xc0413480c304ca 0x7f40fc81dd046a 0x151c053830503f6 0x582006c4f303be))) (q (q (w 0x4942ae800d0f4a 0x30c29482650162 0x1f84079804d00f6 0x80c0e6400d80a2) (w 0x3dc390820d0bee 0x49411a83370196 0x15740da805700c6 0x2c400681df0a52)) (q (w 0x36026807b04ca 0x8d410d816f0931 0x14b42af856d036a 0x994058800d0796) (w 0x144026807b024a 0x152006c04d03e2 0x7840f640518276 0x24c082818f098e)))))) (q (q (q (q (q (w 0x151c27780a701d2 0x1e940f64055882a 0x157411a821d031e 0x1904306803100aa) (w 0x1ec00682ab0186 0x17dc06d4055809a 0x105414040938342 0x3ec10c834d0126)) (q (w 0x183401882d300aa 0x13415580c30c82 0x1340f8807b001a 0x1563f0804e801b) (w 0x36006804d024a 0x13409280ef009d 0x4019400d801a 0x154c105855a8067))) (q (q (w 0x3401985470882 0xce006841f03be 0x13ca026c41f0019 0x39203dc00d049e) (w 0x3fc08084ad0332 0xcc03d852f03be 0x12fc06482768127 0xc1404f80a5041a)) (q (w 0xc0c07d80bf01fe 0x26407f861e8133 0x151c019807b0126 0x73c27f4033809a) (w 0x77c27e808f0206 0xcc006824f09de 0x14ac07b8112809b 0x3b405584d880f7)))) (q (q (q (w 0x14d41ff807b051a 0xcc2958533039e 0x40c07b807e80f7 0x73c20f85470402) (w 0x2660e782b880ff 0x1ec019800d00fe 0x13203dc55b009a 0xca03fc07b01f6)) (q (w 0x89204fc533039e 0x33403f809f01da 0x26203fc1df0a66 0xcc026807b01f6) (w 0x77c0ea817a8067 0x1fc07d803309ce 0x38a019c07b009a 0x80422081ff02e2))) (q (q (w 0xb34049804d8066 0x34c04984410066 0x121c0c6876280f7 0x1fc1b6804080ff) (w 0x1342ba833703f6 0x341b8852900f6 0x40401d40338066 0x7bc006404185a6)) (q (w 0x3600684130066 0x13a019c18b01c9 0x3428c404d8356 0x3203dc421001b) (w 0x13603d86dd009a 0xb403083b301b9 0x3c40c587c509fa 0x134211802d0a8e))))) (q (q (q (q (w 0x4c27784fd001a 0x1ee1698184805b 0xb4c03d80b309fd 0x13f4277802d09ea) (w 0x4e006804d0026 0x4a016c095018d 0xb1a009c00d082e 0x14a4167818b04c2)) (q (w 0x341d980e7032a 0x1ee026801300c6 0x1fe006808b0aa5 0x3c40c587630ab9) (w 0x3403d852900fe 0xa0413485ae80ff 0x86414a84230e5a 0x1fc169800f03e6))) (q (q (w 0x34026804b041a 0x105c03d801300c6 0x1084006822b001a 0x1940064013801a) (w 0x3421080130fc2 0xaac0af80308027 0x108400980ee8097 0x34115801b001a)) (q (w 0x32009c217001b 0x8fc006404d8382 0x1fe11e800c80f7 0x32049c1550019) (w 0x35c0064095823e 0x27e067800c8133 0x32055c0d50019 0x8a400640b181a2)))) (q (q (q (w 0x2fe116800c8167 0x32061c2450019 0x90c00640c7845e 0x336111800c8197) (w 0x32067c6b30019 0x1c0c00640d1838e 0x3560e8800c81a7 0x3206bc2070019)) (q (w 0x82400640dd84fa 0x39e0a5800c81c7 0x32062c0c50019 0x1e140064087810e) (w 0x3be120800c81db 0x32078c10f0019 0x13ac00640498092 0x40e2e6800c81e7))) (q (q (w 0x32087c5b50019 0xb0c00641138f22 0x4960e2800c823f 0x32096c28f0019) (w 0xa7c00641318302 0x51616e800c8283 0x320a3c24d0019 0xbd4006414b844e)) (q (w 0x10e021800c82a7 0x320aac2510019 0x954006415b86ca 0x4ce099800c82bb) (w 0x320afc1870019 0x14c006408d811a 0x586317800c80a7 0x320b5c73b0019))))))) (q (q (q (q (q (q (w 0x164006416f84de 0x5c614d800c80b3 0x32037c06f0019 0x1c4006409d813a) (w 0x46e08d800c80e3 0x320bdc66f0019 0x16c006417982f2 0x6060df800c80b7)) (q (w 0x320c1c19b0019 0x5340064015802a 0x616374800c829b 0x320a4c1490019) (w 0x48c00640198032 0x61e3bf800c8247 0x320c6c2830019 0xb2c006418f8346))) (q (q (w 0x360a7800c832b 0x462009c0130041 0x39e07380218352 0x39a0a7c2390139) (w 0x3440c2800900c2 0x39e11c818081a3 0x5aa0afc20102bd 0x2cc02681190472)) (q (w 0x63409987810186 0x5ae06480eb006e 0x35a0ccc2310491 0x1894276419b8c02) (w 0x6d600685468347 0x35a0dbc6550301 0x43a06ac19b01aa 0x63a00ac777002a)))) (q (q (q (w 0x3a417880c9006e 0x8401a813e81d3 0xecc0ae81530232 0x57c28c413f812a) (w 0x34279415d8ab6 0x57420a85470a32 0x35613280d4801b 0x22a0dcc1830115)) (q (w 0xe0dc80d70006 0x8ac00682650aa6 0x360068417001a 0x63a00cc01904b9) (w 0x17602b817900ba 0x1d1c2a980c10ab5 0x8ac132800281af 0x63a001c15d0aa6))) (q (q (w 0x35402e415d80c6 0x5e6006815d82ba 0x9941d3816300d5 0x7c40b78133012a) (w 0x46c0b7821900fa 0x5e404c800300c6 0x3540f8400d801a 0xc20b800d0006)) (q (w 0xda417d825c8007 0x4bc3da400d889e 0x340c081e300d7 0xeb40218185006a) (w 0x25406a818f0282 0x13f203ec00304ca 0xa4068412f8346 0x32c08c8239013a))))) (q (q (q (q (w 0x63c05f80c7030a 0x1f404a80c701ce 0x2fe02d80d0813b 0x2740f1814f0021) (w 0x2540c280c7017e 0x9e415d407d80fa 0x41c0d8406180c2 0x6340d4816f0f02)) (q (w 0xda41a28130813b 0xbec04e8035001a 0xeb40c0814d04ba 0xc1a006c2650086) (w 0x9c406f82b50eee 0x18403a8077039a 0x3416981eb04ba 0x99400183ad0086))) (q (q (w 0x35404a807d00b6 0x4f409b8150801b 0x2241a2817a806b 0x18606980b301b2) (w 0x8c40b5808f01c1 0x3403e800300c2 0x1d604a855b00b6 0x85414a865d0135)) (q (w 0xf400580450232 0x6a409480e3034a 0x3ac01b81b7031a 0x254064800301d2) (w 0x16c03e8075002a 0x560d7824a8017 0x3400582390165 0x13cc03a8181012a)))) (q (q (q (w 0x18341a6801e8017 0x1ddc085865d012e 0x2cc03f81db0f02 0x78c1e9804d018a) (w 0x4fc3d4805100d6 0xc04a800b0292 0x2e02d800d00fa 0x19c08484c501c1)) (q (w 0x5843c08133004e 0x8e405982310186 0x66c04a800d0006 0x15c2005c00b00fa) (w 0x454125400d801a 0x56c0f380110162 0x4ba008c095017a 0x440c58519036a))) (q (q (w 0x2e03e800b001a 0x36158844f06d1 0x182008c18f0282 0xeec008809d001a) (w 0x3540c082970c82 0x2541d682a30086 0x3613280030016 0x46006826502a9)) (q (w 0x254035818503c5 0x3b40eb8118803f 0x183419f82f70876 0xbc00f85af03d6) (w 0x2541d682a30086 0xc00582d300e6 0x44006814904ca 0x2e00581f101aa)))))) (q (q (q (q (q (w 0x1d9c059400d8032 0x6c406781a50302 0x5bc10c83a905a6 0x25408d80e30266) (w 0x132a008c10100c6 0x79c0c580ff03b2 0x25428c805d0156 0x36006800b0006)) (q (w 0x66a00cc15d0015 0x15c2f580190022 0x2e001800d0016 0x46408e820503ed) (w 0x2cc061807b0eee 0xd34348400d812a 0x4641b48081018a 0x1974084877701b2))) (q (q (w 0x42a008c2d3020a 0x8dc008808501de 0x2cc0b4800d0302 0xa8c12981870092) (w 0x3c11582650086 0x3604a800b0006 0x4940c382650051 0xc007818f028e)) (q (w 0x8aa00cc0950016 0x34005819b04ca 0x3c004400d8032 0xc00c80ab0132) (w 0x156a001c00d0016 0x542005c1410332 0x3e0b2800d8706 0x30200cc7470271)))) (q (q (q (w 0x4d4086401f8e8e 0x1bc087807b0042 0x25400182630016 0x4441c282bc8053) (w 0x4c4069807101da 0xa404b80e4805f 0x243bb818b0102 0x9c0e98205006a)) (q (w 0x148403d80210232 0x98c087802f00de 0x8604a800b0006 0x54409a81650029) (w 0x840dd838302fe 0xc131810f005e 0x2ba00ac0950016 0x402782a902be))) (q (q (w 0xe0c0714015802a 0x9e037813e8043 0xa60018263021d 0x56433280110215) (w 0x1ea4042825f05a6 0x2c04a800304c6 0xa401782310032 0x54005855b004e)) (q (w 0x54c08c4011812a 0x66a00cc06f0766 0x2c04a8011001a 0x1dec010400d8006) (w 0x440cd800d0276 0x3600a80030016 0x2cc0d98001033d 0x8442ad811900fe))))) (q (q (q (q (w 0x64006812b0f02 0x2c008819b06d6 0xc04a801504be 0xc210800303de) (w 0x7ba005c0030826 0x3c096400d8246 0x254091806f0302 0xc0f780030016)) (q (w 0x3c08b800c801f 0x48a006c00b0006 0x34005800302b2 0xc210800303de) (w 0x4005c0550007 0x3e0dd812c801b 0x2dc04381a10559 0x9b4311825d050e))) (q (q (w 0xa6417b80310d92 0x33422b84530542 0x189c1d981950b5a 0x50c178401184ca) (w 0x9cc03d8118802b 0xa00cc7ad007e 0x32010c0010242 0x5d40f24027883e)) (q (w 0x32014c61f009e 0xf1c2ab4015802a 0x156a017c0030036 0x12c2018c5530f9e) (w 0x104c01880290212 0x5cc0138547014e 0xc00a80390036 0x1464279800d0002)))) (q (q (q (w 0x89200ac421001b 0x6b4001402982fa 0xc405085448063 0x83c00a82650042) (w 0x19400180150f72 0xa5c08f400d801a 0xf2c00a85548043 0x84a006c003001a)) (q (w 0x5600180010826 0xc6006808d0011 0x20a01ac5f50141 0x9ec3a582d70462) (w 0xc00883b30096 0x3402f87710556 0x10bc0e781e88023 0x108420985430a2a))) (q (q (w 0x150c20f8537061e 0x14ec3dc802f0826 0xde001801b079a 0x62409e802d0c45) (w 0x3f400c803b02ee 0x6c1e580470152 0x104c06e80370006 0x20a00cc02f001a)) (q (w 0x115c08c8231034e 0x6415383b30d2a 0x104c001803701ba 0x73c2b14019805e) (w 0x104c19880190a36 0x8ec0414019805e 0xc3c15980fd09ce 0x1c9c3ab8547008e)))))))) (q (q (q (q (q (q (w 0x131413f84b0805b 0xf2c01680f901ee 0x1d1c3b484e0805b 0x159413584cd01ee) (w 0x64016851b0ac6 0x6c230800d0826 0xc42aa85470006 0x9c001801b0796)) (q (w 0x1084045855e8033 0xc00d83cb082e 0x2b404840198032 0xafc05d85530a8e) (w 0x3400c80db0342 0x40c0064019806e 0x107c0c18010805b 0x640178037005a))) (q (q (w 0x104c20f854701ae 0x15540068019013e 0x4600d80030796 0x150a00cc00d0202) (w 0x104c217802d844a 0x8c400d83cd0f72 0x23400c806900b2 0xbe00680030062)) (q (w 0xd4018c16d009d 0x3d201ac0010006 0x5a41d5802b0296 0x24c0a280530e16) (w 0xae00680350012 0x1c05a806901e9 0xc01780190056 0x4400680fb001a)))) (q (q (q (w 0x3c1db870a800f 0x614063812d074e 0xc025803a801f 0x133a00cc01105a6) (w 0x104c28e84b5055e 0xdec3da402b8006 0x31c096800f0e1a 0xdf40e1400f830a)) (q (w 0xcc16987b507ca 0x64015825d001e 0x6c1e583c70aae 0x1c0808003004e) (w 0x4407d800d0022 0x1084132400f801a 0x10401840198042 0x3ec05a80f10226))) (q (q (w 0x640c380f30012 0x1c00781ab082e 0x1e008800d0006 0x3400180bb024d) (w 0xabc25e400f800e 0x6621e80230a46 0x40d082d30039 0xc209801501b6)) (q (w 0x56008800d000e 0x402783cd0059 0xecc0ab84570462 0x4400a84c500f2) (w 0x64027401b8006 0xf3401485428033 0xc07d801b0032 0x5426280110202))))) (q (q (q (q (w 0x9d42ab4019801a 0xe8c12e83890716 0xaf415f82d30326 0x18e406d80170342) (w 0xc0b8801900be 0x1c0028011001a 0xb92002c015001e 0x1405c80db0842)) (q (w 0x3fc001800d000e 0x40c002c011001a 0x40124007801a 0x41e685388003) (w 0x60c07240018006 0xaa007c1010c6a 0x40400184170146 0x2200ac00d0022))) (q (q (w 0x2640088003001e 0x400680050156 0x60c12e4005802a 0x17c39182bb04f2) (w 0xb4c00a800d000e 0x3fc0008011000a 0x7c4000c00d0022 0x1e000822a800b)) (q (w 0x7ba004c0010ae1 0x2940f2400d8002 0x131400185ff0996 0x14004800d0a8e) (w 0x3e000822b0a32 0x400180130919 0x159c2a3806d014e 0x427c85710a3e)))) (q (q (q (w 0xc12b855a8023 0x1400680110a32 0x142ad4011800e 0x4c0e785188027) (w 0xa142ae40118022 0x154c2ad85190402 0x3400485470016 0x1e00380050022)) (q (w 0x29c084831d0961 0x3c00180090a8e 0x4ba005c519000e 0x4242538191000a) (w 0xc0058007001e 0x3a003c0010456 0x3a005c00701fa 0x65c2ad401181ee))) (q (q (w 0xb1425587128027 0xadc28d40138026 0x2c00485470026 0x15ba009c003000a) (w 0x4c28f84b7091e 0x1600280030016 0x18dc0b387c10739 0x441d980a103ea)) (q (w 0x4e003800103e2 0x242a380f701ad 0x3c00081f10026 0x340058005000e) (w 0x18dc0ce81c88027 0xa00ac0010006 0x59c16382310106 0x7c4008800b002a)))))) (q (w 0x140098001000e 0x4400f4003801a 0x40f8855b0aa6 0x1c00180090a8e) (w 0x8ac003800f01fe 0x2 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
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
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h45 h80 h95 h96 h109 h117 h123 h128 h136
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u97 := (R (R Z4084 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u32 Z1401 32),Z2968,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z437 65),(R Z1796 u97 97),Z3325,(R u65 Z437 65)⟩,⟨(R u80 Z812 80),(R (R Z2191 u59 59) u171 171),Z4018,(R u80 Z812 80)⟩,⟨Z1167,(R u123 Z2634 123),Z1167,Z1167⟩⟩,⟨⟨(R u1 Z205 1),Z1478,(R u127 (R u123 Z3062 123) 127),(R u1 Z205 1)⟩,⟨Z518,(R u98 Z1936 98),Z3854,Z518⟩,⟨Z949,Z2256,Z4048,Z949⟩,⟨Z1215,(R u117 Z2736 117),Z1215,Z1215⟩⟩,⟨⟨Z317,Z1534,(R u63 Z3137 63),Z317⟩,⟨Z562,Z2019,Z3919,Z562⟩,⟨(R u82 Z1011 82),Z2369,Z4111,(R u82 Z1011 82)⟩,⟨Z1268,(R Z2805 u114 114),Z1268,Z1268⟩⟩,⟨⟨Z345,(R (R u32 (R Z1630 u16 16) 32) u160 160),(R u63 Z3238 63),Z345⟩,⟨Z704,Z2057,Z3952,Z704⟩,⟨(R u82 Z1107 82),(R (R Z2459 u16 16) u176 176),Z4137,(R u82 Z1107 82)⟩,⟨(R (R Z1363 u59 59) u155 155),(R (R Z2906 u119 119) u128 128),(R (R Z1363 u59 59) u155 155),(R (R Z1363 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u32 Z1413 32),Z3003,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z449 65),(R u98 Z1827 98),Z3495,(R u65 Z449 65)⟩,⟨(R u80 Z821 80),Z2223,Z4025,(R u80 Z821 80)⟩,⟨(R (R Z1181 u95 95) u119 119),(R Z2643 u119 119),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1495 u95 95) u125 125),(R (R Z3092 u59 59) u188 188),(R u65 Z232 65)⟩,⟨Z539,(R u98 Z1948 98),Z3900,Z539⟩,⟨Z961,Z2265,(R (R Z4055 u45 45) u109 109),Z961⟩,⟨(R Z1229 u96 96),(R (R u117 Z2749 117) u119 119),(R Z1229 u96 96),(R Z1229 u96 96)⟩⟩,⟨⟨Z330,(R Z1548 u96 96),(R Z3200 u190 190),Z330⟩,⟨Z618,Z2040,Z3929,Z618⟩,⟨Z1051,Z2375,Z4115,Z1051⟩,⟨(R Z1285 u81 81),(R u63 Z2823 63),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z349,(R u98 Z1736 98),(R u63 Z3245 63),Z349⟩,⟨(R (R Z747 u16 16) u143 143),(R (R Z2111 u97 97) u109 109),Z3960,(R (R Z747 u16 16) u143 143)⟩,⟨(R u82 Z1120 82),(R (R Z2482 u111 111) u128 128),Z4155,(R u82 Z1120 82)⟩,⟨Z1369,Z2912,Z1369,Z1369⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1436,(R u127 (R u123 Z3045 123) 127),(R u65 Z126 65)⟩,⟨Z486,(R u98 Z1839 98),Z3637,Z486⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2230,Z4033,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1190 32),Z2679,(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u65 Z239 65),Z1500,(R u123 Z3099 123),(R u65 Z239 65)⟩,⟨Z545,Z1988,(R (R Z3908 u45 45) u109 109),Z545⟩,⟨(R Z969 u81 81),Z2270,Z4062,(R Z969 u81 81)⟩,⟨(R Z1234 u96 96),(R (R Z2776 u50 50) u53 53),(R Z1234 u96 96),(R Z1234 u96 96)⟩⟩,⟨⟨Z334,(R u63 (R u32 Z1562 32) 63),(R (R Z3224 u125 125) u128 128),Z334⟩,⟨Z650,Z2044,Z3937,Z650⟩,⟨(R u117 Z1064 117),(R u63 Z2390 63),Z4123,(R u117 Z1064 117)⟩,⟨(R u82 Z1319 82),Z2869,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z353,Z1763,(R u63 Z3266 63),Z353⟩,⟨(R u80 Z752 80),(R u98 Z2151 98),Z3970,(R u80 Z752 80)⟩,⟨Z1136,Z2594,Z4165,Z1136⟩,⟨(R u123 Z1382 123),Z2930,(R u123 Z1382 123),(R u123 Z1382 123)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1457,(R u127 (R u123 Z3055 123) 127),(R u65 Z130 65)⟩,⟨Z498,(R (R Z1900 u97 97) u109 109),Z3756,Z498⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2250,(R (R Z4040 u45 45) u109 109),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u32 Z1202 32),Z2692,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨Z308,(R u32 Z1514 32),Z3111,Z308⟩,⟨Z555,(R (R Z2008 u111 111) u119 119),Z3915,Z555⟩,⟨(R u82 Z1000 82),Z2343,(R (R Z4104 u45 45) u109 109),(R u82 Z1000 82)⟩,⟨(R Z1260 u17 17),(R u117 Z2787 117),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z341,(R u63 Z1572 63),(R u63 Z3232 63),Z341⟩,⟨(R Z666 u109 109),Z2051,Z3945,(R Z666 u109 109)⟩,⟨Z1076,(R u63 Z2402 63),(R (R Z4130 u45 45) u109 109),Z1076⟩,⟨(R u82 Z1329 82),Z2897,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z395,Z1790,(R u63 (R u32 Z3271 32) 63),Z395⟩,⟨(R u80 Z805 80),(R u98 Z2161 98),Z3977,(R u80 Z805 80)⟩,⟨(R Z1153 u151 151),(R (R Z2620 u59 59) u179 179),(R Z1153 u151 151),(R Z1153 u151 151)⟩,⟨Z1394,(R u123 Z2942 123),Z1394,Z1394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1404,Z2969,(R u65 Z24 65)⟩,⟨(R u65 Z440 65),Z1799,Z3328,(R u65 Z440 65)⟩,⟨(R u80 Z814 80),(R (R Z2195 u59 59) u171 171),Z4022,(R u80 Z814 80)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u123 Z2635 123),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z206 1),Z1481,(R u127 (R u123 Z3063 123) 127),(R u1 Z206 1)⟩,⟨Z519,(R u98 Z1937 98),Z3866,Z519⟩,⟨Z950,Z2258,Z4049,Z950⟩,⟨Z1218,(R u117 Z2745 117),Z1218,Z1218⟩⟩,⟨⟨Z320,Z1535,Z3187,Z320⟩,⟨Z565,Z2020,Z3922,Z565⟩,⟨Z1021,Z2370,Z4112,Z1021⟩,⟨Z1273,(R u63 Z2811 63),Z1273,Z1273⟩⟩,⟨⟨Z346,(R (R u32 (R Z1631 u16 16) 32) u160 160),(R u63 Z3239 63),Z346⟩,⟨(R u80 Z713 80),Z2059,Z3955,(R u80 Z713 80)⟩,⟨(R u82 Z1109 82),(R (R Z2460 u16 16) u176 176),Z4139,(R u82 Z1109 82)⟩,⟨(R (R Z1364 u59 59) u155 155),(R (R Z2907 u119 119) u128 128),(R (R Z1364 u59 59) u155 155),(R (R Z1364 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1423,Z3004,(R u65 Z117 65)⟩,⟨(R u65 Z450 65),(R u98 Z1828 98),Z3496,(R u65 Z450 65)⟩,⟨(R (R u80 Z824 80) u96 96),Z2224,Z4028,(R (R u80 Z824 80) u96 96)⟩,⟨Z1182,Z2647,Z1182,Z1182⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1496 u95 95) u125 125),(R (R Z3093 u59 59) u188 188),(R u65 Z233 65)⟩,⟨Z541,Z1958,Z3901,Z541⟩,⟨Z962,Z2266,Z4056,Z962⟩,⟨(R Z1230 u96 96),(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨Z331,(R Z1552 u96 96),(R Z3201 u190 190),Z331⟩,⟨Z621,Z2041,(R (R Z3930 u45 45) u109 109),Z621⟩,⟨(R u117 Z1053 117),(R Z2377 u109 109),Z4118,(R u117 Z1053 117)⟩,⟨(R Z1286 u81 81),(R u63 Z2824 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z350,(R u98 Z1739 98),(R u63 Z3246 63),Z350⟩,⟨(R (R Z748 u16 16) u143 143),(R (R Z2115 u97 97) u109 109),Z3963,(R (R Z748 u16 16) u143 143)⟩,⟨Z1126,Z2488,Z4156,Z1126⟩,⟨(R u123 Z1371 123),Z2918,(R u123 Z1371 123),(R u123 Z1371 123)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1440,(R u127 (R u123 Z3049 123) 127),(R u65 Z127 65)⟩,⟨Z488,(R u98 Z1841 98),Z3641,Z488⟩,⟨(R u82 Z906 82),Z2233,Z4034,(R u82 Z906 82)⟩,⟨(R u32 Z1191 32),Z2680,(R u32 Z1191 32),(R u32 Z1191 32)⟩⟩,⟨⟨Z244,(R u32 Z1503 32),(R u123 Z3100 123),Z244⟩,⟨Z546,Z1991,Z3909,Z546⟩,⟨(R u82 Z997 82),Z2273,Z4063,(R u82 Z997 82)⟩,⟨Z1235,(R u117 Z2781 117),Z1235,Z1235⟩⟩,⟨⟨Z335,(R u63 (R u32 Z1563 32) 63),(R (R Z3225 u125 125) u128 128),Z335⟩,⟨Z652,Z2045,Z3938,Z652⟩,⟨(R u117 Z1065 117),(R u63 Z2392 63),(R (R Z4124 u45 45) u109 109),(R u117 Z1065 117)⟩,⟨(R u82 Z1322 82),(R Z2880 u184 184),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u80 Z384 80),Z1777,(R u63 (R u32 Z3268 32) 63),(R u80 Z384 80)⟩,⟨(R u80 Z755 80),(R u98 Z2154 98),(R (R Z3971 u45 45) u109 109),(R u80 Z755 80)⟩,⟨Z1139,Z2613,Z4166,Z1139⟩,⟨(R u123 Z1383 123),(R (R Z2934 u59 59) u185 185),(R u123 Z1383 123),(R u123 Z1383 123)⟩⟩⟩,⟨⟨⟨Z184,(R Z1469 u157 157),(R u127 (R u123 Z3056 123) 127),Z184⟩,⟨Z501,(R u34 Z1917 34),Z3765,Z501⟩,⟨Z917,Z2253,Z4041,Z917⟩,⟨Z1211,(R Z2696 u114 114),Z1211,Z1211⟩⟩,⟨⟨Z309,(R u32 Z1516 32),(R Z3123 u128 128),Z309⟩,⟨Z556,(R (R Z2009 u111 111) u119 119),Z3916,Z556⟩,⟨(R u82 Z1007 82),Z2345,Z4105,(R u82 Z1007 82)⟩,⟨Z1262,(R u117 Z2788 117),Z1262,Z1262⟩⟩,⟨⟨Z342,(R u63 Z1573 63),(R u63 Z3234 63),Z342⟩,⟨(R Z669 u109 109),Z2053,Z3949,(R Z669 u109 109)⟩,⟨(R u18 Z1083 18),Z2435,(R (R Z4131 u45 45) u109 109),(R u18 Z1083 18)⟩,⟨(R u82 Z1331 82),Z2898,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u80 Z396 80),Z1791,(R u63 Z3272 63),(R u80 Z396 80)⟩,⟨(R u80 Z807 80),(R u98 Z2163 98),Z3978,(R u80 Z807 80)⟩,⟨(R Z1154 u151 151),(R u123 Z2622 123),(R Z1154 u151 151),(R Z1154 u151 151)⟩,⟨(R u32 Z1395 32),(R u123 Z2953 123),(R u32 Z1395 32),(R u32 Z1395 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u32 Z1407 32),Z2997,(R u65 Z25 65)⟩,⟨(R u65 Z443 65),(R u34 Z1800 34),Z3488,(R u65 Z443 65)⟩,⟨(R u80 Z816 80),(R u123 Z2216 123),Z4023,(R u80 Z816 80)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2636,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z227 65),Z1490,(R u123 Z3068 123),(R u65 Z227 65)⟩,⟨Z522,(R u98 Z1942 98),Z3896,Z522⟩,⟨Z951,Z2261,Z4053,Z951⟩,⟨Z1224,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1224,Z1224⟩⟩,⟨⟨Z328,Z1536,(R Z3198 u190 190),Z328⟩,⟨(R u80 Z597 80),Z2031,Z3923,(R u80 Z597 80)⟩,⟨Z1023,Z2371,Z4113,Z1023⟩,⟨Z1274,(R u63 Z2814 63),Z1274,Z1274⟩⟩,⟨⟨Z347,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u63 Z3240 63),Z347⟩,⟨Z722,Z2063,Z3957,Z722⟩,⟨(R u82 Z1113 82),(R u80 Z2476 80),Z4140,(R u82 Z1113 82)⟩,⟨(R (R Z1366 u59 59) u155 155),(R (R Z2909 u119 119) u128 128),(R (R Z1366 u59 59) u155 155),(R (R Z1366 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1428,(R Z3013 u114 114),(R u65 Z118 65)⟩,⟨(R u65 Z452 65),(R u98 Z1836 98),Z3517,(R u65 Z452 65)⟩,⟨(R (R u80 Z827 80) u96 96),Z2228,Z4030,(R (R u80 Z827 80) u96 96)⟩,⟨(R u32 Z1184 32),Z2652,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1497 u95 95) u125 125),(R (R Z3094 u59 59) u188 188),(R u65 Z237 65)⟩,⟨Z543,(R Z1983 u167 167),Z3902,Z543⟩,⟨(R Z966 u81 81),Z2267,Z4059,(R Z966 u81 81)⟩,⟨(R Z1232 u96 96),(R (R (R u117 Z2752 117) u119 119) u125 125),(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨Z332,(R u63 (R u32 Z1557 32) 63),Z3220,Z332⟩,⟨Z645,Z2042,Z3931,Z645⟩,⟨(R u117 Z1058 117),(R Z2380 u109 109),Z4121,(R u117 Z1058 117)⟩,⟨(R u18 Z1290 18),(R u63 Z2826 63),(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩,⟨⟨Z351,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u63 (R Z3247 u59 59) 63) u191 191),Z351⟩,⟨(R (R Z749 u16 16) u143 143),(R u98 Z2145 98),Z3964,(R (R Z749 u16 16) u143 143)⟩,⟨Z1129,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z4157,Z1129⟩,⟨(R u123 Z1376 123),Z2919,(R u123 Z1376 123),(R u123 Z1376 123)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1442 u96 96),(R u127 (R u123 Z3050 123) 127),(R u65 Z128 65)⟩,⟨Z489,(R u117 Z1881 117),Z3729,Z489⟩,⟨(R u82 Z907 82),Z2242,Z4038,(R u82 Z907 82)⟩,⟨(R u32 Z1197 32),Z2690,(R u32 Z1197 32),(R u32 Z1197 32)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1504 32),(R u123 Z3105 123),(R Z296 u66 66)⟩,⟨Z550,Z1997,Z3912,Z550⟩,⟨(R u82 Z998 82),Z2329,Z4064,(R u82 Z998 82)⟩,⟨Z1248,(R u117 Z2782 117),Z1248,Z1248⟩⟩,⟨⟨Z336,(R u63 Z1569 63),(R (R Z3226 u125 125) u128 128),Z336⟩,⟨Z656,Z2046,Z3939,Z656⟩,⟨(R u117 Z1069 117),(R u63 Z2399 63),(R (R Z4127 u45 45) u109 109),(R u117 Z1069 117)⟩,⟨(R u82 Z1323 82),(R Z2881 u184 184),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u80 Z387 80),Z1779,(R u63 Z3269 63),(R u80 Z387 80)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z2157 98),Z3972,(R (R Z776 u95 95) u111 111)⟩,⟨Z1148,(R (R Z2616 u59 59) u179 179),Z4167,Z1148⟩,⟨(R u123 Z1387 123),(R u123 Z2940 123),(R u123 Z1387 123),(R u123 Z1387 123)⟩⟩⟩,⟨⟨⟨Z187,(R Z1470 u157 157),(R u127 (R u123 Z3057 123) 127),Z187⟩,⟨(R Z510 u66 66),(R u34 Z1922 34),Z3813,(R Z510 u66 66)⟩,⟨Z935,Z2254,Z4044,Z935⟩,⟨Z1212,(R Z2697 u114 114),Z1212,Z1212⟩⟩,⟨⟨Z310,Z1532,(R u63 Z3125 63),Z310⟩,⟨Z557,(R (R Z2010 u111 111) u119 119),Z3917,Z557⟩,⟨(R u82 Z1008 82),Z2367,Z4108,(R u82 Z1008 82)⟩,⟨Z1264,Z2793,Z1264,Z1264⟩⟩,⟨⟨Z343,(R (R u32 Z1628 32) u160 160),(R u63 Z3235 63),Z343⟩,⟨(R Z670 u109 109),Z2054,Z3950,(R Z670 u109 109)⟩,⟨(R u18 Z1089 18),Z2446,(R (R Z4132 u45 45) u109 109),(R u18 Z1089 18)⟩,⟨(R u82 Z1332 82),Z2901,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u80 Z399 80),(R Z1793 u97 97),(R u63 (R u32 Z3273 32) 63),(R u80 Z399 80)⟩,⟨(R u80 Z808 80),Z2166,Z3979,(R u80 Z808 80)⟩,⟨Z1156,(R u123 Z2628 123),Z1156,Z1156⟩,⟨(R u32 Z1399 32),Z2965,(R u32 Z1399 32),(R u32 Z1399 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u32 Z1412 32),Z2998,(R u65 Z28 65)⟩,⟨(R u65 Z446 65),(R u98 Z1826 98),Z3491,(R u65 Z446 65)⟩,⟨(R u80 Z818 80),(R Z2218 u111 111),(R (R Z4024 u45 45) u109 109),(R u80 Z818 80)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u123 Z2640 123),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1494 u95 95),Z3071,(R u65 Z231 65)⟩,⟨Z531,(R u98 Z1943 98),Z3897,Z531⟩,⟨Z960,Z2262,Z4054,Z960⟩,⟨Z1227,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1227,Z1227⟩⟩,⟨⟨Z329,(R Z1547 u96 96),(R Z3199 u190 190),Z329⟩,⟨Z615,Z2039,Z3924,Z615⟩,⟨(R (R Z1048 u17 17) u53 53),Z2374,(R (R Z4114 u45 45) u109 109),(R (R Z1048 u17 17) u53 53)⟩,⟨Z1280,(R u63 Z2815 63),Z1280,Z1280⟩⟩,⟨⟨Z348,(R u98 Z1735 98),(R u63 Z3244 63),Z348⟩,⟨Z724,Z2094,Z3959,Z724⟩,⟨(R u82 Z1115 82),(R u80 Z2479 80),Z4154,(R u82 Z1115 82)⟩,⟨(R (R Z1367 u59 59) u155 155),(R (R Z2910 u119 119) u128 128),(R (R Z1367 u59 59) u155 155),(R (R Z1367 u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1430,(R Z3015 u114 114),(R u65 Z125 65)⟩,⟨Z455,(R u98 Z1837 98),Z3560,Z455⟩,⟨(R (R u80 Z829 80) u96 96),Z2229,Z4032,(R (R u80 Z829 80) u96 96)⟩,⟨(R u32 Z1187 32),Z2678,(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1499 u95 95) u125 125),(R (R Z3096 u59 59) u188 188),(R u65 Z238 65)⟩,⟨Z544,Z1985,Z3907,Z544⟩,⟨(R Z967 u81 81),Z2269,Z4061,(R Z967 u81 81)⟩,⟨(R Z1233 u96 96),Z2753,(R Z1233 u96 96),(R Z1233 u96 96)⟩⟩,⟨⟨Z333,(R u63 (R u32 Z1560 32) 63),Z3223,Z333⟩,⟨Z647,Z2043,Z3934,Z647⟩,⟨Z1063,(R u63 Z2388 63),Z4122,Z1063⟩,⟨(R u82 Z1316 82),Z2859,(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨Z352,Z1746,(R u63 Z3265 63),Z352⟩,⟨(R u80 Z751 80),(R u98 Z2148 98),Z3965,(R u80 Z751 80)⟩,⟨Z1133,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4163,Z1133⟩,⟨Z1381,Z2921,Z1381,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1447,(R u127 (R u123 Z3051 123) 127),(R u65 Z129 65)⟩,⟨Z497,(R u117 Z1894 117),Z3732,Z497⟩,⟨(R u82 Z910 82),Z2245,Z4039,(R u82 Z910 82)⟩,⟨(R u32 Z1200 32),Z2691,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨Z300,Z1510,(R u123 Z3106 123),Z300⟩,⟨Z551,(R (R Z2005 u111 111) u119 119),Z3914,Z551⟩,⟨(R u82 Z999 82),Z2341,Z4103,(R u82 Z999 82)⟩,⟨Z1251,(R u117 Z2783 117),Z1251,Z1251⟩⟩,⟨⟨Z340,(R u63 Z1571 63),(R (R Z3227 u125 125) u128 128),Z340⟩,⟨Z658,Z2047,Z3943,Z658⟩,⟨(R Z1070 u81 81),(R u63 Z2401 63),(R (R Z4129 u45 45) u109 109),(R Z1070 u81 81)⟩,⟨(R u82 Z1325 82),(R Z2884 u184 184),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u80 Z388 80),Z1789,(R u63 Z3270 63),(R u80 Z388 80)⟩,⟨(R u80 Z804 80),(R u98 Z2160 98),Z3975,(R u80 Z804 80)⟩,⟨(R Z1151 u151 151),(R (R Z2619 u59 59) u179 179),(R Z1151 u151 151),(R Z1151 u151 151)⟩,⟨(R Z1388 u95 95),(R u123 Z2941 123),(R Z1388 u95 95),(R Z1388 u95 95)⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z1473 u157 157),(R u127 (R u123 Z3061 123) 127),(R Z190 u66 66)⟩,⟨Z512,(R u98 Z1932 98),Z3823,Z512⟩,⟨Z948,Z2255,Z4046,Z948⟩,⟨Z1214,(R u117 Z2732 117),Z1214,Z1214⟩⟩,⟨⟨Z314,Z1533,(R u63 Z3128 63),Z314⟩,⟨Z558,Z2011,Z3918,Z558⟩,⟨(R u82 Z1009 82),Z2368,Z4110,(R u82 Z1009 82)⟩,⟨Z1267,Z2794,Z1267,Z1267⟩⟩,⟨⟨Z344,(R (R u32 (R Z1629 u16 16) 32) u160 160),(R u63 Z3236 63),Z344⟩,⟨(R u80 Z701 80),Z2056,(R (R Z3951 u45 45) u109 109),(R u80 Z701 80)⟩,⟨(R u82 Z1103 82),(R (R Z2458 u16 16) u176 176),Z4135,(R u82 Z1103 82)⟩,⟨Z1341,Z2904,Z1341,Z1341⟩⟩,⟨⟨(R u1 Z423 1),(R Z1795 u97 97),(R u63 (R u32 Z3274 32) 63),(R u1 Z423 1)⟩,⟨(R u80 Z810 80),Z2170,Z3980,(R u80 Z810 80)⟩,⟨Z1158,Z2630,Z1158,Z1158⟩,⟨(R u32 Z1400 32),Z2966,(R u32 Z1400 32),(R u32 Z1400 32)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
