import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1548349) (lf 134156727763122) (lf 16912449648)) (node (lf 118207768879239) (lf 14564270279) (lf 974911) (lf 118207768879239)) (node (lf 1876137) (lf 4353854988144777674774) (lf 133051108442136) (lf 1876137)) (node (lf 8929061900174174208146) (lf 139103053717661) (lf 123157785346106) (lf 8929061900174174208146))) (node (node (lf 13355835527) (lf 139101174472861) (lf 8121147495) (lf 13355835527)) (node (lf 12550643867) (lf 14027432139) (lf 3178789) (lf 12550643867)) (node (lf 15637815465) (lf 103972048137830297449857048) (lf 136349911810076) (lf 15637815465)) (node (lf 101717107957911) (lf 1859683) (lf 138551351017536) (lf 101717107957911))) (node (node (lf 918828891648401546) (lf 576496490592567352) (lf 136904835801273) (lf 918828891648401546)) (node (lf 1269911) (lf 62127843434513) (lf 3252619) (lf 1269911)) (node (lf 12684992653) (lf 136903761928345) (lf 16912769148) (lf 12684992653)) (node (lf 101717107974297) (lf 66528037642343) (lf 1876046) (lf 101717107974297))) (node (node (lf 14161191059) (lf 1646787) (lf 139104664395965) (lf 14161191059)) (node (lf 15100780689) (lf 16309182611) (lf 133050571571216) (lf 15100780689)) (node (lf 106114751733905) (lf 68725987057741) (lf 102266795671606) (lf 106114751733905)) (node (lf 1531963) (lf 16980484269) (lf 15033303136) (lf 1531963)))) (node (node (node (lf 1597575) (lf 35738221977629) (lf 139104933028083) (lf 1597575)) (node (lf 118209782145171) (lf 15638077641) (lf 8658067569) (lf 118209782145171)) (node (lf 1026919682631073954) (lf 972895731106496662) (lf 10469359644) (lf 1026919682631073954)) (node (lf 16443154611) (lf 6510338127) (lf 133053390143546) (lf 16443154611))) (node (node (lf 7305658333200028598407) (lf 9298023808194401632412) (lf 7986896983) (lf 7305658333200028598407)) (node (lf 10537361547) (lf 15906513101) (lf 3227973) (lf 10537361547)) (node (lf 32438747504683) (lf 123709622509769) (lf 12483584058) (lf 32438747504683)) (node (lf 101167352135830) (lf 860261) (lf 14362894422) (lf 101167352135830))) (node (node (lf 43433863553039) (lf 12953559217) (lf 136904768684216) (lf 43433863553039)) (node (lf 1286297) (lf 114912656949392) (lf 10939924496) (lf 1286297)) (node (lf 279249568330465294) (lf 14832787659) (lf 548910) (lf 279249568330465294)) (node (lf 136902151184567) (lf 1941707) (lf 16643981390) (lf 136902151184567))) (node (node (lf 12013756563) (lf 1876169) (lf 139104597278908) (lf 12013756563)) (node (lf 1008911880117485712) (lf 14564368595) (lf 10939990040) (lf 1008911880117485712)) (node (lf 32439284424723) (lf 15101305037) (lf 117659958689846) (lf 32439284424723)) (node (lf 4501284810151336230938) (lf 576522881959002160) (lf 1876070) (lf 4501284810151336230938)))) (node (node (node (lf 1335443) (lf 106115557187741) (lf 139104664576181) (lf 1335443)) (node (lf 118209782145159) (lf 8560262142083443769480) (lf 8658034785) (lf 118209782145159)) (node (lf 100066833784994) (lf 1777753) (lf 13087506460) (lf 100066833784994)) (node (lf 16443220149) (lf 4722803383716721393744) (lf 12885540928) (lf 16443220149))) (node (node (lf 5033287691) (lf 4362592311) (lf 7986667575) (lf 5033287691)) (node (lf 12550627467) (lf 423382350740144198) (lf 3244363) (lf 12550627467)) (node (lf 12550758539) (lf 119311441666201) (lf 14362001443) (lf 12550758539)) (node (lf 66524279136309) (lf 1941733) (lf 1597542) (lf 66524279136309))) (node (node (lf 9731956871) (lf 614467) (lf 2072701) (lf 9731956871)) (node (lf 1253521) (lf 12470512450370236071954) (lf 105562780467216) (lf 1253521)) (node (lf 62125695688749) (lf 14765670602) (lf 15033172014) (lf 62125695688749)) (node (lf 136902151184565) (lf 15906463915) (lf 15369683030) (lf 136902151184565))) (node (node (lf 954862087519248530) (lf 1026937276964864194) (lf 1056891) (lf 954862087519248530)) (node (lf 1466531) (lf 16443449557) (lf 105563317338136) (lf 1466531)) (node (lf 102816485367955) (lf 14832803997) (lf 12214730806) (lf 102816485367955)) (node (lf 103916399648923) (lf 64329148555315) (lf 16644874360) (lf 103916399648923)))) (node (node (node (lf 9597689991) (lf 139100906021037) (lf 9150688575524852891828) (lf 9597689991)) (node (lf 14563877015) (lf 13758980235) (lf 8657838145) (lf 14563877015)) (node (lf 12416524455) (lf 53332287348761) (lf 15369207836) (lf 12416524455)) (node (lf 4353710855362368126998) (lf 15101305049) (lf 12885737536) (lf 4353710855362368126998))) (node (node (lf 11476885643) (lf 4228309039) (lf 4722911483303528431672) (lf 11476885643)) (node (lf 12550627467) (lf 1712209) (lf 3318163) (lf 12550627467)) (node (lf 11611234445) (lf 136903762026649) (lf 917539) (lf 11611234445)) (node (lf 66524279136281) (lf 531481937547378726) (lf 16644595832) (lf 66524279136281))) (node (node (lf 1204243) (lf 1663171) (lf 4722929499901061201980) (lf 1204243)) (node (lf 1843345) (lf 14295916691) (lf 117657408552976) (lf 1843345)) (node (lf 62126769446959) (lf 14094516378) (lf 917550) (lf 62126769446959)) (node (lf 136901614182553) (lf 15235375275) (lf 136353804124246) (lf 136901614182553))) (node (node (lf 100615582834835) (lf 118210990497927) (lf 1007735) (lf 100615582834835)) (node (lf 1417379) (lf 1761367) (lf 123155503644696) (lf 1417379)) (node (lf 133602945163411) (lf 139103322218709) (lf 105565599039546) (lf 133602945163411)) (node (lf 103366643826842) (lf 134706483585203) (lf 16643981414) (lf 103366643826842))))) (node (node (node (node (lf 1138823) (lf 35738222026781) (lf 133605831098546) (lf 136355683172466)) (node (lf 118209782161559) (lf 15638012103) (lf 778303) (lf 118209782161559)) (node (lf 1482925) (lf 4353854987594686316566) (lf 136349643374616) (lf 1482925)) (node (lf 12416622771) (lf 139103053652125) (lf 15369453626) (lf 12416622771))) (node (node (lf 11208417415) (lf 139100905906333) (lf 8121147479) (lf 11208417415)) (node (lf 1286299) (lf 14832738507) (lf 3309861) (lf 1286299)) (node (lf 15637881001) (lf 123709622509781) (lf 138548935098396) (lf 15637881001)) (node (lf 100617327796375) (lf 13060808269526108487714) (lf 639043) (lf 100617327796375))) (node (node (lf 918828892453732493) (lf 576496490592567344) (lf 136905574121688) (lf 918828892453732493)) (node (lf 1269903) (lf 62128917192721) (lf 3187075) (lf 1269903)) (node (lf 15906349229) (lf 8265118743802991411352) (lf 12214255662) (lf 15906349229)) (node (lf 136901614297269) (lf 136904835670185) (lf 835662) (lf 136901614297269))) (node (node (lf 10403111059) (lf 1745091) (lf 139104127525053) (lf 10403111059)) (node (lf 15101075613) (lf 8929188018558074372242) (lf 136349106503696) (lf 15101075613)) (node (lf 97318323159184) (lf 53332555702301) (lf 105565330604086) (lf 97318323159184)) (node (lf 67624059232299) (lf 15906480301) (lf 133055940280416) (lf 67624059232299)))) (node (node (node (lf 1204363) (lf 68723839311901) (lf 136905641320661) (lf 1204363)) (node (lf 12282159239) (lf 14027399305) (lf 8658067553) (lf 12282159239)) (node (lf 1368103) (lf 118761685926038) (lf 100066027552796) (lf 1368103)) (node (lf 12685090997) (lf 6376054863) (lf 136351925076026) (lf 12685090997))) (node (node (lf 92919001391241) (lf 9298010295745849426076) (lf 7986896951) (lf 92919001391241)) (node (lf 12550643867) (lf 15906611405) (lf 3260741) (lf 12550643867)) (node (lf 102815948431499) (lf 136904298930391) (lf 12886237248) (lf 102815948431499)) (node (lf 101167352037526) (lf 893029) (lf 15033172035) (lf 101167352037526))) (node (node (lf 43433863536651) (lf 12953526449) (lf 8389615731) (lf 43433863536651)) (node (lf 1286289) (lf 123159329734800) (lf 9664053264) (lf 1286289)) (node (lf 279249018239107086) (lf 14832787611) (lf 1597486) (lf 279249018239107086)) (node (lf 101717107875993) (lf 1941675) (lf 16912449614) (lf 101717107875993))) (node (node (lf 14161240211) (lf 1745101) (lf 139104060407996) (lf 14161240211)) (node (lf 811043) (lf 14832804051) (lf 10200924184) (lf 811043)) (node (lf 63225878470707) (lf 16980386013) (lf 123157516910646) (lf 63225878470707)) (node (lf 4501284810151336165402) (lf 576522881958805552) (lf 917605) (lf 4501284810151336165402)))) (node (node (node (lf 1597587) (lf 139101174472891) (lf 139104933028053) (lf 1597587)) (node (lf 7896026202252887867526) (lf 1663051) (lf 8658034753) (lf 7896026202252887867526)) (node (lf 92370185240710) (lf 53332287348821) (lf 10469621788) (lf 92370185240710)) (node (lf 16443154581) (lf 576514084926357592) (lf 117660629778496) (lf 16443154581))) (node (node (lf 10403045515) (lf 4362592303) (lf 2039929) (lf 10403045515)) (node (lf 1269899) (lf 423382350740144142) (lf 3277139) (lf 1269899)) (node (lf 837764100167843978) (lf 136903762043033) (lf 14362632278) (lf 837764100167843978)) (node (lf 35737953558553) (lf 2007269) (lf 917571) (lf 35737953558553))) (node (node (lf 79174434898054) (lf 680003) (lf 68727732084829) (lf 79174434898054)) (node (lf 1581209) (lf 14430150867) (lf 9664225296) (lf 1581209)) (node (lf 35737416622121) (lf 14765670554) (lf 827438) (lf 35737416622121)) (node (lf 136901614280857) (lf 1859787) (lf 14362132566) (lf 136901614280857))) (node (node (lf 1237015) (lf 1630279) (lf 1056887) (lf 1237015)) (node (lf 1859747) (lf 16443482325) (lf 13087473688) (lf 1859747)) (node (lf 133603213615283) (lf 16980353229) (lf 133053121708086) (lf 133603213615283)) (node (lf 103916399583387) (lf 4501537042520553046098) (lf 16913309820) (lf 103916399583387)))) (node (node (node (lf 11208302727) (lf 139100906021021) (lf 9298262528114529304756) (lf 11208302727)) (node (lf 14564139161) (lf 1663115) (lf 3162371) (lf 14564139161)) (node (lf 11342766217) (lf 66526426882073) (lf 10469818396) (lf 11342766217)) (node (lf 4353710855362368028694) (lf 15101305041) (lf 12885819456) (lf 4353710855362368028694))) (node (node (lf 13624369291) (lf 1581121) (lf 4722911483302723125304) (lf 13624369291)) (node (lf 14832607389) (lf 53331750412361) (lf 3309923) (lf 14832607389)) (node (lf 15906218155) (lf 136904298930377) (lf 1335408) (lf 15906218155)) (node (lf 66524816023605) (lf 531481937547149350) (lf 16913031292) (lf 66524816023605))) (node (node (lf 5570224147) (lf 1728707) (lf 4722929499900524331068) (lf 5570224147)) (node (lf 1843393) (lf 16309215443) (lf 123154966773776) (lf 1843393)) (node (lf 62125695688721) (lf 1810525) (lf 16241279022) (lf 62125695688721)) (node (lf 7084382990303170461848) (lf 129757540335786) (lf 138552827412566) (lf 7084382990303170461848))) (node (node (lf 10268893319) (lf 109964519030918) (lf 1007711) (lf 10268893319)) (node (lf 1482915) (lf 48934106488855) (lf 15369175064) (lf 1482915)) (node (lf 133603213598867) (lf 123709890928797) (lf 13087752250) (lf 133603213598867)) (node (lf 103366643761306) (lf 133605898215603) (lf 16912449638) (lf 103366643761306))))) (node (node (node (node (lf 1204359) (lf 68723839311931) (lf 2007157) (lf 138554706460786)) (node (lf 12282159251) (lf 13490512009) (lf 576527830432333886) (lf 12282159251)) (node (lf 1876141) (lf 119311441748167) (lf 138548666662936) (lf 1876141)) (node (lf 12685058227) (lf 9298167940976408625308) (lf 12483084346) (lf 12685058227))) (node (node (lf 13355901063) (lf 7084401006900703232156) (lf 8121147447) (lf 13355901063)) (node (lf 10537361555) (lf 15906480331) (lf 3326245) (lf 10537361555)) (node (lf 15637749897) (lf 136903762043093) (lf 1335342) (lf 15637749897)) (node (lf 828762948696850582) (lf 1089996469384528034) (lf 1597518) (lf 828762948696850582))) (node (node (lf 1171471) (lf 576496490592534576) (lf 136905574121656) (lf 1171471)) (node (lf 1237135) (lf 123709085556881) (lf 83572547584016) (lf 1237135)) (node (lf 279249568330498086) (lf 9150562459341049888920) (lf 12482723886) (lf 279249568330498086)) (node (lf 106115288719529) (lf 128108407095464) (lf 917582) (lf 106115288719529))) (node (node (lf 12013723795) (lf 1679561) (lf 139104597410012) (lf 12013723795)) (node (lf 15100747921) (lf 5973385299) (lf 138548129792016) (lf 15100747921)) (node (lf 1466419) (lf 68725987057693) (lf 13087719478) (lf 1466419)) (node (lf 67623924949035) (lf 1135037413527748780) (lf 136354475212896) (lf 67623924949035)))) (node (node (node (lf 1335435) (lf 106115557187765) (lf 136905641320629) (lf 1335435)) (node (lf 14429642887) (lf 15638143177) (lf 8658067521) (lf 14429642887)) (node (lf 56628540203047) (lf 118761685827734) (lf 102265050841116) (lf 56628540203047)) (node (lf 16443187381) (lf 1843297) (lf 138550948364346) (lf 16443187381))) (node (node (lf 110512261243017) (lf 9298023808193998979228) (lf 7986798679) (lf 110512261243017)) (node (lf 12550627475) (lf 14832738445) (lf 3293509) (lf 12550627475)) (node (lf 12550774955) (lf 123709622509721) (lf 1597603) (lf 12550774955)) (node (lf 100617260679318) (lf 1876195) (lf 15033983072) (lf 100617260679318))) (node (node (lf 43433863536647) (lf 106115490054320) (lf 8389615675) (lf 43433863536647)) (node (lf 1581213) (lf 123159329702032) (lf 100065222246416) (lf 1581213)) (node (lf 1450033) (lf 14832722075) (lf 639022) (lf 1450033)) (node (lf 136901614297257) (lf 15906660555) (lf 123159664394326) (lf 136901614297257))) (node (node (lf 14161436819) (lf 1876173) (lf 1139544861982818492) (lf 14161436819)) (node (lf 1368227) (lf 16443416787) (lf 100065759117336) (lf 1368227)) (node (lf 102816619602099) (lf 15101304989) (lf 15369420854) (lf 102816619602099)) (node (lf 4501284809600976371738) (lf 576522881690370096) (lf 1876080) (lf 4501284809600976371738)))) (node (node (node (lf 873787397950750854) (lf 139100906021045) (lf 139104933028021) (lf 873787397950750854)) (node (lf 1253401) (lf 1486229663507824650) (lf 8657969249) (lf 1253401)) (node (lf 100066766635142) (lf 53332287348809) (lf 117658213859356) (lf 100066766635142)) (node (lf 1499191) (lf 576514084926357584) (lf 123158187999296) (lf 1499191))) (node (node (lf 11476787339) (lf 4228341815) (lf 66527500640313) (lf 11476787339)) (node (lf 1532059) (lf 423382350740111374) (lf 3293523) (lf 1532059)) (node (lf 11879686315) (lf 136904298930389) (lf 15033720928) (lf 11879686315)) (node (lf 66524816023607) (lf 65427989127207) (lf 1597552) (lf 66524816023607))) (node (node (lf 14026940553) (lf 811075) (lf 68727732019293) (lf 14026940553)) (node (lf 1843353) (lf 133605092925651) (lf 13087408144) (lf 1843353)) (node (lf 62125695688745) (lf 14765605018) (lf 1876014) (lf 62125695688745)) (node (lf 136902151184553) (lf 1859755) (lf 14362214486) (lf 136902151184553))) (node (node (lf 47832447000599) (lf 47834058006599) (lf 1056863) (lf 47832447000599)) (node (lf 10773348927599370633250) (lf 14832803989) (lf 10201186328) (lf 10773348927599370633250)) (node (lf 102816619585683) (lf 14832738461) (lf 136351656640566) (lf 102816619585683)) (node (lf 102816351084699) (lf 4501537042520552914994) (lf 917606) (lf 102816351084699)))) (node (node (node (lf 10134610055) (lf 139101174472885) (lf 9298276040562678857908) (lf 10134610055)) (node (lf 7969822186296669536392) (lf 6241755211) (lf 3187075) (lf 7969822186296669536392)) (node (lf 15637749927) (lf 66526963769417) (lf 10469900316) (lf 15637749927)) (node (lf 4353710854812276670486) (lf 15101272273) (lf 133053792796736) (lf 4353710854812276670486))) (node (node (lf 13624500363) (lf 292768064666533936) (lf 136905641238713) (lf 13624500363)) (node (lf 121508719730837) (lf 62128917192783) (lf 3342691) (lf 121508719730837)) (node (lf 12685025453) (lf 123709622395033) (lf 16241680498) (lf 12685025453)) (node (lf 66524816023577) (lf 531481387455791142) (lf 14362001486) (lf 66524816023577))) (node (node (lf 10403094675) (lf 1859779) (lf 139104664527069) (lf 10403094675)) (node (lf 10537345169) (lf 14430134419) (lf 15369109520) (lf 10537345169)) (node (lf 62126769446929) (lf 68725987057749) (lf 16643981358) (lf 62126769446929)) (node (lf 9150418326558640242840) (lf 1941613) (lf 15369764960) (lf 9150418326558640242840))) (node (node (lf 12282175639) (lf 1646665) (lf 1007679) (lf 12282175639)) (node (lf 1417385) (lf 4353854988144777773126) (lf 10201382936) (lf 1417385)) (node (lf 6863008549520194945170) (lf 139103322218701) (lf 12482887738) (lf 6863008549520194945170)) (node (lf 846779546229620890) (lf 134156727894226) (lf 16241279088) (lf 846779546229620890))))) (node (node (node (node (lf 1335431) (lf 68723570860061) (lf 68727597867123) (lf 138555109113976)) (node (lf 14429642899) (lf 14564335817) (lf 8658067577) (lf 14429642899)) (node (lf 1876149) (lf 118761685926086) (lf 10940022812) (lf 1876149)) (node (lf 12148170901) (lf 6510338135) (lf 12483166266) (lf 12148170901))) (node (node (lf 13356032135) (lf 9298023808194401697948) (lf 7986896999) (lf 13356032135)) (node (lf 102814874558603) (lf 14832771277) (lf 3178821) (lf 102814874558603)) (node (lf 1400875) (lf 119311441764505) (lf 12215148598) (lf 1400875)) (node (lf 101167352135846) (lf 827491) (lf 14362001475) (lf 101167352135846))) (node (node (lf 25839664226315) (lf 12953559225) (lf 136905573990584) (lf 25839664226315)) (node (lf 10335993998) (lf 123709085524113) (lf 85771570872336) (lf 10335993998)) (node (lf 279249568330498062) (lf 9150593986187708924056) (lf 12885426222) (lf 279249568330498062)) (node (lf 106115288719513) (lf 1941731) (lf 16241279054) (lf 106115288719513))) (node (node (lf 14161207443) (lf 1745097) (lf 139104597409980) (lf 14161207443)) (node (lf 15101075601) (lf 6241820755) (lf 85772107743256) (lf 15101075601)) (node (lf 32439284441139) (lf 15101305045) (lf 12214452278) (lf 32439284441139)) (node (lf 4501284810151336230954) (lf 576522881959002192) (lf 138553498501216) (lf 4501284810151336230954)))) (node (node (node (lf 1597579) (lf 106115557187757) (lf 139104664576213) (lf 1597579)) (node (lf 14429905047) (lf 15638012041) (lf 8658034801) (lf 14429905047)) (node (lf 100616656707719) (lf 118211594469526) (lf 105563585773596) (lf 100616656707719)) (node (lf 12685058197) (lf 53332555800657) (lf 13087801408) (lf 12685058197))) (node (node (lf 900812294652559497) (lf 4362592315) (lf 7986798647) (lf 900812294652559497)) (node (lf 1269907) (lf 8707854109071898132620) (lf 3162443) (lf 1269907)) (node (lf 11611234443) (lf 136903762043081) (lf 1335374) (lf 11611234443)) (node (lf 1515577) (lf 1908965) (lf 1876163) (lf 1515577))) (node (node (lf 9731956875) (lf 581699) (lf 8255332411) (lf 9731956875)) (node (lf 1843357) (lf 1728595) (lf 102264245534736) (lf 1843357)) (node (lf 35737416622125) (lf 14161633435) (lf 14362001454) (lf 35737416622125)) (node (lf 136901614297241) (lf 15906660523) (lf 14362124374) (lf 136901614297241))) (node (node (lf 954862087250813074) (lf 1876181) (lf 1139544861982818492) (lf 954862087250813074)) (node (lf 1400995) (lf 14832836821) (lf 102264782405656) (lf 1400995)) (node (lf 133602945179827) (lf 16980353237) (lf 12214648886) (lf 133602945179827)) (node (lf 103916399648939) (lf 1990771) (lf 16242221170) (lf 103916399648939)))) (node (node (node (lf 1543626759) (lf 103916399599773) (lf 9298276040563618513076) (lf 1543626759)) (node (lf 12416393367) (lf 1679563) (lf 8657969217) (lf 12416393367)) (node (lf 11879653543) (lf 66526963769431) (lf 123155772080156) (lf 11879653543)) (node (lf 4353710855362368127014) (lf 576514084926324816) (lf 15369502784) (lf 4353710855362368127014))) (node (node (lf 13624270987) (lf 4228341807) (lf 4722911483303528562776) (lf 13624270987)) (node (lf 12550627475) (lf 423381800648753166) (lf 3293529) (lf 12550627475)) (node (lf 12684992683) (lf 123709622493337) (lf 1335398) (lf 12684992683)) (node (lf 66524279136297) (lf 531481937547378758) (lf 16241942642) (lf 66524279136297))) (node (node (lf 7674638247921714299016) (lf 1630403) (lf 68727731888189) (lf 7674638247921714299016)) (node (lf 1581201) (lf 16309199059) (lf 9664315408) (lf 1581201)) (node (lf 35737416622097) (lf 120960373571738) (lf 835630) (lf 35737416622097)) (node (lf 136902151184537) (lf 1663147) (lf 133055269191766) (lf 136902151184537))) (node (node (lf 10268893331) (lf 56630687948871) (lf 1056831) (lf 10268893331)) (node (lf 1384611) (lf 16443416725) (lf 117657945423896) (lf 1384611)) (node (lf 133603213631667) (lf 16980353181) (lf 138550679928886) (lf 133603213631667)) (node (lf 103366643826858) (lf 134706483716307) (lf 16241279078) (lf 103366643826858)))) (node (node (node (lf 11208351879) (lf 139101174472877) (lf 8121147507) (lf 11208351879)) (node (lf 1269787) (lf 6241787981) (lf 3350935) (lf 1269787)) (node (lf 12416589993) (lf 66526963769369) (lf 133051376877596) (lf 12416589993)) (node (lf 101717107957927) (lf 123709823844560) (lf 136352327729216) (lf 101717107957927))) (node (node (lf 7453250302387237781643) (lf 4722659250934311747632) (lf 136905641107641) (lf 7453250302387237781643)) (node (lf 8117414155484147122316) (lf 53331750412305) (lf 3285391) (lf 8117414155484147122316)) (node (lf 15906250925) (lf 136904298930329) (lf 16644333688) (lf 15906250925)) (node (lf 106115288719541) (lf 1908841) (lf 15033172046) (lf 106115288719541))) (node (node (lf 12013707411) (lf 11953940565911115726914) (lf 139104664527037) (lf 12013707411)) (node (lf 15100780697) (lf 133605092909203) (lf 9664593936) (lf 15100780697)) (node (lf 106114751766673) (lf 53332555767837) (lf 16912449582) (lf 106114751766673)) (node (lf 9150449853405299277976) (lf 16980484301) (lf 15033221216) (lf 9150449853405299277976))) (node (node (lf 14429659287) (lf 14027399367) (lf 974943) (lf 14429659287)) (node (lf 1482921) (lf 4353854988144777773078) (lf 10201464856) (lf 1482921)) (node (lf 8929043885775664726162) (lf 139103322218653) (lf 117660227125306) (lf 8929043885775664726162)) (node (lf 102816283967642) (lf 134156727894194) (lf 16643981424) (lf 102816283967642))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1542304c2db060d 0x151a305c4db02b6 0x1342306c15b02ba 0x183630684cb02b2) (w 0x183e15e83890561 0xfb2308c421076d 0x55c12246138c1a 0x177c1e085e48c2b)) (q (w 0x186618f84fc8c2f 0x17fc2f0831f09fd 0x17e430c85de8c37 0x18760ae82448c33) (w 0x9c230fc2330aa1 0x8c42a146218662 0x6f412246238466 0x189e0ae83ec8c4b))) (q (q (w 0x912314c1af0351 0x80c28e462b82b2 0x18be16183968c5b 0xc32318c2370a8d) (w 0x108c2e946338102 0x10b42ec46358842 0x153a31ac6350bf2 0x15d231bc55d0846)) (q (w 0x15a231cc4230862 0x18e631c85d9084a 0x18ee21084250add 0x18ec2ba842f0bf1) (w 0x184e1e086128c77 0x18f6119822f0a89 0x5231fc317072d 0x31a320c0f102f6)))) (q (q (q (w 0x81411f4643811e 0x191e0c6841c8c8b 0xc32324c1590289 0x44a325c27f050e) (w 0xf0421d464d804e 0x19460c1817c8c9f 0x194e09b813b08cd 0x168232ac2050481)) (q (w 0x112232bc59506d6 0x102420046598666 0x1684108858c8cb7 0x88410d85788cbb) (w 0x14cc00a42218cba 0x8bc121465d8b52 0x15042dd80148cbf 0x163c29580148cc3))) (q (q (w 0x14d42d680148cc7 0x15ec29480148a6b 0xdf41bc82708a53 0xc9e19386208ccb) (w 0x18861c4838b0b99 0x199e05780b30029 0x19a612c825b06a1 0x1192335c16503d1)) (q (w 0x158a336c3b10766 0x52337c5930862 0x1762293c5650a4e 0x19c62c98569036a) (w 0x422339c37304e1 0x6d42f24675823a 0x9c233bc56b0b2a 0x112c22c467986ce))))) (q (q (q (q (w 0x174429981088cf7 0x129e253825e8a67 0x19f61d883b308cd 0x15062f985410211) (w 0x127e07a849f0949 0x111a252c06706a5 0x2e40fd467f8812 0xecc20686748d03)) (q (w 0x19d607684470892 0xeb4341c3b307fd 0x1a1e10981f88d0b 0xc2a344c0b5018d) (w 0x3c40d6468b85ba 0x96c187468d81da 0x8e42a3468f84ae 0x1a4e20483fe8d23))) (q (q (w 0x110a34ac3870729 0x125c2cf46978812 0x12542f24699891e 0x2f4038469b891e) (w 0x148a05ec18f05ea 0x146a0c7c2050406 0x157a17ac5850406 0x5234ec5090416)) (q (w 0x5234fc5250a96 0x52346c68f0d1a 0x1c2297c5a50a5e 0xecc1fe4187830e) (w 0x3b408946a1875a 0x10b421385d68227 0x178424885fe8d47 0xecc222469b8d36)))) (q (q (q (w 0x5d40d446a5875e 0xc5c2ae46a780f2 0x101c21c46a98a9e 0x1ab610582408d57) (w 0x77607e810303b9 0xc22357c1190221 0x9c2358c25704b6 0x21c00a46b385a6)) (q (w 0x81c0f546b5811a 0x60c0c581f883d7 0x116e103845a8d6f 0x65a35cc1270295) (w 0x130c24d46bb8906 0x128607a80010942 0x19dc06981b909f1 0x52233bc1950bca))) (q (q (w 0x34c27a46bd829a 0x51a360c5910d7f 0x126c00046c382ae 0x21400a4001893a) (w 0x1294063449b8116 0x101c1fa449d815e 0x1b160dc819a894b 0x195624184750ca9)) (q (w 0x140a363c2010481 0x442364c1b3036a 0x8ac126411181da 0x178c1c485c68457) (w 0x15ac1c485668d97 0x17941c485c88d9b 0x172c1c485e68d9f 0x1b4e05a83528da3)))))) (q (q (q (q (q (w 0x116236ac03d06b1 0x5ac0f646d786ca 0x52a0f6c48308f6 0xeb41d246d9821a) (w 0xe1c2de43a581e6 0x6d412246db8b7e 0x1b7e08681968dbb 0x11d4370c2030481)) (q (w 0x5ac0cb46e38906 0x1b9e1e8846a8dcb 0x1ba61e082c307d9 0x51a0f6c12703d9) (w 0xdbc33946eb82b6 0x1692376c3510ce7 0x1b6a377c5ad0712 0xb741ac46218c42))) (q (q (w 0x120c36c46db816e 0x1bc617884188db3 0x7ea379c10d0291 0x1cc0cd46f58696) (w 0x1be605b83528def 0x1bee235819108c9 0x11ac23281910831 0x14d41c4852e8dfb)) (q (w 0x6e406984f68dff 0xb8a380c1950ce2 0x804121470385da 0x15f41c485808e0b) (w 0x1c2605a81fe8e0f 0xd62385c2f308d5 0x170a386c25904b6 0x1b02387c5df0712)))) (q (q (q (w 0x19dc0da81b90712 0x130c25746c18d9e 0x130e36381f8895f 0x1872388c39b06a9) (w 0x11a2389c48308ea 0x55c26f47158426 0x1c660ac87178ab2 0x193a38bc60d0e2d)) (q (w 0x198a38dc47f08ea 0xd441aa806b0166 0x164c1c585908e3b 0x1c8630683ea8e3f) (w 0x7e2391c1b90b3d 0x3640294725845a 0x199c06380370e4f 0x1c7c295858f011e))) (q (q (w 0x1cae1c485908e53 0x1ca639587290b29 0x9c187834f018d 0x1c7c394801f0046) (w 0x166c16086128e53 0x36419584d10b3e 0x16642c883890b2a 0x11d40118027061a)) (q (w 0xf941ed46138e3e 0xe94326803501fa 0xb7416d830d0cc6 0xd641b583690732) (w 0x199c06385970e3a 0xd62326c58f0a56 0x23c326472d85b6 0x1ca430983890b2a))))) (q (q (q (q (w 0x9c2326c5910e3e 0xda41a8472986d2 0x8c013830e8e5f 0x1cce17782708e63) (w 0x456326852b0229 0x31a326c72b0b29 0x110c2cf472b815e 0x45239ac405080e)) (q (w 0xca413841158c26 0x164c18586138646 0xe241c5834f0b2a 0xa5c2cb858f0b22) (w 0x6e40d585628e6f 0x9fc1384739835e 0x1cee1cf830d0542 0x9c239bc737018d))) (q (q (w 0x3f40ef473d8676 0xc3414b86128e7f 0xe242ca85970b1e 0x1d062c8838b0b26) (w 0xd4a3a1c6ab0b41 0xc2c30987458546 0x84333801505ba 0x14ac2cb858f0e82)) (q (w 0xe242ca8737006e 0x1cde2c8838b0b26 0xa2c38e80c30051 0x184c138839f06aa) (w 0x1cdc08a85970b1e 0x1bc423487428517 0xbc07e80ff044a 0x1c7405a80290e72)))) (q (q (q (w 0x165c23f847506aa 0xc442ce8737022a 0x33c06c859f09e2 0x30c1aa411584ca) (w 0xcb419581150e6e 0xb6c169828b061a 0x193438f873706a2 0xda4309830c822b)) (q (w 0x163c2c883890b2a 0x45638f81150b2e 0x110c224818d0835 0x1b401a80148517) (w 0x31c0fc81fb0042 0x81c2bc80b506b2 0x1bc6295858f0402 0x1c7a38ec2db0e3d))) (q (q (w 0x1ce608a82810616 0x1c742ce873508b1 0xa0414186f10e72 0xd9c1b4850f04e2) (w 0x11d41ad865706da 0x1cdc2cb858f08f6 0x1c7a378c38d022a 0x1bc41cf8351060a)) (q (w 0xd42378c1150e6e 0xd9c394471d8e6e 0x49c02481468e73 0x166c1ed85470c1a) (w 0x9c415482c509a2 0x1c7416d82d3074a 0x1cdc2cb858f0906 0x164c08a86f104fe))))))) (q (q (q (q (q (q (w 0x19e238ec5910716 0x1bc413f871d054e 0x193408a85970b1e 0xefc08683b8822b) (w 0x1c7606281148de3 0x11fc23d816b07e9 0x1cde09881fa87eb 0x11ec23a84590402)) (q (w 0x6621fac3f50af2 0xfc42cf8447035e 0x11fc1fa8405080e 0xfc608a80730906) (w 0x49c0b5820703cd 0x10c0fc803f0af2 0x76c081818b0306 0x1cd42cf84470786))) (q (q (w 0x120c23d8405080e 0xfc41f985630a1e 0x158c23f847b01b2 0xd2416d871d0b3a) (w 0xe3432b835b059e 0x184c1b3827106da 0x23c2cb864d06d2 0x14ac2c786b50166)) (q (w 0xd6201fc11500fe 0x79e05980438536 0x79a1f8c29b0e59 0x14ac2c786b5007e) (w 0x163c35a403f822a 0xa6c1aa43f38a56 0xfc326c0b307eb 0x454295858f0d6a)))) (q (q (q (w 0x4561e083e8807f 0x110c22381230789 0x23433380428e3b 0x14ae295858f0d6a) (w 0x44a01fc03f0e3d 0x1ad60d486678232 0x13a400a471f835a 0x5a425044e989e6)) (q (w 0x64420e416782ce 0x3dc00a416988c2 0x110c1d9828a81ef 0x13ce0bb81ac8943) (w 0x1cd626c815b0291 0x1d062e8838b0b81 0x1d0e297838b0cb9 0x7ea3a3c17703fd))) (q (q (w 0xbc42324749841e 0x16a41c585a48e97 0x13641c584d68e9b 0x15341c5854e8e9f) (w 0x17541c585c48ea3 0x1d5620484648ea7 0x1d5e24184750489 0x15423acc3c30885)) (q (w 0x24a3adc54d0712 0x24e1ac872d00ce 0x1d7624584990b41 0xd523afc2db0615) (w 0x1d8e1b98761852e 0xff2319c3270c65 0x80c32f476585e6 0x11f423882408ecf))))) (q (q (q (q (w 0x11c418c83928ed3 0xdac234476b88f6 0xf0c19784428edb 0x110c09184468edf) (w 0xc3c140830a8ee3 0x113c16d85fc8ee7 0xa9c15680568eeb 0x1d163a28358855b)) (q (w 0x12123bbc1770805 0x122c2424779883e 0x1df6195830a8ef7 0x1062356c48d0d59) (w 0x9023bfc18907f2 0x38416447818926 0x1e0e1358267073e 0x12123c2c0b503f1))) (q (q (w 0xf640ff4787892e 0x1e2605a835907b3 0x9c23c5c2bd0565 0x1cf23c6c33d066e) (w 0xc7c21d473d866a 0x964359478f8782 0x1e4630682448d67 0x12123c9c1bd0875)) (q (w 0x5dc1ff47958842 0x1e6615e83e68f2f 0x15623cdc0750601 0x4c43a3479d891e) (w 0xaee15d83968f3f 0xe5a3d0c31f0725 0xd6c1c947a3857e 0x1e9e1b283928f4b)))) (q (q (q (w 0xff23d4c44d0909 0x4c432047ab878e 0xe7c07282c88f5b 0x1ec61d083b68f5f) (w 0x1ea23d9c20703d1 0xc2a3dac545046a 0x15323dbc307004a 0xbcc3d547b984ee)) (q (w 0x1ed23d5c3c906a2 0xae41f347b5816a 0x1ef63d283528f77 0x1efe3db827b060d) (w 0x9601380250355 0xe423e0c2bd07d5 0x10b424247c38622 0x1f1e1df83e68f8b))) (q (q (w 0xe7a3e4c32b0e39 0x36c2a347cb8656 0x44a3e7c63d0f9b 0x1f460d381a90046) (w 0x1f1e0ec87c70891 0x1f4e15582a506a1 0x15542a587ab04e2 0x1f56176871c8f57)) (q (w 0xbf23ccc4950f31 0xe1c17e47d784ee 0x10343e381088fb3 0xc4418c871d09d6) (w 0x153415e82770fb2 0xb3c1ee85550a4a 0x15642ab842d0f56 0xf7c2af848b07c6)))))) (q (q (q (q (q (w 0x9c42a882db0a9e 0x15542a587ab05ae 0x113405a85448f8f 0xf043cc854c8fb3) (w 0x15442ac87c70aba 0xe7a3e3c55707ba 0x9c43edc2ab0552 0xbf23eec2d50656)) (q (w 0xaac154839f0622 0x1f7e3a8854f059e 0x1f56138873d0fa9 0x153c21687b90fbd) (w 0x1f7e3a887d68f73 0x1f1c3ee87b90fa9 0x155c2aa854b0f56 0xb6c3ef854e8f73))) (q (q (w 0xb3c1cf854d0622 0xaac2ae84210f56 0x39427547d58552 0x1ee43ea87c681cb) (w 0xbac1cf47d58aae 0x15542a5827105d2 0x1eec3d587c70faa 0x1e741ee85590782)) (q (w 0x1eae2ab87b90aba 0x97a3dcc2bd0721 0x1f0c3df44a98952 0x1e943aa47bb857a) (w 0x15343ad87ba8f87 0xe3414b835106b6 0x15642aa854b04e2 0x1f1e19587be8f77)))) (q (q (q (w 0x1eee2a587bb0aa2 0x157c2a886650ea9 0x152c2aa8489092a 0xaf41c383908fab) (w 0x1f663ec84848fbb 0x9c41c387b50e89 0x153c21685550a96 0x1cba3dac5430aae)) (q (w 0x1f7e2a8872f852e 0x15542a582710f6a 0x1eac2ac87d50f76 0x1f8633987548f6b) (w 0x15542a587b50abe 0x4741e247b58f56 0xd0a3f2c4490fc7 0x6ac3f1844901a6))) (q (q (w 0x18f424d85470392 0x1d1429280b50166 0x1f642aa854b04e2 0xe1c1c68557085a) (w 0x152c13887450a9e 0x15643ea87bb0aaa 0x9c43ef87b50f56 0x153224dc5550a96)) (q (w 0xdf418885510fba 0x10243aa871d06b6 0x152c138849b0abe 0x1f543dd854f0aaa) (w 0x97a24dc7ab0ab2 0x123c1c844ad895a 0xa5c1a847b5857a 0xc443da835b0f77))))) (q (q (q (q (w 0x15442a6875b0f7e 0x15642aa854b04e2 0x10723ecc49b0aba 0x1f761fe84030312) (w 0x152c138872f0fb1 0x9dc30847d98aaa 0x1d4435487b48c23 0xd6c1b485510a9a)) (q (w 0x9c43ec829706a2 0x15742ac85550a96 0x6f4120449b8936 0x108424784368f6b) (w 0x1f142a747d98782 0x1f9e17783508fbf 0xd623f4c3d30e3a 0x9dc30747eb8172))) (q (q (w 0x1fbe149854d0fdb 0x102c1fe85550fd1 0x9dc1db47e98936 0x1fce30785588fe3) (w 0x15343df854f04ee 0x155c2a583510526 0x1fd624d82f305e2 0x10da3fbc54b0f7d)) (q (w 0x156427583c10636 0x1fdc2a784210f5e 0x157413587f50aa2 0xbc420285570fd2) (w 0xd4221bc49b05e6 0xbbc1fe87af87a6 0x15123fac4370936 0xf0430847f7846a)))) (q (q (q (w 0x1efc308c5590a9e 0x15742ab854b0a9a 0x10dc1fe83a10fd2 0x2d431e44378fea) (w 0x103c1bc84648feb 0x121c248855f0aa2 0x126c3f4855d086e 0x8440fc43798f56)) (q (w 0x1fbc1ac42118142 0x10de3548396881f 0x184224dc29704e1 0xe842a6855705b6) (w 0x10b43eb461186f2 0xc442a787510faf 0x18442ae871d0f92 0xde4167855507ee))) (q (q (w 0xad21fbc54d0aae 0x6cc122461184e6 0x1fa605a87ce8f93 0x157a3e2c7c50aad) (w 0x4cc226813708d6 0x14943e280b50a8a 0xd543f4803906d2 0x9c414b836907b6)) (q (w 0xb6c16b854f0ea2 0xde43d5854b0aaa 0x123c2ae43f787ee 0x1eac2ac83f70faa) (w 0x14960e4844687ef 0x61a1d2c25d0749 0x3c40c0418780be 0x10661d984188303)))))))) (q (q (q (q (q (q (q (w 0x5fa20dc3b30835 0x3bc099417f81e2 0xb8e12d82e28267 0x105a13dc25704f5) (w 0x3c40be44178766 0x191e1d9864682fb 0xf1220ec3b30839 0xec41f243c5875e)) (q (w 0x1946078865087cb 0x1aba38bc23b0e2d 0x96c38146af81da 0x1dfe1d9877e8e07) (w 0xa520b4c2f302d1 0x94c168429584a2 0x3ae07583a284a7 0x1912168c4950c5d))) (q (q (w 0x1c042ec43a3845e 0xdee1bd87828c8b 0xe4a380c3870601 0xe241cb47838932) (w 0x1e3e248878e8fab 0x3d23cdc3190f35 0x12ac12f40f58946 0x128e26084a884bf)) (q (w 0x12d212fc4bf04bd 0x12e425b44a98972 0x12b625c84ac8957 0x52076c0ed0029) (w 0x3cc00a40fb81f6 0x3be077801481e7 0x52078c0f10029 0x14dc00a40f981f2)))) (q (q (q (w 0x12de29e8014896b 0x5225cc53b0029 0x14fc00a44bf8a0e 0x5626480148983) (w 0x422003c0070211 0x44084400d801a 0x42629681088023 0x3ae1d3825501d5)) (q (w 0x5a212ac2ed0efd 0x97407941698766 0x4262d7810881e7 0x12da1d3c5b10969) (w 0x16d425c44b58b6e 0x12e628884be896f 0x5225fc5b90981 0x12341d1401589aa))) (q (q (w 0x13061c4878a8747 0x1e6a264c4210f1d 0x7242a144d58862 0x1942283c2350a8e) (w 0x6c089452d8342 0x14de010827a8037 0x3c229dc01f0359 0x1c7a29ec00d000e)) (q (w 0x197a29fc00500ce 0x3541a245af840a 0x84c3b64345873e 0x1e3e03a82fe8eff) (w 0x100a3b2c2eb0ec9 0x1212176c3ff05da 0x2840fc46378c6e 0x183434e82428143))))) (q (q (q (q (w 0x1fa630686248f37 0x1c34f47ef89d6 0x6a23fcc00d0022 0x11aa3fdc179010a) (w 0x24434f47fd8426 0x2ac2a247ff8112 0x1ab41208509040a 0x45c0d34801837a)) (q (w 0x151c34e84589007 0x201e3568546900b 0x15540e881d50ff1 0x151431e85069013) (w 0x152c2aa86788a0f 0x202e1ee83e68cf3 0x203604580850d3d 0x38c06f87ef0a8d))) (q (q (w 0x155c0de864e8fdf 0x203e164839e8c9f 0x155a408c67901b2 0x1f62409c4070fb2) (w 0x204c2ad4815880e 0x157a409c5590aba 0x151c3e788130efe 0xba417883530fea)) (q (w 0x9c41fb88110622 0x1dfe33c854b0aaa 0x1a7a3e7c2cf05f9 0xd441a980630076) (w 0x1212409c30b0f6e 0x1b1c3b64817889e 0x151c0de88010abe 0xbc41a984eb01b6)))) (q (q (q (w 0x1dfc40882e9066e 0x19e42a5855504e2 0x6f438943378aba 0x36419a880e8eff) (w 0x155413883370cf2 0x109c24243378a96 0x104c23246798aae 0x1e463c885469003)) (q (w 0x14fa408c2030485 0x64420c453f80da 0x38607087ee9033 0x11aa3f7c021061d) (w 0x1fe240cc4651032 0x1ee42ac47f98aaa 0x206e03f830a8f73 0xe061c0838304e1))) (q (q (w 0xe0e40c82ef0e95 0xffa3a5c07f0619 0xa7415844118822 0x16c129429f853e) (w 0x97a40ec2fd0602 0xb3c259837904fa 0x15242a982fd103a 0xc414a425f8ab6)) (q (w 0x155a018c2b50562 0xa562ae84850842 0xe12259c2db1025 0x994133872d0152) (w 0x204e16d83790536 0x1cb240ec1370265 0x20c3af481f8152 0x208e05c80429043)))))) (q (q (q (q (q (w 0xfd2412c44f0a8a 0x61c04e48278172 0x20ae15e83969053 0x1fca416c21303f5) (w 0x155c13b83510526 0xd6c3dc47f38a9e 0x9dc3e786a90fe6 0x153c14a84790aae)) (q (w 0x202c40c47b98d52 0x15642ab83c1057a 0x151436982d30aba 0x156c225855f089e) (w 0x5fa14ac2950f72 0x7fc0fd87f3830a 0x20c613c8270905f 0xc3c031808d0d3d))) (q (q (w 0x11aa419c3790502 0xec419483583e2 0xb6c259835306a2 0xe5214ac7b9052a) (w 0xd6c2ac87b9857a 0x6e42644295852a 0x4c405381fa9067 0xd5403582e2906f)) (q (w 0xda414b872f1073 0x27c335483b84d6 0x151a335c3530802 0x1a743da479b8f36) (w 0x3842a3879b01ca 0x83c09681fa81c3 0x1544070855c81cb 0x154406d8559052a)))) (q (q (q (w 0xf7c40c40e1852a 0xcdc13580e1107b 0x1c8241fc2950aa2 0xf7406c84cb0582) (w 0x20fc13380e11032 0x156406d82950aa2 0x3841b582950aa2 0x69a390c2950aa2)) (q (w 0x193c2ac483f82ee 0x12cc31b464f8636 0xca431b48418e42 0x154439083f71082) (w 0x193c2a34637852a 0x157406a80db09d6 0xa542a8863708f2 0x18dc259854e8c6f))) (q (q (w 0x1fa42a346378e42 0x15742ac80d901b6 0xfdc31b833d09d6 0xdac14a85510e42) (w 0x38614a855101c2 0x9c214ac3650729 0xc3219ec37506e2 0x1a7c1b8c279011a)) (q (w 0xa2a1bac29b0d66 0x19e42ad46378506 0xc425784a68c9f 0x19e613c830c895f) (w 0xd543b182dd06e9 0x15621bac55506a6 0x7241264721857a 0x6ac0c181808fd3))))) (q (q (q (q (w 0xcbc33c4841835a 0xb8c0bf8271011e 0x61403684130d3e 0xf240fd81ff08ca) (w 0xd542aa854b07ae 0x2d43b1882706a6 0x1f3c207484381c2 0x21c34f484584ee)) (q (w 0x209641287b70616 0x31c18680450c21 0x211e23181fa8c23 0x23434f813107b6) (w 0x20941a482dd0c22 0x151405a844b0abe 0x1dc1714825889e 0x1141ac84eb018e))) (q (q (w 0x211415a82930632 0x21162a782770fda 0x1564422832f1049 0xe942ab80b508f2) (w 0x1c841b7844f0a8a 0x157c2a585550ce6 0x1514421855b0896 0x193c225844f0abe)) (q (w 0xdbe2a8855b01c2 0x2096197832504e1 0x9c2421c0390265 0x111a19cc3410672) (w 0x20e41a848458836 0x21260c587f89073 0x1112425c1d70891 0x11aa426c4150386)))) (q (q (q (w 0x11a2427c3e10432 0x150a428c415042a 0x7640e684eb09aa 0x11ac0f983da89ab) (w 0x7ce14b876307be 0x7dc0fd806902fd 0xefc1f3855890a7 0x135626a87f887cf)) (q (w 0xa2a42ac3a503e5 0xdd242bc2670512 0x20243c843758182 0x15144278559035e) (w 0x3841cf82c7089e 0x157c1b5883b066e 0xdbc2ad864f0896 0x20ec19b82890892))) (q (q (w 0x112c2af836b073e 0xdbc070855b0c9e 0xcdc1ba864a90b3 0xdac1cf885910aa) (w 0x112c227855f0a8a 0xcde1b7855b0c9e 0xcdc39e832b1075 0x3842aa854b06de)) (q (w 0xdbe0ba81ac866f 0x106a1bac1c3088d 0x88c235464f8322 0xa8c3e5485587c2) (w 0x3fc20d48598542 0x10b42ab485b878a 0xb6c1bc485d8a9e 0x10b42a7885f865e))))))) (q (q (q (q (q (q (w 0x218607083370aae 0xde4431c283060d 0xdd6206837486f3 0x150a1bcc2db06f1) (w 0xc2c2ab87ff085e 0x1ffe25982db1026 0x2172409c2e10805 0x1ffe19b88610ffe)) (q (w 0x15542a587ab0fc1 0x2186197885c8f57 0x2184221837910b9 0xcdc3ff84090f56) (w 0x50c23447ff81c2 0x2196405846690c3 0x2092433c3730ea9 0x9c2434c2db0fa6))) (q (q (w 0x5dc0fc42a7854e 0xb6c431867290d7 0x218e2aa854b0966 0x217e19b885f01c1) (w 0x15143e780b5081d 0x1ffc2a88485089a 0x153c2ab82770622 0x5cc200440f90be)) (q (w 0x103c2ac47cf881a 0xf7c3e1440f8abe 0x15442aa854b104a 0xcdc20780e10622) (w 0xf840c584d48f87 0xe441ad875508d2 0x1c84222855704ee 0x1f0c2a787ab051a)))) (q (q (q (w 0x38420483110aa2 0x219a207c337081e 0x155a26ac82510d2 0xc54251472184ee) (w 0x1c84018825f0962 0xc61f785490aa6 0x1c84018838f04bd 0x1ee42a8403187de)) (q (w 0xd74018425f8ab2 0xd6c259854f06c2 0x1ffc207855f04be 0x1b1a018c3370aa2) (w 0x75c2a38865035e 0x153c1c8831909d6 0x111c2a882bd10c6 0x103c2048443077e))) (q (q (w 0x15640708031066e 0x11a40a1884884bf 0x111c12f835b0eaa 0x103c01884090ee2) (w 0x1f7a018c0e1066e 0x201c284425f8c12 0xcec12f435d81ce 0xc41fb85570506)) (q (w 0x39212fc0e1066e 0xe3e4048361816a 0x111c0d7840f900e 0xc419b83f70676) (w 0xe841ed44a381c2 0x12c615883b70526 0xf9a2a9c20f0499 0x1fe409684b107ba))))) (q (q (q (q (w 0xefc2af84a3081a 0xde42a782770786 0xe7c1b685090aae 0xcdc1fb833b0512) (w 0x132a1bcc03101c2 0xde416083e781b2 0x97c23c844d0a8a 0x201212fc55f0062)) (q (w 0x155c21785430392 0x10142af84b306da 0xfdc19d84490886 0x38419b825f10ba) (w 0x14221bcc4850062 0x12cc207c36d081e 0x128e0d783f70676 0x15140d7840f073d))) (q (q (w 0xfdc19d8449089a 0x157c1bc80e10062 0x1c42207c33704be 0xac4149840f016a) (w 0x1514251854f0e42 0xfdc19d8449089a 0x157c1bc80e10062 0x1e6a1bcc33704be)) (q (w 0x38c3c8438f871e 0x132c1b6835c81c7 0xde415c82c1073e 0xcec12f8449035e) (w 0x384018833707ee 0x10bc242425f8abe 0x97e12f855886bb 0x38e1cf82c701c5)))) (q (q (q (w 0xd6c25987c50a9d 0xcdc1fb833b04be 0xe3a1bcc0e10062 0xde4226854501c6) (w 0x11240d782c70abe 0xd6c2ac839f0512 0xc41fb833b04be 0xe7a071c0e1066e)) (q (w 0x110c144825f86d6 0xcdc1fb833b0812 0xc6071803101c2 0xf12070c0cd0a11) (w 0x104c38e40e38242 0xf84233433784ce 0xe3e18c878e86f3 0x103e339880104e1))) (q (q (w 0x9c2251c2c30729 0x101c33d44b1907a 0x19ee10981f68967 0xd4a363c1130355) (w 0x2e43cf471180d2 0xb7c044830a8e43 0x1e4620583fc8f1f 0x7fa3cdc2df0615)) (q (w 0xb641a947ab82f6 0x1f1616884ca8f87 0x12c23a5c3270e95 0xc42a644b18cca) (w 0x1f7e20a84468063 0x15620ccc0730331 0x200601887ff892a 0x1cf419583f71075)))))) (q (q (q (q (q (w 0x15442aa854b0676 0x1e742ae454b9002 0x15422a5c0310a96 0x1f323cec0310ffe) (w 0x1e740188559092e 0x1114178841a8063 0x6ac04281808f3b 0x11dc35547cd834e)) (q (w 0x11dc25947ff8902 0x35c25184ca8967 0x15442ac803108ee 0x20041b280e09003) (w 0x3b2070c5510abe 0x31a400c02300ce 0x1e941aa4805811a 0x20f6196830c900f))) (q (q (w 0xb42424c1bd0ae9 0x4c40ff485d863e 0x218e0ae824290bf 0x90a432c44d0ac1) (w 0x54c07a486782b2 0x109c40b40f5829e 0x54e05a8358829f 0x21a60fd818503fd)) (q (w 0x15b4008800d0a4d 0x21be05581fa90db 0xff2436c00710d9 0x7ea438c2f105d2) (w 0x1dc06348738436 0x6142344077815e 0x1ca6177872890eb 0x21de1aa806b06a1)))) (q (q (q (w 0x7da43cc2bf0fa9 0x15b4436487b82e6 0x11ec24a839090db 0x149c320881290fb) (w 0x1a40fb487f8aca 0x19cc1a9488183f6 0x221608581489107 0xa2e145885b0e39)) (q (w 0xc3242dc18902fd 0xfb2400c3071002 0x18ac01f46178c2e 0x2226043872a910f) (w 0x11d4445c1b30481 0x614116488d8906 0x2236101888c911f 0xa9a448c06501e1))) (q (q (w 0xa9e1ac835505d6 0x100c1fe818902f9 0x2256140827a9127 0xb7444bc30f0616) (w 0x226e16d84029133 0xb6c1fe81890805 0x22740be8402913b 0x26c1a3489d85b6)) (q (w 0xc2c178843f04f2 0x60416d83fd061e 0x227e04681ad0356 0x228605980af0dfd) (w 0x1f22451c09b01d1 0x1d9a452c48308ea 0x8340bf48a782ae 0xf92454c1fb03fe))))) (q (q (q (q (w 0x21c27448ab8556 0x9cc1de48ad89ee 0x4640c081a8915f 0x22c6420811301fe) (w 0x182c0ac80d70b29 0xe841de48b38aa2 0x22d60ac865e877b 0x1f2245bc6a50be1)) (q (w 0x4341dd48b982b2 0x17041c485dc9177 0xa34141830c917b 0x120c23a8810917f) (w 0x28c28b80b50b02 0x230e086870e9183 0x136c02484830292 0x1d6a462c75b0b7e))) (q (q (w 0x35c46248c79186 0x31c45988c1007e 0xf4c3f348b38bc2 0xfc0e483470fcf) (w 0x227c37182790136 0x5bc0d7830f0616 0x21040d681ab05b6 0x1ece3d986d0913f)) (q (w 0x6040c2818908d2 0x160423d848302ca 0x11d40df88869183 0x221e0d7875b0906) (w 0x23160d7871b0d9d 0xf8c23286550da1 0x724412843f007e 0x6bc4438007118a)))) (q (q (q (w 0x178445e88c10352 0x2004188870f021e 0x1cc416d86ef004e 0x1cc41a58581113e) (w 0x145c45986cd113e 0x2d4450809f0b02 0x10fe06380b30146 0x4dc23581eb0da1)) (q (w 0x11ec24181330796 0x116e1b2845a83d7 0x21d2459c47b08ea 0x209444381a904aa) (w 0x21d61f083df000e 0xf6c1ee88b30b96 0x200408788bd03d6 0xe942e286ef004e))) (q (q (w 0x15f444f873105b6 0x1bbc43a41eb8712 0x116c3684875917a 0x49c1ed83dd10ea) (w 0x11ec23a85c503d6 0x1bbc0138801021e 0x227c39882db074a 0xd3c1a583890afa)) (q (w 0x228404f889f0e62 0x144c05a857d0166 0x31c051843f0712 0x1b3c360871a83d7) (w 0xa5c0f683da88b7 0xe9422d88250fa6 0x15f445e86ef0d96 0x22720f6c70f0622))))))))) (q (q (q (q (q (q (q (q (w 0x1c3c46381ed077a 0x11fc187830b04e6 0x2d40f586cd0b8a 0x10fc1c480c7013e) (w 0x106c1ef83da83db 0x3fc07e84450266 0xe9435781110fc6 0x120c1ef87b28223)) (q (w 0x15401743bd88f6 0x4cc09c80fd055e 0x44401483bd07b6 0xc144128333065e) (w 0xd3c05988bd0dde 0x1b2c0b582d30696 0x144c45081eb0d9a 0x2d41c4857d0146))) (q (q (w 0xe94063809f087e 0xf6a017c1ed05b6 0xa2c1de846b103a 0xbc186827904e2) (w 0xb4c1a588bd0dde 0xb6c1d286cb02d6 0x27c05185131142 0x7ac36681ed069e)) (q (w 0x2cc21f83890afa 0xfa017c0c7016a 0x116c371831f0d7e 0x144c01786cf0d82) (w 0xe242be80a30b8a 0x1b3406380b5087e 0xbe444870f03d6 0x23437f80c10085)))) (q (q (q (w 0x1cda021c02f010e 0x30402ac17f030a 0x21c04686ff011e 0x44602182db005e) (w 0x1dc40c5824703b5 0x11843274133888e 0x304088885e83d7 0xbc043808d0dfe)) (q (w 0x120c461819c8223 0x1c1c0b5875b08fe 0x10c16d86cb0222 0xbc04786cd00e6) (w 0x17841c485c4805f 0x44636c86cc8087 0xc3c18580211129 0xabe0d6811083db))) (q (q (w 0x49c01a86ff003e 0x30c022816503fe 0x7b416e870f0eb6 0xaba182c02f018a) (w 0x49c387875b008a 0xb7401a86ff003e 0xabe01780c503da 0x1c3c3ad80450221)) (q (w 0x1aac3674111805e 0x5b40d78007039a 0xc4415781110356 0x1bfc00f8021061a) (w 0x11d40938035025a 0x1b2c16e88bd08fe 0x3140f682db0da2 0x11fc2524111805e))))) (q (q (q (q (w 0x1b4436582cf08f6 0x3140f682db060a 0xaac1ed42af805e 0xf92155c29706aa) (w 0x22fc25043058286 0xef61558271104a 0x30c08882af0d9e 0xe9416988bd0d1e)) (q (w 0xbc06281ed05b6 0xb6c1d283bc8223 0x7b416988bd0186 0xabe01780c50d1e) (w 0x5ac1dec6c1032d 0x1d6c23f8483021a 0x22c400f884087cb 0xf9435c82ae887f))) (q (q (w 0x1c1c21f86cd021a 0x1d6c02284830222 0xb6c36582dd0e1e 0x44601780c503da) (w 0x43423f84830779 0x1b340b5875b0e1e 0xb6c36582dd087e 0x1c1c01780c503da)) (q (w 0x43423f86ba855f 0x1b340b5875b0e1e 0xb6c36582dd087e 0x1c1c01780c503da) (w 0x209445f8448877b 0x6bc3b1868f04e2 0x22f406182af077a 0xbc06281ed05a6)))) (q (q (q (w 0x7ac0fd42af8222 0x1bfc01b803506aa 0x22fc18684430042 0x1a3c0618271104a) (w 0xb6c16e82d3117a 0xabc01780c503da 0x44401780c30ec6 0xf2c12a8466877b)) (q (w 0xfa1f2c1fb03f2 0xf94100821310ce 0x30c24184750086 0xef415781110eb6) (w 0xbe01780c503da 0x22ba021c159028d 0x19c06340c5821a 0xddc1aa4111815e))) (q (q (w 0xbc31042af8146 0x22c042865c805f 0xb8c1758354877b 0xef4063443f8fd6) (w 0x129623a865e88b7 0x2242310c35b06a9 0x193e0d581a70116 0x177a35cc2eb05c5)) (q (w 0x82c3c046bb821a 0x3f408b822a8d7f 0x69c045811301fe 0x1d4362422b8352) (w 0x80c0ab82428d83 0x1b2e24186ac8d8b 0x80c3c046cd8366 0x120c23a86248d9f)))))) (q (q (q (q (q (w 0xf6c0f7817c8c4b 0x119423382a3030a 0x7bc1ed42a387be 0x1b4623284670692) (w 0xd5236cc4630de9 0xf2c36c846903e2 0x111432886d10792 0xa8c12d8271051a)) (q (w 0x10241ff83fd00da 0x1b440be42a390e2 0x1b415181070762 0xa8e20483ff07fa) (w 0x14f41f0821908cd 0x110c3288183075e 0x1b415184470ee2 0x10241ff83fd04b6))) (q (q (w 0x125c16086268547 0x1b4624487a88c4f 0x135a156c2ad06a9 0x1d741f682c3057a) (w 0x1bbe16083ec8db3 0xab237ac60d028d 0x5140a58717008a 0x15c42cd85f5021a)) (q (w 0xd541b48342855b 0xa34138808d00f6 0xab237fc3af04b6 0xebc12d82710dea) (w 0xa341e28121024a 0x1bfc0638051008a 0xba156c3fd10e2 0xa34156803107ee)))) (q (q (q (w 0x188c3488562855b 0x93414b82ad0d23 0x49c0fa87ad03de 0x96c43882710882) (w 0x3fc0be8121075e 0xff4036828d078a 0x1aec2b542ad87fe 0x1aee24a882a8883)) (q (w 0x21c414682ab04e1 0x1bd61d783fd04b6 0x1b407f80b502f9 0xf1415686f507fe) (w 0x1cf2156c28d07fa 0x1d0405a87290ec2 0x96c017833b0656 0xda41aa46f587fa))) (q (q (w 0x672383c2970dff 0x10bc086870f80ea 0x17a427d85d10472 0x2d438344fb8ada) (w 0xcfc1fb84fb0e7a 0x194412d81650676 0xffc03682ad088a 0xd0a1fbc3fd05b6)) (q (w 0xc443eb44fb8136 0x13f4218838e8e6f 0x1d6e2e985df0ade 0x10bc2df838f09e9) (w 0x152a1c7c5670b7a 0x8e4070454b8dbe 0x15a4217854b0d22 0xd043ad838f0e6e))))) (q (q (q (q (w 0xa8c16d83f709f6 0x6bc43882cf02ca 0xab422286510dea 0xab61ff83fd00da) (w 0x60c07281d50a79 0xfde24b8600871f 0xada27dc2db07f9 0x17142fa854b84ee)) (q (w 0x1b7c30686d88dbf 0x17543c585bc8db3 0x173236cc02f0db2 0x1b642ef85bf0a96) (w 0x1ec014804500a2 0xe7c07881db005e 0xd3c1a4829b071e 0xebc0c183bf0526))) (q (q (w 0x1abc036865104b6 0xd3e05a81fa8053 0x13ec01483db0286 0x1c74141828f0512) (w 0x60c1d7853d025a 0x111c3b884430ca2 0x1b412d82a3055a 0x7ea014c3ff07fa)) (q (w 0x1c25a42ad860a 0x14a21c7c5ef001a 0x152e2c1800d000e 0x152a328c2390fed) (w 0xbcc20c454b8022 0x1b6623586af88ce 0x1c00680110cc5 0xbb432346f58b2e)))) (q (q (q (w 0xd94259464787fe 0x2b405886628967 0x1cde15f83948e3b 0x15e2318c6310af1) (w 0x34c2a382370d12 0x7c38e81fe8eb7 0x1b5c2ca475d833e 0x80423e847701aa)) (q (w 0x2d40fd82170a1e 0x167c279859d080e 0x4b43ad875d039e 0x1a440e581c10dea) (w 0x34c2a382370af2 0x166413b85928daf 0x1d7605a85788eb7 0x34c36b807d0d21))) (q (q (w 0x1d860c581f68daf 0x8641f086af109d 0x8640fb81770d5f 0x72c2bc86f5025a) (w 0x1a4411b81c1039e 0x34c36b85a10a8e 0x1b5e10c88528383 0x119220cc70b0831)) (q (w 0x11dc21b470b90c2 0xafc24186110906 0x132c2a680d50aa2 0x8cc0e7809b01a2) (w 0x25c0e086230382 0x10de0c18760812f 0x171220bc419082d 0x133a20cc2bf0586))))))) (q (q (q (q (q (q (w 0x162c2c385850dd2 0x702311c22f08ee 0x77a04bc0970fea 0xb420e0c0e90656) (w 0x2bc34646e98906 0x18f43184761811e 0x18f605987608c63 0x1d8624184770f45)) (q (w 0x161a3c5c4c90ab1 0x162c2c287ad8992 0x36c3d685808f67 0x25c27781af0c62) (w 0x15323d6c5850b16 0x13ac265831f10f2 0x35c11b85510aba 0x25c23b87ad01b6))) (q (q (w 0x1e2c2a847ad8c62 0x1e2e2ae84eb0aae 0x1eb63d681c90c61 0x8d611a82370a85) (w 0x62c3b645438f5a 0x1fd616f88968faf 0x1eb42a186510ac1 0x194606b84ce8a87)) (q (w 0x7ea3d6c08f0d19 0x8cc3fc47f78186 0x67c38448018dea 0x14da0cfc6910a86) (w 0xc3410c84a10506 0x13cc0e6832b1002 0x128634881ad0306 0x1bf439d82a50c25)))) (q (q (q (w 0x404116836b06aa 0x33c25081df01fa 0x7c40c184f30d1e 0xa963488097035a) (w 0x23c02780510d19 0x16543d185908943 0x14de241847709a2 0x132c2a687a30aa1)) (q (w 0xc3418885370466 0xd5401b868d0042 0xb4c15280e90176 0x31c250848308ee) (w 0x23c1b781ad03e2 0xa963488543012e 0x8434680370fd5 0x7c406382a5061e))) (q (q (w 0x23c0d6854306de 0x67c3fb82a58d22 0x2d4321419f8a86 0x67e3488543033e) (w 0x14de01a80210d19 0x7d434687310359 0xc3c29b86430162 0x7b406346fd811e)) (q (w 0x23c37e80ad0f47 0x1a440cf82dd0dfb 0xcf405f47eb8a86 0x70419781050272) (w 0xcf604b81df1002 0x120c23b83930b29 0x1fdc1c9861e8fef 0x99402080bf06b6))))) (q (q (q (q (w 0x120c23b80cf068e 0x1c1c30940418622 0x4040e6804101d2 0x60c037833d01fa) (w 0x7c17481ad054a 0x128429b868d061a 0x23c34780c7006a 0x150c348819f0dfa)) (q (w 0x150c05a87eb012e 0x21b411c88088083 0x1be0ea81d10392 0x7e205fc021018d) (w 0x14c063419f82fe 0x2fa19ec891054b 0xd842a140bf811a 0x67a037c04100de))) (q (q (w 0x14de16d819f8d6e 0xd641a7803d01dd 0x190c29b461f8e1a 0xd3c30f80ef006a) (w 0x14de2a180b50e1a 0x187e2a882390ad5 0x14de02082470a6d 0x15dc3d0c3650f41)) (q (w 0x8e4276850b0aea 0x1fae04b848308ee 0x2c05680870549 0x10406b85430a6e) (w 0x157c3d0855c854b 0x120c23b84eb0a12 0x104066806f012e 0x7dc1ea86468a6f)))) (q (q (q (w 0x39400347a182ee 0x2fc186834704d2 0x36c04b80b505a6 0x6fc0e282a5011a) (w 0x1bc06685370fd6 0xd3a072c0410a86 0x14dc3f580e50dfa 0x1bc0208247019a)) (q (w 0x101c27040e58a86 0xc7c3ff453789ca 0xc3418884388dfb 0x120423b80b5017e) (w 0x1e842f18407035e 0x91c152808d0c3e 0x179c03785e50a86 0x39602080db01ca))) (q (q (w 0x2d405f83e5061d 0x91c152808d01ca 0x10603780410a86 0x1be2b882390ab1) (w 0x3962b482390a9d 0xad2152c40908cd 0x9dc2b743e58092 0x150e01b872c8873)) (q (w 0x1e8626582390999 0x1c0221cc4390e01 0xc6438047eb80ea 0xb1416382708fef) (w 0x1ffe339846a858b 0x1114223828d0fc5 0xbc413387e49013 0xd523f2c8090836)))))) (q (q (q (q (q (w 0xb32430c29b0152 0x452165c2cb04ca 0x86c43742cd82b2 0x21be109824c90db) (w 0x21d620a821508cd 0x90243cc1d510dd 0x73422448878932 0x89c0818228912b)) (q (w 0x8a60e481a6844f 0x1122354c6a90aa1 0xc6c27c489f8392 0xc642f248a1862e) (w 0x13da281c8a10a06 0x602450c5cd063e 0x6241fc88af80da 0x99c13582c88313))) (q (q (w 0x140c45085d89167 0x228608583ba8a07 0x22f627a83190b79 0x230618581890351) (w 0x1efa461c68d0cb9 0x178a462c3070506 0x2302463c5010632 0x153c2838525011e)) (q (w 0x154418f83190aba 0x8d431884eb01b6 0x8d611b81e10622 0x8d40f080d30c61) (w 0x2b605688c2846b 0x141e04786430162 0xfaa292c087018d 0xa0c22448c182ba)))) (q (q (q (w 0x9dc38048c9860e 0xebc1a184429197 0x233613483b304de 0x1ca2467c49507d9) (w 0x36c01747298652 0x7ae17981ea91a3 0xef23f1c3af0fc5 0x12342d743bd811e)) (q (w 0x14f6008853c91a7 0x116a070c02f01c1 0x12543dc445b8c86 0x1abe08186ae8f73) (w 0x2322166c48f0599 0x2431948c9865e 0x1f7635087dc8c67 0xa9a19bc26f066d))) (q (q (w 0x8c445c42a78e1a 0x10e11980429173 0x1de2404c6a51011 0x123422c4487890e) (w 0x1ed624887b48ef3 0x1f2246ac233028d 0x8bc3d447c98462 0x23661c582fc91af)) (q (w 0x70246dc491072d 0x8cc315409b8136 0x1cee347873a8383 0x1ee229ec1090a79) (w 0xdcc0f947b98712 0x1aee1c486ba83e7 0x121a45cc4971171 0x122c14a44878896))))) (q (q (q (q (w 0x16be24c85ae91bb 0x70246bc48d11ad 0xafc1f241c1892e 0x152a1f2c38704ee) (w 0x10741ff454b8b06 0x743f742ed85da 0x1fbe1058778883b 0x9320eec1dd0499)) (q (w 0x139246fc1bf043a 0x144a470c5cb057e 0x932471c4c7057e 0xefc1dc48e5837e) (w 0x7140df87f891cf 0x60400281128ff3 0x236613b88d891d3 0x23ae2e582770bf5))) (q (q (w 0x1f52476c0ff0225 0x21407748ef857a 0x232e24088ca91e3 0x203a395c0850e55) (w 0xbae133826b05d6 0x1ba2407c0db01c1 0x35c11b84cb046a 0x156411b822f0a8e)) (q (w 0x36c11b8551046e 0x8be11b822f0a8e 0x16fa11ac1910889 0x11a211bc4db0582) (w 0x4425f46e9844a 0x23ce2f88007001a 0x2432e83bd0d1d 0x23de02081a891eb)))) (q (q (q (w 0x11a247cc37708d1 0x18c0fc48fb8ce6 0x23fe04181a891fb 0x14242a884b30abd) (w 0x14260bb86468967 0x157e0bb812d03ed 0x17ca323c3c10ddd 0x101e2f885ef080e)) (q (w 0x1c006801101e5 0x5b429e4901875a 0x241600880ec9207 0x241e27082c10b8d) (w 0x128a484c2db0f6d 0x7ea251c48308ee 0x85e0ff8903042e 0x7da485c3a507b5))) (q (q (w 0x8c0d4490d82ee 0x6a2487c177107e 0x8e011810f1206 0xc3c34782810e65) (w 0x243435747338616 0x6aa357c20f025a 0x1122488c01f003a 0x106a489c289050e)) (q (w 0x1bba48ac17702da 0xf741f4491782b6 0x246604481a887d3 0x6aa48dc79d113d) (w 0x8540fc491d8122 0xe401e872c923f 0x49c100834e9243 0x11d410588629247)))))))) (q (q (q (q (q (q (q (w 0x36c27889258906 0x139c06c84c509fe 0xbc1b5850506da 0xbe404688ac924f) (w 0x4400380ee915b 0x71448082ec9253 0x1c297492b8392 0x24b62e08011001a)) (q (w 0x24be2e1810d0acd 0x1516018822f0a89 0x1582498c4090889 0x119a499c22f0472) (w 0x1242e349358426 0x24e621785f6926f 0x3400880070a69 0x8bc21586e49277))) (q (q (w 0x24ee2ee893a8dcb 0x340088007074d 0x441c7493d8bd2 0x24fe0178484871f) (w 0xb6c3a2873306a5 0xa0c14686089283 0x9fc14386089287 0x1b4611786d0928b)) (q (w 0x8fa0f4c22f03d1 0x49c0a2494782b2 0x251e10089469293 0xee24a5c10d0d81) (w 0x14521dcc4bd01d6 0x175a25ec5db11f2 0x110a47cc42b0862 0x166a4a6c3b3075e)))) (q (q (q (w 0x17fa306c7190c1a 0x1f724a7c4970926 0x254612e825b04c6 0x210e1ed81f31085) (w 0x1cfa4a9c2770569 0xc7415d473f8206 0x6dc0d8849e8577 0x6de100823e8363)) (q (w 0x70218ec1310d01 0x8bc120449f835e 0x255611784848d03 0x8bc49f4957889a) (w 0x174c2178956927f 0x10340e8844692b3 0x257624c824292b7 0xba408c4991021))) (q (q (w 0x1024234495f86d6 0x1a06101868092c3 0x14ca4b1c44f0bad 0xf841524965843e) (w 0x234a4b3c44f0bae 0x8bc1ae496982b2 0x176c246895886bb 0x164c2bf802f0ad2)) (q (w 0x55c06c84d892b3 0x6cc06a84f692d7 0x15a44b583a312db 0x153c2c989590bb6) (w 0x8bc0cb43a38afe 0x23e647c8484832f 0x122c01789570afd 0x174a4abc5db0b9a))))) (q (q (q (q (w 0x255c4acc569085e 0x221a1d1c3a301b6 0x164c2e6822f0ce2 0x173424c893e8ce3) (w 0x1752443c569085e 0xf7c3f0493f82b2 0x19fc27b83410672 0x24fc11f81af0366)) (q (w 0x19c4443844f0bae 0x15fc11785a90ba2 0x12641d1854f0ad2 0x8fe2e985cd0b26) (w 0xf742ea82cd0ba5 0x153c2ec837708d6 0x80c28a82010746 0xb362c9857f047e))) (q (q (w 0x8bc47c837712c1 0x8042e68499005e 0x175a338c2030a2a 0x19c422784bd0812) (w 0x8fc1008203059a 0x11442b4857f0b26 0x35c26c423f8746 0x12f610e8964859b)) (q (w 0x18e401789550afd 0x19c62e685d90922 0xb320a8c1510ba9 0x5542ea4047808e) (w 0x5c0a8804702ce 0x173c2d3814b028a 0x5e086822f0a62 0x66a023c3c10ba9)))) (q (q (q (w 0x1914086822f002e 0x153c11f863903ca 0x65a00bc5690afe 0x153c2b4810d0c72) (w 0x5e33880170afe 0x5440aac1b10771 0x8bc29885cf028a 0x4a40aa4145821a)) (q (w 0x4340238017028a 0x153c2b485310b9e 0x19c422786390bb2 0x15a200bc5d30afe) (w 0x174c2ea849506ba 0x11e2bf802f0b9a 0x75425e89670a65 0x239c498412983a2))) (q (q (w 0xe842e9810d0252 0x11e422785d70546 0x15a42bf8017008e 0x5e11f83a30a9e) (w 0x1452023c06d02f9 0x804101896106fe 0x80c06785148253 0x25ac117823c828b)) (q (w 0x164c4b681450a9e 0x36c00b85690afe 0x81445a4017802e 0x25a42a741458932) (w 0x5462ea857f0bb6 0x164a0aac22f029d 0x197c2bf415182a2 0x119a0bec49902cf)))))) (q (q (q (q (q (w 0x175a0cbc18d0316 0x1e432e41b1883e 0x24c414680e283cb 0xa341c040e38cfe) (w 0x8fe33f893112c2 0x111a0a7c14f0bad 0x10541e282cd851a 0x5bc208435d909a)) (q (w 0x53e11f814e82df 0x176411fc3c107d9 0x153c0ac85d30932 0xe062de85d5057a) (w 0x145412281af029d 0xe040be82010406 0x153c2ea85d302b2 0x15fc11785a90ba2))) (q (q (w 0xd6c3dc414f8932 0x1734017814e82fb 0x13da0a7c1510b26 0x80c0de851501be) (w 0x124c117865f048a 0x5e44094381927e 0x52408587cc8747 0x153c1c085d88773)) (q (w 0xe062c9814f0afe 0x20e20b3c49702cd 0x1db423584130792 0x59c1b582010252) (w 0xe042ea85930afe 0x153a094c14f02a2 0x164c09485d502b2 0x53e02488d48253)))) (q (q (q (w 0xc5c2e482bf0d29 0x10a430141518726 0x2ac10b41678846 0x7fc09b822c842f) (w 0xfec014438183f2 0xf0c224441187f2 0xc5438044bd84e2 0xc5c271427584ea)) (q (w 0x18fa0a8c1510726 0x18fa298c52111c6 0x14c41b2860711c2 0xaf426f415182a2) (w 0x1d2220cc41909ae 0x128a298c553026a 0x12242f044a386ca 0x10c4216856e8aa7))) (q (q (w 0x16a60d987688b4f 0x1114177828d0685 0x22e42fe42ef888e 0x18e635d85908b9f) (w 0x18fe364884909d9 0x1916364872309e1 0x197e278823309d5 0x19c6084800d1251)) (q (w 0x1a5601581d90139 0x52a364c6a10bdd 0x17bc1c7414b808a 0x1c8e0ac87c0871f) (w 0xc443a4c419072d 0x53e0ab814e8ed3 0x11ac12a83d106ad 0x86c055846903f2))))) (q (q (q (q (w 0x3b40d340ab86ee 0x164402484d084ab 0x1a7c119866286af 0x17417b80708f83) (w 0x1474105860080bb 0x204e13b88ba85ef 0x2352424c8d30b95 0x12643154887824e)) (q (w 0x90431582f6916b 0x34481891e8c57 0x1804226858691ab 0x23e622785c691cf) (w 0x18043d4c7a90b0d 0x95607882549253 0x111a49fc41f0b8d 0x6c42ec4915922a))) (q (q (w 0x1034223416782ce 0x169c4ac41b183a6 0x174c21485f683a7 0x8cc12145a78d46) (w 0x1c00884b68d47 0xaf411f4011801a 0x6e08d801a847f 0x15e219bc3370979)) (q (w 0x4d433844bd889e 0x10ac213856e92ab 0x255c49c857292af 0x16141f284ce9273) (w 0x9dc18b870087cb 0x87c10e890092b3 0x1254245860092cb 0x20c41488fe92cf)))) (q (q (q (w 0x3fc08181629053 0x152c226854091ff 0x113c226860492d3 0x1634225858892d7) (w 0xa6c07b496b92d6 0x99c414496d84b2 0x462f6801092df 0x17224b8c2770be9)) (q (w 0x162a4b9c4f5063e 0x19c433d4975863e 0x25de33e89030cf7 0x25e6282831f0c0d) (w 0x172a4bac97509dd 0x176a4bdc51306ca 0x186a4bec5050632 0xe4c1ca8973057a))) (q (q (w 0x10b42fd4973871a 0x13242e1497f8bb6 0x260627a85c90b8a 0x1a4a4c1c8b70a79) (w 0xf0c1a146938a7a 0x2616498867f10e2 0x18c3d583d50eed 0x259443847ab8a7e)) (q (w 0xbbc14689610686 0x259620489310cfe 0x225a4c3c20f0abd 0x26260d5830f004e) (w 0x262e2c284210b15 0x3ca495c1bf1255 0x17da4c6c0890122 0x180a4c7c41f0842))))))) (q (q (q (q (q (q (w 0xafc2704991884e 0x121c2fe49938b8e 0xaf44bd49958c02 0x172a4bdc393072e) (w 0x22c24cbc5c7090e 0x266629f8841004e 0x266e188830b061a 0x263e4c789910bf1)) (q (w 0x17fa4c8c9970b91 0xa344224995932a 0x5b448d83c504ce 0x1212422c1c90fa2) (w 0xaf44ca4997931e 0x107c2ff49919322 0x24fe49f85c8933b 0x171a4cfc4270be9))) (q (q (w 0x1c7a4d0c5c3084e 0x26224d1c53d000e 0x1c48249a585b6 0xde2084c00d0212) (w 0x1dd42c34379843e 0xc3c1408346920b 0x102440443478616 0xf8420b8378934f)) (q (w 0x140c04417843e 0x1f3408e81130fa2 0x227e44f8447082a 0x14fc0e2890f01dd) (w 0x5bc3bb867104b6 0xe433e898707aa 0x84c486817703f2 0x6ac08b890282df)))) (q (q (q (w 0x84c33e886f0352 0x261e0e289a28eef 0x12124d1c13f02c5 0x6443f449a992d6) (w 0x1f943e6419191fe 0x56c1f649ab8d4a 0x17ea4d6c3c10586 0x180430385cb047e)) (q (w 0x9c089423f889a 0x1f4447487cc935f 0x258e4b1857e91d3 0x26c641386b91045) (w 0x15024b7c96f04f5 0x26d61c789b38896 0x242a4dbc44b0bb5 0x23c4d249b9869a))) (q (q (w 0x23841b288e2934b 0x13fc18c85d491c3 0x17d421685d49377 0x146c2168514937b) (w 0x15fc1f2857c937f 0xa5614a89be87cb 0x15fe27783190afd 0x15fc22682950909)) (q (w 0x269420c874912fa 0x8bc1f24295819a 0x238a14ac9a5052a 0x18021f2c3970f4e) (w 0xf961f284e50c5e 0x18be1c6857f8a06 0x8ac47f81850499 0xa544b589971356))))) (q (q (q (q (w 0x644222422b819a 0x128c2c342959236 0x8bc2c684cf0a1a 0x34c06b80cd0456) (w 0x128e3d984ee8457 0x140c1f2c0cd07c9 0x8ac0e481c7071a 0xe34047857e8f67)) (q (w 0x8ac0e380cd0392 0x238e0bc871e8aff 0x246e2bf87b30d1a 0xb6c05986a11281) (w 0x15fe48d857f0f66 0x24241a387e710e1 0x22c1c687b385b6 0x7240e3857f0c5e))) (q (q (w 0x15fe06b80cd0456 0x16342c486fd0b15 0x6bc4cb822f09de 0x25ac11581c9038e) (w 0x1242e441c78afe 0x24dc270422b89c6 0x1760c9805c89c7 0x22b20c9c08f11ed)) (q (w 0x34c348457f80fe 0x1bf600788f48c5f 0x254a283c2f90a0d 0x40c20b47e78716) (w 0x22b603288fc882f 0x45215dc3890575 0x8cc30a4115891e 0x185624789ac8713)))) (q (q (q (w 0x215a47ac00b1361 0xba4175485784d2 0x1b0621286c085d7 0x1b72379c2390de5) (w 0x108421d46dd8462 0xd361a681fa91ef 0x5423f2c6a50fc9 0x8bc3354151870e)) (q (w 0x19ae00986fc870f 0x215a15dc4910575 0x125c3914287850e 0x1c8e21688128dfb) (w 0x1b72408c22f1021 0xf7c42144938926 0x204e01b843e8dbb 0xd0c130879f04a9))) (q (q (w 0x243c33a88090816 0x5dc0fc820f107e 0x83c1ea82ec841f 0x3040fc81ff041a) (w 0x5dc06981a90ff6 0x24ac123855e841f 0x83e0bb820f048f 0x1c344b6843f04a9)) (q (w 0x4740d5808b010a 0x83c06b8295108a 0xf92107c38d038e 0xa56069850301ae) (w 0x23c2107c38d041e 0x2d410743e58116 0x72414a420f838e 0x25ca107c20f071a)))))) (q (q (q (q (q (w 0x244407680370c42 0x34c17c866b0c86 0x23c0d481750356 0x6ac0b687e5016a) (w 0x26d214ac08f0352 0x7244c7848506c2 0xa540e281bf0082 0x6a214ac20f038e)) (q (w 0x23c14a8177048e 0x1b620e3c1c7041e 0x20b40fc816d0796 0x83e05a81c70426) (w 0xd0c13086d50c9d 0x111422487030826 0x19c40ba81170242 0x19f441681f90a62))) (q (q (w 0x2d443780d30426 0xe34437820f11fe 0x19c2107c0d7038e 0x72436c834f0276) (w 0x19f410781c5037e 0x19ea09dc1c70426 0x35c3a4420f8a7a 0xe340698503048f)) (q (w 0x87447f88e4852b 0x35c3b4889e86c3 0x71c14a81c90276 0x26141e387548277) (w 0x724204896505de 0x4ec1c680d3052a 0x261c3bb413b838e 0xa56109867d0d5e)))) (q (q (q (w 0xd8414a899b048d 0x71c09d808f01ae 0xb6c3d98896848f 0x4ec047838d048e) (w 0x22bc4c4424781a6 0x2d429842958352 0x111604787770817 0x1400580690679)) (q (w 0xbe433584450302 0xd8404781c90352 0x7240d589a701ae 0x4ec04781c7048e) (w 0x182c11b86168277 0x4ec06d80d70bc2 0x161413b857c8303 0x91e22784ce838f))) (q (q (w 0x113c277436189c2 0x1f9a2afc5010a63 0x16fc11b860b8092 0x17842e684db0bbe) (w 0xff230bc0d70276 0x36c30b467584b6 0x61447681a48c2f 0x69616087e6830b)) (q (w 0x3c233dc36b0cd9 0xb442c046af82ea 0x1b561178587099e 0x12ce2ad84b30061) (w 0x181a36cc44b0c01 0x60440747038896 0x1cbc30987be8e93 0x1084368476985b6))))) (q (q (q (q (w 0x203e16d83508f67 0x153c35488cb0aa1 0x39c37784ca907f 0x15343bb8073107e) (w 0x5342ae85590782 0xc420b87f9049a 0x155c3a482130c2e 0x92c22240e78c2e)) (q (w 0x25da073c74901ce 0x39c43788e5038a 0x5bc3a48213082e 0x200c3e840e78e92) (w 0x39c0c0854482df 0x23cc18b893a81cf 0x113c1c741818a66 0x113c2c241c58a96))) (q (q (w 0x178a1c7c5f70497 0x161a20bc581089e 0x132e2fe8445889e 0x17fc2ea83170bc1) (w 0x185e227858a8a97 0x5d448c47498c06 0x100417883468eef 0xb7c3c781790112)) (q (w 0x1fe6044868a85bf 0x13a4401c1bd0381 0x134241fc663096e 0x210e119859b05a2) (w 0x210c2a381bd0f15 0x143a3c5c65f071a 0x12ca422c5a10f4e 0x32c42282330d3a)))) (q (q (q (w 0x44a259c38d0f16 0x18c44d4411b8236 0x211607384b28d3b 0x140c4228991072d) (w 0x199c2794845871a 0x1c843e087fb010a 0x13ca42bc84501ce 0x20fa44fc1770d6a)) (q (w 0xc444f87ab0e42 0x1eae42280e710ae 0x161427781bd0991 0x39c11785790b0e) (w 0x22be14d880690af 0x25ea472c38d0a06 0x23941c685030152 0x18d43d588571252))) (q (q (w 0x1ef617087bc91cb 0x20fc3de80a512f5 0x39c2a2892911ca 0x140c42287ab10ae) (w 0x12ca3d5c635071a 0x12ce073865f063e 0x4c448582ab0559 0xab61d280b90536)) (q (w 0x1ef60ba80890e3d 0x1ef401882ad107d 0x12ce25987ab01ce 0x12cc0bb808f0e3d) (w 0x263c34e44b38f56 0xec41f469d81ce 0xb6c16f835306a2 0xe34073839306b6)))))))))) (q (q (w 0x12cc2a287ab0d3a 0x25e43d9861a85bf 0x12cc16f89750c32 0x8cc2ac42df871a) (w 0x205433044b38b36 0xdba2acc4b5074e 0x1562333c6a70cce 0x1e43334559855a)) (w 0x156616f855900f3 0x14741ad80a707e9 0x12dc30087a70726 0x29e16f80790ab2)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14351864145614343323654),(3,1026919682631073927),(6,1026919682631073931),(8,98967590600816),(10,657604719695413264),(11,117660227911766),(13,1368201),(17,68915671629080378624761991),(18,109413756493959),(20,1121530463943147702),(23,1835103),(24,6308741166),(31,12885680192),(32,14429921343),(33,508942495175229454),(35,950361788171845811),(42,73146911988722181250105483),(46,134700644655253),(55,12214730815),(59,10268860558),(60,842273745901084806),(73,73449696845934305800806534),(75,12416393279),(77,537330963897042314827213799568),(80,103366643826845),(83,343045836832981472534839148436456301379672),(85,1139547057717338269),(86,56524034273455306490036310),(94,121508719665298),(95,118210855911559),(98,7342335622723857211439),(112,138553499066414),(113,1139547611231355057),(114,117659958689855),(115,1116998822741934174),(117,23757471843),(118,873790146729820294),(119,873792345753075846),(120,873796743799586950),(121,124804368777350),(122,122105197422654854925770786),(123,873791246241448070),(124,873793445264703622),(125,873797843311214726),(132,1026919682631073959),(136,14161174670),(137,11275657350),(138,544997684567400496),(141,11208302726),(148,117660630597718),(153,9187577545776375971992),(157,7121267441558950232111),(162,4612194978515957276719),(165,644048834728902694),(167,355820107844632593),(168,76171476923422913241817175),(169,14094516411),(170,576523981135003707),(179,136355683942519),(180,136355885326525),(183,101167352135857),(190,121503618965583),(191,1089971177462849682),(192,74961665921321318558793817),(194,6973698022811108556934),(195,116560246309013),(196,134704335896755),(199,1134992872366907451),(200,9187582036731216961680),(201,118209782366271),(203,139104060121269),(204,5571448169104933314610),(207,73146948904731627220058258),(210,4169428079254035374094),(216,1121529912375025817),(219,6973445756352803045424),(224,62126769504303),(226,8929061900173704495227),(227,102260420436026),(233,14362787959),(238,74960522106096258035064984),(242,64684283546847403920375894),(243,1720459),(244,549472143847866394),(245,134706416558269),(246,118211594076303),(249,139103389196475),(263,76472970675220451356410024),(264,106115422896285),(267,8412557571358597644445),(272,851266649557827642),(275,1135012671898730652),(276,1121502422369714342),(277,1116971880478531599),(279,516155),(282,1121523863249158325),(283,1008885488952279121),(287,76171476797310576722665520),(291,837748703783444496),(293,102262836715622),(297,1522279351851835410),(298,7158165463545855164550),(303,139103322177744),(314,4353868498393367126038),(317,13423403142),(323,1135044011537080521),(325,76171514204266814009671880),(330,73147945024407458219982998),(335,423389497565749318),(337,1139547611231699126),(338,1139547611231781052),(339,1026935627563204762),(341,124258572648602),(342,138554706976907),(343,16980197533),(349,66526963687497),(354,8412728724089973784721),(357,15034097808),(358,1121530463271854264),(360,508960090515767313),(367,5111781293693671156571476668981342),(369,1089988771796639890),(373,123709354041488),(374,9298276039463032750258),(375,75264635291046463315312792),(378,837755299443515453),(379,1134992875521056829),(386,138554371571901),(398,12617998475),(403,8412692696941886718105),(411,626472923923361617059356541097),(412,9187505488733100589209),(414,7158142929604665491590),(418,74961702841849758124474568),(419,74961665925842512922214550),(422,995407130697097386),(423,12617998506),(427,864770297587687439),(430,9335173998771600531624),(432,1089973374069727248),(439,842273746773524627),(440,118761685852295),(442,1121529912375042229),(444,139104597057709),(445,123709555384477),(448,76169411027718040785748122),(449,9335169527061367455961),(451,73753441105019577429360699),(452,576496490189807633),(455,133053390217318),(465,133605830877331),(466,1982691),(467,80273610948710),(476,4908803693395658425343438026563598),(478,100615448510550),(482,15638003880),(492,1022428728394137754),(498,873798944500670602),(499,15099871248),(500,1067423488015138864),(504,133605092442251),(505,968379483135492160),(506,14765211787),(507,138547123159105),(515,1135043461781430389),(517,106115422945453),(519,76473745632148872733720770),(520,1121529912039489715),(523,1089994267609227360),(524,9664471121),(525,1135041812513849524),(526,118211594018951),(539,102816753819818),(540,450645841190621766524854517782),(543,73147908202978552159813771),(544,1008906378531954727),(546,102262836715632),(557,824243403734728790),(579,563016481593081918),(585,66524816007216),(589,1026937276897755330),(590,14765154446),(591,101712409403439),(592,968374534997680271),(593,9150422813660022259768),(594,427877702755115056),(595,14315123807345938333762),(596,3318099),(597,3318105),(598,14942313105852063088706),(599,2028473718482946740671569197580354),(600,626472622208469602207538938050),(601,12885819455),(602,1089951383434608754),(603,80273610948720),(604,702641815480746012),(606,864793391291850816),(607,1116972981198831736),(608,508960089509019662),(609,56523849801498870239707192),(612,4464621029226963206169),(613,133053390217328),(618,76473745663674070997852354),(625,1089950282311655439),(628,684627416971264024),(633,1094477526070509718),(637,134156727894231),(641,1117015867252736089),(643,968376736503939206),(644,76171477315281164759933111),(658,118207835955342),(659,819735405792378934),(660,837749804301860922),(661,968389381491712064),(662,837771247530205330),(663,80273610948686),(664,837753101829955608),(665,963869287847886934),(666,1008886590141939808),(667,9298248963432396005392),(669,824256598411174023),(670,1026919683100868776),(671,14161469587),(672,1135006073687965820),(673,1094492917286953099),(674,12483018798),(677,1117015867252408409),(681,123153960378464),(687,1089973374606598168),(703,118207634554904),(723,16242098295),(724,553978492321456153),(727,563003284097818672),(743,8928737577770762493977),(772,133605160050886),(773,3800421136337515962385),(774,105562780344367),(775,508960089509019718),(776,65289927052778482837356623),(777,8412728726839155589314),(778,4464621029226963132433),(779,1116994970424639603),(780,1117015863091576921),(781,1117015863091658841),(782,4722875425365827190801),(783,123157516910655),(784,13557252189),(785,74960263653474105802874928),(786,544987786076618777),(787,508963937799643153),(788,100617260548153),(789,76168082596369125979127855),(790,702623118883528763),(791,12215066687),(792,12886425663),(793,8412683683694915035271),(794,16644751479),(795,623997044361353740367232049351),(796,864753257372385344),(797,16644489335),(798,118209782177926),(799,1116992773347090489),(800,8965991420966902775942),(801,118209782169742),(802,1116998270905163831),(803,38690090848697359345778705),(804,4169256928722152669222),(805,118211527385238),(806,1802379),(807,873799495061913738),(808,106115354804240),(809,139104596893867),(810,563002184586190904),(811,995401079087431744),(812,1121523864993988761),(813,1139547611231568050),(814,963850593868234838),(815,105563317329944),(816,1134987379708313724),(817,864771402066083904),(818,9335079445721964413122),(820,1802435),(821,13087727702),(822,16980418780),(823,963875885588340800),(824,1026919682631098536),(825,1139536064882999490),(826,134156727894211),(827,1117015859333111863),(828,972895730502123655),(829,16980418785),(830,16980418748),(831,1139547611231617208),(832,576496490391207965),(833,133606032556210),(834,16309330098),(835,1139516821147631770),(836,12550586510),(837,118761685434515),(838,7932924192900087103622),(839,14430003350),(840,12886392895),(841,626472924476817994559859818664),(842,75263602025642968384438417),(843,1139547611231748312),(844,136352327802993),(845,16644833409),(846,76171477310755574631104606),(847,80273610948654),(848,16309330130),(849,576496490458251311),(850,16711983288),(852,1117015867252219950),(853,38690238458686994794610744),(854,562985691710423069),(855,7158178974346951868550),(856,118761685803158),(857,8412683687543608795336),(858,824256599552082054),(859,102816753819802),(860,1089992620221554834),(861,62128917250127),(862,797171222059466766),(863,4612230989720588845085),(864,4464503913093844484121),(865,2398355978600480645134),(866,38688024583653331476652049),(867,828762948025630854),(868,15369650290),(869,563002184586166301),(870,4612113896129807228953),(871,4464404833902310916125),(872,563014832191422523),(873,14765670587),(874,8264979093723716190271),(875,76473487157030168680571050),(876,138546720432240),(877,118211057508499),(878,9335070427526318096539),(879,504454841151078414),(880,4722659250934244638749),(881,427877702687981597),(882,517946396499173414),(883,1139531665628430507),(884,626471412470831097305934168220),(885,4169243409676597600270),(886,9335079437474352136386),(887,4722875446807444717585),(888,8596714219736106721327),(889,463901001410535438),(890,864790096045736000),(891,5571448169104933314598),(892,120960373448851),(893,139104060407989),(894,4169450602749730758703),(895,123708817096858),(896,4353868498943659786262),(897,1135043453794582643),(898,851250702679785520),(899,15101173914),(900,12550815914),(901,139104597278893),(902,1597594),(903,35666521691353802938302489),(904,120960373383315),(905,508958989057720337),(906,1139544860908855483),(907,9664208945),(908,79169199677487),(909,4464621029226829250616),(910,864793943195304000),(911,100617260548230),(912,133603213631627),(913,3837386685927263756335),(914,623979815139066190117922373786),(915,123704655822982),(916,8412728729038313152706),(917,12282126478),(918,133605092835482),(919,15101214925),(920,118211594215559),(921,8412710711340798935190),(922,529881862313000388621442007054),(923,4722803383716721319953),(924,1026944424931295426),(925,564568668109027016408521334934),(926,9187505493132019597506),(927,1116998273120706712),(928,15369683039),(929,963850593868234847),(930,14094540954),(931,1094477526070542490),(932,1117025760978100344),(933,8412683683694915371161),(934,14362894431),(935,117657408626704),(936,14362075182),(937,14362214495),(938,1139547611231781084),(939,52231164854320),(940,1121530462131003561),(941,963875878675734592),(942,105563518664762),(943,133605160050838),(944,436897547668676625),(945,16980222106),(946,133605831188693),(947,576496490391142429),(948,8966144564247370727618),(949,553996086655246361),(950,139104597319868),(951,1121530462063894697),(952,136905573990569),(953,118211594494102),(954,968389926616694843),(955,968376736571383955),(956,4612235521359776063548),(957,4612235522459623473214),(958,1121520016703504534),(959,4464621024826768957457),(960,544971293200973880),(961,436900847076180033),(962,12617998514),(963,4501537040869876047934),(964,124808664146098),(965,5030512996625194203802504107065407),(966,8412728726838417309849),(967,1094493471136735379),(968,1121529913046376658),(969,38690090871215907842564121),(970,4722915988551550877758),(971,1099011914909311159),(972,508966138500882511),(973,1094493471136465043),(974,76171514204269013099806900),(975,1094477526070411403),(976,100065222320144),(977,118211594109078),(978,995365892903387224),(979,4722929486155689426973),(980,56219773541577958393364542),(982,968374534997622918),(983,15235514578),(984,1022381993579307078),(985,4612231016111619686459),(986,4464548950739855573017),(987,118761685926023),(988,62128917282895),(989,14765670605),(990,968376736503980166),(991,972895731106513090),(992,864771402066083903),(993,120960574505107),(994,5313171253318866632750),(995,9187491976835109552322),(996,576496490122706969),(997,1121520017039089872),(998,8929061902373466046630),(999,1121529911972421813),(1000,101167352135848),(1001,15906521293),(1002,576514084523606095),(1003,1139544861244334261),(1004,544999334170386520),(1005,130307229155533),(1006,9298276039463033012434),(1007,1139547609419415733),(1008,76473745663678469782438082),(1009,15638003879),(1010,9298280542510085734567),(1011,463918595744325646),(1012,1121502422705299632),(1013,35666890743346460969328665),(1014,4169428084752130891850),(1015,4612235521359776063517),(1016,4353900032388126924879),(1017,1089975025887764626),(1018,1094492917018550406),(1019,4353868498392762753046),(1020,118761685704851),(1021,133603012305043),(1022,1139540462862344379),(1023,9335115476166841483452),(1024,864790096045735999),(1025,544997681681260569),(1026,118207835914375),(1027,7453178230496528416856),(1028,136905573728423),(1029,1067423488015138896),(1030,100615448510510),(1031,133605428486346),(1032,436884901942657053),(1033,73147908135406415270502539),(1035,4722897970853902270523),(1036,9335169527061367455956),(1037,118761685926041),(1038,103916332474506),(1039,1094492920508293259),(1040,1094493471136735385),(1041,14094393483),(1042,9187505488733838868674),(1043,14765482123),(1044,534855084556336815274632355976),(1045,4722875442960160981071),(1046,1139516821147566234),(1047,8929066404872709161106),(1048,68916704772860842610278535),(1049,4464621029226963197977),(1050,9335115471767922434203),(1051,103366643654795),(1052,1089992070465749194),(1053,133056008208589),(1054,1013428126947156118),(1055,58034047809302028981575727),(1056,8929061901822569136274),(1057,58033752440696275544301615),(1059,9335119975917305544858),(1060,1134949991413407792),(1061,1121523865061171353),(1062,1139547610493149365),(1063,139102986395821),(1064,1139547609687875765),(1065,8929070911221921120426),(1066,139102986281117),(1068,1121520016703463627),(1069,1103514961828012178),(1070,4464621025928226742289),(1071,102816283836555),(1072,14765236363),(1073,4722875425365827223569),(1074,837769594638655542),(1075,4722875425365827223599),(1076,102816485294234),(1077,1094478076094898330),(1078,139100771664029),(1079,1139516821147680944),(1080,133605831155925),(1081,1139513521471725722),(1082,1139547610761617589),(1083,14765605011),(1084,9335174003719671251113),(1085,1094478076094881962),(1086,4538408002222931247184),(1087,73450582312183234219262006),(1088,103366643761299),(1089,9335079437474217869466),(1090,752135225852944398),(1091,770151273629868046),(1092,14429610126),(1093,4722659250934311739417),(1094,3505174140419878133785),(1095,9298023808193931870364),(1096,873796744135131270),(1097,8966135548799832473746),(1098,1121523865061089449),(1099,118211594076294),(1100,118207567519878),(1101,133605831139506),(1102,8966135551548611543186),(1103,1094477526070378630),(1104,752166015937077318),(1105,8265118731706551206032),(1106,427877702419480601),(1107,4722659249284171669521),(1108,73147133372170714242826386),(1109,138554371711148),(1110,103366643605651),(1111,5682223245426000904280),(1112,8929061901821495361670),(1113,14295900304),(1114,4169401045560502714415),(1115,15369437304),(1116,508942495712141337),(1117,4353900032386247614511),(1118,963853889651286094),(1119,128107534688406),(1120,4722875449006535221265),(1121,6752183951195412414550),(1122,1049457474863251650),(1123,8929233021562488823895),(1124,1121514518809747640),(1125,31133418919791602168225814),(1126,1121522216330772632),(1127,508963939007725616),(1128,1581151),(1129,68723839295536),(1130,626466575550026989830371754123),(1131,563014830916116539),(1132,4353895520541424107599),(1133,544988887534731344),(1134,563003286044147741),(1135,1139516820879220912),(1136,9297861653862831333457),(1137,1094475324832505990),(1139,138550948356208),(1140,8929061902373466046632),(1141,138546787311687),(1143,576522881220673615),(1146,133055269789835),(1147,4722911475606074622008),(1148,133049161990203),(1149,9335151504963860447420),(1151,12148154512),(1152,124806650757288),(1153,8412557571359201657000),(1154,968389930844643440),(1155,1089950282312196177),(1156,133605160050823),(1157,133056746307754),(1158,1094478076094898346),(1159,1094477526137757831),(1160,101167351849095),(1161,136903225057464),(1162,623997043402050974995499638963),(1163,4722875446807444709393),(1166,968375087236694151),(1167,1139513522210095258),(1168,133605092581515),(1169,12549857323),(1170,4612194977416445403153),(1171,121506236194840),(1174,98967590600782),(1175,100060793004071),(1176,1139547611231748280),(1177,102266795712559),(1178,1139544861982597307),(1180,16241836151),(1181,1008905284121591904),(1182,98967590600806),(1183,136355683164238),(1184,1094500068206264470),(1185,133606300901577),(1186,133605092892873),(1187,57126467852216594332057647),(1188,770149624362426406),(1189,299617156619161784526542594073),(1190,16711983320),(1191,16644055105),(1192,138555110088899),(1194,1026919682966642856),(1195,12214788211),(1196,36574359938868021761269782),(1197,1121529912375124149),(1198,436884902144081968),(1199,16980353119),(1200,1139547611231649980),(1201,1089988770051088470),(1203,16912490593),(1204,9297996781647895527547),(1205,138554706968699),(1206,111611772813446),(1207,4381532848756502276982243442360454),(1208,61578490273863),(1209,9150269678078552424540),(1210,9150422813660022513722),(1212,9298275989428407902297),(1214,9298122867041077305433),(1215,138552827412599),(1216,1116976276981792824),(1217,6789212565475876470904),(1218,5132066197314019215469570044534936),(1220,968389380955103382),(1221,136351925067834),(1222,1022435325195247754),(1223,16644980855),(1225,1089950282312065105),(1226,9298276038905625821246),(1227,9150675002046693490750),(1228,8929174500610688868502),(1230,136347428741232),(1231,7986897008),(1232,16241320014),(1233,130304007536784),(1235,1139547611231355047),(1239,13356040359),(1241,9297969755651815989363),(1243,1135024762096869462),(1244,1090000867028189339),(1245,963853890657984601),(1246,14362271856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x230a2acc70503f1 0x1e4156865d0106 0x29e053831705be 0x2544079850904a9) (w 0xb7c05380790e42 0x188a156c69d014f 0x142606884cf02ba 0xe34311c0d10da9)) (q (w 0x16843d985788cbb 0x5142fd46678b32 0x199c242898b0842 0x1e0a0a2c54501ce) (w 0x11342c2811508aa 0x11561ad8782822b 0x56408a823f0b19 0x19740a285450cce))) (q (q (w 0x45605382df01ce 0x1ea20a2c7950b31 0x45430085f50842 0x45605382df0cba) (w 0xc4418b88210251 0xb7c05382ad022a 0x1ad41b740a781ce 0x13c3e0811582ea)) (q (w 0x232c2c8423f818e 0x8fc039808f0b26 0x39c38e85990f16 0xab64158590847f) (w 0x151c11f80d11085 0x46c4b7423f81ce 0xc3402081ab0192 0xc7c2c984f10106)))) (q (q (q (w 0x39c11f8311062e 0x12043c9865e847f 0x8cc2ab83c101ce 0x3443e242df847e) (w 0xb7e11f823305be 0xcc01b86210f71 0x20c283868d0a9a 0xc7c354865f00f2)) (q (w 0xe3411f823305be 0x86446a403381ce 0x6f4251423f83f6 0xe34311822f09de) (w 0x39c11780330af2 0x8bc284897485bf 0x39c019857905be 0xce07384b3045e))) (q (q (w 0xab216fc03d100d 0x242a251c4f1063e 0x18542684507908e 0x4ac46a45098062) (w 0x374414423f847e 0xb4c11f81cb0056 0xc2c33180b90a12 0xc5c2c980790106)) (q (w 0x16642cb82ad0622 0xcc05380e70946 0x1e0c1ad88268057 0x5d42ac40798056) (w 0x5640738079107e 0x1e601980310056 0x1e405c80b7107d 0x1e6019803101ce))))) (q (q (q (q (w 0x3761c6808f0a05 0x13c01a887301d1 0x2e41c684a3818e 0x140c3de84e901ba) (w 0xe340738079063e 0xa6c21f4079814e 0x14263cf80dd8016 0xc9a2acc0790106)) (q (w 0xb4c1aa88290532 0x21b43c1898906b6 0x44c08d81011292 0x6bc06e81ab0216) (w 0x3c01881590382 0xac03c8559113e 0x3ba2acc0a70066 0x18560fd81f902ea))) (q (q (w 0x156438686218e0a 0xcc018802b02b2 0x141c1aa4559816a 0x227c0638037006a) (w 0x141e03c80a700fa 0x18820f2c08303c9 0x141c0f288c30026 0xcc018802b02b2)) (q (w 0xae2ac831700f2 0xac05c81e50159 0xae03c8559062e 0x128c03cc08f0a11) (w 0x2b607380a7071a 0xb4c4148763064d 0x3c16f886d112e 0x227c06e81ab0236)))) (q (q (q (w 0xb7e2f6823f0396 0xb4c0c3821b106d 0x1c7c188830b013a 0x3740d5811b05be) (w 0x2b40e5807d113e 0xac2f680a7047e 0x34438c86a2814f 0x185410087b509fe)) (q (w 0xc405384b70026 0xac073859b0066 0x2e405b84b6814f 0x1c02015c02b014e) (w 0x4a403985910eb6 0xd6c1fa40a7811e 0x140c05380ad8f06 0xe34073808f0c6a))) (q (q (w 0xc5c45740a78056 0x39c05380830252 0x205c2ce40a78056 0xab418b81291282) (w 0x165c2cc85790842 0x37647c857c816f 0xc2c18682db1331 0x2b418883170252)) (q (w 0x46e35d85c2815b 0x39c05380ad016d 0x1a2a053c02b0066 0xc7c09484f10106) (w 0x198c31c8311062e 0x20e053802b01ce 0x4a41de878f0d19 0xd82056c311062e)))))) (q (q (q (q (q (w 0x13d205bc0150ff6 0x6f415e80b701a2 0x70416883ed035e 0x206a05bc3c102b2) (w 0x230c2af818785ba 0xc7c0568129077a 0x1e5405b8311062e 0x265a056c0e70062)) (q (w 0x2de22a835305c2 0xc5c30c81870251 0xe3407380b70622 0xc5c3c78128816f) (w 0xb841a984550622 0xe9c05b844f0bee 0xac07380ad0b0a 0x20e0198083014e))) (q (q (w 0x13c2053c2bd0b21 0xc5c18f81291042 0x113c2ce82ad0622 0x4a2056c579028a) (w 0x2de18883170616 0x20a0a2c0af0cc5 0x18c38f41878166 0x1e541d3823f80d2)) (q (w 0xab60c380330106 0xfb415e80af0a5d 0xc408d81590782 0x18c0f284e88237) (w 0x14a422784b483cb 0x79405b806b05b6 0x46c18b831f0252 0x20c0568187055a)))) (q (q (q (w 0x20e07380330056 0x1cb41aa854b0f49 0x1e5422785fd0536 0xac2c38033071a) (w 0x2b605980830bea 0xb8420183d306b1 0x1e5422785fd02f2 0x1e0205bc4b70b0e)) (q (w 0x29428e82030c52 0x12dc05b806900c6 0x39c2cd8033015a 0x20c2fa802b0b0e) (w 0xce227857c8057 0x1b3a041c37706a5 0x8cc24240ad835e 0x2de073859f0aba))) (q (q (w 0x2dc31a83f1131d 0x224471411b8056 0x12fc05b8635131e 0x157205bc02b0236) (w 0xddc290881102b2 0x113414d860706aa 0x46e2cf85090b16 0x185410088670ab9)) (q (w 0x2dc08d847d0b72 0xac2ff80e70b3e 0xd6c3dc85c882f3 0x5e43a482e106a6) (w 0xac2ff811b097e 0x209a08dc0b701ce 0x1d220bcc5c902fa 0x1d220bcc17907e2))))) (q (q (q (q (w 0x12fc04487bd1282 0x17c405b811b02f2 0x2e405bc02b0bfe 0x8bc43385fe8237) (w 0x2a42ae85210406 0xac2cf811b0b16 0x12fa054c0b701ce 0x2dc01580a9047e)) (q (w 0x2a635b81848057 0x185401e800b087d 0x22c205bc70d069e 0xa1404e411b8a7e) (w 0x1d6c2c841798502 0x23ac22681c6830b 0x71e0c58224830f 0x796167835b06a1))) (q (q (w 0x8fe034806b0805 0x190a156c44d0b95 0xb7e05b834f006a 0x15f21f8c0891281) (w 0x4a41c585130dc6 0x1c2c37443f5807e 0x135a22ac40906d6 0x364289857d0d8a)) (q (w 0x36c01f81290716 0x28c017848308ea 0x36401744a38ea2 0x135e05a84a2897f) (w 0x9c414587db0ffd 0x14420428b805e 0x13a40f881ac89d3 0x9c13c894d0516)))) (q (q (q (w 0xc2c484830d05a6 0x2426b80910656 0xe243a741f1805e 0x244401f81af0ea2) (w 0x22c25f80c701b6 0x135e0f8802f08ea 0x9e413888590dfd 0xc2c186894d05a6)) (q (w 0x2426b80910656 0x144a0f8c1f1005e 0x31c0678911015a 0xe2c2e4857d0946) (w 0x120c468803f0252 0x2b604581f1005e 0x1d42251c2eb05c5 0xfc48881af0712))) (q (q (w 0x2b405a80db018e 0x1d3c045802f08ea 0x63c25240ad897e 0xc341698830894b) (w 0x2401786130f6e 0x1624371851e89af 0x1634371852289d3 0x11d427486ab0a0f)) (q (w 0x1a8426b447f88fe 0x13a601782db0e5e 0xf8e09683e31215 0x13742e083c10c4d) (w 0x7c42f885e90bda 0x137625f88d1007e 0x162c27781bd08fd 0x1c5c3ab447f894a))))))) (q (q (q (q (q (q (w 0xc34188847e894b 0x2d40518999107a 0x9ac383872f0962 0x1c5c26e84d704ca) (w 0xbc25f88d1007e 0x24427481f10012 0xb5441840ad815a 0xbc30987b7061a)) (q (w 0xe2c29741f18012 0x15f223fc0ad077a 0x4a40ae838b1092 0xd543cf874f06d6) (w 0x12fe14d80b301b2 0xfc017808508fe 0x2b4471447f91a2 0x135c25f874289af))) (q (q (w 0x1d4c468803f08fe 0x225a23fc0ad005e 0x11fc16d80ad011e 0x12fe1e1889488ff) (w 0x10fe00580b9087d 0xd641aa836705c5 0xcac4a644d7805e 0x96c12b830689bb)) (q (w 0x13a605787c284af 0x21dc26b80b30e85 0x156631284f48a47 0x17de2ec838b0b91) (w 0xd5416e80370d19 0x23c31e8897018e 0x1d0c029872a8c2b 0x185429180d90536)))) (q (q (q (w 0x11fc056802f06d6 0x6b403e81de8a47 0x3dc07680f104aa 0x128c01741df81f6) (w 0xe2c2ac85c884ab 0x176432385bc8ab3 0x1d3c0ae85590ba6 0x36c06a80d9007e)) (q (w 0x15663a9802f08ea 0x223c07e873f0d8d 0x77c458871f05be 0x36c16e80d5019e) (w 0x23c31e866b112e 0x2b4017855905f2 0x135a0efc52308fe 0x135e3a180b30536))) (q (q (w 0x2bc2acc727018d 0x2b426b800b010a 0x9ea26bc02f08fe 0x253418682d30c6e) (w 0x135c047832b112e 0x2b4017852303be 0x22444c40ad88fe 0xa6405c83548113)) (q (w 0xa6616e86f883bf 0xcac30982a90705 0x17c42dc82708707 0x17ea23fc32b0652) (w 0x1e0226bc51b0d7e 0xfc067848305ee 0xbde38d802f01b6 0x135a291c6e30b15))))) (q (q (q (q (w 0x234401f848305ee 0xbde188802f019e 0x12c430982db0e5d 0x148a26bc3230cda) (w 0x11fc2908707016a 0xc8c06784d705ee 0x234401f863f0cd2 0xbde056802f065a)) (q (w 0xba0dcc1b90d95 0x131a17bc2f70732 0xd4a191c51d0e26 0xe7c017432d8182) (w 0x101c3bc452385ee 0xcb418544078416 0x17cc2038518865b 0x101e468803f08f6))) (q (q (w 0x12e4293888d0afd 0x1ac438680b50a52 0x9c4004800f0026 0x234401f80ad080e) (w 0xb6c4a887be8013 0xda41b3836d0012 0xbdc017852306b6 0x3e12f802e8013)) (q (w 0xd12004c2f70012 0x243a0874d0e72 0x2d41fa425f805e 0xbde01f83530c7e) (w 0x33c06a80db05ae 0x1d3439c80ad04be 0x97e004802f0e82 0x172a1a2c88d0af9)))) (q (q (q (w 0x36c17b43678716 0xe7c3c682e9019e 0x1d343a080ad005e 0x1ce412f883b04e2) (w 0xbc00487410e9a 0x3c407d82ec8013 0x35431f86ac81f7 0x97e056802f0906)) (q (w 0x97c29042ed807e 0x21c3cd42f78c0e 0x3ee07980fa87eb 0x14dc27287ef098d) (w 0xfd407d440788f6 0x99404681f081f7 0xca413080fb04d2 0xd9c2ed41f1805e))) (q (q (w 0x12e6389875286cf 0x148e28a838b0a25 0x1f7405983d30125 0xb6c48481f10e66) (w 0x9a41338265015a 0xc8a0f8c02f0652 0x33c056863f04be 0x234401f802f01b2)) (q (w 0x97c30e860084bf 0x18fc203848308ea 0x364067835b015a 0xe7c0f888d1007e) (w 0xbc06a8329001e 0xca400782f70012 0x33c468803f0012 0x18fc25c4009805e)))))) (q (q (q (q (q (w 0x1d3c05688d1007e 0xbc06a80d90012 0x3e31f82448013 0x24c206896d03b5) (w 0x231446480c10886 0xfd412b87c70e66 0x35405682db1212 0xe641b4894d01b6)) (q (w 0x218c3a94093805e 0x148c3a783670416 0x33c24184750126 0xbc06d803f01b2) (w 0x15a41c585668127 0xe2c27b41f1815a 0x6cc356425f89ea 0x7c406a825f05ef))) (q (q (w 0x148c06d803f0906 0x1f2c1b3802f019e 0x24e004802f0126 0x41c08081db0d49) (w 0x97c100888a8647 0x257c3e5896103e2 0x36c01f848308ea 0x24c004802f01aa)) (q (w 0x133449285708127 0x12940d985770a16 0x249c01f80d9019e 0xbc06a836b01b6) (w 0xe2c1a24407815a 0xd160f880ad002e 0xd4c171806d0985 0xcd40d98345016a)))) (q (q (q (w 0xe7c29181f104be 0x120c23a84070f96 0xfc06a80cf0012 0x26049802f01b6) (w 0x2582049c47b0fdd 0x9c2099c4090266 0x224a1c5c5ed0b6a 0x11d612e825b0026)) (q (w 0x24a23dc3450a45 0x2344221803f080a 0x3ea049c0090512 0xa6c35086131212) (w 0xbc40782db052e 0x6e40f840fb8cd2 0x33c01741b98bee 0x12e606d803e894b))) (q (q (w 0x1294291802f0372 0x97c20380fb06ce 0x195207dc40701f6 0x14320dcc0ad0c7e) (w 0x18fc24181b90d5a 0x141c01780cf015a 0x2b431f802f019e 0xcb20dcc02f0972)) (q (w 0x12e601782db0656 0x7c446886cd007d 0x97c25c84a50a46 0x6e420384b906ce) (w 0x89c169828a894b 0x234414380cf065a 0xbc33480090656 0xfc067847a844f))))) (q (q (q (q (w 0x11ee017822711a2 0xebc3a0847f0885 0x10cc1d9826d04de 0x11ec12f426d805e) (w 0x6e4252826d044e 0xb6c3df41b9880e 0x3ba113c009128a 0x2b43f981ff0262)) (q (w 0x192c1eb808d069e 0x9c405a870d0012 0xbc05a87070e1a 0x1c921d7c2dd05a6) (w 0xebc083810502fe 0x2d405680cf01b6 0xd541a982dd005e 0xbb429143af816a))) (q (q (w 0xd9c01780cf01b6 0x6e407d8407075e 0x1ce4049852281f7 0x9b4017835b06da) (w 0x7fc1fc80288127 0xd4c1aa83d707a6 0x1cf411383670126 0x2b405a870d0e0e)) (q (w 0x6e401780fb04da 0x89e14386b28127 0x97c1b382f70a45 0x36c01f822703e2) (w 0x1c1c1aa8353019e 0x9b404980b5080e 0xbc24181b901f6 0x24e01780d50012)))) (q (q (q (w 0x19a400489450ed1 0xbc049836b0cda 0x1d4c3bf85f681f7 0x97c1b580ad0266) (w 0x3643a78009073a 0x36c01f809301f6 0x229429340fb805e 0x2341aa829b0afe)) (q (w 0x36c01f80ad0182 0x2b6017809306d6 0x6e636e81371215 0xb24153828b0552) (w 0xe0c325873b0962 0x19a406c80091166 0xbc049836b0cda 0x1c5c16e80ad074a))) (q (q (w 0x3640048383065a 0x19b433480db007e 0x3ec017809306d6 0x14029849c8013) (w 0x2d4413835304aa 0x36c291803f068a 0xbc1b580cf01b2 0x3ec004825f0126)) (q (w 0x1214004c02f01aa 0xfe3228562805f 0x24e010801d0619 0x23c321830d04f6) (w 0x3ee00486d0815b 0x22420f8c0090725 0x2439b4227811a 0x97e004877a84ab)))))))) (q (q (q (q (q (q (q (w 0x9b62cf84210b31 0x166a143c0650a59 0x15c2145c489091a 0xe52153c5f5085e) (w 0x10842fa42a98012 0x56024801485db 0xbd410184210a41 0x1a644a7859a85ef)) (q (w 0xd1613c8632865b 0x17fa1b3c00912e5 0x78417b42ed85da 0xe0e048867885ef) (w 0xe4e24a84990b35 0x219a1cac62d0b35 0x49c0a3439d8466 0x159c45c84f4875f))) (q (q (w 0xfdc2d044078b8a 0x4342b8428b8516 0x154c2f343f78bea 0x26042df447b92ce) (w 0x47e08f80e288ff 0x180a241c9010d25 0x15d2242c4250856 0x12162428573083e)) (q (w 0xe5a17ec00905f9 0x2416843978012 0xe46004839085a3 0xc0a180c0090601) (w 0x2417f43038012 0xace00482b285ff 0xac215ac0090569 0x2415b42b18012)))) (q (q (q (w 0x12260048782856f 0xa7a243c009090d 0x24308429f8012 0x126600488dc891b) (w 0x55224ec009095d 0x2401841558012 0x129600486de8063 0x236a257c00911ad)) (q (w 0x2442e44b18012 0x130e00485448973 0x4ea283c0090f0d 0x244ca413b8012) (w 0x14b600487a68a47 0xaa073c00901cd 0x24403402b8012 0x14de24a85fc8013))) (q (q (w 0xbf212ec25d0ce9 0x1d41804545859e 0x8400c82908aa7 0x146c10385848aff) (w 0x146e14982b2840f 0x214a2ecc2770601 0x17de437821303a2 0x184618682730569)) (q (w 0x76a30cc35b0551 0x65449c418d831a 0x18860e0855a8c3b 0x1ac01380b51081) (w 0xc3432580ad04f6 0x18742b9808f0616 0x171a035c5a70656 0xd2c06c8907091a))))) (q (q (q (q (w 0x23c185806b0f96 0x15cc2fe85a70656 0xb22035c98f0c3a 0xc2056c46b0fb6) (w 0x1204239859d0276 0x1ac2f1861d0ae6 0x120645f83c484f7 0x18742b9808f0b4d)) (q (w 0x189627181468c47 0x112414187e30355 0x156c13d849f061a 0x188c2d3898f0bfa) (w 0xe5a13dc61d0ae6 0x171c15e827b0622 0x1ac2f184730bfa 0x9ee058885e80d7))) (q (q (w 0x178a30ec6bb0bc5 0x33c30e4623819e 0x187618885c70bfa 0x141a313c2971049) (w 0x6e423545078466 0xd54169827107be 0x17bc2db867306a2 0x18a6105839c8373)) (q (w 0xd52316c045056d 0x6942cd4633816a 0x166c30686ee8c6b 0x1c7428486628c6f) (w 0x142604780850116 0xc6427880971221 0x164402884d10ec2 0x18e62c7817501e2)))) (q (q (q (w 0xe0229dc53b0e3d 0xad21c0c36b06da 0x18d4268463d8582 0x191601b843e8c6b) (w 0x10fa323c3190d75 0x1424348443f87de 0x3c2284c22f0af2 0x4dc0ff81751026)) (q (w 0x164232ac0b5016e 0x163c32a80510c6a 0x1424063804505f2 0x16641178579016a) (w 0xdac25186d28cab 0x18e42ca80cf045a 0x14432a81ff02da 0x2d40018509018e))) (q (q (w 0xbe4002822f0af2 0x128c0f781ac8947 0x2d428480c7003e 0xada251c22f0af2) (w 0x31c02286330526 0x14241178579016a 0xa441df86368cbb 0x19741cc839b0e72)) (q (w 0x128c0fc86390b2a 0x16440c284d10a8e 0xc02880210032 0xbe423b858f0b2e) (w 0x15e405a8509018e 0x204c3314019845e 0x2a605a80a88043 0x20621cdc1cd0351)))))) (q (q (q (q (q (w 0xdac31984e907a2 0xac2ca80cf045a 0x7fc05486f50736 0x6405b802102ea) (w 0x31c17c84770caa 0x8bc2bc80b50a12 0x640bb853a8033 0x8bc2bc80b5018e)) (q (w 0x1bd200cc6910a12 0x6a409b818b0232 0x5dc279874710d6 0x1d72010c22f0af2) (w 0x3f44d740a9845e 0xe641b5830d111e 0x14c01b82df06aa 0x190c0d580211222))) (q (q (w 0x33c020808f0326 0x642c980a901b2 0x86348822f0af2 0xd52054c4d50cfd) (w 0xcf401b84770c32 0x134415f858f1222 0x2d42c880c70942 0x15e402087770a12)) (q (w 0x1a4400c8593045e 0x1a42010c0210b2a 0x642c980210326 0x178424b85948033) (w 0x125c37a40218726 0x8640fd422d8022 0xcb419d80208727 0x165c2c782708733)))) (q (q (q (w 0x15e21cdc38b092e 0x143a251c587092e 0x13c2274c51d092e 0x1752284c4ff092e) (w 0xaca287c593092e 0x1d42b1453b86ae 0x18fc01f461989e2 0x166424b85f4807f)) (q (w 0x164424b85c48c6f 0xf7c3aa883a8c73 0xcd41cd837d0656 0xa2c0108399065a) (w 0xa4c29d8030866b 0x3641cf82b908ee 0x8419a828b06d6 0xe7c15c861086fb))) (q (q (w 0xd5c1be83550182 0xdac06c84770062 0xe6601083350516 0xcb4099837508a9) (w 0x8419a828b06d6 0x4cc1cc88388267 0x364459837d0c66 0xdac1cf80cf01aa)) (q (w 0x4ce01083350516 0x214423482190459 0x1f5a1bac32d0516 0x1c5c11e437d882a) (w 0x213c27484a30406 0x6bc1be822d10aa 0xb14145832d08ee 0x8419a839f0bda))))) (q (q (q (q (w 0x8b609984970b6a 0x8b422489130789 0x8419a839f065a 0x27404080f6845b) (w 0x20e4112805d03be 0xa84235835510ee 0x244c09282c90fb6 0xe7c06f81d90892)) (q (w 0x102407e80ff0042 0xcb414583350ee2 0x89432580ac80bb 0xe7c1aa86330182) (w 0x2b61458021066a 0x1cec043808d12d9 0xb1407e80ff015a 0x8419a839f0bda))) (q (q (w 0x125c01080cf0b6a 0xc2056c22d0266 0x1d431b819b021a 0x244c44a81af0ae2) (w 0x20e4150838b0512 0x17428480ad0a1e 0xb1411687710812 0x16d4196847708e6)) (q (w 0xe7c09984970bda 0x1761458021066a 0x111c3b88375038d 0xdec209876d0e16) (w 0xcb419a828b00ba 0xa2c010836b0042 0x1c7c03480c68043 0x214005800500a6)))) (q (q (q (w 0x86010863880bb 0x145a056c42d005d 0x842ca85810dc2 0x8bc227802e81bf) (w 0x1c2c1a483da81ef 0x48c49683e10ca6 0x10241fe82a30386 0x1922091c67f0d2e)) (q (w 0x11f4093854d125e 0x15344a38852824b 0x21d423e81af024a 0x11242e3844f0afa) (w 0x8449683c3112a 0x103c43a85c50b22 0x15f40f985c10b4a 0x49609185c7089e))) (q (q (w 0x213c10c834d07b5 0x113c2be8125025a 0x24b2092c1230b8e 0x19cc3ac8447086e) (w 0xf842e085a508ba 0x24b425f82708267 0x11a4428841310b6 0x16940fb88810266)) (q (w 0x15f41f081f30b82 0x4ce09185c7089e 0x117c10a87711259 0x171c227857d0266) (w 0xf2c09283e10246 0x6dc1524123824a 0x1644010815907d2 0xefc0d783a508fa))))))) (q (q (q (q (q (q (w 0xe9433f86970a9a 0x1222091c5c50246 0x840f8412586b6 0x6de0c582348267) (w 0xaa20e3c8b909ed 0x63422441df8586 0x1242de418d8886 0x15a40e380d109b2)) (q (w 0x1ff42ed41c78a9e 0xfac1ad836507ba 0x13640ad82c30552 0x1254066851501ae) (w 0x153c00b81c70b26 0x3543e484f6802f 0x36c2c981590042 0x153c2b480170b9a))) (q (q (w 0x164c0ac86f2802f 0x5c06b854f0ad2 0x7ce06d8020838f 0x43400b81c70e69) (w 0x174c2a780e50ad2 0x396036817e802f 0x17520e3c1b50f01 0xb6c0bf4017802e)) (q (w 0x122c29641f785ba 0x8d619484d6845b 0x112211ec8ff0499 0x15413d428b8f3a) (w 0xa8618d855280ab 0x94a164c42700d5 0x94e180830305ca 0x7c2196c06b005d)))) (q (q (q (w 0xdac4b54335862e 0xdd60658992869b 0xdd406488c7072d 0x188c2eb8471071a) (w 0xdee18b86ba86eb 0x28c04183710d65 0xabc14b861d0bde 0x29416e808286e3)) (q (w 0x20e1ba8371096a 0x28c1bb83c906a9 0x19c030809c8147 0xce40ec865905c6) (w 0xf0c1338265005a 0xc41ce8586805b 0x884100847d08e2 0x11ac041844f08a2))) (q (q (w 0x23041b0406186ee 0x186051806080cf 0x1aea041c21b0141 0xb2401740a18622) (w 0x99c14689148147 0x5b40bb828b078a 0x96412d8152814b 0x8860ba80f103b3)) (q (w 0x1402145c3190989 0x882164c5050896 0x8cc00c42218116 0xdd6010802f06e3) (w 0x23d21c5c9bb0bc1 0x8861108177011e 0xe6630081590b41 0xe6e20c82370bc1))))) (q (q (q (q (w 0xf262c2844d0bf5 0xf2e08b811f0f99 0xfa608c86b70ce1 0x15321f5c3190fd5) (w 0x36c2df44378472 0x11dc22fc13b08ab 0x10dc2b3446986e2 0x112221bc54d08d2)) (q (w 0x117c01844698e7a 0x57c3f4445f886e 0x125422a4489843e 0x11ea22ac5c508be) (w 0x6fc0b7445f81b6 0x6aa0b7c8df02da 0x72411481bf8442 0x8a610087b48443))) (q (q (w 0x1a0a245c317072d 0x1d1c09b83e91202 0x21ac0c5811902ee 0x4660bb81a9035a) (w 0x1b5a251c8030b91 0x104c47d44b58206 0x6fc0d344bf84ce 0x99c1698882837f)) (q (w 0x43c0e681be89af 0x13a645680c689b3 0x37e23e876b01bd 0x22227bc40907f9) (w 0x125c1ce4089800a 0x77e24a81de873b 0xaa25fc26f097d 0x1408a44918922)))) (q (q (q (w 0xd161328344822b 0x135a24bc4970c51 0x95c3df426f84de 0x95e12b88c489af) (w 0x2da284c2970db9 0x8401540b7816a 0xb6080802c8a1f 0xb7a21dc48f0875)) (q (w 0x2c02a42df8162 0x8ce119862a80ab 0x123e11d80210485 0x1242131c263097d) (w 0x9a41a244918866 0xb6130802c868b 0x8d21aec1c306b9 0xd2c20042358656))) (q (q (w 0x12fe10981f90e2a 0x85610c82151201 0x39e06d869b01cd 0x83e109867d041d) (w 0x3fc07381c90795 0x21bc08b81628433 0xf2e07381c9037e 0x125422a82370fcd)) (q (w 0x177a28ac0db01ae 0x69a28bc49501b6 0x10cc45b89830212 0x145a084c0e70392) (w 0x22140df41a78a2a 0x11ec20583ca8a2b 0x39c0e480db01ae 0x4fc15282948797)))))) (q (q (q (q (q (w 0x39c0e4808f0206 0x35c124811702c6 0x39c0e4808f0356 0x269c02e88b082c7) (w 0x237c10f8983021e 0x6a40d581630fd2 0x72421980d7011e 0x125423d85cd01ce)) (q (w 0xee202ec1a70796 0x40c09f8031054a 0x53423b80e70392 0x17606d805c829b) (w 0x35c26d80490aa1 0x17424a845501b6 0x58e02484de80bb 0x11540d3c0490061))) (q (q (w 0x92406b84de8493 0x2a44c2424988ee 0x2a41e387e08153 0x1f3433f8931051a) (w 0x39c0e48433116e 0x23c2ec85d48153 0xc44239845500e6 0x22c408d8710852b)) (q (w 0x118444a82950352 0x20244d3810f023a 0x17d42da81c90152 0x39c08482190fd2) (w 0x93208dc05d01a6 0x72408d821f029a 0x46e02e824901ce 0x1f7c10e828d11f5)))) (q (q (q (w 0x22dc08d8415109a 0x16d407381c90866 0xc208dc0db00ba 0x6fc437810b0d7a) (w 0x39c0e482490236 0x17622f805d08ee 0x1f3412689a30549 0x40c07e821f0912)) (q (w 0x46e07382210392 0x19fc12e80990151 0x6ac3e681090812 0x39c110811b0392) (w 0x2a602481a48133 0x38c10c835d11d1 0x28a08dc0e70392 0x16042ef8417045e))) (q (q (w 0x130c04c813b134e 0x21bc46f80db00ba 0x46c04cc0e70392 0x4fc4dc87fc8147) (w 0x2554084882d121a 0x6fc109811702de 0x10cc45b80990146 0x3ea04cc0e70392)) (q (w 0xc3c2c085cd085a 0x1f943fd85348147 0x72404c80ff021e 0x28a084c0db01ce) (w 0x26bc0d180a50312 0x72440481090fa2 0x177c2f385e101ce 0x36c04c80e10276))))) (q (q (q (q (w 0x39c0e4864f00ba 0x174070813b0b5a 0x2022051c09901b6 0x6a40d588970312) (w 0xc07381c9011e 0x97c4be40a58146 0x4ec0704109872e 0x45e04c80db00ba)) (q (w 0x1734117844d0159 0x45c2f385810bbe 0x29404c80db00ba 0x179c226858080bb) (w 0x6443cf87e4814b 0x1740df88090162 0x28c04c80e70392 0x23840f8405d81ae))) (q (q (w 0xa1c2004099872e 0x13bc0de858a8147 0x16602c88928163 0x1612073c1c10bc1) (w 0x1d5208bc561085e 0x8da08dc9610286 0x179a09dc2b30982 0x128c27a413f91a6)) (q (w 0x82c2c6414d8b8a 0x1bf20b7c18f0a1a 0x1ae41ac418987ba 0x2cc0a2418f86aa) (w 0x6464b885c4828b 0x62c0e281d50449 0x158422785728353 0x40408281c48393)))) (q (q (q (w 0xdcc41c4219820e 0x6e2110c26b052e 0x209419783a5052e 0x23bc20b41b98b6e) (w 0x6e42fe82210e7a 0x8644b584710b6e 0x18411241b98622 0x11ac37d8039026e)) (q (w 0xf7c1b987631216 0x161a110c96b052e 0x88439e84170142 0x113c2bd821900ba) (w 0x9dc2c242218372 0x182117c4790e02 0x1864b5837710c2 0x20e448583df1049))) (q (q (w 0xd441aa82e90072 0x207448542378536 0x92614b83df08d6 0x258c2af8075045d) (w 0xc4410c88250672 0x113c11081c90af6 0x8dc12442218372 0x88420b422f86e6)) (q (w 0x8644b5822f0e7a 0x3740dc844f0af6 0x1d8c01c82488373 0x25ac1ef890b06e6) (w 0x113c2db4039852e 0x1e6426542218af6 0xefc1ee841701ba 0x1f7c221819706fa))))))))) (q (q (q (q (q (q (q (q (w 0x8be4b584150372 0xae4144880b081d 0x25ac238834d073e 0x88401c81b90432) (w 0x111a11bc3bf0996 0x104c13183e10352 0x8644b58271081e 0x18411080390372)) (q (w 0xc1c3f689628493 0x1c2c48582930692 0x25ac1f081b90ca6 0xb7404680f884d7) (w 0x5c143c2570902 0xa4c14d88e90fda 0x105c26582211216 0x7141f080dd071e))) (q (q (w 0x884143429592d6 0x15c1b0412f825e 0x15e3f380450092 0x255409c812f12c6) (w 0xc4135843d052a 0xe3c0e280dd057a 0xa24141828f0786 0x11f411b84170492)) (q (w 0x132c11781b90432 0x4e623c83ea825f 0x25ac1b5817d082d 0x11ac06e84cb02fb) (w 0x8bc0e283e1026e 0xe6c02b413792d6 0x11ac068813d0282 0x6e40be818d073e)))) (q (q (q (w 0xe3c06e812f0996 0xa1413f847d0062 0x7141f0840f12c6 0x88401c896b045e) (w 0x4e420b40578432 0x212c235855f06d6 0x6e44b18057043e 0x8bc0e283e1025e)) (q (w 0x15e13981c912d6 0x3e416e86f70615 0x6e423c805704f2 0x8641108039081e) (w 0xf8409b890b0536 0x7144b58031021a 0xe3c0e4847d045e 0x87c040818c80af))) (q (q (w 0xd2416e846b01f2 0xe7a040c30d060e 0xac420b82b9069a 0x37413b82930fda) (w 0xe3c02b808112c6 0x4bc26582210372 0xf8409b890b0536 0x6bc4b5822f038a)) (q (w 0x15e4227859c80af 0x5f44a3846a8103 0x2044b5847d08e2 0x11f402b805d0062) (w 0x7141f080dd0996 0x11240d7896b045e 0x37202bc12f0372 0x3764b5846b02fa))))) (q (q (q (q (w 0x4de23e88b50061 0xe7c16382b900cd 0xf742388137082e 0x6bc0dc84cb08d6) (w 0x3f40d4826304e2 0x88401c896b00c2 0x15c0ea80810432 0x110c22e80dc8073)) (q (w 0x6a409784cb0372 0x25ac030805701fa 0x6e409784490072 0x15e43285768073) (w 0x69a030c44d0b41 0x61c17e406788fa 0x4a402e80168103 0x19cc1d684fa81bb))) (q (q (w 0x22dc0eb82248253 0x41c08288cd0cfa 0xdac1bb86730252 0x4a6204825d0866) (w 0x4be07f83c5036d 0xe209bc3a10de1 0x60c48041298252 0x1fc209cc4f70cb6)) (q (w 0x1ee42ef413d88f2 0xa8c1d0813d0bea 0x120c4ad81c30246 0x1dc41df894301ba) (w 0xe420486970cfe 0x242df413d84d2 0x1d427e414188e2 0x50446c82ff0ade)))) (q (q (q (w 0x4e416783490696 0xe423c80ff109a 0xf1c151413986d6 0xbbc09c8483039a) (w 0xd04197828d01ba 0xd6c1f0813d0622 0x4a413480390812 0x4e601c82a506d6)) (q (w 0x75409ec3770449 0x118c0cb80390906 0xcec0d780de8283 0x13c206fc32f01ba) (w 0x88c10f80df0482 0x11f423883410282 0x804094826906b6 0x48a06fc139035e))) (q (q (w 0xd6c2cd86570f72 0x11f4238824108a2 0x120c10f81af0402 0x65c20480df0ee2) (w 0xe4094826908c6 0xa3433f40df8272 0x4a406f89310247 0x113427740df8072)) (q (w 0xb3c02c41298a0a 0xfbc23c830304a6 0x11e425487b10072 0x12ec07583b680b3) (w 0x11e401c83ef00b2 0x37c06e805700ea 0x42c0f3864e80b3 0xc0c16782610776)))))) (q (q (q (q (q (w 0x61c1e483bf08f2 0x42e01c894301ba 0x42c03988a10355 0xefc23c812900b2) (w 0x250c06e81870792 0xc8202cc0df0072 0x1cc181830105ca 0x12ec03884ab013a)) (q (w 0xedc1d080eb0746 0x10cc23c838d06da 0xefc13e826707de 0x61c1e4828f051a) (w 0x254206894301ba 0xe406f82cd00b2 0x1c4064838480e3 0x16406f826704ca))) (q (q (w 0x11f445d803080b3 0x61c02c805708f2 0xefc4a183c901ba 0x166a02cc0df0072) (w 0xa6c40f4071814e 0x276156857c812b 0x29e1ad87b90b0d 0x29c22687b90c01)) (q (w 0x27405280df06b6 0x16423480a781be 0x166130826504d2 0x3ae2dd844d0af5) (w 0x17cc0758739014d 0x692085c0df089a 0x37406c84e500ce 0x9942f988e70e66)))) (q (q (q (w 0x1134053810b013a 0x66406f83490792 0x1640d7847908fa 0xf4c20141398216) (w 0xe41a4813902ca 0x1ccc060872c8273 0xb043f380dd05b6 0xe406c84e500ce)) (q (w 0x99422685f311ce 0xf2408580a7013a 0x37209cc13901be 0x50613981870c12) (w 0x1742d082330061 0x29c1b6813900ae 0x113406f847d08e2 0x15e0858059035e))) (q (q (w 0x163406d86ad0af1 0x6bc1b6847d0a1a 0x3ac053873900b2 0x15e02b858301be) (w 0x239a02cc2bd0b0d 0x4144b440a791de 0x20206fc1070202 0x15c23c8351059e)) (q (w 0xa5c19980dd0622 0x20606f80eb0672 0xb3c23c88d90791 0x274188873d0e5e) (w 0x1e42085c0eb01be 0x42c1a182d70f5e 0xe402b808105f2 0x42e15e88e68103))))) (q (q (q (q (w 0x2741888471014d 0x206040833b014a 0x29e267844d09c9 0x20406e8627101d) (w 0x37c07580570072 0x18c07984028103 0xa6c18583531122 0x4e640782db0f6e)) (q (w 0xae41cf810b0149 0xa4c04080570562 0x61c06e410b813a 0x15c07580810272) (w 0xd42085c10b0072 0xc6408584790a8a 0x20409c80dd014a 0x4a401c805701d6))) (q (q (w 0x274033863c82fb 0xb5c16288e7014e 0x37c0be839f06a2 0xe402b80eb0102) (w 0xe404081410216 0x19e03387e68217 0xac414e82510939 0x29c1cd80668283)) (q (w 0x4e406e80d501a2 0x15c08580eb0102 0x19e1e4809d0072 0x89415183cd055d) (w 0x258408d81d5039a 0x15c01c875501fe 0xf1c4c2408180ce 0xce4412873d0102)))) (q (q (q (w 0x102412e866d0ee2 0xe4033875507be 0x48c097408180ae 0x204241818b036e) (w 0x19c08d89610cda 0x17d201cc03900ae 0xe5a02bc5c50fce 0xf0421d40678736)) (q (w 0xd1c4c6863a8103 0xc9c412861305e2 0x59444d8139052e 0xe1c01d809f03d2) (w 0x16c42f4880f06a6 0x2094484409d85b6 0x1944c680f10c76 0x1cb44a087450536))) (q (q (w 0x10040b281e9013e 0xd6c22c840507fa 0x16c42f482db013a 0x227a04ec473089a) (w 0x242406e409f921e 0x1c8a075c311062e 0x144433240f18782 0x1dc2085c37f0a32)) (q (w 0x80c2c841238812 0x48c241412f8a26 0x61e1b5884e82fb 0x120a0c6c0050fe9) (w 0x19fc091894d0316 0x8d41cf418b92c2 0x16542c785a10cae 0x66609683e8832f))))))) (q (q (q (q (q (q (w 0x19cc3b7850f0cad 0x7ac447890308a2 0x18cc16f81ff0176 0x23c08c858f0b2e) (w 0x6963218037003e 0x242c04980370cc5 0x7ec10b81430136 0x5b42cb8903025a)) (q (w 0x167c00c84868137 0x5b604781ab039a 0x9c432584b9032d 0x16843b1826f0b36) (w 0x72c2cf84f102da 0x163c2cb809b039a 0x6ac0d681190b3a 0x23c1b784a109a2))) (q (q (w 0x50c485409b8c86 0xd401b81a5063a 0x26c04781190c86 0x5d40cc81fe82db) (w 0x7c0b686630eee 0x26e32185970136 0x13420b6c4c10b35 0x16541ad802104aa)) (q (w 0x19043c48402832f 0x6961f989408333 0xb841ac829302d9 0x1440278663028a) (w 0x5b62ca8045032e 0x16620cbc5970349 0x69600c8021015a 0x1d6c15b41a78b26)))) (q (q (q (w 0x6a61498591008a 0x198c02886350b31 0x1140d4835905c2 0x5b20d4c5910b26) (w 0xc0d441b786d6 0x5142a181968353 0xf6a0a2c2db083a 0xc741fd888f0286)) (q (w 0x1684226857904f6 0xd540b681b706da 0x164401a803706b2 0x15e20b6c145034e) (w 0x6640db806180c2 0x5b433182e106a6 0x69c2c8858f0352 0x1072061c0c3028a))) (q (q (w 0x10b446c414585b6 0x46e08d818a82db 0x21e20c5c20d10f5 0x12fc0c5853d023e) (w 0x122c2cf411f8812 0x84245418b8042 0x66618f8396832f 0x164a0d3c31f0961)) (q (w 0xc5c2584197832e 0x17e424585de8353 0x200c27c41b78ba6 0x7160ac88ce8373) (w 0x75e10081fb02dd 0x224c27d816903f5 0x18ea0b4c2db06a6 0x28c22341e9832a))))) (q (q (q (q (w 0xc9416a84d68147 0xd6c1c8421984ce 0xc444128297101e 0xaf42d885e908e6) (w 0x18ec153842f0b86 0x10c400b842b00d6 0xfd41d34221832a 0x99434b8385012a)) (q (w 0x242409c84d704ae 0xb6c2d8863b0442 0x1ac0ca8431002e 0x86421785df0856) (w 0x65421880170c76 0x27204ac42b00d6 0x17ec09c836d040e 0xcac3be80a30812))) (q (q (w 0x10c400b82db012a 0x18ec0f0842b00d6 0x25621785b1032a 0x179204ec9330985) (w 0x28e2b584f90d82 0x8e41b8805d0ae5 0x138c37541e18ab6 0x156c2fe81e109c2)) (q (w 0x1409388a8840f 0x2d402a833d040e 0x81e2db80d700ba 0xd940ef80d709c1) (w 0x2d428f86870c0a 0x36c2f141df8422 0x17f410381df0423 0x81e0f0832c83bf)))) (q (q (q (w 0x66428042218a6e 0x14dc06b80d31326 0x77c11080390c06 0x6f431041998422) (w 0x14042fe81990b3a 0x17f43dc85c683bf 0x66401082068423 0x8c30a80b6840f)) (q (w 0x80422b8605109e 0xe40df835b0bde 0x56401081af0d46 0x2de2ad81990b3a) (w 0x156c0cc81c10b39 0x15ca05bc5fd016e 0x84410380b70b9e 0x14042ad81df0c06))) (q (q (w 0xe2205bc1990b3a 0x156c0cc859d0042 0x78428a803883bf 0x15cc301802f0ab6) (w 0x77c0d781b3037a 0x840f0806b09c6 0x1404270855b02ae 0x178c06c81990b3a)) (q (w 0x146c1ac406b816e 0x840f08242816f 0x1aa0efc1990b3a 0x248c312420781a2) (w 0x784453858903be 0x81c27081570042 0x147c2ad81990b3a 0xad2035c06b0192)))))) (q (q (q (q (q (w 0x84017415785f6 0x17438e809a8333 0x786049805283bf 0x1aa103c72d00d5) (w 0x226c03542118546 0x88e24a84fe8443 0x8962b884950ad5 0x12d2111c22309f1)) (q (w 0x772117c05d025a 0x17432981350812 0x8bc069834f0426 0xf3c08f41dd8426) (w 0x19f402e82a50546 0x1e1208fc1dd0426 0xf440a941dd8426 0x24d402e885301ca))) (q (q (w 0x35c4d1422f8426 0x8bc07f818310de 0xcf207fc93503ba 0x7d400280130016) (w 0x214c06b878510b6 0x84c02e80ff082a 0x182c2df40ff823e 0xe6c2a885df09b6)) (q (w 0x28e22080a2823f 0x1d627f80750ae1 0xc405180d700cd 0x1a6c281805d002e) (w 0x1ba033c0db01fe 0x19c21b861f0d76 0x3fc06d850300ba 0x12402b406781a6)))) (q (q (q (w 0xdac1a9405789be 0x3fe201806a8147 0x16020c1c36b0cd1 0x24ea0eec587092a) (w 0x5840fac011092a 0x17d20b0c02102be 0x16b2117c5df092a 0x7d211ac5b5092a)) (q (w 0x74601081d503a2 0x1f7c224812103e9 0xf7c0e888250243 0x8d423d83b107c2) (w 0x48423d41d583e6 0x4b42fb412183a2 0x8de1bc840900ba 0x1ac11b86e503b9))) (q (q (w 0x6bc0e883790812 0x8bc086847b049a 0x8402e81f3044a 0x90e2848762846f) (w 0x9263528825066d 0xf7c12187e10749 0x7d4352824904ca 0x8410f821d03a2)) (q (w 0x7d60f9823508f6 0x1edc029888901f1 0x4d448583490536 0x19cc0b0832f0242) (w 0x119c23582a5082a 0x7d433e823703aa 0x3e60f9847b046a 0x125402bc0570b89))))) (q (q (q (q (w 0x7cc0af839b023e 0x8402e80f9002e 0x9340d786e48243 0x894117810d0242) (w 0x3e403381dd00ba 0x87c1bc840900d6 0x4860f9847b0042 0xa8c4988137045d)) (q (w 0x11ec02e822508e6 0x7cc09081d10042 0x34c38782228243 0x5ac23b8473002e) (w 0x19c0ee812100d6 0x8bc086847b01f2 0x8402e81f3044a 0x11dc01881f30d36))) (q (q (w 0x1aa017c02f0043 0x12432840f9831a 0x5429741218afa 0x4d60b185c4802b) (w 0x1aa07bc02101ed 0x5cc035413785b6 0x5861ff806a82bf 0x106a0b1c40100d5)) (q (w 0x1904035416b87de 0x6361fd806a82e7 0x5fa0e8c0210489 0x841cb417f87de) (w 0x77601081f083ab 0x1aa0f8c40900d5 0xfbc17141f385ae 0x876170806a83eb)))) (q (q (q (w 0xaa210fc3f900d5 0x5dc03542238042 0x5ee0bd806a82ef 0xe92112c0210481) (w 0x1f74035422f87de 0x8de01087d4846b 0x2062120c4f300d5 0x1d94035424387de)) (q (w 0x92626a806a848b 0x1aa0aac02102a9 0x2274035425390e2 0x9861f788b084bb) (w 0x1aa131c3ef1081 0x843b340298052 0x99e43f806a84cb 0xfb20f5c3ef03d5))) (q (q (w 0xfbc0cf426b8042 0x9be484806a833f 0x1aa139c4fb00d5 0x1e5c035427d921e) (w 0xa0e152806a84ff 0x1aa142c7cf00d5 0x1f8403542879242 0xa364a0806a8513)) (q (w 0x1aa147c3ef1215 0x38c03542958cfe 0xa76010838881c7 0xd9a0a8c02102a1) (w 0xfbc0b342a38042 0xa9601086a282cf 0x169a154c3ef10a5 0x8447b42ad87de)))))))) (q (q (q (q (q (q (q (w 0xae61f785228563 0x2682162c3ef131d 0xfbc49f42c787de 0xb3e0108916859b) (w 0x1aa16ac3ef12d5 0xfbc32242d78ed2 0xb861f7841685b7 0x22015c0210055)) (q (w 0xfc403540098042 0xb7e1f782de85c7 0x1aa172c3ef07c5 0xfbc242423f847e) (w 0x956010825485d3 0x1aa007c021001d 0x11d403542ef901e 0xbfe208806a85f7))) (q (q (w 0x1aa180c74700d5 0xfbc1a6430389ee 0xc7e0108680860f 0x152056c0210159) (w 0xfbc016405587de 0xc860108334805b 0x1aa084c0210211 0xfbc41741198232)) (q (w 0xb261f782c8864b 0x8ca04cc0210131 0x1a1403542338042 0xcd61f784b4865b) (w 0x63a19bc79100d5 0x5f4035418f87de 0x4e609c806a82fb 0x1aa0e4c3ef0391)))) (q (q (q (w 0x3ac03541238246 0x27e04f806a81d7 0x6da061c0c300d5 0x46c03540218042) (w 0x6de390806a8237 0x39219dc75f00d5 0x86403540e587de 0x5a60b4806a8433)) (q (w 0x1aa0a2c14500d5 0xe542c3406b8362 0x8c611880188363 0xba1a1c9790bcd) (w 0xd6c0ee43478856 0xd3e0ee856a869b 0xfa1a6c3110699 0x11ba1a8c0db01aa))) (q (q (w 0xc440ea410b8216 0x7764ba81dc86bb 0x26c1b0c51b031d 0x740228241016a) (w 0x14426882c1003e 0xebc192401d8b22 0x11406180b50032 0x7402885470c1a)) (q (w 0x77c21f83008033 0x1bcc2cc401d8e3a 0xd4306801d0ac6 0x64331804f006e) (w 0xa3200cc0450a8e 0x974110823f00ca 0x1f4c41a8744803b 0xcac309823506d2))))) (q (q (q (q (w 0xd61298221026e 0x4dc2b686d30039 0x9bc4118526806f 0x4dc2b28745104a) (w 0x15b400e822102f6 0xc4401a834e809f 0x159405c826704de 0xd61ad856d003a)) (q (w 0xdac2b5834d04dd 0x4dc122804f046a 0x149c14381688137 0x8840bd804f0136) (w 0xdc01a856d003a 0x8dc15e8570806b 0x9e42b382d70ad6 0x4dc2b68565061e))) (q (q (w 0xde046826f0622 0x58c14082f10935 0x18c034830f0676 0xd4c01d80370a4e) (w 0x4dc2b6856505de 0x15b4394834e806f 0xdc1ad83110aca 0x18c0598526806f)) (q (w 0x9bc19d83d3040e 0x16fa01ac035006e 0xa2c26d4037917a 0x13e0de829c8077) (w 0x8c2031c3190459 0x1552034c56d01b6 0x26e02e856d0472 0x41408381011001)))) (q (q (q (w 0x17ca0b1c02f0187 0x80410282030216 0x42e1d883b304d2 0x25320b4c1590bd9) (w 0x58a0bdc323067e 0x26cc26e85f1083e 0xeb41d982730cf6 0x77e0828101020e)) (q (w 0x40406181c70de9 0x1462102c107020a 0x1504102820b019e 0x6540bd85f10cf6) (w 0x40408381050dea 0x14cc214816282f7 0x9fc33d89b303be 0x5ec2b683ad0766))) (q (q (w 0x58e0828101020e 0x160c08580c3091d 0x58c08381050dea 0x5a4018410b8202) (w 0x41c08086f50216 0x24f2085c0c3020a 0x1cc34440f181e2 0x1f9c0868045033a)) (q (w 0x15b401882bd127a 0x9fc2e0853302ca 0x26cc06f8273065a 0x41c08083b3075a) (w 0x42c2ee80c3020a 0x257206fc5ed08f2 0x40437a867d0402 0x17740618105020e)))))) (q (q (q (q (q (w 0x1bd401881590216 0x30c08281070202 0x1b2206fc0df0bda 0x11e083832d008e) (w 0x41c33e813d0cd9 0xccc191413d820a 0x16bc2ee4163929a 0x4f42a085830216)) (q (w 0x1bd4061803102b2 0x17b408281070202 0x4f613985d08217 0xeb413f84270bd1) (w 0x17c2085c10b0766 0x10c421285d102c6 0x30c017810b0ada 0x3dc02340c381be))) (q (q (w 0x30c02e820f0b06 0x37e0808107020a 0x83c06f842b008d 0x15b40828101020e) (w 0x21f2023c0c300ba 0x24f415e87d908a6 0x7dc2f881810b82 0x26cc19686c905fe)) (q (w 0x15041c680c300ba 0x41c0828101008e 0x30a023c5ed005e 0x10c409e409b8136) (w 0x15b41d983ad0856 0x11a06fc0c300ba 0x17b2023c0df0136 0xbfc29985f101e2)))) (q (q (q (w 0x26cc0b086c904e6 0x15b41d983ad0cf6 0x177403480310b82 0x404061805d008e) (w 0x1a40178107020a 0x30c02e80470bba 0x1c5c247404781be 0x25604a811680d3)) (q (w 0xc9a04dc04704e1 0x11c33940c3808e 0x3c6023861281bf 0x32080c0470e79) (w 0x11c003400d808e 0x416023840e800f 0x922083c0471049 0x11c19c410b808e))) (q (q (w 0x4f6023874a822f 0x8a0b0c0470dd9 0x11c3994023808e 0x596023828882c7) (w 0x19c20b4c0470519 0x11c16b417b808e 0x67602382e28303 0x5f20efc047042d)) (q (w 0x11c00e417d808e 0x70c01181be803b 0x36426940478206 0xadc30780490b56) (w 0x3c2081c251049e 0x23c3be41c38e5e 0x40c2d14205826e 0x1a081c5490b66))))) (q (q (q (q (w 0x4c4192420789b2 0x234330420f8172 0xc2a10bc0870896 0x49c0a542218622) (w 0x88416e8325018e 0x11f416a8031021a 0x85c22585770bf6 0xb520a5c2d5016a)) (q (w 0x2c1074217816a 0xf6a0a5c2d50296 0xa6c15581fb060a 0x72c1a1420f8262) (w 0x1c1c1728007040e 0x9404d86b7052e 0xe0c3db830d05a6 0x16ec10786610122))) (q (q (w 0x1fe416a822f0896 0xb5405a83110296 0x24403c8660800f 0x6bc3bb82170896) (w 0x8c077402585aa 0xa92011c131025a 0x1742d081d70732 0x1ddc01281ab0046)) (q (w 0x85c22585bb035e 0x8bc107407985aa 0x1e40ef810f0cc2 0x1ddc01281ab0046) (w 0xb5422585bb035e 0xa742724023842e 0x1282012c05d0b42 0x190c01180250112)))) (q (q (q (w 0x11f401882170896 0x3940b182988047 0x7fc434832500ca 0x2d414b802305aa) (w 0x85c192402585aa 0xb5401286db0046 0x9605a88048047 0x234028c051018d)) (q (w 0x1b6203cc0b500cb 0x112c2e580070d76 0x168436184e4800f 0x1c2f380db01b2) (w 0x112c0118031024e 0x21c330400788fa 0x1140034091811a 0x4c405a8091018e))) (q (q (w 0x1e22582d50046 0x34405881c10979 0x111402484bd099e 0x11f401880330242) (w 0x11422786890072 0x24610082a48047 0x2d438680ef0649 0x43e011808f010e)) (q (w 0x48622780870a51 0x4820a5c3d703fd 0x8c0468023021e 0xc1c0ee82e0821f) (w 0x8c03f864d06b6 0x8e087844f0072 0x209c090c847051d 0xa6c01181310172))))))) (q (q (w 0x15c2011c007021e 0x43e2ff859b0926 0x70e09b81c30271 0x40c026804b0001) (w 0x8ec31d83748003 0x13602e84b28097 0x18bc275823909d9 0x75e11c85748397)) (w 0x8e42bb84990a15 0x35c1cd80cd01c2 0x77602e80db0c3e 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14351922699557398528015),(3,138552894513267),(4,111061009965144),(6,98967590600843),(7,9150404799259365326896),(8,98967590600816),(10,5387097863744825712655),(11,14362787926),(12,7084391977708732424256),(13,1368201),(14,1017931725769457778),(16,1117015867252326480),(17,118205755318287),(18,118210050506887),(20,1121530462801936498),(21,136351723864161),(22,9187428918740993122419),(23,8188248126),(24,507950),(25,102262836715598),(26,118209714733110),(27,1008923974476439630),(28,16711630971),(29,8264825971336050040848),(31,1116998272919207993),(32,14429921343),(33,508942495175229454),(35,1121499123834855559),(37,1116992771333824559),(38,12281839679),(39,544971292194054161),(40,84672462856327),(42,842273196212314227),(43,648579924831633455),(44,837722862441324602),(46,1581239),(48,1135012671696887872),(49,563003285573967897),(50,118207835938951),(51,139102583791803),(52,79169199783996),(53,1121515066619011186),(55,12214730815),(56,105559626489920),(58,819738702582046743),(59,10268860558),(60,118210050531463),(64,4464643552723061112888),(65,139100771729565),(68,14429905043),(72,103908211294255),(73,118761685377159),(74,102266796171319),(75,12416393279),(76,1134992877668802648),(77,116561924391106),(78,12483739711),(79,842274297670189170),(80,119304595710031),(81,139103322128538),(82,1135030263882932320),(83,1135009370343432208),(84,4169428079254035619857),(85,1139547057717338269),(86,67077122220094),(88,9150422813657874776121),(91,945840589512499214),(94,121508719665298),(95,118210855911559),(97,977399330331181209),(98,7342335622723857211439),(110,14362820694),(111,139103053611202),(112,138553499066414),(113,1139547607271874674),(114,950359589014364275),(115,1008859097451659311),(117,6862796847897752903769),(118,873790146729820294),(119,873792345753075846),(120,1013429227600052418),(121,124804368777350),(122,122105197422654854925770786),(123,7919788091),(124,118207567519858),(125,68727396507707),(127,124258908258418),(128,1121520016837673154),(129,67),(130,9335174027360312295618),(131,1121515618656944322),(132,623986462939540743649944535102),(133,9335174016915689980018),(135,1116998272918880304),(136,14161174670),(137,11275657350),(138,102816619348115),(139,1121515617918664857),(140,842273745968218226),(141,1139547609688113266),(143,123154966773847),(144,76472712461335815397785715),(145,1139547609419292786),(146,121502545150017),(148,1135009370880303128),(151,864776895597092923),(153,105559626580056),(154,79172353777679),(155,14430134386),(156,990910679707304050),(157,8264789925495929651214),(158,968386083359834265),(159,9298167872247065698352),(160,30226576963109793810677830),(162,118207097659506),(165,111612981035162),(166,1116976275706617903),(167,355820107844632593),(168,9298275991628773335127),(169,14094516411),(170,7718363195),(171,3283912302273648320526),(175,102816485367922),(176,1139526168003281090),(177,995413729243398294),(178,9335174027360043810930),(179,136353804116083),(180,118207835979890),(181,1135041810500321395),(182,463919145969926223),(183,1135009371148263485),(185,7158178972145177116786),(187,102816619585650),(188,7416487435122425118868),(189,98967590625448),(190,9335174016363585175666),(191,819754100241612915),(192,1013428127081709682),(193,16980385987),(194,117660629655616),(195,139103321940141),(196,8744265651027836411951),(197,9150449805020545810496),(198,124808731189362),(199,963881381267652723),(200,7516905543),(201,118209782366271),(203,7896071221203106922560),(204,105561304514622),(206,968374535534567538),(207,56826413437437135541125235),(210,105561304260672),(211,66526963695641),(212,66526963753040),(216,864793393506418749),(219,102816619257970),(220,67705454253615325249019951),(223,102816686727334),(224,62126769504303),(225,1013430876867412082),(226,4169432588351288385583),(227,544971293200973879),(228,837769594504372278),(229,12214329368),(232,35738289111088),(233,14362787959),(234,6510280784),(235,1116992771199590447),(236,1597627),(238,16913014847),(240,972895726676861066),(242,13556752467),(243,1720459),(244,16643973175),(245,134705007009907),(246,118211594076303),(248,139104933027954),(249,14295916658),(250,963886882650996851),(251,968389930576674995),(258,1121520016703283314),(259,9187320822455069933703),(264,1139547610090487922),(266,1139535512979595432),(268,136903627808882),(270,14161174642),(271,134704335839346),(273,6510313552),(274,35738289143864),(275,968380584526274698),(276,6973414248747798872089),(277,1116971880478531599),(278,68725987016733),(281,1134992872366866479),(283,53332220182607),(286,869298094525030544),(288,842273746773524594),(289,9335169523761758765171),(291,837748703783444496),(293,102262836715622),(297,124259378307186),(298,53332488609809),(299,128107601912018),(303,563017031550246974),(304,6863013036624933077107),(305,6863013045421294633075),(306,35738087718941),(309,62129386946608),(310,136352327721024),(314,4353868498393367126038),(317,12550815883),(318,842274297670066290),(321,1139547610761625714),(322,1121511768487010418),(327,129755929460851),(330,1139547609419415666),(332,120960708993171),(334,35737886384145),(335,51132592922694),(336,4464643538427195088921),(337,136349643186268),(339,12214788208),(340,6936818044912748806259),(342,14362271859),(343,16980197533),(344,544992736429408312),(345,43985767317518),(346,43985767284750),(347,43435675926542),(348,1135043453257646142),(349,66526963687497),(354,16643973235),(355,7986896974),(356,1134990677236408344),(357,15034097808),(358,136347428741198),(359,508963937799495697),(360,62128917250065),(365,963873134192189555),(367,6936818045459752861811),(368,1008908579367706720),(372,136351656632435),(373,123709354041488),(374,16643973232),(378,837755299443515453),(379,9150287687527111827515),(381,107214867447922),(382,531473140380483654),(383,1121512317907263602),(384,842273747041992818),(385,1139547610090717298),(398,12617998475),(399,35738087784477),(400,66526963794007),(402,6899902032168378056819),(410,9334894774494520754291),(411,1121520566325100658),(413,118761685434482),(414,7158142929604665491590),(418,118210990121095),(419,67077927321655),(424,136354542829625),(427,864770297587687439),(430,14563418192),(432,64683213604146136272723982),(440,12885418031),(442,105561304514607),(445,544997683829071951),(448,68010231678997415572422810),(449,972895730502393991),(453,1008923974476628057),(457,1139513521673158810),(458,864776897878794299),(460,1135012667535532079),(461,15033565265),(462,62126769537071),(467,80273610948710),(478,100615448510550),(484,138550948356198),(492,1022428728394137754),(498,873798944500670602),(499,15099871248),(507,100063074705447),(515,819738700300165167),(524,9664471121),(539,639039),(540,450645841190621766524854517782),(546,102262836715632),(557,824243403734728790),(575,1117015863091380280),(582,7969961798434873278543),(583,35738289143856),(584,100614307520609),(585,66524816007216),(587,563012080190742557),(591,101712409403439),(592,968374534997680271),(594,61578490232846),(595,14315123807345938333762),(598,14942313105852063088706),(599,68727396114491),(603,80273610948720),(604,544997683828563985),(606,864793391291850816),(612,4464621029226963206169),(628,846779544618819726),(641,1117015867252736089),(643,549504033309073455),(647,1116998272986169441),(658,118207835955342),(660,837749804301860922),(661,968389381491712064),(664,837753101829955608),(671,14161469587),(677,1117015867252408409),(684,1013394588621160582),(703,8560262142083443318919),(724,553978492321456153),(773,3800421136337515962385),(774,105562780344367),(778,120960708960390),(779,1116994970424639603),(780,7084369463005371957271),(781,1117015863091658841),(783,123157516910655),(790,78620383592518),(792,12886425663),(793,14765605051),(798,508950193299922958),(801,118209782169742),(803,508960090045931545),(805,118211527385238),(806,1802379),(815,105563317329944),(817,864771402066083904),(821,13087727702),(823,963875885588340800),(827,1117015859333111863),(835,1139516821147631770),(836,12550586510),(839,14430003350),(840,12886392895),(842,75263602025642968384438417),(847,80273610948654),(855,7158178974346951868550),(859,102816753819802),(861,62128917250127),(864,4464503913093844484121),(873,14765670587),(876,138546720432240),(883,1139531665628430507),(889,463901001410535438),(892,120960373448851),(897,1135043453794582643),(899,15101173914),(900,12550815914),(902,1597594),(911,100617260548230),(915,123704655822982),(920,118211594215559),(930,14094540954),(945,16980222106),(949,553996086655246361),(953,118211594494102),(954,968389926616694843),(955,968376736571383955),(972,508966138500882511),(976,100065222320144),(977,118211594109078),(982,968374534997622918),(988,62128917282895),(989,14765670605),(992,864771402066083903),(1009,15638003879),(1013,35666890743346460969328665),(1019,4353868498392762753046),(1020,118761685704851),(1024,864790096045735999),(1030,100615448510510),(1041,14094393483),(1043,14765482123),(1049,4464621029226963197977),(1078,139100771664029),(1079,1139516821147680944),(1082,1139547610761617589),(1091,770151273629868046),(1095,9298023808193931870364),(1096,873796744135131270),(1098,1121523865061089449),(1099,118211594076294),(1105,8265118731706551206032),(1109,138554371711148),(1110,103366643605651),(1116,508942495712141337),(1121,6752183951195412414550),(1129,68723839295536),(1139,138550948356208),(1141,138546787311687),(1151,12148154512),(1154,968389930844643440),(1160,101167351849095),(1166,968375087236694151),(1167,1139513522210095258),(1189,299617156619161784526542594073),(1195,12214788211),(1196,36574359938868021761269782),(1212,9298275989428407902297),(1214,9298122867041077305433),(1215,138552827412599),(1220,968389380955103382),(1221,136351925067834),(1230,136347428741232),(1231,7986897008),(1243,1135024762096869462),(1246,14362271856)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x5fc05b804509d1 0x774109868703ee 0x35c1cd809d016a 0x2de02e80db086e) (w 0x35c05b820d0479 0x2de02e809d0082 0x1e8430f831905a1 0x35c00b806f0396)) (q (w 0x2de05b805d01b6 0x38c25c81d70ab9 0x2dc033804110de 0x35c3d081cb00de) (w 0x38e02e80db0c3e 0x8e401a8647002d 0x1bc05b80e301c2 0x36c30f84370396))) (q (q (w 0x1be02e809d00ba 0x5e4148409d8c62 0x37c07483310c96 0x2f405d888f06d6) (w 0x185416f80fd023a 0x7c250869f0226 0x27c05a801b0c86 0x64c3bb866b0356)) (q (w 0x1bc1b882f9011e 0xb6c344401b813a 0x9ea00dc01b013a 0x6e04e801b0346) (w 0x1f0448886890139 0x1bc1b8801b101a 0x1a7a00dc09d037e 0x1bc1b8827d036e)))) (q (q (q (w 0x45200dc01b013a 0x6e04e801b010a 0x272023c047040d 0xf441214085816a) (w 0x1041b8854e813f 0x10da020c06f0036 0xe042a840b78c7a 0x157418d800906aa)) (q (w 0x4ac01e800d039a 0x31c35b880d0342 0x104042809d06e2 0x1bc00d80970cbe) (w 0x2dc1f38550801b 0x1bc1b884370d76 0x155c13b803d809a 0x10dc020806f06e2))) (q (q (w 0xc6c0e6855c809b 0x274096804d1002 0x6c04b865f0082 0x1bc1b8800d008a) (w 0x21400d809d0d6e 0x1a24022803c801b 0x20040e6855d0636 0x155c13b80970cbe)) (q (w 0x10dc020806f06e2 0x340ff81a10d6e 0xf600d809d010a 0xa3c06382930c59) (w 0x7ec0d0803d0286 0x34180801b03fe 0x155c13b8085013a 0x10dc020806f06e2))))) (q (q (q (q (w 0x340378690801b 0xea00dc02f001b 0x340848099057e 0xf60d485c88077) (w 0x178417c838b0011 0x209c09881208013 0x1b6422280b90536 0x1c7c09b87308083)) (q (w 0x13604781770482 0x13fc1e6822908d9 0x26c061825305e2 0x6040b085e1052e) (w 0x17fc19d877301be 0x13401c88e7120a 0x23c02e859b0b6a 0x7b4344404d801a))) (q (q (w 0xacc03c841880df 0x26c1c183290bc2 0x8c2e28293052e 0x111402085b50d5e) (w 0x1bc1698633009a 0x1be026808f088a 0xe0c1a2832f0545 0xd6c1b580df0bc2)) (q (w 0x1abc36c806f0b6a 0x13422280410b6a 0x6b400f868880df 0x23c026844500de) (w 0x21404480ec810b 0x134020806f035a 0x3e2020c5b5011e 0x1114017404d810e)))) (q (q (q (w 0x267c0ce406f801a 0x21605789bd054e 0xba04bc08702d1 0x3401c809d810a) (w 0xd4c1ad8320816f 0x17fc2ea821d015e 0x2de05b804d0bc2 0x175400680ad0be9)) (q (w 0x2dc05188e7015b 0x13610e80af009a 0x140b983d901fd 0x8741ac804d0026) (w 0x1ba026c00b015e 0x2de026806f810a 0x58a05dc00d0571 0x1be400280131122))) (q (q (w 0x2bc036800b0e8a 0x35c19e40bd816e 0x30e002800b0026 0x30a04ec00d0139) (w 0x2140cc40c3815e 0xe2a061c00d0186 0x4c099833d01a2 0x2c37c835b000a)) (q (w 0x19c2f080af00da 0x45c34a40df8146 0x16a40e384ff0bfe 0xaa419a82010022) (w 0x38600686d90ae2 0x3840f783d108cd 0x1b642cd83590e8a 0x19c2f0825509be)))))) (q (q (q (q (q (w 0x2f406186d90146 0x5d40b8835b0b8a 0x224403680b70df2 0x2c009800500be) (w 0xd6202fc04d015e 0x2de02f80af0296 0x340e384910ae1 0x17fc0168008817b)) (q (w 0xe341008349017a 0xd541e884648013 0x1340028009005b 0xb6404d82dd0baa) (w 0x2605787630026 0x1782016c36b0059 0x4b4008802d0012 0x17c0ff81f9123e))) (q (q (w 0x2dc16e80670b36 0x2602686d9015e 0x1be417980df02d5 0x17c036804d015e) (w 0x224444b401182e2 0x1b4002800b0026 0x4605781f90022 0x27400481eb06a5)) (q (w 0x4e0578011009a 0x18cc02282930949 0x7ac16e85d50222 0x4402680130012) (w 0x1bc0068085005e 0x6cc14e4009809a 0x4e006894a8023 0x522016c00d038d)))) (q (q (q (w 0x340a3402f801a 0x17e00681d0809b 0x66a036c00d091d 0x34112406f801a) (w 0x27608184ac810b 0xc2057c103094d 0x343604031801a 0x3e006800e816f)) (q (w 0xd1a05ec00d04bd 0x3403440c3801a 0x960a28024801b 0x4dc0128823096d) (w 0x65404a40258012 0x25621182a080d3 0x4a06fc42112b1 0x255c00d40138842))) (q (q (w 0x38e01c801a81c3 0xbe13583b5005d 0x176c15f860b0061 0x3e617581f481db) (w 0x19aa07ec1d901dd 0x16b207fc3a7085a 0x16ec181802b0306 0x17433180ff095e)) (q (w 0x14a412d80f305f6 0x3bc07e852902aa 0x112c00d40f3874e 0x3fe386822681fb) (w 0x6a081c0a50035 0x1a400d4109800e 0x1a3c3b9809a823b 0x3fe07f87088137))))) (q (q (q (q (w 0xc2a037c1b300dd 0x6a090c2dd010e 0x7cc19b412b82ce 0x516100806c8267) (w 0x51e3dc83210b91 0xd0408b83df02c9 0x17e0ae805e8293 0x51e19081470bfd)) (q (w 0x52e1d483ab0f31 0x13920aec6170035 0x53c27240ed81da 0x58e02f84ce829f) (w 0x5b20b2c36b0385 0x1244075832103ca 0xc441ad813882d7 0x181a09cc6bb0f72))) (q (q (w 0x16820b6c58b089a 0x1642be40fb81f6 0x42c12b844280b3 0x6a085c13703e2) (w 0x52c0a041758392 0xc4c15e87b904ee 0xb8400d4141862a 0x2cc14d818e8297)) (q (w 0x20cc12540b38016 0xe422286170a62 0x752061c0d30186 0x30c0a541798a06) (w 0x3043b940c38856 0xbec1e9835902c2 0x5e4060c01d026e 0x35c1cd80d300ba)))) (q (q (q (w 0x52e03480e30186 0x2f60ea80bd12f1 0xf240b688330251 0x29c00d40bd817a) (w 0x8b205ec0bd0586 0x2f428e86010c36 0x52c06980d7019a 0x2f603480e303d2)) (q (w 0x30406e82770129 0x34c27c805d08fe 0x40c2ef86770bca 0x30c05e806901c6) (w 0x26401d8036817b 0x4c1e084fe806f 0x34c0d384ec8077 0x35c2668567057e))) (q (q (w 0x26602e80bd0ad6 0x15c40ad802f0035 0x2642ba80390ade 0xc42b382bf0092) (w 0x17406b84cd0ad6 0x15e204cc0db017a 0x1a405ec09901ee 0x14c406882468183)) (q (w 0x161c00d883300be 0x6d403485810b0a 0x57403480f70182 0xc7c29040c180d2) (w 0x4e40a080168187 0x164409c819681ef 0x163c2ca859b00e2 0x70401841038132))))))) (q (q (q (q (q (q (w 0xc3c1d080c48273 0x6543ba801d011a 0x7600484b70b0e 0xe6c068803b0be9) (w 0x7400b81d50562 0x6d403484b701d6 0x760ca85f50012 0x19341bb83950059)) (q (w 0x26409c8587003a 0x304081804b036a 0x6d407381950062 0x7601880c10206) (w 0x16e40ca80f70d75 0x17942ff85f90b92 0x166a00ec0c1003a 0x1a404c857901f6))) (q (q (w 0x344053403b803a 0xf24264805f0252 0x6d408e80a511ce 0x6a01dc01d0076) (w 0x74034803b02da 0x33c0b7802c803b 0xee0b18586805b 0x5c05b80d509e1)) (q (w 0x166425e810d02ca 0x12e0ca80990b1e 0x26406c860d0925 0x7408e80310096) (w 0xb404c80608097 0xb600e811d0096 0x65406783510185 0x2642cf858b003a)))) (q (q (q (w 0xe408e401d805a 0x6cc042401d803a 0x166c1bd8590805b 0x13d2025c59f0b2a) (w 0x1834087405f81aa 0x8040c4828280c3 0x6e42f04069873a 0x142c0ac8264814b)) (q (w 0x158c2b08571019e 0x5d2053c01d0132 0x9aa05bc957003a 0x1640e086bb086a) (w 0x6c30b844f0066 0xb1401880bd02b2 0xc3202cc0e30067 0xb1c13180270142))) (q (q (w 0x164047808904c2 0x2842464027816e 0x226029807680b3 0x10a4019803906e9) (w 0xc404c802701ba 0x161c0aa85f4804f 0x12415a4027804e 0xce2df839b09b6)) (q (w 0xb8400d84270bbd 0x7401a4027804e 0x2040d78988806b 0x2642cc80eb026e) (w 0x23c04c826d0b3e 0x127c4c4402b8056 0xac0478081826e 0xae0188027006a))))) (q (q (q (q (w 0x164404780a10675 0x28601380350132 0x26c18881250f75 0x86404781370676) (w 0xd401580a10137 0x1c40c5402b804e 0xe6c0e240358132 0x5342e183c101a2)) (q (w 0x34411540a18b92 0xad40ea83170a06 0xaf401082bd04ee 0x37401880350142) (w 0x2640d240218056 0x8401c802b01ba 0x170c216801a806b 0x234c2c240a18072))) (q (q (w 0x1a400d842d12fe 0xe401a81590142 0x9c01580dd0042 0x405740218062) (w 0xa7c02d82e7056e 0x37c0a382fd0526 0x3742a5819102d6 0xbb400d82bb0082)) (q (w 0x17142f585390bea 0xc4013801d0ae2 0x166a000c0210bfe 0x842b880990136) (w 0x2b40008027003a 0x600080390042 0x29413b80d10065 0x2642ca808101ba)))) (q (q (q (w 0x742b585bf0bc2 0x179401885df004e 0x1f405240218002 0x742b585e50042) (w 0xc404c80010b2a 0x1604085813e803b 0xc40ac80270b5a 0x26400085950bc2)) (q (w 0x38c00e4021803a 0x10b401080dc803b 0x600085df003a 0x401d80d50161) (w 0xc40538000803b 0x36416784d08043 0x16442cc859f0782 0x2013c0990b36))) (q (q (w 0x6f402f402b81b2 0x1724067812f010a 0x9c06c801d0132 0x10a019c0010062) (w 0x78c10184c70092 0xcc018801b073a 0x3640678027003a 0x3200ec0010062)) (q (w 0x364067801d0362 0xc40008099004e 0x33c000400d81c6 0x7417b839c803b) (w 0x26413682ed1316 0xe72013c00d0062 0xb04017403385ea 0x16442cc84d106ae)))))) (q (q (q (q (q (w 0xbe04c860d0b36 0x109c216820501b9 0xbc00e8032806b 0x3401380350056) (w 0x17d401880010042 0x40068027006a 0x27407a40018042 0xd6429f818e801b)) (q (w 0x8607685fa803b 0x2013c0ab0001 0x57c000402b82e2 0xce0968000805f) (w 0x201ac1310001 0x2e4000403982e6 0x10605a80008077 0x2021c1fb0001))) (q (q (w 0x7e4000405b83fa 0x1a610d800080bf 0x2040c1ff0001 0x84c000409982ee) (w 0x2760cf80008137 0x2050c8750001 0x22b400040a590da 0x2ae1428000814f)) (q (w 0x2056c1150001 0x9ec00040af8552 0x2d636980008163 0x205bc6330001) (w 0xc74000405580aa 0x2f614c80008173 0x2060c1530001 0x6fc00040c3842a)))) (q (q (q (w 0x37608c8000818b 0x206fc3250001 0x61c00040838106 0x39e343800081c7) (w 0x2033c0670001 0x6400040eb8e12 0x3b635780008033 0x2023c0470001)) (q (w 0x1a24000407980f2 0x3de1c9800081eb 0x2012c0250001 0xddc373400181fe) (w 0x172a034c069055e 0x292010c5e70042 0xf94063406980d2 0xdac04f835481f7))) (q (q (w 0x15dc105806c813f 0x1b62b180cf0a16 0x16fa07fc1a9002d 0x23ac31e41038566) (w 0x42e36c84e50b96 0x43614d8035051d 0x6a013c0270149 0x50c45540a5933a)) (q (w 0xec01a810d0086 0x118c021410f8c9a 0xd4326803b021a 0x10e01980f68077) (w 0x225406283c30fc5 0x82404240f7839a 0x143c2ca40858376 0x73c062410d80ba))))) (q (q (q (q (w 0x3be07780de818b 0x5c03c81070242 0x2b446140798082 0x10403c83bd00a2) (w 0x31c05f805280f3 0x44a03fc07f027a 0x31422d80f71222 0x45c03f8017039e)) (q (w 0x1d8c01d807901d2 0x1fda03cc04100d2 0x16540c284f10c32 0x514053407f85f2) (w 0x3aa053c03102b2 0x24405740ad910e 0x39406083d702b2 0x2b40158159015a))) (q (q (w 0x56405380c7008a 0x3bc00480d100fe 0x15403c84290062 0x13fc01685708057) (w 0x5fc02f8201073a 0x63c03f83d10142 0xac00280d101be 0x1e421482f90062)) (q (w 0x1dc074402b8082 0xcf402980ef0106 0x15fc1e1817a805b 0x45c0508105018e) (w 0x63c07483d100f6 0x37c01980690ec6 0xbe402a802d000a 0x10401582cb00f2)))) (q (q (q (w 0x3b41eb80808057 0x11a00ec03b003a 0xac020801d0086 0x3ba00ec07905f2) (w 0xae02a80530a4a 0x23ac2bb897d0fd5 0x255c22582c90bce 0x1fc283802d802e)) (q (w 0x240688109002e 0xb400d403392ae 0xcc07780d100ca 0x255c00e803100aa) (w 0x10e00380e08067 0x10c029c0fd0041 0x1040198957003a 0x8dc068897c8067))) (q (q (w 0x172c2f38021057a 0x6c22586d9000e 0xd74246401d803a 0x267c2ef82bd011e) (w 0x7421382c7055a 0x139a00ec0410066 0x6cc28284ff092e 0x15407740338466)) (q (w 0x21c16e87a28087 0x12e00e804a80ab 0x22202fc159001d 0x12a005c00b01a2) (w 0x2c004801d00be 0x15400b404b8062 0x3fa025c0430096 0x167c00c80c7011a)))))))) (q (q (q (q (q (q (w 0x142cd859500e2 0x31c022804c8033 0x640ac805f00f6 0x37c093801d0062) (w 0x18202ac04b000a 0x74025803100ca 0x214006405f80aa 0x1dac1b1835f001e)) (q (w 0x1d427f82750036 0x17fc29c85eb05d2 0x183409a804c801b 0x9c28e800d01a2) (w 0x178402f80170176 0x37c09380550b8a 0x12c00c80050062 0x432006c041003a))) (q (q (w 0x2b200cc00d003a 0x1c011803b01da 0x11407d40238062 0x2cc07680ad01d6) (w 0x12da011c0310046 0x5641cc80090076 0x26018844b0046 0xb342f282bd00b1)) (q (w 0x4ac047801b083e 0x64004801d0047 0x7400480a5001a 0x228a004c019001a) (w 0x1c049891d004e 0xc5c2de4007803e 0x40c15981d50b92 0x14003818f0526)))) (q (q (q (w 0x22c063804500a2 0x22c028839b0046 0x1400383608033 0x6c2e2839b008a) (w 0x31c0288019133a 0x3400e80090116 0x35c01540078082 0xdc08f400980ba)) (q (w 0x19c066802d01ae 0x1c02e80170852 0x174021800b0012 0x23fc0bf4009800e) (w 0x26c073809d049a 0x255c032810900ba 0x1c02e8009000a 0x10a403380528013))) (q (q (w 0x35c02e8009002e 0x10a003c041000e 0x2605e864d0f5a 0x3600380d90055) (w 0x23c3fc810f1185 0x3c4004836b001a 0x26003870705f2 0x1a006c7270221)) (q (w 0x53c2e5401981b2 0x20409380fd0b42 0x340518019067a 0xc402180170852) (w 0x3600480b3000e 0x3b404083e50ab1 0x1c00480b3001a 0x1834019806c8013))))) (q (q (q (q (w 0x661958092801b 0xc24169809f0211 0x37c05f870701e2 0x31c00c82e9000a) (w 0x760048007011a 0xb242bb801109c9 0x3e405140118896 0x364002801d003f)) (q (w 0x1682011c0070012 0x10a400d844b0022 0x1c06c80310046 0x26da008c01d002e) (w 0xab400d844b0216 0x6407180c7008a 0x22c06380d9008e 0x78438380f08033))) (q (q (w 0x139200ec0c7000e 0x1c0c16485a1009e 0x59c00f801b0896 0x3640028003003a) (w 0x2400880190116 0x1c06a8031000e 0xc06d80068007 0x1344054859a8007)) (q (w 0xa002c5910b32 0xd2c02d40038082 0x119c01780ab079e 0x48c08d80c303b6) (w 0x1e10881f1052a 0x5a2004c1c10049 0xc02081370a56 0x5c337807e8023)))) (q (q (q (w 0xd5c37940198022 0x364002401b8c1a 0x640188011002e 0x4602080dc800b) (w 0x10407583e501b9 0x26405880030132 0x1600180050033 0x200ec35b016d)) (q (w 0x5a40f3808d01e6 0xc0208137012e 0xd6417f80ea8003 0x8441e983d50082) (w 0xc6445c8438803f 0x131406580328047 0x8c27684fd0152 0x8e0e980170062))) (q (q (w 0x9627c88b90ad5 0x1cc01880050046 0xae1fb806e804f 0x1cc013857109fe) (w 0x9e0e980050062 0xaf401181570d75 0x1140188025002e 0x1d4015402381ea)) (q (w 0x9c011857109fe 0x74c00b80050062 0x7c0028031080e 0x2200fc0030002) (w 0xfc01880050006 0x2542ff4009803e 0x7042b884ff0322 0x7c01f80050062)))))) (q (q (q (q (w 0x177a004c009002e 0xc427c85e50026 0x404003800c8027 0x10406c8707019e) (w 0xc00480050062 0x14306800e800f 0x2400380d90062 0x2d2002c0030032)) (q (w 0xa41c280eb043e 0xf4c14b83d70266 0xe6c111811e800f 0x1c05b835b01ae) (w 0x5c0338003019a 0x1e000800500ba 0x1406680d702a1 0x1402e801700ce))) (q (q (w 0x5c00980070002 0x1c000800500ba 0x1c06d8004800f 0x5c0318576800f) (w 0x13b42b5800100ce 0x17406680070a16 0x1600280db000a 0x5f406183e10505)) (q (w 0x14001806b0246 0x1400182110292 0x88c149801c800f 0xb0c02480098276) (w 0x3e0688004801b 0x4e2b1801b0b31 0xc00a80390159 0x2e01880050016)))) (q (q (q (w 0xd40c6846307b5 0x2e40f3829b0c9a 0x2401e40158162 0x2c03d80f5008a) (w 0x18340028003002a 0x5c08f80130736 0x3c01880070002 0xe6c000801700ae)) (q (w 0x131a003c031001e 0x140648513001a 0x47c02b8031092e 0x4c00080170042) (w 0xc400780070736 0x42000c00501aa 0x14001800100fa 0x96c000c00501a6))) (q (w 0x30412c80008007 0x6 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h95 h109 h111 h117 h123 h125 h128 h136
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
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
  have u55 := (R u119 Z2806 119)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1500,(R (R Z2961 u123 123) u125 125),(R Z4164 u120 120)⟩,⟨Z547,(R u98 Z1827 98),(R u63 Z3243 63),Z547⟩,⟨(R u82 Z909 82),(R Z2195 u171 171),Z3937,(R u82 Z909 82)⟩,⟨Z1286,Z2374,Z4056,Z1286⟩⟩,⟨⟨(R u65 Z127 65),Z1542,(R u63 Z3023 63),(R u65 Z127 65)⟩,⟨(R u79 Z647 79),(R u98 Z1932 98),Z3488,(R u79 Z647 79)⟩,⟨(R u82 Z1009 82),Z2249,Z3959,(R u82 Z1009 82)⟩,⟨Z1370,Z2488,Z4078,Z1370⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1629 u16 16) u160 160),Z3117,(R Z296 u66 66)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2021,Z3854,(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1119 82),Z2269,Z4016,(R u82 Z1119 82)⟩,⟨Z1423,Z2652,(R Z4107 u103 103),Z1423⟩⟩,⟨⟨(R u65 Z441 65),(R u98 Z1730 98),Z3222,(R u65 Z441 65)⟩,⟨(R u80 Z818 80),(R u109 Z2109 109),Z3915,(R u80 Z818 80)⟩,⟨Z1225,Z2343,Z4034,Z1225⟩,⟨Z1447,(R u117 Z2788 117),(R Z4137 u120 120),Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1512,Z2992,(R u65 Z27 65)⟩,⟨Z554,(R u98 Z1837 98),(R u63 Z3266 63),Z554⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2218 u111 111),(R Z3943 u87 87),(R u82 (R Z916 u66 66) 82)⟩,⟨(R u82 Z1323 82),(R u63 Z2390 63),Z4062,(R u82 Z1323 82)⟩⟩,⟨⟨Z139,Z1550,(R u63 Z3030 63),Z139⟩,⟨(R u109 Z653 109),(R u98 Z1943 98),Z3635,(R u109 Z653 109)⟩,⟨Z1025,Z2254,Z3986,Z1025⟩,⟨(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z4082,(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z310,(R u80 Z1646 80),(R (R Z3122 u123 123) u128 128),Z310⟩,⟨(R u80 (R u79 Z804 79) 80),(R (R Z2060 u103 103) u120 120),Z3899,(R u80 (R u79 Z804 79) 80)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u109 Z2307 109),(R Z4020 u87 87),(R (R Z1154 u55 55) u151 151)⟩,⟨Z1427,(R u119 (R u117 Z2729 117) 119),(R Z4112 u103 103),Z1427⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z1737 98),(R (R Z3226 u125 125) u128 128),(R u65 Z449 65)⟩,⟨(R u80 Z829 80),(R u98 Z2145 98),Z3921,(R u80 Z829 80)⟩,⟨Z1247,(R u109 Z2357 109),Z4039,Z1247⟩,⟨(R Z1470 u157 157),(R (R Z2881 u55 55) u184 184),(R Z4142 u115 115),(R Z1470 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1529,Z2998,(R u65 Z31 65)⟩,⟨Z558,Z1850,(R u63 Z3270 63),Z558⟩,⟨(R (R Z965 u87 87) u115 115),Z2223,Z3948,(R (R Z965 u87 87) u115 115)⟩,⟨(R u82 Z1332 82),(R Z2456 u176 176),(R Z4067 u103 103),(R u82 Z1332 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u63 Z1560 63),(R u63 Z3037 63),(R u1 Z207 1)⟩,⟨(R u79 Z658 79),(R (R Z1979 u55 55) u167 167),Z3665,(R u79 Z658 79)⟩,⟨(R u117 Z1069 117),Z2258,Z3995,(R u117 Z1069 117)⟩,⟨Z1398,(R u98 (R u82 Z2586 82) 98),(R Z4092 u115 115),Z1398⟩⟩,⟨⟨(R u79 Z331 79),(R u34 (R u1 Z1666 1) 34),Z3177,(R u79 Z331 79)⟩,⟨(R u80 (R u79 Z808 79) 80),(R Z2089 u45 45),Z3903,(R u80 (R u79 Z808 79) 80)⟩,⟨Z1186,(R (R (R u109 Z2323 109) u111 111) u125 125),(R Z4025 u87 87),Z1186⟩,⟨Z1433,(R u117 Z2736 117),Z4117,Z1433⟩⟩,⟨⟨(R Z510 u66 66),(R u98 (R Z1745 u66 66) 98),(R u63 Z3232 63),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2157 98),Z3925,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1267,(R u109 Z2362 109),(R Z4046 u120 120),Z1267⟩,⟨Z1479,Z2921,Z4150,Z1479⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1535,Z3015,(R u65 Z115 65)⟩,⟨(R u80 Z598 80),(R u109 Z1887 109),(R u63 Z3274 63),(R u80 Z598 80)⟩,⟨(R u82 Z998 82),Z2230,Z3954,(R u82 Z998 82)⟩,⟨(R Z1364 u155 155),(R u80 Z2474 80),(R Z4073 u115 115),(R Z1364 u155 155)⟩⟩,⟨⟨(R u65 Z237 65),(R u63 Z1571 63),(R Z3094 u188 188),(R u65 Z237 65)⟩,⟨(R u109 Z664 109),Z2011,Z3756,(R u109 Z664 109)⟩,⟨(R u82 Z1108 82),Z2265,(R Z4009 u120 120),(R u82 Z1108 82)⟩,⟨Z1404,(R (R Z2616 u55 55) u179 179),Z4100,Z1404⟩⟩,⟨⟨Z406,(R u98 (R u65 Z1692 65) 98),(R Z3200 u190 190),Z406⟩,⟨(R u80 (R u79 Z812 79) 80),(R u109 Z2097 109),Z3907,(R u80 (R u79 Z812 79) 80)⟩,⟨Z1191,(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z4030 u87 87) u120 120),Z1191⟩,⟨Z1440,(R u117 Z2745 117),Z4122,Z1440⟩⟩,⟨⟨Z541,Z1781,(R u63 Z3237 63),Z541⟩,⟨(R u82 Z902 82),Z2170,Z3931,(R u82 Z902 82)⟩,⟨Z1277,Z2367,Z4050,Z1277⟩,⟨(R (R Z1496 u95 95) u125 125),Z2948,(R Z4156 u115 115),(R (R Z1496 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1503,(R (R Z2964 u123 123) u125 125),Z4165⟩,⟨Z548,(R u98 Z1828 98),(R u63 Z3246 63),Z548⟩,⟨(R u82 Z910 82),(R Z2196 u171 171),Z3938,(R u82 Z910 82)⟩,⟨(R u82 Z1316 82),Z2375,Z4058,(R u82 Z1316 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1546,(R u63 Z3024 63),(R u65 Z128 65)⟩,⟨(R u109 (R u79 Z648 79) 109),(R u98 Z1936 98),Z3495,(R u109 (R u79 Z648 79) 109)⟩,⟨(R u82 Z1011 82),Z2250,Z3960,(R u82 Z1011 82)⟩,⟨Z1381,(R Z2513 u53 53),(R Z4079 u103 103),Z1381⟩⟩,⟨⟨(R Z299 u66 66),(R (R Z1630 u16 16) u160 160),(R (R Z3118 u123 123) u128 128),(R Z299 u66 66)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2031,Z3866,(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1120 82),Z2271,(R Z4017 u87 87),(R u82 Z1120 82)⟩,⟨Z1424,Z2693,(R (R Z4108 u103 103) u115 115),Z1424⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1732 98),Z3223,(R u65 Z443 65)⟩,⟨(R u80 Z819 80),Z2114,Z3916,(R u80 Z819 80)⟩,⟨(R (R Z1231 u87 87) u120 120),Z2344,Z4035,(R (R Z1231 u87 87) u120 120)⟩,⟨Z1456,(R u117 Z2789 117),Z4138,Z1456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1516,Z2994,(R u65 Z28 65)⟩,⟨(R u79 Z555 79),(R u98 Z1838 98),(R u63 Z3267 63),(R u79 Z555 79)⟩,⟨Z917,(R (R Z2219 u111 111) u123 123),Z3944,Z917⟩,⟨(R u82 Z1325 82),(R u63 Z2399 63),Z4063,(R u82 Z1325 82)⟩⟩,⟨⟨Z184,Z1551,(R u63 Z3031 63),Z184⟩,⟨(R u109 Z654 109),(R u98 Z1948 98),Z3637,(R u109 Z654 109)⟩,⟨Z1057,Z2255,Z3988,Z1057⟩,⟨(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z4085,(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z316,(R u80 Z1649 80),(R u63 Z3125 63),Z316⟩,⟨(R u80 (R u79 Z805 79) 80),(R (R Z2061 u103 103) u120 120),(R Z3900 u87 87),(R u80 (R u79 Z805 79) 80)⟩,⟨(R (R Z1155 u55 55) u151 151),(R u109 Z2309 109),(R Z4021 u87 87),(R (R Z1155 u55 55) u151 151)⟩,⟨Z1428,(R u119 (R u117 Z2730 117) 119),(R Z4113 u103 103),Z1428⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1739 98),(R (R Z3227 u125 125) u128 128),(R u65 Z450 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z2148 98),(R Z3922 u87 87),(R u18 (R u1 Z840 1) 18)⟩,⟨Z1248,(R u109 Z2358 109),Z4041,Z1248⟩,⟨(R Z1471 u157 157),(R (R Z2883 u55 55) u184 184),(R Z4145 u120 120),(R Z1471 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1530,Z3003,(R u65 Z32 65)⟩,⟨Z562,Z1852,(R u63 Z3271 63),Z562⟩,⟨(R (R Z966 u87 87) u115 115),Z2224,(R Z3949 u103 103),(R (R Z966 u87 87) u115 115)⟩,⟨(R u82 Z1334 82),(R (R Z2458 u16 16) u176 176),Z4068,(R u82 Z1334 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u63 Z1562 63),Z3071,(R u65 Z231 65)⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z1982 u55 55) u167 167),Z3703,(R u109 (R u79 Z659 79) 109)⟩,⟨(R Z1070 u87 87),Z2259,Z3996,(R Z1070 u87 87)⟩,⟨Z1400,(R u98 (R u82 Z2587 82) 98),(R Z4095 u120 120),Z1400⟩⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R u34 (R u1 Z1668 1) 34),Z3183,(R (R Z349 u87 87) u103 103)⟩,⟨(R u80 (R u79 Z809 79) 80),(R u109 Z2091 109),Z3904,(R u80 (R u79 Z809 79) 80)⟩,⟨Z1187,(R (R (R u109 Z2325 109) u111 111) u125 125),(R Z4026 u87 87),Z1187⟩,⟨Z1436,(R u119 (R u117 Z2738 117) 119),(R Z4118 u115 115),Z1436⟩⟩,⟨⟨Z512,Z1746,(R u63 Z3233 63),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2160 98),Z3927,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1268,(R u109 Z2363 109),Z4047,Z1268⟩,⟨Z1481,(R Z2933 u185 185),Z4152,Z1481⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1536,Z3016,(R u65 Z117 65)⟩,⟨(R u80 Z610 80),(R u117 (R u109 Z1898 109) 117),Z3317,(R u80 Z610 80)⟩,⟨(R u82 Z999 82),Z2233,(R Z3955 u115 115),(R u82 Z999 82)⟩,⟨(R Z1366 u155 155),(R u80 Z2476 80),(R Z4075 u120 120),(R Z1366 u155 155)⟩⟩,⟨⟨(R u65 Z238 65),Z1606,(R Z3096 u188 188),(R u65 Z238 65)⟩,⟨(R u80 Z713 80),Z2016,Z3773,(R u80 Z713 80)⟩,⟨(R u82 Z1109 82),Z2266,(R Z4010 u120 120),(R u82 Z1109 82)⟩,⟨Z1407,(R (R Z2619 u55 55) u179 179),Z4102,Z1407⟩⟩,⟨⟨(R u1 Z421 1),(R u98 (R u65 Z1694 65) 98),(R Z3201 u190 190),(R u1 Z421 1)⟩,⟨(R u80 (R u79 Z813 79) 80),(R u109 Z2102 109),Z3909,(R u80 (R u79 Z813 79) 80)⟩,⟨Z1192,Z2329,(R Z4031 u87 87),Z1192⟩,⟨Z1441,(R (R u117 Z2751 117) u125 125),Z4123,Z1441⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z1795 u103 103) u115 115),(R u63 Z3239 63),(R u79 Z543 79)⟩,⟨(R u82 Z903 82),Z2179,Z3933,(R u82 Z903 82)⟩,⟨Z1280,Z2368,Z4052,Z1280⟩,⟨(R (R Z1497 u95 95) u125 125),Z2958,(R Z4157 u115 115),(R (R Z1497 u95 95) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1504,Z2965,Z4166⟩,⟨(R u79 Z550 79),(R u98 Z1829 98),(R (R u63 (R Z3247 u55 55) 63) u191 191),(R u79 Z550 79)⟩,⟨(R u82 Z912 82),Z2198,Z3939,(R u82 Z912 82)⟩,⟨(R u82 Z1319 82),Z2381,(R Z4059 u115 115),(R u82 Z1319 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1547,(R u63 Z3025 63),(R u65 Z129 65)⟩,⟨(R u109 Z651 109),(R u98 Z1937 98),Z3496,(R u109 Z651 109)⟩,⟨(R u82 Z1012 82),Z2252,(R Z3982 u87 87),(R u82 Z1012 82)⟩,⟨(R Z1388 u95 95),(R Z2538 u115 115),(R Z4080 u103 103),(R Z1388 u95 95)⟩⟩,⟨⟨Z300,(R (R Z1631 u16 16) u160 160),(R (R Z3119 u123 123) u128 128),Z300⟩,⟨(R u80 (R u79 Z755 79) 80),Z2052,Z3895,(R u80 (R u79 Z755 79) 80)⟩,⟨(R (R Z1151 u55 55) u151 151),Z2273,(R Z4018 u87 87),(R (R Z1151 u55 55) u151 151)⟩,⟨Z1425,(R (R Z2696 u115 115) u120 120),(R (R Z4110 u103 103) u120 120),Z1425⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),(R u65 Z446 65)⟩,⟨(R u80 Z821 80),(R u34 Z2119 34),Z3917,(R u80 Z821 80)⟩,⟨Z1235,Z2345,Z4037,Z1235⟩,⟨Z1465,(R Z2805 u120 120),Z4139,Z1465⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1527,Z2995,(R u65 Z29 65)⟩,⟨(R u79 Z556 79),(R u98 Z1839 98),(R u63 Z3268 63),(R u79 Z556 79)⟩,⟨Z935,(R (R Z2221 u111 111) u123 123),Z3945,Z935⟩,⟨(R u82 Z1329 82),Z2435,Z4064,(R u82 Z1329 82)⟩⟩,⟨⟨Z187,Z1552,(R u63 Z3035 63),Z187⟩,⟨(R u79 Z656 79),(R u98 Z1949 98),Z3639,(R u79 Z656 79)⟩,⟨(R u117 Z1058 117),Z2256,Z3992,(R u117 Z1058 117)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z4086,(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z319,(R (R Z1654 u95 95) u128 128),(R u63 Z3128 63),Z319⟩,⟨(R u80 (R u79 Z806 79) 80),(R (R Z2062 u103 103) u120 120),Z3901,(R u80 (R u79 Z806 79) 80)⟩,⟨Z1182,(R u109 Z2311 109),(R (R Z4022 u87 87) u103 103),Z1182⟩,⟨Z1429,(R u117 Z2732 117),Z4115,Z1429⟩⟩,⟨⟨(R u65 Z452 65),(R u98 Z1740 98),(R Z3228 u125 125),(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z2151 98),Z3923,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1262,(R u109 Z2359 109),Z4043,Z1262⟩,⟨(R Z1473 u157 157),(R (R Z2884 u55 55) u184 184),(R Z4146 u120 120),(R Z1473 u157 157)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1533,Z3004,(R (R u65 Z34 65) u66 66)⟩,⟨Z565,(R (R Z1877 u45 45) u53 53),(R u63 Z3272 63),Z565⟩,⟨(R (R Z969 u87 87) u115 115),Z2228,Z3950,(R (R Z969 u87 87) u115 115)⟩,⟨Z1341,(R (R Z2459 u16 16) u176 176),Z4070,Z1341⟩⟩,⟨⟨(R u65 Z232 65),(R u63 Z1566 63),Z3091,(R u65 Z232 65)⟩,⟨(R u109 (R u79 Z660 79) 109),(R (R Z1983 u55 55) u167 167),Z3704,(R u109 (R u79 Z660 79) 109)⟩,⟨(R u82 Z1103 82),Z2261,Z4000,(R u82 Z1103 82)⟩,⟨Z1401,Z2603,(R Z4096 u120 120),Z1401⟩⟩,⟨⟨(R u80 Z397 80),(R u34 (R u1 Z1669 1) 34),Z3185,(R u80 Z397 80)⟩,⟨(R u80 (R u79 Z810 79) 80),Z2093,Z3905,(R u80 (R u79 Z810 79) 80)⟩,⟨Z1189,(R (R (R u109 Z2326 109) u111 111) u125 125),(R Z4027 u87 87),Z1189⟩,⟨Z1438,(R u119 (R u117 Z2739 117) 119),(R Z4120 u120 120),Z1438⟩⟩,⟨⟨Z522,Z1751,(R u63 Z3235 63),Z522⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2161 98),(R Z3928 u103 103),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1273,(R u109 Z2364 109),Z4048,Z1273⟩,⟨Z1490,(R Z2935 u185 185),(R (R Z4154 u115 115) u120 120),Z1490⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1539,Z3017,(R u65 Z125 65)⟩,⟨Z615,(R u34 Z1910 34),Z3318,Z615⟩,⟨(R u82 Z1000 82),Z2240,(R Z3957 u120 120),(R u82 Z1000 82)⟩,⟨(R Z1367 u155 155),(R u80 Z2479 80),Z4076,(R Z1367 u155 155)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1627 u16 16) u160 160),Z3112,(R u65 Z239 65)⟩,⟨Z716,Z2019,Z3774,Z716⟩,⟨(R u82 Z1113 82),Z2267,Z4012,(R u82 Z1113 82)⟩,⟨Z1413,(R (R Z2620 u55 55) u179 179),(R Z4103 u103 103),Z1413⟩⟩,⟨⟨(R u65 Z437 65),(R u98 (R u65 Z1695 65) 98),Z3220,(R u65 Z437 65)⟩,⟨(R u80 Z814 80),(R u109 Z2103 109),Z3911,(R u80 Z814 80)⟩,⟨Z1202,Z2341,(R Z4032 u87 87),Z1202⟩,⟨Z1444,Z2753,Z4134,Z1444⟩⟩,⟨⟨(R u79 Z544 79),Z1799,(R u63 Z3240 63),(R u79 Z544 79)⟩,⟨(R u82 Z906 82),(R Z2191 u171 171),(R Z3934 u115 115),(R u82 Z906 82)⟩,⟨Z1282,Z2369,(R Z4053 u103 103),Z1282⟩,⟨(R Z1498 u125 125),(R (R Z2959 u123 123) u125 125),(R Z4162 u120 120),(R Z1498 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1510,Z2966,Z4167⟩,⟨(R u79 Z551 79),(R u98 Z1836 98),(R u63 Z3265 63),(R u79 Z551 79)⟩,⟨(R u82 Z914 82),(R (R Z2217 u111 111) u123 123),Z3942,(R u82 Z914 82)⟩,⟨(R u82 Z1322 82),(R u63 Z2388 63),(R Z4061 u120 120),(R u82 Z1322 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1549,(R u63 Z3029 63),(R u65 Z130 65)⟩,⟨Z652,(R u98 Z1942 98),Z3632,Z652⟩,⟨Z1023,Z2253,Z3984,Z1023⟩,⟨(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2551 18) 34),Z4081,(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z303,(R u80 Z1644 80),(R (R Z3120 u123 123) u128 128),Z303⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2055,Z3896,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R (R Z1153 u55 55) u151 151),Z2275,(R Z4019 u87 87),(R (R Z1153 u55 55) u151 151)⟩,⟨Z1426,(R u119 (R u117 Z2727 117) 119),(R Z4111 u103 103),Z1426⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),(R u65 Z447 65)⟩,⟨(R u80 Z823 80),(R u34 Z2122 34),Z3918,(R u80 Z823 80)⟩,⟨Z1236,(R u109 Z2356 109),(R Z4038 u103 103),Z1236⟩,⟨(R Z1469 u157 157),(R (R Z2880 u55 55) u184 184),Z4140,(R Z1469 u157 157)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1528,Z2997,(R u65 Z30 65)⟩,⟨(R u79 Z557 79),(R u98 Z1841 98),(R u63 Z3269 63),(R u79 Z557 79)⟩,⟨Z951,(R (R Z2222 u111 111) u123 123),Z3946,Z951⟩,⟨(R u82 Z1331 82),Z2446,Z4066,(R u82 Z1331 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u63 Z1557 63),(R u63 Z3036 63),(R Z193 u66 66)⟩,⟨(R u109 (R u79 Z657 79) 109),Z1955,Z3661,(R u109 (R u79 Z657 79) 109)⟩,⟨(R u117 Z1059 117),Z2257,(R Z3994 u103 103),(R u117 Z1059 117)⟩,⟨Z1394,(R u98 (R u82 Z2583 82) 98),Z4090,Z1394⟩⟩,⟨⟨(R u79 Z328 79),(R u34 (R u1 Z1663 1) 34),(R u63 Z3137 63),(R u79 Z328 79)⟩,⟨(R u80 (R u79 Z807 79) 80),Z2064,Z3902,(R u80 (R u79 Z807 79) 80)⟩,⟨Z1184,(R u109 Z2320 109),(R Z4023 u87 87),Z1184⟩,⟨Z1430,(R u117 Z2733 117),Z4116,Z1430⟩⟩,⟨⟨(R Z509 u66 66),(R u98 Z1742 98),(R Z3229 u128 128),(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z2154 98),Z3924,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1265,(R u109 Z2361 109),(R Z4044 u115 115),Z1265⟩,⟨Z1478,Z2912,Z4148,Z1478⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1534,Z3013,(R u1 Z99 1)⟩,⟨(R u80 Z597 80),(R u117 (R u109 Z1886 109) 117),(R u63 Z3273 63),(R u80 Z597 80)⟩,⟨(R u82 Z997 82),Z2229,Z3952,(R u82 Z997 82)⟩,⟨(R Z1363 u155 155),(R (R Z2460 u16 16) u176 176),Z4072,(R Z1363 u155 155)⟩⟩,⟨⟨(R u65 Z233 65),(R u63 Z1568 63),(R Z3092 u188 188),(R u65 Z233 65)⟩,⟨(R u109 Z663 109),(R (R Z1984 u55 55) u167 167),Z3730,(R u109 Z663 109)⟩,⟨(R u82 Z1107 82),Z2262,(R Z4006 u115 115),(R u82 Z1107 82)⟩,⟨Z1403,(R (R Z2615 u55 55) u179 179),Z4098,Z1403⟩⟩,⟨⟨Z402,(R u98 (R u65 Z1689 65) 98),Z3187,Z402⟩,⟨(R u80 (R u79 Z811 79) 80),(R u109 Z2096 109),(R Z3906 u103 103),(R u80 (R u79 Z811 79) 80)⟩,⟨Z1190,(R (R u109 Z2327 109) u125 125),(R (R Z4028 u87 87) u115 115),Z1190⟩,⟨Z1439,(R u119 (R u117 Z2742 117) 119),Z4121,Z1439⟩⟩,⟨⟨(R u79 Z539 79),Z1763,(R u63 Z3236 63),(R u79 Z539 79)⟩,⟨(R u82 Z901 82),(R u98 Z2163 98),Z3929,(R u82 Z901 82)⟩,⟨Z1274,(R u109 Z2365 109),Z4049,Z1274⟩,⟨(R (R Z1495 u95 95) u125 125),Z2946,(R Z4155 u115 115),(R (R Z1495 u95 95) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1541,(R u63 Z3019 63),(R u65 Z126 65)⟩,⟨Z618,(R u34 Z1916 34),Z3328,Z618⟩,⟨(R u82 Z1007 82),Z2242,Z3958,(R u82 Z1007 82)⟩,⟨Z1369,(R (R Z2482 u111 111) u128 128),Z4077,Z1369⟩⟩,⟨⟨Z244,(R Z1628 u160 160),Z3113,Z244⟩,⟨Z722,Z2020,Z3823,Z722⟩,⟨(R u82 Z1115 82),Z2268,Z4014,(R u82 Z1115 82)⟩,⟨Z1421,Z2647,(R Z4105 u103 103),Z1421⟩⟩,⟨⟨(R u65 Z440 65),(R u34 (R Z1729 u2 2) 34),Z3221,(R u65 Z440 65)⟩,⟨(R u80 Z816 80),Z2106,(R Z3914 u120 120),(R u80 Z816 80)⟩,⟨Z1222,Z2342,(R Z4033 u87 87),Z1222⟩,⟨Z1446,(R u117 Z2787 117),(R Z4135 u115 115),Z1446⟩⟩,⟨⟨(R u79 Z545 79),(R u98 Z1826 98),(R u63 Z3242 63),(R u79 Z545 79)⟩,⟨(R u82 Z907 82),(R Z2193 u171 171),(R Z3936 u120 120),(R u82 Z907 82)⟩,⟨Z1285,Z2371,Z4054,Z1285⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z2960 u123 123) u125 125),(R Z4163 u120 120),(R (R Z1499 u95 95) u125 125)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
