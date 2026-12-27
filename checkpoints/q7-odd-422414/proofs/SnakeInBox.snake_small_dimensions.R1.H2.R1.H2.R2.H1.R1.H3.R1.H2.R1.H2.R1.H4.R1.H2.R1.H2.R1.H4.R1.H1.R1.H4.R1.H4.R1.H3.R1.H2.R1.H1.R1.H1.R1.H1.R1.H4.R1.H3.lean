import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2576914 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1859779) (lf 136905574121656) (lf 9518817198302440800262)) (node (lf 14429905047) (lf 62127843434513) (lf 16241278992) (lf 14429905047)) (node (lf 129205167038635) (lf 14765719760) (lf 133052584837166) (lf 129205167038635)) (node (lf 101717107957927) (lf 1925351) (lf 133055269191766) (lf 101717107957927))) (node (node (lf 11208351879) (lf 118210990497927) (lf 4722929499901061201980) (lf 11208351879)) (node (lf 1400995) (lf 1089988771729391762) (lf 16107044888) (lf 1400995)) (node (lf 1433647) (lf 531481937547378726) (lf 12482773050) (lf 1433647)) (node (lf 101717040857256) (lf 1085497268139327664) (lf 16913309820) (lf 101717040857256))) (node (node (lf 13624500363) (lf 14564270217) (lf 1007711) (lf 13624500363)) (node (lf 56628540203047) (lf 119311441649815) (lf 16107044892) (lf 56628540203047)) (node (lf 62126769446929) (lf 136905372803273) (lf 1876032) (lf 62126769446929)) (node (lf 846779546229620890) (lf 136905641320661) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403111059) (lf 15906611405) (lf 3187075) (lf 10403111059)) (node (lf 3825541159) (lf 4501428942933745877066) (lf 16107462768) (lf 3825541159)) (node (lf 6863008549520194945170) (lf 1941613) (lf 16913031292) (lf 6863008549520194945170)) (node (lf 4362592311) (lf 7986896951) (lf 4362592311) (lf 4362592311)))) (node (node (node (lf 1597575) (lf 1679561) (lf 8389615723) (lf 1597575)) (node (lf 50031738724379) (lf 16174948557) (lf 1335320) (lf 50031738724379)) (node (lf 129205167022219) (lf 133606435250403) (lf 12214337590) (lf 129205167022219)) (node (lf 828762948696850582) (lf 1892527) (lf 15435874394) (lf 828762948696850582))) (node (node (lf 13356032135) (lf 127008023044231) (lf 139104664395965) (lf 13356032135)) (node (lf 1384611) (lf 14832836821) (lf 1335324) (lf 1384611)) (node (lf 279249018239107086) (lf 128108608643271) (lf 12482986042) (lf 279249018239107086)) (node (lf 1531963) (lf 4501537042520552914994) (lf 136354877866086) (lf 1531963))) (node (node (lf 11543879818) (lf 129206509478091) (lf 778303) (lf 11543879818)) (node (lf 96218610196615) (lf 118761685827734) (lf 11677319203) (lf 96218610196615)) (node (lf 131953275027624) (lf 8855486620552901755048) (lf 16241279040) (lf 131953275027624)) (node (lf 35738222026797) (lf 139104933028053) (lf 35738222026797) (lf 35738222026797))) (node (node (lf 14161240211) (lf 44535523139655) (lf 11677319184) (lf 14161240211)) (node (lf 12416589993) (lf 1810525) (lf 100067235512366) (lf 12416589993)) (node (lf 12685058227) (lf 139104127639757) (lf 126457662455886) (lf 12685058227)) (node (lf 4228309039) (lf 2039929) (lf 4228309039) (lf 4228309039)))) (node (node (node (lf 1335443) (lf 1876173) (lf 8255332443) (lf 1335443)) (node (lf 1269911) (lf 63228026216531) (lf 524312) (lf 1269911)) (node (lf 11879686315) (lf 827491) (lf 12214550582) (lf 11879686315)) (node (lf 100617260679318) (lf 576522881959002192) (lf 16643981402) (lf 100617260679318))) (node (node (lf 9597722763) (lf 8486466157489704943750) (lf 139104597278908) (lf 9597722763)) (node (lf 1482921) (lf 9003002018649834406036) (lf 524316) (lf 1482921)) (node (lf 11745452199) (lf 15504007335) (lf 131953878499386) (lf 11745452199)) (node (lf 103916399648939) (lf 133605898215603) (lf 136355146301546) (lf 103916399648939))) (node (node (lf 11745222795) (lf 927853687049044106) (lf 8658067521) (lf 11745222795)) (node (lf 127005875364007) (lf 14564384981) (lf 1335360) (lf 127005875364007)) (node (lf 102816619602099) (lf 549498535348551754) (lf 14362894422) (lf 102816619602099)) (node (lf 35738221977629) (lf 9298262528114529304756) (lf 35738221977629) (lf 35738221977629))) (node (node (lf 14228553877) (lf 423381800648753166) (lf 1597456) (lf 14228553877)) (node (lf 8560118009301034123400) (lf 138553297895628) (lf 113261375242286) (lf 8560118009301034123400)) (node (lf 16443187381) (lf 132507057627309) (lf 136353267253326) (lf 16443187381)) (node (lf 576496490592567344) (lf 4722911483303528431672) (lf 576496490592567344) (lf 576496490592567344)))) (node (node (node (lf 9597689991) (lf 56630687948871) (lf 8255135803) (lf 9597689991)) (node (lf 10335993998) (lf 133605092909203) (lf 737304) (lf 10335993998)) (node (lf 15906250925) (lf 2007269) (lf 131953610063926) (lf 15906250925)) (node (lf 66524279136281) (lf 16175177937) (lf 15705350250) (lf 66524279136281))) (node (node (lf 11476787339) (lf 14564335817) (lf 1056887) (lf 11476787339)) (node (lf 1876149) (lf 4353854988144777674774) (lf 737308) (lf 1876149)) (node (lf 1450033) (lf 66528037642343) (lf 1597504) (lf 1450033)) (node (lf 846779546229620890) (lf 133605831098546) (lf 138554572243056) (lf 846779546229620890))) (node (node (lf 13892968591) (lf 14832738507) (lf 3162371) (lf 13892968591)) (node (lf 8486285992611741450374) (lf 136903762043081) (lf 1335386) (lf 8486285992611741450374)) (node (lf 102816619585683) (lf 15906726115) (lf 15705071722) (lf 102816619585683)) (node (lf 139100906021037) (lf 8121147479) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 14429642899) (lf 13893197967) (lf 1875984) (lf 14429642899)) (node (lf 58827026554891) (lf 14832836817) (lf 15369355310) (lf 58827026554891)) (node (lf 4353710855362368127014) (lf 1974507) (lf 15369683030) (lf 4353710855362368127014)) (node (lf 811075) (lf 136905641238713) (lf 811075) (lf 811075))))) (node (node (node (node (lf 1138823) (lf 1646787) (lf 136905573990584) (lf 1138823)) (node (lf 118209782145159) (lf 14027448525) (lf 16643981328) (lf 118209782145159)) (node (lf 129204227498123) (lf 1859683) (lf 136351119769646) (lf 129204227498123)) (node (lf 101717107957911) (lf 1925327) (lf 136353804124246) (lf 101717107957911))) (node (node (lf 13355835527) (lf 127007083520135) (lf 4722929499900524331068) (lf 13355835527)) (node (lf 1466531) (lf 14564368595) (lf 16241279000) (lf 1466531)) (node (lf 279249568330498086) (lf 531481937547149350) (lf 13087752250) (lf 279249568330498086)) (node (lf 136351858475188) (lf 1990771) (lf 128658296356966) (lf 136351858475188))) (node (node (lf 7453250302387237781643) (lf 8560262142083443769480) (lf 1007679) (lf 7453250302387237781643)) (node (lf 56628003266567) (lf 118211661586583) (lf 16241279004) (lf 56628003266567)) (node (lf 132503030849709) (lf 136905372803241) (lf 15435874368) (lf 132503030849709)) (node (lf 102816283967642) (lf 136905641320629) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12013723795) (lf 14832738445) (lf 196624) (lf 12013723795)) (node (lf 11879653543) (lf 4501428942933745877018) (lf 16241680498) (lf 11879653543)) (node (lf 8929043885775664726162) (lf 68727060930667) (lf 117661569302606) (lf 8929043885775664726162)) (node (lf 4362592303) (lf 7986798679) (lf 4362592303) (lf 4362592303)))) (node (node (node (lf 1204363) (lf 1745097) (lf 8389615707) (lf 1204363)) (node (lf 12550627475) (lf 16174948553) (lf 11677319192) (lf 12550627475)) (node (lf 6862972516324592599178) (lf 8634112179769926238370) (lf 13087719478) (lf 6862972516324592599178)) (node (lf 101167352135846) (lf 1695919) (lf 15704342618) (lf 101167352135846))) (node (node (lf 7305658333200028598407) (lf 7896134315035445444742) (lf 139104127525053) (lf 7305658333200028598407)) (node (lf 1417379) (lf 16443449557) (lf 11677319196) (lf 1417379)) (node (lf 11879702695) (lf 15638257863) (lf 15369453626) (lf 11879702695)) (node (lf 4501284810151336230954) (lf 4501537041969656250418) (lf 138553901154406) (lf 4501284810151336230954))) (node (node (lf 13691363466) (lf 113813212455051) (lf 576527830432333886) (lf 13691363466)) (node (lf 100616656707719) (lf 118211594469526) (lf 11678277678) (lf 100616656707719)) (node (lf 131953275011240) (lf 9150634525732254580904) (lf 16643981376) (lf 131953275011240)) (node (lf 35738222026781) (lf 139104933028021) (lf 35738222026781) (lf 35738222026781))) (node (node (lf 14161436819) (lf 423382350740144198) (lf 12214255632) (lf 14161436819)) (node (lf 15637815465) (lf 68725718605853) (lf 102266258800686) (lf 15637815465)) (node (lf 16443154611) (lf 139104127639725) (lf 128656685744206) (lf 16443154611)) (node (lf 292768064666533936) (lf 66528440393785) (lf 292768064666533936) (lf 292768064666533936)))) (node (node (node (lf 1597587) (lf 1876181) (lf 8255332411) (lf 1597587)) (node (lf 1269903) (lf 63228026183699) (lf 1597464) (lf 1269903)) (node (lf 12684992683) (lf 1876195) (lf 15369420854) (lf 12684992683)) (node (lf 1515577) (lf 576522881959002160) (lf 16912449626) (lf 1515577))) (node (node (lf 10403029131) (lf 14027399367) (lf 139104060407996) (lf 10403029131)) (node (lf 1876137) (lf 1761367) (lf 1597468) (lf 1876137)) (node (lf 11745452175) (lf 15503777959) (lf 133053390143546) (lf 11745452175)) (node (lf 103916399648923) (lf 134156727894226) (lf 138554169589866) (lf 103916399648923))) (node (node (lf 13892706443) (lf 1053954476615417994) (lf 8658034801) (lf 13892706443)) (node (lf 127005338427527) (lf 136903762043093) (lf 1597603) (lf 127005338427527)) (node (lf 100617462112403) (lf 549498535348551722) (lf 1597530) (lf 100617462112403)) (node (lf 35738221912093) (lf 9298276040562678857908) (lf 35738221912093) (lf 35738221912093))) (node (node (lf 1237015) (lf 114912858300615) (lf 13825064976) (lf 1237015)) (node (lf 1400875) (lf 6376087639) (lf 117659421818926) (lf 1400875)) (node (lf 12685058197) (lf 139104127393965) (lf 138552290541646) (lf 12685058197)) (node (lf 576496490592534576) (lf 4464643554372395663416) (lf 576496490592534576) (lf 576496490592534576)))) (node (node (node (lf 11208302727) (lf 118211393167559) (lf 2072701) (lf 11208302727)) (node (lf 319523) (lf 1089988771796639938) (lf 1875992) (lf 319523)) (node (lf 12684992653) (lf 1892455) (lf 133053121708086) (lf 12684992653)) (node (lf 66524816023577) (lf 16175145169) (lf 16108003440) (lf 66524816023577))) (node (node (lf 13624270987) (lf 15638077641) (lf 1056863) (lf 13624270987)) (node (lf 1026919682631073954) (lf 4353854987594686316566) (lf 1875996) (lf 1026919682631073954)) (node (lf 35737416622097) (lf 136905372803303) (lf 13825065024) (lf 35737416622097)) (node (lf 103366643826858) (lf 2007157) (lf 136355683172466) (lf 103366643826858))) (node (node (lf 927837190347636870) (lf 15906480331) (lf 3178789) (lf 927837190347636870)) (node (lf 8486322021408760414342) (lf 16711885013) (lf 15435874339) (lf 8486322021408760414342)) (node (lf 133603213631667) (lf 130307900334251) (lf 16107724912) (lf 133603213631667)) (node (lf 103916332548268) (lf 8121147447) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 118209782145171) (lf 13893165199) (lf 15435874320) (lf 118209782145171)) (node (lf 102816082665643) (lf 1810649) (lf 126455514972206) (lf 102816082665643)) (node (lf 4353710855362368126998) (lf 1974503) (lf 126458199326806) (lf 4353710855362368126998)) (node (lf 1630403) (lf 136905641107641) (lf 1630403) (lf 1630403))))) (node (node (node (node (lf 1204359) (lf 1679555) (lf 136904768684216) (lf 1204359)) (node (lf 963870385950048390) (lf 14027448521) (lf 16912449552) (lf 963870385950048390)) (node (lf 102816082649227) (lf 63229100089443) (lf 138550143057966) (lf 102816082649227)) (node (lf 101717107859607) (lf 1925295) (lf 138552827412566) (lf 101717107859607))) (node (node (lf 11208417415) (lf 127008023109831) (lf 139104664527069) (lf 11208417415)) (node (lf 1859747) (lf 14832804051) (lf 16643981336) (lf 1859747)) (node (lf 279249568330498062) (lf 531481387455791142) (lf 113262180548666) (lf 279249568330498062)) (node (lf 136351858475176) (lf 4501537042520553046098) (lf 131956831289446) (lf 136351858475176))) (node (node (lf 1155085) (lf 1663051) (lf 974943) (lf 1155085)) (node (lf 88859811120682653817520134) (lf 118761685926086) (lf 16643981340) (lf 88859811120682653817520134)) (node (lf 97318457409704) (lf 136904835670185) (lf 15704342592) (lf 97318457409704)) (node (lf 1548349) (lf 139104664576213) (lf 1548349) (lf 1548349))) (node (node (lf 14161207443) (lf 8707854109071898132620) (lf 229392) (lf 14161207443)) (node (lf 12416524455) (lf 4501428942933745811482) (lf 16644333688) (lf 12416524455)) (node (lf 8929061900174174208146) (lf 139104396091627) (lf 13825163342) (lf 8929061900174174208146)) (node (lf 4228341815) (lf 7986798647) (lf 4228341815) (lf 4228341815)))) (node (node (node (lf 1335435) (lf 1876169) (lf 8389615675) (lf 1335435)) (node (lf 12550627467) (lf 1080978823360118984) (lf 12214255640) (lf 12550627467)) (node (lf 8633859947400709554314) (lf 8929260084949279064226) (lf 113261912113206) (lf 8633859947400709554314)) (node (lf 101167352135830) (lf 1080992568866095278) (lf 16107044954) (lf 101167352135830))) (node (node (lf 11275411590) (lf 8486430125394151096454) (lf 139104597410012) (lf 11275411590)) (node (lf 1482915) (lf 14564368533) (lf 12214255644) (lf 1482915)) (node (lf 11879702671) (lf 128108608413863) (lf 126456320278586) (lf 11879702671)) (node (lf 4501284810151336230938) (lf 134706483716307) (lf 131957099724906) (lf 4501284810151336230938))) (node (node (lf 1171471) (lf 129206509461643) (lf 8658067577) (lf 1171471)) (node (lf 127005875314855) (lf 1777753) (lf 12215148598) (lf 127005875314855)) (node (lf 1466419) (lf 9150666052578913616040) (lf 16912449600) (lf 1466419)) (node (lf 68723839311931) (lf 9298276040563618513076) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 7748434236364146507923) (lf 423382350740144142) (lf 12482723856) (lf 7748434236364146507923)) (node (lf 12416524425) (lf 16980353237) (lf 11677466670) (lf 12416524425)) (node (lf 12685090997) (lf 139104396091597) (lf 131955220676686) (lf 12685090997)) (node (lf 4722659250934311747632) (lf 4722911483303528562776) (lf 4722659250934311747632) (lf 4722659250934311747632)))) (node (node (node (lf 873787397950750854) (lf 1026937276964864194) (lf 8255266907) (lf 873787397950750854)) (node (lf 1237135) (lf 133605092925651) (lf 13825064984) (lf 1237135)) (node (lf 15906218155) (lf 1908965) (lf 126456051843126) (lf 15906218155)) (node (lf 35737953558553) (lf 576522881958805552) (lf 15435874405) (lf 35737953558553))) (node (node (lf 13624254603) (lf 14564270279) (lf 1139544861982818492) (lf 13624254603)) (node (lf 1482925) (lf 4353854988144777773126) (lf 13825064988) (lf 1482925)) (node (lf 11745419407) (lf 1044962122311188646) (lf 136351925076026) (lf 11745419407)) (node (lf 103916399583387) (lf 134156727894194) (lf 133057014022256) (lf 103916399583387))) (node (node (lf 11745222791) (lf 1053955576127045770) (lf 8658034753) (lf 11745222791)) (node (lf 127005875298439) (lf 14564384969) (lf 13825761358) (lf 127005875298439)) (node (lf 133602945179827) (lf 549498535348355114) (lf 1876163) (lf 133602945179827)) (node (lf 68723839311901) (lf 8121147507) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 47832447000599) (lf 14027448519) (lf 14362001424) (lf 47832447000599)) (node (lf 58827026571307) (lf 6376087631) (lf 11677679662) (lf 58827026571307)) (node (lf 16443220149) (lf 9298240007368016167084) (lf 14362034262) (lf 16443220149)) (node (lf 576496490458316848) (lf 4722911483302723125304) (lf 576496490458316848) (lf 576496490458316848)))) (node (node (node (lf 13355786375) (lf 113812943986823) (lf 4722929499901061333084) (lf 13355786375)) (node (lf 811043) (lf 963886882651390098) (lf 15435874328) (lf 811043)) (node (lf 15906349229) (lf 65427989127207) (lf 136351656640566) (lf 15906349229)) (node (lf 136901614297269) (lf 16174948529) (lf 16242221170) (lf 136901614297269))) (node (node (lf 11476885643) (lf 14027399305) (lf 1056831) (lf 11476885643)) (node (lf 1368103) (lf 119311441748167) (lf 15435874332) (lf 1368103)) (node (lf 62126769446959) (lf 136904835915977) (lf 14362001472) (lf 62126769446959)) (node (lf 103366643826842) (lf 68727597867123) (lf 138554706460786) (lf 103366643826842))) (node (node (lf 360314359609671692) (lf 14832771277) (lf 3162407) (lf 360314359609671692)) (node (lf 8486322024707295297670) (lf 16711885001) (lf 15436374118) (lf 8486322024707295297670)) (node (lf 133602945163411) (lf 15772442795) (lf 16241942642) (lf 133602945163411)) (node (lf 138551150149804) (lf 7986896999) (lf 138551150149804) (lf 138551150149804))) (node (node (lf 12282159239) (lf 936862535504150670) (lf 15704342544) (lf 12282159239)) (node (lf 96218878664843) (lf 1810641) (lf 128654538260526) (lf 96218878664843)) (node (lf 4353710855362368028694) (lf 1974479) (lf 128657222615126) (lf 4353710855362368028694)) (node (lf 1663171) (lf 136904835801273) (lf 1663171) (lf 1663171))))) (node (node (node (node (lf 1335431) (lf 1745091) (lf 8389615731) (lf 1335431)) (node (lf 1269787) (lf 16174948559) (lf 229400) (lf 1269787)) (node (lf 129205167055019) (lf 106994141370980030466244642) (lf 102266795671606) (lf 129205167055019)) (node (lf 100617327796375) (lf 1892559) (lf 1876058) (lf 100617327796375))) (node (node (lf 13355901063) (lf 118211393151111) (lf 139104664527037) (lf 13355901063)) (node (lf 10773348927599370633250) (lf 16443416787) (lf 16912449560) (lf 10773348927599370633250)) (node (lf 279249568330465294) (lf 15638257891) (lf 117660227125306) (lf 279249568330465294)) (node (lf 136351858458792) (lf 4501537042520553046066) (lf 133056342933606) (lf 136351858458792))) (node (node (lf 112711552835723) (lf 58829979639883) (lf 974911) (lf 112711552835723)) (node (lf 100617059377319) (lf 118761685926038) (lf 16912449564) (lf 100617059377319)) (node (lf 131953275027628) (lf 9150666052579048063176) (lf 16107044928) (lf 131953275027628)) (node (lf 35738222026805) (lf 139104664576181) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 12013756563) (lf 1695823) (lf 1335312) (lf 12013756563)) (node (lf 15637749927) (lf 4501428942383386017818) (lf 16912769148) (lf 15637749927)) (node (lf 12416622771) (lf 132507057873101) (lf 15369617486) (lf 12416622771)) (node (lf 4228341807) (lf 7986667575) (lf 4228341807) (lf 4228341807)))) (node (node (node (lf 1597579) (lf 1745101) (lf 8255332459) (lf 1597579)) (node (lf 102264984453258) (lf 1728595) (lf 12482723864) (lf 102264984453258)) (node (lf 8633913991695749628042) (lf 8929278099347788546210) (lf 117659958689846) (lf 8633913991695749628042)) (node (lf 101167352037526) (lf 1974385) (lf 16241279066) (lf 101167352037526))) (node (node (lf 13423149193) (lf 8486466154191170060422) (lf 139104597409980) (lf 13423149193)) (node (lf 1417385) (lf 16443482325) (lf 12482723868) (lf 1417385)) (node (lf 96218744414351) (lf 15504007367) (lf 128655343566906) (lf 96218744414351)) (node (lf 4501284810151336165402) (lf 134706483585203) (lf 133056611369066) (lf 4501284810151336165402))) (node (node (lf 43433863553039) (lf 1053955576194228418) (lf 8658067569) (lf 43433863553039)) (node (lf 100617059360903) (lf 66526426882073) (lf 12483584058) (lf 100617059360903)) (node (lf 63225878470707) (lf 1925227) (lf 13826023502) (lf 63225878470707)) (node (lf 68723570860061) (lf 9150688575524852891828) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12080816274) (lf 423382350740111374) (lf 524304) (lf 12080816274)) (node (lf 15637881001) (lf 16980353229) (lf 13087653934) (lf 15637881001)) (node (lf 12416622741) (lf 139104396091565) (lf 133054732320846) (lf 12416622741)) (node (lf 576496490592567352) (lf 4722911483303528562744) (lf 576496490592567352) (lf 576496490592567352)))) (node (node (node (lf 2617368583) (lf 1630279) (lf 8255266875) (lf 2617368583)) (node (lf 10403111055) (lf 118211795902611) (lf 14362001432) (lf 10403111055)) (node (lf 12685025453) (lf 1941733) (lf 128655075131446) (lf 12685025453)) (node (lf 66524816023607) (lf 576522881690370096) (lf 15436914790) (lf 66524816023607))) (node (node (lf 10403045515) (lf 15638012103) (lf 1056891) (lf 10403045515)) (node (lf 1876141) (lf 4353854988144777773078) (lf 14362001436) (lf 1876141)) (node (lf 792729753094504590) (lf 1908841) (lf 138550948364346) (lf 792729753094504590)) (node (lf 102816351084699) (lf 134156727763122) (lf 136355548954736) (lf 102816351084699))) (node (node (lf 13892706439) (lf 14027432139) (lf 8657969217) (lf 13892706439)) (node (lf 6715398561535624495238) (lf 16711885015) (lf 14362632278) (lf 6715398561535624495238)) (node (lf 133603213615283) (lf 549497984988561450) (lf 15436636262) (lf 133603213615283)) (node (lf 139100906021045) (lf 8121147495) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 12282159251) (lf 13893198023) (lf 737296) (lf 12282159251)) (node (lf 58827831894059) (lf 6376054863) (lf 11677769774) (lf 58827831894059)) (node (lf 1499191) (lf 8855504637150434525356) (lf 14362124374) (lf 1499191)) (node (lf 680003) (lf 136905641238745) (lf 680003) (lf 680003)))) (node (node (node (lf 10134610055) (lf 127008023060679) (lf 4722929499901061333052) (lf 10134610055)) (node (lf 1368227) (lf 1089987672217763986) (lf 15704342552) (lf 1368227)) (node (lf 8707709976289488486540) (lf 531481937547378758) (lf 138550679928886) (lf 8707709976289488486540)) (node (lf 136901614297257) (lf 132507057856721) (lf 16644874360) (lf 136901614297257))) (node (node (lf 13624369291) (lf 15638143177) (lf 1007735) (lf 13624369291)) (node (lf 56628003282983) (lf 119311441748119) (lf 15704342556) (lf 56628003282983)) (node (lf 62125695688721) (lf 136904835915945) (lf 737344) (lf 62125695688721)) (node (lf 103366643761306) (lf 139104933028083) (lf 138555109113976) (lf 103366643761306))) (node (node (lf 12013707411) (lf 15906513101) (lf 3162467) (lf 12013707411)) (node (lf 3288670247) (lf 1117012018962530504) (lf 15704809578) (lf 3288670247)) (node (lf 133603213598867) (lf 1062978719843958954) (lf 16644595832) (lf 133603213598867)) (node (lf 4362592315) (lf 7986896983) (lf 4362592315) (lf 4362592315))) (node (node (lf 14429642887) (lf 1712209) (lf 16107044880) (lf 14429642887)) (node (lf 102815948431499) (lf 1777873) (lf 131953073193006) (lf 102815948431499)) (node (lf 4353710854812276670486) (lf 1974447) (lf 131955757547606) (lf 4353710854812276670486)) (node (lf 1728707) (lf 136905574121688) (lf 1728707) (lf 1728707))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4fe09f814109d9 0x4fc234813d08dd 0x170e0a084828b83 0xe5a2e2c3d7063d) (w 0x4ec0f945c78b82 0x172e0e581f08b93 0xfb22e6c14103e5 0x13a22e7c33907ae)) (q (w 0x7ca2e8c1e303c2 0x106422545d38336 0x175e072818c8bab 0x17660f0819702f1) (w 0x6322edc0bd0641 0x9fc1cb45dd8326 0x17860ad81ba8bbf 0x13022f1c13d03e5))) (q (q (w 0x79c27645e58396 0x105420b85288bcf 0x77c0f085068bd3 0xf5c1ec857a8bd7) (w 0x16a41f185828bdb 0xf6427945ed8bda 0xf9c28e45ef8a06 0xf6c28745f187b2)) (q (w 0x14522f8c5f10b06 0x16a22f9c3d707b6 0x17ce2f9851d07ca 0x17d62d280cd0a31) (w 0x4922e3c3390b8d 0x77c27545f781ee 0x57c00a45f983c6 0x20404c45fb8146)))) (q (q (q (w 0x17fe0e681ec8bfb 0xb22300c17107a5 0xc8a301c2330472 0xfd2302c3d70672) (w 0xf5c22686078672 0x182e19982c88c13 0x10ba306c16702c1 0x52307c113022a)) (q (w 0x52308c55109ae 0x13a428584cd00a2 0x18560ef81f08c27 0x185e294840b0a6d) (w 0x13662a984d90029 0x18662c982f30b09 0x186e27385610029 0x187629c84d10029))) (q (q (w 0x133e29184cf0029 0x187e17782ed0429 0x188617a82f70ae9 0xc5c18c81db085d) (w 0x13b2311c0b70172 0x852312c53b0716 0x150429d86278506 0x143c17985108c53)) (q (w 0x15e417985868c57 0xc5c18c842c8c5b 0x16141ec85be8c5f 0x15c41ed850c8c63) (w 0x14f41f385088c67 0x142c26680148c6b 0x143c0cb8582899b 0xf9c28f46378a7a))))) (q (q (q (q (w 0x18ee07380ba8c73 0x135e2bc84d70175 0x18f618b8319085d 0x139e2d084e70175) (w 0x18fe29383d90a69 0x18ea320c3bf0805 0x100c20283190786 0xc641da463b813e)) (q (w 0x6ea322c3130c87 0x70a323c1bd007a 0x14c30e46498072 0x14c02884f08c97) (w 0x27c05181908c9b 0x23404584d88c9f 0x194e02880988ca3 0x192c29d4655811a))) (q (q (w 0x7ec0ff82ca8c97 0x19660f484ec8caf 0x196e046808b0029 0x152a32ec0590131) (w 0x152232fc50907b6 0xed2330c53d07be 0x11342a54663877e 0xa24180466588a2)) (q (w 0xf241a0861f042a 0xb8a333c403080a 0x11542c146698522 0x19b61df83fe8cd7) (w 0x19be22984570a95 0x162a117c1fb045d 0x19c62f4852f0832 0x19ce2d382910b11)))) (q (q (q (w 0x19d60e681cb098d 0x19de29681cb0979 0x19e626181cb0a65 0x19ee29f82910a91) (w 0x19f625581d50a09 0x19fe26584ef0029 0x193e32b864f0029 0x13562a784d50029)) (q (w 0x1a0618983190765 0x1602341c09f01b1 0x1002342c3e307ba 0x632343c3150632) (w 0xef41f8468982b2 0x1a3603a817c8d17 0x6ba347c1d503dd 0x68a348c1cf01ee))) (q (q (w 0x17220d1c1a50162 0xe420d2c4490876 0x11da349c3630672 0xd8c20e4695834a) (w 0x1a660a683a68d2f 0x1a6e03f80790029 0x6ba349c43b0d25 0x5b40de469d839e)) (q (w 0x44c086469f82ce 0x1162350c1bd0386 0x29c000845b08c2 0x116605e83248003) (w 0x108a351c13b024d 0x6640be46a586c6 0x1aa60ca817c8d4f 0x1292355c1c503dd)))))) (q (q (q (q (q (w 0xd5a356c195032e 0x3dc28146af860a 0x3040be46b18a6a 0x1ad606081288d67) (w 0x108235bc2e90839 0xc4c18646b9839e 0x65c0f9430d814a 0x1af60e581ee8d77)) (q (w 0x5e235fc4490876 0x71421846c1829e 0xd9421646c38776 0x14e40cb855e8d8b) (w 0x1b261b083948d8f 0x49a365c2ab079d 0x1cc0be46cd8182 0x10cc0ba842c8d9f))) (q (q (w 0x5e60a681788da3 0x10ca369c1c503e1 0xeec1f846d5855e 0x1b661de85728daf) (w 0x19fa36dc2870601 0x1a8236ec05700b2 0x1732350c1c30142 0x11fa36fc4490876)) (q (w 0x4f4370c4ff0276 0x170437046e38242 0x111421d86068dc3 0x14f4179853e8dcb) (w 0x170407b81228dcf 0x1bae0cc854a8dd3 0x1bb61c5838701b9 0x1bbe02b80250131)))) (q (q (q (w 0x1b40b782ad00e1 0x86c168821482df 0xb2a378c2cb058e 0xfc00a806904ee) (w 0x134429c82790132 0x14fa379c6e70102 0x1bde29d86f585ea 0x86c16446f38de6)) (q (w 0x9cc16446f985aa 0x85415182a50602 0x69a139c6f90de2 0x56c0c683b502e2) (w 0xa7c18586ef011e 0x1400184d10492 0x85416b80cb01aa 0xb2416582a305aa))) (q (q (w 0x1bcc01286e70052 0x1bd429d85410a72 0x9f430186288de7 0x84379853904ce) (w 0xa416482cb0546 0x1bce37b80250dce 0x26237dc3630729 0x1bd429d82cb04f6)) (q (w 0x1a0a37ec6e70102 0x1ba42a245d78bae 0xe0c31286e98a8e 0x196c290837d0716) (w 0x134429c84490dfa 0x1bd429d86f3017a 0xdf41c186e88dfb 0x14ec05e844909da))))) (q (q (q (q (w 0x14e4268865b0a42 0x14ec1c586f50de6 0xe1c06c46e98dea 0x164035818d01ca) (w 0x1bf437480990c96 0x1bcc37384d10102 0x18a2374c6f50a76 0x18a629d8539050a)) (q (w 0xfba379c1cf0961 0xa416546fd8672 0xaa410a46ff804a 0x1c0e1c580dc8e03) (w 0x1c16010802904f9 0x192e29d80570c95 0x94383c0290591 0x14fc17a853b0dda))) (q (q (w 0x1ba437384d105a2 0xe1c38287028e13 0x1ba4268853b0c52 0x152a381c6f50e12) (w 0x1c261dd83bd07fe 0x151c20286050a95 0x8d411b837f01ca 0x150c11680dd01b6)) (q (w 0x134429c833304ee 0x85c38186e9017a 0x2d40a540dd8052 0x1bd4376853a8297) (w 0x1b9213bc6e909a2 0x1816248854b0332 0x150c2a382cd05ae 0x1b9c1c3837d0592)))) (q (q (q (w 0x9406e86e90a12 0x1a7206ec6f704ee 0x1bda13bc4490882 0xb5410a42498492) (w 0x14e4128469d85a2 0x9cc29e46e9807e 0x924374853f05e6 0x76a124c5410a72)) (q (w 0x63c2844273822e 0x952374c1930332 0xb2a376c03f0a72 0x1b942a34703844e) (w 0xe1c1be85430e17 0xb5c248854b0dd2 0x95c29e8301059a 0x14fc12982f304b2))) (q (q (w 0x37429c82490dda 0x11143534249807e 0xb7410a46a78892 0x92612480988ddb) (w 0x922386c3bd0749 0x2bc0d3424984f2 0x1c3e345854c84f3 0xb22124c2490ded)) (q (w 0x1bde13e82830d3a 0xb3416b86050a11 0xdf418081910a8e 0xa5c31483870a86) (w 0x1bdc32580dd00d6 0x150412482f30a7a 0x14fc17a853b0a72 0x14fc179853d0596))))))) (q (q (q (q (q (q (w 0xa5e15282148493 0x152c2a686e90c11 0x1a7416b82ef0922 0xdf41648547059a) (w 0x14e429d83870a86 0x1bd412480dd0a82 0x5c41e842498dce 0x9da302c3ff080a)) (q (w 0xdf4385427781ee 0xb5c248854b0dd2 0x150c06e8301059a 0x14f417a853b070e) (w 0x14ea06ec53f05e6 0x92429f82f504f6 0x148413b84b08def 0xe0c043865b0a8a))) (q (q (w 0x187c2a686f70132 0x1be411384ed01ba 0xbcc29d853d0716 0x150429c853f05ea) (w 0x51a06ec24909a2 0x14ea0a3c149015e 0x37612480dd04ea 0x3720a4c04f0249)) (q (w 0x30419040dd8dea 0x9de0a783a88493 0xffa37ac0e90341 0xe4c20e83370776) (w 0xe4a37bc4410876 0x1bdc2a583938672 0x151c2a285c106c6 0x15341c5837d0706)))) (q (q (q (w 0x89410d85430c3e 0xc0417485410876 0x14fc17a853b0a72 0x1a9e06086a68def) (w 0xd14385c1670341 0xefc1ff8403076a 0xc2c2a186a70a96 0xe1c14f82f1042a)) (q (w 0xa9412c824d0c4a 0xc0437b82c504fa 0x1a6c29d80730a82 0xbd432584d10a72) (w 0x1244040850900f2 0x9f237bc0dd0a7e 0x1bdc160869d0496 0x14e434d853b0a82))) (q (q (w 0x1e417a864b09a2 0xd22268c0dd0a7e 0x1bde1ff840301de 0xe1c2a186a70a96) (w 0x150416282a70c4a 0x1244040850900e6 0x18a4168828501ba 0xbd429d84d1050e)) (q (w 0x14ec26882750a7e 0xd4206ec53f05ea 0x37437344d18606 0x189e142862681bb) (w 0x142c24986a70abd 0x155c039808105ae 0x7ec1c38657058a 0xbcc2a8838b0cfe))))) (q (q (q (q (w 0x2400780130aa6 0x136417986108d4f 0x1c462eb81908dcf 0x122624984890029) (w 0xb12353c1ff0d4d 0xbd42c3471384ea 0x1b5c1db47158ace 0xe241c2830a8daf)) (q (w 0x10a40ba83d28e2f 0x15c417a85908e33 0x2a605480148e37 0x1c7626c82f509a9) (w 0x181238fc28b0429 0x1432390c3ff0632 0x1262391c51105ea 0xed2392c49505ea))) (q (q (w 0x56c0c847278606 0x159417985628e53 0xce41cb46218c42 0x1cb60ad81c28e57) (w 0x10b2397c3bb0841 0xa241cc82150556 0x13c417b84f28e63 0x1cd61df842c8e67)) (q (w 0x1cde29382f30a51 0x1ce6224843b03e5 0xdf4239813b09e1 0xbcc2c4473b8dc2) (w 0xbcc27a473d8af6 0xbcc24c473f89e6 0xbac2114741892e 0x110421d83630e87)))) (q (q (q (w 0x1d1e1a283fe8e8b 0x1d262bf82f30b19 0x1d2e214817503b9 0x8aa185c3130615) (w 0xabc1d9422b846a 0x1d3e0e586148e9b 0x13bc32d84eb0956 0x10dc0f7465b8996)) (q (w 0xb641ff47518886 0x3bc2014753868a 0x20c00a475587fe 0x56c1dc475780f6) (w 0x1d6e1ea844a8eb3 0x1a3a3aec2d7058d 0xebc1e7468f88a2 0x11540f7475f82d6))) (q (q (w 0x1d8e22b844a8ec3 0x1d96204836306a1 0x1c7a376c2db0dd9 0x91c1ab471f8512) (w 0x5ac0ba81ba8ecf 0x1dae1eb844a8ed3 0x13d23b6c15b0769 0x1d415c476f8816)) (q (w 0x1dce03982b88ee3 0x14123bac27f04d5 0x114c22684ff06ca 0x1de6084872c8eef) (w 0xae23bdc0e30d05 0x173c27f477d8432 0x1e0619c85c48eff 0x2623c1c4fb09fe)))))) (q (q (q (q (q (w 0x102c225478580a6 0x1e261cf83fe8f0f 0xeca3c5c19907e9 0xbd4225478d86b2) (w 0x1e4614683008f1f 0xbac255479386f2 0xaac15787928f2b 0x1e5e1c1878d041e)) (q (w 0x13ea3ccc303063d 0x864135477f8efe 0x1e7613f83908f37 0x1e7e1628027058d) (w 0x13c23d0c3590771 0x1e963c187a38432 0x122a3d3c5c70a05 0x8b416247a9859e))) (q (q (w 0xf8c22547ab8f3e 0x1ebe16b86f68f5b 0x13a23d8c2d70601 0x17e427647718ee2) (w 0x56c3dac44b0f67 0x86424587710f6f 0xc0427982cd07c6 0x13e40b583d30f62)) (q (w 0xbd4282840b089e 0x13c427d84ff0f1a 0xd9c130825f0706 0x13e4277821506d2) (w 0x9434147718f2e 0x1e5e0c5818d0f1b 0x1e323b8c7710f41 0x1e360c5818d0162)))) (q (q (q (w 0x1dc61c0877109e9 0xad23d0c2a70ded 0x97c18047b98432 0xb5c10a87bb84c2) (w 0xb3415a47bd852a 0xa3c130825f0602 0x1efe1c1873309e6 0x1e8610a86ed0f41)) (q (w 0xf8c1c187a30f7d 0x1dc43de87a109e6 0x1e8e27d84f909de 0xa9c15287890601) (w 0x1e8c1b382150dda 0xd9e3b884ef09f2 0x140c2e7c3bb0b9d 0x1e2e3c584e88f47))) (q (q (w 0xbd43d183b50f6e 0xf5c3b784f50916 0xb3428285030672 0xe0c18084f10f47) (w 0xda4281877706b2 0xe423dbc25f04c2 0x1edc27f47bf8502 0xad23dbc4fb06ce)) (q (w 0x13c42458219059e 0xc023e0c3d70706 0x13bc10a82a3054a 0x1e743b887b709f2) (w 0x1ddc1b084ff0672 0xde427d83670a06 0x1dc6032818c86cf 0x1dde1e181550769))))) (q (q (q (q (w 0xffa1b3c38106cd 0xa9c1ff47b78676 0x1f1604382e28f87 0x1eaa3e3c3e50895) (w 0x13bc16b87c98706 0x1f361fd818c8f97 0x2ec0cf863b0315 0x141430f87348c77)) (q (w 0x1f3e27784f9089e 0x13ea3e8c67d09d9 0x13b23e9c40b0f5a 0x13cc3e987d58ba2) (w 0x1f3c3e583830e66 0x1f4e27a836709fe 0x1f5e28282ef0e69 0x13e427782150fa6))) (q (q (w 0x39c1a447d386ce 0x112a3edc4050fb3 0xf8c1b384ff0f9e 0x1cba3eec40b09f6) (w 0x1ecc0ad83b70fa2 0x106c1b384ff0f9e 0x1ccc3e987dd0f2a 0x102c3e584f30706)) (q (w 0x13bc10a87d709ea 0xf4a3e5c36709f2 0x1f4e1d983b902d6 0x1f4c18187830a05) (w 0x1e2a3c1c4f90836 0x1e0c10b82cb0102 0x140c19c83d708a6 0xb3424584fb09fe)))) (q (q (q (w 0x1f2c27783830f56 0x171610c85c48f07 0x140c19c838309e2 0x1f4c18184fb09fe) (w 0x13cc27c87cb0836 0xb341f647838f06 0x10b41dd83830f56 0x13e427783670c3e)) (q (w 0x140c19c83d708a6 0x141427d84ff0f96 0x114c1f6478b8f06 0x140c3ebc33907ae) (w 0xeec27985030f52 0x14143c5861f085a 0x13bc27d83670f06 0x1e0e27f87cb09f2))) (q (q (w 0x1eaa3c5c7ad09e5 0xde43c147cb85ae 0x1bb41bc86f68f07 0xf0410784ef09f2) (w 0x86418f47dd8f06 0x106404482e48fbf 0x1f2627787c88fc3 0x122c19c82cf07d9)) (q (w 0x1f8e1eb837909fe 0xc043f2c20f0519 0x1f243f184f28fcf 0xeec27d87dd0a06) (w 0x1e0a3e4c7830556 0xde43d247e385a2 0xecc18184fb0706 0x1f7428187e309e6)))))))) (q (q (q (q (q (q (q (w 0xce42e247a58f92 0x13c43d584ff09e6 0x13ec277838306f2 0xecc18187dd0a06) (w 0x1eaa2e2c7a50f92 0x56c2e847a585a2 0x2042e847c98bf2 0x1fa6176842c8fc7)) (q (w 0x113428287eb878a 0x1f7428185c50fdb 0x10b22e2c3670f06 0x89416247838c3e) (w 0x17161c085c48fbb 0x13c427a82f50f89 0x70c25582eb0fdf 0x113c3da84f50816))) (q (q (w 0xbd427d83d709fe 0xa3c27a840b09e2 0xeb43c185050706 0xde427c84ef06ce) (w 0x1ed62e283b106ba 0x13cc39983e30f71 0x140c37b87af059a 0xa3c27c83ad0f6a)) (q (w 0xe0c27884fb0b8a 0xb343bf473386f2 0x1e843e085028f6b 0xa3c27784f9041e) (w 0x13c417a83790b8a 0x6f23e0c4fb0706 0x1d2e3d981010e96 0x6340c880e501b1)))) (q (q (q (w 0x1fc602d809881b3 0x14005806500d2 0x171427787c1053a 0x1f061c184f309ea) (w 0x13ec27f841b0f45 0x1d860cd87608f47 0x1e8c28285cf0f05 0x1ec41808503059a)) (q (w 0xd9c1af825904ae 0x1ccc1bc84ff09f6 0xa5410a838309e2 0x13e427785c50f82) (w 0x1e8e3e484ec8b9f 0x141420587f38896 0x1ebc28183d705de 0xa5410a84fb075e))) (q (q (w 0x1fd627a84f909de 0xba414787ef0e95 0xed417785050816 0x13d417a85cf0fea) (w 0x1ccc1bc838309e2 0x17143e08295042a 0x3623a5c4f909de 0x36616481910052)) (q (w 0x112c1f284e90102 0x102c27d84cb0e96 0xa5410a82ef0a0a 0x1f043fa84f909de) (w 0xe0c27884f505ea 0x140a3a5c5c506f2 0xb3416b87ef8efe 0xed41dd874b0fef))))) (q (q (q (q (w 0xbd439983790fea 0x1f041c184f109ea 0xbd43f9474b8b8a 0x140c20587f387ae) (w 0xebc3c187af0a0a 0x13e427784f509f6 0x174401481908feb 0x5434d84ed0592)) (q (w 0x13bc26587b30212 0x1fe610b826e8d37 0x3643ab81030c75 0xf9428184e90786) (w 0x13bc27c84cb07ae 0x6540f940d989f6 0x141439a87a68207 0x1a6c06c844b0816))) (q (q (w 0x13fc27d830104fe 0x13c427a82f506f2 0x32c0c840d98706 0xeec3fb80d88997) (w 0x173c3a587f5076a 0x17141b387c10532 0x1ccc1c184f106f2 0x1f3c229850281b3)) (q (w 0xd9c1bc84ff01b2 0xd9e13f85c681b3 0xc2a186c2010619 0x28c0b2430b814a) (w 0x35e04f80d682cb 0xf3a14ec1ff0539 0xc641e843cf8632 0xc3e052830e87a3)))) (q (q (q (w 0x58a118c1fb0461 0x7fc14f41638146 0x42e050810a853f 0x942086c0a10219) (w 0x7fc14d425183fa 0xa860ff82a08537 0x8b206dc09f01b5 0xc641e6422d83f6)) (q (w 0x5860518160879b 0xf4a2e2c3190c01 0x28408743d38632 0x94e0fe8252821f) (w 0x93a1bbc31706ed 0x7f412a424f83fa 0xd1e18a834684ab 0xd321a4c3150691))) (q (q (w 0xc5c1ba434d862a 0xd2e18a834a86eb 0x1b722e7c0a30c19 0xc64365460180a6) (w 0x18ee05287168c1b 0x1d7a115c1fb0455 0xabc38c469b8632 0x31604d80c48d97)) (q (w 0x17fa04ec09d060d 0x66c374430783be 0x1a4620686908bff 0x1cc236ec6570de1) (w 0x102c17046e985f2 0x199e34386668de3 0x29a38bc3e70895 0x118422f40a788b6)))))) (q (q (q (q (q (w 0x1176230845c88b7 0x5204fc09f0029 0x29400a40ad815a 0x2860508014814b) (w 0x52051c0a30029 0x137400a40ab8156 0x1186271801488bf 0x5226ec4e10029)) (q (w 0x139400a44a98952 0x137e26f801489c3 0x2ea00ac4670029 0x3405d4007800e) (w 0x4600880ba801b 0x27205dc4d30175 0xc2a04ec31103f2 0xc4c18741f98402))) (q (q (w 0xc46189863a861f 0x1b2a233c2a70d35 0x80405244d38632 0x2ee2aa80ba814b) (w 0x118222fc55708bd 0x156c26e44618aba 0x12a625984a889bb 0x137a270c55f09c1)) (q (w 0x11c400a44df8ab2 0xc1e2288306802b 0x1a42238c3db0bb1 0x114c2e344e383ce) (w 0x155614586e889cb 0x140a2e3c2590601 0xe0406c45d98ed6 0x11343d4877e81b3)))) (q (q (q (w 0x1a46123879a8c77 0x18ec1be869b89e2 0x13f427a84f30e7e 0x1eaa31dc4fb04fe) (w 0x140c31d82c504ea 0xf0415783010a0a 0xecc1dd82ab078a 0x18ee06c84ef0616)) (q (w 0xd841b187830a09 0x13e427783390722 0x1e8428180d909fa 0x1a44278837d09fe) (w 0x13cc15380d909fa 0x13bc27c8215052a 0xe6427f46cb89f6 0xffa374c7ed08a6))) (q (q (w 0x140c3d087198736 0xc0413f86cb0dd2 0xa5415182a70e7e 0x13e410a863b054a) (w 0x1a6a31dc4f509de 0xeca34dc27f050e 0x1b2e06c84ef0616 0xed2374c06b0769)) (q (w 0x1cc6277830b0f46 0x1cc2399c0210321 0x1c051473181b2 0x1ba414e474b801a) (w 0x105422546e98766 0xf5c06c84fd0eaf 0x1cec32d80988ebf 0xb0c11384f10c02))))) (q (q (q (q (w 0xc04276825904fa 0xbd427882830c02 0x141232dc06b0ebe 0x1e0c0cd84ff0c12) (w 0x9f412d84ed06fa 0x1d5c17a84f10c02 0xb3415e82ff0916 0xed4035829d0cb6)) (q (w 0x13f4277830b09f2 0x13d431d820f01b2 0x1b2c27d83d70e62 0x91c17046098a06) (w 0x10541be84f10cb7 0x1d7e144830105d2 0xbd43b5c37d09e1 0x1bdc147875f0eff))) (q (q (w 0x36427e863b09f2 0x13cc39f87ac8ebf 0x1b2c3af879b85ae 0x13d420a84fb0c12) (w 0x182639880d909fa 0x141427f836d0f05 0x13e4277844d08a6 0x1cc622884ec8d97)) (q (w 0x1ef43c1875f8a0a 0x13e4277806b053a 0xed43658503041e 0x364277830b0766) (w 0x13c2304c63b0c12 0xbbc18082830fe6 0x83c27c83b90fa6 0x1ae425546cb8a06)))) (q (q (q (w 0x141427e841505d2 0x13bc18586ca8d73 0x13f420a863b09f6 0xa0c1c646cb81b2) (w 0x1e3c27847a18512 0x1e8c3da837d0f1f 0x1054277830b0772 0xf5c1dd80d909fa)) (q (w 0x182436584fb0a06 0x75427646cb89ea 0x105417484ab0842 0x14141dd84fd09ea) (w 0x36430486cb077e 0xbd434884f28f4f 0x9fc14184f10f56 0x13d427d87a70602))) (q (q (w 0x36431d84ef09fa 0xc2c1dc87a30f36 0x13d420a84fb09de 0x1b2e36580d909fa) (w 0x6340c5807d0ef5 0x1e9e01e810c8ef7 0xf4c0de81bb016a 0x1c423d6c61f09a6)) (q (w 0x7723dec00500ca 0x1cb40de87c18226 0x1eb41e182e3010e 0x1f5418082e90c3e) (w 0x105427c84ef0f66 0xebc14784fd09ea 0x1b2c10787a10892 0x1f3e06c863b0c12))))))) (q (q (q (q (q (q (w 0x6440b880e5034d 0x1f5416f82bf031a 0x2c03486a08fdb 0xb5c14e87b30fe7) (w 0x83c06c87cf0fda 0x182436583af0c76 0x13bc27c87ac8f9f 0x1eb435c84ea8f5b)) (q (w 0x83c27c84ef0c3e 0xebc1dd80d909ea 0xc04141878e8d73 0x13ec28183d70d72) (w 0x36427e84f5082a 0x18ec3e786090d96 0x1b2e3e884208d73 0x141427e84f5082a))) (q (q (w 0x73430a478f85d2 0x1e3c3d083008f5b 0x36431d86b9077e 0x1d5a31dc6090776) (w 0x140c1eb87b50efe 0x36427e84f509f6 0x18ec3e786090776 0x13ec3e7863b0f36)) (q (w 0x36427e84f5082a 0x140c22a84ec8c77 0x1ae41df875e8d73 0x1dfe12382e68ebf) (w 0x1826304875f0c75 0xee231dc2a50e99 0xa723a6c3b5054e 0x91c3b2475f8fe6)))) (q (q (q (w 0xe1c1bd84f109fe 0xc0c28284f509fa 0x1e6e3ee84f08f1f 0x1e3e176878f0c75) (w 0x1d943d0c37b09fd 0xd441b087e90a0a 0x1d9612384150606 0x1ed6304837b0fcd)) (q (w 0x85c13547cf84ce 0x1d9415587ce8fcf 0x8543c784fd09ea 0x36430484ef09f2) (w 0x1f3e1c384f08ecb 0xe523b2c6090eca 0xaac3da413f827e 0x18243b283b30f1e))) (q (q (w 0x36427784f9042a 0x4fe1b1813e8f6b 0x1ed436d84ff08d2 0xf14180850504fe) (w 0x13f43b283b30556 0x13bc27c82150f1e 0xa323b2c0d90c12 0xc0430487b586f6)) (q (w 0x8543c787650546 0x36430484ef09f2 0x1e3e08e83768ecb 0x1fd63f487ed8862) (w 0x1d9630483870ec9 0x1fde27882f509e9 0x112a3a1c1cf0e85 0xf043db47fb8bde))))) (q (q (q (q (w 0x1f403b80a48ffb 0x106c3e884228fff 0xd8c20a82e90847 0xd8c3ca84228fa3) (w 0x182420a837b09fe 0xa72211c0d909fa 0xe4086480180ca 0x20160ea81f09007)) (q (w 0x19fa403c3db0895 0x20260068011000e 0x1342405c28f076d 0x66c1f8480d86c2) (w 0x1e0c16783bb09da 0x13bc180825f0916 0x111c3b282ef09f2 0x13cc107850305be))) (q (q (w 0x1d7c1db42df8eca 0xb7c1df87b30f46 0xb7e3b2820f01b2 0x36427e84150ff5) (w 0x1d7e211850505be 0x13fc27685c103e1 0x1cd4218836d038a 0xbbc16f875f077e)) (q (w 0xb7e3b284230a0a 0x6f40dd83730f4d 0x69a3afc2ef0866 0x204394818d019a) (w 0x1ecc3d1875f03ae 0x1e8e30480d90faa 0x1d7a3eac005011d 0x1af4275475f82b6)))) (q (q (q (w 0x1aac40384e90ebe 0x13b40cd84150956 0x122c28184fd0f46 0xb7c21185050eca) (w 0x97c3d840d981b2 0xbbc16f80d90e6a 0x3663b284230a0a 0x63216fc14d0e4d)) (q (w 0x1772211c15d00ee 0x105c22545dd829a 0x36606c84f48d7b 0x1c9e27a82f50f9d) (w 0x3623afc2290595 0x1ff206cc6090e4e 0x115c276472785b6 0x18243d080d90ecb))) (q (q (w 0x182618283a481b3 0x13d420882e90d95 0x141406c8501077a 0x13bc27c821505da) (w 0xde434d84fc8d97 0x13ec27787ab09e6 0x1a6e14384f105ea 0x13f2365c6cb0a05)) (q (w 0xe0427e47a18d2e 0x1cfc17a879a8f47 0xaa437b479b89ea 0x13bc27c8215055e) (w 0x91c37847cf8d96 0xe1c27e84f1100f 0xb12407c2910702 0x1412408c4f30656)))))) (q (q (q (q (q (w 0x1f3c1ff8811101e 0xa9417682a905d2 0x13e410a84f5055e 0x1b2c06c850109de) (w 0x1cfc3cd87ae8f9f 0xabc15282a90f9e 0x1b2c27784f9042a 0x1f3e18287de8f37)) (q (w 0xde41be84fd09e2 0xdf43e5480f87ba 0xffc19b880f09e6 0x13ec15280d90a02) (w 0xabc154879b0f6e 0x1b2c27784f9042a 0x1e6e04482e28d97 0x1082407c14d0751))) (q (q (w 0x1044175881183aa 0x1dc33f4813877a 0x139427d481580fa 0x9fc27f828d070e) (w 0x205e04082c889cb 0x140c36584e50601 0x1a2e1ea868a89cb 0x7d240cc4110eb5)) (q (w 0x1a2c2828431038a 0x13fc276819b0b82 0x20760cd86069037 0xb34155881b0915) (w 0x13bc27c821509ca 0x36428085030d96 0x206e1dd83a489cb 0x1b0e0f786c307e1)))) (q (q (q (w 0xad410c837b09f5 0x13c41ea82910f52 0x1c3428247a98db6 0xc1414782a7085a) (w 0xe6427e84fb0f56 0xf54277837906f6 0x1b6c06c85010822 0x8543d484f30602)) (q (w 0x140436584ef09f2 0xa443dc470d81b2 0xdec27d876b0f53 0xb3406c850107aa) (w 0x85438682d109e6 0x140c27284ef09f2 0x1c361c084fa89cb 0x7ca1a8c30506a1))) (q (q (w 0x139427a476b8326 0x13fc1b3830089cb 0xd9e17a84f10db6 0x13c41b3838709f5) (w 0x1b7a1b3c4f505ea 0xb4439f47b98336 0x13e410a84e506ce 0xd9e28186cb09de)) (q (w 0x1e4a272c24704d5 0x85416d86cb0706 0x1e4e1b384ef09f2 0xe6c1ff82a70d35) (w 0xb6c180828d06f6 0x1a6e27784f9042a 0xc0427f827f027d 0xb6c365869b0db6))))) (q (q (q (q (w 0xd9c27784f9042a 0x1e4c27e84f508d2 0xddc36d869a827f 0xf242168431023a) (w 0x13d43c9813f0a0a 0x13e410a82db0d96 0x1f0a09fc36709de 0x1dac20143678736)) (q (w 0x1b2e3f6842c8d37 0xf2421647938792 0x1d160ea87448fdb 0xa7c3dec06b0f79) (w 0x2086208844a903f 0x208e28088190a05 0xb82412c175079d 0x8c16548278822))) (q (q (w 0x10b441284329053 0x202627c8808904b 0xd42415c28f0cb5 0xd841b284fd048e) (w 0xa3c17043518822 0xb14032829e905b 0xa541d9482f8592 0xf1c1da4831878a)) (q (w 0x1d7a41ac1551067 0x87c162475f8106 0x1a5e1de8696906f 0x4323ebc3bb0fad) (w 0x1e3241cc1c303b2 0xb223c6c3d30b8a 0x5a40b1483b8452 0x70c41fc1bf107b)))) (q (q (q (w 0x210e11082149083 0x21161e381570769 0x20ba3f9c06b0fe5 0x20ba423c20b0466) (w 0x2092424c20b043e 0x208427a482586da 0x140c28083d51097 0x213e0ad818a909b)) (q (w 0x2022428c21f102d 0xb543fd485383b2 0x2156123826c8ff7 0x17bc27d885109d1) (w 0x140c22583d707b6 0x3643fd884d01b2 0x1b840f945ef909a 0x105427e83790ff7))) (q (q (w 0x13b40cd84f50bde 0x20ea2f7c48b0a06 0xf74225484d80fe 0xb2242bc4fb10a3) (w 0xdb421648598442 0x63c0b3816490b7 0x1343fc485d8322 0x8523fcc0990592)) (q (w 0x20ea169c2d905a6 0xabc302485f8106 0x218e19d87b710c3 0x219610583410c09) (w 0x94072818501ad 0x1002433c2c9066a 0x10ca434c3cb033a 0x58a435c36b03b2))))))))) (q (q (q (q (q (q (q (q (w 0x21b60dd81bf00ce 0x1c32437c3810619 0x2144280487187ba 0x21ce0ac819090a3) (w 0xf4243ac19d0805 0x212c280487782ea 0x21ee0cf840490f3 0x4440a2487d867e)) (q (w 0x20861ef8820828b 0x21fe105820f027d 0x22061a480b107a1 0xdac09f83451011) (w 0x21c4225488386d2 0x21c627a85010822 0x10ca3f3c27f0fcd 0x1e743d8488586e6))) (q (q (w 0x21e41ef84f30fa2 0xcdc19d84ff06c6 0x13f428084f90c0a 0x21fc2f784f510e2) (w 0x20bc279479d8a0a 0x1c823e8c2170432 0xc143e8831f066e 0x14043ce84fb07ba)) (q (w 0x21fc2f7887109fa 0x1ec43f3882e8f3b 0x187c43c83df09e6 0x140427c84ef067a) (w 0x13d443884fd048e 0x1f462f7879d10fe 0x187c10b87750f61 0xf7c279884910ce)))) (q (q (q (w 0x13e43e8840510f2 0x91c277830f0a02 0x17bc27a887109fa 0x13d420888570f3a) (w 0x9c11547758a02 0x1ea61ee87a88f3b 0x1f4616b882109e5 0x13d428087750bde)) (q (w 0x1f363e683b48eeb 0x6ea3f3c3c310e9 0x10c2410c15b0202 0x56c0de4857823a) (w 0xf0c0ab83b690cf 0x21d61b7842e90e3 0x13a2429c16d10a5 0xf8c1f284f3102e))) (q (q (w 0x221e17887b090f3 0x21fc06c823b0412 0x13ec3c587750bde 0x17bc3ba80d9067a) (w 0x22260ad87968f17 0x1e2e282876f0f15 0xe0427d82dd10f1 0x8cc443487981b2)) (q (w 0x364104887f10f2 0x1c3243cc5ef0eea 0x1e8443c84f307c6 0x1e2c1ff83bb0a0a) (w 0x17bc3ba80d905ba 0x1c36282876f0896 0x60c3b7c7c709d1 0x12ac34784ec8f17))))) (q (q (q (q (w 0x13fc1a084050326 0x1dd406c82dd0e1a 0x13d2386c5050bde 0x1c3638685050f2a) (w 0x1e561ff8237102d 0x36416e870d077e 0x13ec3b785ef0eea 0xb741df83ff067a)) (q (w 0x1c342f7877501b2 0x27422d80a68edf 0xc7c0e981d101be 0x13b40f781f30646) (w 0x1dbc279821907c6 0xcdc1d184c909ee 0xcf427d84030326 0xb741df83ff0956))) (q (q (w 0x1c342f7877501b2 0xd641da409d869e 0x214c217888302ce 0x100c04e841909d6) (w 0xefc1ff84f50eaa 0x17bc3ba80d905ba 0xd04133838d0e1a 0x1c341df83ff067a)) (q (w 0x17bc3ba80d905ba 0x37e14882b4813b 0x1bda0e9c25b0859 0x85222dc20b0792) (w 0x5d40de44c98f26 0x82c10d882e89ef 0xa6403d82c68bdf 0x1dbe14c82c68e1b)))) (q (q (q (w 0x70a3bac16902c1 0x96414b479382be 0x1e8619e83fe852f 0xa7a40bc14d0755) (w 0x1943ee48798546 0xea2441c2250592 0x83c41248878776 0x10b412f878e904b)) (q (w 0xefc3f7478f8862 0x83c1bb47ef8776 0x223614882b69117 0x13ca447c5ed0895) (w 0x22461d183df0bde 0x13ea06fc3df01bd 0x13f4204838710a2 0x141404e84f10706))) (q (q (w 0xb74178830090a3 0x189c42880d90412 0x13c427784f910fe 0xe1c27d85d9013a) (w 0x13c41c184fd0812 0x208a428c505013a 0x1f4627a85010fa2 0x140430f88911095)) (q (w 0x21fc31387d10602 0x27427884ef09f2 0x10941ff47d190a2 0xc2c3f786e89047) (w 0xb3416a8383070e 0x21fc04e84f109de 0x1fbe3e880d910a2 0x1ba41da878b0df1)))))) (q (q (q (q (q (w 0x214443f83bf0806 0x13ec3f787d101b2 0x105427783870616 0x274278838309fa) (w 0x13ec20a85d909ea 0x13c41c1838709fa 0x13c41be84f5013a 0xf2c201409d813a)) (q (w 0x1766398809c8617 0x13ea398c7650139 0xd44216478b8f52 0x13c41e487b709f6) (w 0x13e4277871f05da 0xd4614580d90a02 0x115c27f837b0f15 0x364279850109da))) (q (q (w 0xb3404e82dd05ae 0x1f4614888268f17 0x13c404e878b0d71 0x2040d0478b89ea) (w 0xa3c14884f3058e 0x14041d080e9104e 0x91c1df83cb084a 0x199c1a084fd07fe)) (q (w 0xba439884ff06f2 0xc0427784f90c3e 0x13c42ec85050f16 0x1cc604e86b909ea) (w 0x15543b2c76509fd 0x141404e84f909de 0xd443b245558bb2 0x1cc42aa85d90a0a)))) (q (q (q (w 0x27435c84f5013a 0x115c1be84fe86a3 0x27604e835109da 0x10021a8c2ab07a1) (w 0x1dc0b2455582ea 0x27a2ecc18b031e 0xb2235cc02500ca 0x105428b4731844e)) (q (w 0x1e2e08281be8ecb 0x70a3f7c19b0a39 0xf4050484b820e 0xc1e0cd830690a3) (w 0x70a448c1d50a3d 0x102435248938212 0x225609e81f08d4b 0x225e0df81690385))) (q (q (w 0x144c008800d0999 0xbbc44884ac9133 0x226600388989123 0x226e15582a30765) (w 0x10c244ec2a30539 0xa8c400489f82d2 0x23404584cc9003 0x226628988989143)) (q (w 0x10ca451c15f0379 0xed2452c1170232 0x6ea453c1570786 0x2232454c1bf00ce) (w 0x91c172488d87be 0xbe076802e9157 0xffa456c0f706a5 0x220437b486190c2))))) (q (q (q (q (w 0x66c2f146058c0a 0x22be0a083969103 0x22c616286b90591 0x692354c0c10d51) (w 0x6540f748b3832a 0x22de0b481dc916b 0x61c0e148b9822e 0x22f643c82c89177)) (q (w 0x58245fc0630145 0x23061dc83b302d6 0x8b2461c3050649 0xb2c16388c5846a) (w 0x23260828840918f 0x63a465c1410f59 0xa8c16448cd81a2 0x1222467c2270e06))) (q (q (w 0x632468c49700f2 0x1a0c05880e502ca 0x2fc00048d390ba 0xc0c19240018186) (w 0x30e09e8614817f 0x40a192c6870b3d 0xe1c2cb48d5827a 0x2366060832291af)) (q (w 0x236e11f82370591 0x172e224843b0b95 0x68246ec04f024d 0x237e201875502da) (w 0x6aa43bc42910ed 0x8c46241ab81ee 0x2172462c2cb058e 0x10b2470c8d30042)))) (q (q (q (w 0x236c1a348e387ee 0x23960c985e2868f 0x239e03e80770c21 0x26241cc8390379) (w 0x10ec30a48e991ce 0x62c03e88be91d7 0x22cc3a048ed831e 0x22ce17980dd08ee)) (q (w 0x7c2477c37d0e91 0x3740e588f18276 0x56439b84770972 0x112421d8077031a) (w 0x1bb444283d08e6f 0x101420082fb05b6 0x154c19b83390b22 0x162c3a483050642))) (q (q (w 0x163c003838306fa 0x23c44481b302a2 0x1bbc065873d031a 0x1cdc26c80d5004a) (w 0x22cc28888ed017a 0x154c310862d088a 0x164239bc12105e6 0x172423b473d8ba6)) (q (w 0x1f403b86e69167 0x163c1de85928dcf 0x64c45980dc91e7 0xbcc224843b0e6e) (w 0x92c117827c8e6f 0x18b437682dd1167 0x23d631080530006 0x23de1df87e90dd1))))))) (q (q (q (q (q (q (w 0x4ec224843b0ed5 0x23e606e82f308ee 0x23ee06e82f30d29 0x32117c237045d) (w 0x109421483cb023e 0xd410a82f1068a 0xabc13e824b0082 0x18b447a83010806)) (q (w 0xc117862100a6 0xdf43a481470bbe 0xcdc31085530876 0x23ec0cd8591070e) (w 0x1d0431087370242 0x37417984770276 0xe1c47a424b91f2 0xbcc2a9840505fe))) (q (q (w 0x92c47c86210e6e 0x11dc3a0813b0e7a 0xbcc224843b01ba 0x92c1c5873e8497) (w 0x1124347424b8c42 0x1a3e3b584048bbf 0x1db21d3c305074d 0x6c40b04737877e)) (q (w 0x10bc12c816906be 0x1ba239ec369085a 0x1ac39e81ff05a6 0x226c1df83b50766) (w 0x2cc0d083248e7b 0xc961f4873d0172 0x1d2c1b581d9085d 0xffc2e78167062a)))) (q (q (q (w 0x1ac19284030eaa 0xefc1da83b303fe 0x115c14088ae864b 0x22be10c826e8e7b) (w 0x142247ac281072d 0x15d22e8c5d10cb2 0x16e232cc51107ce 0x1c2c20148f988ae)) (q (w 0x118247dc3b50eaa 0x23f62ce800d000e 0x14ac0068007099d 0x3400384d891ff) (w 0x4dc1c480da9203 0x240e00888fe81b7 0xea2482c08d037d 0xa9414f49078522))) (q (q (w 0x75417586a49213 0x10bc15783ce9217 0x4430e490d8866 0x243e2a08007001a) (w 0x17161da874d0b89 0x14fa488c0550c39 0x19c0c84913848e 0x24460288910922b)) (q (w 0x110c39483a90a91 0x23430e4917888e 0x79c29049198116 0x34406a84ed1232) (w 0x79448c85209237 0x246c2e8850901a6 0x179e2f3852081a7 0x246e29f82910a79))))) (q (q (q (q (w 0x14f248ec3890ba1 0x151248fc5430432 0xe142e84921870a 0x24960b681ba9247) (w 0x1124493c24704e1 0x76443649298432 0x24b6152829c9257 0x1b541e7492f876e)) (q (w 0x14f4348853e8dab 0x24ce01c80989263 0x1fca42bc8570859 0x2623f9c1c30202) (w 0x59c492493580aa 0x3a40728136924b 0xf3636a83cc926f 0x8b236ac2d7034d))) (q (q (w 0x19c0c880d10716 0x1a416582c7046a 0x1c4249cc0810c9e 0x19c0c889390666) (w 0x20432780690596 0x24e6068805a8667 0x34c388493b918a 0xed249ec0810bf2)) (q (w 0x25060b8893f8622 0x19b417849438daa 0x25040d349458f62 0x8cc46d829f128a) (w 0xb2411682090416 0x231c072800b0cae 0x2040c0893d01a2 0x250c14f49418666)))) (q (q (q (w 0x195c46389410546 0x39404083330016 0xe2c0c0893d01a2 0xb8a49ec181127a) (w 0x179a4a0c4490886 0x236c1ff45e78bf2 0x69c2a086d50f5e 0x10bc48585369287)) (q (w 0x14bc29881170232 0x77c257852911fe 0xe2c46383af1286 0xe1409b838906fe) (w 0x21740b385e7126e 0xdc01e893d0322 0x20421e83330016 0x1ac09a8190806f))) (q (q (w 0x1443278059118a 0xe2401b85fd0102 0x23c04c40378bce 0xc00285e700aa) (w 0x142201bc081006e 0xcce2f5852103ca 0x17ae1c4838b118d 0xcca47fc299118d)) (q (w 0x14400a493d806e 0x5b40dc494380aa 0x251e49b81a102ce 0x252637f80291179) (w 0x252e23781e108d5 0x24d20b7c16f058d 0x4cc04c493580fe 0x41449a80a100f2)))))) (q (q (q (q (q (w 0x78428b494d927a 0x204327494f8a8a 0x18740f0850b12a3 0x41449a894d0026) (w 0x784450494d927a 0x254e045864f0c3a 0x14344aac28f0efd 0x144416b838b058e)) (q (w 0x112422181a3129e 0x6424abc93d020e 0x25543124959819e 0xb5c0f082c70a7e) (w 0x25640d1894f12ae 0x484224844312a6 0x2440438107020a 0x253649e894d036e))) (q (q (w 0xb240158241005d 0x24440f08612805f 0x251a120c12100aa 0x184e04680510bfa) (w 0x90449b89250341 0xa7a4a3c93d129a 0x88416383490f86 0x1b540d3838906fe)) (q (w 0x249449b815b005e 0x193c02a8959019e 0x253430989470102 0x24c0df47c3927a) (w 0x1449d8872928f 0x24ec16b81a29277 0x1644a68613058e 0x1e449e808b0132)))) (q (q (q (w 0x1ac0e146138f86 0x1f0c04586131277 0x2022309c93d129a 0xb223e1c90f03c6) (w 0x22c327802905ae 0x24940e181a7011a 0x20449e80e50302 0xc024a6c6130ba2)) (q (w 0x193c029822d0f6a 0xa8c15282c90046 0x1ca414f820b041e 0x24f40d9809910e6) (w 0x184c2e880810322 0x10f437081f48f6b 0x1514493864a92ab 0xdec1c089550a7e))) (q (q (w 0x8c3278053045a 0xb1c1658217046a 0x6cc04c804d0f6a 0x21cc0c98449038a) (w 0x17440408191127a 0x25344a387b58c26 0xe6c3844927927a 0xc042a6828d122e)) (q (w 0x21fc0f185490862 0xa7c15e820f054e 0x53421e828f1212 0x193c11082270322) (w 0x2043948873011a 0x1c3c2a5439b8ba2 0x1c26223843d0a92 0x140c282868b0a01))))) (q (q (q (q (w 0x10c4384843d03c6 0x1f2c16682fb0c1a 0x884114839b058e 0x234327802f044e) (w 0x195c0c989270bfa 0x59c49e88730e52 0x184c2e880810322 0x193a017c94d0f6a)) (q (w 0x6421cdc0390046 0x2340db864f0dfe 0x204165839b0bfa 0x22c0ac816e8e13) (w 0x1f0a0b7c0810e12 0x17440ac87f30d3e 0x204045887301ca 0x184c2e8802f02de))) (q (q (w 0x1ca414f4709927a 0x193c16480210546 0x20404c80390736 0x184c2e8802f02de) (w 0xed21cdc709127a 0x2d40b8810d06ba 0x4040fc470f834e 0x1c3c0ce87cd0f86)) (q (w 0xa416482a3053e 0x193c0c880d501ca 0x1c241cd808d036e 0x1744040802f02de) (w 0x262017c613127a 0x58c0de416f8046 0xe6e45f87f082c7 0x58a0b7c07f02dd)))) (q (q (q (w 0x1b642b741638d3e 0x12141de84808c27 0x1c261bd81f88db3 0xcbc3d5470f86f2) (w 0x7a427947b5858a 0xa444a047cd8a1e 0x1fce1df842e8fe3 0x6ea48bc26106ed)) (q (w 0x4cc0e1492783ae 0x150c0f08514927b 0x243c0f088989283 0x12b40f084b09133) (w 0x202e1dd880a928f 0x253628881e10a7d 0x25562a681e10a3d 0xbc2498c4491261))) (q (q (w 0xeda4abc2090416 0x10c24adc8a300d2 0x5c448bc42f122e 0xce41b187be92bb) (w 0x100c11f87d88f7f 0x82c3ed47d98802 0xaae3ec83d10556 0xe823edc13d0725)) (q (w 0x187c219495f8682 0x258e17a881892c3 0xd2a3cdc4190f35 0xc024b2c3a106f6) (w 0xa441d549678e3e 0x25ae1ee831e92d3 0xa7c41780050459 0x3bc11f834c92db)))))))) (q (q (q (q (q (q (q (w 0xb3c24743fd87fa 0x77c284496f8a6a 0xb3c27041e583ca 0x27c47649718912) (w 0x24c6498854492e7 0xebc4bac06b02c9 0x82c3f2497782d6 0x14fc22486908fcb)) (q (w 0xdfc31285470502 0x11bc0f383850a8a 0x77c29e83890a86 0x18943bf854492f3) (w 0x17f4043853f070a 0x634147806b1222 0x25e40408037058e 0x112422181a9059a))) (q (q (w 0xde0f281e703be 0x18424bcc16b0315 0x8dc3d5497b8c9e 0x7e41dc497d858a) (w 0x6a401b85e692ff 0x234045897a806f 0xe524c0c0810bfa 0x8dc20249838282)) (q (w 0x1dc3444985858a 0x261e10c88c28d13 0x1dfa4c4c1e10a19 0x15624c5c4490886) (w 0x1574148898b070a 0xe2c2a788a10eb2 0x29430881e103fe 0x22c48c8953013e)))) (q (q (q (w 0x254e043808d0ca2 0xe2c4c4498d8132 0x22fa4c4c1210c4a 0x263e0de81bf020a) (w 0x264628781e10a79 0xc42187c201061d 0xacc12543118402 0x1ae60ff86b88497)) (q (w 0x21da400c2bf1001 0x1a44844877855e 0x239e04088e69213 0x1eb214bc1ff052d) (w 0x113c37d47ad88a2 0x1d2e008874a8df7 0x2232352c44f0d49 0x9042e8488d85e6))) (q (q (w 0x256604189588483 0x211a348c2f50d21 0xbd43d448478472 0x219610688648f53) (w 0x22b2474c5fd11d1 0x114c3ed48ad882e 0x261616c89848fb7 0x1a2a3e9c6810fa5)) (q (w 0x10343a1468b889a 0x1a5e20786968e87 0x232a22dc21308b5 0x78446a48cb88ae) (w 0x1f6634387d89327 0x204a3adc44d0eb5 0x11442104813889a 0x265e17982e6932b))))) (q (q (q (q (w 0xd5a4ccc2f305c1 0x78c092499b882a 0x40e0f08102933b 0x2072000c09b0001) (w 0x115c485409b88aa 0x242e17b877c903b 0x1d2a4cfc1e30bc5 0xbcc06f474b8176)) (q (w 0x268616c85ee81bf 0x1a5a4adc15f12b5 0x2c464469788a6 0x264e22b89929193) (w 0x1d5a3adc4070eb5 0xf5c04d475785ea 0x1f4617987d08137 0x25124cfc457133d))) (q (q (w 0xfc129494585ae 0x240e29589029347 0xf4e3a683d30769 0x2172414c01f1051) (w 0x7544ca49a5819e 0x1f5600187d4934f 0xdfc2f349a98132 0x14ec3d4853e9357)) (q (w 0x63202cc09900b2 0x1434149ad82d2 0x8642d5416582ca 0x8b416449af8ae6) (w 0x26ce00f818e9363 0xee24dac0d10fb1 0x5740c849b780d2 0x1642a449b980ee)))) (q (q (q (w 0x166488815d00ce 0x11ba4ddc9b5031d 0x864224826b0502 0x79c4898624937b) (w 0x6a42f383850a8a 0x1f5c1d9491383be 0x1ea44cb8549051e 0xdc22180870a7e)) (q (w 0xe242a183110a96 0x79c31281a90bce 0x1dca3ebc91303be 0x86401b8449088e) (w 0x6a42f383890a86 0x1dce0ef81e70c4a 0x26409a80590321 0x79401b87d70ee6))) (q (q (w 0x6a42f383890a86 0x1dfc29f403783be 0x2642f58087051e 0x2040c78135019e) (w 0x151401b853d005e 0x11242218625070a 0x6a42f381e503ce 0x1dc050403783be)) (q (w 0x111c21e860680b3 0x1124223877c8c0f 0x16ac19c85be8ee7 0x83c15287908efb) (w 0xbac35247918416 0x244e19883b48faf 0x26fe0f381df09d9 0x27a4e0c33b0801)))))) (q (q (q (q (q (w 0x18924e1c8ed019e 0x77c0f3846f0502 0x271e1488996938b 0x27262d383390b75) (w 0x1cae2a1872b0a95 0x13824e5c1db0861 0x167c003800d0022 0x273e37d854c939b)) (q (w 0x150c1c289310c49 0x27144df81e70712 0x2620f3c1df005e 0x1dc096812b122a) (w 0x24564e28690825b 0x77c4df838b0a75 0x231c4bb89b49263 0x2040c6818f019e))) (q (q (w 0xe3c4df81e50352 0x14f448a892083cb 0xc6c498826703ca 0x7960ef853f137e) (w 0x79448ac3890a85 0x77c2a589bf03be 0x239c32b41e583ce 0xda0f3c0090c22)) (q (w 0x63201bc1e507d2 0xdfc2a341e5805e 0xde01b89bf03be 0xd520efc2a7058d) (w 0x6040dd4931848e 0x271603081bc937f 0x17124e8c7a70379 0xf3443a49d382b6)))) (q (q (q (w 0xb3c3b943cd86de 0x275e14086fa93ab 0x222644480e3109d 0x4da4ecc04b023d) (w 0x4405249bf937e 0x276e1898007001a 0x27a4eec1510e95 0xa9c1e849df8022)) (q (w 0x1204140856e93c3 0xeae18283aa93c7 0x27962dc83bd0b69 0xaea4f3c38903f1) (w 0x18124f4c449088e 0x7543524605855e 0x21be437835e93d7 0x56c42780250319))) (q (q (w 0x32c4ee818c93db 0x2d44ae4025804a 0x119c484843092bb 0x195c11a870093df) (w 0xd4a11ac2c70596 0x6ea1a9c3630886 0x5044eb47018d32 0x27ce167888c93e3)) (q (w 0x245c486888b079d 0x26ce01089b29117 0x8e611d82390809 0xf424fac21d04f9) (w 0x70a4fbc15b02a2 0x464486406180c2 0x1ec0c649f99116 0x27f6068818a93f7))))) (q (q (q (q (w 0x6340c780cd13b9 0xb8c405842093ff 0x1a360cc868c8843 0x202e0ce819f13b5) (w 0xd441e882a70f3d 0x28060eb81bc87a3 0x23c227bc4f70ed9 0x12440ea84490876)) (q (w 0x23c41c5848a91e3 0x1ab2478c463090e 0x123439c81930c82 0x1cec2f786f90102) (w 0xb5424882670716 0x23c4253861f0e82 0x17be39284930936 0x2346159807f11a1))) (q (q (w 0x23c603b807d0911 0x44006800709bd 0x1c0504a038b32 0x39405d8a058022) (w 0x281e0c8818d02da 0x44006800709a9 0x3042864a098ace 0xdc0d74a0b8ad2)) (q (w 0x1ece3d9809c941b 0x17da507c3dd0f9d 0xc144564a11806e 0x284e3d4852c915b) (w 0xd5250ac3bf0801 0x6ba1aac41701ee 0x30436041af882e 0x2762360c1e907ca)))) (q (q (q (w 0x13c2b749d9821e 0x28661f285a6942f 0x286e06083e50645 0x53e0a783e102f5) (w 0x287628380f70a2d 0x34008800708bd 0x4447e4a1f8b2e 0x147406085a891fb)) (q (w 0x6b601b81ac9443 0x11c419083bb05bd 0x30434642df87de 0x288e03b89c28643) (w 0x160213bc29104ed 0xffa512c3e107ce 0x168a513c319062a 0x9bc1368219048e))) (q (q (w 0x1b8c2e085469453 0x115c22a85b68dc7 0x7fc10387d29457 0x56c1db4a2d8402) (w 0xc441ae810c945f 0x9e605a82789463 0x1762519c41905c9 0x5c0624a358746)) (q (w 0x107a00bc123024a 0x117400b40c587d6 0x4bc4c64017814e 0xfae01b81ee814f) (w 0xa7220fc0370895 0x125a22ec3b90e9a 0xdfc2bf4a37832a 0x28ee0e787d69473))))))) (q (q (q (q (q (q (w 0xc0251ec0370ba9 0xdb43764a3f8c4e 0x290e1df84309483 0x1af2522c4571471) (w 0x15ec310857d07ca 0xdc1c4838b070a 0x7aa35ec50f0a4e 0x291435e4a47832a)) (q (w 0x105c20f46bd8a7a 0x292609e87ac948b 0x15fa1aac24706a9 0x1882525c13d06f2) (w 0x4ec23a4a4d86fa 0x294606088dc949f 0x1322529c3090649 0x2956105820f0c76))) (q (q (w 0x12da0b0c06b02c1 0x28dc2874a578396 0xdc52b81eb0a7a 0x13cc29e8a4f0a4e) (w 0x7e437446bd8d7a 0xe041878334946f 0x296e1238a3294b3 0x29760ce819f09ad)) (q (w 0x112a52fca4909e5 0x5ac1554a618d0a 0x5b42174a638fb2 0xf542c04a6582e2) (w 0xf2c0b4891694cf 0xc2441a4a69816a 0x29b6122827c94d7 0x223a52aca550dd1)))) (q (q (q (w 0x5b40c54a6f8712 0x295c30a4a7182d2 0x1bb452e866694e7 0x15442bc836d06de) (w 0xde438488f694bb 0x15442bc8a548e13 0x31c2ec48f7877e 0xdc1bd888e94ab)) (q (w 0x13cc52787ac911f 0x1d0c25b4a4f86fe 0x11441c2857d06c6 0x15fc52f8a4f0afe) (w 0x149c2c28575149e 0x10644474a4f8a7a 0x160c22a85270aea 0x106401b8a6e911f))) (q (q (w 0x297e2c184550aea 0x30a1aac36106a9 0x15fc52f84f314ae 0x14f42c18455111e) (w 0x115c53040c38a4e 0xe142bf88f70af6 0x223e1bf83110712 0x23de2ba8419006e)) (q (w 0x3dc357c6af0b01 0x15ec2be8709048e 0xdec1bc8a5d0ac6 0x106452786bd06fa) (w 0x29ca52fc5270aea 0x13cc52f857f08ae 0x14f429380c311ee 0x91c35748f7949e))))) (q (q (q (q (w 0x3dc2b1857b0e12 0x15f41be837b14ba 0x13cc09e8a4b0afe 0x106447b80c3111e) (w 0x1af429380370aea 0x2672061ca4f0a7a 0x295c47546af809e 0x1c26061853d0a4e)) (q (w 0x4f4279838b0c41 0x30c3848a4d0afe 0xef426340c38a7a 0x65c0f747098986) (w 0x1024205858a911f 0x292e08b81dc91ef 0x16ea526c4070b1d 0x1aea527c3d907be))) (q (q (w 0x1cc44646bb8276 0x6f43e081c294af 0x108620584208f83 0x16ba526c40b1499) (w 0x12d252ec409080e 0xd142024a5f83aa 0xb34443840294c3 0x16f42088592910f)) (q (w 0xf7c4834a4d949a 0x6fc08e88b694df 0x29d643b840294e7 0x29de1f383e30a29) (w 0x12323a8c1950ea1 0x12423f7c6ad0fde 0x1012356c6ad0dd6 0x78c24546eb8676)))) (q (q (q (w 0x345024a798922 0xefc3744a058176 0x104420a85ae94f7 0x29fe10b80de94fb) (w 0x15ba540c1970bc5 0x6ea541c56b081e 0x167447e49d193a2 0x159420a856a91fb)) (q (w 0x2a1e09d86ae950b 0x2a2629d804f08dd 0x2a2e33f81e30c39 0x13c428087a909f5) (w 0x7542dc4a8d89ea 0x86446c4a8f8982 0x159404484b491b3 0x2a4e20685929523))) (q (q (w 0x213a471c36d11c5 0x29422e4a95819a 0x162c207858e952f 0x27743cb4a7d94fa) (w 0x7bc2f18a8e9533 0x344ee8a009537 0x2a7e079899c953b 0x2a8626281d50b7d)) (q (w 0x2a4a551c3c90805 0x1ac42d84a938832 0x2a961ea856e8d63 0x1192553c1d91041) (w 0x11545404aa98396 0x2aae06084709503 0x293e5278a670b05 0x299e0fc80d50149)))))) (q (q (q (q (q (w 0x23dc2c984150b65 0x16b420a858c91ef 0x1d963b28510955b 0x2abe007801308bd) (w 0x2ac62dc840b0b19 0x2ace2b583630ad9 0x143a31cc6390b09 0x29de53b857b07ca)) (q (w 0x1a142bd83df0b4d 0x2ad60f181f08d0b 0x137255bc08d013d 0x2ae600680070022) (w 0xecc1da806b0b9d 0x2aee1e189c08b9f 0x285255ec2590865 0xf7c1d54abf8686))) (q (q (w 0x2b0e20a853e9583 0x14fa562c65f0895 0xc144b44ac78822 0x2b261668a7e92d3) (w 0x1452565c1111409 0x146a566c3e107ba 0x15f250ccacd1432 0x16ca567c581081e)) (q (w 0x17cc2254ad1881e 0x14c437e853495a7 0xf6c2884ad58a5a 0x10542c84ad78b22) (w 0x10542c44ad98b62 0x5d41da4adb8b46 0x1036206852e95bb 0x2b7e20b84090a6d)))) (q (q (q (w 0x2b8629880f70b59 0x185a571c3dd0b45 0x106429946179526 0x104c2c74a938822) (w 0x16da549ca930a52 0x1272572c51907b6 0x128a573c48d07ca 0x141a574c4990822)) (q (w 0x2402575c5110832 0x166c55c40118022 0x2ae610c85a49203 0x42455c4151155) (w 0x67418540118b0e 0x16141f185aa95db 0x1594027847695df 0x103656f840c95e3))) (q (q (w 0x14c2579c74b0cc5 0x1ca257ac5ad082e 0x2b442de4af7803e 0x10342d94a5d94ba) (w 0xa4463440d95be 0x14d2568c18f0596 0x12d256fc52d07ae 0xf5c2d344e389c6)) (q (w 0xf742dd4af987aa 0x2bf61ea848295f7 0x2bfe2dc875b0b69 0x2c0629b80f70b65) (w 0x2be657c8afb0b51 0x16da57dcaff0b6d 0x2c0e2da8aff87aa 0x1692552caa50ae1))))) (q (q (q (q (w 0x2c1e2da8b0587ba 0x2c262b483dd0add 0x1c42585c2250591 0x277a586c74b000e) (w 0x2ee00680bb000e 0xefc32088010765 0x149420c856493bf 0x2c461df87d8961f)) (q (w 0x77e30681df079d 0xb0601382c10455 0x5963cb81650bb1 0x165a589c4070b09) (w 0xf8c2be4b1587ae 0xc0474b178b46 0x2c6e352858c9633 0x2c762d283e30afd))) (q (q (w 0x2c7e4b980d511d9 0x2c862c483d70b21 0xcd2591c3d70b61 0xa3c3cd43b18762) (w 0x120c0278570964b 0x285e50b8480964f 0x7924d1c2591345 0x26242e841e58102)) (q (w 0x1b8e09086e29313 0x26020f3c00f03cd 0xdc0d749818566 0x22be17b88ae835f) (w 0x13924aec16d12b9 0x10543b344e585ea 0x271603189c49653 0xe4a27bc15109ed)))) (q (q (q (w 0x78c2e4439388a6 0x6ae20b81aa8b93 0x26b23fac2ed0fe9 0x2d41e649ad82da) (w 0x1e461518790879b 0x9da346c3db0d19 0x44c50342778822 0x1aee0f186ba940f)) (q (w 0x2a02595c1e90d99 0xf8c3ef4a8183d2 0x7b60f181ec8fbf 0xfd2179c2f31451) (w 0x103c5604a2987ae 0xaae34382aa9583 0x79a531c68714c5 0xdc0a741e78026))) (q (q (w 0x22ae17a88aa829f 0x1fd20d5c0370355 0xf9c13b47f5878a 0x1aee22a86ba84ef) (w 0x1bda46cc3e311b1 0x1f402c4b2d8e5e 0x24c4a4898080b3 0x8c45e49498102)) (q (w 0xf6424148299052 0x25d456848bd88ea 0xd841c94975831a 0x11b420c8476965f) (w 0x2cce0ff83b29663 0x94259ac3630725 0x149a59bc86f0706 0x224263452792de)))))))))) (q (q (q (q (w 0x14a417584ae92df 0xfd43ad877c9673 0x1df610c85888eb7 0x22ba59dc2b9111a) (w 0xb3c24f4b3d8502 0x2242c44b3f8afa 0x5640514b41897a 0xfd43ad89c89687)) (q (w 0x101c2dc475b95f6 0x260257dc5b51393 0x63c4e180cf00a2 0x2040f2802f02b2) (w 0x29525a2c2b303ce 0x7145064a558162 0xff41d88190941b 0xff641b82148763))) (q (q (w 0x99241bc2750601 0x10642c44047808e 0x2cbc2194b478a5a 0x2d2604488aa965f) (w 0x27ea5a5c04f1421 0xce451449fb82b2 0x2d360cd899e9453 0xf4c42781310ed1)) (q (w 0x56c188893f13a6 0x175c3944131945a 0x1ec3884b4f82b6 0x78c27f4b5182b2) (w 0x274c4b94b538a8e 0x21ca5aaca2d014a 0x11722ebc1590bae 0x2343bc8b5783f2)))) (q (q (q (w 0x6fc0ec8a9c96b3 0x2d76437854496b7 0x2a765ad80ff1539 0x28254fca9f0385) (w 0x2d6e0df81bd02b2 0x15925afc15b08b9 0x12a25b0c56f0822 0x13625b1c08d0116)) (q (w 0x14fa5b2c4cf0832 0x10642c64b678832 0x2dae14a83b696d3 0x70a5b6c07b10e5) (w 0x103c2a44b6f82b2 0x2d9c2904b718a8a 0x2dce301822c96cf 0x151429f877f0a75))) (q (w 0x2da65b485308eff 0x17f25bac72d15f1 0x1dc32e4b7780a2 0x14d420c859096f3) (w 0x22c04684e096f7 0x16fb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2089335797133173826439968242941962),(3,1026919682631073927),(6,1026919682631073931),(8,98967590600794),(10,80273610948624),(11,138851822311333313209921278889463568990242),(18,68915671629080378624761991),(23,14429921343),(27,516155),(35,71334740861516989502693515),(44,873798944500670602),(48,842270998262898835),(77,4464621029226359300121),(78,95663820357678),(79,873790146729820294),(80,873792345753075846),(81,873796743799586950),(82,124804368777350),(83,56523739197617067829280831),(84,873791246241448070),(85,873793445264703622),(86,873797843311214726),(93,1026919682631073959),(95,1022381993511927846),(97,14362820694),(98,316950433490470862504117895225),(105,1040423333545902143),(107,819750800968704134),(108,133604085973038),(109,55012618834602977764950150),(110,778304),(111,517963990832963654),(129,576496490122706969),(133,837765199746654346),(134,1053937981860438154),(135,1053944579064422538),(150,100617193644179),(152,9298276039460415529135),(159,918844286824349742),(162,97318457401512),(163,16107577518),(164,2914864813214439653393),(165,131953543487656),(167,517946396499173398),(176,950361788171845811),(177,73146948904731627220058258),(178,599232499111769452597506064552),(183,118210855911559),(188,6604465837232668205094),(209,16644513974),(210,427877702486581265),(213,481918149437308975),(214,549472143847866394),(215,481918149437243418),(233,1139544860908953803),(239,9150688575523980214422),(242,118209782366271),(243,13087727702),(246,4722659249834531618863),(252,15705358563),(277,977398780709625990),(278,1035941177416278150),(279,1049465171377447046),(280,1035945575865442438),(282,8412710711340798935190),(284,136903225057464),(288,100065357193279),(292,4353900032388126662703),(293,778327),(295,128656686547147),(296,113263389532298),(297,128656552321162),(298,128656686538890),(313,103916332548273),(315,4280162589091381600311),(316,16644513965),(331,1026942225236975816),(333,133055269994707),(334,117661972979858),(335,133055135768722),(336,133055269986450),(341,623997044361407791257462669479),(352,119310837670039),(361,9187505488733838868674),(367,40377896820013243709394736621514317862),(377,70730646359605113329934350),(387,4612230989720387452953),(389,1139547609419415733),(390,16242229475),(391,16242262243),(392,1859759),(400,299617156619161784526542594073),(402,9335174031210683580598),(409,12483739711),(419,9150666052579047956630),(420,1080992019110232232),(421,1117020816129196200),(422,1117024664621220008),(424,1135041812513890484),(425,4612194984015730040874),(426,8744238626131537256495),(435,9187564034979104710865),(442,1135039063399415980),(443,1080994218401956012),(457,544997684567400496),(461,62266837853094002950226054),(467,36876591452328371157786674),(469,36876591447820373215297586),(472,40380168722265586201332480981205303446),(486,9335169527061702738093),(487,1117027414004367540),(488,9298262528113656627335),(489,9298276039463032750258),(501,576496490458341432),(510,571997214891525551191091675330),(518,138554170097787),(527,576527830432333883),(528,4929066279031579845472555744329754),(529,133603012305043),(556,752166015869927494),(557,9335174029561080512725),(558,1094498968627724434),(559,1035908187906162790),(560,1089951383434608754),(563,136355885244595),(568,544971292731129894),(580,80273610948632),(596,80273610948636),(612,5132066196407620016681475903127746),(613,824256599686299783),(614,819735405792378934),(615,837749804301860922),(616,1022384192871030858),(617,136355885326525),(618,927821796849270862),(619,963869287847886934),(620,80273610948698),(622,1080944184179867760),(623,1053922586415644778),(624,1116972981198831736),(625,62264291878099874927206426),(626,481935193277063238),(627,1135006073687965820),(635,8966135536155247419546),(659,1117010367815032890),(682,1121523863249158325),(736,11677868081),(737,1116958685869383729),(738,9298276039463032791218),(739,118761216123083),(740,576496490189807633),(741,427877702687916061),(742,4722875425365827190801),(743,9003105606937009922230),(744,12215238719),(745,4722911454162846089241),(746,4722897959308828852283),(747,69520134534379144305860742),(748,8929061902373466046630),(749,752166015937077346),(750,100615380738099),(751,563002184586166301),(752,1094478076094898346),(753,4722875425365827190831),(754,1080925487582650427),(755,12483674175),(756,12483256427),(757,968389380350853254),(758,136354878636151),(759,14831837208),(760,136353804632183),(761,136354878374007),(762,8855198355534348337206),(763,3947882487389555646478),(764,102266258858047),(765,8965991420966902775942),(766,118209782169742),(767,747680009636225049),(768,113809252540462),(769,118211527385238),(770,41875732793879927379801613684080050376),(771,4464621029226359283768),(772,36876591452328371157786706),(773,1040450275608158358),(774,1117027414004408500),(775,139104596893867),(776,963850593868234838),(777,9298248997517256466510),(778,576496490458341424),(779,16912957563),(780,138552827412575),(781,1134987379708313724),(782,80273610948672),(783,1139536064882999490),(784,14362984543),(785,16980418746),(786,5235015726),(787,1026937277300465858),(788,116562258935872),(789,117659958763574),(790,15369683039),(791,16980418780),(792,1135043459901522039),(793,1117005969500332110),(794,117659958960192),(795,1117010367546572857),(796,1135024766056366199),(797,133605831188693),(798,16980418748),(799,1117010367815278650),(800,1139547611231617208),(801,133606032556210),(802,16309330098),(803,103366643826827),(804,842270997189091467),(805,80273946034240),(806,78624410157102),(807,7932924192900087103622),(808,102814740168794),(809,96217603424395),(810,102816082477195),(811,14430003350),(812,117659958960218),(813,36876185524866912287866959),(814,113811198787734),(815,136351656632384),(816,133055269232704),(817,1139547611231699122),(818,16644055165),(819,9335174030109896622264),(820,36876480672772091640733722),(821,1117010363989803073),(822,1139547611231748312),(823,16644055153),(824,15704998011),(825,1089997560506671187),(826,138542827675707),(827,1035930175722233917),(828,1089973372055986237),(829,133046746112064),(830,1135002767971557422),(831,783706608773414958),(832,16309330130),(833,1035923583082487942),(834,133056343752823),(835,16711983288),(836,102816686727315),(837,563016481593032760),(838,4464503913093844484121),(839,75264192533108759976198192),(840,3948067152569081397327),(841,37783396483988588099002448),(842,427891446985981999),(843,4612231017211802509404),(844,6604483882421530288226),(845,75264635254966529005436976),(846,1026940026482163906),(847,102816753819802),(848,8633918497494601515146),(849,2398355978600212209678),(850,563012083009683516),(851,13893132383),(852,292184981509560804576304766998),(853,851250702679785528),(854,16643465271),(855,2914878324013321764881),(856,9150639005139001606187),(857,35667111987164711735386134),(858,3800308532600788828174),(859,8154037410059590205548),(860,116009685147786),(861,544971292731105297),(862,117660227911766),(863,427877702687981597),(864,4243215040154167599151),(865,5131994362031249055786720396034104),(866,1139544862318485724),(867,136352528539703),(868,1067423488014942256),(869,9335151511563212128460),(870,3800308532600855977998),(871,5571448169104933314598),(872,139104060407989),(873,851250702679785520),(874,977399329055998120),(875,601702334265841999153923293240),(876,1135040155125456912),(877,132505916866767),(878,8412683686994054316182),(879,508958989057720337),(880,131953072807985),(881,16106528815),(882,4464621029226829250616),(883,963870935705796703),(884,1099011914909532372),(885,1121528813870317752),(886,1121521666105114818),(887,113810661916807),(888,4612109407376003186762),(889,68723772203067),(890,101717040857265),(891,75264635363109006095352008),(892,118211393167510),(893,563012083009585200),(894,38690090871222506590363704),(895,118211594215559),(896,465521978325812456370746581090),(897,968389382498336903),(898,936862535503896711),(899,972895728220422279),(900,1135040155125456924),(901,101717040849064),(902,1094493471136735379),(903,1974499),(904,8486326530506415587462),(905,972895731106586831),(906,15369617503),(907,4722915973707069898807),(908,1121530463808848081),(909,136353267253343),(910,927821796849270879),(911,1085492868750647490),(912,9298280542513307254996),(913,113261912252470),(914,13825204248),(915,1121529914053157077),(916,1094477526070509718),(917,74961886894903795305152560),(918,1094477526070542490),(919,9039481125597648486460),(920,972895730904776839),(921,824256598411174023),(922,1139547611231781084),(923,9335174031210079281335),(924,52231164854320),(925,95662746640433),(926,508963937799643153),(927,117659421892654),(928,14362075160),(929,4722929492202801815581),(930,37783101309055213106634781),(931,1121530462131003561),(932,131955757547615),(933,1026919683100868776),(934,133605831123122),(935,576496490391142429),(936,553978492321456153),(937,1121530462063894697),(938,136905573990569),(939,4722897966455654572094),(940,1094498968359362743),(941,2810231495336859307078945888352313641489907768),(942,136903627784342),(943,1040449725516931207),(944,544971293200973849),(945,4501537040869876047934),(946,128655075270710),(947,4501487493027436552234),(948,134702725243050),(949,833236304170303536),(950,1099011914909311159),(951,1094493471136465043),(952,950360688727310483),(953,3800425643785434161174),(954,851282596369686674),(955,1121529913046130869),(956,8966176068551893532811),(957,8486331036855090684078),(958,1035877398157582407),(959,70729761055505012144734234),(960,544997684231815238),(961,9335151509363786055874),(962,113809789468811),(963,4722929497700561543230),(964,9187577559523492823249),(965,846779546028163211),(966,623996742240588306150480822446),(967,9335151511563212128465),(968,131955691249870),(969,1094477525197996179),(970,9187577545778120958135),(971,8486331036855090659496),(972,1022381993579307078),(973,3468402267056396263453),(974,977398780709626007),(975,118761685926023),(976,1121530463137759433),(977,127005270818862),(978,69521167687175055829696706),(979,1053937981860438171),(980,4243215057748501389391),(981,69521204589670402503540930),(982,68723839295536),(983,75264635363109006095343816),(984,136903963369680),(985,102266259095598),(986,68614510224959430622511298),(987,1121530463808970968),(988,4464621024826768957457),(989,15906570445),(990,1035943925054292115),(991,316950433453541338962274672657),(992,1135009922515615898),(993,810743601982406719),(994,5719040153687721467986),(995,4722915978655341985847),(996,1094473127419191359),(997,75264118741673954950840514),(998,963870387493060671),(999,35667554911710855496917071),(1000,517964540790104138),(1001,9298276039463033012434),(1002,12483518599),(1003,4612194984015260254237),(1004,9187577558973266985127),(1005,4464621031976145002543),(1006,1040450275608510671),(1007,468430992672743503),(1008,3468402267055859392541),(1009,968369587530244159),(1010,131955691233486),(1011,1121529912375042229),(1012,139104597410005),(1013,139104530301141),(1014,1139547610761887957),(1015,136351656190009),(1016,4243165518152533008410),(1017,1139547611231781052),(1018,9335147007963584700620),(1019,113261375381550),(1020,65289927052778482837356623),(1021,8855220852088854003768),(1022,9187573055923462799573),(1023,124806851911818),(1024,14564352151),(1025,1053937981860438159),(1026,4722929468561355571229),(1027,37782879889577884168896591),(1028,810743601982406702),(1029,1121521114201645228),(1030,1067477914444718154),(1031,6604483882421530288210),(1032,38690238463189493366661149),(1033,4612231017210325770269),(1034,824254399454986286),(1035,6604483882421463040082),(1036,4722911481652784619582),(1037,9039454100151123853394),(1038,4612194984015260295197),(1039,8929260076152112210094),(1040,8966176069101918019757),(1041,9335174027911947329752),(1042,9335169527061703000269),(1043,4243174525901812154442),(1044,8929192488068478787719),(1045,63775338472162517446254671),(1046,7785075489943191248970),(1047,1089989871509602502),(1048,1139544311555875029),(1049,1139544311555596466),(1050,1139544311555612853),(1051,120960776265927),(1052,76473192009122789901680778),(1053,1040450275608019079),(1054,1089975025887764626),(1055,73146911988722182323912850),(1056,8929066404872709161106),(1057,68916704772860842610278535),(1058,1139544311555645621),(1059,133055337078985),(1060,1089998117913944265),(1061,1058448728716075162),(1062,127008090284167),(1063,1094477526137757862),(1064,873792346357121158),(1065,76471531802160004332847150),(1066,3948026620171965292558),(1067,139104597278893),(1068,972895730502123655),(1069,1139544862318362829),(1070,8929061901822569136274),(1071,1040450275608289415),(1072,76171514204269013838307544),(1073,623997044361412295409798979800),(1074,9298280542513911234761),(1075,1094478076094898330),(1076,1139547610493149365),(1077,1139539913106481325),(1078,8929070911221921120426),(1079,1090000867967975594),(1080,1121529911972421813),(1081,842273746773524627),(1082,1139544862318100653),(1083,134706416558269),(1084,133055471313042),(1085,1121523865061089449),(1086,1121523315305275561),(1087,117109666349102),(1088,38690090848676467483992089),(1089,1040450275608486035),(1090,1139531665762648237),(1091,616549754653358691810852618290),(1092,73450729886136926427553966),(1093,626472622208523650349258932396),(1094,517963990832963606),(1095,4722911454162846187575),(1096,8154384218563153469494),(1097,1058448728715903115),(1098,4722875425365827223599),(1099,102816485294234),(1100,819754099772031039),(1101,133605831155925),(1102,119311374639250),(1103,1139544860908757171),(1104,842273196279382070),(1105,1094478076094660755),(1106,139102986313901),(1107,1121529913046163637),(1108,103366643761299),(1109,481935743771074586),(1110,4243237584543737667631),(1111,463918595744325646),(1112,7969961822627082592394),(1113,4665484110048478835620641764368518),(1114,4722659250934311739417),(1115,138551150141612),(1116,138551150141617),(1117,6899906535768877908119),(1118,136353804115984),(1119,873796744135131270),(1120,8966135548799832473746),(1121,4353949574183386660902),(1122,8486470663288824971407),(1123,8486470663288824971398),(1124,8929066404873044705419),(1125,563012080190840849),(1126,1040432681274695830),(1127,968391031765778567),(1128,118207634554904),(1129,599232499111764944048062873734),(1130,38689795484596856280178713),(1131,15369625702),(1132,3837386685927263756335),(1133,128107534688406),(1134,2914864813214439620625),(1135,1121530462130905270),(1136,599232499111764944048062873743),(1137,76473745654669620723523789),(1138,6825871830151607074863),(1139,100615448510550),(1140,824243403734728790),(1141,427877702755115056),(1142,873799495061913738),(1143,117661636624479),(1144,100615448510488),(1145,1135040155125456986),(1146,4722875446807444717585),(1147,16913350779),(1148,1135039056150757441),(1149,9187577560622266253494),(1150,1089970077414260850),(1151,73450730012249808406995078),(1152,1080962878159519856),(1153,837768498281513018),(1154,103366643761291),(1155,36876591452328370083913778),(1156,133055739748507),(1157,4353895520541424082966),(1158,9335169527061367193780),(1159,98967590600768),(1160,96217066496064),(1161,1099011915244781735),(1162,11744886848),(1163,9335151511563211866284),(1164,102814740168768),(1165,117655462371392),(1166,15503638591),(1167,1035945567341568064),(1168,11744919616),(1169,15772074047),(1170,102816753819818),(1171,1139513522210095274),(1172,32342566113845914739662862),(1173,76473487157030168680571050),(1174,121510397894802),(1175,9003105604190109843602),(1176,4501492001574866247722),(1177,94018580168843),(1178,118209245298823),(1179,833262149740863630),(1180,69823066965553753801965702),(1181,950362337122140307),(1182,842270998598467727),(1183,1099011912761753775),(1184,126456051843135),(1185,96217066496016),(1186,75264598433583814246269132),(1187,12214329372),(1188,73147945028910507017592978),(1189,12214329360),(1190,12214550591),(1191,128655075131455),(1192,968374534997622918),(1193,56523739179596072250032191),(1194,138550679928895),(1195,16913244361),(1196,968374537145409671),(1197,1099011912359174291),(1198,1139542662825058485),(1199,9187564045973885362352),(1200,9335115476166841483452),(1201,4722911481652583194686),(1202,74962293209714411527602344),(1203,8892357585203820658882),(1204,302093037140544497380322107442),(1205,517971138665267270),(1206,599232500218713724553526886600),(1207,1134975281925677083),(1208,9150242661980829327447),(1209,7158165463545855164550),(1210,4908912641489139218137072927146134),(1211,134704335896755),(1212,1103483076057931942),(1213,6752183951195412414550),(1214,70428415467721786926940354),(1215,1094503367748239538),(1216,968376736503939206),(1217,4722875449006535221265),(1218,1121514518809747640),(1219,35667554911710304667295782),(1220,12214452287),(1221,3948013104425213616154),(1222,56523739179593322934091839),(1223,58639839069350577686372486),(1224,117659958689855),(1225,508942495712141337),(1226,4612235521359776063548),(1227,4501415429385480650778),(1228,4501419935184466886730),(1229,481939042305916970),(1230,292760367212609550),(1231,62126769504303),(1232,1121529362552316105),(1233,128657693171867),(1234,73146875099735434166681735),(1235,4612235521359776063517),(1236,102264648876167),(1237,16174759999),(1238,103916131229846),(1239,9298194954321929101383),(1240,69521204589668203077222534),(1241,101167351849095),(1242,75264635363083714307678375),(1243,1094498966211616915),(1244,133602945056915),(1245,75264635363083714307678358),(1246,34155954825249061610192959),(1247,465521978879489530049099808910),(1248,1121530463808970936),(1249,7158165463547801387146),(1250,103366643605651),(1251,4501523517975896342554),(1252,1135039055748030576),(1253,9335151500564874297516),(1254,1116991675178483832),(1255,9297667978736748199984),(1256,8633923006042299809964),(1257,76171477315281164759933111),(1258,36573806464478319221088278),(1259,4612194984014454849553),(1260,4787228084062333391904306187575434),(1261,124806650757288),(1262,8412557571359201657000),(1263,9335174031210079256727),(1264,1135041812513841332),(1265,1089984367172657233),(1266,9298249016208954138736),(1267,15705333935),(1268,391858252256108566),(1269,4612194984015327404061),(1270,1094477526137757831),(1271,76473708765672976156090523),(1272,4612194984014454988817),(1273,4464630029828476837910),(1274,7674777890850203615367),(1275,9298262511619103187123),(1276,626472622208523650349258932401),(1277,968376736571383955),(1278,1040432681274720431),(1279,69823878640316744065187990),(1280,1139513522210095258),(1281,1053941280395296874),(1282,1026919682631098536),(1283,68915745411550324989280394),(1284,927840490828922958),(1285,8486430115490425069607),(1286,851247403742085146),(1287,4243233079294843084879),(1288,481917598943272974),(1289,569508637365048019613859307578),(1290,1139547611231748280),(1291,1089984367172116495),(1292,133056343490679),(1293,468430990793433135),(1294,8633913996085943459883),(1295,1035926881885814886),(1296,9150620988537844391975),(1297,7158165463547801428106),(1298,133055269232695),(1299,16711983320),(1300,4722911480553876947000),(1301,136355549028417),(1302,138555110088899),(1303,1099011913835569335),(1304,124806113878154),(1305,3468402267055859392538),(1306,6863017558368784269427),(1307,9003105611338009460948),(1308,117659489140822),(1309,4612194984015260246045),(1310,576525629798441019),(1311,8412706208291061620930),(1312,76473745654671820283650242),(1313,1139547611231649980),(1314,576525630670880827),(1315,2398355985748178894873),(1316,563012080190840879),(1317,138551150149809),(1318,16913416315),(1319,136355683942519),(1320,31132754719893764046184465),(1321,9335174031210683621558),(1322,8929061902373466005673),(1323,680106771759169623),(1324,1089998668676251814),(1325,32342234076958386618327066),(1326,138554707361915),(1327,927810247950082109),(1328,1121515067961442473),(1329,623997044361407791257462661287),(1330,139104060121269),(1331,8634098644228005576842),(1332,9335174029561348661427),(1333,9335147005214604058805),(1334,936862535235256395),(1335,4501528034769931788338),(1336,103916131229862),(1337,9298226469077651898522),(1338,9187568541327712297144),(1339,126458199982199),(1340,11677458456),(1341,9335174031210079502548),(1342,16242262139),(1343,896279553872953431),(1344,544997681681326127),(1345,1089999766509543502),(1346,128656685883470),(1347,355820107844632593),(1348,113253993013263),(1349,783706608773414975),(1350,73148498516796158119698478),(1351,1135039055009423421),(1352,113254932635675),(1353,16241868923),(1354,8966158054153451397289),(1355,8966081488009433268358),(1356,569521333742904006832356163752),(1357,76171181649373509183799343),(1358,76472970648196653763477643),(1359,56523849801464234482458638),(1360,1135043453592805437),(1361,1139547609419653304),(1362,1117025762320244814),(1363,9335147005211651268781),(1364,35738222026768),(1365,4464575972337149952047),(1366,131957099815024),(1367,126456924520550),(1368,138554572234864),(1369,8855491110951476633678),(1370,576496490458251311),(1371,7158178965549248299142),(1372,8855473044873370263623),(1373,9187573055923462537397),(1374,1139540461855793340),(1375,9335174031211085889705),(1376,4243233078744013488178),(1377,8255266880),(1378,74960116007477667930046526),(1379,8255332416),(1380,977390528264626263),(1381,1026919682966642856),(1382,126456051982451),(1383,1089999767046414422),(1384,69521167673662056447795350),(1385,74961887138106424339185726),(1386,5030631862444568640833098671931448),(1387,136351656632410),(1388,136355146326136),(1389,128658296496230),(1390,1094498966950027442),(1391,1117019163908300858),(1392,8855491099955487432747),(1393,1053968764628787306),(1394,1117024661198004336),(1395,126456051982360),(1396,16241352728),(1397,102266796204086),(1398,1139547609419407541),(1399,1135033564296872055),(1400,113255737843727),(1401,626472924476817994559859818664),(1402,1080992565912625264),(1403,8965959893569615552647),(1404,136355684073591),(1405,1135040163111460976),(1406,136347428741136),(1407,1117024656970113136),(1408,9298212957725321977899),(1409,1117025764601946224),(1410,1080990362393010288),(1411,1090003066655006832),(1412,1089997567486255182),(1413,1040450275608486038),(1414,569521333595312034896233693334),(1415,113262180917326),(1416,76473745663680668939780263),(1417,1135024762096869462),(1418,126459206115447),(1419,1053968771004162154),(1420,102264984453255),(1421,8855000164164052926524),(1422,1080990368768385136),(1423,8523269561548874596490),(1424,136354877857882),(1425,1117021358435156071),(1426,7784949388054045876253),(1427,1117005965338992655),(1428,481939042305957930),(1429,463901001410535438),(1430,338961118958647031872880087476010568351804),(1431,76472675504760985486155824),(1432,12483256336),(1433,134156727894211),(1434,4612231016111888195632),(1435,8929287110393790283914),(1436,102262970753082),(1437,569488085626128081716771414038),(1438,4169428079254035374094),(1439,1053959968669909081),(1440,126450682781723),(1441,7158178974346951868550),(1442,968376736504209471),(1443,126456320450662),(1444,3948017612972643278877),(1445,3947959048583220944913),(1446,544997681681260569),(1447,73450729886136376067539078),(1448,69521167570066619963170950),(1449,131953073193023),(1450,623996742166607659126263726214),(1451,8966171588593846730898),(1452,601708380223371392073786867851),(1453,58639839069354975732777094),(1454,8929287092249566199872),(1455,8966135550998922846354),(1456,133054732394574),(1457,102814740168732),(1458,837749804301860987),(1459,12483256384),(1460,131953878589552),(1461,1099011914171326642),(1462,968376736504135827),(1463,842273747041992851),(1464,133056611442752),(1465,69521167669158457826787462),(1466,74961887160654662267519095),(1467,968374536943911051),(1468,932345739924947091),(1469,136351925100664),(1470,1116995522328051832)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576914,get4 s2576914 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576914 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c25bfc2190add 0x26c614f820b0546 0x223415c8b7f0b4d 0x26c64d888c696ff) (w 0xee25c0c64b0bf9 0x15125c1c15d0f7a 0x1e2c5ad4b8586f2 0x2e1e05188388f17)) (q (w 0x227a3b8c06b0ee1 0x247c29d489f82d6 0x2e261bf8710923f 0x150c29088ad0a91) (w 0x19c4db48ad8a8a 0x137c20b84ce936f 0x2e2e30b841e882f 0x7bc0d6c5dd0359))) (q (q (w 0x2e3616b885e8bbb 0x2e365c683870c41 0x27d24e5c8571395 0x189c180861f1346) (w 0x1c124fac00908b6 0x6340c883fb03a6 0xdcc01288ec83a7 0x6cc218843307f6)) (q (w 0xbfc17d86ed03a6 0x1d243a2858513ea 0x18b45c6800906fa 0x15f425b80dd0aea) (w 0x1b9c02b80c30706 0x74e12586210006 0x1ec415387190f5d 0x1f543948909053e)))) (q (q (q (w 0xb2451380290442 0x74c04182d7058e 0x23a20e9c005171a 0x74c001862100ae) (w 0x8c47446e78496 0x1b9c04182d70592 0x74e00181d30496 0x27b2373c67511d5)) (q (w 0xce439e470593a6 0x160c3dc88ee91d3 0x3743a0847503a6 0x210a475c24b0c42) (w 0x1a743cf82c9052a 0x2b844ce48438012 0x20cc0658b0c91df 0x56c382872904f2))) (q (q (w 0xe2c2fe87d513da 0x23ac04181d300ae 0x27d63ea85fc933b 0xbd42b44b0d91d6) (w 0x1ca44fa4b8d8b12 0x26741c680cf00aa 0x26760fc88eb0106 0x14467829f0e05)) (q (w 0x144708b0c8e07 0x7ca467c8eb0106 0x17f44a487250bfe 0x1c6c00284490876) (w 0x23ac041870303a6 0x17fe46780dd0dc2 0x1a414c0051051 0x9e40a881b7126e))))) (q (q (q (q (w 0x2c342ff89c312b2 0xc4ce88290bfa 0x20c0e98009000a 0x1db458645ff91d6) (w 0xc6438a80570e06 0x23ac04181f90bfe 0x8241b487828bff 0x163417a856c919f)) (q (w 0x1c6c5a6872491c3 0x267a4cec0dd03a6 0x267406c49f58326 0x210c1c188e10412) (w 0x2c324cec8eb0106 0x267406780550e52 0x26762ff88eb0106 0x17fc4ce83830e29))) (q (q (w 0x23b4370876a933b 0x2c344a480dd070a 0x17fc4ce88290bfa 0x1400184490876) (w 0x17fe47580830012 0x9e406583c7000d 0x27b4394876d0e0a 0x23ac04181d3161a)) (q (w 0x267617a8476878f 0x1ce45c7c13b0e76 0x64c06e820901b2 0x210c0fc83c71366) (w 0xf1c02a88eb0106 0xdf438a43c783f2 0x184c17a88f29087 0x15cc40984b48c27)))) (q (q (q (w 0x27bc34a82f50ade 0x10ec34e813f0f3e 0xfc234ac71b0012 0x1e7c1b682cd0c26) (w 0x83c144829f0742 0xdfc01582210d2a 0x1d2c07780ed01d2 0x9e40c981510366)) (q (w 0x252406e88ed0322 0x20a438d85fd161a 0x10ec42183c70e06 0x240028003088a) (w 0x17fc475808303a6 0x2c7a0e9c5ff06f2 0x20c00480030762 0xb4414f822901aa))) (q (q (w 0x74c3af800510be 0x74e0e9837b11d6 0x70a1d8c6750355 0x2d7c06143c7820a) (w 0x18841c181f900ee 0x2d3c06143f18496 0x18841f881d30716 0xd1443d43f18496)) (q (w 0x184e1e28b6a8bff 0x1eba34ac08107e1 0x187c180475f8782 0x57414c83b89027) (w 0x2dc0ed89169087 0x1d1429b48eb8c3e 0x14c429484af0a5e 0xebc18088eb0dce)))))) (q (q (q (q (q (w 0x1c4437082bd02aa 0x195c1c5838304fa 0xfc4c080dd0df2 0x210c4bd80530bfa) (w 0x1a540e9824b07e2 0xbfc41b82c882ab 0x172c26242bd85fa 0x66c0f646578a6a)) (q (w 0x130241bc49d0cee 0x20dc1c985310b96 0xbec13283610cae 0x1a0416386dd05ae) (w 0xe2c0aa80d90dc2 0x260401f8033057a 0x210c4bd80530bfa 0x1be412581d30876))) (q (q (w 0x55606e83f10d2a 0x55415ec38303f1 0x1b7c554846c82ab 0x10ec1c6865503de) (w 0x66c37245cb8892 0xb3416b871b0e4a 0x3741f888e1171a 0x66c2e5465782aa)) (q (w 0xc042f789450e36 0xa644bd829511c2 0x82406e824b118e 0x195c164822d11b6) (w 0x1a541f881d302aa 0x1c6c5a680d88b97 0x1c6a36ec2d705aa 0x82446d89450ba6)))) (q (q (q (w 0x1b8436e82c9045a 0x112421d83850e4a 0xfc4463829511c2 0x55406e81d30d2a) (w 0x195c16445cb8b96 0xfc42e58603045a 0x5560aa81d30d2a 0x1ef21f8c1591071)) (q (w 0x2dcc16445cb8716 0x1a5601682428caf 0x204a36ec2d7144d 0x1682372c45b0c4e) (w 0x1a4e2cd85990d26 0x20e60ff81fb0589 0x2b405481a712e5 0x3745a6873e8153))) (q (q (w 0x71455a40ad8716 0x160c05687488e7f 0x22ca056c24b0e82 0x22ce37682dd05fe) (w 0x2a7445985ff0dc9 0x23425b87450b0a 0x18b40e980dd0186 0x15f42a887490aea)) (q (w 0x2b412580530706 0x22c5bc85d6815b 0x239c0e986110186 0x17f2056c24b015a) (w 0xb2c388827b00ce 0x2040e985cb0716 0x2b404081d30c9e 0x26041c588d284f7))))) (q (q (q (q (w 0x20413d800b00a6 0x2b60aa81d3015a 0x1a40c881350bf9 0x231c4d8806b0f7a) (w 0x55405686210102 0x5561be80ad83a6 0x188213dc19b0d15 0x8dc11645cb82aa)) (q (w 0x149417a85288bff 0x36442d8b8f0dce 0x1ef423389b10eda 0x231c1bf870f1712) (w 0x1a7416a81d30102 0xc0415981e70e2a 0x3740aa85cb0f62 0xbd42b94467815a))) (q (q (w 0x1d0c292468b8b26 0x1492372c565096a 0x1aba35fc4b50d7e 0x13d423b80f7171e) (w 0x1afc17a858b0a52 0x8dc1ff871b0336 0xbec39282c9045a 0x3744d88b4f075e)) (q (w 0xde41bf8b890f7a 0x74c04088c7015a 0x119e23381550b96 0x79c16487150d39) (w 0xa2c144822d0102 0x5542e582b308ce 0xe1c056c1d3015a 0x11ca144c62102ab)))) (q (q (q (w 0x2acc3724467933a 0xbd446585288b97 0x1b7c23345cb8b96 0x1c9406e819b0d5f) (w 0xa243d8871b11c2 0x24e40c846bf82aa 0x1922373c5fd0dcb 0x19264c0815b011a)) (q (w 0x172e470843b0b95 0x17f4005806b0dc9 0xb1c48482a5053e 0x20405681d305f6) (w 0x1b9635f828902aa 0x119c1c086490b95 0x1b94386871d01ba 0x87c30f868b03a6))) (q (q (w 0x79c04082fb0592 0x1c5405682890566 0x12e20aac1550d7e 0x2b20e9c4b505ea) (w 0xbfc0aa828986f6 0x172e3b5818e82ab 0x204233860b0282 0x10ec310815511c2)) (q (w 0x2b406e82890892 0x1c4a056c0ad070e 0xb120aac6f7054e 0x9d613a86cb054e) (w 0x189a144c4d11135 0x852268c2830fea 0xb5c16a859f0abe 0x1afe16b88388c17))))))) (q (q (q (q (q (q (w 0xfba372c21b0c3d 0x111619c84450876 0x141a302c6050ded 0x1d0e28f846b1196) (w 0x4c38e489b8a32 0x238238ec009001e 0xbd42c548b38dbe 0x2384559836305eb)) (q (w 0x23ae2ef81d291a7 0x1fba17ac2f50ad5 0x2382479c0dd015a 0xe2c3fd49398d4a) (w 0x2516224843b06fa 0x25ce28c8aab0b49 0x27942d7881d0b1d 0x12f21dec709077a))) (q (q (w 0x26540ea8a8f088a 0x3721dec441077a 0x1e43b744458e8a 0x163417583bc8e13) (w 0x11921dec4c10b72 0x110436c8485134e 0x6960d287f68db3 0x3dc5438a91035d)) (q (w 0xdfc0d2476f8396 0x37423381a59166 0x1b7c3a448f391e6 0x1fbc4a288f2933b) (w 0x120a4f2c0ad01ba 0x25cc27f46d98db2 0x1c8c0ea88b492e7 0x10ec0e987250d16)))) (q (q (q (w 0x27be06e80ad0892 0x2b428782f70a19 0x125417b84969553 0x2ace39c80dc85ef) (w 0x145c25687450a31 0x2b455981950a22 0x17223a2c5ef01ba 0x1d1428f8485032a)) (q (w 0xe0c1c5873b01b2 0x374056843b06fa 0x17bc4ab89ef04ce 0xdf440e87488e8b) (w 0x186425b83830afa 0x92c3a287b10aea 0x18664f789e501ba 0x2e405981a10d0d))) (q (q (w 0xd041ac83768e8b 0x684217861f016a 0xffc46f88fb0e3a 0xbec17786410eaa) (w 0x27be1df80ad0e8a 0xbdc559c1c51169 0x27bc3d88a431552 0x279406e84490876)) (q (w 0xe1c15e42f78c32 0x2b417d88fb13df 0xbdc30c89e5077e 0xb6c4f786e89553) (w 0xbdc55487b10602 0xbde4f28619077e 0x119c39181950349 0x6962f780dd015a))))) (q (q (q (q (w 0x11b4292873d0a61 0x11ac39e85188c33 0x1ec431049ef8a1a 0x3720d2c9e5034a) (w 0x172425545df8bbe 0x1412554c43b08ca 0x2aa42ef84850b92 0x20422efc0dd0876)) (q (w 0x100c28f84ad0776 0xe2c2ef8193032a 0xba406e84410876 0xbdc4d088130bde) (w 0x27943a281a50d4e 0x69217bc2fb015a 0x11d40ca899d06fa 0x37405682f70c56))) (q (q (w 0x14da17bc24b0bde 0x12bc297853113d6 0x18ac0ca89448bbf 0x69406e8741015a) (w 0x6964f282f70f62 0x7543d5837b1271 0x85434581d3054a 0x1c7438a86210c3e)) (q (w 0x69412e82f905d2 0x1abc47041d381ba 0x3740cb81d30516 0x694056872305ea) (w 0x234c1c841d38e36 0xffc3db833711c2 0x1a2c15282af0f96 0x9fc21d861f042a)))) (q (q (q (w 0x97417c871d0e2a 0x97631081d3034a 0xefc34588d30839 0x211c11d83ff0776) (w 0xbe40e9825d0516 0x694220843b05d2 0xa543e541d38c42 0x23aa12ec2d70ffa)) (q (w 0x1c8c39280dd032a 0x237c52142f5815a 0x1e2421a42f7877e 0x2b438f83c911be) (w 0xbd434588b3034a 0x1c9423380dd032a 0x1c5431088f305ae 0x74c05687230e3a))) (q (q (w 0xa1c1de85b683a7 0x1b6217ac1a503a6 0x10ec3f782f50b9a 0x6921c8c0ad0892) (w 0x1fbc36f43bd85fa 0xa54389441d815a 0x69414186270d3a 0x235a220c1d30d4e)) (q (w 0x9fc220859f0d26 0x11060d281d3050e 0x11dc24282eb08c9 0x1fbc17a8391083a) (w 0x74c2208387015a 0xa0c13a42f581ba 0xef417a81d3050e 0x126a13ac1a505fe)))))) (q (q (q (q (q (w 0x167c2cd84790f72 0x69414382750c4e 0x9d606e81d30d4e 0x2b431581970e71) (w 0x1d2412584750282 0x3740e981a5050e 0x9d612582750b06 0xbd6045808d09b9)) (q (w 0xa140aa838703a5 0x1a9c5138627050e 0x6940e9827505ae 0x1d2422284b682ab) (w 0x15f40d281d3050e 0xe4612581550aea 0xe442c2861f0991 0x9d40aa862d0aa2))) (q (q (w 0x74c1418287050a 0xb120aac1a50496 0x156c10a41a58466 0x4c46041d38b36) (w 0x7b2125c20103fe 0x23543fb4275838a 0x10ec392872311c2 0x3741bc80ad0892)) (q (w 0x552056c155070a 0x262056c0ad0706 0xf6c28b40dd80ae 0xe46056844a82ab) (w 0x16e21dec6ad0a11 0x164a20ec453089a 0x10ee2d985731156 0x93a220c96f0b25)))) (q (q (q (w 0x2074298444584b2 0x14a42978537095e 0x119e58d858a8893 0x11e6011801f0591) (w 0x153221dc4410875 0x12c429f85451476 0x1fbc0f744418a8e 0x113422785b68bdf)) (q (w 0x18861ed8756889b 0x18ae2b883d70ad1 0x14ec24a8141060d 0xc1e2b684730ae2) (w 0x18b628483e50a85 0x8b2345c0ad0cb5 0x2042fe82c908f2 0x14443e385888d27))) (q (q (w 0x1abe04388aa8d4f 0x119a36cc0ad0fc1 0x16c236fc53f039a 0x1fc45f415582aa) (w 0xdec59287aa8e27 0x15941748957096a 0xdc3c34715815a 0x2a1c232471b815a)) (q (w 0x1c7612380f70db2 0x1c8e07b8a8708ed 0x1c74392c79b097d 0x2d24258471d815a) (w 0x2a1a39cc71d0a8a 0x1c8c29f474181ee 0x1eac14787390b16 0x1ecc38a82e906f6))))) (q (q (q (q (w 0x2b44ab81a906fe 0xf941c8471586f2 0x107e056841e8e47 0x2e2a39cc82d058d) (w 0xf9428847498352 0x1ee61a1887a8f13 0x1f8638a844d0e35 0x2b401b844d0895)) (q (w 0xf6c46584828fef 0x6a432f8ae51136 0xe2438e87b28ffb 0x204163828f0882) (w 0x2b40d482e90ffa 0xff634083fc8e3b 0xc1a340c0ad100d 0xc1e38a87e10e3a))) (q (q (w 0x255c3498b190459 0x150a38ec0810592 0x17ca3f0c54b07ae 0x1f4c14c87f70e3a) (w 0x185c18381f90c76 0xba436f87150352 0x11343a443078e2a 0xff2226c715015a)) (q (w 0x1c3438e47f7905a 0x6a422683810be6 0x2b43a44307860e 0x138e271856a889b) (w 0x29242d68b490981 0x1a9426044e389c6 0x7342718089097e 0x1ecc17483810882)))) (q (q (q (w 0x2b438a81a90712 0x15a41f2850c89c7 0x168c1f285168e93 0xba44ab8b2c8ffb) (w 0x138c38a81a90c2e 0x18b2403c307144e 0x1c2438e8807039a 0x1136271844d0352)) (q (w 0x151a271ca270ded 0x1134316c44f08a2 0xca41d9444d8e2a 0xf9428c432987fe) (w 0xca416246f78b4a 0xabe15282af0653 0x1c5417483810dbd 0x1cbc27146df889a))) (q (q (w 0x6a430b82e912ae 0x73438a858d089e 0xc1c22686df0a7e 0xba41c0843a860f) (w 0x1f1c28f443b860e 0x185c01b87090e3a 0x16ac2dc84570352 0x1c54183854d0876)) (q (w 0x1692183c2fb015a 0x13c595443b87ae 0x113e3c48588889b 0x72c36fc0f7035d) (w 0x14ec54884b50ad6 0xdc3ab87248e2b 0x2044604725815a 0x20da397c709058e)))))))) (q (q (q (q (q (q (q (w 0x1e262d4847b0276 0xf5c3588a870905 0x2b40d487b30f12 0x1dbc23b46b18fc2) (w 0x1c9429f84b90b16 0x1cbc14786b10edf 0x1c54174837b03f2 0x2b40d4837f0f66)) (q (w 0xe243158a448f13 0x6a42b587150f66 0x1a2c0aa4715815a 0xb24040876f15ae) (w 0xe2410f828f0f66 0x2b40d4867107fa 0x1634474847682ab 0x1c942c8853f0b12))) (q (q (w 0x1dbe1eb84c48e4b 0x17743e3c6770396 0x201e2f981a9006e 0x2c84171c0ad05c5) (w 0x8840548653010e 0x17cc35880810592 0x7e4397828f0e4a 0x6a4338871502aa)) (q (w 0xbbc17487890e12 0x6a4311861f05da 0x2c8c2d14155860e 0x14ec22a85708ca7) (w 0x16c40448a5a8d63 0x1c560568455098a 0x2b438a879b0961 0x164422a853e8e4b)))) (q (q (q (w 0x1c94147872e8f13 0x6a4174837b03f2 0x19bc51585468e4b 0x1ac43c487250cdf) (w 0x2b4562415582aa 0x230403183b88e4b 0x10ec2db472f858e 0x20460568a3c8877)) (q (w 0x55440883790cdd 0x10e420c88069023 0x2243b78b40900f 0x17cc3f08081100e) (w 0x1f1a3b7c1550702 0x1dbc40847c78352 0x1ecc44084988edf 0xdc1bc83850b1a))) (q (q (w 0xfaa403c0ad0352 0x1e2440348118396 0x5543b785910a7e 0x1dbe58a859e82ab) (w 0x23ea403c08310b1 0x236c0fc83b50306 0x289c320861f067a 0x554409c3bf07fe)) (q (w 0xd645324837860e 0x236c04083250342 0xffc513861f10b3 0x20dc32083bf0eaa) (w 0x7e20aac30702aa 0x8241d9883787fa 0x20dc397487b8416 0x20de16a861e8e5f))))) (q (q (q (q (w 0x5540d486238c46 0x1d5c2cc4155860e 0x17942a343078ace 0x1afe35f8a2c8bcb) (w 0x6a40aa81e70495 0x174456941558566 0x153244dc0ad1103 0x199633285bf08aa)) (q (w 0x2b7c1bf85e70ead 0x22ce292852f06f6 0x56c3c648c18cca 0xdfc44d878d8eda) (w 0x554460837b03f2 0x1eaa469c8f70cca 0x255c46982a506f6 0xdfc3c6888091a7))) (q (q (w 0xaa4460837b03f2 0x23dc332815511a6 0x177c29042a9815a 0x19942f78ac48bbf) (w 0x2a045504881815a 0x11ba460ca8f1122 0x235637188d393ae 0x153429d85470a8a)) (q (w 0x22062e888811182 0x1c3442f864916a9 0x36417888f71102 0xba40aa85df0712) (w 0x220615482fb12ae 0x26244a7868112a9 0x112a460c6650bde 0x230444888d783c2)))) (q (q (q (w 0x2246056866505d2 0x15142a187bf08dd 0x153429d854b0a8e 0xe3409885f31122) (w 0x4c43c647bf8cca 0x1f4c14787be8263 0xbc447b888103f2 0xba40aa82a90bbe)) (q (w 0x1e3652f85728553 0xa9431d82d10f69 0x141a154c9570552 0xe1438e87b31502) (w 0x1eac14c80ad02aa 0x14841c0895705f6 0xa943d247b582aa 0x14d43da85308f4b))) (q (q (w 0x1ed6154837902aa 0x1c1e3948707169d 0x199444d87bf8102 0x129a3e9c2fb070a) (w 0x153409e84430ba6 0x1f4c2058ab10b7e 0xe1406c83790cca 0x255c15483810f6a)) (q (w 0xf5c4a6844a8553 0x7e43d285890262 0x14a4332895706f6 0xaa447b859102aa) (w 0x78c44a4131815a 0xba409884668f6b 0x14fc2c984b903aa 0x1ed406c41318552)))))) (q (q (q (q (q (w 0x4c41bc858d070a 0x164c25c853f03aa 0x4c64ab86650552 0x14a4292865b0a5d) (w 0x1f02154c0ad11ee 0x23ec1d784678f8a 0x1f16453828f05ae 0x1f2c47b80ad03f2)) (q (w 0xdfc47b85d10d4e 0x24438346a7815a 0x229c353815b0f82 0x1f2c14782a906fe) (w 0x55416b837b03f2 0x1a9e4ab813105d2 0x11bc123804f04e1 0x1c1e056853b0a8a))) (q (q (w 0x14fa3e2c0ad0f89 0x119a3e9c59308a2 0x1a9c3e987c502b6 0x55417482a9114e) (w 0x1f2c14781f911ee 0x2b4098895706f6 0x14ec3c689948553 0x1b8c0a4846e8d4f)) (q (w 0x269c0a484648f1b 0x10c07986a70f1a 0x25404883b90736 0xb1416383bb065e) (w 0x526371884d0652 0x12d42b5881d0ad9 0x1a042a243298a76 0x121a197c6e3100a)))) (q (q (q (w 0x12c425684c11326 0xca4147862d065e 0x264c25341498292 0xca62a685b90a3e) (w 0x19244bd41498292 0x522197c2b30102 0x21342ef832f0ba2 0x3641c482d70e12)) (q (w 0x255c0aa82e90712 0x98c154844511ee 0x4c416b82af05e2 0x162c4f5858c8293) (w 0x98e2c984b90a7e 0x52615482e90292 0x23dc05684670bbd 0xebc1e187cb051e))) (q (q (w 0x98c3e582d709c6 0x255c0aa82e90292 0xde40a4c2a90262 0x1d243b1856c84c7) (w 0x1422154c0ad0a76 0xabe2378543089a 0x12f4232804f0d69 0xaa41578805095a)) (q (w 0x1c72154c62d0dc6 0x201429f42af8f7e 0x18b4154840b0972 0xabc2e883290dc6) (w 0xe14079895701b2 0x98c27183ad06be 0xa6414b82f104c2 0x5241c087cb0f4a))))) (q (q (q (q (w 0x255c09882d7144e 0x5262fd86a08263 0x1ca2131c0ad0e71 0xb8214bc0d50106) (w 0x1e7c2fd42a9815a 0x3340c542af8772 0x6fa170c15b1016 0x23e42a643298d5e)) (q (w 0x41405043ad8c5a 0xce44f744678386 0xb7e0cb82de8bbf 0x18b62d280c10a31) (w 0x20aa353c33905bd 0xba4397852f0ce2 0x20dc17682ef0a52 0x14c2357c0ad0a56))) (q (q (w 0x14b406083790d4e 0xf6c1c287b30702 0x1484283853508aa 0x21641ff46a7815a) (w 0xefc38ec6410ea6 0x14ac41b861f0d4e 0x55409885250d5e 0x1abe46b850c8d4f)) (q (w 0x18cc357472f815a 0x2b4542853b0d62 0x150422a83068c67 0x11ea183c5870b3e) (w 0x134c32346af8b92 0xb24110875709be 0x5f40a68073076a 0x7e435780c108e2)))) (q (q (q (w 0x1d5c2a2417d8e12 0x11da0bec17d0c8f 0x5f60be853f0d76 0x5f42a585c90905) (w 0xc1c41b861f0d5a 0x17cc04e86330262 0x1a9c1bf85d106f6 0x1b3c131417d815a)) (q (w 0x15142a182470182 0x120c59386a28d5f 0x1ab435784551442 0x1e24351c4370be6) (w 0x20dc04e863302fa 0x17441bd85f3060e 0x2b409882e906fe 0x142422a875682fb))) (q (q (w 0x5f4288851d0a2e 0xdfc2e8837b0be6 0xf6c183417d8c66 0x264c2d643078b3e) (w 0x1262357c545093e 0x1d5c29f858d1326 0x2b41c4809d0d5e 0xe242e8866f07b6)) (q (w 0x16c456c865a8d5f 0xff414786af0b22 0xbbc1748307106e 0x17440be863305da) (w 0xc1e05681310712 0x105412388370fed 0xc1c28885130a2e 0x4c417682ef05d2))))))) (q (q (q (q (q (q (w 0x263a183c0ad0c66 0x1e7c15784d3011a 0x11f2157c2350766 0x11da1fec5ad0b9a) (w 0xff43ab858d0b9a 0xff4323853e87fb 0x18cc0be866f0d5a 0x14621fec3070be6)) (q (w 0x14542e6c5090bbe 0x5f41fe85df8a3a 0x20b415743fd860e 0xbbc17481e10a82) (w 0xabe05682470886 0xbec15785cd0a39 0x253c4a685d11282 0x5f418381f907fa))) (q (q (w 0x5f635381310c66 0xabe0568ad90895 0x15a419c8a0b05bd 0x14ec2b8850d0ada) (w 0x11fa16fc66f0be6 0x1fea183c5a514a2 0xde41c2866f0d5a 0x1b8c46e43fd82fa)) (q (w 0x150c060844b88de 0xe1404e82df07fa 0x2b40be838106f2 0x5f41c083790bbe) (w 0x5f60be83850ba2 0xb7e24f84150931 0x2bca1fec2d71025 0xff40be45df93b6)))) (q (q (q (w 0x1c7430f43fd8262 0xc9418983bf05ae 0xff6098817d07fa 0x14d429084551165) (w 0x91c416887a8c67 0x191e05685250a5e 0x2b41c4899f0f65 0x1a9c56f8ad48d4f)) (q (w 0x123c0cd86470776 0x14c429a852108aa 0xba4311861f0c66 0x14a433881310a56) (w 0x201c428463382aa 0x187c41b88670bc2 0x210c3b6831909a6 0x2b420a865a89a7))) (q (q (w 0xa5c386832e8c8f 0x134c18981f9106e 0x18ce31983fd0262 0xf6433803d0bc1) (w 0xde429883390c31 0x14d429083810a5a 0xcba30cc1550c66 0x187c41b870d100e)) (q (w 0x186409884d30626 0x1e5430f44d387fa 0x55429583bf0c46 0x186609884d307fa) (w 0x75c0ec82e113b5 0x1cdc14b80a5007a 0xb861df8a2f0532 0x202c32088010319))))) (q (q (q (q (w 0x28bc17081f9154e 0x18641df873702b6 0xb8609883fd09a6 0xe145578aab09dd) (w 0x115431085590702 0x1d64266853903c2 0x534004800f0026 0x157c10081ff0772)) (q (w 0x148c35f83b3077e 0x8040ff85530a9e 0x25b20aac15505c2 0xb860aa87ab0f4a) (w 0xff61ed83e10b75 0xff428d83d50a39 0xad605682b487fb 0xae2172c0ad05c9))) (q (q (w 0x2b415d42b9815a 0xade05682b68577 0x9b2173c0ad05cd 0x2b4137426d815a) (w 0x9ae056826a84df 0x1bc2138c0ad04e1 0x2b438b44d3815a 0x188605688268c33)) (q (w 0x1fe2311c0ad1031 0x2b404e4633815a 0x196e056879a813b 0x1eca353c0ad1489) (w 0x2b451946ad815a 0x1aee05687868d5f 0x1d8a210c0ad0841 0x2b43ad46bf815a)))) (q (q (q (w 0x19a605686688d9f 0x2cea378c0ad10a9 0x2b43bf4717815a 0x1ce60568b7e8e3b) (w 0x23f2056c0ad0ba9 0x1d54201843102da 0xdb41b782150792 0xb822eac55d0b3a)) (q (w 0xb5c3d8886510c6 0x1d4e2ae859d0b02 0x17561e485d50859 0x285c1948a110a65) (w 0x4e407488fd0222 0x5c443b84250742 0xd042c7866707fe 0xba430f82fb05fa))) (q (q (w 0xde42d7837d0ade 0x11442de837f0a02 0xca62ce855d0a92 0x163c10c824704e1) (w 0xe743d88581142e 0xde42d7837d0ade 0xdfc280837b0b4e 0x29041d0439d8652)) (q (w 0x17523adc71f12ce 0x1bb22eac20b05b6 0x17544b3875b11c6 0x11442de8329073a) (w 0xca62ce855d0a92 0x8541cec2011665 0x18bc39a83bf06da 0x1614228853c8ec7)))))) (q (q (q (q (q (w 0x142403a82b68eff 0x147c22885088f0f 0x124422884a68f1b 0x16ac22885428f2b) (w 0x1e9638786e88f37 0x1ece2d084510a81 0x1efe2b084510a71 0xae23e2c2eb0db1)) (q (w 0x1fe621c87f780ea 0x14843e2c2470f89 0xa3c28487590fa6 0x10e415c82b500ea) (w 0x12c4228853b0a8a 0x1dfc0fc8451123e 0x10f45808124900b 0x201c44e8758900f))) (q (q (w 0x4ec3fc851f1706 0x20142a689af090a 0x20163bf81f9059a 0x11442b9804f0909) (w 0x3643ca88051512 0xb5c1bd837d06fe 0x3661bc82dd0ec6 0xa2c38f87630f7d)) (q (w 0x36418080d9144e 0x15cc228853a81b3 0x36416d83008ec7 0x36416d83c10e32) (w 0x1e6431d40d98652 0x1bd41d047198872 0x236419b84050deb 0x6aa3c6c7630f1a)))) (q (q (q (w 0x15142588521039e 0xec429b41ab8a9a 0x5340d584510b66 0x2e0c14e845d0eb2) (w 0x1e6c21e809d0f1a 0x18ec37483c30efe 0x8543dd832901b2 0x1c3c1bd837f0c76)) (q (w 0x1ecc194837d06f2 0x16ca0d5c0d90f7e 0x255c0d541cf88a2 0x6ae06c82fb01b2) (w 0x1efc0d5837d0261 0x1e6a098c32901b2 0xf041ff83370e32 0x1c9c3bf879b0432))) (q (q (w 0xbe438f825d0ec6 0xca4098828b050e 0x4c63d987bf01b2 0x1a520d5c2190575) (w 0x20403e825d8462 0x8c00c824285f3 0xefc17687a48033 0xffc1a0861e8763)) (q (w 0xe741d882d7144e 0x36409883b1877e 0x8643fc40d98652 0x91c179857c8787) (w 0x1a5653a830085e7 0x86438cc2910575 0x1e36175865a8e4f 0x26623cac2eb0c8d))))) (q (q (q (q (w 0x4923ccc291048e 0x7c41447a5887a 0x201639e8480803f 0x1edc375817113c1) (w 0x20660e287b4900f 0x272413c1710341 0x111c4c988298712 0x128c2a481771432)) (q (w 0x20b61bd85b49057 0x20ae0bb8a191056 0x16bc12382f904c5 0xde41a0858f0ade) (w 0x1ec4174861f06fa 0x1ee42ae843f0b3a 0x146c1bd868505ae 0xbf42ea48519056))) (q (q (w 0x15742ce88510e3e 0x1c7c1b387ca8bab 0x21942ae859d050e 0xdec34282d70baa) (w 0xa941c5881e8f97 0x1d4c3d88081058e 0xf8c16b85d50f96 0x146c1bd85a70d0a)) (q (w 0x187c30245d59056 0x100a3a9c55d0b3a 0xa7a3e5c19d12f2 0x1a414f481f854e) (w 0x1ebc15386270d26 0x17542ae859d0c06 0x20ac28d8081058e 0x15ba428c68505ae)))) (q (q (q (w 0x242437c89e30c66 0xb1c42887b10ea6 0x16d434282d70102 0x18ce415851b0baa) (w 0x504347832d0b95 0x20416485490902 0x16d4223843905ae 0x18cc415851b0baa)) (q (w 0x111c21c876a865b 0x285c09345cb8282 0x63c46680bd0a02 0x146c22381410b96) (w 0x16d42a484811056 0x130a2e5c6330baa 0x8ac19a468f83aa 0x61c115c33f10fa))) (q (q (w 0x24433c8a9f153a 0x1a3c2de8381061e 0x10e42ce8a170f6a 0x1dc230832d0c66) (w 0x17542da814100fa 0x20ac28d85cb0902 0x152431984471052 0x20b2196c633070e)) (q (w 0xcb42a48af90282 0x174c25144818902 0x15242dd84470902 0x20a2196c439065a) (w 0x20c3984481933e 0x11e1b880468b97 0xd221b8c0810319 0x38409145d391b6))))))))) (q (q (q (q (q (q (q (q (w 0x48e1e487b681c3 0x16ba00bc0e1002d 0x23444940e190de 0x110c21b86c28bab) (w 0x19e61c2809c8c67 0x1ed2347c1e30d7d 0x29f41c846bf83aa 0x4f41bc85b48d87)) (q (w 0x8644f4473194fa 0x264043871c8ea7 0x9c23b5c0730886 0x99c3b58829809a) (w 0x1d4c10c834f048e 0x1dae13f826a8ea7 0x20ae135827f0601 0x23d2416cb3d0a8d))) (q (q (w 0x11bc29d85470dc6 0x10141c18379066e 0x10f416682cf0a96 0xe1427681830922) (w 0x1874040853d0baa 0x14fc446807700fa 0x246430e87790a92 0x20403b807d0a7a)) (q (w 0x1ccc388485180e6 0x21564f689488e67 0x15240ad80bf08b9 0x111c29e891f0fe2) (w 0x215205fc5430a7e 0x34c1c180bf005e 0x24640458087017a 0x216641685428fe3)))) (q (q (q (w 0xae2030c15900c1 0xa041374863859e 0x1086175842090ef 0x27a43dc2910ea5) (w 0x63c0c680cf02b2 0x220618883b890fb 0x14ec14887531241 0x224e45c81369123)) (q (w 0x17442a1838b1121 0xbac25848958a7e 0x15241c488949137 0x1942e888810ba2) (w 0x2ca2031c07700c6 0x26f42a348818606 0xe242a1824706fe 0x14ec29f85450ba2))) (q (q (w 0x17441c285d10716 0x229e0ad8b56912b 0x21442a2887b0a7d 0x152401b8521112a) (w 0x2306140826c9167 0x150c123837b0a8e 0x192c459846f0a7e 0x21442a28063009a)) (q (w 0x225403e89190e5a 0x152a466c0370a42 0xe1c46bc22b13e6 0xc3c2a4849100e6) (w 0x14fc0e1818710a2 0x1f448c82b30e5a 0x236e01b8521112a 0x152c22d86290d29))))) (q (q (q (q (w 0x14ec16682cf06fa 0x236c2a1887b111a 0x1244039853f03ba 0x15240df88510a8a) (w 0x70c0a881830e5a 0x148444a807d1232 0x230246dc0af006e 0x14ea460c46f1512)) (q (w 0x134a46ac54711aa 0x91429f82911136 0x27742a6811b0086 0x152446688db153a) (w 0x150439681c3037e 0x18c03e861d1232 0x46e01b8521112a 0x152c16683bb0ea9))) (q (q (w 0x110c4f9888d074a 0x2a742488073088e 0x14fc14883530a9a 0x229c2a48543060a) (w 0xdf42a382b3070e 0x21442a2811b01e6 0x24642a080630c3a 0xdc290889500fa)) (q (w 0x1cc06688d686a7 0xacc29f830f0922 0x150c01b852110a2 0x225403e83a31166) (w 0x1a02269c3530a76 0x134c54e854d1136 0x15142a0853f0522 0x2464031861d10a2)))) (q (q (q (w 0xdc290889500fa 0x1d9a269c3530a76 0x1514221845d0606 0x56c1a9853b01e6) (w 0x214408d84d30a92 0x14841598063112a 0x1f0a031c53f006e 0x34406689ad0226)) (q (w 0x46e394872d10ce 0x632138c24504e1 0xdec2a14353833e 0x151c18082cd0f52) (w 0x14fc136827f0502 0xc0416680de89a7 0x9a629f827f04d2 0x15141c088af0a85))) (q (q (w 0x134c134853f048e 0x14fc448854284d3 0x13b41c4826709a7 0x99c23782691512) (w 0x6cc26587c284d3 0x153459781d903ae 0x18c48c86e3166a 0x14841c1854509da)) (q (w 0x17441c38543006e 0x14ec1be85470716 0x564399476784d2 0xe1c3b380990c96) (w 0x174403180370a42 0x9a6134853b0716 0x134a3b3c24505cd 0x1d9a428c3890716)))))) (q (q (q (q (q (w 0x226c2a647678886 0x1d9c53f827c9123 0xa441418301059a 0x18c04c80870a7e) (w 0x189c22d89ce8ecf 0x1d9c376830104fe 0xdf42a285470dc6 0x13b429c85410706)) (q (w 0x1d9e134854b10a2 0x2a243a98b851059 0xa4423787670a76 0x150c42884ed0a7e) (w 0xe4539886e8ecf 0x148448c861d0076 0x2cf4237482d806e 0x1d4c2a283790a8e))) (q (q (w 0x13439981590c96 0xdc29085430ece 0x174429f829100c6 0x23d42a3476790a2) (w 0xdec23786e3066e 0x84011864b066a 0x8aa44ac43d000a 0xdec46a48b3819a)) (q (w 0x16c4598a9d0a9a 0x2464159854104ce 0x17441c08545112a 0x225601b852109da) (w 0xa6e14d807100d9 0xc3c44a83870a75 0x9a42a587670702 0x1c72134c3a310a2)))) (q (q (q (w 0x9a404c8087070e 0x110c14887670702 0x2242134c53f00c6 0x11740fc80bf154e) (w 0x264043808b01a6 0x1ca405e853f0566 0x18c01b852102b6 0x1ccc069811a817f)) (q (w 0x14842e8872902b6 0x1f0c05f811b806e 0x56c0c68353033a 0xdc29080630ba2) (w 0xd4e1408690817f 0x11bc2a185450a8e 0x2fc1c4838506fe 0x99c13485490a7e))) (q (q (w 0x1d44ea8914817f 0x152c24885090ba2 0x2464067810c8e67 0x69c34f8925011a) (w 0x1ca40c6827901ca 0x1ccc01b852102b6 0x1532399c34f00c6 0x226c14e835b0fd6)) (q (w 0x22c3f88a2f076a 0x69c34f8171124a 0x56c394818d01ca 0xdc290853f0566) (w 0x1ccc2a2892300c6 0x2fe1348549017e 0x34c15e47339312 0x1ccc0ad872908ba))))) (q (q (q (q (w 0xdc29082b30116 0x9a42a480bf0a76 0x46c04c473380c6 0x2fc29d87330cba) (w 0x2fe03182690a92 0x44c0b680e5121d 0x1cb4433811b831a 0xdc290815b0e52)) (q (w 0x70c08d81bc84d3 0x14ea08dc0370a42 0x18742a186ef10f6 0x40407f8545163e) (w 0x14fc01b85210a72 0x1bbe03182690a92 0x1bbc012893316b5 0x56429c85410362))) (q (q (w 0x46c0c080370a42 0x10ac5ae46ef80c6 0x192c01d81dd0ea6 0x32c2a1861d0132) (w 0xa4405f80af019a 0x14fc03182690a92 0x10ae01b8521037e 0x152c2a386970a89)) (q (w 0x8434a8965105a 0x255c04c82fb05fa 0x4740ec81170a9a 0x1bbc0df842b13ba) (w 0x46c0a881590302 0xba401b85210a82 0x18c1348549017e 0x21ec44a85428237)))) (q (q (q (w 0x152429f8545061e 0xe041bc86048857 0x7644ab82fb0856 0x14842a089dd034e) (w 0x181605f8167006e 0x8c41c086470a89 0x187c17e80190486 0x3bc07681dd05f6)) (q (w 0x14e42a08605015e 0xa4405f82e90566 0x99c0b3853f0a92 0xde419a88588463) (w 0x2bc07788031462 0x10aa302c039009a 0x181450281a70202 0xe430e802308de))) (q (q (w 0x24443258231037e 0x21cc13485410132 0x6440b380370a42 0x46e031811b031e) (w 0x19742a4838909a5 0x8c608d85d100c6 0x174412081330f25 0xdc29082310236)) (q (w 0x1ca208dc0630132 0x14841c285d10fe2 0x2fc1748063006e 0x34c0fc42318236) (w 0xacc0ad872908ba 0x148408d808b00c6 0x14ea031c231006e 0xba429f838b1156))))))) (q (q (q (q (q (q (w 0x151408d8087017e 0x18e03185d10462 0x34e13e83831345 0x21c03186690a91) (w 0x14fc05f82e90236 0x21540c740638886 0xbc1c585d1017f 0x14ec08dc07f0116)) (q (w 0x14f401b85211232 0xe1438e423180c6 0x21c22182cb051e 0x246403f823104ce) (w 0xdc29080630a7a 0x22c05f442b8ba2 0x246421580bf80fe 0x1484031853d005e))) (q (q (w 0xa04272442b806e 0x11bc29f837f0a8e 0xe142a282170462 0x10ac01780bf0ba2) (w 0x14f401b85211232 0xbfc023423180c6 0x235413182fb0d3a 0x13b42218539048e)) (q (w 0x153444d89ff0076 0x9a44d880cd153a 0x26cc02d8081031e 0x27ec5c08267168a) (w 0x8c42a085fd005e 0x1484031853d0a7e 0x20b42a24047806e 0x26c40668a9d008e)))) (q (q (q (w 0x9a40c781e50a82 0x2d144d9805b0102 0xbc4fd8b8104ce 0x18c29e82310bfa) (w 0x1872023c0370a42 0x18c29e807f00f2 0x1744118893c84d3 0x26402380370a42)) (q (w 0xf1c134442b8462 0x11c2e882310856 0x2312134c0370a42 0x8c404c865d0712) (w 0x11c2e880630a7a 0x22e405780da8857 0xef437e40db916e 0xeec06d83bf0a96))) (q (q (w 0xe2418885430766 0xdfc4c788c90a8e 0x1fc04a8713020a 0x111c21e85390856) (w 0x1484031853d0462 0x9a402385d1006e 0x5f43c783008857 0xebc1c286410716)) (q (w 0xdfc4c788c901b6 0x1fc38982bf020a 0x10ac03582410132 0x8c402385d104d2) (w 0x18c29e802f0a72 0xe42023c0370a42 0x18242a140638822 0x8c612389c682fb))))) (q (q (q (q (w 0x90621c84370749 0x1562134c24705cd 0xdf41d642e7941e 0x16ac3d487d28857) (w 0xb341d6813106f6 0x1d8c33282d70efe 0xdec48f44d38856 0xb3421c82b506fa)) (q (w 0x1dfc14884d308a2 0x19941d6813105ae 0x96412844518fa6 0x73e0e7854484a3) (w 0xc043e9827f09c9 0x11441d187b310c2 0x1dfc21587630432 0xde40e7837b0f36))) (q (q (w 0x134e33283ad0262 0xc1426983370fbd 0xdec1bc879b039e 0x4c43bf842b0ec6) (w 0xc020e7c665075a 0x1eac170896706ce 0x2194170c37d06f6 0x11440e781310746)) (q (w 0xeb43d987bf0cca 0xe0c409882e8263 0x19bc51386270602 0xc0437281311072) (w 0xdf43378a270c4e 0x116a0e7c8390262 0x19bc0988367870e 0x73e16b81cf06fa)))) (q (q (q (w 0x73c1d6c37d0cdd 0x14d422a8520839f 0x152422a85ba8857 0xe2c1be814688a3) (w 0x18a422b81d288b7 0x1d540898a0489a7 0x1322302c40302da 0x134c109820705da)) (q (w 0x99c09882850506 0x1522103c3ad06fa 0x1632314c5b508ae 0x246c22b857f0522) (w 0x100c0b68a048ccb 0xeec3a3860f122e 0x150c30f8305074a 0x10e421b85390a8a))) (q (q (w 0xe9651383010262 0x245c201816d1201 0xc1440d87470c1e 0x115c0e985ad0b4a) (w 0x10e421b8665074a 0x4c418082ef05da 0x1a5e53d8628874b 0xc0417681f9074a)) (q (w 0x73c1d6820706fa 0x81e1c183870262 0xc401a822f04f9 0x47c4ec83870006) (w 0x100c34a8405084a 0xc6320830105de 0x109408f80330095 0xc40ec81bf0806)))))) (q (q (q (q (q (w 0xbbc10381cf028e 0x4c41d6837d0602 0x243a018c3830716 0x74a01ac90108ae) (w 0x187a1d2c45714c2 0x2cc1d2853914c2 0xbbc1768031006a 0xdf41808131075a)) (q (w 0xc609883ad0616 0x16941c586b30139 0x146403a83ff067a 0x10e41e5819d0942) (w 0xc40c983ad087a 0xbbc0e981cf0afe 0x4c4180845705da 0x199415d430b86fa))) (q (q (w 0x19b403a82170c52 0x146425083a58486 0x24040cf80ed01de 0x115c2bf81d30616) (w 0xbb41d681cf0872 0x4c41be830105de 0xe94248430b8062 0xeb421c80ed01de)) (q (w 0x187c0e7853d0062 0xc042a081310a72 0xe0c48b43a586fa 0xe9401a83cb02da) (w 0x4c401883ad0a12 0x243a1d2c37d0616 0xc2c1d2819d033e 0x34a185c031075a)))) (q (q (q (w 0x22b445481bf0c96 0x27421786e906c2 0xcf411b81f90716 0xbb4133843d07fe) (w 0xe9609883830602 0x18a41c3866502f9 0x10dc1d283bb077e 0x187c10381cf0872)) (q (w 0x151418580b70a72 0x4c41be83010706 0x134536417d875a 0x17040448a110d5e) (w 0xe2c29082370c4a 0x5f421481d907fe 0xeb413383830a8a 0x12c429f854705d2))) (q (q (w 0x2dc09885390c3e 0x5f61be83010616 0x21c29881d9037d 0x18a433282e30cb6) (w 0xba40e784370dd2 0x4c4260858d05da 0xcf41c181f908ae 0xc2c10383ad07fe)) (q (w 0xbbc0be845703a6 0xdf4098830105da 0x2a7432d8530874b 0x51c08f804b0066) (w 0x18a433281a10716 0xe941df84250852 0x5f422b858d0982 0xc2c05a80af016e))))) (q (q (q (q (w 0xc0417482ef0062 0x81c1d681cf0262 0xd9c269403186fa 0xdf401882850506) (w 0xc61d682670262 0xdf40bec2dd0cdd 0x11542a242078062 0x1154487430b8b62)) (q (w 0x115430e4367939a 0xa0c26943a589c2 0x14e410a428384ce 0x74e0e984570a82) (w 0x5b401a819f0f0d 0x9221d6c66f0872 0x295c0c742498872 0x100419b82490a12))) (q (q (w 0x10b41b983ad0fb2 0x4c4177866f0862 0xc1440d82910a86 0x7e453d86290522) (w 0xe0c2a186250a8a 0xb341338439086e 0x81c16d81d30262 0x124429f81cf0a7a)) (q (w 0xdf4337803108ae 0x72c0d74249870e 0x14c457084c10112 0x2b242bf41af8b5a) (w 0x146403a888c86e7 0x24c0298b8707e2 0x6bc1b9827d00ae 0x7e404e8a7b0c52)))) (q (q (q (w 0x12841c383830716 0x9242a3857f0b1a 0xb6c14181d3040a 0x4c421e837d0cde) (w 0x81c01882cd039e 0x9061828240835f 0x16942d682498522 0xa0e22b857f0b1a)) (q (w 0x14fc2a182490a89 0x10b41dd82830a7a 0x74c314825b04b2 0x19bc0fc82db14f6) (w 0x73c098837d0706 0xc60d782070062 0x22426284550961 0x14c422b8520835f))) (q (q (w 0x130422b84b0839f 0x14fc22b858c840f 0xc61c380308493 0x96e25084570921) (w 0xa0e29e84570afd 0x1dea1b9c66b0a79 0x1bb418543ad8d32 0x1bb435843f18ab2)) (q (w 0x1142269c0310a9e 0x155c37643298652 0x18962a184550b52 0x2400780130749) (w 0x19ae544826c874b 0x1e2412384370511 0x1fac1b083f109a6 0x4c4109820f06f2)))))))) (q (q (q (q (q (q (w 0x1d4284428985b6 0x1d428e43f18922 0xfc61f88455094a 0x1ea434cc37b0c49) (w 0xb34168837309a6 0xb6c3c482890652 0xef2144c20f0426 0x1ea43c443bd8fde)) (q (w 0xb3434e862506e6 0x18961d280310d62 0x2e405980b706cd 0x1ace17788248d5f) (w 0x1bbe28e84550a11 0x1abc359837b0c49 0x2aba312c3290262 0x15441bd85530f52))) (q (q (w 0xb3426986ed0012 0x134e31282d70652 0x16642c382e90f31 0x134c2b3862f0af2) (w 0xca40188131086e 0x1432269c62505ae 0x12540718075031e 0x1452359c0731412)) (q (w 0x12740718075031e 0x1cc35987a9143e 0x1ace01884390e72 0x143a389c43d148d) (w 0x15f41828713075a 0x1acc24b857b0a7a 0x4e41bf8439086e 0x159438b8574875b)))) (q (q (q (w 0x1d2c071818f00e6 0x1ace08b82110ef6 0x1acc24c87f90a21 0x1d6c0e28117075a) (w 0xfec108820507ee 0x10cc1bf885b0776 0xdec1b682ef0da2 0x189416b84d30262)) (q (w 0xc416682890652 0x1592359c2190872 0xeb42ba86b30062 0xeec1fd81c5022e) (w 0x1d6c166832906f6 0x1b44219885b07ee 0xbbc108820506da 0x189416b813109a6))) (q (q (w 0x45c1d685890512 0xfdc1fd81c50eb6 0x216c36884330776 0x8141bd82ef06da) (w 0xb3409884d30422 0x189416b83290512 0x6bc36f428986f2 0x120a194c1c50856)) (q (w 0x152c0f583ad8276 0xca442783bd07e6 0xeec18582cd0872 0xcdc21981c5085a) (w 0x2741a580e701de 0x36411f831b06fe 0x10f409882890746 0xa241d180d90f12))))) (q (q (q (q (w 0x16a422a85428653 0xca41f9c37b0697 0xca614483a301b2 0x2a241a586cd0ddd) (w 0x10f41bf809d0062 0xca41bd83a10272 0xa241d180d905fe 0x22242fb842a87ef)) (q (w 0x4e41bd830b07ee 0xd9c0188a8901d2 0xe8c06c8433022e 0xe8409882890da2) (w 0xbfc194837f013a 0x284421543f7887a 0x27409c88890907 0x288409344d3887a))) (q (q (w 0xfdc22a8b2709a6 0x45c04e836701d2 0xe841bd837f0272 0x10f436884330652) (w 0xc2c17f81310062 0xca614483a301b2 0x1ac416683c30d31 0x1a741b986ef0062)) (q (w 0xe8c06c83a50d5e 0xc459343678512 0x3641b384a48787 0x152a1b3c2890746) (w 0xa241d180d9075a 0xa3c3ac8482875b 0x1c3c1a58219056a 0xf0c1b383ad06f6)))) (q (q (q (w 0xc435882cd0872 0xdb434e83730616 0xe9435781310652 0x27414483a301b2) (w 0x1c1c3c442b5887a 0x247c21e809d0062 0xc415a845506f6 0x4c4194836d0d3a)) (q (w 0xe8c06c83a50d5e 0xbec1bc837f0512 0x1cd44068a7a8513 0xbbc16b8437056b) (w 0x5f433782db03a6 0x1692194c1310512 0xa4415b436788ae 0xd9e1b38542875b))) (q (q (w 0xca431487a90712 0x19bc16b8283059a 0x151a194c2470512 0x27412380311182) (w 0xf0e144843d0652 0x7644ee819f13fd 0x265a1fbc1bf0386 0x3cc57083f7010e)) (q (w 0x1b8c3d243f78522 0x11fc1fb804f0512 0x1d41e184570a32 0x84412d843700e6) (w 0x4c40be82db03a6 0xca404e8247069e 0x19bc16b8283087a 0x10e414882b70512)))))) (q (q (q (w 0x19bc16b8283059a 0xad4314425b8512 0xbbc16b843704b6 0x5f433782db03a6) (w 0x96e12381310512 0x7e41b387a90d2d 0xb5c14182cd04b6 0x4c4144866f05b6)) (q (w 0xc9c0fc425b869e 0xa2412d8248856b 0x14ec22b856c84b7 0xe041b343278062) (w 0x18a412487a90653 0x115c2d683690e6a 0xbbc16b8283059a 0x5f433782db03a6))) (q (w 0xa24193825b0262 0xa04457832882fb 0xe1404e846f1512 0x151c1418031087a) (w 0x96c2a2866f05ae 0x5f60be8289064e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2089335797133173826439968242941962),(3,1026919682631073927),(6,1026919682631073931),(8,98967590600794),(10,80273610948624),(11,138851822311340741454767479436266256547874),(12,8560262142083443318919),(15,133055336538247),(18,68915671629080378624761991),(23,14429921343),(24,1695873),(26,1080962878159519873),(27,516155),(30,1094478076094898315),(35,524351),(44,873798944500670602),(48,842273747041968275),(49,576525631207727166),(77,4464621029226359300121),(78,11677450286),(79,873790146729820294),(80,873792345753075846),(81,873796743799586950),(82,124804368777350),(83,56523739197617067829280831),(84,9150458859502760444038),(85,873793445264703622),(86,576525629596876859),(93,1026919682631073959),(95,7932942225992777425031),(97,14362820694),(98,316950433490470862504117895225),(105,8154397743114857177230),(107,819750800968704134),(108,136905371951218),(109,623978908260229533159916683398),(110,113809789468807),(111,517963990832963654),(112,8929287092249566265450),(129,576496490122706969),(133,837765199746654346),(134,1053937981860438154),(135,1053944579064422538),(141,7933032299632713064511),(145,9335174030110903435477),(150,100617193644179),(152,2064513),(159,918844286824349742),(162,97318457401512),(163,16107577518),(164,601709588411321238805166506118),(165,131953543487656),(167,517946396499173398),(170,133605495595214),(176,950361788171845811),(177,73146948904731627220058258),(178,599232499111769452597506064552),(183,118210855911559),(188,6604465837232668205094),(190,1777793),(209,16644513974),(210,972895731106586825),(213,4353895519991332724758),(214,55313890820063541456216090),(215,1116963632195264539),(231,131953878638650),(233,1080980472493310081),(239,9150688575523980214422),(242,118209782366271),(243,13087727702),(246,4722659249834531618863),(252,15705358563),(259,16107184156),(277,5050891987919620723782104919621766),(278,1035941177416278150),(279,1049465171377447046),(280,36876480731318336772235290),(282,8412710711340798935190),(284,136903225057464),(288,4759782451802939383890),(292,16107184218),(293,133603750527158),(295,128656686547147),(296,121509860958346),(297,128656552321162),(298,128656686538890),(302,4706088545755149215797724698706054),(305,65289927034748691030958154),(308,4501487489178541875226),(309,43985767317574),(310,43985767317518),(311,43985767284750),(312,111605732392974),(313,103916332548273),(314,6973445756352400326703),(315,4280162589091381600311),(316,16644513965),(317,4612231017210124443673),(321,131955757686870),(331,8966158069546815512711),(333,599227664367703668764670345363),(334,117661972979858),(335,133055135768722),(336,133055269986450),(340,549489738181656650),(341,623997044361407791257462669479),(343,9150638973249540505662),(346,15705383139),(347,531473140380483606),(348,531473140380385302),(349,531472590289027094),(350,15436898511),(352,119310837670039),(361,9187505488733838868674),(367,15704481816),(368,75264524628593670855655618),(369,549489738181656602),(370,549489738181591066),(371,70729355195615692110618703),(377,579425459515802144929881874446),(378,1080966725309087856),(379,9335174031209676865718),(380,4706088545754927845858890942316695),(387,594280736224036864099178905647),(389,136355146375274),(390,16242229475),(391,16242262243),(392,1859759),(400,299617156619161784526542594073),(402,9335174031210683580598),(403,16107184206),(404,131957166973030),(406,16241320050),(407,8966085996559346057350),(409,12483739711),(419,9150666052579047956630),(420,1080992019110232232),(421,136354877939814),(422,1117024664621220008),(424,1135041812513890484),(425,34156102471265843266838545),(426,8744238626131537256495),(435,131956831428710),(440,118209849516210),(441,136353804197974),(442,1135039063399415980),(443,1080994218401956012),(456,70376932425790),(457,544997684567400496),(461,62266837853094002950226054),(462,16376553667),(466,16644595841),(467,36876591452328371157786674),(469,36876591447820373215297586),(470,4353949565386287144982),(472,1139547611231822045),(478,16644489273),(483,842270998598467723),(486,9335169527061702738093),(487,1117027414004367540),(488,9298262528113656627335),(489,9298276039463032750258),(501,576496490458341432),(504,1116992771803766807),(505,136355616137318),(510,136355683680375),(518,138554170097787),(523,8633913976300372017275),(526,138554572284025),(527,70376932425787),(528,601692661014597147454121156634),(529,133603012305043),(533,136351925149754),(541,1117024664419229808),(544,1135039063196696635),(546,128657693196491),(548,9298240005715526164538),(549,8854792974939680268326),(550,3800385093794521276433),(551,126456051982426),(552,136355683246194),(556,752166015869927494),(557,1695921),(558,1094498968627724434),(559,1035908187906162790),(560,1089951383434608754),(563,58639802135330033620893830),(568,544971292731129894),(572,118761685377159),(576,1040393640692138040),(580,80273610948632),(596,80273610948636),(612,5132066196407620016681475903127746),(613,824256599686299783),(614,819735405792378934),(615,837749804301860922),(616,626471110977435130873062744258),(618,927821796849270862),(619,963869287847886934),(620,80273610948698),(622,1080944184179867760),(623,1053922586415644778),(624,1116972981198831736),(625,9187577558973267247304),(626,481935193277063238),(627,1135006073687965820),(635,8966135536155247419546),(659,1117010367815032890),(682,1121523863249158325),(736,11677868081),(737,1116958685869383729),(738,9298276039463032791218),(739,118761216123083),(740,576496490189807633),(741,972895730905047175),(742,8855364996967502241846),(743,9003105606937009922230),(744,12215238719),(745,8855486620552029077654),(746,129205167079563),(747,69520134534379144305860742),(748,8929061902373466046630),(749,752166015937077346),(750,3712052378170168827655000110358554),(751,76473745663674068514472104),(752,1094478076094898346),(753,4722875425365827190831),(754,131948912025659),(755,12483674175),(756,12483256427),(757,968389380350853254),(758,136354878636151),(759,9150404786065225793596),(760,136353804632183),(761,136354878374007),(762,8855198355534348337206),(763,3947882487389555646478),(764,102266258858047),(765,8965991420966902775942),(766,118209782169742),(767,1049465170840576134),(768,113809252540462),(769,118211527385238),(770,9187577552375257735339),(771,4464621029226359283768),(772,36876591452328371157786706),(773,977399330868134008),(774,1117027414004408500),(775,139104596893867),(776,963850593868234838),(777,1139544310817661106),(778,576496490458341424),(779,16912957563),(780,576527828351696951),(781,1134987379708313724),(782,80273610948672),(783,1139536064882999490),(784,517964540790063178),(785,576527280475168830),(787,1026937277300465858),(788,133057014145138),(789,1117019165250478158),(790,8855473083357954695207),(791,16980418780),(792,1135043459901522039),(793,626464155336925266268119375928),(794,117659958960192),(795,1117010367546572857),(796,1135024766056366199),(797,133605831188693),(798,16980418748),(799,1117010367815278650),(800,1139547611231617208),(801,133606032556210),(802,16309330098),(803,481935743771099215),(804,8966085996559346000006),(805,80273946034240),(806,78624410157102),(807,7932924192900087103622),(808,102814740168794),(809,1117021365884346474),(810,102816082477195),(811,69521204589669852747317382),(812,117659958960218),(813,414381199000559645),(814,113811198787734),(815,136351656632384),(816,133055269232704),(817,1139547611231699122),(818,1080981566971076691),(819,9335174030109896622264),(820,4501523518525920698394),(821,7600418889774200782895),(822,1139547611231748312),(823,16644964481),(824,15704998011),(825,1089997560506671187),(826,138542827675707),(827,1035930175722233917),(828,15771090990),(829,133046746112064),(830,1135002767971557422),(831,783706608773414958),(832,4612167954171159003215),(833,1035923583082487942),(834,133056343752823),(835,16711983288),(836,102816686727315),(837,4501487489728901693519),(838,4464503913093844484121),(839,549504033309073455),(840,3948067152569081397327),(841,69521204589668203077492890),(842,9187568538578396356792),(845,75264635254966529005436976),(846,1026940026482163906),(847,102816753819802),(848,8633918497494601515146),(849,185597008928054430920232180065833065927297075996188719),(850,563012083009683516),(851,70376663900219),(852,292184981509560804576304766998),(853,851250702679785528),(854,12483674158),(855,16644874369),(856,136353267327054),(858,3800308532600788828174),(859,8154037410059590205548),(860,116009685147786),(861,576529479699750974),(862,117660227911766),(863,4722929494949835956253),(864,4243215040154167599151),(865,1089999761275011134),(866,1139544862318485724),(867,136352528539703),(868,1067423488014942256),(869,9335151511563212128460),(871,343045836833112708383660386761756633448504),(873,851250702679785520),(874,977399329055998120),(875,601702334265841999153923293240),(876,414381198463688733),(877,132505916866767),(878,16711983319),(880,131953072807985),(881,16106528815),(882,76472970801336635897733314),(883,4685768994926860601659807998492806),(884,1099011914909532372),(885,1121528813870317752),(886,1121521666105114818),(887,136351656714294),(888,481935193277063182),(889,68723772203067),(890,72846488539933673860284596),(891,1080990366620901488),(892,118211393167510),(893,563012083009585200),(894,38690090871222506590363704),(895,118211594215559),(896,465521978325812456370746581090),(897,1089989321216409735),(898,76171477315281164759916679),(899,8634004018051785687087),(900,133605160050835),(901,101717040849064),(902,1094493471136735379),(903,1974499),(904,8486326530506415587462),(906,614088986405670424372549525563),(907,69517588577404914498134038),(908,4353949565386219896854),(909,576529479699750971),(910,8634004035095021223962),(911,1085492868750647490),(912,9298280542513307254996),(913,576527829425438775),(914,9150404786069051015230),(915,35667554893689309088047126),(916,1094477526070509718),(917,74961886894903795305152560),(918,1094477526070542490),(919,62266394901524063206359105),(920,8928778137106114813999),(922,1139547611231781084),(923,9335174031210079281335),(924,599232499849341927386772070422),(925,95662746640433),(926,508963937799643153),(927,851250702679670831),(928,3947959051882494025745),(929,9297996782743446888502),(930,16711983286),(932,1035941176207663182),(933,1026919683100868776),(934,133605831123122),(935,576496490391142429),(936,553978492321456153),(938,136905573990569),(939,4722897966455654572094),(940,1094498968359362743),(942,136903627784342),(943,616567590663134074275762970824),(944,544971293200973849),(946,128655075270710),(948,134702725243050),(949,114904267309126),(950,1099011914909311159),(951,136354878759031),(952,116010826260627),(953,3800425643785434161174),(954,851282596369686674),(955,1121529913046130869),(956,8966176068551893532811),(957,8486331036855090684078),(958,1035877398157582407),(960,544997684231815238),(961,9335151509363786055874),(962,113809789468811),(964,16644055130),(965,58639839069354977142194310),(966,562999986703786013),(968,131955691249870),(970,4612167953620799184925),(971,8486331036855090659496),(974,977398780709626007),(975,118761685926023),(976,1121530463137759433),(977,127005270818862),(979,1053937981860438171),(980,4243215057748501389391),(981,69521204589670402503540930),(982,68723839295536),(983,75264635363109006095343816),(984,136903963369680),(986,576522879072960559),(987,1121530463808970968),(988,1121528812863414441),(989,15906570445),(990,1035943925054292115),(992,1135009922515615898),(993,810743601982406719),(994,4612167953620597694493),(995,9150620953899537244219),(996,1094473127419191359),(997,1121515066753458342),(998,963870387493060671),(999,35667554911710855496917071),(1000,517964540790104138),(1002,12483518599),(1003,4612194984015260254237),(1005,4464621031976145002543),(1006,1040450275608510671),(1008,136354877857856),(1009,968369587530244159),(1010,131955691233486),(1011,1121529912375042229),(1012,139104597410005),(1013,139104530301141),(1014,1139547610761887957),(1017,1139547611231781052),(1018,9335147007963584700620),(1019,4353827965996116664345),(1021,8855220852088854003768),(1022,1053968768856678506),(1023,124806851911818),(1024,14564352151),(1026,8928737604162330157121),(1027,76171514204273961841918163),(1028,810743601982406702),(1029,1121521114201645228),(1031,6604483882421530288210),(1032,576496490391207965),(1034,824254399454986286),(1035,6604483882421463040082),(1036,851250705901035567),(1038,4612194984015260295197),(1039,134706416476306),(1040,8966176069101918019757),(1041,9335174027911947329752),(1043,134702591033512),(1044,78620383592518),(1045,990910670579515462),(1047,1089989871509602502),(1048,1139544311555875029),(1049,1139544311555596466),(1050,1139544311555612853),(1051,9335079443522672844994),(1052,14497276099),(1053,1040450275608019079),(1054,1089975025887764626),(1055,73146911988722182323912850),(1056,8929066404872709161106),(1057,1094498968694874259),(1058,1139544311555645621),(1059,133055337078985),(1060,1089998117913944265),(1061,1058448728716075162),(1062,127008090284167),(1063,1094477526137757862),(1065,76471531802160004332847150),(1067,139104597278893),(1069,1139544862318362829),(1070,8929061901822569136274),(1071,1040450275608289415),(1072,76171514204269013838307544),(1073,4464643538427194843158),(1074,9298280542513911234761),(1075,1094478076094898330),(1076,1139547610493149365),(1077,1139539913106481325),(1078,8929070911221921120426),(1079,1090000867967975594),(1080,1121529911972421813),(1081,842273746773524627),(1082,1139544862318100653),(1083,508950193299922958),(1084,133055471313042),(1086,58639802162356030840946826),(1087,117109666349102),(1088,1022375945392742442),(1089,1040450275608486035),(1090,1139531665762648237),(1091,616549754653358691810852618290),(1093,626472622208523650349258932396),(1094,517963990832963606),(1095,4722911454162846187575),(1097,76169300311222052193616014),(1099,102816485294234),(1100,819754099772031039),(1101,68725718605888),(1102,119311374639250),(1103,139102986346675),(1104,842273196279382070),(1105,1094478076094660755),(1106,139102986313901),(1107,73450877653760793023799442),(1108,103366643761299),(1109,481935743771074586),(1112,7969961822627082592394),(1114,4722659250934311739417),(1117,6899906535768877908119),(1118,136353804115984),(1119,873796744135131270),(1121,4353949574183386660902),(1123,8486470663288824971398),(1124,8929066404873044705419),(1125,563012080190840849),(1127,9335151508814030282946),(1128,118207634554904),(1129,4612194984014454980656),(1132,3837386685927263756335),(1138,6825871830151607074863),(1139,100615448510550),(1140,4464621029225755320337),(1142,873799495061913738),(1143,594281947880123222073868148750),(1144,100615448510488),(1146,4722875446807444717585),(1147,16913350779),(1149,9187577560622266253494),(1150,1089970077414260850),(1151,73450730012249808406995078),(1152,1080962878159519856),(1153,837768498281513018),(1154,103366643761291),(1155,36876591452328370083913778),(1157,4353895520541424082966),(1158,9335169527061367193780),(1159,98967590600768),(1160,96217066496064),(1161,1099011915244781735),(1163,9335151511563211866284),(1164,102814740168768),(1166,15503638591),(1167,1035945575864393792),(1170,102816753819818),(1171,1139513522210095274),(1172,32342566113845914739662862),(1173,76473487157030168680571050),(1174,121510397894802),(1175,9003105604190109843602),(1176,4501492001574866247722),(1178,118209245298823),(1179,833262149740863630),(1181,950362337122140307),(1182,842270998598467727),(1183,1099011912761753775),(1184,126456051843135),(1185,96217066496016),(1187,12214329372),(1188,73147945028910507017592978),(1189,12214329360),(1190,12214550591),(1191,128655075131455),(1192,968374534997622918),(1193,56523739179596072250032191),(1194,138550679928895),(1195,16913244361),(1196,968374537145409671),(1197,1099011912359174291),(1198,1139542662825058485),(1199,9187564045973885362352),(1200,9335115476166841483452),(1201,4722911481652583194686),(1202,74962293209714411527602344),(1203,8892357585203820658882),(1204,302093037140544497380322107442),(1205,517971138665267270),(1208,9150242661980829327447),(1209,594280738807008908822534692914),(1210,4908912641489139218137072927146134),(1211,134704335896755),(1213,6752183951195412414550),(1214,70428415467721786926940354),(1215,1094503367748239538),(1216,968376736503939206),(1217,4722875449006535221265),(1218,1121514518809747640),(1219,35667554911710304667295782),(1220,12214452287),(1221,3948013104425213616154),(1222,56523739179593322934091839),(1223,58639839069350577686372486),(1224,117659958689855),(1225,508942495712141337),(1228,4501419935184466886730),(1229,481939042305916970),(1231,62126769504303),(1234,73146875099735434166681735),(1236,102264648876167),(1237,16174759999),(1238,103916131229846),(1239,9298194954321929101383),(1240,73148498557346151113310342),(1241,101167351849095),(1242,75264635363083714307678375),(1243,133605830647955),(1244,133602945056915),(1245,75264635363083714307678358),(1247,465521978879489530049099808910),(1248,1121530463808970936),(1249,7158165463547801387146),(1250,103366643605651),(1251,4501523517975896342554),(1252,1135039055748030576),(1253,1139544860908798132),(1256,8633923006042299809964),(1257,76171477315281164759933111),(1258,36573806464478319221088278),(1261,124806650757288),(1262,8412557571359201657000),(1263,9335174031210079256727),(1265,1089984367172657233),(1267,15705333935),(1270,1094477526137757831),(1272,4612194984014454988817),(1274,101712409403439),(1275,9298262511619103187123),(1276,626472622208523650349258932401),(1277,968376736571383955),(1278,1040432681274720431),(1279,69823878640316744065187990),(1280,1139513522210095258),(1281,1053941280395296874),(1282,1026919682631098536),(1283,68915745411550324989280394),(1284,927840490828922958),(1286,851247403742085146),(1287,4243233079294843084879),(1289,569508637365048019613859307578),(1290,1139547611231748280),(1291,1089984367172116495),(1293,468430990793433135),(1294,8633913996085943459883),(1297,7158165463547801428106),(1298,133055269232695),(1299,16711983320),(1300,4722911480553876947000),(1303,1099011913835569335),(1304,124806113878154),(1306,6863017558368784269427),(1307,9003105611338009460948),(1308,117659489140822),(1311,8412706208291061620930),(1313,1139547611231649980),(1316,563012080190840879),(1317,138551150149809),(1318,16913416315),(1319,136355683942519),(1321,9335174031210683621558),(1322,8929061902373466005673),(1323,680106771759169623),(1324,1089998668676251814),(1326,138554707361915),(1329,623997044361407791257462661287),(1330,139104060121269),(1331,8634098644228005576842),(1332,9335174029561348661427),(1333,9335147005214604058805),(1335,4501528034769931788338),(1336,103916131229862),(1339,126458199982199),(1340,11677458456),(1341,9335174031210079502548),(1342,16242262139),(1344,544997681681326127),(1345,1089999766509543502),(1346,128656685883470),(1347,355820107844632593),(1348,113253993013263),(1349,783706608773414975),(1350,73148498516796158119698478),(1353,16241868923),(1354,8966158054153451397289),(1355,8966081488009433268358),(1356,569521333742904006832356163752),(1357,76171181649373509183799343),(1358,76472970648196653763477643),(1361,1139547609419653304),(1362,1117025762320244814),(1363,9335147005211651268781),(1366,131957099815024),(1368,138554572234864),(1369,6973445756352803037209),(1370,576496490458251311),(1371,7158178965549248299142),(1372,8855473044873370263623),(1373,9187573055923462537397),(1374,1139540461855793340),(1375,9335174031211085889705),(1376,4243233078744013488178),(1377,8255266880),(1379,8255332416),(1381,1026919682966642856),(1382,126456051982451),(1383,1089999767046414422),(1384,69521167673662056447795350),(1388,136355146326136),(1389,128658296496230),(1390,1094498966950027442),(1391,1117019163908300858),(1393,1053968764628787306),(1394,1117024661198004336),(1395,126456051982360),(1396,16241352728),(1397,102266796204086),(1398,1139547609419407541),(1399,1135033564296872055),(1400,113255737843727),(1402,1080992565912625264),(1403,8965959893569615552647),(1404,136355684073591),(1405,1135040163111460976),(1406,136347428741136),(1407,1117024656970113136),(1409,1117025764601946224),(1410,1080990362393010288),(1411,1090003066655006832),(1412,1089997567486255182),(1413,1040450275608486038),(1415,113262180917326),(1416,76473745663680668939780263),(1417,1135024762096869462),(1419,1053968771004162154),(1422,1080990368768385136),(1423,8523269561548874596490),(1428,481939042305957930),(1429,463901001410535438),(1432,12483256336),(1435,8929287110393790283914),(1436,102262970753082),(1438,4169428079254035374094),(1439,1053959968669909081),(1440,126450682781723),(1441,7158178974346951868550),(1442,968376736504209471),(1443,126456320450662),(1445,3947959048583220944913),(1446,544997681681260569),(1447,73450729886136376067539078),(1448,69521167570066619963170950),(1449,131953073193023),(1452,601708380223371392073786867851),(1453,58639839069354975732777094),(1455,8966135550998922846354),(1456,133054732394574),(1457,102814740168732),(1458,837749804301860987),(1459,12483256384),(1460,131953878589552),(1462,968376736504135827),(1463,842273747041992851),(1464,133056611442752),(1466,74961887160654662267519095),(1467,968374536943911051),(1469,136351925100664),(1470,1116995522328051832),(1473,8966153571994233585811),(1475,5132029044302060292531397067882630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576914 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x96e181831f06cd 0x272144c91f1055 0x2a2433c431f8cd6 0x10f4272826f0a8a) (w 0x2a2409243c38062 0x21bc04e85c101e6 0xfde018843d070a 0x1f9441782170785)) (q (w 0x4c4180827f05ee 0x19bc29f817d0062 0x85c14083c28907 0xbb40aa882f08de) (w 0x151c0be80310262 0x1b9c11644d38a7e 0x14005806b00d2 0x74c3dd8735053e))) (q (q (w 0x1f941648603058e 0x134c18084830102 0x19bc0be80310262 0xfdc3488544845b) (w 0x151c237828106ce 0xfde29f822d0506 0xc421e8389063d 0x91c2a3846f0502)) (q (w 0xfdc29f83810a8a 0x2bc1c08376863f 0x73c48c81bc86ef 0xcd42fb80d50302) (w 0x17042a2830f1512 0x243c1c4836b013a 0xf2c21383770342 0xcf4119823907fe)))) (q (q (q (w 0x4c421e8301051a 0x1eec2a3866f0062 0x10943d0437782fa 0x5f409883770c3e) (w 0xdde29c85410cde 0xddc1e1c91f0785 0x8b429f8031063e 0xc7e2a3846f0502)) (q (w 0xa0429f80310785 0x1e0a1bbc54708de 0xcf430f84c90f76 0x19b41df83770702) (w 0x19bc0be8131063e 0x8b611685390a82 0x9aa18fc21904d5 0xc7c141882f042e))) (q (q (w 0x5f423782810746 0x4c417682450a8e 0x5541bb426b845a 0xc418d826b0c52) (w 0x8b401884450652 0x914423828884d7 0x8ec336824f0702 0x1f94116825703a6)) (q (w 0x5f413583010062 0x16b20e9c1310cde 0x74c22b82470702 0x13c136422d8492) (w 0x8b41c4809d0477 0xd9c180827f087a 0x74c22b847f0432 0x91c11d422d82fa))))) (q (q (q (q (w 0x16b40278678849f 0x11fc12bc4e504de 0x74c22b843d045a 0x9240be830104fe) (w 0x95e21e8256845b 0x9240be830104fe 0x115c23f81d308ae 0x47401a426b83a6)) (q (w 0x290c17b87e7033e 0x85c41786410e6a 0x8b42bf87e504d6 0x115c33780310262) (w 0x8b60be830103a6 0x115c23f82570491 0x191c2d6425783a6 0x19b431486650702))) (q (q (w 0x95c10c8367067a 0x92430f82e90cde 0x166c2ad8283045a 0x74c22b813102fa) (w 0xcdc19e825a84af 0x19bc21c866d14f6 0x166c2ad82ed0c3e 0x8b40e9845702fa)) (q (w 0xcdc4b5425b8262 0x9c6138835e84d7 0x183c08083f90bb1 0x1f2c01a836b04e2) (w 0x2740278323017a 0x9ac18285ad070a 0x5f423f843d0872 0xcdc18683670c52)))) (q (q (q (w 0x8b430f866f068a 0x115c2cd855b0262 0x286c28c426b83a6 0x16b41c2826b013a) (w 0x115c21e8337141e 0x9ae1b3862903a6 0xd408080191351 0x67c17c827104ba)) (q (w 0x95c13f817d0cde 0x115c2cd855b0c3e 0xc4098822d03a6 0xc1c28c4035861a) (w 0x274370804f006a 0x101423f843d070a 0x9ac1ff84250796 0xa0c0e9845704b6))) (q (q (w 0x4c4116817d0cde 0x9ae1238620806b 0x92417480350b5a 0x18a433281d308ae) (w 0x1f4201ac22d04b6 0xd41c085ad048e 0x924174825b0c52 0x74c22b822d0506)) (q (w 0x3b400d802c806b 0x19b4202824314b2 0x85c10c8367067a 0x5f412b827f006a) (w 0x4c4116861f0cde 0x74c22b859b0ab6 0x4241cd401b8506 0x6fc2d68385037a)))))) (q (q (q (q (q (w 0xaa404381cf048e 0xba421b82e30cb6 0x10a411082070492 0x554417823707fe) (w 0x6c30f82ed0062 0x166c2ad822d0cde 0x4c40be81d308ae 0x58c0a781ce805b)) (q (w 0x20403c80910a32 0xb4147823500e6 0xffc20284290326 0x554314882f046e) (w 0x187c17682ef0036 0x115c2ad859b045a 0xc4098866f03a6 0x109437a401b82fa))) (q (q (w 0x199c1ff83cb005b 0x5f409882e90e2a 0x211c4be83010036 0xd60be80310f56) (w 0x141c24786a90a59 0x10e41bc837b006a 0x1cc21e809d0036 0x20401ac17d058e)) (q (w 0xe8c0be80c3058e 0x58a076c01b06fe 0x53e4c283ff0852 0xba40a786a30ddd) (w 0x82c10689670122 0x1eac4be808100f2 0xe8c0be8031058e 0xde421e837f013a)))) (q (q (q (w 0x53e00d837b0262 0x3d400081d103d5 0x13c092812701f2 0x199c23a81930276) (w 0xdcc2bb857d0af6 0x3b41bc837b029e 0x7dc147817d0262 0xdfc04e82930522)) (q (w 0xd2000c43d0036 0xb1c040801b06fe 0x425b814f02fa 0x614883a3051e) (w 0x1c1a01ac8390aa1 0xdfc04e803106f2 0x14f41628217087a 0x6c0be80350002))) (q (q (w 0xffa000c291051e 0xb2076c7b712fa 0x199c38f896707f2 0xf241e5817d144e) (w 0xc4076802d8262 0x5f416380811072 0x10dc0d782e481eb 0x5ea07cc30b048e)) (q (w 0x1d6437783bd07e2 0xee40a680f90856 0x10f421c837903f2 0x5541b9837b05d2) (w 0x5f409887eb12ce 0xc41d286af0036 0xa3c00080d908a2 0x227c03740f98036))))) (q (q (q (q (w 0xf1415883b700be 0xc6c51b405f85da 0x259c21283f30566 0x5f4228836500be) (w 0xe94357813101f2 0x6c147800101b2 0x1be1cc830080bf 0x3e402f837302aa)) (q (w 0xc400080d908a2 0x162a000c01b02fa 0x162419b85750f9e 0x48c1ff80ed0d8a) (w 0x17e51389670792 0xc1404c87010fa9 0x5142c482f90032 0x3d41bd83a104ba))) (q (q (w 0x10a421287b906fe 0xffc2c583bb005a 0x187c17e834106f2 0x10e421b8a2700be) (w 0x364098817d0062 0x6c14780010f12 0x6a000c0010aa6 0x1a2c2a9402d86f6)) (q (w 0xc04174861f0ab2 0xd9418b8341073e 0x17c411806e80bf 0x4c40be801b0002) (w 0xf243f4405f886e 0x3b61bc855880df 0x155c01a85530d22 0x9fc216831912ce)))) (q (q (q (w 0x156207cc06f0602 0x902091c55304d6 0xeec00d80d90002 0x53c3458588829f) (w 0x53e1748001086e 0x10e421b880f0375 0x58c32d852e82c7 0x5140a784bf0b16)) (q (w 0x48c38f83a101d2 0x4202837f06f2 0xeec174806f01b2 0x17c07c84290632) (w 0xffc098817d0036 0x1be00d837b02fa 0x8644b5830501d9 0xfe43338557006a))) (q (q (w 0xd2076c33b066e 0x10b430f855705ce 0xd0419d80ed06f2 0x17c0378337062a) (w 0x6c0be813101b2 0xde4345830a80bf 0x6c000843705d2 0x10b2037c05f0f12)) (q (w 0x6c03783010732 0xc2a037c13102fa 0xdec1bc834b0c12 0x10e421b806f0776) (w 0x1be02f80010036 0x20c43c4869106e5 0xe94180896704fe 0x4c40be801b0d5e))))))) (q (q (q (q (q (q (w 0xc2c1a5806f08a2 0xb601681f900be 0x554123899906e5 0xc2c01682e90f12) (w 0x11440008031086e 0x6c1bc805f00de 0x6e41183a08003 0x262016c7ed12cd)) (q (w 0x1402d871100ce 0xb202fc0770016 0x5f409885670a9e 0x419380310d62) (w 0x419383010732 0xdfc193402d82fa 0x444495406f8002 0xf2c3608a090a4a))) (q (q (w 0x199c1ff819301d2 0x10f4286806f013a 0x187c1a082fd0036 0x1ac406c83a3005a) (w 0xc9c2b3817d0a9e 0xc400085690262 0x640b189a880df 0x3d42b1825d0522)) (q (w 0x50c17c805f053e 0x28241dd84290222 0x1bc3dc886907fe 0x159417680d90746) (w 0x187c1a082fd0036 0x1ac401685670a9e 0x5f400083270062 0x4193837b0262)))) (q (q (q (w 0x660468a9c8003 0x27200dc0010721 0x1f442e402d8ba2 0xfac2924031800a) (w 0x64c43a81c503b2 0x1ee45768a090806 0x13c42e4847280bf 0xdbc4b0406f86fe)) (q (w 0x153c3dc8aed1412 0x64c20283410ace 0xdf4000853b00de 0x76420f852480df) (w 0xefc5848b6100de 0x2824000853b00be 0xdec1be87b915da 0x1d24397853a80bf))) (q (q (w 0x41be837b00be 0x17c1df88fa80df 0x1bc1bc81f91506 0x221202fc37b06fa) (w 0xbcc136406f83b2 0x3b6342839081b3 0x3d62a88a6f0ab9 0x3e60c7879d0809)) (q (w 0x48e279899f0afd 0x4c62be83e70a2d 0x1b4a0a1c16d0aa9 0x1a6a0a2c4470872) (w 0x290c1df82ef0dda 0x18e20a7c5790aa2 0x15fc098814f103a 0x111c21c837b0702))))) (q (q (q (q (w 0x143c51285f114ee 0x14f40a28659096e 0x15fc09e853c8263 0x4c4223809d06f6) (w 0x4c653b838914ee 0x5161ff88270809 0xe420a7c4090721 0x10542ba41638262)) (q (w 0x5f6034829c82f7 0x125a0d7cacf0721 0x14f409e80010206 0x40e1c284f30a1e) (w 0xc0421883c90c4d 0x26440008162839f 0x40c2be416382f6 0x58e51c810382c6))) (q (q (w 0x5ee4e083510dd5 0x15fc0988379035d 0x6be0b187cd0206 0x249434f83650f4d) (w 0x40d741d194ca 0x256c0ab892e835f 0x7ae20a893083a7 0x15fc0c98abf0c6d)) (q (w 0x27420fbc1af0206 0x1af4098850f02f2 0x135c0fb86ab1322 0x1c3c2bd88450182) (w 0x58c279837b06f2 0x6bc081857f0a1e 0x14f44c880010d7a 0xee44db829c82c7)))) (q (q (q (w 0x15ec0608179037a 0x13cc31b837b0e1e 0x21d41bf87f3078a 0x143c0b181d906de) (w 0x6bc081857f0262 0x5f20b1c9910d7a 0x1f340a74179854a 0x4c41bc837f0afa)) (q (w 0x15fc0b185850002 0x2b744e841038206 0x55c05a83790e1e 0x29f433d871c8263) (w 0x58e5638548829f 0x1e2a0bec1410e9d 0x6be067855b05ea 0x6bc0eb81d91201))) (q (q (w 0x5b40c641af818e 0x31c2cd89dd1202 0x81e06782f483ef 0x2bec116cb070721) (w 0x15b4494858c8483 0x26432e857f009a 0xe142d68241168a 0x44c00082070e5a)) (q (w 0x6bc06885a503ee 0x33c2ad878a835f 0x6be06782f5035e 0xe142d283ab0b59) (w 0x111c221814d0712 0x2d142bf858d0522 0x6440d787290b6a 0xe2411641f7835e)))))) (q (q (q (q (q (w 0x1ca42da85ad081e 0xe140d7800103ee 0x7de4ae888a835f 0x1f426e82f5078d) (w 0x60c103c1af00ee 0xeb42c6422d835e 0x204250857f059e 0x16d40d785b700e6)) (q (w 0x81e103815b1606 0x34435c81f90eb1 0x9060828107109e 0x288a121c10500b1) (w 0x92611681af0ab6 0x2a7415581751369 0x166c0c380c70372 0x1cb4103822d035e))) (q (q (w 0x4141c4800305ea 0x22342c641b98492 0x24040758405059a 0x4dc0a881bf022e) (w 0x1cb42da81b90316 0x20417a80510afe 0x81c11681af00e6 0x3ae12481050006)) (q (w 0x6be2ea8109107d 0x21ca0dcc3e1083d 0xb3c3fb420780ee 0x9261ee832c845b) (w 0x140212bca1704d9 0x278c12b425b870a 0x29f4437824504b6 0x49212bc6c916c2)))) (q (q (q (w 0x3cc12b41258886 0x58c39889e3024a 0x10dc1bc8a170b6a 0xe0c53e412594fa) (w 0x49653e825b024a 0x6fc436803f11d9 0x95e1c28a7c807f 0x163212dc3790b19)) (q (w 0x29f421b83790bc6 0x110c04e81250822 0x97612b819302c6 0x7c2135c13d04b5) (w 0x58c13581c5086e 0x10442218257013a 0x2412135ca7d024a 0x95c54c426d8212))) (q (q (w 0x9ac136805913fe 0x2a4c53e81010aa6 0x9c609284110b0e 0x6f40c480cb0ca1) (w 0xa0e06588ec8313 0x9c40c481b716b6 0x494208855300b2 0x2a4c53e826b04da)) (q (w 0x13642a982828313 0x49420881891152 0x2a4c53e826b04da 0x2cdc12c886a84e3) (w 0x9c4008836b10de 0x29340c481bb02a2 0x9ac13681250822 0x58a008ca9314fa))))) (q (q (q (q (w 0x2741bc858d1326 0x1444574844304ae 0x4942088a7d0022 0xce412d401184ba) (w 0xa44443888c824b 0x1cc0a683df09b2 0x56c0ac84610306 0x58e0ad801111ce)) (q (w 0x15ac2b489690ac5 0x1a1400885650ade 0x95e1ef832c8313 0xe4212dc0110721) (w 0x1bc264425d84ae 0xcfc19e80070c3e 0x1ba135c00914b2 0x1f40b1406f85de))) (q (q (w 0x9c600080ec82c7 0xa0e2c783a70b15 0x1404279888d09e9 0xa4e0f180468513) (w 0xac614482ab8722 0xb3452e80010d0a 0xde4040837f00e6 0x56c0c1815102f6)) (q (w 0x27dc155887e85cf 0xde452e82e70806 0x56c0bd86850002 0x2040c1837f02a2) (w 0x400882b082f7 0xb0452c82b18d0a 0xb34040807306fa 0x5ec00c83430f72)))) (q (q (q (w 0x60c0ad868706fe 0xaaa0bdc163030e 0x1a1400882c18002 0xfa173c08102b6) (w 0xfe13e80410d2a 0x56c039838b0561 0x3c01f42b18102 0x1014313822f00a6)) (q (w 0x27427c843d10fe 0x56c15882cd05ce 0x3c001818302a2 0x61c0b1838b0102) (w 0x14e12b82c0807f 0xfa117c0df09e9 0x22342c4403f870e 0x22342b242b18b4e))) (q (q (w 0x1ce42c742e78e2e 0x11d217ec2e705e7 0xc1e29e85630e7a 0x16042be83a70af5) (w 0xa0a185c6850022 0xa0e00883a90522 0x1a1418582b105e6 0x3e416683bb14b2)) (q (w 0x11ea07cc4050802 0x150c2d285690e7a 0x5341dd82828563 0xbf2179c15b04ae) (w 0x95c1798403059a 0x20407c83370562 0x60c0bd803f030e 0xac60a6815b00e6)))))))) (q (q (q (q (q (q (q (w 0x15bc2da88050a91 0xfc07c83370562 0x60c0c3817b0102 0xac60a6815b00e6) (w 0x16d42a4868f0a01 0x14143eb84aa85e7 0x11ba17ec4fd09ea 0x170417e868f11ea)) (q (w 0xaac27f42fd8002 0x1a3c29d42ab8002 0x71415582fd09e2 0x643a580ff037e) (w 0x95c158822b0712 0x23418780110006 0xfc34380f9066e 0x61c0b1817b0102))) (q (q (w 0x56c0a880730306 0xc1c2bf422b829a 0xfc07c83370456 0x60c039815b029a) (w 0xfe040817b030e 0x111c1c081ab09f5 0xe0c2788291013a 0x3e628084f309ea)) (q (w 0x3e4000881904d9 0x198416084ec81f3 0xaaa07cc01101f2 0x4407c857f04ae) (w 0x1cc0ad803f070a 0xfe0b1808102f6 0x47a07cc2570ac5 0xb6c551416381fe)))) (q (q (q (w 0x6ae455858882f7 0xe42115c2570ead 0xa4456042ab881a 0xb6e0cf8a948563) (w 0xbf6072869f1409 0x14da183c19d1575 0x784023430b8df6 0x6cc2658808861b)) (q (w 0xdc27581d703b2 0x4fc10e80d2861f 0x274408a806f0866 0x189c01b84eb0376) (w 0x13e4277843d10fe 0xe0c27e8305102e 0x46c2798291061e 0x13d440a86010cfe))) (q (q (w 0x111c221808d0116 0x13ac1c384fb0a02 0xb3c14440d3806e 0x1cc01f84f30a06) (w 0x56430080990bfa 0x13ac24581bd0237 0x13aa09fc0d3006e 0x1c6208dc0370236)) (q (w 0x10413e84f5042e 0x111c04c8073102a 0xa6a020c4f30a02 0x1043268601102a) (w 0x75c08d81e50386 0x122c31380d3027e 0x13e4278843d10fe 0x10601b84eb09de))))) (q (q (q (q (w 0xe1c0fc8b83114d 0x13ac0ad81e50706 0x10602084f1006e 0x79422e80d50579) (w 0x13ca069c15b0e52 0xbac22187030cd2 0x12ac06985010a0a 0x13d404688150cfe)) (q (w 0x13ac27480870116 0x5d430240d3806e 0xfc0de81c30f82 0x295c16682cf0a06) (w 0x13e401b84eb09ea 0x13a404084f30916 0x1de41c388a68237 0x20440a811b0a02))) (q (q (w 0x13a401b84eb00ee 0x5644d687c08237 0x26402b860116b6 0xdc275811b0f0a) (w 0x10406984e909de 0x10618684e909e2 0x102069c6a50a31 0x21c17240418526)) (q (w 0x4fe1c580408237 0x15409a887309a9 0x6440a68188843b 0x22c26a80cf0e52) (w 0xe141c4821d0132 0x10401b8525168a 0x10432a813f1312 0x62601b813f0a4a)))) (q (q (q (w 0xfc2b882cf05cd 0x2d142b184470386 0x1cb42b7849500e6 0x14940828389011a) (w 0x1f403b84d5006e 0x4fc02089890312 0x63a09fc3910083 0xfe413c4189807e)) (q (w 0x178408a8acb0742 0x56c0578797076a 0xe841fc83d28513 0xa2408e81d9022e) (w 0x56c1da80af0f2e 0xf4c21383a08513 0xed4074819f01de 0xe8421381dc81d3))) (q (q (w 0x3a4427877b01ce 0xde414489d11412 0xed41bf837b0262 0x56c387874d0e3e) (w 0x39e1be854f0ace 0x89414c807b0595 0xa4013872881d3 0xa260108af6844b)) (q (w 0x271214dc99f0139 0x190a173c0610226 0x1cb408982fd13b6 0xbf60b680e502b6) (w 0x28405281ff0eb1 0xc562f089c5061f 0x1941738a310eb1 0x219a18fc00b00c2)))))) (q (q (q (q (q (w 0x56c0c6819105fa 0xc441988b4e85fb 0xc7c0c882fd136e 0x9d218fc15b000a) (w 0x15b429d85e1027a 0x2740fc838306ba 0x402083110662 0x6440c6819301ce)) (q (w 0xb2422e427582b6 0xc7c0ec870507f6 0x5c418c8007044a 0x6440c680e5076a) (w 0xfec0d3432382b6 0x20841c68b5f0b96 0xc7c06a80070646 0x5c418c819101ca))) (q (q (w 0x2adc0ad818d076a 0x64417e831f01ce 0x56c13a875903fe 0xc8c0678ab68647) (w 0xbf413a875903fe 0x9d618f815b0322 0x23403e8081152d 0x56c05a81d90f82)) (q (w 0x244c3414323863e 0x5d4538839d127e 0x56c5ac43278162 0xb6c5a685708653) (w 0x15b429d8a09092a 0x1041c48387013a 0x1f419380e70646 0xc3a073c15b04ea)))) (q (q (q (w 0x2a5a16dc72d0652 0x20407382db011a 0x9d418f815b00fa 0xf403e831481cf) (w 0x158a073c27501ce 0x2a0c020800104ba 0x1b0a13ac1bb0202 0x9d41c386850002)) (q (w 0x10407381bb0202 0x15245b883a684eb 0x24aa16dc5450a86 0x6240c54323816a) (w 0xc9e09d847c8313 0xca62218437111d 0x32c19dc19f0311 0x23dc0e98430868b))) (q (q (w 0x256c0fc80a5052e 0x29f401e81710eda 0x5c4120818c82e3 0x2d453e85e113a2) (w 0x5c40eb88f682e3 0x151419381f082e3 0x110c04e81c5086e 0x280c0ec88f683a7)) (q (w 0x5c453e884f018e 0x45c501424183a6 0xa240678937026e 0x904046808b09be) (w 0x74c0b88a7d036a 0xbf4121872c8483 0x156453e81d30482 0x31c02c872883a7))))) (q (q (q (q (w 0x5c42ac80fb1406 0x29f40e985e1007a 0x23dc3f981a68483 0x274408a80af02e2) (w 0x29f40e985e10482 0x27b418a818c82e3 0x29f40e9803d02e2 0x74e01e831482e3)) (q (w 0x34403082e70219 0x1ae43ac81f9014a 0x2a7447b406194fa 0x29f40e981b50626) (w 0x2812068c0cd00c2 0x3441da84f70632 0x44c0da884f019a 0x29f44f6818d03a6))) (q (q (w 0x7e42fe845c81a3 0x74c0da803901a2 0x213c0c680610016 0x1cb2030ca7d13da) (w 0x29f44f680610ca2 0x14fa030c171082a 0x1054221843703de 0x74c0e2819302e2)) (q (w 0x3460308a7d00fa 0x299c4228663034d 0x39447b808d0116 0x184068872905fa) (w 0xa3c36b406194fa 0xb3415b40d1856e 0x186030867082e3 0xeca120c2d10c15)))) (q (q (q (w 0xdfc0984243877e 0x83e10787f48263 0x2d42144c8530d59 0x115c3da42b7800a) (w 0xc5641c88b085a3 0x175a193c211119d 0xc324434b800a 0xd9e22b86be86a3)) (q (w 0x21821b9c8390f55 0x1dcc0204377944e 0xe6e4ea80408733 0x18a1cfc20b0ebd) (w 0xdc00d406387be 0x74605a81d0874b 0xfd21d3c98b0081 0x2c0d743a988a6))) (q (q (w 0x78e0f18a9a835f 0x1c9210ec38b0439 0x11c22543ab8002 0xede20e86ce875b) (w 0xe421e1c0370bb9 0x40f843c588aa 0xc9e102832683e3 0xe7a1e3c4531451)) (q (w 0x7a435a439f8426 0xf26045894883d3 0xeaa10ec0510439 0xfa41db43ab808e) (w 0xf2e5188662876f 0x15121f4c31108b9 0xb7c45a83eb9586 0x10dc0de81c50eca))))))) (q (q (q (q (q (q (w 0xfa21f8c0610886 0xfa653e82b30116 0xfaa1f9c41509bd 0xfde0dd83f59566) (w 0x3421f4c3e907e1 0x1fcc56c82cf0332 0x10dc0da810d022a 0x1d41f48a7d087e)) (q (w 0x23416f80610eca 0x110c21b83f711ee 0x1d616f80610eca 0x1d9403a83f50379) (w 0x184221843705be 0x22c1f9865080eb 0x6d619f81f881a3 0xfa602a80c9026d))) (q (q (w 0x156203ac0750ce1 0x276a1f8c553082a 0x1fca0ebc1d903ae 0x75c10a843104c2) (w 0x9861df833f067a 0xcfe36d84d10601 0xfce03081970ec9 0xdec55684430901)) (q (w 0x1bf21fac3f303f2 0x27421fbc43f086e 0x1aac47b843306de 0x2ab41bf837d02aa) (w 0x29f4221843707ee 0x18403a810307e6 0x2ab21fbcadb0ce2 0xfdc1bd83890536)))) (q (q (q (w 0x110c1fa83b50776 0xa6e1f583f314fa 0x7e413082d70cd9 0x19c456c86630402) (w 0x191447b86130536 0x29f403080750206 0x16740aa842c80eb 0x15d2130c319062e)) (q (w 0x36606c826f0efa 0x186030815b0ce1 0x9be14882e90cb5 0x1d2a14dc04f08fd) (w 0x66c29a43f3913e 0xf6c1c843f5891e 0x1006043826887ef 0x14b2206cb670721))) (q (q (w 0x1cd2207c50707ca 0x103220eca43023a 0x75429b440d8002 0x1a7220fc675095e) (w 0x109e317896710b6 0x1eec0e282d70bdd 0x1b2c216843107d6 0x10a647b8443086e)) (q (w 0x6641c5899f1011 0xb7c05980b70a82 0x1d940ff869d0482 0x10ae47b82ef155a) (w 0x1116060838715b5 0x11c40c9840315b1 0x1d40a683eb133e 0x5541d7842b088a))))) (q (q (q (q (w 0x1d94338807502ae 0xb12215caad00c2 0x111615980350dca 0x23dc21f863307d5) (w 0x1d40ad87650332 0x10a20ccc6710022 0x56c1f883af084e 0x44338807511ee)) (q (w 0xb7c1668198884f 0x23dc41b82d715b2 0x10542cc419987e2 0xdf421544158b0e) (w 0x5541c58445013a 0x66447b80110886 0x7141944429882a 0x1cd421983eb15b2))) (q (q (w 0x1d4214815b0eca 0xca647b80110ce2 0x8541b9837b041d 0xcfc18082c50466) (w 0xcfc14a8426867f 0x10a4180832904be 0x4447b83f10332 0x11c00d4199882a)) (q (w 0xca655c856c84bf 0xcfe29184130ab9 0x104e2c384190a55 0x50c1a48a6b14a5) (w 0x104c30f44158162 0x109e00883bf073a 0x19c40ce83590649 0x19043aa85df0022)))) (q (q (q (w 0xe74338836b0dda 0x8341048011077e 0x4f404e4209884e 0x4410487f286b3) (w 0x64c0f78b668413 0x8240e28443086e 0x8fe11f86408413 0x442138209142a)) (q (w 0x1bb43aa42098c2e 0xda41df839d0c5e 0x4430b87350ce2 0x8fc20a439d8412) (w 0xe742ef816d0286 0x290c317867106ca 0x82430b841d0e6a 0x8265bd81438022))) (q (q (w 0xdc211fc3390751 0x4342f043718326 0x27b45a7439d807a 0x29f41ea83908753) (w 0xa64074897e882b 0x1bf42a540e982ba 0x40f985470a86 0x4395854682bb)) (q (w 0xe1c345854e884f 0xa442ac855305d2 0x15742a98011006a 0x2dc10a81170fe6) (w 0x229417682ef0232 0x283c02f4215867a 0x156401a85570692 0xd2619b82030aba)))))) (q (q (q (q (q (w 0x1a2c000804100c5 0x1fcc45282e90022 0x10a614881170232 0x21c04481bf0a5d) (w 0x10a425f82e30857 0x1fcc00881110522 0x229417481170232 0xe2c47a85648853)) (q (w 0x4e423b8001028e 0x187c1a0858d066e 0x45c08c87f30692 0x10a410a80b7015e) (w 0x278c3484429914a 0x10de2c785b504ce 0x10dc2b7838b028d 0x4643f985a70b5e))) (q (q (w 0x187c1a08429022e 0x4643f982150692 0x2dc45280af022e 0x10a641785808683) (w 0xc141fc85db0311 0x15f43428103085e 0xcdc3f980c30af6 0x8dc1a08429105e)) (q (w 0x2bc10a83490c3e 0x4643f982ed016e 0x143210ac8a5022e 0x9de2b2852504ee) (w 0x141c148808905c5 0xaa21a0c4ad0a22 0xd0446c85890ce6 0x146a13bc01104ee)))) (q (q (q (w 0x9dc2d3856f11b2 0x9b40b280c30d5a 0xe1459b8383105e 0xfe430f833d046e) (w 0x10bc12281fd0776 0x2d419b821510de 0xba408880b7015e 0x4643f982ef05da)) (q (w 0x3820b2c8a5022e 0xb94070c245048e 0x435385ae842b 0x95c02f8147070a) (w 0x85408b81190fe6 0x4417481110112 0x1fcc45284c30b1e 0x6fa02fc1170232))) (q (q (w 0x7cc02080e10236 0x10140c980010a92 0x44409c805f0a66 0x1fcc2c7801105d2) (w 0x22940b281170232 0x4e40f984b080bf 0x10140c98001006e 0x204429f40e182ca)) (q (w 0x10140c980e104de 0x229402f81650002 0xe24141858881c3 0x9442e4886f09ea) (w 0x53400c845b08ee 0x2bc294853f0376 0x10bc1dd8111016e 0x4643f98257114a))))) (q (q (q (q (w 0x10140c98001022e 0x21bc215411b82ca 0xb8c1548245048e 0x43f983910082) (w 0xba4088811b0522 0x1fcc12b88a50022 0x203a08dc1170232 0x12bc25c81bb0522)) (q (w 0xeec00881110236 0x4643f98257085e 0x444191411b822e 0x51e08b81190fe6) (w 0x4643f9825704b5 0x51c1998001022e 0x17e02f80e10236 0x14f4070c00103e5))) (q (q (w 0xe14455857c8237 0x46c020829309e6 0x6fc20280870326 0x4e402f80c30aea) (w 0x45c0b282e90222 0x4b43de405f914a 0x51417c82351362 0x8cc10f821b0442)) (q (w 0xacc01a882f0c3e 0x2bc3f9816500be 0xbb408b8119016e 0x187a02fc8a505de) (w 0x187a088c4bb0966 0xefc3aa4117867a 0x4b63a882de8237 0x14ea0a2c3eb0755)))) (q (q (q (w 0x150a0a3c4b50396 0x15ba0b2c547078e 0x442b18565120e 0x87e1408982842b) (w 0x8de2a889070ab9 0x73a07cc0f90429 0x8dc2a941cf8dda 0x3e41c381cf0d0a)) (q (w 0x2ac0c0802a81f3 0x80c11c8233047a 0xae1808093051a 0xac37680f50aa5) (w 0x1d7400c80f904ce 0x1bc05b80af103e 0x21ac53e88570776 0x6fc0a688a906de))) (q (q (w 0x10cc08a81bb007e 0xac42d2402b83b2 0x15fc2da858d0b5a 0x2ae1c587e48127) (w 0x99c39d83950125 0x9fc00082db071a 0x24c1c387e48127 0xd841dd8a4f0156)) (q (w 0x21ac08a81bb029a 0xf3c0ec843306de 0x215c015860d0602 0x2440ef4093816a) (w 0x215c05a802b0126 0x7642198115037e 0xe1c00882708057 0x8d2049c2670082))))))))) (q (q (q (q (q (q (q (q (w 0x1bc05b80930102 0x76445482ed053e 0x622049c02b022a 0x1bb41fd80090d06) (w 0x3b2055c0b7015e 0x441a5881f088a 0x401582670082 0x10bc1c580ab016e)) (q (w 0x76405a8093121a 0x9d2076c06f070e 0xb9c01f881f088a 0x10bc1c580ab01da) (w 0x2dc05a8093121a 0x99c01581d900de 0x9b459b4093870e 0x764037836b0202))) (q (q (w 0x1bb402f816281db 0x1bc05b800f0066 0xfec0c4403383b2 0x12c08f805f0256) (w 0xe3407d81bf0066 0x1bc05a890d085e 0xce04980ed03b2 0x244410e821f1285)) (q (w 0xe3407589bb137e 0x22a40dd8001007e 0x250c14080d8807f 0x12e4df804d043a) (w 0x154c2a787570ab1 0x270c0678135131a 0x2dc11a804b031e 0x4da025caf90002)))) (q (q (q (w 0x3ac0258187012e 0x1ea427a404b871a 0x22a401f804a812f 0xa7c00c81bf0376) (w 0x109408c81151152 0x2dc057803306c2 0xac17681d900de 0x2122019c09301da)) (q (w 0x18c2b1403f8d3a 0x15bc2a7861f007e 0x1bc05b80410aca 0xa4c34584fc8097) (w 0x44174829100c6 0x24c076804b0712 0x36601580330002 0x64c06c81230a79))) (q (q (w 0xf3c376833d080a 0xe24176806f016a 0xac05b861f0066 0x88c135827881b3) (w 0x6458f80a30302 0x36430781bb1152 0xcc0ec80af016a 0xac05b861f01da)) (q (w 0x36419682f281b3 0x36601983890022 0x3642ba805309e9 0x14e01983890022) (w 0x15642a88a8b0455 0x2400780130aa6 0xcc025838900a6 0x4015809301da))))) (q (q (q (q (w 0x14e15981e68097 0x12c029803f0c3d 0xac03780b70066 0x187c38f895e8067) (w 0x2a2c031403f85da 0x154c41c855d0aa2 0xfc004800f0026 0xdec1bf80ab00be)) (q (w 0xcc1e6836f10ea 0x1bc00080b70056 0x9e44f6402b83b2 0xc7c08a830f0fe6) (w 0x76401585e1007a 0x2be447f85ec8057 0xfe00288fe8067 0x177a025c3a310c9))) (q (q (w 0x190408d8a2702da 0x173c20140539486 0x290c39b81da8127 0x14b2055c835083a) (w 0x97a06cc52f060a 0x3b628483e10822 0x2f409781290139 0x3cc01c80a116da)) (q (w 0x7c0268539008e 0x3b604c83a301da 0xb5c07ac9630a95 0x14fc123889b04c6) (w 0x15142a480470002 0x2a742a640f994fa 0x1e144d880f9019a 0x845b7861d0c96)))) (q (q (q (w 0x17f404082fd0a82 0x640cf80f4822b 0x7c07c861d0a9a 0x2042a080010a7e) (w 0x63c32580470a92 0xbf42fe811510e6 0xe044d840f58102 0x21cc3258267003e)) (q (w 0x3e604082fd0bfa 0x26c4437811d13fd 0x192c30e82670076 0x70c0df81590302) (w 0x15242a0853f01da 0x3e4010808105fa 0x3b429f40218bfa 0xbf42a4802101ea))) (q (q (w 0x107402940218102 0x14e14386e28077 0x11c00086230a7d 0x56449e40ed8a96) (w 0xa4c27d808b0132 0x117c01b852d1282 0x14b414984fb0caa 0x10042d140f5806e)) (q (w 0xe1404c85890ce6 0x3d406780550e52 0x2d142bd80410886 0xdc296829309f6) (w 0x5942a540f59282 0x45603e80dc81f3 0x1a1208cc0410035 0x47e13380e7070e)))))) (q (q (q (q (q (w 0x99c07380110231 0x1840084119823e 0x14b452485aa80c3 0x47e0618b1d07c6) (w 0x172a091c0051349 0x23c08a412985ae 0x4a408c80050006 0x4a61bc8060822b)) (q (w 0xbf2095c38300c1 0x1d6422e806900ca 0x102c253406982b6 0x1cfc0df41358932) (w 0x2c6058814a82c7 0x52e03b807d0951 0x2742db89930cbd 0x1294223838906f6))) (q (q (w 0x5960bb83db0be6 0x5520e7c27f0f61 0xf9c08181df86fa 0x8560bb83e1065a) (w 0x8541f387b10205 0x8561bd81770be6 0x1c7c145829506e5 0x6941b9421d85ae)) (q (w 0x155c10e8214834b 0x17cc1be83e50b2e 0x40c1f0832d06f6 0x12f210ac17707ce) (w 0x1ec40d2828f0f1a 0x55401d85ab089e 0xf8419683e70206 0xb5c1f281770be6)))) (q (q (q (w 0x5dc2f983e70206 0xed414c8774843f 0x24a111c3bf0486 0x40c1df82d7057a) (w 0x6a41f0832d07ce 0x24e10f81770be6 0xe7c3d78957147d 0xcb41f3810305ae)) (q (w 0x165c2f9821507c2 0x24c10f81770aae 0x1adc51f422b87ca 0x155c2cb843f0872) (w 0xf9404985ab043e 0x17cc11583c10776 0x8ae1f0832d02ee 0x8ac1b183830ff9))) (q (q (w 0x16ac10f82150dee 0xb5c0bb83e50126 0x5dc1f381030be6 0x8561118a428127) (w 0x40a10fc3890125 0x5940bb83e705ae 0x11dc3e284648447 0x122c13d85028457)) (q (w 0x23453887c08467 0x1ca403e881503a6 0x8d62f3815b0526 0x23439680f31335) (w 0x52211bc041048e 0x35411b867f0116 0x140418484fd046a 0x80418183890bce))))) (q (q (q (q (w 0x52648e82930836 0x14040ad81e500d1 0xe2411ac2930bce 0x13f20a4c91d0292) (w 0x13cc14883810d02 0xe2425582eb0082 0x8ca11bc2930292 0x91c13182cd05ae)) (q (w 0xbac02380410816 0x2043d182930956 0x5241498389046e 0x1f404c4149923a) (w 0x29e05381c28467 0x10211bc8290131 0x86411b42398f2a 0x254a11bc041048e))) (q (q (w 0x8e211ec191019e 0x1a426f84610522 0x2d143ff88e7070a 0x224a11cc07d00ee) (w 0x2343c581c3030e 0x1f40078051020a 0x94411c814a84a3 0xac426f414b8836)) (q (w 0x56422f861108c2 0x2e45034239829a 0x8e40e187c1037a 0x9465a282fd070a) (w 0x1ca41c282390479 0x2d140a4825112a6 0x7d211cc14b0836 0x4dc09c818f0326)))) (q (q (q (w 0x75421e823d036e 0x8e402a80cf008e 0x8e402a80990296 0x8dc25f42398296) (w 0x12f45a284b7070a 0x130c11884be84a3 0x2d8c0678729070a 0x8e425b8251010e)) (q (w 0x102c5a2814b0caa 0x145a0a5c1490082 0x7841c2837f01a6 0x52c4a381d505d6) (w 0x1a9429840d3808e 0x107c01b8b3906fe 0x52e023841b01a6 0x34c0a583850a5d))) (q (q (w 0x2b4427940d3806e 0x104133828f0522 0x2b0413684fc8297 0x26c405784f303ba) (w 0x5340a886830cfe 0x6340c7834b1366 0x10413380990296 0x179c14984fb005a)) (q (w 0x1c9c279414b8746 0x10422380730fc6 0x34c149804709f6 0x21dc27f41dd8292) (w 0x8dc27e846906f2 0x13401784f30432 0x1040ee80990296 0xa4c20d814909f6))))))) (q (q (q (q (q (q (w 0x42402c414b81a6 0x8d439682fd03f2 0xa4c277802d0a02 0x5240a581dd8bce) (w 0x1f24210414981a6 0x19f4255843d0a02 0x106c0a48087008e 0x2fa0a5c29301a6)) (q (w 0x52c33484f3005e 0x21c045808d0cfe 0x102c25582eb0292 0x34c2f38293005a) (w 0x26c400f85fc81a7 0x99c2798081056e 0x179c149802d0082 0x1e2a00fc1dd0746))) (q (q (w 0x78428d82330aba 0x21cc23041498a92 0x163a0a5c655131a 0x642118c5bd01a6) (w 0x146c08280c700b2 0x152414981e10a02 0x44c1188a01140a 0x15742ce81bd0386)) (q (w 0x52202cc0370a66 0x140428d878b00aa 0x15742a4829303c2 0x14cc0d880370a66) (w 0x11820a4c059006e 0x128a0d8c05500a2 0x62403985bb0736 0x6c411989370296)))) (q (q (q (w 0x31c2c083890b4e 0x140428d8b4502b2 0x152414988fd03c2 0x5240df816903b2) (w 0x8c402c80370a66 0xd14015800680b3 0x16f41c2813713f2 0x6c40a880d3019e)) (q (w 0x140428d858f08c2 0x152414981e1011a 0x167403381b70366 0x1641c780370a66) (w 0x118403e823c80cf 0x23404585010a36 0x14cc2a4829303c2 0x1660338059006e))) (q (q (w 0x16d4149837f0a01 0x412d405980b2 0xcea02cc059065a 0x1da44ee888b018e) (w 0x82033c9170376 0x22425840219232 0x52e1c184948293 0x128422983d7027d)) (q (w 0xb5c252849506fa 0x12541c38199093a 0xeec193413f8296 0xb341c883ed026a) (w 0xf5c24d84930d3a 0xb5c252833908a6 0x52c1c28a788297 0xde4250414b893a))))) (q (q (q (q (w 0x8ea0a5c3810296 0x91c23181698502 0x8c620a80588363 0x122c24f81b10931) (w 0x52c1c4837b0942 0x52c0cc41b1827e 0x8d639e84628297 0x128419c813f0922)) (q (w 0x6c424e82d7094a 0x8de0f08490827f 0xe4211cc0010d4d 0x52c11dc00114f2) (w 0x6c424e83d706fe 0x4fe09f82d7094a 0xc044b382950349 0xdec0ef814b8db6))) (q (q (w 0x69609f84930936 0x1274124837f0475 0x6961bd81a50022 0x123c2468b4514f1) (w 0x7cc0d8c037046e 0x124c43e81930002 0x69425084630282 0x123404086550922)) (q (w 0x7ce0cc839083bf 0xe245738001070a 0x77e0d881df02ee 0x4f4113844d0929) (w 0x128424682c90922 0x4fc426849d034a 0x89c47280be844f 0x40d881a50942)))) (q (q (q (w 0x122424881df0916 0xada113c8d10116 0x11e44bd805b1106 0x2cac24e42378566) (w 0x1402d88830477 0x1284248848b027a 0x8dc246804d034a 0x77c46882270132)) (q (w 0x11e42444249827e 0x4fc11380990492 0x123209fc46311a2 0x40b142278476) (w 0xe4248813d0922 0xa0402e4163811a 0x4f41138387092a 0xe0c0cc405d8922))) (q (q (w 0x12541c38ae70722 0x10c022805d009e 0x69425080010362 0x6c1c38ae68087) (w 0x1160d8824d0332 0x91402281690929 0x10e0d284a10086 0xa0402786f10931)) (q (w 0x7cc5738387092a 0x26040218109093e 0xc046846302c6 0x12840ef848b027e) (w 0x10e00081b1034a 0x116231817d090d 0x13e01d81170cd9 0x123c24880010089)))))) (q (q (q (q (q (w 0x10e0d284a10086 0x245a022c32500b1 0x1764e8888b02d6 0xa4424c82cf0b21) (w 0x90a084c2b90576 0x16208bca15036a 0xee402c413f8b8a 0x198c15a8a1482c7)) (q (w 0xb5c1b9416b80b2 0x6961e9805882fb 0x2cf20d8c74d00b1 0x1ec01941b595e2) (w 0x17b40ad895909c2 0x2341c485f315f2 0x2dd42f940338716 0xabc019c0330712))) (q (q (w 0x14741868001070a 0x16da0f9c72d03bf 0x15411942278b86 0x140f9883d0467) (w 0x5640ef423b837e 0x4220efc23b09c2 0x19542c180730432 0xe2c2b888c916ee)) (q (w 0x77c02c85a90066 0x29f2019c1c303e6 0x2c00280750bf6 0xfe01f80588213) (w 0x14da0efc0010d75 0x430c423b81a6 0x93622085208493 0x6e2128c001072d)))) (q (q (q (w 0xa6c2b641b98002 0x97e00083f684af 0x1620abc15700b1 0x17ec02c426b8766) (w 0x7d600081f484df 0x162138c3a3053d 0x41f74275877e 0x9ee1d182a084ef)) (q (w 0x162141c29900b1 0x41ca428b875e 0x56e0ad8058852b 0x7ba0afc15f00b1) (w 0x430a41ef8002 0xa6e1d187208533 0x16214fc75900b1 0x1ca402c42a18e6a))) (q (q (w 0x83e10780588553 0x162157c42300b1 0x431142b58c76 0xaee37480588573) (w 0x16215ec70d00b1 0xe8c46442db8e6e 0xb96000874e85c7 0x162173c3a306ed)) (q (w 0x198c02c42ed9146 0x7b600081ec85df 0x162179c9d300b1 0x1db402c42f993da) (w 0xc262f080588607 0x162191c84f00b1 0xe8c1e843259066 0xcce5178058865b))))) (q (q (q (q (w 0x16219bc87100b1 0x211402c433b9042 0xd061d1886e867b 0x1621a4ca4300b1) (w 0x20d402c436f8c82 0xdde3bb805886e7 0x17221c7c3a314c5 0xe8c54643918002)) (q (w 0xe5e1d18a4e872b 0x21b21cfc0011569 0xe8c34243af8746 0xed61d183b68767) (w 0x25d21dbc3a315f1 0xe8c58443b98746 0xf061d18aa4877f 0x1621e3c3a3166d))) (q (q (w 0x2c4402c43cd93be 0xf461d18a54879f 0x1621e4c3a30791 0x210c02c43d3969e) (w 0xf0e00083c287d7 0x26c21f6c3a30e05 0xd4402c43ef8746 0xfde1d183fc86a3)) (q (w 0x1620aac15500b1 0xf402c4297852e 0xff65538058807b 0x162197c32f00b1) (w 0x92c02c42f785ee 0x100638480588497 0x201a202c0010e35 0xe8c01844118746)))) (q (q (q (w 0x18e00080628063 0x16220ac3a314b1 0x29ec02c441b8e5a 0x90e1218058883b) (w 0x2a4a1d8c3b100b1 0x440844218746 0x4c609880588847 0x9720d7c3a3035d)) (q (w 0x16212ec3a30002 0xc1c02c40e781ce 0x461d18010860f 0x162187c30f00b1) (w 0xbf402c43cb8796 0x74e0e9805885fb 0x21e2212c3a31081 0xe8c53e44298746))) (q (q (w 0xaae00082aa8857 0x78a18fc31f00b1 0x89402c41e38002 0x53e1d1814e844b) (w 0x2b21cec39d00b1 0x46c02c40ad8002 0x3a607480588237 0xcfa1d4c3a900b1)) (q (w 0x85402c433f8746 0x10de0008722842b 0x16221cc0010ff5 0xe8c091421d843a) (w 0xee01d80588247 0x162055c0ab00b1 0xe8c12d406980d2 0x26e402c425b8002)))))))) (q (q (q (q (q (q (w 0x19e1d18066887b 0x8c61d180010461 0x162000c0010189 0x13c02c40c58296) (w 0x52e1d181f6809f 0x16202ec3a300b9 0x7cc02c4117822e 0x7ce2f2853080b3)) (q (w 0x7de4a680d312a9 0x1bc34e43a38036 0xe8c19e82610176 0x1bfc21482d70be6) (w 0x33c01480c9062a 0xc4400480050006 0xe140cc838b0712 0x253c134894c8053))) (q (q (w 0xb5c2f9801b0082 0xe140cc8389010e 0x13944a640c9851e 0x4e40ae8041129e) (w 0x1c21680f10776 0x9fc146806f0f76 0x17cc0d18347077a 0xc0410b8221003a)) (q (w 0x98406482c905ee 0x1e441388155067a 0xe241bf8311000a 0xa449a83850716) (w 0xe4c28c401d80fe 0x250402381e10a3a 0xeec1f4813902ba 0x58c13581b707e6)))) (q (q (q (w 0x1462064c62f0be6 0xc140f0851d0f02 0x3c64a78941008e 0x3e407083c5044d) (w 0x9941b080c901e2 0x18bc34e806f0092 0xbec17f85f3077a 0x1e7c3ae8217059a)) (q (w 0xc44004801d0596 0x9540cc838906fe 0xe1449a80030716 0x18f4033401d80fe) (w 0x19e01581b3036e 0x24d400e82a912b2 0xa41c2837f00fe 0x1b541ff81a6803b))) (q (q (w 0x6dc19689370ba6 0x63c154895902ce 0xa41c4837f126a 0x32600e805500fe) (w 0x4dc0588a4b075d 0x3c63c882708163 0xef41da82650481 0x1d7416682fb05fe)) (q (w 0x1241ba80f10f3e 0x1456680b101f6 0xe2c12a838906fe 0x7dc01483850006) (w 0x7402a807f0192 0x6642f9801a8053 0x13943a4404983ee 0x85c00d844f0ffa))))) (q (q (q (q (w 0x12416b81cf0592 0x3240fb802902aa 0xe2c1c4807f003a 0x6a00ec3850332) (w 0x34c2d94029861a 0x34c00d40498b16 0xe2421b845e80ab 0xe1406888a1061a)) (q (w 0x23400e808b12a2 0xab40b980708163 0x17aa036c2c700da 0x1b2038c1331276) (w 0x1e40af82ed0506 0x3261c4845e80db 0xa41f283e100da 0x1332014c0b1003a))) (q (q (w 0x7403840d192a2 0x34405880790132 0x662014c01d0052 0xa60148071870a) (w 0x6fc0e1805101b5 0x2c40148b77020a 0x17344a0401d803a 0x17cc0a2801b03c2)) (q (w 0x3449b83cd00b2 0xe2c1c482610622 0xe1444b82e300e2 0x2ddc32a805106fe) (w 0x4140df801d03b2 0x7aa00ec0b10052 0xfdc00d405986c6 0x27406984f480e3)))) (q (q (q (w 0x8ec29440b18a0a 0x1f1425840db806e 0xdda07cc5450a76 0x10207dc30703f2) (w 0x382099c0371426 0x17ca0aec4030326 0x1eb428f4167870e 0xb5c53b417384ea)) (q (w 0x2d941d241a38be6 0x44608884348367 0x5520a4c1490a7d 0x22342a941cf8706) (w 0xb3c10b822e83c3 0x3340778503082a 0x29e401684f3033e 0x35454540ef813a))) (q (q (w 0x1a7c40a808b0322 0x3bc40489dd0032 0x3be01684f9013a 0x1b8402e81c503e9) (w 0x624281819b0702 0x205453c8019019a 0x13e41bd80ef13fe 0xe24016809d09da)) (q (w 0x137c12384d4805b 0x21c0458651138e 0xe24058405d8856 0x1bcc2a6402d805a) (w 0xba44cc40ef883e 0xa4412385a10c5e 0x135c2cc858701a6 0x14ac1818b45070a)))))) (q (q (q (q (w 0x110c02088990f86 0x2cc18c8313006e 0x161a0fbc0b70172 0x7dc18983030572) (w 0x90451342218632 0x84610882210b3e 0xc0c108806309ad 0x2e405983190626)) (q (w 0x18e2c381f7016e 0xf7c108c1f70035 0x2dc26b80630826 0x1682110c0b30172) (w 0x7140e681cb0222 0x44618b8319041a 0xc6418982210575 0xdec3b741cd8426))) (q (q (w 0x104c0e682110dba 0x40f6420d80c6 0xe04273859906c6 0x1b742cf83d504c2) (w 0x2cc487852b0222 0x104c10880b70172 0xe1c106859b00c6 0x7dc1c4809d039a)) (q (w 0x1b743b7838906b2 0x734108820d0b36 0x2cc48780630826 0x60fb80b70172) (w 0x6642d081cf0c5d 0xaec2c380110816 0xc64189801b0572 0xf6c0fb85870426)))) (q (q (q (w 0x428987450b3e 0x18e04183ec8003 0x2ce133827b01cd 0x6a05bc1cb05a1) (w 0x107c29040b98812 0x24c20740ef81de 0x9f42e382528223 0xef421c8426839b)) (q (w 0xa1413f838709c6 0x10404e8053054e 0xa1c1c582a304ce 0x73e00081ff0c4e) (w 0x6a042c0650109 0x59e133804102ce 0xbbc08d870b0799 0x9640cc82f102ce))) (w 0xa9413e81f904e2 0xb0c1808095070e 0x59e0e78065057e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,229),(3,1026919682631073927),(6,1026919682631073931),(8,1007731),(10,80273610948624),(11,138851822311340741454767479436266256547874),(12,9335079424828693086347),(13,8188248126),(14,14429937839),(15,1035923582142300223),(16,968376736503873600),(18,68915671629080378624761991),(20,118210050777226),(21,139100771770541),(22,8523359635189950996526),(23,14429921343),(24,837770147146031219),(25,74961887160650264221007992),(26,14497112150),(27,516155),(29,1139547609688113266),(30,846779546564911218),(31,8486470661086043594866),(32,639039),(33,1761304),(34,9335174026812032729202),(35,524351),(36,138554169442367),(37,9298280541962477576307),(39,76473745609630875402125426),(41,114912857038895),(42,68727664984155),(44,4612194984015260409898),(46,579418204965048539440198082647),(47,1139547609419358381),(48,15704973435),(49,968387731620159603),(51,5132043911671789953787130092413043),(52,1017931176080760946),(54,968376734557823090),(55,139101979762861),(56,1116992771334234174),(58,15704932475),(66,963886330949066886),(73,126451823632439),(75,52592516368292468266491950),(77,4464621029226359300121),(78,11677450286),(79,873790146729820294),(80,873792345753075846),(81,873796743799586950),(82,124804368777350),(83,463043378348817685419123589183),(84,9150458859502760444038),(85,9335174021863827759218),(86,64877293453371),(88,16912859182),(89,7896156836881067597970),(91,508942495980576797),(92,68727396458558),(93,1026919682631073959),(95,7932942225992777425031),(97,14362820694),(98,596756620582887341970186322034),(100,788210208400785510),(104,968354193495605302),(105,8389353535),(107,819750800968704134),(108,8634112156672665083962),(109,16912957503),(110,113809789468807),(111,517963990832963654),(112,35738289111088),(115,102816619053134),(116,8634044614227690414194),(117,1080966727188471920),(118,16643940416),(119,16912957501),(120,1080979922871271539),(122,126453904359487),(124,8634004036744892645435),(125,9187564044872695849074),(129,14362787926),(132,1053948977983152251),(133,837765199746654346),(134,1053937981860438154),(135,1053944579064422538),(136,1035930181091385399),(138,136903090692231),(139,76473745623131776531898482),(140,117661637238967),(141,1139547609419292786),(143,623994323835474682788859879471),(145,6863013050369096867955),(146,1058412439932821594),(148,16174735483),(149,13893034107),(150,1053909937132372023),(152,132503701987442),(153,69520097334600588331769919),(154,16912441368),(159,9298276030114432434290),(161,16711630971),(162,136355146809408),(163,113254932652091),(164,4295450651),(165,626472622134709627167687671923),(167,8634004031247066071066),(170,121510464962674),(171,102816485367922),(173,102816619585650),(174,9187577545768053489712),(175,102816350888050),(176,950361788171845811),(177,124258908258418),(178,16643973175),(179,8634044616428324569239),(180,508950193568604177),(181,9335174026259458310258),(183,118210855911559),(184,977345996164579350),(185,616568192985699061862599409712),(188,121510397894811),(189,139104932765880),(190,9187514494833246453960),(196,1121499123901980838),(204,15705235579),(209,126458401308791),(210,9298276030114096889970),(213,8485984215147790065690),(214,55313890820063541456216090),(215,8670811987839701573747),(216,124259109585010),(217,6862846396840845164603),(218,510065452140415437517313400849),(220,67077927297079),(230,70730130377758184481865866),(231,116012504178870),(232,9335137971623983227054),(233,6936818045460558168178),(235,1139535512979595432),(238,1035923582142529599),(239,68727396327486),(240,878265155162136598),(241,1135039051855233071),(242,118209782366271),(243,13087727702),(244,463901001343385614),(245,486447589735653418),(247,35738289143864),(248,35738289143856),(249,131953878499389),(250,35738154893360),(252,15705358563),(259,102816619479187),(260,12483256440),(263,1139542662825287794),(266,626472923849592661209804882034),(270,5050916747929848800382988725010546),(271,96215253868599),(273,14563598391),(274,896319142465953906),(277,563008782595481616),(278,4464643538427195088921),(280,128650981564478),(281,100617059254407),(282,508963937799643160),(283,534855083633995103041322344586),(284,7919722555),(286,56524034377051842955886655),(287,4464643552723061112888),(288,119311441690744),(289,1139547610090717298),(292,67076048273463),(293,107214867447922),(294,1135039063197696064),(295,3948013103325701857297),(296,62129386946608),(299,1080977167783157775),(301,7919788094),(302,67077927526462),(303,67078329974839),(305,65289927034748691030958154),(309,134155586912370),(310,129205234262155),(311,7158178972145177116786),(312,116562393710707),(313,103916332548273),(314,139104933027954),(315,545000433883349048),(316,16644513965),(317,117661905338483),(321,118211661160562),(324,9334903783343110029358),(325,134704335839346),(329,516143),(330,62129655382064),(331,8523364138790316728434),(332,35738154917936),(333,9298280537014675341427),(334,117661972979858),(335,1017928977057505394),(336,1139547610761887858),(340,842273746773524594),(341,1135035761441030206),(343,101167351881842),(344,4243233078744281964594),(346,124259646742642),(347,8486470650642897944723),(349,1099002568255373426),(350,972895729294139506),(352,8188248111),(360,62126769537071),(361,9187505488733838868674),(365,9335174021861613166706),(367,15704481816),(368,75264524628593670855655618),(370,35738087718941),(371,9298280537015010918515),(375,1139547610090455154),(377,76171477238698530483658866),(378,1080966725309087856),(380,842274297670066290),(382,842273745968218226),(385,1099002566443196530),(388,846779546565165170),(389,76169189333482645093826608),(390,516151),(391,56524034345510701504708722),(394,972895730300936330),(399,102816619323506),(400,299617156619161784526542594073),(401,842274297670320242),(402,1139534962686836850),(403,139104597401805),(404,8855473096552094556231),(407,7932942225440538411122),(409,1098993770350174322),(411,1121511768487010418),(413,8670816494190054449266),(415,107214866964595),(416,1062978718233084019),(418,1121499123834757255),(420,1139547609687883890),(421,8486344547653704138899),(422,1117024664621220008),(424,968376736503914610),(425,34156102471265843266838545),(426,8744238626131537256495),(435,563012080190742557),(439,1139547609419415666),(440,118209782366265),(441,1139534962821079154),(455,623997044287575753677247668339),(456,35737886384145),(458,69520835470089108868227118),(459,136353804116083),(460,463919145969770518),(461,4464575984432314523670),(462,70729097265501268822294642),(463,35738154827823),(466,8188248123),(467,481935193411149850),(468,69520134538887693346193522),(469,136351656656960),(470,1080907345573568550),(472,1139547611097440370),(473,126458199466099),(475,136354877857907),(476,4665486585323319638737845700706419),(478,16644489273),(479,1035941171979771982),(480,1117005965272440910),(481,55313890820066290302410778),(483,8707921660864936099955),(484,7932942225441947869299),(485,76473745370909305805553778),(487,76473745650164369412382834),(488,6863017558368448749683),(489,69520134534379144305754226),(501,1017931725567844466),(503,69521167655616869062197363),(504,15705071739),(506,1116994966531817529),(510,9335110950026084720754),(512,118761685409906),(514,68727396327483),(518,102262500753470),(519,1035930181091385402),(520,76171514199764863649734771),(522,1044962120431878259),(523,8633913976300372017275),(525,842273747041992818),(526,9335174021863425343602),(528,12483256435),(529,35738087784477),(530,6899902032168378056819),(532,119311172780147),(533,15704481907),(541,1117024664419229808),(542,100616455217266),(544,1135039063196696635),(548,9298240005715526164538),(556,752166015869927494),(559,1035908187906162790),(563,58639802135330033620893830),(572,118761685377159),(580,80273610948632),(614,819735405792378934),(615,837749804301860922),(618,927821796849270862),(620,80273610948698),(622,1080944184179867760),(623,1053922586415644778),(625,9187577558973267247304),(627,1135006073687965820),(659,1117010367815032890),(744,12215238719),(746,129205167079563),(756,12483256427),(758,136354878636151),(760,136353804632183),(761,136354878374007),(762,8855198355534348337206),(764,102266258858047),(766,118209782169742),(767,1049465170840576134),(771,4464621029226359283768),(775,139104596893867),(776,963850593868234838),(779,16912957563),(781,1134987379708313724),(782,80273610948672),(783,1139536064882999490),(787,1026937277300465858),(789,1117019165250478158),(790,8855473083357954695207),(792,1135043459901522039),(794,117659958960192),(799,1117010367815278650),(807,7932924192900087103622),(808,102814740168794),(809,1117021365884346474),(810,102816082477195),(811,69521204589669852747317382),(819,9335174030109896622264),(824,15704998011),(827,1035930175722233917),(831,783706608773414958),(833,1035923583082487942),(836,102816686727315),(838,4464503913093844484121),(839,549504033309073455),(841,69521204589668203077492890),(846,1026940026482163906),(847,102816753819802),(848,8633918497494601515146),(850,563012083009683516),(860,116009685147786),(867,136352528539703),(876,414381198463688733),(880,131953072807985),(881,16106528815),(886,1121521666105114818),(891,1080990366620901488),(892,118211393167510),(903,1974499),(904,8486326530506415587462),(911,1085492868750647490),(915,35667554893689309088047126),(926,508963937799643153),(928,3947959051882494025745),(929,9297996782743446888502),(936,553978492321456153),(942,136903627784342),(944,544971293200973849),(946,128655075270710),(949,114904267309126),(952,116010826260627),(961,9335151509363786055874),(962,113809789468811),(975,118761685926023),(980,4243215057748501389391),(982,68723839295536),(983,75264635363109006095343816),(984,136903963369680),(992,1135009922515615898),(993,810743601982406719),(994,4612167953620597694493),(995,9150620953899537244219),(1002,12483518599),(1005,4464621031976145002543),(1006,1040450275608510671),(1008,136354877857856),(1010,131955691233486),(1023,124806851911818),(1024,14564352151),(1029,1121521114201645228),(1034,824254399454986286),(1038,4612194984015260295197),(1044,78620383592518),(1053,1040450275608019079),(1061,1058448728716075162),(1069,1139544862318362829),(1071,1040450275608289415),(1073,4464643538427194843158),(1081,842273746773524627),(1083,508950193299922958),(1086,58639802162356030840946826),(1088,1022375945392742442),(1101,68725718605888),(1102,119311374639250),(1104,842273196279382070),(1117,6899906535768877908119),(1118,136353804115984),(1119,873796744135131270),(1121,4353949574183386660902),(1123,8486470663288824971398),(1125,563012080190840849),(1129,4612194984014454980656),(1139,100615448510550),(1140,4464621029225755320337),(1143,594281947880123222073868148750),(1144,100615448510488),(1147,16913350779),(1153,837768498281513018),(1157,4353895520541424082966),(1164,102814740168768),(1171,1139513522210095274),(1174,121510397894802),(1178,118209245298823),(1184,126456051843135),(1189,12214329360),(1191,128655075131455),(1192,968374534997622918),(1195,16913244361),(1202,74962293209714411527602344),(1208,9150242661980829327447),(1209,594280738807008908822534692914),(1211,134704335896755),(1219,35667554911710304667295782),(1222,56523739179593322934091839),(1223,58639839069350577686372486),(1225,508942495712141337),(1231,62126769504303),(1237,16174759999),(1238,103916131229846),(1239,9298194954321929101383),(1249,7158165463547801387146),(1252,1135039055748030576),(1253,1139544860908798132),(1261,124806650757288),(1262,8412557571359201657000),(1267,15705333935),(1272,4612194984014454988817),(1274,101712409403439),(1277,968376736571383955),(1278,1040432681274720431),(1279,69823878640316744065187990),(1286,851247403742085146),(1294,8633913996085943459883),(1306,6863017558368784269427),(1331,8634098644228005576842),(1332,9335174029561348661427),(1339,126458199982199),(1340,11677458456),(1344,544997681681326127),(1346,128656685883470),(1347,355820107844632593),(1348,113253993013263),(1349,783706608773414975),(1358,76472970648196653763477643),(1366,131957099815024),(1368,138554572234864),(1374,1139540461855793340),(1376,4243233078744013488178),(1377,8255266880),(1382,126456051982451),(1388,136355146326136),(1389,128658296496230),(1391,1117019163908300858),(1393,1053968764628787306),(1394,1117024661198004336),(1395,126456051982360),(1397,102266796204086),(1398,1139547609419407541),(1399,1135033564296872055),(1402,1080992565912625264),(1406,136347428741136),(1407,1117024656970113136),(1410,1080990362393010288),(1413,1040450275608486038),(1415,113262180917326),(1417,1135024762096869462),(1419,1053968771004162154),(1422,1080990368768385136),(1423,8523269561548874596490),(1428,481939042305957930),(1429,463901001410535438),(1432,12483256336),(1439,1053959968669909081),(1440,126450682781723),(1441,7158178974346951868550),(1443,126456320450662),(1445,3947959048583220944913),(1446,544997681681260569),(1449,131953073193023),(1457,102814740168732),(1459,12483256384),(1460,131953878589552),(1467,968374536943911051),(1470,1116995522328051832),(1475,5132029044302060292531397067882630)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576914 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9c53b81710399 0x214001838700ae 0xa3c03981670206 0xc02013c383039e) (w 0x9c0408065125a 0x9c0408065113a 0x18fc3d6863080af 0x39c13d820f0036)) (q (w 0x4ac133804104f6 0x10415182a702ba 0x226c352408584ce 0x14fc10780ef0a9a) (w 0x2cc2a3854504f6 0x10404e8053010a 0x7fc313828704ce 0x15c1c1838b0002))) (q (q (w 0x9e03280270102 0x14e1f1811f0a85 0xa7410582a709c5 0x62a02bc0651002) (w 0x9c40aa40658326 0x2ce000861e810b 0x1c7a08fc0010d39 0x43d7415d8002)) (q (w 0x5c600086ec82cf 0x1a006c0010019 0x43c140078002 0x73e00082d2839b) (w 0x920f6c00113b9 0x44ff40258002 0x82e0008a9c83ef 0x62106c00105c1)))) (q (q (q (w 0x405d40198002 0x846000821c8177 0x312027c001009d 0x940c440018002) (w 0x2c2a062c0b5033a 0x1ec2109c7dd004e 0x216c0e7421d8ed6 0x1ec2110c2750076)) (q (w 0xe041f8422782aa 0x8860aa8220845f 0xd3c07c84330a99 0x52420c8a0d04ce) (w 0xba436c40f981ee 0xd54258824701f2 0x5261a2800681f3 0x14c20a7c14f0a79))) (q (q (w 0x2a1c23f423b81d6 0x15b4083809d01e6 0x94e1c184430a8e 0x2d4a038c01100e1) (w 0xe6211dc0370476 0xe242fc42558a4e 0xa441d34259808e 0x996223845884c3)) (q (w 0xdc29a83f5047d 0x14a211fc047088e 0xfba099c0370266 0xbc09183b902a6) (w 0x104133808103ca 0x17e418680370a0e 0xdc2934123808e 0x133c07e813682a7))))) (q (q (q (q (w 0xdc2838077012a 0x25602385f9061a 0x2540c8814d0561 0xc3401b85070062) (w 0xb3410c805f04ca 0xe1429780d90082 0x14a406d8aed1206 0x30c09982cd02a6)) (q (w 0x17e418685070246 0xc601b852d008e 0xc41bf83cf01b5 0x14d202fc0470bf2) (w 0x14b4023804111d2 0x141c4d5823b08da 0x36a04ac30d006e 0x7e402f818105de))) (q (q (w 0x17e40188095070a 0xc3401b8507008e 0x366107841c80bf 0x7e44d5808101b6) (w 0x141c0188095070a 0x11c2fc830d006e 0xbc06c830a81fb 0x7e402f80fd031e)) (q (w 0xa0404a83850a5e 0x11b44d5823b0282 0xdc28380410062 0xe2402385f9061a) (w 0x36a018c0470bf2 0x67c1e88385022e 0x17e418685070062 0x30a02fc037008e)))) (q (q (q (w 0x63c039808104aa 0xc342838031018e 0x25601b80470bf2 0x8ea06dc0370a5a) (w 0xbc29389ab047e 0x964296805f01b6 0x17e18680370a0e 0x17e41c4823f0a59)) (q (w 0x141c0cf8527008e 0xbc01b8031061a 0xc3401b85070476 0x2564d5809501b7) (w 0x2540c7808100ad 0x17e401880c70a5a 0xc3401b8507008e 0xe2402f89ab01b6))) (q (q (w 0x2c2018c0470bf2 0x27f406680378032 0x2c7c149815b0646 0x9ec01881ff0ee2) (w 0xdc58f40578ee2 0xc401680af02b2 0x205202fc29309de 0x2bc02f818d006e)) (q (w 0xe240188293005a 0x22ec07f80ba80bf 0x19fc0e9808d02ea 0xbe40c689fd019a) (w 0xccc0ad8323055e 0xc4149805700be 0x2c7c057803680af 0x744fd81e703ee)))))) (q (q (q (q (q (w 0xa4c02b82b30102 0xf2400f40378062 0x20400e818f0752 0x7e01b80310566) (w 0x104026887708d1 0xde411d80990526 0x13d41488ac109fa 0x13ec00f84f30432)) (q (w 0xc404680410526 0xc01b8711029a 0x175446184fc80af 0xc42238057030e) (w 0x13ec00f84f30432 0x2f402080370526 0xf1c55e834080af 0x2b0427e810106d6))) (q (q (w 0x2c427a81d90522 0x2a2c0c68025029a 0x13cc0188057102a 0xdc14984fb003e) (w 0x1cc4318a78804b 0x940c4818f0a06 0x13cc10c8031088e 0xdc14984fb003e)) (q (w 0x2340ee40258082 0xc414982f90cfe 0xd2a012c025006e 0xdc018802500ee) (w 0x2b041488552804b 0xe140a6815b09be 0x63400485510aae 0x7c01b865510fa)))) (q (q (q (w 0x15e01880250d12 0x117c26f8987053d 0x10422386b911ce 0x7e405e807d0d12) (w 0x61c01880251096 0x16aa02fc03700ae 0x34c2c289af1186 0x2560208267088e)) (q (w 0x2542c489870ae9 0x41400c841b0092 0x104223884b00be 0x2f400f80370062) (w 0x15c0c38025018e 0xa441d3855880bf 0x239c4e18385053e 0x23432887ff0d72))) (q (q (w 0x94344805f010e 0x17e02b807d0062 0x239c478839b08bd 0x1a2401b808d16fa) (w 0x62402b807d00e6 0x78204ac05f0062 0x1a2445f88e712e2 0x62402b807d00e6)) (q (w 0x17c0c580310646 0xce41cd823481b7 0x7d207ec0470082 0x11c07e849d0336) (w 0x11d207ec1c50272 0x263c07e857b11d2 0x4dc1bf80330476 0x36c007810500a2))))) (q (q (q (q (w 0x10402f8189012a 0x7c01b8031008e 0x15c03e8073004a 0x19443938068803f) (w 0x111c039807d0ffe 0x23400f802f0082 0x99c02e40258062 0xce0208031011a)) (q (w 0xac2d88aed0291 0xbc0188049167e 0x98406f82cd003e 0xe140198219010e) (w 0xdfc11d40378082 0x642024c0470282 0x52a02bc03103da 0xac02b834506fe))) (q (q (w 0x7d40e281d50b26 0x64c02384770092 0x12e401880cf003e 0x941c28033006e) (w 0xcc0ad823c8067 0x26a012c031004a 0x744281823b059e 0x7e41fe89db1016)) (q (w 0x11c154806901ca 0x7c53c831b005e 0xce01882930162 0x140c01bc0c50291) (w 0xc414982cf0056 0xcc023c7a914f2 0x205454580b109ea 0x2341498041004a)))) (q (q (q (w 0xb2012c0310116 0xa4c27d80b10056 0x94018801f005e 0x1f41c480f48067) (w 0x22c04680c88093 0x9401980490062 0x8f406a84fa8067 0x1a405287ff0552)) (q (w 0xa4c012803302b6 0x22c046801f005e 0x19c11e40258062 0xe14154858506fe) (w 0x239c2ba80cf01a6 0x22c01284f30c22 0xbc0188293011a 0xce1198025803e))) (q (q (w 0x2634024c8730c21 0x13cc01980310caa 0x15e00f802f0526 0x15c03b818308cd) (w 0xcc2a880250062 0x7c017829309e6 0x144473804880af 0xa4c279803300ae)) (q (w 0x12600f802f0062 0x1445a180250385 0xcc018855100ae 0x7c017829309e6) (w 0x144097804880a3 0xbc14984f300ae 0x10f41874049803e 0x14601881050066))))))) (q (q (q (q (q (q (w 0x117c1828b2909b1 0x15e079804109be 0x15a02ecb290081 0x4140198389040e) (w 0x1460288031020e 0x104223890b09f5 0xa4c012809900e6 0x15e0248a79059e)) (q (w 0x104034888109e9 0x175427e801f005e 0x15c01680310526 0x3fc006819f0a06) (w 0x26434f88150306 0x9401780310526 0x36028801f01e6 0xb3c00f81930c0d))) (q (q (w 0xe5417e40578092 0x94018804104ce 0xe5202fc2930092 0xa4c024804104ce) (w 0xc1402e84f480cf 0x205417e80f309fa 0x144149800d0072 0x140a02ec0250062)) (q (w 0x17c3e182cf033e 0xc427d805d0202 0x205400f8a790092 0x144149800d0072) (w 0x183c1fc841480bb 0x9e405080b10046 0x7c017802d10e6 0xe440a82fd09de)))) (q (q (q (w 0xc40288293001a 0x1a7c02e400d804a 0x9400f8031001a 0x140c1678066801b) (w 0x29e420d87c3033e 0x3434f80490526 0xe600f8031004a 0xd0404c82451051)) (q (w 0x6fc0c18039023a 0x3420d801f0386 0x13ec10c80250062 0xe602080490526) (w 0x13d41058047170d 0x9401880410162 0x11e14984ef0092 0x1460df81d90161))) (q (q (w 0xc420d80af008d 0xb3c04b4047804a 0x11c3e1819f0a06 0x104439819102a2) (w 0x94006841b0092 0x13ec00f8a790062 0xc201cc2930072 0x14401640478386)) (q (w 0xa4c02381830072 0x94006841b005e 0x7b2016c031003e 0x15c0ec855f033e) (w 0xe24069845f0c36 0x8ec5a1848909b2 0x5640c1837f0caa 0x3400f81c3037e))))) (q (q (q (q (w 0xb401980250062 0x60401980a6801b 0xc400f800d030a 0xa240de402d804a) (w 0x39401280310526 0xb400f800d0302 0x36149802d0162 0x144402083531295)) (q (w 0x14641c2894f0206 0xc341bf83891282 0xc400685d1003a 0x92200fc01b001b) (w 0x50c00f4025801a 0xbe00681de805b 0x249a018c00d0171 0x2bd2003c00703da))) (q (q (w 0xce215807502b6 0x2ac412983fd000d 0x3ac15487110196 0xcc040838102b6) (w 0x7ba019c01116d2 0x71400684a1032a 0x151c01985190376 0xe0c556403984a6)) (q (w 0x14643a884a08083 0x9b40e285470066 0xe40af855b0146 0xe7a023c011155a) (w 0x2740e285470dc2 0xa44b94049801a 0x151c2db80330006 0x2ac401480490692)))) (q (q (q (w 0x10401c814d02aa 0x11c0018011155a 0x6a014caad0702 0xa5c01482d715ca) (w 0x6e006807f1076 0x15fa019c1210e21 0xe61f382230802 0x7a020c00d04b9)) (q (w 0x2da41d240478022 0xe0c07440498a62 0x2240d6842280a3 0x10640d484c103e6) (w 0x2b42c640578a8e 0xf8401c405d801a 0xc940d3403980ba 0x1dc02b405d85de))) (q (q (w 0xa0c3ae40578b1a 0x17e28c83e115ca 0xe602b80390a31 0x16da02bc00d0641) (w 0x128400583cb0ec2 0x70c0de8113038a 0x3401c85310116 0x7a033c00d04b6)) (q (w 0x19e2a380671562 0x14033825b04dd 0xe4298800b0026 0xc7c28c4067801a) (w 0x14c42bf83e707be 0xb5c11b40898072 0x1b402f809915fe 0x2c0448079003a)))))) (q (q (q (q (q (w 0x19c01c85310116 0xa60148b688073 0x38202fc00d024d 0x340f84067801a) (w 0x22600681ee80db 0x27204ac00d02fd 0x343464097801a 0x5e00680168137)) (q (w 0x97a04ec00d0555 0x3420640a7801a 0x2c60068230815b 0x7a006c00d00e1) (w 0x71404440718dee 0x20e04181d30173 0x31615e885f065d 0x7a064c199003d))) (q (q (w 0x35637b80d38052 0x69a06dc43b01a5 0xf40c685f5135a 0x2b941ed815b0322) (w 0x6c26e801f0b6e 0xe401480db0636 0x894038401b85ae 0xcbc038403d8052)) (q (w 0xb2401c803d0052 0x874572403d8036 0x15b40aa8247003e 0xe0410980c50b5a) (w 0x85c014858d007a 0x35200dc01b0592 0xf61c3826701ce 0x1c606983890ded)))) (q (q (q (w 0xa416b8ae5003d 0x2b9401482c0818b 0x78a014c071012e 0xec28c84a1032a) (w 0x25c062802902aa 0x20401e854700e2 0x5dc088401b8036 0xf6042892c8053)) (q (w 0x15a038c3d90459 0xa1c108405787ae 0x3161d9801e810b 0x34e28c87430a11) (w 0x7a06ac0410205 0x37e56680db8856 0x17a070c3dd003d 0xcea02fc251063a))) (q (q (w 0x20c15440b98172 0x7c273863101ca 0x9e44f3839d02da 0x64c2a6815b00ea) (w 0x16e203ac53705e6 0x33c1bc8097133e 0xaa417e808b0c36 0xbcc03a85d50ffe)) (q (w 0x64c2a6853702b6 0x20e05c854c80eb 0xb22044c1930111 0x894181806907f6) (w 0x234045861b14ce 0x139c04182a905fa 0x6a403a819f033a 0x2343e040838326))))) (q (q (q (q (w 0x56c03b807d0c36 0x6a403a819d0106 0x25c543848480eb 0x2340e180f3020a) (w 0x1d415782f90c36 0x1d62a6815b01ce 0xf0a041c08d01dd 0x185c29b80870122)) (q (w 0x20e041854d011a 0x14dc00f821f0a3d 0x20e041808d0c2e 0x4ec29b82e5098d) (w 0xdfc04b84850a9a 0x14401f40b980ea 0xf6400f405180ee 0x3a60c98066819f))) (q (q (w 0x43a075c421003d 0x79a07ac3890702 0xc3c080842b0082 0x43207ac0a101ea) (w 0x3d607a83890702 0x2bc06b834d0669 0xe041c4837b021a 0x2840fd8203014a)) (q (w 0xf8402340d781ea 0x7fc05280d70486 0x35e07a84cd0142 0x13741b181eb09b1) (w 0xe041bd84d509be 0x3cc06b861b070e 0x254039809881af 0xf940f480c1009a)))) (q (q (q (w 0x135402c84dc80e7 0xe141c5837f09be 0x16626c8073012e 0x137419c86c704ed) (w 0xf9413583bb06fe 0x1642b082430abe 0x13340b1814d036e 0x3cc06b845f061e)) (q (w 0x16605080a503fe 0x6dc02c8073012d 0xc3c0b184cd029a 0x2840ff80a501e6) (w 0x11a02cc0d708be 0x35c22f805907ba 0xd5c123855280b3 0x35c22f80f3060a))) (q (q (w 0x137c20b838b09aa 0x1ce02c83850142 0x7c04ac3e303cd 0xe1420b80730496) (w 0x16406b845f0142 0x6cc04a845e80e7 0x187204ac4cf0496 0x1332052ca3513ea)) (q (w 0x25419f80a50372 0x2d405784dd0d06 0x25c087810b06f2 0x28402c84cf00e6) (w 0x6cc267405981ae 0x18440be855e80e7 0x7fc10183e307ae 0xe141f8409588be)))))))) (q (q (q (q (q (q (q (w 0x2d653b801e814b 0x162060c3e5003d 0x1c3c0d240598026 0x3ae1f080ea81af) (w 0x81415982410069 0xb2421482ca81eb 0xa6014801e81fb 0x7a07fc3b7008d)) (q (w 0x9c16241018ce2 0x3d2082c6f90436 0x2bac1d240a7814e 0x41e1b482a081eb) (w 0x1462085c397003d 0x864038410d933e 0x4460e2806c821f 0x9408141138862))) (q (q (w 0x4761c48096822f 0x25a00bc017133d 0xdfc04b4123870a 0x4be3e382d0824f) (w 0x382099c7e1003d 0x1ec01f41378286 0x41c0e7803a807f 0x41e1b282a080f7)) (q (w 0x7e2025c2d90095 0x89a09cc243070a 0x50653b8085810a 0xd20a4c1650201) (w 0x25a01ac3e70446 0x584121414b8716 0x50c014414d85de 0x31e063809682a3)))) (q (q (q (w 0xe3202dc12100b5 0x270c04b41538242 0x57e09083d282b3 0x25a0b0c121056d) (w 0x484350416396ee 0x48609083a882eb 0x25a0bec21f012d 0x7404b417f926a)) (q (w 0x20e0418096803b 0x25a052c0a5012d 0x3c02c40978272 0xa0412740598012) (w 0x141c2f980f48273 0x606017853e81eb 0x2d9c0cb899f16d1 0x60e1bc80290246))) (q (q (w 0xa60c182090051 0x153203dc15500f5 0xec408341818302 0xa61c08028820f) (w 0x8040fe805906bd 0xbbc534814c80b3 0x536075802902ee 0x7c01485e90a5d)) (q (w 0x13c16b81168307 0x103a08bc14d03f2 0x60e0bb8183023a 0x19c454081170a69) (w 0xa429180eb02ee 0x45e0c185310a42 0x4f408b80ef00d9 0x45e29885210306))))) (q (q (q (q (w 0x7e20a4c0290291 0x524014814d023a 0x45c0be8029013a 0x5360148100813b) (w 0x1b8c077806d0881 0x5941118035009e 0xa404e814d0126 0x522014c11701d6)) (q (w 0xa6014837b02a2 0xa42f98aeb0581 0x4ac09940358296 0x4ac00f4093806a) (w 0x4bc56f4035806a 0x24c01a809d8876 0xd61c3837d0296 0xd40a180e10a85))) (q (q (w 0x3ae01680348127 0x1a3a088c1110691 0x50c298852d07ba 0x5a08bc14b006a) (w 0x165414c81c70392 0xf7409e80f709b6 0xa40758b0515c6 0x24c08b814b0706)) (q (w 0x2274496803a802f 0x9c37c81668127 0x83c0fc82430576 0x3de1c3802784ea) (w 0x29dc0d1810502cd 0x145c09e81730472 0xa428485070a32 0xe0c01a80170296)))) (q (q (q (w 0xcc1458166822f 0xb5c04081050eba 0x14c0754033822a 0x45c07b80330186) (w 0xd40a580170706 0x2dc256401786fa 0xa428485070a32 0x5e1c380168067)) (q (w 0x5c29281470531 0x14e04383c2806b 0x142c03d81f90429 0x2de00b802902aa) (w 0x1482035c06b0125 0x3ae00b853b01f2 0x149429688e908d9 0x3fa07bc0170a6a))) (q (q (w 0x19dc1e140f9826e 0xb41d980811682 0x3e428a85430a5a 0x3e607f81430052) (w 0x3d207fc5f3003d 0x48c08040f58052 0x2a4047817e8203 0x172047c2b303ce)) (q (w 0x25dc0c8818d018e 0x8aa063c3731396 0x31c04141059196 0xc0b188c7020a) (w 0x48c0fc8653011e 0x2b7c0aa808100a2 0x18ac2f687e10876 0x3e400b80f50202)))))) (q (q (q (q (q (w 0x29dc05b80d28107 0x20c07c8029005a 0x3641f5803c816f 0x7e404b820f0156) (w 0x2240ac40978246 0x5c04b824d01de 0x20c07c80b70246 0x2ae224824c8113)) (q (w 0x55404086570f61 0x41458e40c785ae 0x2c5c57783e30ad2 0x93400180c70186) (w 0x40400b80970156 0x3e404180b70246 0xf8c08285688007 0xe40618b1715de))) (q (q (w 0x2ac0018089007e 0x48c00b8097049a 0x40404180f9016e 0x3c00980948007) (w 0x5c08080030012 0x14c2019c0330007 0x49439e403981ee 0x2d1c20c82091662)) (q (w 0x5c00f8199161e 0x1a3c001403f8072 0x10640da8b308107 0x30c0418b0f168e) (w 0xc00b8039007e 0xb601680ad0092 0xb4001809d0fc1 0xfe33b82d08073)))) (q (q (q (w 0x2a24024c28100bd 0x151c29d854308de 0x5ba02fc6e3002e 0x20416480c70faa) (w 0xf741f180c305ae 0xfc02f4083802e 0xcc01680390106 0xe404185a50006)) (q (w 0x474001c033005a 0xce1c08002805b 0x5c292816908d9 0xe0407585448073) (w 0xfe001802d0a7e 0xe0429782470071 0xe600b85250a52 0x119202fc2e5097d))) (q (q (w 0x17c16881cb1696 0xe4019813d006a 0xce0168003007e 0xe04371825711dd) (w 0x5c01680330a8e 0x287454340038006 0xa4284850d08d6 0x49c001402d802e)) (q (w 0x3e41bd80028067 0x7c0948002806b 0x2bc4b2403981ea 0xdb421981db04e6) (w 0x58a01fc00306e6 0x14421f808f00a6 0x1f8456f87c70102 0x3d401c85ed006a))))) (q (q (q (q (w 0xfc05c822b0e82 0x417f811f05aa 0x1f8456f85ed02aa 0x7e401c86530c56) (w 0xc00b80f506f2 0xe6001837b006a 0x41c28f81410809 0x141c01a80170702)) (q (w 0xa428880030072 0xa401680328053 0xb604982428053 0x272c38782b50839) (w 0x3ec00b822104ea 0xc01c803506f2 0x20c00f40338052 0xe40a1852d007f))) (q (q (w 0x1f1425e40518052 0xfc2b485890b46 0x5c0a180b900a2 0xcc01a802906f2) (w 0xc1bd80030072 0x2404a80728053 0xa400b800f0026 0x55c001c00306f6)) (q (w 0xa60468002802f 0xa019c08b0005 0x56c00140358382 0xfe0ec80028073) (w 0xa028c6510005 0xaa40014053853e 0x1ce450800280bf 0xa041c2db0005)))) (q (q (q (w 0x7b400140899232 0x23618180028117 0xa047c3090005 0xcdc00140938646) (w 0x25e0af8002812b 0xa04ec1610005 0x1f0400140ab96c6 0x2be17a8002815b)) (q (w 0xa05bc1750005 0x175400140b98836 0x2fe05f80028187 0xa00cc0190005) (w 0x6bc00140c78262 0x1be037800281a7 0xa06cc0e70005 0x62400140e783ae))) (q (q (w 0x3be0e9800281d7 0xa07ac4250005 0x89400140f7863e 0xae015800281f3) (w 0xa07dc1210005 0x464001406980d2 0x41608480028203 0xa083c3510005)) (q (w 0xff400140218042 0x7600e80028213 0xa01bc0370005 0x1d40014007800e) (w 0xe00d800280eb 0x1b2003c03f000d 0x23dc00f401b83aa 0x664082802c807f))))))) (q (q (q (q (q (q (w 0x154028402d8022 0x1b600e80b480ab 0xb600f802d11ed 0x1424256801b0a3d) (w 0x1d9408782de8037 0x2d656c8adb150a 0x48c00e810300da 0x29dc016406d8296)) (q (w 0x48c0fc806d003a 0x1b61c780ea805b 0x7e403080c500d1 0x474016801d0246) (w 0x14ec469854c803b 0x21da016c5450a8e 0x27242428573135e 0x67c06680ea820b))) (q (q (w 0x43e1b683a0819b 0x3f2050c0a101e9 0x1e404c41158452 0x34c00e805b0142) (w 0x12841b384868143 0x34e0f18195094e 0x1e144a883870139 0x2fa04ec01d0102)) (q (w 0x40205fc10b01d2 0x2041f7406380c6 0x4061bd80c481d3 0x45e03f80330229) (w 0xa4040811501a1 0x2b8a08ac1770066 0x4661ee83bf0356 0x16c005838101d1)))) (q (q (q (w 0x28600e80a10bfa 0x47600883810189 0x16c04c40a18142 0x2861c180a080b7) (w 0x14242868a8708d5 0x3cc00e80db07c2 0x1ec207ac0a101ea 0xb5c173829b0fca)) (q (w 0x2c03c805a8243 0x10ac07a80d500f3 0x164206ac01d0142 0xf0457f85b10272) (w 0x33400f80b115fa 0x10ac00c80e906f6 0x1e603c80810c9e 0x2c6090832b0bfd))) (q (q (w 0x2c4208804b0d25 0x20416b875d0592 0x4ec0ea839e8097 0xf5457e85bf098a) (w 0x8403c804b003e 0x104308404b8856 0x28406a804b0856 0x43c0b84079803a)) (q (w 0x199c1a180e302ba 0x67c0a980eb02f6 0x42c058c01d019a 0x11d200cc42b0032) (w 0x15fc2be858513e2 0xb400f83df0ac6 0x10ac080842b0dc6 0x1e400c801d005b))))) (q (q (q (q (w 0x7405080d50096 0x2c03b805a8033 0x2e00e80d50032 0x2c050838701bd) (w 0x10ac1c380c48033 0x2840058019013a 0x6616b84788017 0x2c03f8099001a)) (q (w 0x40c1ef80468097 0x414589404b8096 0xde41d9801f080e 0xb404c804d0702) (w 0x37401b80190056 0x11a00cc07d0132 0x8c00280fd072e 0x12c00c807d0132))) (q (q (w 0xb02005c01d0016 0x38422f40198856 0x4401980290702 0x1d7408e40238016) (w 0x632016c37901e2 0x244016404780da 0xeaa016c00b0066 0xef400886e300ce)) (q (w 0x2fc076404b86f2 0x12c1bc80110dc6 0x2c00e8023005a 0x40c08b80728047) (w 0xb041ef8acd07c2 0xb5c3cf402d8022 0xb400e404b829e 0x1941c8402d8016)))) (q (q (q (w 0x22400ac09f002a 0x2c4015808b006e 0x8c00580330052 0x2ba01bc02d003a) (w 0x22426f861b103a 0xcc01480510156 0xa458f8046809b 0x78a023c00b0066)) (q (w 0x12c023805b8326 0x21c078804d00fa 0x11e00e800b0066 0xdec02a82eb0231) (w 0x21c02880ab0c36 0x11c00880330052 0x8c005802d006e 0x91c17582628097))) (q (q (w 0x162425e85ab05ae 0xf741d983bf15c6 0x12c03e837b0032 0x440168037008e) (w 0x5200cc01d0046 0xa400e80890146 0xeda00ac00b0066 0x3406d8397022a)) (q (w 0x2e00580230032 0x2c01680630029 0xd6c0bc80348017 0x6842178017012a) (w 0xdbc08d803b01ce 0x5c2006c04504ea 0x267c0014015864e 0x664c98002802f)))))) (q (q (q (q (q (w 0x1a2011c0310a99 0x32c05d402d8e1e 0x35c037805f012e 0x43d8811f057e) (w 0x14c0d8803d02ba 0x3dc1bd870f018e 0xc60058039003a 0x743718a891655)) (q (w 0x14241c0854306f2 0x9fc3718294806b 0x5542a687b106c6 0x742a38153009e) (w 0xde00582d70a8a 0xdec10689570001 0x2c16b80370442 0x11bc14082948003))) (q (q (w 0xb740e683610dc6 0x151c29d8275009e 0xf600e800b02a6 0xea022c5450046) (w 0x9d41d8885b02e2 0x114011803b8016 0xd42a280010c6a 0x3ea000c035028a)) (q (w 0x20c1c0880b0ffe 0xe4061801d0212 0x17409f40238016 0x63400280cb14ce) (w 0x41c040802100be 0x33c29e40058072 0xba002c061000a 0x1b8c2378a890092)))) (q (q (q (w 0x151c2a180750a7e 0x14ec1bc83810046 0xda010c00b003a 0x2b2017c0210062) (w 0x24c03e819d0112 0x54c034833100be 0x2c01c801d007a 0xbc016802f0042)) (q (w 0x2f41d640218016 0x74040802f80be 0xd600583790a76 0xd403487ff005d) (w 0x14ec00e83790186 0x152c002800b0072 0x600580010042 0x1619480710b6d))) (q (q (w 0x4f413a81550225 0x8600e800b0006 0xde400080190085 0x3200cc00b003a) (w 0x360058275002a 0x7c55889930269 0x400c8a77001a 0x5600e83790702)) (q (w 0x66005807b0035 0x4f400c800d0035 0x741bc80150a32 0x5c00e400d8002) (w 0x41bc80158016 0x1200cc00d077a 0x1282002c01d133e 0xde400e8005133e))))) (q (q (q (q (w 0x41c080190206 0x72002c00d077a 0x6628e848d169a 0x1400c83790a31) (w 0x7a002c001001a 0x2cc1a481c5025a 0x13c08182dd07ce 0x2c00e81530042)) (q (w 0x74002800101a6 0xb740598110801b 0x146409e800b009e 0x207428f4019803a) (w 0x12b428c85110032 0x40a9800d0a2e 0x212006c01d000a 0x29dc01f40198016))) (q (q (w 0x341bd803b0032 0x264c16f400d800a 0x17c4086801f155a 0x14000801d002a) (w 0x32200ac00d077a 0x541bd800d0be6 0x2d400f4019800a 0x17cc00280190206)) (q (w 0x16006801506f6 0xe400e8371002d 0x39402e400d8016 0x17c0c6803314ce) (w 0x740838081016e 0x5600580050072 0x23409f83fb0629 0xcc04f8a6701f2)))) (q (q (q (w 0x20405b805f031a 0x2c01c801d020e 0x23c0658006802f 0x1a403e835d00be) (w 0x30c011800d0152 0x1e00580f70072 0xe4177880b02d5 0x22f40798a868033)) (q (w 0x1ffc014801f0172 0x64034833100be 0x1c030801502a6 0x1406c80010056) (w 0x632003c01d0016 0x3403487ff00b6 0x2c00e80390186 0x5b401480ac801b))) (q (q (w 0x24c03e80ef0ffe 0x7e401c833100be 0x1c006801700d2 0x600280010016) (w 0x2c00280310059 0x161c180018002 0x12842db862d0135 0x15c2a540078a32)) (q (w 0x267c24885090a86 0x2006c103077a 0x3042a14015870e 0x413380d90a12) (w 0x9c00040178016 0x660058005002a 0x142a28ac3002d 0x5400c83bd133e))))))))) (q (q (q (q (w 0x99c06c801d0006 0x41be800b0002 0xbbc03582428007 0x2c00a800503f2) (w 0x3400340178006 0x40c00e8015002e 0x413380d90006 0xdf400040038016)) (q (w 0x264c00e40038006 0x150c1f28180800f 0x2c1be8026801b 0x3640068508802f) (w 0x1400b800b04ce 0xfa006c001002a 0x140008015002e 0x2b9c003800c8033))) (q (q (w 0x5400c837d0dee 0x2c000826701b2 0x6437b813d0036 0x141be800d002e) (w 0x413380d9003a 0x23da003c0150016 0x1c07f80050006 0x2c13380d9002a)) (q (w 0xe10080018002 0x2002c0090001 0x3c000400783fe 0x2e00980008013) (w 0x1542006c22f0001 0x94000800d014e 0x15440208052801f 0x3a009c0d10a16)))) (q (q (q (w 0xc0068013001a 0x2c0028001000e 0x14c285400d8012 0xc00383dd07ca) (w 0x1f6c29c400f8002 0x15841b082430abe 0x441f8840b00b2 0x154c006855709ba)) (q (w 0x2400380030002 0x3c00f80050016 0xe000800d0aae 0x3c00180a5003d) (w 0xe000800d0aae 0x4001837907e1 0x3c1bd8556800b 0x1400f80010006))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h79 h80 h95 h109 h112 h123 h125 h128 h143
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u78 := (R u112 (R u80 (R u79 Z807 79) 80) 112)
  have u76 := (R u112 (R u80 (R u79 Z810 79) 80) 112)
  have u72 := (R u112 (R u80 (R u79 Z812 79) 80) 112)
  have u96 := (R u112 (R u80 (R u79 Z813 79) 80) 112)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u112 (R u79 Z2418 79) 112) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u136 := (R Z3392 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have u55 := (R u119 Z2806 119)
  have good : Claims4 f s2576914 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 (R u65 Z1695 65) 98),(R (R Z3119 u123 123) u128 128),(R (R u1 Z18 1) u2 2)⟩,⟨(R u79 Z557 79),Z2021,(R Z3915 u72 72),(R u79 Z557 79)⟩,⟨Z1058,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z4031,Z1058⟩,⟨Z1369,(R u127 (R u119 Z2843 119) 127),Z4121,Z1369⟩⟩,⟨⟨(R u65 Z126 65),Z1781,(R Z3200 u190 190),(R u65 Z126 65)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2116 u109 109),(R Z3936 u76 76),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,(R (R Z2616 u55 55) u179 179),(R Z4050 u96 96),Z1129⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z2911 u128 128),Z4152,(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1840 98),(R u63 Z3239 63),(R u65 Z239 65)⟩,⟨Z935,Z2205,(R Z3957 u78 78),Z935⟩,⟨Z1202,Z2690,(R Z4072 u96 96),Z1202⟩,⟨(R Z1498 u125 125),Z2994,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1948 98),Z3866,(R u65 Z443 65)⟩,⟨(R u18 Z972 18),(R Z2297 u173 173),Z4010,(R u18 Z972 18)⟩,⟨Z1282,Z2753,Z4102,Z1282⟩,⟨(R u63 Z1560 63),(R u63 Z3031 63),(R u63 Z1560 63),(R u63 Z1560 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u98 Z1735 98),(R u63 Z3126 63),(R u65 Z27 65)⟩,⟨Z628,(R u112 Z2051 112),(R Z3921 u76 76),Z628⟩,⟨Z1069,Z2525,(R Z4035 u96 96),Z1069⟩,⟨(R Z1388 u95 95),(R u127 (R u119 Z2850 119) 127),(R Z4127 u109 109),(R Z1388 u95 95)⟩⟩,⟨⟨(R u65 Z130 65),Z1792,Z3222,(R u65 Z130 65)⟩,⟨(R u82 Z901 82),(R u98 Z2154 98),(R Z3942 u78 78),(R u82 Z901 82)⟩,⟨(R (R Z1155 u55 55) u151 151),Z2623,(R Z4055 u109 109),(R (R Z1155 u55 55) u151 151)⟩,⟨Z1447,(R Z2935 u185 185),Z4156,Z1447⟩⟩,⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z1881,(R u63 Z3246 63),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,⟨Z949,(R (R Z2221 u111 111) u123 123),Z3981,Z949⟩,⟨(R (R Z1233 u72 72) u96 96),Z2696,(R Z4076 u96 96),(R (R Z1233 u72 72) u96 96)⟩,⟨Z1502,Z3003,Z1502,Z1502⟩⟩,⟨⟨(R u65 Z450 65),Z1959,(R Z3900 u72 72),(R u65 Z450 65)⟩,⟨(R u82 Z1007 82),Z2329,Z4017,(R u82 Z1007 82)⟩,⟨(R u82 Z1319 82),Z2787,Z4108,(R u82 Z1319 82)⟩,⟨(R u63 Z1571 63),Z3071,(R u63 Z1571 63),(R u63 Z1571 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u98 Z1740 98),(R u63 Z3136 63),(R u65 Z31 65)⟩,⟨(R u80 (R u79 Z751 79) 80),Z2076,(R (R Z3925 u76 76) u96 96),(R u80 (R u79 Z751 79) 80)⟩,⟨(R u82 Z1103 82),(R u34 (R u18 Z2551 18) 34),(R Z4040 u109 109),(R u82 Z1103 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R (R Z2880 u55 55) u184 184),(R Z4131 u109 109),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R u65 Z221 65),Z1798,(R (R Z3226 u125 125) u128 128),(R u65 Z221 65)⟩,⟨(R u82 Z907 82),Z2166,(R (R Z3946 u78 78) u96 96),(R u82 Z907 82)⟩,⟨(R u119 Z1168 119),(R u119 Z2633 119),Z4061,(R u119 Z1168 119)⟩,⟨Z1478,Z2958,Z4160,Z1478⟩⟩,⟨⟨(R u79 Z340 79),(R Z1900 u109 109),(R u63 Z3268 63),(R u79 Z340 79)⟩,⟨Z961,(R u112 Z2250 112),(R Z3988 u96 96),Z961⟩,⟨Z1262,(R (R Z2721 u55 55) u181 181),Z4082,Z1262⟩,⟨Z1512,Z3016,Z1512,Z1512⟩⟩,⟨⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R Z1984 u55 55) u167 167),(R Z3905 u72 72),(R (R (R Z511 u66 66) u76 76) u78 78)⟩,⟨Z1021,(R (R Z2380 u78 78) u109 109),Z4022,Z1021⟩,⟨(R u82 Z1329 82),Z2795,Z4112,(R u82 Z1329 82)⟩,⟨(R (R Z1630 u16 16) u160 160),(R Z3094 u188 188),(R (R Z1630 u16 16) u160 160),(R (R Z1630 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1763,(R u63 Z3140 63),(R u65 Z115 65)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z2106,(R (R Z3930 u76 76) u109 109),(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u98 (R u82 Z2587 82) 98),Z4046,(R u82 Z1115 82)⟩,⟨Z1404,(R u119 Z2888 119),Z4144,Z1404⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1836 98),(R u63 Z3233 63),(R u65 Z232 65)⟩,⟨(R u82 Z914 82),(R Z2195 u171 171),(R (R Z3951 u78 78) u109 109),(R u82 Z914 82)⟩,⟨Z1182,Z2652,(R Z4066 u96 96),Z1182⟩,⟨(R Z1494 u95 95),(R (R Z2964 u123 123) u125 125),Z4164,(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z346 79),(R u98 Z1936 98),Z3317,(R u79 Z346 79)⟩,⟨Z966,Z2257,(R Z3998 u109 109),Z966⟩,⟨Z1273,(R u119 Z2727 119),Z4094,Z1273⟩,⟨Z1535,(R u63 Z3024 63),Z1535,Z1535⟩⟩,⟨⟨(R u79 Z551 79),(R u119 Z2000 119),(R Z3911 u72 72),(R u79 Z551 79)⟩,⟨Z1039,(R u112 Z2472 112),Z4027,Z1039⟩,⟨(R Z1363 u155 155),(R u127 (R u119 Z2834 119) 127),Z4117,(R Z1363 u155 155)⟩,⟨(R u34 (R u1 Z1669 1) 34),Z3112,(R u34 (R u1 Z1669 1) 34),(R u34 (R u1 Z1669 1) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u98 Z1730 98),(R (R Z3120 u123 123) u128 128),(R u65 Z24 65)⟩,⟨Z558,(R u112 Z2039 112),(R Z3916 u72 72),Z558⟩,⟨Z1059,Z2488,Z4032,Z1059⟩,⟨Z1370,(R u127 (R u119 Z2846 119) 127),Z4122,Z1370⟩⟩,⟨⟨(R u65 Z127 65),Z1782,(R Z3201 u190 190),(R u65 Z127 65)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z2145 98),(R Z3937 u76 76),(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1151 u55 55) u151 151),(R (R Z2619 u55 55) u179 179),Z4052,(R (R Z1151 u55 55) u151 151)⟩,⟨(R (R Z1443 u76 76) u96 96),Z2912,Z4153,(R (R Z1443 u76 76) u96 96)⟩⟩,⟨⟨Z244,Z1850,(R u63 Z3240 63),Z244⟩,⟨Z936,Z2211,(R Z3958 u78 78),Z936⟩,⟨Z1212,Z2691,(R Z4073 u96 96),Z1212⟩,⟨(R (R Z1499 u95 95) u125 125),Z2995,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z446 65),(R u98 Z1949 98),(R (R Z3895 u72 72) u76 76),(R u65 Z446 65)⟩,⟨(R u82 Z997 82),(R Z2299 u173 173),Z4012,(R u82 Z997 82)⟩,⟨Z1285,Z2755,Z4103,Z1285⟩,⟨(R u63 Z1562 63),(R u63 Z3035 63),(R u63 Z1562 63),(R u63 Z1562 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u98 Z1736 98),(R u63 Z3127 63),(R u65 Z28 65)⟩,⟨(R u79 Z656 79),(R u112 Z2054 112),(R Z3922 u76 76),(R u79 Z656 79)⟩,⟨Z1070,Z2537,Z4037,Z1070⟩,⟨(R (R Z1389 u95 95) u123 123),(R u127 (R u119 Z2852 119) 127),(R Z4128 u109 109),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z139,Z1794,Z3223,Z139⟩,⟨(R u82 Z902 82),(R u98 Z2157 98),(R Z3943 u78 78),(R u82 Z902 82)⟩,⟨(R u119 Z1162 119),(R u119 Z2626 119),Z4058,(R u119 Z1162 119)⟩,⟨(R Z1469 u157 157),(R Z2938 u185 185),Z4157,(R Z1469 u157 157)⟩⟩,⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z1882,(R (R u63 (R Z3247 u55 55) 63) u191 191),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,⟨Z951,(R (R Z2222 u111 111) u123 123),Z3982,Z951⟩,⟨(R (R Z1234 u72 72) u96 96),Z2697,(R Z4077 u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z1503,Z3004,Z1503,Z1503⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z1979 u55 55) u167 167),(R Z3901 u72 72),(R u65 Z452 65)⟩,⟨(R u82 Z1009 82),Z2339,Z4018,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2788,Z4109,(R u82 Z1323 82)⟩,⟨(R (R Z1627 u16 16) u160 160),Z3075,(R (R Z1627 u16 16) u160 160),(R (R Z1627 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u98 Z1742 98),(R u63 Z3137 63),(R u65 Z32 65)⟩,⟨(R u80 (R u79 Z752 79) 80),Z2083,(R Z3927 u76 76),(R u80 (R u79 Z752 79) 80)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2577 82) 98),Z4043,(R u82 Z1107 82)⟩,⟨Z1394,(R (R Z2881 u55 55) u184 184),(R Z4132 u109 109),Z1394⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1826 98),(R (R Z3227 u125 125) u128 128),(R u65 Z225 65)⟩,⟨(R u82 Z909 82),Z2170,(R Z3948 u78 78),(R u82 Z909 82)⟩,⟨(R u119 Z1171 119),(R u119 Z2639 119),Z4062,(R u119 Z1171 119)⟩,⟨Z1479,(R (R Z2959 u123 123) u125 125),Z4161,Z1479⟩⟩,⟨⟨(R u79 Z341 79),(R Z1903 u109 109),(R u63 Z3269 63),(R u79 Z341 79)⟩,⟨Z962,Z2252,Z3992,Z962⟩,⟨Z1264,(R (R Z2722 u55 55) u181 181),(R Z4084 u109 109),Z1264⟩,⟨Z1514,Z3017,Z1514,Z1514⟩⟩,⟨⟨Z512,Z1985,(R Z3906 u72 72),Z512⟩,⟨Z1023,(R u63 Z2394 63),Z4023,Z1023⟩,⟨(R u82 Z1331 82),Z2799,Z4113,(R u82 Z1331 82)⟩,⟨(R (R Z1631 u16 16) u160 160),(R Z3095 u188 188),(R (R Z1631 u16 16) u160 160),(R (R Z1631 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1777,Z3177,(R u65 Z117 65)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z2111 u109 109),(R Z3933 u76 76),(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1119 82),Z2594,Z4047,(R u82 Z1119 82)⟩,⟨Z1413,(R u119 Z2891 119),Z4146,Z1413⟩⟩,⟨⟨(R u65 Z233 65),(R u98 Z1837 98),(R u63 Z3235 63),(R u65 Z233 65)⟩,⟨(R u82 (R Z916 u66 66) 82),(R Z2196 u171 171),(R Z3954 u78 78),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1190,Z2678,(R Z4067 u96 96),Z1190⟩,⟨(R (R Z1495 u95 95) u125 125),Z2965,Z4165,(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z349 u72 72),(R u98 Z1937 98),Z3488,(R Z349 u72 72)⟩,⟨Z967,(R u112 Z2261 112),Z4005,Z967⟩,⟨Z1274,Z2733,Z4096,Z1274⟩,⟨(R (R Z1547 u78 78) u96 96),(R u63 Z3025 63),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩⟩,⟨⟨Z554,(R u119 Z2003 119),(R Z3912 u72 72),Z554⟩,⟨Z1051,(R u112 (R u80 Z2474 80) 112),Z4028,Z1051⟩,⟨(R Z1364 u155 155),(R u127 (R u119 Z2837 119) 127),Z4118,(R Z1364 u155 155)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z3113,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u98 Z1731 98),(R (R Z3122 u123 123) u128 128),(R u65 Z25 65)⟩,⟨(R Z562 u76 76),(R u112 Z2042 112),(R Z3917 u72 72),(R Z562 u76 76)⟩,⟨Z1063,Z2499,Z4033,Z1063⟩,⟨Z1375,(R u127 (R u119 Z2847 119) 127),Z4123,Z1375⟩⟩,⟨⟨(R u65 Z128 65),Z1789,Z3220,(R u65 Z128 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z2148 98),(R Z3938 u76 76),(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1153 u55 55) u151 151),(R (R Z2620 u55 55) u179 179),Z4053,(R (R Z1153 u55 55) u151 151)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z2933 u185 185),Z4154,(R (R Z1445 u76 76) u96 96)⟩⟩,⟨⟨Z247,Z1852,(R u63 Z3242 63),Z247⟩,⟨Z941,(R (R Z2217 u111 111) u123 123),(R Z3959 u78 78),Z941⟩,⟨(R (R Z1229 u72 72) u96 96),Z2693,(R Z4074 u96 96),(R (R Z1229 u72 72) u96 96)⟩,⟨Z1500,Z2997,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z447 65),Z1955,(R (R Z3896 u72 72) u78 78),(R u65 Z447 65)⟩,⟨(R u82 Z998 82),(R Z2300 u173 173),Z4014,(R u82 Z998 82)⟩,⟨Z1286,Z2781,(R Z4104 u109 109),Z1286⟩,⟨(R u63 Z1566 63),(R u63 Z3036 63),(R u63 Z1566 63),(R u63 Z1566 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u98 Z1737 98),(R u63 Z3128 63),(R u65 Z29 65)⟩,⟨(R u79 Z658 79),(R Z2060 u72 72),(R Z3923 u76 76),(R u79 Z658 79)⟩,⟨Z1072,Z2538,Z4038,Z1072⟩,⟨(R (R Z1390 u95 95) u123 123),(R u119 Z2855 119),(R Z4129 u109 109),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z188 u66 66) u72 72) u76 76),Z1795,(R (R Z3224 u125 125) u128 128),(R (R (R Z188 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z903 82),(R u98 Z2158 98),(R Z3944 u78 78),(R u82 Z903 82)⟩,⟨(R u119 Z1165 119),Z2630,Z4059,(R u119 Z1165 119)⟩,⟨(R Z1470 u157 157),Z2946,Z4158,(R Z1470 u157 157)⟩⟩,⟨⟨Z300,Z1894,(R u63 Z3265 63),Z300⟩,⟨Z952,Z2223,Z3984,Z952⟩,⟨Z1235,Z2699,(R Z4078 u96 96),Z1235⟩,⟨Z1504,Z3013,Z1504,Z1504⟩⟩,⟨⟨Z455,(R (R Z1982 u55 55) u167 167),(R Z3902 u72 72),Z455⟩,⟨(R u82 Z1010 82),(R u112 Z2367 112),(R Z4019 u96 96),(R u82 Z1010 82)⟩,⟨(R u82 Z1325 82),Z2793,Z4110,(R u82 Z1325 82)⟩,⟨(R Z1628 u160 160),(R Z3092 u188 188),(R Z1628 u160 160),(R Z1628 u160 160)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u98 (R Z1745 u66 66) 98),(R u63 Z3138 63),(R (R u65 Z34 65) u66 66)⟩,⟨(R u80 (R u79 Z755 79) 80),Z2093,(R Z3928 u76 76),(R u80 (R u79 Z755 79) 80)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2583 82) 98),Z4044,(R u82 Z1109 82)⟩,⟨Z1400,(R (R Z2883 u55 55) u184 184),Z4141,Z1400⟩⟩,⟨⟨(R u65 Z227 65),(R u98 Z1827 98),(R Z3229 u128 128),(R u65 Z227 65)⟩,⟨(R u82 Z910 82),(R Z2191 u171 171),(R Z3949 u78 78),(R u82 Z910 82)⟩,⟨(R u119 Z1174 119),(R Z2644 u123 123),Z4063,(R u119 Z1174 119)⟩,⟨Z1481,(R (R Z2960 u123 123) u125 125),Z4162,Z1481⟩⟩,⟨⟨(R u79 Z343 79),(R Z1904 u109 109),(R u63 Z3271 63),(R u79 Z343 79)⟩,⟨Z963,(R u112 Z2254 112),Z3994,Z963⟩,⟨Z1265,(R (R Z2724 u55 55) u181 181),Z4090,Z1265⟩,⟨Z1516,(R u63 Z3019 63),Z1516,Z1516⟩⟩,⟨⟨Z522,(R u119 Z1990 119),(R Z3907 u72 72),Z522⟩,⟨Z1027,(R u63 Z2396 63),(R Z4024 u109 109),Z1027⟩,⟨(R u82 Z1332 82),Z2801,(R Z4114 u109 109),(R u82 Z1332 82)⟩,⟨(R (R Z1632 u16 16) u160 160),(R Z3096 u188 188),(R (R Z1632 u16 16) u160 160),(R (R Z1632 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1779,(R Z3198 u190 190),(R u65 Z118 65)⟩,⟨(R u18 (R u1 Z840 1) 18),(R Z2112 u109 109),(R Z3934 u76 76),(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),Z2603,Z4048,(R u82 Z1120 82)⟩,⟨Z1424,(R u119 Z2895 119),Z4148,Z1424⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1838 98),(R u63 Z3236 63),(R u65 Z237 65)⟩,⟨Z917,Z2198,(R Z3955 u78 78),Z917⟩,⟨Z1191,Z2681,(R Z4068 u96 96),Z1191⟩,⟨(R (R Z1496 u95 95) u125 125),Z2966,Z4166,(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R (R Z377 u16 16) u136 136),(R u98 Z1942 98),Z3498,(R (R Z377 u16 16) u136 136)⟩,⟨Z969,(R u112 Z2266 112),Z4006,Z969⟩,⟨Z1277,(R u119 Z2739 119),Z4098,Z1277⟩,⟨(R (R Z1552 u78 78) u96 96),(R u63 Z3029 63),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩⟩,⟨⟨(R u79 Z555 79),(R Z2006 u111 111),(R Z3913 u72 72),(R u79 Z555 79)⟩,⟨Z1052,(R u112 (R u80 Z2476 80) 112),Z4029,Z1052⟩,⟨(R Z1366 u155 155),(R u127 (R u119 Z2840 119) 127),Z4119,(R Z1366 u155 155)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z3117,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u98 Z1732 98),(R u63 Z3125 63),(R u65 Z26 65)⟩,⟨Z618,(R u112 Z2045 112),(R (R Z3918 u76 76) u78 78),Z618⟩,⟨Z1064,Z2513,Z4034,Z1064⟩,⟨Z1381,(R u127 (R u119 Z2849 119) 127),(R Z4126 u109 109),Z1381⟩⟩,⟨⟨(R u65 Z129 65),Z1790,Z3221,(R u65 Z129 65)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z2151 98),(R Z3939 u76 76),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1154 u55 55) u151 151),(R u119 Z2621 119),Z4054,(R (R Z1154 u55 55) u151 151)⟩,⟨(R (R Z1446 u76 76) u96 96),(R Z2934 u185 185),Z4155,(R (R Z1446 u76 76) u96 96)⟩⟩,⟨⟨Z283,Z1866,(R u63 Z3243 63),Z283⟩,⟨Z948,(R (R Z2219 u111 111) u123 123),(R Z3960 u78 78),Z948⟩,⟨(R (R Z1232 u72 72) u96 96),Z2694,(R Z4075 u96 96),(R (R Z1232 u72 72) u96 96)⟩,⟨Z1501,Z2998,Z1501,Z1501⟩⟩,⟨⟨(R u65 Z449 65),Z1958,(R Z3899 u72 72),(R u65 Z449 65)⟩,⟨(R u82 Z1000 82),(R Z2302 u173 173),Z4016,(R u82 Z1000 82)⟩,⟨(R u82 Z1316 82),Z2782,Z4107,(R u82 Z1316 82)⟩,⟨(R u63 Z1568 63),(R u63 Z3037 63),(R u63 Z1568 63),(R u63 Z1568 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u98 Z1739 98),(R u63 Z3135 63),(R u65 Z30 65)⟩,⟨(R (R Z669 u78 78) u109 109),Z2064,(R Z3924 u76 76),(R (R Z669 u78 78) u109 109)⟩,⟨Z1075,Z2539,Z4039,Z1075⟩,⟨(R (R Z1392 u95 95) u123 123),Z2859,(R Z4130 u109 109),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z1796,(R (R Z3225 u125 125) u128 128),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,⟨(R u82 Z906 82),(R u98 Z2160 98),(R Z3945 u78 78),(R u82 Z906 82)⟩,⟨Z1167,(R u119 Z2632 119),Z4060,Z1167⟩,⟨(R Z1471 u157 157),Z2948,Z4159,(R Z1471 u157 157)⟩⟩,⟨⟨Z310,(R Z1899 u109 109),(R u63 Z3266 63),Z310⟩,⟨Z960,Z2233,Z3986,Z960⟩,⟨Z1248,Z2700,Z4080,Z1248⟩,⟨Z1510,Z3015,Z1510,Z1510⟩⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u78 78),(R (R Z1983 u55 55) u167 167),(R (R Z3903 u72 72) u96 96),(R (R (R Z506 u66 66) u76 76) u78 78)⟩,⟨(R u82 Z1011 82),(R u112 Z2369 112),Z4021,(R u82 Z1011 82)⟩,⟨(R u82 Z1328 82),Z2794,Z4111,(R u82 Z1328 82)⟩,⟨(R (R Z1629 u16 16) u160 160),(R Z3093 u188 188),(R (R Z1629 u16 16) u160 160),(R (R Z1629 u16 16) u160 160)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1746,(R u63 Z3139 63),(R u1 Z100 1)⟩,⟨(R u79 Z761 79),Z2094,(R Z3929 u76 76),(R u79 Z761 79)⟩,⟨(R u82 Z1113 82),(R u98 (R u82 Z2586 82) 98),Z4045,(R u82 Z1113 82)⟩,⟨Z1401,(R (R Z2884 u55 55) u184 184),Z4142,Z1401⟩⟩,⟨⟨(R u65 Z231 65),(R u98 Z1828 98),(R u63 Z3232 63),(R u65 Z231 65)⟩,⟨(R u82 Z912 82),(R Z2193 u171 171),(R Z3950 u78 78),(R u82 Z912 82)⟩,⟨(R Z1176 u95 95),Z2647,Z4064,(R Z1176 u95 95)⟩,⟨Z1490,(R (R Z2961 u123 123) u125 125),Z4163,Z1490⟩⟩,⟨⟨(R u79 Z344 79),(R u98 Z1932 98),(R u63 Z3273 63),(R u79 Z344 79)⟩,⟨Z964,(R u112 Z2255 112),Z3996,Z964⟩,⟨Z1268,(R (R Z2726 u55 55) u181 181),Z4092,Z1268⟩,⟨Z1533,(R u63 Z3023 63),Z1533,Z1533⟩⟩,⟨⟨(R u79 Z550 79),(R u119 Z1996 119),(R (R Z3908 u72 72) u109 109),(R u79 Z550 79)⟩,⟨Z1038,(R u63 Z2399 63),Z4026,Z1038⟩,⟨Z1341,Z2802,Z4116,Z1341⟩,⟨(R u34 (R u1 Z1668 1) 34),Z3111,(R u34 (R u1 Z1668 1) 34),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1780,(R Z3199 u190 190),(R u65 Z125 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2115 u109 109),(R Z3935 u76 76),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1126,(R (R Z2615 u55 55) u179 179),Z4049,Z1126⟩,⟨Z1429,Z2897,Z4150,Z1429⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1839 98),(R u63 Z3237 63),(R u65 Z238 65)⟩,⟨Z924,Z2200,(R Z3956 u78 78),Z924⟩,⟨Z1192,Z2682,(R (R Z4069 u96 96) u109 109),Z1192⟩,⟨(R (R Z1497 u95 95) u125 125),Z2992,Z4167,(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z440 65),(R u98 Z1943 98),Z3765,(R u65 Z440 65)⟩,⟨(R u18 Z971 18),(R Z2273 u76 76),Z4008,(R u18 Z971 18)⟩,⟨Z1280,(R Z2751 u125 125),Z4100,Z1280⟩,⟨(R u63 Z1557 63),(R u63 Z3030 63),(R u63 Z1557 63),(R u63 Z1557 63)⟩⟩,⟨⟨(R u79 Z556 79),Z2011,(R Z3914 u72 72),(R u79 Z556 79)⟩,⟨Z1057,(R u112 (R u80 Z2479 80) 112),Z4030,Z1057⟩,⟨(R Z1367 u155 155),(R u127 (R u119 Z2841 119) 127),Z4120,(R Z1367 u155 155)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z3118 u123 123) u128 128),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
