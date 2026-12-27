import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2576113 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 15033172003) (lf 90119) (lf 90119)) (lf 434221) (lf 98531217821732469624815622) (lf 1099011914909499570)) (node (node (lf 918828891648401546) (lf 14362894422) (lf 918828891648401546) (lf 918828891648401546)) (lf 12685025453) (lf 63227757764691) (lf 3482023)) (node (lf 47832446984199) (lf 1396146674501730326) (lf 119311441666201) (lf 3359055)) (node (lf 86322065875085) (lf 68723839311917) (lf 123709555343520) (lf 85771570872336))) (node (node (node (lf 4764852231) (lf 12885426222) (lf 4764852231) (lf 4764852231)) (lf 56628540203047) (lf 14027399305) (lf 9298262528114529304756)) (node (node (lf 82209907429036952849072136) (lf 123159664394326) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688745) (lf 5973385299) (lf 3260709)) (node (lf 14429905047) (lf 66524279136281) (lf 14832787611) (lf 3408225)) (node (lf 10403111055) (lf 139101174472861) (lf 1908841) (lf 138548129792016))) (node (node (node (lf 9740205152083657170950) (lf 117659958689846) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046897705) (lf 7315496973) (lf 1121530463204868280)) (node (node (lf 1204243) (lf 1876070) (lf 1204243) (lf 1204243)) (lf 102816619602099) (lf 1540279456911474758) (lf 3277107)) (node (lf 119309428007061) (lf 136901614280857) (lf 68725718491165) (lf 3178857)) (node (lf 53330676293657) (lf 869298094524989600) (lf 1859755) (lf 133051108442136))) (node (node (node (lf 5033385995) (lf 12483084346) (lf 5033385995) (lf 5033385995)) (lf 10994520700901422022666) (lf 1712209) (lf 139104664395965)) (node (node (lf 14161436819) (lf 136355683172466) (lf 14161436819) (lf 14161436819)) (lf 7852204085) (lf 66526963769431) (lf 3440961)) (node (lf 102814874558603) (lf 103916399648939) (lf 139103053717661) (lf 3342709)) (node (lf 123705863938193) (lf 1646787) (lf 1657386792259289136) (lf 136349911810076)))) (node (node (node (node (lf 1335431) (lf 835619) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 117661100425350) (lf 68727597867093)) (node (node (lf 1140973579) (lf 1876035) (lf 1140973579) (lf 1140973579)) (lf 15906349229) (lf 12470512450370236071954) (lf 3293455)) (node (lf 118207768879251) (lf 828762948696850582) (lf 136903762026649) (lf 3539279)) (node (lf 121506572230797) (lf 106115557187757) (lf 827491) (lf 100065222246416))) (node (node (node (lf 10134560903) (lf 15033172014) (lf 10134560903) (lf 10134560903)) (lf 88859811084653856798556166) (lf 8560262142083443769480) (lf 66527500640313)) (node (node (lf 88520417992841) (lf 14362214486) (lf 88520417992841) (lf 88520417992841)) (lf 62126769446957) (lf 7852433429) (lf 3211559)) (node (lf 48930482233367) (lf 66524816023593) (lf 120960373571738) (lf 3514795)) (node (lf 10738679950) (lf 9298010295745849426076) (lf 66528037642281) (lf 10200924184))) (node (node (node (lf 110512261111943) (lf 12214648886) (lf 110512261111943) (lf 110512261111943)) (lf 11342766217) (lf 13758980237) (lf 207816020082746)) (node (node (lf 3422740499) (lf 16242221170) (lf 3422740499) (lf 3422740499)) (lf 102816619585683) (lf 119311441748119) (lf 3359031)) (node (lf 7969822190145161576596) (lf 136901614182553) (lf 16980386013) (lf 3244397)) (node (lf 12953329821) (lf 106115221553312) (lf 1941613) (lf 10469359644))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 12550758539) (lf 7584096337) (lf 139104597278908)) (node (lf 46732801187861) (lf 12416622771) (lf 66526963769429) (lf 3547567)) (node (lf 1269907) (lf 103366643826858) (lf 53332555800657) (lf 3449251)) (node (lf 123708011454617) (lf 1745097) (lf 7852679219) (lf 12214255651)))) (node (node (node (node (lf 1597579) (lf 16241279011) (lf 1597579) (lf 1597579)) (lf 1482925) (lf 5973286921) (lf 136905641320661)) (node (node (lf 3154239495) (lf 917571) (lf 3154239495) (lf 3154239495)) (lf 1360113478899417102) (lf 16309199059) (lf 3391763)) (node (lf 100615582834823) (lf 100617260679318) (lf 136903761928345) (lf 3359063)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 1876195) (lf 13087408144))) (node (node (node (lf 11208351879) (lf 917550) (lf 11208351879) (lf 11208351879)) (lf 92370185240710) (lf 13758980235) (lf 1693419987324829752)) (node (node (lf 114910844559501) (lf 15033213024) (lf 114910844559501) (lf 114910844559501)) (lf 106114751733905) (lf 14295916693) (lf 3162411)) (node (lf 84628054252200188107210772) (lf 106115288719529) (lf 14094516378) (lf 3260771)) (node (lf 18143888220177) (lf 1441187618913452080) (lf 128108407095464) (lf 10201096216))) (node (node (node (lf 110512261243017) (lf 138550679928886) (lf 110512261243017) (lf 110512261243017)) (lf 15637815465) (lf 15906611405) (lf 8389566525)) (node (node (lf 10403094675) (lf 16913309820) (lf 10403094675) (lf 10403094675)) (lf 6863008549520194945170) (lf 972895731106496662) (lf 3506487)) (node (lf 1269787) (lf 9150449853405299277976) (lf 16980353229) (lf 3408241)) (node (lf 15100813465) (lf 680003) (lf 16980484301) (lf 10469531676))) (node (node (node (lf 13624369291) (lf 123158187999296) (lf 13624369291) (lf 13624369291)) (lf 4094042157) (lf 62128917192777) (lf 3187075)) (node (lf 954862087250813074) (lf 12685090997) (lf 66526963769369) (lf 3293509)) (node (lf 12550627475) (lf 102816283967642) (lf 1585320401323032608) (lf 3187075)) (node (lf 319523) (lf 1876181) (lf 63228563054643) (lf 12885426211)))) (node (node (node (node (lf 1543577607) (lf 16912449571) (lf 1543577607) (lf 1543577607)) (lf 1368103) (lf 15638012103) (lf 139104933028053)) (node (node (lf 79174434898054) (lf 16643981379) (lf 79174434898054) (lf 79174434898054)) (lf 35737416622125) (lf 133605092909203) (lf 3391773)) (node (lf 14429642899) (lf 66524279136309) (lf 9150562459341049888920) (lf 3539287)) (node (lf 8117414157133615890572) (lf 106115557138589) (lf 1612345848116297798) (lf 9664512016))) (node (node (node (lf 13356032135) (lf 102266795671606) (lf 13356032135) (lf 13356032135)) (lf 2751782921) (lf 7315497035) (lf 136905574121688)) (node (node (lf 7674638247921714299016) (lf 133055940280416) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 30240126951443) (lf 16443482325) (lf 3440943)) (node (lf 119307280507029) (lf 136901614297257) (lf 68725987057741) (lf 3424615)) (node (lf 53328528777233) (lf 106115557171377) (lf 15906660555) (lf 10201374744))) (node (node (node (lf 1006739467) (lf 117660227125306) (lf 1006739467) (lf 1006739467)) (lf 8560118009301034123400) (lf 183623811153990) (lf 68727329366077)) (node (node (lf 12013723795) (lf 16912449638) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 53332287348821) (lf 3277117)) (node (lf 12550643867) (lf 3959840811) (lf 123709890928797) (lf 3506545)) (node (lf 88521223381137) (lf 1728707) (lf 1657386792527921232) (lf 15369207836))) (node (node (node (lf 42333143965709) (lf 133053792796736) (lf 42333143965709) (lf 42333143965709)) (lf 11879686315) (lf 114912656949392) (lf 3293443)) (node (lf 30238247673863) (lf 16443220149) (lf 123709622509769) (lf 3195211)) (node (lf 85837127663781805736280084) (lf 68723570860061) (lf 123709890896033) (lf 3391869)) (node (lf 1368227) (lf 6912811079) (lf 133605898215603) (lf 1335363))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15033720928) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 118210990497927) (lf 133605831098546)) (node (node (lf 918828892453707914) (lf 15033172035) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879686285) (lf 47834460741651) (lf 3514795)) (node (lf 10256777027746147745798) (lf 1396146124410372118) (lf 136903762043033) (lf 3440975)) (node (lf 103914386186389) (lf 68723839311901) (lf 1859683) (lf 9663963152))) (node (node (node (lf 4764917767) (lf 548910) (lf 4764917767) (lf 4764917767)) (lf 56628003266567) (lf 15638143177) (lf 9298276040562678857908)) (node (node (lf 82209907429036952849055752) (lf 14362124374) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 35737416622097) (lf 6241820755) (lf 3309861)) (node (lf 118209782145159) (lf 35737953542169) (lf 14832722075) (lf 3440993)) (node (lf 87971266216078) (lf 139100905971869) (lf 66528037642343) (lf 85772107743256))) (node (node (node (lf 84122371432583) (lf 123157516910646) (lf 84122371432583) (lf 84122371432583)) (lf 7046766601) (lf 14027432139) (lf 1024115)) (node (node (lf 3422724115) (lf 917605) (lf 3422724115) (lf 3422724115)) (lf 133602945179827) (lf 1540279456911474710) (lf 3309875)) (node (lf 119309428072601) (lf 106115288604825) (lf 12839492372788570325020) (lf 3228009)) (node (lf 53330676293649) (lf 106115490054320) (lf 1663147) (lf 136349643374616))) (node (node (node (lf 5033517067) (lf 12483166266) (lf 5033517067) (lf 5033517067)) (lf 102815948431499) (lf 6510223437) (lf 139104127525053)) (node (node (lf 7748434236364146507923) (lf 138554706460786) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 53332287348761) (lf 3473729)) (node (lf 10537361547) (lf 103916399648923) (lf 139103053652125) (lf 3252619)) (node (lf 123708011454621) (lf 1679555) (lf 1990771) (lf 138548935098396)))) (node (node (node (node (lf 1597575) (lf 1335398) (lf 1597575) (lf 1597575)) (lf 1417385) (lf 1646665) (lf 68727597867061)) (node (node (lf 1140973575) (lf 1876163) (lf 1140973575) (lf 1140973575)) (lf 15906218125) (lf 14430150867) (lf 3457297)) (node (lf 10268893319) (lf 101167352135846) (lf 136904298930377) (lf 3277139)) (node (lf 121508719763613) (lf 106115557187741) (lf 860261) (lf 102264245534736))) (node (node (node (lf 11208302727) (lf 827438) (lf 11208302727) (lf 11208302727)) (lf 88859811120682653817520134) (lf 1663051) (lf 1693419988130267224)) (node (node (lf 97316511015049) (lf 133055269191766) (lf 97316511015049) (lf 97316511015049)) (lf 62126769446953) (lf 14564368595) (lf 3227943)) (node (lf 48929945346057) (lf 66524816023577) (lf 14765670554) (lf 3539297)) (node (lf 10738647182) (lf 9298023808193998979228) (lf 108807751456828358694338600) (lf 100065759117336))) (node (node (node (lf 92919001391241) (lf 12214730806) (lf 92919001391241) (lf 92919001391241)) (lf 15637749927) (lf 14832771277) (lf 2072701)) (node (node (lf 5570224147) (lf 16643981413) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 118761685926086) (lf 3408183)) (node (lf 7969822186296669536392) (lf 7084382990303170461848) (lf 15101304989) (lf 3342701)) (node (lf 15100813469) (lf 1597507) (lf 68727060930637) (lf 100066027552796))) (node (node (node (lf 11476787339) (lf 12885450816) (lf 11476787339) (lf 11476787339)) (lf 837764100167843978) (lf 6510223377) (lf 139104060407996)) (node (lf 86321931657363) (lf 12685058227) (lf 53332287332377) (lf 3178821)) (node (lf 12550627467) (lf 103366643826842) (lf 53332555800609) (lf 3473785)) (node (lf 123708011454609) (lf 1876169) (lf 64329148424243) (lf 12215148598)))) (node (node (node (node (lf 1335443) (lf 16241680498) (lf 1335443) (lf 1335443)) (lf 1876141) (lf 7047028745) (lf 136905641320629)) (node (node (lf 9961448974183116652550) (lf 1597552) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 1360113478899384334) (lf 14295916691) (lf 3293463)) (node (lf 118207768879239) (lf 1515577) (lf 9150593986187843240136) (lf 3424599)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 1908965) (lf 117657408552976))) (node (node (node (lf 13355835527) (lf 16241279022) (lf 13355835527) (lf 13355835527)) (lf 100066766635142) (lf 1663115) (lf 136905641238713)) (node (node (lf 114910844559497) (lf 15369764960) (lf 114910844559497) (lf 114910844559497)) (lf 97318323159184) (lf 14832836821) (lf 3309867)) (node (lf 84628054252200188107210760) (lf 106115288719513) (lf 1810525) (lf 3309923)) (node (lf 35736342732825) (lf 1441187618913452064) (lf 1941731) (lf 13087473688))) (node (node (node (lf 900812294115631238) (lf 105565599039546) (lf 900812294115631238) (lf 900812294115631238)) (lf 12416524425) (lf 14832738445) (lf 8389501021)) (node (node (lf 12013707411) (lf 917606) (lf 12013707411) (lf 12013707411)) (lf 8929043885775664726162) (lf 118761685827734) (lf 3522871)) (node (lf 1270046982567772170) (lf 1531963) (lf 14832738461) (lf 3441009)) (node (lf 12953329809) (lf 811075) (lf 16980484269) (lf 13087506460))) (node (node (node (lf 13624500363) (lf 15369502784) (lf 13624500363) (lf 13624500363)) (lf 7315267629) (lf 62128917192721) (lf 3227907)) (node (lf 954862087519248530) (lf 12416622741) (lf 123709622509781) (lf 3342661)) (node (lf 12550627467) (lf 1548349) (lf 1585320401054597152) (lf 3219847)) (node (lf 352291) (lf 1026937276964864194) (lf 134706483716307) (lf 12886237248)))) (node (node (node (node (lf 2617319431) (lf 16912769148) (lf 2617319431) (lf 2617319431)) (lf 30239724216359) (lf 13490512009) (lf 139104933028021)) (node (node (lf 1187857) (lf 16644595832) (lf 1187857) (lf 1187857)) (lf 26941189365777) (lf 16309182611) (lf 3522845)) (node (lf 118209782145171) (lf 35737953558553) (lf 9150593986187843141784) (lf 3244381)) (node (lf 10805797015) (lf 139101174472885) (lf 1612345848116297766) (lf 9664593936))) (node (node (node (lf 7305658333200028598407) (lf 105565330604086) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766631) (lf 6241787981) (lf 136905574121656)) (node (node (lf 7674638256168252850316) (lf 136354475212896) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 32439284424723) (lf 14832803989) (lf 3457327)) (node (lf 119307817394327) (lf 136901614297241) (lf 53332555702301) (lf 3457383)) (node (lf 53330676293661) (lf 106115557171361) (lf 15906660523) (lf 15369175064))) (node (node (node (lf 1812045835) (lf 123157785346106) (lf 1812045835) (lf 1812045835)) (lf 1400875) (lf 183623811153934) (lf 14020088509751603462204)) (node (node (lf 14161207443) (lf 16241279088) (lf 14161207443) (lf 14161207443)) (lf 3557187605) (lf 66526426882133) (lf 3350935)) (node (lf 1286299) (lf 3959840795) (lf 139103322218701) (lf 3539313)) (node (lf 106113677893785) (lf 1859779) (lf 1657386792527921200) (lf 10469818396))) (node (node (node (lf 86321394720907) (lf 136352327729216) (lf 86321394720907) (lf 86321394720907)) (lf 12684992683) (lf 123159329734800) (lf 3326211)) (node (lf 47830433718279) (lf 1499191) (lf 136904298930391) (lf 3244363)) (node (lf 85837127663781805736280076) (lf 35738221977629) (lf 123709823844560) (lf 3416479)) (node (lf 1400995) (lf 6912925767) (lf 134156727894226) (lf 1597603))))) (node (node (node (node (node (lf 1138823) (lf 1876003) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 117661167575234) (lf 2007157)) (node (node (lf 1171471) (lf 15033983072) (lf 1171471) (lf 1171471)) (lf 15906250925) (lf 63227757748243) (lf 3547567)) (node (lf 10268893331) (lf 101717107957927) (lf 136904298930389) (lf 3457359)) (node (lf 121506572230805) (lf 95509714816837451367415836) (lf 13060808269526108487714) (lf 10939924496))) (node (node (node (lf 4765048839) (lf 1597486) (lf 4765048839) (lf 4765048839)) (lf 56628540137479) (lf 14564270217) (lf 2039929)) (node (node (lf 97316511015053) (lf 15369683030) (lf 97316511015053) (lf 97316511015053)) (lf 62126769446959) (lf 7852433491) (lf 3326245)) (node (lf 7896026202252887867526) (lf 66524816023605) (lf 14161633435) (lf 3473761)) (node (lf 87971266216078) (lf 139100905906333) (lf 62129454243913) (lf 10200834072))) (node (node (node (lf 92919001325703) (lf 12214640694) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 14832738507) (lf 1024059)) (node (node (lf 5570207763) (lf 1876080) (lf 5570207763) (lf 5570207763)) (lf 102816485367955) (lf 1540279456911376406) (lf 3326259)) (node (lf 6789122479188201341064) (lf 136902151184553) (lf 15101305045) (lf 3309929)) (node (lf 10805813401) (lf 106115490054304) (lf 15235375275) (lf 138548666662936))) (node (node (node (lf 9597722763) (lf 133053390143546) (lf 9597722763) (lf 9597722763)) (lf 12550774955) (lf 7583965261) (lf 139104597410012)) (node (node (lf 15944596496403) (lf 138555109113976) (lf 15944596496403) (lf 15944596496403)) (lf 7852171285) (lf 66526426882121) (lf 3506497)) (node (lf 12550643867) (lf 103916399583387) (lf 9298167940976408625308) (lf 3375481)) (node (lf 106113677861009) (lf 1745091) (lf 7852679267) (lf 376867)))) (node (node (node (node (lf 1204363) (lf 917539) (lf 1204363) (lf 1204363)) (lf 1482921) (lf 4899528713) (lf 112434676543674628493180980)) (node (node (lf 3154255887) (lf 835651) (lf 3154255887) (lf 3154255887)) (lf 26941189316623) (lf 133605092925651) (lf 3490065)) (node (lf 12282175639) (lf 101167352135830) (lf 123709622395033) (lf 3293523)) (node (lf 121508719730837) (lf 139101174472891) (lf 893029) (lf 105562780467216))) (node (node (node (lf 13355786375) (lf 1876014) (lf 13355786375) (lf 13355786375)) (lf 100616656707719) (lf 1486229663507824650) (lf 1693419988130267192)) (node (node (lf 114908697059465) (lf 136353804124246) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446929) (lf 14832804051) (lf 3309863)) (node (lf 48929945329673) (lf 106115288719541) (lf 14765605018) (lf 3162467)) (node (lf 10335993998) (lf 1581121) (lf 108807751488355205353373736) (lf 102264782405656))) (node (node (node (lf 110511187435657) (lf 133053121708086) (lf 110511187435657) (lf 110511187435657)) (lf 12416589993) (lf 15906513101) (lf 8389566573)) (node (node (lf 82814444134824463330082835) (lf 16644874360) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 133602945163411) (lf 972895731106496662) (lf 3424567)) (node (lf 7969822190145161576584) (lf 9150449853405433594024) (lf 16980353237) (lf 3285391)) (node (lf 10805780625) (lf 581699) (lf 68727060930605) (lf 102265050841116))) (node (node (node (lf 13624270987) (lf 13087801408) (lf 13624270987) (lf 13624270987)) (lf 1417261) (lf 7583965201) (lf 1139544861982818492)) (node (lf 99516339626131) (lf 12148170901) (lf 66526963769417) (lf 3227973)) (node (lf 1269899) (lf 103366643761306) (lf 1585320401323098192) (lf 3506553)) (node (lf 8265006124671490523280) (lf 1745101) (lf 7718330451) (lf 12482723875)))) (node (node (node (node (lf 1597587) (lf 16643981347) (lf 1597587) (lf 1597587)) (lf 1876149) (lf 14027399367) (lf 139104664576213)) (node (node (lf 9731956875) (lf 16241279043) (lf 9731956875) (lf 9731956875)) (lf 1360112928808026126) (lf 16309215443) (lf 3522841)) (node (lf 118209782161559) (lf 35737953558581) (lf 8265118743802991411352) (lf 3473751)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 1941733) (lf 123154966773776))) (node (node (node (lf 11208417415) (lf 16643981358) (lf 11208417415) (lf 11208417415)) (lf 1384489) (lf 1679437) (lf 136905641107641)) (node (node (lf 6493974569610265067656) (lf 15033221216) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1466419) (lf 16443449557) (lf 3359023)) (node (lf 84122774184073) (lf 136902151184567) (lf 68725987057749) (lf 3342691)) (node (lf 53328528777241) (lf 1441187618913386528) (lf 1941707) (lf 117657945423896))) (node (node (node (lf 900812294652502150) (lf 12482797626) (lf 900812294652502150) (lf 900812294652502150)) (lf 15637881001) (lf 15906480269) (lf 8389500989)) (node (node (lf 14161191059) (lf 16241279078) (lf 14161191059) (lf 14161191059)) (lf 8929061900174174208146) (lf 118211594469526) (lf 3391803)) (node (lf 10537361555) (lf 4094124083) (lf 16980353181) (lf 3457393)) (node (lf 15100813457) (lf 1630403) (lf 15906480301) (lf 117658213859356))) (node (node (node (lf 15944059559947) (lf 12885737536) (lf 15944059559947) (lf 15944059559947)) (lf 7315365933) (lf 123709085556881) (lf 3260675)) (node (lf 1237015) (lf 16443187381) (lf 136903762043093) (lf 3162439)) (node (lf 1286173) (lf 35738222026781) (lf 123709890961617) (lf 3309947)) (node (lf 417827) (lf 1630279) (lf 134706483716275) (lf 548899)))) (node (node (node (node (lf 1543626759) (lf 12214255662) (lf 1543626759) (lf 1543626759)) (lf 56628540153895) (lf 14564335817) (lf 9298276040563618513076)) (node (node (lf 26940249612303) (lf 16912449603) (lf 26940249612303) (lf 26940249612303)) (lf 62125695688749) (lf 8929188018558074372242) (lf 3178789)) (node (lf 12282159239) (lf 66524816023607) (lf 9150593986187708924056) (lf 3318163)) (node (lf 10805797007) (lf 106115557073053) (lf 1612345848116068390) (lf 133050571571216))) (node (node (node (lf 1122313) (lf 12214362166) (lf 1122313) (lf 1122313)) (lf 3825606697) (lf 7315529805) (lf 136905573990584)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 1761367) (lf 3506479)) (node (lf 119309428007063) (lf 106115288703129) (lf 68725987057693) (lf 3506535)) (node (lf 35736342700049) (lf 106115557105825) (lf 15906463915) (lf 10201382936))) (node (node (node (lf 2885804043) (lf 12483076154) (lf 2885804043) (lf 2885804043)) (lf 32438747504683) (lf 183623811121166) (lf 139104664527069)) (node (node (lf 12013756563) (lf 16643981424) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 48934106603545) (lf 3375425)) (node (lf 102814874558611) (lf 3959775259) (lf 123709890863261) (lf 3277173)) (node (lf 123705863938201) (lf 696397) (lf 13577312604388730732592) (lf 10469900316))) (node (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 11611234445) (lf 123159329702032) (lf 3350935)) (node (lf 47832447000599) (lf 1396146674501828646) (lf 123709622509721) (lf 3293515)) (node (lf 85837127663781805736230924) (lf 68723839311925) (lf 123709823844512) (lf 3383707)) (node (lf 1466531) (lf 5839052807) (lf 134156727894194) (lf 14362001443))))) (node (node (node (node (node (lf 1204359) (lf 1876131) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 109964519030918) (lf 66528306159669)) (node (node (lf 25839664226315) (lf 827459) (lf 25839664226315) (lf 25839664226315)) (lf 12684992653) (lf 12470512451469814947906) (lf 3326217)) (node (lf 100615582834835) (lf 101717107957911) (lf 123709622493337) (lf 3490127)) (node (lf 103914386186381) (lf 106115557187765) (lf 1089996469384528034) (lf 9664053264))) (node (node (node (lf 9597689991) (lf 14362001454) (lf 9597689991) (lf 9597689991)) (lf 88858040197222780681601030) (lf 15638012041) (lf 66528306077753)) (node (node (lf 114908697059469) (lf 14362132566) (lf 114908697059469) (lf 114908697059469)) (lf 62125695688721) (lf 6241853525) (lf 3162407)) (node (lf 1253401) (lf 35737953443865) (lf 14765670602) (lf 3490145)) (node (lf 10738679958) (lf 7084401006900703232156) (lf 62129454243881) (lf 10939990040))) (node (node (node (lf 110511187370119) (lf 15369420854) (lf 110511187370119) (lf 110511187370119)) (lf 12416524455) (lf 15906480331) (lf 942139)) (node (node (lf 1812127763) (lf 16241279077) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 1540278906820018198) (lf 3424565)) (node (lf 7969714099905612644488) (lf 136902151184537) (lf 15101305037) (lf 3342697)) (node (lf 10805813393) (lf 106115489988768) (lf 129757540335786) (lf 10940022812))) (node (node (node (lf 13624254603) (lf 136351925076026) (lf 13624254603) (lf 13624254603)) (lf 11611234443) (lf 6510223433) (lf 139104597409980)) (node (lf 29139004497941) (lf 93091568025198314593337364) (lf 66526426882073) (lf 3522881)) (node (lf 12550627475) (lf 102816351084699) (lf 1843297) (lf 3424633)) (node (lf 123705863905425) (lf 1679561) (lf 7852679251) (lf 1335342)))) (node (node (node (node (lf 1335435) (lf 1335408) (lf 1335435) (lf 1335435)) (lf 1876137) (lf 7047159881) (lf 139104933028083)) (node (node (lf 3154239499) (lf 1597542) (lf 3154239499) (lf 3154239499)) (lf 1360113478899417126) (lf 118211795902611) (lf 3522833)) (node (lf 14429659287) (lf 101167352037526) (lf 136904298930329) (lf 3342675)) (node (lf 121508719730829) (lf 103916399665309) (lf 958565) (lf 9664225296))) (node (node (node (lf 10134610055) (lf 835630) (lf 10134610055) (lf 10134610055)) (lf 100066833784994) (lf 1679563) (lf 1693419988130136120)) (node (node (lf 97317584773263) (lf 138552827412566) (lf 97317584773263) (lf 97317584773263)) (lf 106114751766673) (lf 16443416787) (lf 3326247)) (node (lf 48932092846089) (lf 136901614297269) (lf 120960373571738) (lf 3228003)) (node (lf 1318945) (lf 35738222010417) (lf 136904835670185) (lf 105563317338136))) (node (node (node (lf 110512261177481) (lf 136351656640566) (lf 110512261177481) (lf 110512261177481)) (lf 11879653513) (lf 14027432077) (lf 8389566557)) (node (node (lf 10134659219) (lf 16912449637) (lf 10134659219) (lf 10134659219)) (lf 133603213598867) (lf 118761685926038) (lf 3473719)) (node (lf 7969822190145161560200) (lf 9150418326558640242840) (lf 14832803997) (lf 3375473)) (node (lf 12953329817) (lf 614467) (lf 13429788191944442740780) (lf 105563585773596))) (node (node (node (lf 11476885643) (lf 117660629778496) (lf 11476885643) (lf 11476885643)) (lf 7315234859) (lf 62128917192781) (lf 3162371)) (node (lf 99516339658901) (lf 16443154611) (lf 53332287234073) (lf 3260741)) (node (lf 1532059) (lf 846779546229620890) (lf 1585320401323098144) (lf 3539321)) (node (lf 1335331) (lf 1876173) (lf 7718330419) (lf 12483584058)))) (node (node (node (node (lf 873787397950750854) (lf 16644333688) (lf 873787397950750854) (lf 873787397950750854)) (lf 1026919682631073954) (lf 14564270279) (lf 139104664576181)) (node (node (lf 9731956871) (lf 16241942642) (lf 9731956871) (lf 9731956871)) (lf 1450033) (lf 14430134419) (lf 3277083)) (node (lf 12282159251) (lf 31339772813337) (lf 9150593986187843240088) (lf 3490135)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 2007269) (lf 15369109520))) (node (node (node (lf 13355901063) (lf 16912449582) (lf 13355901063) (lf 13355901063)) (lf 3825541159) (lf 6241755211) (lf 136904835801273)) (node (node (lf 7674566190327676371080) (lf 15033303136) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 14564368533) (lf 3408175)) (node (lf 101715094462613) (lf 101717107875993) (lf 53332555767837) (lf 3359079)) (node (lf 35736342732817) (lf 1441187618644951072) (lf 1941675) (lf 123155503644696))) (node (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (lf 15637749897) (lf 8707854109071898132620) (lf 8389369917)) (node (node (lf 10403111059) (lf 16643981414) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 1777753) (lf 3522875)) (node (lf 10537361547) (lf 4094124075) (lf 139103322218709) (lf 3482023)) (node (lf 15101075617) (lf 1663171) (lf 1135037413527748780) (lf 123155772080156))) (node (node (node (lf 24740957921293) (lf 12885819456) (lf 24740957921293) (lf 24740957921293)) (lf 7315234829) (lf 123709085524113) (lf 3285391)) (node (lf 47830433718291) (lf 12685058197) (lf 119311441764505) (lf 3162443)) (node (lf 85835946946058649289785356) (lf 68723839311931) (lf 123709890961569) (lf 3342715)) (node (lf 811043) (lf 5839069255) (lf 134706483585203) (lf 1597475)))) (node (node (node (node (lf 2617368583) (lf 12482723886) (lf 2617368583) (lf 2617368583)) (lf 30239724199943) (lf 15638077641) (lf 9150688575524852891828)) (node (node (lf 82209907429036952849072140) (lf 16913031292) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622121) (lf 1744981) (lf 3227941)) (node (lf 14429642887) (lf 66524279136297) (lf 14832787659) (lf 3375457)) (node (lf 10805764239) (lf 139101174472877) (lf 1612345298024710182) (lf 136349106503696))) (node (node (node (lf 9740205152083120300038) (lf 13087719478) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 7046832169) (lf 7315628109) (lf 136904768684216)) (node (node (lf 7674638256168252833928) (lf 835685) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92487031319405306755432466) (lf 48934106488855) (lf 3522863)) (node (lf 101715631349909) (lf 136902151184565) (lf 68725718556701) (lf 3539303)) (node (lf 53328528744465) (lf 106115288670369) (lf 1859787) (lf 10201464856))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 32438747488267) (lf 183623408467982) (lf 139104664527037)) (node (node (lf 14161240211) (lf 16912449648) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 53332287348809) (lf 3408193)) (node (lf 10537361555) (lf 11584825526706189451290) (lf 139103322218653) (lf 3309941)) (node (lf 106113677893777) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 133051376877596))) (node (node (node (lf 112711552868493) (lf 14362001475) (lf 112711552868493) (lf 112711552868493)) (lf 15906218155) (lf 1728595) (lf 3449251)) (node (lf 47832446984211) (lf 1396146674501828630) (lf 136903762043081) (lf 3342667)) (node (lf 88521223397525) (lf 35738221912093) (lf 123709823778976) (lf 83572547584016)) (node (lf 1859747) (lf 6912794631) (lf 134156727763122) (lf 14362632278))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20a2473c4950995 0x173a474c795054e 0xab441048eb8b1a 0xa943c648ed854e) (w 0x1162476c8ed0f0e 0xf4c2cc48ef88d2 0x7dc2cd48f1879a 0x10741f948f383e2)) (q (w 0x23de47685e091eb 0x1b7447cc77d0e6d 0x1da435c48fb8b3e 0x22ea47fc73911fb) (w 0x1ef2480c8b50b46 0x24162d1890389e2 0x1efa483c77d0db9 0x242646e88b709e2))) (q (q (w 0x22d2373c6850dcd 0x1d9a481c8d71206 0x2436370890b8ed2 0x1d9c487c7690ea5) (w 0xfca489c5e11223 0x1df435a49158a02 0x1d9c3b48722922f 0x18bc48cc5730ecf)) (q (w 0x24762d1862a9237 0x1c7a48fc77d0ec9 0x23e43b249218efa 0x234c23987989247) (w 0x249e340873a924b 0x1b2235ac9070d69 0xc4c1864929923e 0x24b622188f49257)))) (q (q (q (w 0xfca497c77d0e9d 0x1d8c3a4493188ae 0x24d62e7869f1267 0xf7c2e789330dd9) (w 0x1a36394868c8b9f 0x1d3a499c221051d 0xa941db4937922e 0x24ee1ba87dc9273)) (q (w 0x23da49ec11309a5 0x18a42f048f78b46 0xb3c00b493f8ae6 0x4840d6494183fa) (w 0x251618e82fc9287 0x188a4a3c3770761 0x1ad44a3494985ea 0x134a4a3c2a5051e))) (q (q (w 0x1cda4a5c415083a 0xba4168494d925e 0x9ec13f8666929f 0x254e0eb81aa92a3) (w 0x2556438854910f9 0x24b24abc3a1032d 0x14ac2be857f0956 0x140c31f49598a5a)) (q (w 0x257630785fe92b7 0x257e43e838b10d1 0x16024b0c33d042d 0xe5c42949638a1a) (w 0x6aa4afc95f0742 0x43c0d34965821e 0x21024b4c82712cf 0x25ae0d3810d021e))))) (q (q (q (q (w 0x25b644087ff002d 0x1b944b7c7290e4d 0x1c124b9c57112e3 0x143c32047058eae) (w 0x164c2cb88cd068e 0x1c1e39487068c83 0xa4c22e89758d7a 0x25e633f86cc92ef)) (q (w 0x25ee0af8163002d 0x25f62af83a10331 0x22f236ac77b0da9 0x25ea4bfc85b072e) (w 0x25ee0b288570fde 0x5a4c0c9730769 0x5a4c1c81b113e 0x5a3f9c86d0fe6))) (q (q (w 0x5a401c803110a 0x25f23f7c8570fde 0xa041d4497d83c6 0x261e1e283c9130b) (w 0x1a941ef867d0de5 0x156c2ab83f29313 0x19ac14283c69317 0xd0c4b0498d873e)) (q (w 0x13de27b891492c3 0x1aea48ac54912b1 0x1b8c14986bb8d02 0x201e4038016931f) (w 0x26461eb83d90a4d 0x18ba4c9c77d0d91 0x264c36e4995921a 0x1b424ccc301132f)))) (q (q (q (w 0x165c33246838d06 0x149c496899b8b2a 0x1c4a4cec5490afe 0x1df4388499f8ed2) (w 0x1d6a4d1c7651343 0x1c624d2c5e10d0a 0x1fac00b49a78d0a 0x4340a249a9907e)) (q (w 0x1a1435f49ab8666 0x26be4cf8702935b 0xc7445649b1898a 0xfca4d9c86f1082) (w 0x138442749b58aa2 0x1c7a4dbc8431082 0x1dec3bc49b99342 0x26ee12582168ef3))) (q (q (w 0x22ea483c9070e21 0x26f64218871063a 0xe34468881b12c1 0x5ac00b49bf8712) (w 0xafc33b86c09383 0x1ffc10b46778d42 0x1bac1ef46c1914a 0x7ec0fe83689387)) (q (w 0x16542cb8666938b 0x25864e28961138f 0x206e468881b042d 0x271619e834312c2) (w 0x19f6101867d0d49 0x59c352c105034d 0x272e307863c9393 0x273642989c90fe5)))))) (q (q (q (q (q (w 0x1ffe3ff88811381 0xe241e1827906d1 0x165c30989ba9383 0x26ee0fc863d0c7e) (w 0x16444e7c5970bf9 0x274e0e789aa93a3 0xdc24eac38d06d5 0x275e0b581a900d6)) (q (w 0xa4c4ecc9170e3d 0x1fac4e4801693b7 0xed23f5c839107e 0x5bc0d649dd92e2) (w 0x278624b84ce93bf 0x278e0fc81fd0621 0x27961ea83d909a9 0x17f249ac9350405))) (q (q (w 0x263c1da49e78c1e 0x27ae0b481a693d3 0x1c7c4f6c77d0e01 0x27c639c859c93df) (w 0x27c24f9c60f0c71 0x269c262467f8cfe 0x249c38a49a78da6 0x1b3647e86cc93e3)) (q (w 0x18fc17c8251042d 0xc2a47ec2810c7a 0x190447e81f903fa 0xf141e486250a1e) (w 0x3ca320c33303d2 0x23f617b84bb031a 0x5342be89f5819e 0x1da438149f7829e)))) (q (q (q (w 0x3440c180f293f3 0x69c25b82f713f7 0xf1408689ab13ee 0x1f8a4d5c33303d2) (w 0x1f6a4fbc37706ea 0x21924fec86106ea 0x20da4ffc7df06ea 0x1672500c7c90706)) (q (w 0x209400b4a038b46 0x278c00b4a058fce 0x61407949e393ca 0x3ca0c2c0d10976) (w 0x165c2fd4a0785da 0x7e41184a098b22 0x164c2cb863a8463 0x41c164830c9417))) (q (q (w 0x283e3408754941b 0x284641384e11069 0xd3a509c9110c61 0xeda50ac20b0422) (w 0x11fc2984a178546 0x24de49b85da9433 0x43c50dc1c5034d 0x82c108834c943b)) (q (w 0x2886123822e943f 0x288e1ea83d90999 0xea2512c48b07e5 0x46400b4a2785e2) (w 0xbc41b54a29823e 0x5bc0d44a2b85d2 0x28be0e481a6945b 0x1a74518c7710cdd))))) (q (q (q (q (w 0x18ba519c2030006 0x12dc0794a3589e2 0x5140a68387146f 0x10940294a39878a) (w 0xa4435a83b49477 0x19c43378002947b 0x19c60b488028cdf 0x24a618089290c61)) (q (w 0x28fe18d831d0f85 0x2082117c1f9045d 0x5bc2954a41863a 0x291603985309487) (w 0x18ba342c6850dad 0xc8451a46d78642 0x291e07a81ac946b 0x161a524c2210b3d))) (q (q (w 0x1b3a2c3c1ff0b22 0x73c3db4a4b8d02 0x22ec17d89bd0642 0x293e2d18630949b) (w 0x1b8a497c92f0e01 0x181433246818d02 0x1a06340875494a3 0x19a23aac5df076e)) (q (w 0x6a2529c60506e6 0x26d252ac06f00d6 0x295e29389b58a9a 0x14c249bc9370521) (w 0x187a52cc171092e 0x265c17f4a5b896a 0x133252fc3b314bb 0x298600a84f70212)))) (q (q (q (w 0x2942531c2ef0cd1 0x14841b64a518b92 0x299e0b8852a94cb 0x29a633582f90cc9) (w 0x1ed2525ca4b0e75 0xbec4d98321039e 0x29b6257849c94d7 0x19aa537c2b10169)) (q (w 0xbf2538c3730b92 0x12e43354a738442 0xf5c1ec853094eb 0x29e6302862e94ef) (w 0x69a37bc7710ded 0x15e42964a7b83ae 0x29fe21280be94fb 0x1e6a540c38d0cd1))) (q (q (w 0xa94541c8310546 0x2a0e4768a82950b 0x21ea543c9a10e9d 0x12542984a898642) (w 0x2a3610583aa9517 0xfca547c7690e71 0xde43e74a918a8e 0xd401c84d486f3)) (q (w 0x2a5625983f29527 0xfca380c91f0e01 0x13e41f9491f896a 0x2a662678a9789e6) (w 0xfca54dc1cb0afd 0x82c1a84a9d8a16 0x18fc17a8620953f 0x15145484aa18c72))))))) (q (q (q (q (q (q (w 0x2a96273862e9547 0x1d3a553c2b506e1 0x292c1804aa99326 0x9542d84a4b8b3a) (w 0x18fa555c6390c7a 0x10cc2984aad84a2 0x1afe4d286be955f 0xc344d2c2470461)) (q (w 0x374559c3111563 0x5a55ac117034e 0xf1a3d3c7b30f4e 0xacc55bc3c905e2) (w 0x1baa55cc20d0422 0x28c61ef80031462 0x253c16882eb0789 0xadc15d8a329577))) (q (q (w 0x198417c8622957b 0x133c256857c957f 0x81610280169583 0xf1c1e2824d069d) (w 0x18e42cb8aa09587 0x2b1e04a81a8958b 0xc42564c5830bf9 0x112c2be4acb8596)) (q (w 0xfb428c8acd8b02 0x168431d4acf87ce 0x15fc496857c95a3 0x2b56165837095a7) (w 0xdb256bc3310789 0x26241014ad98712 0xf2414083c49313 0x15fc20e857c95b7)))) (q (q (q (w 0x2b7e25a866495bb 0x2b8640e831b0f51 0x2b8e04a81d50351 0x13e107804f07e5) (w 0x15ca4eec9dd0add 0x1ca43ac4ae588e6 0x2ba624a84ce95cf 0x14b2575c0070131)) (q (w 0x24f2576c551085e 0x12e42fd493d89ee 0x2bc6248852b15df 0x15ba579c1d11391) (w 0x15243344af589c6 0x16bc27f863895ef 0x18e412a863c95f3 0x135420b84ce84ab))) (q (q (w 0x2bf64cb83b695f7 0xb742f486770405 0x191c24a88da8cef 0x112c22980b895ff) (w 0x262613b89889603 0x2c0e33285b90bf5 0x2c1629884450a55 0x15fa583c2cb0c05)) (q (w 0xeca584c1eb08ea 0x17dc30f4b0b8706 0x26541d94b0d85de 0x2c460b7836a961f) (w 0x14c4589c5c506e1 0x27bc2b64b1582de 0x2c66234845b162f 0x131458dc9b90ae5))))) (q (q (q (q (w 0x2c7e0ed83c4963b 0x2c86286850707e5 0x18c254ec5051539 0x24662d184f11232) (w 0x152512c3d71449 0x15605f80bb004e 0x6aa591c8ed076d 0x2b9c3934b25839a)) (q (w 0x2c9e16585fc95cf 0x11c62d284710bb1 0x6a2594c4690bbd 0x11a42b84b2b82b6) (w 0x190c24a8832965b 0x2540e681a2965f 0x15cc4f784589663 0x1a0e34187169667))) (q (q (w 0xdcc1b64b3585fe 0x2ce623485d8966f 0x15ca59dc26915a9 0xac41e44b3d88ce) (w 0x2d061d083c4967f 0x2d0e1168337061d 0xf7a5a2c38b163d 0xe8458f46f38de6)) (q (w 0x16644918630968f 0x2d2641788310b46 0x17ea364c9210d91 0x70458e4b4b8b66) (w 0x25342cc4b4d81fa 0x1ca438b4b4f8bb2 0x2d4613489408e2f 0x15f42bd81d508f1)))) (q (q (q (w 0x2d560f3858096a7 0x17625abc4070995 0x20c42d1891d1222 0x6bc0d44b59905e) (w 0x1b4e37486d296b7 0x2d762658037099d 0x2d2e29384b91695 0x2d66418846916b1)) (q (w 0x26c25a5c5b51695 0x15b25afc4e701fa 0xf125b0c5d915ce 0x2d745ab4b6383d2) (w 0xa5c05d878696af 0x276042809d035e 0xde01c8037061d 0x8c205dc3390c7d))) (q (q (w 0x2d96185830d006a 0x149a5b3c5a1169d 0xfcc223c451088e 0x2d2e41688251696) (w 0x13025b4c4af1555 0x11a41fd85d9150e 0x2a1e41a8a110b46 0x11725b5c3fb0981)) (q (w 0x1c0c2b985df013a 0x1df43b4871f0e9e 0x11a426087110e26 0x18fc2c28b66813b) (w 0x85c38e83490e66 0x1ea41ef86130de2 0x137c27184d91556 0x11a41fd809d09ae)))))) (q (q (q (q (q (w 0x20ac3f387e51046 0x11fc2e485e3105a 0x1754418882f1696 0xfcc2268455086a) (w 0x209c41688250922 0x2a1c4148b4b092a 0x20a424a88271062 0x20bc5a5847f0b92)) (q (w 0x1144226857a813b 0x19140b7881e88ab 0x20dc543c52d0e23 0x2d9e2da85d108a2) (w 0x2da61f98a9d16d1 0x20945a5809d16ce 0x2cbc41b4b67905a 0x11b448785dc96db))) (q (q (w 0x13043c388ed0e26 0x14641fd81e903ce 0x15ec26b8b6d104e 0x2d2c23f85c90afe) (w 0x17441f688350b46 0x1ea22eec44d08a2 0x1dc4375471383ce 0x272375c3df0e5a)) (q (w 0x20bc5b388310bba 0x177624883f2813b 0x2d2c412882d013a 0x243e2d18598813b) (w 0x2d2e391899f0985 0x17f25b3c3310615 0x15b25b6c6130586 0x1bb41ef4b6f88d2)))) (q (q (q (w 0x2dc630786648ddb 0x2dce41287e71451 0x2c125bacb0b1041 0x20b441283f30e22) (w 0x10bc2a385268e23 0x2de64da8b7096ef 0x20b44128711106e 0x92c2d84711813a)) (q (w 0x17fa5bec63f16f7 0x16625bfc6130586 0x26e42b64b818b06 0x14725c2c4c51707) (w 0x2e1e26584d5022a 0xfe4378c6f107bd 0x160c35185990e3a 0x182c11e85fb0406))) (q (q (w 0x18c42f086050c12 0x1db439e8759123a 0x15b42e687270e52 0xfe623485a316c2) (w 0xfe4299842f0a4d 0x208c4148b5709ae 0x10d4417882b0fca 0x20c4416882507e6)) (q (w 0x1ea2393c711106a 0xbbc31147298656 0x1c9a5c4c5fb0c06 0x20b441283f316ee) (w 0x20a450883f88e4f 0x10bc29385330a8e 0x20ac3f288230e4e 0x20941f98435105e))))) (q (q (q (q (w 0x1c4441a8831105a 0xcac0d983b287f3 0x20dc2178a568e23 0x20b441283f307f2) (w 0x1c9e13985ce87f3 0x15b45c5c7670c55 0x19ac33385330c0a 0x167c11d85ac971b)) (q (w 0x4243d4423b8b32 0x42626b84f1099e 0x6ac0aa8097002d 0x1f243c381571452) (w 0x6bc0dd81c312d2 0x28a625e88250fce 0x149a5c7c9ef0ae1 0x16fc5558b918966))) (q (q (w 0x2e560b985309727 0x18442fd882d1725 0x2c5c4774b9387f2 0x2e5e1cf8820962f) (w 0x1c0647787011239 0x209c50883fb1062 0x2094293842b16ae 0x18144178b93106a)) (q (w 0x2e661fc84b9096a 0xfb45cc8b531051 0x2e661fc84b9096a 0x17ec5cdc5bf0a4d) (w 0x2e765cc83f90966 0x15144148a1116dd 0x1df438f85270a66 0x168c1fd85990e6e)))) (q (q (q (w 0x16fc5ab8831104e 0x20d41fc882f104a 0x2e642fd85831726 0x243c41843f9973a) (w 0x27e439c4b6f905e 0x20c45b788ef0e73 0x18542ab866493f3 0x248649087369727)) (q (w 0x2e662bf84b30b01 0x2e760ac838b06d5 0x14cc1fd8469162d 0x2c5e298852b0856) (w 0x23ba5cfc98b0cc9 0x10bc1f94ba187f6 0x2e9624883f89747 0x2e9e0d380690355))) (q (q (w 0x20b44128ba51521 0x11d40f488f69753 0x15ec2be87a908c2 0x1c5426084d709ce) (w 0x1cec3be87570e9e 0x209c1fd8b6f0e6e 0x2e941f98ba9092a 0xfe42c1882f08fe)) (q (w 0x1cde418882d104a 0x20d45b48547150d 0x16fc5cf88370e6e 0x274412882d0be6) (w 0x268c260473787f2 0x1df61fa845c8e77 0x20da543c31b076d 0x9ac322827b0cd6)))))))) (q (q (q (q (q (q (q (w 0x151c3f3816f103e 0x151c2e3852d00de 0x20b424883f3085e 0x1cdc1fc809d104a) (w 0x161e1ed85868e6f 0xb523f3c0d3140d 0x7e411942d583fa 0x187e2cb861e8467)) (q (w 0x1022310c5970c41 0xf54202440987aa 0xb4e0fe82d2880b 0x1272135c1fb04d5) (w 0xf54203449d87b2 0x18762cb861c880f 0x2522168c1fd05a1 0x165c31149498b2e))) (q (q (w 0x24b61eb892c8c47 0x175a2d8c5930b61 0x7f44a745d78b2a 0x281e1d68a82929f) (w 0x29b2510c1f91441 0x165c52d4a6d87b2 0x2a0e2cb8b0c94b7 0x183255fc4b9157d)) (q (w 0xf34200460d8b1e 0x10b61e7842c8803 0x16aa0f9c1f304c1 0x162c2d642618b16) (w 0xafe0fa82be8b57 0x1222113c1f1044d 0xf44243448987a2 0x8ae0f8822a890f)))) (q (q (q (w 0x1612114c1f10451 0x4445a1458583ee 0x26fe4df89c48b5b 0x2aea4e2ca6b1159) (w 0xf5c5694a6b83fa 0x19de2c786769577 0xa569c4e31699 0x19ec00146798cf2)) (q (w 0x19ce33980028cf7 0x332001c6750005 0x1a7410140cd8d22 0x1a4634f82028ceb) (w 0x80a34ec6a10405 0x1b1c17342038d46 0xf7e37783de85cf 0x192234fc7750c91))) (q (q (w 0x1dec34c46498eee 0x3363bd80cc8d33 0x1a2a173c76905cd 0x1ba4347468b8eae) (w 0x1a5637486948d1f 0x1cb234dc6e90d35 0x1dc437a46a18ee2 0x1a9e3b886a68d47)) (q (w 0x1be2358c7710d61 0x1d8c39746c78ee6 0x1aae3b186aa8dd3 0x19ca377c7630e85) (w 0x1d8c34846738ec6 0x1bb63b186ec8d23 0xa37ac74d0e61 0x1d3434e40038e9a))))) (q (q (q (q (w 0xf7e3a683de8d3b 0x1a4a344c71d0d11 0x1c7437e46938e3a 0x1bf638e870c8df3) (w 0x1bc233cc71d0cf1 0x1b6c34346f18e3a 0x1abe36d86ae8d0f 0x19ea362c6db0d89)) (q (w 0x7e400b467b8db6 0x826104801683f3 0x5a0ffc1ff002d 0x7ec00b41ef83de) (w 0x7f60fe801683f7 0x5a103c207002d 0x202c00b46db8ff2 0x1c7640980168e1b))) (q (q (w 0x5a396c80f002d 0x205c00b472f8f8e 0x5e3c280168e63 0x85a004c009042d) (w 0x4c10b400f801e 0x85e3fd82168027 0x16162c483d30b09 0x2a0a2c4c88b100d)) (q (w 0x165c55f4743895e 0x7fe1ed81fe8e9b 0x1b6a0f7c7f703dd 0x222c10b46db8796) (w 0x1c36447870c842f 0x1cb238ec8970e39 0x1f4c397472d9126 0x1cc644d87308e5f)))) (q (q (q (w 0x258200bc791002d 0x7d433b4757871a 0x1d8e4f885988cef 0x20b441285dd07f1) (w 0x139426d86f08bbb 0x1cee39d891c8ed3 0x7f23b8c307129d 0xeca3b9c00f0012)) (q (w 0xcac1db477586ea 0x1dee01781248eef 0x1e1600380db1565 0x1f1e1da86810bbd) (w 0x180a3fbc4ad15dd 0xdaa3fcc5fd095e 0xe0433e47fb82b2 0x23b450083b48703))) (q (q (w 0x6a40328192900f 0x45c0ff480b82ae 0xe741e3480f823a 0x205e50785de9027) (w 0x65c06782f701e1 0x1cd2445c1a70326 0x7842bf49618cf6 0x18c2541c55d08ea)) (q (w 0x2afe1db890d921a 0x3c00980091409 0x2b2615a8ac895df 0x2c3616681170619) (w 0xc2a5a1c38d0cd5 0xffc22e4b4d848a 0xfd422c408b8116 0x20b42a283f296d3)))))) (q (q (q (q (q (w 0xd145774ba5904a 0xf1a5d4c82d067e 0x2eae1c581970162 0x130a5b4cb690995) (w 0x17242ec4bad81fa 0x1d163788744975f 0x1d941d98a530c5d 0x294e38c89a10dce)) (q (w 0x6aa5d8c4790af5 0x35c5024bb3812e 0x1c45dac4cf16ba 0x2d4a5dbc5270a56) (w 0x17ac3174b53974a 0x190c4194bb985fe 0x5bc323881e9777 0xfcc5a984ab0a56))) (q (q (w 0x20cc5d28825105a 0x7444b24b538e6e 0x29840898a04974b 0x2ef607a81aa94c3) (w 0xa5c2f04bbf810a 0x189e18986270792 0xf241e282810565 0x1d9431386309783)) (q (w 0x189e3b2862b0e9e 0xf125e1c0f5034d 0x2efc2624bc586e6 0x18643324bc788ba) (w 0xedc34085e09793 0x2f361fd85989797 0x1e125e7c3310565 0x1ddc3d4478581c2)))) (q (q (q (w 0x78c0ee882111da 0xbe430f4777835e 0x1dde0f0877697a3 0x64a5e9c333163d) (w 0x13525eac1a70272 0x2f443354bd78066 0x20b45774bd18cca 0x2f660dd89dc95df)) (q (w 0x133a010c0210801 0x158c1f94bdb821e 0xd0c57745618ac2 0xf1c1cf839b0792) (w 0x178451482971042 0x28a623485a30ae2 0x2f4456fc4b315bd 0x2f7e0e083b297bb))) (q (q (w 0x2bba5f0c3a1078d 0x134a5f1c343067a 0x1bf43994be5821e 0x116c010845897cf) (w 0x18c4170860c8043 0x185c2fe4be98c56 0x10ec21b845897d7 0x17c00e867a8877)) (q (w 0x12225f6c45d08b2 0x2fbe26084c50196 0x32c2448bed0e1d 0xf7a387c4c1098a) (w 0x11fc38583f90816 0x208c41584c117de 0xac457743df9066 0x26341e283c90736))))) (q (q (q (q (w 0x6ec0dc88210f0e 0x1c6c2a1470b835e 0x17c2164bef8dda 0x1ea25f8c45d08b2) (w 0x6d4385882117c6 0x10fc393470b8376 0x1c9e2d185d90bc2 0x15925dbc495176d)) (q (w 0x15ba5f9ca8b02c6 0x2fca5fac3b312e2 0xfe421983e707d2 0x9ec1354bf3892a) (w 0x133653084cc97ef 0x2ba2385c70b0f91 0x14cc5214a61822a 0x2fee0b98aae97f3))) (q (q (w 0x69a5fec647103e 0x10cc2964bff82de 0x2472601c1731803 0x268448584c10bce) (w 0x2dba602c71f0e46 0x1cec38a85e5124e 0x15b45fc847f0982 0xfec4188469180a)) (q (w 0x28444138835105e 0x2fe64198647103e 0x2fc4602cbed0dfd 0x30263f3814a980f) (w 0xdb2605c5e70985 0x2d2c2b74c0d871a 0x2c0c3028700981f 0x20bc293842b1062)))) (q (q (q (w 0x2c0e2d186268e03 0x207c3228701106d 0x2fe4521882f07f6 0x1c0641a88271422) (w 0x1c3c26084a51239 0x1c8c4f689a11216 0xfec234856d0e3e 0x2f62609c8311823)) (q (w 0x14cc6094bd986ea 0x20d43f288230e02 0x20bc5fc85e31422 0xbe43114701904e) (w 0x1ccc37c8bf09827 0x11a460885850876 0x1f94411883116de 0x1c5449387050bc6))) (q (q (w 0x20bc1fd847f0982 0x28443808bf9106a 0x3d426a4701904e 0xe5c38585729423) (w 0x18143ac866912de 0x17242e98b590bb2 0x20bc2d1846917a2 0x290c24588351062)) (q (w 0x190c41b8647103e 0xb4a385c7011066 0x2fe61b68b5985d6 0x100c2694c1186e2) (w 0x20942e883f3182b 0x135c3218837105a 0x191c40f8c03140a 0x28140898bd11066))))))) (q (q (q (q (q (q (w 0x1ea452184970916 0x207c601870b09e2 0x20cc3218647106e 0x2812385c701106a) (w 0x105c26a80d7023e 0x14ac293807107f2 0x1c043858495176e 0x23ac1ee8be88e17)) (q (w 0xb8433e874b0ec2 0x24743188273047a 0x1c8c507890b0bc2 0x168c2b68b610e4a) (w 0x133c08787a885c3 0x11a417084d709e2 0x20cc24a882f1062 0x1f9441586470c8a))) (q (q (w 0x2904113474b8a66 0x19d45c686a7071a 0x9cc2e4823d07fe 0x17643188b6f0b36) (w 0x168c2f286070bc2 0x1f94415882f123a 0x20c42348643106e 0x1c8c47c8a0f1216)) (q (w 0x8f62b6871f0e4a 0x1332139c83108d2 0x6bc51444cd905a 0x27b4392874f0ae2) (w 0x14c421588ef0e0a 0xfd42018a0502e2 0x13c43d4882f099a 0x20dc5fe827309ae)))) (q (q (q (w 0x9ce41884690c86 0x11a441985330479 0x6bc4b4423d9062 0x9a449e8a04899b) (w 0x168c2ec85c90b8e 0x20b4412882f0b0e 0x13342b88725141e 0x171a303c533097a)) (q (w 0x161c13485a3175e 0x181c2018a05105e 0x13342b88725141e 0x148411e84f10f52) (w 0x11a413984970a3e 0x20dc4da85511062 0x20b441288330c86 0x1d2c40f8533097a))) (q (q (w 0x8f641a87010e16 0x9ce201894106e1 0xb2c40e832105fd 0xc8448c44cd856a) (w 0xfd45b984d48c0f 0x594545842b13f2 0xfa45c485650b06 0x20b41fc8bf307ce)) (q (w 0x1a9e24a8567106a 0x17fc302891d105d 0x1c8c369890b099a 0x3d42b687a90e56) (w 0x132c26a84d70a02 0xb82266c4690a66 0x20bc23487e51056 0x10cc54542e19062))))) (q (q (q (q (w 0x424502817312d3 0x26d4266840305c2 0x125441886a70c96 0x1d2c40f823d0bc6) (w 0x20b4412870b0a66 0xdb2084c701106a 0x127211ec26902c2 0x2ddc170c52d01be)) (q (w 0x13361f68547085e 0x1302353c0dd0619 0x201c410470188fe 0x1f2450087108e17) (w 0x20840db870a8e23 0x1c4a385c7870f92 0x1ddc410870b0e22 0x14842dd86008e27))) (q (q (w 0x1dbc37387108e97 0x135c28686310f52 0x1c2c34088f68e23 0x1c42340c46108ee) (w 0x1a042c0850d0e52 0x2b742a5882f0b46 0x20844188737106a 0x2e244d087008d03)) (q (w 0x2d2431885830eca 0x20c441785a3105a 0x1a044194711906a 0x42441488370c86) (w 0x5344fa814e8d03 0x9941b64729878a 0x2f8c39447778712 0x27b44d08bc6900f)))) (q (q (q (w 0x201c3d484e70c4e 0x1184210816f0eee 0x20a456e88350b02 0x2d3457746278212) (w 0x2b6c40e83870596 0xc4c19083c50792 0x14343d488350e22 0xfec2d1862709ae)) (q (w 0x209c41a8681105e 0x1cdc1f48645103e 0x20a441b86431066 0x1762313c8310212) (w 0x2472340c4650b96 0x1a043b483df0c12 0x168c5b785850e66 0x242c507882f07f6))) (q (q (w 0x1b8437189a111f2 0x208c41587130dba 0x20dc3218827106a 0x189c41881091052) (w 0x424414862703ae 0x189e5dd88368c13 0x13e420a8b2f0995 0x1cdc27c85810e6e)) (q (w 0x42441486090c4e 0x5cc5da4711906e 0x160c1fa8b6e8ed3 0x20b424a8b890996) (w 0x1b7447c83e9106a 0x13e438888310e26 0x182441a86270e6e 0x1c42304c1091052)))))) (q (q (q (q (q (w 0x424414860903ae 0x11341f68bd08c13 0x152456e857f16a6 0x189e08488290c12) (w 0x1824388c5d117a1 0x4244148b5307da 0xcac0e887a88e27 0x177c3ad86e7076e)) (q (w 0x20a441a882111da 0x1e1c23681af0212 0x18245e885c903aa 0x424414871307d2) (w 0x20a441881d70c4e 0x18242a486270212 0x2b72313c1091052 0x20a431387370a92))) (q (q (w 0xc2a389c6090212 0x3ec11348078596 0x167435782ab01fa 0x23e439a83b7098a) (w 0x1d942c286e71342 0xcac3188b490ede 0x20c441785a30366 0x1f243d4882109ce)) (q (w 0xfec0e581d103ae 0x1c4c2f18835105e 0xaae08488290c4e 0x189c1558bb7104d) (w 0x18bc52885de8557 0x1b84371890b141e 0x23b4236832b076e 0x7540eb87871042)))) (q (q (q (w 0x1c4c41884d7035e 0x14343d488350c12 0x20a431387370556 0x20a430485490212) (w 0x153c1f941098212 0x47c26942ab8aa6 0x2894502854f8806 0x1bdc4e146098866)) (q (w 0x10dc357cbf10c4f 0x11a45d084df07f6 0x125c3044713894e 0x20b4295852d15da) (w 0x27d623488308c13 0xf0a3a2c74504c1 0x138c3d449f9866a 0x281408c8105104e))) (q (q (w 0x69c0d4802f012a 0xc3c17482d49453 0x13fc60a4a418622 0xb4c597c3f30242) (w 0x38430c8a05093a 0xdb41b8866505d6 0x20b441285c30b6a 0x2bb4601852b0a5a)) (q (w 0x2c5a5a4c10902de 0x2812380c3fb0e02 0x2ff45ae84cf0232 0x134c042877c96df) (w 0x198c1b6477d835a 0x281413485c716e7 0x147c24b877d023e 0x5bc321883716de))))) (q (q (q (q (w 0x1272502c647103e 0x14c43d481ad020a 0x117421584e3010a 0x209c1fd8ba10e02) (w 0x2812380c9a113da 0x5bc418870109fe 0x191c40f8587105e 0x20b44da89f50a9a)) (q (w 0x20cc3218837104a 0x28a43c3454d93da 0x15c42b681af0372 0x27d43e4854d0e3e) (w 0x5bc5a485330aaa 0x190c3238837103e 0x153641488330212 0x1c0627f84f507e5))) (q (q (w 0x15b2502c06f04d5 0xfca5a4c53509b2 0xf225b7c5110a12 0x1bfc2164b8d868e) (w 0x12cc22588f49777 0x10ac28f8b688897 0xb86170852691eb 0x18fa5b4c2f115dd)) (q (w 0x8fc3a24bc7868e 0x1d162ec85df081e 0x18ea5f1c15f0a55 0x1ab25f4c61b065e) (w 0xe5433546ad8cf2 0xe443344bfd8ba6 0x2b4c40e4c178c36 0xd2419c88210f52)))) (q (q (q (w 0xd942e34ad39752 0x10bc57685d10cd6 0xdb406e82d286cb 0x17644184c1986d2) (w 0x2b4c5774c1b8b42 0x30762c3836495a7 0x307e1f4841f1541 0x11641f4842b05c1)) (q (w 0x209c26683fb16a6 0x308e33d86fe9843 0x1ab2304c19b0c11 0x9411482bd0112) (w 0xbfc610845908b6 0x1b744c989ed0602 0x20743d483b701fa 0xce41a4882111da))) (q (q (w 0x1f9441183131752 0x1184418857d035e 0x305c5fe8aef046a 0x1e1c4138647103e) (w 0x10ac084857b08ee 0x13345a983e905c2 0x20cc32188370a92 0x2d4c20f863f0a9a)) (q (w 0x20dc2a4857b099a 0x153408488330c86 0x2d4c304894a804b 0x15f42bd8025183a) (w 0x191c41b881f0a92 0x962a688330c86 0x2a74044c4fb0999 0x20b4412854d004a))))))))) (q (q (q (q (q (q (q (q (w 0xb2418840258212 0xaf617c86208453 0x15362e983a50cd5 0x18262d8820d0c41) (w 0x2bba356cb231041 0x132a591c3a3074a 0x12541fc8b538832 0x209404e8b789843)) (q (w 0x25c42b9409d905a 0x309e1448668984b 0x2082614cae70ae1 0x2bbc3e4839f0376) (w 0x2dc2591c2f11646 0x111c3804c2b8aa2 0xb2c1b54447892a 0x12545a989b4985b))) (q (q (w 0x20b64168825176e 0x42424a84ff07f1 0x5bc58b4b53804a 0x11c43134b1789ae) (w 0x2d2421b865317e2 0x283c3918ba10ada 0x130438a899f0e0a 0x191440f8b1708fe)) (q (w 0x20a4411882b08d2 0x209c41783fb09ae 0xb1c2ff462796a6 0x189c4184b178c26) (w 0x2d4e5a4870e8c4f 0x272313c627106d 0x94313810909fe 0x1bfc1ee8bf0985f)))) (q (q (q (w 0x27b44d08bed0e1e 0x15b45c2871f01ee 0x174c1788ad281ef 0x3dc2998b710cd2) (w 0x1ea431d882f07f6 0x274288842313ea 0x1f944118c2f104e 0x183c26b88290bc6)) (q (w 0x27601286270212 0x3de38084471855 0x20ba223c16f06d9 0x137c376462787f6) (w 0x189c5f883df0df6 0x27d62f188231056 0x189c4fa856907bd 0x120c60245698bc6))) (q (q (w 0x26841ef8bf10982 0x2d8438f85cb13da 0x1f94411856d170a 0x70c04949f588d2) (w 0x16742b88689003e 0x161447c896f0e66 0x1a045a7874f0eb2 0x117402f86af0b96)) (q (w 0x11a4411882b1742 0xfec4fa84d909be 0x1a2637585848127 0x2a3c3a785990d02) (w 0x196a375c70313da 0x15c430281af178a 0xd1c4b787790c7a 0x1a0441087590ea2))))) (q (q (q (q (w 0x1bac35780930b96 0x137c26c84e30f52 0x11a441783fb13ea 0x20dc2f188231056) (w 0x24e61088270b42 0x26844b7871316a5 0x17643a7875913da 0x24c417865307f6)) (q (w 0x3084413883108d2 0x1f94411882b0b42 0x9ca049c8370bc6 0x250454586030b8a) (w 0x2d741fc84cb176a 0x20945db849517e6 0x120c611842c84e7 0x130402f801d07ba))) (q (q (w 0x2684477845d0e1e 0x15b45c2871f13da 0x1f405a43f988d2 0x280402681d90b8b) (w 0xd2441088ed15de 0x196c31f8297068e 0x177c31c86050c26 0x1c943908a0f0ef2)) (q (w 0x5940d44681906e 0x1bae0d781bb0f92 0x1bac2ee86810ae1 0x1abc04284350b96) (w 0x137c234882b08ba 0x1ea45e3882109b2 0x178c31383f909c6 0x9cc41388230fca)))) (q (q (q (w 0x24c41b8645103e 0x424012809d1052 0x1e1c0b28a288bbb 0x6bc0dd81c30f92) (w 0x177438287250ae2 0x138c3d48bc71042 0x1f94411846907f2 0x9cc41386270bc6)) (q (w 0x24c41b8645103e 0x940848829013a 0x11c441742739062 0x20ac3828a0f0d5e) (w 0x2072238c4691046 0x19f41898315100e 0x167c15483b30432 0x1d142c288210b4e))) (q (q (w 0x1ccc5e385d90bbe 0x1bc43d48a8f0e9e 0x15ac38189ed0de6 0xf7c2b484df09c6) (w 0x11a423886e30e2a 0x18943f288231056 0x195c322881f0bc6 0x189c29c85350ca6)) (q (w 0x9cc2998bb7104e 0x20a404e8093106e 0x24e41880250212 0xbc41d98b9715dd) (w 0x1b9c33383731646 0x15b45b0872b0b92 0x25cc1d942738626 0xaa618983731646)))))) (q (q (q (q (q (w 0x1f242ec81bb1851 0x19a433385550b92 0x1ea41a388210552 0x20b4413827309c6) (w 0x18f412a882908d2 0x27430786390b42 0x20c40848093004a 0x19a41448b6884e7)) (q (w 0x18f4139853316e2 0x274049860f04aa 0x2bba049c109004a 0x171c2fe826505d2) (w 0x11642cc842b0b06 0x1dda04ec9ed11f2 0xaa65d4827382de 0x27418aca0f175d))) (q (q (w 0x208458586dd0dc6 0x142c31e83130552 0x42404980250e6e 0x160c2e3409d835e) (w 0x23e422c85990856 0xe241e143df93da 0x15a61658b6488e3 0x1c2c58581e715c1)) (q (w 0x178414b84711042 0x6bc41b86dd0e9e 0x1b9c385456b8f92 0x306c23880b90eb6) (w 0x1724142828b010a 0x15ac4f683df08ba 0x18cc57782650ad2 0x168441b809d0c26)))) (q (q (q (w 0xfec2c085af084e 0x1f244178c21104e 0x142c20f857b0a96 0x24c08480250e6e) (w 0xa2e0ea8786813b 0x207c2c0809d08da 0x1cdc285841f0c8a 0x20dc0848093004a)) (q (w 0x23d43b48a8a813b 0x208458586dd13da 0x1f242c082a9035e 0x2edc473854b082a) (w 0xc4c39b850b092a 0x3a415c82e687bf 0x7c34882270cf6 0x16142cc859f0b4e))) (q (q (w 0x1bec37f86e90d56 0x172c2e68bf10d5e 0x1b7c37087790cb6 0xaa44108a011616) (w 0x15ec0d7854b0f92 0x1f94411882b0b02 0x18e4302840b0bc6 0x17c47c882f0626)) (q (w 0x189c4f6845908ba 0x191440f83df104e 0x24c39b850b0c7e 0x9404e88370212) (w 0x5bc53e81a8803f 0x11742158085003e 0x209c31389ed08b2 0x18fc322881f07be))))) (q (q (q (q (w 0x42404987370a16 0x7e012809d106e 0x152c3e482a916e9 0xc4c2c0857b035e) (w 0x89e154870a81d3 0xaa60d781e30d59 0x11dc113854b0afa 0xc4c00f86dd01d2)) (q (w 0x1cdc285809d0c7e 0x191440f8109004a 0x160200fc093106e 0x7c230846d0516) (w 0x24c01287370a16 0xaa200fc8310212 0x2762bd857d08ee 0x78c37188ed102d))) (q (q (w 0x15ec2be809d08ee 0x15044f686ae813b 0x89c3e486dd0a7e 0x1914329881f013a) (w 0x102c411882b0c4e 0x11845db8827106e 0x107c31f831308ee 0x7c29988310af6)) (q (w 0x9404987370a16 0x1a8433a401f8212 0x15242bd409d8b0a 0x142c3078639083e) (w 0x24c08480250e6e 0x9442d8401f803e 0xfa430c8aaa804b 0x3a62e986668127)))) (q (q (q (w 0xfca084c4e31759 0x177a113c9b51792 0xaac296428b95ce 0xae638883f28553) (w 0x15ba173c9a10981 0x17ac17f43df8ece 0x15060ef83c48a7f 0x2a522b5c3350789)) (q (w 0xabc4df45dd888a 0x17ae1c683c5078e 0x133a313c1731675 0x17ea32dc4990236) (w 0x5c429846818c22 0x126426746918936 0x1ab617582d08d57 0x188c4a482f90789))) (q (q (w 0x1bfe0e483c68dd7 0x15ca385c2cf06e1 0x15ca388c5d915ce 0x2ac029471389c2) (w 0x1d16249852a8e43 0x15ca3a8c49b17c5 0xb8c31647679716 0x1de657385e08ed3)) (q (w 0x2f923c3c47315ca 0x5540d247c989ee 0x205e2d185e08fcb 0xb8240fc117034d) (w 0x209654e84fb0a8e 0x18f215cc98b0571 0x12e41f9482b8c36 0x15fc285898a905b))))))) (q (q (q (q (q (q (w 0x185c334482f8b02 0x23d614b83c29063 0x26fe31d84b50c41 0xa2e239828b15c9) (w 0x6aa4fac7790ae5 0x283c5944a01821a 0x29f623485e09453 0x2f02224c4490101)) (q (w 0x5340d5824f0156 0x2b4e4b78b2c8157 0x2b8601a80db03f1 0x2bbe33a86b103e5) (w 0x1e22591c26906d9 0x5544d44b53838e 0x19140b7883896d3 0x2e2e195884e96eb))) (q (q (w 0x2da25cbc9ed08b9 0x9a41b84b6982ae 0x2eb632288389753 0x2ed6278832b17e9) (w 0x2ede2ae855907e5 0x80e14c829f0405 0xdc25e2c16f0a61 0x26a25e4c36d05d6)) (q (w 0x2f8e4238013001e 0x2f8a5f2c16506d9 0x12ac2fd4be38012 0xe5c1b64bed896a) (w 0x5a408281ac97e7 0x2a462598a90980b 0x306e29680df0a4d 0x564610c1cb0351)))) (q (q (q (w 0x30a616383689847 0x146a4f7c9ef08b5 0x2f8a28bc51707d2 0xd0c1e4451b908e) (w 0xf12615c2b117c7 0x30c61cc8c2f867a 0xf12409c2af1025 0xe6428d4c338732)) (q (w 0x168c55f4c35873a 0x248c2ce4abf854a 0x30de2d189238c62 0x1c8c326890b1239) (w 0x2d862d1856d16c2 0x20261cc1d30791 0x30ee0c98195050e 0x30f619e83430a35))) (q (q (w 0x1d7c15f86450c19 0x17623afc2dd0d86 0x1c1c23284590872 0x176647c874f0e7a) (w 0x190c42d82cb1171 0x26d42954c3f8c8a 0x2a843048aaa9883 0x2a8617782d28c13)) (q (w 0x2b862658ae109a5 0x310e06c802f03f9 0x14aa35fc6bf0525 0xeaa622c3f30966) (w 0x26641db4c4785d6 0x312608f88029333 0xb42625c0d903f9 0x313630185fb05de))))) (q (q (q (q (w 0x101a627c11913d5 0x13542678c51882e 0x180a62ac49718a7 0xbbc3014c57892a) (w 0x180a62cc4950bf6 0x316624a8c5905a2 0x7b2622cb051889 0xc6c4cc4c5b8286)) (q (w 0x19c60b686709333 0xdb41b8838705a5 0x317e22885d698bb 0x3186159824d0789) (w 0x1e9a631c119034d 0xc32632c7b50232 0x8c4106824705aa 0xa9c3c54c679482))) (q (q (w 0xc0c12d8aa698d3 0x282c4664aa7851e 0x2a1e1528a8698d7 0x134a636c6b5051d) (w 0xbf2637c4230832 0x2e42638c6dd1326 0x198415e4b918b7e 0x133c0198c50857b)) (q (w 0x11442e3466189aa 0x175a628c42f0a5a 0xc45204c738512 0xa9451e4c7598ce) (w 0x31e623080a098ef 0x31ee0b480db0359 0x31f60ad85550a59 0x31fe08e811712d9)))) (q (q (q (w 0x2e5424e84ad0a59 0x1400681249903 0x321663f81ac9907 0xc3c185811d1895) (w 0x3226256849c990f 0xa3a645c2211169 0x2140d64c8d8432 0x1d403b8a32991f)) (q (w 0x171c1b082d080ef 0x1994333844505d6 0xd842e344458ba2 0x28ce33286670a3e) (w 0x14b2532c66314c9 0x16dc532866906c6 0x18ec4a78a330b6a 0x11141ec83f30846))) (q (q (w 0x183c2fe85fb01c2 0x28cc168436397da 0x3841b182150b2a 0xd8e30785fd0bf6) (w 0x1dcc2e983950ccd 0x18e44a782e90b26 0x3841b1863d04aa 0x183c2fe85fb07b2)) (q (w 0x1116152893686c7 0x31da49bcb010a59 0x22f43eb88710706 0x29961fd845c9467) (w 0x22a2580c46d0bc1 0x2a3c2ce83fb1516 0x21449b4c778d72 0x31dc1478295140e)))))) (q (q (q (q (q (w 0x212c43b88d30442 0x14b42a38514926f 0x108c1f9811f0216 0x28ca63bc59307b2) (w 0x29f429685470aa6 0x23b414889170e9e 0xf641f985a1126e 0x16c412882570b26)) (q (w 0x6b404b80850846 0x2fb463b81a7035e 0xf0c217801f0bf6 0x96c1b38b5106c2) (w 0x2fb41f9863706c6 0xb44128859307b2 0x38421185b1041a 0x1c4212bc5fd0bf6))) (q (q (w 0x322c421463788d2 0x24de23687948e23 0x11a44f7c9ef0ae5 0x108c62883f29467) (w 0x164c2fd83d917da 0x8340b782d096a3 0x95c5a885fd01c2 0x95e21185fb0b62)) (q (w 0x2d4621785470a59 0xfec07e89a70605 0x23043dd88a50442 0x5bc5a849a7908e) (w 0x143c39b89a7153a 0x135c1ec82b50a16 0x38412b863b129e 0x1cde2fd84950bfa)))) (q (q (q (w 0x1dcc2ea82650b8d 0xfbc21785150692 0xfe24d3c2e907ce 0xd9c29683fb0a66) (w 0x222440285950b8e 0x201429281a6900b 0x231446088a51166 0x14541f98143027a)) (q (w 0x3844a789a709ae 0x2345a9413d87b2 0x82c00f82ff0756 0x3d40d483bb0696) (w 0x1c1422f80850076 0x130438c87150da6 0x201618984d707f6 0x116c2b9808516b5))) (q (q (w 0x1b3c368870512de 0x2284110846905fa 0x201442088271152 0x422402c31309ae) (w 0x21243de80fd166a 0x2014444c8a7116a 0x7f42e18a2106da 0xad421585250866)) (q (w 0x253c189847f07b2 0x7a402c2e901c2 0x14e435749a794e6 0x214423483f91692) (w 0x20f4422884b1086 0x1c1438f89a70fd2 0x1c6438a89a10da6 0x211626b83fb0982))))) (q (q (q (q (w 0x14cc539c16f0a59 0x1b444b7856d166b 0x22a445089a708d2 0x201444488451082) (w 0x102c20b8511084a 0x178c24a8737027a 0x135c23f82b506c6 0x18ec4a7831317da)) (q (w 0x17f42fd80e104ae 0x95e0ac81a6827b 0xba43bb83450ee5 0x216c32288bc8e6f) (w 0x211629e856e900b 0x21dc43888ed14f9 0x29f624a85fa9113 0x117a5a4c46908b5))) (q (q (w 0x2d245a9c8d307f6 0x1d3c1d9888896b7 0x222638489ed0dce 0x22245ad8b491151) (w 0xfec444845e96b7 0x6bc5ad88b51142 0xec0a38085012e 0xdcc1c987e70216)) (q (w 0xdb42bd81fd0696 0x149428f84330e6e 0x9942d083130856 0xf642c982e90ee6) (w 0x1cde51080e1129e 0x1cdc2e38289088d 0x1064213841f14fa 0x1dcc1328aab07d2)))) (q (q (q (w 0x18e44a782e90b26 0xf6409e863d04aa 0x4f62fe85fb01c2 0x1c0a39bcc7306d9) (w 0xfec5d0867f8cfe 0x13042f685989113 0x17b61fd89a111f2 0x232400780090e39)) (q (w 0x3c00487ee9443 0x5bc1b84b5b90be 0x322e0b486a498ef 0xdb25adc01316b5) (w 0x12e430f4c9182d6 0x4c3f94c938cce 0x32564398009001e 0x325e2fe87f91291))) (q (q (w 0x326608281670359 0x1fca1efc3df0c5d 0x14c264dc16702d6 0xfec4374c9d81c2) (w 0xbc41b44c9f90ea 0x174c6498bfc9943 0x7345d94c93872a 0x329647c859a9947)) (q (w 0x187a653c3951831 0x309c3324a7594ea 0x32a606e8310984f 0xb9a655c0990359) (w 0xba465042e787f6 0x187653a861c9943 0x216c0b581671005 0x32b60e881aa94eb)))))))) (q (q (q (q (q (q (q (w 0x32be0f684fb06a1 0x1f32658c4690ae5 0x11b448c4cb3836a 0x116a65bc1bf196b) (w 0x5546314cb993da 0x15fc22781989977 0x59c6314cbd8aba 0x32fe09089e298c7)) (q (w 0x330619f83450011 0x48404a809713c5 0x331601981ac9987 0x32aa663c2d306d5) (w 0x47c6624cc99896 0x331e5158cc6998b 0x5ac0d4806b06d9 0x6a4621836a9997))) (q (q (w 0x333630786669887 0x20a667c3fb1091 0x334605a80bd089e 0x1ac62885d70b8d) (w 0x332c6214cd380da 0x33560368a8a9887 0x1140a68a370289 0xe1c1e240458216)) (q (w 0x335e1278144946f 0x6440ca84530101 0x114e2718b848103 0x180266cc3450791) (w 0x6fc1454cdb8a42 0x31c41d84cdd89e2 0x11d423b83f299bf 0x18f42118b7a99c3)))) (q (q (q (w 0xfa45be4ce38c76 0x2df66718621096a 0x58e21981630a59 0x6e208801b0081) (w 0x104623d83e708f9 0xa9423dc5a30bb5 0x17d62fa858688fb 0x26be26089af08b1)) (q (w 0xf0a672c39717c9 0x29c42ef4ce7871a 0xe443334ce9876a 0xd146734ceb8c36) (w 0x884151897699db 0x26d4334497787f6 0x33c60b2852a99df 0x19aa679c9750525))) (q (q (w 0xcd41854cf58a66 0x219c27387ac99ef 0x213c27387aa99f3 0x1e9c273873099f7) (w 0x33fe19a863e99fb 0x340627084e70f6d 0x34043e184e31175 0x228427887b49a07)) (q (w 0x341e19883c89a0b 0x32a608b8ca9103d 0x2b342be841f1059 0x38416a482d8b02) (w 0xbbe17785f7159b 0x11e2684c3fb0b39 0x22b2685c3e907da 0x25b2686cd031a0a))))) (q (q (q (q (w 0x10c42944d0f93c6 0x10645ab4d118a8e 0x138c45c4d138996 0x36416a4d158f82) (w 0x14a68bc30f0616 0x59c6874d198842 0x4844a1816b1a37 0x347e4f8859e9a3b)) (q (w 0xfc42c985150c71 0x14aa690c3eb0b2e 0x11a44254d238a66 0xabc158851a9a4b) (w 0x34a62a589589a4f 0xaca695ca970b01 0x6ec4c04d2d99c2 0x13e4548498186ea))) (q (q (w 0x41408589a89a5f 0xaf625c82bc9a63 0x2dea033c0670891 0x48463f44498b26) (w 0x30f61998c3c96f7 0x30aa618c1db1861 0x340468241e583ca 0x17761eb85dc9857)) (q (w 0x34c200dc2390035 0x4c3b94239821a 0x1d7e2f4875e8ee7 0x321263fc10b1945) (w 0x8446494c859286 0x24f6005893c9927 0x24a5c4ca091711 0x164c416409387e2)))) (q (q (q (w 0x328e5058ce2905b 0x334a022c20d0089 0x50c6574cd380d2 0x209628288248287) (w 0x1dca622ca771889 0x15441b24773842e 0x116003804486cb 0x2ed25d5c1df1755)) (q (w 0x154460e4bb58382 0x11ac046845c983b 0x217c5ad4caf87f6 0x1fe431185fc96b7) (w 0x2f5e0178bd699c7 0xe6407681550101 0x2145234081801a 0x340650a83c281db))) (q (q (w 0x3416196839b0785 0x22ba698c32d0785 0x1c1184d338c8a 0xfec46c4d3585aa) (w 0x34e6017830e9a6f 0x1f3a69dc155103d 0xc543b54d3d836a 0x23642d188e4862b)) (q (w 0x45c353881e9a7f 0x35060ab81a88d4f 0xfa41f684ad1761 0x350e08681a69763) (w 0x7245a04d4582b6 0x351e1228d169683 0x18ea6a4c1c91865 0x168c4704d4b85f2)))))) (q (q (q (q (q (w 0x4c3984d4d91aa 0x353e4668009001e 0x2c4b68b7b13c9 0x354e25784ce9aa3) (w 0xc326aac0d706d5 0xb2c64b4d57822a 0x356e2a4866a9ab3 0x15a62b48245100d)) (q (w 0x24007801303fd 0xb043b94d5d8b22 0x358600981f89abf 0x1b626b1c46d0f39) (w 0x33ec420469d8d3a 0x182625c86088db3 0xdaa67dc5a30c59 0x177a64ec171193a))) (q (q (w 0x39c03b4d6591ea 0x3960bd817901ca 0xe0a980030d2d 0x14b2073c49516b9) (w 0x1d40bd415382ca 0x1c5c263406180c2 0xdb41c98d5e80eb 0x161c2e3469786e2)) (q (w 0x35a616583689acf 0xc326b5c279078d 0x35b61658807006a 0xd41168d5f0619) (w 0x35be30e8666806b 0x13544f284171529 0x35a46494a95899e 0x32c2649c38904ca)))) (q (q (q (w 0xc469c4d7192de 0x107c20e863e9a73 0xb2c16086209ae7 0x35d608d830c8c43) (w 0x166a691c47f1a45 0x26fc67f4d778b46 0x35e6091830e937f 0x1c3a6bdc3fb0b3d)) (q (w 0x93c394470f87f6 0x35f60f483c90afa 0xc8427380fd1251 0xcbc19c8d5c9253) (w 0x36061c8836a9aff 0x360e03780731515 0x319625e811f18c9 0x361608b811d0f4d))) (q (q (w 0x1e9a6c3c98f0761 0x243dd800f0026 0x240fd4d898f76 0x35746714d8b8026) (w 0xa4a6c6c3350662 0x191c5ad48ff91fe 0x3646307863a9b1f 0x364e38e86470fdd)) (q (w 0x199a6cac38d06d1 0x191c46a4d97871a 0x191c4264d9990c2 0x8845254d9b9072) (w 0x4c00488029497 0x6e400b4d9d801e 0x6d43bf4d9f8e5e 0x3c00b4da18372))))) (q (q (q (q (w 0x36764598d9c9b47 0x1c324ecc9d90521 0x230400780130012 0x369e1cd83c49b4b) (w 0x116a510c0131441 0x14aa6d4c29112ea 0x36ae24a8b05152a 0x36b620c842311cd)) (q (w 0x36be20a841d11cd 0x166a6d8c1d3078d 0x36ce31685e58bca 0x25142cd86051591) (w 0x242c4bc8a8f0c5a 0x36d61328d689593 0xed26dbc02f034d 0xaec1814db9854a))) (q (q (w 0x22e2063c0c71b77 0x1d826dec8bd0c86 0x155433446c58d8a 0x18fa3b0c8af0faa) (w 0x20b6287863d105a 0x2b621080ad00a5 0x164e2cb85930c71 0x36fe54288ed10ed)) (q (w 0x1f542ae88811641 0x2e226e0c4fd114a 0x370e1ed83d907ca 0xd962e383651409) (w 0x281618d8a5d150d 0xf1a6e2c4b50a31 0x7444b14dc7855e 0x2a7e1088a9e92c7)))) (q (q (q (w 0x2726e4c1d70351 0xcac5ef460b8c16 0xdf61be83809b97 0xe060d4815712d9) (w 0x564621cc43034d 0x7ce02e81f29b9b 0x14d629c85350de5 0x7ce14781f30525)) (q (w 0x19f2276c4ed1679 0x25b218cc31f0632 0x28a4371415d82ba 0x5640e58c429453) (w 0x18b432c85da967b 0x1a960aa86a48cb3 0x283c2ef86530ae1 0x373e372896f0dc6))) (q (q (w 0x2b1a2e7c43f0b9d 0x7246214dd182ae 0x17fa6e9c38b02b2 0x15646704dd58936) (w 0x2c846ebc5810afa 0xab45804dd99506 0x377608287e49bb7 0x377e1cc839d0d81)) (q (w 0x3786309833f0c79 0x33d26f1c33f1a91 0x25bc2ef85710b92 0x33d637186e5141e) (w 0x229a6f2cb210af9 0x17446f24de78b46 0x5140158a3a9bcb 0xae17882f70292))))))) (q (q (q (q (q (q (w 0x5ea51dc5d1173d 0x2b4c372405980b2 0x22044528de482f7 0x18b452885da9bcb) (w 0x11345904de98b46 0x37b632388aa9bd7 0xc6c52f4def90b2 0x37ce25b81989be3)) (q (w 0x15f42bf850719c1 0x37de30786689beb 0x19a25b1c33d16c5 0x73c5f14df985ea) (w 0x37ee234891897c7 0x15ec3328461175d 0x1b025d7c4d70c0a 0x108c4da4dfd873e))) (q (q (w 0x33326ffc9cb1b22 0x1b0432388ab0ba6 0x380e2c2859a9c03 0x97c10f821b1579) (w 0x42c3da421f84ba 0x5b4180896d0642 0x6ac0d480f501ae 0x381e04282929c0b)) (q (w 0x2a72704ca9d0b01 0x15762bf85810aba 0x2162703c2971c0d 0xa944544d339a66) (w 0x1b7448b828f1c17 0x382c1d84e0d8442 0x264c1ac89449c1f 0x26cc70786dd1c1a)))) (q (q (q (w 0x2104110886f115a 0x16841898d909367 0x2a3c36e859b1c1e 0x382c14786b9122e) (w 0x160c420822106b2 0x26cc32388ab06c6 0x21644138d3310de 0x2dbc2e88b789c1b)) (q (w 0xc6c4e587b50a22 0x38347058cdf0626 0x8844d986471156 0x210442c8881114a) (w 0x229c4378d33104e 0x11f455489449367 0x172445488a70442 0x22b41aa85550cd6))) (q (q (w 0xdcc69988271082 0x21644d983750faa 0x183c455447d90de 0xdd423e86470ec2) (w 0x216443789b306e6 0x1b0223ecd330c96 0x1d861cd839f17c6 0x291a4d9c5a31151)) (q (w 0x37f2523c08502a2 0x176c4544aa98736 0x37f614e88a899bf 0x21c3c981d31c09) (w 0xa844544087810a 0x746fe8087157a 0x228c43f8295051e 0x21e11088ad0ffa))))) (q (q (q (q (w 0x16742c2802312c1 0x1d7430649618b36 0x18c42c284e90dea 0x2a3c37ac59b0c5a) (w 0x21c180475d9216 0x1d9437a40878442 0x21c3678993124e 0x22b4325875d0d72)) (q (w 0x3812043c2b70442 0x22b414a8085138a 0x2aa4022896c8ebb 0x27145a083c51916) (w 0x1ccc1ff867900ae 0x2a3c2cd859d0b0a 0x1ff443f875d0d72 0x1ed418982bb0442))) (q (q (w 0x26cc1ac80870642 0x34cc450847d0c8e 0x21044568859104e 0x166c6fe809c8ebb) (w 0x1b3c35d8927051e 0xd64043831f0eba 0x22843fe88a3056e 0x26cc41388410442)) (q (w 0x11f445688590c8e 0x36c43c940879a66 0xa5c3b0808d013b 0x17f218fc295051e) (w 0x21fc4b080c105a2 0x166c2c188ab0ffa 0x1d7641388410442 0x1d741ff80cd0cf1)))) (q (q (q (w 0x121c18f825f06ba 0xb5c17287330dfa 0x16143028d0d09d2 0x167431686310dea) (w 0x1aec49387650b36 0xbf436786cb1326 0x228432587fd10fe 0x26cc41388410442)) (q (w 0x11f445688590c8e 0xd7a066c0871a66 0x1b4c3428303148e 0x1cd42c2859b0e7e) (w 0xa541478dfd0632 0xb9611087fd1146 0x161439986930205 0x166c2ce80c70046))) (q (q (w 0x25e4547835f0606 0xb9435b86b90daa 0xf22011c3210442 0x1b4c4e28e051c0e) (w 0x16142cd873f135a 0x8c12e83190e6a 0x26cc04380cd0626 0x21043fe88a30442)) (q (w 0x191c456847d104e 0x3802011c8a710b2 0x21e19f83451552 0x23e42e4874f1671) (w 0x1684211859b16f2 0x88404389cb1b22 0x22ac1b18583114e 0x229401188a90c8e)))))) (q (q (q (q (q (w 0x209c42088591102 0x8e23e88a11a66 0x31e138825d051d 0x3362f189b31c05) (w 0x6aa081c0e105a1 0x337a12ec0f5039e 0x9d406389170e9e 0x1da437a40c784e2)) (q (w 0x1b3c4c989270eca 0x21412e427185fa 0x26b436982950606 0x1ed439a80cd0e7e) (w 0x31c13883210632 0x1ff445182211366 0x229c455864b1082 0x11f44508d33104e))) (q (q (w 0x191c011835706aa 0x37fc6fb40c790b2 0x22ac06388ad010e 0x11f401183730c8e) (w 0x34cc42c8881114a 0x15f46f58bdc8047 0x15f2063c5490afe 0x88445340cd9316)) (q (w 0x9c6413884104bb 0x18c2172c5b316e1 0xd9218cc8a91bce 0x24b44ce839f0be6) (w 0x2e4c5cf866b1642 0x25642be8add0afe 0x220445281e91bca 0xc7e2a486471156)))) (q (q (q (w 0x26cc18c83151725 0x229c26b851908c2 0x75c2be8add0afe 0x152442088ad0642) (w 0x1ed432388ab1152 0x34cc011847d063e 0x174454e431590b2 0xc540438b711396)) (q (w 0x191c455854908fa 0x22044528d330046 0xce4360402390b2 0xb0c5b24087865e) (w 0xbd41788666862b 0xc7e083896c8633 0x272c6c884230049 0x37dc2118560804b))) (q (q (w 0x18f21afc9cb1b22 0x186c2d883ff8846 0xb0c5f5447d97d2 0x1a1610c859c890f) (w 0x2dc2349c08d0f25 0x27742ed85330b92 0x272c6c884d70b42 0x1aee2998b2c8d6f)) (q (w 0x1adc45546cb96e2 0xed43718647141e 0xd7e1af8dec8d6f 0x6ac63f806912d9) (w 0x43417d8d3b12d6 0x1bd62da8c7c8dab 0xdd429987d50cd6 0x25bc1da8b2d06e6))))) (q (q (q (q (w 0x17843ad87590dce 0xa9445388ad0b46 0x1d664548469104e 0x25bc2e986cb1155) (w 0x1adc37280870c8e 0x1ade0118859076a 0x1f541db831306bd 0x1adc1b9837519ea)) (q (w 0x22a415284690eb2 0x216444088a5104e 0xd7e699886f1142 0x1f543da86d50f25) (w 0x6bc0dd81c10386 0x21bc01188a106be 0xbac178830a86bf 0x37642e884788d6f))) (q (q (w 0x774335857f15ba 0xcac3ea87b50abe 0xed41db837306ea 0x7767058881114a) (w 0x17440438a9d1395 0x11d454e857c810f 0x11dc4c546cb8afe 0x15fc0f387b48dab)) (q (w 0x37a43c984610656 0x242c5078b010bc2 0x229c37086e30b46 0x22a441388ad03ba) (w 0x34cc1af854910b2 0x79c6fa41dd90de 0x774705882683cf 0x309c04341dd90de)))) (q (q (q (w 0x191c455860f16e2 0x8c42c8881114a 0xd7c69981dd0a92 0x1e4c0de87b4810f) (w 0x220445286cb0a1e 0x258a0eec1af0afa 0x6dc3da879319c2 0x151c3ea83f30366)) (q (w 0x2204452854b0a8a 0x1d660db87d48d97 0x1e4c0db815b0fa9 0x220445281e712d6) (w 0xd7c04381af05f6 0x25b23aec02310de 0x202c69d8b7b1766 0x6cc25b87930faa))) (q (q (w 0x1d743da8519037a 0x8c56e857d03ba 0x21c43781af06be 0x21c437835f0d96) (w 0x8340158308810f 0x2aa46e3402b85d6 0x21c19683310d82 0xac455441dd8046)) (q (w 0x21c0ee83c50792 0xa8c046829083bb 0x1b2e3278b0e86bf 0xeaa34bc1650d2d) (w 0xeae1b5837104f6 0x0 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,19949415999091163636252678),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1188999232510689289),(15,46),(16,100957333674372041076719688),(17,117660227911766),(18,1139547611231355057),(21,467996952189899587335354499216),(26,68915671629080378624761991),(27,109413756493959),(34,6789163015433541066887),(39,7822338328240803946633),(42,515043509127709532471063355532),(44,703177749821700552591606407179),(48,703177750375228977241928114187),(51,111611974123661),(58,1932092074401251350),(59,16616688715103144019930474951534026758),(64,58337349292467647912501392),(67,117660630597718),(68,1121529363223486669),(69,1504258905759424519),(73,139104932790485),(78,7896075761641675472912),(85,65289115531162076274958486),(86,941344690694856838),(93,1121523865061089449),(99,626472622208469602206330650777),(102,76472970819351583693226144),(114,25942769225118331704186684376394212782683042488326),(115,133605160050823),(116,139104597016749),(118,10334953487),(123,76473745663674070997852354),(129,950361788171845811),(132,12618009843415447429145),(158,1121530463943147702),(161,4401815256244570643064535781703824),(169,120959836577949),(174,64684431138816591129526358),(177,14765236363),(189,1445717609303212064),(194,121508115734677),(238,9335016373882610393174),(242,106114214731921),(243,8412728728487013326993),(247,80273610948643),(249,91284893901607603404111910),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,122105197422654854925770786),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(267,107214464712872),(271,2028404386284037923464322595741730),(275,76473745632148872733720770),(276,842273746773524627),(277,10847144912192706764806),(279,12215189671),(280,11275657350),(281,12215181446),(284,84122774093878),(285,7302553858654636807934968194465862),(286,103366643654795),(298,136905573990569),(299,102815075901590),(302,963817602948653095),(304,13282196222757367775272),(309,102266125508746),(312,117659958689831),(313,12953542829),(325,34156139337730741036646417),(340,8412625134700467560602),(341,1026942224498704541),(348,626472622208469602207538938050),(350,134706416558269),(351,11289920815357093109778),(360,837769598330101906),(361,1089971177462849682),(362,1089973376486105234),(368,1089992070465749194),(370,1139547611231707356),(371,1860043276859138130),(375,134704335896755),(394,1094475876803190952),(396,139104060121269),(399,64684283546847403920375894),(431,1360122824748253201),(433,1139547611231699126),(434,76473265971754315493507227),(444,7084252354570109820987),(446,123617277192009961460531234),(448,64683435014631663279849558),(469,76169411027718040785748122),(495,36574286124867380446691360),(508,2312474498585014647201034555375650),(511,1121530463271854264),(512,12027736550504451858438),(514,14362935495),(515,13423403142),(516,14362927238),(520,15034097808),(534,181424519471114),(541,183624683593798),(546,34156139369243293977493518),(547,12617998506),(548,15638003879),(549,1026942225639678146),(553,29319845718421472788291606),(554,130307229155533),(568,869297544769175725),(573,13577348635934797389872),(574,9335173998771600531624),(579,1139544311555612853),(580,1522279351851835410),(590,1089988771796639890),(614,133056008208589),(630,1585333595798052896),(635,8412692696941886718105),(651,1117015867454570648),(653,819754099772031030),(666,123315045737123898500644930),(671,93696068076206599713513494),(672,869298094524833937),(678,139102986281117),(679,118761685852295),(686,75264044999732556069077149),(688,9335079443521531822237),(692,1094477526137757873),(693,1121502422705299616),(706,23757471843),(707,1982691),(708,125903880405126),(713,16711983320),(725,13282196226605859799080),(726,100616656593031),(728,15638003880),(738,53199119357155448965939336),(743,307042076661126502511570075692),(747,138554371571884),(748,1616854395612930118),(750,1026942225639629000),(754,13208395741161340067878),(757,76471679376098848704438396),(758,15237528576022754820183),(762,16443531443),(771,299615645461932312131952443417),(772,623997044472097261801946415304),(773,2535600817311252396811032652480546),(774,13724936101522781667380),(782,9150688575525389566132),(783,1117027414004367540),(784,9298262511619103187123),(785,1135043461982617780),(787,133603213631627),(795,4169450606599229603872),(800,1121520015226888345),(804,224308694499386),(812,7627097172625338603273428251639856),(813,1094493471136735379),(816,118211594076303),(823,14351864145614343323654),(824,123155705282656),(825,14647012050793696149510),(826,14315123789751604543522),(827,4316799350066922192914),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(831,1508763056686546982),(832,1121529913046376658),(833,2810167),(834,1612380482799722566),(835,3350793),(836,34458075653734221088358466),(837,3481873),(838,3514641),(839,3547409),(840,133604220297363),(841,963849490866233359),(842,3547417),(843,8412557571358597644445),(844,3416349),(845,3547421),(846,11695686131284848214050),(847,222109671243834),(848,3187043),(849,3187015),(850,87971467567251),(851,101167351988371),(853,1094493471136465043),(854,851282596369686674),(855,826974172487537723501651214402),(856,3186987),(858,2629935),(859,103916131229862),(861,1585388572453380128),(863,34155991687194967395319822),(864,963869287847886934),(866,3055923),(867,3219787),(868,2892087),(869,309521583258879161472656015392),(870,2548015),(873,3547447),(874,76472970819354333076275345),(875,13872496542762075086873),(876,9150548930945954291766),(877,80273610948675),(883,3547457),(884,3252579),(885,9298276040561604960416),(886,14647165200672710262850),(887,3252585),(888,14942313105852063088706),(889,15052993570294320398402),(890,16980484253),(891,3187019),(892,3318091),(894,3318099),(895,106115489988765),(896,9187505488733838868674),(898,3481935),(899,3514703),(901,1094477525197996179),(902,80273610948710),(903,56831271426894235268499945912483201058),(904,1008906378531954727),(905,12987052816778589241376),(907,3514711),(910,1089951383434608754),(912,7379494858986439647366),(915,500916249596007452038377671161135122415682),(916,66801121396443998319747208),(918,80273610948720),(919,702641815480746012),(920,1116972981198831736),(923,9298226478424037605530),(924,2941263),(925,299616552525258930575983132742),(929,136355885244595),(930,120960574505107),(933,73753441181586822167617691),(934,136355885326525),(936,133605428011155),(938,34156139261156903524630560),(939,9334921798841869369497),(940,7895909072372920229905),(943,1819518576525467666),(945,1544791853705740358),(947,36574286156395326617550880),(952,837771247530205330),(953,1026919683100868776),(954,11806208973589243494429),(955,106115422855322),(956,1589832797848731696),(957,7896026202252887867535),(958,12323397936965328486480),(962,14161469587),(963,34155991763778151360233489),(979,684627416971264024),(995,34156139261156903793066016),(996,8412683683694915371161),(1010,720662262109593742),(1011,116560246309013),(1013,55012028439695832788713526),(1015,837749804301860922),(1017,864771402066083904),(1019,133605831188693),(1020,133605831123122),(1021,103366643826845),(1023,7896048721899956518998),(1025,1008886590141939808),(1026,138553499009120),(1027,1094477526137757862),(1029,990879889489035403),(1031,124806851911818),(1033,869289846577012881),(1035,13577348635934461657136),(1037,1135006073687965820),(1039,100616052621459),(1042,75264561522086766211317954),(1045,1139547609419415733),(1046,9187491965288492302489),(1047,76473745596118426715701408),(1048,1139544311153000629),(1058,12987070831177165439005),(1092,34155991790804699544371238),(1093,66498742218954119836795020),(1139,133605160050886),(1140,1008885488952279089),(1141,1639378441399271468),(1142,105562780868657),(1143,1504264404458881094),(1144,196819561537603),(1145,196819561537571),(1146,106115490054193),(1147,111228259602855062919766096),(1148,3383655),(1149,1445712111812001830),(1150,121508719665298),(1151,1616818657659502606),(1152,1117015860474355808),(1153,1117015863091576921),(1154,5608355196092069716057),(1155,2810177),(1156,1117015863091658841),(1157,3449209),(1158,1445722007819452472),(1159,13208413754460270772294),(1160,3088753),(1161,1697919188905623600),(1162,9335079445720152146074),(1163,3383599),(1164,299615645461932312132019552281),(1165,36574286124865180886564896),(1166,13872496542763753201752),(1167,9039931536143424225474),(1168,2941281),(1169,36573843430029008950460454),(1170,79171683098705),(1171,3481959),(1172,4464580488031405129753),(1173,100617260548153),(1174,1026940026280878283),(1175,3023183),(1176,4787213233618450788608549353701516),(1177,11142297321521979711530),(1178,307042076661049923723839471650),(1179,1008885488952279121),(1180,11806425149669892284448),(1181,702623118883528763),(1182,8412683683694915035271),(1183,7464798280505647068122456495882272),(1184,8965991420966902775942),(1185,118209782169742),(1186,11437526296992653131814),(1187,309519164374091654748703113254),(1188,1135043461982617785),(1189,118211527385238),(1190,3023207),(1191,837771247731761298),(1192,139104596893867),(1193,123708011364494),(1194,995401079087431744),(1195,76472675527300427052957836),(1196,8412728728487013384346),(1197,1121523864993988761),(1198,1139547611231568050),(1199,851266649557827642),(1201,123709018415257),(1202,118208238657678),(1203,118208238665881),(1204,133605092442251),(1205,720660613042978870),(1206,963850593868234838),(1207,3514721),(1208,2892097),(1209,1445708812874547232),(1210,2744623),(1211,255041945181136770822800809998),(1212,3449143),(1213,86322065752122),(1214,9335065917326600863884),(1215,8264992611671437213754),(1216,29319845686888028321480733),(1217,1134987379708313724),(1218,9298010295745849467036),(1219,76169447916704787734986908),(1220,18112759891526742782501742838389424141),(1221,9335079445721964413122),(1222,1139531664957218976),(1223,1445681871819423758),(1224,1802435),(1225,3383607),(1226,1445722008624758840),(1227,2629943),(1228,19647073926779507122053142),(1229,16980418780),(1231,3449175),(1232,3383639),(1233,3088727),(1234,12416508038),(1235,1396172513092231218),(1236,819735405792378934),(1237,1013416031312617608),(1238,3547439),(1239,3247018815225808371782),(1240,1508754259519782934),(1242,1139536064882999490),(1243,9150593984536427307062),(1244,2892119),(1245,9187573042176412975271),(1246,9150593972441799458873),(1247,623997044361371742119478616244),(1248,869297544769192109),(1249,14315123807345938333762),(1251,16980418748),(1252,102815075868819),(1253,1139547611231617208),(1254,58034342988732405725528122),(1255,133606032556210),(1256,16309330098),(1257,869295343665315976),(1258,1139516821147631770),(1259,102816283885707),(1260,1589797059895312398),(1261,1589797059895279630),(1262,29319845722916825407553568),(1263,12550586510),(1264,118761685434515),(1265,7932924192900087103622),(1266,14430003350),(1267,1139547611231699122),(1268,19647258394225192422604814),(1269,10738647187),(1270,3383631),(1271,3579064711052293046286),(1272,2941271),(1273,1139547611231748312),(1274,34155991763778153507848224),(1275,1134992872366907451),(1276,1121502422705299632),(1277,954867036932235413),(1278,837755299443515453),(1279,8929061886975671803965),(1280,100616052613262),(1281,13208413754460270542886),(1282,279794095952431733781381193750),(1283,9664208945),(1284,16309330130),(1285,16711983288),(1286,842274297670213779),(1287,3481969),(1288,118211594469399),(1289,1661894789933236280),(1290,1116994424628682904),(1291,11806208971939372072977),(1292,13557252179),(1293,86321998798998),(1294,118208037339289),(1295,1116998273120780461),(1296,8929251051358054056050),(1297,118761685803158),(1298,8412683687543608795336),(1299,9298010295746184970396),(1300,1445717610041450544),(1301,102816753819802),(1302,12550668430),(1303,106113409433750),(1304,2028448957264014187361744988487686),(1305,4169401058205691543566),(1306,13872496542762679066649),(1307,869297544769216672),(1308,3914968098695956487066825440510088),(1309,76473561128677689418907842),(1310,19647258394225192691040270),(1311,1116976274834137143),(1312,8929061901822569136274),(1313,14765670587),(1314,115460197793931),(1316,13208332681418425950255),(1317,31435871654542306642878486),(1318,9150593955393597546551),(1319,13872496541113814548536),(1320,139102985822317),(1321,849303339624973870246088081440),(1322,11476926603),(1323,9335079437474352136386),(1324,118211057508499),(1325,1117027414004408500),(1326,1445686270402904086),(1327,19647258430258388293386262),(1328,1094493471136735385),(1329,1139531664621740211),(1330,1504258906229702670),(1331,120960373448851),(1332,139104060407989),(1333,7121280982050149761170),(1334,1103514963975757970),(1335,58336906516558436010918024),(1336,139102985756733),(1337,14765605051),(1338,1008891537675518010),(1339,1597594),(1340,1693488158186602552),(1341,123708011397270),(1342,134156727894231),(1343,65591900464948588764602508),(1344,1139544860908855483),(1345,123708816728209),(1346,79169199677487),(1347,96718234826095207838384153),(1348,9150449786876590481433),(1349,133605092835482),(1350,9298023808193998954652),(1351,3449191),(1352,8412728729038313029826),(1353,118211594215559),(1354,8412710711340798935190),(1355,8412728726839155589314),(1356,68917073721256414553850006),(1357,123709823778973),(1358,9187505493132019597506),(1359,1116998273120706712),(1360,1103514961828012178),(1361,1026944424931295426),(1362,13872496542762007986201),(1363,6288294749438710112992674367979542),(1364,9335016377732847435862),(1365,1121530462936432840),(1366,1121515066820534441),(1367,14094123147),(1368,824256599552082054),(1369,100617260548230),(1370,100616052564102),(1371,106115020226720),(1372,106115020095632),(1373,8412728728488221696160),(1374,16616688732438838669006218255830958086),(1375,299615645461891771489036132384),(1376,8302007728900605739158),(1377,74960522106096258303393944),(1378,9298280542513307254996),(1379,87971266175115),(1380,8539496118570289373311757392994342),(1381,1094477526070509718),(1382,1089987120784113843),(1383,9150598488137598763160),(1384,136905573728361),(1385,1932106369059225632),(1386,1094477526070542490),(1387,869298094457823392),(1388,869297544030929050),(1389,106115221528736),(1390,123709823721632),(1391,139104060383445),(1392,7969961822627082592394),(1393,123705394077835),(1394,12987016787981636993041),(1395,3023201),(1396,133605160050838),(1397,80823769489546),(1398,16980222106),(1399,247605539200120032794440384522),(1400,133605831123098),(1401,123707608735891),(1402,12986944727638752886809),(1403,139104597319868),(1404,1121530462063894697),(1405,118211594494102),(1406,1400655221998616608),(1407,118211660873787),(1408,1657386792259026961),(1409,1020120928945452853645846184016),(1410,14094540954),(1411,1094498968359362743),(1412,1013430876196315281),(1413,11806479192865420607517),(1414,133603012305043),(1415,36574286084320138514333728),(1416,12617998514),(1417,1022428728394137754),(1418,124808664146098),(1419,1121529911972421813),(1420,4169401060405654667278),(1421,1544788004408262688),(1422,29319698144468883111936022),(1423,869298094524833945),(1424,8412728726838417309849),(1425,103366643630219),(1426,84122707042446),(1427,1099011914909311159),(1428,1657386792527863856),(1429,10738704526),(1430,1585329197751697440),(1431,616563056268892237742038507655),(1432,693638465322098827),(1433,3579064711052293357600),(1434,13557522525),(1435,102815746965565),(1436,1657386792527921249),(1437,1094477526070411403),(1438,1013416581404254365),(1439,869295894494970001),(1440,139101174431901),(1441,1139540462862344379),(1442,869297544769020057),(1443,1139516820946133145),(1444,1504264404458881038),(1445,1589819052812550166),(1446,828762948696940713),(1447,34156139369264188121284678),(1448,15101173914),(1449,1504263854031978510),(1450,1013428677374058641),(1451,972895731106513090),(1452,1089975025887764626),(1453,837768498281513018),(1454,118761685926023),(1455,12359863512773765292057),(1456,309521583996816496009782427728),(1457,1013416031648391321),(1458,101167352135848),(1459,869295345343209638),(1460,819741454247182390),(1461,1540287703315832914),(1462,1121529913046130869),(1463,9187505488733100589209),(1464,1139547611231781084),(1465,9335119975917305544858),(1466,100065961025590),(1467,15101214925),(1468,76473745663678469782438082),(1469,100615448510550),(1470,76171514204266811861926055),(1471,1121529911972389045),(1472,1612413468148555846),(1473,1544788004676763728),(1474,29319845722928921377816598),(1475,614085967264501865862003212471),(1476,9298276039463033012434),(1477,9150404751430072582169),(1478,1121502421899804825),(1479,1508759207657734176),(1480,124809134121170),(1481,1139544312227045589),(1482,115462278439051),(1483,227054520418318),(1484,123709354016928),(1485,15235514578),(1486,106115422896285),(1488,12322934004627232448586),(1489,1026937276897755330),(1490,123709487784078),(1491,10738647179),(1492,102816283836555),(1493,66498631687124958158471313),(1494,102266796220470),(1495,911200341774156197037389709401),(1496,1013428677710078096),(1497,87970997739655),(1498,4464548965583463874585),(1499,8412728729037172129949),(1500,7626953570371634206016490371997718),(1501,224305472954378),(1502,10738581527),(1503,10737606671),(1504,869295894427861136),(1505,10738679831),(1506,14094516411),(1507,1121523865061171353),(1508,102816485294234),(1509,34155991687204313848217632),(1510,1612345848116297815),(1511,7121276479000144085136),(1512,9335169527061367455956),(1513,869298094457725081),(1514,66498926686394856932319372),(1515,118211594018951),(1516,29319845722916825340444701),(1517,118761685926041),(1518,9335169527061367455961),(1519,11806353092076122865689),(1520,1139516820409286813),(1521,106114684625049),(1522,103366643761309),(1523,2908499),(1524,1139547610493149365),(1526,133605831155925),(1527,307039356319737415769300418588),(1528,1504383700329660486),(1529,1139513521471725722),(1530,29319845722916825407619104),(1531,103916332474506),(1532,73146911988722182323912850),(1533,14094393483),(1534,139102986395821),(1535,12550668438),(1536,14765211787),(1537,14765482123),(1538,10268860558),(1539,826968127563246703680042491922),(1540,534854176828931903333271257224),(1541,12618099930801560543254),(1542,1139516821147566234),(1543,29319845722928921511723030),(1544,8929066404872709161106),(1545,1135043461982617789),(1546,972895730502123655),(1547,1139547609687875765),(1548,8929070911221921120426),(1549,14765605011),(1550,139104462938299),(1551,76171514204266814009647305),(1552,123705595478158),(1553,123707608768654),(1554,1445708812606111776),(1555,139104597278893),(1556,1094478076094881962),(1557,1008923974476701785),(1558,1094478076094898330),(1559,869298094323531929),(1560,106115020071065),(1561,869295895300276381),(1562,7121294492848293650486),(1563,36574175471422335722389542),(1564,106115221553297),(1565,544755278406032920444406988938),(1566,869296444452053046),(1567,1008906933858443360),(1568,9335079437474217869466),(1569,873801694353555610),(1570,1026940026146586778),(1571,9298023808193931870364),(1572,8265109701964690702432),(1573,873796744135131270),(1574,8966135548799832473746),(1575,14429716627),(1576,124258572648602),(1577,118211594076294),(1578,118207567519878),(1579,133605831139506),(1580,8966135551548611543186),(1581,67707852650140067815456912),(1582,73147133372170714242826386),(1583,138554371711148),(1584,7121289986500155670672),(1585,118210050654355),(1586,968357492902936600),(1587,8929061901821495361670),(1588,6862837375892594237487),(1589,15369437304),(1590,1445681871819456550),(1591,128107534688406),(1592,1445686270402904102),(1593,138554371571901),(1594,8929061901821495361679),(1595,12550815914),(1596,82214666689007969913389064),(1597,14161174670),(1598,16980197533),(1599,10268844167),(1600,73147908202978552159813771),(1601,963870386017198219),(1602,824243403734728790),(1603,873799495061913738),(1604,1089992620221554834),(1605,10738671763),(1606,1360178899908419626),(1607,10335993871),(1608,103366643761291),(1609,9335169500120043937965),(1610,864790096045736000),(1611,9298276039463032791218),(1612,102814606057614),(1613,864793943195304000),(1614,111063292403859),(1615,117660629655616),(1616,102816753819818),(1617,136905573728423),(1618,1860043827621675046),(1619,76473487157030168680571050),(1620,100616455323795),(1621,693636815651946630),(1622,123705327009934),(1623,12322888965331752443921),(1624,1585329197751664672),(1625,6862891410292029530137),(1626,299615645461932298936269348881),(1627,36574175471427282584936465),(1628,227054520451086),(1629,118208238690451),(1630,8301958174457740894356),(1631,968374534997622918),(1632,9187505475537685807239),(1633,968374534997680271),(1634,118210855911559),(1635,73146948904731627220058258),(1636,7158142929604665491590),(1637,103366643679371),(1638,1139547611231781052),(1639,100061397180470),(1640,435806883542358030672054009992),(1641,1135031362455199883),(1642,1094492917286953099),(1643,55617118610871343442477204),(1644,1121502421899878560),(1645,9003105606939358675099),(1646,36574175493945280184918033),(1648,8412728724089973784721),(1649,9298276039463032750258),(1650,139100771664029),(1651,1139516821147680944),(1652,7464719092241632526356994136080416),(1653,1139547610761617589),(1654,9335174003719671251113),(1655,9335151504963860447420),(1656,120960373448861),(1657,1508732266602610702),(1658,794833976715789493584905240608),(1659,1121502422369714342),(1660,9150422813659485626426),(1661,13872496542763753201720),(1662,74959009283906837427200087),(1663,1121523865061171383),(1664,74960522106096258035064984),(1665,1117015863091470423),(1666,1139516820879220912),(1667,869295345208991904),(1668,1612345848116207654),(1669,14295900304),(1670,1117015867252736089),(1671,6752183951195412414550),(1672,1013425378637856907),(1673,1049457474863251650),(1674,8929233021562488823895),(1675,8929061902373466046630),(1676,941344690761965702),(1677,56524034273455306490036310),(1678,7932942225440269975638),(1679,1544791303614152742),(1680,1121522216330772632),(1681,10335526995),(1682,100062068351030),(1683,7121262966551994310710),(1684,8412728714191080497306),(1685,68917073721255315042222240),(1686,564568667813847574484555759784),(1687,8412728729038313152706),(1688,869298094457921712),(1690,8929061900174174257319),(1691,138546787311687),(1692,101167351849095),(1693,100616052646035),(1694,7084252339176946802713),(1695,1135043453861634153),(1696,87971467477131),(1697,100616052621465),(1698,100616052646041),(1699,73146875104243433854083241),(1700,106115221594269),(1701,1121523863249158325),(1702,1117025756146180201),(1703,1116991675178483832),(1704,878302542450212950),(1705,1103500670391722134),(1706,846779546229465235),(1707,968375087236792473),(1708,76171477315281164759933111),(1709,139104060448956),(1710,124806650757288),(1711,8412557571359201657000),(1712,564559297457987292910505246854),(1713,1089950282312196177),(1714,111228296694536228559487056),(1715,133056746307754),(1716,1094478076094898346),(1717,869298093786751136),(1718,1094477526137757831),(1719,9335169527061367193780),(1720,1932106369059192864),(1721,136903225057464),(1722,968375087236792467),(1723,13208413754460270772262),(1724,968375087236694151),(1725,1612345298024849446),(1726,8302007716804031750297),(1727,1121521114201645228),(1728,1139513522210095258),(1729,133605092581515),(1730,824242304827080728),(1731,19647258430254539801411598),(1732,810742502202212376),(1733,68915929865476964667949194),(1734,623995229164649726271867469996),(1735,837768498281513075),(1736,1139547611231748280),(1737,1089973374204067974),(1738,1139516821147631786),(1739,1139544861982597307),(1740,16241868902),(1741,133053390700598),(1742,1008905284121591904),(1743,47153494062834282639663137),(1744,684626314707345437),(1745,564555065922452710034360025104),(1746,98967590600806),(1747,1139516820946329760),(1748,2951812344557387202574),(1749,1094500068206264470),(1750,133606300901577),(1751,133605092892873),(1752,106115489988753),(1753,931039112868091513011654033446),(1754,1094478076094898349),(1755,87971266158727),(1756,11806425149670160719904),(1757,11437247068317056942099),(1758,138554707279968),(1759,105562780344367),(1760,8302030247994227081244),(1761,138555110088899),(1762,9150688561780017922200),(1763,869298093786661009),(1764,123708011397262),(1765,11806461196059701379097),(1766,873801694353555613),(1767,97020909219052508233990176),(1768,87971467501707),(1769,106665581437085),(1770,134156727500947),(1771,68917073725751215135105169),(1772,68917073626653331433922705),(1773,1657386792259166225),(1774,720662262310920334),(1775,7896075762190894997590),(1776,1121529912375124149),(1777,136902151151773),(1782,133055268962363),(1783,133055269781590),(1784,19647258425752038678929430),(1785,66498926925102680015872140),(1787,1139547611231649980),(1788,1139531664621772981),(1789,36574175471427282584993817),(1796,75264044999732556740444320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576113,get4 s2576113 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576113 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x131a3aecb2d11b9 0xe123b0c3cd07a2 0xfec52443858d3a 0x1da6152801e8d3b) (w 0x4f234fc6f10d3d 0x2c724b0c5f70bf2 0xfde1fb84df08ce 0x1e6a4cec4e10add)) (q (w 0x2b624d9c46b08d2 0x1172238c47104f2 0x190c38e44bf897e 0xbfa523c983138b) (w 0x3f452f46c98d92 0x108c28a4b9f8636 0x2fae31e863b0966 0x1eaa66fc0fd1409))) (q (q (w 0x1eba5c5ca3f1716 0x1f1251fca3f1512 0x190c3e04a898c86 0x206a6f2c7c51a67) (w 0x3c6c54de78c86 0x16543334d8b842e 0x186c1a0863c8b2b 0x12c1a4814a9bd3)) (q (w 0x3296652871e9bd7 0xed26faca091191 0x2882514c2a51452 0x2343ce4a219192) (w 0xa8c0468a3c9bfb 0x1d0c2de852e9bff 0x594334836b0cd6 0x24e2297c555072e)))) (q (q (q (w 0x1d0e152846919ea 0xc2a67ac2a51651 0x11a443b4e0183f2 0x3816046878c9c07) (w 0x2cb25a5c47f1695 0x2ce2703ccf515ce 0x2cb2573cb2d15ce 0x382e23487798ef2)) (q (w 0x38363ee838311bd 0x25c659689711271 0x383e29d85370de5 0x25121bdc37b0765) (w 0x1672708c2950d9a 0x33cc53248ff91fe 0xc745fa4cf38442 0x19143d04e1389c2))) (q (q (w 0x163c2c5862a9c2b 0x864189830e8b1f 0x306270bc293076e 0x195c3654e1984ca) (w 0x5760b0815c8d97 0x38320b0c07d032d 0x360270dc3b31272 0x236a70ec00f1abe)) (q (w 0x4c6d14e1f8c86 0x19144314da38012 0xe940b04e2191be 0x3bc1d1819482c3) (w 0x385670a878a81df 0x1fbc711c6451305 0x2c00880151c4b 0x38060fe8e009c4f))))) (q (q (q (q (w 0x2192714c249061d 0x32bc46c4e2b8c86 0x6ec0e187809c5b 0x38c665788d69c5f) (w 0x38ce1a086130c79 0x38d64f689a10e1d 0xdaa684c2211a11 0x25c0d14e37858e)) (q (w 0x38e639681a38216 0xed271dc44b0325 0x353a0bdc1bb02f6 0x1cba71ec51b063a) (w 0x38fe00780090026 0x2d6a720c3fb10c1 0x2cc21d1c3a50746 0x15543354b3182ae))) (q (q (w 0x24009872c9c87 0x128c2604e45801e 0x17843a789a11c6a 0x138423485a307f2) (w 0x3d418043f987f6 0x38a6714814c9c8f 0xc0a03ac0750da1 0x184c31d4e49856a)) (q (w 0x28c62408a309c97 0x214a726c64510a5 0x9e46c54e4f8c8e 0x2184657878a9ca3) (w 0x39562d18d089ca7 0x395e1cf839b1ab9 0x39665ad86451035 0xc3a617c39b185d)))) (q (q (q (w 0x30246ab4e5b821a 0x8441594c09822a 0x31a44314d57841a 0x397632288de98d3) (w 0x397e323864511c5 0x38ae72f8e2b10d1 0x116a72fc64510b5 0x10cc1024e618e12)) (q (w 0x32bc4694e6387ae 0x399e1c48dc69ccb 0x21da734c13b061d 0x3912735c7bf0382) (w 0x191c46d4e45918a 0xfec4694e6d90c6 0x39c6146859c9cdf 0x1e1a739c4f110cd))) (q (q (w 0xabc6d84e758b46 0x39e66c58d949cef 0x2cfa73dc9c71abe 0x6fc3c94b3f83a6) (w 0x1e5c6d14e7d8f6a 0x1e8c0df87808f2f 0x6d471f4da19b42 0xe7c73b4da39b12)) (q (w 0x3a062d188749cff 0x3a0e3e284f111c9 0x1f02739ce730f59 0x22ba742c7ad0c8e) (w 0x2882743c7c509c6 0x77c66c4e898c86 0x201c4df4e8b8562 0xcc4106824504a2)))))) (q (q (q (q (q (w 0x15c423489089d1b 0x1ef2484c5670ade 0x6d43ee4e8f89c6 0x6d43ec4e918f7e) (w 0x22b26d1cda31b12 0x21f2718c79f1c62 0x12ec0784e4d9c9a 0x1dca0cbc191032e)) (q (w 0xabc1e044bb98d6 0xe842a043c183be 0x3a4e3b989e68a83 0x272c5f685af0a29) (w 0x17045834e959b22 0x1c2e3c280d70e16 0x37dc28a8e5717d9 0x36444e58beb0846))) (q (q (w 0xe246da4e978c1e 0x3a6e0178aca9d33 0xc3c26a803918a5 0x252425c85269d3b) (w 0x3a7e64b85ff0b7e 0x3632750c645113d 0xf02751c32d0ee6 0x77c40943c1873a)) (q (w 0x36361968d8c9027 0x1e72744ce891035 0x19144724ea588d6 0x237a754c8671d4f) (w 0xe46334e1f9c3e 0x133c26987851482 0xb047444a4189ae 0x3aae2348e1e98cf)))) (q (q (q (w 0x32e2756c643115d 0x2aca65cc71f08d6 0x3a72757c7730012 0x246b04eb1892a) (w 0x3a26b0c00f042e 0x2bfc43140e9873e 0x135420b851c9d67 0x183c651451d899e)) (q (w 0xb541cd8a629d6b 0x174c30e80e894c7 0x363c510461d873e 0x2d9400382d49d6f) (w 0x186c68b824b0462 0x2382125ccff0c7a 0x354c30f4eb98c8e 0x77c0ca4d5394b6))) (q (q (w 0xcc46b681fa83bf 0x2c1c6c583d90f0a 0x271c74c85c1090e 0x35a4165836b00de) (w 0x14cc6014487871a 0xc3c1228d5e9d77 0xe344e38ce7061a 0x3afe1988eae9d7b)) (q (w 0x11a42b985ed0e3d 0x1eb432287c49d83 0x4c0fc8cf69d87 0x85c3b980091d8b) (w 0x3b1e618839d001e 0x2c7a764c2850565 0x2e3258fca0b1d8e 0x26fc0ed8b1f04a2))))) (q (q (q (q (w 0xa9c2f041db9862 0x23624dfc5a308e6 0x227446f88e507f2 0xea2618c6451032) (w 0xf2456d82b1062a 0x34d468b4315878a 0x39a45c643a996ca 0xccc4e580251d6a)) (q (w 0x1e1e15387869a6b 0x2fea734ceb910cd 0x38fa75ccc031912 0x148c6b34e3f8fb2) (w 0x3ac60908eb09d8f 0x22a2729ce5310b1 0x6a2765c7bf09c6 0xf84643815719a6))) (q (q (w 0x33fc30885f50a2a 0x7241e2839d0c76 0xaa22fac30f0242 0x321c0ab81a900da) (w 0x17d428b8dc30852 0x83c12784110812 0xc3c090811d16ce 0xf241288567048a)) (q (w 0x22ba28bc1c91782 0x394c32287a11c5a 0x26cc2b9871f13da 0x216228bc5171b42) (w 0x3a1c32287ad09c6 0x9aa28bceb10a2e 0x1e1c46f45f594aa 0x145c7154a558f42)))) (q (q (q (w 0x55c69c8e008a2f 0x2d8267fc1a70356 0x219c43084730a7a 0x19143c587cd10c6) (w 0x237c69f8a549c5b 0x33fa716ce2d14ab 0x3b3669d812113ca 0x2c3467f811d1c01)) (q (w 0x3524158821699ff 0xf046e88cff0792 0x74c18a4cff83a6 0x6a218ac51719fe) (w 0x2eca28bc09502da 0x4840d54ecf823a 0xc547154ed19986 0x2c7c1228b8c862b))) (q (q (w 0x5347148052963f 0x2e3458f89849c53 0xf9471485130ad6 0x380416189e307c2) (w 0x2c34186830f1a72 0x4340d381ab00d2 0x144c0a44b1f839e 0xb5417683e107ca)) (q (w 0xc3469c8e011d9a 0x4340d381ab00d2 0x76e0e781db1a76 0xf141e4802b1309) (w 0x4340e78b1f03b6 0xf8c2b285268057 0x38041ec83e507ae 0x31fc7158b0d19fe))))))) (q (q (q (q (q (q (w 0x69c0d580690056 0x159c18a81cf021a 0x7fc1838c968057 0xbb60ad81a683b7) (w 0x34ec015833503b6 0xe746c641db8392 0x6a41838065032e 0xccc1968157034e)) (q (w 0xbb218ac1c91a76 0xac18a81db023a 0x343471641db8392 0xcd42b3812105db) (w 0xac19981db1b42 0xbb62b382ec862b 0xccc0ed8da1066a 0xb3455945138056))) (q (q (w 0x144e18a851313c6 0x12540b68a091b55 0xbb66d082ec9413 0xcd418a85131412) (w 0xc56015833303b6 0x39c28e8b9117d9 0x4742b38513892a 0xcd4199831505da)) (q (w 0x2620edc1db0056 0x8c465442ed80d2 0x81c7514315800e 0x162419883351b86) (w 0x2e460b4881e963f 0x74c7678517163e 0x6aa015c02b03b6 0x76e090831518ea)))) (q (q (q (w 0x1e7a015c02b1c55 0x9c0564b1f811a 0x31960878c64815b 0xe8a64bc10d1b09) (w 0x446a843a3872e 0x33fe25e8d1c9953 0x187268ec1c51bb9 0x71c6e8461d8422)) (q (w 0x355606c8d549aa3 0x35f2040c2110101 0x3475c4d7d8686 0x307e1f58c1e9b0b) (w 0x173a5d8c4ab1761 0x7d410f45cf8b1a 0x7660ec8dd8843f 0x2af2154ca770551))) (q (q (w 0x282c5be41f583ea 0x3960d880e4957b 0x2caa5bec1cf12c9 0x546544dd18392) (w 0x2060e480809953 0x307a6eccd851c55 0x17441b24c1f883a 0x37766ec8a4686cb)) (q (w 0x3202714c46b08b5 0x2cec7004e2d80da 0x328c308851507c2 0xe244038d6d1376) (w 0x338a308c2cb06d6 0xdc41c386110b82 0xc34586819b06d6 0x36d2308c2cb039e))))) (q (q (q (q (w 0xb2c3088d8d0776 0x47408b8ddc8c23 0x26ee01585670c22 0x6b469c8dd90131) (w 0x159c30881d31376 0x45c0fd49bb8056 0x5bc4dd4db5823a 0x1ddc63349bb8056)) (q (w 0xeec198816f06d6 0x159c01586111376 0x36d40fe83709377 0x69c40f802f1c5a) (w 0x319e0b78a770352 0xf226eec02b1376 0x26ec0158ddd0ad2 0x1cbc0da87a69d47))) (q (q (w 0x3b361c48e769d73 0x36341c48d6b1ad1 0x26ec7518ddd0596 0x114429649bb8056) (w 0x1b43bb8d670bae 0x32a469c81f900d6 0xb240b78943097a 0x1146090830f061a)) (q (w 0xcc419682731d11 0x9ce4dd802b08a2 0xb2c1868e991b19 0xac4dd812104e6) (w 0xb042db8d6e8057 0xac1c68c0d06d6 0x2914643427382de 0x29b430c851507c2)))) (q (q (q (w 0x914128863b0c7e 0xdac2388d8b0592 0x73c1c689c7181a 0x9cc6ab816f19ce) (w 0x74c015856719ce 0x114613f8d8a84e7 0xcb419a8d6f088e 0xe344e382730662)) (q (w 0x1dcc73c42738056 0xcc41968c931377 0x271c13983c50ad6 0x39d2139c02b071a) (w 0x2184433878b054e 0x12bc3324a4590c6 0x23844df88d494db 0x191c507879d11b6))) (q (q (w 0x29144d985730e4a 0x74c0d782731ad7 0x37762b381cf1a1a 0x135c686810d0155) (w 0x61453140ab8792 0x4340d3830901a2 0x9141278da113a6 0xe6c1e48b410562)) (q (w 0x6fc3d64a63878a 0xac46b54e758f16 0xf24139861d1d6e 0xf141cd85670156) (w 0x3ada73cc02b1bba 0xf141cd8e7914c6 0xac30e8ddd04e6 0xcc41968eb694c7)))))) (q (q (q (q (q (w 0x9cc015861d14c6 0xe6c6ab8d3094c7 0x1e7465788d49bbb 0x27b47298def0c8e) (w 0x26cc26b85730e3e 0xcd413981d30496 0xea2125c02b14c6 0xe6c729cd17048a)) (q (w 0x39e619a856b0792 0x298c73c81af0495 0x10a2125c02b04e6 0x39c41fc427387ea) (w 0x1e642d18a6507f6 0x1e4c3cd878f0f06 0xd7407247839366 0xa4429983fd06ae))) (q (q (w 0x1724046866b08ba 0x1ef444688090fb6 0x26fc3c385a90516 0x27b4395869b135a) (w 0x15cc3928a0f0e3e 0x15cc38f89ed1cca 0x22a44df88a686bb 0x171c12c8e5694c7)) (q (w 0x10ac10c825b007a 0x116c14982910142 0xa2c2d085c9011a 0x1a3c4d68787054e) (w 0x15cc38f89ed0e56 0xa9c1ae83bb077a 0x163c3c18a631cca 0x23e4507890b1c62)))) (q (q (q (w 0x1c7c392872313da 0x343452289b30ae6 0x7240d785e30ace 0x92c24381cf03a6) (w 0xb9474a435d8056 0xb963078e9717d6 0x159c0e7835d066a 0x1aa21aec02b0496)) (q (w 0x8ac12f842d0d8e 0xa4c148843907fa 0xa2c046845b08ba 0xccc055422b8b52) (w 0xac468340ab9a1a 0xef61968da684bf 0x2f046d082451cb5 0x1e1a1fecb410792))) (q (q (w 0x399415389bf0456 0x283c718878314c6 0x1c944d689ed11f2 0x29142b9872b0e3e) (w 0x18bc718422b9366 0x1c7c39189ed1216 0x3a429986050ada 0xe841e382b30a9a)) (q (w 0xc4c19883331b42 0xbec4d9822b07fa 0x92c05584870bc6 0x8ae2b3802b06ba) (w 0x38043868313149d 0x15cc391890b0a2e 0xa5c5f043fd842e 0x1b6c19983f91b46))))) (q (q (q (q (w 0x145c700870d03de 0x391418a846907fa 0x39fc12f8d4f042e 0x2ac1158ecf03ba) (w 0x92c2f18567090e 0x2ae015835d077a 0x2ac19a80250791 0x2ae015824b06ba)) (q (w 0x77600680dd1991 0x271c6498ebf1d79 0x6bc6b541ef871a 0x4840e98ddd03de) (w 0x7bc520802b0156 0x2ac09081d31bba 0x144c62941ef8056 0x159c0f7822b892a))) (q (q (w 0x7be0e780ab0242 0x92e1868acd1d39 0xcc41dd85951d5d 0x11c2125cd530496) (w 0xd760908ebd02de 0xd7416a800703b9 0xcd418684bd1952 0x3ad40e98ddd0242)) (q (w 0xac0f78335061e 0x2f3a0eec0ab0242 0xf141e382851986 0xef41c68d6f18c6) (w 0x31d419886a683df 0x7bc09081ab03b6 0x278a0edc1210356 0x6ac03486a71a72)))) (q (q (q (w 0x2f5a0f7c121034e 0x1a44f182d5892a 0xc5409081a70356 0x7bc19881db062b) (w 0x2ac0ee81ef066a 0x34716402b8056 0x76e323885a8157 0x17840eec92f14c9)) (q (w 0x24041fec08d03df 0x1e544748937116a 0x74c45088b708e3 0x36f2289c02b03ae) (w 0x774580454d8056 0x1e74323878a83bb 0x165632387ac8b1f 0x135c37684810981))) (q (q (w 0x1684475863f0e92 0x177c20982770882 0x1d3c050809f1602 0x1c0c4f6868f133e) (w 0x2341fd8a650e12 0x1e5447488b5126e 0x22c44418335035e 0x22dc32588b91142)) (q (w 0x74c01585130a9a 0x22f43088e5e84ef 0xb92220c02b04ee 0xcd413b84411a6a) (w 0x17ea13bc1d70a26 0x354440142e587b2 0x12061968a368883 0x244a289c27718cd)))))))) (q (q (q (q (q (q (q (w 0x14622a6c63108c2 0x11e428cc5811732 0x144c71545a9959e 0x15646f9857c8a27) (w 0x184656e85a88ab3 0x1aa61c483871441 0x1b1e2bf892d05c1 0x16023c1c643113d)) (q (w 0x3c76249139642 0x3a3410b84bb0012 0xcd45058625070e 0x76c45c400f8502) (w 0x254c1768a7a9483 0x18462a4861085db 0xf141c68d470791 0x3adc13b8513077a))) (q (q (w 0xef41e2838d073e 0x3652531c2770a26 0x35bc2e984511abe 0x296c3344451938e) (w 0x114452085490afa 0xef40158a630662 0x3ada566c2770a26 0xcc4566838d073e)) (q (w 0x9dc28983bd14c6 0x345c1228d6094c7 0x15ac1e4838d073e 0xef453183351416) (w 0x2b5a289c2770a26 0x9e46c64a6384ee 0x3962566c2cb1ad2 0x284c5804ad7865a)))) (q (q (q (w 0x1e2c43085a31427 0x2164433886319f2 0x2f3e2368a649733 0x139c5094be1963e) (w 0x23943e287a11a7e 0x3974509c645115e 0xa5c56b82af1732 0xf141898333159a)) (q (w 0x144c5318277078e 0x23423681dc94c7 0x1e2c43085a303bb 0x2b3642c886710c6) (w 0x23623b0c76110fd 0x22bc3d08d3f03ba 0x9dc12f8acd0c8a 0x144c53183b90ad2))) (q (q (w 0x97c5668e5d052e 0xee42b4829704ee 0x39620eec51314c6 0x15a40ee8b650586) (w 0x298c28983b90502 0xb2c1c48d8c83bb 0x2e245f685808ad3 0x178423f858308c2)) (q (w 0x23e450784c1121e 0x18c43b2876b1342 0x33e443085a307f6 0x1dae42c885b10ce) (w 0x1562c08a7f00a9 0x34fc02a84e70a99 0x191445e88af0f8a 0xa1c3b58a131d4e))))) (q (q (q (q (w 0xcc4189802b15ae 0x7741e485690666 0x15362898a6304ee 0x11843b2828d172d) (w 0xfec02a86311246 0x218463482870b46 0x216c4338b5b19f2 0x127c71a428d90b2)) (q (w 0x18c42308ce10eca 0x236414384e700aa 0x206c3d087c51a7e 0x234445e8819115e) (w 0x2adc2f18645113a 0xf2419983310626 0xa9c1468ea71b86 0xc4c55b802b0a9a))) (q (q (w 0xf242b483330662 0x144c531827703ba 0x7741e485691c42 0x156531851304ee) (w 0x22dc6ce82af08e1 0x15244c641dd9142 0x24dc1fe8794851b 0x228445b88b51202)) (q (w 0x11e42fc836487fb 0x14b42bf899114ae 0x16b428685491cc6 0xb341fe86111afa) (w 0xf2414b824516ce 0x82c107833104be 0x15428982770056 0x11c65f0879e87fb)))) (q (q (q (w 0x15fa159c28d0565 0x1854696854d8a92 0xabc10b8af70b2e 0xac1e381dd0566) (w 0x1542898277077a 0x15244cd41dd87fa 0x1d3455d85c6842f 0x1dcc3fc85fd0cbe)) (q (w 0x395c6ce82171b16 0xac1fe81dd073e 0x9dc02a83bd0a26 0x11ec488891c80ab) (w 0x9de16481fc83bb 0xace42c84e110b5 0x53a1fec055003d 0x22ba289c5811a32))) (q (q (w 0x22da2b4c8bd09c2 0x17f60e981d711d2 0x2392308c64311bd 0x5bc53d465f8c86) (w 0xff40908dbd0ed7 0x4bc31547f98056 0x1a3c48580a10c5a 0x11b4580875b0ea6)) (q (w 0x1d4e3fc801e8c57 0x1fe646982a70f31 0x201c6ba862703f1 0x370c74c8d8d1ada) (w 0x1d4e1fe87530596 0x23a61ea83e5170d 0x38aa488cd571ca5 0xff47588a138ea6)))))) (q (q (q (q (q (w 0x2ddc1838a9894c7 0x217c42d84951d3e 0x36bc2c043079b86 0x2a5c5ab4a7f89f2) (w 0xc1a54cc49516ee 0xac1fe8a630c8a 0xc1e3a98a13003e 0x22f40eb8a7f1531)) (q (w 0x370c015830711a2 0xc1e1fe8a13003e 0x2b023a9c4950a4d 0x11d44f28ce1152e) (w 0xff41df835c9427 0xcc473d435d860e 0x18741ae8ce71a62 0x11421aec307071a))) (q (q (w 0xd7424083c50662 0xc1c2438307071a 0x24440f58a4086bb 0xefe00f802b077e) (w 0x34c41fec3311d6d 0xd7430e83bf0786 0xff41e243bf860e 0x18741ae83bf077a)) (q (w 0x48412543bf860e 0xd7400f80550c3a 0x92e18383bf0736 0x92c1fe8e530791) (w 0xc1c30e83bf0736 0x2d345b2424b86ba 0x7c758805486bb 0x181431543bf8496)))) (q (q (q (w 0x1e5448080e9011a 0x22dc45d87b71b3a 0x6bc0eb81d30bfa 0xefc19683330662) (w 0xff6183801f0056 0xff41df83310629 0x15600f80550496 0x1b046a784e11b39)) (q (w 0xc5632388608497 0x218a1dfc6630a59 0x138445b43fd8c8e 0x219a228c8dd1152) (w 0x37b415944818c8e 0x121e5208e6909c2 0x371a2fec4691639 0xb246ba462b873e))) (q (q (w 0x298e23487669223 0x23a61f083d911d1 0x46c2ff84b50a39 0x147624c865b059a) (w 0x2afa4f0c11b13c1 0x1cb43d38abb8656 0x3764560c70d0fe6 0x27166ec89c4959b)) (q (w 0x7a124c2490461 0x1542b38d0d159a 0x2b5e0df878c959b 0x2b345a6c1af18cd) (w 0x23541fc88aa959b 0x387c3218811112a 0xfe600f8a551b7e 0x8c41b5820d1519))))) (q (q (q (q (w 0x59c40f8309038e 0x1541fc82c9022e 0xfe62b38d0d159a 0xfe40d78167103d) (w 0x3a0431843f9959a 0x1c8c373890b1272 0x2d34546c5730e56 0xc4c00f8e1f1d56)) (q (w 0x343402a8e2b07f2 0x7043d643f98ace 0x2ac45654acd90a6 0x189c5604b4d8596) (w 0x7c5a6870b16cf 0xfe42b38d0d00aa 0x29543228a44970f 0x2d2c2984a45803e))) (q (q (w 0x6b421980f51962 0x38840438a45012a 0x159c6868b8700aa 0x25245864a4582da) (w 0x126c2ff852b0972 0x29145608169059a 0x34341fc8055003e 0x71c40f44b98ace)) (q (w 0x325c0e087f29293 0x29165a681170c4e 0x14cc4d98b830985 0x14c429680f508fe) (w 0x5b428b8433174e 0x15404385671a1a 0x295455a8e2294ab 0xfe45228acd035e)))) (q (q (q (w 0x1cda1fcc0550972 0x10cc1348d6718a2 0x2aca25cc58702e6 0x2b0239bc2c90236) (w 0x3a0a52ac01f0972 0x1cdc52a84f11a66 0x278a52ac3f900aa 0x29540d78121174e)) (q (w 0x1e9a52ac3f90e6e 0x7c5b384f10c4e 0x159c52a8a450a3a 0x1b9228ec3f900aa) (w 0x4841154a459ae2 0x14741fc8e2b0ace 0x28344d282288457 0x12e625c8a4687f3))) (q (q (w 0x12e4083c10707f1 0x7344e443f98456 0xdcc52283b48973 0x350a4d2c36b0a3b) (w 0x291e0dd87dd02b2 0x2956328864f13b9 0x370c0ff8d591c01 0x8ac1fc81070c4e)) (q (w 0x314a55ace2b07f3 0x194c4ee4b4b892a 0x295443081dd0caa 0x30c40434a558c8a) (w 0x21a402a811516cf 0x178c02a8b669707 0x29544348b831696 0x7c72682a50bc6))))))) (q (q (q (q (q (q (w 0xfe41158ab500aa 0x1f344bd8d4294ab 0x19146a287e292f7 0x29540d781bb12f6) (w 0x15411583f91c9a 0x29566a8872c92f7 0x25ee1fc897b1c41 0x135c2708a61010d)) (q (w 0x8ac1fc8ab512f6 0x2ac4114422b80aa 0xe5470e43f98592 0x10cc640497b86da) (w 0x4843f98b3b14c3 0x359a558cc9b022e 0x9a4601843316e6 0x2ac43f98ab5969a))) (q (q (w 0x21ba5a5c7f302e6 0x21e45a587371d82 0x21d42d18ab1169a 0x310a558c7af09e2) (w 0x6d43e78c9b072e 0x21b43d78ab1035e 0x27b43be886e9563 0x1e1c3a784d709c2)) (q (w 0x7343c68473137e 0x168c64d810d1a86 0x98c70e4b4b90ea 0x2d2c00f426392f6) (w 0x326c0d78d4292f7 0x8ac02a8ab112f6 0x1e1c195877e92f7 0x2a32558c5a3157e)))) (q (q (q (w 0x2ac43de89250656 0x2a362e4866c924b 0x2ac61528ebb13b9 0x7c55883731645) (w 0xb244d24ab192f6 0xa9402a8ab11582 0x2b024d2c01f12f6 0x1544d2817302e2)) (q (w 0x48468649a5803e 0x2fcc0f64b4b8ace 0x6b40d3809500d6 0x1e9c5a581730ace) (w 0x26942788d0d0e6e 0x2696115856700aa 0x1ecc5a5c3971b99 0x6bc0dd81c10f46))) (q (q (w 0x26964bd822b134a 0x2d9e12d83731479 0x29825c1c37106d6 0x2cee59d8a61801a) (w 0xb240fd4b87822a 0x14745cbc36d06d6 0x25ec1528ab114ee 0x2ad228ec16f003e)) (q (w 0x2ac64d2822b021a 0x323218fc115063d 0xcdc36e8309122e 0xe5412d8d8b076a) (w 0xdc46c088a506e6 0x541648737172e 0x8ac558831f1a1e 0x269400f897b054a))))) (q (q (q (q (w 0x346a184c51d09c2 0x13841848173063e 0x2692184c9a50a3a 0x147618481af1a86) (w 0x26960b381590e5d 0xc240dd851d02d6 0x3aec5da430992f6 0x1efc134836d06e6)) (q (w 0x1476184805510ee 0x122c6048aed09ed 0x441348ce518a6 0x2d34530830f0492) (w 0x2e1c4628263066e 0x926184822b0a3a 0x98e29685bd0cc9 0x2ed458785330c0a))) (q (q (w 0x31b41da451d8656 0x147408387be92f7 0x2e5c1b8845106e6 0x1cb400a82c90e6e) (w 0x21dc11585670492 0x1cb2083c30900aa 0x41c124c17302e2 0x291c73541078612)) (q (w 0xc2443b8107035e 0x327c58e410780aa 0x48404380f508d2 0x2f642998c008613) (w 0xcac3d687a30a3b 0x1f6a523c2a5157e 0x354452388610a3a 0x343418482a5124a)))) (q (q (q (w 0x7c2b380550242 0x14cc6074309820e 0x1476298852d08fe 0x45404384e10866) (w 0x41c02a80f50612 0x21d44fe83b4822b 0x1c943738a0f11ee 0x14b429985710e56)) (q (w 0x1b447689b318fa 0xc2602a81ad012a 0x168c152846913e9 0x291e3238878924b) (w 0x14cc2aa89fd13b9 0x8ac08a830894c3 0x2b1c3bf4115820e 0x2b5c3d743099a86))) (q (q (w 0x6bc6a18ac71563 0x70c0e08308956b 0x15408a81af156a 0x191c5868878822b) (w 0x11a43d789190626 0x45c0d68099039a 0x1543f98853103e 0xc240d7881e8613)) (q (w 0x41c02a88750fe6 0x249400f4309822a 0xc7c6d58eb69233 0x162410282070412) (w 0x21c47489e10f4e 0x246426b84e109e2 0x21a2c4c56700aa 0x298426b84e10cb6)))))) (q (q (q (q (q (w 0x191c46a849b0a56 0x1542c488610e1a 0xa9408a81070456 0x1e9a115c01f0612) (w 0x6bc0e0881f1a86 0x45608a83090456 0x135c27084cf010d 0x17fc3028a628457)) (q (w 0x37c115864710f2 0x5b43f980dd01ae 0xc2643a85a310a6 0x1f3c08681b50f5d) (w 0x1a40d781570356 0x5a43f943098612 0x452184c3090b13 0x5a4386465b82da))) (q (q (w 0x278a474c01f124a 0x1e9a48cc16916f6 0x364a18fc0d7063e 0xc7c11580df092a) (w 0x23a427084f1010e 0x41c08a83090cb6 0x4343d1431f80aa 0x196e03481ab02ae)) (q (w 0x196c0ad81690e5d 0xc7c0d781bb0382 0x41c02a81150612 0xb9e173871e822b) (w 0x114423f85330ade 0x2a2c298852d010e 0x159c32388db0866 0x234c083886300aa)))) (q (q (q (w 0x14c2184c16d022a 0xb3424d86030b7e 0x1cb4431864711b6 0xdd44958b0e863f) (w 0x57c2ff87dd0c0a 0x37c115864711b6 0x1cb418f80dd01ae 0x218c02a88770612)) (q (w 0x2952083c115020e 0x70c3ee879b1a76 0x21dc08381af0376 0x17fa083c055022a) (w 0x27b45d04115891a 0x46c62a422b8e3e 0xc7e2aa852a8613 0x20d232dc3fb11f5))) (q (q (w 0x11a44c088e9854a 0x14b429985550fc2 0x219c322843311ca 0x2eea47dc87b1676) (w 0x2cb45d0867b0876 0x27b44b7808f07f6 0xed411186dd0dca 0x20d41528b8312f6)) (q (w 0x22b446b8899102a 0xdc412d87310182 0x226c5cb82c906e6 0x15443d88fb0e62) (w 0x2cb2111c10711ba 0x14c4299842b0456 0x88c734849b0a56 0x237445688fb0e62))))) (q (q (q (q (w 0x88e02a810711ae 0x1cac37388e90769 0xdcc6018533165a 0x25a4734422b9646) (w 0x36ac734422b8456 0x8ac398811b0e6e 0x21ec46e88cd0446 0x1cc208dc055020e)) (q (w 0x46c083817102e6 0x86432d83b28447 0x22b418683110626 0x314c46b805510f6) (w 0x180c3f0858306ea 0x37406b80df02be 0x219c734816d0e62 0x41c43d811b0446))) (q (q (w 0x3544398411b80aa 0x70c3f0879f1a76 0x21ec08d81af0376 0x350a083c055020e) (w 0x34640411b838a 0x29dc2238b9700e6 0x88e20d840680e7 0x3902115c175074d)) (q (w 0x1f3a203cd370c8a 0x246232dc87d0a7a 0x180a39bc4bd02da 0x149a41ac0dd01be) (w 0x2d5a474c47f0a66 0x7043bf48fb8966 0x6ec4d249198386 0x1cba495cc9b02d6)))) (q (q (q (w 0x291c42949a58376 0x1f3c0dc878c948f 0x1ac4a14a559c5e 0x28c2530c073088e) (w 0x2a7c1d34485890a 0x17546b34a31990e 0x168c6ed4a6384ca 0x28ee1f38a3a956b)) (q (w 0x452218c4310a59 0x19641d841158c2a 0x23e4373874f0eca 0x5cc64046158e7e) (w 0xf542654659801a 0x5a43a243d587b2 0x125c03689e28e8b 0x1cdc62981ad0a5a))) (q (q (w 0x4341a849e38242 0x7e40fe8e010622 0x10c256bc209040a 0xa944c7443182da) (w 0x125c533498f9272 0x2a5c2268bdc9647 0x18245554b3b89f6 0x2aae0b78c428c13)) (q (w 0x2eca5c3c1b70efd 0x12545bb4b97823e 0x266c15c8b99952e 0x6f43c04bb389e6) (w 0x4643554bbb8366 0x2e1e5c387a28d57 0x2f663cd81bd0f7d 0x30025f0c6e70ee9))))))))) (q (q (q (q (q (q (q (q (w 0xa0c0414bf382da 0x282a600c0b7017a 0x302610a820f0696 0x15f2607c1d10af9) (w 0xab43c54c3183ae 0xf1c50a8a2698ab 0x42c6564a278792 0xf6400a8c4c98cf)) (q (w 0x5ac5714c6987b6 0x2abe0b68aae98db 0x51c0a682f301e5 0xd9413d8d6698eb) (w 0x323613d85c69903 0x1f325c3cbbb170d 0x20ea649c7ad0366 0xbc2694a3f947e))) (q (q (w 0x191443e4ca98066 0x341e15880be99f3 0x315268cc11f1895 0x32a404c4c55838e) (w 0x32e665c85709a37 0x1e52696c46b011a 0x246648c87b7037a 0x1602698c1c11005)) (q (w 0x3643b84d3388ee 0xd145568cd88ee3 0x34d60468016955b 0x24f25aac47716a9) (w 0x48c60a4d3f8806 0x351e15283b0982b 0x2ac648c8ab110e1 0x262a699c1eb1a65)))) (q (q (q (w 0x24ec43b4d4f89f2 0x354e5c583b69277 0x15bc2b684691cd5 0x35c61588cd89ad7) (w 0x6dc3d38c6d0efd 0x2b8c5dd4d758366 0x35d43d1872f02d6 0x6ac04b8b869777)) (q (w 0x2eee6318bbb023e 0x1e226bac46d1795 0x2d26c6c7990442 0x56450e4d9384a6) (w 0x369e5c58d869b2b 0x2b226decd510f4d 0x12b447d4ac9863a 0x234c110884a895b))) (q (q (w 0x11dc0ea858091f7 0x35d61568d749b8f 0x377608786610355 0x36fc236808d0d7d) (w 0x2c926f6c8770f1a 0x6ec45b4b25821e 0x1ba43a44df38fba 0x3292374c58511d6)) (q (w 0x2ae456147498b06 0x2ae6126802491d7 0x35a2652cd5d1d25 0xb9270ecc2d00de) (w 0x1d8c26042e587b6 0x387e0ea87a08ec7 0x38b601980270851 0x1bca717cb2d11b5))))) (q (q (q (q (w 0xd2a718c4eb09de 0x3a942b84e5385ea 0x15c421f85de9cb7 0x11be237871f0e9e) (w 0x16c272ec4730141 0x71c0d34e5f98de 0x26b470b4e6582b2 0x55438e4e178dce)) (q (w 0x2cc65988c7f034e 0x39a604b80950e39 0x1f7c0e18b310f39 0x6bc0e087c10376) (w 0x38ac2198c7c9663 0x42c6a8871c9ce3 0x1f7c3ce8b31020a 0x7040dd81c30f82))) (q (q (w 0x225c6e98e709663 0x1c72738cb3110f2 0x288273cc10b020a 0xe741cc818714de) (w 0x6bc7348b2a94df 0x39e43e081bf0f3a 0x2946d84e7b9ce2 0xe847154e818322)) (q (w 0x6a4740838b1d1b 0x1e7473d80cf01ae 0x39c473c87c1037e 0x2cc65988879035e) (w 0x1f043ce85171cf1 0x2cc43ef81b50372 0xcf45104b31835e 0x6bc0d34e718686)))) (q (q (q (w 0x5a47344e7b9662 0x56c3ef81b90f3a 0x2cc40d78e7b0356 0x39ee1c58e2a9663) (w 0x3a062be8d33176d 0x6262ba8189016d 0x2c62bf80b10331 0x6265db84250311)) (q (w 0x338425b80b1078d 0x2cc445c8e810afe 0x2c64648897035e 0xe6453782531441) (w 0x22e474081890162 0x232444b81af1662 0x12dc74681de8163 0x3a042bf8ce11756))) (q (q (w 0x22e44648897035e 0x2854058854b1662 0x6bc7408a9d00aa 0x225c59888b91506) (w 0x63c1e340b19192 0x152c2bf4189817e 0x63e59888b9035e 0x12dc4be8e7b0ab1)) (q (w 0x2c40c78ce1014e 0x22e446488971d02 0x38aa058c1af1662 0x12ac2a081df99e2) (w 0x6bc7408ce10896 0x232444b8b311172 0xac46198a208a83 0x14642bf84250312)))))) (q (q (q (q (q (w 0x2a7405883c10a82 0x23245418e81152e 0x2cc445c81af112e 0x113c0ad888a8163) (w 0x22e40d78a9709e6 0x225c0c7844b1662 0x6bc2d441899192 0x63c20e8b311172)) (q (w 0x359a058c1890162 0x3c465e839d0bea 0x113c445815502b2 0x2a742828443089a) (w 0x2cc445c81af1bc6 0x232444b818f0896 0x152c45c40b18162 0x6bc058857d1662))) (q (q (w 0x15f2058cb311172 0x225c67081af0a8a 0x2c43ef81b10f3a 0x232459888b90f82) (w 0x12ac5218e2a81e3 0x232467080f10896 0x1e7459888b9112e 0x1f0405887df0362)) (q (w 0x341c35440f18c96 0x151c2128c430106 0x3b34548816f0a2e 0x1e7444b88c91c56) (w 0x2c43e087df0362 0x2cc445c857f0b02 0x3c632580f1035e 0xf240418e691b25)))) (q (q (q (w 0x3adc15885170e8a 0x12d4334839b071a 0x338423a85570afa 0x22e40d788971192) (w 0x6c43ce8e7f1662 0x153405887c10fbe 0x22e40d780f111c6 0x2a8c2bf40b19662)) (q (w 0x524085851281e3 0x1aa41cf8e2a8313 0x6140a3418f8416 0x24b46b3444d8afa) (w 0x2324056844d0a0e 0x6bc0d3820b0422 0x254c0588279050a 0x3c223acb311172))) (q (q (w 0x63c1e3847512c6 0x22e40d788971192 0x3762078c0b11662 0x6bc44b88c9018e) (w 0x39e40588b311172 0x2c41a380f1021e 0x2ea2078c1af15b6 0x43c6ec418f82d6)) (q (w 0x232406380b11cf2 0x2c459888b9112e 0x2cc0c44475835e 0x16046be872911fa) (w 0x41423a850f0afa 0x3c473883c50792 0x6bc59888b90162 0x35f405687288167))))) (q (q (q (q (w 0x1c820c4c57d0b02 0x288417b8145004e 0x93c4fd814488eb 0x14342838475041a) (w 0x2cc4a981a70312 0x3c473883c9078a 0x2c459888b9035e 0x2ce2a587de8163)) (q (w 0x21e459888b9036e 0x145c078c79d0162 0x27ac38e4189835e 0x31fc0c484759cf2) (w 0x79a078c1af01e2 0x2cc445c88971192 0x113c5ea418981e2 0x6243ce81b70fbe))) (q (q (w 0x15f444b88c91642 0x2cc445c80f1035e 0x6bc2bf80b110f2 0x56c0788b311172) (w 0x6243ce81b70fbe 0x39a2078c0b110f2 0x6cc059418981b6 0x2c443c80f10f82)) (q (w 0xc7a059cb311172 0x146625581df02b6 0x375c059857f19c2 0x6f40d9879d0fbe) (w 0x2c443c80f10f82 0x23240d78b311172 0x3a946d440b1912e 0xa8c296842b1bfa)))) (q (q (q (w 0x71c12d879d1066 0x2cf46e6836d1172 0x225c6e9887902b2 0x39940c481a88167) (w 0x7a078c159038e 0x1cac37383b50546 0x6263ce8ea50ae6 0x22e459081cb1115)) (q (w 0x10bc07880670312 0xdcc1cb81df0a5a 0x135c05888c90166 0x225c6e9887902b2) (w 0xe4c05940678a32 0x16d4335406780ce 0x23845228dca8167 0x2a5c38087c11172))) (q (q (w 0x135c44b88c909ee 0x22e46478a328313 0x62424e80db1536 0x2cc1b983a110f2) (w 0x10bc496831f11b6 0x38ac63e815b0856 0x135c05888c900ce 0x10bc38040678a32)) (q (w 0x62652289388167 0xfcc2e88c810cd5 0x26d4293852d0916 0x2a320efc8c9112e) (w 0x283c1da8cf506e6 0x15cc39587250dce 0x14665988469054a 0x150630686c5057d))))))) (q (q (q (q (q (q (w 0x12cc25a84d70a31 0x358c0ea857e8a33 0x1b8c50785df08c2 0x17241b9832b0762) (w 0x2f7433488e10f82 0x146445c85050a0e 0x236c25a84b3054a 0x15661c18db88a33)) (q (w 0x69a183c641060d 0x241c5ef45a9839e 0x95e0e582568c1b 0x32e2320c3390619) (w 0x4643f946c588d6 0x3dc4e548fd823e 0x241e178866881ef 0x254e1408287017d))) (q (q (w 0x30624becc7b0939 0x3645ac49eb9942 0x25d64ba829493f7 0x29163d780fd1075) (w 0x15fa51fcb8b147d 0x15f2537c1d519c2 0x3320f0c55f03c2 0x2bda066c1d51b8e)) (q (w 0x51a546c61b05e2 0x72c2be4a9181e6 0x26d43a2455f8abe 0x1dd43eb474587e6) (w 0x21c256dc87110b6 0x2d9257bcda11232 0xa945e54b318c66 0x8dc03c8934967b)))) (q (q (q (w 0x27c2ef82df06fe 0x156449c83b50526 0x1b9c4d6868f0e9e 0x1e60db870913da) (w 0x220411bc4771545 0x1d64437437f914a 0x1ed21c7c387071e 0x6c443788a116c6)) (q (w 0x25b23acc1b70372 0x2e2e63f8d510972 0x2bcc63f8c6d12d9 0x145c4b64ba99142) (w 0x15476783350d4e 0x2aaa5d5c1af0046 0x22040d78bab070e 0x36c1bf8a6697bf))) (q (q (w 0x25c041896d017e 0x94c6e48a7b15c6 0x6d44508cd9159e 0x1ed41e3838b0faa) (w 0x1b0415883c90686 0x6bc5d58e6717be 0x25b404b80b486ff 0xdfc0b581670106)) (q (w 0x1ed40da88a1159e 0xe2c1a182530faa 0xac466c83c70792 0x2eac7338bdf0d82) (w 0x2ea43da40b5835e 0x21bc04381b30376 0x9746d3437f816a 0x3554420882706e6))))) (q (q (q (q (w 0x2dec54e82a512da 0x375c4138085012e 0x308c5718e651506 0x6bc452888103b2) (w 0x2d443780871152 0x21c0b2837f0faa 0x5961bf87d5016a 0x22840e08b8b0f69)) (q (w 0x21bc1bf87d502ca 0xe0205ac0b5010e 0x6e43ea81af1a3a 0x2d44508e7d0f26) (w 0x7661c5836c82cb 0x1a4035811b0046 0x1f54352816512da 0x1e4c0e1886f0372))) (q (q (w 0x6bc05a88a11cfa 0x274c0c18bd282cb 0x6ac0ac80270046 0x1f540b2810b0b52) (w 0x70c0dc8e7d10de 0x2d43c981af1142 0x21c4d5802282cb 0x6ac0d3802702b2)) (q (w 0x60e0b281af0216 0x8a1bfc54b0af9 0x69c01389ab02de 0x6dc437810b0356) (w 0x1e4c0d781830faa 0x308a0c1c165016a 0x1521c0c1591b6e 0xe0401186a58ad6)))) (q (q (q (w 0x6bc0de886f02ca 0x60c3da81b10faa 0x34e24e9c0b50f26 0x6ac4e98ddf0662) (w 0x1f541c0802316f6 0x1ed40de81b110de 0x1e4c0d780050306 0x222a0c1c165016a)) (q (w 0x157431f85751a16 0x3504034806500aa 0x6c43ea8d3b12da 0x229444089ab0f6a) (w 0x60c0b280b50f26 0xcc41e48251049e 0xc1c3da4331835e 0x377c55487d50362))) (q (q (w 0x59405a87930662 0x1f52183c1af0d4a 0x1ed472881b117ca 0x1e4c4528347067e) (w 0x9341838023016a 0xcc60d783c7078a 0x6bc4e48c9112d9 0x2b0c72880230306)) (q (w 0xf141268307114a 0xcc619881af078e 0x5740d380810249 0xcc419e87590faa) (w 0x2d43c981af078a 0x20618380230306 0x25b4590816b16a1 0x6c43da89c91afa)))))) (q (q (q (q (q (w 0xe3c1c487d50d82 0xc1c01180810716 0x1e4c0d788a51102 0x2060c18165016a) (w 0xdfc6e081391015 0x5744e481a712da 0x6f40db87b50faa 0x60c040808710de)) (q (w 0x6bc05a879302ca 0x2d60e2837e8103 0x8a0aec1c517a9 0x5720b2c08700aa) (w 0x15fc227816502b2 0x2d42878b211b82 0x7140ba88a51102 0x5766a18022816b))) (q (q (w 0xa8c3738b370769 0x20443785710e56 0x1b42358b3503b2 0x1e4c085896d00d6) (w 0x27245c581a70352 0x228441381c502ba 0x34e40d540b5816a 0x8c4b68b7b0666)) (q (w 0x5640ab8155010e 0xd3205ac1c5016a 0x38ea0aec63505ea 0x3ac0c94165814e) (w 0xfa420e8a9081d7 0x64e1788d4a8307 0x1b02183c33f1c95 0x18fa198c3870712)))) (q (q (q (w 0x2e0a199c6391ca6 0xdcc0428a5f056a 0x69c62181a901ea 0xe3e19883c48703) (w 0x26642aec0f513bd 0xa9404280810f6a 0x31fc3ff81a88d4b 0x1a4c3accc99039a)) (q (w 0x209c42082210d4a 0x2a9a352c023010a 0x22ba3ffc9ad0da6 0x14cc29e85c91686) (w 0x1cac3ad85710bbe 0x1e4c15384730ffe 0x6a43ea80f503a6 0x2040b78dd1035a))) (q (q (w 0xe3e158838e8fab 0x8c35287d510dd 0x21441388410442 0xbf410082be8d4b) (w 0x1b7448b899303e6 0xf22100c2a51272 0x1a4c0f582bf871e 0x1b0c100438f904e)) (q (w 0x2662100c6790d66 0x1d640d587b501ea 0xa94349808103aa 0x1a94450838f10de) (w 0x21041108023010a 0x332c4b6438f904e 0x1ed40e689c918fe 0x263c4f4831b06e6))))) (q (q (q (q (w 0x204011886f054a 0x1a4e41388410442 0x8c34981d3057d 0x104c02042bf871e) (w 0x11cc72e86bf0486 0xa9c14986bd0d1a 0x11b447b88ac8083 0x1140a68bc10a1e)) (q (w 0x69c034896d004e 0x2d40e88af3195a 0x1dac43740b58f26 0x20405a87b5150e) (w 0x1bca05ac0f5104e 0x4ac25380410d0e 0x1afc2b880190826 0x11cc2378e5d15ca))) (q (q (w 0x21fc45180b51142 0x1af44b7868d0102 0xa4c48b874f0dba 0x209c1108793054e) (w 0x104c25389888033 0x177c2b8809f0486 0x11bc72e8ae50d7e 0x1af44b7868d08e6)) (q (w 0xa9c14989170e9e 0x18fc5a88a9c8083 0x16842d188ad02de 0x88445288810d7e) (w 0x88402088a1054e 0x228c3fe887f0102 0xc0418182d908da 0xa4c35c89790032)))) (q (q (q (w 0xe3c15f8793054e 0x209c42080230442 0x1060b789148033 0x337200cc019114d) (w 0x27e4568d6f0b92 0x15c205ac0e105a5 0xad463b424388e6 0x88414782fd04b6)) (q (w 0x245c1528841114e 0xc4c49c86dd1326 0x8c04088270032 0xe3e2868b54857f) (w 0x2aaa209c1e71316 0x21bc1c68881039e 0x1e4a237c023057e 0x75c0e988a1196a))) (q (q (w 0x1d2c540450d8102 0xc6465082f51456 0x229c2868ac305d2 0x1ed4011838d0626) (w 0xa9c04e450d915a 0x172418c409d852e 0x75c450809f19ba 0xe346d883c70f26)) (q (w 0x5bc515409f915a 0x27ac04f824d1ca2 0x1ed400c88a50a1a 0x8c1c6809d08de) (w 0x27e41382bf10de 0xe34666826513d5 0xd1419f86c10046 0x11bc13f844688df)))))))) (q (q (q (q (q (q (q (w 0x27c1a2833f0d82 0x8c15f886f071a 0x5bc56c409f8032 0xad4588427f8046) (w 0xa3c35c897905fa 0x6418988271082 0x18b215fc2710046 0x1d942d1847b0c9a)) (q (w 0x1b3c4c988ad141e 0x1b0445382fd068a 0xda4650827f056a 0x22bc00c83131082) (w 0x96c1388023013e 0x276413809d057e 0x1d942cd860b0c59 0x9fe3678993124e))) (q (q (w 0x9fc18080f517fd 0x228c32188a70b46 0x22bc18988410ffa 0x33644568235013e) (w 0xee401183310776 0xc0213fc019013a 0x26b43698293177e 0x1734453847b0eb6)) (q (w 0x209c420827f053a 0x22b404f88af0626 0x8c19883bb19b2 0x97400c809d0772) (w 0x80204ec8271082 0xc0402e80c9003a 0x9c44c7828f05fa 0x1b7432189171326)))) (q (q (q (w 0x27443782a51272 0x64189809f115e 0x20443f87fd104e 0x6601183531082) (w 0x17fa011c5c91b2d 0x383a04eca810a42 0x10bc0a9409f8d0e 0x18c14d8aee82a7)) (q (w 0x2347148293052a 0x6600c88a880c7 0x8064278a4f1091 0x97624b849505a5) (w 0xf1c1e2824d1ca1 0x9fe271857284e3 0x69a14dc6471071 0x120c60342bf96d2))) (q (q (w 0x268471a84c107ba 0xfec2b9871f13da 0xda627c8bb28663 0xeee433831d10a5) (w 0x21e4470831d1271 0x9a45fc43dd909a 0xa94147446f831e 0x15ac00783c8851f)) (q (w 0x1284244400f866a 0x38aa241c4c5098e 0x2cb445c44a18a92 0x36e437284a112de) (w 0xd5c499450d8a66 0x166e37389ad076a 0x2f405f80650105 0x225c57683f28c17))))) (q (q (q (q (w 0x3c4752462d9192 0x225c1558e2b19e2 0x3b4261468d9192 0x1c7c4f689a108b6) (w 0x30ec0e28d150ae6 0x2c42b3868d01e2 0x11fc2158dd91156 0xaa421783f30962)) (q (w 0x225c1558e2b19e2 0x3c461d40ed9192 0x12c407688b90396 0xaa4678842f07e6) (w 0x23247158dd90556 0x14aa076c62d112e 0x3c644b88c90ac2 0x12bc63e85b50cc9))) (q (q (w 0x23242b080f101da 0x11c0a540ed912e 0x19c2928b5c81e3 0x153c51242a98aaa) (w 0x19c46482a9063e 0x19e63e842f0aaa 0x1c740af8497063d 0x71c04c406780ce)) (q (w 0x36c003897d034e 0x19c07683e9093a 0xc7a033c15b063e 0x155437a815b14da) (w 0xfcc0ad8aec81db 0x217c2aa899101da 0x52a076c0670c8e 0x256c24e80db01aa)))) (q (q (q (w 0xf9c0288b6f0692 0x2f44028c5af07d2 0xea06ac3e910be 0x1c045708ca9023e) (w 0x1fbc24e80490806 0x1261f483e710be 0x20e4189860d0211 0x157c05d863f1482)) (q (w 0x11a46128db882bf 0x142c5208863159a 0x3a1400f815f09ae 0x12424b8def0b5e) (w 0xe841b983e917a2 0x35423f864b12be 0x3b41d1815b063e 0x15544c880670c8e))) (q (q (w 0x34fa024c5550cd6 0x72c56e406787ce 0x12637a804881ab 0x7245a08a2b04e1) (w 0x3b60ac839706da 0xf1a0afc3971c85 0x155c2bc8ce118c2 0xc7457e89448553)) (q (w 0xf141748270895f 0x103404f801a8a9f 0x117405085710ae6 0x27b4345896f0526) (w 0x1b7437186e5122e 0xe5c3fd401b88d6 0x10361348c90813f 0x155e54386b5051d)))))) (q (q (q (q (q (w 0x36ca2b0c5a31495 0x1662306c73f0ede 0x117423384630d12 0x1f12316c705124e) (w 0x1f8c0d781b51916 0xf5c5e24689917a 0xb240fe868d87b2 0x3b2c45b4693823a)) (q (w 0xb2c0908d848d4b 0x38341da46938d26 0xa9443e46b390ee 0x24dc45b46c391be) (w 0x190c43e46f39366 0x215c32388968deb 0x1d6632288d88e97 0x2ae468b476f90c2))) (q (q (w 0x11b422e4793848a 0x91c5158d8a8fab 0xcec287863e8ff7 0x1ffe07e84c48ffb) (w 0xe34007480b89c6 0xabc4fc400f8ad6 0x1adc1e242af873e 0xcb41ae46b7865a)) (q (w 0xc3a196cd050582 0xcd467b835d8d26 0x21060188e9a904f 0x9ec3fd8d5d139d) (w 0xbc412382cb15aa 0x7fc1ec8b069103 0x22866b48d5503f6 0xc3418888811859)))) (q (q (q (w 0x1c2c5a648818596 0x2dbc078470b800e 0x16bc59840f18676 0x1b944b78e5a9147) (w 0x22b61088ca6914b 0x24e248ac4e11239 0x1864677494598e2 0xd74185495b87d2)) (q (w 0x257e4d08c0a86bb 0x25b61f4848b1881 0x25f6116833906b9 0x179648e85a30bc9) (w 0x153425a8b3b0d8d 0x2d429546c78afa 0x3874450498986d6 0x7442a4857c9143))) (q (q (w 0x263e57a8ada9317 0x10c24d5c60f0bf5 0x5544a444318a8e 0xc26003830882ab) (w 0x27124a4c3f112b5 0xfbc51d495b8c96 0xfe600383f887df 0x2d5a1f8c3f112d9)) (q (w 0xf54689496d87aa 0xd962178364938b 0x2eea039c16f00e5 0xfa425649cf835e) (w 0x60e2108182895b 0x2982028c20f00a1 0xf4424249d382d6 0x11be006846e890b))))) (q (q (q (q (w 0x1822078c3e101e1 0x23400d46098b26 0x25261f289488037 0xfba4f5c625020d) (w 0xfac03343e387c6 0xfbe1f284ac80cf 0x11f2028c3e100a1 0x5cc055447d865e)) (q (w 0xda627d83688157 0x6a078c11101e1 0x140c073401b8372 0xd0c19e8008895b) (w 0x28963a685fe93f3 0x150251dc0f50a39 0xbfc16e84a90186 0x3f419086d70262))) (q (q (w 0x1c64369869509ce 0x286a16ec9a10eca 0x168c49444a982b6 0xe3404e836a8a83) (w 0x286e27083de813b 0x293e1ca83911ab9 0x27020bfc17f01e5 0x78c2be49c1942a)) (q (w 0x7c015880483c7 0x5bc0eb895894bf 0x20c61cd883094c3 0x26ee1c689c71375) (w 0x1e4a0cbc065032d 0x1e4e1068055066a 0xc2a536c1d7126d 0x189463584bb1ac2)))) (q (q (q (w 0x1e4c185c055066a 0x15419a83c9077a 0x12ee046879a877b 0x2de207bc0f71d29) (w 0x364421180f70b66 0x18946358d171396 0x333207bc055066a 0xabc68b83c31d92)) (q (w 0xcd4108820b073e 0x3da157c055104e 0x183c4e582e50276 0xcd41878d170616) (w 0x15441382af077a 0x4ee4d88bce81ef 0xc2c35b82f91945 0x15ac19a83c90502))) (q (q (w 0x227c54e42af80aa 0x1894635864516ee 0x33dc128863b05de 0x2ab419a83c9048a) (w 0x94602a800f055e 0x216404683fb0275 0x3884128878b10c2 0x135c27d830f01ea)) (q (w 0x97c5568245003e 0xcd400783c9055e 0xf22007c1d700aa 0x4ee02a833503ae) (w 0x943c9847d0751 0x356a012c055066a 0x91430d830b050a 0x941ae838d1946))))))) (q (q (q (q (w 0x15400783350276 0xac75a8a40801f 0x3414007801f01ee 0x3de02a833519ce) (w 0x3b1c5a14025804a 0xc2c6068d69050a 0xe34122832d1ca2 0x31ac07b802506ba)) (q (w 0x9602a83350c4a 0x8b455e8b0d1005 0x15419a8025041a 0x30fc5b240f7801e) (w 0x22f402a833501ee 0x3c012801f0056 0x3dc61f8cf681ef 0x7c01588bd00aa))) (q (q (w 0x2af2015c025001e 0x94118820d0c4e 0xcd41ae802b000a 0x940078a5f00aa) (w 0x2340e987a0801f 0xfec33f8a64804b 0x23e420385988057 0x3de2718b3280ab)) (q (w 0x219a09dcacd10b5 0x24c2122c7ad0656 0x30462642518852 0x97e1dd88388183) (w 0x212c43b831d11b9 0xabe25a8622850b 0xbbe6fb828916e1 0xbe622d8b49126d)))) (q (q (w 0x1b94329896f0485 0xc2e15683b50f8e 0x14a196c3211bf5 0xe0c43443358a02) (w 0x37521ddc9f70f9a 0x71c76743bd859e 0x14b464485308853 0x117439c8a0288fb)) (w 0x16260b685888ad7 0x3ac0750605 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,19949415999091163636252678),(4,1026919682631073927),(7,1581239),(9,1026919682631073939),(11,657604719695413264),(12,14362787926),(13,6510901100098929594213157218484241),(15,46),(16,100957333674372041076719688),(17,1139544859096866925),(18,9298028296396704440335),(21,3837386685927330725902),(26,68915671629080378624761991),(27,109413756493959),(32,9335079445720152367264),(34,6789163015433541066887),(36,1139543759115231370),(39,7822338328240803946633),(40,9187568535829147361433),(42,124830888871950324110999639),(44,703177749821700552591606407179),(48,703177750375228977241928114187),(49,454667422591695806025402057900387568205841),(51,118210990121095),(57,8929188005362324136070),(58,26297162157928486757777430),(59,16616688715103144019930474951534026758),(60,455997149047937053395895111328681188007950),(64,14362001441),(67,117660630597718),(68,1121529363223486669),(69,1504258905759424519),(73,139104932790485),(78,9335151513209727836338),(79,139100771729565),(85,1089988770118361227),(86,114910240563337),(88,16241279009),(89,9187505488733838860482),(90,1089987120515678387),(93,1121523865061089449),(96,8966135548799832473619),(99,626472622208469602206330650777),(102,9335079445721628819601),(106,123709823721629),(114,3166841946425577600608726120151796729356886022),(115,133605160050823),(116,139104597057709),(117,66496823744058005826723980),(118,1139536063003844765),(119,76472675473257231524511897),(120,616563055863014316976903454855),(123,29319661219452239766355993),(129,950361788171845811),(131,136351723864161),(132,12618009843415447429145),(138,1139544310817661106),(141,100615851294873),(157,8265006138415116664865),(158,1121530463943147702),(161,4401815256244570643064535781703824),(169,120960037904541),(170,100615851237521),(174,9039881982802352586920),(175,139104060137629),(176,76472675437228434505547921),(177,14765236363),(178,37887399680271670017446015595208384655),(189,34155733486830477711376413),(191,7822230223706865705106),(193,517519691585273118271856623762),(194,121508115734677),(196,34155733468816078933450784),(199,12550815883),(201,136904768463029),(203,3813538712263482532463274011779211),(209,720660613043462279),(236,869297543829495962),(237,123157785501792),(238,36574286196933771584536624),(239,76473487332688697566494834),(240,1139534415279661201),(241,1013430876934512797),(242,106114214731921),(243,8412728728487013326993),(247,34155991790799201516257294),(249,91284893901607603404111910),(250,2028404386284037923462673126735878),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(256,113648177448552962854420534),(257,122105197422654854925770786),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(267,16980418785),(271,247607957310063223079140941863),(273,13355786374),(275,76473745632148872733720770),(276,842273746773524627),(277,7084401006900703232029),(279,12215189671),(280,11275657350),(281,12215181446),(283,8412728729037776109713),(284,84122774093878),(285,7302553858654636807934968194465862),(286,103366643654795),(289,12987016787981905428497),(290,9150422813657874776121),(292,102814740168816),(293,74961665921321318558793817),(296,2631803753350576706432392227539197707133485192),(298,136905573990569),(299,123707608768662),(302,968389930576674995),(303,9150449853955188408377),(304,13282196222757367775272),(305,1139544860908675226),(309,102266125508746),(312,8412584595705812050080),(313,8560262142083443261511),(315,7158178974346951868550),(319,12986944724889504055321),(322,1116998272918880313),(325,34156139337730741036646417),(326,1139534413736288416),(327,11142342363015744405542),(333,102266796138550),(340,5132014198392018506226466976923820),(341,1026942224498704541),(343,1135043461982658740),(345,8265105217604838694970),(348,626472622208469602207538938050),(350,134706416558269),(351,6715335505092386275382),(360,837769598330101906),(361,1089971177462849682),(362,133605092352135),(366,6957173539756478022558477596229657),(368,1089992070465749194),(370,16376553667),(371,1589827299216908370),(374,1013416029097951366),(375,1139547611231649965),(380,12323433926726932578318),(387,1121529913448865973),(388,14429905043),(389,309519165554777856006963855377),(394,12483190886),(396,139104060121269),(399,139102315061402),(406,36574175471427282517884953),(408,18943588268311194510422005429968306199),(409,75264192533143952200892568),(410,65592158570734187537571974),(430,102816686727334),(431,1360122824748253201),(433,1139547611231699126),(434,1139534964297400475),(436,9335065932174034919618),(444,7084252354570109820987),(445,11806208971939774726173),(446,123617277192009961460531234),(447,123709554950301),(448,32237572104567451393992411939900612640),(450,2515266397298923014271456770277404),(455,123708548259985),(465,1139514620849135674),(468,8929061902373466046632),(469,76169411027718040785748122),(477,1135009371148263485),(478,134156727574675),(479,1139541011410165914),(480,869295894763380881),(490,14497276099),(494,6490985164575116540406651842584608),(495,36574286124867380446691360),(497,139104597319885),(503,14832820437),(504,1139528917520498842),(507,436896997509955606),(508,102816619348115),(510,12483190896),(511,1121530463271854264),(512,12027736550504451858438),(514,14362935495),(515,138550948061255),(516,14362927238),(518,12617998475),(520,15034097808),(521,9335079445720152088721),(532,100615851221127),(534,181424519471114),(536,15101173899),(541,183624683593798),(544,8264848490437457002592),(546,34156139369243293977493518),(547,12617998506),(548,15638003879),(549,1026942225639678146),(550,557138306314228841378277933192),(552,1117015867252408409),(553,29319845718421472788291606),(554,130307229155533),(567,1089973926375932043),(568,827018904956652917954401984559),(570,8928944791737703907442),(573,13577348635934797389872),(574,1089988771125084306),(576,136351925076083),(577,103375628089502813068115986),(578,2332724718724998253256490438705158),(579,9150675054829426393177),(580,1522279351851835410),(590,1089988771796639890),(592,133056008265914),(596,10537345174),(598,1121529912307687559),(599,36572404367797585294180384),(604,102814606057617),(605,79172353777679),(607,12322825909438941159438),(614,133056008208589),(630,1585333595798052896),(635,8412692696941886718105),(646,4908890349800325359348298673414176),(649,4564077006535383658608659358941318),(651,10738606219),(652,76473487292155195501846575),(653,819754099772031030),(654,61056435924611024069853206),(663,1139547057717338269),(666,123315045737123898500644930),(671,93696068076206599713513494),(672,36574175471421784959795225),(678,139103322112160),(679,8412584595705744941216),(683,279794095952418220234122723353),(684,96718677764131256539545629),(686,12550520855),(687,139103322177693),(688,299615645461810701747874029590),(692,9298167937122211668057),(693,36574175471417937675730958),(706,23757471843),(707,1982691),(708,105563519238208),(711,133053390389264),(713,16711983320),(714,102264782872600),(717,1072087206259336866963938205728),(724,106113208098966),(725,13282196226605859799080),(726,100616656593031),(728,15638003880),(738,53199119357155448965939336),(743,37480722217142522764345388),(747,138554371571884),(748,1616854395612930118),(750,1026942225639629000),(754,931039112868091517959456620582),(757,76471679376098848704438396),(758,15237528576022754820183),(762,102266125508768),(766,34155733468828174500757526),(771,299615645461932312131952443417),(772,9298280542512569057480),(773,515044718053547161499015979144),(774,130568453148416927244681254),(776,16912375920),(778,888878731603387024313852297264),(782,1139547061408506029),(783,1117027414004367540),(784,9298262511619103187123),(787,133603213631627),(789,1139516820207960209),(790,70617549728291133739442964034258223118),(795,4169450606599229603872),(800,1121496924475957398),(804,224308694499386),(812,1089988771125354635),(813,9298023790046486437952),(815,138555109081203),(816,118211594076303),(823,14351864145614343323654),(824,123155705282656),(825,14647012050793696149510),(826,14315123789751604543522),(827,4316799350066922192914),(828,14942159955973048975366),(829,15089733908562725388294),(830,15089887040847405711394),(832,1121529913046376658),(833,2810167),(834,1612380482799722566),(835,3350793),(836,9298167905237917990945),(837,3481873),(838,1597627),(839,3547409),(840,133604220297363),(841,102816619585687),(842,3547417),(843,8412557571358597644445),(844,3416349),(845,3547421),(846,13208332681419566800943),(847,307043587818360484003345612858),(848,3187043),(849,3187015),(850,1008923974476628057),(851,101167351988371),(852,8929093430319905046642),(853,133605160050835),(854,851282596369686674),(855,826974172487537723501651214402),(856,3186987),(857,96723363592960381469196320),(858,2629935),(861,1585388572453380128),(863,34155991687194967395319822),(864,963869287847886934),(865,1135012667535532079),(866,3579082722149448949774),(867,626471715514104891236194730144),(868,1589801458478759958),(869,37783396393906147640672288),(870,2548015),(873,3547447),(874,76472970819354333076275345),(875,13872496542762075086873),(876,9150548930945954291766),(877,80273610948675),(883,3547457),(884,4575306000567517151276),(885,9298276040561604960416),(886,14647165200672710262850),(887,3252585),(888,14942313105852063088706),(889,15033565265),(890,138551350943808),(891,3187019),(892,3318091),(894,3318099),(895,106115489988765),(896,9187505488733838868674),(898,3481935),(899,3514703),(901,133603213631635),(902,80273610948710),(903,56831271426894235268499945912483201058),(904,1008906378531954727),(905,12987052816778589241376),(907,3514711),(910,1089951383434608754),(912,7379494858986439647366),(915,500916249596007452038377671161135122415682),(916,66801121396443998319747208),(918,80273610948720),(919,702641815480746012),(920,1116972981198831736),(923,118209782177926),(924,2941263),(925,299616552525258930575983132742),(929,626454483561325352230268035104),(930,9335079434175682986131),(932,1589895470011703334),(933,16241942714),(934,136355885326525),(936,133605428011155),(937,133605428486346),(938,34156139261156903524630560),(939,9334921798841869369497),(940,16912269371),(942,12987624786576320200736),(943,1819518576525467666),(944,188030850195478),(945,31435871780660690543067206),(947,36574286156395326617550880),(948,7583834161),(949,123708011667606),(951,16912957542),(952,102266997989527),(953,1026919683100868776),(954,11806208973589243494429),(955,106115422855322),(956,34155991763780352531103776),(957,7896026202252887867535),(958,12323397936965328486480),(961,16913031283),(962,14161469587),(963,34155991763778151293124625),(971,810742502202146832),(979,684627416971264024),(995,34156139261156903793066016),(996,8412683683694915371161),(1002,1504264402646474766),(1010,720662262109593742),(1011,116560246309013),(1013,55012028439695832788713526),(1015,837749804301860922),(1017,864771402066083904),(1019,133605831188693),(1020,79171682705455),(1021,68915671633577930871070874),(1022,1121523865665069209),(1023,12617969311017995788313),(1025,1008886590141939808),(1026,138553499009120),(1027,1094477526137757862),(1029,12618009843414642122777),(1031,124806851911818),(1033,106114483200145),(1035,13577348635934461657136),(1037,1135006073687965820),(1039,100616052621459),(1042,75264561522086766211317954),(1045,1139547609419415733),(1046,9187491965288492302489),(1047,76473745596118426715701408),(1048,1139544311153041589),(1050,133605830647955),(1056,1094477526070321287),(1058,12987070831177165439005),(1088,1094477526070411414),(1092,34155991790804699544371238),(1093,66498742218954119836795020),(1104,8965964399369407094918),(1105,9187582058722657493170),(1106,97025225896786691707600928),(1110,9335142475223409205418),(1139,133605160050886),(1140,13556752467),(1141,74960522106096256961151120),(1142,105562780868657),(1143,1504264404458881094),(1144,196819561537603),(1145,196819561537571),(1146,106115490054193),(1147,111228259602855062919766096),(1148,3383655),(1149,100063074705447),(1150,968379483135492160),(1151,31435871654537908059422734),(1152,1117015860474355808),(1153,1117015863091576921),(1154,5608355196092069716057),(1155,1139544860908789941),(1156,12987624804168506245152),(1157,3449209),(1158,1445722007819452472),(1159,13208413754460270772294),(1160,968376736571383955),(1161,68917073689727917956006041),(1162,113643491678320666228826199),(1163,3383599),(1164,1008889889078911009),(1165,36574286124865180886564896),(1166,13872496542763753201752),(1167,9039931536143424225474),(1168,2941281),(1169,36573843430029008950460454),(1170,299615645461932316530670166048),(1171,3481959),(1172,4464580488031405129753),(1173,7084391982655930638369),(1174,1026940026280878283),(1175,3023183),(1177,11142297321521979711530),(1178,307042076661049923723839471650),(1180,11806425149669892284448),(1181,864776897878794299),(1182,8412683683694915035271),(1183,7464798280505647068122456495882272),(1184,8965991420966902775942),(1185,118209782169742),(1186,279794095989347741577211330592),(1187,309519164374091654748703113254),(1188,139104932765884),(1189,118211527385238),(1190,3023207),(1191,837771247731761298),(1192,139104596893867),(1193,7674696810111240904840),(1194,995401079087431744),(1195,76472675527300427052957836),(1196,8412728728487013384346),(1197,1089988767366824061),(1198,1139547611231568050),(1199,15237537589268316872726),(1200,1121529912039489715),(1201,123709018415257),(1202,118208238657678),(1203,118208238665881),(1204,133605092442251),(1205,720660613042978870),(1206,118761685926088),(1207,3514721),(1208,34155733486830477442932768),(1209,1445708812874547232),(1210,1508731716511252494),(1211,255041945181136770822800809998),(1212,3449143),(1213,19647258394225192691089440),(1214,1121499123834757255),(1215,8264992611671437213754),(1216,29319845686888028321480733),(1217,1134987379708313724),(1218,9298010295745849467036),(1219,76169447916704787734986908),(1220,73148129500857043770572954),(1221,139103322177689),(1222,1139531664957218976),(1223,479170746288247929605213771146338643476505),(1224,1802435),(1225,3383607),(1226,1445722008624758840),(1227,2629943),(1228,19647073926779507122053142),(1229,16980418780),(1230,12987052816778924843040),(1231,3449175),(1232,3383639),(1233,3088727),(1234,47153494035810483368894497),(1235,1396172513092231218),(1236,819735405792378934),(1237,1139547611231699154),(1238,3547439),(1239,3247018815225808371782),(1241,9664471121),(1242,1139536064882999490),(1243,9150593984536427307062),(1244,2892119),(1245,9334921798841533825192),(1246,9150593972441799458873),(1247,111225640025575111036100625),(1248,74960522101592658541912216),(1249,14315123807345938333762),(1250,128107601912018),(1251,16980418748),(1252,102815075868819),(1253,1139547611231617208),(1254,58034342988732405725528122),(1255,68010010295533488610746401),(1256,16309330098),(1257,8929070911221987893382),(1258,1139516821147631770),(1259,102816283885707),(1260,1589797059895312398),(1261,1589797059895279630),(1262,29319845722916825407553568),(1263,12550586510),(1264,118761685704851),(1265,120960708960390),(1266,14430003350),(1267,1139547611231699122),(1268,19647258394225192422604814),(1269,100614307520609),(1270,3383631),(1271,3579064711052293046286),(1272,2941271),(1273,1139547611231748312),(1274,34155991763778153507848224),(1276,8412584594056007590023),(1277,1089975025887764631),(1278,837755299443515453),(1279,8929061886975671803965),(1280,100616052613262),(1281,13208413754460270542886),(1282,279794095952431733781381193750),(1283,9664208945),(1284,133605092409483),(1285,16711983288),(1286,842274297670213779),(1287,3481969),(1288,118211594469399),(1289,68917073721255861844885649),(1290,1116994424628682904),(1291,11806208971939372072977),(1292,13557252179),(1293,36574286124867380379582496),(1294,118208037339289),(1295,1116998273120780461),(1296,1089970077414260850),(1297,118761685803158),(1298,9150679556779517911218),(1299,5111781296717240300404234865836184),(1300,34156139337718097458356256),(1301,102816753819802),(1302,12550668430),(1303,106113409433750),(1304,337592345659159381423359054185747161743498),(1305,4169401058205691543566),(1306,13872496542762679066649),(1307,869297544769216672),(1308,3914968098695956487066825440510088),(1309,61056436167810351817744416),(1310,19647258394225192691040270),(1311,1116998272919207993),(1312,133055940870240),(1313,14765670587),(1314,7084369463005371957271),(1315,133053793386560),(1316,13208332681418425950255),(1317,31435871654542306642878486),(1318,9150593955393597546551),(1319,1139535512979595432),(1320,139102985822317),(1321,849303339624973870246088081440),(1322,864776900026572833),(1323,9335079437474352136386),(1324,118211057508499),(1325,1117027414004408500),(1326,1445686270402904086),(1328,8412728728487013654715),(1329,1089983823323029677),(1330,1504258906229702670),(1331,120960373448851),(1332,139104060407989),(1333,7121280982050149761170),(1334,7121168371164314861649),(1335,8412728728488221622417),(1336,139102985756733),(1337,14765605051),(1338,1008891537675518010),(1339,1597594),(1340,1693488158186602552),(1341,123708011397270),(1342,134156727894231),(1343,1094498418939207840),(1344,1139544860908855483),(1346,79169199677487),(1347,96718234826095207838384153),(1348,138548666589208),(1349,133605092835482),(1350,1139547610023403701),(1351,3449191),(1353,118211594215559),(1354,8412710711340798935190),(1355,8412728726839155589314),(1356,8966144564247370727618),(1357,123709823778973),(1358,9187505493132019597506),(1359,1116998273120706712),(1360,1103514961828012178),(1361,1026944424931295426),(1362,13872496542762007986201),(1365,106665245892768),(1367,1720459),(1368,1008911879848984609),(1369,100617260548230),(1370,13577348635934461534225),(1371,106115020226720),(1372,1139547611231297705),(1373,299615645461891771488432029721),(1375,299615645461891771489036132384),(1376,3894599021803947797848626720792608),(1377,74960522106096258303393944),(1378,9298280542513307254996),(1379,87971266175115),(1380,1042418959786412277015595376678),(1381,1094477526070509718),(1382,7084387477404552478753),(1383,9150598488137598763160),(1384,136905573728361),(1385,1932106369059225632),(1386,1094477526070542490),(1387,74960559017599351705911430),(1389,792349332072929274772731658272),(1390,123709823721632),(1391,139104060383445),(1393,123705394077835),(1394,12987016787981636993041),(1395,4169450606599229636640),(1396,133605160050838),(1397,80823769489546),(1398,16980222106),(1400,133605831123098),(1401,123707608735891),(1402,12986944727638752886809),(1403,8265006121922442952737),(1404,1121530462063894697),(1405,118211594494102),(1407,118211660873787),(1408,1657386792259026961),(1409,1020120928945452853645846184016),(1410,14094540954),(1412,1013430876196315281),(1413,11806479192865420607517),(1414,133603012305043),(1415,36574286084320138514333728),(1416,12617998514),(1417,1022428728394137754),(1418,124808664146098),(1419,1121529911972421813),(1420,4169401060405654667278),(1421,1544788004408262688),(1422,29319698144468883111936022),(1423,1116971880478531599),(1424,8412728726838417309849),(1425,120960708993171),(1426,118207768830094),(1427,1099011914909311159),(1428,1657386792527863856),(1429,10738704526),(1430,1585329197751697440),(1431,616563056268892237742038507655),(1433,3579064711052293357600),(1436,1657386792527921249),(1438,34155991687204313848209440),(1439,106115221495953),(1440,139101174431901),(1441,1139540462862344379),(1442,869297544769020057),(1443,1139516820946133145),(1444,1504264404458881038),(1445,1139517370903298205),(1447,34156139369264188121284678),(1448,15101173914),(1449,1504263854031978510),(1452,1089975025887764626),(1453,837768498281513018),(1454,118761685926023),(1455,12359863512773765292057),(1456,309521583996816496009782427728),(1457,1013416031648391321),(1459,57128054056024804384047118),(1460,819741454247182390),(1461,1540287703315832914),(1462,1121529913046130869),(1463,9187505488733100589209),(1464,1139547611231781084),(1465,9335119975917305544858),(1466,100065961025590),(1467,15101214925),(1468,76473745663678469782438082),(1469,100615448510550),(1470,118210453250190),(1471,1121529911972389045),(1472,1612413468148555846),(1473,463043377573595008880301309966),(1474,29319845722928921377816598),(1475,702645114417717281),(1476,9298276039463033012434),(1478,1121502421899804825),(1479,1508759207657734176),(1480,12282232979),(1481,1139544312227045589),(1482,115462278439051),(1483,118208238592135),(1484,8966144564247505068226),(1485,15235514578),(1486,106115422896285),(1487,26296534923593984359268377),(1488,12322934004627232448586),(1489,1026937276897755330),(1490,123709487784078),(1491,10738647179),(1494,102266796220470),(1495,911200341774156197037389709401),(1496,123709354041488),(1498,4464548965583463874585),(1499,8412728729037172129949),(1500,7626953570371634206016490371997718),(1502,10738581527),(1504,869295894427861136),(1505,10738679831),(1506,14094516411),(1507,1121523865061171353),(1508,102816485294234),(1509,34155991687204313848217632),(1510,1612345848116297815),(1511,12322934004626560786446),(1512,9335169527061367455956),(1515,118211594018951),(1516,684626315714240545),(1517,118761685926041),(1518,9335169527061367455961),(1520,15975173134247602159645),(1521,106114684625049),(1523,2908499),(1524,1139547610493149365),(1525,75264635291046463315312792),(1526,133605831155925),(1527,307039356319737415769300418588),(1528,1504383700329660486),(1529,1802379),(1530,29319845722916825407619104),(1531,103916332474506),(1533,14094393483),(1534,139102986395821),(1535,12550668438),(1536,515044717463179285298995609736),(1537,14765482123),(1538,10268860558),(1540,1121522214183026840),(1542,1139516821147566234),(1543,123709823844505),(1544,8929066404872709161106),(1545,1135043461982617789),(1546,972895730502393991),(1547,1139547609687875765),(1548,8929070911221921120426),(1549,14765605011),(1550,139104462938299),(1551,1135044011537080521),(1552,123705595478158),(1553,123707608768654),(1555,139104597278893),(1556,1094478076094881962),(1557,1008923974476701785),(1559,1139516820744831129),(1560,123709823844545),(1562,7121294492848293650486),(1563,36574175471422335722389542),(1564,106115221553297),(1565,544755278406032920444406988938),(1566,869296444452053046),(1569,873801694353555610),(1570,1026940026146586778),(1571,9298023808193931870364),(1572,8265109701964690702432),(1573,873796744135131270),(1574,8966135548799832473746),(1575,14429716627),(1576,124258572648602),(1577,118211594076294),(1578,56220991170799259366146097),(1579,133605831139506),(1580,8966135551548611543186),(1581,67707852650140067815456912),(1582,73147133372170714242826386),(1583,138554371711148),(1585,118210050654355),(1586,118207634554904),(1587,123705326944391),(1588,133603750527158),(1589,15369437304),(1591,128107534688406),(1593,138554371571901),(1594,534854175943384603354314457224),(1595,12550815914),(1596,82214666689007969913389064),(1597,14161174670),(1598,16980197533),(1599,10268844167),(1601,963870386017198219),(1602,824243403734728790),(1603,873799495061913738),(1605,10738671763),(1606,1062973770430914733),(1607,10335993871),(1609,6862891440529069260833),(1610,864790096045736000),(1611,100615448510488),(1613,864793943195304000),(1614,111063292403859),(1615,117660629655616),(1616,102816753819818),(1618,76473745663674068514472104),(1620,118761685377159),(1621,693636815651946630),(1622,123705327009934),(1623,12322888965331752443921),(1624,1585329197751664672),(1625,6862891410292029530137),(1627,36574175471427282584936465),(1629,118208238690451),(1630,8301958174457740894356),(1631,968374534997622918),(1632,9187505475537685807239),(1633,968374534997680271),(1634,118210855911559),(1635,73146948904731627220058258),(1636,7158142929604665491590),(1638,1139547611231781052),(1639,100061397180470),(1640,435806883542358030672054009992),(1641,1135031362455199883),(1642,1094492917286953099),(1643,55617118610871343442477204),(1644,1121502421899878560),(1645,9003105606939358675099),(1646,36574175493945280184918033),(1647,279800745413397015364444094489),(1648,8412728724089973784721),(1649,9298276039463032750258),(1650,139100771664029),(1651,1139516821147680944),(1652,7464719092241632526356994136080416),(1653,1139547610761617589),(1654,9335174003719671251113),(1657,31133049948863736691679246),(1658,13577312604388260847663),(1660,138551350526011),(1661,13872496542763753201720),(1662,74959009283906837427200087),(1663,968376736503939206),(1664,74960522106096258035064984),(1665,1117015863091470423),(1668,13208337187767973240879),(1669,14295900304),(1670,1117015867252736089),(1671,6752183951195412414550),(1672,1013425378637856907),(1676,968380584526274698),(1677,972895726676861066),(1679,1544791303614152742),(1680,1121522216330772632),(1681,10335526995),(1682,100062068351030),(1683,7121262966551994310710),(1684,8412728714191080497306),(1685,68917073721255315042222240),(1686,3579082722150455705617),(1687,8412728729038313152706),(1688,67705232969259177191153689),(1689,1013428676904624273),(1690,5387097863744825712655),(1691,138546787311687),(1692,101167351849095),(1693,100616052646035),(1694,7084252339176946802713),(1696,87971467477131),(1697,100616052621465),(1698,100616052646041),(1699,11806425149670160793647),(1700,106115221594269),(1702,1117025756146180201),(1703,76472970819354333613318338),(1704,10537279627),(1705,96723215973969593341706272),(1706,103366643605651),(1707,12148154512),(1708,76171477315281164759933111),(1710,124806650757288),(1711,8412557571359201657000),(1713,1089950282312196177),(1714,111228296694536228559487056),(1715,133056746307754),(1717,12987372602589373497432),(1718,1094477526137757831),(1720,1121502421430042769),(1721,136903225057464),(1722,4169432570757491458065),(1723,13208413754460270772262),(1724,968375087236694151),(1725,1612345298024849446),(1726,1013428676367556761),(1727,1121521114201645228),(1728,1139513522210095258),(1729,133605092581515),(1730,133055269789835),(1731,19647258430254539801411598),(1732,810742502202212376),(1733,1026919682631098536),(1734,819734300173066256),(1735,837768498281513075),(1736,1139547611231748280),(1738,118210050629785),(1739,1139544861982597307),(1740,16241868902),(1741,133053390700598),(1742,1008905284121591904),(1743,47153494062834282639663137),(1744,702645114417979425),(1745,54408008319310178454085665),(1746,98967590600806),(1748,2951812344557387202574),(1749,1094500068206264470),(1750,133606300901577),(1751,133605092892873),(1752,106115489988753),(1754,873798944500670602),(1755,87971266158727),(1756,11806425149670160719904),(1757,11437247068317056942099),(1758,5792962266562240233496),(1759,105562780344367),(1761,138555110088899),(1762,9150688561780017922200),(1763,123709555286161),(1764,123708011397262),(1765,11806461196059701379097),(1766,873801694353555613),(1767,97020909219052508233990176),(1768,12953297038),(1769,106665581437085),(1773,1657386792259166225),(1774,118211594158233),(1776,1121529912375124149),(1777,136902151151773),(1778,138554706690072),(1779,1135006073687965811),(1780,1139547609419391129),(1781,75263602025642968384438417),(1782,7084198299829709168678),(1783,133055269781590),(1784,19647258425752038678929430),(1785,1008892085954682913),(1786,15369650290),(1787,1139547611231649980),(1788,1139531664621772981),(1790,1089950282311655439),(1791,2398346971401226027025),(1792,7158165463545855164550),(1793,105559626489920),(1794,864770297587687439),(1795,34156139337732941200875552),(1796,75264044999732556740444320),(1797,4169432588352093552672),(1800,299601136580997818180438376462),(1801,299610809352780439751368302624),(1802,138550948528144),(1803,1072111387911702669827462397966),(1804,8929070911221921120429),(1805,96723363430780763346690080),(1807,1135030811961032720),(1808,16912957552),(1809,1134987379708313659),(1810,1135009370477772934),(1811,16913031354),(1813,16913416378),(1814,8560262142083443318919),(1815,12987597761680021094432),(1816,123314123386405014953541657),(1817,1121529912375025817),(1818,8376917447770183825685918350065698),(1819,1094478076094881946),(1820,48362715070890886598574192),(1822,74960116241692341310070841),(1823,810742502202245148),(1824,102260420436026),(1826,98967590600816),(1827,1396198901371297830),(1828,1396214294466838550),(1830,138551351525440),(1831,105565599457344),(1832,1026919682966642856),(1834,108203325476538537428312111),(1835,1139535513248047272),(1836,1135009372759752872),(1839,128107534418070),(1840,237499880914958),(1841,111611772813446),(1843,869297544030847121),(1844,1089951383904444530),(1845,864774698855833633),(1846,16241868912),(1847,7516905543),(1848,8929093428119875035250),(1849,9150422813660022513722),(1850,6862873421734660751393),(1851,106115489964177),(1852,1089955232597753970),(1855,139101174341777),(1857,9298275989428407902297),(1858,133053390454808),(1859,9298122867041077305433),(1860,1135040159085330600),(1861,1121502421430018193),(1863,684603224963620951),(1864,702645112270495777),(1866,5132066197314019215469570044534936),(1870,968389380955103382),(1872,16913031227),(1874,1089950282312065105),(1876,138555109621880),(1878,138552827338838),(1881,118211661480048),(1883,1089973376486047912),(1884,47153715432770366409023521),(1889,138550948593688),(1892,130304007536784),(1893,963853890657984601),(1894,106115422855313),(1895,100616052547719),(1896,968374535937212561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576113 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc475b8345074d 0x83c1098eb68c47 0x2c458e467f842a 0x2904742846901fa) (w 0x135c33f8a9d16de 0x154417046b7912e 0x1adc3c9c3ed085e 0x235235bc4bd1c56)) (q (w 0x77a35bc6b707f6 0x1c0427f8587085e 0xcc458e41df912e 0x11a40e08d9907f6) (w 0x2a745b78a411d0a 0x213400788790f26 0x77c6f788db0d6e 0x38ac44b88951022))) (q (q (w 0x12120efc4d70cfe 0x24404784390b4a 0x2e845b585ed19ea 0x135c6cc801f14ca) (w 0x77c323885d0fda 0x1c7c4d089ed08d2 0x3c4298725141e 0xe9a21cc1df0c8e)) (q (w 0x29a4037827b0092 0x15445768d670cd6 0x1216715842f0ba2 0x159c21c813b1961) (w 0x2dbc3808def09ae 0x191c42b800f090a 0x2904431867f03be 0x19fc0078485153a)))) (q (q (q (w 0x10e60ef864710ae 0x218c2348e411639 0x15540b18048890b 0x174438040499c56) (w 0x12ac03782e11ace 0x58e21985270a5a 0x17443358bf71acd 0x6d424245a5885e)) (q (w 0x2dbc6f78e8501fa 0x215c26b867f0e02 0x1243e684391b36 0x169221cc1df0c8e) (w 0x29020b1c55102c6 0x38ac0b18a9d0872 0x77c32388570cfe 0x2bb403785a482c7))) (q (q (w 0x38ac2e88d670aa2 0x191c566406f885e 0x14cc7368ae70162 0x168433485c91482) (w 0xbc418c833f151a 0x58c6f4882b0c72 0x11e20efce2b0c36 0x25242e983a703d6)) (q (w 0x15ec20f83f3044e 0x19fc71584a10afa 0x1243a5806f02c6 0x188c31e443983be) (w 0x89c30c89490ba6 0x58c33f8e2b07e6 0x11e6024874b00de 0x15b419d84e31d09))))) (q (q (q (q (w 0x27b4110871f1b36 0x132c6f78ba11112 0x359c299842b0a3e 0x58c4a88c270c7a) (w 0x12162348e2b0ba6 0x397c24b811f040d 0x222400c85a5938a 0x10cc1d48d9b0442)) (q (w 0x39b43a58d670856 0x174c6cc8a410b42 0xea67158eb7003e 0x1696133874b0b49) (w 0x21404680b90b1d 0x8846438d9a8bdb 0x37bc2f6802b0432 0x99c728827d0b4a))) (q (q (w 0x7c24286330752 0x16bc6cc8eb708d2 0x11e420f8419084e 0x19fc2d084391482) (w 0x39b40ef874b02c6 0xea60dd897084cf 0x214a21cc0fd08a5 0x14321d4c7cd0752)) (q (w 0x114e058887913fe 0x12422986470751 0x38ac2a48a410a66 0x23415389d88753) (w 0x36c42c78da10486 0x18fc18983a9178e 0x99c736804902c6 0x38ac2a48a410a66)))) (q (q (q (w 0x7c33f8e5104b6 0x3adc2e9827b0cd6 0x33ca13dce2b03be 0xa1c37988ed0bda) (w 0x15ec3358c7f0502 0x39b40b183a90666 0x7c6cc8d9b04ce 0x10246f7841b082a)) (q (w 0x77c75b85d3044e 0x19fc3a5806f1c56 0x290423484388813 0x19ac74285330a92) (w 0x37bc204839f178e 0x174c1338e6d02c6 0x366c71581df1d6e 0x464267440987ea))) (q (q (w 0x100c103841b892e 0x1bc11381630812 0x359c219867f0e96 0x3adc71585d304f6) (w 0x44c199440983be 0x125c3358207073e 0x44e26984cb0a3e 0x290423084a10af5)) (q (w 0xfec2158ba108b2 0xd1c49c88788667 0x3f42f78e850162 0x2a3c18082fd0d3a) (w 0x1c2438186e70da6 0x10240898def0666 0x366c6cc801f0442 0x99c736874b02c6)))))) (q (q (q (q (q (w 0x174c13d8d670866 0xc4c71581df1d6e 0x19ac1b98d468227 0x10265238e2b0752) (w 0x37bc4f08c15040d 0x1b744f68d990666 0x44c007801f0812 0x1bc1138e6d02c6)) (q (w 0x359c219867f0e96 0x77c75b85d304f6 0x58c31f83131c56 0xea400f411384ce) (w 0x7a0efce2b0cd6 0x1d5213dce2b0e86 0x11dc230858f055a 0x9ee13d8a410af6))) (q (q (w 0x12405886471925 0x19ac2e4827a8667 0xfcc18981631cda 0x12410586231292) (w 0x19fc3a5806f1c56 0xd241a28a470666 0x19740ef427b8226 0x99c73681630c72)) (q (w 0x82c31183450626 0x9ec71580490226 0x44e0b182670c7e 0x7a0b1cbad10a1) (w 0x2dbc5e341df811a 0x1dbc203876284cf 0x21c007801884f7 0x26d42c88a7c810f)))) (q (q (q (w 0x31ac1a383a68667 0x8541098d21138e 0x15242aa89b50666 0xcce30782e50c4a) (w 0x102610685b10325 0x3572199c3330225 0x114e4d5895d05d2 0x176a23cc9f1098d)) (q (w 0x131c3528a450ed2 0x23e438b874f0982 0x12161fd85990e7a 0x22d43ed81bb15cd) (w 0x160c24288d310ea 0x3784197834106c6 0x114c043847f194a 0x272c12a85a11b5a))) (q (q (w 0xfac089860f13e6 0x1edc0d98ada890b 0x1c7c6b587d710e2 0x132e38c89a10dce) (w 0x130c42480fd0f79 0x11fc265850d96d6 0x8341838be908a6 0xc4c2a485330226)) (q (w 0xce42d9836288a7 0x21c5f58453194a 0x135c28884ff0846 0x183c29985d3090a) (w 0x172419983eb0226 0x114e0898ccd0a92 0x114a242c69d003d 0x15541d344538aaa))))) (q (q (q (q (w 0xc640898ca5068a 0x25c3ca44cb8cc6 0x54433880e50076 0xc142cc85310b4e) (w 0x26ac4ae85830b7e 0x131423f80f501f6 0x22dc45a83fb16d6 0x1f5c45888831002)) (q (w 0x23e434c896f0ade 0x1b7436f86e51342 0x142c20b84d70226 0x39627f8087084a) (w 0x54623483310989 0x1c7c4d08875193e 0x263c43b886b0fe2 0x178c07283b315b6))) (q (q (w 0x142c26b83130226 0x2bda072c4ff010e 0x1eda2c7c1af12a6 0x163c07287af17ea) (w 0x82c1d2839f0696 0x107428584250996 0xfac29984d70a22 0xc6418983730666)) (q (w 0x7a072c4530cc6 0x1ebc3db84cb92e2 0x119437445a58f7e 0xa9459e85990bb6) (w 0x22dc45a801f07f6 0x23e4507896f15ea 0xecc36e86e30dca 0x27cc2d0864b0bc6)))) (q (q (q (w 0x26840a844658226 0x2bd4271871f193e 0x21ac4aa87f110ea 0x163c2d2846510ee) (w 0xdcc32585330bc6 0x9b4213841f0626 0x954652839f074a 0xfac33183190c1e)) (q (w 0x36b4043854908a6 0x44c07289f30666 0x2cb4490859882a3 0x21d41b18583193e) (w 0x192c299887712aa 0x119608989f30b42 0x234c73780850c59 0x11a405c88c31122))) (q (q (w 0x15bc2b884d90de6 0x163c5e688b48b1f 0x1b8c37288f912de 0x178c23283b30dba) (w 0x15244f985a10a66 0x44c1b18583010e 0x21c40db879488cb 0x254c2c7ca550fae)) (q (w 0x54419d8465035e 0xc4c1b985491b5a 0xe944f98427083e 0x32941cf82870502) (w 0xc6430780e504aa 0x44c19983eb0cc6 0x108c4e540e588a6 0xccc0728d9102a3))))))) (q (q (q (q (q (q (w 0xf046b540e58226 0x138c2b3856d0de6 0x10ac477884a850f 0x56c02b8531190e) (w 0x11fc10c87330cf2 0x16742c280cb01f6 0x131426088f111e6 0x268447c80551016)) (q (w 0x1594143871f13da 0x14cc2f1856709c6 0x16841f483e707c2 0x36b404384070ede) (w 0x44c1ff86131cb2 0x1560728ec30b5e 0x131c241847f0181 0x2e0202bc1130bc6))) (q (q (w 0x1bf437880570bb2 0x11b46e3878a80af 0x1cf42ec87070d5e 0x15c39985850b32) (w 0x44c2f1885d10c6 0x11b470f40c18816 0x1cf42ec87070d5e 0x15c39985850b32)) (q (w 0x30432288cf11be 0x178c3b084c509ba 0x58c07e840b0226 0x88400f4057810e) (w 0x15c38a89270b3a 0x14c202bc0e502c6 0x5b445184330bee 0x249c2ce8219190e)))) (q (q (q (w 0x1dbc2d083e10e2a 0x44c6d68087080e 0x8645578c868183 0x131c23f83e10b3a) (w 0x1acc5808e1481f7 0x1d3c0ea8dbf050f 0x3ec39f88f90dce 0x101c3b785a10182)) (q (w 0x16040d78dad010e 0x7c007841f0846 0x1d3c14340c18226 0x167439f88f90dce) (w 0x7546df830f0432 0x3c00f80c101ea 0x152c2c081af00ae 0x16847618055100a))) (q (q (w 0x107c203876f0846 0x44c1ff8dad010e 0x7442c0405581ca 0x15e02a841f0846) (w 0x1594060c1c51a89 0x3941f483e700ae 0x2864263405780aa 0x1cf410387170866)) (q (w 0x167406780f50216 0x56c110814f029a 0x258c2b2801f038a 0x33e1f483e707c2) (w 0x3ee467864510b9 0x15402b80cf02c5 0x101c1ff86131cb2 0x16bc6d6876f010e))))) (q (q (q (q (w 0x1684211841f084e 0x1dba02ac0e50226 0x33e202bc5830b32 0x33e761813b0382) (w 0x101c04384ff11cd 0x18fa0a7c11307ea 0x11a4710428780aa 0x201404384390667)) (q (w 0x144428584ff1d86 0x3940a78533050e 0x10ac042845e850f 0x11fc0ad8531035a) (w 0x268426284c101ea 0x35ac043871f13da 0x3c26b851109fe 0x14cc40285650c7e))) (q (q (w 0x1540a783e907ce 0xa1e072828702c6 0xa1c1d2ca9d0c7d 0xf841f383eb00aa) (w 0x15b44dc84c080ab 0x21f43618980850f 0xa9c61c87a08783 0x2cb439589ad0526)) (q (w 0xf861e481af004a 0x942d08307130d 0x26b450782930bc2 0xfae089872b0e4a) (w 0x6bc26b8de1130d 0xa5c1f58b2d0ada 0x3c0b1822107c2 0x44c00f876f0782)))) (q (q (q (w 0x19143f18e2108d2 0x191444f88d10556 0x39440280550a66 0x30e414b81f28783) (w 0x18c33a878b0d62 0x1cac4d687ed01f6 0x3b0a031c71f13da 0xb5c18b8987039e)) (q (w 0x382a0f9c00f02c6 0x177a150c5a70542 0x18c18bc5cd053a 0x1dbc11081f30542) (w 0x1564429800f02c6 0x1f344348469003e 0x1c94507872b0dce 0xa0f9ce21165a))) (q (q (w 0x74c02d878b0116 0xb6c4c3817902fa 0x32418b806305ae 0x884150830105fa) (w 0x3c0b1801f0ede 0x11a40f98b0b10a6 0x1f3443488550fda 0x1cac369869b0dce)) (q (w 0x1c94507871f13da 0x214a001ce21165a 0xdcc1dd86551aca 0x283c43484690006) (w 0x20147108b2d0e4a 0x31fc28b82088007 0x3b0c3c589871916 0x6ec0da81b910a6)))))) (q (q (q (q (q (w 0xaac3e68003035e 0x20141e0885710be 0xe02a80e50a66 0xd540fa80590529) (w 0xbf407c835906b6 0x884150826d0602 0x58c00f8ec31036 0x3c19f8347068a)) (q (w 0x1a6c369877510fa 0x2cb439586e7135a 0xc4c322889d01f6 0x16e1a38ec280b3) (w 0x1640dd81b510fa 0x1f8c40280030ede 0x388429982ab1546 0x39432288d11c4e))) (q (q (w 0xe7473b87a080b3 0xd14761881b037e 0x12a2031c33f068e 0x2142e2408b826e) (w 0x6441b982811b0e 0x7c15282210116 0x58c0ad804d00fa 0xcec1a087a11036)) (q (w 0x21f406781c30692 0xc4c71081af00c6 0xc4c2654063900a 0x3d40ad8a2e81f3) (w 0x58c00f82210602 0x1b4c07c887d001e 0x38840318b2d0e56 0x1dbc40283130c8a)))) (q (q (q (w 0xfa41f385330aca 0x18e072805900aa 0x7c0ef846d19e5 0x371c53d87a111da) (w 0x23447108a95010e 0x18c02c850b07ce 0x148c28f876f0c8a 0x16fc30140f981ca)) (q (w 0x15408980f90ee2 0x2a2a07cc51f00b2 0x125454a8a7f0336 0x77c2368cf3010e) (w 0x371c3d0801f054e 0x19144688e210226 0x164031850b07ce 0x3e607c80e50ede))) (q (q (w 0xfd420388e7010d 0x1e840ef87d482f3 0x386c36e8dc713da 0x21f4761801f0366) (w 0x3e40b1800f0676 0x152c28587e302f2 0x394710811300c6 0x16402a83130c8a)) (q (w 0x21c27f817880ab 0x1c7c4f68a6508ba 0x44c0428469165a 0x315459540599c42) (w 0x2cb439586e7076e 0x1dba031cdd110a6 0x14cc155806300b2 0x15442f8e271c42))))) (q (q (q (q (w 0xc18980e5100a 0xc0424a8a1080b3 0x1dbc2038221010e 0xfd40078163003e) (w 0x27b4585845d10a6 0x1cac38f86e70da6 0x21a40898469165a 0x3e6710808500c7)) (q (w 0x74c1108e470355 0x77c00f878b0ede 0x2c2c429800f02c6 0x2cb439586e70da6) (w 0x1643e680f900c6 0x1544348e210a66 0xc18980e5100a 0x6d402d885280b3))) (q (q (w 0x204c72c405b8376 0xcfc1a383451cea 0x1712031c05b0f9a 0x41414087ef012a) (w 0x1f40a381910216 0x1e2c72c804d0116 0x70c28883490682 0x56c0318853019e)) (q (w 0x6bc02d87cd0556 0x15442f8e2700b2 0xe00180e5100a 0x214a026c14f0fa9) (w 0x33cc03c8163001e 0x21c0a7876f0faa 0x1fb407d811314fe 0x11b400f82a70f9a)))) (q (q (q (w 0x214c03c804c80b3 0x1fb407d805903ae 0x11b400f82a70f9a 0x1e2c0ef8dc70f16) (w 0x2a742a58e211b8e 0x389c0018aa30a8e 0xe02a885f01ca 0x3962026c46910c5)) (q (w 0x15610a820f0426 0x118422b807f0de5 0x6aa02dc5d5085e 0x18e0d7810b004e) (w 0x1f8c3ee8359128d 0x6ec4d382210f9a 0xd1c19d865b02c6 0x7c03181450626))) (q (q (w 0x1b4c38f8573035e 0x130414387191342 0x81c085805b080e 0x11fc0ad816d01e6) (w 0xc2938c1b0a5a 0x140c043850909ae 0x10bc3b7850f100a 0x16e02a8e2716de)) (q (w 0x15cc0d7815b0089 0x2dac23489a10e3e 0x81203ec0870ede 0x389c710807d02da) (w 0x11fc2968c1b0692 0x1f6001842f0a4e 0x3962045cad104f5 0x140c26b805b00fa)))))))) (q (q (q (q (q (q (q (w 0x389c5b7850f100a 0x16c431d405b80aa 0x14440898613041a 0x4f202dc05b0682) (w 0x58a03ec61316da 0x1c546bf8927090a 0x1dbc2d08b6b0c76 0x11fc03e858304f6)) (q (w 0xf9c1f6851516ee 0x12f4108861309ae 0x1d1a072c11300b6 0x11ac01f823b0d0e) (w 0x32c42b9813307ee 0x18ec1838313019e 0x167c2d0821d044a 0x1a54493871f00ae))) (q (q (w 0x202c38c87151342 0x135c07d862501fa 0x101c3b786131d86 0x39454e880500b6) (w 0x1f42c18e2700aa 0x11fc045403f8226 0xfc0b18b7f1afe 0x184c26b807d0b06)) (q (w 0x36e201fc1130422 0x38143c081b30776 0xc0ef8a6f02b6 0x385a02bc0551c4e) (w 0x1fc6df878d0336 0x11842bf8457035e 0x3c02b845d179e 0x2d4421785051d86)))) (q (q (q (w 0x175438c86e7080e 0x1c54382801f1c42 0x135c5bb847f16d6 0x15402d8a9d0ede) (w 0x19f203fc0031c4e 0xc042d3873505b2 0x34240fb85850606 0x58c07e869d0442)) (q (w 0x9b4710801f00fe 0x1b4c76180fb0bc6 0x2dac38a89270e32 0x2a745bb847f0ede) (w 0x389c02a805b09ae 0x74c536407f8226 0x1184149857f00ae 0x1be433e8bf1053a))) (q (q (w 0x1ccc39a82d91c42 0x7dc2c283030602 0x44c2f1869d0442 0x2d442b380fb0006) (w 0x3b0c00f80fd086a 0x1b4c4d686e70a0a 0x1c5449387050e32 0x2a745bb847f16d6)) (q (w 0x389c02a805b09ae 0x15e01f8e59046a 0x5b4643822d1c01 0x396402b81630672) (w 0xfc3b7840700fe 0x2a745bb8b5101be 0x1a0201fce2700aa 0xfc28a84911736))))) (q (q (q (q (w 0x44c001805b097a 0x33c1998b32807f 0x142c40284d7001e 0x15e01f805b029e) (w 0x202c11085831a3d 0x5a402b8163189a 0x53c293852b0856 0xfc28588050ede)) (q (w 0x16c76181130006 0x1c145d08e2080af 0x300202dcb6b0e2a 0x32c453281af010a) (w 0x5b470a8e2108d2 0x16c215852d02b6 0x2684382871f195e 0x15c23f8b6b0e2a))) (q (q (w 0x107421283e709ae 0x1dbc001850b100a 0x1d4a01fc01f007e 0x44c01f80870166) (w 0xfe02a8e270006 0x312c06b81ff0c05 0x2d7421984cf0a56 0x53202bc753092a)) (q (w 0x3da02dc04702fe 0x201203fcec3019e 0x1164230857b0666 0x22e215803f0006) (w 0x1fe402842b00fd 0x3c4088833b00b5 0x2014199807e80b7 0x389c01f8057010e)))) (q (q (q (w 0xea03fc1130006 0x35cc3b88305033a 0x15ec2be8421082a 0x3c001803f00fe) (w 0x15c203808680ff 0x44c0018e27007e 0x7f402d807f0167 0x180c62683f30c26)) (q (w 0x1542df86810bf6 0x10bc0898e27007e 0x1fe001852b0866 0x14ac03f85bf1069) (w 0x31e203fc1130006 0x7c6df8e15010a 0x3c6e381ad0af6 0x138c0958163100a))) (q (q (w 0x130407a80fd0252 0x1c0c347899f098e 0x15c043808b0e12 0x149423f8003007e) (w 0x1fc24883f30166 0x1542178e270226 0x168434240cf9d86 0xcec31f830f0ede)) (q (w 0x34243b740df807e 0xfc02b80870b42 0x39608980031c4e 0xadc14982a510a5) (w 0x16ac11085a70cfa 0x23c149823f0b52 0x1cd435086790e82 0xf4c2c282fd0e66)))))) (q (q (q (q (q (w 0x3424110826d03ee 0xd243b78e590d3a 0x18e431f86130626 0x3fc080801f01ca) (w 0x131c07a80df02c6 0x26b4369899f151e 0x33c04587090e06 0x14941f9840b0166)) (q (w 0x189403f847f0922 0x21c02a80fb0bc6 0xc713803f00ae 0x1f8a03fc42f0226) (w 0x2c6a045c7cd0c8a 0x11fc04584c1036a 0x138c296852702b6 0x15c04388050666))) (q (q (w 0x44c0018e27007e 0x131a067cec300fe 0x23b405084c10256 0x1c0c0eb868f133e) (w 0x38540ef87d50e12 0x11fc2488ce11c42 0x15f42938461035e 0x21c02a80cf0af6)) (q (w 0xc713803f00ae 0x5e4761807f0226 0x3962067c113007e 0x77c67940df8412) (w 0x2e470a88ed01cb 0x9e413e816308d2 0x7c135805b100a 0x99c03e857b1c42)))) (q (q (q (w 0xb41f38419082a 0x21c02a84050066 0x33c713803f00ae 0x149c2488c1b0a5a) (w 0x1dbc089800300fe 0x214085803a805b 0x20142d084690056 0x21c02a857b04a2)) (q (w 0x33c713803f00ae 0xc03f85270922 0x2e63b782210226 0x56c01d819d0305) (w 0x58c11780b90216 0x1541f3804700b6 0x14b460d80cf007e 0xc03f85270922))) (q (q (w 0x104201dc01f0226 0xfcc22b8c7f181e 0x9ac105827d0076 0x1542db807d1c42) (w 0x12440678e27007e 0x44c001807f0a4e 0xfc31e402d805a 0xc03f85270be6)) (q (w 0x1704016403b8226 0x10c0e68146805b 0x10dc1e786ae808f 0x11ac2b880b988b2) (w 0x20142c784df09b2 0x3cc0238e15181e 0x130426380f502b6 0x3ec383871712de))))) (q (q (q (q (w 0x389c01f8057010e 0x11fc60d852d0166 0xc03f85270922 0x33c1a383410226) (w 0x2cc39e84848167 0x21c01d833b02c6 0x33c713803f00ae 0x44c00185830ede)) (q (w 0x34244a68b388077 0x58c22a85a1100a 0xd242d685d70c7e 0xfc02b80870416) (w 0x33c08980031c4e 0x2ce71085c90ede 0x1bcc072c2a701c9 0x303c63f8e1501e3))) (q (q (w 0x17541f9805b02c6 0x1f471080b31cb2 0xb401d85c7003e 0xfc02b808700aa) (w 0x14b460d80cf1c4e 0xc03f85270922 0x37a016c76f0226 0x389c0168205040e)) (q (w 0x5b4001807f1836 0xb603f80030a5a 0xe9c1b185b918f9 0x37dc17783450672) (w 0xc0898b71041a 0x16cc74a403b805a 0x2dbc3808a9d0076 0x183c172899b04aa)))) (q (q (q (w 0x44c0168b710ba2 0x544204403b8006 0xec65282f10326 0xb41778df71336) (w 0x234a001c1130006 0xb9c658402d99e6 0xfe0e28b2a8077 0x15bc2b984670a69)) (q (w 0x1384073808680b7 0x168c0f7407d89ae 0x2ce1cd8b6280ff 0x33e3c48cf30f31) (w 0x21ea06fc70908b9 0x3ce43b8875102e 0x212c3c4808d179d 0xf413940f79092))) (q (q (w 0x376c05087d50b42 0x11b4507868b0e0a 0xbcc0a3403d855a 0x13c30540f9829a) (w 0x183c12a404f8562 0x3c1d08ac281f7 0x44e07d8ca48223 0x2ff2094c2a50bbd)) (q (w 0xbd4483412b8a92 0x5366e783b68267 0x1f0c3cf84131175 0x226c0d981b70376) (w 0x70c3cf414f919a 0xbcc1a841519176 0x3c40f80e3027e 0x2c3408b8311048e))))))) (q (q (q (q (q (q (w 0xdb4163827081c7 0xcfc51b413f86d6 0x5f607f8dba82f3 0x26844c9853f0985) (w 0x60e590898a82ff 0x32920c9c40f0b9d 0x272c07d859305e2 0x6ec3d7419d9bee)) (q (w 0x1f5a0f7c7a30f6e 0xda42bd41f38366 0x21c4436887d12aa 0x8be5db8a9a83eb) (w 0x255211dc2650ff5 0x192c4da8af9020e 0x62c15e8c471abe 0x21cc53989d306e2))) (q (q (w 0x4840d3888110da 0x62e4a1806d0062 0x359c654806d0fe5 0xdb434b82890286) (w 0xb044398d5f04ca 0x7b42e4815e8287 0x252c0fa856719ba 0xfc443b8dbf07e6)) (q (w 0x1ebc321887d15da 0x50c19c833710f6 0x21e40d3886d10e6 0x7c18783111102) (w 0x4841148cc30f1a 0xa246b341439286 0x1ac036818b081a 0x50c09088811286)))) (q (q (q (w 0xb2411d837082bf 0xc40af87f31222 0x50e4a188730286 0x16220afcb4910ed) (w 0x327c545849517ae 0x21bc5e184c68317 0x56c2988a8b08fe 0x1c7c2b881af0b1e)) (q (w 0x117438189ed133e 0x11ac29980850316 0x12a20c5c8710f1a 0x21f432289cd005e) (w 0x6fc2c787af0aaa 0x10ac03686c5035e 0x14cc042878d0316 0x2c54301418b90e2))) (q (q (w 0x2c6443b41f59282 0x3646d5886f09c2 0x1ce434e422990e6 0x36aa0afc86f02be) (w 0x21d40af823b91fa 0x38c41d86030b06 0x7d4001887b0452 0x7c24d85310856)) (q (w 0x25c04a87f30b12 0x21443688730316 0x8ea071c8710a66 0x2204001415f90e6) (w 0x39403f883b10f6 0x1e3443b8dbf08da 0x7c017809710ea 0x1524071418b810a))))) (q (q (q (q (w 0x62e0c5886e8453 0x2f5c2c48cd502bd 0xa242e3415f892a 0x63c20685f9188e) (w 0x152c43e864510a6 0x14c429680e30452 0x3932071c06b00da 0x126c29581f50452)) (q (w 0x21b40c580e30fe6 0x1fc43a40e382be 0x21ec43b8dbf08da 0x25c001801f0f1a) (w 0x21bc071858902de 0x2a8a071c08502be 0xbbc0ce415f871e 0x6761c38e368317))) (q (q (w 0x33b2114c3871851 0x27411487731572 0x57c3cc409d8c1e 0x223c0d981b70f7a) (w 0x1bbc13042299182 0x18421685e10df6 0x86c2e58699141e 0x1b7c371807908b6)) (q (w 0x156404689e90f8e 0x236420587990706 0x15142a48aa319c2 0x223c45f84610452) (w 0x14cc42488091182 0x1e62030c625054a 0x1e6210dc08d1b8e 0x1564371803d03aa)))) (q (q (q (w 0x1f6c46c8581035e 0x23044478a9d0436 0x5bc3108370807b 0x18e412d864500b2) (w 0x338420f8a3d0f32 0xf42bc822900c2 0x23641c18545054a 0x86c2a587db0a92)) (q (w 0x223c5518547153a 0x2caa01ec8d31182 0x51a02cc15b1b6e 0x190c3d040618956) (w 0x235c38988b4828f 0x2aec3db421b914e 0x8ee239830a8453 0x27d2030c4b100c1))) (q (q (w 0x243449c423f854a 0xe9a128c32b09ce 0x160212ac669184e 0x1cba130c5931426) (w 0xdb41dd42678a2e 0x1d341b6426b86e6 0x12542958c4d14fa 0x9ce3568a2484db)) (q (w 0x9ee0ab80950349 0x25b213ec10f0b51 0xa061f484f5091a 0x22d213dc1c704f5) (w 0x7446a142879d1e 0xaae0e48cba8543 0x22ea160c92f1601 0xb5e42187b71252)))))) (q (q (q (q (q (w 0xb663af86fd0911 0x39c419e83891c31 0x5ac38e42db801e 0xb960d581a9023e) (w 0x684017846f0e39 0x75c63182e50ed6 0x75c62141a1801e 0x3406c8caa85cb)) (q (w 0x90c45c42e7800e 0x25bc29682e50a66 0x1c35e842b16b2 0x332415382911b52) (w 0x225c3ce8d631bfa 0x5bc237883311b6 0x69a172c0b1001e 0x5bc0078c4313f6))) (q (q (w 0x1c12d8c5c85df 0x5bc2378cc905ca 0x225c17781d3001e 0xbbe270884485cb) (w 0x6a473c810f0155 0x28e2178c1cf0b52 0x6ac013815905b6 0xbc40b5871d1cf2)) (q (w 0x90a16dc1cf1392 0x13a178c2a713b6 0x1514017809919c2 0x29840d381a90d52) (w 0x27040c7816f1622 0x3c44b88c9173a 0x6840eb8acf05ca 0x30c33b42fd85b6)))) (q (q (q (w 0xa4409882ff053a 0xf7c4d686950da6 0x8d4422853d0e56 0xdc435488e304b6) (w 0x5bc58887df13aa 0xbf445c84f1173a 0x3c42688e10642 0xb6c3e082e506a6)) (q (w 0x2cfc3ce40c39066 0xd1429e822105e2 0x275435488e311aa 0x2e740b78b110fbe) (w 0x2a7211ac00f109a 0x2a8a14ec57d1612 0x225c4648041183e 0xbc60eb85810afa))) (q (q (w 0x68417884cd1539 0x232406182351172 0x20cc46d82e5112e 0x19346cb88e28187) (w 0xa2c48d85c90c0a 0x74c3ce82a708e6 0x238419084f117fe 0x22ac0d088b9046a)) (q (w 0x213406180f501fa 0xb6c3e082e5001e 0x30e058883311b6 0x5bc0d481d31bf9) (w 0x30e0618833010a 0x35f20d0c2f30321 0x353446d42358a1e 0x15cc391890b0c62))))) (q (q (q (q (w 0x3a943e084f10642 0x3c42681d3039e 0x30c00188e10162 0x359c0b683be85b7) (w 0x3adc0228e630e3a 0x322c73883c50736 0x38ac001861d0092 0x2c419688d485cb)) (q (w 0x17d417287c111b6 0xc470861d05b6 0x30c007884d1c56 0x12ac2da852685b7) (w 0x2b7415c857d0cca 0x38ac00184a10d8e 0xb6c45c88971192 0xb6c45c81d70186))) (q (q (w 0x7040c488328187 0x13c406188790656 0x192216dc7c111b6 0x195413a82e58cfa) (w 0x36e419383231c0e 0x20cc46388111272 0x236c06188790382 0xbc600183530dce)) (q (w 0x704178872b1c5d 0x238406188790f82 0x278c03942f185b6 0x195c4718bfd006a) (w 0xd7429988c906e6 0x9bc17240738006 0x1cc4bd8a290ca6 0xc9c191835d0432)))) (q (q (q (w 0x70446388110626 0x21e4152800306a6 0x2ea172c8330186 0x2ff46588a2109ae) (w 0x238c2d0896f182e 0x24e40a68bcb0dca 0x20cc0618879054a 0x21e40e082e508d2)) (q (w 0x236c00185330186 0x13ac277869e85cb 0x33d4658814d087e 0x704463889508d2) (w 0x20cc0618879054a 0x1b8c3728a0f12de 0x213418d88db150e 0xbc4001835305ca))) (q (q (w 0x70441982db11c2 0x53606188790f82 0x359c2e4812911b5 0xa4422d825b0856) (w 0x1b8c48b89ed141e 0x21e41518a170dba 0xe9216dc8330186 0x1afc2d0863f0112)) (q (w 0xc1ae88db0432 0x238441988971192 0xc4c18d832b109a 0x53445c8dfd05b6) (w 0x1e740de88330546 0x22606188790f82 0x2260448d6311b5 0x145c6278b970e39))))))))) (q (q (q (q (q (q (q (q (w 0xe041d4852a85b7 0x2e440d3884d01b6 0x20cc152889702d2 0xb9606188790162) (w 0x38ac67085190199 0x6a4014816f1802 0x39a438e8b2b0356 0x145c16d84cd05ca)) (q (w 0x22444b88c903aa 0x30c43c883311b6 0x1c7216dc14d1172 0x7543538ecf0a2e) (w 0xb6c189831b109a 0x1f040a688b90112 0x1332044c0c310f2 0x2e0a0a6cb2109fa))) (q (q (w 0x2aac6fe82a116b2 0xe3c0e88af302de 0x22444b88c91546 0x21e446d82a50162) (w 0x303c71588330186 0x232444b8089029a 0x225c044814d1316 0x1384262414d9192)) (q (w 0x145c23a42db87f6 0xb9604481cd18fe 0x21943ef81c51b99 0x225c1b983770706) (w 0xbc604480c310f2 0x36544e4805912b5 0x2240e2864510ca 0xa8c45283b485fb)))) (q (q (q (w 0x2c441982e50f3a 0x14f417880c310f2 0x53445c82fd0fbe 0x103c00d8bee85e3) (w 0x1784572843f094e 0x236c23987c70486 0x1b8c3728a0f12de 0xb943ce82a3076a)) (q (w 0x49c41988c7112a 0x53405888b90112 0xbf617880c310f2 0x178425382750325) (w 0x1d6c1218ae50252 0x64e23982a30e56 0x135c314863f11c1 0x64c3738a170626))) (q (q (w 0x22e417882fd11b6 0x21e40a680b1112a 0xb943ce88330186 0x10fc49a42438b42) (w 0x2044121828b04ea 0x90416f82a3118e 0x236c0c986e7142e 0x225445c82f105fa)) (q (w 0x30c43c814d0162 0x90e172879d1066 0x19241a9804913fd 0x283c09482750cfa) (w 0x90412185710e4a 0xb7c23988c71022 0x236c0c986e7142e 0x2c444a88b905e2))))) (q (q (q (q (w 0x20cc0618879029a 0x90617e82e50f3a 0xf740868dfd1c2d 0x1e7415180b10112) (w 0x1b9c41980c310f2 0x186c0b789888113 0x22433480730006 0xc4c12087790a66)) (q (w 0x11cc0c986e7142e 0x2c445c889511b6 0x238c17e8373029a 0xb943ce82a305e2) (w 0x1ce41980c310f2 0x19aa044c43d1269 0xc8418040b18b7a 0x53627387fe8187))) (q (q (w 0xa0c9c33b0619 0x4216424186a6 0x1a8c37b84010042 0x14ec39389c30d5e) (w 0x15cc2b884ed09d2 0x1b944f68a0f12de 0x623486dd0dc6 0x50a010c1e91225)) (q (w 0x1f520f4c00f1936 0x65c0d442438582 0x1eec3d98b98832f 0x1eec15c8de48517) (w 0x13cc27c828b0f66 0x2bac0d6428b89f6 0x26e632809b02de 0x6b404d8ca90f4d)))) (q (q (q (w 0x26e632828b02de 0x7545cb8c630f4d 0x392204dc09b0efe 0xa4c35c837112f2) (w 0xb7e5458c108583 0x69c036806b0242 0x26c0b5800d0352 0x385c384877c85cb)) (q (w 0x67c035846d05be 0x1ebc152808500da 0x67e0d7816b001a 0x116a178c00d05bd) (w 0x10ac236808d00f2 0xa943dc87a505e2 0x9a43d187bf0f5e 0xb940e5819f19fe))) (q (q (w 0x140b58ae30efe 0x1efc14587a90136 0x26c4b48e848137 0xb966d78aa2833f) (w 0x1c220cfc16d033d 0x69c3be81af1c2e 0x2ba474242f18242 0xa2c04d819f18ca)) (q (w 0x3b0c2a480568137 0x67e742828b0f66 0x1ecc3dd82e51bc9 0xa2c0eb85810afa) (w 0xa3415442fd8136 0x15f42c082fd071a 0xa2c3d987bb03ae 0x1e9a0cfc19f0136)))))) (q (q (q (q (q (w 0xa2e6a88b971976 0x36f213dcc8304f5 0x1ca146cecf1a76 0x7d476142a986c6) (w 0x1f143d9864300e6 0x1643d380db063e 0x69c48c828d04f6 0xeb40f7815b035e)) (q (w 0xeb448c81ef0516 0x15544ab41ef835e 0x9ee62b807283eb 0x1b40fa8a8b1bc9) (w 0x37440ad87a700ca 0x7bc3d78059189e 0x313c3d341f5835e 0x7d46d08517172e))) (q (q (w 0x22b20fac7b7035e 0x3402145c00f04ca 0x3c4a882790c1e 0x5bc09f4279871a) (w 0xa2c1c689c7039e 0x4fc13c8446827f 0x27209fc38d0516 0x3c66683630b76)) (q (w 0x27609f838d138e 0x2f1213cc38d1621 0x3c60c80b50b7a 0x3b22145c38d1b2e) (w 0xba467383c503a6 0x365c13c828b041a 0xd9c1734279871a 0x9c40e98b111542)))) (q (q (q (w 0x3c13c861b1832 0x27604e838d138e 0x1e5445b80f11169 0x39445b40f19086) (w 0x20a445a88430f2a 0x3c47542718de6 0x8e302802284f3 0x2741c681d704f1)) (q (w 0xc642db8ca08517 0x7ac146c3c51586 0x2741c6800f0516 0xe34007828c8517) (w 0x168c16b428d813a 0x22ec38888b5116e 0x1efc07e884a85af 0x1dfc4df87bc85cf))) (q (q (w 0x26fc3c442fd8f86 0xbf407e884f1092 0x8c594430585ce 0x212446b87f90dae) (w 0x2c7473783fb05fa 0x1c8c507890b060a 0x74c37985730e4a 0x3c00c801f05ae)) (q (w 0x27414681af1a1a 0x11ac58e40238516 0x327423e409d87f6 0x5fc38f428b82de) (w 0xf12146c91b0ae6 0x4fc0118757039e 0xbc04c4023871a 0x29ec6e48c83027f))))) (q (q (q (q (w 0x23401642fd801e 0x6b2016c84b0f36 0x37453d43058cc2 0xc1e0078771129e) (w 0x1ca185c5490a55 0x15244c843178c06 0x160c2f883168633 0x1b5414e432788fe)) (q (w 0x3422199c1eb105e 0x1ca19fc3fb08f2 0xba4588434192ba 0x2aaa174c387078a) (w 0x3a221a2c3b90d1a 0x49462580db0c06 0x2b8c15880971aba 0xbf453b81a70352))) (q (q (w 0x3921a4c00f02de 0xe241a440e588da 0xba40938345078a 0xd160f787ae85d3) (w 0xd2604681d30f15 0x1ca1a8c1790005 0xb0c0394355892a 0xb1e16380728587)) (q (w 0x1ca1b1c61700e5 0x180403943678bfe 0xe062f1861e86ef 0x1ca1c7c94100e5) (w 0x17cc03943a58bf2 0xb4e2f182d2874f 0x1ca1d4c60f00e5 0x178c24e43ad8922)))) (q (q (q (w 0xefe24d80728773 0x1ca1e0c49900e5 0xb2c03943dd8bee 0xb3e16780728597) (w 0x1ca166c2cd00e5 0x178c2c343e19516 0xffe2f18a5a87d7 0x1ca200c5e31589)) (q (w 0x2e24039440595e2 0x102e5b880728813 0x1ca20acacb00e5 0x178c5e844199726) (w 0x107e5868072883b 0x1ca211c7f700e5 0x178c170442591ce 0x109e2f18c1c85c3))) (q (q (w 0x1332216c69100e5 0x178c15c44358bc6 0x10de2f18bdc8573 0x209221ccbed00e5) (w 0x1d44039443d8bc6 0x114e62c8072887f 0x317209ec13d00e5 0x178c15e44558bc6)) (q (w 0x115e66d8072857b 0x1ca22ec5e3198d 0x3564039446593ce 0x11e6671807288eb) (w 0x1ca073c0e700e5 0x35b4039448394fa 0x12365938072890b 0x1ca248c80700e5))))))) (q (q (q (q (q (q (w 0x370c0394495999a 0x126e58b80728933 0x1ca24ecc4d00e5 0x2de403944cd9b06) (w 0x13a66d5807289bb 0x31a275c5e31acd 0x37dc03940c78bc6 0x13d64e5807289df)) (q (w 0x1872284c5e31831 0x178c71545158bc6 0x148e54c80728a33 0x1ca292ca7f00e5) (w 0x178c05545359412 0x45608a80728157 0x1962243c5e3090d 0x178c531453f8bc6))) (q (q (w 0x161e41a80728af3 0x2d622cec75300e5 0x2b2403945a58bc6 0x16ae63480728b4f) (w 0x18222d6c6ab00e5 0x258403945b18bc6 0x171655c80728b6f 0x1ca2e5c5e31b09)) (q (w 0x26ac03945cd95aa 0x12862f184a08bab 0x142237c5e308dd 0x220403940518bc6) (w 0x176e45080728baf 0x1b1a2efc5e31821 0x12b403945ed8bc6 0x17be3858072895b)))) (q (q (q (w 0x1ca2f8c84100e5 0x178c45645f393a2 0x17de34080728beb 0x1ba23ec5e308f9) (w 0x44c039406f8bc6 0x15e02b80728227 0x1ca2fcc83100e5 0x178c02440fb81f6)) (q (w 0x1f603e80728093 0x19fa1dec3bd00e5 0x178c3a545fb8bc6 0x6760ce80728bff) (w 0x1ca071c0e300e5 0x62c039427384e6 0x180631380728317 0x2d2301cae900e5))) (q (q (w 0xa0403940b58bc6 0x9b613680728503 0x1ca16ac2d500e5 0x178c14542e585ca) (w 0x1ce71980728517 0x24ca0afc15f03cd 0x24ec43141e784de 0x7760ee884a84df)) (q (w 0x11022f1ce831179 0x11a45994441972e 0xafe11c82be8c13 0x1544305c64310a1) (w 0x183e423883f0e02 0x132e41d8a3f0995 0x168c18988f51c15 0x132c1c688490402))))) (q (q (q (q (w 0x242c4da85011096 0x135c299856f0e46 0x211c6a78843109e 0x17ac3c444cb907e) (w 0x6ec0dc87ab1076 0x210c26581af036a 0x20fc423864b1a9e 0x132e3e5860f0c16)) (q (w 0x211c41f84270e01 0xae4305460f8c16 0x20fc42384f909e6 0xa5c0ee460b8c1e) (w 0xffc2e482f519ce 0x21445408b430c0a 0x77642784d70c86 0x20ec0dd89251095))) (q (q (w 0x2124305884303ba 0x132c00f860f109e 0xae20eec7cb09ae 0xae61f683e709f6) (w 0x212a0eec1dd0535 0x33a21ffc4d71962 0x20ec42584690ed2 0x191c50788390046)) (q (w 0xffc39587250dce 0x26a21ffc53303ba 0x132e63f8c8b0a2e 0x6d40dc87ab0f12) (w 0x1f2c1ff81af0c17 0x774011829a87ff 0x27741b9828a8c1f 0x1e2436282ad0856)))) (q (q (q (w 0x6b40e680851096 0x172c0b78239034e 0x183c41d81bb0536 0x135c0ee83ff0f96) (w 0x11fc2158bc48517 0xa2c424850d1742 0x1c7c4d089ed0536 0x20ec0dd884b0ade)) (q (w 0x641ff87cb0c1e 0x1e22145c4d703ba 0x12ac17043ff8826 0x16f463b42e18a4e) (w 0x10dc25583b901c2 0xa6c21a8a9d1486 0x1524170883f108e 0x7760ee828b1086))) (q (q (w 0xa2e0eb81d1147d 0x10de1f9844f1115 0x12dc64181651875 0x69c21b83ed09e6) (w 0x152c06a857f1842 0x36c20b2c1cb02b6 0x70441d8e8b186a 0x113e2aa87ca87db)) (q (w 0x152442144b7836a 0x12de3d584b70c1f 0x30e41e2839b1a4d 0x183a309ce7f187a) (w 0x6bc30987890372 0xffc421460f896e 0x20fc42381bb036e 0xffc307883a87ff)))))) (q (q (q (q (q (w 0x8e2227c44f096e 0x6960d280b700f6 0x25c5b480eb1351 0x29e0d480a7012a) (w 0x29e0538c7f16d1 0x514334824d02b9 0x6040c38239008e 0x2dc0d2807b16d2)) (q (w 0x11e0538613017a 0x11c04a8097057d 0x584077851a808f 0x11c021804b16d2) (w 0x20ea021c44f035e 0x10c3e583ff0c26 0x160c1bb4043835e 0x168c1e48b4f060e))) (q (q (w 0x17e44248d2707f6 0x106400c80230b92 0x77454b84b50956 0x29bc425884f08c2) (w 0xccc2bf80cd1612 0x6cc0da883b1086 0x6bc41f88470f96 0x11e02187ab089e)) (q (w 0x2d046d88df91a4d 0x5940f0407b8742 0x1ec41d81c11086 0x1eac227883f108e) (w 0x442021c0470086 0x32f431a82f50282 0x11e1d081e30cd2 0x1ee3d5898d1879)))) (q (q (q (w 0x1ec0df80471085 0x10c3c4844f035e 0x247c33440479682 0x29e1d08add03c6) (w 0x29c42181bf00f5 0x20fc4238b41008e 0x10c3c4844f035e 0x141c4968c7c808f)) (q (w 0x210c3d5857f0abe 0x11c41d81c3037a 0x1e2422781af108e 0x10c411c40478086) (w 0x30f428d804505da 0x303c59080b3131a 0x6dc3d588431076 0x11c3e581b10372))) (q (q (w 0x211c22780430f12 0x58a021c1af107e 0x15fc221804794e6 0x210a03dc043035e) (w 0x6bc03d80a78c16 0x6bc265407b8f96 0x10c5218a268167 0xa742be8a6f0956)) (q (w 0x210c41f81af108e 0x1f2c05987ab036a 0x2f61748162816f 0x29bc2be84f3016e) (w 0x2cc3d581b51086 0x10c0d7883f108e 0x2c8460740b78f96 0x6c40dc87ab1086))))) (q (q (q (q (w 0x20fc42380b70f12 0x29a03dc07b0f96 0x57a053c7cb035e 0x2de053883f108e) (w 0x3ae053854700f5 0x20fc42382371c11 0x6bc07580a700f6 0x151423b804e81df)) (q (w 0x28541a7804f9546 0x211c1e48ab701de 0x29c03d81af107e 0x2f2075c0eb016e) (w 0x371c27c81af0086 0x1ec41f88471546 0x3ac05b87ab014e 0x14c0568c66816f))) (q (q (w 0xd1c2c087290842 0x3722029c2350a1e 0x29c021885116ea 0x211c2a38020817b) (w 0x1e240d887ab107e 0x1f2c03d80a7016e 0xa9c03f88488043 0x213c00c884b103a)) (q (w 0x29c230808500a6 0x1ec01081af017a 0x2dc3c481b10f56 0x11344b540538f96) (w 0xcf402984bd021e 0x112c6be80ad0e52 0x6c43d580bd0042 0x20fc42380b70f12)))) (q (q (q (w 0x29c3e5807b035e 0x1eac41f815e8043 0x210c0db87890366 0x1f2c010883b0376) (w 0x2d140b14021908e 0x1bfa029c0210086 0x30f41ce81990506 0x14e01081af00a6)) (q (w 0x15fc283892d008d 0x20ec0e18843181e 0x10c0d7884700a6 0x210a029c0b30f12) (w 0x8441d81c30a96 0x14e02980b30f12 0x64403dc38b02c5 0x6bc0ab8d4100ca))) (q (q (w 0x14e01080530086 0x8402982390951 0x6bc5ba81a680a7 0x29e11c804310a2) (w 0x15f40c6836d02c5 0x1e2402181c31086 0x14c0d381390166 0x55c0d781a900d6)) (q (w 0x1ca402340ad8042 0x4dc03680ad1076 0x69c0d481350272 0x10c0d780a702ae) (w 0x594023c0530042 0x14e0108847107e 0x14c01081af06fd 0xfb403d8ac2814f)))))))) (q (q (q (q (q (w 0x6bc0df87891a4e 0x29c42181c11076 0x10c01080470f56 0x20ec1cc86fe8087) (w 0x11c3d580210382 0x2940c8407b8086 0x3524179815b1ba2 0x1ec41d87890732)) (q (w 0x6bc42181c1037e 0x10c02387ab0042 0x11e0ad8d288087 0x10c2a580530af9) (w 0x11a010c1af0042 0x211c41f80438396 0x21ec0a787e0808f 0x1ee0a8887a80a7))) (q (q (w 0x214c3e681bb10b5 0x1f4c0d987b2814b 0x2e5c3f940a790da 0x3122056ccbb1aa2) (w 0x7040f940b38232 0x2dc69e8870816f 0x15542a480b7868a 0x8c32387cc817b)) (q (w 0x313c39740eb836a 0x6bc28b80eb172e 0x3ae0da80bd0aaa 0x2f4077c02303b5) (w 0x200a09ac54901d6 0x4e65cb8517189e 0x15240d780eb026a 0x7d4011859481d7)))) (q (q (q (w 0x2f605e854901d6 0x1e543db81b10fad 0x152405e80eb9b42 0x2f5c53a40bd8aaa) (w 0x191c08785a916fa 0x3bc08785a90a42 0x93c19a40ef817a 0x6140a2814900c6)) (q (w 0x163c0d7810f0b52 0x1e5c0dc8e3e826b 0x4140b68d9e8283 0x53e0d78185028a) (w 0xee46cf806d0a61 0x53c2d481a9020a 0x11412787290966 0xe7c1cd81350282))) (q (q (w 0x2f40d783c50792 0x50209ac58f01de 0xd0c1a3833d0a2a 0x2f42c780ef026a) (w 0x192c2f540ef8a92 0x21d40dd87da826b 0x31fc3f9414f916a 0x3ca0a8c2a511da)) (q (w 0x1d3c1ca8c9512fa 0x116c12d89ed088e 0x50c23e842b1b52 0x190c0b7887d1456) (w 0xc40178085082a 0x1e3423688211b7e 0x15dc0f640f3812e 0x11f429684d3127a))))) (q (q (q (w 0x2bb46d4842b18fa 0x190c2ef887d04b6 0x38c0b781a710e6 0x36fc019802f010a) (w 0x25c3c6846d1042 0xcc079830e8067 0x1732019c02f0062 0x3ce64d81e90a7e)) (q (w 0x177c62985b710f5 0xb042d180f506e2 0x394110886f1bda 0x36fc079883b10ea) (w 0x254036806b0f1a 0x208401987f31936 0x18142414033810a 0x2124487891d0b06))) (q (q (w 0x9ca079c42507ea 0xd9c6cb866701b2 0x247431b86050b92 0x21241008a3f0b46) (w 0x2a5442580f309ee 0x20fc423855106aa 0x1c8c485871f11f2 0x213c01085330ade)) (w 0x1e7 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,53337788649276247558649678741876506653),(1,2039994),(4,1026919682631073927),(7,1581239),(9,1026919682631073939),(11,657604719695413264),(12,14362787926),(13,6510901100098929594213157218484241),(15,46),(16,12214255649),(17,139102583791803),(18,9298028296396704440335),(21,3837386685927330725902),(22,55011437959209848190402607),(25,7084391977708732424256),(26,68915671629080378624761991),(27,109413756493959),(29,34155954870290006558785568),(30,9187491980126395572271),(31,10537345166),(32,9335079445720152367264),(33,125359426650269),(34,6789163015433541066887),(35,123707273224246),(36,12483534963),(38,102261091606586),(39,310374907652194990020594129629866609574033),(40,9187428918740993122419),(41,9335169499568207233057),(42,16913309882),(43,990910679707304050),(44,10738704519),(45,1010265462141132823407404531744),(48,7859263322892843270280),(49,84121834545185),(51,118210990121095),(55,13758840947),(57,1121515066619011186),(58,26297162157928486757777430),(59,16616688715103144019930474951534026758),(60,455997149047937053395895111328681188007950),(61,9150593972439249518625),(62,6862796847897752903769),(63,36574175471421786637598734),(64,14362001441),(67,14362820694),(68,307042076661072441721976324130),(69,138550948626460),(73,139104932790485),(77,1013428126544494616),(78,31133418919791599013773329),(79,139100771729565),(82,8265006138415385100321),(83,878307490923741217),(85,963873134192189555),(86,7932964730795029831744),(88,1139531665628430507),(89,1008924524165546080),(90,950359589014364275),(91,1008911880117485601),(92,100948995705517228201410630),(93,1121523865061089449),(94,1139532211961094177),(96,12282208409),(97,11437526291493953937430),(99,626472621691947240298869104755),(102,9335079445721628819601),(103,450653698839478329900655575054),(106,123709823721629),(111,237499880882190),(113,105562713768000),(114,4169428079252425007121),(115,118761685311602),(116,139104597057709),(117,1008892088639684641),(118,1139536063003844765),(119,9335047882586253582369),(120,8264961079325340917807),(121,5132063714784442619252772405182518),(123,12323244775540838023215),(124,7969808679346279465096),(125,1139547609419292786),(129,950361788171845811),(131,136351723864161),(132,12618009843415447429145),(136,76473708544979550105477272),(137,76473745596113477034147954),(138,1139528917520367730),(141,100615851294873),(148,13577312604387119996975),(149,139103321940141),(153,139102986379445),(154,9334921798840191492241),(156,1008924524769583200),(157,8265006138415116664865),(158,1121530462801936498),(159,83022792745098),(160,54408008319310177917214753),(163,138548129718288),(166,12618117929805699014681),(167,1008911880117076001),(168,58034084702790174990802991),(169,120960037904541),(170,100615851237521),(175,1026944423118971025),(177,138550948839478),(178,68917073730254816238870680),(188,1121502422638174368),(189,34155733486830477711376413),(190,11437373171306787553299),(191,1022573837773095336522956595222),(193,9335079445720823513241),(196,34155733468816078933450784),(197,1139547609688113266),(199,12550815883),(201,1121496924475826326),(203,465519862336850895076083253387),(206,869297544567668850),(207,123709487775768),(208,56826339632434347766923404),(209,720660613043462279),(236,869297543829495962),(237,123157785501792),(239,139279),(241,1013430876934512797),(242,106114214731921),(243,91277921235013572783104045),(247,1008889883777048600),(250,1008924524231794712),(252,873790146729820294),(253,873792345753075846),(254,873796743799586950),(255,124804368777350),(257,122105197422654854925770786),(258,873791246241448070),(259,873793445264703622),(260,873797843311214726),(267,16980418785),(269,106394622720071898432667680),(271,247607957310063223079140941863),(273,13355786374),(275,76473745632148872733720770),(276,37221467107853044957138850601087918112),(277,7084401006900703232029),(279,8412728721890346549405),(280,11275657350),(281,12215181446),(285,37783101264002722077868049),(286,103366643654795),(287,279805884528870633537433624608),(288,2039867),(289,4169432573505733533710),(290,9150422813657874776121),(292,102814740168816),(293,74961665921321318558793817),(296,299615645498780756036223762457),(298,76473561092630749182853276),(299,123707608768662),(302,968389930576674995),(303,9150449853955188408377),(304,75263934278739563174346897),(305,1139544860908675226),(307,5903660745403007025180),(309,9297924710858509262909),(310,614086571727276543194449461362),(311,864793393506418749),(312,1008906381753581655),(313,614085060385566118166249226354),(315,7158178974346951868550),(316,9150454358652851781776),(317,124259243802738),(318,118210453258393),(319,12986944724889504055321),(320,136903627808882),(322,1116998272918880313),(323,1008889886260535383),(325,1117016414861140025),(326,20106906153538239719257918478580187158),(327,11142342363015744405542),(333,102266796138550),(334,616563056637863142515623067793),(336,123707340308633),(340,1139547610090487922),(341,118210453282963),(343,1135043461982658740),(345,8265105217604838694970),(348,626466576952132685461611626611),(350,134705007009907),(353,100617462112370),(355,102816485367922),(357,102816619585650),(358,100617327632498),(359,102816350888050),(360,837769598330101906),(361,819754100241612915),(362,118207097659506),(363,74961665777190732219211823),(364,4317051569790614134802),(365,12618117938603604238358),(366,6957173539756478022558477596229657),(367,64987216131165294085488786),(368,990911229396074611),(370,68917073748280761432686706),(371,819738702582046743),(375,106390084357094681826557981),(376,4381532843919691729958507725053966),(380,12323433926726932578318),(382,8301998709602763604112),(386,118211594109078),(388,14429905043),(389,139103322128538),(394,12483190886),(395,124258908258418),(396,16980385987),(399,139102315061402),(403,97863179329587),(406,36574175471427282517884953),(408,18943588268311194510422005429968306199),(415,31435871731117793959338006),(416,1139547609016713330),(418,1008911879848075288),(420,7121280970497156571151),(424,136902151151776),(426,14430134386),(430,102816686727334),(431,1360122824748253201),(433,139104664068210),(434,1139534964297400475),(435,134154512908402),(436,9335065932174034919618),(443,1099002567986659442),(444,7084252354570109820987),(445,11806208971939774726173),(446,123617277192009961460531234),(448,1117027411990839411),(450,2515266397298923014271456770277404),(455,7158178972145177116786),(465,1139514620849135674),(466,124808731189362),(467,134705409843314),(468,139104933027954),(469,76169411027718040785748122),(470,14295916658),(476,963886882650996851),(477,1135009371148263485),(478,134152969150578),(479,14161174642),(480,118211661160562),(490,14497276099),(494,134704335839346),(495,36574286124867380446691360),(496,118211057238130),(497,139104597319885),(501,1859699),(503,14832820437),(504,1139528917520498842),(507,436896997509955606),(508,102816619348115),(510,12483190896),(512,9298280537014675341427),(514,124259109388402),(515,138550948061255),(516,9298276030116244635762),(517,1139547610761887858),(518,12617998475),(520,15034097808),(521,9335079445720152088721),(522,842273746773524594),(524,1139540463198052466),(525,14497276051),(526,9335169523761758765171),(527,101167351881842),(529,124259646742642),(531,139101979762803),(532,100615851221127),(534,111063224967282),(538,123709421101171),(539,37887460534932656155899286327877910680),(540,124259378307186),(541,183624683593798),(542,75264044999737504408551539),(543,120956816351346),(544,67707778719033190731882592),(546,34156139369243293977493518),(547,12617998506),(548,15638003879),(550,557138306314228841378277933192),(552,1117015867252408409),(553,8338896697503398379634),(554,58337570698438026057629811),(555,9003029042994028437618),(558,56826413437437135541125235),(562,1139547610090455154),(567,842273196212314227),(568,827018904956652917954401984559),(570,76171477238698530483658866),(572,9298276030114096889970),(573,13577348635934797389872),(574,963881381267652723),(576,136351925076083),(577,134155586953330),(578,842274297670066290),(579,9150593984536695955545),(580,1522279351851835410),(582,1099002566443196530),(584,842274297670320242),(586,1139547610761625714),(588,138555109695602),(589,1121511768487010418),(590,8338874179505261527154),(592,123709890707571),(596,10537345174),(598,1121514514984001650),(599,36572404367797585294180384),(604,102814606057617),(605,79172353777679),(607,12322825909438941159438),(614,118208976740466),(622,76473745632148872465236082),(628,1026938922876452978),(629,129755929460851),(630,1585333595798052896),(631,1139547609687883890),(634,1139547609419415666),(635,8412692696941886718105),(644,6936818044912748806259),(646,12618392685118304739410),(649,4564077006535383658608659358941318),(650,1139547058120007795),(651,10738606219),(652,16912957555),(653,819754099772031030),(654,61056435924611024069853206),(657,8412728725738637246578),(658,1013428127148540018),(663,1139547057717338269),(666,118207567454322),(672,36574175471421784959795225),(678,139103322112160),(679,8412584595705744941216),(683,279794095952418220234122723353),(684,96718677764131256539545629),(686,12550520855),(688,299615645461810701747874029590),(692,9298167937122211668057),(693,36574175471417937675730958),(700,923348986836131955),(706,23757471843),(707,124255217016946),(708,105563519238208),(711,1008911880117420065),(713,16711983320),(714,102264782872600),(717,1072087206259336866963938205728),(718,120960709116018),(722,851280397144834163),(723,1042382087290659613793833115686),(725,107214867447922),(726,118761685409906),(728,9298280530967361290355),(731,1121512317907263602),(738,1139547606802047090),(741,117660294668403),(742,842273747041992818),(743,37480722217142522764345388),(746,1139547610090717298),(747,842273745968218226),(748,1616854395612930118),(749,6936818045460558168178),(750,1026942225639629000),(751,6899902032168378056819),(753,9298276029012705771609),(754,931039112868091517959456620582),(758,626471714997582543622920994931),(759,102816619323506),(760,842273745229897842),(761,15369388146),(762,9334894774494520754291),(763,1121520566325100658),(764,1139531664957284466),(765,15369453683),(766,34155733468828174500757526),(767,13087752307),(768,102816619257970),(769,118761685434482),(771,299615645461932312131952443417),(772,4169401058205691854880),(774,130568453148416927244681254),(776,16912375920),(778,888878731603387024313852297264),(789,1139516820207960209),(795,4169450606599229603872),(800,1121496924475957398),(815,138555109081203),(816,118211594076303),(823,14351864145614343323654),(824,123155705282656),(825,14647012050793696149510),(829,15089733908562725388294),(830,15089887040847405711394),(833,2810167),(836,9298167905237917990945),(837,3481873),(838,1597627),(839,3547409),(841,102816619585687),(842,3547417),(843,8412557571358597644445),(844,3416349),(846,13208332681419566800943),(850,1008923974476628057),(851,101167351988371),(858,2629935),(861,1585388572453380128),(864,963869287847886934),(865,1135012667535532079),(868,1589801458478759958),(869,37783396393906147640672288),(870,2548015),(873,3547447),(875,13872496542762075086873),(876,9150548930945954291766),(877,80273610948675),(883,3547457),(885,9298276040561604960416),(886,14647165200672710262850),(888,14942313105852063088706),(889,15033565265),(890,138551350943808),(896,9187505488733838868674),(898,3481935),(899,3514703),(902,80273610948710),(903,56831271426894235268499945912483201058),(904,1008906378531954727),(905,12987052816778589241376),(907,3514711),(912,7379494858986439647366),(918,80273610948720),(919,702641815480746012),(920,1116972981198831736),(923,118209782177926),(925,299616552525258930575983132742),(930,9335079434175682986131),(932,1589895470011703334),(934,136355885326525),(940,16912269371),(942,12987624786576320200736),(944,188030850195478),(947,36574286156395326617550880),(951,16912957542),(953,1026919683100868776),(954,11806208973589243494429),(955,106115422855322),(957,7896026202252887867535),(961,16913031283),(962,14161469587),(963,34155991763778151293124625),(995,34156139261156903793066016),(996,8412683683694915371161),(1002,1504264402646474766),(1010,720662262109593742),(1011,116560246309013),(1013,55012028439695832788713526),(1015,837749804301860922),(1017,864771402066083904),(1022,1121523865665069209),(1025,1008886590141939808),(1026,138553499009120),(1029,12618009843414642122777),(1031,124806851911818),(1033,106114483200145),(1037,1135006073687965820),(1039,100616052621459),(1046,9187491965288492302489),(1047,76473745596118426715701408),(1092,34155991790804699544371238),(1140,13556752467),(1143,1504264404458881094),(1147,111228259602855062919766096),(1148,3383655),(1149,100063074705447),(1150,968379483135492160),(1151,31435871654537908059422734),(1152,1117015860474355808),(1153,1117015863091576921),(1154,5608355196092069716057),(1156,12987624804168506245152),(1157,3449209),(1159,13208413754460270772294),(1160,968376736571383955),(1162,113643491678320666228826199),(1163,3383599),(1165,36574286124865180886564896),(1169,36573843430029008950460454),(1171,3481959),(1172,4464580488031405129753),(1173,7084391982655930638369),(1174,1026940026280878283),(1177,11142297321521979711530),(1180,11806425149669892284448),(1181,864776897878794299),(1183,7464798280505647068122456495882272),(1185,118209782169742),(1186,279794095989347741577211330592),(1194,995401079087431744),(1196,8412728728487013384346),(1199,15237537589268316872726),(1202,118208238657678),(1203,118208238665881),(1207,3514721),(1208,34155733486830477442932768),(1209,1445708812874547232),(1210,1508731716511252494),(1211,255041945181136770822800809998),(1212,3449143),(1213,19647258394225192691089440),(1214,1121499123834757255),(1215,8264992611671437213754),(1217,1134987379708313724),(1218,9298010295745849467036),(1222,1139531664957218976),(1224,1802435),(1225,3383607),(1226,1445722008624758840),(1227,2629943),(1228,19647073926779507122053142),(1229,16980418780),(1230,12987052816778924843040),(1231,3449175),(1232,3383639),(1233,3088727),(1234,47153494035810483368894497),(1236,819735405792378934),(1238,3547439),(1239,3247018815225808371782),(1241,9664471121),(1242,1139536064882999490),(1243,9150593984536427307062),(1245,9334921798841533825192),(1246,9150593972441799458873),(1249,14315123807345938333762),(1251,16980418748),(1255,68010010295533488610746401),(1258,1139516821147631770),(1259,102816283885707),(1263,12550586510),(1264,118761685704851),(1266,14430003350),(1268,19647258394225192422604814),(1269,100614307520609),(1270,3383631),(1271,3579064711052293046286),(1276,8412584594056007590023),(1278,837755299443515453),(1280,100616052613262),(1281,13208413754460270542886),(1282,279794095952431733781381193750),(1283,9664208945),(1285,16711983288),(1286,842274297670213779),(1287,3481969),(1291,11806208971939372072977),(1293,36574286124867380379582496),(1294,118208037339289),(1295,1116998273120780461),(1297,118761685803158),(1299,5111781296717240300404234865836184),(1300,34156139337718097458356256),(1301,102816753819802),(1302,12550668430),(1304,337592345659159381423359054185747161743498),(1305,4169401058205691543566),(1306,13872496542762679066649),(1309,61056436167810351817744416),(1310,19647258394225192691040270),(1311,1116998272919207993),(1313,14765670587),(1314,7084369463005371957271),(1316,13208332681418425950255),(1317,31435871654542306642878486),(1318,9150593955393597546551),(1319,1139535512979595432),(1320,139102985822317),(1321,849303339624973870246088081440),(1323,9335079437474352136386),(1324,118211057508499),(1326,1445686270402904086),(1328,8412728728487013654715),(1330,1504258906229702670),(1331,120960373448851),(1332,139104060407989),(1333,7121280982050149761170),(1335,8412728728488221622417),(1336,139102985756733),(1337,14765605051),(1338,1008891537675518010),(1339,1597594),(1340,1693488158186602552),(1341,123708011397270),(1346,79169199677487),(1347,96718234826095207838384153),(1348,138548666589208),(1351,3449191),(1353,118211594215559),(1354,8412710711340798935190),(1355,8412728726839155589314),(1358,9187505493132019597506),(1359,1116998273120706712),(1361,1026944424931295426),(1362,13872496542762007986201),(1365,106665245892768),(1367,1720459),(1368,1008911879848984609),(1369,100617260548230),(1370,13577348635934461534225),(1371,106115020226720),(1375,299615645461891771489036132384),(1376,3894599021803947797848626720792608),(1377,74960522106096258303393944),(1379,87971266175115),(1383,9150598488137598763160),(1385,1932106369059225632),(1387,74960559017599351705911430),(1390,123709823721632),(1391,139104060383445),(1393,123705394077835),(1398,16980222106),(1401,123707608735891),(1402,12986944727638752886809),(1405,118211594494102),(1407,118211660873787),(1409,1020120928945452853645846184016),(1410,14094540954),(1415,36574286084320138514333728),(1416,12617998514),(1417,1022428728394137754),(1418,124808664146098),(1420,4169401060405654667278),(1422,29319698144468883111936022),(1423,1116971880478531599),(1424,8412728726838417309849),(1425,120960708993171),(1426,118207768830094),(1428,1657386792527863856),(1429,10738704526),(1430,1585329197751697440),(1431,616563056268892237742038507655),(1433,3579064711052293357600),(1436,1657386792527921249),(1440,139101174431901),(1443,1139516820946133145),(1445,1139517370903298205),(1448,15101173914),(1449,1504263854031978510),(1453,837768498281513018),(1454,118761685926023),(1455,12359863512773765292057),(1456,309521583996816496009782427728),(1459,57128054056024804384047118),(1461,1540287703315832914),(1463,9187505488733100589209),(1465,9335119975917305544858),(1466,100065961025590),(1467,15101214925),(1469,100615448510550),(1474,29319845722928921377816598),(1475,702645114417717281),(1478,1121502421899804825),(1479,1508759207657734176),(1480,12282232979),(1482,115462278439051),(1483,118208238592135),(1486,106115422896285),(1487,26296534923593984359268377),(1489,1026937276897755330),(1490,123709487784078),(1491,10738647179),(1495,911200341774156197037389709401),(1496,123709354041488),(1498,4464548965583463874585),(1500,7626953570371634206016490371997718),(1502,10738581527),(1504,869295894427861136),(1506,14094516411),(1508,102816485294234),(1509,34155991687204313848217632),(1516,684626315714240545),(1517,118761685926041),(1520,15975173134247602159645),(1521,106114684625049),(1523,2908499),(1528,1504383700329660486),(1529,1802379),(1530,29319845722916825407619104),(1533,14094393483),(1537,14765482123),(1538,10268860558),(1540,1121522214183026840),(1542,1139516821147566234),(1543,123709823844505),(1545,1135043461982617789),(1546,972895730502393991),(1553,123707608768654),(1557,1008923974476701785),(1559,1139516820744831129),(1560,123709823844545),(1563,36574175471422335722389542),(1564,106115221553297),(1569,873801694353555610),(1570,1026940026146586778),(1571,9298023808193931870364),(1573,873796744135131270),(1575,14429716627),(1576,124258572648602),(1577,118211594076294),(1581,67707852650140067815456912),(1583,138554371711148),(1585,118210050654355),(1586,118207634554904),(1587,123705326944391),(1591,128107534688406),(1593,138554371571901),(1594,534854175943384603354314457224),(1595,12550815914),(1597,14161174670),(1598,16980197533),(1599,10268844167),(1601,963870386017198219),(1602,824243403734728790),(1603,873799495061913738),(1605,10738671763),(1606,1062973770430914733),(1607,10335993871),(1609,6862891440529069260833),(1610,864790096045736000),(1611,100615448510488),(1615,117660629655616),(1620,118761685377159),(1622,123705327009934),(1623,12322888965331752443921),(1624,1585329197751664672),(1625,6862891410292029530137),(1627,36574175471427282584936465),(1629,118208238690451),(1631,968374534997622918),(1632,9187505475537685807239),(1633,968374534997680271),(1634,118210855911559),(1636,7158142929604665491590),(1639,100061397180470),(1640,435806883542358030672054009992),(1641,1135031362455199883),(1643,55617118610871343442477204),(1644,1121502421899878560),(1647,279800745413397015364444094489),(1648,8412728724089973784721),(1650,139100771664029),(1653,1139547610761617589),(1657,31133049948863736691679246),(1661,13872496542763753201720),(1662,74959009283906837427200087),(1665,1117015863091470423),(1668,13208337187767973240879),(1669,14295900304),(1670,1117015867252736089),(1671,6752183951195412414550),(1672,1013425378637856907),(1676,968380584526274698),(1677,972895726676861066),(1681,10335526995),(1682,100062068351030),(1684,8412728714191080497306),(1685,68917073721255315042222240),(1686,3579082722150455705617),(1687,8412728729038313152706),(1688,67705232969259177191153689),(1689,1013428676904624273),(1690,5387097863744825712655),(1691,138546787311687),(1692,101167351849095),(1693,100616052646035),(1697,100616052621465),(1703,76472970819354333613318338),(1704,10537279627),(1705,96723215973969593341706272),(1706,103366643605651),(1707,12148154512),(1720,1121502421430042769),(1721,136903225057464),(1722,4169432570757491458065),(1723,13208413754460270772262),(1724,968375087236694151),(1725,1612345298024849446),(1728,1139513522210095258),(1732,810742502202212376),(1733,1026919682631098536),(1734,819734300173066256),(1735,837768498281513075),(1738,118210050629785),(1742,1008905284121591904),(1744,702645114417979425),(1745,54408008319310178454085665),(1746,98967590600806),(1748,2951812344557387202574),(1754,873798944500670602),(1756,11806425149670160719904),(1759,105562780344367),(1762,9150688561780017922200),(1763,123709555286161),(1764,123708011397262),(1765,11806461196059701379097),(1766,873801694353555613),(1768,12953297038),(1769,106665581437085),(1773,1657386792259166225),(1774,118211594158233),(1777,136902151151773),(1779,1135006073687965811),(1781,75263602025642968384438417),(1782,7084198299829709168678),(1784,19647258425752038678929430),(1785,1008892085954682913),(1786,15369650290),(1791,2398346971401226027025),(1792,7158165463545855164550),(1793,105559626489920),(1794,864770297587687439),(1795,34156139337732941200875552),(1800,299601136580997818180438376462),(1801,299610809352780439751368302624),(1802,138550948528144),(1803,1072111387911702669827462397966),(1805,96723363430780763346690080),(1808,16912957552),(1809,1134987379708313659),(1810,1135009370477772934),(1811,16913031354),(1814,8560262142083443318919),(1816,123314123386405014953541657),(1818,8376917447770183825685918350065698),(1820,48362715070890886598574192),(1822,74960116241692341310070841),(1826,98967590600816),(1830,138551351525440),(1831,105565599457344),(1834,108203325476538537428312111),(1835,1139535513248047272),(1840,237499880914958),(1841,111611772813446),(1843,869297544030847121),(1845,864774698855833633),(1847,7516905543),(1849,9150422813660022513722),(1855,139101174341777),(1859,9298122867041077305433),(1864,702645112270495777),(1870,968389380955103382),(1872,16913031227),(1876,138555109621880),(1878,138552827338838),(1881,118211661480048),(1884,47153715432770366409023521),(1889,138550948593688),(1893,963853890657984601),(1894,106115422855313),(1895,100616052547719),(1896,968374535937212561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576113 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a471a84a516d5 0x36427441439342 0x576229827b0b0e 0x211c0ae83551485) (w 0x39c5fd89a882c3 0xd5441f8b050e02 0x211c0ae827b059e 0x211c0b7815c8303)) (q (w 0x39c26b80f2830b 0x60420485491086 0x9b20c3c3550846 0x6040c389a9099a) (w 0x211c0ae827b059e 0x34945994181830a 0x6040b041859086 0x100c291818482c3))) (q (q (w 0x20fc01084d507ea 0x16742158355108e 0x60608f80e709ae 0xd9c20b84b51745) (w 0x35c06e84d50c06 0x14ac03881811352 0xd54423883f0b3a 0xf840b7816280e3)) (q (w 0x211c03889b50bba 0x3cc2b24181907e 0x34bc42184b302ea 0xf9c27f84d7107e) (w 0x3ce42380710302 0x15544288b611091 0x11a429980f30f96 0x135c41f8d2f1086)))) (q (q (q (w 0x13fc427884700e2 0x26a2038c84b0302 0x180c07380d702da 0x4640ff40d780e2) (w 0x58406b83e10866 0x1c6038860301ce 0x1fca06bc4a316d5 0xc4c1db40f3934a)) (q (w 0x5a40b687ee82c3 0xeec1bc887c8303 0x61e15288c4830b 0x8541898a0b1c79) (w 0x164a0c6c213041e 0x34220c8cc090a1e 0x23146d285a30c2a 0x644466801f030e))) (q (q (w 0x12343608847031a 0x206c6f380550906 0x32542cb8591042e 0x61e1098215041e) (w 0xfec042855d00e9 0x36941528cf30442 0x11fc423801f08d2 0x37d424686c1056a)) (q (w 0x379c02a84830be6 0x83c64a85970b22 0x61c4598213042a 0xfec61b4075918a) (w 0x5ec3ec418d8442 0x266c1b983a30a66 0x8541078c95138e 0xa940c388b30426))))) (q (q (q (q (w 0x83c64a8353003e 0x1d44628213042a 0x10ac63e87d882f7 0xfec01d89af0376) (w 0x92c23f84691b4a 0x17ec2418df50d82 0x164403a817b0006 0x8541078c950b2e)) (q (w 0x23140c388b30426 0x17cc0818df480eb 0x3c4dd8d8f042a 0x83c10a821300ea) (w 0x1cec3278b608207 0x92c6d283fb08d2 0x16dc12e88cd0d82 0x379c2f98df508fe))) (q (q (w 0x206c2b38075001e 0x854109820f0206 0x3d419f4103918a 0x11fc3608a7b0b46) (w 0x37d4241816f119a 0x85c6f38055027a 0x165c1078591042a 0x40c459801f0426)) (q (w 0x231403a800f108e 0x268c31840559182 0x40e50383b480eb 0x214a0bdc56911c9) (w 0xfca0c2c1850776 0x154496418780aa 0x66602a84f68323 0x26d20d2c05512b1)))) (q (q (q (w 0x15454b41dd80aa 0x7a602a8a9c83c3 0x4a0f9c0551641 0x154004401380aa) (w 0x80602a82268013 0x20ba107c0550e01 0x1545b7421380aa 0x85e02a843c842b)) (q (w 0x1dca113c0550f91 0x154622423580aa 0x8e602a8a56846f 0x3302126c05519c1) (w 0x15401a424f80aa 0x97602a8a94806b 0x13a2136c05509b9 0x154063428380aa))) (q (q (w 0xa9e02a8d8a818f 0x353a15fc0550a45 0x15455142c180aa 0x33602a80cc85d3) (w 0x1a5a176c05514dd 0x1543a242f380aa 0x3b602a80ec85eb 0x102183c0551a55)) (q (w 0x154209404180aa 0xcd602a8d288667 0x298219fc0550bd9 0x1544fc434780aa) (w 0xde602a8b2e869f 0x44a0c1c0550305 0x154117411380aa 0xdfe02a854e845f)))))) (q (q (q (q (q (w 0x57a14ec0550539 0x154172415f80aa 0xae602a82b885cb 0x5921ccc055086d) (w 0x154027416580aa 0x10e02a8042809f 0x34ba0aec05502b9 0x3f4061405580aa)) (q (w 0xcbc01a835c8187 0xc44c42118422 0x7345de87608737 0xf34524439d964a) (w 0x6cc54343a387a6 0xe7461187b10fa2 0x21404688830f1e 0x1c1c38b829311de))) (q (q (w 0x1cfc39e86e7135a 0xf3444682210746 0x208c43582a5079e 0x7542a6439d9122) (w 0xeee230878f1106 0x11843c781d50425 0x23bc22c808d1106 0xf2c1e783cd08be)) (q (w 0x2a3c1d1888c8427 0x5bc6e443ed8e06 0x117c47780851106 0x22441e783cd07da) (w 0xeea1cec39d1046 0x23bc22c889d011a 0x1cf4383864508be 0xf3c1e6888d0746)))) (q (q (q (w 0xe7442a88911046 0x11a40dd8b8e873b 0x155444187d111de 0xf3c1e685330a92) (w 0x145c5c886da8747 0x11b43c781d51d9e 0x168c47c874f0bc2 0x22341e983cd121e)) (q (w 0x20f4007886b054a 0xeaa1ddc823073a 0x1b6c108804302de 0xb2c30082130bde) (w 0xf2c39e87070006 0xeec44c8823001e 0x12421f6c39d107a 0x1b8c49c80030626))) (q (q (w 0xe7441e800f10d6 0x21540ea8a2c87e7 0x11b404286450f1e 0x84c22c845f113a) (w 0x1f440d983f30e0a 0xf2c1e783cd0086 0x2264411800f10d6 0x8641ce883d0776)) (q (w 0x16843fe87b10b3e 0x22341e683ed0b32 0x20f41dd889907a6 0x64a1f6c891073a) (w 0x1d843d8889901ea 0x26bc4cf84e309c2 0xf3447784690e06 0xe7441e83d1079e))))) (q (q (q (q (w 0xe7441e82cb10fe 0xe6a1f9c3ed1106 0xf3423489af09c2 0xfb444183d1079e) (w 0xe6e448887f07e6 0x20f41aa812118a5 0x70430443f3873a 0x39c25684d70f62)) (q (w 0x3c43583cf079a 0xfb4441839d107a 0xe6a1ffc8910736 0x22321cdc3ff07e6) (w 0x2a3c1cd8899121e 0xf3c1e688ef0e06 0x22441f6888307a6 0xfb60b785d68737))) (q (q (w 0xab4050812f076d 0xe7441e800f10d6 0x117c384868f0dce 0x2ccc44883cf079a) (w 0x6bc0e3878f08d6 0x28740d380850f62 0x4841e783cd1286 0x2860ad839d107a)) (q (w 0x117c097c0851655 0x1c543c78705038e 0xf344d784c108d6 0x28443f83d1079e) (w 0x138c06087b087a3 0x21fc1ce883d07a2 0x2242050c8830142 0x6ec1e783cd0c12)))) (q (q (q (w 0xe7441e800f10d6 0x2a3c2cf888c8183 0xf3444888ef0e06 0xc3c10c83d3079e) (w 0x22643d8810d0676 0x20f406084e109c6 0x1e43c740c1873a 0x330c54288ef08d2)) (q (w 0x250c4118891010a 0x191c42a816f0592 0x1fd444383cf079a 0x20f41cd800f10d6) (w 0x1f44060887f073a 0xa9a03cc8830142 0x2c4463b8d81072a 0x190c42a889d02de))) (q (q (w 0xc44123839b0c8e 0x21fc0908079061a 0x20f405087d10182 0x1b6a03cc883073a) (w 0x300c1b4809306f2 0xf2c1dd83a31132 0x109c184800f10d6 0x20f4321889d00f2)) (q (w 0xe6c3238855073a 0x5846b940a19122 0x6bc38481870dce 0x15ec2be82130126) (w 0x10d41d1889903d2 0xf2c321889d0776 0xa9405080790736 0x20f4007886b1122))))))) (q (q (q (q (q (q (w 0x1d9a03cc823073a 0x11a42d1803b0bce 0x10a46a887f28077 0x25f4004409382aa) (w 0x5cc13485de8143 0x190c08f89828183 0x133a109c11902c3 0x3314269424789ae)) (q (w 0x91c24b898309ae 0x14640b786430426 0x84c00680c08427 0x31cc2e340c18a32) (w 0x9a42198c5106da 0x28419b85e28427 0x10bc5a885790012 0x122c01b81871456))) (q (q (w 0x48c60a8b5d09a6 0x190c44f82131306 0x3044f0851907d6 0xde28c816f09ae) (w 0xdc2060c16f0a31 0x48c4c182690d26 0xc4c48880c10c86 0xd40fd42478a32)) (q (w 0x27a201ac26904ca 0x3c43e826b0d86 0x91c18780350432 0x190c44f83131222) (w 0x84a135c5190182 0xbcc116898307d6 0x91c187803504d6 0x190c44f83131222)))) (q (q (q (w 0x22f201ac0c10a32 0x14cc2a5837317ea 0x3c43e8c03047a 0x197c55f86108427) (w 0x3c43e842f06f2 0x84c184898311b2 0x190c44f8037006a 0xb8c1ef422d8a32)) (q (w 0xecc14f83850cbe 0x1b9c70b829906f2 0x152c45e856f0e56 0x227c32385330aa6) (w 0x3c43e88cf1032 0xc244c1812302ea 0x146401b80350426 0x14aa091c48b0c86))) (q (q (w 0x14b2109c48b07de 0x84c11685310246 0x11b417841238182 0x184436181e10f42) (w 0x21f444f8b5103aa 0x21409081a7001e 0x84e06086431286 0xa8c50b81270035)) (q (w 0x21f446787a103da 0x22f43f181af001e 0xc24661401b80f2 0xd409182130036) (w 0x250c0d38085035e 0x7c06086430242 0x2d412e8b228037 0xdc45e485df01b2))))) (q (q (q (q (w 0x5bc217801b0a32 0x3042ef40358a32 0x146401a8a590036 0x15bc2f486c8806b) (w 0x584269412387be 0x2d7424581870806 0x9a4321889f03f6 0x69a0b0c0350a32)) (q (w 0xcb429881af0992 0x66445e8a890182 0x296444f816103c2 0x214428c88d90c22) (w 0x31ba060c6430036 0x122c0c38401023e 0x30432f820f16ba 0x190c44f8a5903f6))) (q (q (w 0x30601a851904d2 0x16c20b0ca730a31 0x586060816107ce 0xf22109c1c10aad) (w 0x24cc14a8297004a 0x54c3f1422d8442 0x32c42b681b50a66 0x93c11686bd12de)) (q (w 0x2364110821310fa 0x22f4544861108d2 0xdc0b082170a06 0x99412d801b10a2) (w 0x227c52c81fb003e 0xd428c82690c86 0x179430841538182 0xdc46c8a8f1216)))) (q (q (q (w 0x1ae40a9865f0c86 0x84e11088d882c3 0x7c00d885102c2 0x84c42841618c86) (w 0x85e321801f0036 0x2340128b970f41 0x96c0b08217052a 0x227c52c81fb003e)) (q (w 0xd428c82690c86 0xf7c2f48e10804b 0x14cc45e81af010a 0x47c5a881a7035a) (w 0x96c01b816f14e6 0x227c52c81fb003e 0x30401a851904d2 0x2144012887d063a))) (q (q (w 0x54c32f86430036 0x30604b81ac804b 0x5860b78153823e 0x214400f82130049) (w 0x184200dc6430036 0x6c21580371466 0x14640b781a7035e 0x7540f08d1a804b)) (q (w 0x69c0d68025117a 0x6c0b7842f113e 0x190c28c803504d2 0x47c08c89828037) (w 0x6b4042801a804b 0xd4134816f004a 0x24e200dc6430a32 0x190c0ed80a50002)))))) (q (q (q (q (q (w 0x1f3442e80030902 0x91403c8e4f0c8e 0x393c3c58c7f03aa 0x7c1a483fd011a) (w 0x6040248003097a 0x6ac32389df191e 0x7ec2ef4025810a 0x1fba01ac16f14ee)) (q (w 0xdc201bc6470232 0x296406c82138b86 0x32fc01a417182e2 0x47c012803702e2) (w 0x39cc0914035804a 0x2f414d832103b6 0x3d42ca85330942 0x940878bf31286))) (q (q (w 0x191c001848102da 0x9601a80850036 0x300c2758663088d 0xd4219802504d2) (w 0x32ec76840258036 0x56c19a4035838e 0x6cc0e087e3117a 0x117a01bc1af113e)) (q (w 0x14c42158d3716be 0x69c472812501b6 0x56c042800300b2 0xbec44f8dd11ba6) (w 0x21f40d788af024e 0x158446f4123806e 0xc8446c8d37106e 0x49e07e800311ca)))) (q (q (q (w 0xe1c2a3804f1035 0x227c55583471d9a 0x6c445e87a1024e 0x21f409187e3036a) (w 0xde45781af006e 0x167452185bf08a5 0x227c627852505d2 0x260a027c355035e)) (q (w 0x374415582d5012a 0x7043f187a110fa 0x13c45e81b5037e 0xde17d80370036) (w 0xd5402b8b7703c1 0x48e0de8a16809f 0x1e4048808f0cdd 0x5c60e387e4824f))) (q (q (w 0x207210bc42b13dd 0x168c278832d0f0e 0x28610880a0845b 0x90a108c5bd0839) (w 0xe541b6423d8b46 0x7dc6bd8808848f 0x1a9428e41f183e2 0x93e45b84bd05ce)) (q (w 0x300c1348b7309d5 0x18441fe81730866 0x2acc1aa8a9284d7 0xa5609082cb082a) (w 0x1c6c54f822b0a85 0xdcc376830f176a 0x2ccc336846708c6 0x1efc73585b90586))))) (q (q (q (q (w 0x127c21c84b5022a 0x10ac21781870332 0x8e41fa8039116e 0x314c26b81dd057e) (w 0x19143018afb09aa 0x218c7108eb311ba 0x224c46182950006 0x1e4090800f10ee)) (q (w 0x45633089de8073 0x7044f781611365 0x13e426b87bf116e 0x10bc0c38c1500ce) (w 0x9400788770856 0xff4135889304ee 0x4542458a730072 0x45601c812107fa))) (q (q (w 0x1cac70b8161140d 0x305403384ff1212 0x15540ee88b71be6 0x21dc44985330a92) (w 0x48408a801f001e 0x224c13b80250c22 0x19e01c83fd04d6 0x19c188803113bd)) (q (w 0x456090803907fa 0xc4408a830903f1 0x48401c826b00ce 0x46414140399126) (w 0x388208ac16900cf 0x30143df41dd8616 0x39bc5a9880b010a 0x5a41df85310856)))) (q (q (q (w 0x26844f681151152 0x14ac299899d0e3e 0x237445483bf02d2 0xc4258115116e) (w 0x152474888b6822b 0x14ac6458e21063e 0x7e60d783bf02d2 0xbec0fc81dd0229)) (q (w 0x45642583bf02d2 0xd042a48107116d 0x5a429580071c42 0x4561df8115059a) (w 0x1c1c78b13062d 0xefc2988115002a 0xff408ac00d02d2 0x5a4582825c83bb))) (q (q (w 0x1c00a8c4b14ce 0x7e60ee80e1001a 0x1efc46e82151bd5 0xdcc7228b9f1c26) (w 0x184442585090bea 0xd842de86668457 0x14c458282b50456 0xc2c45b81bb0a66)) (q (w 0x184418f87dd10ee 0x6ec00f8d2d0f36 0x8c3ee88b710ee 0x22a4308831f0616) (w 0x14c4299842b03f2 0x77453382c9058a 0x1c0698c4b01c2 0x4540b4800d002a)))))))) (q (q (q (q (q (q (q (w 0x5a4109853081a7 0x27ac42541dd81a6 0x190412741f99c26 0x147c0fc88dd00a2) (w 0x1c131856706e6 0x22a406d80d3022a 0x542498187092e 0x98a028c16915da)) (q (w 0x14cc13141f98a92 0x39140fc88b700a2 0xdc41b58d8104ca 0x125c011887701a6) (w 0x454308816903ba 0x7e46f9887680a3 0x1441b889d5013e 0x45430880d302d2))) (q (q (w 0x7762e1853080a3 0x5a41b680e102d2 0x14aa0fcc16906d6 0x4540288213857a) (w 0x2d4a115c16903f2 0x96c21588fb12ea 0x31dc5398641010a 0x125c45480db18f6)) (q (w 0x124c0288381057a 0xe44722801f0456 0x7e408a8611072a 0x38410980d280a3) (w 0x4540b481f900a2 0x48a028c11507fa 0x88406140d38636 0xc1c2ad857e822b)))) (q (q (q (w 0x7e603c86728247 0x1bc2109c0790cf5 0x1e44e1422b80f2 0x98e03c866e849f) (w 0x1c3a03bc07900ed 0x1e42e7426b80f2 0x87e03c821e852b 0xcc2155c0791c61)) (q (w 0x1e402d42bd80f2 0x603c800080b7 0x159203cc0790285 0x303403683ef1b92) (w 0x13345ca852b160a 0x374c124872d06aa 0xa0a0a1c89300a2 0x13e415f42c38492))) (q (q (w 0xb3608f8a7a8593 0xb8e0b7811f0505 0xdcc6f841438286 0x111c3df8e6b056a) (w 0x50c43b810f18ee 0x212c16180f5116e 0x14439684cd0b9a 0x1cb20a1c2e30492)) (q (w 0x1441aa811f17f6 0xb2616486028587 0x50e44981430586 0x102161c00f14d5) (w 0xc640c140418632 0x24e00780928307 0x1152171c00f1585 0xc6406342f1801e))))) (q (q (q (q (w 0xbce02a8368818f 0x289a184c00f15ad 0x340cb430f801e 0xc461aa852a832f) (w 0x78a131c263049d 0xfb443441e38a96 0xb2c23a818f101e 0x176c186431f90d2)) (q (w 0xeaa186c2cb090a 0x176c4c1839302d6 0xb2c0078117023a 0xcbc19c881b07da) (w 0x25ea08bc353063e 0xdc412d801f0d86 0x8644c1837302d6 0x107c2488485061a))) (q (q (w 0x3c43e82cb022e 0x12144eb8982822f 0x45c0d782cb083e 0x308c0e088bc861b) (w 0x1ac08683ab0f8a 0xdc42eb8a2b1b6a 0x3c43e82cb113e 0x22f2186c30d022e)) (q (w 0x17c408e87c5195a 0x1f8c4c181b30376 0xc340ac816b02ce 0x45e007887d022e) (w 0x59e4578e870139 0x6ee45787c501fa 0x2e3414b8cf3106d 0x27b438f857302f6)))) (q (q (q (w 0x21442b388af14ca 0x21440dd81df001e 0x7a186c8d9001e 0x77e43e81df12ee) (w 0xc3646c88af061a 0x1c7c2b9800302f5 0x7a18fc56713da 0xc3218fc31f195e)) (q (w 0x73c0ef430d88d6 0x6ec457846b061a 0x34e450681fc8377 0x277c2e5833b0326) (w 0x9fc2b987c502f6 0x22bc44f89ed0e3e 0x277a08bc1170ace 0x11ac08b8a65010a))) (q (q (w 0x45e0dd8851115e 0x22bc23580f5063e 0x5ec08b80028327 0x64c0b3809d021a) (w 0x159c45781bb10a2 0x45e18e8bb8813b 0xdb20b3cbb10771 0x5645ce838b06fe)) (q (w 0x130c691856e82f7 0x1b7437289a112de 0x5c608281708327 0x22120ddc68d03f5) (w 0x227c2ea81070632 0xf640ff85ab0c8a 0x7ec0dd85ff0fde 0x77e18c8e268377)))))) (q (q (q (q (q (w 0x9fe3df8e6f0299 0xeda186c5490bf1 0x1b40ff431f932a 0x1646e9853102ba) (w 0xd54007815b1ba2 0x2e5c133432f989e 0x313c24c832f1b42 0x99a198c1b5035e)) (q (w 0x99e6d08b97189e 0xcba19ac1b5035e 0xcc419a80ed0b56 0x442076c00f035e) (w 0x2f4088cb410266 0x3b400d8331835e 0x3b60da81af04ce 0x1f3476681791b45))) (q (q (w 0x7620bcc1af1ae2 0x204c1538b5b02b2 0x35c40da81791bc6 0x3b412081af01da) (w 0xb4c5ce800282f3 0x1e446f18cbb065e 0x3c0d781791b42 0x159c0fa80ed037e)) (q (w 0x5e60cf87b681db 0x65a0dfccbb0881 0x6a405980650342 0x20141d08b41034e) (w 0x76407681af02b6 0x69c0d480b300d6 0x19607681af02b6 0x318c53a8ac71005)))) (q (q (q (w 0x1e52059cb9706a6 0x1943eb81b10272 0x1960768179035e 0x7fc09cc64702b9) (w 0x6bc62781978302 0x6860d78b97001e 0x4640ff81390fdd 0x19400781a114f6)) (q (w 0x346209cc1af172e 0x31dc53d81a194ee 0x318c0ecc1bb02de 0x1940d78139172e) (w 0x15fa09cc1af0a2e 0x16720fac3070a8e 0x64404582418572 0x7d468581e10aea))) (q (q (w 0xb94077808a84cf 0x6bc0fa82671862 0x51a045c13900ca 0x30c42c082e501de) (w 0x355c4c24147835e 0x9020fac279061e 0x7d416081230322 0x51c27984fb03c2)) (q (w 0x1940d7808b0362 0x22e07681790272 0x22c3c881b10fa5 0x22e09c80ed02f2) (w 0x13ec24e83310f05 0x3c1ed83d907aa 0x3b603281af1976 0x3b40f1800f02c9))))) (q (q (q (q (w 0x1f8a045c0650116 0x762076c7a10362 0xf82091c16f059a 0x48c035806d05e2) (w 0x48e631816f0352 0x22a076c64301d9 0x1960d780650246 0x262045c6cd0601)) (q (w 0x6bc4b2806905aa 0x335a091c06504fa 0x3440098be30686 0x245a0804481a3) (w 0x25940348099069e 0x51e4c6813984fa 0x1484077856304b9 0x30bc087827d028e))) (q (q (w 0x3be09181af00ca 0x1fbc168864704f5 0x4d473f80d103fe 0x3c61780ef172e) (w 0x6bc4b28069021e 0x9ea077c06504fa 0x1a406881ff03fa 0x48e16a896481a3)) (q (w 0x279413e80d112c9 0x6bc0328123021e 0x140c157836681a3 0x81c1e080dd0b5a) (w 0x2594034812301a2 0x2794077827d035e 0x1c82068c065021e 0x5240a2850100c6)))) (q (q (q (w 0x259455b83c505ee 0xcf4106810f035e 0x1132031c0d100ca 0x6c031406589fa) (w 0x47c254406381de 0x34603180970b1e 0x47c0d3802700ca 0x13f40684065835e)) (q (w 0x47c0d7806501f2 0x70c45a4065804e 0x6aa068c8750f32 0x19608f81af00ca) (w 0x2f406ec2f30af9 0x2ac400581af0036 0x2f6032809700c6 0x2e1c3c681b10f9d))) (q (q (w 0x6bc05e81aa81df 0x6bc5cb40bd823e 0x3e41648ab081f3 0x18c08f8065017a) (w 0x5942be40658016 0x2f62a5852907ae 0x1514172824d01d9 0x67c0d7857d0b02)) (q (w 0x1fca076c063014e 0x1541768d11170e 0x19407684f303c2 0x2f4053830b189e) (w 0x6bc0d3810f0242 0x1cdc0cb405580c6 0x313c032805502da 0x191c0c04055835e))))))) (q (q (q (q (q (q (w 0x29e02a835500ca 0x1cbc0d98c65034d 0x2f60d78c4f00ca 0x2f44b38517170d) (w 0x145c3c640bd835e 0x1fcc4b3819f0362 0x19403180bd0f9e 0x8ba05ec1af189e)) (q (w 0x259c2a580d50732 0xf6424580a7017a 0x19c202ac1af00aa 0x288a053c15b01e6) (w 0x6f404d8c6509fa 0x18c008886d0f22 0x3b44104834c8137 0x18424781490096))) (q (q (w 0x18c1268bdb0962 0x288c0d7826100ca 0x13f42c0810f09fa 0x155401b404b835e) (w 0x12432283110042 0x2dc09d815b006a 0x18c02a83451562 0xa0c29a80a6806b)) (q (w 0x19403181af189e 0x29201ac035021e 0x18c01a80490c8e 0x318c16f403580aa) (w 0x6bc01a81a70242 0x5ac0d4806d00d6 0x362201bc035035e 0x81410381bd174a)))) (q (q (q (w 0x26c00b80990412 0x6bc01a8c630fe6 0xc4200bc06500c6 0x564672801b0a96) (w 0x6ec00b804b139e 0x19403180370fe6 0x5e01a81af18c6 0x43c059892b034d)) (q (w 0x18c0d780b70b1e 0xde00b803500ca 0x2ac40df81c10159 0x5c01b8d95068a) (w 0x5e0d78063006a 0x29e201ac1a118ed 0xad419340378626 0x12e110869d0606))) (q (q (w 0x2bd450d895f0e3d 0x18615e8b1c80ab 0x1b2c5da86511435 0x7240bd40638656) (w 0x267c08b84c280cb 0x17da04dc90b12f2 0x174413640a7875a 0x1cd2056c511042a)) (q (w 0x1eba059c5850426 0x14e42b840bd829a 0xaac02d40d588c6 0x354191867d00b7) (w 0x44b7871281db 0x1d72000c4690dca 0x163459c40f9933a 0x2743d041178b16))))) (q (q (q (q (w 0x178413a8088813b 0xc9419483af08f6 0x1ee43d287bd0b46 0x18c2044c32b0f7e) (w 0x242c5078cfb175e 0x168c1d986e10dc6 0x4d66ff87a08247 0x2daa09dc549009d)) (q (w 0x27ac03e899d11d2 0x135c2998056828b 0xd9202bccb1165a 0x51e5bb83e3074e) (w 0xa9451e8a710889 0x15f469982e88293 0x142c174416583d6 0x2ca0b2c165053a))) (q (q (w 0x1d40a640b383ee 0xdda0b5c32100eb 0x3943c541798b72 0x384161417b90c2) (w 0x2e2070c4650baa 0x11a459683fb022e 0x21a05cc4df09b2 0x79400f817b0272)) (q (w 0xcb42ca8c2f1b1e 0xc541fe84810a2a 0x14640ed80030c8e 0x5b4219847c822f) (w 0x1d240ae4139801a 0x43c171417b80ae 0x154412e827306c6 0x16fc161859d06ce)))) (q (q (q (w 0x3c0ae8355189e 0x138403c89148303 0xbfc06282d88323 0xc84062c4a50262) (w 0x1ef428680fd0dae 0x2e9c0b68a3a8263 0x2d0402282051cc6 0x2f02022cc8b0686)) (q (w 0x369431580e9006e 0x4c42708c2f008a 0x23e448581f10322 0x1c8c34a86d31342) (w 0x3c658872b0e3e 0x1b4c08a403789c2 0x9fc3df80458e32 0x1bcc28b872d18fe))) (q (q (w 0x20344698e6f00c2 0x138400f803700a2 0xde08b8181010e 0x1e7c73f81e50495) (w 0x3434617801f01ca 0x60404383fb00c2 0x235c40a88dd08d2 0x377201bc117006e)) (q (w 0x206403c40e986aa 0x18dc3b3871f0c9a 0x3a404384e10e26 0x11a42d1832d1d86) (w 0xdc7548e210ede 0x7946ce4037822e 0x3c61782711cfe 0x1edc615816a80f3)))))) (q (q (q (q (q (w 0x60404383fb00f2 0x201445a88bb1202 0xde08b8037116e 0x125472b85c519b1) (w 0xda070c0e10b66 0x145c39640378006 0x1bcc2348c7f01d3 0xdc007829a822f)) (q (w 0x18407089b68263 0x1fa4038808707f6 0x58c00788491086 0xdc4218d250262) (w 0x17fc18b4037801e 0x541ec83db0586 0x32dc18a40e1806e 0x1e2c00184810642))) (q (q (w 0x73c32388630f5a 0x4c60ed80e103a6 0x14c411c819b15f5 0x5741aa85ab0b7e) (w 0x1861fd806082d7 0xc8407e80c51469 0x18428687bd11ae 0x268447c890b03e2)) (q (w 0x1c7c39186950da6 0x21c68685730e56 0x1bcc0e7800f02d6 0xc09880e103a6) (w 0x3aa43038ec2818b 0x11cc70a41818ede 0x73c0e98e210302 0x31600180c501c2)))) (q (q (q (w 0x21c68683fb00e9 0x73c3db800f02d6 0x240445a8a4d1176 0x3140018805116e) (w 0x37203ac13101c2 0x3160eb83190a92 0xcfc33285b505c1 0x31418c85490afa)) (q (w 0x5e429340dd83ae 0x61c6e28adf0956 0x5a40a382d103e6 0x15f456e81a5131a) (w 0x3c18c8549061a 0x31606280e183ae 0x4c6001807501ba 0x3b0a0b5c525057d))) (q (q (w 0x3944948e1502be 0x168c00f82210303 0x6463b78ea91c42 0x14640eb816b010e) (w 0x115a0b5c0750262 0x29dc4c886eb0586 0x5ac1ed83e5002a 0x1d409881d70a32)) (q (w 0x4542d187be8263 0x4c6001813082d7 0x502040c0170101 0x30bc1e38be3073e) (w 0x15540884141835e 0x3ae0d780eb0223 0x31fc3988e550e59 0x2c0a0cbc5171916))))) (q (q (q (q (w 0x1cb412588f9022e 0x79403c81970e62 0x145c6458c2f18fe 0x14cc5c240799cfe) (w 0x5a40d3852b01ea 0x17e40044117877e 0x2e1466885330562 0x25c0d580f50052)) (q (w 0xfec23481171d72 0x145c04081111d22 0x1652004ce7f035e 0x2432380491966) (w 0x3c03c8d0d05ae 0x1d40408017035e 0x1cb42b587308013 0xa5c67940299a6a))) (q (q (w 0x6ac03cc141010a 0xfec014810b00b2 0x6bc64582210102 0x31f403c81a88053) (w 0x6bc014843302da 0x1bcc07880eb0102 0x1d4040800f0012 0x31fc3864009803e)) (q (w 0x1f6a014c5171916 0x6bc3de81b50222 0xe8409b819480f3 0x56c5a384a90aaa) (w 0xa43cc81b90fb6 0x6bc00488b500f2 0x31fc712400980ea 0xa60d785171916)))) (q (q (q (w 0x3aa471085411d85 0x20400f82210052 0x3852014c00900ea 0xa400f8e2101ca) (w 0x1dbc00480750102 0x6a2004c0030012 0x5c0d781a70ef6 0x8411688488053)) (q (w 0x1e240e787ab1096 0x8441f803703a6 0xde00780091086 0x3c01b8003109d) (w 0x37407040098012 0x64409880170012 0xc09880810012 0x3a8418c8008806f))) (q (q (w 0x2201bc03710ae 0x3c41c8647018a 0x3c01b8163006e 0x35c13540098006) (w 0x25bc658856d0102 0x1d943b689ed1342 0x393a01bc5a30c62 0x24e400f40758012)) (q (w 0x1243e680a50002 0x2442e885b10c6 0x192c3238075063a 0x169c37040798902) (w 0xbec12f88531272 0x88443385a30012 0x15c05c8018814b 0x31627080608173))))))))) (q (q (q (q (q (q (q (q (w 0x168c110817b10de 0x21d443888771c06 0xbec00487f110da 0x24cc1ac894481af) (w 0x245c1528221014a 0x86a052c9390dba 0x294447846900ae 0x1e449c86e512de)) (q (w 0x2f8439f4057803e 0xfd40ad8a490fba 0x135457d8583046e 0x2bfc0ae80e7023e) (w 0x144396886305f6 0x5ac341827e81bb 0x248c3798c7f11a6 0x37400c83fb00c2))) (q (q (w 0x203418e872d00fa 0xbec47d88d300a2 0x24ec709801881bb 0x10cc299855507c2) (w 0x218c06e816d17e6 0x35c18e800900ae 0x15e17d801f00f2 0x15c45a80a5116d)) (q (w 0x7c03c80d7063a 0x5f40fc86fa80af 0x1764369870717e2 0x17c048873f0e7a) (w 0x884444802b1406 0x21dc7018c9f0b46 0x214c3f8887510e2 0xc740c6402b8012)))) (q (q (q (w 0x68c386405f89c2 0x15540ad8bf3087e 0x6bc00480d1029e 0x56c5f98e388123) (w 0x1446f9879b0aaa 0x7040f7809100be 0x20401581af0386 0x1e400f8057002e)) (q (w 0x136c27282628123 0x3fc080808f0bb2 0x292c47f8d091246 0x1c4448082a507f6) (w 0x200445888b5116e 0x204015831d0122 0x7c17d8057002e 0x1d6c05c8cb08057))) (q (q (w 0xbec2cd87090e56 0xa9446b889b10ce 0x15e004887b11ba 0x56c5f981a30e61) (w 0x7bc04281710aaa 0x1ec02981c119e6 0xa9402b81af0102 0x22ec46e88d708d2)) (q (w 0x2400f802b10f6 0x24726402b80f2 0x7a02bc02b00a7 0x1464710876f014a) (w 0x15e0158057063a 0x38843b7805f003d 0x15c0408053100a 0xae0158ea90056))))) (q (q (q (q (w 0x3fc2528be70911 0x1314260862f0b0a 0x249c38b87650d3a 0x15e36786d11326) (w 0x2f202fc3331bd9 0x168c6ba4079993e 0x23e43088630f16 0x64494805f0f5d)) (q (w 0x393c11085a30276 0x24436887510ee 0x2cc6bb405f85f6 0x7402e80c910c6) (w 0x12bc149830106b2 0x264c48b82211266 0xc741db86dd11f2 0x24e4373860c803b))) (q (q (w 0x6202ec3fd0b46 0x4ec26b8a5304fe 0x224c06683330a92 0x17400e82a5150a) (w 0x17c18e82fb0442 0x2c3c528812880bb 0x15f42a684d708c2 0x24e43718a0f0a92)) (q (w 0x2e7c10f835e8123 0x7543de87990186 0x245c4c9809103a2 0x10c36e801913fa) (w 0x234c18a89390276 0x17443088bf111e 0xbec00f805f063a 0xa9400e405d8056)))) (q (q (q (w 0x7c02985191c42 0x324a00ec05d0ede 0x1bc32380490306 0x19ac1d38c8c80a7) (w 0x17445bb842f028e 0x5e202ec54907c6 0x19a412a852705d6 0x61c6e284ab0832)) (q (w 0x15f456e805d0306 0x242a48043034a 0x1be00b81af00bb 0x7400f805f00a6) (w 0x17e01583190056 0x388411085a30301 0x2040158e270ede 0x7600f805f003a))) (q (q (w 0x11b4262812d0145 0x87403b817707f6 0x268434c868b044a 0xaec15b835b1332) (w 0xab436e86df0dc6 0xdd43ba80fd173e 0xa2c3f087c30f3e 0x640d781d103aa)) (q (w 0x3aa409d805d0086 0xac17d88dd0902 0x2054004887b10ce 0x7446b889b1196) (w 0x3f404d401d8006 0x14e02985188057 0x1dfa02fc1cd1905 0x1aec20540779bb6)))))) (q (q (q (q (q (w 0x28a437285c912de 0x172470340919b72 0xdcc27784950a66 0x33f456040918122) (w 0x22d468682288147 0x43470b40a5916e 0x200c6a887d68167 0x280405b40b99562)) (q (w 0x30e00e8162817b 0x24e2064c01d0535 0x4395875b127e 0x217402687cd1c2e) (w 0x191c0248643004a 0x7c03a82a50902 0x600180c90242 0xc52024ce1701bd))) (q (q (w 0x21c24084870076 0x26460240018002 0x600180008077 0x31fc49d8dcb0f7d) (w 0xff2026c8770852 0x23402440018002 0x22dc15286f30f2a 0x600081da8193)) (q (w 0x3a72066c01d00e1 0x1f41aa80370626 0x21ec00488750fe2 0x41c09080091c06) (w 0x135c1898188806f 0x4841aa86031d3a 0x7c00080cd006e 0x2444db40378006)))) (q (q (q (w 0x349442480610186 0x74004883b0fd2 0xdc043801f0002 0x21d4062887a80fb) (w 0x24600487f11c06 0xacc43085a3047d 0x31fc58f40c590ce 0x2052066c4e11a1a)) (q (w 0x334030823f0b46 0xa9408e83fb0092 0x1914044404988d2 0x283c6dc89fd0952) (w 0x1cac39281890dce 0x12446b821b09c2 0x4740488469018a 0x21c00f8001020e))) (q (q (w 0xde001807d006e 0x1346df84bb1c2d 0x218c00488770dce 0x12600e884b023a) (w 0x128c22f8127049d 0x1304215843b0196 0x39bc0a282db01f2 0x13b401c808708a2)) (q (w 0x12438487190e56 0x230c40688d3020e 0x7c000801d1096 0xde001803711ba) (w 0x3a7426b8313157d 0x350a01cc3550c06 0x32463f81cd0ce2 0xe404380a507f6))))) (q (q (q (q (w 0x210c45b800910e2 0x7c45a8001003a 0x292000c0371176 0x22ec0008121021a) (w 0xdc438801d1086 0x6001801f0012 0x21a412281d1018d 0x44338643011e)) (q (w 0x2ad43c540378c8e 0x48a01cc86710c2 0x152402e884f0516 0x20fc03880c30006) (w 0x1f2c1ba88490c8e 0x2441d8839008e 0x126000801d1096 0x2e4428b8ecf0fe5))) (q (q (w 0x2554027404d83aa 0x90c3238645193e 0x1346df878d1c0a 0x21dc43a887b0b46) (w 0x1362b3800910a6 0x1fbc71183330145 0x3b447678731010e 0x240ea8b910a2e)) (q (w 0xdc000801f0092 0x400f8049009a 0x145c7678308806f 0x2ca027c1d51722) (w 0x1e2c3ad8245011a 0x218c4338039011e 0x2400f8dbf0092 0x18609082c88073)))) (q (q (q (w 0x164296806d0131 0x72c2a5815b1656 0x168c128807680b3 0x7442a687a080e3) (w 0x23dc0388ddb08c2 0x27b450784710b46 0x1c600486dd0dc6 0x15242d1808d0291)) (q (w 0xdd40c287e10f02 0x40388db906ae 0x1c6004801f0c8a 0x7445348a310cd5) (w 0x2fcc02e85c90432 0x11b404687c713d2 0x1d644fe87990a92 0xe40048dbf00e2))) (q (q (w 0x1640308087009a 0x7c0248037009e 0x181455240718002 0xc4c09987bf04aa) (w 0x1744858c8703a2 0x1524370821917e6 0x12ec46f810313d2 0x16403888dd04de)) (q (w 0xe43228061010e 0x13401b804f1b7e 0x12400f80010012 0x600081df0006) (w 0x7546e382e90af9 0x142c17482ec806f 0x2f201bc0370a0a 0x2e4418480951aa2))))))) (q (q (q (q (q (q (w 0x840d780091d9e 0x1fa01cc01d0002 0x55c042801f02a2 0x1bcc69d811b1402) (w 0x163c558807b01a2 0x8404081af0012 0xe601c801d0002 0x740008021009e)) (q (w 0x7402680208093 0x14c03a404d8002 0x2027c0010072 0x8f4754405380de) (w 0x2143b78e15080e 0x840d780811402 0x1645c3405d803a 0x4027805300ba))) (q (q (w 0x13400480491b7e 0x3a201cc039003e 0x8402881af1d9e 0x1f72024c01d0002) (w 0x1e6c08681b70952 0x2443b804917b2 0xe400e80010042 0x1a470040038006)) (q (w 0xcec6a18a010d4e 0x24c0e080b88073 0xd1405b817502aa 0xe60d78ecf0072) (w 0x1265c380ef0f5d 0x3cc1a28c970951 0x4400588850382 0xc0ef886d002a)))) (q (q (q (w 0x24000801d0042 0xe06a805a8003 0x34c2004c22b0405 0x2ac41a28ecf1aa2) (w 0x1e1423e400b835e 0x27446c40118a62 0x761a98000802b 0x2026c52f0001)) (q (w 0xb1c000404f858a 0x16e1c3800080a7 0x202ec2650001 0xe3c000406184d2) (w 0x1be0b9800080d3 0x2038c16f0001 0xdb4000407582b2 0x1ee1b7800080ef))) (q (q (w 0x203ec36b0001 0xdc4000407f872e 0x2261658000810f 0x2047c38d0001) (w 0xb3c00040918712 0x27600e897e8127 0x2051c01d0fd5 0x2c5400040a595e6)) (q (w 0x2e621680008167 0x205ec7770001 0x310c00040c3888e 0x31e22e8000818b) (w 0x2064cceb0001 0x126c00040cb99ca 0x3567338000819b 0x2055c0ab0001))))) (q (q (q (q (w 0x12e400040d787f2 0x37e124800081bb 0x2070cdcd0001 0x19400040e79b2a) (w 0x3a6284800080cb 0x2075c18f0001 0x29cc00040ef9486 0x3e6555800081e7)) (q (w 0x2020c0410001 0x11bc00040ff9aaa 0x40e20680008203 0x2088cb230001) (w 0x293c0004117978a 0x48e1ae80008237 0x2093c6930001 0x177c00041298bae))) (q (q (w 0x27e04f8000825b 0x2098cb110001 0x7416e4133868e 0x4de2fa8000803b) (w 0x2095c12b0001 0x674000413b877a 0x5164ea80008283 0x2011c0230001)) (q (w 0x2d2c00041479792 0x53e63b80008293 0x20a8c2570001 0x9dc00040338066) (w 0x286050800082ab 0x20abc1610001 0x91c000415993be 0x50e0a1800082b7)))) (q (q (q (w 0x2c2000c0350001 0xd603f8c7d0aaa 0x190c00ac0151179 0x7600e814c80ff) (w 0x32a005c00b016d 0x36d40d64035806a 0x1524108852c8163 0x15141d6852a829b)) (q (w 0x21441c183b482bb 0x11e41d80470f96 0x14aa03cc07910f5 0x51c11a416185d2) (w 0x131a09bc087026e 0x184275404b8096 0x13406541478866 0x1dc1448c5e809b))) (q (q (w 0x2fcc0378061028e 0x51c33180768197 0x1be0308bf300de 0x112203bc05d02b5) (w 0xce405d81230b5e 0x51e192837a8177 0xa7c076837d0765 0x1b7438f80030532)) (q (w 0x3c08388708007 0x41e19d812281db 0x106c091c1fb0259 0x1c400c8157041e) (w 0x30406b8d0e82af 0x35e038815716f6 0x4fe0d4813f034d 0x89c0d68cc50131)))))) (q (q (q (q (q (w 0x34e41184157821e 0xcec0838c850176 0x7b410a81570032 0x2bb403780d7027e) (w 0x2c7205dc071006a 0x1ebc5228e0309c6 0x35e25e8871193e 0x41e3728ad30e21)) (q (w 0x96c1da897b0a66 0x36c0a7837301de 0x7c1528c4b01fe 0x53c5b3807c81ff) (w 0xc4c4b8871082af 0xdcc2d7825913d2 0x170c15280e9026e 0x2d407781170a66))) (q (q (w 0x55c02782a502ae 0x69c04280a9015e 0x35c15280ff035a 0x48c02880dd05ea) (w 0x40405d801f0466 0x41c4bd404f95da 0xeca054c2a51b72 0x212c765831b0326)) (q (w 0x14cc05488b70f7e 0x1f41dc837301de 0x32410082d307d2 0x3d406b825b0b7a) (w 0x30463f812d08fa 0x7c576804f000e 0x13e03880bb097a 0x48c04f8c0503d9)))) (q (q (q (w 0x27e09f8cc90132 0x6b471685af054d 0x42c10a80c90402 0x2bb423e81ed0b7a) (w 0x1c096805d006a 0x12f4080813f013e 0x1c402784110176 0x13e2e18086806b)) (q (w 0x176037801102aa 0x1c402e80770141 0xd605d84bd006a 0x2540d6805f0351) (w 0x48c08c81ac80bb 0x17f202fc1010132 0x34dc4288e8701fa 0x643218a89117a))) (q (q (w 0x14406e801b00ef 0x1de03b8610812b 0x2540918c7f02a6 0x1fa04ac0350202) (w 0x1c404a80350036 0x2be0198876812b 0x2ccc74381cd1a85 0x5423483fb0856)) (q (w 0x22f446c88af0022 0xd432186110036 0x1e8a008c071012a 0xc6c3e287bf0ab2) (w 0x37409140359c36 0x5242c780b700ba 0x69c0d4802f002e 0x170c08b4095835e))))) (q (q (q (q (w 0x48c62580db029e 0x6a401780170156 0x2d600881af034e 0x2d408680391561) (w 0x440d78071034e 0xe608081228023 0x2d608c84970609 0x291451f817f1235)) (q (w 0x1c7c43e809f01ba 0x21ec38984e10c86 0x44438883b1c06 0x28fc0c4409f801a) (w 0x37401d40bb9a06 0xac3db400d801a 0x2ec37088bb1086 0x27c1528d031aa6))) (q (q (w 0x7c00680510022 0xac05a80188057 0x28fc146402b8072 0x47c08580191a1a) (w 0x21ec01981ad01ea 0x21dc438883b1c06 0x31c0a54033800e 0x7b40cc85a50fce)) (q (w 0x2bb41f88157004e 0x940d681a7009a 0x7c08f81530036 0x2146d44027800e) (w 0x31fc08586f3035a 0xee01982a50176 0x31fc07a8d030135 0xd7c0428795035a)))) (q (q (q (w 0x1b7437089170522 0x22ec4de88431272 0x6423e842b0076 0xcc00f82a5004e) (w 0x1c096825b0022 0x36fc013403b8056 0xac019801f02a6 0x51c00440278022)) (q (w 0x64c29d85371aa6 0xb9c3df83f700aa 0x2646e880d1186 0x36fc37984bb1b51) (w 0x1343ee800918fe 0x11f4228842b0c22 0x22dc14280270032 0x7c096825b0076))) (q (q (w 0x440158033000e 0x44076400980e2 0x5540ab40278012 0x7c00d802500de) (w 0x53c04280b0804b 0x9409c815502ae 0x1bc3964025803e 0x9415286c300a2)) (q (w 0x9c004801f0c86 0x35e40268c5a804b 0x9e018801b1952 0xa441b9825b0185) (w 0xae37389ad1b72 0x9c23e842b1cc2 0x21406081a7000e 0x1bcc6df811d035a)))))))) (q (q (q (q (q (q (w 0x4740d680af0182 0x85c23e4031800e 0x214003802708a2 0x30401888b70de6) (w 0x9408e81ad034e 0x1c40048011003e 0x2c64321809c8013 0x45c077842b0a66)) (q (w 0x3406d80b71a1a 0x4407c80ab0246 0x6a40178085002e 0x240d78071034e) (w 0x2403880950c22 0x350c00580ae8023 0x440d781a9103e 0x12a004c00900e2))) (q (q (w 0x74c627400b87f6 0x46007803900be 0x24007802300ed 0x3c01c800d0022) (w 0x355c16940118012 0x23c0a280c70786 0x1c0a9801b001e 0x6a2012c0090022)) (q (w 0xc60e98027812e 0xc4012802300fd 0x4603880090022 0xe403286430d11) (w 0xbc00b8023001e 0x6bc00481a70352 0xe2004c0710022 0x460888bf3197e)))) (q (q (q (w 0xe402f81d5189d 0x32c68740178012 0x152400b812113c2 0x2d4425e81e10022) (w 0x7540d340118012 0x31ec06d80178132 0x69c625804e804b 0xe4012811703aa)) (q (w 0xce00480110272 0x96c321813510f9 0x332403e808706e6 0xe4012830b0066) (w 0x4409c8009003e 0x36d400b81ac804b 0x4e40128155010e 0x21a008c0090022))) (q (q (w 0x2b8c0d381551b6a 0x11a00bc00903aa 0x32a2012cdbf006a 0x53400d403389f6) (w 0x2d440f084d10916 0xcc003812d198a 0x44004811f035a 0x9e0ea80268037)) (q (w 0x1e8406986b506bd 0x1bd43218a8910a2 0x11e0b3830a8077 0x4401380070036) (w 0x9c00f803b0012 0x1c096825b0012 0x34dc3ea401b8022 0x3ab430887090f42))))) (q (q (q (q (w 0x36fc0578e170c86 0xcc09581ad010a 0x6b401380070142 0x2d440f04033823a) (w 0xee0d680091a36 0x179c4d08d370981 0xa8c50b831f0dba 0x21f43d0832b09ce)) (q (w 0x190c32f8ead1512 0x1c002803b008e 0x6c019811d004e 0x1600f80090022) (w 0x2940d3810b0071 0x1e00482a103a2 0x11dc0b04005800a 0x2b3c1298083017e))) (q (q (w 0x4041588d711872 0x16c00980db00ca 0xe462780bd018a 0x75c53d8dc9005e) (w 0x313c17e800f0012 0xbc0eb800f0072 0x460048a7b1b92 0x29ec01780a50071)) (q (w 0x3c00880091b92 0x312c0ee80868023 0xa406d800915c6 0x69c0d4802f002e) (w 0x440038005035e 0x40409380ea800f 0x69c0d4802f0132 0x4400281af000e)))) (q (q (q (w 0x1e340728876800b 0x64003c83b10ea 0x1603880048013 0x3342dd852100f5) (w 0x46c1a5866700a6 0xea427a80fb0316 0x2b0439840118552 0x264c001401399fa)) (q (w 0x1ef2001c9990602 0x25e400f831b0016 0x1ed2005ca8f133e 0x5e18d800b033e) (w 0x1ebc43a804500f1 0xa0c55788fc8037 0xce002807106aa 0xe601980d70031))) (q (q (w 0x2dc03a80e30351 0xe60028039035e 0xcc00c8037000d 0x6a2003c039003e) (w 0x6201cc0af0b12 0x20ec00f80330036 0x4a2003c00710f6 0x36d4094401b80e2)) (q (w 0x140448071029e 0x1c01dc08901d6 0x14cc0794007800a 0x47c0dd8000808b) (w 0xd540338283155e 0x2145b3400180e2 0x7c0d6807d010e 0x12e0028000808f)))))) (q (q (w 0x1c429885b7029d 0x13615485bf0b82 0x28a40c986531d0d 0x6400f80a91b72) (w 0x14e0e08344809f 0x96c0388007009e 0x13e0988373029e 0x1c4418d808b051d)) (w 0x96c02787b71086 0x13e003801f029e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1761394),(1,1393932703973140265913618923567102826878541846),(2,1589363),(3,106665514041408),(4,7896071254741365555247),(5,127245050716487033876307990),(6,10268860550),(7,1581239),(8,76473745542057087500222578),(9,5030512996625268067360333105586208),(10,9298167937123553869856),(11,127247744233855771249926166),(12,14362787926),(13,12282151026),(14,307045703955067151167474892825),(15,46),(16,12214255649),(17,16980295873),(18,435603304904686042891708260091692333785120),(19,123705394077831),(20,819739804778512417),(21,130870389230204633733136398),(22,55011437959209848190402607),(24,106113208033415),(25,118210520678464),(26,792357793225347831452005687328),(27,136904298741905),(28,864779099184349248),(29,13020618866),(30,9187491980126395572271),(31,10537345166),(32,16980385952),(33,15101083805),(34,1654877),(35,6567734527050949984288),(36,864776900563828769),(37,1761474),(38,139104932511858),(39,41875225656873044771408431058302935062),(40,1204336),(41,8265006119719728062497),(43,51676192789982108455197385091180847151),(44,15100780688),(46,963870386151366795),(48,1400971),(49,309521583406453126157295681561),(50,1581213),(52,873796743262683250),(56,155),(57,1121515066619011186),(64,704545),(67,11946770586),(71,16980123837),(72,12953559213),(73,12013690994),(81,6715335502892557713462),(82,15100747923),(83,136904366006386),(86,9335174016914280358002),(87,105562915332160),(89,15235432626),(92,13557194866),(103,450653698839478329900655575054),(104,1008911879311769633),(106,106114483224721),(110,10268860561),(111,10402971760),(112,106665245671581),(114,4169428079252425007121),(115,14429692057),(117,1458315),(119,1802450),(120,8264961079325340917807),(121,1802442),(123,12323244775540838023215),(124,13020659872),(125,1139547609419292786),(129,1540235),(132,12618009843415447429145),(137,9335174016363585175666),(138,93696215596118192817561625),(139,1720522),(141,139103456174248),(151,10738704399),(153,123709823664321),(157,16375767154),(158,1121530462801936498),(159,87971266166922),(160,106115020046450),(161,14429339760),(167,1458346),(168,15100780694),(171,53802880862786068028850190),(172,1228942),(174,123709353574514),(175,123708078497937),(178,9187491965289096282257),(196,34155733468816078933450784),(243,91277921235013572783104045),(244,1121520016837673154),(249,1013429226861772953),(253,873792345753075846),(273,13355786374),(285,37783101264002722077868049),(320,136903627808882),(323,1008889886260535383),(330,4575283473772280610860),(340,1139547610090487922),(363,74961665777190732219211823),(365,12618117938603604238358),(370,8302030246898474434674),(371,819738702582046743),(375,106390084357094681826557981),(380,12323433926726932578318),(382,8301998709602763604112),(395,124258908258418),(424,136902151151776),(466,124808731189362),(494,134704335839346),(514,124259109388402),(516,9298276030116244635762),(572,9298276030114096889970),(586,1139547610761625714),(607,12322825909438941159438),(649,4564077006535383658608659358941318),(651,10738606219),(653,819754099772031030),(654,61056435924611024069853206),(684,96718677764131256539545629),(711,1008911880117420065),(731,1121512317907263602),(833,2810167),(876,9150548930945954291766),(889,15033565265),(902,80273610948710),(918,80273610948720),(934,136355885326525),(1002,1504264402646474766),(1011,116560246309013),(1025,1008886590141939808),(1046,9187491965288492302489),(1149,100063074705447),(1153,1117015863091576921),(1154,5608355196092069716057),(1156,12987624804168506245152),(1163,3383599),(1180,11806425149669892284448),(1186,279794095989347741577211330592),(1207,3514721),(1209,1445708812874547232),(1225,3383607),(1227,2629943),(1232,3383639),(1270,3383631),(1282,279794095952431733781381193750),(1287,3481969),(1295,1116998273120780461),(1305,4169401058205691543566),(1311,1116998272919207993),(1326,1445686270402904086),(1367,1720459),(1375,299615645461891771489036132384),(1393,123705394077835),(1422,29319698144468883111936022),(1428,1657386792527863856),(1448,15101173914),(1466,100065961025590),(1509,34155991687204313848217632),(1529,1802379),(1543,123709823844505),(1545,1135043461982617789),(1571,9298023808193931870364),(1587,123705326944391),(1594,534854175943384603354314457224),(1599,10268844167),(1601,963870386017198219),(1605,10738671763),(1623,12322888965331752443921),(1624,1585329197751664672),(1639,100061397180470),(1641,1135031362455199883),(1647,279800745413397015364444094489),(1657,31133049948863736691679246),(1670,1117015867252736089),(1690,5387097863744825712655),(1705,96723215973969593341706272),(1720,1121502421430042769),(1734,819734300173066256),(1759,105562780344367),(1782,7084198299829709168678),(1847,7516905543)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576113 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x138c5028ccf1639 0x1b8401a405588d2 0x1dfc4a281c70016 0x1eac3de80e50442) (w 0x2e00c801f00aa 0x2c3db8a051085 0x1a4014802f0352 0x1402782b501b2)) (q (w 0x3d4038801f000e 0xc6c001402f9906 0x23ec46f80290007 0x22dc3df88c3101a) (w 0x3d401780511096 0xbe0388007003e 0x11a400584bf1961 0xac39587090032))) (q (q (w 0x2e00f81af054a 0x2c3db8cdf1085 0x7c1528047056a 0x6bc0ac80850032) (w 0x237a005c071034e 0x203417388fb0006 0x212c45b87bf1186 0xbc0d381af0016)) (q (w 0x1c400c8007003e 0xe002804b009a 0x241414a81e7109d 0x2f2c48184a7081e) (w 0x242423481891652 0x283c36e8917054a 0x24e4372896f0dc6 0x39bc00e88dc8017)))) (q (q (q (w 0x14005884b0f7e 0x2372005c01f05ae 0x2c0c487bf00c6 0x6468682d700a6) (w 0x1c0018a3f0096 0xfec02b4003803e 0x1edc45d88b5022a 0x55a005c005003e)) (q (w 0xc0415a8d8d011a 0x76038801f05fe 0x3f43de80e50efd 0x5c00e402f85ce) (w 0x3dc01b801f005e 0x1b74370899313da 0x7a400c8011004a 0x10c00080491b7e))) (q (q (w 0x7c038803716a2 0x460028003000e 0xbc6a989970039 0x7c51f80071b7e) (w 0x76609813a802f 0x9c02080f90026 0x7c00b81d515c6 0x400c807102ba)) (q (w 0x4e0018011000a 0x7540138125034d 0x57400e8028802f 0x14038804101f2) (w 0x440018013035e 0x1b6455f884a8007 0x213c010801f0002 0x28fc00180051092))))) (q (q (q (q (w 0x1401d80070022 0x53c1ee80ee8007 0x170c053813d0aca 0xa1a003c5bf085e) (w 0xbc28e84c707f6 0x3c42b8871f1342 0x53c0fd80310de6 0x14cc23f85b701d6)) (q (w 0x1c07981170172 0x14032801f00e2 0xc00780190046 0x74c3cc40078096) (w 0x28cc042808d0352 0x1a0c084401191a6 0x102415a847f0606 0x16fc07e840508f2))) (q (q (w 0x88400280710282 0x10ac001801f0022 0x8c03880fd0a3a 0x3434001800f0032) (w 0x69a008c0070096 0x1dfc009c0f503a6 0x27b44d08caf098a 0x1e8c1fd82ef0e3e)) (q (w 0x443e287c30f7a 0x640118065003e 0x12c6868003001e 0x2a008c071000e) (w 0x443db88bb0642 0x3434001800f0032 0xbf2003c0070096 0x75c000816500e2)))) (q (q (q (w 0x5a000c003000a 0x3e417e874d0276 0x75c00780710266 0x12c005c003000a) (w 0x146a000c0070002 0x3c0e980d51ae2 0x1c6578788800f 0x1e22008c00f003e)) (q (w 0x3c65782db0026 0x2dd40a08011109e 0x1c7c4f689a11092 0x2144271853d0ade) (w 0x210c02580230032 0x43e587ab003e 0xc007800500ca 0x1c5ba82fc8023))) (q (q (w 0x214400881d706a2 0xc007804b0046 0x12c008800b0002 0x36c05983168003) (w 0x1c401481a70126 0xc0078001035e 0x174c24a4001800a 0x1cc07d81130236)) (q (w 0xaa40568001000a 0x1562001c001000a 0x37b2003c53d12e6 0x112005c8770b46) (w 0x1cac17c85710856 0x3e152802b0e12 0x1cb2008c473011a 0x14463f80df00ba)))))) (q (q (q (q (q (w 0x2142348cf28027 0x1740d4870d0146 0x37463f81cd003e 0x17440180190002) (w 0x4c01c82a500e2 0x73463f80dd0096 0x2a00bc001003e 0x20ec43a887b0442)) (q (w 0x34d403481568017 0x40068071000a 0x198c2e3400d803e 0x10cc5f98061074a) (w 0x760758103155e 0x42c0ac8085001d 0x1400f801d001a 0x2c3798dbf0002))) (q (q (w 0xc025801901e2 0x640168017003e 0x5c6df86f30096 0x4140fd4003803e) (w 0x1a40008047010e 0x50c009400d800a 0x32007c001000a 0x31fc0e680710a2e)) (q (w 0x88c63a40138002 0x39c281828109a6 0x31fc0e68005021e 0x3200ec00101ba) (w 0x31fc00e807100ba 0xe400782a50002 0x40e68c7f01ba 0xcc004400d803e)))) (q (q (q (w 0x1e02004c00d003e 0x8ec06740118022 0x38401f8373010a 0x1c0008011038a) (w 0x540788007803e 0x7c6df804b0032 0xc00686f30012 0x50c01680188013)) (q (w 0x36fc00286f30012 0x4a004c01f001a 0x3740078039054a 0x7c00081cd18fe) (w 0x3c4003802c801f 0x2c0258019002a 0x3c6df80030de6 0x33ca001c01f0012))) (q (q (w 0x36fc2c786f3025e 0x204010801701a2 0xe00f8003035e 0x40e880710351) (w 0xe40578c66800f 0x102004c1d1014a 0x2e000800303a2 0x27b43ea83fb0079)) (q (w 0xedc04286dd019e 0x36fc00c8007005a 0x34189846105ca 0x20b460785810012) (w 0x40e880050a1e 0x144a006c01f0006 0x311c3f3820b143e 0x4fc0f9810b01d6))))) (q (q (q (w 0x3e402c815d034e 0x744002807116a2 0x3c008c0030002 0xec2006c00b001a) (w 0xdcc15a80f514ba 0x1c408180eb034e 0x3943ed400f8132 0x4e04081b70fba)) (q (w 0x4a00ac15f0001 0x3c067810b02a2 0x20b42c0831308c2 0x40e8801f0a1e) (w 0x1c04280210102 0x36fc00080090022 0xc006800b002a 0x43400d4003803e))) (q (q (w 0xe00080050006 0x23c00081cf01f1 0x1a40a740078006 0x42c645800503f6) (w 0xc0e78071034e 0xe9466940098002 0x1ac036814f022e 0x3e40d480910012)) (q (w 0x73c002800700e2 0xf64000c0010006 0x45c1eb80008007 0x6) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2085 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  intro h39 h55 h59 h61 h79 h95 h109 h117 h123 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u45 := (R u109 Z2276 109)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u111 := (R u127 (R u109 (R u79 Z2424 79) 109) 127)
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576113 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3999,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z894 18),Z1770,(R Z2963 u125 125)⟩,⟨⟨(R Z296 u66 66),Z4082,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1113 82),Z2067,Z3335⟩,⟨Z532,(R (R Z1366 u31 31) u59 59),Z2258,Z3680⟩,⟨Z702,Z1515,(R (R Z2486 u111 111) u128 128),Z3896⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4019 u87 87),(R u1 Z101 1),(R u1 Z101 1)⟩,Z935,(R u98 Z1838 98),Z3016⟩,⟨⟨Z378,Z4115,Z378,Z378⟩,Z1189,(R u34 Z2119 34),Z3493⟩,⟨(R u79 Z557 79),Z1404,(R u109 Z2309 109),Z3759⟩,⟨(R u79 Z761 79),Z1542,Z2647,Z3917⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4039,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z985 18),(R u34 Z1924 34),(R Z3123 u128 128)⟩,⟨⟨Z406,(R Z4142 u115 115),Z406,Z406⟩,Z1262,(R (R Z2191 u47 47) u59 59),Z3559⟩,⟨Z607,Z1436,Z2349,Z3793⟩,⟨Z796,(R Z1653 u95 95),(R u119 (R u117 Z2739 117) 119),Z3937⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4059 u115 115),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1048 u53 53),Z2011,Z3222⟩,⟨⟨(R u65 Z452 65),Z4165,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1303 18),Z2229,Z3616⟩,⟨Z652,Z1478,Z2374,Z3849⟩,⟨Z818,(R u98 Z1730 98),(R (R Z2884 u55 55) u64 64),Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4005 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R (R Z1798 u103 103) u115 115),Z2977⟩,⟨⟨(R u39 Z304 39),Z4088,(R u39 Z304 39),(R u39 Z304 39)⟩,(R u82 Z1120 82),(R Z2089 u45 45),Z3388⟩,⟨Z542,(R Z1388 u95 95),Z2265,Z3688⟩,⟨Z706,Z1528,(R u34 (R u18 Z2551 18) 34),Z3901⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4025 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,Z940,Z1850,Z3091⟩,⟨⟨Z384,(R Z4120 u120 120),Z384,Z384⟩,Z1197,(R u34 Z2137 34),Z3500⟩,⟨Z572,Z1412,(R (R u109 Z2324 109) u111 111),Z3763⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),Z1551,Z2665,(R Z3922 u87 87)⟩⟩,⟨⟨⟨Z177,(R Z4044 u115 115),Z177,Z177⟩,(R u82 Z999 82),(R u98 Z1938 98),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨(R u1 Z420 1),Z4148,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1273,Z2200,Z3572⟩,⟨Z614,Z1440,(R u109 Z2358 109),Z3813⟩,⟨(R u79 Z806 79),(R (R Z1657 u95 95) u128 128),Z2753,(R Z3943 u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u117 Z1069 117),(R u39 Z2019 39),(R (R Z3226 u125 125) u128 128)⟩,⟨Z478,(R u82 Z1316 82),Z2235,Z3620⟩,⟨(R u109 (R u79 Z657 79) 109),(R (R Z1495 u95 95) u125 125),Z2446,Z3861⟩,⟨Z822,(R u98 Z1736 98),(R u61 Z2919 61),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4011,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z910 82),(R u34 Z1814 34),Z2994⟩,⟨⟨(R u39 Z319 39),(R Z4095 u120 120),(R u39 Z319 39),(R u39 Z319 39)⟩,(R (R Z1153 u31 31) u55 55),(R u109 Z2096 109),Z3403⟩,⟨Z546,(R (R Z1393 u95 95) u123 123),Z2269,Z3716⟩,⟨Z718,Z1533,(R u98 (R u82 Z2577 82) 98),Z3905⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4030 u87 87) u120 120),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z966 u87 87) u115 115),(R u109 Z1887 109),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z395,Z4133,Z395,Z395⟩,Z1225,(R u98 Z2152 98),Z3517⟩,⟨Z588,Z1425,(R (R (R u109 Z2328 109) u111 111) u125 125),Z3771⟩,⟨Z788,(R (R Z1628 u31 31) u64 64),(R (R Z2696 u115 115) u120 120),Z3926⟩⟩,⟨⟨⟨Z187,Z4049,Z187,Z187⟩,(R u82 Z1009 82),(R u98 Z1948 98),(R u61 Z3184 61)⟩,⟨⟨(R u65 Z437 65),Z4152,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1282,(R Z2220 u123 123),Z3578⟩,⟨Z618,Z1446,(R u109 Z2363 109),Z3827⟩,⟨(R u79 Z810 79),(R u34 (R u1 Z1668 1) 34),(R u117 Z2787 117),Z3947⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4070,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u18 Z1087 18),Z2028,Z3318⟩,⟨(R Z509 u66 66),(R u82 Z1325 82),Z2242,Z3639⟩,⟨(R u109 Z663 109),(R (R Z1499 u95 95) u125 125),(R (R Z2459 u47 47) u64 64),Z3866⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1742 98),Z2932,Z3987⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4015,(R u1 Z90 1),(R u1 Z90 1)⟩,Z917,(R u98 Z1828 98),Z3003⟩,⟨⟨(R (R Z349 u87 87) u103 103),Z4099,(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,Z1184,Z2106,Z3452⟩,⟨(R u79 Z551 79),Z1398,Z2273,Z3724⟩,⟨Z723,Z1538,(R (R Z2615 u55 55) u59 59),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4034,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z973 18),(R u34 Z1911 34),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z402,Z4138,Z402,Z402⟩,Z1238,(R u98 Z2160 98),Z3539⟩,⟨Z595,Z1429,Z2343,Z3787⟩,⟨Z792,Z1643,(R u117 Z2732 117),Z3932⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4054,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1021,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3195⟩,⟨⟨(R u65 Z446 65),(R Z4157 u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),Z2224,Z3602⟩,⟨(R u79 Z647 79),(R u61 Z1465 61),Z2368,Z3831⟩,⟨Z814,(R u98 (R u65 Z1694 65) 98),(R (R Z2880 u55 55) u64 64),Z3954⟩⟩,⟨⟨⟨Z262,Z4076,Z262,Z262⟩,(R u82 Z1103 82),(R (R Z2060 u103 103) u120 120),Z3325⟩,⟨Z520,(R u82 Z1332 82),Z2254,Z3663⟩,⟨Z694,Z1510,Z2476,Z3874⟩,⟨(R u82 (R u65 Z859 65) 82),(R u39 Z1752 39),Z2958,Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4000,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),Z1781,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R Z298 u66 66),Z4085,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1114 82),Z2068,Z3337⟩,⟨(R Z534 u15 15),(R (R Z1367 u31 31) u59 59),Z2259,Z3683⟩,⟨Z703,Z1516,Z2488,Z3898⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4020 u87 87),(R u1 Z103 1),(R u1 Z103 1)⟩,Z936,(R u98 Z1839 98),Z3017⟩,⟨⟨Z379,Z4116,Z379,Z379⟩,Z1190,(R u34 Z2122 34),Z3495⟩,⟨Z558,Z1406,(R u109 Z2311 109),Z3760⟩,⟨(R (R u79 Z771 79) u95 95),Z1545,Z2652,Z3918⟩⟩,⟨⟨⟨Z172,Z4041,Z172,Z172⟩,(R u18 Z986 18),(R u98 Z1932 98),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z414 1),(R Z4145 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1265,(R (R Z2193 u47 47) u59 59),Z3560⟩,⟨Z610,Z1437,(R Z2354 u45 45),Z3795⟩,⟨Z797,(R (R Z1654 u95 95) u128 128),(R u119 (R u117 Z2742 117) 119),Z3938⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4061 u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,Z1057,(R u39 Z2013 39),Z3223⟩,⟨⟨Z455,Z4166,Z455,Z455⟩,(R u18 Z1306 18),Z2230,Z3617⟩,⟨(R u109 Z653 109),Z1479,Z2375,Z3854⟩,⟨Z819,(R u98 Z1731 98),Z2912,Z3960⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4006 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z906 82),Z1799,Z2978⟩,⟨⟨(R u39 Z307 39),Z4090,(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1121 82),(R u109 Z2091 109),Z3395⟩,⟨(R u79 Z543 79),(R (R Z1389 u95 95) u123 123),Z2266,Z3703⟩,⟨Z713,Z1529,(R u34 (R u18 Z2557 18) 34),Z3902⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4026 u87 87),(R u65 Z117 65),(R u65 Z117 65)⟩,Z941,Z1852,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z385,Z4121,Z385,Z385⟩,Z1200,(R u98 Z2145 98),Z3501⟩,⟨Z574,Z1413,(R (R (R u109 Z2325 109) u111 111) u125 125),Z3764⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),Z1552,Z2671,Z3923⟩⟩,⟨⟨⟨Z184,(R Z4046 u120 120),Z184,Z184⟩,(R u82 Z1000 82),(R u98 Z1942 98),Z3177⟩,⟨⟨(R u1 Z421 1),Z4149,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,(R (R Z2217 u111 111) u123 123),Z3574⟩,⟨Z615,Z1441,(R u109 Z2359 109),Z3817⟩,⟨(R u79 Z807 79),Z1659,Z2767,Z3944⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4065,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1070 u87 87),(R u39 Z2020 39),(R (R Z3227 u125 125) u128 128)⟩,⟨Z486,(R u82 Z1319 82),Z2236,Z3632⟩,⟨(R u79 Z658 79),(R (R Z1496 u95 95) u125 125),Z2448,Z3862⟩,⟨Z823,(R u98 Z1737 98),Z2922,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4012,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z912 82),(R u34 Z1815 34),Z2995⟩,⟨⟨(R Z321 u15 15),(R Z4096 u120 120),(R Z321 u15 15),(R Z321 u15 15)⟩,(R (R Z1154 u31 31) u55 55),(R u109 Z2097 109),Z3428⟩,⟨Z547,Z1394,Z2270,Z3719⟩,⟨Z719,Z1534,(R u98 (R u82 Z2583 82) 98),Z3907⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4031 u87 87),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z969 u87 87) u115 115),(R u117 (R u109 Z1898 109) 117),Z3112⟩,⟨⟨Z398,Z4134,Z398,Z398⟩,(R (R Z1231 u87 87) u120 120),(R u98 Z2154 98),Z3524⟩,⟨Z590,Z1426,Z2329,Z3773⟩,⟨Z789,(R (R Z1629 u31 31) u64 64),(R u119 (R u117 Z2727 117) 119),Z3927⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4050,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1010 82),(R u98 Z1949 98),(R u61 Z3185 61)⟩,⟨⟨(R u65 Z440 65),(R (R Z4154 u115 115) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1285,(R (R Z2221 u111 111) u123 123),Z3579⟩,⟨(R (R Z644 u15 15) u45 45),Z1447,(R u109 Z2364 109),Z3828⟩,⟨(R u79 Z811 79),(R u34 (R u1 Z1669 1) 34),(R u117 Z2788 117),Z3948⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4072,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u18 Z1089 18),Z2031,Z3321⟩,⟨(R Z510 u66 66),(R u82 Z1328 82),Z2250,Z3641⟩,⟨(R u109 Z664 109),Z1500,(R (R Z2460 u47 47) u64 64),Z3868⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 (R Z1745 u66 66) 98),Z2946,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4016,(R u1 Z91 1),(R u1 Z91 1)⟩,Z922,(R u98 Z1829 98),Z3004⟩,⟨⟨Z353,Z4100,Z353,Z353⟩,Z1185,(R u109 Z2109 109),Z3458⟩,⟨Z554,Z1400,Z2274,Z3745⟩,⟨(R u79 Z751 79),Z1539,(R (R Z2616 u55 55) u59 59),(R Z3914 u120 120)⟩⟩,⟨⟨⟨Z139,Z4035,Z139,Z139⟩,(R u18 Z974 18),(R u34 Z1916 34),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z403,Z4139,Z403,Z403⟩,Z1247,(R u98 Z2161 98),Z3540⟩,⟨Z598,Z1430,Z2344,Z3789⟩,⟨Z793,Z1644,(R u117 Z2733 117),Z3933⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4056,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1023,(R (R (R u39 Z1982 39) u47 47) u55 55),(R Z3203 u64 64)⟩,⟨⟨(R u65 Z447 65),(R Z4162 u120 120),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1296 18),Z2226,Z3613⟩,⟨(R u109 (R u79 Z648 79) 109),(R u61 Z1466 61),Z2369,Z3832⟩,⟨Z815,(R u98 (R u65 Z1695 65) 98),(R (R Z2881 u55 55) u64 64),(R Z3955 u115 115)⟩⟩,⟨⟨⟨Z275,Z4077,Z275,Z275⟩,(R u82 Z1107 82),(R (R Z2061 u103 103) u120 120),Z3327⟩,⟨Z521,Z1341,Z2255,Z3665⟩,⟨Z695,Z1512,(R (R Z2482 u111 111) u128 128),Z3875⟩,⟨(R u82 (R u65 Z862 65) 82),(R u39 Z1763 39),(R (R Z2959 u123 123) u125 125),Z3992⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4002,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R (R Z1793 u103 103) u115 115),Z2965⟩,⟨⟨Z300,Z4086,Z300,Z300⟩,(R u82 Z1115 82),Z2080,Z3339⟩,⟨(R u79 Z539 79),Z1369,Z2261,Z3684⟩,⟨Z704,Z1525,(R Z2513 u53 53),Z3899⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4021 u87 87),(R u1 Z104 1),(R u1 Z104 1)⟩,Z937,(R u98 Z1840 98),Z3071⟩,⟨⟨Z382,Z4117,Z382,Z382⟩,Z1191,(R u34 Z2125 34),Z3496⟩,⟨Z562,Z1407,(R u109 Z2320 109),Z3761⟩,⟨(R (R u79 Z772 79) u111 111),Z1546,Z2653,Z3920⟩⟩,⟨⟨⟨Z175,Z4042,Z175,Z175⟩,(R u82 Z997 82),(R u98 Z1936 98),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨(R u1 Z415 1),(R Z4146 u120 120),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1267,(R (R Z2195 u47 47) u59 59),Z3561⟩,⟨Z612,Z1438,(R u109 Z2356 109),Z3799⟩,⟨(R u79 Z804 79),(R (R Z1655 u95 95) u128 128),(R u117 Z2745 117),Z3939⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u117 Z1058 117),(R u39 Z2014 39),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z460,Z4167,Z460,Z460⟩,(R u18 Z1308 18),Z2231,Z3618⟩,⟨(R u109 Z654 109),Z1481,Z2381,Z3858⟩,⟨Z820,(R u98 Z1732 98),(R u61 Z2917 61),(R Z3981 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4009 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z907 82),(R u34 Z1803 34),Z2990⟩,⟨⟨(R u39 Z310 39),(R Z4091 u115 115),(R u39 Z310 39),(R u39 Z310 39)⟩,Z1135,Z2093,Z3397⟩,⟨(R u79 Z544 79),(R (R Z1390 u95 95) u123 123),Z2267,Z3704⟩,⟨Z716,Z1530,(R u34 (R u18 Z2560 18) 34),Z3903⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4027 u87 87),(R u65 Z118 65),(R u65 Z118 65)⟩,Z951,(R (R Z1877 u45 45) u53 53),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z386,Z4122,Z386,Z386⟩,Z1202,(R u98 Z2148 98),Z3505⟩,⟨Z580,Z1421,(R (R (R u109 Z2326 109) u111 111) u125 125),Z3765⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1606,Z2673,Z3924⟩⟩,⟨⟨⟨Z185,Z4047,Z185,Z185⟩,(R u82 Z1007 82),(R u98 Z1943 98),(R u61 Z3182 61)⟩,⟨⟨Z429,Z4150,Z429,Z429⟩,Z1277,(R Z2218 u111 111),Z3575⟩,⟨Z616,Z1442,(R u109 Z2361 109),Z3823⟩,⟨(R u79 Z808 79),(R u34 (R u1 Z1663 1) 34),Z2768,Z3945⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4066,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1076,(R u39 Z2021 39),(R Z3228 u125 125)⟩,⟨Z491,(R u82 Z1322 82),Z2240,Z3635⟩,⟨(R u109 (R u79 Z659 79) 109),(R (R Z1497 u95 95) u125 125),(R (R Z2456 u47 47) u64 64),Z3863⟩,⟨Z829,(R u98 Z1739 98),(R u61 Z2929 61),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4013,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z914 82),(R u98 Z1826 98),Z2997⟩,⟨⟨(R u79 Z328 79),Z4097,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1155 u31 31) u55 55),(R u109 Z2102 109),Z3439⟩,⟨Z548,Z1395,Z2271,Z3721⟩,⟨Z720,Z1535,(R u98 (R u82 Z2586 82) 98),Z3909⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4032 u87 87),(R u65 Z128 65),(R u65 Z128 65)⟩,Z970,Z1905,Z3113⟩,⟨⟨Z400,(R Z4135 u115 115),Z400,Z400⟩,Z1235,(R u98 Z2157 98),Z3536⟩,⟨Z593,Z1427,Z2341,Z3774⟩,⟨Z790,(R (R Z1630 u31 31) u64 64),(R u119 (R u117 Z2729 117) 119),Z3929⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4051,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1011 82),(R u98 Z1950 98),(R u61 Z3186 61)⟩,⟨⟨(R u65 Z441 65),(R Z4155 u115 115),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1286,(R (R Z2222 u111 111) u123 123),Z3591⟩,⟨(R u79 Z645 79),(R u61 Z1454 61),(R u109 Z2365 109),Z3829⟩,⟨(R u79 Z812 79),(R u98 (R u65 Z1689 65) 98),(R u117 Z2789 117),Z3950⟩⟩,⟨⟨⟨Z249,(R Z4073 u115 115),Z249,Z249⟩,(R u18 Z1094 18),Z2052,Z3323⟩,⟨Z512,(R u82 Z1329 82),Z2252,Z3642⟩,⟨Z671,Z1503,Z2472,Z3871⟩,⟨(R u18 (R u1 Z838 1) 18),Z1746,Z2947,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4017 u87 87),(R u1 Z99 1),(R u1 Z99 1)⟩,Z926,(R u98 Z1836 98),Z3013⟩,⟨⟨Z361,Z4101,Z361,Z361⟩,Z1186,Z2114,Z3488⟩,⟨(R u79 Z555 79),Z1401,Z2275,Z3756⟩,⟨(R u79 Z752 79),Z1540,(R (R Z2619 u55 55) u59 59),Z3915⟩⟩,⟨⟨⟨Z141,Z4036,Z141,Z141⟩,(R u18 Z981 18),(R u34 Z1917 34),(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z404,Z4140,Z404,Z404⟩,Z1251,Z2170,Z3542⟩,⟨Z601,Z1432,Z2345,Z3791⟩,⟨Z794,Z1646,(R u117 Z2736 117),(R Z3934 u115 115)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4057,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1025,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3220⟩,⟨⟨(R u65 Z449 65),(R Z4163 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2227,Z3614⟩,⟨Z650,(R u61 Z1467 61),Z2370,Z3847⟩,⟨Z816,(R u34 Z1723 34),(R Z2882 u55 55),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,(R u82 Z1108 82),(R (R Z2062 u103 103) u120 120),Z3328⟩,⟨Z522,(R (R Z1363 u31 31) u59 59),Z2256,Z3668⟩,⟨Z697,Z1513,(R (R Z2484 u111 111) u128 128),Z3881⟩,⟨(R u82 (R u65 Z864 65) 82),(R u39 Z1764 39),(R (R Z2960 u123 123) u125 125),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4004,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R (R Z1795 u103 103) u115 115),Z2969⟩,⟨⟨Z303,Z4087,Z303,Z303⟩,(R u82 Z1119 82),(R Z2085 u45 45),Z3359⟩,⟨Z541,Z1370,Z2262,Z3686⟩,⟨Z705,Z1527,(R Z2538 u115 115),(R Z3900 u87 87)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4023 u87 87),(R u65 Z115 65),(R u65 Z115 65)⟩,Z938,(R u98 Z1841 98),Z3086⟩,⟨⟨Z383,(R Z4118 u115 115),Z383,Z383⟩,Z1192,(R u34 Z2128 34),Z3498⟩,⟨Z565,Z1411,(R (R (R u109 Z2323 109) u111 111) u125 125),Z3762⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z1547,Z2654,Z3921⟩⟩,⟨⟨⟨Z176,Z4043,Z176,Z176⟩,(R u82 Z998 82),(R u98 Z1937 98),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R u1 Z417 1),Z4147,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,(R (R Z2196 u47 47) u59 59),Z3566⟩,⟨Z613,Z1439,(R u109 Z2357 109),Z3800⟩,⟨(R u79 Z805 79),(R (R Z1656 u95 95) u128 128),(R (R u117 Z2751 117) u125 125),Z3942⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4063,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u117 Z1059 117),(R u39 Z2016 39),(R (R Z3225 u125 125) u128 128)⟩,⟨Z471,Z1311,Z2233,Z3619⟩,⟨(R u79 Z656 79),Z1490,Z2435,Z3860⟩,⟨Z821,(R u98 Z1735 98),(R u61 Z2918 61),(R Z3982 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4010 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z909 82),(R u34 Z1813 34),Z2992⟩,⟨⟨(R u39 Z316 39),(R Z4092 u115 115),(R u39 Z316 39),(R u39 Z316 39)⟩,(R (R Z1151 u31 31) u55 55),Z2094,Z3399⟩,⟨(R u79 Z545 79),(R (R Z1392 u95 95) u123 123),Z2268,Z3706⟩,⟨Z717,Z1532,(R u34 (R u18 Z2561 18) 34),Z3904⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4028 u87 87) u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,(R (R Z965 u87 87) u115 115),(R u117 (R u109 Z1886 109) 117),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z387,Z4123,Z387,Z387⟩,Z1222,(R u98 Z2151 98),Z3506⟩,⟨Z585,Z1424,(R (R u109 Z2327 109) u125 125),Z3769⟩,⟨Z777,Z1617,Z2693,Z3925⟩⟩,⟨⟨⟨Z186,Z4048,Z186,Z186⟩,(R u82 Z1008 82),(R u98 Z1944 98),(R u61 Z3183 61)⟩,⟨⟨(R u65 Z434 65),Z4151,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1280,(R (R Z2219 u111 111) u123 123),Z3577⟩,⟨Z617,Z1444,(R u109 Z2362 109),Z3826⟩,⟨(R u79 Z809 79),(R u34 (R u1 Z1666 1) 34),(R Z2778 u53 53),Z3946⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4068,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u18 Z1083 18),Z2025,Z3317⟩,⟨Z497,(R u82 Z1323 82),Z2241,Z3637⟩,⟨(R u109 (R u79 Z660 79) 109),(R Z1498 u125 125),(R (R Z2458 u47 47) u64 64),Z3864⟩,⟨Z830,(R u98 Z1740 98),(R u61 Z2930 61),Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4014,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1827 98),Z2998⟩,⟨⟨(R u79 Z331 79),Z4098,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1182,(R u109 Z2103 109),Z3446⟩,⟨(R u79 Z550 79),Z1397,Z2272,Z3722⟩,⟨Z721,Z1536,(R u98 (R u82 Z2587 82) 98),Z3911⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4033 u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z972 18),(R u34 Z1910 34),Z3117⟩,⟨⟨Z401,(R Z4137 u120 120),Z401,Z401⟩,Z1236,(R u98 Z2158 98),Z3538⟩,⟨Z594,Z1428,Z2342,Z3784⟩,⟨Z791,(R (R Z1631 u31 31) u64 64),(R u119 (R u117 Z2730 117) 119),Z3931⟩⟩,⟨⟨⟨Z194,Z4052,Z194,Z194⟩,(R u82 Z1012 82),Z1955,(R u61 Z3187 61)⟩,⟨⟨(R u65 Z443 65),(R Z4156 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2223,Z3596⟩,⟨(R u79 Z646 79),(R u61 Z1456 61),Z2367,Z3830⟩,⟨(R u79 Z813 79),(R u98 (R u65 Z1692 65) 98),(R Z2805 u120 120),Z3952⟩⟩,⟨⟨⟨Z261,(R Z4075 u120 120),Z261,Z261⟩,(R u18 Z1095 18),Z2055,Z3324⟩,⟨Z516,(R u82 Z1331 82),Z2253,Z3661⟩,⟨Z692,Z1504,Z2474,Z3872⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1751 39),Z2948,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4018 u87 87),(R u1 Z100 1),(R u1 Z100 1)⟩,Z934,(R u98 Z1837 98),Z3015⟩,⟨⟨Z377,Z4102,Z377,Z377⟩,Z1187,Z2117,Z3491⟩,⟨(R u79 Z556 79),Z1403,(R u109 Z2307 109),Z3758⟩,⟨(R u79 Z755 79),Z1541,(R (R Z2620 u55 55) u59 59),Z3916⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4037,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z983 18),(R u34 Z1922 34),(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z405,(R Z4141 u115 115),Z405,Z405⟩,Z1260,Z2179,Z3543⟩,⟨Z603,Z1433,Z2348,Z3792⟩,⟨Z795,Z1649,(R u119 (R u117 Z2738 117) 119),(R Z3936 u120 120)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1037,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3221⟩,⟨⟨(R u65 Z450 65),(R Z4164 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),Z2228,Z3615⟩,⟨(R u109 Z651 109),(R Z1468 u31 31),Z2371,Z3848⟩,⟨Z817,(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨Z289,Z4081,Z289,Z289⟩,(R u82 Z1109 82),Z2064,Z3333⟩,⟨Z528,(R (R Z1364 u31 31) u59 59),Z2257,Z3670⟩,⟨Z698,Z1514,(R (R Z2485 u111 111) u128 128),Z3895⟩,⟨(R u82 (R u65 Z866 65) 82),(R u39 Z1765 39),(R (R Z2961 u123 123) u125 125),Z3996⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
