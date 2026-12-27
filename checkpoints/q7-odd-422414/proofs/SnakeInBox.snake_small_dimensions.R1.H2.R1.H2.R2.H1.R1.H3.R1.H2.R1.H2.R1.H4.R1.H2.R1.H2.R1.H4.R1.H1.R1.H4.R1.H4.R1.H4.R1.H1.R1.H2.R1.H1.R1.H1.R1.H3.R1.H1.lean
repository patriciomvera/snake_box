import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2259379 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7717953587) (lf 121510733439131) (lf 3178789)) (node (lf 9597698182) (lf 1548449) (lf 194621209362531) (lf 3309923)) (node (lf 6789122479188201341064) (lf 15906480331) (lf 68727060930605) (lf 138548666662936)) (node (lf 319495) (lf 14832836821) (lf 1135043461982863540) (lf 319495))) (node (node (lf 13356032135) (lf 12685090997) (lf 68725987057693) (lf 3522871)) (node (lf 1812127763) (lf 6912925767) (lf 127558852821158) (lf 3309933)) (node (lf 119857237680274) (lf 6510223437) (lf 1135037413930401964) (lf 2031736)) (node (lf 11879653513) (lf 118211661586583) (lf 136904768684216) (lf 11879653513))) (node (node (lf 9597722763) (lf 8120639529) (lf 139103322218653) (lf 3293509)) (node (lf 117108257235091) (lf 14027399367) (lf 132506789404841) (lf 3375481)) (node (lf 121506572181645) (lf 1008921229187940496) (lf 132506722107568) (lf 128658296356966)) (node (lf 7315267629) (lf 66526963769417) (lf 139104060407996) (lf 7315267629))) (node (node (lf 95118293049483) (lf 4094074909) (lf 106390194929471084095537232) (lf 3490135)) (node (lf 31338296188951) (lf 7181262859) (lf 1630361895557480490) (lf 3473791)) (node (lf 123705863938201) (lf 133605361361107) (lf 66528306159669) (lf 123705863938201)) (node (lf 166029477330958) (lf 136904298930377) (lf 3449251) (lf 166029477330958)))) (node (node (node (lf 9799024774) (lf 133602810945683) (lf 120960977551514) (lf 3326245)) (node (lf 82209907429028706310520840) (lf 12416589985) (lf 16242229475) (lf 3457383)) (node (lf 7969822190145161576584) (lf 14027432077) (lf 13429788193594314162220) (lf 126454307012636)) (node (lf 11275657350) (lf 16443416725) (lf 2039929) (lf 11275657350))) (node (node (lf 84122371432583) (lf 16443220149) (lf 123709890977997) (lf 3359035)) (node (lf 10403094675) (lf 127008023060679) (lf 127008761233574) (lf 3441009)) (node (lf 33537319477275) (lf 7583965201) (lf 62129722695729) (lf 136353804124246)) (node (lf 8560118009301034123400) (lf 972895731106496662) (lf 68727329235005) (lf 8560118009301034123400))) (node (node (lf 10403045515) (lf 16711622837) (lf 8265136760400524181660) (lf 3162443)) (node (lf 954862087519248530) (lf 14564335817) (lf 136905372803273) (lf 3539321)) (node (lf 8117414157133615939732) (lf 1728595) (lf 63228563054643) (lf 131957099724906)) (node (lf 11611234445) (lf 123709622509781) (lf 8658067577) (lf 11611234445))) (node (node (lf 112711552868493) (lf 8389107741) (lf 106390194929471083827036192) (lf 3391835)) (node (lf 48932092846089) (lf 129206375243915) (lf 129758144512202) (lf 119856431841296)) (node (lf 10805780625) (lf 133605361344659) (lf 13724936101522781667380) (lf 10805780625)) (node (lf 7583703081) (lf 9150593986187843240136) (lf 3383707) (lf 7583703081)))) (node (node (node (lf 9597689991) (lf 1482805) (lf 53332555817045) (lf 3457327)) (node (lf 114910844559497) (lf 178126521466952) (lf 57731273252903) (lf 3359083)) (node (lf 1946378251) (lf 8707854109071898132620) (lf 139104127639757) (lf 138548935098396)) (node (lf 3825606697) (lf 48934106488855) (lf 13872528070710125068344) (lf 3825606697))) (node (node (lf 110511187435657) (lf 170428060811302) (lf 121510733455517) (lf 3506491)) (node (lf 12013723795) (lf 126458200129735) (lf 62129454243881) (lf 3539313)) (node (lf 51131384602653) (lf 132506252353741) (lf 13577380161131920359472) (lf 131956025983066)) (node (lf 352267) (lf 53332287348821) (lf 14020102025498824769596) (lf 352267))) (node (node (lf 13624369291) (lf 16711622809) (lf 794719) (lf 3440975)) (node (lf 5838659603) (lf 14564270217) (lf 1080992019110232232) (lf 3391869)) (node (lf 1318945) (lf 63228026216531) (lf 1666395090623021106) (lf 136355548954736)) (node (lf 15906349229) (lf 136904298930391) (lf 8658034785) (lf 15906349229))) (node (node (lf 1171471) (lf 12684992669) (lf 123709622460577) (lf 3244381)) (node (lf 101715631349911) (lf 1679437) (lf 1062978719843958954) (lf 138548129792016)) (node (lf 160532187676712) (lf 5973385299) (lf 136905641320629) (lf 160532187676712)) (node (lf 11879686289) (lf 1794139) (lf 3490067) (lf 11879686289)))) (node (node (node (lf 11208351879) (lf 12416622771) (lf 68725718605853) (lf 3359031)) (node (lf 7674638256168252850316) (lf 14228750536) (lf 1612345848116068390) (lf 3506539)) (node (lf 10404368996933625331722) (lf 1504253957957566478) (lf 132507057627309) (lf 1884262)) (node (lf 12416524455) (lf 12617996332616565440534) (lf 136904835801273) (lf 12416524455))) (node (node (lf 900812294652502150) (lf 1515577) (lf 139103322218709) (lf 3178821)) (node (lf 14161436819) (lf 5973286983) (lf 66528037642281) (lf 3539315)) (node (lf 103914386186389) (lf 123709085524113) (lf 132506789224625) (lf 128657893703776)) (node (lf 11544125578) (lf 66526426882073) (lf 139104127525053) (lf 11544125578))) (node (node (lf 15944059559947) (lf 172627352502298) (lf 1843297) (lf 3162451)) (node (lf 83573018345606) (lf 6107537483) (lf 59930564976683) (lf 3359103)) (node (lf 53328528744465) (lf 12470512453668838203410) (lf 134156727763122) (lf 53328528744465)) (node (lf 3288653839) (lf 136903762043033) (lf 3227907) (lf 3288653839))) (node (node (lf 122891) (lf 139100905906333) (lf 123709555343520) (lf 3490145)) (node (lf 101715094446217) (lf 7315529805) (lf 62129722712141) (lf 119856968712216)) (node (lf 12081004712) (lf 14564368595) (lf 139104933028053) (lf 12081004712)) (node (lf 16174686353) (lf 12765570287955625000986) (lf 3522845) (lf 16174686353))))) (node (node (node (node (lf 1138823) (lf 63225475784723) (lf 120960977617098) (lf 3195173)) (node (lf 1187857) (lf 1515697) (lf 194621209395299) (lf 3342691)) (node (lf 7969714099905612644488) (lf 13758980237) (lf 68726792233005) (lf 1277980)) (node (lf 843815) (lf 16443449557) (lf 1117027414004367540) (lf 843815))) (node (node (lf 7305658333200028598407) (lf 12416622741) (lf 68725718556701) (lf 3211577)) (node (lf 5570224147) (lf 5839052807) (lf 1044962122311188646) (lf 3342701)) (node (lf 119857237680266) (lf 6510223433) (lf 1135039063399170220) (lf 2064508)) (node (lf 15637815465) (lf 118761685926086) (lf 2072701) (lf 15637815465))) (node (node (lf 10403029131) (lf 8120639513) (lf 139103053717661) (lf 3342661)) (node (lf 99516339658901) (lf 14564270279) (lf 136904835915977) (lf 3408249)) (node (lf 121508719730837) (lf 1080978823225868432) (lf 1085497268139327664) (lf 131956831289446)) (node (lf 7315365933) (lf 53332287234073) (lf 1139544861982818492) (lf 7315365933))) (node (node (lf 112710479093899) (lf 8389107765) (lf 106389051217826615441096736) (lf 3539287)) (node (lf 48930482233367) (lf 12175328519691929477130) (lf 130307900334283) (lf 3506559)) (node (lf 10805813393) (lf 133605361377491) (lf 68727329415221) (lf 10805813393)) (node (lf 166029074677774) (lf 123709622395033) (lf 3482023) (lf 166029074677774)))) (node (node (node (lf 1543626759) (lf 12081062034) (lf 990912328639266970) (lf 3359023)) (node (lf 82209907429036952849072140) (lf 103366442483872) (lf 16242262243) (lf 3506535)) (node (lf 7969822190145161560200) (lf 15906611405) (lf 139104396091627) (lf 128653330300956)) (node (lf 15436415143) (lf 9003002018649834406036) (lf 66528306077785) (lf 15436415143))) (node (node (lf 92919001325703) (lf 16443154581) (lf 139103322218715) (lf 3391803)) (node (lf 12013707411) (lf 118210990497927) (lf 1908841) (lf 3457393)) (node (lf 51129505521691) (lf 62128917192781) (lf 13577380161132188991568) (lf 123159932829786)) (node (lf 1400875) (lf 118761685827734) (lf 68726792364093) (lf 1400875))) (node (node (lf 11476787339) (lf 136901614280857) (lf 9298154428528259072156) (lf 3195211)) (node (lf 1237015) (lf 15638077641) (lf 136905372803241) (lf 3187075)) (node (lf 8117414157133615939724) (lf 50033618231379) (lf 1666395641519816786) (lf 136355146301546)) (node (lf 15906218155) (lf 136903762043093) (lf 8658067569) (lf 15906218155))) (node (node (lf 112711552966797) (lf 68723570810909) (lf 123709890961617) (lf 3473755)) (node (lf 84122774184073) (lf 129207314768011) (lf 129758144512170) (lf 123154966773776)) (node (lf 123705863905425) (lf 981902380739747986) (lf 13724936103172250435636) (lf 123705863905425)) (node (lf 7583703057) (lf 8265118743802991411352) (lf 3375377) (lf 7583703057)))) (node (node (node (lf 11208302727) (lf 4094107701) (lf 53332555817037) (lf 3506479)) (node (lf 6493974569610265067656) (lf 1679561) (lf 56631493189671) (lf 3391851)) (node (lf 6107144219) (lf 5436432455) (lf 139104127639725) (lf 1753174)) (node (lf 7046832169) (lf 12617996333166656897094) (lf 13872528070709319761976) (lf 7046832169))) (node (node (lf 110512261177481) (lf 170428060811286) (lf 139103053766861) (lf 3522875)) (node (lf 14161207443) (lf 117661167575174) (lf 66527500755017) (lf 3359091)) (node (lf 85837127663781805736280084) (lf 123709085556881) (lf 132507057856721) (lf 136354072559706)) (node (lf 876587) (lf 53332287348809) (lf 14020102025498287898684) (lf 876587))) (node (node (lf 13624500363) (lf 4094058523) (lf 6376087639) (lf 3457359)) (node (lf 5838659591) (lf 15638012041) (lf 1117020816129196200) (lf 3416479)) (node (lf 18143888220177) (lf 50033618214931) (lf 134706483716307) (lf 138554572243056)) (node (lf 15906218125) (lf 123709622509721) (lf 8657969249) (lf 15906218125))) (node (node (lf 1140973575) (lf 16980091053) (lf 123709823844560) (lf 3318163)) (node (lf 101715094462601) (lf 6241755211) (lf 129207784521898) (lf 85772107743256)) (node (lf 1417385) (lf 7852433491) (lf 139104664576213) (lf 1417385)) (node (lf 16174686381) (lf 51133398278171) (lf 3522835) (lf 16174686381)))) (node (node (node (lf 13355835527) (lf 12685058227) (lf 68725987057749) (lf 3408183)) (node (lf 7674638256168252850312) (lf 1630279) (lf 1612345298024710182) (lf 3539307)) (node (lf 120407060603027) (lf 1504253957957533710) (lf 139104127393965) (lf 1917034)) (node (lf 11342766217) (lf 119311441748167) (lf 136905574121688) (lf 11342766217))) (node (node (lf 900812294652559497) (lf 3825639449) (lf 123709890928797) (lf 3195205)) (node (lf 15944596496403) (lf 7047028807) (lf 13282196226605859799080) (lf 3277173)) (node (lf 121506572230805) (lf 132505178546321) (lf 132506990739664) (lf 131956428636256)) (node (lf 15704883371) (lf 66526963769429) (lf 139104597410012) (lf 15704883371))) (node (node (lf 24740957921293) (lf 172627352436762) (lf 53332555800657) (lf 3408215)) (node (lf 117657945956498) (lf 7181279307) (lf 1630362445917470794) (lf 3383707)) (node (lf 1297054836503805968) (lf 120410953392339) (lf 133605831098546) (lf 1297054836503805968)) (node (lf 2886000655) (lf 136904298930389) (lf 3293443) (lf 2886000655))) (node (node (lf 122887) (lf 1135011022027194524) (lf 1859683) (lf 3514795)) (node (lf 119307280490633) (lf 7315628109) (lf 62129722712109) (lf 123155503644696)) (node (lf 1368103) (lf 14832804051) (lf 139104933028021) (lf 1368103)) (node (lf 1080961228892078224) (lf 12765570287955624935450) (lf 3178785) (lf 1080961228892078224))))) (node (node (node (node (lf 1204359) (lf 417811) (lf 990912328639266970) (lf 3227941)) (node (lf 44532435656719) (lf 1515681) (lf 133606435250403) (lf 3359079)) (node (lf 7969822190145161576596) (lf 14832771277) (lf 13429734148749316948012) (lf 119857237147676)) (node (lf 6912532487) (lf 16443482325) (lf 1135041812513849524) (lf 6912532487))) (node (node (lf 1122313) (lf 16443187381) (lf 105181121517887267174711324) (lf 3277113)) (node (lf 82814444134824463330082835) (lf 6912794631) (lf 1044962122311188646) (lf 3285391)) (node (lf 119857170497674) (lf 7584096337) (lf 1974385) (lf 119861129461846)) (node (lf 15637881001) (lf 972895731106496662) (lf 68727329366109) (lf 15637881001))) (node (node (lf 11476770955) (lf 11511308765289616048152) (lf 139103053652125) (lf 3162439)) (node (lf 117108525703317) (lf 15638012103) (lf 136904835915945) (lf 3424633)) (node (lf 6936696433977169445004) (lf 1080987069898653840) (lf 1990771) (lf 136354877866086)) (node (lf 11879686315) (lf 66526963769369) (lf 1056863) (lf 11879686315))) (node (node (lf 95118293082253) (lf 4094009373) (lf 106390194929471084095537184) (lf 3211609)) (node (lf 48932092846103) (lf 129207314784459) (lf 130307900334251) (lf 3539327)) (node (lf 123705863938193) (lf 120410953375891) (lf 68727597867093) (lf 123705863938193)) (node (lf 1450033) (lf 136904298930329) (lf 3514795) (lf 1450033)))) (node (node (node (lf 2617368583) (lf 16241819827) (lf 120410617757850) (lf 3408175)) (node (lf 82209907429036952849072136) (lf 630857) (lf 1892455) (lf 3539303)) (node (lf 1269787) (lf 14832738445) (lf 132507057873101) (lf 131951865233436)) (node (lf 15436406918) (lf 48934106587207) (lf 13872528070710125199448) (lf 15436406918))) (node (node (lf 110511187370119) (lf 9002857885867424759956) (lf 123709890977949) (lf 3440955)) (node (lf 14161191059) (lf 127007083520135) (lf 66528037642343) (lf 3482023)) (node (lf 51131384569883) (lf 62128917192777) (lf 13577380161132188991536) (lf 126458467762266)) (node (lf 368683) (lf 118211594469526) (lf 14020102025498824900700) (lf 368683))) (node (node (lf 13624270987) (lf 12416524441) (lf 6510338139) (lf 3342667)) (node (lf 1677910035) (lf 14027399305) (lf 132506789159081) (lf 3219847)) (node (lf 8117414155484147122316) (lf 63227757764691) (lf 1666395641519816754) (lf 138554169589866)) (node (lf 11879686285) (lf 119311441764505) (lf 8658067553) (lf 11879686285))) (node (node (lf 918828891648401546) (lf 12685058205) (lf 123709890961569) (lf 3490139)) (node (lf 101715094462613) (lf 119860459298954) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 15100813465) (lf 1089988771796639890) (lf 139104933028083) (lf 15100813465)) (node (lf 62125695672337) (lf 9150562459341049888920) (lf 3490065) (lf 62125695672337)))) (node (node (node (lf 13355786375) (lf 7852204085) (lf 68725987057755) (lf 3522863)) (node (lf 7674566190327676371080) (lf 1745097) (lf 1612345848116297798) (lf 3441003)) (node (lf 6107127827) (lf 6375956551) (lf 139104396091597) (lf 1785946)) (node (lf 7046897705) (lf 12617996333166656897046) (lf 136905641238745) (lf 7046897705))) (node (node (lf 110512261243017) (lf 170428060712982) (lf 121510733389981) (lf 3350935)) (node (lf 12013756563) (lf 126457260597382) (lf 66527500754985) (lf 3391859)) (node (lf 85837127663781805736280076) (lf 132505178579089) (lf 132507057856689) (lf 138553095848026)) (node (lf 7181000715) (lf 66526963769431) (lf 139104664527069) (lf 7181000715))) (node (node (lf 7453250302387237781643) (lf 4093992987) (lf 778331) (lf 3490127)) (node (lf 118207768879251) (lf 8560262142083443769480) (lf 1117024664621220008) (lf 3441021)) (node (lf 53328528777241) (lf 63227757748243) (lf 134156727894226) (lf 53328528777241)) (node (lf 8707709976289488486540) (lf 136903762043081) (lf 3162371) (lf 8707709976289488486540))) (node (node (lf 1140973575) (lf 16980091037) (lf 123709823844512) (lf 3375457)) (node (lf 119307280507017) (lf 7315497035) (lf 1941613) (lf 1245208)) (node (lf 1482921) (lf 6241853525) (lf 139104664576181) (lf 1482921)) (node (lf 11879653521) (lf 51133398212635) (lf 3244315) (lf 11879653521)))) (node (node (node (lf 11208417415) (lf 12148170901) (lf 68725987057741) (lf 3424567)) (node (lf 7674638256168252833928) (lf 5839069255) (lf 128108608643271) (lf 3178861)) (node (lf 120407060603019) (lf 1504253957554880526) (lf 1135039063399415980) (lf 1966192)) (node (lf 15637749927) (lf 119311441748119) (lf 136905574121656) (lf 15637749927))) (node (node (lf 1812062219) (lf 8120639541) (lf 139103322218701) (lf 3227973)) (node (lf 29139004497941) (lf 5973352521) (lf 136905372803303) (lf 3342709)) (node (lf 121508719730843) (lf 132506252353681) (lf 132506990739632) (lf 136354475212896)) (node (lf 15704875146) (lf 53332287332377) (lf 139104597409980) (lf 15704875146))) (node (node (lf 86321394720907) (lf 172626681348122) (lf 53332555800609) (lf 3424599)) (node (lf 117657945956486) (lf 7181393995) (lf 1630362445917470762) (lf 3408255)) (node (lf 88521223381137) (lf 133605092925651) (lf 2007157) (lf 88521223381137)) (node (lf 166029477363750) (lf 123709622493337) (lf 3326211) (lf 166029477363750))) (node (node (lf 9664848010) (lf 1548473) (lf 63229100089443) (lf 3539297)) (node (lf 119309428007061) (lf 14027432139) (lf 68726792478765) (lf 131951596797976)) (node (lf 335911) (lf 16443416787) (lf 139104664330421) (lf 335911)) (node (lf 1466419) (lf 12765570287405265141786) (lf 3244321) (lf 1466419))))) (node (node (node (node (lf 1204363) (lf 942131) (lf 120960977617050) (lf 3309861)) (node (lf 44533509529617) (lf 1450145) (lf 15705358563) (lf 3424615)) (node (lf 7969822186296669536392) (lf 15906513101) (lf 13429788191944845393964) (lf 123155772080156)) (node (lf 127004935774343) (lf 14832803989) (lf 1135043461982617780) (lf 127004935774343))) (node (node (lf 13745036271623) (lf 12685058197) (lf 123709890978005) (lf 3309881)) (node (lf 10134659219) (lf 12027736550504451858438) (lf 127558852591782) (lf 3375473)) (node (lf 1286173) (lf 6510223377) (lf 70926084186217) (lf 123159664394326)) (node (lf 15637749897) (lf 118761685926038) (lf 68727329366077) (lf 15637749897))) (node (node (lf 13624254603) (lf 12416622745) (lf 9298167940976811344076) (lf 3211591)) (node (lf 954862087250813074) (lf 13490512009) (lf 128108608430249) (lf 3449251)) (node (lf 8117288054694580748428) (lf 1080987069898621072) (lf 64329148424243) (lf 138553901154406)) (node (lf 12684992683) (lf 103972048106303450790821912) (lf 25636634718) (lf 12684992683))) (node (node (lf 112710479126669) (lf 8389107757) (lf 106390194929471084095471648) (lf 3359067)) (node (lf 48932092911641) (lf 120410282221707) (lf 130307900137643) (lf 1179664)) (node (lf 15100813469) (lf 133605092909203) (lf 68727597867061) (lf 15100813469)) (node (lf 7583703085) (lf 136903761928345) (lf 3547567) (lf 7583703085)))) (node (node (node (lf 4764852231) (lf 16241811602) (lf 1810525) (lf 3440943)) (node (lf 97316510998665) (lf 696397) (lf 57731273482279) (lf 3309929)) (node (lf 1946378259) (lf 15906480269) (lf 132507057873069) (lf 136349911810076)) (node (lf 1384489) (lf 48934106587159) (lf 13872528070710125199416) (lf 1384489))) (node (node (lf 92919001391241) (lf 3825623063) (lf 139103053766869) (lf 3473723)) (node (lf 10403111059) (lf 127008023044231) (lf 62129454243913) (lf 3506545)) (node (lf 33537319477269) (lf 62128917192721) (lf 13577380161132188794928) (lf 128657491050586)) (node (lf 7181017131) (lf 1777753) (lf 14020102025498824900668) (lf 7181017131))) (node (node (lf 11476885643) (lf 16711622825) (lf 6510338135) (lf 3359055)) (node (lf 5838675991) (lf 15638143177) (lf 136904835670185) (lf 3375485)) (node (lf 8117414157133615890572) (lf 63227623530515) (lf 1666395641519685682) (lf 133057014022256)) (node (lf 15906250925) (lf 123709622509769) (lf 8658034801) (lf 15906250925))) (node (node (lf 918828892453707914) (lf 16980091061) (lf 123709890896033) (lf 3539291)) (node (lf 119307280507029) (lf 128656552321162) (lf 129758144315562) (lf 136349106503696)) (node (lf 15100813457) (lf 1089990970819895442) (lf 136905641320661) (lf 15100813457)) (node (lf 62125695639569) (lf 9150593986187708924056) (lf 3522833) (lf 62125695639569)))) (node (node (node (lf 10134610055) (lf 93091568025198314593337364) (lf 53332555816989) (lf 3391797)) (node (lf 7674638247921714299016) (lf 1745101) (lf 1612345848116297766) (lf 3457387)) (node (lf 6107127819) (lf 1504253957957566534) (lf 139104396091565) (lf 1835104)) (node (lf 11879653543) (lf 12617996333166656798742) (lf 136905641238713) (lf 11879653543))) (node (node (lf 900812294115631238) (lf 170427658059798) (lf 139103053766813) (lf 3547567)) (node (lf 14161240211) (lf 1646665) (lf 66528037642313) (lf 3424627)) (node (lf 103914654638235) (lf 132506252353737) (lf 132507057660081) (lf 126458870415456)) (node (lf 129204227498123) (lf 53332287348761) (lf 139104664527037) (lf 129204227498123))) (node (node (lf 1155085) (lf 172627352502314) (lf 778327) (lf 3539279)) (node (lf 118207768879239) (lf 1663051) (lf 1925227) (lf 3539325)) (node (lf 53328528777233) (lf 63228026183699) (lf 134156727894194) (lf 53328528777233)) (node (lf 3288686631) (lf 119311441666201) (lf 3187075) (lf 3288686631))) (node (node (lf 139279) (lf 139100905971869) (lf 123709823778976) (lf 3473761)) (node (lf 119309428007063) (lf 6241787981) (lf 68727060930667) (lf 117657945423896)) (node (lf 1482925) (lf 7852466261) (lf 134706483601589) (lf 1482925)) (node (lf 16174686377) (lf 12765570287955625001034) (lf 3490077) (lf 16174686377)))) (node (node (node (lf 13355901063) (lf 16443154611) (lf 53332555702301) (lf 3473719)) (node (lf 1204243) (lf 6912811079) (lf 127558852821190) (lf 3244397)) (node (lf 85772310036618) (lf 1712209) (lf 1080994218401956012) (lf 1982578)) (node (lf 12416589993) (lf 119311441649815) (lf 136905573990584) (lf 12416589993))) (node (node (lf 5033287691) (lf 3825541145) (lf 123709890863261) (lf 3260741)) (node (lf 86321931657363) (lf 7047159881) (lf 132506789404873) (lf 3252619)) (node (lf 103914386137229) (lf 1080987069898653896) (lf 132506990543024) (lf 138553498501216)) (node (lf 4094042157) (lf 66526426865689) (lf 139104597278908) (lf 4094042157))) (node (node (lf 95117487743115) (lf 1548349) (lf 53332287299617) (lf 3473751)) (node (lf 117657878806662) (lf 6107521035) (lf 1630362445917274154) (lf 3441023)) (node (lf 10805813401) (lf 118211795902611) (lf 68727597867123) (lf 10805813401)) (node (lf 166029477363726) (lf 136903762026649) (lf 3350935) (lf 166029477363726))) (node (node (lf 9664848006) (lf 1548465) (lf 194620672491619) (lf 3162467)) (node (lf 119309428007049) (lf 14832738507) (lf 68727060930637) (lf 136349643374616)) (node (lf 6912548903) (lf 14295916693) (lf 1135043461982863572) (lf 6912548903)) (node (lf 434227) (lf 121510733439179) (lf 3293473) (lf 434227))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc5a3aac3630745 0xa623abc32508a2 0x1b6c34247598592 0x1d6e363860e8d0b) (w 0x1b1c362475d8d0e 0x1d7e16483ee8d8b 0xa623b0c485093d 0x1b6c305476387ae)) (q (w 0x1d96256858c8c17 0x1d9e2f486d90b8d 0x19d436cc6db0db1 0x1dae23487698b8e) (w 0x1b9a314c6db0c51 0x1a223b6c71d065e 0x1dc624d876f8bc6 0x171c36cc6d90d81))) (q (q (w 0x1dd60ce84d48ee7 0x1a9a3bbc2fd0eb1 0x1afc34f47798db6 0x1dee14885070c7a) (w 0x7722f6c67b0bd9 0x182c353477d8306 0x1b8e37185c68eff 0x77a3c0c0d70755)) (q (w 0x8942c347838366 0x159c13185ae8f0b 0x12e429647878b92 0xb241d5478983d2) (w 0xb0415a478b8582 0x1e3e10c820a8f1b 0x1dda3c8c50b0a75 0x101c23a847706f2)))) (q (q (q (w 0xf642d047938812 0x17a62f486ce8f2b 0x19e23cbc2750e45 0x1ab432947998cf6) (w 0x1e6e19b84788ca7 0x184c32ac67b0ca9 0x17862f0861c8f3b 0x19d4333c6db0ccd)) (q (w 0x17962f286308f3f 0x19b23d0c6d30c55 0x199c36745e58bca 0xa442ef86428f47) (w 0x1b7c2e347a58c12 0x10f421c82988dbf 0x1d8e1e687628f4f 0x18423c9c42b0f25))) (q (q (w 0x1c09047a98bc6 0x115c38941218246 0x186636d86188247 0x1b8232ec6c70cb9) (w 0x18462e386110d5a 0x179c30a47ab83c2 0x1eb621982988c2b 0x167a3d7c6d30da1)) (q (w 0x1b3430147b187b2 0xa42301c1710c46 0x177c30446238c72 0x2cc20345df82e2) (w 0x1ece2b6859e8c13 0x8dc12c87a10c35 0x1ede2b685568f6b 0x19a23dcc6db0c9d))))) (q (q (q (q (w 0x196e32d87bb8da6 0x166a3dec5c90e45 0x174439047bf8ada 0x174c39e47c18e2e) (w 0x145429f47c38b9e 0x18763ad861c8f8b 0x50c064475b83c2 0x19423e3c227070e)) (q (w 0x12b424c46518d8e 0x1f2e23e871a8f93 0x11f439c47cd8e3e 0x1f4621a81468f9f) (w 0x14ea3c6c78d0a81 0xd7c1d347d38a32 0x6742a0435f879a 0xb2c26947d5832e))) (q (q (w 0x1d423ebc53f0a7a 0x1f0e3e1873b0ba2 0x1f6616482cf0a81 0x122a3edc5e30d55) (w 0x1caa3eec05109de 0x1f7e383873f0832 0x1a423f0c3070a45 0x1f8e36086918db6)) (q (w 0x1f9613481b304b5 0x18b43f3c6c70d6d 0x11402580928fd3 0x1b6e36d86b28fd7) (w 0xa623f6c35b0749 0x1b4c30d47ef86b6 0x1aca3f9c6b50fe3 0x1ebc36145e98bd2)))) (q (q (q (w 0x78a359c58f0b5a 0x1b2c2ea47f58c3a 0x5c400086010fef 0x1fee2af87208ff3) (w 0x1c5a3fec6d30d69 0x1b6c36047ff88a2 0x200e0d981e29003 0x1c8a402c2d1006d)) (q (w 0x175400047fb8ff6 0x157c2a745d58bae 0x201e369860c8baf 0xa6c1d2462b8c56) (w 0x202e103825c9013 0x126a2f3c5e70c65 0x18a436746338306 0x178e2f1861e901b))) (q (q (w 0x203e027805109e5 0xd02408c7f30a9d 0x204e29e853f0596 0x12e025804d09e5) (w 0x13aa40ac4ad0b25 0x1de432748178a16 0x1de62ae85ba8c9f 0x20662ae825f0b7d)) (q (w 0x1eb240dc50b0b75 0x207620187ad885e 0xe9240fc3830b05 0x1ad21d2c76301aa) (w 0x15742df46b5900e 0x208e35686969043 0x20962e082290b75 0x9622f1c5e30d11)))))) (q (q (q (q (q (w 0x6cc26f4689840e 0x20a63698692904f 0x14dc28f482b8c36 0x20b627a85c08a6f) (w 0x1b1c34a482f84be 0x179c12b46b78d6e 0x20ce25f853a9063 0x128a3bfc77f03bd)) (q (w 0x201c34944a382f6 0x201e0c182308d27 0x196241ac3850b81 0x1b2c32446598d96) (w 0x20562e288148c93 0x103241bc4f70b65 0x13dc297483986c6 0x1b1e36386869077))) (q (q (w 0xeb241ec4290531 0xa6241fc01d0042 0xb0c1d348418702 0x211617f84069087) (w 0x14ec29f81a309a5 0x21261c18298908f 0x212e1e483cf0531 0xa6230ec61d03b9)) (q (w 0x1fc4334484d87c2 0x1644400854e8cd3 0xdec14c47f18abe 0x168411285849003) (w 0x109c41e484f8b36 0x214e2f1823490a3 0x134242ac4ab0b41 0x215e2cd859f034a)))) (q (q (q (w 0x18e242cc82309bd 0x1fde14880010fee 0x216e0ff82050ff1 0x51242ec2290b0d) (w 0xa6242fc06104e2 0xb2c14c4861866e 0x11e4182847490c7 0x219e255859c90cb)) (q (w 0x11d23d2c7a502e1 0x16ea434c4770592 0x187411b486b8706 0xce01982988c3b) (w 0x1aba436c2c30565 0xd8c1d346af8cf6 0x21c63b1878090df 0x16fa439c3850aa9))) (q (q (w 0x6942cf48758856 0x210c1d648778b36 0x2116422840c9087 0x11da43cc0b5023d) (w 0x164243dc16f0666 0x157c36cc5c70db2 0x21fe3b4846490fb 0xfdc440c7bb0db9)) (q (w 0x19a411948838b8e 0x19a61a8820707f2 0xb6616c82df0fed 0xbba16fc3d1074d) (w 0x2216203840300a2 0x11cc23a81650685 0x1482443c297052a 0x7dc29e48898616))))) (q (q (q (q (w 0x223627b84da9117 0x1fda447c4bd0a81 0x171a1a9c3530696 0x224635686e18dc2) (w 0x224e1f183dd0531 0x213244ac4ab0a81 0xcc4430484d87b6 0x14ec0e7888890c3)) (q (w 0x1ab433548978a82 0xb7427083f70d2e 0x26400880388d2f 0x14442744011813a) (w 0x19e635786788d5b 0x1abe257832d0a55 0x156244cc32508cd 0x14aa44dc55d03fa))) (q (q (w 0x1304250489d864a 0x22861918468913f 0x21fa451c6dd0b8d 0x105443f48a58842) (w 0x1b4436986dc914f 0x16b436ec5c70da3 0x190e32182909153 0x16ba455c0290201)) (q (w 0x61c44f48ad8d9e 0x166a0c3c1790a46 0x2c406c489f8a66 0x198633d8660915f) (w 0x1b462e386d10b65 0x974458c5e70dc9 0xad41d148b38b8e 0x188631b8620916b)))) (q (q (q (w 0x22de2e382330dca 0x1b4245cc0cf0486 0x7c1d346d184d2 0x9a412c48bb8746) (w 0x22d645d88b4917b 0x215a45fc3af0745 0xf4423948c187a2 0x23163b987649187)) (q (w 0x14ac355c8910d55 0xc2c18384729123 0x19fc3658638918f 0x12b424a46398522) (w 0x12840cc85a09193 0x18f414848cb898a 0xc943b484608c7b 0x128401082b2919b))) (q (q (w 0x1dd425448cf893e 0x12f42cd4775893e 0x234e2b685ba91a3 0x100a46ac3d11169) (w 0xa4246bc2e50852 0xb9420146418c82 0x156c10f858691b3 0x1dcc2c948db8aaa)) (q (w 0x207246ec2430ee7 0x7043bd48df85ca 0x23861e588b48ef7 0x11d2336c67b0cd9) (w 0x171a471c59f050a 0x5bc1a148b19162 0x22c6458825891cb 0xbb2473c42f0b75))))))) (q (q (q (q (q (q (w 0x23a627584e900a6 0x16ea328c6510d0d 0xfe2343c5730872 0x11e2440c5c71102) (w 0x14f2475c4770702 0x1e9c2dd48ed8956 0x23c6150831691df 0x233a479c2a10ead)) (q (w 0x23d646184730b2a 0x1d9247bc4bd0a75 0x3541af47658b9e 0x1e262e7878886bf) (w 0x229a443c43b110d 0x176c00048a7889a 0x17762ee80008bb7 0x292000c5d90001))) (q (q (w 0x17cc05245d98be2 0x17c63008170814b 0x5c22f9c60502e1 0x185c10b41718c0e) (w 0x180631d8290842f 0x171a148c63f0521 0x1b4c10b45c78dca 0x17de33d85f6842f)) (q (w 0x17ba2ecc67b0bb1 0x18dc2fc45ef8c6e 0x29631b80a48bf3 0x1912302c6cb0cfd) (w 0x1b3432546078d96 0x180636686008c2f 0x17ca000c6bf0001 0x1afc31e45f38d7e)))) (q (q (q (w 0xa4635282908c6f 0x176a2ffc6730bfd 0x19cc32045db8ce6 0x177631a85dc8c77) (w 0x1f7229bc3070a6d 0x17344534635809e 0x18fe22986688c7b 0x14fa320c7bb1145)) (q (w 0xabc1b54645850e 0x23c2325c0b90012 0x134c2a0466985ba 0x19ce29081cf02e6) (w 0x220a33dc1131179 0x2e42ab467f85ba 0xc2c29f46a586d6 0x1b2e15e87a48d7f))) (q (q (w 0x8ca366c6ab0a5d 0x145442346d38c42 0x1f761bd88728dcb 0x21ce2ab837d0ab5) (w 0x14ec2a081cf0a41 0x229e0e8851e9107 0x44c2d987a307f5 0x234245ec2690832)) (q (w 0x2cc1b548f18ade 0x23ee23d855a91f3 0x11da47ec5dd0d05 0x23fe21f833302ca) (w 0x7f4480c3490ab1 0x24160bd84a69207 0xd2447d49078956 0x12f444b48fb83fa))))) (q (q (q (q (w 0x1b3627b86cc9213 0x101a485c2870a81 0x243e086890d8692 0xeb2488c2fd0805) (w 0xf6c4784913855e 0x245e1b08884922b 0x246603a82a50635 0xfe248dc6dd0b61)) (q (w 0xfe248ec5b10f46 0x247e2d8867b0a8e 0x13cc490c1cb0a45 0x249606783949247) (w 0x1a82347c63b0d1d 0x70e0e185050c76 0x2232282c8fd08fd 0x157c23e87650fc6))) (q (q (w 0x1f8e18f84768d43 0x13fe28084ff0f49 0x19ea493c4f70a55 0xa142cf49298bce) (w 0xe9a496c37d1257 0x44c48f492f8692 0x8a42e0491f8832 0x24ce11485829263)) (q (w 0x53c0a580a9018d 0x16ec49985c0926b 0x24de17f84e89267 0xa9a49cc2750b81) (w 0x13d449c493b801e 0x24fe0fc853e927b 0x250622184450531 0x11ec2a849438b82)))) (q (q (q (w 0x1a8e2ef86a2928b 0x24cc435c38110d5 0x252627b85ac928f 0xeac1d180b306dd) (w 0x127a4a6c2a91297 0x25324a7c2a9097e 0x11ec2a6494d852a 0x254e06583a692a3)) (q (w 0x163a4aac2a9093d 0xa4c4744957847a 0xb14160853a92b3 0x14fc165853c92b7) (w 0xc6449d831692bb 0x1e0615787809277 0x12ac4afc1f90a81 0xe5c005831c92c3))) (q (q (w 0x121427449638546 0x15cc1ae855492cb 0xbdc179831692cf 0xfc00585dc92d3) (w 0x16fa4b5c31b062e 0x28c1ac496d84de 0x10221acc393072e 0x10924b7c11d05d6)) (q (w 0x13a2212c6370ce2 0x5e2338c50d05ca 0xfc171497184da 0x1dea4b9c31b062e) (w 0x12b4295853105f6 0x25de14d83aa92eb 0x25e617d82f309b5 0x6224bdc1f90515)))))) (q (q (q (q (q (w 0x16d429d497d803a 0x260615483a292ff 0x25224c1c7dd11b5 0x47441c49498abe) (w 0x12a416284a0930b 0x259417f88e8930f 0xabc1d54989890a 0x256e4ad83a29317)) (q (w 0x263616482cf0f21 0x256a4c7c2cf0a75 0x16f24adc50b131a 0xdb24c8c8e90aa6) (w 0x235c4c9c409016e 0x265614b842905ca 0xdaa4cbc86108ed 0x150a4ccc2ed000e))) (q (q (w 0xf2423a499b89ea 0xb044a5499d932e 0x12fc441499f852a 0x26343cd49a18526) (w 0x269628a89329347 0x1c05b82ef0811 0x12221b6c88506da 0x142c3c888e9097e)) (q (w 0x42c05380c8934f 0x108423340a78212 0x10d421882988193 0x13cc18589209353) (w 0x1da4233492189d2 0x25cc32486228ed3 0x8601081889357 0x127a4d6c5150b75)))) (q (q (q (w 0xeaa010c4a10042 0x167a4d7c2a907aa 0x26ce11c89b1875e 0x14ea4dac8cb0041) (w 0xa624dbc50d066a 0xf2c14c49b98992 0x13c0dc49bb87aa 0x25562618954937b)) (q (w 0x26fe20d83b108c1 0x270624f82c3119d 0xf7e1f383df0531 0x12f44688385109d) (w 0xe0418287589387 0xa54264884e8eb3 0x271e286853a938b 0xa624c9c9930805))) (q (q (w 0x16824e4c5c10a22 0x46c20349cb84a2 0x273e1be8884939b 0x129400e81990311) (w 0xb9435649d18756 0xa54165884e8d5b 0x2756114858493a7 0x144c13cc2790b81)) (q (w 0x276612785a093af 0x276e26881750b09 0x271a4eec8610f21 0xc7c29f49c790c2) (w 0x278624289b493bf 0x16fa4f1c7ad11a5 0xc0420149e583a2 0x18e424049e78616))))) (q (q (q (q (w 0x27ae3cc869893d3 0x249a4f6c3050531 0x1dbc24a4927864a 0x27c6032809293df) (w 0x234a4f9c5170b79 0x15524fac2990a2a 0x12144aa46a58d4a 0x247e134891e93ef)) (q (w 0xa624fcc1cb0371 0x15e414c49fb86fa 0x27fe28985bc93fb 0x1022492c3b71249) (w 0x14444994a019352 0x157c2d84a038532 0x281e14a8448940b 0x5fe25a817f092d))) (q (q (w 0x101a504c2ff1081 0x12f44f04a0b816a 0x2634435829893c3 0x67c2a0498d8a16) (w 0xa4c14b83e8941b 0x19ce180867287d3 0x211a507c21b0415 0x130444546738ce6)) (q (w 0x200617f88009423 0x1dd24e6c3691399 0x2692509c49f059e 0xc1c45349a5852e) (w 0x14c2453c5bf0b76 0xd441ca46798cf2 0x17962f2825a942b 0x280a50bc0cf0469)))) (q (q (q (w 0xf843d34a038f4e 0x168250cc47908ee 0x15d42df4a1b850a 0x287e2ba85bc943b) (w 0x96a34cc6550d31 0xc2c29d4a218bce 0x33c31f4a238532 0x289e25e8a1a944b)) (q (w 0x1612514c1cf0b79 0x28b62ce8a2b8706 0xfe2517c30300d9 0x2cc0044a318226) (w 0x12142794a33803a 0x28de13485b2946b 0x13fa51cc2dd07f5 0xa6225bc4b70972))) (q (q (w 0x11cc25cc43f0876 0x1f1619a87c49477 0x155251ec4390b81 0x121451fc38306f2) (w 0x20f61c0883c9483 0x290e1ed89c71099 0x23e24efc4f513bd 0xb7427048f986f2)) (q (w 0x52c054814e948b 0x259424289228153 0x291e16782989247 0x1b4a524c58b0b59) (w 0x55c3814a4b8196 0x1f94406883682af 0x1eb42034a4d84d2 0x2946103854c949f)))))))) (q (q (q (q (q (q (q (w 0x276e42789db10ad 0x8d2529c4f50a5d 0xeaa3f9c54b0fe6 0x126a519c3a31466) (w 0x1dfa2f1c2350bc6 0xd023bfc83b0366 0xe042034a5585fa 0x2c40044a578532)) (q (w 0x10241bd89ec94b3 0x87c10549ed881a 0x16ba52dc55b0aaa 0xd8c2ad4a5d89fa) (w 0x155410f855a94bf 0x82c2ad4a6186c6 0x295a530c36314c2 0x6740c44a57908a))) (q (q (w 0x1fe224fc49f0952 0x210c52b4a638302 0x18ac12b4a65874e 0x13cc4fc84e894cf) (w 0x29ae154829894d3 0x16fc2de830b0891 0x29be23e854a94db 0x153a538c7e90a9d)) (q (w 0x1ff42a74a73840e 0x29de30a81dc94eb 0x78a53cc2070461 0xebc4bb4a6794ce) (w 0x6400d84a892ef 0xe9c1548a568033 0x60c39b4a57875a 0x225618f889494f7)))) (q (q (q (w 0x29f60ff826304ad 0x16602c805b0ff1 0x167202dc78f0b3d 0x16c523c78f148e) (w 0x15b42ab85550172 0x144450785bc94ff 0x16c51f8a7e9503 0x155c2aa80b91502)) (q (w 0x2e45234a7f8ada 0x28fe51f85570aaa 0x291e275830109e5 0xc24f839b0565) (w 0xa4c28684d10372 0x291c105817702ea 0xba40dc44d18172 0x5dc2ce84d109d2))) (q (q (w 0x28fc523820b0f1e 0x13462ab85550172 0x14c251fc0770dcd 0xca43754a818652) (w 0x2a0e033809c8dd7 0x2a1617284290811 0x127a543c50f09d5 0x2a2617680030566)) (q (w 0x155405c84d100b5 0x172c295405b8aae 0x2a2e192831889a3 0x171a44ec5d31139) (w 0xa8438c48319062 0x15041838520951b 0xa6c2544a8f8a7a 0x2a4e1bd836a9523))))) (q (q (q (q (w 0xbbe206884505dd 0x40a41ac8350b05 0x27942dd4a95805a 0x160641a858093cb) (w 0x20d620a84170e21 0x1502034c0690139 0x1ee418c4a9790c2 0x177c34184809533)) (q (w 0x2a7616e83169537 0x2a7e124824f02f1 0x20d438284210e69 0x11d4432844a906b) (w 0x2a8e2b685bc9543 0x2402552c30b0a3d 0xa5422549018aba 0x20d43ef4aa78526))) (q (q (w 0x20d655388688fbf 0x16fa554c4f70e35 0x11d2552c5bd154a 0x22ec06c4aab875e) (w 0xce414c4aad874e 0x72c0bc43338666 0x1e9c3d68448955f 0x2ac61c28941060a)) (q (w 0x64410982f70d95 0x16bc2d6852b037e 0xd1a0c8c5cb0a5a 0x155a0dfc3450526) (w 0x14b2112c2250432 0xc408142f7895a 0x130c4da434582d2 0xa5443089a0868f)))) (q (q (q (w 0x6640cb828a8d97 0x2ace43982988333 0x24c628589311035 0x2ac62de8ab10b81) (w 0x257255ac4bd0a79 0x47a55bc51703e6 0x9cc5584ab980a2 0x167255bc517156e)) (q (w 0x14f255dc57b0492 0x21dc2d085b5033e 0x132c5064abd8996 0x25fc2ce4a0d8eb2) (w 0x132c55e8759141a 0x2836430847292ff 0x16f255ec4cb13b1 0x9242cf4abf8a16))) (q (q (w 0x2af40bc857b1583 0x25b62ca896c9587 0xa6428a826f0b79 0x16540bc896d0702) (w 0x25b656184cb0992 0x25b455d897f02f1 0x2aee0fb854092ff 0x15e4562c24f0b39)) (q (w 0x7dc29e85150532 0x2b0c0bc8abb0592 0x8842ce4abb92da 0x25fc55d857b0b7e) (w 0xb7438a496d92da 0x2aee19d829892ff 0xad2561c6510929 0x2b1e1b7894b000a)))))) (q (q (q (q (q (w 0x22462e584f71121 0x16a13bc2770b7d 0x10cc2dd4ac9890a 0x2b3616784d49597) (w 0x1c52567c1b309b9 0xb0c3b04ad1882a 0x1c5344ad3859e 0x156c2b88a698416)) (q (w 0x53256ac4850aaa 0x29a256bc70304be 0x13540104a69890a 0x2b6e02981b895b3) (w 0xbb42e0829711b5 0xb141598a571312 0x2b6c0b981c70042 0x1405c80b50162))) (q (q (w 0x2b7602984e7090a 0x236c35285750415 0xabc17682970c96 0x12140298add0012) (w 0x15542bb820a8c97 0x192c172829906c2 0x121456e8009055a 0x141b5464b80a6)) (q (w 0xd9c0044add8566 0xb9456e4adf855e 0xda40044add8532 0x2b7414982ad11d2) (w 0x192c2ad887315be 0x139e24284e700a6 0xda4325c2eb0011 0x1e740f049999332)))) (q (q (q (w 0x2b8e003820a95c3 0x2b8c1768a0b0011 0x156c46d821f0b6a 0xaa415689990aaa) (w 0x139c52384eb052a 0x295c1594a0b890a 0x295e00280b50162 0x233c0b98a8709a9)) (q (w 0x295c00482af030e 0xd842aa85770ae6 0xa6443984eb05d6 0x12142738a471416) (w 0x16bc20c8ad6830f 0x17243b386cf0b5a 0x1554391855d0712 0x144159835d12ce))) (q (q (w 0xbb422a8003008e 0xa643ee81870e2a 0x13ac52384f51416 0x61e390848509ce) (w 0xd742aa857714d1 0x2b621c4c48510e6 0x82c2ab44e782ea 0x143428884e70b0e)) (q (w 0x1c15983890532 0x12140c389650006 0x13cc4fc89648713 0x61c1c484e7890a) (w 0x28fc0f280968713 0x1c72505c1e303ba 0x28fc18d83290a82 0x8252bc0970dce))))) (q (q (q (q (w 0x184c32a8a57032e 0xa6c02580451416 0xb040c384f30356 0xaa409182c7058a) (w 0x12141c4898702f6 0x5e20c3c18709ce 0x13cc0e583899196 0xb0c156899912ca)) (q (w 0x15c42b784850526 0x131455742ad830e 0x2b744678a4712ca 0x121456f82ad0532) (w 0xab60c385710ade 0x195a273cad5030d 0x5343ab87031252 0x230c05a80ab0e2e))) (q (q (w 0x7f414d82b30012 0x2ac002820a8157 0x23dc38e81b9038e 0xbfc18083030e2a) (w 0x139c16b82e505fa 0x15c42b78299148e 0x2ae242855b030e 0xe2424281730041)) (q (w 0xab405582c30986 0x1c8c0c384850ae2 0xab605c820a8157 0x2ae0c380ab1591) (w 0x82a1c4c48514fd 0xe2405580070ae2 0x61c242805b030e 0x295c3ce8a0a89cf)))) (q (q (q (w 0x5e43f081970336 0x5ec0d581cb008a 0xa641548998919f 0x2ac00184f3148e) (w 0x21cc2ad81870712 0x1ffa494c48509ce 0x1f84467829311ea 0x12c14d89231242)) (q (w 0x1314250805312ca 0x2ac49481b702f2 0x139c2ab85710712 0x232a025c485030e) (w 0x12c28682990fb2 0x5e426284a1032e 0x24a402981b712ca 0x139c2ab88730ae2))) (q (q (w 0x12140c383890156 0x143425f82988097 0x1214001849e80a7 0x61e4fc80ab8096) (w 0x139e05581770371 0xdac465c005093d 0x28cc242804b06fa 0x130c2ca829905ca)) (q (w 0xab42ab88730b0e 0x168c0c389650156 0x1d8424284a909ce 0x232c10548cf8096) (w 0x61c4ac84d49197 0x155c46787230ada 0x139c465855b06d2 0x1d8424284a9033a))))))) (q (q (q (q (q (q (w 0x2adc29f43698096 0x182c3538a8091eb 0x25c37381eb03ba 0xb2c16980090032) (w 0x1c7426a83690b9e 0x1c8c2b6872111ea 0x232c2ab855b119e 0x139c0bc81c50392)) (q (w 0x12ac0d580ab030e 0x1214254819d02f6 0x15a200cc04b0ec2 0x79c2ef83bf0d7a) (w 0x14b43c485930b1e 0x187c30c87db0d82 0x41c37a82430462 0x12a40bd849f003a))) (q (q (w 0x7f410c821d0b9e 0xb4c10885750aae 0x1c7426a8a1302f2 0xe2428585130e42) (w 0x67425585450b46 0x13d402587610952 0x25e242801909d6 0x155c242804b1195)) (q (w 0x67426a82950b0e 0x5dc02587610952 0x13ac04b8a470a46 0x16a04bc4850032) (w 0x1d8426182990ade 0x121400c8a470096 0xd845444097812e 0x5e42bb855506ba)))) (q (q (q (w 0x25c25f8a8700a6 0x12c3b084a9033a 0x6427584f3148e 0x130c14c4019890a) (w 0xed42d087208097 0x1dc43704053875e 0xee437d409788fa 0xedc39e40ab876a)) (q (w 0x1bda055c0ab0dfe 0x1bd2083c727078a 0xa8424c4187878a 0xa5414b8342833b) (w 0x2ac0838728843b 0x41e16e874c8157 0x22d21b4c6a70a55 0x11e21dfc3a3058a))) (q (q (w 0xad41d44499859a 0x1c0c19780c88753 0x5440b4815f0dce 0x139e13889708193) (w 0x15a601580d70211 0x15de14988930f35 0x7dc2c9c1f302f1 0x186619e8a3e8c17)) (q (w 0x1c7a37bc24902f1 0x132c54746fb8032 0xe8c16285a08e4f 0x1dc616380368e53) (w 0x1a9c207882d0a5d 0x232e1928767119a 0x170213bc57504ed 0x6ac27748cf8a22))))) (q (q (q (q (w 0x248e425847891eb 0x24a6430833303f5 0x8b24acc0c30215 0xe1423a49998aba) (w 0x21224fcc3db0b3e 0x1d6455885bf060e 0x73c29b48498592 0x23e61ce88f88a6f)) (q (w 0x239a505c047145d 0x172c41d48e78ae6 0x28162e48a049077 0x285241bc5cb106d) (w 0x1154334445388a6 0x26fe22789be8cd3 0x22624cfc2c9133d 0xf5439448998ba6))) (q (q (w 0x249e2e989268e53 0x1c9a50ac5cb1499 0x173c462472782e6 0x21f62e4887c918b) (w 0x258a34bc4550d2d 0x174c466496388ae 0x3262e980c8919b 0x1fa465c4511195)) (q (w 0x37203ec07d0006 0x1aba03fc0db000a 0x17344df40db8ba6 0x1abe227892481bb) (w 0x2262492c4511515 0x173c4a4489988a2 0x233622888cc9293 0x269a33fc4550cfd)))) (q (q (q (w 0x172c3bf49a78526 0x25d62e789748eff 0xc6a465c5d31195 0x113c150832700ee) (w 0x21cc2c38556889f 0x26fe23e849690e7 0x148626982930a41 0x1356250898709a9)) (q (w 0x28be38b816f0dcd 0x13a2526c3250652 0x23252bc4eb15b6 0x1c82013c02700ea) (w 0x1d625584ad0b3a 0xe9a534c2691409 0x58c3814a8786fa 0x145c2c089f29513))) (q (q (w 0x2abe21f884a9517 0x163a2c2c37d0b09 0x2f402c4ab7895a 0x4d609a81330176) (w 0x2102564c3631175 0x2b561d383ad0586 0x2b5e2bc83810b3d 0x2b6616582c90b41)) (q (w 0x2256dc1eb0dcd 0x14845474add815e 0x172436e8a048a43 0xfe448085b08dbb) (w 0x1b8c3b3866d0d9e 0x1c6a56fc4551203 0x2b9638f8ae38032 0x13142ce8a2b0b41)))))) (q (q (q (q (q (w 0x81c1194a2b849e 0x167456286f695cf 0xd24538825c8def 0x29c62048403021a) (w 0x2b162ce85b70a79 0x2ba62d088490a81 0x14fa575c1f70996 0xa64576c5151562)) (q (w 0x2b5c14c4aef8af2 0x2bbc2de85bf0a2a 0x167256bcae90992 0x2ba656b85bd0a6a) (w 0x11f456786b70a99 0x12f401046b7840e 0x153435a81dc95df 0x2bc62bd81788d6b))) (q (q (w 0x2b5c0f98aeb15d2 0x9bc139817895af 0x1672575cad715d3 0xb743954af38ada) (w 0x7dc2658ac495eb 0x11d2562cad715d6 0x20ac1184ad78f4e 0x5e2415c183159e)) (q (w 0x9241278aeb8a2e 0x11f44154af7958a 0xdcc347482b840e 0xaec0c984bb05ea) (w 0x126c27085510a9a 0x6cc41581dd092e 0x208c3b787a908fa 0x8c430d87fd0c3e)))) (q (q (q (w 0x27ca25dc183040e 0x7cc562853d0b2e 0x1a3e57b896d04e6 0x1da24f9c3050681) (w 0x10c0364ac58ba2 0x1daa57bc14f0292 0x44c3814af98ba2 0x2a7622a8a9c95f7)) (q (w 0x2bf61e285d108c1 0x1e760ef879d0631 0x2bfe27a82d709bd 0x299253bca770b8d) (w 0xb3c3aa4a6586c6 0xb243aa4b01858a 0x172c3704b038582 0x2c1e1028236960b))) (q (q (w 0x15fa4ecc4c513b1 0xd445394b098706 0x26c62ae89b094e7 0x7843c181830e81) (w 0x2c2e27b8ace8e83 0xfb2586c0b1074d 0xa8418d4b0f8706 0x17962f283fa9623)) (q (w 0x190a589c41b0c75 0x228258ac41d0836 0x107458948a18782 0x157c2b38a9a9627) (w 0x29265248460962f 0x2c66120823d0bbd 0x167a58dc4bd0b39 0xc943b54b1d87ca))))) (q (q (q (q (w 0x288651085c6963f 0x2c8628682e509dd 0xfea02cc0590115 0x2472045c5b309b2) (w 0x218226cc3490aba 0x15c4560491d922a 0x2c8e18388929583 0x2c9623a884908ed)) (q (w 0x16fa1b9c3730ad5 0x2a5a593c21b043e 0xf6c23a4b298992 0xf741994b2b932e) (w 0x16fa596c47508ee 0x9942f84b2f8ada 0x2cce2e78ab69663 0x2b3a59ac4170ed1))) (q (q (w 0xc2c14c4b3788f6 0x8c259cc53f0fb2 0x216a59dc24102fa 0x6b40d8818102fa) (w 0x2cfe1e08460967b 0x1e6a418c1b31061 0x213423c4b41909a 0x11e421f884c9687)) (q (w 0x181423f4b4588ee 0xdcc2a84b478be2 0x181435e847f0a9a 0x15321b9c5f10bbe) (w 0x1a040b8847f0ac2 0x2d2626286f68d7b 0x142c29f4b4b95d2 0x2ce61c08b38969b)))) (q (q (q (w 0x11dc23a8b23128d 0x94458e4b238856 0x2d3e16e85e4963b 0xf1e3008665078d) (w 0x19960e281cf09dd 0x14fc2a085191371 0x2aee19a8aba9373 0xc5a5a8c1b304ad)) (q (w 0x190c171829f0646 0xb3c4a0429f8c9a 0xb8e3d98af3165e 0x1422326c33b1065) (w 0xcec2a046a38d46 0x19344a1433b897e 0x250e26682988c9b 0x209a5a9cad908e5))) (q (q (w 0x213423a482785ba 0x2d5e19c87a696ab 0x2d120b5c16b1659 0x96a596c43b10c2) (w 0x18ae0d987830c56 0x5325acc29b094d 0xa843194b5b808a 0x26c64d8854e96bb)) (q (w 0x1cea5afc2d3006d 0xb3c1f54b618b96 0xfae2cf859d0702 0x1bd248dc4151235) (w 0x92c2cf4b63819e 0x15b43524b658af6 0x2da6355853096cf 0x22623d5c1830f55))))))))) (q (q (q (q (q (q (q (q (w 0x1c8a33cc3250cf2 0x2b845884ad195a2 0x7f44584ae18306 0x2db625e85a096d7) (w 0x16b42d882f90385 0xbe6032814a8387 0x4925b7c21f02f1 0x167a5b8c003000a)) (q (w 0x30c08245798af2 0x1fd63fa823696e7 0x1c625bac2071161 0xc8c59f4b778306) (w 0x2de62b8859e967f 0x29120cec1830339 0xd442a84b7b8366 0x7445474b7d840e))) (q (q (w 0x10543974b7f8a7a 0x2e43c74b818e9a 0x176a5c1c5550aae 0x9125c2c115022e) (w 0x13d447b46038c06 0x2e262b8859c970f 0x2a42205c3490815 0xd343fb4a9182f6)) (q (w 0x1e8e3d185ac8fef 0x2e2e0d181c502f1 0x2a2a5c6c183137d 0x1a3c3a54b8f84e6) (w 0x2a925c8c74d0e92 0x1c725c9c17704de 0x18540f08adb95b6 0x174c2e68752972b)))) (q (q (q (w 0x2e660d98748972f 0x2e6e0ba817703f5 0x1c8a0abc1570dcd 0x1dfc38e483b9076) (w 0x6cc5334b9d8e46 0x1bd40aa870294cf 0x2e862858a10973f 0x72e51a81cb12c9)) (q (w 0x1bd251ac1f102f1 0x1c325d1c6e702b2 0x31a5d2c6fd02aa 0x2e9e0a2814b070e) (w 0x2ea60b181f10515 0x295a5c7c177171d 0xa240a74bab8a16 0x2eb6138806103aa))) (q (q (w 0x1ac0e982ed09e1 0xbfc02a41c98392 0x13c61388ba885db 0x5325d4c305088d) (w 0x2eb4027827100c2 0x1d4c43e874e829b 0xc9c54c474f8ea2 0x28a45524a998cea)) (q (w 0x27fe13989fe9453 0xe9c1d682c307dd 0x2ebe2568772975b 0x17042c1851b139d) (w 0x16044ff451b8b7e 0x160a2c0c2730a26 0xda22c1c81f150e 0x231446687670b4a))))) (q (q (q (q (w 0x2a3a1b4c325095a 0x207e0b981f70982 0x21b2462c3250e39 0x7ea00fc01f073e) (w 0x139c145439f839e 0x20404c486d82be 0x2a1e0f2828a939f 0x1aae0f586ab1501)) (q (w 0x22a25b4c4ad16d1 0x20dc3984bb189ee 0x26416680389767 0x7d451a40398126) (w 0x115e22b8b10946b 0x1602588c68f171d 0x5d4515458182ee 0x228622888a09457))) (q (q (w 0x2cfa17bc5cf05ed 0x5dc5454b3f8ba2 0x2ca614a8b289517 0x292248dc5cd1235) (w 0x54c09a4a498ba2 0x22862e888a0826b 0x28e259fc451167d 0xb244e94a3988aa)) (q (w 0x19e62e986788593 0x246a366c5cb0d99 0x114414f444d889a 0x114627b8738853f) (w 0x6cc5cc81eb0dd9 0x1c4608987108ddb 0x246e23b87771325 0x265a4e9c89308f1)))) (q (q (q (w 0x2a6a5c7c47507ba 0x13dc58587890f0e 0x1e2619484568f0f 0x28523bfc3290efd) (w 0x10ac23b4a158226 0x148629087d69537 0x16325dac1570e2d 0x1b14046858f01d2)) (q (w 0x2a0435886a90bde 0x28c2046c4ad0652 0x18a433382591206 0x20d4581847881d3) (w 0x212c45a45ef879e 0x1dfa354c36311ae 0xd8c20146b183d6 0x1b9c1948b9c8eff))) (q (q (w 0x240e51f871b15b6 0x1c0c38a84191429 0x1c7250ac71d0e36 0x260414c49039206) (w 0xeac4328a6a9503 0x29a620c8a68973b 0x17025dbc7830e35 0x2343734bb98f4e)) (q (w 0x1c7439087190dea 0x1b9a046ca3f15b6 0x54e37a870302a6 0x105c44c879f1471) (w 0x2bec38a479f8226 0x2a1e11c8a869777 0x115a5dec29b1191 0x13d42e14bbf864a)))))) (q (q (q (q (q (w 0x2fc0ae81008b87 0x78c249831c9783 0x2f0e01781788927 0x5125e2c35d0ab1) (w 0x10dc2034bc782ba 0x41440281009793 0x254e1d78952900b 0x2a2a372c6e50531)) (q (w 0x2a2e5d58817038e 0x205e40b81c71755 0x156a5e5c2c70569 0x22d25e6c0b5016e) (w 0x28e438d4bcf8702 0x2f4e3ee844697a3 0x2ac23fbc3550fed 0x283414c89db118e))) (q (q (w 0x115438a49db8ffe 0xa4c28888ee88ab 0x2f162b98bc491df 0x163414d8349117d) (w 0x1b6c36288c914de 0x171436786d50d0a 0x146a45fc4ad08fa 0x24cc28f817703a2)) (q (w 0x1ffc215888506b6 0x147e45f89488a37 0x100a206c3a10819 0x1f3444648bf85ce) (w 0x13dc29586a70d22 0xd2453747cd8b8a 0xb5c35384030db6 0x12b42af87cd0a56)))) (q (q (q (w 0x1c7c38d84f70b8a 0x147e2af851e8f9b 0x17142d685e914dd 0xa5c180899297ab) (w 0x2f66164834297af 0x1dd2162c2c50569 0x2f6e1b1839b0916 0x100a45fc8bf1109)) (q (w 0x251a5eec88505d6 0x2f7e1e8884b060e 0xc04202810d1015 0x179c3c181e50a7e) (w 0x12ac2c686c90c2a 0x17140108a3f0366 0x157c23983af02de 0x11dc09188c30e42))) (q (q (w 0x175c1a4881f0ffe 0x1b6c38d884b040e 0x1c8c2af85910d82 0x17141e986f50486) (w 0xebc09188c30e42 0x1c7c4d287ff08e6 0x1ffc46184731096 0x1c0a180c48b0246)) (q (w 0x2408d840584d2 0x2f6c1578845117e 0x16bc42583cf0eea 0x90c2c886c30f5e) (w 0x48c3ff83d30dea 0x1c7438d84f7075e 0x1b0e390855f0b8a 0x1c8a251c4ab0945))))) (q (q (q (q (w 0x2f6c4f346c38d86 0x122c18086c31266 0x212c1e783c90e3e 0x48c3ff88c308e6) (w 0x11ec3388a128603 0x164436086db0a96 0x1c8c1a4839b0abe 0x17141808a0311ae)) (q (w 0xf3c1e483af0e3e 0xf4c37a82431096 0x1ffc461872108e6 0x19cc20143018246) (w 0x1b0436d8a6f0692 0x2694391855f0b22 0x212c1e783af0b8a 0x11cc1e986f50486))) (q (q (w 0x48c3ff88c30e42 0xe6e38c871f0e36 0x23243e683130d41 0xebc40a86c10d0a) (w 0x1ffc1e986f50486 0x1c7c38d847d0246 0x13d418a84da8ce7 0x232433987231266)) (q (w 0x205436086850d22 0x1c6c23e839b0e3a 0x90c1e483af0e3e 0x1c8423983d30dea) (w 0x1c6409187ff1186 0x81c2eb43158602 0x2054360839b8db6 0x19c439183490e3a)))) (q (q (q (w 0x122418a8a0311ae 0x1bd412183010e32 0xf4c1e483cf1096 0x1c8438f8473075e) (w 0xc0609187ff1186 0x251c1a487f10e45 0x1ddc18382430806 0xf2442587210dea)) (q (w 0x17141d783d107a6 0xc5638f81230ffe 0x240a26dc9111109 0xd6c19988610b46) (w 0x19ce3ff812309b6 0x1ffc49988c70a35 0x153c3f486888a37 0x1704086855d04be))) (q (q (w 0xbf446384091596 0x81c3ff89550532 0x97c08686888d43 0xa4c17e89db0812) (w 0x32c11c8ae68d87 0x1b0c14c878b15b2 0x154435c86210bce 0x146c350871908fa)) (q (w 0x81c18a86730e46 0xd24245871b0e3e 0x48c26d835b10c2 0xc5228dc3010ffe) (w 0xc56180871f040e 0x19ce2038bdd15b9 0x21841ad88bb074e 0x1a8609187ff0662))))))) (q (q (q (q (q (q (w 0x22ec1d388d70ce5 0x29c2339c1230ffe 0x1ffc17e88c711ea 0x90c0b686f48d87) (w 0x292c3c547cd8ffe 0x1b0c2eb82990d72 0x1c843e6855f040e 0xd6c1a484750e3e)) (q (w 0x48c28d83150ce6 0x47a3f4c7ff0602 0x2a14277804f02ce 0x1fa45ec82fd118e) (w 0x19cc1b2835b0666 0x1ffc18a84750d42 0x168c28d83010246 0x12b42b08b46823f))) (q (q (w 0x153c2a8819303da 0x1f6c3fe852f0a56 0x32c573861f0c36 0x280c3e684f50f16) (w 0xc7c2e287211266 0x48c5ef847509ae 0x81c3ff83330dce 0x1de436141ed8e3e)) (q (w 0x204218ac7ff118e 0x166c11c8ae70aba 0x1e2c1658ad90196 0x81c0f683150532) (w 0xd24350871d0e3e 0x1c8c5ef867306b6 0x146c3ff8301023e 0x2bc556411f8246)))) (q (q (q (w 0x11520f6c407074e 0x32c489411f823e 0x7f405a82330012 0x1b142c8855d0ab2) (w 0x171434d86950c42 0xf4c37a8243075e 0x19144ce43018ffe 0x1ffc180888d0e3a)) (q (w 0x101c201805105ae 0x22180c11f06c6 0x7b60f683a701aa 0x11ec24383011592) (w 0x221414b89e711b6 0x14438d87210e46 0x47c1b184070806 0xc0608f836309b6))) (q (q (w 0x48a18ac6d30d35 0x6cc27043018602 0x1b0452f869108f6 0x157409b859110f2) (w 0x16ec2e083af0f9a 0x136c4f3847308ee 0x171438d8721110a 0x14416b87ff0602)) (q (w 0x47c1b184070806 0xc065b18712826f 0x230a09bc1370245 0x48c3ff836309b6) (w 0x19ca09bc11f026e 0x1ffc1b188d71096 0x11540918137023e 0x13dc5ea8718823f))))) (q (q (q (q (w 0x1c741a4855d0986 0x2714394859f0b42 0x1ffc23c87cd0e42 0x1c8c38f811f081e) (w 0x128c2c741378472 0x1b5431086c5046a 0xeac4a480cb0dae 0x171436582a90e3a)) (q (w 0x1c6c08f840f0ffe 0x220a251c7230abe 0x10a4425842b077e 0x220a26dc7ff023e) (w 0x1b6c360858f0956 0x1c7426d834914de 0x10a420785c50a3e 0x1ffc21587230abe))) (q (q (w 0x128c38d8719023e 0x212c21382990856 0x136e3ff811f0852 0xd245ea855d1255) (w 0x130c1df84f70e32 0x1c844e2884f0e3a 0x1c7c207847909b6 0x1c6c09b848b0e46)) (q (w 0x10a442584270532 0x4de08f87ff0856 0xffc26184891241 0x1c844e287290b42) (w 0x212c21584790f9a 0x47c21384290532 0x136e11c81370ffe 0xb543ea80130311)))) (q (q (q (w 0x163a009c4bf094e 0x18843608235120e 0x11ec2a586b90db6 0xffc06580131242) (w 0xaa41d183ab0692 0x146e3ff842b0b8a 0x22ec1df82870f19 0xe6c367454b8746)) (q (w 0xffc27484f50b5a 0x103c2e2854b0692 0x1c8c2af851b08f2 0x212c21382990856) (w 0xe6e08f87ff0852 0xffc56a80cb15cd 0x47c214842b1242 0x163c36486210ffe))) (q (q (w 0x12241cd871d095a 0x212c2e2851b0e32 0x4dc21384290532 0x10ac391855f09b6) (w 0xe6e38f811f0ffe 0xefc24483ff1241 0x1c844e2884f0986 0xa64425842b0736)) (q (w 0x1ffc08f84270852 0x3c45564137826e 0x297c46d80b10e52 0x10ac2f7884b15aa) (w 0xd8c21384290532 0x3c63ff811f085a 0x10ac2f78b011215 0x109c2148299085a)))))) (q (q (q (q (q (w 0xe6e09b87ff023e 0x1b04119889b0b1d 0x232434686850c42 0x8ce2e287cd095a) (w 0x1ca411c81830bc5 0xe6c38e82330e42 0x10b42f780f108f6 0xa6c2158ad50196)) (q (w 0x212c3aa82a90e32 0x47c21384290532 0x3c609b83630ffe 0x5dc3e389290515) (w 0x1bd4053810b02ea 0x11bc21682390486 0x10a414c82cd08d6 0x128a09bc7ff084e))) (q (q (w 0x1fca119c71f0916 0x129c490817b08f6 0xe8c1a4811f0466 0x8ce38f87230abe) (w 0x122428f89210e35 0xffc09b82330e32 0xe8c065872106ca 0x11ac207878b0592)) (q (w 0x1c7421587230e3e 0xa6416082cb10c2 0x1ffc08f84270852 0x2c0c14c413781e2) (w 0x109c21480f1026e 0x3c609187ff023e 0x1f7446d88011241 0x3c60788454823f)))) (q (q (q (w 0x235a091c0770d61 0xf24501884b06c6 0x43c08885d4826f 0xe6e14b89168467) (w 0x27021ffca6b0ea9 0x65c3934455897a 0x128e57784bd0942 0xf44478835d11a9)) (q (w 0x146e16083a289b7 0x85a28fc8510735 0x175a0ffc0bd03fe 0x142c4744217921a) (w 0x153e38887348a97 0xeaa2e2cbb30e5d 0x1d4200dc01b002e 0x1c6a2f1c5c90b96))) (q (q (w 0x11e230dc7150cfe 0x187e21d886102ce 0x1792339cba30e2d 0x1a16078811304d2) (w 0x3c438788dd0de5 0x1a5616e86848d1b 0x1a5439988dd0df1 0x1c3a34dc0f10d1a)) (q (w 0x1a6c2e487330d2a 0x1c1427b86d08d2b 0x1a6e07885e30e62 0x137c51c8255106d) (w 0x1d9c411866d0d9e 0x13dc2e58b050dc6 0x3c443f425581e2 0x3c45b589008d43))))) (q (q (q (q (w 0xc2c3ee844a8d63 0x1ac2361c989090a 0x172445146c98226 0x6cc3dd86850e1e) (w 0x3c457d82dd1472 0x9a42e486b08d0b 0x2bec342870b0e96 0x1ac63f287028d0b)) (q (w 0xfe433785e70e36 0x218448488b50692 0x2a9c57d868509b6 0x1c8c38a80f1081e) (w 0x11bc463864489b7 0x22d41bd8aa10896 0x187c55384db0d86 0xa4c14a844689b7))) (q (q (w 0x138447d83f68c3f 0x18a416e81b316a2 0x18a607886910cce 0xc9c03b8a9908cd) (w 0x18440f1464581e2 0x2f4a308c0f10306 0x199e4c484850616 0x14fc265850f02f1)) (q (w 0xdec45a46918a82 0xc1435f46d1888e 0x260a369c6d10d7f 0x20a41a484e108f6) (w 0x103c0d988a30c36 0x1c6c16e80f10e36 0x24244788ba88daf 0x182c54f8b788db7)))) (q (q (q (w 0x111c35f86f383e6 0x1b5c36d84870fba 0xc2c42346db89b6 0x173438b4711860a) (w 0x1b4236dc4db0db6 0x1b6c333861f0e22 0x1bcc36946d189b6 0x1b6c333861f0da2)) (q (w 0x199435f44db89b6 0x2c41d446d185fe 0x7e435f43a9800a 0x136e26d87148da7) (w 0x15642cf83a90f1d 0x1c8a1d4c37b070a 0xb7412a44db89b6 0x1b6e38e871b04ab))) (q (q (w 0x186a364c2690d91 0x95438e46f38692 0x1b6e20786da84ab 0xb6c446472789b6) (w 0x7bc25687a5162e 0x1ba413388910d9a 0xadc19c85c5063e 0x1ebc2b3856508f2)) (q (w 0x2ec40b384b91052 0x178c207869b1146 0x3c439787330e62 0x2ec42c5889085b7) (w 0x1cac0788325119a 0x1cc4399872f05b6 0x136c2f1840f0e4e 0x159e19c847885b7)))))))) (q (q (q (q (q (q (q (w 0x1c0a0c2c1850f91 0x136c2f1840f0d92 0x2e740b9897c8b17 0x1214291811f130e) (w 0x59c21f843b1312 0x148e1b3820a823f 0x7bc2b2895702e1 0x14c42ed82d90a02)) (q (w 0x45425689190a56 0xfdc38c86e7022e 0xb041d1834907f2 0x1c7425c82b70672) (w 0x1eec32a86a70d82 0x47c45186e30ece 0x162c0b38479063e 0x136c2f182db081e))) (q (q (w 0x61208fc72101e2 0x6161dd82d9054a 0x1c7438c8369167e 0xfe41fb81150e2e) (w 0x187c20788b50692 0x1b8c3cc88a30f76 0x47c33386df0d8e 0x3c426d85e305b6)) (q (w 0x166a08fc7150e42 0x12e21d843f0096 0x3c43a48b99169d 0xda6058878e85b7) (w 0x14061d387290ab6 0x2bec46a84d910ad 0x1366078840f154e 0x162e27b87a31471)))) (q (q (q (w 0xaa456c855313a1 0x1b0c50a45c58986 0x171423c472789b6 0x59c25c804b1502) (w 0x47c393843b087e 0x10ee554871c8097 0x136c02586670db5 0x155c12485228097)) (q (w 0x1c2a291c59f0aaa 0x1364134870d0b16 0x14022c5c40f15f6 0x15742c584b90de6) (w 0x47c20784870a46 0x2d12280c4db0096 0x166c55382cb02ce 0x101426c458b9182))) (q (q (w 0x101626d811f0096 0x2a7c0e48271174d 0x154c06c800316e2 0x1e2c12883a306ce) (w 0x12e423c8ad90582 0x162c2b8840502ce 0x12c08f84db0a02 0x154c274861a8393)) (q (w 0xbfc42b88b50692 0x187c1d482990616 0x136c207804b0392 0x136c38e404b823e) (w 0x12e38a804b0b96 0x1c8a08fc6411461 0x12ac44b404b8096 0x1cbc0d9869b0d2a))))) (q (q (q (q (w 0xebc20786c30d0a 0x12c1e983d108d6 0x12b4423870c8393 0x1b2438787090d1a) (w 0xea442385e28753 0x2ebc42387308753 0x1be439685c90486 0x72418583a90e66)) (q (w 0xf4c1e78aaf1096 0xebc207846b07a2 0x1cea0e4c0f10096 0x173436b43a988a2) (w 0x1d22202c1c90e2e 0x1c5212ac8cd04aa 0x13dc4134405880a 0x1b4c339887e88a3))) (q (q (w 0x95407884d9881e 0xe0422383af081e 0x1c541ec87170b9a 0x95602581c9080a) (w 0x1cc2202c8cd0e39 0x211c20244db919a 0x1c5a280c3af0e2e 0xebc26c458b8392)) (q (w 0xf642e6840501e2 0x14042c5840f075e 0x111c182830b0cce 0x12c1c081c90c3e) (w 0x2232025c255081e 0x12c39141c985ba 0x19fc518870a8097 0x3c445187bb01e2)))) (q (q (q (w 0x4e154801284ab 0x1d9a155c2ab10e1 0x1d5c383444781e2 0xe8c089829b0e1a) (w 0x1eec32a83491472 0xb7445186e304aa 0x2c42ad44d981e2 0x121c280c3a714b6)) (q (w 0x1eec5e8458b9502 0x17160788afb1146 0x178e05f80d50205 0x112230fc50b12b9) (w 0x2624242830b12ce 0x199e1498a068c83 0x22d4388837b0891 0x47c383467f8f4e))) (q (q (w 0x2bec440411f81e2 0x22743bd85308d0b 0xc9446684ad0776 0x1c3c3868709167e) (w 0x19d4353866d1462 0x1a3607887670dc6 0x103c3e085c50e29 0x1e9c43080128b8b)) (q (w 0x1a5602585c50872 0x179c38d81b304b9 0x3c457d83f90cde 0x15540fe83490e2a) (w 0x103c34a84870aae 0x156406a820a8d2b 0x6cc34b469b874e 0x1ccc2e787308d2f)))))) (q (q (q (q (q (w 0x156434d88ae8d87 0x1c5234dc3a71176 0x173c390425584aa 0x1c7434d834904aa) (w 0x2a0424342559726 0x1a6e14a82930aaa 0x12c207869504a9 0x1a563e0861a84ab)) (q (w 0x1a6c1a48441081e 0x95612a804b1282 0x15cc14c860b0d7d 0x1a6e02582550aea) (w 0xb7434b84930e31 0x1854329871b0366 0x2bec1fc866f0cd6 0xd2438a80f1147e))) (q (q (w 0x4c0b784870a02 0x1a6c33388610f36 0x12c12a8573081e 0x1f0c26c871a8027) (w 0x12c20787a70e2a 0x3c434244938026 0x173c38e44d98e2a 0xd2426c86858e42)) (q (w 0x4c24982930b16 0x12c12a8573081e 0x162c1a486948027 0x11142208573081e) (w 0x4e12a804b0026 0x19fc4d182870c3d 0x19fa12ac50b1312 0x142c4c482550cce)))) (q (q (q (w 0x1574058855884ab 0x5bc0b6808d155a 0x2a04160847902a2 0x127a046c3a70746) (w 0xaa44c383ab003a 0x5bc2b3401d890a 0x2341a484d88927 0x1d142e78742811b)) (q (w 0x1e9c342808c89b3 0x954207843d0872 0x47a046c04b0026 0xbc438a87c30d1a) (w 0x22d41a4837b0892 0x95404686670c82 0x4c26b85a3081e 0x256c14c408d8096))) (q (q (w 0x1c6208fc50b1322 0x1b1c390871d1192 0xa6c23d80f10dbe 0x47c3e183a30a02) (w 0x9d414c801d0882 0x12c04684450886 0x61446642558026 0x1c7438c8717022a)) (q (w 0x1b1c1fb83f90e42 0x1f0c37186df0cda 0x1e3c4ac418581e2 0x61438a45678416) (w 0xadc00e82550692 0x110c13a811f0532 0x103c0468441088a 0x962009c04b0026))))) (q (q (q (q (w 0xdec1d1401d95f6 0xc2c261849d0532 0x2ba44ff8aa3090e 0x21dc291824902f2) (w 0x4c2b687b30b36 0xf3c3d340138096 0x199c3208710811b 0x4c0468716823f)) (q (w 0x11642e241858096 0x23343864255830a 0x162e57d8bd08a47 0x103c43f895f0ce5) (w 0xfbc167875f075e 0x1f0407884590702 0x1d8c0c284590026 0x4c12a804b088a))) (q (q (w 0x4c1d7840f080a 0x23142304255830a 0x11643e186e30f32 0x103c224811f01e2) (w 0x4c1c083af0096 0x47e12a818508b2 0x47c222898d0809 0x12c207818504aa)) (q (w 0x179208fc013075e 0x1c1c57a81130366 0x61607883d10e72 0x3a212ac6290ce9) (w 0x95438580e98226 0x2e9212ac0f10cea 0x3c42328461064a 0x1c3408982da87df)))) (q (q (q (w 0x1a3c12a83ef0ba6 0xf641d7840f030a 0x15b41c08a6d04be 0x4c08f83d10096) (w 0x1cac34784da830b 0xf441d7840f030a 0x2504025811f0026 0x4c08f83d50096)) (q (w 0x148c07880e8830b 0x2e7c462846281d3 0x1c5c07880e90cea 0x15b41e883af0d1e) (w 0x4ca074c25f07b2 0x25cc05e82a50466 0x1a7434f86490be6 0x227433c81c10a0e))) (q (q (w 0x17e43dc87db0956 0x19f433a867715e6 0xc9444c818f049e 0x27fc137873102f2) (w 0x1c1439681550d1e 0x97c074872b0df2 0x19042248a6d05e2 0xf441c085a3081e)) (q (w 0x47c1ec804b0ada 0x3c40c284d70026 0x4c08f83d51282 0x11ec0e440138096) (w 0x2ab2025c3490aaa 0xd2440440bd961a 0x47e1d4873e81d3 0x1cfa099c37b179d))))))) (q (q (q (q (q (q (w 0x23320aacb9716c2 0x3c436f4185875e 0x7260788880831f 0x2b1a119c97f0e35) (w 0x4ce00988b50266 0x956534880d0cf5 0xb6e25c8aaf1299 0x11a2178c0f10725)) (q (w 0x3c4232439381e2 0xfee07883fa87df 0xfda1fcc0f107f1 0x3c423343f781e2) (w 0x11260788460880b 0xe621cbc0f1072d 0x3c41ca439981e2 0xff607883fc872b))) (q (q (w 0xc6a18cc0f10631 0x3c418b431b81e2 0xc76078831c862f 0x22da230c0f110f9) (w 0x3c445c446381e2 0x119e07886d888cb 0x228a234c0f10b8d 0x3c437144db81e2)) (q (w 0x148e07886e08a0f 0x24ea2e2c0f112e5 0x3c44b545c781e2 0x18a607888b28bf3) (w 0x247a1acc0f106b1 0x3c445e464181e2 0x199e07889688c93 0x1daa33bc0f11355)))) (q (q (q (w 0x3c4518467981e2 0x19f607888908cf7 0x1da204bc0f1012d 0x3c4064467f81e2) (w 0x1a36078879c8193 0x1b7234ac0f11151 0x3c4458469781e2 0x179607885e48d37)) (q (w 0x2be2369c0f115f9 0x3c456246d781e2 0x1b6e0788b048db3 0x20c2045c0f10115) (w 0x3c436646dd81e2 0x1b7e0788a488d9b 0x29da370c0f11669 0x3c43d546e381e2))) (q (q (w 0x1c160788ae08de7 0x2dd2383c0f11441 0x3c45d7470981e2 0x1c9e078874e8e17) (w 0x1aaa394c0f11761 0x3c43b946ab81e2 0x1d0e07888a48e57 0x2da23a4c0f1163d)) (q (w 0x214409940f181e2 0x93c5168abc8e9f 0x1d4634781750996 0x143424384bd0ded) (w 0x19841cb47578a32 0x13ba345c68b0ebf 0x1161748311008a 0x1f403f80230012))))) (q (q (q (q (w 0xec0bc82090316 0x132c15881f903e6 0x14fc47b853b090e 0x1554430884d0eae) (w 0xf941f083d10ab2 0x1fe546831c8077 0x77c0d584ef05ae 0x198c32f86150ca6)) (q (w 0x1c4c0c5ca3f072a 0xf441d781f90602 0x143429f81e507ca 0x8264268861090e) (w 0x23dc25e85190ded 0xd24430884d0412 0xf4422a42098076 0x1dbc0ce87188563))) (q (q (w 0x1c4c18083950cbe 0xebc3c7859d0956 0x2e4158834907ca 0xf44104803b0aae) (w 0x197c329831c8077 0x2a3c14389968413 0xec2ca83e113ea 0x1654430884d0fa6)) (q (w 0xec2ca8a430076 0xac60f989b88077 0x1156352857102f1 0x238a01dc03b1419) (w 0x1c7c01d83db0ade 0x67c44485428077 0x286c3cd419f82e6 0x143c243465f8992)))) (q (q (q (w 0x115c1508ac28eaf 0x14fc18f86190e32 0x121c38984ab0a1e 0x24543ee859b08f6) (w 0x5e400981f30ade 0xec38f8abd1582 0x5e40f986bf0532 0xec560865f157a)) (q (w 0x197c01d88510e3e 0x1d9e5bb87f48cbf 0xd240d5855903fa 0x121c51f818b09de) (w 0x23dc29d84550b2a 0xc2c0f281f903ee 0xc0415882991672 0xebc38f8a090e26))) (q (q (w 0xf941f083d107b6 0x20f401d865f08d6 0xee01d865f07c2 0x246a0c5c209072d) (w 0x167c1e88209907a 0xa0459489f913aa 0xa6213fc68f04fe 0x11c4236853f17ae)) (q (w 0xa1c10444558516 0xf6c1e883e108aa 0xa1c29c84788413 0x115c328819c88ab) (w 0xc7c46a87130e32 0x2834239837d147e 0x1154145816f10a2 0x27142cf85a10956)))))) (q (q (q (q (q (w 0x1514347827f0412 0x214459544558076 0x11c614282831652 0x9fc22a820916d9) (w 0x82601d854508e2 0x9fe150868b16b9 0x1156198853311d1 0x19ec33785e70d11)) (q (w 0x2bec20c826908e3 0x1c54381872306a2 0x8240b3803b0d1e 0x2832328c7130a67) (w 0x167c25e837d0266 0xf4434789c50b42 0x19441e883a7050a 0x4ce01d85450412))) (q (q (w 0x23e4059892d06dd 0x4cc01d85450412 0x271451382b48167 0x151434788bb0746) (w 0x4ce29987130076 0x14cc09983d10e25 0x10ac4cf40b38166 0xad621682da8267)) (q (w 0xb6e16e81b30d19 0x11e2299cb590635 0xbec29746519672 0xcac33a86a7080a) (w 0x167c26489fa85f7 0x104c202432b8b42 0xc941c944c98642 0x19be02f81d48cbf)))) (q (q (q (w 0x73e47b81cf111d 0x19d2287c50f1569 0x672345c449088e 0xed434547698956) (w 0x2c4107468b8ba2 0x51c3ac810a8ed7 0x40c3ac809c8ee7 0x1dee2208b248ef3)) (q (w 0x136a3c6c3e30925 0x3ec04e479d8f5e 0x6cc31447a3828e 0x1ee61a881c88f57) (w 0x1f36285861f1771 0xcc44e384c10dc9 0x2772372c293052e 0x8842df47d39286))) (q (q (w 0x1c823f4c57b0b3e 0x290c46847f192da 0x81c35a47f3897a 0x21ac4cb46b58306) (w 0xdb6215836c8feb 0x166a3ffc207046d 0x1e6c56b4801877e 0x202624386a48f37)) (q (w 0x4a405c8610a75 0x145c13c48118856 0x20562858ab084f3 0x20c627482fd11d1) (w 0x1b2241ec7db0a45 0x19841cc46c98832 0x215e53a84da908b 0x2e3a42cc8590a45))))) (q (q (q (q (w 0xfba435c5770972 0x13042a04871882a 0x19c19a809c90f3 0x1c543cf871a90fb) (w 0x1e7e38187170e3a 0x2e2243fc49d0b35 0x208c29148818492 0x172c22388ac9123)) (q (w 0xc94366489789ee 0x226e1ef87b28d9b 0x5ac451c78d0f4d 0xfee20b83fa914b) (w 0x21ec1cd88690531 0x15ec55248a982de 0x12fc54b48ad82ee 0x21aa457c7a70872))) (q (q (w 0x1954283416182c2 0x216616e885890d7 0xdec20080b706d5 0x12141608ab28803) (w 0x1ef439047618ec2 0x22c642884748f7b 0x1bb60f086ed03c5 0x22ce1d883b30c85)) (q (w 0x19fa334c86b0cd1 0xfea45bc5cd0842 0x1d7c28343fb8226 0x157c34a475f8542) (w 0x22e619b88508d2b 0x4da1a9c35305e1 0x2ae42034137879e 0xf443a748bd8806)))) (q (q (q (w 0x224644884e09183 0x230e0e885b91111 0x141a314c2070c51 0x71c27548d58b96) (w 0x122454548dd8b82 0x9d40b3877a91c7 0xf841428b5291d3 0x10403748f590d2)) (q (w 0x23de04d809d0083 0xcfa304c0af0c11 0x68c3c8433f910e 0xa4c1554791969a) (w 0x131e26382d48557 0x40408282d11081 0xf741f18a0285a3 0x21060b4809c87bb))) (q (q (w 0x2ce2443c9250e7d 0x174c38b48f98eb2 0x1f3c39b48fb8e3a 0x1c7449387228f9f) (w 0x5945aa49018e36 0x14b2481c4b911fe 0x14b638e87230876 0x15e2483c2e909dd)) (q (w 0x2b4438b457987b6 0x1db4375873a9213 0xc02f80388dd7 0x17e2e687228073) (w 0xc6a0e7c91d039d 0x33c1cb490d8652 0x28a2489c3b71223 0x250c54b49158ada)))))))))) (q (q (q (q (q (w 0xa643ec8a0c922f 0x246621989a48fb3 0x293a48ec3b507dd 0x246a48fc29506b6) (w 0x11d454d838317be 0x7d4126828a9237 0x249614b89c69243 0x2482493c56d0aa9)) (q (w 0x1734438492182d2 0x197e2e9865e90e3 0xe217dc5d305f5 0x9840ff403982e6) (w 0x1c46149871083ff 0xf720cfc1a5033d 0x172c39443dd87ca 0x1d0e2e687428e53))) (q (q (w 0x1702078c5cf01e1 0xa5419f492b8a2a 0x1c2e2e7870a867f 0x1a520ffc23b03fd) (w 0x174c3a446958b92 0x4de1e881368e93 0x5e219fc297067d 0x24ce126892d848e)) (q (w 0x24ee2df830b1545 0xe8a011c07d0045 0x99c52e49478aa6 0xde44c688849293) (w 0xcc654d89970662 0x1cd21bcc5190a7d 0x1bba4aac7330b92 0x2872377c6f10b92)))) (q (q (q (w 0x2a343e446f184de 0x1c4c390871d0e32 0x153c2e4870e92af 0x1cb22a7c9550226) (w 0x1c9437487310f12 0x1c3c2e7870c8dd3 0x1c3e32a83188e1b 0x1a9201cc0490071)) (q (w 0xda42ac47258026 0x256e59381788f13 0x20c429f8b8b0a75 0x53a4b3ca470a1a) (w 0x48609281210086 0x4924b4c24308cd 0x242433f496b8092 0x41e083873492db))) (q (q (w 0x221a02fc05f0e2d 0x209a083c753020e 0x2adc3904753905e 0x2bec383482f8e32) (w 0x259e4b3854a910f 0x161a4b9c9eb1131 0x74446943838706 0x1a6418c497d965e)) (q (w 0x1c545bd8ae28d33 0x260e06a8bc092ff 0x1c5a2f1c7630bc5 0x4840a4496d92da) (w 0x262615082f08243 0x272a4c6c035014d 0x1d64511499187be 0xbac4c249a38702))))) (q (q (q (q (w 0x269642685a0930b 0xd8c45d82eb03d9 0xbcc33b41ed8efe 0x2a3417842f3862e) (w 0xe4c1918b1485e3 0x2b741d3431787de 0x24ac14c49ab9176 0x2b2438949b99282)) (q (w 0x1d7a4e0c3af076a 0x271e38983010772 0x240e5a283391205 0xcfa4e3c9c70de9) (w 0x248c4258333067a 0xec3de433f91fe 0x12f44d189c291ff 0x1b3c3dd808a9387))) (q (q (w 0x2bec22384db110e 0x1c5420788ff04d2 0x1c0c3d3872310a2 0x274657185450972) (w 0x1574414804b0c35 0x1c742e5872909b6 0x103c571801913a2 0x1e9c39188510e2a)) (q (w 0x12e57d863e8033 0x11c61348afb08e1 0x190212ac20704a9 0x1b3c38f84db0f76) (w 0x179c4288715088e 0x1c8c38e85cb08d2 0x12e438180190f4e 0x12ac27a86b28c37)))) (q (q (w 0x1c8231fc5410a7e 0x1c7c30d89c304aa 0x1c8c42887150032 0x6625c87030f4e) (w 0x1c8c42882550e29 0x1e9c39084b90e06 0x1e742d8461b8e3e 0x1c4c1a884708d67)) (q (w 0x214438a840f1182 0x12e438187a70e46 0x11c630d871f0032 0x132c14c86d102f1) (w 0x167c2d0856f0ae2 0x186e2368471050a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,218254266155014),(8,515043509127709532471063355532),(9,133605495619799),(12,127008694313160),(13,118761685377159),(14,1414216051008700466),(15,14564253847),(16,127558852821160),(17,7305658333200162816135),(19,82209907429036953385967623),(25,954875282531164297),(28,53199119357154349924098187),(29,136905372737650),(32,918828892453724301),(34,8707921669663579807883),(37,47152350130488690346491926),(41,1044936275129999447),(44,370240508544743051130977787889309098033158),(45,1121530463943221474),(47,16913268865),(52,62871706577759590912499848),(58,1098979471732318311),(62,1179791),(63,1504328725218017294),(69,63145347830456800377835441619514777626),(70,1139534415615697111),(75,4722884455657577693222),(82,130869245464505973024653331),(83,534854176828936409132123234440),(84,8117414157133615882380),(85,1117015867252736089),(89,136905372737697),(94,972895731106341016),(100,12987232991552560046177),(109,13577312604388663763017),(110,12987070831177098764368),(116,972895727079022663),(120,544997684231667760),(131,827020117424760866123944001550),(143,9298240005718076661856),(144,66498963705985443386523794),(145,68727060914193),(153,76473487328188397346496713),(154,5760432126539666074735619711574022),(155,9335110970919221928151),(166,71334740757916602867024011),(169,85772108693537),(170,138554573062273),(171,85771571437601),(176,132506251927705),(181,123709823328401),(184,222104838832168),(191,1612355193965133865),(194,119304595710044),(195,83571004678233),(197,3247018810827090345998),(199,3440768),(200,63145794036037720617211347521329856569),(204,103365435777184),(206,196819561537623),(207,76171219020328988810092713),(223,131956429430928),(225,63140926257732844179407098236942032968),(228,576511335945879578),(229,1094503917571096749),(231,9187573055923462873261),(246,8966176086696251818199),(255,1878064819844915225),(260,136905372737755),(267,916142128071627735384957280306),(270,131955691233424),(274,133605830893749),(281,15705260107),(298,563016481593057309),(315,1139544311152943261),(316,1139543211641249949),(319,463924643595214870),(328,220457719136328),(335,8276050094276458852959615952977930),(341,118210990121095),(342,14161445043),(344,1121528812595183789),(346,8929264586899236511901),(354,128108541304966),(356,1135044011537080521),(360,66800678634040638034854036),(364,3357685765020355543046),(365,481935193276809230),(367,1121520016703504534),(369,9335174031207529119901),(374,66800715464475091397607563),(375,1053962723422060682),(376,1540357522304196690),(377,826975986208353579167042306118),(379,13577348635934797389872),(380,66497856833787026402918545),(381,15200626076826045120544),(384,14362542103),(394,199565118947350),(395,123323420685049545634807840),(396,183623811153934),(397,183623811121166),(398,183623408467982),(405,9187564034978970435768),(408,76473450434699700440080544),(409,123709286916241),(413,1085494517279621265),(415,1013428124397052049),(418,7969898747490334834833),(419,1121523315976634569),(425,6936809416135599331503817682403334),(428,846853145309220565352855535686),(431,118211795427475),(436,12416606359),(438,626470808524578760987141374156),(441,61479310120983581885907971940762877992),(444,1085481873164337325),(449,1135043461982658740),(452,1139547611231772903),(457,12987084341976047943712),(458,1540279456911474710),(459,1540279456911376406),(460,1540278906820018198),(461,1094503367077224661),(463,1080994214576455824),(466,7933045819780329840787),(468,8855491120847081283680),(479,1049465171511795922),(483,36271058496239748084465688),(494,9335142501614574313625),(495,136903761952921),(500,1117015867454570701),(501,75264635291046463315312792),(503,12987084341976316444704),(507,1558296054712647754),(508,1558296054712647706),(509,1558298803491651613),(510,1558295504352788506),(511,73450766923757856256327884),(512,121510397894811),(514,12987084341976316379168),(517,990912328102002771),(518,8080642289268698595479),(530,37480131907821365445066780),(541,131957099831405),(547,3383424),(548,12987084341976316444752),(550,563013731606028348),(551,1504258906900848657),(552,1630371792169033819),(553,12618090910408166268950),(554,72846451650959024357851345),(555,1504258906229702670),(560,563016481593032760),(561,70372502683670),(562,576527278595784729),(563,576527280542253112),(564,3539072),(568,133056008265928),(585,123709555286161),(588,1013428676904353929),(591,127008761233542),(593,9298280541963685781730),(603,37783396483989687744757812),(604,123709890822301),(605,4427736553227272642616),(611,69823436013043914066174088),(612,12987084341976249245728),(616,13577366650333306880080),(618,9150666051479267508390),(620,1117024664419311718),(621,3408000),(627,12684951709),(632,101166680875153),(639,37783101318056363772248104),(640,1094498968762245330),(642,3911169165215450349574),(643,3506304),(647,9187564045425672847533),(653,972895731106586825),(655,8966171585845403492552),(656,623996742093032377854448730280),(657,3473536),(662,111230473644551595707138096),(665,12323470003356264169486),(667,130307833077937),(677,9335137998015014060236),(679,9298276025714439364635),(691,65288598914230625764524168),(692,65289927187896921448718471),(699,1085491218744606873),(700,1139547610023633080),(704,1139547061408850093),(705,9150688575523980214422),(706,1135041812513841332),(709,1558374124400377947),(713,132503232192680),(737,1139544860908814445),(738,100957481266341228285886534),(739,100957333674372041076719688),(746,213856219643910),(747,13651153631026661179442),(748,129660319644891343849947155),(749,222652312666118),(750,224851335921670),(751,224853617901608),(752,3449143),(753,64987289796530653948436616),(754,3394610777814605316122),(755,3547451),(756,3121523),(758,3514641),(759,76171292766769587997114524),(760,213308745809960),(761,218256548134952),(763,3514653),(764,15090940898555117887506),(767,3318049),(768,216059672625224),(769,4427475311459307946008),(770,3187043),(771,3187015),(772,120960977133715),(773,16174710961),(776,70375656734734),(778,3547439),(779,3219787),(780,132506252353551),(781,75264524660123816452227233),(782,225206372466475030),(783,1139543212648112304),(784,3547447),(785,213310893555784),(788,70376462041114),(789,481918148698914830),(793,196819494387782),(794,1090000867430719627),(795,218258695880776),(796,195168951697480),(797,222656742391880),(798,563003285842886688),(799,4888575750733854282908680588066872),(800,940939013525417482116043333661),(801,224306009833544),(802,4722803382616001347601),(804,4722929492202801938461),(805,1058466322579603590),(806,76473450484245341574242449),(807,3023183),(808,8892344074954157195424),(809,3481935),(810,3514703),(812,3187027),(813,2842967),(814,3449175),(815,1585329197751664672),(816,3514711),(818,129206173704365),(819,183624683593798),(820,4722848424660730306640),(822,3514715),(823,71333560125763489681776779),(824,1085496717980950733),(825,123155504037921),(827,826975986097646090927729082438),(828,576514084523606048),(829,1558296054712647709),(830,563012083009781840),(831,576514084792041504),(834,16644964481),(835,1139544312227045589),(836,172631043571738),(837,544988887400505424),(838,360328655341436942),(839,16980582641),(840,9187564045424129376432),(841,2973999),(842,563016481593196636),(843,563016481593065532),(844,199566729756686),(845,70372771119130),(848,576514084792107040),(849,37480832969660159670714408),(850,9003105606939157643476),(852,73450914547254989904601288),(853,70376328331281),(854,1139539913509396685),(855,1540284404713799705),(856,1414216053290786842),(857,576529479565541436),(858,4280162595689189474346),(859,522480785942208615),(862,8195009592078595304595239553302568),(863,132505983885488),(865,1117024663614005338),(866,3449209),(867,3449191),(868,1094445086584561693),(869,9298244509318174744777),(870,563012083009724464),(873,12987052816778924785689),(875,544988887132012576),(876,544988887400448032),(877,28455182449),(878,70375925317682),(879,7708187196958688130282974519984208),(880,4722803382066648186909),(881,70371965747238),(882,76473708761182573151494313),(884,827016490278295077665666449422),(885,131956428898385),(886,11142914413083662532622),(887,1135043455203942416),(888,139104530170037),(889,70375656783886),(891,136905574121644),(893,15772475506),(898,463918595744071694),(899,70372771053594),(900,70376462188570),(901,544997684231733304),(902,1117024659453255708),(903,235850613473294),(904,1117025214175879373),(914,9003105606939359002836),(915,76171477310785256679997496),(917,576527279736946744),(928,1360215745761771534),(929,563003285641101341),(932,62128917250080),(935,8486515705333084250312),(936,136905439977641),(937,13356582241024900554813),(938,1094495120471548102),(939,1085497817761079469),(940,14832836817),(941,170977279655950),(942,2941231),(943,576517383058546710),(944,73450914556265487023046834),(945,119311441690777),(946,13872496542763753201752),(947,1035855404904661006),(948,196828218581079),(949,16241811607),(950,131951059804241),(951,3481959),(952,896308694488260742),(953,4239479217460481894408915371786376),(954,9150666051479267770566),(955,119311240405195),(956,4482848325663525781442146834940040),(957,1139534413400637597),(958,166033168400426),(959,1094495670428688586),(960,1040450275608043655),(961,166033436835854),(962,1135043461982617785),(963,63145794622824019616750662465285308460),(964,1099011913835552919),(965,118211527385238),(966,123708548259985),(967,12416606354),(968,1139543212648169641),(969,1139534415481012378),(970,1121523864993988761),(971,12684861564),(972,3514721),(973,1139543211977146528),(975,8855491120853322792992),(976,3416379),(977,36558171682005433899783182154179158156),(978,3099395317540793450536),(979,139103322218696),(980,3481903),(981,70375925235738),(982,139103053766856),(983,3416445),(984,1121530462063755417),(985,1139547611231617208),(986,270243467983274006),(987,1139547611231699122),(988,4722884447410435317786),(989,3416411),(990,16913465473),(991,1139547611231748312),(992,16644833409),(993,136355549806721),(994,1139543210634641553),(995,121508719665298),(996,13208413754460270542886),(997,128650578813027),(998,9335137998014946705584),(999,8634112177563386011744),(1000,66196252509633430609363084),(1001,76473450479738445022986409),(1002,132505111175335),(1003,9150670557827942449320),(1004,8892344074404670046384),(1005,3481969),(1006,133605831188693),(1007,1135030266030686301),(1008,1135039063399211180),(1009,123709823385681),(1010,1414199009651957786),(1011,3449203),(1012,1139547609688113333),(1013,6494024117452704669832),(1014,8080646800016091431062),(1015,986406530055766216),(1016,139104395559032),(1017,9187577559523358728417),(1018,76473450484242045187334304),(1019,34759827421229969580310534),(1020,1918659564040838266886),(1021,138555109056627),(1022,3416435),(1023,170432020135958),(1024,9187577553474769576146),(1025,166033436753934),(1026,455612715245090992391564951686),(1027,170431214977074),(1028,73753441168080973772538068),(1029,1085497268139466964),(1030,3121467),(1031,129207784136843),(1032,1139544311488815319),(1033,8892393616199057277072),(1034,9335137998013873062076),(1035,1139543212648317117),(1036,139102985822269),(1037,1139544862318485724),(1038,1139531116342493384),(1039,1135039612953878697),(1040,139102986403957),(1041,3481963),(1042,139104060407989),(1043,199018853261403),(1044,3416427),(1045,517973337956999224),(1046,139102986403949),(1047,113648177664733993184927800),(1048,1062978719844090065),(1049,1085497268072218825),(1050,9298172442926029996188),(1051,14020088508102268911676),(1052,1094495120404332698),(1053,13577938607485915627568),(1054,3022976),(1055,118211594215559),(1056,7674638252319962136712),(1057,118211594494102),(1058,1932092074401251350),(1059,9150670557827942711496),(1060,139102785249468),(1061,123709622509772),(1062,136904298930380),(1063,9298280542513307254996),(1064,123709890977992),(1065,197366095593494),(1066,136903694680169),(1067,576524531696025650),(1068,576520133112717354),(1069,229707772936142854),(1070,1135043461982617789),(1071,6383294111765882896523),(1072,132506252378321),(1073,128107333427404),(1074,123709555318944),(1075,136905573728361),(1076,123709823721632),(1077,2744448),(1078,828759099734991001),(1079,1094495120471548054),(1080,12987070831177367224352),(1081,9298276039463032750258),(1082,1139544861244612796),(1083,136905573990569),(1084,1085494517749383337),(1085,123709823754385),(1086,72845344589573134576918664),(1087,9187577554025263595719),(1088,136905507012789),(1089,9298244509318241714380),(1090,1053963273782313164),(1091,702631916721373226),(1092,1135037413930541228),(1093,132506990739625),(1094,13356005721448725102666),(1095,1121528813870252208),(1096,576519582752784426),(1097,123709622419609),(1098,132502963167313),(1099,563013732679901244),(1100,1585329197751697440),(1101,9335174031208602861721),(1102,1657386792527921249),(1103,9187577559523492823249),(1104,1585333595798052896),(1105,1139534415615172753),(1106,139103321661585),(1107,9335151511563212128465),(1108,8966171585845470650513),(1109,55616491349509745386070151),(1110,9335174029561348718773),(1111,9335137995815923720368),(1112,1013430327178756256),(1113,1837521980254511180),(1114,1035946675981140168),(1115,563003285104230429),(1116,1085491220087267537),(1117,118761685926023),(1118,990912328638890130),(1119,1053963273782313099),(1120,9187514500331542864072),(1121,130307833176253),(1122,16106922065),(1123,130307229155533),(1124,13208413754460270772294),(1125,9334899240155896021040),(1126,62128917282904),(1127,1139539913106628796),(1128,1121530463808970968),(1129,1139547611231781084),(1130,28723617905),(1131,1058469622188753101),(1132,1058466873409683661),(1133,9298276039463033012434),(1134,9335115480016877224109),(1135,9335110967620082966728),(1136,9187514494833447813320),(1137,9335169527061703123174),(1138,8855450580209400086689),(1139,1139544312226996437),(1140,16980385949),(1141,123709354016928),(1142,132506990280809),(1143,1139544861915750605),(1144,9187573055923462799573),(1145,12322934004627232448586),(1146,136904298954953),(1147,515044718053547161499015979144),(1148,132505983983792),(1149,16107962497),(1150,195164521971718),(1151,1135039612349063282),(1152,13577938677313427013729),(1153,1121520013012082833),(1154,127558852591655),(1155,1062978718434410635),(1156,138553499271261),(1157,132506722107553),(1158,1504264402646474766),(1159,120960976576539),(1160,1540279456911376409),(1161,1540284404713701401),(1162,76473745663680669208248497),(1163,8892344070006086434985),(1164,9335169527061702992077),(1165,76473598085216232627986592),(1166,106390195037559124419862560),(1167,1139531116678127770),(1168,103365435662481),(1169,1013428127618662560),(1170,1085496718383653069),(1171,1139547611231699154),(1172,8301989711201145553064),(1173,1139543211641512124),(1174,101716369670297),(1175,118761685434451),(1176,1139543212648267957),(1177,12416549017),(1178,544757697290793403921059741836),(1179,1062978719844114637),(1180,139104060407965),(1181,9335174031760976093372),(1182,139102986149997),(1183,132506990542993),(1184,139103053611165),(1185,1085495617529675945),(1186,1666456664415027250),(1187,9039999095636198351046),(1188,14020102025498824892461),(1189,8929206035155875692742),(1190,8929264583050610270409),(1191,1085494518957662409),(1192,1666456664482406450),(1193,118211593576471),(1194,1135043460169998426),(1195,13208985781440458965030),(1196,65288783476248604570755208),(1197,1139531664017686696),(1198,132506990485680),(1199,132506722107537),(1200,132505110978665),(1201,12619077197077225750535),(1202,1094504467595583690),(1203,9335137998015014060212),(1204,576527280542253081),(1205,119857170497679),(1206,9298167939321503023136),(1207,1058466873409249419),(1208,103915392925853),(1209,1634868793652772896),(1210,61147003124512628533347499552801423432),(1211,118207567044679),(1212,1630361895557636173),(1213,1085470876638642321),(1214,1139547611231649965),(1215,1630436671274827874),(1216,1040450275608510665),(1217,64986551913254707258335368),(1218,8966176086146227085451),(1219,127008761258150),(1220,1540287703315832914),(1221,1040450275608019079),(1222,4381525421720729461004257048363161),(1223,1085497267132694729),(1224,136904768585881),(1225,8929215044004330766538),(1226,8929282601297611768013),(1227,1085491220020101280),(1228,6936804533563976482933),(1229,1085495067505197165),(1230,1085491220020125856),(1231,1089990971021205705),(1232,9298244509318174605513),(1233,1085495068377948360),(1234,1121523865665241272),(1235,76473487400253688167137481),(1236,121510733349021),(1237,972895731106144394),(1238,1139544862318362829),(1239,1121523315238314134),(1240,111834825621627465345155122),(1241,136905572950073),(1242,1121523866068074712),(1243,1085496718383489169),(1244,9335137985368885264541),(1245,136903762043084),(1246,11544125595),(1247,13208386729564038815782),(1248,8966103982366392066137),(1249,76171514204273961841959112),(1250,9298280542513911234761),(1251,963853891731923047),(1252,9335110968169972957372),(1253,136904768684185),(1254,1094495670428213395),(1255,62870636594530327215554694),(1257,1013424279059169433),(1258,1135041812513849533),(1259,1139539913106366621),(1260,136904701575337),(1263,132502963200081),(1264,9187573055923731357912),(1265,9335174031210750632136),(1266,139104597278893),(1268,4206317070399232901192),(1270,986403230916870298),(1271,1914087023150121030),(1272,53199119357155448965939336),(1273,1008927826593251472),(1275,9187573052624927908041),(1276,1121520016569073824),(1278,1139547611365736648),(1279,139104597401773),(1280,986399382491603098),(1281,76473708765686172778922184),(1282,14020088512500852293692),(1284,121510599155912),(1285,111611974123661),(1286,1085491220020134100),(1287,12685041810),(1288,132506990731433),(1289,9150666051479267909830),(1291,1396163716999069721),(1292,1139547610023592096),(1293,136904768684193),(1295,1139544312226742453),(1298,34760011924705549935132697),(1300,9335151511563211866289),(1301,1135044011537260713),(1303,10805313552),(1305,972895730300936330),(1306,12081045649),(1307,14020102025498287898653),(1308,1558304301117038618),(1309,1013428677374443677),(1310,1139540463198052540),(1311,1179663),(1312,1094503917571219669),(1314,1630361895557619754),(1315,129207784546474),(1318,10805452881),(1320,203417436708962),(1321,13577871061738244931632),(1322,1008921229120831632),(1323,129758144512172),(1324,98416425255046),(1325,133605831098514),(1327,1094498968963571890),(1328,1094498968963571858),(1329,1918659564042247618570),(1330,1094495120403939478),(1331,481918148833230862),(1333,1040449725651321031),(1337,1666395641519759447),(1340,170432020283430),(1341,126458870366247),(1342,172631714603050),(1343,1139547611231772898),(1345,62871706577752443885592712),(1346,1058469622188712090),(1347,103364830896177),(1348,10805714972),(1350,15435751495),(1352,127008760193063),(1353,995415378779332754),(1354,65289410570967669760229511),(1355,1085495068646342832),(1357,1139534415481405600),(1358,1504261105521393734),(1359,16711622828),(1360,76170628652458287555674268),(1361,1139547611231781052),(1362,9335151511563211866284),(1365,123709823385689),(1366,972895731106119826),(1368,1139540462124204220),(1370,1121528814205984944),(1372,111610900471954),(1373,132505379938449),(1374,136905372663977),(1375,1139544862318485692),(1376,136905506881717),(1380,1094495120471548039),(1382,1117024664621359272),(1383,199018853261410),(1384,138553095626845),(1385,1094503917571219657),(1386,995413729243398294),(1388,136903225057464),(1389,16107307057),(1391,601692661014597148005957599258),(1394,15503081578),(1395,170432020283414),(1396,16980091048),(1397,1139543212782157992),(1398,9335137981520594567344),(1399,1121528813870399656),(1400,1139547611365474472),(1403,544755279439118145865691332752),(1405,10469728283),(1407,1630433370859986986),(1408,1094502817254269129),(1409,1094495120404390089),(1411,170426852622355),(1412,1135043461982863577),(1413,1630371792169033826),(1415,9150688561780017922200),(1416,139104463233197),(1417,1824026575072108616),(1418,1837537373954220104),(1420,224858248519724),(1421,1121530463808970936),(1422,136905574064281),(1424,1085496717511073962),(1425,76473708765680674817704089),(1427,139102986346675),(1429,1121528813467697312),(1430,9187564039927443488925),(1431,1139547611231649980),(1432,1747430194014388253),(1433,13872496542763753201720),(1435,199026839224427),(1437,170432422887465),(1438,3422904359),(1440,9187564039926302974112),(1441,1121520016233693344),(1442,1121520016233332893),(1443,3911169165217732329512),(1444,1121530463137398953),(1445,9335174031760170655916),(1446,1139543212648169648),(1451,1139534415615631505),(1453,66497856824778177679360139),(1454,196819494387799),(1455,1049431081818857606),(1457,10201260055),(1458,1139547609419391129),(1459,76473745663672971553325268),(1463,134702188298408),(1464,14631002247),(1465,65288783476248604570755222),(1467,1884199),(1470,1666395090623094871),(1471,9298244509318241558704),(1472,9298212975316300472413),(1473,134156727894201),(1474,222657211752454),(1475,1121528813870252141),(1478,1612351895698735207),(1479,1085491220019675289),(1480,1053910490579599466),(1481,1139544862251368629),(1482,1950190589710745614),(1485,131953543487632),(1487,85772108308513),(1488,1139543212648358057),(1493,1139543212648317100),(1494,74961665925842512922214550),(1498,123155772473377),(1499,166041959661582),(1501,14631010331),(1502,13208765039629923311714),(1503,12322934004627232448526),(1505,810742501195522185),(1506,1139544310817661106),(1507,56825306493165181198278796),(1508,1139531116342124698),(1509,126457192980614),(1510,133605830647955),(1512,1558374120105402394),(1516,76171514204273410609610896)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2259379,get4 s2259379 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2259379 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c426582b102f1 0x1f74236859f0b42 0x186c2388019090e 0x164c2a146d188de) (w 0x67c39285970ae2 0x1f7414c830b0da2 0x2144237861b090e 0x67e23880190f4e)) (q (w 0x2a3423d89ef0a45 0x202449284e90956 0x214414b830b05fe 0x15143d388ff0e32) (w 0x64460871308e2 0x1aca0cfc19f1686 0x20c2237c55d04d2 0x1c6c3b7849508f6))) (q (q (w 0x166c33485230956 0xc7c3ac889f151a 0x2304389846f033e 0x1c8c4288715081e) (w 0x6438c84b90e06 0x11c42a287a711fe 0xcf451f8456833f 0x13d451b446f863e)) (q (w 0x194c2378703108e 0x1c4c22386cf0a46 0x151447f819f0026 0x1c8c00c871908e2) (w 0x103c25c88510f4e 0x157413485b0833f 0x1b3c25c8703081e 0x1c8c38e85cb088e)))) (q (q (q (w 0x4a237c19f0f4e 0x16a2b8c47110a2 0x1f2424d872108f6 0x1dbc00c87190306) (w 0x1c8c38e85cb0a46 0x11c4237819f0f4e 0x642b88713151a 0x6421d8a368033)) (q (w 0x1b3c25c8703081e 0x1c8c38e85cb088e 0x14c200cc19f0f4e 0x16e25684570c9e) (w 0x5e413782470515 0x1e9a237c15303f6 0x5d41268893131a 0x126e21e84390882))) (q (q (w 0x248a24cc499014d 0x10ac21e8013133e 0x16c39045718f4e 0x28fc38c871d0d0a) (w 0x1b9c194871c80b7 0x165c56d805a8b2f 0x126412885710e26 0x11bc0bb88930f4e)) (q (w 0x10e422081530936 0x7ac382405b887a 0x12c38a446f80ee 0xc6616e83188097) (w 0x26a24cc4f709a1 0xcc47b40418082 0x145c419403383ea 0x13de26187a689a3))))) (q (q (q (q (w 0x1c1a2b8c56d10ed 0x7dc43c45978366 0x1a2440c8a728c37 0x1f4a327c7fd0f42) (w 0x5e2343c50b0d0e 0xee437a46b38ae2 0x5b42bb46d18e42 0x114c32d867a8e0b)) (q (w 0x15144e2465b86a2 0x6c403c86108cf7 0x1ca60688b068e0f 0x223a289c51311b9) (w 0x5e2183cab5060e 0x2cbc3d985710442 0xd741e683a68ae3 0x170421980128f3b))) (q (q (w 0x20fc0c447d38a2a 0x15d42df801306c6 0x134425387d502f2 0x1f4c14c82a9097e) (w 0x207c2c944bf9092 0x1f4e5c1859e89a3 0x1df23eac3b50cf1 0x195418e47dd8366)) (q (w 0x20c63c688509013 0x152a2b8c97d0ae1 0x8d22a5c50b126e 0x1a0c58c872b0722) (w 0x148c3b784970906 0xfaa41fc4690c42 0x15b444d87b3109a 0x21de0d38b5e87d7)))) (q (q (q (w 0x226e5208ad30531 0x19e244fc4150d15 0x14c20acc32702b2 0x1fec417483d907a) (w 0x23762b6893a9183 0x2e4247bc6610729 0x150a2e8c5d10b9a 0x22c247fc3050616)) (q (w 0x69426a478d8f1a 0x545e541a58942 0x27945a584869163 0x10f45b388ef0b7e) (w 0x23be42683db0ada 0x19f6391867d0e39 0xa641608947129d 0x1efc14c89f71106))) (q (q (w 0xc1c4dd88f111a2 0x1e242cf4307897a 0x1e261ae856f074e 0xe8a28dc51b1169) (w 0x9c40bc487f90fe 0x127405883ac9107 0x166a1d6c5550ab2 0x166e23a8aa1070a)) (q (w 0x21320b2c165067d 0x78a19fc47510f6 0x2e3a039c18100e6 0x2142468c57710a2) (w 0x10a659584291682 0x1e8a328c65108ed 0xed41cb415d82ba 0x90c11a43978542)))))) (q (q (q (q (q (w 0x23c619288b68f47 0x20521dcc3b91221 0x274a40acb4d0c3e 0x169c2a6491182da) (w 0x80c1a78550924b 0x1a7434f85d50c6e 0x64c29485090d46 0xaec01f800f0382)) (q (w 0x18544df81e30dc6 0x1ff4291876f08d2 0x11f444882f509b6 0x80e13486968327) (w 0x82a15dc86b1539 0xd7459383a70162 0xbd64088a0d178a 0xd3e2b884f70f7d))) (q (q (w 0x109e009842707fd 0x13de0098b0310a1 0x2ab2284c44108e9 0x4cc1a1463786de) (w 0x1a6a099c30517b2 0x121a34ec5cb04d2 0x15b435987d313fe 0x2b9a1a7cac1069e)) (q (w 0x13d4413469f8bc2 0x1c241f988568d47 0x1ace2af82070d2e 0xe3e22e838f07f1) (w 0x97c41186a30b79 0xb7451c85e50cd6 0xa8c18d43f98366 0x11741fb82d900f6)))) (q (q (q (w 0xa8e1d9845f0762 0xb6620884130c45 0xa8c1cc80a1071d 0x1122050c2a11312) (w 0x1c7a151c4130642 0x26ec1ff438f94fe 0x1c7a1ccc4350862 0x243c42b441394be)) (q (w 0x1b7a2f2c2070c52 0x117c22e83bb096e 0x19d42af84610b1e 0x173422386cf0d82) (w 0x1c8436b87168b9b 0x17462e985d08cd7 0x2363cd808d1339 0xcc63cd842b0661))) (q (q (w 0x270a2e9c0131339 0x1c72351c74f09ee 0x1c6a2e5c7230b96 0x174439c46d78366) (w 0x1df43ae8b8c8ba3 0x1f023aec8670e73 0x204602f87fd8d1e 0xb0c433c4a70e31)) (q (w 0x18740bd81830f4e 0x23448883008587 0x14dc29a84790586 0x5e421e821f0b7a) (w 0x7f436b828712b6 0x20440f981f703ca 0x7dc10c81788587 0x2cc3de486b83e6))))) (q (q (q (q (w 0x14e40cf8476921f 0x1ef42cf859d07c2 0x2dbc161886b121e 0xb0e0fb81f31022) (w 0x245434248118b96 0x2044514821f041a 0x245c5b742c38586 0x218429f85170a2a)) (q (w 0x1a12408c5730d0a 0x15542df8487115e 0x83410580b91022 0x121c39248118586) (w 0x1d9a392c439115e 0x2b544578301147e 0x1c94107876b0172 0x21d435f816d02de))) (q (q (w 0x87c5938aa50516 0x1b5c40881770432 0xd3a10fc2c303fa 0x834392c8dd109a) (w 0x87e10f868f115a 0x94426e83010629 0x15541f5847b0472 0x2c405c84f515aa)) (q (w 0x15b459788dd1546 0x1f0c456820d0416 0x2bb218ac5d103fa 0x1ff418a43eb8526) (w 0x17c10fc6d7043e 0xa2c2cc8478862b 0x18642a087bd0166 0x86410645998b96)))) (q (q (q (w 0x2cc01d828b0a8a 0x87c18a85cb0f7a 0x23bc3d942198586 0x172c177868505be) (w 0x1c05880b50172 0x86c13e8a0f041a 0x54159421f8432 0x151410642b38352)) (q (w 0x87c10c821b0076 0x7dc0bc42c38f7a 0xbbe215840685bf 0x18643be88790e31) (w 0x2bec317862b0f52 0x1c6c0bc871504ae 0x9cc16f825f03fa 0xbbc36b821f04ea))) (q (q (w 0x283c05a80b90436 0x28fa16fc2c30432 0x90c37a8315914a 0xc620ecc1d90462) (w 0x60c38c861b063e 0x194c2f081d914ce 0x1c5412b862f0c5a 0x7f438d87f102f2)) (q (w 0x1b5c10f827304be 0x2d405c821b05de 0xb7c1618219141e 0x76402f87fd03b3) (w 0x121c5a48178843f 0x83405c856d124e 0x1f0c0aa8273141e 0x8640ec821f0436))))))) (q (q (q (q (q (q (w 0x128c440848a8173 0x23e45954155897a 0x27e42a289d50b3e 0x243c13e87bd0076) (w 0x17243a241d980be 0x243c02f420d8e8e 0x87e2e987128433 0x78c30785e114f1)) (q (w 0x128c5bb803b0dae 0x1ef401d85450916 0x166410c828b0472 0x1c620ecc05f03b2) (w 0xec2a2848b0946 0xb0e0c1821980be 0x5e412489f91015 0x1ce426e84ab09ea))) (q (q (w 0x1834414803b08fa 0xb0c38d821903ba 0x79448781f303ee 0x77636b81d900be) (w 0x8663a685c90e95 0x11f4150821f0e3d 0xfc416e8a45063a 0xc7c22b8712843f)) (q (w 0x1c7a161c477133a 0x263c23c42df8ab6 0xb0c45c88511112 0x195403b821f12aa) (w 0x1df430686131052 0x17c0f2890f041a 0x7e437781f30dae 0x8360ee821903b2)))) (q (q (q (w 0x12e44aa854f1471 0xb6a10fc40f10a2 0x122c01042c38fc6 0x11dc4cb85390a3e) (w 0x1eec10f82c312aa 0x7dc03b81df0c1a 0x1bbc36b81e5121e 0x77410c81d903f2)) (q (w 0x76602f820d0d96 0x2ac20eec82502f1 0x762106c53f12ba 0x1a6426f42198ffa) (w 0x78c34984dc843f 0x832161c18308fa 0x8b216dca1f0b26 0x15641b580ad0506))) (q (q (w 0x1bc443a84390026 0x145c05c81790aea 0xbbe0ec821905b6 0x2b424382250459) (w 0x4c2ac836b115e 0x15d437888750872 0x5e40ec82190172 0x76416d851705de)) (q (w 0x89657581d88173 0x8642df857d0fb1 0x1c6a16dc1d90a2a 0xbbe0ec8afb07f2) (w 0x1cb437c82431055 0x1a3c177872f0e66 0x22bc48884f503b2 0x10e422085b510c2))))) (q (q (q (q (w 0x145416d840f0856 0x1c7c112821903b2 0x209c38a42258172 0x77c30688290e36) (w 0x79427a86d7147e 0xdb216dc22503f2 0x21d4239884b0afa 0x14dc0bc82db0856)) (q (w 0x76428b8515044a 0x2ac205cc0b90432 0x86405c81d9066e 0x11e416787a6844b) (w 0x170429f853b050e 0xb6e2c58714859f 0x86405c8225059d 0x2e60ec8ae903b2))) (q (q (w 0x1e9c43084cd0a85 0x7dc10c84391186 0x62a112c1d90172 0x1c4c1808233151a) (w 0x244423983af0792 0x8cc10f418b8c36 0x62e0c5831f0e36 0x1dc30c8a2f08ed)) (q (w 0x62c3ec42cf88b2 0x7dc10c86d7059e 0x16ec27a89ad0172 0x96a0c5c1d9044a) (w 0xbbe30687a11776 0xb3c1778b7703c5 0x1b5c0c585b71422 0x9d412f80b90432)))) (q (q (q (w 0xcc20c5c22503b2 0x76410c818b0502 0xdf444282328317 0x145418f85bf043e) (w 0x21e44578a9709ea 0x7dc38d84c11422 0x89628f871e843f 0x209c16182950e2a)) (q (w 0x8341f584f5122e 0x78c30688290e36 0x76410f87190306 0x86405c81f70316) (w 0x10e4167421f8dae 0x7dc1f5821f122e 0x76405c818b0432 0x95a0c5c5cb0173))) (q (q (w 0x152416f41d990b6 0x129a10cc34908f6 0x77c0bd81e50566 0x15743ae41e383c6) (w 0x149c25d86b50472 0x1ce4306882909ba 0x2b6c2c4877d08fa 0x87e05c86d70e32)) (q (w 0x87a159c0b911f5 0x1e9c1f08493068e 0x11cc46388e4843f 0x5ec30e42c388ea) (w 0x21ec38c8adb0942 0xc0442682070d6e 0xb0c1f283d10b2a 0x16fc47a84f50aba)))))) (q (q (q (q (q (w 0x1c7c245821f0b82 0x2e436b82b30e4a 0x2d5c19f421f8e36 0x8ca161c16f1432) (w 0x18ac346810d0f26 0xc7c38d8adb147e 0x97c05c86d71432 0xa0410f42cf843e)) (q (w 0xacc16182b3059e 0x87c05c8684843f 0x87e2ba8b928173 0x218a05cc0b90315) (w 0x272c432847913f2 0x8d20c5c3e504a2 0x12a159c17d047e 0x252c38f87130602))) (q (q (w 0x2b64160834f0472 0x103c21587a708d6 0xb3e13a877a8097 0x16540d582ef03c5) (w 0x13bc0bc84891326 0x9f427488d30b76 0x144412f827304de 0xa641e888490eee)) (q (w 0x28fc025886908ea 0xb0c1678a19043a 0x295a025c0b90b96 0x2184158844b0a1a) (w 0x11542cd41e38d1e 0x12240f183db11d6 0x2cb42a288351386 0x1a3c01d82091656)))) (q (q (q (w 0x29201dc0b90096 0x6042ed80bb06aa 0xdcc0b886b9172a 0xaca025c0b909ae) (w 0x28fc025817d0eb6 0x168c24685890362 0x2e41c4871f040e 0x18b43f383728097)) (q (w 0x12c30e825d02fa 0x162426b826504c2 0x81c0f585a3091a 0x12e05c83890e3e) (w 0x4d420788f51391 0x18c40be81810bee 0x1c4c02586890f6a 0x2e41c4871f040e))) (q (q (w 0x29647a82988097 0x44c38a842b132a 0x59c0b787030096 0xe2414086f50166) (w 0xc0414285790172 0x116438e8a2f0076 0x2722025c03b0166 0xf4450d84c30f4e)) (q (w 0xa1414085790096 0x2cc2e580b90076 0x2ddc5ca404b8076 0x1ae44d882f08177) (w 0x1c4c1a880bb0cc6 0xb1209aca3f040e 0x252c31b8a1b000a 0x195c37441e387a2))))) (q (q (q (q (w 0x15e40f180bb026a 0xa04392871f050a 0x28fc059804b0b96 0x29205dc03b02de) (w 0x122405d842b0d5a 0xa1414085790e4a 0x2cc05c804b0b96 0x12e3de803b8076)) (q (w 0x2960098b0110a1 0xec05c87cd0d09 0x218441940b384de 0x287c51e87a70912) (w 0x1bf45d5850b1262 0x5dc01d86ff0b9e 0x269a05dc26f0172 0x28f421587a710c2))) (q (q (w 0x2e42858931143e 0x9fa09ac04b04de 0x226c26c86a508f6 0x33c32d871f0aea) (w 0x124c49183af0e26 0x1e9c36189290e1a 0x10f421584390882 0x2ec05c8177081e)) (q (w 0x4d45cd816f0076 0x2c3a05dc04b0166 0x21ec43485bf1096 0x9bc01d80bb08ea) (w 0x2cc09a8b9b02de 0x121452b40b38096 0x7e419e86508177 0x78e01d8684826b)))) (q (q (q (w 0x5e40f982731029 0x1ef405980b903c6 0x103c32740b38076 0x12c5d081e28413) (w 0x238a12ec0b90166 0x9740f186e50d0e 0x2e401d80b30096 0x1e9c3fa879a8077)) (q (w 0xec0b6850b0aee 0x2e3a025c0b90d0a 0x12c3de40b382da 0x2ce00c80b28097) (w 0xec0b6818b0095 0x2b042448a568077 0xec47d404b82ee 0x2e4347805e8173))) (q (q (w 0x12f4427405f8076 0x25ec33940b993c2 0x17c3e0418b82a2 0x7cc52b403b8076) (w 0x1c4a02fc50b102a 0x78e1d783d108a6 0x138212ec68f1159 0x1d7a0dac1b505c2)) (q (w 0xca4237427f8076 0xace1f2878c8563 0xb162bb801902d5 0x7540a581b70249) (w 0x1a7c0c742cf8152 0xec41e42e18076 0x53c1848af685df 0x27a2110c2230442)))))))) (q (q (q (q (q (q (q (w 0x137c1a8834b09f2 0x141c336889107ee 0xc6601d85231046 0x1c8a19ec1f1147d) (w 0xd1e38182c304d2 0x1c8c23d8a570875 0x16742ae857b0a9a 0x20f429784ab09ea)) (q (w 0x63c3f3871d118a 0x240c1a5c7170076 0x111c35382070492 0xd1c1a5434f8076) (w 0x111c35382070d36 0xd1e01d834f0492 0x1c5c2de88c514a5 0x1c74161826f0af6))) (q (q (w 0xc9438b434b8076 0x65437a82ef0566 0x6b453c8171047e 0x1c8c134825703b6) (w 0x2eec08785db0696 0x1ec38e8703068e 0x17842f3834f00f2 0x81c0c784690d4e)) (q (w 0x65601d8211088e 0x1a9c478834b0e45 0x5bc38b8151088e 0xec0b187030e3a) (w 0xcf40f281f9032a 0x2afa0caca3f0e3e 0x61c39041db8aba 0xace1b1871e830f)))) (q (q (q (w 0x1c7a19ec5570e3d 0x156438f43478aaa 0xd3e2a2857e8697 0x1c7a1b1c5450915) (w 0x15141b7436b8aa6 0xdbe01d839286db 0x1c7a1b9c03b07dd 0x15cc38f437d8ada)) (q (w 0xe4e01d85908713 0x163a1edc03b0b19 0xd7438f43ef8076 0xd861b0871e86bb) (w 0x14ba1b3c3670e3d 0xec29543f98076 0x115601d85ac8897 0x16ba237c03b0b65))) (q (q (w 0xec20244738076 0x112601d8448880b 0x83a242c03b0b61 0x15bc38f420f8a8a) (w 0x12ee01d85308917 0x1c7a26cc5450c69 0x151424444e19072 0x13a601d86a08913)) (q (w 0x118a27cc8db0e3d 0x234c38f44638076 0x119601d84648a23 0x111a28ac5451295) (w 0xec23344478076 0x11a601d846888cf 0x136a0c7c03b031d 0xec28344db8076))))) (q (q (q (q (w 0x147e01d85228a0f 0x1902291c8e70e3d 0xec32445278076 0x14be4b2871e8a57) (w 0x1c7a298c5451299 0x15144c945378eaa 0xb262a282c88a93 0x280a2a7c545133d)) (q (w 0x290438f45538a8a 0x155e4e6871e8aab 0x19e22acca610e3d 0xec04b455b8076) (w 0x15b63db871e812f 0x1c7a2b7c8730e3d 0xec33f45739592 0x15de551871e8aeb))) (q (q (w 0x1c7a2bcc5451455 0x278c38f457b94b6 0x15fe01d869a8afb 0x162e01d8adf0e3d) (w 0x1c7a2c6cb030e3d 0x1514591458f94ca 0x22e01d808a8b23 0x1c7a2c9c03b0db9)) (q (w 0xec37042e385c6 0x166601d86e28b2b 0x70a2cdc03b0de5 0x72c38f41c38076) (w 0x16b601d87088397 0x160a2d7c5450e4d 0xec35545838a8a 0x16062a285808b63)))) (q (q (q (w 0x1c7a2d9c6a90e3d 0x151458845b78bde 0x172601d872a8b7b 0x1c7a2e5c03b146d) (w 0x151448c45cf978a 0x174e5e6871e8ba3 0x1c7a2f7c03b0c89 0xec30840138026)) (q (w 0x1406280871e8bef 0x1c7a1cdc39b0e3d 0xffc38f460d8efe 0x72601d81c887ff) (w 0x183e38f803b0d91 0x1322308c5450ea1 0xec3dc44c98076 0x1866493871e8c27))) (q (q (w 0x1c7a30ec7bf0e3d 0x15142c2462b9582 0x18b63b0871e8b0b 0x18a2317c8a90e3d) (w 0x220438f46298076 0x18d601d88908c63 0x19a231bc03b10b1 0xec48e46418076)) (q (w 0x19262a28b088c8b 0x14b20e7c1cf0e3d 0x151448d452d8076 0xf762a283dc8c9f) (w 0x252232bc03b10ad 0x25fc38f46638076 0x7b60f6871e8cd3 0x1c7a33cc6870e3d)))))) (q (q (q (q (q (w 0x9dc38f467f8de2 0x1a1601d89c684ef 0x1eaa31fc03b0c7d 0xec41746878076) (w 0x1a3601d89688d13 0x1c7a18bc03b062d 0x151423846939382 0x1a6601d896c88e3)) (q (w 0x221a34dc9850e3d 0xec383469f8076 0x12fe25f871e8d43 0x1c7a2cbc03b0b2d) (w 0xec46043ad875a 0x15c62b8871e8d4b 0x1c7a354c7890e3d 0x1e7438f46ab90de))) (q (q (w 0xc1e183871e8d5b 0x56235ac7d30e3d 0xec41f41598076 0xad62a282b48d6f) (w 0x64a35cc03b0fa9 0xec15d41938076 0xbd617a871e8577 0x1c7a213c4270e3d)) (q (w 0x151409944f789ee 0x1ace01d86b28267 0x1c7a151c03b0545 0xec2f243998732) (w 0x179650f871e8077 0x1c7a10fc21f0e3d 0x2ec38f40a5814a 0x6562a281948177)))) (q (q (q (w 0x1bb20b5c83102d5 0x22c12d4545947e 0x22e089841904d2 0x11ca12dc04f16b5) (w 0x1db41fc4419901a 0x2b3a361c71d0e2e 0x1b2638c871b0f96 0x1b5e05481250295)) (q (w 0x119a36ec2070d0d 0x184a370c34b0aba 0x108410146e38226 0xa5c17285488dd3) (w 0xb9421985488ddb 0x19740c74549852e 0x4a229c4530ddf 0x12ac17746f18a2a))) (q (q (w 0x1bf630a84688de7 0x4a383c1fd0695 0x10542ba4709885a 0x145c0f9820c8e1b) (w 0x1a2a38fc2730a2f 0x120431a4725864e 0x140e281846e8e4f 0x257c16980810135)) (q (w 0x140fc89b91576 0x5e2040c275000e 0x24cc16842d3849a 0x2fc0a280af0e57) (w 0x1c7c040867300da 0x544221844504ea 0xc4420406d800e 0x2060fc8abb0532))))) (q (q (q (q (w 0xd2a057c1f90f89 0x35438983b50cb6 0x1cac38a80cb14b2 0x3041bd8385085e) (w 0x1c5c3818b9f0102 0x1c7c057806f0fe2 0x14003806d176a 0x2f0a002c40f02a2)) (q (w 0x24cc145810b04de 0x102036c381070e 0x2aec14c80810062 0x7e438b8b9f00da) (w 0x1c7c0a88bb5015e 0x60c3108a788083 0x121c38c833d08d2 0xa64106833b0b6a))) (q (q (w 0x1e3c11c84450886 0x7e440a818b000a 0x1b602082750ce6 0xb416386f101bd) (w 0x30c123895905a2 0xa2a037c2990c16 0x1c9438940819266 0x7e403786e707ae)) (q (w 0x1b438f87210102 0x1c5c14c868f04ea 0x110c002840f02a2 0x160208445086e) (w 0x5ec0c189870e31 0x8c454385988083 0x11a431081b30082 0x9d40a88363040e)))) (q (q (q (w 0x1c6c22184450532 0x1c4c11983188083 0x1c5420781830026 0x2f42036c71b056e) (w 0x8d4005885b022e 0x7a40f388030462 0x166430a86210cda 0x6cc38a84690a0e)) (q (w 0x79414582390e36 0x1b438d81b30b32 0x1c6c0d9840f02a2 0xa6438e82750082) (w 0x1421b8443088a 0x1061da870a8017 0x10418082510e41 0x1ada020c239046a))) (q (q (w 0x166425687c9035a 0xa2c17181e50e42 0x9d40a887130082 0x1b1c23486210306) (w 0x1bec38c8013031e 0x10626b871d086e 0x1bd41b680ad05a1 0x8e406580e11086)) (q (w 0x18840c18a79046e 0x81c14c815108d2 0x1be0cc818880db 0x1c6415481850a29) (w 0x1c7414c840f00da 0x6ac039815a80db 0x1a0427985ff170a 0x28423d84d708fe))))))) (q (q (q (q (q (q (w 0x2df435783f705ae 0x1b4389861306a2 0x185438a8127081e 0x19b4330865508d2) (w 0x1040c787e70a0e 0x10dc22180050016 0x29ac24f400b888a 0x2143c140418006)) (q (w 0x1104005871680db 0x2894073865a80e7 0x248c3898113019e 0x1c540a987030672) (w 0x10ac21e84710dea 0x206039840f02a2 0x204050cb9f0e2d 0xd8c252407380e6))) (q (q (w 0x188453c858102f6 0x29c234823904a2 0x16c16582c1059a 0x16f43d388931222) (w 0x10e4039815102ee 0xa2a02dcbb5087a 0x24b4053826f1736 0x126c21c8705059a)) (q (w 0x11ac02d807302a2 0x10f43d38911176a 0x1ca02dc073176a 0xca040c05b1146) (w 0x10cc27780a70eee 0x1c6c126802f085e 0x164c0bc87150356 0x16e4137801d04ae)))) (q (q (q (w 0x298a019c25f04e6 0x1c8423182370482 0x18840848b650196 0x232a056c21108d2) (w 0xc405680af875e 0x44408781ad0f5a 0x742bf82570e2a 0x7623485e70e06)) (q (w 0x8da057c0af0e2d 0xe9c2ed80cb0302 0x1b8c1a483570e26 0x11a431082070392) (w 0x1c4a073c6290362 0xd241aa87191302 0x32c11b85d90306 0x1eb401880ad0212))) (q (q (w 0x2cec0b880e70e2a 0x6c40578b650e42 0x994094812f0c52 0x91c14581e5003a) (w 0x1c5c381840f0422 0x179c01986210a0e 0x14103871d08d2 0x544039805b0102)) (q (w 0xd8c0d28718803b 0x29e42c0817b0306 0x7c4145823904a2 0xcc490801d02f2) (w 0x81c23486210bce 0x1cc0a88081000a 0x2c42c7401d80b6 0xce2ac84130ba6))))) (q (q (q (q (w 0x234202dc55d0e0d 0x90c23040ad82da 0x114c39a8733015f 0x8bc32b40b1819e) (w 0xd44229855f08c2 0x39e37c87010dfe 0x195a015c02b0201 0x12ac1f7411386a2)) (q (w 0x16a432b412f8d8a 0x81c1a885ad0c26 0x6163d784da82e3 0xc040f14199906e) (w 0xed43778394834b 0x12ea0e4c7130e42 0x211428341e38956 0xb060af81468463))) (q (q (w 0x1c8a063c0c704b5 0x96e22386cf08e6 0x178438c81830ffd 0x159c1a542cb831e) (w 0xe1c07580c30b0e 0xd2a166c14b028a 0x48413a8a0f10ba 0x25c409042e38026)) (q (w 0x254049830503ea 0x474024806309e2 0x9d4138851c8633 0x1cf219cc1210622) (w 0x1c8c22483a90d2a 0x13cc19c840f1282 0x6fc24485070f32 0xd8c50943398dd6)))) (q (q (q (w 0xcee027830b120e 0xcec090825f0b59 0x18c1d782e30672 0x13c08e8051021a) (w 0xf4c1ec815f0632 0xb8e3b183d7079a 0x6ac30a8adb03bd 0x1f451f805508d2)) (q (w 0x18c16083d71412 0x7d442043198ec6 0x9b413881790632 0x18c17181450ee6) (w 0x3bc07b80f50ec6 0x57c06f801f073a 0xc6a077c00301b2 0x28fc07ac5070caa))) (q (q (w 0xe8c171c29b01ef 0x42c01786eb0633 0x12e4499817906da 0xb0413682710026) (w 0xa5c03187d1028a 0xb2a18dc15f0526 0xc6406583a1094e 0xce41ae83188673)) (q (w 0x3bc06f831b0532 0x28ec375800301b2 0xbc0d3819b0686 0x37c077831b006a) (w 0x8b20cdc00301b2 0x14dc1078437069e 0xc6e1b680128633 0x514030805d03f5)))))) (q (q (q (q (q (w 0x3cc0cd886d09ce 0x66e00180d902be 0x66c085885f1265 0x3bc00180d902be) (w 0xce629882ca8337 0x1bf43a0433b8026 0x121a020c3630082 0xbac020855907fe)) (q (w 0x15417f82990676 0x13c403e814b147e 0xa2c0f28061038a 0x272c16641c582be) (w 0xacc2708bc9008e 0x192c020404782be 0x1022020c00305ce 0x103416a41418282))) (q (q (w 0x52c21689a9037e 0x3ac02380410282 0x68c49081e5018a 0x3b414580c302f2) (w 0xbb40a5404182be 0xce414c404780c6 0x18540ef81ab008e 0x11e0af80cb08d2)) (q (w 0xb5407ac29b01e9 0x18c0df86eb0532 0x11c009814b08ea 0x68c03e8a3f0082) (w 0x7940e281791242 0x57c06f80cb0516 0x30c07580ed01de 0xc06c819b018a)))) (q (q (q (w 0x1c6456d859a8083 0x131a0a0ca3f008f 0x6fc27381410552 0x141a0a0c15f08ea) (w 0x6ec02a82d70e1e 0x6ee3758a3f00fa 0xc4427282e30ee9 0x27640dd82e900aa)) (q (w 0x11c37581bf00fa 0x28fc23a81410532 0x37c273827102be 0x36406280eb01de) (w 0x10409f81430006 0xdb42b740478336 0x19a202ac51b090e 0x15bc23d84db1052))) (q (q (w 0x145203ec275141e 0x9d402a807d01ea 0x1cc202ac31f141e 0x12142268b81112e) (w 0x96c3678107023e 0x141c2ae84470caa 0x102427780550f62 0x11d4038804d0fc2)) (q (w 0x7d43f580931082 0x139c0a1813f008e 0x10412f827504e2 0x3b407580c3018a) (w 0x3640af80df0336 0x2eda020c0ef0006 0x1854023ca3f15b6 0x24242c5404d88d2))))) (q (q (q (q (w 0x11d42d687150e46 0x97c13a813d141e 0x15608e810d02be 0x129a03ec59b0e31) (w 0x28fc375807d01ea 0x11d4075c28b03ca 0x68c0cb810b0276 0x934490828b0342)) (q (w 0xb8400940f582be 0x8e4076814d020f 0x109a08fc11d0196 0x3ac23a8865056a) (w 0x7ec1cf807d023e 0xc0c4815f03ca 0x41c09040eb81ea 0x41e065823901da))) (q (q (w 0x57c08380eb0515 0x3bc020811d00aa 0x3ae00180df01b2 0xa6429881cb0099) (w 0x11d403e81bf0622 0x256409d80c502f2 0x10c07588770216 0x41c145839f03ca)) (q (w 0x14407a815f147e 0x10408e805501be 0x1f600180d901de 0x13c4048895902f1) (w 0x24a048c15f0516 0x14b2075c0f30506 0x12ac0f284470d4e 0xd3c18589cb09de)))) (q (q (q (w 0x83c11683850532 0xc409089410026 0x2440bc80950186 0x1f4075828b09e2) (w 0x3d4021804902be 0x14408e804f00aa 0x37c06c80ef0082 0x132c3ca40418006)) (q (w 0xd7401a82988093 0x18b40c6851b0352 0xbc1a040518ec6 0x25bc2984055806a) (w 0x3140a1818d0532 0x14402a810b0352 0x2dfc2a0850d0ec6 0x9d40b080031116))) (q (q (w 0x57c12681f70516 0x22d41bf810a80a3 0x1c6202ac7630532 0xba427781ab0bee) (w 0xb2c2b7407d8a1a 0x21f451f807d090e 0x130426681a700aa 0xa2c13a804900a2)) (q (w 0x5d412681f70416 0x474009405582be 0x127c0a2814f09b2 0x1d8c1eb84d300c6) (w 0x14d44ac801f07b2 0x7e061800310ee 0x1d8c4d18063029d 0x30c001803712b2))))))))) (q (q (q (q (q (q (q (q (w 0xe8c18c831a8123 0xf5c57b810b058e 0x1e540488293052a 0x7cc0bc80c3003e) (w 0x139c0af886d03f2 0x51408e8106803f 0x7c076893300c2 0x57c020805509ce)) (q (w 0x32c00180df01b2 0x10606b8008803f 0x10040a24055803e 0x204c3c281d30696) (w 0x204a048c6bf0862 0x24204ac06b03a6 0x5140a7812505c2 0x27c41b48161012a))) (q (q (w 0x5c49982710a2e 0x7c065805501be 0x3cc076815f0472 0x1f5a00bc28304a2) (w 0x143429040918eae 0x7cc1bc40958fae 0x1f5c28c809481b3 0x2ac05880e6812b)) (q (w 0x2c60b388648157 0x1afc388804b0c15 0x94449a40df8a1a 0x5e4138806b0516) (w 0x143414b804b0c16 0x52a025c0df157a 0xc240bb826d137a 0xa4c42382fd09de)))) (q (q (q (w 0x28fc03e40e78a1a 0x182c3eb81730372 0xcd417e84ef01ce 0xa4c06f804b108e) (w 0x28440bc404b8a1a 0x262c376407d8a1a 0x6dc00480170a5e 0x2a449a82fd059e)) (q (w 0x36435f828b03aa 0x1f40f9827100d6 0x1f6286804b052e 0x14fc14583350441) (w 0x36613681770d7e 0x8427784d90371 0xc2418285390296 0x5dc2868a1105fa))) (q (q (w 0xc0c36b40df84da 0x14340dc8b2109de 0x9b40bb850d008a 0x14540558712808b) (w 0x2ec06f80448157 0x12c03e80d902ee 0xa5c05540458a1a 0x12744de84ec8157)) (q (w 0x91c11181450156 0x2012073c26d02ee 0xc003801f0186 0x13bc24e81b90156) (w 0xc3417f80e714ae 0x14ec0228445086a 0x3640fc80bb01be 0x2844058807d02ee))))) (q (q (q (q (w 0x2e2001c50d0096 0xa5c02580030d1e 0x11a430a8bb68007 0x7e40f28003147e) (w 0x9d4222892a808b 0x52c02781bc8097 0x1c063404f84e2 0x754027815f037a)) (q (w 0x1afc138806b0a32 0x12c40f84d102f2 0x2cc2025c487052e 0x43c2c985d504c2) (w 0x60436e82070222 0x33c3d1407d82fa 0x124425588668157 0xee42e4817b0536))) (q (q (w 0x188437a82430156 0x2ae283866108d2 0x2c61d7840f0ae1 0x1b4405540b98e42) (w 0x1342055c5890e26 0x52205dcab502aa 0x147a063c9a90236 0x15744d940d98ede)) (q (w 0x37e32b846308a6 0x18da073cabb0a7d 0x3a42a840eb89ea 0xe045d640e9892a) (w 0x235c42540ef874e 0x175207ac2b303da 0x24c2083c07b00f2 0x12ac4d241118a96)))) (q (q (q (w 0x36606c8496823f 0xdba092c6b90e41 0xae415d413b876e 0x259a09ec45b05b2) (w 0x61424241118222 0x97c12b41418aba 0x16601380588287 0x11d20a6c34900b5)) (q (w 0x10f423b415589ee 0xccc1a1418d9246 0x11e44328ad90916 0x5b41f28251163a) (w 0x6de06a83a68337 0x5561e9815508f1 0x16e233805b08c5 0x97200fc007003d))) (q (q (w 0xc6c54941bb84de 0x6fe5968b2a837b 0x1c6c56d876d1075 0x22dc39141c58e3a) (w 0x101a0e5c7170e06 0x25dc3e441d38566 0x214c3e441fb8e16 0x14dc355829b0196)) (q (w 0x17e433388b28443 0x23da111c0d10722 0x1a3423185070a8e 0x11ba067c243019e) (w 0x141a12dc31f1336 0x242212ec2a11012 0x20b2149c40f0b82 0x1a9c38183f90f2e)))))) (q (q (q (q (q (w 0x15d4223840f082e 0xa562d1871d118a 0x1a3214bc48f0a99 0x1e5c03982b59042) (w 0x90c5cf84610e46 0x2e7c00582b480e7 0xad622c8721030e 0x3bc38c85550735)) (q (w 0x2f40658807175a 0xacc1a5805b03fa 0x231202dc4690c42 0x2424369831f12be) (w 0x19d42ae84ab00b6 0xad4223868d0b92 0x1cc12184590ce6 0x2b4205ec721030e))) (q (q (w 0x1a34466855d00b6 0x1c84121818708b2 0x96c36940ef8e3a 0x1574255805b1212) (w 0x172407786750d9e 0x139c0fa84470d1a 0x2f412f82750f2e 0x1c840c3824300e6)) (q (w 0x16e22c8673173e 0x8da039c3cb0d51 0x2f61038a7901c2 0x5e424584cf0531) (w 0x26ec315859f0b42 0x1954255853281c3 0x18c2077c50705de 0x1c740f281790de6)))) (q (q (q (w 0x7840bd80ee84b7 0x166c30a871901df 0x231412d819508d2 0xa2c0c581e50e3a) (w 0x11645cf84e702f2 0x65602d8a9f02a2 0x1c6431081830179 0x11ca12dc57908d2)) (q (w 0x26dc2ae871d0a52 0x11ec24b84ab0b3a 0x200c0d5871b148e 0x111c367859b0bee) (w 0x63c36384690c2a 0x157422642b58306 0x69c306859d0e2a 0x264049830505fa))) (q (q (w 0x16742ae88968133 0xc1c2628ae50e3a 0x26403882b50e32 0x1164339806702a2) (w 0x1e5c12d80e1173e 0x7d4145825f04ea 0x19cc5cf8a9f032a 0x1c60a8805b08b2)) (q (w 0x163434d8573139d 0x10d44d484871376 0x24d400980330732 0xf2c4d5407380e6) (w 0x53c49a803906fe 0xc7c224840f0296 0x60c38c89af0022 0x32c0718621017a))))) (q (q (q (q (w 0x111c17084690cea 0x7c4278823900e6 0x5dc0b9827100ca 0x16c3398b9f00e2) (w 0xa2a008c45902a2 0x1bd201cc1f5049e 0x1a8c09940118022 0x954381405b8592)) (q (w 0x1ce27f83f880e3 0x460b280110e2d 0xf3c425801910f5 0x11d424980188133) (w 0x2840a880998132 0x153c49140118022 0x1c2425c843f085a 0x44339815302a2))) (q (q (w 0xa6c482871881c3 0x2b6c486870b03c2 0x195430a86e70e3a 0x172428384690956) (w 0xf443908243147e 0x38423a899d075e 0x54437a80110ce6 0x12e42a787088023)) (q (w 0xf4c23a842d08f2 0x1c84101872281c3 0x103c23c805b0e06 0x3841e984750102) (w 0x440aa81510022 0x16e0a8809902a2 0x1c5a040c01f0011 0x111c33a89090892)))) (q (q (q (w 0x1d8c18f82fd13da 0x4fc0ae83af07ae 0x40409c81090f8e 0x93413a898300aa) (w 0x16c0fa8921005e 0xa62071c1510022 0x24c04d80670f16 0x48406280f901da)) (q (w 0x3f400d40678516 0x6e0328009029e 0x5e2049c0e309cd 0x24c145824701c6) (w 0x6a04dc01102a2 0xa415589f11352 0x1e2c04e401b8012 0x52c0a289a901f2))) (q (q (w 0x19400d801f023a 0x24c14580110136 0xf5c1a2401b82a2 0x6c06a80bf018e) (w 0x6e0a880110126 0x1de405b80ff074d 0x5e403286d7178e 0xa600380d5017e)) (q (w 0x4841d3837b0379 0x3fc3ac8a8280cb 0x19609080650ec6 0x19c4b582f902f1) (w 0x31407e83a7037a 0xa2c123802900ca 0xa2c123802900aa 0x6c07181510022))))))) (q (q (q (q (q (q (w 0x22aa00dc0e309ce 0x1924009402981ae 0x51422280b5045a 0xf643b180c70152) (w 0x260c0828031011e 0x8b2018c0c301aa 0x2504009820f0c92 0x53c1ec83d7023a)) (q (w 0x7c02e8105028a 0x30c01480310012 0x5440088a35048e 0xd2416f401b8036) (w 0x38c273801a803f 0x3fc42480688037 0x1fac33740318ec6 0x1b7c079804109ea))) (q (q (w 0xfbc356845f08ba 0xd2c2ae878508ce 0x19d42d1823902a2 0x10622386cf0d82) (w 0x176230895315cd 0x119a020c78f0081 0xebc110406588ba 0x19e307870b0e2a)) (q (w 0x10842e6826b0d2d 0x1c640c1806680d3 0x1a4134819915ca 0x32c11a40678842) (w 0x22f2034c18303f6 0x1aac15480d50f5a 0x1c52047c2b30a6e 0x1bec047823307f6)))) (q (q (q (w 0x188436380690e32 0x141c234818f0cda 0x32c2c140698e06 0x81c00e84630b7e) (w 0x19c391803100d2 0x94439087030472 0x5e40a881f10516 0x1c5c00d80111242)) (q (w 0xeb429e403180b6 0x13d42ae80910082 0x172c24280330566 0x111c30786cf0e2a) (w 0x1c8c21082690dd2 0x1c84018871d0e3e 0xa2c12887170e06 0x544490817903e2))) (q (q (w 0xc600d805b0022 0x17a42a6404184fa 0x1a639087fb140a 0x1ec424e85850745) (w 0x122403483d91396 0x164c38d84eb08f6 0xd9c27c4069840e 0x23e2b78a0f06be)) (q (w 0x283c05a80d50b1d 0x1214159855d0696 0x111c30786cf0e2a 0x1084034809384be) (w 0x9cc0e381d10e46 0x1c5c018825f0022 0x10400d870300b6 0x173c0608a0e80d3))))) (q (q (q (q (w 0x1c6a04dc0a70216 0x165c159840305ca 0x103c20b812b0e2a 0x231422386750892) (w 0x26c1d787630f8a 0x1c5c017870304be 0x5440bc81f504f6 0x1a4018801b00b6)) (q (w 0x29a04dc0110082 0x2eec224891f075e 0x16b433a810d0256 0x1c0c12f88c5088e) (w 0x5e413d8717005e 0xc400d805b02a2 0x26c008804100d2 0x2eac5d08488805f))) (q (q (w 0x164c38d802f0083 0x5e413d809b040e 0xc412f801b00d2 0x13d40c2846e805f) (w 0xd743ef8abb0a7e 0x1a52018c34b0566 0x1c5c38187210842 0xc455d853f09ea)) (q (w 0x8a410d87230f62 0x9bc02d801b04be 0x4412381f90516 0xe2a034c02f02a2) (w 0x26e20787df06b6 0xf3404d86970e41 0x1c8c3d8803100d2 0x9bc11482270436)))) (q (q (q (w 0x5440fc828b04be 0xbc123805b0036 0x1ba404940318022 0x1c5c38187210842) (w 0x1ec402d87230022 0x544145826f0452 0x4401782470036 0x90419684fe80d3)) (q (w 0x1c642b2806701e2 0x1b3c572846f090a 0x1c8422381990dd2 0x1ec2033c42104d2) (w 0x9a421080670282 0x1c5c00882470422 0xf645b2406780b6 0x11ec26a87188127))) (q (q (w 0x157427a854d05ee 0x81c00e85bf0b82 0xbdc38c409b8e42 0x179410f84f50df6) (w 0x8ac014409d84de 0x7404d85bf0312 0x63c35387e7013a 0x9bc0498721088e)) (q (w 0x79438180670e46 0x91c0ba815100d2 0xc438e8011005e 0x2d1c2a6401b8036) (w 0x16c38b40299676 0x15341078998805f 0x1a0c2ea847f013e 0x60459e85df0be2)))))) (q (q (q (q (q (w 0x6c40d68ae502fa 0x1f9c0ef878303c2 0x1c64234818f0c2a 0x30c51f82110b36) (w 0x2ed4136828b03ca 0x44123805b0036 0xac0bc403182a2 0x202015c0d71266)) (q (w 0x6c5da801101aa 0x684145406780b6 0xe92034c24d0202 0x5e403585e30ee2) (w 0x19c00480b700d2 0x5240a7804316e2 0x6c5da801102a2 0x1cea021c03100b6))) (q (q (w 0x1a9c04481c503d6 0x28fc37584470bd6 0xc3c2a184ef0dce 0x15e02b8a0b0612) (w 0x2dc05a85ad0695 0xe0c02b8147021a 0x68408283d90ec6 0x1c27381b9049a)) (q (w 0x94033827504be 0x10c138802b10ee 0xc402d801b176a 0x162a003c1510022) (w 0x1e5c38a89090b5a 0x4345da827504be 0x4143b18063028e 0x1c0048a0f1266)))) (q (q (q (w 0x10c138802b00ce 0xc402d801b176a 0x402003c1510022 0xac033800704fa) (w 0x440a8804304e2 0xc402d801b176a 0x47408d8008800f 0x282c5004025976a)) (q (w 0x40401a80250582 0xac033827d100a 0x2ed4008815104e2 0x1c018805b0036) (w 0x543f68298806b 0x1ac3b18103005a 0x53c01280d70056 0x54400380350292))) (q (q (w 0x16c00d8bb50022 0x35c54a40078062 0xb1c1d5402587ae 0x940338103005b) (w 0x440a889a907ae 0x1c02d801b176a 0xb61eb802c806b 0x1bac50284490e7d)) (q (w 0x19d4367840f0026 0xf6447f8721088e 0x414168825f075e 0x250412680690342) (w 0x54443b802d006e 0x16c00d8bb50022 0xb60338035000e 0x11842d788cd0e7d))))) (q (q (q (q (w 0xd420785430026 0x25043ac83af0472 0x944390830b07ae 0x2ed400381030ec6) (w 0x544033802d0202 0x10e008805b0036 0x934021853f1599 0xc2c3ac810104a2)) (q (w 0x54401681030ec6 0xa0c003801100ce 0x544033802d0202 0x2dc40a2402d8022) (w 0xac1388035039a 0x6c5da81510062 0x10e008802d00b6 0x1b044c58b330e6d))) (q (q (w 0x157c2308447075e 0x1a2202bc73b0026 0x111c1d786c11316 0x103c02b871d119a) (w 0xd4009855f0472 0x1c01289410e46 0xa2c128872101ae 0xb401582710086)) (q (w 0x440a88bb50062 0x18fa02bc05b0036 0x4c2af805713e6 0xa2c11c82510e42) (w 0x9c44a087230086 0xd4016802b004a 0x440a88007081e 0xc402d801b176a)))) (q (q (q (w 0xaac04a8298800f 0xa2c12680fd1316 0xebc1c9402581ae 0x5e436a85690d8a) (w 0x97c138827d090a 0x3140188151004a 0x6c5da8011000e 0x962d1858900b6)) (q (w 0x1214028812f0da9 0x752015c25f09ce 0x27cc0018519009e 0x24cc030878b0532) (w 0x24015828b01fa 0x31431f802500ce 0x1c05f81510416 0x16c00d8bb50022))) (q (q (w 0x19438b40258062 0x16c018860b004a 0xd2c1598908804b 0x4400380bf0416) (w 0xc402d801b176a 0xebc001402b8b46 0xa6418f804b0892 0x29aa001c95d0a7e)) (q (w 0x5e404883ab0a32 0xa2c126801701fa 0xc27a846f04be 0x111c33a86cf0ade) (w 0x544305820b018a 0x2ed40088007017e 0x1624018805b0036 0xac38b80038b46)))))))) (q (q (q (q (q (q (w 0x168c2c380250abe 0x2ed40088007018a 0xc42c4805b0036 0x157c0158002802f) (w 0x4400380c50b0e 0x2ed401885a30b12 0xf6a001c05b0036 0x11cc22e84f511da)) (q (w 0x1b043678003090a 0x8e4145825f088e 0x544018860b002e 0xa2a001c05b0e2e) (w 0x54413a871f05a6 0xa2a00bc60b176a 0x1c8412880491106 0x182c00b87230006))) (q (q (w 0x2ed4008803102a2 0x21da001c05b0036 0x15408483ab002a 0x5441ec82511396) (w 0x2ed40088007017e 0x19a00bc05b0036 0x2802012c01101ae 0x664572402b85ce)) (q (w 0x1b1c46489090e32 0x11ec2d1871d031e 0x4e4015836d011e 0xdc0d0828b04be) (w 0xeac14d82c70532 0xc0628031074e 0x4242d180170e42 0x2fc0048151004a)))) (q (q (q (w 0x6c5da8011000e 0x541d5401780b6 0x440a88109002e 0x5ec0114015804a) (w 0x28fc234861503c2 0x1bac07b401783ca 0x9400b80238536 0xa2c001801501f6)) (q (w 0x1c0bc827102a2 0x16c00d8bb50062 0xba433240178022 0xb40e28716805b) (w 0x242d184470d4e 0x5e4138828b002e 0x1c05f803102a2 0x543b18003176a))) (q (q (w 0x5e02d801b0022 0x16942a6847b0941 0x1b0c2248b3d0df6 0x784373832f0e32) (w 0x71451f859b03be 0x18543f387170e3a 0x11a40c786750d4e 0x7940d18197088e)) (q (w 0x6a2016c5a3075e 0x1b9c0bd832f0de6 0x1c74234861503c2 0x3ec0168adb0e2e) (w 0x16c00d8007002a 0x28fc0018011002e 0x8c1d540158036 0x5400180fd004a))))) (q (q (q (q (w 0x16c00d8011000e 0xfe422386a6800f 0x1db456d85c109ea 0xbc001871d0016) (w 0x1c3918bb504ea 0x11d2001c05b0036 0x1a9438e4007826e 0x560fe85928023)) (q (w 0x16b200bc5970e35 0x41c2f8401b9776 0x99c28182908047 0x9612286030c4a) (w 0x9410982150909 0xb62ee88b2804b 0x90c2ad88950b91 0x165418983fa805f))) (q (q (w 0x3400780968063 0x187426187ac801b 0x7f410c400f8ae2 0xd60c18b5d046e) (w 0xc8c1ac86590c45 0x197432986670836 0x63c28f84e90ab6 0x10e1be89fe806f)) (q (w 0x156a024c24b16e5 0xc7c4d0404b865a 0x103c4d48405009f 0x1561da803680a3) (w 0x120a00fc1fd003d 0x60c4ab405791fa 0x9e413b817880b7 0xc8420e840480c3)))) (q (q (q (w 0x1a2c36781c280c7 0xa3c20e855f088e 0xac3f74065851a 0x2212015c11d080e) (w 0xd8c4a785d10fde 0x190c1dd831680cf 0x22034c0631142 0xacc21b8557117e)) (q (w 0x137423d833c80d7 0x6bc33184fd0aba 0x193c4538a9a8103 0xea044c42b0662) (w 0x1d8c497408f8aba 0xeec1e089748123 0xeec4ba40938d4e 0xc943a488991142))) (q (q (w 0xeec1e081c2812b 0x1b3c20a870d0c7a 0x94c10b4097888e 0x157c34a8473081e) (w 0xaf40e1409b821a 0x19e204ec40506e6 0xdac40b409f8dca 0x29e285881b0b82)) (q (w 0x100a054c42b01e9 0x1eb44308a55014e 0x148c30f8b4d01ce 0x103c0f640a78a16) (w 0x2de32f8899075e 0x111c3a480930db1 0x1e442918aba8127 0x12642e240c18a16)))))) (q (q (q (q (q (w 0x185c30082b9057e 0x17e40b805e818b 0x962063c35b11c1 0x7f42ae810d0832) (w 0x35616f8347080e 0x35e2d0832b077d 0x21fc1ea88df1375 0x15342a8855d0692)) (q (w 0x2142071c47b06c6 0x3b60b784750926 0xe9c1d5835b14d5 0x3ce0b3899c81e3) (w 0xf7c1f389a30dd9 0x10dc00e40f79396 0x75c0a1828a803b 0x157432b40f983ca))) (q (q (w 0xcfc1f0885081f7 0x21a41a140fd81da 0x10dc49c40ff88ee 0x40457f84088203) (w 0xd2407d4103886e 0x12e1e0804a81f7 0x41610082630b25 0xc7c30684e3108d)) (q (w 0x210c274855b081e 0xcc35582b3075e 0x2ba42f28178820f 0x29c0fb81f30217) (w 0x177414f40a78a16 0x29448585b6823b 0x16cc05488b90e12 0x14145be40a581ea)))) (q (q (q (w 0x8e407c412181a6 0x3e623485e708c6 0x1c8c27a80bb0875 0x4be27a82928177) (w 0x1c64364847d1249 0x1c0c207893c8267 0x2b6c2ca857507f2 0x111c353876d0e3a)) (q (w 0x4fe0c986328273 0x1c64364847d0306 0x136c414818f0d8e 0x15742e141418366) (w 0xfcc1fa865709be 0x50e26d8829081e 0x4ea04bc55f012d 0xbca0a2c713063e))) (q (q (w 0xec419288990542 0x22c41d541478766 0x51c37a87130212 0x1c643a483af01ca) (w 0x32c28387990caa 0x24437a41098472 0x35a048c2430bae 0x8e404887211376)) (q (w 0x177402983168123 0x1ca40ce80d30956 0x17c39180910e26 0xfc4084871d0ce2) (w 0x1e64350848909ae 0x63c3f386c70a0e 0x8e410382370196 0x60c234862114f2))))) (w 0x538e32 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,218254266155014),(1,1761313),(2,1139543211910078497),(3,76473229073770815925444768),(5,9335061429120135864353),(6,517972787932028935),(7,9335174024612539990130),(8,113648325319812956455591992),(9,121510666362994),(10,12013363260),(11,15703965722),(12,15101305032),(13,119857237352508),(14,1139532216457388065),(15,124252465029171),(16,127558852821160),(17,234211372563578895),(18,7707625170668625273859073011679256),(19,82209907429036953385967623),(20,61483082651646043738691925549800374316),(21,8117553798961519894667),(22,29319735037954828017942534),(23,72844274430684240669835289),(24,12765583798203408711709),(25,124259512541298),(26,13209264929291211792406),(27,309519467786277808306727206944),(28,1121499672650973329),(29,990912322330320938),(32,9335137998011389780083),(33,1139547610694393970),(34,8892303533759337332893),(35,166042363838608),(36,75263602079690012673384598),(37,544997683828957216),(38,16108044432),(39,9298244509318174548049),(40,58491143578514248248106271646279278624),(41,71032878391009657450405920),(42,309521584033682958710810918944),(43,4206335084793312657414),(44,370240508544743051130977787893157455863822),(45,13208985781440458965095),(46,93699684065910105492578360),(47,139104396075234),(48,9335137989764784038002),(49,1585335794821341216),(50,309521584070644009649404829773),(51,5132063720829772914335383287423091),(52,15054128499943426236448),(53,76473192153258317801635954),(54,11142315350214140239889),(55,103365301502086),(56,702630269467648091),(57,7464236253308889878526526742724648),(58,1098979471732318311),(62,63229099565085),(63,1504328725218017294),(64,114861309107808598112428077),(68,9335106467319594090611),(69,114860719424487788259270685),(70,1139543211977138336),(71,1103502869682610218),(73,307045703918259249557736652832),(74,7464798281412636652810498506235936),(75,309521584070644009649404862496),(76,123709487841425),(77,940946263575440282888371535899),(78,63145469517484062153582065170546065440),(79,76473708761182573151199346),(80,123155772538913),(82,72846451637447675317248114),(83,1139543212648259698),(84,9335110970919221911666),(85,14362542201),(86,132506252435609),(87,563016481593032729),(88,1139547602573566041),(89,132506252279961),(91,871580820129452313877412585504),(92,1139476684073574489),(93,1135044011000389741),(94,1396179108953858073),(96,76473450479735143601938546),(98,65305790046649865414982048777796976716),(99,9187514497032605311176),(100,12987232991552560046177),(103,544998782736719897),(106,559615396757690417792672432188),(107,75264524637600870110429368),(108,57181517660198),(109,13577312604388663763017),(110,12987070831177098764368),(111,75259875432023019672190998),(112,1013428124397052057),(113,7505118026275152148489828236681266),(115,1085497266796888209),(116,61484056442545548688442607980019204146),(117,130299309285418),(118,123709756735633),(119,11142873814162267832334),(120,8523382169133892862102),(121,1085491220020125853),(122,8670983145520625279090),(123,616566986015765828475464917107),(124,720603431458627606),(125,134704335314994),(126,1121520016971530385),(127,8855450586256713711760),(128,139104060399773),(129,109417121713999877736587306),(130,68727195131957),(131,41210956511948211891989021212076154912),(133,1139540459640914034),(136,1139543212648317146),(137,522480784801194034),(142,55497419014483192635505151981115228166),(143,1121520015965093993),(144,7504776311600451459777816042815498),(145,68727060914193),(146,1116946039740956704),(151,1008926175915778141),(153,7505387892670207184922405576876082),(154,132506251952273),(155,9335110970919221928151),(156,9335133444378949541920),(157,12986944724889504055321),(158,14315155339691296514137),(159,7261409681997679972151739952742438),(160,1053968764964331627),(161,5131915129939209256279175743225883),(162,12987471713117256548377),(163,58492806419150407278871016666615701536),(166,64329081315379),(170,1013428124397019250),(171,85771571437601),(172,53332219731985),(176,132506251927705),(178,123709487816849),(181,123709756219537),(184,563013181447528474),(191,1612355193965133865),(195,136349643186265),(197,8892339553210977157153),(198,1139534415212970144),(199,420),(200,63145794036037720617211347521329856569),(205,1121528263711334514),(206,196819561537623),(207,132506252452040),(210,846826250805483350643509715035),(218,199018786078731),(219,972895731106128019),(221,139104932937909),(223,1121528813467205789),(226,13577938677313427341409),(228,1117010361842286614),(229,1135030261869314080),(231,9187564043226246914162),(233,990912328974418034),(236,94902890647218711393550342),(237,1139543212648005749),(238,1139540462862172328),(241,1657452763560935472),(255,1878064819844915225),(257,563016481593065501),(260,126039851265291479042154522),(262,1139543212715114672),(270,131955691233424),(271,1139542662825025650),(273,100948885025055535192997911),(274,8634089656823047585906),(280,47834259308566),(281,15705260107),(302,56630687907854),(319,56630755123222),(328,220457719136328),(330,9335133418540023283744),(331,111829918476949987696984103),(337,1585320401255989325),(342,14161445043),(344,62129319895057),(345,120410953375858),(353,139104932864145),(354,1085491215993086097),(356,1135044009322422387),(365,1558374128561651804),(367,124258908258418),(368,7717978134),(375,62129386946608),(376,1540357522304196690),(378,9335137992516784808050),(381,15200626076826045120544),(384,14362542103),(387,9187564043225575850098),(394,139103321661455),(398,183623408467982),(408,1139543211977171104),(414,134155586650226),(415,1121520017038639249),(425,6936809416135599331503817682403334),(432,120410819158130),(433,15705333875),(435,118211661160562),(446,139104933027954),(452,139104664330354),(455,1139547610694828146),(458,1540279456911474710),(459,12618117938603604238358),(461,1053963273782337650),(483,36271058496239748084465688),(494,9335110970919087186035),(495,136903761952921),(500,1117015867454570701),(501,1139543210634739888),(503,1693419988130267192),(509,1558298803491651613),(510,1558295504352788506),(514,1585320401323032608),(517,990912328102002771),(530,37480131907821365445066780),(532,1121528813467689120),(541,131957099831405),(547,413),(549,1657386792527921232),(551,1504258906900848657),(552,1630371792169033819),(554,1711436585663037532),(555,1504258906229702670),(560,563016481593032760),(561,3758506006),(562,66526292361241),(563,66528238829624),(564,432),(567,1711436585126035516),(568,123709890822259),(578,1711436585662906428),(580,15436898419),(593,9298280541963685781730),(603,37783396483989687744757812),(605,1657386792259289136),(607,626470506182407361891413753970),(612,1585320401255899168),(621,416),(624,986406529451376754),(627,12684951709),(628,53332488683552),(632,101166680875153),(635,1013431426623348850),(639,37783101318056363772248104),(640,1017932277471658098),(643,428),(644,1139534415279685789),(647,9187564045425672847533),(648,1139547610761887858),(649,1139539913509404845),(659,114860719424487788796141597),(661,563009333156724765),(674,1360219044565876774),(676,9335110967620351402099),(679,981902930294153331),(681,76473708734155476956676211),(694,1139547610090455154),(695,9298276030114096889970),(698,53332488618016),(699,1139547610761625714),(700,1135044010798555251),(701,124258907996274),(702,9335174027361318928498),(703,4026941466),(704,1139547060938580083),(710,986406529921523826),(712,76473708689116178658041971),(713,7181140018),(714,436899197002973213),(715,7181139994),(717,6912606222),(726,7718010906),(728,7584153617),(729,71032878418063697519378546),(731,76170628638939238846660722),(739,100957333674372041076719688),(740,66527433523256),(741,1711436585126035485),(746,213856219643910),(747,13651153631026661179442),(750,224851335921670),(751,224853617901608),(754,1139540460714762354),(755,3547451),(758,3514641),(759,436899746356133905),(760,213308745809960),(761,218256548134952),(763,6912557070),(767,3318049),(770,3187043),(771,3187015),(772,120960977133715),(773,16174710961),(774,990912328974811250),(775,68727127891997),(776,136905372278899),(777,517964540790104090),(778,3547439),(780,1139547610090717298),(781,132506654998697),(784,3547447),(791,8634089657373205602418),(792,136904768397426),(793,196819494387782),(794,58830449360938),(795,59380809293866),(796,195168951697480),(797,222656742391880),(798,563003285842886688),(800,481941791085092944),(801,224306009833544),(802,12987052816778924843040),(806,76473450484245341574242449),(808,1085491219214500000),(810,3514703),(811,63779392602162),(814,3449175),(816,3514711),(817,1711436585663029293),(821,1117015858796429344),(822,3514715),(824,1085496717980950733),(825,123155504037921),(827,826975986097646090927729082438),(829,9298280541962477576307),(830,1135039054674198608),(831,139102986346610),(834,117657945710695),(835,7181058074),(836,13873068562588793446456),(837,544988887400505424),(838,66528238829593),(839,16980582641),(840,9187564045424129376432),(841,8080281956762583310425),(844,1135030266030063648),(846,563012079183962138),(847,85768014364714),(848,843787),(855,1540284404713799705),(856,1414216053290786842),(857,563016481593057340),(858,1121530462802215026),(860,544988887064903712),(862,8195009592078595304595239553302568),(863,132505983885488),(867,3449191),(869,9298244509318174744777),(870,563012083009724464),(872,136349643120727),(877,28455182449),(878,7718395930),(880,7748434218219788238904),(884,563016481593106461),(886,8670960626972396986483),(891,136905574121644),(893,15772475506),(901,544997684231733304),(902,563003285842821152),(911,16980517037),(914,544988887400505361),(915,13060808273374600577066),(916,170430141087763),(929,563003285641101341),(932,62128917250080),(935,8486515705333084250312),(937,13356582241024900554813),(946,13872496542763753201752),(948,196828218581079),(951,3481959),(960,1040450275608043655),(961,166033436835854),(963,63145794622824019616750662465285308460),(971,12684861564),(972,3514721),(975,8855491120853322792992),(978,3099395317540793450536),(984,1121530462063755417),(989,3416411),(994,1139543210634641553),(997,128650578813027),(999,8634112177563386011744),(1004,8892344074404670046384),(1005,3481969),(1006,166033437286448),(1010,1414199009651957786),(1011,3449203),(1012,1139547609688113333),(1016,139104395559032),(1017,9187577559523358728417),(1019,34759827421229969580310534),(1020,1918659564040838266886),(1021,138555109056627),(1024,9187577553474769576146),(1025,166033436753934),(1027,170431214977074),(1031,129207784136843),(1034,1139543212648005808),(1036,139102985822269),(1038,1139531116342493384),(1039,1135039612953878697),(1042,139104060407989),(1043,199018853261403),(1044,3416427),(1046,139102986403949),(1049,1085497268072218825),(1050,9298172442926029996188),(1051,14020088508102268911676),(1061,123709622509772),(1064,123709890977992),(1066,136903694680169),(1080,12987070831177367224352),(1093,132506990739625),(1094,13356005721448725102666),(1095,1121528813870252208),(1099,563013732679901244),(1100,1585329197751697440),(1102,1657386792527921249),(1103,4612231007314721300560),(1104,1585333595798052896),(1106,139103321661585),(1117,118761685926023),(1118,990912328638890130),(1122,16106922065),(1125,9334899240155896021040),(1126,62128917282904),(1127,1139539913106628796),(1130,28723617905),(1131,1058469622188753101),(1132,1058466873409683661),(1140,16980385949),(1145,12322934004627232448586),(1152,13577938677313427013729),(1153,1121520013012082833),(1156,138553499271261),(1160,123709018439833),(1161,1540284404713701401),(1169,1013428127618662560),(1183,132506990542993),(1185,1085495617529675945),(1186,1666456664415027250),(1192,1666456664482406450),(1199,132506722107537),(1200,132505110978665),(1201,12619077197077225750535),(1207,1058466873409249419),(1209,1634868793652772896),(1212,1630361895557636173),(1216,1040450275608510665),(1219,127008761258150),(1224,136904768585881),(1227,1085491220020101280),(1230,1085491220020125856),(1236,121510733349021),(1242,1121523866068074712),(1245,136903762043084),(1253,136904768684185),(1259,1139539913106366621),(1260,136904701575337),(1263,132502963200081),(1266,139104597278893),(1278,1139547611365736648),(1286,1085491220020134100),(1291,1396163716999069721),(1293,136904768684193),(1303,10805313552),(1305,972895730300936330),(1308,1558304301117038618),(1311,1179663),(1314,1630361895557619754),(1318,10805452881),(1320,203417436708962),(1323,129758144512172),(1337,1666395641519759447),(1340,170432020283430),(1341,126458870366247),(1342,172631714603050),(1346,1058469622188712090),(1348,10805714972),(1350,15435751495),(1352,127008760193063),(1359,16711622828),(1365,123709823385689),(1372,111610900471954),(1373,132505379938449),(1383,199018853261410),(1384,138553095626845),(1389,16107307057),(1394,15503081578),(1395,170432020283414),(1396,16980091048),(1399,1121528813870399656),(1400,1139547611365474472),(1403,544755279439118145865691332752),(1413,1630371792169033826),(1417,1824026575072108616),(1418,1837537373954220104),(1420,224858248519724),(1421,1121530463808970936),(1429,1121528813467697312),(1435,199026839224427),(1437,170432422887465),(1442,1121520016233332893),(1454,196819494387799),(1457,10201260055),(1471,9298244509318241558704),(1474,222657211752454),(1475,1121528813870252141),(1488,1139543212648358057),(1501,14631010331),(1502,13208765039629923311714),(1503,12322934004627232448526)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2259379 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xf1c52b84f501b5 0x10441118513012a 0x1a6438680e5081e 0x1c7446287491132) (w 0x1a9c32a871909ae 0x1e6438a84c9088e 0x5e2048c7170a0e 0x1bd4308804909e2)) (q (w 0x39439087030dce 0x25c2938327075e 0x44439186990c7a 0x14c38a80910a4a) (w 0x8dc53c80cb0472 0x19b431085e70d9e 0x141c2348447040e 0x122438b87190306))) (q (q (w 0x2314092404989ae 0x1a0c58c805c80a7 0x99c1a4871308fe 0x1acc2eb81130a9a) (w 0x1884103848d0abe 0x2460c787e708d2 0x203a04ac365036d 0x100c2048349128a)) (q (w 0x25e04a800905d6 0x1af456881e70529 0x25c38a84c90c76 0x12c59d87130f02) (w 0x135c3908053030e 0x11a43108207091a 0xdd41d7818f0fce 0x1c7444c840f0e92)))) (q (q (q (w 0x5e206dc5070f32 0x38e3f480e30a26 0x3961b28609074d 0x28cc1a489450951) (w 0x39400482af1176 0x1f9c07181cb12de 0x3e40f140e3831e 0x88c37a82371396)) (q (w 0x18842838655076e 0xebc22386a708d2 0x1c0c4eb817881cb 0x1c5456885950fd2) (w 0x2764072871301c6 0x22641d7840f01b6 0x12438e88c50e92 0x141c3cc82070e2e))) (q (q (w 0x2ba40ed854c81b7 0x38e5d0805f08f6 0x2c4c31d837109d1 0x175c2a6847f0d02) (w 0x1f9c39088a10ff6 0x1e643918063031e 0xa0c28740e58a0e 0x15342ae8b1b0dee)) (q (w 0x15e425e8aef08f6 0x1f9c06d80e301ca 0x123438b8207031e 0x177a024c4d70092) (w 0x2274321856109f6 0x5fc4bc854d06ea 0x1d2444c84ad0096 0x1c7439082070f96))))) (q (q (q (q (w 0x1a9c28387990e32 0x63c3f386c7088e 0x1fda06dc4db1052 0x1c4c5df83b3001a) (w 0x15442ae83491002 0xebc0da89790a9a 0x81c3a488990f96 0x1e6432a87190e3a)) (q (w 0x20a40c787e70a0e 0x4fc567400d89b6 0x1f3c53d81b31616 0x1b1c38d873b0e6e) (w 0x39626d8829031e 0x394006c00d01b5 0x171a06dc0490e36 0x1c54119813d0c0e))) (q (q (w 0xaa072c5070caa 0x3940378009130e 0x12c3898781017e 0xd8c3908053030e) (w 0x1d241d788c5091a 0x1e6438e8899081e 0x20b422540098a0e 0x244da84ab0cfa)) (q (w 0x97c09687030292 0x95c08683af081e 0x1b7410387491132 0x1c6c38e88c50366) (w 0x179c283879906c6 0x12422386a708d2 0x502004c71701b6 0x1f9c10385930266)))) (q (q (q (w 0xae26d8829031e 0x99408780231005 0x164c36e807d04c2 0x8e2348615040e) (w 0x17bc27a864d0dcd 0x1c5411988270286 0x20a408681b30206 0x12e2c9825f09b6)) (q (w 0x41413385df00d1 0x8c381804b0e46 0x81c2c986dd1676 0x11a431085070f32) (w 0x184457740238056 0x1c5c01580230e42 0x12438d83630012 0x1c4c05b87148013))) (q (q (w 0x24c35c8799082a 0x2b9438c85070aea 0x51c389402389ae 0xd41184049816e) (w 0x1ca402b80d3006b 0x60c1508b5d0d42 0x1b1c234862109ae 0x25455c404b831e)) (q (w 0x1c4c0e9860d00d6 0xebc0c38693081e 0x1c843a485750d72 0x8c05c857480d7) (w 0x8e462871d0e92 0x1c3432a87990091 0x1c8c34c85070e92 0x1c5c38e88c50046)))))) (q (q (q (q (q (w 0x8e37d871909ae 0x18cc10282a50bb9 0xcc065847b046e 0x18843508183020e) (w 0x1260c786c708d2 0x1243898a8d00a9 0x1bec38c872100d2 0x126283879907e2)) (q (w 0x26ec30586bf11b1 0xa6c25583a30c62 0xacc23d8633092e 0x12402587130066) (w 0x29c391818f0d8e 0x12637d87190306 0x1c0c009888b00c1 0x125c01887130956))) (q (q (w 0x17c23d863316ba 0x1bec38c81830a16 0x1b1c283866d0e2a 0xddc31c4031831e) (w 0x13d424b84550906 0x7e44af853f0956 0xc7c15e83270dce 0x1c8c34c8ad110e2)) (q (w 0x1b3c36384c90062 0x141c223818f0f32 0x60c01180490e2a 0x1c5c26b86fb0e32) (w 0x1d2405885748047 0x29f43d2403180d6 0xdd415f81e903ce 0x19f436685e7083a)))) (q (q (q (w 0x6cc23487490aea 0xc4024c7230e3a 0x4bc31b40318e3a 0x9d438a87170aea) (w 0x2b444b9845080ab 0x1c543cf80550e46 0x1c5c38e88c50062 0x20ca018c71b0366)) (q (w 0x13d416b881d0b1a 0x11ec2438acf0c6a 0x20a40d980330566 0x250c0bc405589b6) (w 0x19fc0fc87c512be 0xc9c20786e70736 0x1c4c35c8645063e 0x1a3c38f872100aa))) (q (q (w 0x1ac202ac5070f32 0x18342708051021a 0x11ec243863505ae 0x141c3cc81b30066) (w 0x14639184690bce 0xc4c15086810e4d 0xed432280371626 0x141c3cc88a10d72)) (q (w 0x1ca403d802c80c3 0x60c35085f7006e 0x11a43108719151a 0xb6283879900c6) (w 0xb425180bb166d 0x14438980610e42 0x6cc1f880550e46 0x832016c4db1052))))) (q (q (q (q (w 0xde13a85e50c16 0x17bc18f893f0dcd 0xdc3918ad10e1a 0x18dc1fd84f50e06) (w 0x19b401687150466 0x1c6c0d980310a0e 0x2600487170046 0x25a028c4210b95)) (q (w 0x24c38987190f02 0x1d241d7872100a6 0x103c0c787e70e3a 0x168c26b88c50aea) (w 0x1ec407d88bc80a7 0x11fc2a84055812a 0x18ec33b8681071a 0x15438981470766))) (q (q (w 0x107c38a805304a2 0xebc0af87030b2a 0x1f9c28387990caa 0x15d41ba840f031e) (w 0x135c38e8749118a 0x109456d82fa80a7 0x15638e812702c6 0x195c57382150ad5)) (q (w 0xe8c1d583490196 0xa4433b86bb0536 0x81c02a8703083e 0x141c32a83af088e) (w 0x15d41ba84690c42 0x4e202ac71d0e92 0x1c4c02a85951512 0x1bd41db83c3078a)))) (q (q (q (w 0x81c46285a300a6 0x14e26b871d0e92 0x28fc013859b054d 0xf0c323867715b6) (w 0x1bd406286e7076e 0x324386841d02c6 0x135c02987230396 0x1e6432a85ed0012)) (q (w 0xdd422386a70a0e 0x1c743a488c50aea 0x1f42a240278e2e 0x240b4815f0e06) (w 0x9c38d84690c2a 0x27940d9808e80a7 0x6ec4ec80e502f2 0x1bd40c383b70786))) (q (q (w 0xebc006848d00a6 0x15d4207871d0e92 0x9c38d8717118a 0x2314013871b0092) (w 0x206401d400d8e2e 0x9e10381b30b26 0x186201dc00d0045 0xc2024c56d055a)) (q (w 0x1c4a006c00d0076 0xee09d80318066 0x2052029c48900bd 0x2402ac2870502) (w 0x277c028405f801a 0x7e40b187030396 0x18622386cf0e46 0x1bd43908187015d))))))) (q (q (q (q (q (q (w 0x19c414280d680c7 0xa24124869080d3 0x27418f855d0b3e 0xef40348ad10d32) (w 0x1c8c26b8525075e 0x111c36785070f32 0x18c0ac83b70e26 0x18437387230dea)) (q (w 0x1224004800d00be 0x1ae19381ca80d3 0x184373806902be 0x8c004800d00be) (w 0x12f41d78a1a8047 0x1c8c37a806302b2 0x3402f80610dce 0x18601186fb0012))) (q (q (w 0x14418f8b870e41 0x57c38181cb0dd2 0x1b3c01186fb00c2 0x2402f8723088e) (w 0x168c0a04023801a 0x1c4c38a803300bf 0x1c0c19381250b2a 0x240b4815f0dce)) (q (w 0x1a3c01184870e36 0x25843734061801a 0x19ac0ac85c9063e 0x18437a81870486) (w 0x3438f868f0fe2 0x57c03586e680c3 0xec34c406382d2 0xedc01882da8077)))) (q (q (q (w 0x58c38187430842 0xac01d83270dce 0x18439180630dea 0x24283866d0f32) (w 0xc601184870e36 0x394389840f00cd 0xc9c3358125080a 0x141c3cc848d0dce)) (q (w 0x1bd40c3802e8077 0x392017c1f902d2 0x19ac0928405005a 0xbc373803b064e) (w 0x2428387991142 0xc424680230e36 0x3438f87f10d1e 0x61c0ac86e6805b))) (q (q (w 0xbe37a8721005e 0x51201dc3630945 0x18c4305888f060e 0x1bd401784bd0076) (w 0x2428380630f32 0x340118031005a 0x29e414b83ee8013 0x1c5a006c2070abe)) (q (w 0x16c437340098012 0x1c742568023914a 0x60c53c402d8e42 0x188401686f50486) (w 0xb6390871908d2 0x1b9c0aa82b10e25 0x2aaa017c719114a 0x1a1438580a90026))))) (q (q (q (q (w 0xb401786f50486 0xb6390871d0e32 0x116401685b1145d 0x1c8438e8719095a) (w 0xae015871a805b 0x63438584f71555 0x8c37a86850486 0x8e38c84ad0056)) (q (w 0x81c57380cb01d1 0x1b1c23486210f96 0xcf2017c18f0fce 0x87c28083670416) (w 0x1b442ae8713005e 0x90c3858689075e 0x1b04011816d0dea 0x12b40168487088e))) (q (q (w 0x8e38e87190e42 0x22003c42b000d 0x28fc2cd402d8046 0x1c64161802f95b6) (w 0x18610486128063 0xb600480310059 0x244427f82b70685 0x1bd446b819101da)) (q (w 0x8f41a48371075e 0x175c3b282410486 0x12b43fd82070022 0x1c8c36d87db0e42) (w 0x1f9c22386cf0d82 0x18e38e8719031e 0x3d42d9842d0b6d 0x1ae0ce871280d3)))) (q (q (q (w 0x1c7438c8721095a 0x11b45de83a280df 0x3d4159806908f6 0x1c84031806f0066) (w 0x1c6439186db0ede 0x38437a40638e3a 0x59c53982430e26 0x1c8c03887fb0022)) (q (w 0x1f9c22386c10e42 0x5940174011831e 0x1ac034c60f0e06 0x1dbc03187150022) (w 0x1c8c39086db095a 0x24008c71d0e32 0x1fec5284063805a 0x1a12035c7190f96))) (q (q (w 0x1b9c00c809907c6 0x2934194847708f2 0x1c6c256867d063e 0x1be38e87190e42) (w 0x18e016800900c6 0x11e423a82c90031 0x183a038c19b07ca 0xba047c7150036)) (q (w 0xba049c71901fa 0x1c6429387031206 0x25604987150e46 0x254034804b0e25) (w 0x235433680930e2a 0x1b3c23485e70e46 0x1a638e8719088e 0x23e3818269011d)))))) (q (q (q (q (q (w 0x1c64034816f005d 0x3f420782da80d3 0xbe0178903067e 0x154408682d70815) (w 0x1f2c10385ad111a 0x136c414818f0fce 0xebc17840938e36 0x35435a87130692)) (q (w 0x103c2ae80930066 0x9a42e58715112e 0xbc0b387030116 0x1c64391871b0876) (w 0x19b433084870e3a 0x1b3c23485e70a0e 0x18c017c069088e 0xcc2016c009005a))) (q (q (w 0x27c085405580aa 0x1c7c02a81110912 0x28fc03f40558a16 0x1c4c3428233058a) (w 0x18e38c808d0662 0x201a02fc05f0e35 0x8cc5dd83fd003e 0x90c02f80330e2a)) (q (w 0x5b40b386f50d0a 0x1954336862100c6 0x1c64390850708d2 0x240168055090e) (w 0x644ce8712803f 0x194418f833708ae 0x4d451f859b03ca 0x17e28386550e32)))) (q (q (q (w 0x34052860f0e29 0x1bd434287030486 0x1f9c02f816d02ce 0x111c0c786210d82) (w 0x1c64391872108d2 0x3600f802d0012 0x18e05680330d09 0x584342801301e5)) (q (w 0x18c38a808b0e06 0x179c36787e700d6 0x11a4223818f0cda 0x1c8c390871b0a0e) (w 0x34009c4870e32 0x3600f802d0012 0x2cac21488350031 0x1d3c5064019837e))) (q (q (w 0xf44052867b018e 0x2a3401a401f8d1e 0x7c01ac7130602 0x63c04786210d8e) (w 0x640b6816708d2 0x7e34787190e46 0x1c5401580330069 0x1b3c36387030116)) (q (w 0x59c33686210bce 0x11a4223818f02da 0x1c8c38d80190a0e 0x7c243868f0e32) (w 0x24016800d0033 0x1c4c23286f4801b 0x81c39080070b22 0x153c10e8552800f))))) (q (q (q (q (w 0x7e37d818d0132 0x1841ee85091775 0x136c00f87130156 0x1bec39080070e2a) (w 0x212c4c08342800f 0x1c0a00fc0991246 0x3fc207842d0406 0x1c4c23286f502d6)) (q (w 0x195c1a488d7003e 0x1c5200fc6fb040e 0x1c8c3fd801f0122 0x1bec26b8721000e) (w 0xa0446780f0800f 0x118c38980cb026e 0x1bec103842b08ca 0x7e0b686f50486))) (q (q (w 0x108c04d84b707dd 0x1b0436787e703fe 0x63c26d82030d3a 0x7c39187fb088e) (w 0x1c0c37d82070e3a 0x5b437a824302ce 0x16200fc721000e 0x188413080cd1676)) (q (w 0x293456d8a3f0bda 0x141c234801b08c6 0x1bd43818243003e 0x5b40b3816f145e) (w 0x116437d8207000e 0x1c8438e800d0012 0x10ac31780468037 0x534346401f8112)))) (q (q (q (w 0xebc23280cf072a 0x3b438983010dea 0x48c373809902d6 0x1c8438e801f0e46) (w 0x185428386610e36 0x1d4c2cb401f88d2 0x23a416d8bbb081e 0x7c38a84db1052)) (q (w 0xb638d85070cda 0x1c5401684510e45 0x20a438d871d003e 0x5bc026401f89b6) (w 0x2400d801f803e 0xb600187128037 0xc0c786c700b5 0x302019c0090e32))) (q (q (w 0x20940ab81790082 0x1c7c28580050202 0x47201ac7170012 0x1954051834d01a6) (w 0x19432b827f0d42 0x1c6410387fb0a0e 0x149439083b509ae 0x15a023c72307e2)) (q (w 0x28c0698b5d0d42 0x197436382f104fe 0xed426b8719031e 0xcc01a80470e42) (w 0xd6004802d0e2e 0xe2430580e702ad 0x14c2dd8825006e 0x1c5c019850b000a)))))))) (q (q (q (q (q (q (q (w 0x1fec53940378012 0x21c04281e0808f 0x1b9c3b4895e80a7 0x227c18f818300a6) (w 0x185436380370e46 0xd438a8469031e 0x2401687210066 0x215201ac7190e2e)) (q (w 0x8e437a819d07be 0x152453c80bd006f 0x1c640c1802d0006 0x2a7c03a80d880a7) (w 0xdf41c7804308f6 0x1c640c180530087 0x63c36384690c42 0x14e38e80350012))) (q (q (w 0x12bc2ee8b150049 0x1ec53c87290962 0x37401f8183033a 0x23145df88f31226) (w 0x19d42c48719151a 0x11a431084470d9e 0x19540c786c70cba 0x1c7401687170a0e)) (q (w 0x1c64029804b0e46 0x9601a8009005a 0x2eec3cb800b0b7d 0xb453980610aba) (w 0x14e2d187150e2e 0x1f9c26d81830086 0xcbc25d4043831e 0x9140ad84b103de)))) (q (q (q (w 0x2e1400086270bfa 0x60c53c823701a6 0x1abc08b81150ac6 0x81c1a8817114e6) (w 0x23c0258127005a 0x9438a80430e46 0x1a9c2c487190e3a 0x19742348621088e)) (q (w 0xb438b818f0fce 0xda000c0350012 0x122453c80bd0ce2 0x63c36384690c42) (w 0xd40008183005a 0xb402587190012 0x56a012c0090e32 0x34c2ea85fb089e))) (q (q (w 0x5c405e8237022e 0x1ca42838655040e 0x11a431087190306 0x9404781270e2a) (w 0x434787230e2e 0x12c004802d006a 0x638c8009005a 0x15ec20380b505bd)) (q (w 0x121c00282f10692 0x1c841da818f0cba 0x1c5c00080330056 0x11ba012c009005a) (w 0x17740e08267162a 0x29f425984b50ff2 0x6cc3ee819d0d42 0xbc41cb80a301a6))))) (q (q (q (q (w 0x1c6c38c80250e46 0x179c30a84470d9e 0x63c363865d08d2 0x1c5c39083b50002) (w 0xd4a012c009005a 0x9744b1832300f2 0x2a3416e82a30c82 0x1c841da80250e2a)) (q (w 0x19d438d87190e2e 0x19540c7865d088e 0x4004802d0a0e 0xae10f8048804b) (w 0x7a4145825f03b1 0x1f7403d81e503ce 0xfc37a82510366 0x2a345df88f31226))) (q (q (w 0x1c6438b81510e3a 0x11a42f386150e36 0x141c32a818f0cba 0x940008009005a) (w 0x12ac5bf828a8067 0x9443ee819d03ca 0x1a3c54689130dea 0x197436380250066)) (q (w 0x1c6c234818f0c2a 0x54438b87190002 0x37a000c009005a 0x79c35e402586a2) (w 0x1e5c0ad88cb0bfe 0x168c01683b5024e 0x15fa019c18f0fce 0x232a01ac1310256)))) (q (q (q (w 0x1c0c3cb803303d6 0x188459d88cd006a 0x135c246846908ca 0xed400086fb040e) (w 0x168c004802d0e2e 0x10400281dc8067 0x1604019871d0a16 0x1c8400086fb0012)) (q (w 0x6b413382568067 0x179c3f3823d0052 0x11a40c784610c42 0xcc39187fb040e) (w 0x240168721076a 0x1bec26b8717091a 0x2bc42df40298002 0x168c3cb89d70072))) (q (q (w 0x130c4fe859e8067 0xd6128899107be 0xd433980330141 0x1f9c0298549003a) (w 0xc0a8818f09b6 0x79417740338df6 0x9444c8828b0956 0x3e411d8072806b)) (q (w 0x2f4170829d02fa 0x54437a8b631226 0x11a431086a7040e 0x19d406e818f0cba) (w 0x1bb201bc02d088e 0x231401b8035086a 0x1bec001815109ce 0xb941ef40358e3a)))))) (q (q (q (q (q (w 0x6ac2ae84ef0b3e 0x94427a8257090a 0x28421085cb04d2 0x1c5a01bc7170e06) (w 0x11a42f38037006a 0x81c39184470d9e 0x1bec00480330af2 0xb8201ac0010052)) (q (w 0x3dc5b1818b0472 0xdc2738035097a 0x15e439182070006 0x111c36780290066) (w 0x437d84690bce 0x48201ac009005a 0x940b880d1022e 0x63c3f380350e2a))) (q (q (w 0x81c26b848d005a 0x1bec01480330e46 0x1e0a012c0090002 0xa2c08c81e5007a) (w 0x17cc1aa82390bea 0x41433185d708c2 0xfc408187230ff6 0x185422386cf0366)) (q (w 0x20a40c787e708d2 0x97c086872109b6 0x11a014c7030b26 0x4a4014871500a6) (w 0x81c36e85931676 0x188426d871b02a2 0xed40c787e708d2 0xa601687170e42)))) (q (q (q (w 0x8bc2bd83490391 0x1574567846708f6 0x46c2df84f50d0e 0x40c0058101021a) (w 0x1c6c0d980030f2e 0x1c841da84db1052 0x94014802d0e2e 0x5a019c5a30012)) (q (w 0x5e200bc1310256 0x186c38f80050cfe 0x5c345831f118a 0x401680330e06) (w 0x9401487210e2e 0x5404040058012 0x16ac392401584ce 0x18140ad8481159e))) (q (q (w 0x2cec2f985f10bfa 0x20a4310859308ca 0x11a42f38a7d09b6 0x257a00bc1b3005a) (w 0x1b8425583611576 0x7e414582390b92 0x18d423d856e8067 0x10240a482d70186)) (q (w 0x2b3c2d38466806b 0x15bc145847b0472 0x1c8426d88290c16 0xfa402240378e46) (w 0x91c061828b15ee 0x4342cb803702ee 0x1a2a01ac1b3006a 0xd420789a9009e))))) (q (q (q (q (w 0x5c0fe80330ce6 0xc0a8812709ce 0x1c7440f8717076a 0x1b3c39180150f0e) (w 0x1c6c390848d0052 0x136c41484470d4e 0x277c3454017805a 0x55c21085cb03f2)) (q (w 0x1e1c38e80170e06 0x12340028723002a 0x1b3c353871b0e2e 0xb426d8829088e) (w 0x2401280290e42 0x3ac2e040058002 0x1c5c0d987970016 0x105c51c40178b46))) (q (q (w 0x1eec38d87031776 0xce38a871709b6 0xd63c38267106d 0xa2c25582390b91) (w 0x1b201bc1f912be 0x139c01b86e7010e 0xc7c01a871d103e 0x5c3918909113e)) (q (w 0xa400287150066 0x12340a88721076a 0x1a9c38d87170002 0x11a430a84470d9e) (w 0xb401284db1052 0x7401340058012 0x4041f380a0802f 0x11ec56784f50afa)))) (q (q (q (w 0x1a3c00b802b001e 0x136c414871b0002 0x12ac480400f8012 0x128c35385790042) (w 0x136c4148acf08f6 0x285a00bc4470176 0x177c0ad817d047e 0x5434086830bfe)) (q (w 0x71404180170902 0x2b3c028847b0946 0x3c39180bb14fa 0x1c6c0d98717091a) (w 0x188422386cf0d4e 0x136c41484690bce 0x14004802d004a 0x14c26d400f8002))) (q (q (w 0x1a7a00ac18f0fce 0x14442bb800b04be 0xac23d8acf09ea 0x6cc38b868f002a) (w 0x9426d88290e36 0x3c38a80050012 0x2405d86368013 0x6cc002800f0e2a)) (q (w 0x600080250e36 0x1600080550045 0x400d8151000d 0x63c3f380e3000f) (w 0x1600286fb040e 0x34008815100bd 0x17438940098002 0x2b437a84650486))))))) (q (q (q (q (q (w 0x2442eb87150692 0x2437d8007040e 0x11a40c786210fce 0x439080050e46) (w 0x1dc077400589ae 0xc437381eb0652 0x434782c30e3a 0x1e00284690c2a)) (q (w 0x3ba004c019005d 0x1b9c03b8adb0652 0x11a430a800101fa 0xf440d2400b8e3a) (w 0x2d14164847108ea 0x1c40058715011e 0x1bec39185070cc2 0x1400080070012))) (q (q (w 0x12ec542811e8017 0x1a740868adb050a 0x5bc5268703011e 0x1a9c38e800b02ce) (w 0x1bec1038723088e 0x400380050012 0x15744a88aee8017 0x81c2bc800b0fe6)) (q (w 0x1f9c00380090df6 0x160008005031e 0xc72003c0230001 0x2a341198685062a) (w 0x419887210e32 0x142838655000e 0x34016800302a2 0x14009806e8007)))) (q (q (q (w 0x2001c0030002 0x2a42003c005003e 0x2914401831d08f6 0x1c541198a3f0366) (w 0x141c32a8331026a 0x136c41484690c2a 0x1c6c00380030002 0x19c1804009800a)) (q (w 0xfac3ec400b95ce 0x2c1cd8281050e 0x1423486210856 0x1bd41218003000e) (w 0x1c84000800902da 0xa041e484be8017 0x2eec05586dd05ea 0x240b3816d0016))) (q (q (w 0x4002871b0e42 0x2ca004c0070006 0x2400080070d96 0xe6a005c003000a) (w 0x11d44cb83af08c2 0x188403e8a78801b 0x4340e983ec801f 0x3c11287e5141a)) (q (w 0x90c00681670e06 0x1c6c39087230dea 0x1b2c42884690bce 0x140048001000e) (w 0x1c0a006c00b0006 0x1c5404580ab01e6 0x1c6c3908723033e 0x141c33684470d9e))))) (q (q (q (w 0x2c00684690bce 0x400280070d96 0x132001c0090006 0xc00082c3000a) (w 0x2609186e6800f 0x240c004400b81fa 0x1c54119852b0e06 0x10ec38e871b0016)) (q (w 0x48c51740098e46 0x1c6c38e87230012 0x4003800508b2 0x18c40bc40078006) (w 0x207c01d84bd039e 0x1400380190d1e 0x30002 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h39 h55 h59 h61 h95 h96 h97 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u23 := (R (R (R Z3963 u15 15) u79 79) u87 87)
  have u27 := (R (R (R Z3964 u15 15) u79 79) u91 91)
  have u29 := (R (R (R Z3965 u15 15) u79 79) u93 93)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have good : Claims4 f s2259379 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u29 Z1242 29),Z2309,Z3488⟩,⟨(R (R (R Z352 u79 79) u87 87) u103 103),(R u96 (R u95 Z1635 95) 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3773⟩,⟨Z612,(R u98 Z1937 98),Z2768,Z3939⟩,⟨(R u27 (R u23 Z934 23) 27),(R u98 Z2154 98),(R Z3013 u114 114),(R u27 (R u23 Z934 23) 27)⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1325 82),Z2345,Z3579⟩,⟨(R u1 Z417 1),(R u39 Z1763 39),(R (R Z2642 u119 119) u123 123),Z3816⟩,⟨(R (R Z667 u79 79) u93 93),(R u39 Z2013 39),(R Z2804 u114 114),(R (R Z3979 u15 15) u79 79)⟩,⟨(R u82 Z1008 82),Z2211,(R (R Z3122 u123 123) u128 128),(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u27 Z1403 27),Z2371,Z3639⟩,⟨Z489,(R u98 Z1826 98),Z2680,Z3858⟩,⟨Z715,(R Z2059 u103 103),(R (R Z2910 u119 119) u128 128),Z4153⟩,⟨(R u18 Z1089 18),Z2240,(R (R Z3227 u125 125) u128 128),(R u18 Z1089 18)⟩⟩,⟨⟨Z281,(R u29 Z1506 29),Z2456,Z3722⟩,⟨Z571,(R u39 Z1868 39),(R (R Z2726 u55 55) u61 61),Z3884⟩,⟨Z816,Z2096,Z2969,Z816⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2266,Z3333,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1271,(R (R Z2326 u111 111) u125 125),Z3496⟩,⟨Z376,(R u96 Z1649 96),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3789⟩,⟨Z616,(R u98 Z1944 98),(R Z2779 u50 50),Z3955⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R u98 Z2163 98),Z3071,(R (R (R Z964 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z172,(R u82 Z1332 82),Z2357,Z3589⟩,⟨(R u65 Z437 65),Z1780,(R (R Z2646 u119 119) u123 123),Z3828⟩,⟨Z674,(R u39 Z2021 39),Z2872,Z4122⟩,⟨Z1021,(R Z2220 u123 123),Z3196,Z1021⟩⟩,⟨⟨(R u65 Z231 65),(R u96 Z1433 96),Z2377,Z3661⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),Z2690,Z3864⟩,⟨Z720,Z2064,Z2932,Z4158⟩,⟨(R u82 Z1108 82),Z2250,(R u63 Z3265 63),(R u82 Z1108 82)⟩⟩,⟨⟨Z289,(R u29 Z1510 29),Z2460,Z3735⟩,⟨Z585,Z1888,(R (R Z2747 u119 119) u125 125),Z3908⟩,⟨(R u96 Z820 96),Z2109,(R Z2990 u50 50),(R u96 Z820 96)⟩,⟨(R u23 Z1189 23),Z2270,Z3341,(R u23 Z1189 23)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1288,Z2330,Z3540⟩,⟨Z398,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2604,Z3801⟩,⟨(R u29 Z626 29),Z1955,Z2787,Z3960⟩,⟨(R u18 Z981 18),Z2179,(R Z3094 u59 59),(R u18 Z981 18)⟩⟩,⟨⟨Z185,(R (R (R u27 Z1363 27) u31 31) u59 59),Z2362,Z3595⟩,⟨(R u65 Z446 65),(R (R Z1793 u97 97) u103 103),Z2654,Z3832⟩,⟨Z687,Z2051,(R Z2884 u55 55),Z4129⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2224,(R Z3200 u61 61),(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨(R u65 Z238 65),(R u96 Z1439 96),(R u63 (R u39 Z2390 39) 63),Z3683⟩,⟨(R u27 Z528 27),(R u98 Z1840 98),(R Z2696 u114 114),Z3874⟩,⟨Z777,Z2076,(R (R Z2938 u59 59) u61 61),Z4163⟩,⟨(R u82 Z1120 82),Z2255,(R u63 Z3270 63),(R u82 Z1120 82)⟩⟩,⟨⟨Z300,(R u96 Z1540 96),Z2479,Z3745⟩,⟨Z597,Z1905,(R Z2751 u125 125),Z3917⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2119 34),Z2995,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u96 Z1222 96),Z2276,Z3408,(R u96 Z1222 96)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1316 82),Z2339,Z3572⟩,⟨Z403,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2619 u55 55) u59 59),Z3808⟩,⟨(R Z640 u15 15),(R (R u39 Z1982 39) u55 55),Z2795,(R (R Z3975 u15 15) u79 79)⟩,⟨(R u82 Z998 82),(R Z2196 u59 59),Z3117,(R u82 Z998 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1394,Z2367,Z3632⟩,⟨(R u65 Z452 65),(R u34 Z1801 34),Z2665,Z3841⟩,⟨Z703,Z2055,Z2904,Z4136⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2233,Z3223,(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z249,(R (R (R u29 Z1470 29) u31 31) u61 61),Z2435,Z3697⟩,⟨(R (R Z559 u79 79) u91 91),(R u39 Z1854 39),Z2710,Z3880⟩,⟨Z795,(R Z2089 u33 33),(R (R Z2961 u123 123) u125 125),Z795⟩,⟨(R u23 Z1135 23),Z2259,Z3321,(R u23 Z1135 23)⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),Z1546,(R (R Z2486 u111 111) u128 128),Z3762⟩,⟨Z605,(R u34 Z1917 34),Z2756,Z3930⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2145 98),Z3003,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u96 Z1228 96),(R Z2299 u61 61),Z3458,(R u96 Z1228 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1245,(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨Z353,(R u96 (R u95 Z1637 95) 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3774⟩,⟨Z613,(R u98 Z1938 98),Z2773,(R (R Z3940 u15 15) u79 79)⟩,⟨(R u27 (R u23 Z935 23) 27),(R u98 Z2157 98),(R Z3015 u114 114),(R u27 (R u23 Z935 23) 27)⟩⟩,⟨⟨Z139,(R u82 Z1328 82),Z2348,Z3582⟩,⟨(R u1 Z421 1),(R u39 Z1764 39),(R Z2643 u119 119),Z3817⟩,⟨(R (R Z668 u79 79) u93 93),(R u39 Z2016 39),(R Z2805 u114 114),(R (R Z3980 u15 15) u79 79)⟩,⟨(R u82 Z1009 82),(R (R Z2217 u111 111) u123 123),Z3177,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z225 65),(R u27 Z1404 27),Z2374,Z3641⟩,⟨Z497,(R u98 Z1827 98),Z2681,Z3859⟩,⟨Z716,(R Z2060 u103 103),(R Z2911 u128 128),Z4154⟩,⟨(R u18 Z1094 18),Z2241,(R Z3228 u125 125),(R u18 Z1094 18)⟩⟩,⟨⟨Z282,(R u29 Z1507 29),Z2457,Z3724⟩,⟨Z572,(R Z1877 u33 33),Z2732,Z3885⟩,⟨(R u96 Z817 96),Z2102,Z2972,(R u96 Z817 96)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2267,Z3335,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R Z1282 u81 81) u91 91) u93 93),(R Z2327 u125 125),Z3536⟩,⟨Z377,(R (R u96 Z1658 96) u128 128),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3791⟩,⟨Z617,(R u98 Z1948 98),Z2781,Z3956⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),Z2166,Z3085,(R (R (R Z965 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z175,(R u82 Z1334 82),Z2358,Z3591⟩,⟨(R u65 Z440 65),Z1781,Z2647,Z3829⟩,⟨Z675,Z2025,(R Z2880 u55 55),Z4124⟩,⟨Z1023,(R (R Z2221 u111 111) u123 123),Z3197,Z1023⟩⟩,⟨⟨(R u65 Z232 65),Z1436,Z2380,Z3663⟩,⟨Z512,(R u98 Z1837 98),Z2691,Z3866⟩,⟨Z721,Z2065,(R (R Z2933 u59 59) u61 61),Z4160⟩,⟨(R u82 Z1109 82),Z2252,(R u63 Z3266 63),(R u82 Z1109 82)⟩⟩,⟨⟨Z293,Z1519,Z2472,Z3738⟩,⟨Z593,Z1898,(R (R Z2748 u119 119) u125 125),Z3909⟩,⟨Z821,(R Z2112 u97 97),(R Z2991 u50 50),Z821⟩,⟨(R u23 Z1192 23),Z2271,Z3392,(R u23 Z1192 23)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1299 18),Z2331,Z3542⟩,⟨Z400,(R u98 Z1735 98),Z2610,Z3803⟩,⟨(R u29 Z628 29),(R u39 Z1959 39),Z2788,(R (R Z3970 u15 15) u79 79)⟩,⟨(R u18 Z983 18),(R Z2191 u59 59),(R Z3096 u59 59),(R u18 Z983 18)⟩⟩,⟨⟨Z186,(R (R (R u27 Z1364 27) u31 31) u59 59),Z2363,Z3596⟩,⟨(R u65 Z447 65),(R (R Z1794 u97 97) u103 103),Z2655,Z3833⟩,⟨Z694,Z2052,Z2897,Z4131⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2228,(R Z3201 u61 61),(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨(R u65 Z239 65),(R u29 Z1453 29),(R u63 Z2394 63),Z3684⟩,⟨(R u27 Z532 27),(R u98 Z1841 98),(R Z2697 u114 114),Z3875⟩,⟨Z788,Z2077,Z2946,Z4164⟩,⟨(R u82 Z1121 82),Z2256,(R u63 Z3272 63),(R u82 Z1121 82)⟩⟩,⟨⟨(R u23 Z306 23),(R u96 Z1541 96),(R (R Z2482 u111 111) u128 128),Z3756⟩,⟨Z599,(R u34 Z1910 34),(R (R Z2752 u119 119) u125 125),Z3918⟩,⟨(R u82 Z906 82),(R u34 Z2125 34),Z2997,(R u82 Z906 82)⟩,⟨(R u96 Z1223 96),Z2283,Z3410,(R u96 Z1223 96)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u82 Z1319 82),Z2341,Z3574⟩,⟨Z404,Z1746,(R (R Z2620 u55 55) u59 59),Z3809⟩,⟨Z651,(R (R u39 Z1983 39) u55 55),Z2799,(R (R Z3976 u15 15) u79 79)⟩,⟨(R u82 Z999 82),Z2198,(R (R Z3118 u123 123) u128 128),(R u82 Z999 82)⟩⟩,⟨⟨(R Z193 u66 66),(R u27 Z1397 27),Z2368,Z3633⟩,⟨Z460,(R u34 Z1802 34),(R Z2673 u50 50),Z3847⟩,⟨Z704,Z2056,(R (R Z2906 u119 119) u128 128),Z4137⟩,⟨(R (R (R Z1071 u81 81) u87 87) u93 93),Z2235,(R (R Z3224 u125 125) u128 128),(R (R (R Z1071 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z261,(R (R (R u29 Z1471 29) u31 31) u61 61),Z2446,Z3718⟩,⟨(R (R Z561 u79 79) u91 91),(R u39 Z1855 39),(R (R Z2721 u55 55) u61 61),Z3881⟩,⟨(R (R Z798 u15 15) u32 32),Z2091,(R (R Z2964 u123 123) u125 125),(R (R Z798 u15 15) u32 32)⟩,⟨(R u23 Z1141 23),Z2261,Z3325,(R u23 Z1141 23)⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),(R Z1551 u93 93),Z2488,Z3763⟩,⟨Z606,(R u34 Z1922 34),Z2757,Z3931⟩,⟨Z917,(R u98 Z2148 98),Z3004,Z917⟩,⟨(R Z1231 u87 87),(R Z2300 u61 61),Z3469,(R Z1231 u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 (R u27 Z1247 27) 29),(R Z2324 u111 111),Z3491⟩,⟨Z362,(R u96 (R u95 Z1638 95) 96),Z2525,Z3784⟩,⟨Z614,(R u98 Z1942 98),(R Z2776 u50 50),Z3951⟩,⟨(R u27 Z937 27),(R u98 Z2160 98),(R Z3016 u114 114),(R u27 Z937 27)⟩⟩,⟨⟨Z141,(R u82 Z1329 82),Z2354,Z3585⟩,⟨Z429,(R u39 Z1765 39),(R Z2644 u123 123),Z3823⟩,⟨(R (R Z670 u79 79) u93 93),(R u39 Z2019 39),Z2859,Z4114⟩,⟨(R u82 Z1011 82),(R Z2218 u111 111),Z3194,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1420 u32 32),Z2375,Z3642⟩,⟨Z498,(R u98 Z1828 98),Z2682,Z3860⟩,⟨Z718,(R Z2061 u103 103),Z2912,Z4156⟩,⟨(R u82 Z1103 82),Z2242,(R u63 Z3235 63),(R u82 Z1103 82)⟩⟩,⟨⟨Z287,(R u29 Z1508 29),Z2458,Z3726⟩,⟨Z575,Z1886,Z2733,Z3886⟩,⟨Z818,Z2103,Z2977,Z818⟩,⟨Z1182,Z2268,Z3337,Z1182⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z1283 u81 81) u91 91) u93 93),(R (R Z2328 u111 111) u125 125),Z3538⟩,⟨Z378,(R u34 Z1719 34),Z2594,Z3792⟩,⟨Z618,(R u98 Z1949 98),Z2782,Z3957⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2172,(R Z3092 u59 59),(R (R (R Z969 u81 81) u87 87) u91 91)⟩⟩,⟨⟨Z176,Z1337,Z2359,Z3593⟩,⟨(R u65 Z441 65),Z1782,Z2652,Z3830⟩,⟨Z681,Z2028,(R Z2881 u55 55),Z4127⟩,⟨(R u29 (R u23 Z1025 23) 29),(R (R Z2222 u111 111) u123 123),(R Z3198 u61 61),(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨(R u65 Z233 65),(R u96 Z1437 96),(R u63 Z2385 63),Z3670⟩,⟨(R u27 Z515 27),(R u98 Z1838 98),Z2692,Z3868⟩,⟨Z722,Z2067,(R (R Z2934 u59 59) u61 61),Z4161⟩,⟨(R u82 Z1114 82),Z2253,(R u63 Z3267 63),(R u82 Z1114 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u96 Z1538 96),Z2474,Z3739⟩,⟨Z594,(R (R Z1900 u97 97) u103 103),(R Z2749 u119 119),Z3913⟩,⟨(R u96 Z822 96),(R Z2114 u97 97),Z2992,(R u96 Z822 96)⟩,⟨Z1198,Z2273,Z3397,Z1198⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1303 18),Z2332,Z3543⟩,⟨Z401,(R u98 Z1736 98),(R (R Z2615 u55 55) u59 59),Z3805⟩,⟨(R u29 Z637 29),(R u39 Z1969 39),Z2793,(R (R Z3971 u15 15) u79 79)⟩,⟨(R u18 Z985 18),(R Z2193 u59 59),Z3111,(R u18 Z985 18)⟩⟩,⟨⟨Z187,(R (R (R u27 Z1366 27) u31 31) u59 59),Z2364,Z3613⟩,⟨(R u65 Z449 65),(R (R Z1795 u97 97) u103 103),Z2656,Z3835⟩,⟨Z695,Z2053,Z2898,Z4132⟩,⟨(R u29 Z1043 29),Z2229,Z3220,(R u29 Z1043 29)⟩⟩,⟨⟨Z244,(R u29 Z1455 29),(R u63 (R u39 Z2396 39) 63),Z3686⟩,⟨Z542,Z1850,(R Z2699 u114 114),Z3876⟩,⟨Z790,Z2080,(R (R Z2959 u123 123) u125 125),Z790⟩,⟨Z1126,Z2257,Z3317,Z1126⟩⟩,⟨⟨(R u39 Z307 39),(R u96 Z1542 96),(R (R Z2484 u111 111) u128 128),Z3758⟩,⟨Z600,(R u34 Z1911 34),Z2753,(R (R Z3919 u15 15) u79 79)⟩,⟨(R u82 Z907 82),(R u34 Z2128 34),Z2998,(R u82 Z907 82)⟩,⟨(R u96 Z1225 96),Z2285,Z3445,(R u96 Z1225 96)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u82 Z1322 82),Z2343,Z3575⟩,⟨Z405,(R u39 Z1751 39),Z2623,Z3810⟩,⟨Z653,(R (R u39 Z1984 39) u55 55),(R Z2801 u114 114),(R (R Z3977 u15 15) u79 79)⟩,⟨(R u82 Z1000 82),Z2200,(R (R Z3119 u123 123) u128 128),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z205 1),(R u27 Z1398 27),Z2369,Z3635⟩,⟨Z471,(R u34 Z1810 34),Z2678,Z3849⟩,⟨Z707,Z2057,(R (R Z2907 u119 119) u128 128),Z4139⟩,⟨(R (R (R Z1075 u81 81) u87 87) u93 93),Z2236,(R (R Z3225 u125 125) u128 128),(R (R (R Z1075 u81 81) u87 87) u93 93)⟩⟩,⟨⟨Z275,(R (R (R u29 Z1473 29) u31 31) u61 61),Z2448,Z3719⟩,⟨(R (R Z563 u79 79) u91 91),(R u39 Z1866 39),(R (R Z2722 u55 55) u61 61),Z3882⟩,⟨Z814,Z2093,Z2965,Z814⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2262,Z3327,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u96 (R u95 Z1633 95) 96),Z2499,Z3764⟩,⟨Z607,(R u98 Z1932 98),Z2762,Z3936⟩,⟨(R u27 (R u23 Z922 23) 27),(R u98 Z2151 98),Z3010,(R u27 (R u23 Z922 23) 27)⟩,⟨Z1235,(R Z2302 u61 61),Z3471,Z1235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u29 (R u27 Z1248 27) 29),(R (R Z2325 u111 111) u125 125),Z3495⟩,⟨Z373,(R u96 (R u95 Z1640 95) 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3787⟩,⟨Z615,(R u98 Z1943 98),(R Z2778 u50 50),Z3952⟩,⟨Z953,(R u98 Z2161 98),(R Z3017 u114 114),Z953⟩⟩,⟨⟨Z146,(R u82 Z1331 82),Z2356,Z3586⟩,⟨(R u65 Z434 65),(R Z1770 u33 33),(R (R Z2645 u119 119) u123 123),Z3826⟩,⟨Z671,(R u39 Z2020 39),Z2870,Z4115⟩,⟨(R u82 Z1012 82),(R (R Z2219 u111 111) u123 123),Z3195,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z227 65),(R u96 Z1432 96),Z2376,Z3644⟩,⟨(R Z509 u66 66),(R u98 Z1829 98),Z2683,Z3861⟩,⟨Z719,(R Z2062 u103 103),Z2922,Z4157⟩,⟨(R u82 Z1107 82),Z2247,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u82 Z1107 82)⟩⟩,⟨⟨Z288,(R u29 Z1509 29),Z2459,Z3733⟩,⟨Z584,Z1887,Z2736,(R (R Z3897 u15 15) u79 79)⟩,⟨(R u96 Z819 96),Z2106,Z2978,(R u96 Z819 96)⟩,⟨(R u23 Z1186 23),Z2269,Z3339,(R u23 Z1186 23)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z1287 u81 81) u91 91) u93 93),Z2329,Z3539⟩,⟨Z391,(R u34 Z1723 34),Z2598,Z3799⟩,⟨(R u29 Z624 29),(R u98 Z1950 98),Z2783,Z3959⟩,⟨Z970,Z2174,(R Z3093 u59 59),Z970⟩⟩,⟨⟨Z184,(R u27 Z1344 27),Z2361,Z3594⟩,⟨(R u65 Z443 65),Z1792,Z2653,Z3831⟩,⟨Z683,Z2031,(R Z2883 u55 55),Z4128⟩,⟨(R u29 Z1032 29),Z2223,(R Z3199 u61 61),(R u29 Z1032 29)⟩⟩,⟨⟨(R u65 Z237 65),(R u96 Z1438 96),(R u63 Z2388 63),Z3680⟩,⟨(R u27 Z522 27),(R u98 Z1839 98),Z2693,Z3873⟩,⟨Z723,Z2074,(R (R Z2935 u59 59) u61 61),Z4162⟩,⟨(R u82 Z1115 82),Z2254,(R u63 Z3269 63),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u96 Z1539 96),Z2476,Z3741⟩,⟨Z595,(R (R Z1901 u97 97) u103 103),(R (R Z2750 u119 119) u125 125),Z3916⟩,⟨(R u96 Z823 96),(R Z2115 u97 97),Z2994,(R u96 Z823 96)⟩,⟨Z1201,Z2275,Z3399,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1311,Z2333,Z3564⟩,⟨Z402,(R u98 Z1739 98),(R (R Z2616 u55 55) u59 59),Z3806⟩,⟨(R u29 Z638 29),(R (R u39 Z1979 39) u55 55),Z2794,(R (R Z3972 u15 15) u79 79)⟩,⟨(R u82 Z997 82),(R Z2195 u59 59),Z3112,(R u82 Z997 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2365,Z3620⟩,⟨(R u65 Z450 65),Z1799,Z2664,Z3837⟩,⟨Z700,Z2054,Z2901,Z4135⟩,⟨Z1059,Z2230,Z3221,Z1059⟩⟩,⟨⟨Z247,(R (R (R u29 Z1469 29) u31 31) u61 61),(R u63 (R u39 Z2399 39) 63),Z3688⟩,⟨Z547,Z1852,Z2700,Z3879⟩,⟨Z792,Z2083,(R (R Z2960 u123 123) u125 125),Z792⟩,⟨(R u23 Z1130 23),Z2258,Z3318,(R u23 Z1130 23)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),Z1545,(R (R Z2485 u111 111) u128 128),Z3761⟩,⟨Z601,(R u34 Z1916 34),Z2755,Z3929⟩,⟨(R u82 Z910 82),(R u34 Z2131 34),Z3001,(R u82 Z910 82)⟩,⟨(R u96 Z1226 96),(R Z2297 u61 61),Z3456,(R u96 Z1226 96)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u82 Z1323 82),Z2344,Z3577⟩,⟨Z406,(R u39 Z1752 39),(R (R Z2641 u119 119) u123 123),Z3813⟩,⟨(R (R Z665 u79 79) u93 93),Z2011,(R Z2802 u114 114),(R (R Z3978 u15 15) u79 79)⟩,⟨(R u82 Z1007 82),Z2205,(R (R Z3120 u123 123) u128 128),(R u82 Z1007 82)⟩⟩,⟨⟨(R u1 Z207 1),(R u27 Z1402 27),Z2370,Z3637⟩,⟨Z486,(R u34 Z1813 34),Z2679,Z3854⟩,⟨Z714,(R Z2058 u103 103),(R (R Z2909 u119 119) u128 128),Z4140⟩,⟨(R u18 Z1087 18),Z2239,(R (R Z3226 u125 125) u128 128),(R u18 Z1087 18)⟩⟩,⟨⟨Z276,Z1500,Z2453,Z3721⟩,⟨(R (R Z564 u79 79) u91 91),(R u39 Z1867 39),(R (R Z2724 u55 55) u61 61),Z3883⟩,⟨(R u96 Z815 96),Z2094,Z2966,(R u96 Z815 96)⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2265,Z3328,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R u96 (R u95 Z1634 95) 96),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3765⟩,⟨Z611,(R u98 Z1936 98),Z2767,Z3938⟩,⟨(R u27 Z926 27),(R u98 Z2152 98),(R Z3012 u114 114),(R u27 Z926 27)⟩,⟨(R u29 (R u27 Z1236 27) 29),Z2307,Z3473,(R u29 (R u27 Z1236 27) 29)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
