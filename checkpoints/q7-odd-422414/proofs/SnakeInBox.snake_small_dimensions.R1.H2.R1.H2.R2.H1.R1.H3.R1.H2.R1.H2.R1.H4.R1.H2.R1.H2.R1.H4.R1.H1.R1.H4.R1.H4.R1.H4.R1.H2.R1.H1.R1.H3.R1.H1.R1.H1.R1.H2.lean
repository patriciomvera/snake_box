import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s2567521 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1982578) (lf 155655) (lf 155655)) (lf 102816082665643) (lf 63227757748243) (lf 1693419987324829752)) (node (lf 3288604689) (lf 133053390684339) (lf 123709622509721) (lf 3326245)) (node (lf 32437673615371) (lf 846779546229620890) (lf 6376087631) (lf 3490145)) (node (lf 123705863954585) (lf 13490512009) (lf 129758144512170) (lf 100065759117336))) (node (node (node (lf 84122371432583) (lf 136353804124246) (lf 84122371432583) (lf 84122371432583)) (lf 7315365933) (lf 6241853525) (lf 16980549869)) (node (lf 47830836387863) (lf 9002857885867424759956) (lf 12765570287405265141786) (lf 3359031)) (node (lf 837756402579759242) (lf 139100906021021) (lf 194620672491619) (lf 3457387)) (node (lf 56628003282983) (lf 129207314784459) (lf 130307900154029) (lf 123155772080156))) (node (node (node (lf 11476885643) (lf 136354877866086) (lf 11476885643) (lf 11476885643)) (lf 96768768688294) (lf 47834326425623) (lf 3187075)) (node (lf 100615985488007) (lf 828762948696850582) (lf 68725718605853) (lf 3162439)) (node (lf 6936696433977169445004) (lf 1745101) (lf 127558852821158) (lf 3252619)) (node (lf 127005875298439) (lf 7315628109) (lf 1666395641519816786) (lf 133051511095326))) (node (node (lf 13892837521) (lf 1080961228892078224) (lf 66526426882133) (lf 3359007)) (node (lf 119309428072601) (lf 136901614182553) (lf 123709890928797) (lf 3424599)) (node (lf 18144022470681) (lf 127008023109831) (lf 132506789404841) (lf 3539327)) (node (lf 12416589993) (lf 6510206993) (lf 68727329415221) (lf 1523770)))) (node (node (node (node (lf 1105927) (lf 119860592590926) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 12470512453668838203410) (lf 16712016089)) (node (lf 5570224147) (lf 4094107701) (lf 123709622493337) (lf 3162411)) (node (lf 50031738707979) (lf 846779546229620890) (lf 6375989279) (lf 3260771)) (node (lf 123705863938193) (lf 1044953874296258696) (lf 1941613) (lf 117657945423896))) (node (node (node (lf 110512261243017) (lf 131956025983066) (lf 110512261243017) (lf 110512261243017)) (lf 15906218155) (lf 14832804051) (lf 139104664395965)) (node (lf 47830836371475) (lf 31339772698647) (lf 120960977617098) (lf 3522871)) (node (lf 981886983952621706) (lf 1135011022027194524) (lf 15705358563) (lf 3375473)) (node (lf 56628003266567) (lf 120410416439435) (lf 1135039063399170220) (lf 133051376877596))) (node (node (node (lf 112711552835723) (lf 138554169589866) (lf 112711552835723) (lf 112711552835723)) (lf 26941189333009) (lf 12617996332616565440534) (lf 3285391)) (node (lf 819742003801809030) (lf 66524279136309) (lf 68725987057693) (lf 3342667)) (node (lf 8117414155484147122316) (lf 56630687899719) (lf 1908841) (lf 3449251)) (node (lf 1035927981531652230) (lf 14832738445) (lf 134706483716307) (lf 1425454))) (node (node (lf 13892968587) (lf 63225878454323) (lf 66526426882121) (lf 3490079)) (node (lf 7969822190145161576584) (lf 33539064487979) (lf 139103053652125) (lf 3359067)) (node (lf 53328528793625) (lf 963883583378350214) (lf 136904835670185) (lf 100065222246416)) (node (lf 15637749897) (lf 7583932433) (lf 13724936101522781667380) (lf 128655343566906)))) (node (node (node (node (lf 1122439) (lf 131955220676686) (lf 1122439) (lf 1122439)) (lf 129205167022219) (lf 133605361377491) (lf 1121530463204868280)) (node (lf 99516339658901) (lf 12685058227) (lf 1794139) (lf 3440943)) (node (lf 120407194837147) (lf 68723570860077) (lf 12986944728738600517664) (lf 3424615)) (node (lf 1008894837687255184) (lf 58829979623499) (lf 68727060930637) (lf 128653061865496))) (node (node (node (lf 2885902347) (lf 128657893703776) (lf 2885902347) (lf 2885902347)) (lf 8707709976289488486540) (lf 16443449557) (lf 2072825)) (node (lf 47832447049751) (lf 11437260579666835849238) (lf 120410617757850) (lf 3522875)) (node (lf 51131384569883) (lf 4228309039) (lf 57731273482279) (lf 3391859)) (node (lf 96218610196615) (lf 1053955576194228362) (lf 132507057856689) (lf 1294366))) (node (node (node (lf 918828891648401546) (lf 138555109113976) (lf 918828891648401546) (lf 918828891648401546)) (lf 97318524526737) (lf 118211661586583) (lf 3416479)) (node (lf 31338296188951) (lf 66524279021593) (lf 123709890977997) (lf 3457359)) (node (lf 34636696870935) (lf 56630687883271) (lf 66527500755017) (lf 3391869)) (node (lf 7046766631) (lf 1504253957890457670) (lf 134156727894226) (lf 117659958689846))) (node (node (lf 13892968607) (lf 11289920813158069854226) (lf 66526963769417) (lf 3244321)) (node (lf 17044376608779) (lf 11584834534455804051498) (lf 9298167940976811278492) (lf 3490139)) (node (lf 53328528777233) (lf 598087) (lf 59930564976683) (lf 119856431841296)) (node (lf 58827026571307) (lf 7584096273) (lf 1135043461982617780) (lf 138550948364346)))) (node (node (node (node (lf 1630343) (lf 119861129461846) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 1744981) (lf 1711436585663037532)) (node (lf 1237015) (lf 12416622741) (lf 50033349713947) (lf 3244337)) (node (lf 102815008776331) (lf 103916399665309) (lf 15101272225) (lf 3309929)) (node (lf 1482925) (lf 58829979607051) (lf 132507057873101) (lf 86871887822876))) (node (node (node (lf 10403029131) (lf 138553498501216) (lf 10403029131) (lf 10403029131)) (lf 1360121175547961382) (lf 16443416725) (lf 2040033)) (node (lf 118208171548823) (lf 100617327796375) (lf 68725987057755) (lf 3195205)) (node (lf 121506572230797) (lf 696397) (lf 1612345298024710182) (lf 3539315)) (node (lf 127004935774343) (lf 630859) (lf 1990771) (lf 123155906297886))) (node (node (lf 10671497351) (lf 132503030849681) (lf 118761685827734) (lf 3547567)) (node (lf 119307280507029) (lf 136901614297269) (lf 121510733455517) (lf 3162451)) (node (lf 10551960982613777399830) (lf 118211393167559) (lf 13282160193960348811304) (lf 3408255)) (node (lf 11879653543) (lf 7583948877) (lf 2007157) (lf 128655075131446))) (node (node (lf 927837191354318986) (lf 133603213615283) (lf 136903762043093) (lf 3195173)) (node (lf 32437539397643) (lf 103916399648939) (lf 6510338135) (lf 3318163)) (node (lf 88521357631641) (lf 860233) (lf 1630361895557480490) (lf 136349106503696)) (node (lf 58827026554891) (lf 63227757764691) (lf 66527500640313) (lf 1835104))))) (node (node (node (node (node (lf 141838208024582) (lf 2031736) (lf 141838208024582) (lf 141838208024582)) (lf 96218878664843) (lf 63228026183699) (lf 16712114393)) (node (lf 792721505079361672) (lf 3825639475) (lf 136903762043081) (lf 3211559)) (node (lf 50029859659787) (lf 103366643826858) (lf 6376087583) (lf 3514795)) (node (lf 123705863954577) (lf 15638143177) (lf 1062978719843958954) (lf 102264782405656))) (node (node (node (lf 92919001325703) (lf 138552827412566) (lf 92919001325703) (lf 92919001325703)) (lf 11879686315) (lf 7852466261) (lf 16980484317)) (node (lf 47830433718279) (lf 1499191) (lf 121510733439179) (lf 3408183)) (node (lf 981871590655615114) (lf 139100905971869) (lf 194621209362531) (lf 3244397)) (node (lf 56628540153895) (lf 120410282221707) (lf 132507057627309) (lf 126454307012636))) (node (node (node (lf 13624369291) (lf 138553901154406) (lf 13624369291) (lf 13624369291)) (lf 1450033) (lf 12617996333166656897094) (lf 3195139)) (node (lf 118208171532423) (lf 101167352037526) (lf 68725987057749) (lf 3211591)) (node (lf 8117288054694580748428) (lf 14228750536) (lf 1044962122311188646) (lf 3375481)) (node (lf 819750800968704134) (lf 14832738507) (lf 1666395641519816754) (lf 136350046027806))) (node (node (lf 13892968593) (lf 1466419) (lf 53332287348809) (lf 3408159)) (node (lf 6789122479188201341064) (lf 1116994424628740264) (lf 123709890863261) (lf 3473751)) (node (lf 18144022470673) (lf 118211393151111) (lf 136904835915977) (lf 83572547584016)) (node (lf 11879653513) (lf 7583948817) (lf 68727597867093) (lf 113262180548666)))) (node (node (node (node (lf 2617434119) (lf 123159127523406) (lf 2617434119) (lf 2617434119)) (lf 102816082649227) (lf 120410953392339) (lf 16712016057)) (node (lf 3422773267) (lf 7852204085) (lf 123709622395033) (lf 3309867)) (node (lf 85232590957988797898440714) (lf 102816283967642) (lf 1843297) (lf 3309923)) (node (lf 123705863905425) (lf 1663051) (lf 68727060930667) (lf 119856968712216))) (node (node (node (lf 900812294115631238) (lf 136354072559706) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685025453) (lf 16443416787) (lf 139104127525053)) (node (lf 47832446984211) (lf 30239992635415) (lf 990912328639266970) (lf 3211577)) (node (lf 1286173) (lf 4228341815) (lf 16242229475) (lf 3457393)) (node (lf 10847144907794660253702) (lf 129206509461643) (lf 1974385) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 136355548954736) (lf 95118293082253) (lf 95118293082253)) (lf 62125695688745) (lf 119311441748167) (lf 3293443)) (node (lf 963857191877664902) (lf 66524279136297) (lf 105180088500219139439820828) (lf 3359055)) (node (lf 8117414157133615890572) (lf 56630687948871) (lf 66528037642343) (lf 3187075)) (node (lf 1384489) (lf 1062970472097464460) (lf 134706483716275) (lf 102266795671606))) (node (node (lf 11745353863) (lf 32439284424723) (lf 66526426882073) (lf 3522847)) (node (lf 7969822190145161560200) (lf 33539064487963) (lf 9298167940976811344076) (lf 3391835)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 1117020816129196200) (lf 102264245534736)) (node (lf 8560118009301034123400) (lf 7584096329) (lf 136905641320629) (lf 131953878499386)))) (node (node (node (node (lf 11208302727) (lf 133054732320846) (lf 11208302727) (lf 11208302727)) (lf 837765199746654346) (lf 119861130461395) (lf 2072701)) (node (lf 117108525703317) (lf 12148170901) (lf 51133398278219) (lf 3457327)) (node (lf 102814874558603) (lf 68723570860061) (lf 15101305049) (lf 3457383)) (node (lf 160532187676712) (lf 58829979639883) (lf 68727060930605) (lf 131951596797976))) (node (node (node (lf 5033385995) (lf 131956428636256) (lf 5033385995) (lf 5033385995)) (lf 1433647) (lf 14564368533) (lf 2072817)) (node (lf 47832446984199) (lf 11437260579116744491030) (lf 1810525) (lf 3350935)) (node (lf 121506840682651) (lf 4228309023) (lf 1612345848116297798) (lf 3424627)) (node (lf 127005338443943) (lf 1053962173263995018) (lf 16175177905) (lf 113260301500446))) (node (node (lf 10671497355) (lf 132503030849709) (lf 118761685926086) (lf 3449251)) (node (lf 48932092846103) (lf 11511025036863824265240) (lf 139103322218715) (lf 3490127)) (node (lf 86441664369572614550798358) (lf 12027664488512367419398) (lf 66527500754985) (lf 3416479)) (node (lf 3825606697) (lf 13893198023) (lf 134156727894194) (lf 119858981978166))) (node (node (lf 783713206245867654) (lf 11289920815357093109778) (lf 66526963769369) (lf 3277089)) (node (lf 32437673631771) (lf 11584834534455804051482) (lf 9298154428528259072156) (lf 3539291)) (node (lf 53328528744465) (lf 5973286983) (lf 1630362445917470794) (lf 123154966773776)) (node (lf 58827831877675) (lf 12396644405983100600336) (lf 2039929) (lf 1687630)))) (node (node (node (node (lf 11208417415) (lf 123159664394326) (lf 11208417415) (lf 11208417415)) (lf 4094009387) (lf 5973385299) (lf 1711436585663037500)) (node (lf 17044108140563) (lf 16443187381) (lf 12765570287955625001034) (lf 3162419)) (node (lf 120407194820747) (lf 139100906021045) (lf 123709823844512) (lf 3342697)) (node (lf 12081004712) (lf 12175328519691929477130) (lf 132507057873069) (lf 1277980))) (node (node (node (lf 1269899) (lf 128658296356966) (lf 1269899) (lf 1269899)) (lf 1360121175480811558) (lf 1761367) (lf 1974497)) (node (lf 100615582834823) (lf 828762948696850582) (lf 53332555816989) (lf 3227973)) (node (lf 121508719730843) (lf 178126521466952) (lf 128108608643271) (lf 3277173)) (node (lf 100617059360903) (lf 6241755211) (lf 64329148555315) (lf 126454441230366))) (node (node (lf 11745239175) (lf 132503030833297) (lf 118211594469526) (lf 3383707)) (node (lf 119307817394327) (lf 101717107875993) (lf 139103053766861) (lf 3342675)) (node (lf 10805829787) (lf 127007486189767) (lf 13282196226605859799080) (lf 3441023)) (node (lf 12416524455) (lf 6510207049) (lf 68727597867123) (lf 131953610063926))) (node (node (lf 927837191354318982) (lf 133603213631667) (lf 119311441764505) (lf 3227941)) (node (lf 50031738724379) (lf 103916399648923) (lf 6510338127) (lf 3375457)) (node (lf 88521357631633) (lf 7047159881) (lf 130307900137643) (lf 138548129792016)) (node (lf 58827831861259) (lf 63228026200147) (lf 1693419988130267224) (lf 1884262))))) (node (node (node (node (node (lf 1138823) (lf 2064508) (lf 1138823) (lf 1138823)) (lf 129204361732267) (lf 12470404365078758055954) (lf 16712114361)) (node (lf 1812127763) (lf 4094074931) (lf 119311441666201) (lf 3309863)) (node (lf 50031738740763) (lf 103366643826842) (lf 6376054863) (lf 3539297)) (node (lf 88521223381137) (lf 14564270217) (lf 129758144315562) (lf 1245208))) (node (node (node (lf 92919001391241) (lf 123159932829786) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 7852499029) (lf 16980484285)) (node (lf 47832447000599) (lf 31339772796967) (lf 121510733373595) (lf 3424567)) (node (lf 981886983952629915) (lf 139100905906333) (lf 194621209395299) (lf 3309933)) (node (lf 30239724199943) (lf 129206375243915) (lf 1135039063399415980) (lf 128653330300956))) (node (node (node (lf 13624500363) (lf 131957099724906) (lf 13624500363) (lf 13624500363)) (lf 26941189365777) (lf 12617996333166656897046) (lf 3227907)) (node (lf 118209782210711) (lf 100617260679318) (lf 53332555767837) (lf 3342663)) (node (lf 8117414157133615939732) (lf 1630279) (lf 127558852591782) (lf 3408249)) (node (lf 1035923583082487942) (lf 15906480331) (lf 1666395641519685682) (lf 138549069316126))) (node (node (lf 11745353867) (lf 32439284441139) (lf 66526963769431) (lf 3440927)) (node (lf 7969714099905612644488) (lf 1116994424494424216) (lf 139103322218653) (lf 3490135)) (node (lf 53328528793629) (lf 127007486173319) (lf 136904835915945) (lf 85771570872336)) (node (lf 15637815465) (lf 7584096333) (lf 68727597867061) (lf 123157785346106)))) (node (node (node (node (lf 4764917767) (lf 126457662455886) (lf 4764917767) (lf 4764917767)) (lf 129205167055019) (lf 133605092925651) (lf 16711884985)) (node (lf 5570256915) (lf 7852236853) (lf 9150593986187843240136) (lf 3359023)) (node (lf 87421711769739) (lf 1548349) (lf 6510321697) (lf 3342691)) (node (lf 1008894837821505680) (lf 50033081294923) (lf 68726792478797) (lf 123155503644696))) (node (node (node (lf 900812294652502150) (lf 138553095848026) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906250925) (lf 14295916693) (lf 778303)) (node (lf 30238650327047) (lf 11437260579666835947558) (lf 120960977617050) (lf 3359035)) (node (lf 33537319477275) (lf 4228341807) (lf 16242262243) (lf 3482023)) (node (lf 10847144912192706764806) (lf 129207314768011) (lf 1657386792527921200) (lf 138548935098396))) (node (node (node (lf 112710479126669) (lf 138554572243056) (lf 112710479126669) (lf 112710479126669)) (lf 62125695688721) (lf 119311441748119) (lf 3326211)) (node (lf 963870386419851398) (lf 66524279136281) (lf 105181121517887267174711324) (lf 3408207)) (node (lf 1302559) (lf 47834057990151) (lf 62129454243913) (lf 3219847)) (node (lf 3288670247) (lf 1695823) (lf 134706483585203) (lf 1490998))) (node (node (lf 13892837511) (lf 63225878470707) (lf 66526963769429) (lf 3178785)) (node (lf 1269787) (lf 33539064422427) (lf 8265136760400524181660) (lf 3440987)) (node (lf 18143888220177) (lf 1035945575462789254) (lf 1117024664621220008) (lf 1179664)) (node (lf 1400875) (lf 6510157841) (lf 139104664576181) (lf 133053390143546)))) (node (node (node (node (lf 1237127) (lf 136353267253326) (lf 1237127) (lf 1237127)) (lf 1053937981860438154) (lf 133055269994707) (lf 68727329366077)) (node (lf 116560313385109) (lf 16443154611) (lf 51133398278171) (lf 3506479)) (node (lf 120407060603019) (lf 68723570810909) (lf 123709890961569) (lf 3539303)) (node (lf 1417385) (lf 50033081278475) (lf 13429734148749316948012) (lf 136349643374616))) (node (node (node (lf 5033517067) (lf 133055940280416) (lf 5033517067) (lf 5033517067)) (lf 11142112670088899674150) (lf 16443482325) (lf 2072801)) (node (lf 84023517546404981246148614) (lf 101717107957927) (lf 53332555817045) (lf 3547567)) (node (lf 103914386186389) (lf 4228243487) (lf 1612345848116297766) (lf 3473779)) (node (lf 100616656707719) (lf 1053962173398212746) (lf 16175145137) (lf 117658348077086))) (node (node (lf 11745239179) (lf 97318524493969) (lf 118761685926038) (lf 3482023)) (node (lf 48932092911641) (lf 11511308765289616048152) (lf 123709890977949) (lf 3539279)) (node (lf 10551960982613844549658) (lf 12027736546106405347334) (lf 66528037642313) (lf 3359103)) (node (lf 7046832169) (lf 13893189830) (lf 134156727763122) (lf 123157516910646))) (node (node (lf 927828394321723526) (lf 102816619602099) (lf 66526426767385) (lf 3293473)) (node (lf 50029859676187) (lf 11584834534455803985946) (lf 9298167940976408625308) (lf 3244381)) (node (lf 10625473221738958618640) (lf 7047028807) (lf 1630362445917470762) (lf 128652524994576)) (node (lf 32438747488267) (lf 1728595) (lf 66528306077785) (lf 1753174)))) (node (node (node (node (lf 13355901063) (lf 126458199326806) (lf 13355901063) (lf 13355901063)) (lf 7315234859) (lf 6241820755) (lf 1711436585662906428)) (node (lf 17044108140551) (lf 12685058197) (lf 12765570287955625000986) (lf 3277107)) (node (lf 120409073901723) (lf 103916399599773) (lf 1859683) (lf 3359083)) (node (lf 1368103) (lf 120410416455883) (lf 139104127639757) (lf 113260167282716))) (node (node (node (lf 1400971) (lf 131956831289446) (lf 1400971) (lf 1400971)) (lf 11879702695) (lf 48934106587159) (lf 138555110064352)) (node (lf 118207768879239) (lf 101167352135846) (lf 68725718605909) (lf 3293509)) (node (lf 121508719763613) (lf 1679561) (lf 127008828350631) (lf 3309941)) (node (lf 127005875364007) (lf 761933) (lf 64329148424243) (lf 128653464518686))) (node (node (lf 13892722823) (lf 132503030800529) (lf 1777753) (lf 3326231)) (node (lf 119307280507017) (lf 136901614297257) (lf 121510733389981) (lf 3359063)) (node (lf 87971601793174) (lf 127008023060679) (lf 136905372803303) (lf 3473791)) (node (lf 11342766217) (lf 7583948873) (lf 66528306159701) (lf 136351656640566))) (node (node (lf 927837191354269830) (lf 102266796671155) (lf 123709622509769) (lf 3260709)) (node (lf 32437673615379) (lf 103916399583387) (lf 6510338079) (lf 3408225)) (node (lf 123705863954589) (lf 14564270279) (lf 129207851638955) (lf 85772107743256)) (node (lf 10994520702001000833034) (lf 63228026216531) (lf 1693419988130267192) (lf 1917034))))) (node (node (node (node (node (lf 1130630) (lf 117661569302606) (lf 1130630) (lf 1130630)) (lf 102815948431499) (lf 12470512451469814947858) (lf 136905641107641)) (node (lf 3422740499) (lf 7852171315) (lf 136903762043033) (lf 3326247)) (node (lf 50031738707987) (lf 103366643761306) (lf 6376054815) (lf 3162467)) (node (lf 123705863938201) (lf 15638012041) (lf 129207784521898) (lf 113259898847256))) (node (node (node (lf 110511187435657) (lf 126458467762266) (lf 110511187435657) (lf 110511187435657)) (lf 11611234445) (lf 14564368595) (lf 16980353213)) (node (lf 30238650327059) (lf 31339772796951) (lf 120410684874907) (lf 3473719)) (node (lf 981886983818403978) (lf 1135011022429913260) (lf 133606435250403) (lf 3285391)) (node (lf 56628540203047) (lf 129207314800843) (lf 1135037413930401964) (lf 131951865233436))) (node (node (node (lf 86321394720907) (lf 136355146301546) (lf 86321394720907) (lf 86321394720907)) (lf 62125695688749) (lf 12617996333166656798742) (lf 3260675)) (node (lf 118209782145159) (lf 1515577) (lf 68725987057741) (lf 3244363)) (node (lf 8117414157133615939724) (lf 47834058006599) (lf 127008761233574) (lf 3424633)) (node (lf 1035927981128999046) (lf 15906611405) (lf 1666395090623021106) (lf 100067235512366))) (node (node (lf 13892837515) (lf 63225610018867) (lf 53332287348761) (lf 3473695)) (node (lf 7969822190145161576596) (lf 1531963) (lf 139103053717661) (lf 3539287)) (node (lf 18144022437905) (lf 127008023044231) (lf 132506789159081) (lf 86871082516496)) (node (lf 15637881001) (lf 6510190609) (lf 13724918087124272185396) (lf 126456320278586)))) (node (node (node (node (lf 4765048839) (lf 128656685744206) (lf 4765048839) (lf 4765048839)) (lf 129204361715851) (lf 133605361361107) (lf 136904835801273)) (node (lf 5570453523) (lf 12416622771) (lf 9150593986187708924056) (lf 3408175)) (node (lf 102815008792731) (lf 68723570860085) (lf 6510288929) (lf 3359079)) (node (lf 1008894837821472912) (lf 58829174317131) (lf 68726792478765) (lf 126454038577176))) (node (node (node (lf 1138699) (lf 126458870415456) (lf 1138699) (lf 1138699)) (lf 15906349229) (lf 14832836821) (lf 25636356158)) (node (lf 47830836371463) (lf 11437260579666835947542) (lf 120960977551514) (lf 3391803)) (node (lf 51129505521691) (lf 4228341791) (lf 1892455) (lf 3359091)) (node (lf 100617059377319) (lf 981897982156300426) (lf 16175177961) (lf 100066161770526))) (node (node (node (lf 774704907479523466) (lf 138554706460786) (lf 774704907479523466) (lf 774704907479523466)) (lf 11216124826914660876304) (lf 119311441649815) (lf 3350935)) (node (lf 1253401) (lf 66524279119897) (lf 123709890978005) (lf 3440975)) (node (lf 18144022454295) (lf 56630151012359) (lf 62129454243881) (lf 3375485)) (node (lf 3825541159) (lf 5302214727) (lf 133605898215603) (lf 113261912113206))) (node (node (lf 13892968583) (lf 11289668611578937106450) (lf 66526426865689) (lf 3211553)) (node (lf 17044376608787) (lf 32439015923739) (lf 9298167940976811344028) (lf 3473755)) (node (lf 53328528777241) (lf 1646665) (lf 1925227) (lf 113259361976336)) (node (lf 32438747504683) (lf 7583899665) (lf 1135041812513849524) (lf 136351925076026)))) (node (node (node (node (lf 1368199) (lf 138552290541646) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 133055538430163) (lf 68727329235005)) (node (lf 116560313417877) (lf 12685090997) (lf 51133398212635) (lf 3522863)) (node (lf 120409073885339) (lf 68723570745373) (lf 15101304993) (lf 3178857)) (node (lf 1482921) (lf 58829174300683) (lf 139104396091627) (lf 138548666662936))) (node (node (node (lf 1155211) (lf 136354475212896) (lf 1155211) (lf 1155211)) (lf 1360121175547961386) (lf 14832803989) (lf 2040049)) (node (lf 100615985504407) (lf 101717107957911) (lf 53332555817037) (lf 3178821)) (node (lf 121506572230805) (lf 630857) (lf 1612345848116068390) (lf 3506547)) (node (lf 127005875314855) (lf 1679437) (lf 132506990739632) (lf 119857371365406))) (node (node (lf 13892722827) (lf 132503030849705) (lf 972895731106496662) (lf 3514795)) (node (lf 84122774184073) (lf 101717107974297) (lf 139103053766869) (lf 3244369)) (node (lf 10551960982613844549654) (lf 12027736550504451858438) (lf 66528037642281) (lf 3383707)) (node (lf 7046897705) (lf 6510207053) (lf 133605831098546) (lf 126456051843126))) (node (node (lf 927837190414745734) (lf 133602945179827) (lf 123709622509781) (lf 3178789)) (node (lf 50029725442067) (lf 11584834533905444192282) (lf 6510338139) (lf 3342685)) (node (lf 10625756950164750401552) (lf 729161) (lf 1630362445917274154) (lf 131951059927056)) (node (lf 58827831894059) (lf 50033618231379) (lf 66528305946681) (lf 1785946)))) (node (node (node (node (lf 13356032135) (lf 131955757547606) (lf 13356032135) (lf 13356032135)) (lf 4094042157) (lf 7852433491) (lf 1711436585126035516)) (node (lf 30238650343447) (lf 16443220149) (lf 12765570287955624935450) (lf 3309875)) (node (lf 120409073868939) (lf 139100906021037) (lf 63229100089443) (lf 3391851)) (node (lf 30239724216359) (lf 129206509478091) (lf 139104127639725) (lf 119857237147676))) (node (node (node (lf 1663115) (lf 133056342933606) (lf 1663115) (lf 1663115)) (lf 11745452199) (lf 48934106488855) (lf 3162371)) (node (lf 118209782161559) (lf 101167352135830) (lf 68725718605901) (lf 3342661)) (node (lf 121508719730837) (lf 1745097) (lf 127558852821190) (lf 3342709)) (node (lf 127005338427527) (lf 893005) (lf 63228563054643) (lf 131951999451166))) (node (node (lf 11745353873) (lf 1080961229026328744) (lf 53332287348821) (lf 3326235)) (node (lf 119307280490633) (lf 136901614297241) (lf 139103053766813) (lf 3408215)) (node (lf 1318945) (lf 118210990497927) (lf 132506789404873) (lf 3506559)) (node (lf 15637749927) (lf 7584096335) (lf 68727329415253) (lf 138550679928886))) (node (node (lf 1187857) (lf 133053122248883) (lf 136904298930391) (lf 3309861)) (node (lf 50029859659795) (lf 102816351084699) (lf 6376087639) (lf 3440993)) (node (lf 88521357598865) (lf 15638012103) (lf 129758144512202) (lf 86871619387416)) (node (lf 10994736881380184383498) (lf 50033618214931) (lf 1693419988130136120) (lf 1966192))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f22429c41108a5 0x1a42ac76d049a 0x1d5c3304857817a 0x20cc23987928cc3) (w 0xf403948599096 0x1d1e3a4874690b7 0x14fa42ec1050fc9 0x54003485f8a4e)) (q (w 0x218e242834290c3 0x17ea432c7490dfd 0x198437d48678a96 0x21ae3af862e90d3) (w 0x21be334886d8cae 0x1d54317487182ae 0x21d63a188738cb6 0x1d5243bc7570e85))) (q (q (w 0x18bc37d87558eae 0x1ab63ab86ac90f3 0x21ee3df83f10ecd 0x64c35e86f90cfd) (w 0x21d42ff487d8676 0x220632a871290ff 0x5c00348838a72 0x1d563aa8742910b)) (q (w 0x1a8243ac87510cd 0xe9c254487790ee 0x22261a283d4910f 0x15b2445c36107a9) (w 0x1044254488d83be 0x224601f8006911f 0xd0a449c7570e51 0xec25748958796)))) (q (q (q (w 0xf42c248978752 0x19aa44dc3ab1133 0x9ec15f466b8cb2 0x227e13d8302913b) (w 0x1f22450c3f10ed9 0xccc3d848a3865a 0x1162453c7cd114b 0x4140aa48a9817a)) (q (w 0x15140f382bc9157 0x7dc11b48ad836e 0x22c60df8544915f 0x19dc34dc74b0d35) (w 0x17c2138c19304e2 0xc3c30d48b38536 0x155c2d648b58bca 0x224c38748b78496))) (q (q (w 0x224e01f85848e1f 0x55a45cc2050b36 0xccc0b488bb813e 0x22fe147827c917b) (w 0x2012460c1870ff1 0x230e3fb87f909a6 0x1502462c7410d75 0x1fec2ae88c7837a)) (q (w 0x200c3ff87c90f9a 0x201419087e08abb 0x1d443a986fc9193 0x233619083049197) (w 0x1a467c0b902b9 0x196c3a748d180ca 0x235616d80e291a7 0x1b42380c7030e01))))) (q (q (q (q (w 0x1c0c36946d18e5a 0x1a9632986a48da7 0x1ba246bc115000d 0x236637d86e98eae) (w 0x198c46dc7530d5d 0x237e089800691bb 0x1a470c6e90e9d 0x1d6c31748e3821a)) (q (w 0x136c1ce84ae8eb7 0x218e23d886291cb 0x1a473c6550d25 0x13e43fa48e980ce) (w 0x141c3fa48eb8ff2 0x46c00348ed8f62 0x23c613182f291df 0x1994479c7490dc1))) (q (q (w 0x1b7247bc44711eb 0x23e63a186dd8eae 0x1d7247dc32f0f61 0x1a4e31786930e5a) (w 0x196434b48fd8472 0x23fe0de82c48d2f 0x1f72480c4db0685 0x240e3ea87d108ca)) (q (w 0x19a2482c7530ea1 0x1d3433c46578cae 0x1a72334c1930d56 0x192633e82730c92) (w 0x1a0233ec6b70675 0x1a327c1930c9e 0x80418386818076 0x24261d484ae920f)))) (q (q (q (w 0x1c19880650f91 0x104181490b8f9a 0xf4185490d860a 0x24461058006921f) (w 0x1a489c8e90fe5 0x83412049158232 0x246619887c8922f 0x246e3f987cd00e2)) (q (w 0x1a48ec20d0b09 0x149c2c0491f8082 0x1b2e3ab86ca9243 0x14da491c7530dd5) (w 0x1b4433349258e22 0x194e32989248ccf 0x24960d985610a89 0xa7421b813f012d))) (q (q (w 0xf5401f8072924f 0x24ae1d484a89253 0x209a496c1bd0a89 0x1ffa497c83f07fa) (w 0x18e431d88030a96 0x1fdc1fe88009263 0x1ec419a87c89267 0x24de2a58536926b)) (q (w 0x24e63e0851f0f79 0x25a49dc51f1061 0x13740a1493d8526 0x25062d185b6927f) (w 0x1caa3afc7030ebd 0x1614296472b8caa 0x130441249438086 0x16124a2c7a11072)))))) (q (q (q (q (q (w 0x25261128947845e 0xbd238ec7570e39 0x12c24a5c31303ee 0x1d24399494d87ea) (w 0x1d5e3ab872e8e67 0x2e44a7c17902b9 0x6540cc82e292a3 0x255609e832892a7)) (q (w 0x255e3e981a7104d 0x1a8a4acc71d0e9d 0x1cba351c7310ea6 0xc4c2e1861d11a6) (w 0x1d0c300472f84da 0x256e061800691a7 0x257614782970609 0x19dc4afc74b0c7d))) (q (q (w 0x7e44b0c1930006 0x17742ff496383e2 0x259e23985fe92cb 0x1cc24b4c5db0f85) (w 0x1a8c15747318ea6 0x8ea351c62d0b86 0x67429c496b83ee 0xae1c2802a92db)) (q (w 0xa4b4c9690f89 0x1a31fc6410c7e 0x176c2e246418182 0xac443b860092df) (w 0x25ce3a9868e92e3 0x12b227ac42909e9 0x19643584975823a 0x1ac616689668cb3)))) (q (q (q (w 0x1d3a4b3c1a70a71 0x132430c46ad8d5a 0x195632a86a692ef 0x1a9e02080430b0d) (w 0x25e60f685890b01 0x25ee01e803f0b0d 0x16024bec3f11021 0x135c48045978b2e)) (q (w 0x240647784b089af 0x1c824bfc35907a9 0x195438949818e5a 0x1c4e0fb85768cab) (w 0xbc24c1c7530e3d 0x25cc38f49858cb2 0x1b663a586d892e7 0x176c40b49878d6e))) (q (q (w 0x262e03680069313 0x1f224c6c3a70961 0x2646476898f80e2 0x12ba4c9c58b0c3d) (w 0x7c489499591de 0x1fd428288ed132f 0x14143f983a707aa 0x26663fa84ff0fee)) (q (w 0x14144cdc3d50fe5 0x23b44cb899d8fea 0x1fea4cbc7f50a0a 0x1524498851d0a7e) (w 0x1ca438f85ad0ae6 0x1a34347865b0ca2 0x26441e988550472 0x23b4316807100c2))))) (q (q (q (q (w 0xe2c3fa85050fe6 0x201431d87ff0b16 0x1ff40ce88eb0c6a 0x200a38fc9971332) (w 0xea400348eb859a 0x265e1be836a9323 0x1fca4ccc45b08aa 0x10c00349919322)) (q (w 0x26861ac8458933f 0x267c0ae49a388fa 0x269600b8890933f 0x26524d3c3e30ffd) (w 0x26a6477815d0a2e 0x26a24d5c4110961 0x1ec427d87f9018a 0x14043fb80170a12))) (q (q (w 0x1c424d4c71f134a 0x14640ae47118e92 0x7140ed82be8e93 0x26a400b8912935b) (w 0x26c626884ae935f 0xf5420583590686 0x26ce3f980070076 0xd0a4dac03b0961)) (q (w 0x133c25449b789a2 0x26ee26884a89373 0x1fdc4d989b5000d 0x1ec427e85030ff2) (w 0x269400b89a9135e 0xc4c3cd49a58e3e 0x6c00f845a9353 0x26d62178342935f)))) (q (q (q (w 0x13f43fb89010f61 0x1c7c3fc89af09ee 0x26e44dd8342937b 0x1ec41ac85030fee) (w 0x26940e4807107aa 0x5c38f888b137a 0x1fdc4d789009373 0x1fcc28485010f62)) (q (w 0x1fca480c71f1372 0x25fc3f949af9346 0x1fcc03689129373 0x26f600f84589227) (w 0x140c4dfc9130f61 0x270e3fb89c18a02 0x2716480871f0816 0x1fdc03885030f61))) (q (q (w 0x222c00b89b30392 0x24044d2871f0fe6 0x77c0ee83889367 0x23440e481c306ba) (w 0x2654268834308fa 0x14243d889c5134a 0x1c7c4d985010fee 0x271e31a88048393)) (q (w 0x1d0c2ff89c98bb6 0x9b415686a10cb6 0x1344257811d0fc2 0x1e144018343059a) (w 0x1174240847f08fa 0x26943e6819d0c5a 0x200428487b1138a 0x26cc28087f70822))))))) (q (q (q (q (q (q (w 0x7c22c871f1202 0x72638f81c90036 0x13ec350c4fd137d 0x7260e4871f8ff2) (w 0x1152480c3e30ed9 0x24043ff49a586fa 0x72644881c89367 0x7224e2c19904c1)) (q (w 0x116c3fa41c9802e 0x11dc23e83429397 0xb3416187cc939b 0xd8c22d49cf858e) (w 0xb124e9c00713a3 0x244c47649d584c6 0x267a4ecc3cd13af 0x1fdc28187b100da))) (q (q (w 0x116428c89cd073a 0x1fe21e9c3d313b2 0xf4e1e683d30d42 0x1d2228cc19505c9) (w 0x1ec422d8459094e 0x1fdc27d87f90a12 0x1fcc28287f50a02 0x6400343d387a6)) (q (w 0xf4e01f83d30d43 0x7dc2c485850ff9 0xc4c11b861b03da 0x1a343a887c910aa) (w 0x16403587e10f36 0x474088865b0ca2 0x1ec43a18745132a 0x1fcc2ed85090bfe)))) (q (q (q (w 0xf544e787ff100a 0x200c31d8635095e 0x1174240847f0f0a 0x18b4208880108b2) (w 0x267422d83d30392 0xf52328c71f07a6 0x140432dc7f307a6 0xd0a328c6510fee)) (q (w 0x273422c468d8852 0x14043fc87f709a2 0x2674328865b09f6 0x14244d7465187a6) (w 0x1a0232dc7b111da 0x26da328c6510032 0x18e44014745899e 0x196c28b815c8e93))) (q (q (w 0x1fdc26784d10686 0x1fdc32884af0ca2 0x1f821e9c9c107a6 0x11ac2ff4651860a) (w 0xf4e1e9871e8cb7 0x13f43d8806712b5 0xf4c3fc84fb0fe6 0x114c25189b889f7)) (q (w 0x133c1a183cd06b2 0x1c7e27d84d1139a 0x1f84476c2630615 0xf4c04c872f0d46) (w 0x1fec28f87fc8d47 0x14742a385870e5f 0x200c16685db0d46 0x20040e4803d0c72))))) (q (q (q (q (w 0x12cc22884a30822 0x1e6c28584911186 0x3143e684fb09aa 0x2e43c2895b0236) (w 0x1c7c3f985090f62 0xfc25841c987a6 0x1ec44ad81c90236 0xf4c38f87f30a12)) (q (w 0x13ee01f84ae8393 0xf4c43081c90076 0x26042bb41c99386 0x1fd428289d687a7) (w 0x26b416241c98392 0xc4af86b68d47 0x9ac4b046b78676 0xa7c2f8471f84ca))) (q (q (w 0xb124afc62912b7 0x9ec185499584f6 0x267e1be8368933b 0x13be277834109e1) (w 0x12ba278c41108a9 0x22a226dc4db0742 0x10d42e848a990c6 0x26e620784ad135f)) (q (w 0x12b24e0c3a707a9 0x269422d49c389aa 0x19263248192934b 0x12b24e7c0c7000d) (w 0x175a4ebc4b10786 0x1d4c33149d984f6 0x276e2ed887e8cc7 0x1d624eec8790a21)))) (q (q (q (w 0x18bc24d89df9246 0xe341ca86b693c3 0x12a402183b093c7 0xf1c2d349e5895a) (w 0x15e417785c693cf 0x27ae2c5857293d3 0x27b6082832f02a5 0x1b5a331c6630dd5)) (q (w 0xfce1f9833b118a 0x1b5e1ff83f70d6d 0x1bae24584890685 0x23161c980f5093d) (w 0x126c390872d0ddd 0x66a390c3930af2 0x6cc101c0070406 0xa7c181472d837e))) (q (q (w 0x3cc0a949ef852a 0x102c1d749f1865e 0x58c3be49f38686 0x4401649f58ec6) (w 0xd8422d402d8106 0x27e625c849e93ef 0x24a24fdc6350651 0x236428849fd802e)) (q (w 0x9ec2e949ff893a 0x1b8443285109403 0x2c447b81528dc3 0x8444ce48658666) (w 0x6dc2b0854091ef 0x281623985109407 0x1d7e317875f0dc9 0x21bc4f64a07888e)))))) (q (q (q (q (q (w 0x282e3ac862e9413 0x2772506c4c913b9 0x1d4c3ac4a0f8972 0x1d6631787518ea2) (w 0x1afc19d4a118c32 0x284e01080e28d7f 0x1bc250ac74f0c35 0x1d74317486d90da)) (q (w 0x1b9638186e48ebb 0x281e0588333140d 0x1d4631787510c3d 0x18bc17b86590ec1) (w 0x28661d58006942f 0x1d84354c6b50d51 0x115235ac62f055e 0xf5250dc453003a))) (q (q (w 0x62c28d4a1d8032 0x288618982f2943f 0x288e50d836b08a5 0x28961ea8a1d06d9) (w 0xafc513c01b0389 0x41450b4a29857a 0xafc0cb8a269457 0xa2c2f44a27857a)) (q (w 0x28b605881528bd3 0xb0a517c54b0a65 0x23cc2224a3183c2 0x6dc2a04a338dfe) (w 0x174a51bc565146b 0xcea51cc5eb04ee 0x7c1b446bb8d76 0x28f629f8a3b8a82)))) (q (q (q (w 0x151a51fc3650a8d 0x282a446c53f111a 0xbd4357c6af0ea6 0x290614f83048ea7) (w 0xbda303c607057d 0xe7c5124a43820a 0x26ea523c343148b 0x41424f49bb8742)) (q (w 0x1af635e833a9493 0x1802525c5030c5d 0xccc1668a4b0eaa 0x292e28e85d08eab) (w 0x17442eb82950be1 0x261e4c3833a949b 0x12c2378c7030de1 0x2c41574703823e))) (q (q (w 0x294623b8a22949f 0x16042bf8045075d 0x1abe35782f294a7 0x127252ac0ed0939) (w 0xb124efc62f13be 0x19c4c54a57803e 0x257e21a895e9317 0x27b227ec4fd1179)) (q (w 0x13dc4fc48bd8a06 0x27e61998a2c93db 0x283a485c90b114d 0x13dc4ff4a0f89ee) (w 0x192e325800293ff 0xa326c64d0005 0x191400146438c86 0xe32380028c8b))))) (q (q (q (q (w 0x64a323c6770325 0x19ec0c946778cf2 0x64e33f81928cf3 0x18ba19dc6b90675) (w 0x1d2c383462f8ec2 0x19fe3a586c08cf7 0x190a344c74b0d11 0x1d3433b46438e9a)) (q (w 0xcee3a6833a8cef 0x19e2322c7410c89 0x1d0435d46798e82 0x1aee39387088d73) (w 0x19d2001c7270005 0x1be432546758df2 0x1af637c86bc8c97 0x197a32ec6b30cb9))) (q (q (w 0x1acc343465f8d66 0x1936359864c8d0f 0x252a359c50713f1 0x1044a146c1865a) (w 0x1c1e2838a068df3 0x1c2623484610d79 0xf42393c03d000d 0x1d2e3ae87418da2)) (q (w 0x2882366c9230d99 0xadc45f474d81f6 0x4e00981c48ec3 0x21f245fc0170589) (w 0x154c43e494386ee 0x10410a494b8aa2 0xc14112821493f3 0x10a44d74a078616)))) (q (q (q (w 0x174c21585d6935f 0xf4433381548857 0xf5401f83b28ccf 0x2bc054864c8767) (w 0xd1c35b4a2182ae 0x13044624a2d869a 0x292e1fa8a4a94b3 0x296e0a3829d0129)) (q (w 0x85252ec64d0e19 0xfd42ea4a5f807a 0x1d462c5875094c3 0x298e07683f50959) (w 0x54a532c36708b5 0x278a0a9c86b0cae 0x1b3424d4a678806 0x1cdc378849c94d3))) (q (q (w 0x1d342de849c94d7 0x8a42d44a6d8c3a 0x15fc538c58714df 0x29d6052844494e7) (w 0x1c6253bc34713c5 0x1af43924a798d7a 0x1a392c2210b2a 0x29ee253803b143a)) (q (w 0x29f62c9859110f9 0x12ba53fc2630b85 0x29ca540c38b01da 0xfd422a4a83874e) (w 0x130407d8a6c950b 0x3d4260849c94db 0x2a2639986ec950f 0x116a545c0950295)))))))) (q (q (q (q (q (q (q (w 0x5f449a4a8d8032 0x101e4c38406951f 0x2782548c3930935 0x75c2ac49e18726) (w 0x2a5605c84549527 0x2a5e27384e90685 0x186254cc3f50935 0x105c2294a9b8b16)) (q (w 0x16563918594953b 0x1c8e1ae855f0a7d 0x14fa54fc51d0b85 0x149c3914aa186ba) (w 0x2a8e05c84588e47 0x151a552c2d7057d 0x2932553c3670382 0x149c2bf4aa98a4e))) (q (q (w 0x17ec2f486009557 0x2ab605f84588bd3 0x174a557c35d0a89 0x22420445ed8bda) (w 0x12ba204c443088e 0x2ace08a8ab1875a 0x2a4e2fd8a930bfd 0x2a7a55ac2a704dd)) (q (w 0x1bd42664a9f84c6 0x1c2c29044cd8d72 0x16641d0857e8d73 0x29960638a648deb) (w 0x144255bc35d08a5 0x2ae630e88cb9196 0x2ac254dc5db1535 0x940f54abb823e)))) (q (q (q (w 0x151c1bf8540957b 0x28ce5198510957f 0x289e2f888b3144d 0x149c55583c314a5) (w 0x2b0e1b384589583 0xc2c183829104fd 0x2b1e0898306958b 0x10544dd4ac98422)) (q (w 0x1d6430e4acb8682 0x2b3e22e851a959b 0x278a54cc38b1531 0xd2c2214ad1815e) (w 0x2b56240851a95a7 0x2b5e19f835d1539 0x2a1256cc27b1219 0xfd42e24adb8132))) (q (q (w 0xe2c2574add84c6 0x2b861d884ae95bf 0x66a571c27b0579 0x13641a14ae5863e) (w 0xf1c5374ae789ba 0x2b0a537c57f0b0e 0x30c22c4ae98186 0xd7c22c4aeb86be)) (q (w 0x14fc00f81c295db 0xa3c1404aef8a82 0x704578c2c50586 0x2a42244af38182) (w 0x16642bf4af58802 0x120c23c834295ef 0x1684020821295f3 0x2a8257dc57f0b0e))))) (q (q (q (q (w 0x31c5614aa18ac6 0x2bfe20a84a895fb 0x7f2580c27f0605 0x1702344c6470d12) (w 0x17ba581c75b0e66 0x940744b05853e 0x299e1fd8a66960f 0x2c2628888d9093d)) (q (w 0x572569c3fd15a5 0x1d7c5694b0b81da 0x181e30385d28ebf 0xc12586c09908b5) (w 0x9e42ea4b0f84f6 0x104c2e84b118bd6 0x28a613d8a289627 0xf52550c5271541))) (q (q (w 0xe2c4444b15873e 0x29b61898a6c962f 0x126a58cc38b07a9 0x1b743748443162e) (w 0x29bc1a08afe962f 0xd8429f4a839506 0x2c7621388869637 0x84a58fc39d1115)) (q (w 0x5422c4b218452 0x1a592c3631647 0x2ca602e8b2780ae 0x29d2595c3a907a9) (w 0x2c944484a7588ce 0xe9c5414b2d9116 0x2cbe57384ae9507 0x1114221800d06a9)))) (q (q (q (w 0x2cc601e858686ab 0x10bc58e4b338756 0x2cd61ad83d4963b 0x2bda59bc3a71115) (w 0x29ec2574af7873e 0x187253dc3a7110e 0x1b0c1a94b398bb6 0x3e29a833b001e)) (q (w 0x13b219dc33b0d85 0x68c29a44ed867e 0x2c40ab4b3b8aa6 0x2c5e1fe8b16967b) (w 0x179e35e873d0bcd 0x151259fc3c31369 0x108c2f34b418a92 0x18641f28b43851a))) (q (q (w 0x18625a2c3eb0c3e 0x29125a1c61f1686 0xd042464a45867a 0xe0c2464b47867a) (w 0x1a361e1868c891b 0x1cf2137c69d04dd 0x12cc53d469d8d7a 0x7ee0fd85788e7b)) (q (w 0x105a5a4c1c1147d 0xe0c4464b4b884e 0x1b9439b4b4d8a7e 0x2d460ec81c2969f) (w 0x2a8a5a9c3fd0889 0xff42214aa390c6 0x2d5e1ac885296ab 0x2ae25acc35908a5)))))) (q (q (q (q (q (w 0x5c455c4b5b8992 0x7942b64ab98992 0x178c53e4b5d8706 0x3ec24e4b5f8bca) (w 0x2d8e293888c96c3 0x18842f881990b51 0x2d9600d80068c43 0x1da25b3c36308b1)) (q (w 0x16143ec4b6987e2 0x11625b5c5890b16 0xf8c3b44b6d8902 0x8343ec47698f9e) (w 0x2dc6106830a96df 0x187a5b9c5270b0d 0x2dbc5b54b758626 0x29f23e3c7c70b16))) (q (q (w 0x1f6a2aac5550aae 0xc2a2abc7d516d2 0x11cc4ee4b698422 0x2dbe2d385b696d7) (w 0xc745bbc3190335 0x3f4080864c96f3 0x3fc081864a96f7 0x138c270834296fb)) (q (w 0xc1c148830a96ff 0x2e0e2ed85c09703 0x2d425c2c117060d 0x27fa11ec017047a) (w 0x109c2e84b518976 0x83418344318862 0x2e262938430970f 0x26da5c5c4270825)))) (q (q (q (w 0x6cc2a049b7885e 0x2e3e36e88d2971b 0x2e4628888d90935 0x161c2c083c5075d) (w 0x1a7634e85e89727 0x29c25cac1df038d 0x174a538caab0a4e 0x27aa2f5c2790bd6)) (q (w 0x6cc1204a4b9496 0x3d42818154972f 0x23941ad83429733 0xb0c30684589737) (w 0x2e7e0b88798973b 0x12b226bc4d70959 0x14d25d0c343085e 0x2d9422c4ba38e22))) (q (q (w 0x2e9e34b8236974b 0x8ac5d4c2910651 0x2eb65a584589757 0x175c2e8829504f9) (w 0x2ec62c7861a975f 0x175a5d9c3e30ee5 0xa542eb4bb58822 0x175a5dbc4110ba2)) (q (w 0x2ee62088bb704fa 0x2e825ddc20b1589 0x116c22a89d706fa 0x2e864eb8ba0977b) (w 0x70a5dfc1bd0585 0x70e29f854703be 0xd8c4e8842708b1 0x2f0e1e385a89783))))) (q (q (q (q (w 0x2c862c38b210afd 0x25cc2bb4bc58a3a 0x2f1e1b0854692e7 0xd0a5e4c3450a71) (w 0xd840e14bcb86ba 0x2f3e1fa85c6979b 0x65c0ed8281057d 0x25825e8caf1038a)) (q (w 0xd4a5e9c1a90342 0x1cc42e2433b8676 0x2f5e34b823497ab 0x11625ecc26d0559) (w 0x2c125edc38306fe 0x644cb4b058c52 0x12ba4cbc45b08aa 0x8bc2d44bdd94de))) (q (q (w 0x2f4400b8af097bf 0x5c00c854697c3 0x11541ae8ba097c7 0x10a42574ba188b6) (w 0xb0a5f2c703082a 0x10a420a46418c82 0x99418782f097cf 0x6744ea4be98656)) (q (w 0x190c34181ac93ab 0x2fb61be836c97d7 0xf162c083c50b0d 0x1fe45f7c3df0fe5) (w 0x2fce1ef87f897e3 0x1ffa48cc9190f99 0x2c42224bf587be 0x2fe6026808297ef)))) (q (q (q (w 0x1db25fdcbf10ffd 0x2ff63fc87b102d6 0x1ecc5ffc3df0f71 0x26c61d089b09803) (w 0x1442601c10f02b9 0x166c2c04c058992 0x300660087be980f 0x30260af808317f9)) (q (w 0x302e3df83df0f65 0xf142c08bdf060d 0x26164c2862e97bf 0x7f4606c64b0d15) (w 0x303e380873683fb 0x1efa608c46513fd 0xec4424bff97fe 0xf843b54c138482))) (q (q (w 0x4641834c158fc6 0x30666098306982f 0x149260dc429082d 0x8040cd4c1d8cf6) (w 0x1db41f187f2983f 0x308e128806f1843 0x304a612c3f10ff1 0x308c4834c2784a6)) (q (w 0xc1c61387ff1826 0x24d447d87e1183e 0x229c16b82db0336 0x174c21588b2920f) (w 0xad4609830a9167 0x66c483822b0482 0xb5c16d87e1183e 0x23ee47d8935114e))))))) (q (q (q (q (q (q (w 0x1f22483c06b000d 0xf843fc4c238482 0x5fc0c0876d184f 0x30ae03289069853) (w 0x30be47d8c2d9232 0xb12618c63b0ff1 0xf843f94c33816e 0x30de3b68c358ff2)) (q (w 0x2dc4898c2902b9 0x17142608a6a9853 0x43c40087f70f36 0x3b43168995023a) (w 0x170c544849e94d7 0x176c28f83930982 0x43c40087f70f36 0xcb43f08995023a))) (q (q (w 0x18b44898c2b0f92 0x30cc1318c2901da 0x30bc16f80b71006 0x1f22614c7fb11f6) (w 0x11943fa4c2f8376 0x71255ccab91867 0x76c47d80171856 0xf843b64c299852)) (q (w 0x194261dc05f1873 0xb8c195828f052e 0x89418246518f9a 0x1f2419687e10616) (w 0xb5c15a81bd0336 0x242a328c1db0ca2 0x1f82485c919037e 0x7043e48915065a)))) (q (q (q (w 0x24543f04c3d837a 0x24643e681bf0656 0x242c614432b987a 0x242c16f86509217) (w 0x194661488fb0656 0x244a451c8a30fc1 0x1db43fc890b87c2 0x23ec0bf8181187b)) (q (w 0x310655f8368987f 0x151c00c891502b9 0x30fc2b789950a5a 0x30b447d8c290ca2) (w 0x1f22328c8fb0fc2 0x19441968c299856 0x2dc616465191f6 0x194647d8651187f))) (q (q (w 0xc2a612cc250ed9 0x310e15a8017122a 0x641fa83fd1395 0x47448a8a6b0fee) (w 0xb1413189951002 0x1fe422c8ab89397 0x1db40ae818101c2 0xc34316801900b2)) (q (w 0x272c183831d0f36 0x200c4ca88010bb6 0x82447d8c4305be 0xb5c0cd86510ffa) (w 0xcb43f0891905b6 0xfc4a44a6b8f92 0x272c1838a6b000e 0x310c4ca88010bb6))))) (q (q (q (q (w 0x1f840cd88030412 0xcb416b82df05b6 0x1ff447d87c91232 0x149c2a3432d8ca2) (w 0x1fec1a587f48ca3 0x29ae29385409397 0x1ffa55ccc390fe5 0x30ac1964c4587e2)) (q (w 0xcb647d8c3f11f6 0x1ffa61fc2970605 0x76c1204c478c66 0xf7c4894c4983c2) (w 0x1ffc31a87f911f6 0xcb619688050c66 0x104a47dc3fd1821 0xf843f14c118852))) (q (q (w 0x16023b5c76b0fca 0xa3c61f4c4b8b3e 0x25f61f0897c987f 0x313625c84bb0f59) (w 0x49a627ca65132d 0x11fc1724c518822 0x13044e34c538322 0x20241ef8828938f)) (q (w 0x1eac239877c98ab 0x20ac239878a98af 0x316e46888a298b3 0x316e62d806b1145) (w 0x3176327870d0a45 0x2fea62fcbef0ffd 0xf7c3bb4c618c6e 0x12c44eb83b098c7)))) (q (q (q (w 0x241e10589068763 0x126c1a287410ddd 0x31960dd82c48e83 0x2212633c15b060d) (w 0x310c62d48858232 0x642621cc2b1232 0x6544fd4c698c72 0xa3c547863905ca)) (q (w 0x2a3e48c832d058a 0x31ae0298059000d 0x30f2607cc0f0b89 0xbec635815d151e) (w 0x246462d80c5058a 0x269c4894a8f9856 0x2eb46274c3d8eda 0x31b6003806d0032))) (q (q (w 0x316c6218a8f18cd 0x46408e8c6c98cf 0x310c4ca8c6702ba 0x316c6158919018a) (w 0x319e31d89a69887 0xc1a636c76d0fe6 0xf43504c6f823a 0x31ce062845b18e3)) (q (w 0x120c1138ae70291 0xcb4172819b18a6 0x14442ed8c0e8907 0x1fe440088051006) (w 0x52425984df0c5a 0x5f4247833d00a2 0x2732028c45d02be 0x85402881911362)))))) (q (q (q (q (q (w 0x254241819505ba 0x2a3c20b8263051e 0x5c2138995058a 0x31ac638800708b2) (w 0xfd4062815d007a 0x30ac48c8c4318e6 0x1a028c32d18b6 0x14408c82ff117e)) (q (w 0x316c48c80c51886 0x29a41e840519856 0xf843ba44838c5a 0x20241f0877094d3) (w 0x1e7c264882c951f 0xf844044c0f989a 0x26264c488129887 0x313608c803d060d))) (q (q (w 0x2d4a62dc34b0f9d 0x147c3eb46e18dc2 0x3136626886098e3 0x1b5a639c03f1355) (w 0x1db263ac395071a 0x8345c94c45988a 0x31de2eb88009727 0x31e640286350ff1)) (q (w 0x20ca530c5d914c1 0x1dba5d9c80b1766 0x2ecc3b7c97d18c6 0xcf419f84f292fb) (w 0x31ee31d87fe98c7 0xf8463ecc670ff1 0x2516607894498ff 0x229a640c58b0f79)))) (q (q (q (w 0x286c0644c2d985a 0x16c0034c8388aa 0x321e02a8006990b 0x94c0cd4c8980b6) (w 0x250a646c2571917 0x87c0e98289077a 0x250e2d6861b0c32 0x15fa647c115095d)) (q (w 0x16b2648c581008a 0xc845c24c938a96 0xa0c0438ab4970b 0x32561c9849e956b) (w 0x15b264bc1170959 0x183e30781e70706 0x217a64cc1f70ae9 0x150264dc38306fa))) (q (q (w 0x15842db4c9d8aca 0x79c1614c9f8336 0x328e1d680069943 0xb0a650cca10a81) (w 0x157c1a14ca58c16 0x1a6c3234ca78b32 0x147c441875c8d37 0x1194235878c9953)) (q (w 0x1e5423388369957 0x11cc3c44cad9956 0x32b665688211036 0x32be229837f1445) (w 0xaf2658c03d0481 0x30ac3d84cb38502 0x32d617388a3065e 0x224a65bc4650f69))))) (q (q (q (q (w 0x2d3c2e34893841e 0xc1a65cc3fd16a6 0x2442474cbb9222 0x11f44db4cbd8866) (w 0x26de2268b8a88fb 0x229a582c4351609 0x140c524491b9236 0x2e2e2838bf69493)) (q (w 0x31925a9c4ff16a5 0x14044624bf7818e 0x2a1e2818a86918b 0x2962632c50902a9) (w 0x140c4554a598a02 0x2b4e2808ad29157 0x2cf257ac50715e9 0x14043af4b3d8a0e))) (q (q (w 0x30260a68c088ebf 0x1c82627c015189d 0x38462947218a02 0x28862838a2098a7) (w 0x1ea65fc5090e95 0x29d203cc079000a 0xcbc455407b89f2 0x22ae27f8b54865f)) (q (w 0x278253ac3331679 0x13fc58b49e18a02 0x10ac2f885d2962f 0x2a3600a8a8c967b) (w 0x4825aac1bb15e1 0xff45a84121800a 0x330625984ac96a3 0x28ee42f85271475)))) (q (q (q (w 0x1442661c51f0a69 0xf843bd4cc58e02 0xf843ce4cc7902e 0x83c0034cc98eca) (w 0x333638685249997 0x1162667c291057d 0x541614cd186d6 0x2d6e3168b5a99a7)) (q (w 0x15d2101c2770405 0x66a66ac8050b16 0x5bc3cd4cd7840a 0x150455f856c99b3) (w 0x15241a2892c99b7 0x337e1f0881499bb 0xd2c2a58b8f088d 0x1aac1694ce18c5a))) (q (q (w 0x173c2954ce38cee 0x339e05b815c99cb 0x16042bf80450425 0xd441a486d699d3) (w 0x33ae0dd800686a3 0x12ec5844ced8c82 0x33be03480069613 0x16a2678c3131671)) (q (w 0x151a679c581078a 0x18e43fc4c419882 0x33de1c984a099eb 0x2c2267cc3930af1) (w 0x14415f462d8c5a 0x33ee31988049613 0x21f250ec3a71439 0x2fc15f42d185a2))))))))) (q (q (q (q (q (q (q (q (w 0x33f613d88b290fb 0x2b8a67fc4e31399 0x66a514ca2903b2 0x176c3ee4d0184ea) (w 0xc1c02181229a07 0x341e2a585fc9a0b 0x1742684c20d1831 0x104450d4d0b8822)) (q (w 0x343e08b84ae9a1b 0x3402688c3ad0e05 0x344e1858307063a 0x9ec571801b057d) (w 0x6d468082be9a2b 0xdf44da4d178036 0x1afa68cc45508b6 0xd9c2a24d1b87b2))) (q (q (w 0x341268fc5291a3b 0x5c66944a5894a 0x2d3e5a785c499a7 0x17be13d82750bdd) (w 0x2b92682c03b0615 0x334c0034ae58636 0x348e39885c29a43 0x33cc692c22d0b01)) (q (w 0x34a612687669a4f 0xaf2695c38b0961 0xfd46604d2d837a 0xb0c0db8d009983) (w 0x1d6459c4d2f857e 0x1274530861c9a63 0x21cc378874f14c3 0x31c1614d3390d6)))) (q (q (q (w 0x34de1a587b29a6b 0xb3423580a512e1 0x34e613682ae92e3 0x34ee61f8c490335) (w 0x280218dc31b0609 0x1144d54a419482 0x69c3e74d3d8082 0x25cc4574d3f901a)) (q (w 0x19924b9ccb503ee 0x20926a0c5c30e66 0x171a6a1c80b0726 0x27c3c44d459512) (w 0x26422a47898162 0x1f945b587829a8f 0x32d45ec4b6b8392 0x3ec082879897b3))) (q (q (w 0x1e0405087d09a93 0x248c46247898f12 0x59c0b487728fa3 0x2f5e5eb862e9a97) (w 0x214a5dec4111779 0x32ba1bfc37f0706 0x214c29d80070752 0xd0c59f89af1a1a)) (q (w 0x12b44eb89ab06fe 0x1424333437f8822 0x275e65a875c8ccf 0xac2657c34b07a1) (w 0x32d43574d4d8162 0x161c672830a8d5f 0x3396381811f0422 0x312a6a7c2790bd9))))) (q (q (q (q (w 0x18145004c4b8412 0x195429a460599fa 0x35462088a8c8cab 0xb0a6a9c01502b9) (w 0x9ac1594d559a2e 0x50402684ea84d7 0xcd43d84d57828a 0x215642a87fe9ab3)) (q (w 0x22bc3ec81a71075 0x162c64c4d5b8472 0x357613d85d49933 0x51a28cc1990a31) (w 0x130c35e4d5f8966 0x358e1bb8a7c9ac3 0x27ba626cc4d02b9 0x130c35f40418082))) (q (q (w 0xeb42c34d65898e 0x2d9410889ee9acf 0x9ec44e8ae3167a 0x358244eccfd1402) (w 0x6fc51f49ef898e 0x35861bc85fa947f 0x193a6b4c00b0355 0xb243274d6b83de)) (q (w 0x82c6824d6d8596 0x79465886a09adf 0x231c0de854719b6 0x43c0be8c4c8d43) (w 0x35ce02381409ae3 0x15d26bac0990589 0x2f8c6204d779302 0x35ee68880069af3)))) (q (q (q (w 0x2d92672c3ad19c9 0x82c69d4d7d8752 0x40431f4d7f8a32 0x32760d98c9c9b03) (w 0x275a2cac6790b29 0x16126c1c58b1aee 0x207a6c2c599073e 0x10ac2094d8787be)) (q (w 0x248c53045d78bae 0x2b431f4a61920a 0x362e33188c49b13 0x2d825cac0171729) (w 0x21bc6324d8d8976 0xe9c5988b2090df 0x14e41ba855a98cb 0x67c156455b8a6a))) (q (q (w 0x3f46c04d8f8596 0x67c6c8c6471b03 0x2fa411d8311034a 0x196434b8a1705e2) (w 0x36226c9ccb50c5e 0x149429a4d89814e 0x32d40fb89849b2b 0x191c33d8520930b)) (q (w 0x36663c487b49b2f 0x366e25c810514c1 0x366a459c8b3057d 0x23c665a810511e2) (w 0x16126cdc3931491 0x21826cec223045a 0x367e0de8bbf1962 0x14a26d0c51f0b8d)))))) (q (q (q (q (q (w 0x79c51a4da3837a 0x17b613b85ec946b 0x147c50589830af1 0x156e38d855a9b4b) (w 0x369e14882970579 0x1c4a6d4ccb510e5 0x6bc65947138726 0x36b604c82c29b57)) (q (w 0x36be4028a0f0fed 0x2b1a66fc46519bd 0x337c2884ac78416 0xc2c112832899bf) (w 0x2e9c3174db1860a 0x36ce25c861c974f 0x21122d0c5a10b09 0xd2c4b34db587be))) (q (q (w 0x36de13a832892cf 0x1ec22d0c2090b41 0x11943bc4db990e2 0x331a66fccdf0a22) (w 0x337c664ccc90992 0xc1c1178ba899bf 0x144425c8c429b77 0x2b3625c8acc9887)) (q (w 0x1dfa475c8eb0f09 0x36f621d8789014a 0x2e6247ec1a711f9 0x37063178dbf8cd6) (w 0x1e926e1c1b9157d 0xd144554dc59b82 0x1b9424a84449b8f 0x372643589dd02a6)))) (q (q (q (w 0x1dc63bd84b90ee1 0x2e626e5c03b0245 0x98c3574dcd9b16 0x32ce0db8cb29b9f) (w 0x1dd26e8c17f1571 0x3fc35b47758726 0x18741df87249ba7 0x81c68947258c32)) (q (w 0x375e10383069bab 0xc6a6ecc04b028d 0x20a18dc19b1a02 0x331434a4ddb83ca) (w 0xa5614a819a8d2b 0x3762662c04d0285 0x90c0414dd9864a 0x136404981429bbb))) (q (q (w 0x378604880e29bbf 0x2c1a6cac67b1b29 0x9dc43e4b0785b6 0xee41cd4de385ae) (w 0x379e1ed8d649bcb 0x12c104859b0461 0x166e0ed85408463 0x1a6f4c26d0d5d)) (q (w 0x299c24e4deb8382 0x162c4084a67893e 0xff42e34ded901e 0x12d435f4def84da) (w 0x7740094df1896e 0x37ce02380068027 0x41e08381090c95 0xb52084c8c90f35))))) (q (q (q (q (w 0x7dc51542d58cd2 0x19a6131827b0fc2 0x290a515c1650f35 0x12ec3cd4a4383ee) (w 0x37de5f987fe9beb 0xff45a9814f0939 0x40c1cc84a09bf3 0x37f61c080e89bf7)) (q (w 0x330a6ffc2230335 0x12642e34e01834e 0x29a6534880e8933 0x211a6dfcdbf0de5) (w 0x20ee41d88451a0e 0x1f9c3f58d070fdd 0x5940b587649c07 0x34a669487be9c0b))) (q (q (w 0x1eac3e180f30d81 0x29623d5c7ef10a2 0x2e7c3b34dbf9b7e 0x5944f84b9f9c0a) (w 0x381e0b187a09c0b 0x3722704c1690f09 0x66a6e4c4670142 0x11cc40a43238646)) (q (w 0x21641ef8e0b8f0e 0x383623987ee90b3 0xf843bc84730ec5 0x2aaa705c5111c16) (w 0x2142707cb730452 0x1e0a708c79708e6 0x12e46634e0d9c1a 0x12e47084e138a22)))) (q (q (q (w 0x1eb270ace131c16 0x21642884e179732 0x5cc3bf48598a16 0x5a43b1416b82d6) (w 0x205a0b5c16b0ece 0x37b430f47639bda 0x2e643cd4ded902e 0x51c21b80949733)) (q (w 0x109434e44378282 0x2276293889c9c33 0x386e0e080151329 0xb0c22d801f1331) (w 0x387e2188a4c9c3b 0x1dc44168c591885 0x20b23b8ce0b1c2a 0x315a621c7f1020a))) (q (q (w 0x116262bce0d1c0a 0xd042474e05969a 0x1eae3d588469c17 0x222a255c1150955) (w 0xd847024e158752 0x2b5c6be888a9c0b 0x336c1b08b4d111a 0x32ce0cb8cb29afb)) (q (w 0x152c469c87311a5 0xf941f58e189c43 0x21cc4ee88750e86 0x113c4cf4e198a96) (w 0x75c671401d803a 0x389644587f49c47 0x1154073842d1279 0x1e7a49ec0bf10fa))))))) (q (q (q (q (q (q (w 0x28423cfc9f1117a 0x13d425849f18b16 0x119c40f44f5895e 0xa14138481f8f26) (w 0x38a601e82129c4f 0x190600381c10c81 0x2ef25b5cb6b0fdd 0x173c2a14e2b8236)) (q (w 0x38be65a8a0e9c5b 0x572718c10d02b9 0x2c22719c0c50d02 0x8cc42a4b09818a) (w 0x36f61518dbc90ab 0xbd2179ccb505e5 0x32d417b42f5996a 0xbc665a82f085ef))) (q (q (w 0x22ba3a6ccb50e99 0x13dc6c648af996a 0x37ee2818dfa9b1b 0x2902282c505195d) (w 0x96c1184a4184ea 0x32be14b8cce8463 0x23f2283c50710c9 0x32d450b48658662)) (q (w 0x285e65a8d5a91fb 0x1d4a667c50910e1 0x13dc3704753996a 0x129625283068dc3) (w 0x1d2a536ccb514d9 0x1424437474b8a02 0x13e627c8cde8a13 0x23c2437c4ff1bf1)))) (q (q (q (w 0x13dc6e048f189ee 0x356e29385d099bf 0x34e26a6c3331a99 0xcc46c74d39996a) (w 0xcce1998a4e9b1f 0x3252118c31d0461 0x32d45214a4f8a02 0x13fe27f8cb89487)) (q (w 0x333a27bc4f71599 0x14045334acd866a 0x140e28186688a03 0x2f92334c16519bd) (w 0xd045704a67807e 0x2b861d884150852 0x2eb264aca67000d 0x66a5d6ca8d0032))) (q (q (w 0xec69042298452 0x20c265cc0c502ba 0x34dc3dd4ccf8b16 0x3486029800699bf) (w 0x1d9269bc0fb0f59 0x27d43bf476582ce 0x37061fa8c9693eb 0x1d964fa81610ec9)) (q (w 0x326445b88b518b9 0x8bc67948b78b16 0x245e0d7891698bb 0x9ba679c1bd19b5) (w 0x381c3dc426f8006 0x33b23b9cb9f0ee6 0x21225cfc05100ca 0x12cc6984ced8a3e))))) (q (q (q (q (w 0x36ae0cb8daa9bf3 0x2f1c70281df1af9 0x3cc1794d7d9636 0x31445464e078626) (w 0x57401d80070076 0x1a5c4574c51818a 0x142608285089c6b 0xd9c3078e2d0589)) (q (w 0x1c5468ac30382 0x31465c815d021a 0x2ade55b8342821b 0x2a12086c10d18a1) (w 0x13046784a8588ba 0x1a0c00081ac98a3 0x734000c67704e2 0xbd411d821f050a))) (q (q (w 0x9c60fb88af1486 0x1d9a024c0490795 0x1d944fa879902da 0x171c4ea85388ecb) (w 0x115422c83f5068a 0x1e660288cb88ecf 0x32c24eac51f0ecd 0x304c63949f5835e)) (q (w 0x12c0414c739a7a 0x38b670487b099e3 0x1db271bc1dd0389 0x290459e417382e6) (w 0x9ec47b85291c73 0x9ec4d689949c77 0x115456e86a2935b 0x20043fa85db017e)))) (q (q (q (w 0x2b76232845d100a 0x1e6a4eac0bf13a9 0x1c0b28e3b0226 0x232c6d941658f62) (w 0x45459748cb8972 0x38fe03487f29c7b 0x28042eb8629095d 0xc141858529008a)) (q (w 0xc7c18d462991ee 0x12ec3704e41860e 0x390e56380068dc3 0x9ec6b74e458642) (w 0x1e14196887c9c8f 0x392623284730fea 0x2fba314c27b0c51 0x2644384e4b80ae))) (q (q (w 0xfc4725876c9c9b 0x81c18d4e4b800e 0x1c9c183431b9c82 0x1df4334878a9c83) (w 0x19a44134e4f8efe 0xd0a334c7bb0f46 0x1ffa413c35911ca 0x12cc51948e59c96)) (q (w 0x28ce25884af07ea 0x14c725c1730f09 0x2282728c15f19ce 0x11543fa4e5380c2) (w 0x395e22e84651cab 0x1dfa515ca2b0f61 0x315e04c80bf18ae 0x1dfc70688bd18b1)))))) (q (q (q (q (q (w 0x359a62cc099017e 0x37d43fb4d67841e 0x14c6b98a2a9c1b 0xa04148829302be) (w 0x396626f84ac9ae7 0x1ff43fb8cf70fe5 0x39c01580e299ef 0x2774542849c8057)) (q (w 0x38ea542c86b0de2 0x26454246298c52 0x11746a34e5b82a6 0x14c485876c9cbb) (w 0x303e3198c0e9217 0x1ec272fc17919cd 0x109c6684e619216 0x33464cb8417067e))) (q (q (w 0xc2c1838c071b6d 0x2d422cbc2110b2e 0x1fd43cd846501ea 0x37c26dbc6291002) (w 0x22ac288864d0692 0x11945a980af0152 0x1b943fd88010fea 0xd2435b4df18e02)) (q (w 0x2d4c45580af0152 0x398c319884e9cc7 0x12dc25a8a0f0dca 0x213e43587010a22) (w 0x2bc05483710d6d 0x213c41f8b531156 0x144425b84b50dca 0x208a427c86b0e02)))) (q (q (q (w 0x30cc507884f0c66 0x213e0a6802f126a 0x147c40287371705 0x1ff47228df107fa) (w 0x213c3fd88010fea 0x25ec314802f11ca 0x18a42958e611b6e 0x27543d446298fee)) (q (w 0x117423980f51c9e 0x1ccc60789dd1cb6 0x1d6c3348dc50e22 0x38fa334c14d126a) (w 0x2fc3c247378726 0x11cc44087330ece 0x18b437786ed08ba 0x12ec07a8737093e))) (q (q (w 0x20043cd87fd0a3e 0x18b629585970ff6 0x1e8c3d489d50f49 0x117423980f50efa) (w 0x1ccc6fa89dd1cb6 0x165c316875b0e22 0x23942cb86690a56 0x165e29586291cc2)) (q (w 0x24d4316ca0f19f5 0x184c56e4669829a 0x19a42398cfb0f0a 0x239449a875b0e66) (w 0xc02334ce61029a 0x1bec186875714fe 0xc0625c85111196 0x1cd41a2819d1105))))) (q (q (q (q (w 0x2fc2e184590586 0x39243c28263065a 0x176c180845d08e6 0x1ff4722851f100a) (w 0xdaa180c7fb1002 0x116420b833f00d2 0x18b422e8e4d08aa 0x18a473088e50602)) (q (w 0xc062cb86690416 0xc042cbc52b12f5 0xc043198e3a8603 0x3682180c7f711ca) (w 0xc04003462987fa 0x14a43198e388603 0x19a613d830b041a 0x1e1a376ccb50fc1))) (q (q (w 0x1cde3ce87b31cbe 0x1d9e5698e630f65 0x1df63f08a090f61 0x2f443d1c0c518b1) (w 0xd4422247a988e6 0xd465a9883f088e 0x12dc1a8809917a1 0xbc43589dd0dca)) (q (w 0x1f121a8c7f508ca 0x1fc404c80c51412 0x1ea4507863317a2 0xd44472886b0cae) (w 0x1d9a1a8c3010dda 0x1d9e01787c100d2 0x195c731832f0fd9 0x12dc25a886b0dca)))) (q (q (q (w 0x1b94017876713ba 0x277425b84b510d6 0x1eec19787e68ecf 0x21ac32b80650ece) (w 0x397c3c8476788ca 0x1d9c3fa47a98f7a 0x1df604c877c8ecf 0x1943be806919a1)) (q (w 0xd4418086ed0ece 0x1d9e43c8e1286a3 0x140e3fe85030f61 0x1fd423288a30c59) (w 0x212452187c48efb 0x228c31688e48fdb 0x397c3f6462d8602 0x27844df47ed9c22))) (q (q (w 0x1ea63d487a4907f 0x36345428105107e 0x251241fc86b0de2 0x142c41f84b90fda) (w 0x1ea23f6c62f0cb2 0x2a14082873713c2 0x1cde43586f11b1a 0x98c3f086330fd9)) (q (w 0x1e8c72b86a307ea 0x195c472877d08e6 0xc0445187c910d6 0x38bc402462d8c5a) (w 0x1cda3d4c4650efb 0x1e8c72b83f500d2 0x11cc65a886b0cae 0x1fd43be88050972)))))))) (q (q (q (q (q (q (q (w 0x18b431987e10f52 0x25ea316c30111ca 0x1e8c72b86a30b9e 0x1fd4239886b0cae) (w 0x228c3168a0f08ca 0x18cc402830106a2 0x15460a473791ca 0x1d9a3d1c0690efb)) (q (w 0x95c4fa4767996a 0x41425c8e5a8f53 0x1946f1877f1c22 0x1d9c23284730fea) (w 0x1a402a87a3196a 0x1ea445c86330336 0x23941a8862d0e6e 0x902180c0070602))) (q (q (w 0x1fda1a8c257035e 0x1145f243018602 0x1e6c2598dc08c5b 0x1cde50689dd1606) (w 0x1d9e49a890b000d 0xc640cd87a9000d 0xc345ad879b063a 0x147c39b87671976)) (q (w 0x20043fd88e50ffa 0x1d9e1d68be48e6f 0xc0439b8ce5000d 0xb0a39bc8010bb6) (w 0x1cd4196888112da 0x1ff428f85c11606 0x1c67287358ff6 0x116422a834507ea)))) (q (q (q (w 0x11cc3fa8785017e 0x176c39b845d08ca 0x1cde1808801100a 0x257419681db05c9) (w 0x1c31683068eff 0x239431987368c5b 0x147c65187fc8e6f 0x12b425783f51606)) (q (w 0x1e8e2ed89dd0966 0x1fea3f6cca30961 0x20143f08cb50f46 0xd144bd87348f47) (w 0x2fc72b845907ea 0x11cc3fa8785000e 0x176c3d1845d08ca 0x1cdc2958801100a))) (q (q (w 0x1cd647286330602 0x264239bce3b000d 0x21ac37284431396 0x228c3fa84650f47) (w 0x1c1d4877c907f 0x272c3f9477d996a 0x1fd43be87a2909f 0x1fd4232883f0e6e)) (q (w 0x12bc1fa84110e6e 0x1df61808735095a 0x315c29484d91499 0x104422a87ed018a) (w 0x119423986570fea 0x1cdc4ee886b08ba 0x1df425983010e6a 0xc0439b86ec8603))))) (q (q (q (q (w 0xec47286330e6a 0x13243cd4301800e 0x394449a4735900a 0x201425c886e8efb) (w 0x1a3d1c8010fee 0x3944003477d8efa 0x248c3d187b08fdb 0x18cc3ad8a0b11e6)) (q (w 0x1fb447287f508ca 0x33423d1c3010efa 0x142c5fe800700ae 0x1e8c3f68e2d017e) (w 0x5923d1c6810602 0x596515827b119a 0x1fdc29485030bad 0x14142a88c748a07))) (q (q (w 0x213c3f985330886 0x140c2b780570a4a 0x2a4057864b0e16 0x1fdc3d8810502b2) (w 0x1c4447985b90fc2 0x1b44317866b0eb6 0x1fd4232802f0eba 0x140e3fd850b17fa)) (q (w 0x12741fa80571331 0x1ec40828cfb0972 0x282c49187e10fee 0x23940038503017e) (w 0x1fb42858bfd1c5a 0x1fb43e481650602 0x1a043d183010efa 0x140e34087ec82cb)))) (q (q (q (w 0x325c1868df91191 0x141617384150c5a 0x218c316c3a3165d 0x37540cd477d890a) (w 0x1a8c13a877d160e 0x377c4008505017e 0x2ff40038935008e 0x28ac0af8e2d0a16)) (q (w 0x2cac42745058a06 0xc3c698477d868a 0x75c2a882d31aca 0x1d0c2ed89db0bf6) (w 0x396440242d39b52 0x190c32686ab05a6 0x1df42238af5015e 0xbc3fa841508ca))) (q (q (w 0x1f84400875b11e6 0xb4c05f86a285a7 0x1fec06782a30f62 0x38b40238ddf126a) (w 0x14146b98a2b02be 0x5942818bfd000e 0x2932169c3010a16 0x12c426f83ad0a52)) (q (w 0x1df42214505895a 0x11943fa875b11e6 0x14141fa84110fea 0x38b40af80471bbe) (w 0x1c515850b17fa 0x594281893505a6 0x140c51588d70602 0x33e20b2c30102ca)))))) (q (q (q (q (q (w 0x26bc27542d38a3e 0x142c02a8bfc8a07 0x59418087ed000e 0x1e6c0b8876c82cb) (w 0x27b41dc894a8603 0x234c49185e50bc6 0x592282ca0b10fe 0x1aae40181658d02)) (q (w 0xaea3bec03d18dd 0x33f468a47a3852e 0xb0469782808fdb 0x15b43078197032a) (w 0x2f0420b89d08c1f 0x21be105830a907f 0x12a243cc11f17c9 0x12a21d1c9e50746))) (q (q (w 0x32ca441c9e5075a 0xfd44b748cb946a 0x235e1ce89cc919b 0x2732485c3a910f1) (w 0x2c94003496d873e 0x25b644583ab12da 0x1f224c8cdbd1b31 0x2d5c1a149d596e2)) (q (w 0x1a3453749e5939a 0x1f6a346c9af149a 0x46c55847698ed2 0x214e5e5885293eb) (w 0x28265118527175d 0x3940748299012d 0x290e47587cc812f 0x212440b8a4f1059)))) (q (q (q (w 0x2a1669b882c94ff 0x2c8a558c86d149d 0x27843de4ad38032 0x127256ec7b70f66) (w 0x198c57ac1c9020a 0x2b4c1b54663917a 0x20e245ec0c508b2 0x352c3dc4b23998e)) (q (w 0x1ec20b5c16b0f1a 0x5863cd878502c2 0x15dc52782ed1325 0x21cc4c086f10e9e) (w 0x162c65a89d710d6 0x366c3df478d8392 0xf7c3f24b579052 0x32d46e78d3296b7))) (q (q (w 0x26bc2794bc18392 0x2f965608527078e 0x303e19e833f09d5 0x286a60ac3f513c1) (w 0x14c00389e107ea 0x1fdc3fe8c270eda 0x18ec65a84b30fe6 0xdac2e78a569867)) (q (w 0xf1c1e18ac10afe 0x115422c842909d6 0x1a52bcc0f018a 0x5ec62bc0531aa6) (w 0x127407683e10eda 0x28241fa8a0b1246 0x1fdc3f987f914ae 0xb9c65a84b31866))))) (q (q (q (q (w 0x72431d8c0f09de 0x69c349823a9413 0xf1c2814a578392 0x2ac2281cac10a4e) (w 0x1fcc3d887fd020a 0x2ac60e48cb50966 0xfd43d8886d15e9 0x12cc55885031446)) (q (w 0x18ec5048c0f196a 0x29fa504c7f70392 0x293c3fe4ab190da 0x72465a8a0b1246) (w 0x1e361c9878c9867 0x28243f987ff0ffa 0x30cc3f94c598966 0x22f663188bc9867))) (q (q (w 0x5f40ae8ad311c5 0x1fda45ec0c5117a 0x315441248e398b2 0xc4c07d8bc09967) (w 0x34ce57a8adc9a2b 0x209269bcdb51061 0x28243ff4d4b87be 0x12cc68a879a9ae7)) (q (w 0x366660e8b3a9b1b 0x2dfc1b78b5f0cfa 0x178c56087cd0ff6 0x187c30e85890b22) (w 0x24142b785b90966 0x32d43ad87111416 0x2a645384d9b8392 0x2a8a54cc1c91552)))) (q (q (q (w 0xb1c52180b91bfa 0x19f46cc864e9547 0x38842fe84230d7e 0x1fec2a583d91546) (w 0x1f345bf836f1532 0x12cc6cd830f0622 0x238c3f9856f0b72 0x21cc3a18a0b1246)) (q (w 0x32d4504875b0e22 0x5f427184e11ae6 0x22f2551c1c91b1a 0xb9c0be8aa3021a) (w 0x1ec2086cd8d1412 0x2a8e5e088bd820a 0x2f061a2851d145d 0x1fec1fa8453149a))) (q (q (w 0x4343d88a9915ea 0x35cc6c684e109c6 0x282c49188e30966 0x32d4504875b0e22) (w 0x28245fd88030392 0xb2c0d182b0821b 0x43608687f68347 0x2a845f28b7f0a05)) (q (w 0x1c9a471c10d18b2 0x30943ff4aa19aa6 0x1614550817b184b 0x1274076849b0716) (w 0x282c4918a2307ea 0x13ac1e381c9196a 0x31642598a230852 0x238c31c8c0f09de))))))) (q (q (q (q (q (q (w 0x2ffa62cca09021a 0x288c25983f515ea 0x18e46078c590fe6 0x32d44718a0b1246) (w 0x238e0e4810d1412 0x293a086c6390219 0x23c2470c99311c2 0x32043df48f191b6)) (q (w 0x20240868d4a97ff 0x43650488e31052 0x12cc5f28a851561 0x238e0e4810d196a) (w 0x27844918a991091 0xfd431c81c91416 0x238c27084e3156e 0x20b440b8cb50966))) (q (q (w 0x20e2471ca09021a 0x205c4718a8587be 0x238e504810d109a 0xfd454cc86d16c1) (w 0x12cc63187ad1446 0x434471882d196a 0x2bac0034ab18392 0x2f042294aeb80a6)) (q (w 0x29fc1fa838b14de 0x1f140828af51492 0x1c441f1877b15d6 0x2144505875b1246) (w 0x205c4168cb50966 0x18e40e48843109a 0x238c5048ab116fe 0x213440b8a85021a)))) (q (q (q (w 0x144c086ca09021a 0x5740768c328ef7 0x30ca471c1790172 0x12cc4718a09917a) (w 0x10bc247850309de 0x1fdc086877b181e 0x29fe667883291c7 0x238e3bd8c6111c5)) (q (w 0x282461981791615 0x14a452689b70fee 0xb144a94a09891e 0x4400b8e2901c6) (w 0x265c00385cf00d6 0x16140ae803d026e 0xb9c05c81790afe 0x14e2035c42f091e))) (q (q (w 0x21f41e787cd054a 0x248c38882631492 0x282c3ad88fd058e 0x1ec43fd81050a0a) (w 0x32d455183110ff2 0x161428e81ed0392 0x1fcc03588030afe 0xf0c1e3845d0966)) (q (w 0x28243fb842f091e 0x13ac60784ef0966 0x238c3bd810d085e 0x1ef2035c77b18c2) (w 0x7b42c2410d9522 0x1e4c0b487be854b 0x14160e489dd07be 0x27aa3bdcb571089))))) (q (q (q (q (w 0x3054526487d8726 0x2012471c8490a52 0x2d843d2406b80d6 0x28260e48cb513c2) (w 0x2a4622a80c5175d 0x32d450589231411 0x2643cf4a098392 0x293c1fa87bd08aa)) (q (w 0x282c4918d491412 0x72465a886b0cae 0x22a61af88a88f3f 0x1e42504c63500d5) (w 0x1c044188847140a 0x1e460e4886b13c2 0x1fdc502c9e10ff9 0x18cc0354aa38966))) (q (q (w 0x1e9c1ef87a09563 0x282c4918a4f01f6 0x38ca07dc1c9196a 0x3ec3fe47a795d2) (w 0x282425987f30fee 0x278469b40fb9562 0x139c55b83f50966 0x1fdc65a87f309d2)) (q (w 0x1ac07d8ab11412 0x32d455187f281f7 0x3ec2948a9107ea 0x23143dc40fb85ce) (w 0x28ac49188310f42 0x72465a879f1416 0x231651587f88f3f 0x2ac4659879f0fe5)))) (q (q (q (w 0x1e7e07d8a090966 0x20c46a18a490f71 0x115405f8bae9457 0x32d46994a4987ea) (w 0x2fc2948bae9523 0x2a441fa8455156e 0x248c3808a2b10b2 0xb9c65a8a0b10d6)) (q (w 0x2bd408648598392 0x12cc42c410d8392 0x216603584e709d2 0x2adc1fa886d0219) (w 0x139c2748cb50966 0x2924716410d8392 0x282c4918a2b1522 0x14a40e482e7196a))) (q (q (w 0x12cc42c87f3021a 0x1e7c07d8a0900d6 0x28245588cb31562 0x4363118ac081f7) (w 0x2092273c4e50ff1 0xcf427644e98c6a 0x188e1ef8c4689db 0x31c576479f8fe6)) (q (w 0x32d454c87a090b3 0x288c1fa86350392 0x18d427647a18966 0x3ec035810d0f42) (w 0x1ac274806b09ce 0x1fe207dc06b0f3e 0x18c407d410d9c96 0x6c0e1406b80d6)))))) (q (q (q (q (q (w 0x3ee1ae8abf08b2 0x2ac45fd44e78a4e 0x2782035c06b0a26 0x9ec51344e99146) (w 0x1f4450544ed9402 0x1fcc3fe879b0f62 0x18ec27747a18392 0x1ffc3a887fc8fa3)) (q (w 0x385a3a8c1c9100a 0x1eb442487c51b16 0x3d44704849902e 0x1ffc3fe879b0f62) (w 0x1fca424c8490fe6 0x27843d2486d9366 0x248c24e80f50f3a 0x7244538add1416))) (q (q (w 0xc3448a8c4c8f3b 0x1e9c5748c2d0ea2 0x12cc61687a08f4b 0x35bc49a88488f43) (w 0x9ec003890d061a 0x1f843d287a115fa 0x145c259806b0fa2 0x31323d2c4ef0a26)) (q (w 0x248c186849d01da 0x7246168a0b0ea2 0x1d4467e8cb88ea3 0x10400347518a52) (w 0x1fb439b8a01167a 0xfd43a887a104f6 0x318c3d285291446 0x12cc03587d10fc2)))) (q (q (q (w 0x10627785130a2e 0x1e6c0b68c6b0ed9 0x10602081610f0a 0x2e40ae8ad31229) (w 0x13ba3a8c4810302 0x1d646f647a58a2e 0x14f445947598392 0x9ec05f82c508b2)) (q (w 0x13bc3a884810f42 0x1e7467e893c8a7b 0x14f42948a2307ea 0x1d442408c630f4a) (w 0x13bc03587e10082 0x176452540418966 0x282c4f889e11306 0x1ac3f0453d8726))) (q (q (w 0x1e762148a508ea3 0x1e864ca89bd1359 0x8443d2cad3000d 0xf1c1e187510b0a) (w 0x13bc5f2879d09e6 0x13bc289804118c6 0x72429e40418fee 0x14f647682ae89e7)) (q (w 0x35643fd8a570f99 0x13bc31c80408f3b 0x2ba4720876a8083 0x10bc31b848e89df) (w 0x5ec27787a7981e 0x4cc09e806b02f2 0x307a277c0410c76 0x2b0c00347d184f2))))) (q (q (q (q (w 0x1dac563884990ae 0x5456148a3831e 0x390c3768b6a9167 0x12cc45181851166) (w 0x18ec09e815f00d6 0x1bb631b84ef0082 0x7243e48243174d 0x81c4f38c9e9147)) (q (w 0x7b413c88a31092 0x63c3b58307060a 0x18ec099813d00d6 0x63e27789350082) (w 0x320c3f983f50f21 0x6143f0830504f6 0x57c03584b3031e 0x18ec31b8133027a))) (q (q (w 0x1bb427789350082 0x72434941338fee 0x1e9c0c28c36831f 0x4ce020863b0266) (w 0xc12277c09f1599 0x30da349c3070fa2 0x35fc00346ed8c76 0x2fdc1628ae3017e)) (q (w 0x1a3b5c27b037a 0xc640cd81b31962 0x96402d8e43063a 0x1e4602087510dda) (w 0x101a3d3c10f18ad 0x12c10a47d188da 0xfd43a0404b808e 0x1d060e4845508b2)))) (q (q (q (w 0x277404c884988ba 0x1fcc3fe8db90726 0x24d431d84b30ff2 0x4cc37687510f4e) (w 0x1bb60e487910082 0x228e0e080c71329 0x238644f891f161d 0x30e2376c6ed0fed)) (q (w 0x10409987f30f4e 0x36cc1868d568f4f 0x116c20c85e301b2 0xf5c1a2840708a6) (w 0xf6c1e880ed011a 0x241436883f5149e 0x282c3ae89e11246 0x201440187fd0726))) (q (q (w 0x30c43d38bfd1c5a 0x16e4259843b1232 0x1ac31d87e10fe6 0x10409987910dda) (w 0x243c50341338392 0x9ec45188e10276 0x1043c887e10266 0x4ce31b87f700d6)) (q (w 0x19a633487ed11bd 0x19a43f988a71409 0x1ac25987e11856 0x26bc52683f50082) (w 0x1fa2334c1330a52 0x1fca274c7e309d2 0x13a42768919140a 0x12cc52683f50cd2)))))))))) (q (q (q (q (q (q (w 0x4cc29489af00d6 0x13a64f088308267 0x4ca276c9b70c0d 0x43c4a841338c6e) (w 0x4ce09987f68c0f 0x13842718cff156d 0xc144918a548cd3 0x7243ac830d1416)) (q (w 0xfd425985cf140a 0x6cc5bc8ac68ddb 0x2dfc1ae8abf174a 0x30b455b86ed0a26) (w 0x138c270876b0a26 0x144e48c86ec8367 0x228c0038113121d 0x6cc33485cf0a26))) (q (q (w 0x33fc07d8b7e8a27 0x238207dc5130366 0x3ec4518a0112be 0x13cc3ff40fb8a26) (w 0x13ce40287fd0367 0x4cc3f080fb0c79 0x36d207dc06b0082 0x2d6c3f5451393c2)) (q (w 0x25644c946698fc6 0x20e4418883310fa 0xf8464387768ddb 0x94075476b87be) (w 0x1dac376477785c2 0x12cc50d8e43061a 0x66a3b5c51d0c72 0x80430585650542)))) (q (q (q (w 0xc0c1b388b1026e 0x17242e78e43060a 0x159468f80068f23 0xc2c0cd820b0e5a) (w 0x1e4409d8319063a 0x1dac3f9472d8b9e 0x1dae31c86690e5a 0x1dba3c8c3671161)) (q (w 0x66c3768b9704aa 0x390c186831d05f2 0x18242ea87f30f22 0x2c4428e876b0c06) (w 0x12cc31c86690e5a 0x1c863908d368e5b 0x1dae1b381bf0a8d 0x390c18e8c9d0335))) (q (q (w 0x19a439685eb0ed6 0x3ec31c813300d6 0x237c183472d8082 0x320c02989b28edf) (w 0x24342e5861105c2 0xb86588819b042a 0x1dbc1708207000d 0x14ec3f98a1b11c2)) (q (w 0x18e4396866908a6 0x3ec03581330082 0x1c7467c87fc85c3 0x57c3fc85110df6) (w 0x44c183843703da 0x72422e851d000e 0x2c4431c84b30fe6 0x2a3457c83c9090e))))) (q (q (q (q (w 0x3ec31c866905c2 0xb8603581330082 0x20e229dc8df0609 0x38b4288471d94fe) (w 0x1ff41c985730e3a 0x1bbc37489810df6 0x724076810f093a 0xc240f687208dd3)) (q (w 0x117424387f30dd2 0xfd42e7853b15a6 0x18e428e866905c2 0x1ac099804101f6) (w 0x293c6da42e18966 0x14745fa86ec8a77 0xb8418684b30fe6 0xb8607d81330c72))) (q (q (w 0x43c626817b12f9 0x1bb646f8e408dd3 0x320c2e6859b0c21 0x1bb4334459b8aca) (w 0x2e942a345cd8c72 0x17362e6800506ce 0x1bb6003805312f9 0xc2c2cd877700f1)) (q (w 0x17ac003819b007a 0x66a2cdc31d0dda 0xc742f5859b146e 0x2e942b285428b37) (w 0x166c00283670336 0x4ec09f831d027a 0x18e433485eb0b9a 0x1efc45d87928b37)))) (q (q (q (w 0xf7c2e6c1c90fb6 0x1fe428887050cd6 0x237c21b815f0ddb 0x117448c87f30bd6) (w 0x1ba40e4848711c2 0x144446c853a8dd3 0x3b408787f91c5a 0x14ee0e4845d0fe6)) (q (w 0x7b45d98695046d 0x57c0bd830710aa 0x10dc0af86ed0392 0x24643e487f30a76) (w 0x18e425986e91146 0x121c22e85eb0792 0x187459144378392 0x67411c868f120a))) (q (q (w 0x21542b285d90a86 0x26dc029819b0ba2 0x17ac0ae8007089e 0x264c3fe444f8f92) (w 0x19ac48288050b9a 0x38b428887050dfa 0x117448c844f0ff2 0x2762227c1c9090e)) (q (w 0x150a276c27b09da 0xd9c0cd85650372 0xc7409e84ed089e 0x166c21b830d0276) (w 0x26bc27586690bd6 0x3ec31c872d05c2 0x4cc020806b0966 0x229c27940fb8fee)))))) (q (q (w 0x390c3f687f31ae2 0x3ec29487e10966 0xb8603580410266 0x18744238b5f1089) (w 0x27841b781cb0c3e 0x238c5bf819b120a 0x28046168a0b0eb2 0xc3418c831d12be)) (q (w 0x26bc52683f50966 0x1fca0e5c1c90a52 0x12cc170893509e6 0x3ec3f081cb1ae2) (w 0x72e020806b0266 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,59485062437019035034756677438475403335),(9,126455515504777),(14,119310837670039),(21,455612715245090992391564951686),(22,60452784991338113027678348),(32,76171292748756839694975132),(36,8707854107422429126795),(37,8633859946850014077069),(40,118209916428351),(53,8966113035201688485947),(60,113261375897744),(61,12618009843415447429145),(75,65289816399338940839149704),(125,623995230677489926792181113038),(131,1824007880823758854),(132,103912170799132),(134,123155504037921),(144,837756402579759239),(153,623995230935757854622996947150),(169,3468267126628559306774),(176,86871888822305),(178,74961887142613322434355294),(181,1008893188151312417),(185,79171347030041),(199,2482238),(201,222104838832168),(209,93696215596104448922165270),(217,601711399254039645522615722046),(225,8523413684433464967302),(228,95),(229,41875712506516145165907579272989098075),(253,13355924648406880313355),(254,17531121683048928624328710),(257,73448995856160252103032966),(276,130304208887976),(280,8892389092256384262289),(286,12215263399),(309,93694038682141518159069203),(311,17531416866987303042629638),(312,3501628076212217737214886807221999398434365466),(330,134702188298408),(338,129758144315435),(360,299606879753503323454850826265),(361,109412029908202684592807978),(362,4427475311459307946008),(376,1414163272303001642),(377,1414163272303001626),(378,1414163272302936090),(379,1414162721943142426),(384,85771571437601),(397,9334894775043940892811),(401,1139514621117661341),(405,1040423333815083071),(406,12416393279),(407,1288079525166710815),(409,11437373169657520209951),(413,25995004526041467670028294),(424,1085468127255675049),(426,6937391252185562137352696987500616),(447,1094502817254269082),(465,8634067138824709456011),(472,8634062630277010899082),(473,1053962173465329862),(482,129207784546474),(489,1914089222441615402),(505,3542153207406987378704),(515,34457559077345613054541842),(516,6937420966373282454330931436748870),(533,133605831123122),(536,133605831155925),(574,1013431426891849943),(577,27808651527896491276943423),(582,9150634522432981614804),(588,111829881506892948152139803),(594,66800641758581733673123996),(597,8117553796212875042955),(614,37480131907821365445066780),(619,1139531116342476954),(621,1139539913039519898),(627,601709892007965830849303593134),(628,579423641773645631237808316478),(630,75264598406563866084860087),(631,2914833287466285522969),(632,1094495120471548054),(634,76170591763467142023053466),(635,4612208489316584243260),(636,7140032177226189398194071995605024),(637,120960977158283),(638,1288082823433150489),(639,34760233285634986286137366),(640,856689267197407851383156326406),(641,623995230714383416589069009102),(642,594258977035104407958980255806),(643,26599578080272879938953242),(644,3357663239874520809503),(649,594281944596512719256953675838),(652,136351858401432),(670,767579347911589327843856146454),(682,37783396483989687744757812),(683,1080987068086222902),(685,1010267275345448851108805279782),(686,8338468814851498491950),(714,33853944816841031007174696),(715,133056679428235),(720,1058458625931436205),(747,1094498968896454834),(755,36272091640008665385730100),(756,931043344219167655751412547668),(757,1121529913046163637),(758,1139544311555612853),(759,9298262511619103187123),(770,9298253512116429856951),(771,968376734893449369),(775,41210976806738123073608851340905463958),(784,9150688574425945243852),(785,16979337295),(788,111829881547431942942285874),(790,8080597252170094690443),(791,28991799358),(799,213856219643910),(800,1040432681274564746),(801,216055242899462),(802,218254266155014),(803,213308745809960),(804,34456525915544702910005266),(805,222652312666118),(806,224851335921670),(807,224853617901608),(808,1094503917571063974),(809,1896072624640409638),(810,1400676665629884454),(811,3514655),(812,3547451),(813,13872496542762007986201),(814,3350807),(815,3350811),(816,3383583),(817,27808651527885493341773846),(819,23879015370797896138219546),(820,1080987069697179706),(821,3547423),(826,3318049),(827,216057524879400),(828,218256548134952),(829,3187043),(830,213310893555784),(831,3187015),(832,1269894),(835,3350823),(836,17531343052985563827470346),(838,623996742166846378499186073800),(841,8965964399368870363290),(843,3547439),(845,168778524885032),(846,7626493056676983223126425174900808),(848,9150666051479267631279),(849,8486326530506415587462),(850,3449143),(851,129207784136843),(852,3547447),(853,9150620989088540139614),(854,3121467),(855,423371354281492506),(856,13872496542762679066649),(857,10551929453568162258970),(858,3468267139824309649430),(859,3099395317538511470598),(860,222108463186019),(861,3285347),(862,222656742391880),(863,224306009833544),(864,94905289007684416478355482),(869,3383631),(870,2842959),(872,3481935),(873,3514703),(875,27506272503542194532073478),(876,3187027),(878,3383639),(880,284755528844466903997535723542),(882,3514711),(885,123709622419609),(888,3514715),(890,1085496717980950733),(892,1090000867430719627),(896,3514721),(897,986403780672577675),(899,396364600662482975),(900,1824024375511933004),(903,3023207),(904,3449191),(905,109411771653779054783848495),(911,17833685210871661313736710),(913,8966203116541158547657),(914,940872213068901052624216424520),(915,1400966),(917,3481969),(919,128658296430691),(920,3416435),(921,3449203),(922,138548934877277),(923,623996742166801316111747072134),(926,129207314800733),(928,65289927034732198289334346),(930,123709890977992),(931,3449209),(932,1843320),(933,409871001766641726),(934,11585118278274758623261),(936,8966113035201688486074),(937,423371354281426970),(938,36573843375985812415176729),(939,3383667),(941,28186492990),(942,28454928446),(943,34760417753075723381891134),(944,102266997989527),(945,9298240005716868702286),(946,711654513233231905),(947,73148683042805687247913099),(948,1080977172481572918),(949,1040455773166362759),(952,58491143595840572172175143682689450016),(953,1008893188419747873),(954,8633724794875492786192),(957,7018308004812538888719964559761467),(958,986391685037809803),(959,9150427335406289895487),(964,963870386016215063),(966,37783101309053563839307835),(968,1044962121572802695),(972,968374535937318975),(974,1035927980456927274),(975,16980230241),(976,601708380297284471357550477462),(977,6973693518111768363158),(978,14497276042),(980,1085468127255666827),(981,6369300612288459074867893543829551),(995,500184299868538469886584078382),(1000,2454453841690544221455374980022290),(1014,76171477315281164759916679),(1039,8855401009271242760281),(1043,76472638732920062094139546),(1053,931005871798913197877985361976),(1055,8929206034605582499975),(1060,64985297241889630476427338),(1063,126458200178759),(1065,73450766923757856256327884),(1066,131951059410991),(1067,118207768879242),(1068,972895730502393991),(1069,783720354011021446),(1070,8264979067335235330075),(1071,1094503917638443206),(1072,1237130),(1073,119311441690777),(1074,463922442357047343),(1075,13872496542763753201752),(1076,2892063),(1077,28723363902),(1078,16107815056),(1079,842270998598467723),(1080,423372451981025302),(1081,27716730942),(1082,36574286196931022201487422),(1083,3088695),(1084,8929210537655118815371),(1085,1080950781651984414),(1086,109412398870107956041179215),(1087,4464634535077439062072),(1088,3481959),(1089,8117553796213143863435),(1090,102815545680027),(1091,1058466873409683663),(1092,13893189703),(1093,127008023109834),(1094,9150666051479267770566),(1095,1094495670428688586),(1096,1663110),(1097,129758144094347),(1098,8707854111270720045196),(1099,120960977592459),(1100,129758144315531),(1101,129758144356491),(1102,76171477315286115515064503),(1103,1094478076094898346),(1104,9664602209),(1106,10603716663),(1107,12215107647),(1108,968386083560824967),(1109,12618090910408166268998),(1110,1040440377856114857),(1111,1360145915297792047),(1113,127008090284167),(1114,14020088512500382261301),(1115,4237642543515028428393852329292736487647207468),(1116,1085496714558021771),(1118,86867525984283),(1119,100617260548231),(1120,88521223381088),(1121,121504357154906),(1122,123155906789409),(1123,1044962122311065775),(1124,103914385932346),(1125,8929264587446643253417),(1126,13651540942794041221170),(1127,968361891486449817),(1128,11745353862),(1129,4464580491881910616120),(1130,55314591967526261657600136),(1131,8302021240799134081227),(1133,3416379),(1134,2580767),(1135,102814874558598),(1136,1094478076094898310),(1138,16107225185),(1139,3481903),(1140,13892837510),(1141,136349642858551),(1143,120407194820742),(1144,1032515439619671655611281924127),(1145,3449175),(1146,2810143),(1147,8966176068551893532811),(1148,3088727),(1149,299616249703458678613349761050),(1150,423370803921633306),(1151,1040432131183337622),(1152,9664602191),(1153,9150593984536427307062),(1154,3416445),(1155,102816082649247),(1156,990912328437547147),(1157,8929210537655454359691),(1158,103366643826827),(1160,102816082649222),(1161,1302606),(1162,102815008776326),(1163,8670811988390934077609),(1164,12215238719),(1165,12214452287),(1166,1062978718233223343),(1168,1094504467595583658),(1169,3416411),(1170,1085494517078286505),(1171,14832607381),(1172,7637843854910089724038),(1173,990912328639307915),(1174,1044962120432017583),(1175,8929260079443331440723),(1176,15100354663),(1177,133055537406035),(1178,11678236735),(1179,13208413754460270542886),(1180,8929278060856559296542),(1181,8634085096041432768608),(1183,66196252509633430609363084),(1184,1085495067303870637),(1185,63145794036037720617211347521329856569),(1186,1135030266030686301),(1187,1058456975791464618),(1188,129206173802669),(1189,36573880323514957748928556),(1190,120410080493651),(1191,716158662750707862),(1192,968361341596418201),(1193,136351858475181),(1194,9298154412583192723617),(1195,8486484158686758821927),(1197,1135043461982617789),(1198,102816753819802),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1202,13872496542212319518776),(1203,108202661326189092844003375),(1204,9298275992726473170974),(1205,11142315339769518088230),(1206,1058472921126330575),(1207,13651153631026661179442),(1208,36573843357957120254591001),(1209,3984978645767281836079),(1210,990912328639144095),(1211,14020088509751603503133),(1212,129207783759915),(1213,15772434571),(1214,131956429406352),(1215,118211393175753),(1216,3481963),(1217,3416427),(1218,3948026603128125538351),(1219,186372858675272),(1220,9298248997517256466510),(1221,1695903),(1222,1058466323049865370),(1223,13892837422),(1224,7896026205551489114135),(1225,14020088508102268911676),(1226,1094477526070509718),(1227,1035946125889749142),(1228,8486470663288824971398),(1229,13557612622),(1230,1094477526070542490),(1231,977398780709625990),(1232,972895730905194646),(1233,1013428127551529110),(1234,118211594494102),(1235,16106774545),(1236,85770296074299),(1237,1094495120404332698),(1239,133605831188693),(1240,1058469622188712090),(1241,16107307087),(1242,121510599164104),(1244,1094498968963555482),(1245,1058469622188753101),(1247,639006),(1248,129207314800838),(1249,1013430326775750810),(1250,1080963428250878096),(1251,123701299994653),(1252,123703179255923),(1253,126458199138375),(1254,123709622509772),(1255,118209782145162),(1256,968389382498336903),(1257,968389382498336906),(1258,1058448728715903022),(1259,28454928443),(1261,37783396492988639521259576),(1262,3579091739248066805792),(1263,3468402267056396288026),(1264,3948017612972844769342),(1265,27506161805062804009533446),(1266,73450545562828421784527052),(1267,1135037413930541228),(1268,7505387856700126030729720984199195),(1269,13356005721448725102666),(1270,12765709902292852490266),(1271,1824026575072108616),(1272,37783212016547850399481918),(1273,64987548258139110620332170),(1274,1058466873409265803),(1275,1040449725517127830),(1276,1053937981860438171),(1277,1013413832088191132),(1278,7637843854910693818512),(1279,29319845736440270149648410),(1280,1099011914909311159),(1281,1085494518957400233),(1283,8633918497494601515146),(1285,27918057534),(1286,37782510954694209008042013),(1287,4612122917624927993888),(1288,4612208495364099768382),(1289,55616491349509745386070151),(1290,1855551773738893372),(1291,91282533493058972573630511),(1292,129206509461638),(1293,118761685926023),(1294,129207314800775),(1295,1013430876934185105),(1296,123623216985053249566662666),(1297,8486475169637500305608),(1298,1035945575932575944),(1300,73450729886136926427553966),(1302,26297235985448724523532298),(1303,13208413754460270772294),(1304,824256049930616982),(1305,4442347877522810263375779480207382),(1306,1040455771153162409),(1308,1121529913046130869),(1309,73450914556265487358607560),(1310,8560329705974331457736),(1311,1040455772629491847),(1312,8966135536155247419546),(1313,136351656902713),(1314,1058472370632253645),(1315,8671005660219757420744),(1318,9298276039463033012434),(1319,12765628834750780792858),(1321,8707921672962785788108),(1323,463904850170994730),(1324,104576695564619044209549341),(1325,544757696257672149703024877708),(1326,195164521971718),(1327,128654538801323),(1328,8458366497383650343857979038072858),(1329,120960976576539),(1330,1040449725516931207),(1331,8929210537654111912075),(1332,1053955572166901857),(1333,1094503917638443174),(1334,7708172398800109287982643586490397),(1335,9298240006267967611082),(1336,76171292834334579537576138),(1337,9298240006267967471818),(1338,1288077325875019807),(1339,225331384385924658206408327174),(1340,198467486580808),(1341,129207382008015),(1342,37783101318056363772248104),(1344,120960976511003),(1345,623994928667413969166757707983),(1346,1135030259722100815),(1347,12765709898993713274909),(1348,3039579),(1349,544757697290793403921059741836),(1350,14430126215),(1351,981897978128900186),(1353,931039717331005828323848421448),(1354,972895731106177177),(1355,139103053611165),(1357,114852565094406983399596124),(1358,8929206035155875692742),(1359,1666456668710273139),(1360,94018982895770),(1362,824258249557745814),(1363,1040455773166428295),(1364,76171477315286115515269330),(1365,1094504467595583690),(1366,972895730301067417),(1367,1044962121573015718),(1369,1058466873409249419),(1370,1378133375638200343),(1372,13825605729),(1373,1058466873409495179),(1374,70124486732194071539032209),(1375,127008761258150),(1377,1040450275608019079),(1378,1089973926376063130),(1379,846779546028187787),(1380,1058449279075721355),(1381,8929282601297611768013),(1382,355810211233259542),(1383,123709823385689),(1384,1845914700889494800027447644577810),(1385,14497276039),(1386,1013430876867133593),(1387,8929264583050610270409),(1388,1094478076094898315),(1389,118761684885527),(1391,120960977158219),(1392,73148646149317541103878282),(1393,1094477526137757862),(1394,139100906021032),(1395,121510733349021),(1396,1040450275608092807),(1399,8560329705972183711912),(1400,1089973376687325334),(1401,8929264565456209174663),(1403,1085496717980852429),(1404,136903762043084),(1405,71032730754029767500349595),(1406,1040450275608289415),(1407,8929215044004330766538),(1408,8929070911221921120426),(1409,4280162592940142247998),(1410,134706416558269),(1411,65288746528717261354746001),(1412,968374537145278527),(1413,87971601760283),(1414,118211594469399),(1415,1094478076094898330),(1417,9003105606939157643476),(1418,129206509478086),(1419,124829228345221518832894039),(1420,13893156939),(1421,1044962122311327951),(1422,1058466323519676623),(1423,1040451924875927757),(1424,8670987639222433071242),(1426,118761685901447),(1427,13892722822),(1428,1695889),(1429,120410416398475),(1430,127008090284239),(1431,986399382491603098),(1432,129207784521867),(1433,129207784562827),(1434,127007486197961),(1435,1058472920723677391),(1436,14020088512500852293692),(1437,13208413748962376736809),(1438,9298276039463032750258),(1439,121510599155912),(1440,127006881923177),(1441,7707625170669437038695704552898632),(1442,7707625170669437061222499319775321),(1443,1117015867454570701),(1444,1040455772629557383),(1445,133055538471123),(1446,9150666051479267909830),(1447,1544798451580682290),(1448,284755528844466903997535723546),(1449,12618090910408166268950),(1450,8929061901823173116039),(1452,972895731106570441),(1454,1117024664621359281),(1455,37783396502006285545832488),(1457,74962367014719950362837190),(1458,11208417418),(1459,972895730904776839),(1460,1058448728715903115),(1462,1013428126947156118),(1463,76171219020335035855536300),(1464,1058448728716075162),(1465,1094503917571096746),(1466,14020088505352482938909),(1467,851283145454321821),(1468,103916399558813),(1469,1842004685268148230),(1470,1824007878944710662),(1471,123709890822301),(1472,102816485294234),(1473,13651153631026661310546),(1474,1139531114798727325),(1475,1058449279075868826),(1476,1094503917571219669),(1477,12617969311018801094687),(1478,1044962122311000233),(1479,1544801199621603384),(1480,240188780772735502628699062304),(1481,71032730812578761746538634),(1482,128108541165735),(1483,1040428282691272873),(1484,10552240221735673397279),(1485,76473081472792229632860314),(1486,9187446931491174793366),(1487,968374536943951935),(1488,8523382168583801094294),(1489,1896072624640639014),(1490,972895730300936330),(1492,1135011021960085660),(1493,1135011021960126620),(1494,1089990971020722311),(1495,1094498968359354550),(1496,14020088509751536091181),(1498,1094498968963571890),(1499,1094498968963571893),(1500,8966135553749580988598),(1501,8929066404873044705419),(1502,1094495120403939478),(1503,1040432681274695830),(1504,13208891183300980121703),(1505,1135039063399309484),(1506,8670879544034477555811),(1507,1040455773166624934),(1508,1612398074918617126),(1509,1040449725651321031),(1510,69823804979453883109982342),(1511,1666447868322136114),(1512,73148498426729119146492038),(1513,31131758528153741401669642),(1514,1878064824006098994),(1515,3468267135425726201894),(1516,11437499272096421175334),(1517,128107534688406),(1518,76171182131347190535766170),(1519,76171182131347188388020378),(1520,8929260061856581927062),(1521,15503999111),(1523,133055739773139),(1524,11585118260682304167978),(1525,30829600828698431366184966),(1526,1035947225669755014),(1527,13825351777),(1528,15034073201),(1529,15033311311),(1530,16106922063),(1531,968374537145409671),(1532,7563957791726800871560),(1533,16107962574),(1534,123155906691105),(1535,8855491084563197567006),(1536,1080987069696950302),(1537,842261101920100502),(1538,106390084249006641569333277),(1539,1085496717980573866),(1540,8264934055531237351455),(1541,1080977170870575134),(1542,164378196393990),(1543,1135030266232520905),(1544,121510666354899),(1545,96768768688283),(1547,846779545692659851),(1548,846779546095444138),(1549,133055739805907),(1550,213862662881379),(1552,13825605745),(1553,96768433111086),(1554,16107962512),(1555,15033032721),(1556,1302574),(1557,1433759),(1558,1491007),(1559,100616522227758),(1560,1974368),(1562,15034073105),(1563,15034073232),(1564,9664471119),(1565,96217938534479),(1566,16107430032),(1567,102816753819818),(1568,8523413693231168536710),(1569,9298140900131283918875),(1570,16107307105),(1571,2072688),(1572,101716571013289),(1573,1139539913509134509),(1575,968389382431498375),(1576,114852565094406981922807837),(1577,537330963638765373199603695760),(1578,1080983771161567322),(1581,7600878270131204579382),(1582,76171182140359338062487722),(1583,16107815009),(1584,16711942350),(1585,1135028616763613340),(1586,8670987648569691291822),(1587,15100141585),(1588,1121484828371517584),(1589,1302673),(1590,15101182096),(1591,986391685037899935),(1592,8486321992267675230262),(1593,8966104026350548803723),(1594,27506272503543844001349638),(1595,124258908258418),(1596,1015904),(1597,1843312),(1598,6443098129),(1599,647185),(1601,7969961829223346978968),(1602,11745239178),(1604,1433745),(1605,1085466478122492072),(1606,132503232192687),(1607,990912328102027403),(1608,129758144512139),(1609,13577348635934797389872),(1610,8929210537654111912070),(1611,990912328639144093),(1612,109412398870107956040917039),(1613,1094503917571219657),(1616,8523413676186255278230),(1617,129207314768006),(1618,1121524412602171542),(1619,8892398125847945208020),(1620,34760565381074805980643366),(1621,1008889887535603799),(1622,1117015867252736089),(1623,103916131229846),(1624,96768768655499),(1626,516155),(1627,7895918098815776399390),(1629,846779546028163206),(1630,74961665934843113161072789),(1631,355825057190625311),(1632,120406858768467),(1633,13208386729564038815782),(1634,66498483964537087903039633),(1635,1135020365459718241),(1636,9298086840444423774301),(1637,129204361715846),(1638,224308023345251),(1640,73148498570861901555875974),(1641,12349530247),(1642,13356577678601401155626),(1643,1058444880224018600),(1644,85768416796697),(1645,9150666051479267508390),(1646,1040432130981437511),(1647,8486430102296889712670),(1648,2454451367623817491130021256298518),(1649,2103172047373022330904),(1650,1058472370967634059),(1651,824246703410593945),(1652,8707921672960638042284),(1653,100617059360906),(1654,9298212923639857995875),(1655,13892968582),(1656,6494033124652764766344),(1657,74962256293718160435437736),(1658,2039904),(1659,104580717454789894455574554),(1660,13355924648408021327914),(1661,1974396),(1663,1013431426757615773),(1664,842273747646120104),(1665,9150404784419448447030),(1666,102816283967627),(1667,13872496542763753201720),(1668,1058449279075877039),(1669,1099011914909573335),(1670,1094495120471548039),(1671,990912328102273181),(1672,1058466323049701515),(1673,6899906535768945041562),(1674,8965680620359905665053),(1675,6899911046515666509959),(1676,995413729243398294),(1677,1837530776011923528),(1678,1044962121572728967),(1680,10671497350),(1681,1878064824006230066),(1682,1058470169125691562),(1683,9298240006267967250602),(1684,8855148803289835233310),(1685,120410617364555),(1686,1040432681274720431),(1687,8523238036351483216022),(1688,37783396492988639789695036),(1690,968375087236694151),(1692,11437499272096421175318),(1693,842274846889312426),(1694,1094495120404078731),(1695,8486430115490425069607),(1696,1292596872448065586),(1697,8265123242997524987979),(1698,1562812299193499698),(1699,118761685925911),(1701,1008926170882457679),(1702,11437373169657520111647),(1703,1139544311555645621),(1704,133605361377415),(1705,87971601793159),(1706,6899911046515666370695),(1708,10603716655),(1709,1099011915513651410),(1710,1099011913835569335),(1711,6936696433977169379421),(1712,1693419988130136137),(1713,37783101318059113356623912),(1714,1837537373954220104),(1715,1058470171944280203),(1716,10847144907794660253719),(1717,15089702393262884872232),(1718,1842038771873669164),(1722,100617260679191),(1723,1914089222441812010),(1724,1040455773099507878),(1725,1058466323049701510),(1726,74962330121229603585056975),(1728,1751932692720738310),(1729,37783101309056862575353898),(1730,1085496716705767594),(1731,1080981564823355471),(1732,1751930493697449994),(1735,11437526291494759424041),(1736,17833574498879822037737478),(1737,309513421755069538678564274207),(1738,117581244339748101895807014),(1739,3911169165217732329512),(1742,129206173704365),(1743,1040432681274704047),(1744,13651108587333000773682),(1745,1053967119656804519),(1746,34760565381074806249078826),(1747,103916131229862),(1748,27716730939),(1749,8929061902373466005673),(1750,101167352037399),(1751,9298140851200600817696),(1752,9298001285247925452954),(1753,14020088509750865256508),(1754,1080992560543703119),(1756,711620422332055574),(1757,76171071234684124352708762),(1759,309517351944682999927913308189),(1761,1040455772226789511),(1763,12618469225971206258775),(1764,240188780735823985785763520537),(1765,119857371906203),(1766,264946977058585755172139687965),(1768,927830044595920993),(1769,225330477396380492665574211590),(1771,846779545893945483),(1772,76472675437228434505547921),(1773,8596943934656338821256),(1774,720655664368648241),(1776,55617266144289887205113992),(1777,1094492919233421465),(1778,1486246157188947978),(1779,1837537373954220111),(1780,4243174508307478405146),(1781,127005875298442),(1782,940910601039015841510602686524),(1783,111829881506892948957519927),(1785,86321394720902),(1787,16107962447),(1789,12765628834200420605963),(1791,98967926169768),(1792,108203104088588605979025455),(1793,931005871798895159290219675704),(1794,74962256293718162583183510),(1795,11585118260681968443421),(1796,83569393541151),(1797,9150593986187239162008),(1798,119857237205085),(1799,1094503917571096749),(1802,1040451924875927691),(1804,20605488388512722794067303033911885856),(1805,1094501715594895495),(1806,69521167673662056447795350),(1807,9298276039463033053394),(1808,36574175471425635465281592),(1809,3874072990348069928984),(1810,127007486197846),(1811,34456636605016344422055954),(1813,8966104026349407748235),(1814,86871619936289),(1816,720663362091008139),(1818,1950117466483327023),(1819,1035923583015133318),(1822,986399382491603083),(1825,846779546028187782),(1827,1094477526070583435),(1833,113810124709985),(1834,118761349890134),(1835,945838393240854617),(1836,1139531116342124698),(1838,118211593576471),(1839,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2567521,get4 s2567521 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2567521 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fdc0e581330c79 0xb8631c86688397 0x6ca21bc6390395 0x141441841b3914e) (w 0x6cc542884c889f 0x229c22e8487089e 0x36d445389e08367 0x6cc51183f509d2)) (q (w 0x1fcc6078c2b114e 0x4cc07d81cb086e 0xfd428941b38966 0x1742274ca23089f) (w 0x14a42748603089e 0x1fcc0d989190ff2 0x10dc60781cb0966 0xc2a0d9c13301f6))) (q (q (w 0x2fdc470813b1222 0x20c436444f84f6 0x28a44708e37027a 0x1e8430280c715c6) (w 0x6cc2768529089e 0x10409981cb05c2 0x10dc27583c900d6 0x1ae07d8529135e)) (q (w 0x20a440484371a95 0x288a035c06b0266 0x2e4a07dc429085e 0x2b1c1818a1b0b9e) (w 0x3aa099c20d1c86 0x113c2e78c830052 0x2f7c185819b1a76 0x4ec18c813f063a)))) (q (q (q (w 0xd0c28b8c2b0266 0x1384271863b139a 0xa6035820d0082 0x4ce1e383c31239) (w 0x140c09980fb09d5 0x1d440358029181e 0x1a3467f84e68053 0x26429e41338a4e)) (q (w 0x1f340ae88eb1542 0xeba09dc10f0c0e 0x14745378bdf0226 0x24c40f681a70a6a) (w 0x4ec3ce87fb0f9a 0x1d6c35287110a2e 0x18ec09984e30ea2 0x24643e4804100d6))) (q (q (w 0x1cda099c1c90052 0x33fc5bf885911be 0x1ac0208133113a 0x181c3ce41338ea2) (w 0x84407d87a5091e 0xf1c1e1858503da 0x1d4402080fb09d6 0x140c01487c9181e)) (q (w 0x66a020c06b0266 0x265424781b51bc6 0x84400389cf0f42 0xf1c1e185a10b0a) (w 0x140c60780fb09d6 0xa4099804100d6 0x10631c80298ea2 0xa60208c610051))))) (q (q (q (q (w 0x37343fe40418c6a 0x18cc014406b8f36 0x4ce54a87848053 0xa6014804117f5) (w 0x277a020c79f0ff1 0x3ec20b413b8392 0x205209fc0291446 0x1ab43a641b39312)) (q (w 0x33fc56b41cb98a2 0x7240ab42e196fe 0xf260e4844282af 0x552217c1c90a21) (w 0x7240ac41558392 0x10de0e4849e82b3 0x126a221c1c90939 0x724223444f8392))) (q (q (w 0x11260e48448888f 0x1282222c1c90889 0x7241e8449b8392 0x12760e4887087a3) (w 0x276a24fc1c913b9 0x72435a44a18392 0x13a60e4887289cf 0x18ba275c1c910fd)) (q (w 0x7243ad44ed8392 0x140e0e48a0a89e7 0x1d72282c1c910d5 0x72447e45118392) (w 0x10260e484088a27 0x29b20a9c1c902a5 0x7246d4453b8392 0xd560e483548a7b)))) (q (q (q (w 0x2c0a2a1c1c91951 0x72443a459b8392 0x17360e48a108b43 0x1aba301c1c91a61) (w 0x7244eb46058392 0x1a360e48d828c5f 0x2982347c1c91309 0x7246c946958392)) (q (w 0x1abe0e48da48d5b 0x219235ac1c917ad 0x7246dc46e98392 0x1bbe0e487528ddb) (w 0x37a238ec1c91b91 0x72470c47218392 0x1cde0e48e208e5b 0x30123a6c1c913e1))) (q (q (w 0x7243b847518392 0x1d660e488d28ea7 0x5923adc1c91419 0x72467b41658392) (w 0x1dbe0e48a328ebb 0x1aaa3b8c1c91721 0x1bc428241c98392 0x1dde3a2813e8d57)) (q (w 0x1eba3c9c6e5088d 0x1e6a3c4c7891322 0xe4c4b947a182fa 0x1f6e47a84488f4f) (w 0x71a3f1c34b0891 0x2e5412041c7802e 0x20a600a8bac8fd7 0xb82426c0470285)))))) (q (q (q (q (q (w 0x245c29642e189aa 0x146468081e1146a 0x21960de8bbf058a 0x122435c0c716cd) (w 0x12cc4c940498b46 0x21c607981548b47 0x36aa439c1171a25 0x14065487583c2)) (q (w 0x107404686b690ff 0x158416d8abc913b 0x5ec0ae48a3836e 0x195c28248b1821e) (w 0x2da2469c1591177 0x241428148d98232 0x50c06f808291c3 0x7dc28948e3809a))) (q (q (w 0xdf61be89c091d7 0x5346ac824d046d 0x1e6c25d87f891db 0x23d60ae88b10306) (w 0x5443ae86cd07a1 0x1b441e84151879a 0x112447ec6e30d9b 0x243a0a8c151121f)) (q (w 0x300a487c34b0726 0x1f844e3879b02fa 0x12440a887b1196a 0x15bc1c98c270132) (w 0x245248fc90f0696 0x1db447a893d80b2 0x1ec465a87e1123e 0x12442b7839302a2)))) (q (q (q (w 0x120c48780990696 0x12ba0a8c34b0726 0x98c27f4483823a 0x236647b88d91002) (w 0x11ac2338cf51005 0x26428e88d911eb 0x1fdc05b87850fea 0x245400388f70ece)) (q (w 0x1e1246cc0c50182 0x3143fa80b711ea 0x18ec31a8bde921f 0x3040038211122a) (w 0x12e4227491f91b2 0x161c312838b100a 0x248c48f87f91922 0x23644878b530dbe))) (q (q (w 0xc1c3b387f707fa 0x1c47b82111002 0x31406087f5122a 0x16461c46df8132) (w 0x243e003891311b3 0x200245fc8bf0d45 0x27fc5a883f51aba 0x66c233816f0536)) (q (w 0xb1419681db0f0a 0xbfc58487f5057e 0x12ec07686df0412 0x4743fb810f0f36) (w 0x200434a86fc82df 0xc7c5a8842f100a 0x76c3c2819b08ce 0xb14186832d187e))))) (q (q (q (q (w 0xa6e25d8303057e 0x18dc37ecbf51225 0x9ec40088fb1006 0x12ec07686df0536) (w 0x4743fb810f0f36 0x1643b6416f82de 0x56c3cc417182e2 0x1e6c0b8816f0fea)) (q (w 0x2d420b7c915021e 0x31d214dc78508ce 0x2d4c3fb446787b6 0x247e128890091f7) (w 0x25664538ceb1269 0x272a4afc06f19dd 0x1e124b9c345125a 0x9544d9498582ce))) (q (q (w 0x1ff4106891706a2 0x32d43f083d10726 0x11224c4c8a7126a 0x262436788f31b5a) (w 0x6bc571880107fa 0x32d43f088a7126a 0x25cc0f28d9e9313 0x24d43fa89891396)) (q (w 0x257c49a4973914e 0x264603780069313 0x32d43f089350416 0x25cc4c487f2935b) (w 0xaf417f8ae092e7 0x6bc571820b135a 0x32d43f088a7126a 0x24024b9c9730fee)))) (q (q (q (w 0x1ffc3f9824104aa 0x6bc4b983511312 0x21b24b9c8a7126a 0x245c1a8898904aa) (w 0x32d43f08973041a 0x24024b9c8a7126a 0x1fcc3ff898980aa 0x1c105806906a2)) (q (w 0x6bc4b982c3018e 0x229c49a8cb50fc2 0xae45d5824092e7 0xc2c18d8d131976) (w 0x1f841058005114e 0x26b601d8935196a 0x26b24dbcbab1961 0x38743fa49ad92e6))) (q (q (w 0x126a4dec3f507fa 0xe4c4de85c71512 0x1fdc2c387fd0a3e 0xf34076811f0086) (w 0x98c5df852b0ff6 0x82c40089ad057e 0x229c49a8cb50fc2 0x26f46a28a58938f)) (q (w 0x1fec28f83cd0f62 0x26f64538935177e 0x1ffc4ebc6371005 0x12bc25989931672) (w 0x224c3fe830d100a 0x1465d8d01045e 0x229c18d8801057e 0x24d465a87e112e6))))))) (q (q (q (q (q (q (w 0x27663ab874f007e 0x171c1fa8e1d14cd 0x147c4de87f713b2 0x1e6c11788930ffa) (w 0xc6c6898cbb100a 0x1fec00283cd138e 0xafc6808263177e 0x24d41058801135a)) (q (w 0x32d43f08973114e 0x25cc13d8d0492e7 0x24d465a87e10416 0xff40a84973914e) (w 0x25664b9895882a3 0x1fd24b9c97310c1 0x256416149ad82a2 0x1fca4acc8a712e6))) (q (q (w 0x25ce49a895900de 0x275c2f981651861 0x168e18685a2937b 0x24d40348973000d) (w 0xb124acc9590fe6 0x25ce453893519d6 0x219465280191259 0x275e31b89a6938f)) (q (w 0x176c22388f90cb5 0xb1c4eb880308d6 0x1f84453827b1002 0xcb43c280a1196a) (w 0x311a32dc7b112b2 0x284163846b19c2 0x256419687b10f0a 0x23e4318880291f3)))) (q (q (q (w 0x213c3b6865b100a 0x1fec037805b0fe6 0xad413d8935138e 0x1f844538973000e) (w 0x2564196843b196a 0x176c67d87fe8cb7 0xb1c30085ff0a96 0x176c40248f992b2)) (q (w 0x1836306895893b3 0x245c3ab8da10ff9 0xb9447c81e10e86 0x11741fa860d1006) (w 0x196c3fa8ad3151a 0x1c40089c70ff6 0x98c13d8275056a 0x24d465a87e112e6))) (q (q (w 0x18364ac832d114e 0x32ec26984d50651 0x26b232dc4af12ba 0x1fe432d87f719a2) (w 0x1f8443287fb02ca 0xec00288a7196a 0x24d403487f3007e 0xcb428c88030c1a)) (q (w 0x1ff232dc80112b2 0xcb432d88650b2e 0x229c4ac89350c1a 0x26da2cbccb50fc2) (w 0xc2c65d8d13056a 0x165c16e831b000a 0x256449a820b133a 0x1f84306803b114e))))) (q (q (q (q (w 0x30fc0cd4597996a 0x196e115819a8c1b 0x32d43f086810615 0x25644538597056e) (w 0x165a432c597002a 0x1f84432820b10c2 0x1e822cbc935196a 0x1e8625c87f90982)) (q (w 0x1fcc31a86331bed 0x60c633876c90cb 0x54443c87f6914f 0x1ff406080070876) (w 0x32d43f08c2d0dbe 0x1fea43cc8010b2e 0x14b443c82b91882 0x244c01e899d0616))) (q (q (w 0x1b7c21d8067007e 0x1c65a87e1122a 0x1b7e2cb8c2d0182 0x6dc65782250335) (w 0x21e64ca899d161e 0x299c00380190a89 0x25740cd81b703ce 0x47443c843b1a5e)) (q (w 0x32d43f086df0b2e 0x1464305854491f3 0x5c6698019065a 0x10ec43c88f9192a) (w 0x1b7c65a87e1023a 0x47464a460b8b2e 0x82460389a691f3 0x1644898ae10eda)))) (q (q (q (w 0x10ec47c800500da 0x165c65a87e1023a 0x27ea47cc60b0a56 0x9d448787f902fa) (w 0x1b7c47c815d0616 0x32d43f0811d000a 0xbe416249178b2e 0x1f8436f8017122e)) (q (w 0x23d41e44917996a 0xfd41e886cf11e6 0x1f8424189750716 0x269a367c597196a) (w 0x14543a283890ace 0x1fe40c087850d9e 0x245c1828d01121e 0x44489884f0eda))) (q (q (w 0x1403680590032 0x47436f815d0876 0x182c2cb8cb50fc2 0x47421d8c9511f2) (w 0x6062cb8cb50fc2 0x26544ce823f117d 0x474305818104f6 0x165c36f8cb50fc2)) (q (w 0x159e4eb88028303 0x6063fb81811859 0x177434f8ab50b89 0x32d44f1864b12ca) (w 0x24f40ae45c5872a 0x1b7c2cb8cb50fc2 0x22ac1a385c48c17 0x1bfc36e87570e8e)))))) (q (q (q (q (q (w 0x28c3b8842f0df6 0x1b845a884bb01ee 0x1fe43c28cab0f36 0x57c0c1817f02f6) (w 0x182c0c083fd0b2e 0x3de63f876c8147 0x244c2cb40a38146 0x5fa051c0a302ff)) (q (w 0x5c414d417f879a 0x43c320879b065a 0x1f840768119122a 0x5c60c08597196a) (w 0xa6e3fc88d90b2d 0x32d43f088b11871 0x165c36f87f90fe6 0x57469081908977))) (q (q (w 0x12ec6e885970dbe 0x1fcc0b8815d0536 0x1fe436f859702fe 0x25ec3fe41719232) (w 0x5fc3f9890f02a2 0x1fec3fc81810b2e 0x5462dc81710a56 0x5460a88c2b0b2d)) (q (w 0x16120b8ccfb134d 0xfc01e817d1b76 0x1f8448a800702ba 0x24020bfc597196a) (w 0x18e40a8418180b2 0x21e2051c0a31006 0x9ec2cb88bf0656 0x32d43f08919132a)))) (q (q (q (w 0x1fe214dc6df02a3 0x200414d85971876 0x165a14dc6390146 0x6ec10a432b914e) (w 0x257461f8119122a 0xafc28c81db05ca 0x1f842cb827b132a 0x22144ca44bb996a)) (q (w 0x32d43f08c2d02ba 0xcae36f832b0b2e 0x265415f816f0efd 0x32d43f0859704f6) (w 0xcac3fc86df185a 0xafc19684ba82df 0x30b465a87e104f6 0x200436f829b02de))) (q (q (w 0x1c40a8416f8146 0x28c400816f0fe6 0x66a051c6df0b2e 0x89414b815183b6) (w 0x26544ce8b0f057e 0x32d43f0816f84f6 0x56e0ad859683b7 0x2732112c7991859)) (q (w 0x21b43a085150092 0x1e84697803f0726 0x33440db831b100a 0x1dc06282c303b6) (w 0x26fc1e68b9f19a6 0x56c0c1814d00a2 0x28c3fa82250fee 0x1262cb8cb50fc2))))) (q (q (q (q (w 0xc6c024817f0ff9 0xb0c5848cd1036e 0x334c03b80c503b6 0x1444df83cd173e) (w 0x8940ad8183029a 0x32d43f080a30fea 0x145c25740498b2e 0x334c03b803f0092)) (q (w 0x5345cf89bf079a 0x8940ad818300a2 0x1262cb80a30fea 0x28c3fa88a70449) (w 0x126024891b0b2e 0x26fc028cc6b1871 0x1243fc8597029a 0x28e1fe813a8093))) (q (q (w 0x4220adc7db02b1 0x126a084c10501ea 0xb7c3e6417f87fa 0x76e28f88468307) (w 0xbd2112c3c3075d 0x1f2a14dc221043a 0xcae50b87e70dd2 0xbd2196c3fd0885)) (q (w 0xff422443af91ba 0x145639984f28977 0x28422245178b86 0x130468a459788d6) (w 0x182e0b3849c8b8b 0xf42320c6e50891 0x1a7e36981590882 0xff4367cbd50a05)))) (q (q (q (w 0x126c6fd8dd28dbb 0xd1c49184bf097a 0x32fc28189e1069a 0x14421a3c3fd0726) (w 0x138c66243d387a6 0x8c05d88d48dbf 0x1b8625c842e8047 0x1bfe0cb819904bd)) (q (w 0x28523abc9810a21 0x9023b8c58b09d2 0x16fc24d41c7838e 0xf4e1c983d28eff) (w 0x1e6618289f90605 0x126a3e5c9330eb9 0xf0c1ea47e78726 0x21e651787fa8787))) (q (q (w 0x2dd417a85890549 0x118c35f42a58626 0xf7468d446388be 0xd2c3c98504910b) (w 0x229e2ed85cc8f27 0x19f2458c6d70791 0x14ca1f6c3e707da 0x15413048d58a4a)) (q (w 0x12428148d99962 0x243e372850491f3 0x146a2bcc7570af1 0x17400347578dd6) (w 0x13b43358b98922f 0x1fe248cc7f70092 0x18ac4f3491b9c12 0x176c2e1462b845e)))))))) (q (q (q (q (q (q (q (w 0x24d613685129267 0x56249ec257172d 0x237670380f311ba 0x25661d5820f0b0d) (w 0x26d24b2c0bb000d 0xe1607180e7070a 0xafa4b9c211182d 0x29d24d6c2d704ea)) (q (w 0x13ca3edc0b10fb6 0x12437649b59746 0x1545fe86ed8132 0x322c12049b780ca) (w 0x26da4dfc27506a2 0x147c28b49b78c72 0x271e5a784448a2f 0x203c4068629100d))) (q (q (w 0x1ee2409c8091026 0x20ba4ebce2d1236 0x13fc412493b9276 0x111227fc8351036) (w 0x13cc479849f1982 0x1c15b8cd293b7 0x12ee1a584ba93bb 0x200447dc8fb0fe9)) (q (w 0x1e4c497844493bf 0x20d449d84fe925f 0x20d6024850489ff 0x361a40fc81f1065) (w 0x1b943998813125e 0x13fc024883509e6 0x1b9447a89de89ff 0x9ec3c287f5106a)))) (q (q (q (w 0x20ce05b80c50132 0x20f440f87931021 0x18e43fa8c4117e2 0x2dc15c80990092) (w 0x18dc48580050a5a 0x31413d88330ece 0x161208cc9dd0232 0x2b344084767874a)) (q (w 0x2b345f7880a9023 0x1fca408cc011022 0x54a40fc7b1159a 0x20ce3d880490132) (w 0x23145fe81131099 0x26dc4ee48f582be 0x18dc04c8810925f 0x46449787c90c72))) (q (q (w 0x3642f786109023 0x18422f7c2b70126 0x32c04a843908f2 0x1415b82750bde) (w 0x376a21cc11913ba 0x23d421c8d1303d2 0x277401b803b0c62 0x23140af892f00f2)) (q (w 0x10e608c86391022 0x2cbc075813f0195 0x344c2b4856503d2 0x32e18389270c12) (w 0x11e601d8a6709fd 0x2f7c23c80bf13ad 0x117400e85450a56 0x10e458280cb0c22))))) (q (q (q (q (w 0xc1c408815f118a 0x9ec131803f0076 0x1415c82b70132 0x18e408c863713ba) (w 0x764ee803d0c62 0x1bb2065c8e11325 0x15c00e42b78232 0x46431c82b717fa)) (q (w 0x348c47c401d93ba 0x4663e087bb1272 0x160215bc6a717bd 0x21a42174439841a) (w 0x1eb443887c488f3 0x22ec19744ff8fe2 0x15a61c589ea8acb 0x17be0a688a511a5))) (q (q (w 0x2672308c0a5088d 0x5c0e246ed807a 0x1eb65f18072838b 0xf2200ec01d0585) (w 0xec37647c187ea 0x1b45fe46ed800e 0x6d40dd81c48fe3 0x386c13d8015058a)) (q (w 0x1fda376c6ed1023 0x1fec3fa88010c52 0x145c40046298ffa 0x304a28bc7fd0ff6) (w 0x1194433486985fa 0x22ee232842e914b 0x135a00ec01d0579 0x1f0215ec33f0816)))) (q (q (q (w 0x2be442c44d78696 0x15c49447c18686 0x238672c88c490b3 0x712494ca8107a1) (w 0x1db20e2c1c1036a 0x24be3cd87b102c6 0x301a48dc0cf1235 0xcd40ab49398412)) (q (w 0x228e12e88a2866b 0x21c236fc1890dbd 0x24ac1d14871996a 0x220e49588828747) (w 0x3ea454c33d1151 0x32d446e40fb867e 0x2166002885891bb 0x238a0b4c1690e39))) (q (q (w 0x12428b471d830a 0x1ae024806a8a2f 0x592138ccb504e1 0xcc452b41658be6) (w 0xe0e1c1860e8663 0x3432138c10504e1 0x8bc2d3460f8902 0x238e1a587da8b4f)) (q (w 0x253a0c8c6350321 0x47c437492b8222 0x1f8e05887e290df 0x116c4a7c367000d) (w 0x2f324dbc4111c56 0xf43d249dd97c6 0x279e1888bb093bf 0x93e33c8699049d)))))) (q (q (q (q (q (w 0x1a6643880f3075d 0x126c22780ed1abd 0x27e6664849e93e3 0x1fe43f98e0d00d5) (w 0x27c3e9406b8fee 0xe40a54a058f16 0x13aa01cc129024a 0x7945cb4125859a)) (q (w 0x4143f34a09971a 0x81610281c68fcf 0x2252505c1d91461 0xec0944a0d8712) (w 0x57c0a388c49423 0x285e0268862942b 0x1fdc3f985090fc1 0x288e02487b10a13))) (q (q (w 0x522513c4b9102d 0x512514c0371422 0x289c40440398072 0x66c45c8da29013) (w 0x2a340038cb10f52 0x174413b863d191a 0x18cc2e5863b0baa 0x22e61a583c88b97)) (q (w 0x289e2578be70961 0x88414483bf0b29 0x17fc6d9861903ae 0x176c3a1874f0bf6) (w 0x1c4429c42218972 0x161a2cac51d09e6 0xb42114c57f0452 0xb3e2378475059e)))) (q (q (q (w 0x146c64882250afd 0x11be1d48e3c85a3 0x33ea23ac1c90ff1 0x262c5fe46198972) (w 0x1f5c05887ba9457 0x1f5c052878e9463 0x1fe23c7c8b9088a 0x143c22343018602)) (q (w 0x104450d8ca29467 0x316c5184a35911e 0x337c22283c91716 0x1c3c5174a318792) (w 0x379c217470f9926 0x292601f897e946f 0x292e12882550335 0x72a528c6351189))) (q (q (w 0x1aac52741cb84da 0x1b36366851094ab 0x295e074829901c9 0x1f2a112c03f0449) (w 0x195c34f46ab8d56 0x1f2e0fb86ee8d3f 0x1fea52cc3bd089d 0xf2a530c7ff0e6e)) (q (w 0x2d8c4274a67807e 0x3c2994a6d868a 0x29fe4d58028801f 0x9aa540c1f50661) (w 0xefc2b940ab8156 0x73c29a426b8772 0x18ec5fe41d783ae 0x2a166508cda877f))))) (q (q (q (q (w 0x2a46206847b08a9 0xd0a54acc710fb1 0x13f21becb1d06fa 0x1f3402484ed0cd6) (w 0x12427644fd8f0a 0x2a8658a88629533 0x2b12551c6d307a1 0x20a43934ab18b72)) (q (w 0x1d2a55ac4910b72 0x1d045a5845b068a 0x1243fb83930f42 0x180c2b347418ffa) (w 0x120c3be84b3061a 0x65418d88050e82 0x3140b7880102ba 0x244c00b8007007e))) (q (q (w 0x159e635876d0092 0xc2c09e86271751 0x3140ae84830efa 0xc6c402413d807e) (w 0x4f46688741036e 0x1c48980670ace 0x3140ae816f002e 0x3143a081708637)) (q (w 0x5c6635876d1226 0xc7c68082db0321 0x64617388051192 0x5f425084730ff1) (w 0xb6c5d488030f0a 0xb1c024819505ba 0xb7c634417d8c26 0x120c25986031006)))) (q (q (q (w 0x314c5698007007e 0xc340c8817d10e6 0x31ac13a817118de 0x12418d82c50586) (w 0x3140b7880102ba 0x1614569889082e3 0xc1c439822f18a6 0x64613a8d010412)) (q (w 0x25cc250845d0f49 0x12416382c502fa 0x31416182dd1006 0x1ffc1f88c788637) (w 0x5740c8831b19f6 0xb0c162816f1002 0x6460628c6b0eda 0x1894680817d1009))) (q (q (w 0xc1c01f85851292 0x1fdc4148ab5000e 0x57416282c30322 0x5f6062816f1002) (w 0x33442c2822f1a5d 0x244c00383cd007e 0x2ad41858307056a 0x3140b788010fee)) (q (w 0x25ca0c8c17d002e 0xf401f813d128e 0x5f400b80070322 0x1f0426e8148827b) (w 0x314c2138519012a 0x277c5468cd301c2 0x6541138c6b000e 0x281c52f827505f2))))))) (q (q (q (q (q (q (w 0xf455a87f7120e 0x574400813d02e2 0x201209ec0c502de 0x272c36641498c46) (w 0x16407b416f8092 0x31ac07b41719226 0x1a2c0ff40f79226 0x40c5be810502fb)) (q (w 0xcc437485ef0432 0x4144ca87e08323 0x19ac0c881590f9a 0x2152113c04909da) (w 0x14e4427805d0c76 0xad63fd80490472 0xb0468382df1005 0xbcc13182870506))) (q (q (w 0x201431d830f0ffe 0x2f4c00b80150c6a 0x19343868525056a 0x1d0c2dc81f503de) (w 0x13b432c869709d2 0x1e1405484f30e22 0x26543f081050142 0x2411380b10f9a)) (q (w 0x5c43d880150ade 0x19443fd87c90fea 0x1fe402480170032 0x68410f8e26856b) (w 0xbd411d823705ee 0xf6c28788b08343 0x1fcc427816f071a 0xad42858bfd00ba)))) (q (q (q (w 0x4142b281a103ea 0x2a43e689950fc2 0x196437282270162 0x1f2427685050d2e) (w 0x24024856f0b72 0x1fdc0b887b1002a 0x6432887fb0fea 0x2ae463e41a1802e)) (q (w 0x16c037876d0fe6 0x24c43aa41a18342 0x59c28488110f9a 0x12402d806f0eda) (w 0x1fdc0b887b10ff6 0x200c5b6878508ba 0x68400a845908fe 0xad600b80190ca2))) (q (q (w 0x1e143fb809f0321 0x34431d8a608323 0x26543f08565044e 0xad43e481910f9a) (w 0x1fec00480490ade 0x11743fb81710f62 0x11fc4018b6d0f0a 0x19440d0801508b2)) (q (w 0x2ae2068c0170032 0x3443fc805b00de 0x36bc0a782268323 0x3d43cd80490642) (w 0x285c50a42278fee 0x1046d742b593ae 0x3d43cd8227056a 0x1ec4004856f01da))))) (q (q (q (q (w 0x5422c845d0fee 0x1243e480d10ff2 0xa40c8817100f2 0x6432887fb0342) (w 0x12e409d4079802e 0x1fdc03c8041100a 0x3443fc8a8d07ea 0x4ea020c1a10092)) (q (w 0x4143fc80490a1a 0x186462f40798f62 0x1f84082807913fe 0x1fdc0b887b10082) (w 0xfd400a845908ba 0x3443fc81a1151a 0xfc462340418032 0x1743b68bfd1b5e))) (q (q (w 0x117406887f90082 0x5402481a108b2 0x2874020c01902e2 0x55432b883480f3) (w 0x6463d880d18092 0x23f445c41a182e2 0xf5c36484630736 0x26543f08b7b0202)) (q (w 0x10ba113c7db0f9a 0x19ac37d8157087a 0x12cc1e886d50d96 0xfd425884ad0716) (w 0x15bc0d080ed044e 0x1ec400a80090092 0x1fec3fa849102e2 0x1046a8884f0fe6)))) (q (q (q (w 0x1e400b80190ca2 0x89e1c5816e8343 0x22e215acd510962 0xbd602482c1921e) (w 0x12a44ca84d50241 0x199c283838b0f9a 0xbd41fa82b501da 0x1fec00b80150092)) (q (w 0x1fe46a887f50f62 0x152433d88d48243 0xddc3a283890cfa 0x1c441c584a90772) (w 0x55c07686650cce 0xfd421e841b056a 0x44024856f0b72 0x1fe43fd87f50f62))) (q (q (w 0x213c0d0812108ba 0x10403c87f31aa2 0x5c00c865102e2 0x3b411384ae8243) (w 0x19ac43842278322 0x13543cd82b589da 0x1f344ca87e1044e 0x6843fc81210fb6)) (q (w 0x12403c87f3109e 0x1fd40b887b1002a 0x6432880411aa2 0x122c04b4079802e) (w 0x133c26a874502c2 0x24a40ac412182be 0x1b9c371866b0da2 0xfd416041a1888e)))))) (q (q (q (q (q (w 0x2843c286eb1376 0x48428d845d0342 0x1244e087f3109e 0x19443fd87f50f62) (w 0x12448741a182be 0xfd428788b8844f 0x1fd40b7838b0952 0x1743f987f90ff6)) (q (w 0x1046a881a117fa 0x5c00880190ca2 0x243c03c8171002a 0x60c40142c18092) (w 0x117423280b101d2 0x66a0c1c8b90892 0x8c12d82f585ae 0x4dc62f8c09070a))) (q (q (w 0x5bc1c584b10272 0x13743f987f902be 0x1f340588a32826f 0x89c0c183f5026e) (w 0x1743f9884f0582 0x1fe45fe88c513ae 0x1fd403c815f0342 0x5c43d880411aa2)) (q (w 0x4400c86510ff6 0x1fca03cc015002e 0xe2c4c6813782de 0x4e603c86810962) (w 0xf5c2878a2108c5 0x141433586e51172 0x1ec402487f309da 0x2d0a0b8c7f9005e)))) (q (q (q (w 0x13a424f874f07ce 0xd143ed87cd02ca 0x2ff42c285891382 0x20140b880570eda) (w 0x135426f836f0ff2 0xfc5598b2f0966 0x4e41fa8007007a 0x1e402485b90d02)) (q (w 0x14bc21d80f70f62 0x1bb415a87e08273 0x27041a287db0f9a 0x1ec40248057125e) (w 0xfd409c879b01ee 0x199a0b8c03f0962 0x1d120c1c0f31bca 0x24bc4628121004e))) (q (q (w 0x1e1432686c90306 0x26405080a9015e 0x124402480f302b6 0x1f82090c79b0f62) (w 0x1fcc427812119ca 0x12c425783f502e2 0x3dc2b7802f007e 0x1c09c852f0876)) (q (w 0x12415a412180f2 0x1e434081208273 0x56e4bd80068243 0x1e409087fb0a4e) (w 0x275c26a81608243 0x26401f8857093a 0x1245de89ab095a 0x1fd420880f70f62))))) (q (q (q (q (w 0x3de03c86810242 0x1652090c079000d 0x69c4bd87fb0092 0x5c63fd87cd0242) (w 0x22045fe89310a65 0x265c04c8511093a 0x161c3d885cf0a3a 0x30ac034805516e2)) (q (w 0xf402481710f92 0x4863fd8121007e 0x36c06c81431751 0x265c22986250192) (w 0x2e1c1a285cf1292 0x1e447b812116e2 0x25ec032803b006e 0xa401f803d0b0a))) (q (q (w 0x234a064c0f700d2 0x1f8408280490132 0x2db44c28a2281b3 0x1db43f983e10ff2) (w 0x57c51140db8f62 0x36c2258c270a36 0x1db406480d91332 0x1543f980290f62)) (q (w 0x1fdc03c806900ca 0x32603c800701ee 0x266c1a2870f0e91 0x1fec31d87ff10aa) (w 0x3243e48589079a 0x1f346c483ec81b3 0x106431b81c9093a 0x31146c2897f0686)))) (q (q (q (w 0x147406c87f917fa 0xbc01f897b0b0a 0x1e43b6807310b6 0x2c9c3d880490192) (w 0xe4c0b7407380f2 0x1ada064c7f70ffa 0xfec67c8031069e 0xf4413583710806)) (q (w 0xe4c4f0851f149e 0x1bc428889810da2 0x10fc15840d98a0a 0x14943868d6d0eb2) (w 0x1aa428888810a6a 0x152c70040db89da 0xecc4fe86508243 0xeac4c8417186b6))) (q (q (w 0xd6c1ea83b302e2 0x5c63b683e30fe6 0x69c0c1c95f0f91 0xfd4526851d0a6a) (w 0x1444440838b089e 0x29ba0d0c5050de2 0x12cc0d083d51782 0x144444088030a96)) (q (w 0x2c4c2ec874c8343 0xecc29487fd06b2 0x201425987f30342 0x2dfc0b883e30ff6) (w 0x1ffc3e680490eda 0x138427284e30c76 0x24bc5fe84d50fee 0x686245851a82e3))))))))) (q (q (q (q (q (q (q (q (w 0xad629f86091699 0xb065c48c9b0685 0x296a14ec29d028d 0x1bc3e442f7808e) (w 0x23b403687b08637 0x7dc024851111ce 0x261424e43858ffa 0x36421c4c0990176)) (q (w 0x201434788eb061e 0x914162863304c6 0x1ec445782490712 0x241c287ff00da) (w 0x1243f0851111ce 0x1db411981c50ffa 0x2bc20e2c0070636 0x5400b824580f2))) (q (q (w 0x324a0e2c007038a 0x1ffc42a88ed12f2 0x119411042498eda 0x18ec31987f9100a) (w 0x1f242b782490b56 0x5a43fc42218e52 0x7416f86390f0a 0x144447382211006)) (q (w 0x20043fd852b09d2 0x5a600b80490dda 0x147413185150b8d 0x1ec40b487ad058a) (w 0x1c4898015002e 0x124376880107fa 0x1fd448b83cd038a 0x1c0378a1d0fee)))) (q (q (q (w 0x24bc0aa87b082d3 0x8860768117023a 0x10bc5e985e11185 0x1274220843d0a86) (w 0x12cc20084e90df6 0x28ac26a892e8493 0x124402487b10492 0x7c40fc84ad00da)) (q (w 0x171c28b86af07ea 0x281c51382630716 0x1cc441a86570442 0x2d243fd851f0a06) (w 0x1bb440080070a5a 0x245c0e280490f92 0x8860b487fd0fea 0x22c124c0a902b1))) (q (q (w 0x262c3d88dfb04de 0x1fdc1fe859b050e 0x1fec28f82210c52 0x195c37887311692) (w 0x200429688350a06 0x2415180490dda 0x245c0e282e7000e 0x1bc0b487fd0fea)) (q (w 0x109c072406f800e 0x5a6002806e81cb 0x11120e2c39f1641 0x5c5ce42218dca) (w 0xa1e0b480c706c6 0x1fc21b1c2d71bc1 0x10b4072438580ba 0xe2606389d081cb))))) (q (q (q (q (w 0x16da1f6c27b0bad 0x94c12043c7878e 0x1152201c1bb0402 0x146c05f87451836) (w 0x23140af81610902 0xa45928b26887f 0x146c4978745087e 0x23140af81610902)) (q (w 0x10fc1c08096887f 0x120428d84550852 0x23140af80bf16da 0x2ca4497442982c2) (w 0x2dc45d48b86887f 0x112e0cb89c48893 0x2a12241ce1f1435 0x79c66d44e58382))) (q (q (w 0x12428845098a82 0xe1c0f4856c8a1f 0x2ee05d8b5483d3 0x148a1c3cc5d0b01) (w 0x92c323867b0662 0x7dc64c88af048e 0x177c290859a8a2b 0xe4c32589e30e16)) (q (w 0x9dc2eb453f872a 0xe1c6938d088a83 0x11943a84567841a 0x178608889508b2b) (w 0x3fc0a980890935 0xac230cc5050de2 0x11ac3084627859a 0x6ec0de81648c23)))) (q (q (q (w 0x18263048b5c8c53 0x7660f281d90a89 0x4f2332c22b1a75 0x1834696413d922a) (w 0x9044df893d04a6 0x1994181460d837a 0x19960de82411a5a 0x9040f0891f1a01)) (q (w 0x1ffc0de895f0fe6 0x1a333c20d0c1a 0x1fcc3338cd31312 0x83430687ff12be) (w 0x982306c20d0cca 0x9042c28d9d0b66 0x1546968c49037a 0x546658007007e))) (q (q (w 0x1243ac426191fe 0x6f44308af08ccb 0x534578887f0c1a 0x199e067860d037a) (w 0x199c3d88af311a1 0x57c0ab46678c1a 0x1e6c39c81410cd6 0x14742ed88dd0b86)) (q (w 0x1a0401b8803100a 0x1ec431b86331882 0x26405b88d912be 0x1c0cc82910526) (w 0x12443a828115e2 0x98413187e1037a 0x199c3c280bb1002 0x335a01bc7c90c1a)))))) (q (q (q (q (q (w 0x367c120828f05b6 0x6f43338785006e 0x80a01bc7c904c2 0x367c1208be303ce) (w 0x8b449040b7837a 0x2dc0f28dff0336 0x6f4535852704ee 0x16c42c140bb84c2)) (q (w 0x349400388d9007e 0x21d40de88c70ed6 0x3502148c60d0176 0x200c40281570bb6) (w 0x18dc319876d02ce 0x2fc46c80550f0a 0x334c3d88099000e 0x66c1478c2b15e2))) (q (q (w 0x98413181bd0092 0xa4e30680bb1002 0x147414981990501 0x2ec43a82610522) (w 0x273c57842818c1a 0x18340de8281041e 0x1d84578420f8176 0x2ec01b820f1b3e)) (q (w 0x1f240de860d04c2 0x2ee5f18006806f 0x83e01b852d007a 0x127405f863b02d5) (w 0x1a40328c410f62 0x96404c8be30092 0xdc2968a0919b6 0x1f240de820f0482)))) (q (q (q (w 0xdc2968be3000e 0x1a402a8c2080cb 0x1942f9855d000e 0x14b45f1852f0546) (w 0x182a032c7c9006e 0x2f1c3d887f50142 0x1e141f187f300e2 0x1ffc284876d05be)) (q (w 0xa3c0cd8c8d04a2 0x28240328bbf11fe 0x124296820f0482 0x19601b87c9037a) (w 0x1e6a038ccdd088d 0x20143fb8a291b7e 0x59c319837f14fe 0xa6416b878510fe))) (q (q (w 0x94c4ce819b1b4e 0x1d4658803d007e 0x1fcc3b680490f62 0x1afa0b5c0150d02) (w 0x2dec2348461071e 0x1fd428987590af2 0x14742e780090b96 0x90405b81ed0406)) (q (w 0x1f84131828f191a 0x79c0b5899511fe 0xdc3fe80490a92 0x30ac3d881830fe6) (w 0x200c3e481bd00ca 0x18ec03540b7858e 0x59c53f89ab1452 0xb5c47f878510fe))))) (q (q (q (q (w 0x66c13b8da70532 0xfc01d8253133a 0x1d43d48cb1007a 0xdc05b892d0032) (w 0x6f40328c2b0f62 0xde3b681830f92 0x34b46cf82771919 0x1d431b803680eb)) (q (w 0x1fcc4d380650f92 0xbd201bc76d0306 0x1544e7407583c2 0x66c032827711fe) (w 0xdc3e4825104aa 0x1d643728070816f 0x2dc3fa846b0a0a 0x1d416c87851006))) (q (q (w 0x23fc6968099058e 0x94412a819b04ee 0xdc03287c90092 0x1c46588c8480e3) (w 0xde3e481bd006e 0x22ba038c10502b1 0xe2c4f4407590aa 0x12bc2d18306816f)) (q (w 0x27ac2ba838b03da 0x4b459c416b8b16 0x1242d041bd825e 0x83e18986028407) (w 0x21f2120c5db0ee1 0xc4c30242518a3e 0x1c8424a86ce84c3 0xa062ed826d0c06)))) (q (q (q (w 0x19f2147c6511001 0x1ab2148c4b5096e 0x99428a429383ee 0xa4c34b898104da) (w 0x200214cc4ed0a22 0xb0451a42d9976a 0xdfe478880085eb 0x12b21c7c09f0f09)) (q (w 0xebc43844b589a6 0xbc20b1c0f302c6 0x16fc63b43af8e3e 0x1af225bc3f50a3a) (w 0x9043ff44ed86e2 0x562284c8050ffa 0x195c3fb84f10132 0x12424085050b8a))) (q (q (w 0x18d440287b101e6 0x14563cd88c502c2 0x1ff42c284a30ba9 0x18744c985890bb2) (w 0x128e18984b316ea 0x26ec2ec87710ff9 0x1f2c3fe455d8baa 0x10fc4278a6d006e)) (q (w 0xfd41e48b8b0f9a 0x117424586eb0aba 0x13cc47985150fea 0x3cc30282630092) (w 0x18d440283130f62 0x23143ff879b02c2 0xf24251851a8793 0x124274874f02be))))))) (q (q (q (q (q (q (w 0x1bbc0f6860504c6 0x3cc31a88050626 0x23143ff879b0f62 0x1fda1e4c8c50c72) (w 0x18d440283c90b8a 0x231431d879b118a 0x10fe31d88c48793 0x2ce456584b30ead)) (q (w 0x1fdc31c88030a12 0x248c3e6853b0852 0x140c390874f11b6 0x124400843f09d2) (w 0xc4c3d880f302be 0x23140b08635100a 0x23121e4c3c90f36 0x79c075443f8c72))) (q (q (w 0x17ba075c1e90ada 0x35740f3c7cd0162 0x17ea0f4c3f50bb2 0xfdc0f485cd0aaa) (w 0x17ba0f4c4f30e8e 0x10a422a87cd0132 0x5840f487f50902 0x4b418a83c90fc2)) (q (w 0x140c4918a8707ea 0x18d4402879b0092 0x35ec3fe41e9918a 0xf643f9826b00ba) (w 0x17641fa85d10a3a 0x133c4f287f48917 0x1bb43e6851b1716 0xedc0af83d90fe6)))) (q (q (q (w 0x164437585cd0916 0x260427988f3076e 0x37ac4ca448b8a22 0x11145c580990f9a) (w 0x1f3405881588947 0xfd409685d91aba 0x155420c8aa88a2b 0x1d342e685fb0ffa)) (q (w 0x200c25183f50a2a 0x195c27988f30e8e 0x106640283150a0a 0x338c0c984ed0e0d) (w 0x178c30a8c9303a6 0x2e2a276c5a10e6e 0xc1c3e68045129a 0x1fec20c811f15b2))) (q (q (w 0x23cc40180cf09da 0xc34274872909e6 0xc5e4028317062a 0x1c0c1d18d3d0949) (w 0x13c420888571a22 0xc5c3fa84810833 0x1240f487f70916 0x10fc4018161125e)) (q (w 0x1f844628635100a 0xc343cd87ff0792 0x98c19987cc83d3 0x17dc28e85d31402) (w 0x162c3a685750bb2 0x14444c084f30d4a 0xc5c07b87fc862f 0x29f218bc04903da))))) (q (q (q (q (w 0x17e42fb89430596 0x227c13187cd0666 0x11a423083170606 0x20140b084190fea) (w 0xf243f088c50c6a 0x1d3c39484f30d4a 0xc5e22e804909d2 0x141432b843d02b1)) (q (w 0xb2c6b144198092 0xabc2fc85f71286 0x26442b890d04c6 0x1fd421484550f9a) (w 0x2a1c1fa841b0832 0x7a422e83170fee 0x5841868315025a 0x18d4402843f1006))) (q (q (w 0x1a941e487e1118a 0x13a43a7872909e6 0x1e6c3ff85031246 0x1e743e4412d8092) (w 0x356c2c2891d03da 0x1a541fa838b04f6 0x248c07a8a87086e 0x7a407b87f683d3)) (q (w 0x187c2ec87fd0b12 0x2014096861d1326 0xf243f088c50c6a 0x1ffc274874f0a06) (w 0x1f32096c0490f36 0x146c22e8b8b0dda 0x57c1fa84110fea 0x14a434f84a283d3)))) (q (q (q (w 0x12243758a4d1376 0x1fd43f9851b08ba 0x47c003860f00ba 0x7a425484ad0716) (w 0x12cc09784c10fee 0x13cc28288f3025a 0x584497815f0092 0x231431a8805087e)) (q (w 0x1ec43cd83c90fc2 0x1f82096c8c50c76 0x176c2cd412f8792 0x16442e641e987fa) (w 0xe5424d4317897e 0x3fc12443c98206 0x106643c87fe8493 0x10fe1d48ae70955))) (q (q (w 0x1d12245c06910b1 0x2002251c8971492 0x104440044a59242 0x9de13b88008823) (w 0x200213cc2791001 0x174440044ab8ba6 0x13b62ea8800897f 0x14b2281c5271001)) (q (w 0x173c40045158b72 0x14b62e488008a4f 0x105a13fc5b904fd 0x103440044178b72) (w 0x103e2078800881b 0x200220ac5b90829 0x16e437c427b84f6 0x15764d588008aab)))))) (q (q (q (q (q (w 0x2002295c5b90a55 0x293440045839372 0x168e47b88008b43 0x20022dfc9951001) (w 0x16e454e45c59552 0x172e39188008b93 0x20022e7c85f1001 0x10ac40045d1935e)) (q (w 0x174e55588008857 0x2bfa2eac5b915ad 0x2c4c40045f78b72 0x18162dc8aca8bf3) (w 0x2002305cb631001 0x16e454144318862 0x183e5dc88008c1b 0x200230ac5b917a1))) (q (q (w 0x16e45784651976e 0x1a2e53888008ccf 0x2eea2f5c5eb1001 0x16e45f046958b72) (w 0x1abe59e88008d5b 0x2002364ca3b1001 0x227c40046cb9a16 0x1b465d788008d9b)) (q (w 0x200236acd511001 0x13c440046e39482 0x1b9e5de880089e3 0x200237ccd4f1001) (w 0x17b4400470f9472 0x175e2eb88008bdb 0x2002391cb731001 0x16e46be47399c1e)))) (q (q (q (w 0x1d262dc88288e83 0x33423a8c5b9107d 0x16e41c147558b72 0x1d663f688008707) (w 0x20023b0ce471001 0x16e4465477198e6 0x1ea62dc890a8f43 0x2002014c0291001)) (q (w 0x1a4c40047ad911e 0x1f0642988008d27 0x20020d9c5b90365 0x16e457047ed933a) (w 0x20a62dc8b008fe3 0x200241fca6b1001 0x1bb44004853961e 0x204e2dc88128ddb))) (q (q (w 0x2d2a28bc5b90a2d 0x26dc40048558b72 0x4662dc811890b7 0x289a408c8111001) (w 0x16e4355485f8b72 0x15062a088008d57 0x2002160c2c11001 0x10440040f781ee)) (q (w 0x21c654888008083 0x2002241c4831001 0xfb4400417182e2 0x1ce039880087db) (w 0xb8203cc0791001 0x16e403242e18b72 0xbd617a880080cb 0x24fa096c12d1001))))) (q (q (q (q (w 0x16d45ae45b9830a 0x1fdc16987f28b6b 0x383452748018ff6 0x14061ed850090eb) (w 0x21e602484c114a9 0x35da43fc4110761 0x203c288c5110a3e 0x1f3a447c049101a)) (q (w 0x51a3e7c7d907a6 0x152c66148978252 0x1f341368516913f 0x1ff470087cc9163) (w 0x9b447548c78ff6 0x141437885009193 0x232e19e8e0a8a03 0x17da468c4c9041d))) (q (q (w 0x2d4a213c4a9084e 0x8ac19348d3921e 0xa5e14b82e291ab 0x2b7a46cc26309d9) (w 0x159c57748db89aa 0x23c61d08d0e91bb 0x71a47bc5030acd 0xab247ec1950402)) (q (w 0x33c2157c2af1ad2 0x31ac0b948ff84b6 0x1fe20b9c7850ff2 0x244a483c78519b2) (w 0x14c48041818302 0x244c0c0c181000e 0x238625a88e09203 0x2a4a46cc5d911b1)))) (q (q (q (w 0xd24299490b8e32 0xff41aa434986f2 0x27bc681890a86ab 0x19fc1aa43798fba) (w 0xb3425043558522 0x294469882d1056 0x128415386ce8cff 0x1e541fe88d30bb6)) (q (w 0x1e063c0878b0f2e 0x200a320c6410a09 0x3584549478b8a12 0x20b64d488048f2f) (w 0x1b3a260c4c10659 0xff439080a30c2e 0x162c288461784da 0x243e26a8c96921b))) (q (q (w 0x1d42489c4d50a35 0x9343744751818e 0x24765b6838e849b 0x111248fcb2717f9) (w 0x21ac4484921971e 0x1272226c3d5089a 0x1134037449d8092 0x24a6002891e889b)) (q (w 0x2132226c48b0899 0x124320448b830a 0x2643fa83f50c83 0x11362268451068a) (w 0x113622680150199 0x12aa416c82d0fc1 0x114442c484d8c42 0x21840348861089a)))))))) (q (q (q (q (q (q (q (w 0x11465ac844d9316 0xa2430c44d08a5 0xd0426e892d882e 0x1e0433f87cc9287) (w 0xe842fb467f8092 0x29431347818682 0x15d428e84aa8c4f 0x253631b87c2928f)) (q (w 0x31d41e780b3088d 0x14341ed813b086e 0x254628286f10dca 0xbd24afcaf91659) (w 0x1bd43658343086a 0xa3a17ac5030b96 0x11fc59641b98372 0x312c504819a886b))) (q (q (w 0x140c47b820d0df2 0x1a8628186a08b97 0x1a37acac9000d 0x171247bc1bb1ace) (w 0x182c5d2833f0826 0x140c31d8639056a 0x25ce31a8005051e 0x18ec15a897b1749)) (q (w 0x16024bcc503051e 0xcfc2fc8621047e 0x18ec31c856d067a 0x70c14785cf03be) (w 0x8fe4bc89730a06 0x18e4305833f0b89 0x31dc14a8c070b3e 0x173c0ef8503097e)))) (q (q (q (w 0x182a14ac4a5051e 0x15040cd8639180e 0x77c281833f081a 0x8fc14a828f0b9e) (w 0x158c15c884c897f 0x104c1a18ca708b2 0xf141608295097e 0x173c1478503094a)) (q (w 0xcf43454295847e 0x17b42158ca70ada 0x174c11482770e1e 0x77c2818295008a) (w 0x77e11f828f0b9e 0x77e0ef8973000d 0x104c31a86390b89 0x140c1e2834306ba))) (q (q (w 0xeac364423f83be 0x336c2b6801f000e 0x7e28185a9032a 0x1c8c252840d0c76) (w 0x8fc19f81df078a 0x1b4214ac6390a06 0x336c2b682b911ba 0x16a400f819508aa)) (q (w 0xb0439184a50c76 0x10ac19f81df078a 0xa5431c8503047e 0x253c209401f8c6a) (w 0x18d40ef86390b8a 0x8fe00f85d3008a 0xd045298365000d 0x140c2e98045047e))))) (q (q (q (q (w 0x1a2a022c01f03be 0x15ec31a83410c76 0x56a00fc01f008a 0x18e42e2841306ce) (w 0x7c31a81df0a06 0x1160818154803f 0x20120efcb770d25 0x18d45fd423f8c62)) (q (w 0xb4115825e852b 0x151403c852884bf 0x64357808316ba 0x1c3a480170022) (w 0xc9c08b811305f6 0x8cc12f8197032a 0x62423f804d067a 0xb203cc63b0c6a))) (q (q (w 0x1e454581970dfe 0xcf411981890c76 0x237a016c04d0682 0x1aac3fa40799022) (w 0xbee11980368573 0x151223fc7a30605 0x2b0c5b289f30abe 0x1a25fca1b06ce)) (q (w 0x158e10882091a2e 0x15722b6c40b0685 0x15b468c457b874e 0x8160ca82048adb) (w 0x1e143b681670f61 0xd8438387f482cf 0x4444e1459f868a 0x56c2818be28b8b)))) (q (q (q (w 0x149c22d45cf8a06 0xad65618367056a 0xd9e142828d0db9 0x154429983730bf5) (w 0x174e0bc84f88aa3 0x17b613185d90955 0x11a423089e30e95 0x1244da460b8092)) (q (w 0x1146c482908c43 0x141424f865707b6 0x61c28d45058092 0x1a2e5ed8aae830f) (w 0x1c8c281804317bd 0x84415b40438422 0x1a8e11986a2856f 0x1f24422818f115d))) (q (q (w 0x124274418f8092 0x127e024849e89d3 0x189a051c0490145 0x13aa355c049034e) (w 0x12411c44eb8092 0x8de02482368473 0x8ea11ac0490469 0x1240ab423b8092)) (q (w 0x556024815482af 0xac20acc04902b1 0x12415642b18092 0xace02482b2855b) (w 0x283a250c0490941 0x12427346c98092 0x1c3e0248cbe89cf 0x2782279c04909e5)))))) (q (q (q (q (q (w 0x12451047a38092 0x54e0248152908b 0x150a3afc0490ebd 0x1242cd45438092) (w 0x213602489708b37 0x180a2e6c0490b99 0x1243a546038092 0x1ad602486b48e97)) (q (w 0x1cb227bc04909ed 0x12439b472d8092 0x1d36024874c8e6f 0x36ba3adc0490eb5) (w 0x12409d48dd8092 0x68e02481a28277 0x1e4a453c049114d 0x1241a347938092))) (q (q (w 0x15e60248578868f 0x276a1e9c04907a5 0x12427f494f8092 0x25c602489f889ff) (w 0x492367c0490d9d 0x12405541258092 0x159602485648157 0x36234fc0490d3d)) (q (w 0x12429f40d98092 0x186602486188a7f 0x1c206dc04901b5 0x12414c40718092) (w 0xa0602482808533 0x7a218bc049062d 0x12412441e98092 0x142602485088493)))) (q (q (q (w 0x2342120c0490481 0x12448648d18092 0x83e024820e921b 0x1402469c04911a5) (w 0x12406545018092 0x144602485108197 0x1f3a4b5c04912d5 0x1243c547cf8092)) (q (w 0xabe02482ae8f17 0x189a30bc0490c2d 0x1244a846278092 0x116024804492a3) (w 0x1b7215cc0490571 0x1241b346dd8092 0x1e603c87ec8093 0xd9e543892311f1))) (q (q (w 0x236627588d909cd 0x313a214c14d0851 0x24b460849738712 0x5c60a68170925b) (w 0x1f843cd81f702c5 0x20b43b687fd0f62 0x1c8c5cd835b08de 0xf402b80670dda)) (q (w 0x1f24258840f07aa 0x1e6a0b1c3a900d2 0x1ec409cc7e10272 0x140b189bc92f3) (w 0x1fe402b88a082c7 0x26160b188a18ffe 0x19643a782a50ff9 0x3cc54c84e90196))))) (q (q (q (q (w 0x134c461879b105a 0x12cc248850b09aa 0x19c3d883a9095e 0x58c3ff86ed0fc2) (w 0xd6c42c4163930a 0x58e01d8162854b 0x25ac0ce8bc710bd 0x1a5c3e481630076)) (q (w 0x1ff41d480691532 0x1ea43f081630a2a 0x217a1adc1631c2a 0x26435649858076) (w 0x195c3d883bf02ae 0x58c0338069106a 0x2502356c35b00ae 0x2eac0ca856b8ad6))) (q (q (w 0x15b4183830b1752 0x25fc2268ae7007a 0x47c3818637095e 0xea41ad86ad0f52) (w 0x38544c2435b82c6 0xea41ad8b330a56 0x19c497435b82c6 0x19c4bc456d80ae)) (q (w 0x25fc21f456d8ada 0x113430a443f8752 0x217c0b18005087e 0x10fe08a81630752) (w 0x4540b183a910bd 0x1a421f888b0ada 0x228221fc3a90ada 0x58c3d4835b0946)))) (q (q (q (w 0x209c1ea435b887e 0x58c1d4885f057a 0x24a20b1c03b06b6 0x25c3b242bd80ce) (w 0x244c15e409782be 0x2fb419f8381012e 0x3340af805706da 0x2cac0338163000a)) (q (w 0x1a41528744812f 0x19c1d484af054b 0x1dcc59a846e857b 0x15c1d48097057a) (w 0x2924573409780ce 0x19c02b8773095e 0x25c25183a9012e 0x34a437487ba812f))) (q (q (w 0x1f6c3e642bd8f5e 0x216415e83f5068a 0xea43fa863b0962 0x15c03487c902c6) (w 0x19c48482a5012e 0xea4484874512fe 0x180a15ec8a1054b 0x13fc31b87ab105a)) (q (w 0x196441a86570966 0x11bc15e8ab11532 0x2ccc595882706b2 0x58c257888b0a56) (w 0x19c01e80690f92 0x102c1d4855d012e 0x155a15ec3a90962 0x1f5424f89030c6e))))))) (q (q (q (q (w 0x15c1ea83450fb6 0x58c3fa82a5012e 0x12bc25983f5057a 0x21ea0b1c3a90962) (w 0x1ee424f8465129a 0x25c033805702c6 0x12cc15e87f5054a 0x19e01d83a9095e)) (q (w 0x10442564097800e 0x15cc10e81fc82c7 0x15aa10ec39319f2 0x84c31b81951b3a) (w 0x16646c2888b1136 0x882109c39f067a 0x49427388350b7a 0x912092c2cd014a))) (q (q (w 0x66a110c0150376 0x100c1a889bf08fe 0xbec29541bb8376 0x6ec40886350ace) (w 0x6ee110820d002a 0x1174110c2270889 0x7ee1cb81fa848b 0xa6e188829b0c3d)) (q (w 0x2ff2152c5030da1 0x13e215ec50b1912 0x3b449a42fb8e02 0xdb625980a286b7) (w 0x3a21cbc58b07a5 0x3b40aa43a9819a 0xd2c55188348807 0x11be29885c2887f)))) (q (q (q (w 0xf4204dc09b0c95 0x4143f0447f869e 0x12e445344a38fee 0x1414236867c89ff) (w 0x20d432b80451b12 0x14c604983428a0b 0x155e0f781f512c1 0x1bbc0f781f50e3d)) (q (w 0x7d654c865905e6 0x1b0a0e5c1cb0f35 0x2f450942f38c86 0x128472e8d388ad7) (w 0x16f604c82b08adb 0x18566c78d970b85 0x20c43f28e351531 0x110c544896e8d5b))) (q (w 0x1bc4020875c8887 0xfd44958749106a 0x3b45b68a8d0602 0x1640af80c302ba) (w 0x20c06d0032 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,282281158557949450902709796903),(1,220453289410566),(7,7261360160768925175141195976376392),(9,126455515504777),(14,1121499123901980838),(15,1058472921126355058),(17,6752269527285920596103),(20,995415378846400626),(21,455612715245090992391564951686),(22,37389000048894526669444388174794203183),(27,15503646766),(28,544759510679549847462653173908),(32,968361341327826977),(33,76171182131349937166835826),(34,1288079523354763275),(36,517963990765641781),(37,8633859946850014077069),(40,10671104079),(50,127005874872366),(51,14698537099),(53,70730425570698807533109279),(55,117661637206154),(56,1288079525166702614),(57,8671005660769177288818),(58,11142914363603156426799),(60,842273747042017394),(61,12618009843415447429145),(75,14698537094),(77,14942002325038624227334),(81,517964540790104090),(85,11437373171306787553299),(91,7505387883296789250697935456788507),(93,15503999114),(100,1053968771273375823),(101,563012083009683516),(104,2147737626),(108,4243233078744349106255),(109,20106885893416393068330141798646513702),(114,7859263322892843270280),(117,614090803631881119930512515220),(123,15772377202),(125,1035949424760234190),(131,1824007880823758854),(132,851248505401106459),(134,123155504037921),(140,70730646661362233630933022),(144,886401642377635721902182293551),(146,4464630028179209642009),(150,86871888511009),(151,102265185861665),(153,972895731106177048),(155,126458200178762),(156,102265050628127),(157,50583642456090),(158,968376736504078470),(159,69521389070625237620080840),(164,8322293839),(168,101716906573991),(169,17594266632214),(170,157232310509594),(171,157232310509590),(172,157232243359766),(173,15772434566),(176,86871888822305),(177,990912328974418034),(178,1035928528602734689),(179,86871620321313),(180,117661637206151),(181,7708211984171665776226566818062434),(183,126458199138378),(184,74961555096721893122908191),(185,123155973865505),(190,14905446625006609326090),(191,12765664862997775466522),(192,10671235151),(193,1695790),(195,1013430876934217881),(199,8855491093358417764400),(200,10603462682),(201,222104838832168),(208,1013430875927609497),(209,11437526317883373985814),(217,9298276019114752237646),(220,8671010155020405497970),(221,1058469619772547207),(222,114852565094406978030247963),(225,8523413684433464967302),(226,71032730763038616022532234),(227,8486322025807343861928),(228,1117019163707097185),(229,47152719195987748139262007),(235,1612345298024603689),(236,127006882013353),(237,9150638968851158327395),(239,56523739202121217682391154),(243,100061396852762),(244,4612231017210795745367),(250,18136064257743956060880902),(253,13355924648407215857675),(254,17531121683048928624328710),(257,544999334170386520),(258,8671005642625155195053),(263,4612231017210392829981),(265,72846451569883784362279086),(270,60149737269758787654810196241998233606),(272,48384350765078),(274,121510666289355),(275,343),(276,1058470170803470504),(280,8892389092256384262289),(282,1360113478899417126),(283,166029477404714),(284,166029477404710),(285,166029410254886),(286,12215263399),(287,2039932),(288,4612231017211802509372),(290,119302850756630),(292,1288079527045750803),(294,508963386433069073),(295,4132304886632550826000),(296,896306371617738378730550288463),(303,4868273538020280254278887917363340),(304,562982392370012186),(309,199018786078797),(311,17531416866987303042629638),(312,52178324404540922302229504235372142623),(315,100617462112370),(316,102816485367922),(317,102816619585650),(319,100067639189619),(320,37783396492986988374745143),(323,136903090692231),(327,1058472919313989746),(328,1747449987975569480),(329,37782879731931553494065183),(330,16980508878),(331,1116996623853338792),(332,37783101309035419481268255),(333,114859537981668596111482906),(334,66497598520821549844570252),(338,8671010161618616500338),(342,1396146674501828646),(343,767611684168065468537604784168),(344,1396146674501730326),(345,1396146124410372118),(346,72544072541012140537995378),(347,9298240006267967332491),(348,8634058128876406464538),(350,96217871425569),(352,1058472920589369458),(359,4464512927989814886425),(360,584378731273543600310540943520),(361,109412029908202684592807978),(362,4427475311459307946008),(364,1017933926738837618),(368,8523409193480435769459),(376,1414163272303001642),(377,179771359182854),(378,8892389116448727556210),(379,4462655047742850250367179798225035),(381,8701777716707368020838010344628256),(384,123155772473377),(395,563013732679770189),(397,13892640814),(401,1139514621117661341),(405,91282533493061179851276335),(406,12765664863547799822362),(407,1288079525166710815),(408,56628540203050),(409,11437373169657520209951),(410,1288055334098952214),(413,25995004526041467670028294),(419,37783175096029308653264927),(420,1612345298024849481),(424,1085468127255675049),(426,56826829549478661405584010258208637000),(429,698121168120897578),(433,55315034689386229911437448),(435,562999986703556637),(438,995358745675096090),(444,4192877687674215211631825992392432482469347382),(446,1058466323519627468),(447,1032479775902164654429017956383),(449,5030631863352923613366808732680307),(450,123159194951713),(451,9298240006267967348906),(452,968389382498607239),(455,83566574952471),(459,4612194984015260409898),(465,1053963273782313099),(468,4381530368342877992108847482863750),(471,6368825186185023938097789209231366),(472,8634062630277010899082),(473,1053962173465329862),(479,132501755527201),(481,121509928083654),(482,129207784546474),(483,1085495068377850032),(484,12765556771658379026443),(488,183623744045126),(489,486447589735653418),(502,8338910223695779127410),(505,3542153207406987378704),(513,157240564908063),(515,34457559077345613054541842),(516,846853145309220565352855535686),(518,118211795902578),(519,120410819158130),(520,120410953375858),(522,117661972979827),(523,119860996235379),(524,13208949747138566045766),(531,8117553800061971415155),(532,968374535667851295),(533,124259109585010),(535,1585320401323098144),(536,124259378307186),(538,1121523315909517519),(539,1558296054712582170),(540,1062978719843836079),(543,56630687948874),(545,309521584070553929409513275418),(546,1540279456911474710),(547,1540279456911376406),(548,76170997447705630625464474),(549,131953543487632),(550,14161666199),(551,1558296054712647754),(552,972895730905194647),(561,1837521980254511180),(563,29319808824934975241019398),(567,111829918476949987696984103),(570,1117019166458962054),(572,1292586425544015904),(574,1013431426891849943),(575,1504258905692782599),(577,76171477238713925323776114),(581,66496713050082214595928203),(582,9150634522432981614804),(588,111829881506892948152139803),(589,1558295504352788506),(590,2147737622),(591,53332488683552),(592,563016481593032760),(593,119859249930267),(594,1062978720179241074),(597,134155586650226),(602,1139534415481421978),(603,97863179329587),(605,103367400792108542871592982),(607,4888632708068129704853648545235079),(608,104576695600647841765367834),(614,37480131907821365445066780),(619,12618523262569463603279),(621,1139539913039519898),(626,74962256293718160435232903),(627,30790016974870),(628,413),(629,66528238829624),(630,134154512908402),(631,2914833287466285522969),(632,986407080079573106),(633,420),(634,76170591763467142023053466),(635,563013731606028348),(636,7140032177226189398194071995605024),(637,120960977158283),(638,100065759469599),(639,4612231017211466883163),(640,34760196396652087224778758),(641,129208120270962),(642,20106541055307373028807192243696033815),(643,26599578080272879938953242),(644,9298240005711164497980),(647,424),(648,517973337956999210),(649,32438948806682),(650,15705333875),(651,1053968764427460658),(652,136351858401432),(659,124808731189362),(661,15436898419),(662,134705409843314),(664,918844285683703957),(669,940939013525403965817992208413),(670,3383355),(671,20771520163811004558456401839370944518),(672,8338910223695510675570),(673,517972787932479526),(680,113652235457531251960594505),(682,1062974317032202355),(683,17833574512392270791196678),(685,1010267275345448851108805279782),(686,986406529451376754),(689,8670811988941159620775),(690,50031738748959),(691,9298240006267967332527),(692,13356357008817132494946),(693,64986551926765506207555719),(694,6288079354822128305727094372368439),(700,58830449360938),(701,8670956121173276180594),(705,1017933926604423282),(714,106390084357094681826557981),(715,12618117929806504124441),(717,63779392733266),(719,8523328116583991533599),(720,9298276030116244635762),(721,8670811988389457387634),(723,1135037413930401981),(730,136355079987377),(732,542279700448223087761007190156),(734,1396198901371297830),(735,842273746773524594),(738,1013430326775767197),(740,8043753311868605218931),(741,8855495628299160641650),(742,68727262249052),(743,15772475506),(744,124259646742642),(745,479159448337096243073358752232683485192224),(746,8523377665534265466995),(747,1017933376915914866),(752,986406526565720217),(755,36272091640008665385730100),(756,931043344219167655751412547668),(757,1121520564580032626),(758,124252666609715),(759,30238650351638),(763,8117553798412569755763),(764,9003029041347177382002),(769,563016481593065532),(770,8670983144970533838963),(771,968376734893449369),(772,131957033476273),(773,299608995853370561062601113606),(774,623994324019996184869802205299),(775,8338914727845095194738),(776,12618117929805699014681),(778,4126059831970073725397927969633190445918314540),(779,37783175023969513712836634),(780,409868250168680467),(784,57181517660198),(785,16979337295),(787,11437526309087280939033),(788,824254950284402785),(789,130307833176253),(790,8080597252170094690443),(791,3473467),(799,213856219643910),(800,47834259308566),(801,216055242899462),(802,218254266155014),(803,213308745809960),(804,34456525915544702910005266),(805,222652312666118),(806,224851335921670),(807,224853617901608),(808,1017933926738862194),(809,1896072624640409638),(810,1400676665629884454),(811,3514655),(812,3547451),(813,103915929870504),(814,3350807),(815,3350811),(816,3383583),(817,27808651527885493341773846),(818,66527433523256),(819,837770147146154099),(820,1080987069697179706),(821,3547423),(826,3318049),(827,216057524879400),(828,218256548134952),(829,3187043),(830,213310893555784),(831,623996741244247920398138277975),(832,1269894),(835,3350823),(836,17531343052985563827470346),(837,1040449724912812182),(838,4612194984015730008106),(839,481918149437308975),(841,6936818041063652671602),(842,6899902034917157068915),(843,3547439),(844,2213875024315052974109),(845,168778524885032),(846,7626493056676983223126425174900808),(847,129660504260980009196576794),(848,74962256311735307723989106),(849,8486326530504804843567),(850,3449143),(851,129207784136843),(852,3547447),(853,93696215596118192817561625),(854,8634085135073625374767),(855,9298276030114096889970),(856,13872496542762679066649),(857,10551929453568162258970),(858,26391433527334),(859,3099395317538511470598),(860,222108463186019),(861,3285347),(862,222656742391880),(863,224306009833544),(864,94905289007684416478355482),(868,563003285842886688),(869,1099002568590942322),(870,846779546565165170),(871,63779392602162),(873,3514703),(874,120410952753266),(875,27506272503542194532073478),(876,3187027),(878,522480784801194034),(879,8301958157414907936913),(880,12987070831177367224352),(881,8338770595064497520754),(882,3514711),(883,986406526230118514),(884,56628540211247),(885,123709622419609),(886,12550856818),(887,32989308600346),(888,3514715),(890,1058449279075721350),(892,1139534963089514610),(894,16107429985),(895,131953543487662),(896,3514721),(899,396364600662482975),(900,1824024375511933004),(903,43435675926559),(904,3449191),(905,109411771653779054783848495),(910,544759209075239204665674637457),(912,517946946456313882),(913,1058472919582457970),(914,940872213068901052624216424520),(915,1400966),(917,3481969),(918,307045703955184262902547415072),(919,128658296430691),(920,3416435),(921,3449203),(922,138548934877277),(923,544997684231733304),(924,1058472919582482546),(926,129207314800733),(928,74962256293718162583183475),(930,123709890977992),(931,3449209),(932,119861196939379),(933,50033081270342),(934,563013732679901276),(936,8043748803868984664179),(937,7140032177226632345236223594078240),(938,69521278376644494559854707),(939,1013430876128936089),(940,76171477238698530349047922),(941,563003285641101341),(942,12766200861180406939674),(943,4243215057748501389391),(944,842273747377414258),(945,9298240005716868702286),(947,1062978718434410635),(948,1080977172481572918),(949,1040455773166362759),(951,542278793642921171429886263318),(952,8080642274973436698738),(954,8633724794875492786192),(955,69521536658088626178605256),(957,7018308004812538888719964559761467),(958,986391685037809803),(959,104576326593708772664172570),(960,8670960626972396986483),(964,963870386419859479),(965,9298276037814301646908),(966,37783101309053563839307835),(967,846820506821127387566534443087),(968,1044962121572802695),(969,463919145969901590),(971,113652309244507547402813528),(972,8633923006042299809964),(974,1035927980456927274),(975,16980230241),(976,8523413677836462268531),(977,481935743771099215),(978,14497276042),(979,32644945142697762320941103),(982,990912328974811250),(992,69823546729544850863652978),(995,500184299868538469886584078382),(997,481918149437284378),(999,70729761325728686972256298),(1000,2454453841690544221455374980022290),(1009,103366957998188231465033759),(1011,104576031409769848825667615),(1013,8597218666330316988586),(1014,842273747041992818),(1016,70730241085243671794761843),(1024,109416273159295822887477290),(1028,9298140911124588765262),(1032,102816619225202),(1033,7505070978810781986970028349177906),(1039,927828387811295254),(1044,6936818044912748806259),(1046,138550948626493),(1049,86871552294938),(1050,428),(1053,931005871798913197877985361976),(1055,1058473471284396146),(1058,15090724729618744729610),(1060,64985297241889630476427338),(1062,4464580488031405129753),(1063,126458200178759),(1065,846779546565034098),(1066,119861331779699),(1067,118207768879242),(1069,8523382168580378509426),(1070,8264979067335235330075),(1071,986405979695562867),(1072,972895730905170071),(1073,119311441690777),(1074,2072782),(1075,13872496542763753201752),(1076,851283145722814619),(1077,972895730905047175),(1078,16107815056),(1079,986391134678147211),(1080,968391028141899890),(1081,8080516178031825715357),(1082,856720399398518237010145697818),(1083,3088695),(1084,4612167953620597448730),(1086,109412398870107956041179215),(1087,70730241089747271422132338),(1088,3481959),(1089,990912328639283339),(1090,224307956056143),(1091,1058466873409683663),(1092,13893189703),(1093,127008023109834),(1094,9150666051479267770566),(1095,70730646877534465519370282),(1096,1663110),(1097,129758144094347),(1098,8707854111270720045196),(1099,4462669911486872350414054800588938),(1100,129758144315531),(1102,28110587807869520008265734),(1103,108203325485551235583762470),(1105,8892371075658583056529),(1106,113643491678320666228826199),(1107,563016481593196636),(1108,118210990121095),(1109,12618090910408166268998),(1110,1040440377856114857),(1111,1360145915297792047),(1112,8634112154473709068347),(1113,127008090284167),(1114,14020088512500382261301),(1115,4237642543515028428393852329292736487647207468),(1116,12618036865563303231567),(1117,12987052816778924843040),(1118,86867525984283),(1119,1035928531555958934),(1120,88521223381088),(1121,121504357154906),(1122,123155906789409),(1123,108207494967663784778072111),(1124,4243233054552609906714),(1125,1117015867454496920),(1126,13651540942794041221170),(1127,968361891486449817),(1128,4612231017210728374301),(1129,517963990832963606),(1130,1135011022429913265),(1131,8302021240799134081227),(1132,63473070155292609173970966),(1133,1013430323218956363),(1134,1135026959375073312),(1135,102814874558598),(1136,9335038905074752634913),(1137,31133049957884130555592735),(1138,16107225185),(1139,3481903),(1140,13892837510),(1141,481917599077490714),(1142,11142342353119804121105),(1143,120407194820742),(1144,8670960626971792859293),(1145,3449175),(1146,67707963308071667656384545),(1147,8670987648568080588967),(1148,416),(1149,12618554848791562485782),(1150,8486344547104082747565),(1151,8892109854235006476424),(1152,1302641),(1153,9150593984536427307062),(1154,3416445),(1155,123155772538913),(1157,1000369195234265582234898202696),(1158,4612203994514123972650),(1159,1013430326775996573),(1160,102816082649222),(1161,1013430327178428573),(1162,102815008776326),(1163,13892722826),(1164,119857236672543),(1165,123147517157401),(1166,68010010345069779467100183),(1167,1008920126588764193),(1168,36573843362474465589395478),(1169,3416411),(1170,1085494517078286505),(1171,14832607381),(1174,995415378645115086),(1175,86871888756769),(1176,15100354663),(1177,13651153631026661310514),(1179,13208413754460270542886),(1180,1085496717980688557),(1181,8634112177563386011744),(1182,1085494515534741673),(1183,66196252509633430609363084),(1185,8154429270511809306781),(1186,1135030266030686301),(1187,109416789487935323655462954),(1188,129206173802669),(1189,36573880323514957748928556),(1191,66194370657973198062354454),(1192,240187873930778819719017537562),(1193,136351858475181),(1194,9298154412583192723617),(1195,8486484158686758821927),(1196,1058470171138973835),(1197,1135043461982617789),(1198,102816753819802),(1199,1121523315238363340),(1200,1918659564040838266886),(1201,32340684347767820887670790),(1202,100615582834826),(1203,108202661326189092844003375),(1204,9298275992726473170974),(1205,1360145915297783846),(1206,1058472921126330575),(1207,13651153631026661179442),(1208,76169927396920719559032864),(1209,118211594346631),(1210,990912328639144095),(1211,14020088509751603503133),(1213,15772434571),(1214,131956429406352),(1216,3481963),(1217,3416427),(1219,186372858675272),(1221,1695903),(1222,1058466323049865370),(1223,13892837422),(1228,8486470663288824971398),(1231,977398780709625990),(1232,972895730905194646),(1233,1013428127551529110),(1234,118211594494102),(1238,842273747780182166),(1240,1058469622188712090),(1241,16107307087),(1245,1058469622188753101),(1246,132506587684998),(1247,72844680538322124993282214),(1248,129207314800838),(1251,35063091916325800731099158),(1252,123703179255923),(1254,123709622509772),(1255,118209782145162),(1257,968389382498336906),(1258,1058448728715903022),(1259,123155906756641),(1260,138546586230899),(1262,8523413693780991590574),(1267,14020088509751536082989),(1269,13356005721448725102666),(1270,12765709902292852490266),(1271,1824026575072108616),(1272,856711332602670283501880361034),(1274,1058466873409265803),(1275,1040449725517127830),(1277,1013413832088191132),(1281,1085494518957400233),(1282,8043600154838469697559),(1283,8633918497494601515146),(1285,100617193595030),(1286,4787223137138912663617736597930120),(1288,119859250970779),(1290,67707963312575267686416417),(1292,129206509461638),(1293,118761685926023),(1294,129207314800775),(1295,1013430876934185105),(1298,1035945575932575944),(1302,26297235985448724523532298),(1303,13208413754460270772294),(1304,846820507706706249576388157522),(1307,123323420671523352985853984),(1310,8560329705974331457736),(1311,1040455772629491847),(1313,136351656902713),(1314,1058472370632253645),(1315,8671005660219757420744),(1317,98967926202513),(1319,12765628834750780792858),(1320,139098825392161),(1321,8707921672962785788108),(1323,7969808679346279465096),(1324,1558295504352813130),(1326,195164521971718),(1329,120960976576539),(1330,1040449725516931207),(1331,1062970472096956555),(1332,1053955572166901857),(1335,9298240006267967611082),(1337,9298240006267967471818),(1338,1288077325875019807),(1339,225331384385924658206408327174),(1340,198467486580808),(1341,129207382008015),(1344,463903200903553035),(1350,14430126215),(1351,981897978128900186),(1353,931039717331005828323848421448),(1354,8634112154473641828406),(1355,139103053611165),(1356,432),(1357,114852565094406983399596124),(1359,1666456668710273139),(1360,8670947113974021800089),(1362,824258249557745814),(1363,1040455773166428295),(1366,972895730301067417),(1367,1044962121573015718),(1368,842273197286178931),(1369,1058466873409249419),(1372,13825605729),(1373,1058466873409495179),(1375,127008761258150),(1382,355810211233259542),(1383,123709823385689),(1384,1845914700889494800027447644577810),(1385,14497276039),(1386,1013430876867133593),(1389,118761684885527),(1394,139100906021032),(1395,121510733349021),(1396,1040450275608092807),(1403,1085496717980852429),(1405,71032730754029767500349595),(1406,1040450275608289415),(1411,65288746528717261354746001),(1413,87971601760283),(1414,118211594469399),(1418,129206509478086),(1419,124829228345221518832894039),(1420,13893156939),(1421,1044962122311327951),(1423,1040451924875927757),(1428,1695889),(1430,127008090284239),(1431,986399382491603098),(1432,129207784521867),(1433,129207784562827),(1434,127007486197961),(1435,1058472920723677391),(1436,14020088512500852293692),(1437,13208413748962376736809),(1439,121510599155912),(1440,127006881923177),(1442,7707625170669437061222499319775321),(1443,1117015867454570701),(1444,1040455772629557383),(1446,9150666051479267909830),(1454,1117024664621359281),(1455,37783396502006285545832488),(1462,1013428126947156118),(1463,76171219020335035855536300),(1466,14020088505352482938909),(1468,103916399558813),(1469,1842004685268148230),(1470,1824007878944710662),(1471,123709890822301),(1472,102816485294234),(1473,13651153631026661310546),(1474,1139531114798727325),(1475,1058449279075868826),(1477,12617969311018801094687),(1481,71032730812578761746538634),(1483,1040428282691272873),(1488,8523382168583801094294),(1493,1135011021960126620),(1505,1135039063399309484),(1506,8670879544034477555811),(1507,1040455773166624934),(1508,1612398074918617126),(1509,1040449725651321031),(1511,1666447868322136114),(1516,11437499272096421175334),(1517,128107534688406),(1518,76171182131347190535766170),(1519,76171182131347188388020378),(1521,15503999111),(1524,11585118260682304167978),(1525,30829600828698431366184966),(1527,13825351777),(1528,15034073201),(1529,15033311311),(1530,16106922063),(1531,968374537145409671),(1532,7563957791726800871560),(1533,16107962574),(1534,123155906691105),(1535,8855491084563197567006),(1541,1080977170870575134),(1542,164378196393990),(1543,1135030266232520905),(1545,96768768688283),(1548,846779546095444138),(1550,213862662881379),(1553,96768433111086),(1554,16107962512),(1556,1302574),(1559,100616522227758),(1560,1974368),(1562,15034073105),(1563,15034073232),(1566,16107430032),(1567,102816753819818),(1569,9298140900131283918875),(1572,101716571013289),(1573,1139539913509134509),(1578,1080983771161567322),(1583,16107815009),(1585,1135028616763613340),(1586,8670987648569691291822),(1589,1302673),(1590,15101182096),(1594,27506272503543844001349638),(1595,124258908258418),(1597,1843312),(1602,11745239178),(1604,1433745),(1606,132503232192687),(1607,990912328102027403),(1609,13577348635934797389872),(1611,990912328639144093),(1622,1117015867252736089),(1627,7895918098815776399390),(1629,846779546028163206),(1630,74961665934843113161072789),(1635,1135020365459718241),(1638,224308023345251),(1641,12349530247),(1642,13356577678601401155626),(1645,9150666051479267508390),(1649,2103172047373022330904),(1650,1058472370967634059),(1651,824246703410593945),(1652,8707921672960638042284),(1654,9298212923639857995875),(1657,74962256293718160435437736),(1660,13355924648408021327914),(1661,1974396),(1663,1013431426757615773),(1664,842273747646120104),(1665,9150404784419448447030),(1667,13872496542763753201720),(1671,990912328102273181),(1672,1058466323049701515),(1673,6899906535768945041562),(1678,1044962121572728967),(1680,10671497350),(1685,120410617364555),(1687,8523238036351483216022),(1690,968375087236694151),(1692,11437499272096421175318),(1693,842274846889312426),(1695,8486430115490425069607),(1697,8265123242997524987979),(1699,118761685925911),(1702,11437373169657520111647),(1705,87971601793159),(1706,6899911046515666370695),(1712,1693419988130136137),(1714,1837537373954220104),(1717,15089702393262884872232),(1718,1842038771873669164),(1722,100617260679191),(1724,1040455773099507878),(1728,1751932692720738310),(1732,1751930493697449994),(1735,11437526291494759424041),(1738,117581244339748101895807014),(1752,9298001285247925452954),(1761,1040455772226789511),(1763,12618469225971206258775),(1765,119857371906203),(1771,846779545893945483),(1772,76472675437228434505547921),(1774,720655664368648241),(1782,940910601039015841510602686524),(1783,111829881506892948957519927),(1785,86321394720902),(1793,931005871798895159290219675704),(1794,74962256293718162583183510),(1798,119857237205085),(1806,69521167673662056447795350),(1809,3874072990348069928984),(1810,127007486197846),(1816,720663362091008139),(1825,846779546028187782),(1833,113810124709985),(1834,118761349890134),(1835,945838393240854617),(1836,1139531116342124698),(1839,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2567521 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b0e22c885508b5 0x434368c63b1879 0x2b9a020c04100b2 0x1044eb88c51152) (w 0xd7c05e8b6c8e07 0x1c0c26a874502c2 0xb449f435f8082 0x16c37f87c9012a)) (q (w 0x13423b863b0106 0x12040b08167139a 0x1040af835f0a36 0x13414e86de8e07) (w 0x1c0e0088702853b 0x129c195852b15f5 0x5c54686670a8a 0x1a5c05e87c90032))) (q (q (w 0x16c08b86d51532 0x218c02680830486 0x275c010815f118a 0x199e020870317fa) (w 0xf2c33385b116b9 0x121c1af8a8d094e 0x2314431804d0106 0x2ff44eb802102be)) (q (w 0x1422253c0410e06 0x10446288f10642 0x2fd43564509861a 0x97428488d509b6) (w 0x51c048822b0336 0x1f243f984a70b72 0x20c02d805d0486 0x121c4318803009a)))) (q (q (q (w 0x23141af86d502be 0x1c0c4eb8bfd0042 0x78432d435f8082 0x2b4a253c083028e) (w 0x1ba43fd435f86be 0x2ff402d87c90486 0xa5c0a544db8082 0x66c04883630ad6)) (q (w 0x121c05e88ff04ba 0x1340af80210106 0x12045fe88c510c6 0x129a0a5c04115a6) (w 0x1f3440882c30252 0x142da854509b6 0x6400b8487017a 0x52c37f835f0e92))) (q (q (w 0x20c02e8a8d1286 0x1340af802100b6 0x12045fe88c510c6 0x1b7a05ec04115a6) (w 0x1f2437f802d012a 0x33fc23b808300b6 0x273431d8167009a 0x5840af89d715a6)) (q (w 0xb60088041017a 0x23140168c8f000d 0x1fec2af8aae8083 0x1f24121823d0dd2) (w 0x11c0af82bd0106 0x9c462802d000e 0x2fd41518bfd13ae 0x1f2205ec7f30ff2))))) (q (q (q (q (w 0x90c2c288e50d5a 0x88c11688ff00aa 0xd8c583819b0106 0x57c05e87cd017e) (w 0x9c02384dd10c6 0x19c5fe89d715ce 0x231401680070082 0x2f647088048083)) (q (w 0x122c0a3809111a9 0xb44484129808e 0xb400340418082 0x13540af8ad48297) (w 0x10b41d142238082 0x59c023814305ee 0x52c08a8ab30446 0x4bc020815f09aa))) (q (q (w 0x45601688ee8083 0x1e140b680530ed9 0xb43cd8007119e 0x135427d416d82be) (w 0xb408a816d000e 0x5b6029810c822b 0x10408a814b0bc2 0x88c69083008447)) (q (w 0x1060208115005a 0x2a6434b8ddd0471 0x5740208126822b 0x14c48380b902be) (w 0x117459641278602 0x57c718814a8447 0x49c635810d0172 0x14c0a5410d8da2)))) (q (q (q (w 0xc94191410d821a 0x8b622889a2824f 0x120411ec51b16fe 0x57c0b38bfd125e) (w 0x8b45bf812e857b 0xc8e086815f0a36 0x247a192c0630f91 0xc8e0868323005a)) (q (w 0x200c01681650ff1 0xf121afc3230902 0xcc429c81ed0a3a 0x13cc3888b15068a) (w 0x25ac3fe43c5834e 0x1f340d383c508a3 0x1f2454c869706be 0x11ec1a187fb0fc2))) (q (q (w 0xaf40318323090a 0x6541934323821a 0x225c031825f032e 0xcf4271804d00ae) (w 0x65c4e6823c832f 0x275c0b086350c76 0x1040af82bd0646 0x24c43fd423d821a)) (q (w 0x1dea12fc5db0bf6 0x20ec25987f70f1a 0x117406a851b1c06 0x13a4378874304be) (w 0x18ec0af85db106a 0x50c14e809481ab 0x11dc4e6804d1422 0x35404ac0290a36)))))) (q (q (q (q (q (w 0x1e1440287f30082 0x59c0b0815f0c6a 0x434401823d13ae 0xa7617b814281ab) (w 0x57c11e80410129 0x4344eb816702c2 0xbde2c488a6812b 0x117428d82d10966)) (q (w 0x14ac274874304be 0x201440180d5012a 0x1040af89d70c6a 0x29ba04ac23d021a) (w 0x1f2206ac51b044a 0x90c195825f9912 0x1a5c06a8df30106 0x1dd41e840d59532))) (q (q (w 0xe2c1e842d187c6 0x1fcc3ff82d114de 0x1d5405f80d50fee 0x20d41a283810da6) (w 0x1ddc07d8c630b92 0x120428d863b0c6a 0x8f4020802d02be 0x1fe206ac52b012a)) (q (w 0xdac2e440fb89fe 0xb4529833d0682 0x201407d85890a56 0x1043fb8803047a) (w 0x13dc3fc42d181aa 0x147c16985c305d2 0x23e439889830ffa 0x33a2169c8030bb6)))) (q (q (q (w 0x18f42db825904b6 0xb4422e85fb0a92 0x16242ed8bfd0a56 0x201440180fb05a6) (w 0x1fcc3fd84e90e86 0x1f8402087f7047a 0x2fc212dc10d01aa 0x18cc3ff823d01aa)) (q (w 0x166431e40d584b6 0x96e1d283cb0b3a 0x96c3fe87e70f61 0x11c41a86f110c6) (w 0x3764094425b97fa 0x295c0f08a110336 0xdac1c080e90106 0x26641fa825b08b2))) (q (q (w 0x1fdc3f0802902be 0x1c02387f30082 0x4b4016823d012a 0x96e0868bfd01aa) (w 0x90c52586e90f91 0x11c04880d70106 0xb4e508814285a3 0x96c05f87cd05a2)) (q (w 0x2ff43fd8007008e 0x434096802d02be 0x25406a80410052 0x3540148ad5047a) (w 0x1040af823d012a 0x356508848a812b 0x57c05f82d10f99 0x20c5088128847b))))) (q (q (q (q (w 0x8f422c425b808e 0x247c508836b0286 0x9c02384870ff6 0x18c4016800704b6) (w 0x2ff44eb8041118a 0x4340af80950c72 0x303c02b813e847b 0x1040168007047a)) (q (w 0x18e44eb848717fa 0x25604a8631021a 0x4ba09fc5db0bf5 0x57c28d802905c2) (w 0x254596810d0082 0xb4602a87c8847b 0x195c1fa8d4702b1 0x128c3d888350276))) (q (q (w 0x1043fb84b30f62 0x24c06a42e1821a 0x10405f8455082e 0x8f40038bfd118a) (w 0x356170802d021a 0xe4076830d0e41 0x18940a340398286 0x96c01f8a110796)) (q (w 0x105c1a1845501ae 0x1c023815f0126 0x8f45fe88c5005a 0x1042ea82e1021a) (w 0x3543e68039012a 0x11c3f0804102be 0x2ff4462802d000e 0xe6170810d047a)))) (q (q (q (w 0xb4a06ac2590f91 0x1c023804102be 0x8f45fe88c5005a 0x1ab20a1c2e1021a) (w 0x1c8c12e818f07be 0xfc01e81270f92 0x20c12d82431496 0x1043f0815f01ae)) (q (w 0x11c04a8b2d0fe6 0xb845fe802d000e 0x23140a180910072 0x3a201cc10d047a) (w 0x35e012808303c2 0x35c0cd822f14cd 0xe422c835d0686 0x1c023809502be))) (q (q (w 0x2441708bfd005a 0x8f446281430126 0x284450a4039821a 0x11c170803901af) (w 0x8f44628bfd000e 0xe60868041005a 0x1fe41ef83db0e49 0x4ec1c9890507f6)) (q (w 0xd14076874b11f2 0x37406f845b0282 0x222c3f984b302be 0x2a5c40285db167e) (w 0x121c40188c5090a 0x2c08a40dd8902 0x1fe425181590a02 0x1f2441a86570f62))))))) (q (q (q (q (q (q (w 0xa449680dd00aa 0x12cc59f888b0fe6 0x11ec04a815f01ae 0x11c02087f7090a) (w 0x2ff4462802d000e 0x35e08680390902 0x12cc54b8b391009 0x1c4c3fe40dd918a)) (q (w 0x1c7409485890b3a 0x260c48280dd0796 0x11c3f0815f11f2 0x1e9a06ecbfd118a) (w 0x1c743fe85890486 0x37401487230796 0x15450887f30f92 0x25448f803f007a))) (q (q (w 0xd0c02087f70fc2 0x121c401847b090a 0x23140168007008e 0x43401c848117fa) (w 0x3ea01cc0d7061a 0xec14e40d78b12 0x37601b8a428077 0xed41e5822f0b49)) (q (w 0x8cc06e84a1003e 0x65c01d889700fa 0x11dc67f804d0c76 0x2734402880308ba) (w 0x59c31c8635047a 0x25401c89d702c2 0xb40af8041021a 0x45c448855c8073)))) (q (q (q (w 0xee01c88c5005a 0x15c0238029028d 0x10601c815f0226 0x1f243fd81a70229) (w 0x11c0af80550e46 0x9401f8bfd118a 0x10418e83190336 0x8445fe803b13ae)) (q (w 0x52c08985a30f9a 0x1fea020c039118a 0xd0c3748a0d06ba 0xf2c12181e510c6) (w 0x1e43e6815f0106 0x23d404980550f92 0xc7418c819b004a 0xb448f8029142a))) (q (q (w 0x52c02381130076 0x2ff44eb8039118a 0xc8418e80410b4a 0xb448f8029142a) (w 0x52c02381130076 0x106462803917fa 0x94020825d0105 0x285418e83190336)) (q (w 0xb40af891f0052 0xe4089803b13ae 0x2ff4462814b008e 0x24418c81408077) (w 0x15601e814a8083 0x52c02a803f0075 0x1c0898dd68077 0x231401c802d063a))))) (q (q (q (q (w 0x1f6183803880ab 0x1fda041c25d17f1 0x1ff4316876701ae 0x200c04187ff0482) (w 0x57c242848710c6 0x66c01281130076 0xc345fe89d700aa 0x231401c8321100a)) (q (w 0x44c558803a804b 0x2c1a01dc039118a 0x1540cd803b017e 0x940af89d717fa) (w 0x2314089804100fa 0xf40af803913ae 0x2ff46f9802d000e 0x180a012c02d118a))) (q (q (w 0x33fc14e402d8966 0x24b201dc04708ee 0x2dfc26a84e1045a 0x3643fe40418a36) (w 0xa429587fb0b0e 0xd74112803d0fe6 0x114c2598b7f045a 0xec020890f0fee)) (q (w 0x59c01c815f0226 0x9406781610296 0x59c089803b0a36 0xe40af80cf02c2) (w 0x2ac201dc14b004a 0x2dfc1168029007a 0x243c22a80bf0a36 0xe40af81130082)))) (q (q (q (w 0x10601284810296 0xadc55882f70aa9 0x176c3a687fd0422 0x18e431d88030ffe) (w 0x52c31a88050072 0x10409687b10852 0x12cc012803b0f0a 0xec3c28481143e)) (q (w 0x31b4012403b804a 0x9601d82bd0076 0x9401dc9010ffd 0x31ac18040418c76) (w 0x5ca023c041004a 0x9402080470c0e 0x194c27940258072 0x87c30f403981b6))) (q (q (w 0x1af42d681930a1a 0xfac2f183e516be 0x1d0c16582c90bf6 0x13a433289050e52) (w 0x4ea020c46511f2 0xe6a023c15315b6 0x271a02ac6450d8e 0x1f61fc85df08be)) (q (w 0x253a041c371088d 0x98c159409181da 0xc40198578812b 0x35e13682b2817f) (w 0x36e0e981cf0469 0x1f2206ec2530f91 0x28c3fb40df8402 0x98c25b40a38946)))))) (q (q (q (q (q (w 0x3ee0d389670566 0x4363fc84fd0f61 0x4560ef831d0d25 0x31d43268ccd0691) (w 0x4a62e587c8824f 0x5061fe84b90cc5 0x1b94455837106a9 0x1eda0a1c835093e)) (q (w 0x1ed43dd87b30ebe 0xf6c4c384088297 0x127c47983bd0986 0x2174412417389e6) (w 0x190c08085ee831f 0xacc16581ab0d06 0x2a64354826d1a72 0x6ae47988fa832f))) (q (q (w 0x2f620efc7a119e5 0x7862a4860110ee 0x1b2206bc0b101ad 0x94c47e41e588ca) (w 0x53c1b6851a8403 0x57c455864108ba 0x8961fe88350dca 0xaa020c54b0081)) (q (w 0x2c43e6402b831a 0x8b652e8524831b 0x141211ec1030dad 0x128c068424187b6) (w 0x14840f48cfa8487 0xf24057864d0e1a 0xff412480710fce 0x943fa87e11006)))) (q (q (q (w 0x23e4491852f0486 0x94e3fb88350cae 0x1f443d142598b9e 0x1fbc3f488bb07b6) (w 0x310c1eb84b90dc2 0x3440c7810501fe 0x20d4380825304b2 0x119c09d418f8c66)) (q (w 0x23e449184b913da 0x2bc3fc80250fea 0x195c319880500e2 0x1fd43f08105106a) (w 0x18ec3fb818f004a 0x88e11187f4831f 0xeca129cdc707a9 0x1ce40cd42598786))) (q (q (w 0x1c28183ab0a82 0x2bdc1608b2d04b7 0xa762818a031692 0x2c6c22e819d03c1) (w 0x388a0f0cb2d178e 0x19642ff85fb0536 0x1bcc3a1874f04d2 0x11941968b170886)) (q (w 0xff448d87f90972 0x18ec2ed80250fea 0x1f844018633100a 0x1fcc15187f70946) (w 0x9c215ec243031e 0x1ff454c86970cb2 0x1f2415e87e1053a 0x1fdc29782a300c6))))) (q (q (q (q (w 0x90c3f9814d077e 0x4142f7418f831e 0x63c3e680b10fc2 0x90c01287f50fee) (w 0xa766c48646831f 0x11742328b2d0fe9 0x2a643358158857b 0x19cc1f1817685a7)) (q (w 0xf2403880af0006 0x19ac12483df07fa 0x943fa86f11532 0x20d43728597106a) (w 0x1fd41fe87e10fe6 0x4bc09587f7004a 0x94a001c14d0486 0x1fd440187f908ca))) (q (q (w 0x8a42284071804a 0xb143d082d7033a 0x7a4131851d057e 0x1c431a880512de) (w 0x1cc40bf87850716 0x1bc404c80a10d2e 0xb4c54c88f90dca 0x1f842518065106a)) (q (w 0x90c01287f507fa 0x63c3ff80030fee 0x943fa81e71006 0x1fda001c4a30486) (w 0x14c407540718aca 0xb04281883f157e 0x71602b81c481d7 0x1ff43ae83930d3d)))) (q (q (q (w 0x1bc41ef87f9003e 0x1fdc00187f3106a 0x1fd40c787ff0946 0x96a114c243004a) (w 0xe140e280eb036e 0x4b4012815f0d42 0x7c5fe89d70a06 0x128c001814d03ce)) (q (w 0x90c01287f5031e 0x9c401b40eb8452 0x196434b852f0546 0x1ff43fb81e71532) (w 0x1f8407580250fea 0xe00182430946 0x1c92075c9ef1215 0x127c402846d0bb6))) (q (q (w 0x12bc1ed84b309be 0x4e429e80ed0e9e 0x200c3f0856f01a2 0x2c424e418f8fe6) (w 0xa114c7f5038b 0x63e2d587f9031e 0xd5c2ee83f90b35 0x1c3436286bf0a42)) (q (w 0xf6c1e8800d16f6 0x2b341eb88350da6 0x1a129c7f301a2 0x4341148863097e) (w 0xeb412980650f9a 0x5340c7838b0742 0x1f842b780030a5e 0x28b20c7c7f91006)))))))) (q (q (q (q (q (q (q (w 0x5cc08080fd0986 0x1fcc06883d7093e 0x6360c6849c84a7 0x20143fa846504a5) (w 0x12440c7863305ea 0x1fe440187e10006 0x1ba0c7c7f918be 0xc0c78067166e)) (q (w 0x3b4444850684b7 0x1fd423280b10ede 0x200c12d87cd166e 0xc0c783a70ff2) (w 0x29ec59a8744831f 0x27242cd425b874e 0x345bd870d0a42 0x12bc1fa838b07a2))) (q (q (w 0x3b426a86d3095a 0x2b340688139106a 0x63c001856f0a5e 0x4e63f988030fc2) (w 0x134c461882d1671 0x142c24884b309aa 0x220c3b5800684e3 0x170c1fa851d1376)) (q (w 0x18d440285db12de 0x13cc3a7873304e2 0x200c001818f0a7a 0x8a43f087cd04da) (w 0x4e43e480650f9a 0xc0c7825b0b9e 0x11142308a2c8273 0x3f425683f50c82)))) (q (q (q (w 0x195c0ac80ed0202 0xf640c7c8350dca 0x113401080e485a7 0x2b9c44380970bee) (w 0x1d5a072c3a7166a 0xfe422242d789aa 0x1d3c37287250132 0x66c29e883506c6)) (q (w 0x176c23283df1146 0x14f43a7872485c3 0x9b403e82f58bb6 0x23fc17087cd0162) (w 0xdbc01388050ffe 0x12cc57384df07be 0x5345fe89d702be 0x1fcc01287f50ff2))) (q (q (w 0xce426382f480fb 0xe2c34f42e1866e 0x39c2cd842705eb 0xd0c51e80930a3a) (w 0x23fc0cd4093906a 0x53c049802706c6 0x1524170818f0132 0x176c25085fb058e)) (q (w 0x18cc29e88050e86 0x2ff44eb815f1146 0x1fcc3fa87f908ca 0x534097807d0f02) (w 0xc2b787e11006 0x24e2d58139004a 0x201405882e1031d 0x16ac04987cd0c66))))) (q (q (q (q (w 0x1fcc3fc80250fea 0x200c0a6812f00fa 0xc2b781390fc2 0xc07287f918be) (w 0x275c097802502be 0x3dc0a6813917fa 0x1d5c3c2407d8006 0x1f840af82d30142)) (q (w 0x18ec3ff87f30c0a 0xc03e812f09aa 0x943fa8803029a 0xc03e825b0272) (w 0x2c5f5407d8b9e 0x3f4457896b039a 0x1940688acd0202 0x1a5c3f9852f0546))) (q (q (w 0x11b451b40939532 0x3961eb83db0d7e 0x17f45ec81d1055d 0xa4c07286871ada) (w 0x33ec13685db13ce 0x13cc35280930f9a 0x13a437d87430e9e 0x1f8440187fd0fe6)) (q (w 0x1fe462f852f00fa 0x25ac0ce8d7881cf 0x1ff43f0851500ca 0x2f2032ca990d2e) (w 0x65c464829301da 0x1c1c1fa8401069a 0x53413680b11716 0x943fa88350dca)))) (q (q (q (w 0x2f403287cc817b 0x39c01287f508ca 0x200c3fe87f90fe6 0x1f4001852f0fc2) (w 0x2f634281ac80cb 0x1a073cd6106f1 0x4e603385151692 0x290c0c7cb1f10c5)) (q (w 0x1fd20cbcb2d03c2 0x2a64335819714ea 0x19403e85150006 0x4e43e688030fc2) (w 0x4e603e800300ca 0x53409c891717f9 0x196001806500ce 0x27da09cc06700dd))) (q (q (w 0x65e0338411139e 0x54c25980ed02c5 0x11744fb8099093e 0x1ada0d6cb2d0822) (w 0x3c405783db098a 0x2b3424f83d701de 0xe8c00340ef81a2 0x117423c833481e3)) (q (w 0x13744d287c10132 0x3c42598ae709b2 0x1fd20e8c41114ca 0x17644a341e18dce) (w 0x96e0f989e70b1e 0x1194048c09102a5 0x1e6a170c0b1055f 0x18cc0e8882d0d32)))))) (q (q (q (q (q (w 0x7dc3fc800300ca 0xdc03e87fd0fc2 0x1c5c2128a9283a3 0x2bc3a18d81099a) (w 0x3441ed8253093e 0x3bc24e84e907ae 0x16ac0e887f508ca 0x19400184910a5e)) (q (w 0x1fcc3fc88030fc2 0x3be3fc8c5f006e 0x40407e834d17d5 0x20e8c159088e) (w 0x1f2c475821f050a 0x8ec0e681d1029e 0x195c3728697046e 0x1fd423288351532))) (q (q (w 0x14bc3f980ef004a 0xa8c3fc880300ca 0x1ff43f0803703ee 0x65c037400180fa) (w 0x19400080ef80ce 0x29c32640018006 0x5220cbc49d015a 0x14740fd819701ca)) (q (w 0x1f343fe87e10c1e 0x1bec3f988f91306 0x5263e6822909d2 0x6740e8c2ef0565) (w 0x151428e869f0af2 0x13642af85a1079e 0x2c427986a515ce 0x20d43728b8b07ea)))) (q (q (q (w 0x5620fdc707068a 0x18cc0fd84ad01da 0x195c3f987fd0fc2 0x2e2c1fa80b1118a) (w 0x119441a86e50f9a 0x40a480250fea 0xc03e8065029a 0x1fcc5fa88030ff2)) (q (w 0xb843fa41498ff2 0x200c03281ad03f7 0x52400087cd0ff2 0x14742bc40658006) (w 0x1f241c581c303ee 0x1ff403183d500ba 0x52403e87e10b3e 0x1fe4232814d17fa))) (q (q (w 0x19401287f51006 0x18ec000c0010f9a 0x52631a800080cb 0x1f43f080930ff9) (w 0x134423e87c08127 0x2994078821f899e 0x73405e40f18822 0x2bc4b582370c96)) (q (w 0x2b3434b810101fa 0x3c43fa8a9901a2 0x1ff401b87f303ee 0xc29780930fc2) (w 0x24e151800100fa 0x25ac0ce87a119b5 0x1f2434b87e10ffa 0x145431d81df1532))))) (q (q (q (q (w 0x22da05ec00100fa 0x26043a786ef0622 0x18bc274814f0e56 0x1ffc40281f705a6) (w 0x200c3fe80370fe6 0x135431d86350fc2 0x943fa80bd025a 0xc297814d0126)) (q (w 0x2f4077800100fa 0x120427840938006 0x3be6b68884817b 0xccc04c845d1ca9) (w 0xfd40778d390942 0x2a6c4b78311083a 0x9b431a88050f16 0x1ff440187e10002))) (q (q (w 0x13a43a787cd0fe6 0x1f427987330d4a 0x19603287ff0126 0x3be3e6838f0939) (w 0x26405880bd0fe9 0x1f3403280ef093a 0x19604980010006 0x2cb410f88d70f59)) (q (w 0x1f2451f8006817b 0x9b40a488050526 0xc03280670a2a 0x1f3403e87fd0fc2) (w 0x2f411440f18126 0xc03287cd01e2 0x287a032c0930002 0xbb42f740f188ba)))) (q (q (q (w 0x1bdc26583bb0aee 0x1b3c4c08d6d083a 0x162c18884e70e9a 0x9b409585db0c5e) (w 0x4bc40287ff0f16 0x18ec3f088030ffa 0xc248814d0c6a 0x2c4000850b00fa)) (q (w 0x1943e680250fea 0x14742b441498126 0xd141fa8b4d0952 0x146c22e87071716) (w 0x18bc41a89810dca 0x1f843fe88050ffe 0x4b426a863b0c6a 0x943fa87cd0292))) (q (q (w 0x4049806502be 0x60a6800300fa 0x1c92001c3f5016d 0x12e4364846d08e2) (w 0x15d2032c4e90e9e 0x338a049c1f30b1e 0xbb410d8153053a 0x75c2b98511006a)) (q (w 0x2de14484f30e22 0x52607684af0945 0x54c0c9809d0135 0x2dc01a82ed0436) (w 0x1c440eb85730a22 0x319201ac28909e6 0x144a04dc4a300c6 0x7b43fb84a30efe))))))) (q (q (q (q (q (q (w 0x15fc2c0838b074e 0x27641a86f10fc2 0xfc43b6809b02a9 0x14ac3fc83df0fe6) (w 0x33ec41a86570ffe 0x26e40286350002 0x137c72c80030291 0x3b425180f30f36)) (q (w 0x260c27987330fc2 0x1cbc3fe815511f2 0x26c41a8657100a 0xb425640038002) (w 0x166c2e183f505d6 0x3b427987330bb6 0xbac46684ac805b 0x176c453861b0966))) (q (q (w 0x7243e6409b81da 0x39432681970012 0x26c2c4809d0fe6 0x14ac08080fd005a) (w 0x1bec00188030fc2 0x13cc39984e90e9e 0xd14556402d8002 0x35b40e787cd0a6e)) (q (w 0x27bc6b287850326 0x119423884730fea 0x252c2fe85fb08ba 0x22d426384c30622) (w 0x176c3f088a70c36 0x1c44274874f0e86 0xb40aa409d89e6 0xc2ed80650fee)))) (q (q (q (w 0x15bc41a86571006 0x342016cc310b56 0x1f340b280091b02 0x164c33e86bf1ada) (w 0x2741f2846d08e2 0x13a43a18d070fc2 0x43fd87ff0406 0x2de40180030bb6)) (q (w 0xb3c3c288c10a35 0x1e6c04d85910b26 0x1f8425180f304e2 0x13cc39984e90e9e) (w 0x2dc0aa87f908ba 0xb43ff82031a0e 0x200c00185db0ff6 0x20d432b84e90e86))) (q (q (w 0x2274301402d8002 0x252a04dc10105d6 0x395c21785fb0986 0x2404d81530132) (w 0x1fec04e81650b1a 0x176c4f387430df6 0x1f8413484e90e9e 0x1ff44588c3107ea)) (q (w 0x13cc38887430aa2 0x145c397859b0ff6 0xc27485db005a 0x26e00087e11006) (w 0x1e2c683858b0069 0x1cbc3fe809b0ffe 0x23e43a18983005a 0x43fd87e109d2))))) (q (q (q (q (w 0x200c00185db0c26 0xb61f284628007 0x78201ac1a10685 0x2a9204dc0990162) (w 0xb1c39b409d84ee 0x10442788e1d08ba 0x10441c48006816f 0x1cf445d414980ce)) (q (w 0x394004864c839b 0x16c3e441cf82ca 0x1b2422e804680b7 0xcc02a40478972) (w 0xce05783d10772 0x15643189a10685 0xb0c13b81af0335 0x65c3e641af857e))) (q (q (w 0x65e40280e5039e 0x73e121800301ed 0xfd43fa84651171 0x65c26f8e5902c6) (w 0x3cc08080fd0f36 0x1bec3fd87e101da 0x55441a86e509d2 0x195c00182431006)) (q (w 0x183a0cbc001106a 0x1bc3e641498292 0x119404880b103af 0x1fcc03381490fea) (w 0xc1218803032e 0x2460e780010a52 0x3cc25684d50f35 0x2dc3ff419781da)))) (q (q (q (w 0x65c0a980990c76 0x1fec3f084110c1e 0x10fc46d879a816f 0x1fd40aa80ed01e6) (w 0x1fec3f087f3016e 0xd205bc8350cae 0x12bc3c2839d1182 0xfd420784d50b2e)) (q (w 0x3b407981970f36 0x1acc0eb40358ff2 0x19c0a487f5006a 0x1b9404887f9016e) (w 0x73c29488350cae 0xc3f088030486 0x2bc30540038002 0x1d7c1a582490976))) (q (q (w 0xd641a86e50cae 0x20ac40a834b0449 0x24601287f51082 0x1fd205bc1a11449) (w 0x2b42079c025087e 0x124c45c864108d2 0x1b9412484bd01e6 0x1fd41a588350cae)) (q (w 0x1c242f44149804a 0x4ec21b83f7071a 0x20d437884e90e86 0x65e35d873b0e16) (w 0x3cc38484931171 0x1b943858197077a 0x65e01287f5106a 0x5620e7c39301e5)))))) (q (q (q (q (q (w 0x18c5e241d78882 0x77e1ea8345145e 0x49a0f0c43d02b1 0x73c3c98395015e) (w 0x1fd41ff84f30e22 0x65c2924127804a 0x7840934197839e 0x4ec32b80250fea)) (q (w 0x73e41a86f1086e 0x786222845d1225 0x244c254845d09ad 0x1fd40af843f0716) (w 0x135441a86e5004a 0x22e409380f283e7 0x943fa8465006a 0x722079c8350dca))) (q (q (w 0x79c093c7f9070a 0x1fdc25180f30fe6 0x200c3fc80010ff6 0x3ce00180250fea) (w 0x2c1c219848d03d5 0x8c12e82db036a 0x8447f83630336 0x2643e681c918be)) (q (w 0x1fec0af87930e0e 0x11940a68bfd13ae 0x1fcc3fa88030ff2 0x40978025109e) (w 0x25aa011c003029a 0x18c3fe87c9034e 0x1c1c34b83451382 0x2ff43fd87e11532)))) (q (q (q (w 0x200c3fc8465029a 0x1f3407980250fea 0x40018023024e 0x65c0a481ce8047) (w 0x1c443ff84190a96 0x128c01a84f30c76 0x1fec40187f50fee 0x9442787f30046)) (q (w 0x1062031c0010006 0x7cc3fd40f38e5e 0x4bc00087f300c6 0x18e011814d0006) (w 0xe2c2cb80b70f09 0x28c0bf83fd0966 0x8c40187f502be 0x1b9425187f700c6))) (q (q (w 0xc01288350de2 0x14742d040a38002 0x4ec0eb83f50832 0x195c40184b309c2) (w 0x2de2798711106a 0x68452384890a35 0x57c0b38635016e 0x18c0a6812f0fea)) (q (w 0x128c051863b004a 0x400187f70046 0x147421885a0816f 0x75c25984190a36) (w 0xe2c24d843707ea 0x2dc31a805703be 0x195c03187f502be 0x13cc38888350de2))))) (q (q (q (q (w 0x28c31d87ff004a 0x8c3fd84a31006 0x15e00080030fee 0x20142c580810b59) (w 0xfca05bc76d0c6a 0x10dc1b783f70722 0x142c2598b7f0276 0x17e2093c8350de2)) (q (w 0x117421882030bb2 0x2dc03f81270a36 0x152c02b85290ffa 0x1ca4051863b0ffe) (w 0x57c3fb84a309d2 0x4bc40180250fea 0x43fd814d0006 0x15e03183cd0046))) (q (q (w 0x1ff428b82e90d19 0x18343c585db0e5e 0x20143ff88030a56 0x1c02e80b68147) (w 0x1cac05180f70ffa 0x1ffc31a89310c5e 0x18c02b80670c76 0xc3f080250046)) (q (w 0x18dc000c0010ff6 0x8e0e08d1c8007 0x2f2a02bc7710f91 0x18e22a84590816) (w 0x121c502832f0f05 0x2c404f87f5165a 0x6745a086648147 0x49e1fa898c816f)))) (q (q (q (w 0xb02031c86300c5 0x22bc3fe412f968e 0x26342ab835a8277 0x67c1fa84010516) (w 0x35c2e385c3034a 0x13cc27386a50e66 0x70a06bc0b104da 0x1fd20a4c547002e)) (q (w 0x107c202414d808e 0x12720cbc5c70b86 0xf9433e41a1815a 0x2b3469f82b2836b) (w 0x69c0e883308387 0x72601287f50162 0x10601280410fe9 0x101420d841d093d))) (q (q (w 0x74c0c9828b0d9e 0xcc43748bd903de 0x1b6c0cb8521034e 0x2b45bd864b0e1a) (w 0x3f4080810504da 0x3f627987330d4a 0x70c1598c6512ad 0x2c407e41018f92)) (q (w 0x41427986a50202 0x9b429587c90ade 0x24e291809281fb 0x2b405382f306a5) (w 0x92c34d41018162 0xcc437482730432 0x192c0be408b8116 0xcc437480310432))))))))) (q (q (q (q (q (q (q (q (w 0x152082c0a7015a 0xd0c1ac886310c2 0x5f60fb833080ab 0x1ae2032c5db00c9) (w 0x41e30b8def020e 0x46e08d83ad10bd 0x14843868d6d0ad9 0x170c18883f50fea)) (q (w 0x176c140896f0dba 0x2a64354826d0a5e 0x6d20e1c4f30e66 0x6d61f5872d08da) (w 0x8b405980fb0c81 0xd2c4b38a810156 0x2a64354856f034e 0x15e207dc4f30e22))) (q (q (w 0xf3c1a5870b0a46 0x119445d817313de 0x5ce41a870107b6 0x25120e7c4c916e9) (w 0x1c0421784b314f6 0x34ac2bc41d1906a 0x13cc39985c707ea 0x1ec3c7878683af)) (q (w 0x2f6423785fc80f7 0x4920efc26d0bb6 0x152c42641eb88d6 0x87e18a85e683e7) (w 0x1f22106c20d0f91 0x6c43e441bf837e 0x1de11980768363 0x852116c2570f91)))) (q (q (q (w 0x82c3e442158466 0x17e02f87c88417 0x1f22034c0690f91 0x24943e4423784aa) (w 0x92e34a87c88487 0x1f22129cb970f91 0x32343e442559832 0x97660987c884af)) (q (w 0x1f22134cc490f91 0x2fdc3e442719726 0x9de44987c884e7 0x33a2140cd3b0f91) (w 0x8cc63242898466 0xa4e1a887c88517 0x4a14eccbb0f91 0x390c3e440138466))) (q (q (w 0xb3e34987c88583 0x12a169c233140d 0x1e443e4404b8466 0xb863f587c885b7) (w 0x1f22175c233117d 0x8cc3cc42ed970e 0xbde21c87c885e7 0x1f2218ac9590f91)) (q (w 0x24f43e441c7838e 0xc9e43787c88647 0x1f22195c8690f91 0x8cc4ee432f937e) (w 0xcd62b387c88667 0x1f2219bc4490f91 0x18a43e443398ec2 0xd4648887c88693))))) (q (q (q (q (w 0x1f221a9ca3f0f91 0x32143e442018402 0xd5e47b87c886ab 0x1f2208ac1150f91) (w 0x8cc1094205840a 0x6ee0dd87c88427 0x1f2207ec23301f9 0x8cc0a441af835e)) (q (w 0x8ce01287f48293 0xd663368c1d0c41 0x5d41adc0810471 0x7bc18882f086bb) (w 0x196439982c90c2a 0x2a6427984a10d52 0x98c347435f84da 0x22ba12dc31104b6))) (q (q (w 0xd1405b43638102 0xdb600087b0816f 0x1ffa030c0610ed9 0xdb41bcc7f91ca6) (w 0xe26319838197f6 0x13cc0da87111b29 0x91c11a41b58a96 0x2a6401c869703de)) (q (w 0x15201cc1a70a96 0x4442bd405590e2 0x1e1423988dd03a2 0xac4109809900aa) (w 0x13a43a187f903be 0x13cc3998a990d52 0x7460d387e1100a 0x14ac032828b0fed)))) (q (q (q (w 0x84c02a41df8ade 0xa8c0e88a430172 0x11940e688dc83a3 0x263c0ef81d10fea) (w 0x16ac1b684e90df6 0x20143fc87fb0702 0x30a41b641d18712 0xcc42a98d6a83bf)) (q (w 0x994326834f0a6e 0x1aa415682b1010e 0x69c27987111532 0x7bc19842139502) (w 0x3940ef82131ada 0x7443f984e90df6 0x1f843fd87f9100a 0x17c3b641d18712))) (q (q (w 0x17e4c787f307c2 0x5d2109c2ef0661 0x252c33b866f07ce 0x84c0fa83110626) (w 0x154c2f185e50166 0x199427582b1055a 0x1aa435581a708ca 0x1820fac2331532)) (q (w 0x2a6434b81a706b6 0x19bc1ae40618ff6 0x1a5c18883130cee 0x7bc17842139532) (w 0x2a0405982a712c2 0x84c03087f30f26 0x2ac0fa82cb0592 0x2a6435486590d56)))))) (q (q (q (q (q (w 0x1fec402805f034e 0xe241b680010fc2 0x1fe40e8823308ca 0x18631a805f9006) (w 0x341c5ec85ed0559 0x2a6435484e90e86 0x152c0d385350a3a 0x1fd2055c4f30e22)) (q (w 0x264220845d08ae 0x25bc159820307ea 0x2a64354826d0bb6 0x1c4449b83450e66) (w 0x2e45b641d189e6 0x290c0e880390fea 0x69c49b83450156 0xa8c3f087fb100a))) (q (q (w 0x1841b6805f0ade 0xe60ef84f30e22 0xe43ff863b00bd 0x17e31880399006) (w 0x1fca030ca750f61 0x2ae3f087fb01f6 0x2e6295831b02b5 0x25a0adc7f918be)) (q (w 0x3f406841d1943a 0x1f843fc82a30f62 0x8400340fd82b6 0x5ec029878501d2) (w 0x1db4163809901a6 0xfc45ec82b30f36 0x1fdc0d3853b08ba 0x1fec3ff880511ba)))) (q (q (q (w 0x14ac02f828b04da 0x1aa4274874f0fc2 0x20d43788a990cb2 0x56c3fc80fd18be) (w 0x1fdc45e86168043 0x2fea029c8050466 0x1f8401280530c1a 0x3f6010852b00be)) (q (w 0x1fe43ff898f17dd 0x2c2c30b415b81fa 0x264295828b0fee 0x9b43fd81a70566) (w 0x2fec54c86a90fc2 0x8cc0af805f100a 0x18e407e815b0042 0x128c0a640218072))) (q (q (w 0x1fe407b80610fee 0x201454c866b0f62 0x2702030c02100be 0x18e403040fd9792) (w 0x1bf43fc40618072 0xe431c8061029b 0x56e1928bfc80c3 0x56c030417b931e)) (q (w 0x3f20adcbfb131e 0x36a07ec28b0a3a 0xacc18782d505d2 0x2c41bf8d4d0536) (w 0x1fe43d884b90392 0x13a43a788f90466 0x2a6432c86a90d2e 0x1fdc4eb80cf034e))))) (q (q (q (q (w 0x69c07d87f301fa 0x17cc3fd87e1100a 0x184119802100be 0x56c01c84f30e22) (w 0x840ad80ab06f2 0xe431c80610466 0x17e18d80068043 0x2c43fc81410fed)) (q (w 0x18dc01040618f62 0x1c43d840218072 0x1fdc23281428073 0x1ec2038c8030ff2) (w 0x2ae614802100fa 0x3892052c0a50f29 0x1c206dc1cd074e 0x200c5fd83df039a))) (q (q (w 0x1ec207dc7ff0ff2 0x3f6010807d029a 0x25bc3fb83f50b89 0x15bc31a88050386) (w 0x200c07e826d0f62 0x1f43f084f30e66 0x298c3fb41418042 0x83c4b782610966)) (q (w 0x1e6c31a88050396 0x200c27987330282 0x3f607e87e104da 0x50640285db06bd) (w 0x1ac41fa845d0265 0x20142ed896f06be 0x84297856f0c66 0x1f8429e874304da)))) (q (q (q (w 0x502099c4f30e66 0x4cc3fa84650c66 0x3f4055852f0ade 0x1f43d888030fc2) (w 0x3f203ec7f90042 0x2cba03ec07d0c76 0x69415940ab8222 0x1f42e740fd8166)) (q (w 0x140c05d407d8042 0x295c4a981508177 0x18c403e411181d2 0x18603088048267) (w 0x14a0a0c88b0041 0x28c24e40538266 0x19ac01082a30f62 0x262c051c07d1532))) (q (q (w 0x201408387f68287 0x13cc354873301fa 0x3f613682331532 0x14bc2b781430fc2) (w 0x19a2083c1330042 0x19c02f40fd81fa 0x257c1cf81408287 0x1820a0c07d0042)) (q (w 0x1f840a087f51316 0x49a030c1430266 0x1ec42e3806d11de 0x147427980d70e66) (w 0x1fd406bc26d0516 0x18408387e1166e 0x1f431b8bfb0042 0x1f8406b805e80c3))))))) (q (q (q (q (q (q (w 0x2fec03380610466 0x18206bc07d0c6e 0x41e06b810702f6 0x1843f08c2900a5) (w 0x14bc2b780fd01ae 0x35c03081330042 0x18e403e8637020e 0xc943b6405380fa)) (q (w 0x1fe4030c7ff07e2 0x3f618a800681af 0x28a083c50306a6 0x2fec4c58bfb03a2) (w 0xa22051c07d0c72 0x104c0cc83410b52 0x41c15285d704fa 0x2fec281863103a2))) (q (q (w 0xa8c0108053004a 0x1f431c807d0146 0x2fea010c07d0c6e 0xe43f040538286) (w 0x1fdc12887fc8073 0x1fec40287ff0fe6 0x1fe406b8bee80fb 0x431c80a38ffe)) (q (w 0x206bcc290f62 0x1ff43d88299047e 0x8406b87e10ffe 0x1052083c14d01af) (w 0x137c72c8145085a 0x4ce45287f8824f 0x77a05bc0b70c21 0xdb2083c1070c72)))) (q (q (q (w 0x31ac03a41418c72 0x1ff454c869701ae 0x1d608387e10042 0x1d206bc06d012d) (w 0x276428b41078c66 0xc3d841459006 0x53661480750007 0x1fec3f0817d0ff9)) (q (w 0x1e5a0a6c14d0042 0x1c6c07287f3057a 0x176c6c789e70c9e 0x14bc03a85ab04da) (w 0x1d3c3a186fb029a 0x7dc5f486a909d2 0x20143f08a990cb2 0x35c46e415b820e))) (q (q (w 0x35e0a68107057a 0x35b442d819f0b79 0x5cc12d87f50c9e 0x260c354874f0922) (w 0x19640fb8be911f2 0x13a437d80e51532 0x101c0468a4e82e7 0x12e423684650f46)) (q (w 0xf6c0b987f711ba 0x56c06b87f307ae 0x1f8441a86f1029a 0x200c6188107100a) (w 0x1d43fe80010f62 0x5d2046c1df0042 0x64c33a813b0102 0x23440928d8f13ce))))) (q (q (q (q (w 0x1d3c000826d0bb6 0x2fa4354869709d2 0x19640ef87fd03ee 0x20143f080211532) (w 0x200c3fc8465020e 0x1ad2040c08d0466 0xb2c0cf866503aa 0x19ec049867881af)) (q (w 0x20a049c66d0ce2 0x178c0c986bd0166 0x18742c7858d075e 0x132436081cf01f2) (w 0x1b94274874f0626 0x2a6432c8be9106a 0x20e0fb846501ae 0x1aa416680b70c4d))) (q (q (w 0x2ce41a86e51532 0x20c059836302e9 0x119404080d70126 0x1a5c0a6852f0ff2) (w 0x23411988f91306 0x7dc5f488030002 0x2a6432c81df0ffa 0x41c40287e10042)) (q (w 0x1d431b80750c76 0x193439f40018f9a 0x201439789ea8043 0x2063ff80758ffa) (w 0xdb403688e906d9 0x414380968107 0x2ff201cc0390106 0x18e401c808d9652)))) (q (q (q (w 0xa1c47440398106 0x600080830072 0x2cb404b845d11b9 0x5040008bfa8073) (w 0x1ffc0c087f28107 0x175a041c0830002 0x16c0b2409384c6 0xe0018082816f)) (q (w 0x331a06bc4f90ff1 0x461a40f992de 0x20c31d8c6b0eda 0xe17380018006) (w 0x212c420890d10a1 0x41e55880008107 0x210a092c90d0f89 0x9d4000413b8a3e))) (q (q (w 0x53613c80008283 0x20adc3190001 0x84400041738412 0x5ee106800082eb) (w 0x208fc11f0001 0x4740004117822e 0x5f617f8000823b 0x2089c1130001)) (q (w 0xc0c000410f821e 0x70e18380008303 0x20e4c3090001 0xc8400041cb860a) (w 0x73e1858000839b 0x42a0efc00303fd 0x9ec000410b8006 0x37e06f800083df)))))) (q (q (q (q (q (w 0x20fac20b0001 0x81c00041f785f2 0x80e18f800083ff 0x2103c31d0001) (w 0x2454000420985fa 0x8362df80008417 0x2107cabb0001 0x17ac000421197be)) (q (w 0x8d612580008427 0x20fec00303f9 0x9c4000423f84aa 0x95664b80008497) (w 0x212dcb850001 0x30fc000426192ba 0x9b6680800084cb 0x2138cd130001))) (q (q (w 0x1f1c00042759a22 0x9ee001868884f3 0x213ec6cd0001 0x34bc000428999ca) (w 0xa666aa80008517 0x214dc6e30001 0xa0400042a58df2 0xa9e57280008503)) (q (w 0x2118c2310001 0x2de400042bd91be 0xb563ac8000859b 0x214ec29d0001) (w 0xb3c00042c18582 0xb9e6d88000859f 0x2169c2d30001 0x1fb400042e99a1e)))) (q (q (q (w 0xbc6414800085df 0x2176c2ed0001 0x25d400042f993aa 0xbfe439800085fb) (w 0x2179c2f30001 0x214c00042f785ee 0xc1637680008607 0x2183c3270001)) (q (w 0xcac00043099896 0x7600e80008617 0x1922187c32f0001 0x24e400043118006) (w 0xc564d680008627 0x2137c00304dd 0xcdc0004319866a 0xc7e1f68000863b))) (q (q (w 0x209ec13d0001 0x2e04000416b82d6 0xc9619c80008643 0x2193c77d0001) (w 0x804000432b86a2 0xcbe48780008403 0x219ac8f10001 0x45400041298252)) (q (w 0x1e603c8000822b 0x219bc5630001 0x10c00043398dea 0x615b80008087) (w 0x41210ec0030439 0xc04541058006 0x22454a85c68007 0x1f32045c0a7010e))))) (q (q (q (q (w 0x21fa15bc7f514ea 0x1a1a8c2d902fa 0xe8a1a9c4110906 0x10441a985f10ba2) (w 0xcaa1a9c6510d96 0x1f8c40a435d8636 0x240c23287c31082 0x2e0a1afc7f51462)) (q (w 0x16c4018cc70e5e 0x1c279873307ea 0x18cc0fa817b0762 0xdb606a8ab886c7) (w 0x2a543ef8d030b81 0x1fe41ae836286f3 0x1acc3d8436380a6 0x646076819086ff))) (q (q (w 0x89c1af436386c6 0xfd43fc80070636 0xd8c16c81f518ee 0x5121b1c17b0a52) (w 0x5ec319838184c6 0x75a1c4c05306c6 0x21021c6c8311276 0x33b442141db83b6)) (q (w 0x202a1c8c1db0bb6 0x1f543dc882f11c6 0xfd43fa822706be 0x1c18d83b106a2) (w 0x14a41b1817d0712 0x1fe21a8c17b03ea 0x16cc12e435f86da 0x14c29582f7020e)))) (q (q (q (w 0xdfc3e642f786a2 0x1c1406b43638cd6 0x1c36a87f506c6 0xc2c06a822d054e) (w 0x73c18380ed022e 0xa2400340d78302 0x66c61181b1060f 0xbdc06b814d04ae)) (q (w 0xd4402982010306 0x41c08f805e81af 0x9743fc836d06a2 0xbde0298351020e) (w 0xc2e3fa83631531 0x73c16c836381da 0x18ac2db42d98a52 0x6c4003803f095e))) (q (q (w 0x308c12e823f05c2 0xb640a682570336 0x8041a880d705ee 0x97c5fe40d780a6) (w 0x14a06bc0d70363 0xd5a06bc0d70c6e 0xbe4177830f0a56 0x30bc15d420182f6)) (q (w 0xca41328007002a 0x3741368181054e 0xbfc100811f04ba 0x11d206ec17b0526) (w 0x14c31b82018636 0x3e41c6423f81ae 0x9cc02d82631006 0x18dc27987330656)))))))) (q (q (q (q (q (q (w 0xec41fa81ed0c66 0x7d43f880dd03ea 0x24cc41c40f981ba 0x308c1a482631276) (w 0x18cc07c8803039e 0x37431b84f30e66 0x7bc14d86ae81f3 0x3e212fc6370c66)) (q (w 0x374294825f06be 0x37606b8053047e 0xcac61780150589 0x35c06e825d02fa) (w 0x3e6186818081af 0x47c02f835f01ad 0x1ff2029c05301ba 0x260403e405f9002))) (q (q (w 0x1a9c125407d8a1e 0x48c00a82bc81af 0x48e3b1888e81bb 0x177c13d854f001d) (w 0x173428f821b051a 0x20343b1880f1bda 0x14ac18c83df07ca 0x143c44084e90e9e)) (q (w 0x55a007c1030972 0x11c433583d70a0a 0x18cc46e87f31532 0x1ec43e687f71006) (w 0x1fe402980a30306 0x28e0d880a30c6e 0x2e40abc97b0495 0x372a05cc0530a56)))) (q (q (q (w 0x5ec05c82ef00f2 0x28a05cc0a300a6 0xfec3d141b18402 0x193431f86bf0522) (w 0xf5c02283db0c32 0x29a454787f30726 0x52a100ca990cd6 0x243a48201196e)) (q (w 0x2dc5fe8165016e 0x2e405180531006 0xd3c3a540b78362 0x8cc30c8045043a) (w 0x24ec6a1880b006a 0x20bc4128831106e 0x19ac4c080b70f72 0x2e40d88a990a1e))) (q (q (w 0xc9400340b780a6 0x2dc0f7831f04e6 0x28c02980b90a52 0x18c431b8318816f) (w 0xc3407681c88173 0x18dc030414b83da 0x3a030c7f9016e 0x205c091804707d6)) (q (w 0x302c62a83df0876 0x37b40a5832c801f 0x204c404812304c6 0x1bc439983df100e) (w 0x13cc0078c550e9e 0x1ffc31884e9106a 0x14ac05c806100a6 0x11fc10e400f816e))))) (q (q (q (q (w 0x3a091c3930a3e 0x1c3a007c0b70c6e 0x1fcc3d8834b0726 0x8cc3fe87fb0fee) (w 0x260402281228297 0x186428786570da6 0x20c46a1880b106a 0x3c3dc882f104a)) (q (w 0x14ac05c80610296 0x28c18280b700a6 0x17d42cd400f9852 0x22041fe875f0a66) (w 0x20c4287831f0a3e 0x20bc1a588250a52 0xcac08340539036 0x25bc09d40618636))) (q (q (w 0xc340e5826303ae 0x1ccc3fe80830f16 0xfd431a863b09e6 0x41c0f6817b0762) (w 0x186007823500c2 0x20e267840f0959 0x16842948275000d 0x58c25a847d1436)) (q (w 0x20e00780830822 0xc7418c8527065d 0x5c611822b04ae 0xc8431a8289000e) (w 0x3c0bd82f905da 0x2eac0ca81c68147 0xfc25784d513f6 0x18d414e81cf0642)))) (q (q (q (w 0x2de007832b000e 0x1da205cc95b0955 0x195c3d8812394ea 0x2dc02d863b106a) (w 0x1840a180830fea 0x18ec18c4061801e 0x3a05bc52b0c6a 0x4943de413b8c6a)) (q (w 0xc343c541258f76 0x4ec1c080b70396 0x3c31d800f016e 0x52e13c87ce8287) (w 0x1fd441a86570245 0x1f4c0a587de8247 0x58e0fb80b88297 0x5424e80191239))) (q (q (w 0x7b43ff814b001e 0xd7419581f5076a 0x596030817b0276 0x5943ff82290295) (w 0xd741da813b03da 0x52e0fa817b00c2 0x1ecc3db8bff07a5 0x52c0b2c7bd0f8a)) (q (w 0x7b4030813b06ba 0x195c15b414b82f6 0x18ec0a54195906a 0x2c340ca414b801e) (w 0xcf41b587b1093a 0x1c03482770b52 0x149c1028c23002e 0x52c0e786350632)))))) (w 0xa1c143001e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1135039063265132683),(1,282284484911747821705584042011),(7,15436873774),(9,126455045496879),(14,136901547188390),(15,1058472921126355058),(16,205060126621702),(17,1044962121572868231),(18,1761313),(20,995415378846400626),(21,37222116261340327874500438414266073222),(22,1837530776884420695),(25,55497418982293728893644783506000371730),(26,36574249258400280969076767),(27,15503646766),(28,76170849999871420150849568),(29,1966239),(32,37783396483986388672765985),(33,9298240006268302483570),(34,1288079523354763275),(35,64984374927203939310100506),(36,517963990765641781),(37,8633846428353745231919),(40,10671104079),(41,4746653367380451796836415238307919),(42,7933032308978427805810),(43,8080642274971020574766),(45,9731891246),(47,109416420787298211269074986),(48,614087780800670103816229994528),(49,8523382168583398432918),(50,309521584070644009649404862496),(51,14698537099),(52,13892673582),(53,70730425570698807533109279),(55,117661637206154),(56,614085967374745421759193399328),(57,8671005660769177288818),(58,109417084888105854285258826),(59,927820697337643055),(60,100616723734642),(61,56829162284100301369451494536578220087),(62,76171182126845789864575091),(64,109417084915129658790273098),(65,74961887304787441455349806),(69,916146359717950851494646571027),(70,123159195140129),(72,5030607102133806601611902011580447),(73,1017933376915390515),(74,1396214294466838550),(75,14698537094),(77,8080367521303252688919),(78,824258247879999602),(81,8671005662964643414062),(82,9150269673679834505239),(85,986399382491619485),(89,8522940745993075220505),(91,1058472371369697326),(92,76171477238712274647400562),(93,129208119541874),(94,8523409192380924551282),(95,58830448975883),(100,1053968771273375823),(101,563012083009683516),(104,2147737626),(106,132503030603822),(107,8670987648019868114990),(108,4243233078744349106255),(109,871580820572192237172778868768),(110,981871590588473482),(111,11611234350),(114,123323420671536547729367072),(115,34348054017427171135392283601465469089373557030966),(117,62476251402708054973642869016728633416),(119,100065758937119),(120,1013430872706261081),(121,108207716346633456483983430),(123,15772377202),(124,11946770493),(125,7140022271289093693307721685327904),(126,1058470171138637870),(128,23576710133417695275835402),(130,32040334496790677406572567),(131,100066967896179),(132,851248505401106459),(133,10404368996933625331722),(134,123157517418648),(135,10671595675),(136,614083548195174838264646516872),(137,10537361547),(138,756691059396722734),(139,14698127515),(140,70730646661362233630933022),(141,8670956120620299018355),(142,14698143899),(143,14698111115),(144,886401642377635721902182293551),(145,72543445311182886630850591),(146,623992510446493020232899444766),(147,626463856463079548295373340787),(148,1080993118688264238),(150,86871888511009),(151,74962071826276326110314610),(153,113647291730119498471891031),(155,126458200178762),(156,120410886234295),(157,16980426798),(158,118209782210694),(159,13872514559911175979096),(160,12282405043),(161,41210936229538606875083899825581047840),(162,9298276034515498328114),(164,1040455772025569327),(165,614087779435561502765822099488),(166,12148170866),(168,101716906573991),(169,17594266632214),(170,157232310509594),(171,1058470171877425198),(172,157232243359766),(173,12685058205),(176,86871888822305),(177,76171477238712274647343218),(178,623994323983066660774779109406),(179,86871620321313),(180,117661637206151),(181,940943845723931660218104897634),(182,1008893737907085345),(183,126458199138378),(184,74961555096721893122908191),(185,15772000427),(186,15771984011),(189,15771983918),(190,12013887643),(191,12765664862997775466522),(192,12617924778),(193,1695790),(195,1013430876934217881),(198,100061396860959),(199,8523382169683648700569),(200,10604470304),(201,222104838832168),(202,117659958247455),(203,916177787546131378791088799762),(208,30238717501447),(209,11437526317883373985814),(213,15533140412437671641110),(214,571994494771501847447356047391),(215,6789226072424991047726),(217,9298276019114752237646),(218,2515318406800869495211766445293600),(220,8671010155020405497970),(221,1058469619772219438),(222,114852565094406978030247963),(223,127004801294382),(225,12617859226),(226,47832447057951),(228,103366039781530),(229,12617924762),(230,16980091037),(231,11946770586),(232,15772377295),(236,127006882013353),(237,9150639029324633497699),(239,1342130966025822218),(240,846818997028947997464743002134),(242,4612231007314721300512),(243,100061396852762),(244,4612231017210795745367),(245,544998782669348889),(247,12282388594),(249,36574175471421784959795225),(250,11476754478),(251,12685041835),(253,66196584375353379920281631),(254,1697298636805591089158),(255,11611234443),(257,16980091053),(259,12684992669),(260,12684976283),(261,10671579270),(262,100616455241842),(263,129207382007947),(264,9298240006267967193242),(265,136904365744242),(266,1053936882281431087),(271,2535598341431173753980246311804957),(272,48384350765078),(273,127007485272150),(274,68006320514335243818508319),(275,343),(276,117651435421727),(278,132503030800430),(280,1085496714423672977),(281,704545),(283,97318121644078),(284,166029477404710),(285,166029410254886),(286,225331384349017657608155389958),(288,2454411749915450809171218067087383),(289,1085494517078237230),(290,119302850756630),(292,1288079527045750803),(294,508963386433069073),(295,4132304886632550826000),(296,896306371617738378730550288463),(297,1040428282355720238),(298,120960977617053),(299,132503232192558),(300,1053963823470993606),(301,139102919147677),(302,96768433020974),(304,12416622746),(308,101716235460654),(309,199018786078797),(310,100617327837352),(311,1992482575180009390086),(312,824252201572737178),(313,968374537145081902),(318,103366375325810),(319,100067639189619),(320,101716369686574),(323,136903090692231),(325,1040432681274671254),(327,1058472919313989746),(330,16980508878),(331,1116996623853338792),(332,828762948294066311),(334,103364428873774),(338,139103388999794),(342,1396146674501828646),(343,66193153172863779785138198),(344,1396146674501730326),(345,1396146124410372118),(346,72544072541012140537995378),(348,8634058128876406464538),(350,10537361542),(352,103364630200366),(358,12684951709),(359,846769099258085422),(360,9731924014),(361,1053940179675463727),(362,9298276030114297864306),(363,8302021233648617103513),(365,1044962121572474926),(371,1135006074090520730),(372,120960977551517),(373,1035928531555762223),(375,100616723710066),(376,846776797584769139),(377,1053945678844493871),(378,129664783923621707680833562),(380,129204562903086),(381,8701777716707368020838010344628256),(382,120960977617055),(383,986388935117963421),(384,123155772473377),(385,103366375194738),(386,1499250),(387,129208053096582),(388,139103993348269),(389,963870386418876442),(392,4206091864026900660242),(393,132506923581613),(394,100617461899414),(395,563013732679770189),(396,1135039063265132590),(397,13892640814),(399,1017933376915955826),(400,12148097178),(401,1085494515199189038),(403,120409141010571),(405,11476713518),(407,123709756686493),(408,56628540203050),(409,8523413693780991590447),(410,1058466873409642653),(411,1058447079784145063),(412,129205234016390),(413,25995004526041467670028294),(419,37783175096029308653264927),(425,76171477274748770261327986),(426,9731915822),(428,10662731543242737508390),(429,1360112928539549713),(430,13892935726),(431,1085490669324476462),(433,963870386419884064),(435,562999986703556637),(444,7505115550092952816780514607906870),(446,1058466323519627468),(448,9298276034515498852467),(449,5030631863352923613366808732680307),(450,123159194951713),(451,9298240006267967348906),(455,83566574952471),(456,76171477274750962438660195),(459,4612194984015260409898),(468,4381530368342877992108847482863750),(472,8634062630277010899082),(473,1053962173465329862),(479,132501755527201),(483,1085495068377850032),(484,12765556771658379026443),(488,183623744045126),(489,486447589735653418),(513,157240564908063),(518,118211795902578),(520,120410953375858),(522,117661972979827),(524,13208949747138566045766),(533,124259109585010),(538,1121523315909517519),(543,56630687948874),(549,131953543487632),(551,1558296054712647754),(570,1117019166458962054),(588,111829881506892948152139803),(589,1558295504352788506),(590,2147737622),(591,53332488683552),(592,563016481593032760),(594,1062978720179241074),(605,103367400792108542871592982),(608,104576695600647841765367834),(626,74962256293718160435232903),(628,413),(629,66528238829624),(630,134154512908402),(631,2914833287466285522969),(633,420),(634,76170591763467142023053466),(636,7140032177226189398194071995605024),(641,129208120270962),(647,424),(650,15705333875),(652,136351858401432),(659,124808731189362),(661,15436898419),(662,134705409843314),(671,20771520163811004558456401839370944518),(673,517972787932479526),(680,113652235457531251960594505),(685,1010267275345448851108805279782),(686,986406529451376754),(700,58830449360938),(705,1017933926604423282),(714,106390084357094681826557981),(715,12618117929806504124441),(717,63779392733266),(719,8523328116583991533599),(720,9298276030116244635762),(723,1135037413930401981),(743,15772475506),(745,479159448337096243073358752232683485192224),(747,1017933376915914866),(756,931043344219167655751412547668),(759,30238650351638),(769,563016481593065532),(770,8670983144970533838963),(772,131957033476273),(780,409868250168680467),(784,57181517660198),(785,16979337295),(800,47834259308566),(805,222652312666118),(806,224851335921670),(810,1400676665629884454),(811,3514655),(814,3350807),(815,3350811),(816,3383583),(818,66527433523256),(821,3547423),(829,3187043),(830,213310893555784),(831,623996741244247920398138277975),(832,1269894),(837,1040449724912812182),(843,3547439),(846,7626493056676983223126425174900808),(849,8486326530504804843567),(850,3449143),(852,3547447),(858,26391433527334),(860,222108463186019),(863,224306009833544),(865,981902929555538035),(871,63779392602162),(873,3514703),(874,120410952753266),(875,27506272503542194532073478),(876,3187027),(882,3514711),(884,56628540211247),(885,123709622419609),(888,3514715),(896,3514721),(899,396364600662482975),(900,1824024375511933004),(904,3449191),(915,1400966),(918,307045703955184262902547415072),(919,128658296430691),(920,3416435),(921,3449203),(922,138548934877277),(923,544997684231733304),(928,74962256293718162583183475),(931,3449209),(932,119861196939379),(934,563013732679901276),(936,8043748803868984664179),(937,7140032177226632345236223594078240),(941,563003285641101341),(943,4243215057748501389391),(964,963870386419859479),(965,9298276037814301646908),(974,1035927980456927274),(975,16980230241),(978,14497276042),(1016,70730241085243671794761843),(1039,927828387811295254),(1049,86871552294938),(1050,428),(1058,15090724729618744729610),(1060,64985297241889630476427338),(1063,126458200178759),(1067,118207768879242),(1071,986405979695562867),(1073,119311441690777),(1074,2072782),(1075,13872496542763753201752),(1077,972895730905047175),(1078,16107815056),(1082,856720399398518237010145697818),(1083,3088695),(1084,4612167953620597448730),(1086,109412398870107956041179215),(1087,70730241089747271422132338),(1088,3481959),(1094,9150666051479267770566),(1098,8707854111270720045196),(1100,129758144315531),(1102,28110587807869520008265734),(1103,108203325485551235583762470),(1105,8892371075658583056529),(1106,113643491678320666228826199),(1110,1040440377856114857),(1113,127008090284167),(1117,12987052816778924843040),(1122,123155906789409),(1123,108207494967663784778072111),(1125,1117015867454496920),(1129,517963990832963606),(1132,63473070155292609173970966),(1134,1135026959375073312),(1138,16107225185),(1139,3481903),(1140,13892837510),(1142,11142342353119804121105),(1145,3449175),(1148,416),(1149,12618554848791562485782),(1153,9150593984536427307062),(1158,4612203994514123972650),(1164,119857236672543),(1167,1008920126588764193),(1168,36573843362474465589395478),(1169,3416411),(1171,14832607381),(1175,86871888756769),(1179,13208413754460270542886),(1186,1135030266030686301),(1188,129206173802669),(1191,66194370657973198062354454),(1192,240187873930778819719017537562),(1194,9298154412583192723617),(1201,32340684347767820887670790),(1202,100615582834826),(1204,9298275992726473170974),(1206,1058472921126330575),(1207,13651153631026661179442),(1208,76169927396920719559032864),(1209,118211594346631),(1211,14020088509751603503133),(1213,15772434571),(1214,131956429406352),(1216,3481963),(1217,3416427),(1221,1695903),(1231,977398780709625990),(1240,1058469622188712090),(1241,16107307087),(1246,132506587684998),(1257,968389382498336906),(1259,123155906756641),(1269,13356005721448725102666),(1272,856711332602670283501880361034),(1274,1058466873409265803),(1275,1040449725517127830),(1285,100617193595030),(1290,67707963312575267686416417),(1292,129206509461638),(1302,26297235985448724523532298),(1304,846820507706706249576388157522),(1313,136351656902713),(1314,1058472370632253645),(1320,139098825392161),(1324,1558295504352813130),(1332,1053955572166901857),(1337,9298240006267967471818),(1338,1288077325875019807),(1339,225331384385924658206408327174),(1340,198467486580808),(1350,14430126215),(1353,931039717331005828323848421448),(1354,8634112154473641828406),(1356,432),(1357,114852565094406983399596124),(1359,1666456668710273139),(1360,8670947113974021800089),(1363,1040455773166428295),(1375,127008761258150),(1382,355810211233259542),(1383,123709823385689),(1395,121510733349021),(1396,1040450275608092807),(1403,1085496717980852429),(1406,1040450275608289415),(1411,65288746528717261354746001),(1420,13893156939),(1421,1044962122311327951),(1428,1695889),(1430,127008090284239),(1432,129207784521867),(1433,129207784562827),(1434,127007486197961),(1437,13208413748962376736809),(1442,7707625170669437061222499319775321),(1444,1040455772629557383),(1462,1013428126947156118),(1463,76171219020335035855536300),(1470,1824007878944710662),(1471,123709890822301),(1477,12617969311018801094687),(1488,8523382168583801094294),(1505,1135039063399309484),(1511,1666447868322136114),(1517,128107534688406),(1518,76171182131347190535766170),(1521,15503999111),(1527,13825351777),(1529,15033311311),(1533,16107962574),(1534,123155906691105),(1542,164378196393990),(1553,96768433111086),(1554,16107962512),(1556,1302574),(1559,100616522227758),(1563,15034073232),(1583,16107815009),(1589,1302673),(1595,124258908258418),(1597,1843312),(1609,13577348635934797389872),(1622,1117015867252736089),(1630,74961665934843113161072789),(1635,1135020365459718241),(1641,12349530247),(1642,13356577678601401155626),(1651,824246703410593945),(1660,13355924648408021327914),(1661,1974396),(1665,9150404784419448447030),(1667,13872496542763753201720),(1680,10671497350),(1690,968375087236694151),(1702,11437373169657520111647),(1705,87971601793159),(1718,1842038771873669164),(1722,100617260679191),(1732,1751930493697449994),(1761,1040455772226789511),(1794,74962256293718162583183510),(1798,119857237205085),(1839,824246153520562329)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2567521 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x6c60c1823710d9 0xc840a1822b0336 0x7f20a1c14b0386 0xf4c64986190432) (w 0x1140d0858b0726 0x1fec40287fd0fe6 0x195c27487290fee 0x60c3e687ff106a)) (q (w 0x3c0a186350f62 0x3c31d880300c2 0x49609287be80c3 0x50e41a86570805) (w 0x17e287898100bd 0x1863d8814300c1 0x308a05bc0b7001d 0x10620a5c1e303ba))) (q (q (w 0x5ec12e41a1909e 0x2e605c8180838f 0x28c0c0c1170259 0x682051c061016e) (w 0xaca05bc50f1102 0x9405b41a18caa 0x60c0ab851d0c76 0x28c030800f1006)) (q (w 0x38c11b81668147 0x4d410382810336 0x3ca05bc15f02b6 0x94071c803109e) (w 0x143c440863b01e7 0x28c0c18061001e 0x11741138a30826b 0x135419783f50a36)))) (q (q (q (w 0x4b4119815f001e 0x4d603081350306 0x1fca0abc05b0655 0x18401281350192) (w 0x3c31c80a30306 0x21e440240619852 0x1ff43f987f70f36 0xc1429580fc8147)) (q (w 0x326030800f0376 0xbbc003852b12f5 0x5ec030800f0376 0x4d608f800681fb) (w 0x3f4030800f0376 0xa0441981ae83af 0x9f409681c70456 0x75c06b852b057a))) (q (q (w 0x5ec030800f0376 0x32607e80ed0192 0xa7418686350f15 0x184182831b001e) (w 0x18ec00786390192 0xe4436740d7801e 0x9cc1fa82630b8e 0x7d419586350762)) (q (w 0x20c2798733001e 0x18d40a240fd80c2 0x20c07e81cf04c6 0x1fc416a4083801e) (w 0x1840fa813b0656 0x32406b80830a52 0x217c01f87f081fb 0x20c07e82ef028b))))) (q (q (q (q (w 0x20e03080c901ae 0x3f604187490655 0x7bc181842b02c5 0x324294806101fa) (w 0x7b402f40fd8276 0x3f42948061063e 0x17e06480d70106 0x17c09d807d05dd)) (q (w 0x18406480d70106 0x3c31d800f0c72 0x3cc6ba815280bf 0x3b41958c2f0636) (w 0x4ec092805f02fa 0x184287888103da 0xb54003407d8192 0x14a4030813b00fa))) (q (q (w 0x3c31d81f50192 0x4ec07c878a80fb 0x1a02041c07d0192 0x46206bc05f0636) (w 0x50c02f40f992d2 0x4ec041826301f2 0x220406b80f30192 0x2e202fc0c90a1e)) (q (w 0x4ec02f81ef0856 0x1f4064852900c2 0x3c31c800f0c76 0x33543fe400f9852) (w 0xcaa02fc50f1302 0x18628a800f17c6 0x1fda03ec35d17f5 0x1ff43f98805072e)))) (q (q (q (w 0x2f8c28e805e8107 0xbe40f6832b0ffe 0x73c03e800f0c6a 0x1860bd806080bf) (w 0xad205cc1950f61 0x48c0b240c9802a 0x20a06bc97d0c6a 0x35c5fe87ff0c6a)) (q (w 0x55c29383b10192 0x184003831b17c6 0x3c0f6817b03ea 0x3d43fb40c980be) (w 0x3ce064810681af 0x20a05cc55d0171 0x1ffc05380ad03fa 0x2e43d8849d0f9a))) (q (q (w 0xbc10182170252 0x6fc0038069007e 0x70c115800f1846 0x94a05cc0f30192) (w 0x53405c819b0362 0x3c06480f300be 0x644cf83a88173 0x60c11b81d902ce)) (q (w 0x66c12982690296 0x57c012812d040e 0x3cc0a681c30172 0x17e007805f0192) (w 0x1e6c3fc86fb0b29 0x2e653a8661100a 0x28a064c1c50f85 0x35e3d8879b01ae)))))) (q (q (q (q (q (w 0x1ff43fb83470fe5 0x18408340f38f62 0x3ce079880481eb 0x2e6319863b0171) (w 0x1f7c481875b0fa9 0x18ec08a879b0172 0x2e63fa87b10c66 0x1f7207cc0190485)) (q (w 0xcac07c80b90192 0x17c007887f0fea 0x3d40bd835d03ea 0x16bc02788948173) (w 0xcac16d805b0abe 0x56c14f84ed081a 0x13e0fa80df001e 0xcaa064c5a70b6d))) (q (q (w 0xa4027819b01f2 0x72c06f805f001e 0x5ec0fa83b501ea 0xda419e80c8809f) (w 0x1584116824301f2 0x13c06b815b0336 0x3c31981cb0172 0xd7406f817b00be)) (q (w 0x1c07c82ce809f 0x2e60fa800f03ee 0x2e4027815717f9 0x13e02f80f50c76) (w 0x290c3c48cad1241 0x249c1e3802b0a92 0x13d43fa80cd07ea 0xa5c02b84b1095e)))) (q (q (q (w 0xac03587b08057 0x1c1688069007e 0x308c252812d037e 0x95c401822f040e) (w 0xc8c0e183210336 0x3d431d8633009e 0x2942015c00f00be 0x9407682b9022e)) (q (w 0x13e31a807c807f 0x1ffc04186d50655 0x1841ae817b03da 0x13e0158363009e) (w 0x3b419586d50615 0x199202bc0610056 0x2a3429682a1058e 0x22cc22e8cbd1006))) (q (q (w 0xb6c0cd85490abe 0x37c1608be301f2 0x18ec015817d0412 0x28c0078061009e) (w 0xd740bd802b01da 0xc2c02b804f0c66 0x4b2027c02b01da 0x175a02bc31b0582)) (q (w 0x1fdc3f98cf90a3a 0x143c4c080250ffa 0x5f410481ed00ae 0x184027802b0302) (w 0x1a04015404f82f6 0x64401540578636 0xac027825c80c3 0x112c05b82f080d3))))) (q (q (q (q (w 0x9741aa80dd0022 0x1ae08b8113057a 0x7a403ec1350fed 0xc6440288030a3a) (w 0x2314497863500b6 0x8cc027802b00d6 0x130403e406b80c2 0x3b415e879b100a)) (q (w 0x20d4378803f0466 0x15c035851517c6 0xfe030802b001e 0xfc1df80d504b9) (w 0xfe027802b00c2 0x1514171860901d1 0x440b3844b03b2 0x6fc02d80150032))) (q (q (w 0x57c09682bd04ba 0xfc007802b00c2 0xd7c0344011809e 0xdc02b80110c76) (w 0x18e45fd4011801e 0x17c340831b0057 0xdc00886370022 0x20d2007cc29001e)) (q (w 0x2c40d5401185f6 0x1fd440187cd08ca 0x3c0f6879c806f 0x13e0828154807f) (w 0x15e3fd83310f99 0x1f34027c04f0939 0x195c3d8856f0ff6 0x17e007805b906a)))) (q (q (q (w 0x200c3e681210ff9 0x143c44080618ff6 0x1a6007805f0ffe 0x18842dd86350265) (w 0x2c40d3854b0566 0x1d0c3d887fb1006 0x3c27986a509d2 0x1a43ff87cd0466)) (q (w 0x98c1c381c880d7 0x18405881a70566 0x220429587b10ff6 0x13cc35287ff0a1e) (w 0x1ac03482330f9a 0xfe318800f007e 0x195c2b7804f0ff5 0x65a030c7cd106a))) (q (q (w 0x193412882670db6 0x2b4058810112c6 0x153c0fc849d0116 0x69c48685430a9a) (w 0x20143fe88c70e5e 0x1f3428788810ff6 0x1ec447c87311306 0x3c01f87ff00b6)) (q (w 0xcc40f681ce807f 0x1fec0d382b304c6 0x8cc05884f30d4a 0xfc3d8800f0f9a) (w 0x16e0e68126807f 0x13a034c633007d 0xab2027c8350cae 0x64a035c2670592))))))) (q (q (q (q (q (q (w 0x7c428f864b1676 0x13c04580ad03f2 0x143c440849d0662 0x1a940d3806b0e66) (w 0x19342ad404f89e6 0x22c05681d503f2 0x1ccc24e86e90662 0x22040d3853509e6)) (q (w 0x2df4202407d8a1e 0x156438b87190db2 0x17f4367841b06f6 0x67c15482ab0942) (w 0x2b42ed84e90e86 0xb2c0ea85fc8107 0x1ac11c823b12c6 0x1f4423406b8106))) (q (q (w 0x1fec2d5804f03b6 0x2272027c7b1001e 0xa14301861b0782 0x150a03ec08f04de) (w 0x2fc03e81a9001a 0x20d432b849d02aa 0x13cc39985c30e9e 0x1d0c28788810aa2)) (q (w 0x340c3ec807d89d2 0xde43ef8a950fba 0x1ccc02787d70f5e 0xfc007805f09e6) (w 0xfd42cd404f80d2 0xfc31b804e80bf 0x74c10c824e809f 0x1fc034c6e90662)))) (q (q (q (w 0xac4045c5ab077e 0x13cc35282b304ce 0x3c0d382330162 0x1fec01f804f0f9a) (w 0x30340ef403f8f62 0x100c01f40318062 0x13e3d888350cae 0xa54047c333001d)) (q (w 0x145424e80b10fea 0x1f343d8804f0c66 0x2de1d688988147 0x28c4b68aa10219) (w 0x21940278b2d06c2 0x28e3e687b10452 0x1e1403189b117e5 0x55407687f30ffe))) (q (q (w 0x12743358099013e 0x18e02782291532 0x1c2c22a852100bd 0x2fec2ed8b7d0902) (w 0x201440187850fee 0x2c405681550fea 0x12743358099013e 0x15bc29780631532)) (q (w 0x1ec402780a30056 0x8ec10c803080bf 0x20c34b80318472 0x2a6404280b1015a) (w 0x200c40280d1103e 0x20e1eb8a7880c7 0x15bc2978063001d 0x28c02f86370b56))))) (q (q (q (q (w 0x70a02fc7b1009e 0x614031c1470096 0xc3425981310f36 0x1e144d9878b1536) (w 0x3b440187fd0ffe 0x13a43a780b9900a 0x195c0aa849d013e 0xac3f9800f106a)) (q (w 0x1aa04fc05f0146 0x1aa440187fd0bb6 0x2a6434b84e90e86 0x14bc40280ad014e) (w 0x3c0aa86370b56 0x20d432b8a75093a 0x17c051804f013e 0xaac018405f8f62))) (q (q (w 0x27dc28e83f50b8e 0x2b40aa87f5011e 0x1ccc04c80a70162 0x13cc24e86570d2e) (w 0x15bc00788351532 0x145404782288063 0xc6027805f0062 0x1fdc3fc81e51005)) (q (w 0x200c15787f8809f 0x1ec202fc7f50162 0x22ea018c7cd0062 0x1fd43ea890301ce) (w 0x8a035cd030fba 0x7040638afd0706 0x8bc5e14023800e 0x47c0ba80b70386)))) (q (q (q (w 0x6dc00e408f841e 0x18e4011409f85ba 0x73a047c635011e 0x66c0b98211153e) (w 0x1bac0c58315160e 0x28407687330f0a 0x26cc2ed84f30132 0x1fcc4018acd01a2)) (q (w 0x1fd431a800f100a 0xc404786050c72 0x5cc0cd408f97f6 0xb140e78261036e) (w 0x147400040a3857e 0x28c13180230b86 0x13cc04c80ed0e66 0x200c40f80d10bb6))) (q (q (w 0x18e431a800f100a 0x1c32011c03117f6 0x7a40228521108a 0x195c40288030fee) (w 0x23c01187f5106a 0x15bc5fd86350c72 0x3a2011c7b10a5e 0xb0c3c280130316)) (q (w 0x341c22e82c701a6 0x176c4d9809910ce 0x20143f98803103e 0x13a43a187fb0ffe) (w 0xc45fd8639052a 0xca011c023001e 0xe2c53940338152 0x34401a8032808b)))))) (q (q (q (q (q (w 0x200c3fa881f109e 0x20d436987fb0fe6 0x1e6c0c480628067 0x2a6c18684b30262) (w 0x1d3c14a88050f16 0x3444d984e901da 0x3c3f987fd1006 0x8e0158bfb0046)) (q (w 0x1ffa031c07d0b35 0x18dc011c7b10046 0x25bc1fa8ba080fb 0x22ea047c0a304c6) (w 0x23c3fa846501d6 0x26407687f707b6 0x19438087430e66 0x13a42798acd01a2))) (q (q (w 0x200c40285db106a 0x16ac2b7852f0ff2 0x2122047c00f0c66 0x1fdc46e83930972) (w 0x15c411d40a7900a 0x34005897707a2 0x1c017864d0216 0x1b4c55380a70922)) (q (w 0x264274874f106a 0x1a5c56680d1010a 0x197c40287fd1532 0x211401787f08017) (w 0x176c00587f501e6 0x1fe4401880501ca 0x20d438086570a2a 0x1f404780d101da)))) (q (q (q (w 0x3c01880230c66 0x1b3a005c0230c76 0x1fca006c0870112 0x11cc05a400b8016) (w 0x394163865d09d6 0x26f43fc80090532 0xc4c019843b0c76 0x3429582a30ade)) (q (w 0x2b3404c88030bb6 0x2641a87010fe6 0x243fe872f00c5 0x1fec4018cfb0bb6) (w 0x3c01180310546 0x263d8807d0016 0x286419b89490385 0x1e1416f801d0516))) (q (q (w 0x3b401c87f50142 0xa1c24e81550132 0x1fe441a86570c62 0x4003400b8c72) (w 0x18c431b800b0a56 0x60188009050e 0x2e21a80390ff1 0x7fc03382711231)) (q (w 0x1e1416f828b000e 0x3b400587f50142 0xa1c24e81550132 0x2e04f88350cae) (w 0x5ac13184990fed 0x55404c80ed0d46 0x1d3c41a8657093a 0x260c279873309d2))))) (q (q (q (q (w 0x204397800d91f2 0xa1c00787ff0016 0x1ff440288f91306 0xc400480010c6e) (w 0x98c5e740018c62 0x381405189f70a3a 0x20d438080fa8017 0x7a45be86b88047)) (q (w 0x18d440188050fee 0x1fd405780970046 0x554076800b02d2 0x127432b87330132) (w 0x14bc000883509e6 0x2e00480310ade 0x1e2c4b7804904dd 0xff40818635100a))) (q (q (w 0x1fd43fb8071015e 0x55404283cd1006 0x1ccc24e88350cae 0x1d04151809709e6) (w 0x14bc00585151692 0x2e00080310012 0x8e2958b33000d 0x8c0b481d10ea1)) (q (w 0x201400680748047 0x1ffc39787f90c6a 0x239447c89830ffa 0x240058023001e) (w 0xb1c69a400d8062 0x1ffc44f8737033a 0x117440187fd0ff6 0x8c006816910d6)))) (q (q (q (w 0x2400584f30e22 0x1fda005c0010062 0x20143fc806501b6 0x1c042b785ab1006) (w 0x3631d8633106a 0x8e401813f1009 0x2cb458d845d0a92 0x1d0c00685150c66)) (q (w 0x18ec038402f89d2 0x14bc1e687f5012e 0xbc00685151692 0x2400580010062) (w 0x21ac1be8750801b 0x1bc2958b33000e 0x342958b3315ee 0xbe00580310012))) (q (q (w 0x1c063838105d5 0x11d2019c0670c66 0x3c01987510c76 0x24000800d0016) (w 0x11d2017c02f0062 0x34017863b02d2 0x400480310016 0x2602788048003)) (q (w 0x16a000c0010f61 0xb5c3cd400b822e 0x5640f581bd0f0a 0x2c40af8803100a) (w 0x13a43a788350cae 0x181431a80010466 0x43e6802517f6 0xdc3fc400d8056)))))))) (q (q (q (q (q (q (q (w 0xf64516402f804a 0xff412481030c82 0x6ac3fb815908c2 0x2c43f988030ffe) (w 0xc627988350cae 0x8cc3e68025001a 0x2312006c02b0002 0x940af86350016)) (q (w 0x7ac05c400b8002 0x1fcc401800b02b2 0x20d432b87cd0162 0x411984e90e9e) (w 0xae006802b001e 0x34119863101e5 0xac018802b0002 0x411987cd004a))) (q (q (w 0xfe40418558801b 0x2e2c01183750596 0x1fe423287070942 0x1d0c31b88030c76) (w 0x201441a84e90dca 0x411987f30016 0xba011c5ab0a5e 0x8c27986370c76)) (q (w 0x3600087cd001a 0xd345168a7714b1 0x40f382328047 0x36006803f01da) (w 0x98c4b782f510bd 0x1ccc41a802505ce 0xb12015c23309e6 0x1c0e084e5153e)))) (q (q (q (w 0x26418a802b023e 0x200c2ed81bd02b2 0x195c0b0879b0c72 0x1ccc274874f106a) (w 0x4005880509e6 0xd1445682cc8057 0xe2c13183d10396 0x200c1fa82e912de)) (q (w 0x18e408b832f09aa 0x1b4c3998bfb0056 0x1fcc402883509e6 0x782015c00d0016) (w 0x1b9419783f502be 0xc6119802f906a 0x192c38480af11a5 0x7a429083170e16))) (q (q (w 0x18d440283470bb6 0x317c3fc86391006 0x1fdc1fe82490792 0x195c29787f30ffe) (w 0xac11988350de2 0xb7c00e402b8002 0x14fc210844e803b 0x19041b9834d0046)) (q (w 0xff441a86f111a6 0x5cc0ff87f08047 0xb3417f81cb04da 0x23144eb81171146) (w 0x66a019c0250c76 0x1ff404c8231062a 0x201445183470046 0x18cc29788c513ae))))) (q (q (q (q (w 0x195c12483fd0792 0x20d437887f70fe6 0x18ec1df80330466 0xae00680010056) (w 0x45c21f838b10bd 0x1fec46287f30067 0x11201bc233004a 0x18e4071816f0c0a)) (q (w 0x1c4429580250fe6 0x4005803709e6 0x4c074400b8056 0x26422e82df003a) (w 0xd425d875f1006 0x1fec3f989d70fee 0x8cc41a86e502be 0x2bc29f849a8027))) (q (q (w 0x20f401183dd029e 0xf244028091006a 0x18e43fb83fd0492 0x20d437886570c6a) (w 0xac00582330026 0x1fcc0078001001a 0x9401988c48017 0xac3fd863b0466)) (q (w 0x2e000800b0fe6 0x2c3fb82250025 0xac3fd87f30696 0x4119800f001a) (w 0x41c280968017 0x17404b400d8016 0x4e0058001125e 0xcfc00383651119)))) (q (q (q (w 0xba41d38515082a 0x4c31c832f09aa 0x2c0338001004a 0x4e401f400d801a) (w 0x940068013022e 0x2a006c00b0002 0xd9a009c001011a 0x1fdc402879b07fa)) (q (w 0x431a800d0466 0x73c2be83d4803b 0x1ccc28e85c704c6 0x3b40a4851509e6) (w 0xff432083450bde 0x1f34058800f0fee 0x4005800d0466 0x8cc1a282248047))) (q (q (w 0x98c456402b8002 0xce28e819b0b8e 0xcc2a381b70335 0xce4103815b0056) (w 0x13cc399802502d2 0x7401187f707fa 0x8cc005800d0026 0xcf41d9401d8002)) (q (w 0x14543fb802b111a 0x4c31c800d003a 0x2b3c47d401d8016 0x5fc227814f0966) (w 0x57c5228a730716 0x1bc4372852b004a 0x1fdc11983fd106a 0xae12c851a8047)))))) (q (q (q (q (q (w 0x234c0a78b1902fd 0x8941a2802b08ba 0x8cc41a86f102be 0x4c31a87f70046) (w 0x34000801d0016 0x2e02e891e8003 0x1ec4000863b0025 0x57400a80768003)) (q (w 0x9fc0cc8214801b 0x2fea009c2d3020e 0x4036800111d2 0x23a4000401d97f6) (w 0xc0402c820a8047 0x18dc00e402b821e 0xd639381068067 0xbf201bc6330039))) (q (q (w 0x1b94259807b07ea 0x19fc3e68835093e 0x2ac4b840398c66 0x1a2c5f1845d0afa) (w 0x15c00b80c315d2 0x7b400780590c66 0x29201fc001020e 0x290c656894f0942)) (q (w 0x1d0c27c806b02f2 0x331c41a84e90e02 0x1fd40028059001a 0x1fd46568038808b) (w 0x1640bc80108073 0x1142978d530072 0x3c01f87f5006e 0x7401a85ab0002)))) (q (q (q (w 0x6436140118066 0x32b433f40398186 0x174c006403f8fea 0x1fd4002803f00b2) (w 0x20d438080390c66 0x400780330022 0x3c0098035003a 0x363fc8035000a)) (q (w 0xeb44fa894912a9 0x28c0038141064e 0x4618380c502ba 0x331c1f0896f0ef1) (w 0x13cc36787330366 0x25cc16283f504c6 0x18cc0088059002e 0x740008637018a))) (q (q (w 0xbfc27c4011801a 0x15143fa857d0ac2 0x4dc00b801917c6 0xe2c01b88350e02) (w 0x46c003805910be 0x7400086370022 0x4f40004011801a 0x1d4c72f84f88027)) (q (w 0x20d43808d21002f 0x18dc31980130fea 0x44006801d0002 0x208403288228073) (w 0x1c0431980171032 0x16400c86c3106a 0x16ac00880390182 0x7400086370ade))))) (q (q (q (q (w 0x512008c7f9001a 0x282c5b74039827a 0x123c172851917b6 0x334c07086371196) (w 0x5743d2840b0282 0x3041d887f105a6 0x3c01b8039000a 0x44006801d0002)) (q (w 0x202c0298836800b 0x4e009800c806f 0x1c043fc80170fe9 0x4c0198c6b106a) (w 0x3400286330002 0x251406c4013803a 0x397c4038819103a 0x1c043a9801714d2))) (q (q (w 0x18dc5f18037106a 0x30402c80190d86 0x145400286330026 0x74000800d0022) (w 0x1fdc0328804800b 0x12006c7f91006 0x4002806d0046 0x18dc319800c800b)) (q (w 0x74002811d0b56 0x1ff2006c56f0002 0x1fe43f987f710ea 0x3b400688350de2) (w 0x4002811d021e 0x41058004801b 0x16006800100da 0x36673816d000d)))) (q (q (q (w 0x57c0ae80150069 0x540068001000a 0x4002815f02ba 0x1600280010056) (w 0x14000863b0075 0x173a002c3050003 0x13bc3d8400d8002 0x3c3c287f30f9a)) (q (w 0xe3c40f401193ae 0x165a009c00f0f9a 0x20d446c86e507ea 0x200c000878508d6) (w 0x1f343c486391486 0x4400980250466 0xec008c0050f62 0x1443fc40138c76))) (q (q (w 0x4600987f30022 0x1c1a18dc30335 0x84c2c183a102e6 0x140c0218bdd0422) (w 0xd940dc40138002 0x2ccc18480070336 0x560008503054a 0x1fec40181a703e5)) (q (w 0x5e3c287cd0ffe 0x418280ef0f61 0x7608280468033 0x418280b30f99) (w 0x18e4401878508d6 0x8e00c823313ae 0x3c011863b002d 0x18e400083050466))))))) (q (q (q (q (q (q (w 0x444c5801913ae 0x237425c8b448023 0x1fdc274874f0002 0x5e40287fd0b16) (w 0xcd200cc3d70481 0x407b402389ba 0xce1d68b308057 0x402180010175)) (q (w 0x1cc3fa40358c62 0x43fc8c5f031a 0x65201ac7b1006a 0x1fe43ff8bef0666) (w 0x428187b1001e 0x1fec0d381b4806f 0x43e687f91006 0xd401b800f0ade))) (q (q (w 0x7424e40358c26 0x1fdc402818d0fea 0x3c3e687f90ff6 0x1ffc01a87b1003b) (w 0x14015856f006e 0x15bc00e40358c66 0x1ec400680350056 0x7c030400d800a)) (q (w 0x3c00680010056 0x1e7a006c0050f62 0xac200ac7f9002a 0x56200ec60110ee) (w 0x1c54188866b01fe 0x1c3429285350342 0xd616482cb1ada 0x229434e841f1715)))) (q (q (q (w 0xf94348874711e6 0xd4123823907d6 0x69c2a5801d0002 0x1fdc0588465001e) (w 0x1fe400a87fb0056 0x200c30982330ade 0x3431987ff0c62 0x4a00ac7b10f9a)) (q (w 0xb42cf4013822e 0x6740d2828f0c9a 0xc4200ec00f0002 0x8e40e98283048e) (w 0x3fc00e8d4d0566 0x2c400085ef0206 0x143c47384f30d4a 0x4c3fb8bfb001e))) (q (q (w 0x1f34000812d0ffe 0x1fe400680150466 0x6c08840138c6e 0xd0c0038abf004e) (w 0x45c01180330b06 0x2ff4096815f0022 0x34012812f0a06 0xd3411e40078002)) (q (w 0x1c1c11083d707b6 0x119405887f312a2 0x1fdc594801b8466 0x2ff40098803000e) (w 0x1e3fc800d0f9a 0xacc141800302b1 0x13cc32b86a51a9a 0x69c11980b1106a))))) (q (q (q (q (w 0x343e680070ff6 0x1ffa001c001001e 0x1ffa001c0030c6e 0x1fe400a88050082) (w 0x1a2009c00d0f9a 0x13cc3528d4d0592 0xc40180130b56 0x3c00387fb034e)) (q (w 0x8cc3e68bfd00fe 0x42001c7b1001a 0x2740a8400792ca 0x5cc003820d057e) (w 0x40f7807902ea 0x18e400140138022 0x4006812d0026 0x57c01182d6802b))) (q (q (w 0x4b400880130006 0x5da00ec001001a 0x9340d3854b06b2 0x3c3ff87fb1006) (w 0x7c00880cf0002 0x1f34095856f003a 0x4c001863b0a16 0x54000800d025a)) (q (w 0xf94211821e8007 0x1d6c3a680cb06ee 0x1ffc31888050e6a 0xc3fe85f30002) (w 0x1272006c6370f36 0x1fe400681170136 0x1ffa006c7cd0002 0x17cc31887f9002e)))) (q (q (q (w 0x1ec431b8003001a 0x40d68bee801b 0x1fe440187ff03f6 0x4240c289f08027) (w 0x383424a8497009a 0x218c24f8c2502aa 0xf7c3f98b2d08ba 0x1ffc3fb87f90022)) (q (w 0x248c11488350cae 0x184c006801311f2 0x88c46e40158f9a 0x4c3fc8c5f031a) (w 0x4e00680150f9a 0x563f98019103d 0x26a009c6330025 0x195c000881f0806))) (q (q (w 0x2cb200bc00f106a 0x17c0088017031e 0x1fda00cc7cd001a 0x763fc8803002a) (w 0x7e00c800d001e 0x1174011c8dd0ff1 0x4c00c801f165a 0x7c00487f4803f)) (q (w 0x1f340098019001a 0x19c42b89d28027 0x443fc86230fe6 0x1f3411480010822) (w 0x641a981948033 0x4c00185290002 0x11b419d4019801a 0xedc39683eb126e)))))) (q (q (q (q (q (w 0x1fd431980550ffe 0x1c4404c80b1015a 0x54279849d079a 0x200c3fd87f7034e) (w 0x3c00880010ff2 0x184c00c800d0026 0x362433e40138f9a 0x15402383b70206)) (q (w 0x11b423887f50132 0x8c004801d093a 0x1fe440188050fee 0x3400780110002) (w 0x1ec43e680190026 0x2c5fd4009800a 0x2e0048bfd0c6e 0x137c50a804b04b5))) (q (q (w 0x2ff4001800f039a 0x4004812d022e 0x1afc2f18a92801b 0x9ac0f88d6d0e36) (w 0x168428e857913d6 0x4007852f11b2 0x252009c4e90e86 0x14a43fd8c77034e)) (q (w 0x2b9c1c5836f0026 0xfd412a84b109b2 0x1ff43fc84651716 0x260c058800b1006) (w 0x13cc47986a511f2 0x8cc3e68003001e 0x2014000812d022e 0x82006c009001a)))) (q (q (q (w 0x15242bc85e90732 0x6740d2854512c6 0x42748743001e 0x91c0f886b4802b) (w 0x147400a82b30622 0x1a943fe87ff0292 0xfdc1ff8707068a 0xb24165800d0fee)) (q (w 0x23cc5c583f511b2 0x43fc846509e6 0x8cc0588003001e 0x2400588030f9a) (w 0xbca00ac6130c66 0xb241318311042e 0x69c0d18d4d0566 0x2e2c1ff80150ff6))) (q (q (w 0x2c40187f908ca 0x13cc47986a50162 0x8cc3e68003001e 0x4b40e6800d0fee) (w 0x4a00ac0010012 0xf541d9838b0682 0x260c05887fd0036 0x343fb837111f2)) (q (w 0x1c1c1a28015100a 0x1fe42328b8b07ea 0x13cc479800b1006 0x243e682330006) (w 0x1ffc164808a801b 0x1fec0d380411a9a 0x2c40187f9001a 0x1f3400784f30d4a))))) (q (q (q (q (w 0x2400a88050466 0xf4003400b8f62 0x3c11d819d041a 0x143c47381ed0002) (w 0x24096800b00f2 0x2631a80078002 0x652005c639000d 0x43e68017017a)) (q (w 0x61c06b400d800e 0x42408b2d0052 0x65400180070022 0x31ea004c00d0012) (w 0x2645b68345126e 0x6340d3849d0fea 0x3c3e687fb1006 0x2c27987110022))) (q (q (w 0x263d880070012 0x400480310259 0x3c42cf400d800e 0xe2c59a83d516fe) (w 0x148c43e89eb0fe6 0x1fc0bb866d0cf6 0x1f3428580cf0002 0x18d4402852f0256)) (q (w 0x46008863b0ffe 0x146c0d286d70489 0xd6c1f783e903f2 0x440b8876d11da) (w 0x260c3fe87f70ffe 0x3428788e711f2 0xc0af80b10016 0x4b431d87cd0466)))) (q (q (w 0x3c00380010012 0x1f34058802e8017 0x8cc0038001025a 0x69c3fd40078012) (w 0x24c27986a50566 0x2c40058529000e 0x243e68233004a 0x1ec4001800f0002)) (q (w 0xe01d8001800a 0x262c61b8c6b0001 0x18ec00140018002 0x2) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h40 h55 h59 h61 h71 h73 h95 h96 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have u114 := (R (R Z4072 u32 32) u96 96)
  have good : Claims4 f s2567521 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4076 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1051,Z2080,(R (R Z3096 u59 59) u64 64)⟩,⟨(R u40 Z373 40),(R (R Z1286 u73 73) u81 81),Z2256,Z3496⟩,⟨Z632,(R Z1494 u95 95),(R u63 Z2396 63),Z3762⟩,⟨Z810,(R u98 Z1829 98),(R (R Z2748 u119 119) u125 125),Z3923⟩⟩,⟨⟨⟨Z172,Z4122,Z172,Z172⟩,(R u18 Z1094 18),(R u34 Z2128 34),(R u128 Z3214 128)⟩,⟨Z519,Z1337,(R Z2302 u61 61),Z3572⟩,⟨(R Z665 u73 73),Z1536,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3806⟩,⟨Z924,Z1886,Z2789,Z3952⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4156,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1177 u95 95) u119 119),Z2185,Z3318⟩,⟨Z555,(R Z1391 u123 123),Z2339,Z3642⟩,⟨Z718,(R u98 Z1739 98),(R (R Z2642 u119 119) u123 123),Z3854⟩,⟨Z963,(R u34 Z1922 34),(R (R Z2933 u59 59) u61 61),Z3978⟩⟩,⟨⟨(R u71 Z335 71),(R Z1234 u96 96),Z2226,Z3460⟩,⟨Z610,Z1440,Z2368,Z3719⟩,⟨Z778,Z1789,Z2680,Z3886⟩,⟨(R u82 Z1007 82),(R u40 Z2020 40),Z2972,(R (R Z4050 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4104,Z88,Z88⟩,Z1058,(R Z2089 u33 33),(R u128 Z3114 128)⟩,⟨(R u1 Z421 1),(R u18 Z1299 18),Z2262,Z3517⟩,⟨Z638,(R Z1498 u125 125),(R u63 Z2402 63),Z3771⟩,⟨Z818,(R Z1850 u104 104),Z2753,Z3929⟩⟩,⟨⟨⟨Z187,Z4129,Z187,Z187⟩,(R u82 Z1109 82),(R u98 Z2148 98),Z3222⟩,⟨Z525,Z1349,(R (R Z2323 u111 111) u125 125),Z3579⟩,⟨(R Z670 u73 73),(R Z1552 u96 96),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3826⟩,⟨Z936,Z1893,(R Z2805 u114 114),Z3958⟩⟩,⟨⟨⟨Z283,Z4161,Z283,Z283⟩,Z1188,(R Z2196 u59 59),Z3324⟩,⟨(R Z559 u73 73),Z1398,Z2345,Z3670⟩,⟨Z722,Z1754,Z2647,Z3861⟩,⟨(R Z969 u81 81),(R u98 Z1949 98),Z2946,(R (R Z4019 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z342 71),Z1242,Z2231,Z3465⟩,⟨Z616,Z1452,Z2375,Z3733⟩,⟨Z784,(R Z1794 u97 97),Z2693,Z3901⟩,⟨(R u82 Z1012 82),(R u40 Z2027 40),(R Z2990 u50 50),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4110,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1069,Z2102,(R Z3121 u123 123)⟩,⟨Z497,(R u82 Z1319 82),Z2276,Z3539⟩,⟨Z648,Z1509,(R Z2458 u64 64),Z3787⟩,⟨(R Z829 u96 96),Z1860,Z2767,Z3935⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4136,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1126,(R u98 Z2157 98),(R u128 (R u127 Z3291 127) 128)⟩,⟨Z531,(R Z1366 u59 59),(R (R Z2328 u111 111) u125 125),Z3596⟩,⟨Z681,(R u63 Z1571 63),Z2598,Z3835⟩,⟨Z949,(R Z1901 u97 97),Z2898,(R (R Z3966 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4167,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1211,Z2211,Z3331⟩,⟨Z571,Z1414,Z2357,Z3684⟩,⟨Z736,Z1766,Z2655,Z3874⟩,⟨(R u18 Z974 18),(R (R Z1984 u7 7) u55 55),(R (R Z2959 u123 123) u125 125),Z4039⟩⟩,⟨⟨(R u71 Z346 71),(R Z1259 u17 17),Z2240,Z3471⟩,⟨Z620,(R Z1469 u61 61),Z2379,Z3739⟩,⟨Z792,(R u40 (R u34 Z1800 34) 40),Z2710,Z3908⟩,⟨Z1027,(R u40 Z2031 40),(R Z3017 u114 114),Z4064⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4114,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u18 Z1077 18),Z2117,(R (R Z3198 u61 61) u64 64)⟩,⟨Z512,(R u82 Z1328 82),Z2294,Z3547⟩,⟨Z658,Z1532,(R u128 Z2480 128),Z3799⟩,⟨(R u82 Z910 82),Z1872,Z2782,Z3940⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4140,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1154 u7 7) u55 55),(R u98 Z2163 98),(R u128 (R u127 Z3296 127) 128)⟩,⟨Z545,Z1381,Z2332,Z3633⟩,⟨Z706,(R u34 Z1723 34),(R (R Z2620 u55 55) u59 59),Z3841⟩,⟨Z953,(R u40 (R u34 Z1906 34) 40),Z2912,Z3972⟩⟩,⟨⟨(R u71 Z331 71),Z1218,(R (R Z2221 u111 111) u123 123),Z3339⟩,⟨Z595,Z1424,Z2362,Z3697⟩,⟨(R Z750 u7 7),Z1777,(R Z2670 u50 50),Z3882⟩,⟨(R u82 Z997 82),(R u40 Z2014 40),Z2965,Z4045⟩⟩,⟨⟨(R u71 Z350 71),Z1268,Z2252,Z3489⟩,⟨Z626,Z1478,(R u63 Z2388 63),Z3756⟩,⟨Z804,(R u40 (R u34 Z1811 34) 40),(R (R Z2726 u55 55) u61 61),Z3916⟩,⟨Z1039,Z2067,Z3091,(R (R Z4070 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z4077 u32 32) u96 96),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,Z1052,Z2083,(R u128 Z3109 128)⟩,⟨(R Z405 u104 104),(R u18 Z1290 18),Z2257,Z3500⟩,⟨Z633,(R (R Z1495 u95 95) u125 125),(R u63 Z2398 63),Z3763⟩,⟨Z812,(R u98 Z1839 98),(R Z2749 u119 119),Z3924⟩⟩,⟨⟨⟨Z175,Z4123,Z175,Z175⟩,(R u82 Z1103 82),(R u34 Z2131 34),(R u128 Z3217 128)⟩,⟨Z521,Z1341,Z2307,Z3574⟩,⟨(R Z666 u73 73),Z1545,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3813⟩,⟨Z926,Z1887,Z2795,Z3955⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4157,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1182,(R Z2191 u59 59),Z3319⟩,⟨Z556,(R (R Z1392 u95 95) u123 123),Z2341,Z3644⟩,⟨Z719,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2644 u123 123),Z3858⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),(R (R Z2934 u59 59) u61 61),Z3979⟩⟩,⟨⟨(R u71 Z336 71),Z1235,Z2228,Z3462⟩,⟨Z612,(R Z1442 u96 96),Z2370,Z3721⟩,⟨Z779,Z1790,Z2681,Z3895⟩,⟨(R u82 Z1008 82),(R u40 Z2021 40),Z2977,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4105,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1063,Z2091,(R u128 Z3115 128)⟩,⟨(R u1 Z423 1),(R u18 Z1303 18),Z2267,Z3524⟩,⟨Z643,(R (R Z1499 u95 95) u125 125),Z2435,Z3773⟩,⟨Z821,Z1852,Z2755,Z3930⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4131,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1113 82),(R u98 Z2151 98),Z3223⟩,⟨Z528,Z1355,(R Z2324 u111 111),Z3582⟩,⟨Z671,(R u63 Z1566 63),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3829⟩,⟨(R Z940 u17 17),Z1894,Z2859,Z3959⟩⟩,⟨⟨⟨Z287,Z4163,Z287,Z287⟩,Z1189,Z2198,Z3325⟩,⟨(R Z560 u73 73),Z1403,Z2351,Z3680⟩,⟨Z723,Z1763,Z2652,Z3866⟩,⟨Z970,(R Z1955 u104 104),Z2947,Z4034⟩⟩,⟨⟨(R u71 Z343 71),Z1247,Z2233,Z3467⟩,⟨Z617,Z1453,Z2376,Z3735⟩,⟨Z786,(R Z1795 u97 97),(R Z2697 u114 114),Z3902⟩,⟨Z1021,(R u40 Z2028 40),Z2995,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4111,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1070 u81 81),(R (R Z2112 u73 73) u97 97),Z3177⟩,⟨Z498,(R u82 Z1322 82),Z2281,Z3540⟩,⟨Z652,Z1510,(R u128 Z2473 128),Z3789⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1866,Z2768,Z3936⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4137,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1129,(R u98 Z2158 98),(R u128 (R u127 Z3292 127) 128)⟩,⟨Z532,(R Z1367 u59 59),Z2329,Z3613⟩,⟨Z701,(R u63 Z1572 63),(R (R Z2615 u55 55) u59 59),Z3837⟩,⟨Z950,(R Z1903 u97 97),(R u128 Z2900 128),Z3969⟩⟩,⟨⟨(R u71 Z328 71),Z1212,(R (R Z2217 u111 111) u123 123),Z3333⟩,⟨Z575,(R Z1415 u32 32),Z2358,Z3686⟩,⟨Z747,(R Z1768 u33 33),Z2656,Z3875⟩,⟨(R u18 Z981 18),(R u71 Z1997 71),(R (R Z2960 u123 123) u125 125),Z4040⟩⟩,⟨⟨(R u71 Z347 71),(R Z1260 u17 17),Z2242,Z3472⟩,⟨Z621,(R Z1470 u61 61),Z2380,Z3741⟩,⟨Z795,(R u34 Z1801 34),(R (R Z2721 u55 55) u61 61),Z3909⟩,⟨Z1032,(R u40 Z2033 40),Z3071,(R (R Z4067 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z128 65),Z4115,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1081 18),(R u34 Z2119 34),(R (R Z3199 u61 61) u64 64)⟩,⟨Z513,(R u82 Z1329 82),(R Z2297 u61 61),Z3553⟩,⟨Z659,Z1533,(R (R Z2483 u104 104) u111 111),Z3800⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R Z1877 u33 33),Z2783,(R (R Z3946 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4153,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R (R Z1155 u7 7) u55 55),Z2170,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z546,(R Z1388 u95 95),Z2333,Z3635⟩,⟨Z707,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2623,Z3847⟩,⟨Z960,(R u34 Z1910 34),Z2921,Z3975⟩⟩,⟨⟨(R u71 Z332 71),Z1224,(R (R Z2222 u111 111) u123 123),Z3341⟩,⟨Z598,Z1428,Z2363,Z3706⟩,⟨(R u71 Z752 71),Z1778,(R Z2673 u50 50),Z3883⟩,⟨(R u82 Z998 82),(R u40 Z2016 40),Z2966,Z4046⟩⟩,⟨⟨(R u71 Z351 71),Z1274,Z2253,Z3491⟩,⟨Z628,Z1479,(R u63 Z2390 63),Z3758⟩,⟨Z805,(R u34 Z1813 34),Z2736,Z3917⟩,⟨Z1043,Z2070,(R (R Z3092 u59 59) u64 64),(R (R Z4073 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4078 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1053,(R Z2086 u33 33),(R u128 Z3110 128)⟩,⟨(R u1 Z417 1),(R u18 Z1293 18),Z2258,Z3505⟩,⟨Z634,(R (R Z1496 u95 95) u125 125),(R u63 Z2399 63),Z3764⟩,⟨Z814,(R u98 Z1840 98),(R (R Z2750 u119 119) u125 125),(R (R Z3925 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,Z4124,Z184,Z184⟩,(R u82 Z1107 82),(R u34 Z2134 34),(R u128 Z3218 128)⟩,⟨Z522,Z1343,Z2311,Z3575⟩,⟨(R Z667 u73 73),Z1546,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3816⟩,⟨Z934,Z1888,(R Z2801 u114 114),Z3956⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4158,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1185,(R Z2193 u59 59),Z3321⟩,⟨Z557,(R (R Z1393 u95 95) u123 123),Z2342,Z3651⟩,⟨Z720,Z1746,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨(R Z966 u81 81),(R u98 Z1937 98),(R (R Z2935 u59 59) u61 61),Z3980⟩⟩,⟨⟨(R u71 Z340 71),Z1236,Z2229,Z3463⟩,⟨Z613,(R Z1446 u96 96),Z2371,Z3722⟩,⟨Z781,Z1791,Z2682,Z3896⟩,⟨(R u82 Z1009 82),(R u40 Z2025 40),Z2978,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4108,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1064,Z2093,(R u128 Z3116 128)⟩,⟨(R u1 Z424 1),(R u18 Z1306 18),Z2270,Z3536⟩,⟨Z646,Z1500,(R u40 Z2450 40),Z3774⟩,⟨(R Z827 u96 96),Z1854,Z2761,Z3931⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4132,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1115 82),(R u98 Z2152 98),(R u63 Z3246 63)⟩,⟨Z529,(R Z1363 u59 59),(R (R Z2325 u111 111) u125 125),Z3589⟩,⟨Z674,(R u63 Z1568 63),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3830⟩,⟨(R Z941 u17 17),Z1898,(R (R Z2881 u55 55) u64 64),Z3960⟩⟩,⟨⟨⟨Z288,Z4164,Z288,Z288⟩,Z1192,Z2200,Z3327⟩,⟨(R Z564 u73 73),Z1404,Z2354,Z3682⟩,⟨Z724,Z1764,Z2653,Z3868⟩,⟨(R u18 Z971 18),Z1958,Z2948,(R (R Z4035 u32 32) u96 96)⟩⟩,⟨⟨(R u71 Z344 71),Z1248,Z2235,Z3469⟩,⟨Z618,Z1455,Z2377,Z3737⟩,⟨Z788,(R Z1796 u97 97),(R Z2699 u114 114),(R (R Z3903 u32 32) u96 96)⟩,⟨Z1023,(R u40 Z2029 40),Z2998,Z4062⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4112,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1072 u81 81),(R (R Z2114 u73 73) u97 97),Z3195⟩,⟨(R (R Z509 u66 66) u73 73),(R u82 Z1323 82),Z2283,Z3542⟩,⟨Z653,Z1519,Z2474,Z3792⟩,⟨(R u82 Z906 82),Z1867,(R Z2776 u50 50),Z3938⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4138,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1151 u55 55),(R u98 Z2160 98),(R u128 (R u127 Z3293 127) 128)⟩,⟨Z536,Z1369,Z2330,Z3620⟩,⟨Z703,(R u63 Z1573 63),(R (R Z2616 u55 55) u59 59),Z3839⟩,⟨Z951,(R Z1904 u97 97),(R u128 Z2903 128),Z3970⟩⟩,⟨⟨(R u71 Z329 71),Z1214,(R (R Z2219 u111 111) u123 123),Z3335⟩,⟨Z584,(R Z1420 u32 32),Z2359,Z3688⟩,⟨(R Z748 u7 7),(R Z1769 u33 33),Z2664,Z3880⟩,⟨(R u18 Z983 18),(R (R (R Z2005 u104 104) u111 111) u119 119),(R (R Z2961 u123 123) u125 125),Z4041⟩⟩,⟨⟨(R u71 Z348 71),Z1262,Z2243,Z3473⟩,⟨Z622,(R Z1471 u61 61),Z2381,Z3745⟩,⟨(R Z798 u32 32),(R u34 Z1802 34),(R (R Z2722 u55 55) u61 61),Z3913⟩,⟨Z1037,Z2064,Z3085,(R (R Z4068 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z129 65),Z4118,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1083 18),(R u34 Z2122 34),(R (R Z3200 u61 61) u64 64)⟩,⟨Z517,(R u82 Z1331 82),(R Z2299 u61 61),Z3559⟩,⟨Z660,Z1534,Z2488,Z3801⟩,⟨Z917,Z1880,Z2787,Z3949⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4154,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u71 Z1161 71),Z2174,(R u128 (R Z3316 u96 96) 128)⟩,⟨Z547,(R (R Z1389 u95 95) u123 123),Z2335,Z3639⟩,⟨Z713,(R u98 Z1735 98),Z2636,Z3848⟩,⟨Z961,(R u40 (R u34 Z1916 34) 40),Z2922,Z3976⟩⟩,⟨⟨(R u71 Z333 71),Z1227,Z2223,Z3430⟩,⟨Z600,Z1429,Z2364,Z3716⟩,⟨(R (R Z773 u95 95) u111 111),Z1780,Z2678,Z3884⟩,⟨(R u82 Z999 82),(R u40 Z2017 40),Z2968,Z4048⟩⟩,⟨⟨(R u71 Z352 71),(R (R Z1282 u73 73) u81 81),Z2254,Z3493⟩,⟨Z630,Z1481,(R u63 Z2392 63),Z3759⟩,⟨Z807,(R u98 Z1827 98),Z2745,Z3918⟩,⟨(R Z1044 u17 17),Z2076,(R (R Z3093 u59 59) u64 64),(R (R Z4074 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),Z4103,(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81) u97 97)⟩,Z1057,(R Z2088 u33 33),Z3113⟩,⟨(R u1 Z420 1),(R u18 Z1297 18),Z2259,Z3506⟩,⟨Z637,(R (R Z1497 u95 95) u125 125),(R u63 Z2401 63),Z3765⟩,⟨Z816,(R u98 Z1841 98),(R (R Z2752 u119 119) u125 125),Z3928⟩⟩,⟨⟨⟨Z185,Z4127,Z185,Z185⟩,(R u82 Z1108 82),(R u98 Z2145 98),(R u128 Z3219 128)⟩,⟨Z524,Z1344,Z2320,Z3577⟩,⟨(R Z669 u73 73),(R Z1548 u96 96),Z2525,Z3823⟩,⟨Z935,Z1892,(R Z2804 u114 114),Z3957⟩⟩,⟨⟨⟨Z275,Z4160,Z275,Z275⟩,Z1186,(R Z2195 u59 59),Z3323⟩,⟨Z558,Z1394,Z2343,Z3665⟩,⟨Z721,Z1751,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨(R Z967 u81 81),(R u98 Z1948 98),(R (R Z2938 u59 59) u61 61),Z4017⟩⟩,⟨⟨(R u71 Z341 71),Z1239,Z2230,Z3464⟩,⟨Z614,Z1447,Z2374,Z3724⟩,⟨Z782,Z1792,Z2692,Z3897⟩,⟨(R u82 Z1011 82),(R u40 Z2026 40),(R Z2989 u50 50),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4109,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1065,Z2096,Z3117⟩,⟨(R u1 Z426 1),(R u82 Z1316 82),Z2275,Z3538⟩,⟨Z647,Z1507,(R u40 Z2453 40),Z3784⟩,⟨(R Z828 u96 96),Z1855,Z2762,Z3934⟩⟩,⟨⟨⟨Z194,Z4135,Z194,Z194⟩,(R u82 Z1120 82),(R u98 Z2154 98),(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨Z530,(R Z1364 u59 59),(R (R Z2326 u111 111) u125 125),Z3591⟩,⟨Z675,(R u63 Z1569 63),Z2594,Z3833⟩,⟨Z948,(R Z1900 u97 97),(R u128 Z2896 128),Z3964⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4166,(R Z294 u66 66),(R Z294 u66 66)⟩,(R Z1208 u32 32),Z2205,Z3328⟩,⟨Z565,Z1410,Z2356,Z3683⟩,⟨Z725,Z1765,Z2654,Z3873⟩,⟨(R u18 Z972 18),(R u40 Z1959 40),Z2958,Z4038⟩⟩,⟨⟨(R u71 Z345 71),(R Z1256 u17 17),Z2239,Z3470⟩,⟨Z619,Z1464,Z2378,Z3738⟩,⟨Z790,Z1799,Z2700,Z3906⟩,⟨Z1025,(R u40 Z2030 40),(R Z3016 u114 114),Z4063⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4113,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1076,(R (R Z2115 u73 73) u97 97),Z3196⟩,⟨(R (R Z510 u66 66) u73 73),(R u82 Z1325 82),Z2285,Z3543⟩,⟨Z654,Z1520,(R u128 Z2477 128),Z3793⟩,⟨(R u82 Z907 82),Z1868,Z2781,Z3939⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4139,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R (R Z1153 u7 7) u55 55),(R u98 Z2161 98),(R u128 (R u127 Z3295 127) 128)⟩,⟨Z544,Z1370,Z2331,Z3632⟩,⟨Z704,(R u34 Z1719 34),(R (R Z2619 u55 55) u59 59),Z3840⟩,⟨Z952,Z1905,(R (R Z2908 u104 104) u119 119),Z3971⟩⟩,⟨⟨(R u71 Z330 71),Z1215,(R Z2220 u123 123),Z3337⟩,⟨Z593,Z1423,Z2361,Z3691⟩,⟨(R Z749 u7 7),(R Z1770 u33 33),Z2665,Z3881⟩,⟨(R u18 Z985 18),(R u40 Z2013 40),(R (R Z2964 u123 123) u125 125),Z4044⟩⟩,⟨⟨(R u71 Z349 71),Z1265,Z2250,Z3488⟩,⟨Z625,(R Z1473 u61 61),(R u63 Z2385 63),Z3749⟩,⟨(R Z803 u32 32),(R u40 (R u34 Z1810 34) 40),(R (R Z2724 u55 55) u61 61),Z3914⟩,⟨Z1038,Z2065,Z3087,(R (R Z4069 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z4120,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1087 18),(R u34 Z2125 34),(R (R Z3201 u61 61) u64 64)⟩,⟨Z518,(R u82 Z1332 82),(R Z2300 u61 61),Z3560⟩,⟨Z664,Z1535,Z2499,Z3803⟩,⟨Z922,Z1881,Z2788,Z3951⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4155,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u71 Z1167 71),Z2179,Z3317⟩,⟨Z548,(R (R Z1390 u95 95) u123 123),Z2337,Z3641⟩,⟨Z716,(R u98 Z1736 98),(R (R Z2641 u119 119) u123 123),Z3849⟩,⟨Z962,(R u40 (R u34 Z1917 34) 40),Z2932,Z3977⟩⟩,⟨⟨(R u71 Z334 71),(R Z1230 u96 96),Z2224,Z3449⟩,⟨Z606,Z1430,Z2365,Z3718⟩,⟨Z777,Z1781,Z2679,Z3885⟩,⟨(R u82 Z1000 82),(R u40 Z2019 40),Z2971,Z4049⟩⟩,⟨⟨Z353,(R (R Z1285 u73 73) u81 81),Z2255,Z3495⟩,⟨Z631,Z1490,(R u63 Z2394 63),Z3760⟩,⟨Z808,(R u98 Z1828 98),(R (R Z2747 u119 119) u125 125),Z3919⟩,⟨(R Z1048 u17 17),Z2077,(R (R Z3094 u59 59) u64 64),(R (R Z4075 u32 32) u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
