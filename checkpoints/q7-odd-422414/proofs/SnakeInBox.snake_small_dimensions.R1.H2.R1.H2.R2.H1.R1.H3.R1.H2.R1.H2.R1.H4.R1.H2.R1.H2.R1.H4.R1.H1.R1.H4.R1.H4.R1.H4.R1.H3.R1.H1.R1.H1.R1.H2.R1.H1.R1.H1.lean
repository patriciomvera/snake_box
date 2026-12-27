import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2332754 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 58829174300683) (lf 134706483585203) (lf 141838208024582)) (node (lf 5838675991) (lf 1728595) (lf 3424567) (lf 5838675991)) (node (lf 15637881001) (lf 136904298930377) (lf 3424633) (lf 15637881001)) (node (lf 1515577) (lf 127558852821190) (lf 1515577) (lf 1515577))) (node (node (lf 13356032135) (lf 7315497035) (lf 13872528070710125199416) (lf 13356032135)) (node (lf 237595) (lf 1089990970819895442) (lf 3408207) (lf 237595)) (node (lf 15906250925) (lf 53332555817045) (lf 123154966773776) (lf 15906250925)) (node (lf 1414163271698956314) (lf 136905372803273) (lf 1414163271698956314) (lf 1414163271698956314))) (node (node (lf 918828891648401546) (lf 12322848423588720623686) (lf 3162371) (lf 918828891648401546)) (node (lf 157236471218190) (lf 12617996333166656897094) (lf 3539291) (lf 157236471218190)) (node (lf 7583703081) (lf 6510338127) (lf 1277980) (lf 7583703081)) (node (lf 178126521466952) (lf 1941613) (lf 178126521466952) (lf 178126521466952))) (node (node (lf 14027202705) (lf 62128917192721) (lf 3473695) (lf 14027202705)) (node (lf 1324114368224616454) (lf 66526426882073) (lf 3391851) (lf 1324114368224616454)) (node (lf 4094107701) (lf 1859683) (lf 131956428636256) (lf 4094107701)) (node (lf 1035941177416278150) (lf 13577380161132188794928) (lf 1035941177416278150) (lf 1035941177416278150)))) (node (node (node (lf 9799024774) (lf 129207314784459) (lf 134156727763122) (lf 9799024774)) (node (lf 712727) (lf 12470512451469814947858) (lf 3391803) (lf 712727)) (node (lf 1342130966025822218) (lf 1794139) (lf 3416479) (lf 1342130966025822218)) (node (lf 991289) (lf 1908841) (lf 991289) (lf 991289))) (node (node (lf 900812294652502150) (lf 14027432139) (lf 136905574121688) (lf 900812294652502150)) (node (lf 6107127827) (lf 7852433491) (lf 3539279) (lf 6107127827)) (node (lf 1450155) (lf 123709890978005) (lf 119856968712216) (lf 1450155)) (node (lf 172626681348122) (lf 1925227) (lf 172626681348122) (lf 172626681348122))) (node (node (lf 1140973575) (lf 114912858300615) (lf 3293443) (lf 1140973575)) (node (lf 15100780689) (lf 119311441748167) (lf 3375457) (lf 15100780689)) (node (lf 16174686377) (lf 778331) (lf 136353267253326) (lf 16174686377)) (node (lf 14228750536) (lf 1639371844329504812) (lf 14228750536) (lf 14228750536))) (node (node (lf 10403111059) (lf 123709085573321) (lf 3195173) (lf 10403111059)) (node (lf 3288670247) (lf 123709622509781) (lf 3342701) (lf 3288670247)) (node (lf 12148170901) (lf 15705358563) (lf 136354877866086) (lf 12148170901)) (node (lf 7047028807) (lf 132506789224625) (lf 7047028807) (lf 7047028807)))) (node (node (node (lf 4764852231) (lf 129206509461643) (lf 1675405039931916340) (lf 4764852231)) (node (lf 117657945956498) (lf 133605361361107) (lf 3375425) (lf 117657945956498)) (node (lf 4094009387) (lf 12765570287405265141786) (lf 3441023) (lf 4094009387)) (node (lf 8120639529) (lf 13282160193960348811304) (lf 8120639529) (lf 8120639529))) (node (node (lf 5033287691) (lf 14832771277) (lf 136904768684216) (lf 5033287691)) (node (lf 120407060603027) (lf 14832804051) (lf 3408215) (lf 120407060603027)) (node (lf 1400999) (lf 121510733389981) (lf 131951596797976) (lf 1400999)) (node (lf 499741) (lf 130307900334283) (lf 499741) (lf 499741))) (node (node (lf 9961593089371192508422) (lf 114363102445710) (lf 3482023) (lf 9961593089371192508422)) (node (lf 160532187676712) (lf 118761685926038) (lf 3309923) (lf 160532187676712)) (node (lf 1080961228892078224) (lf 1843297) (lf 1753174) (lf 1080961228892078224)) (node (lf 118211393167559) (lf 132507057627309) (lf 118211393167559) (lf 118211393167559))) (node (node (lf 14161240211) (lf 123709085573265) (lf 3326245) (lf 14161240211)) (node (lf 7046897705) (lf 136904298930391) (lf 3482023) (lf 7046897705)) (node (lf 16443154581) (lf 57731273482311) (lf 136355548954736) (lf 16443154581)) (node (lf 15638012103) (lf 132506722107568) (lf 15638012103) (lf 15638012103)))) (node (node (node (lf 11208351879) (lf 1053962173263995018) (lf 134706416484532) (lf 11208351879)) (node (lf 12416393365) (lf 133605092909203) (lf 3227973) (lf 12416393365)) (node (lf 7315365933) (lf 120960977617050) (lf 83572547584016) (lf 7315365933)) (node (lf 101716906541208) (lf 132506789404873) (lf 101716906541208) (lf 101716906541208))) (node (node (lf 13624270987) (lf 8707854109071898132620) (lf 1056889) (lf 13624270987)) (node (lf 1286173) (lf 16443449557) (lf 3539287) (lf 1286173)) (node (lf 1450033) (lf 995415378645057692) (lf 119857237147676) (lf 1450033)) (node (lf 4094107697) (lf 129758144512170) (lf 4094107697) (lf 4094107697))) (node (node (lf 1187857) (lf 53331750412361) (lf 3244303) (lf 1187857)) (node (lf 12081004712) (lf 1777753) (lf 3506535) (lf 12081004712)) (node (lf 942131) (lf 12987084341976450662480) (lf 136354072559706) (lf 942131)) (node (lf 118211393151111) (lf 1974385) (lf 118211393151111) (lf 118211393151111))) (node (node (lf 1237015) (lf 132506252353737) (lf 3309867) (lf 1237015)) (node (lf 12416589993) (lf 136903762043033) (lf 3277173) (lf 12416589993)) (node (lf 170428060811302) (lf 1612345298024710182) (lf 170428060811302) (lf 170428060811302)) (node (lf 15638143177) (lf 1666395641519816754) (lf 15638143177) (lf 15638143177))))) (node (node (node (node (lf 1138823) (lf 12175328519691929477130) (lf 133605898215603) (lf 1138823)) (node (lf 5838675991) (lf 63228026216531) (lf 3506487) (lf 5838675991)) (node (lf 1400875) (lf 123709622395033) (lf 3449251) (lf 1400875)) (node (lf 466997) (lf 127558852821158) (lf 466997) (lf 466997))) (node (node (lf 110511187435657) (lf 6241787981) (lf 13872528070710125068344) (lf 110511187435657)) (node (lf 6107144219) (lf 1089990970954113170) (lf 3440975) (lf 6107144219)) (node (lf 15906349229) (lf 53332555817037) (lf 136349106503696) (lf 15906349229)) (node (lf 172627352502314) (lf 136905372803241) (lf 172627352502314) (lf 172627352502314))) (node (node (lf 918828892453707914) (lf 12322848423588720623630) (lf 3187075) (lf 918828892453707914)) (node (lf 157236471185422) (lf 12617996333166656897046) (lf 3244381) (lf 157236471185422)) (node (lf 7583703057) (lf 794719) (lf 117661569302606) (lf 7583703057)) (node (lf 1679561) (lf 62129722712141) (lf 1679561) (lf 1679561))) (node (node (lf 7674638247921714299016) (lf 123709085573325) (lf 3490079) (lf 7674638247921714299016)) (node (lf 15503532199) (lf 66526963769429) (lf 3457387) (lf 15503532199)) (node (lf 7852236853) (lf 63229100089443) (lf 133055940280416) (lf 7852236853)) (node (lf 1035945575462789254) (lf 13577380161131920359472) (lf 1035945575462789254) (lf 1035945575462789254)))) (node (node (node (lf 1105927) (lf 120410282221707) (lf 133605831098546) (lf 1105927)) (node (lf 118207768879251) (lf 12470512453668838203410) (lf 3506491) (lf 118207768879251)) (node (lf 15772000427) (lf 12765570287955625001034) (lf 3359103) (lf 15772000427)) (node (lf 8120639513) (lf 66528037642343) (lf 8120639513) (lf 8120639513))) (node (node (lf 1138699) (lf 14832738507) (lf 136905574121656) (lf 1138699)) (node (lf 221195) (lf 6241853525) (lf 3277139) (lf 221195)) (node (lf 11879669903) (lf 123709890977997) (lf 123155503644696) (lf 11879669903)) (node (lf 1548349) (lf 1630362445917470794) (lf 1548349) (lf 1548349))) (node (node (lf 5301739535) (lf 114363102478534) (lf 3326211) (lf 5301739535)) (node (lf 15100747921) (lf 119311441748119) (lf 3490145) (lf 15100747921)) (node (lf 16174686353) (lf 6376054863) (lf 1687630) (lf 16174686353)) (node (lf 1630279) (lf 132507057873101) (lf 1630279) (lf 1630279))) (node (node (lf 12013723795) (lf 132505178595529) (lf 3227941) (lf 12013723795)) (node (lf 3825541159) (lf 136903762043093) (lf 3285391) (lf 3825541159)) (node (lf 16443154611) (lf 16242229475) (lf 1884262) (lf 16443154611)) (node (lf 7047159881) (lf 132506990739664) (lf 7047159881) (lf 7047159881)))) (node (node (node (lf 2617434119) (lf 129207314768011) (lf 136905641320661) (lf 2617434119)) (node (lf 117657945956486) (lf 133604958691475) (lf 3522881) (lf 117657945956486)) (node (lf 7315234859) (lf 121510733439179) (lf 3473791) (lf 7315234859)) (node (lf 8120639513) (lf 13282196222757367775272) (lf 8120639513) (lf 8120639513))) (node (node (lf 2885902347) (lf 15906513101) (lf 25636634718) (lf 2885902347)) (node (lf 120407060603019) (lf 16443416787) (lf 3424599) (lf 120407060603019)) (node (lf 11476983951) (lf 123709890928797) (lf 136349643374616) (lf 11476983951)) (node (lf 12685050028) (lf 130307900137643) (lf 12685050028) (lf 12685050028))) (node (node (lf 13892722831) (lf 113813011087502) (lf 3514795) (lf 13892722831)) (node (lf 1417385) (lf 972895731106496662) (lf 3408231) (lf 1417385)) (node (lf 1466419) (lf 53332555800657) (lf 123159932829786) (lf 1466419)) (node (lf 127007486189767) (lf 131957302051020) (lf 127007486189767) (lf 127007486189767))) (node (node (lf 14161436819) (lf 132505178595473) (lf 3162407) (lf 14161436819)) (node (lf 11879653543) (lf 123709622509721) (lf 3391859) (lf 11879653543)) (node (lf 3825623079) (lf 1612345848116297798) (lf 1966192) (lf 3825623079)) (node (lf 13490512009) (lf 1990771) (lf 13490512009) (lf 13490512009)))) (node (node (node (lf 13355835527) (lf 1679437) (lf 136355885252788) (lf 13355835527)) (node (lf 14564139161) (lf 133605361344659) (lf 3342661) (lf 14564139161)) (node (lf 11879686315) (lf 120960977551514) (lf 85771570872336) (lf 11879686315)) (node (lf 4094058539) (lf 132506789404841) (lf 4094058539) (lf 4094058539))) (node (node (lf 11476885643) (lf 1695823) (lf 8657969249) (lf 11476885643)) (node (lf 8117414155484147122316) (lf 16443482325) (lf 3359067) (lf 8117414155484147122316)) (node (lf 3288702993) (lf 1008927826794610844) (lf 123155772080156) (lf 3288702993)) (node (lf 175930450870328) (lf 1062978719843958954) (lf 175930450870328) (lf 175930450870328))) (node (node (lf 11879456911) (lf 62128917192783) (lf 3359007) (lf 11879456911)) (node (lf 1368103) (lf 53332287348821) (lf 3539303) (lf 1368103)) (node (lf 7717937171) (lf 15101305049) (lf 1785946) (lf 7717937171)) (node (lf 127007486173319) (lf 62129454063665) (lf 127007486173319) (lf 127007486173319))) (node (node (lf 1677910035) (lf 132505178546321) (lf 3211569) (lf 1677910035)) (node (lf 11879653513) (lf 136904298930389) (lf 3342709) (lf 11879653513)) (node (lf 170428060811286) (lf 128108608643271) (lf 170428060811286) (lf 170428060811286)) (node (lf 8560262142083443769480) (lf 1666395641519685682) (lf 8560262142083443769480) (lf 8560262142083443769480))))) (node (node (node (node (lf 1204359) (lf 120410416455883) (lf 134156727894226) (lf 1204359)) (node (lf 188435) (lf 63227757748243) (lf 3522871) (lf 188435)) (node (lf 7181017131) (lf 136904298930329) (lf 3187075) (lf 7181017131)) (node (lf 466985) (lf 127558852591782) (lf 466985) (lf 466985))) (node (node (lf 756688309946753158) (lf 7315529805) (lf 13872528070709319761976) (lf 756688309946753158)) (node (lf 6107144219) (lf 5973385299) (lf 3457359) (lf 6107144219)) (node (lf 8707709976289488486540) (lf 53332555816989) (lf 1179664) (lf 8707709976289488486540)) (node (lf 172627352502298) (lf 1080992019110232232) (lf 172627352502298) (lf 172627352502298))) (node (node (lf 1171471) (lf 12322848423588720590862) (lf 3227907) (lf 1171471)) (node (lf 10537345169) (lf 12617996333166656798742) (lf 3342685) (lf 10537345169)) (node (lf 11216124826914660876304) (lf 6376087639) (lf 119860592590926) (lf 11216124826914660876304)) (node (lf 1745097) (lf 62129722466349) (lf 1745097) (lf 1745097))) (node (node (lf 5570224147) (lf 132505178595533) (lf 3522847) (lf 5570224147)) (node (lf 15503515783) (lf 66526963769417) (lf 3178861) (lf 15503515783)) (node (lf 12416622771) (lf 194620672491619) (lf 136354475212896) (lf 12416622771)) (node (lf 5436416071) (lf 132507057856721) (lf 5436416071) (lf 5436416071)))) (node (node (node (lf 1543626759) (lf 129207314800843) (lf 2007157) (lf 1543626759)) (node (lf 118207768879239) (lf 120410953392339) (lf 3522875) (lf 118207768879239)) (node (lf 15771984011) (lf 12765570287955625000986) (lf 3383707) (lf 15771984011)) (node (lf 3825639449) (lf 62129454243881) (lf 3825639449) (lf 3825639449))) (node (node (lf 1812062219) (lf 15906480331) (lf 136905573990584) (lf 1812062219)) (node (lf 6107127819) (lf 7852466261) (lf 3342675) (lf 6107127819)) (node (lf 1450151) (lf 123709890977949) (lf 126454038577176) (lf 1450151)) (node (lf 499765) (lf 1630362445917470762) (lf 499765) (lf 499765))) (node (node (lf 5301723147) (lf 936862535504150670) (lf 3350935) (lf 5301723147)) (node (lf 10470228112) (lf 118211661586583) (lf 3514795) (lf 10470228112)) (node (lf 132503030833297) (lf 778327) (lf 119861129461846) (lf 132503030833297)) (node (lf 56630687948871) (lf 132507057873069) (lf 56630687948871) (lf 56630687948871))) (node (node (lf 14161207443) (lf 114912858284177) (lf 3260709) (lf 14161207443)) (node (lf 3825606697) (lf 119311441764505) (lf 3375473) (lf 3825606697)) (node (lf 12416622741) (lf 16242262243) (lf 136355146301546) (lf 12416622741)) (node (lf 14027399367) (lf 132506990739632) (lf 14027399367) (lf 14027399367)))) (node (node (node (lf 13355786375) (lf 981897982156300426) (lf 136905641320629) (lf 13355786375)) (node (lf 117657878806662) (lf 133605361377491) (lf 3547567) (lf 117657878806662)) (node (lf 4094042157) (lf 120410684874907) (lf 3506559) (lf 4094042157)) (node (lf 136901614280857) (lf 13282196226605859799080) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 10403029131) (lf 15906611405) (lf 8658034801) (lf 10403029131)) (node (lf 85772310036618) (lf 14295916693) (lf 3473751) (lf 85772310036618)) (node (lf 1368207) (lf 123709890863261) (lf 1245208) (lf 1368207)) (node (lf 12685050012) (lf 129207851638955) (lf 12685050012) (lf 12685050012))) (node (node (lf 13892706443) (lf 1712209) (lf 3547567) (lf 13892706443)) (node (lf 1482921) (lf 118761685827734) (lf 3424615) (lf 1482921)) (node (lf 434227) (lf 12987084341976450695256) (lf 126458467762266) (lf 434227)) (node (lf 127008023060679) (lf 130307833036972) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 86321931657363) (lf 132506252353741) (lf 3309863) (lf 86321931657363)) (node (lf 12416524455) (lf 136903762043081) (lf 3424627) (lf 12416524455)) (node (lf 3825623063) (lf 1612345848116297766) (lf 1982578) (lf 3825623063)) (node (lf 14564335817) (lf 64329148424243) (lf 14564335817) (lf 14564335817)))) (node (node (node (lf 11208417415) (lf 5436448843) (lf 2039929) (lf 11208417415)) (node (lf 7969822186296669536392) (lf 981902380739747986) (lf 3162443) (lf 7969822186296669536392)) (node (lf 15906218155) (lf 120410617757850) (lf 117657408552976) (lf 15906218155)) (node (lf 4094058523) (lf 136904835915977) (lf 4094058523) (lf 4094058523))) (node (node (lf 13624369291) (lf 44535523139599) (lf 1056881) (lf 13624369291)) (node (lf 1812127759) (lf 16443416725) (lf 3391835) (lf 1812127759)) (node (lf 7583703085) (lf 6510338139) (lf 126454307012636) (lf 7583703085)) (node (lf 175930450870320) (lf 129758144315562) (lf 175930450870320) (lf 175930450870320))) (node (node (lf 11879456909) (lf 53331750412305) (lf 3408159) (lf 11879456909)) (node (lf 6912548903) (lf 53332287348809) (lf 3211625) (lf 6912548903)) (node (lf 12081062034) (lf 15101305041) (lf 126458870415456) (lf 12081062034)) (node (lf 127008023044231) (lf 13577380161132188991568) (lf 127008023044231) (lf 127008023044231))) (node (node (lf 1677910023) (lf 132506252353681) (lf 3359031) (lf 1677910023)) (node (lf 15637815465) (lf 123709622493337) (lf 3252619) (lf 15637815465)) (node (lf 170428060712982) (lf 128108608413863) (lf 170428060712982) (lf 170428060712982)) (node (lf 1663051) (lf 1666395090623021106) (lf 1663051) (lf 1663051))))) (node (node (node (node (lf 1204363) (lf 129206509478091) (lf 134156727894194) (lf 1204363)) (node (lf 188423) (lf 12470404365078758055954) (lf 3359035) (lf 188423)) (node (lf 7181000715) (lf 136903761928345) (lf 3219847) (lf 7181000715)) (node (lf 466969) (lf 127008761233574) (lf 466969) (lf 466969))) (node (node (lf 900812294115631238) (lf 7315628109) (lf 136905641238745) (lf 900812294115631238)) (node (lf 221203) (lf 6241820755) (lf 3490127) (lf 221203)) (node (lf 11879669927) (lf 12839352759550854397980) (lf 117657945423896) (lf 11879669927)) (node (lf 172627352436762) (lf 1117024664621220008) (lf 172627352436762) (lf 172627352436762))) (node (node (lf 1140973579) (lf 12322848423038629232654) (lf 3260675) (lf 1140973579)) (node (lf 15100780697) (lf 12617996332616565440534) (lf 3318163) (lf 15100780697)) (node (lf 16174686381) (lf 6376087631) (lf 123159127523406) (lf 16174686381)) (node (lf 1745101) (lf 1639370194860736556) (lf 1745101) (lf 1745101))) (node (node (lf 5570256915) (lf 114912858316945) (lf 3178789) (lf 5570256915)) (node (lf 126455112851590) (lf 66526963769369) (lf 3244397) (lf 126455112851590)) (node (lf 12685058227) (lf 133606435250403) (lf 1835104) (lf 12685058227)) (node (lf 5973286983) (lf 132507057660081) (lf 5973286983) (lf 5973286983)))) (node (node (node (lf 2617368583) (lf 120410416439435) (lf 66528306159669) (lf 2617368583)) (node (lf 83573018345606) (lf 133605092925651) (lf 3350935) (lf 83573018345606)) (node (lf 3288703019) (lf 12765570287955624935450) (lf 3408255) (lf 3288703019)) (node (lf 8120639541) (lf 66527500754985) (lf 8120639541) (lf 8120639541))) (node (node (lf 2885804043) (lf 13758980237) (lf 1121530463204868280) (lf 2885804043)) (node (lf 745499) (lf 14564368595) (lf 3359063) (lf 745499)) (node (lf 1450127) (lf 121510733455517) (lf 128653061865496) (lf 1450127)) (node (lf 499757) (lf 1630361895557480490) (lf 499757) (lf 499757))) (node (node (lf 5301723143) (lf 114363102478478) (lf 3449251) (lf 5301723143)) (node (lf 15033630864) (lf 118761685926086) (lf 3162467) (lf 15033630864)) (node (lf 132503030800529) (lf 778319) (lf 123159664394326) (lf 132503030800529)) (node (lf 47834057990151) (lf 130307900154029) (lf 47834057990151) (lf 47834057990151))) (node (node (lf 12013756563) (lf 132506252353743) (lf 3309861) (lf 12013756563)) (node (lf 7046832169) (lf 123709622509769) (lf 3457393) (lf 7046832169)) (node (lf 16443187381) (lf 1892455) (lf 1917034) (lf 16443187381)) (node (lf 14564270279) (lf 132506990543024) (lf 14564270279) (lf 14564270279)))) (node (node (node (lf 10134610055) (lf 1053955576194228362) (lf 136905641074869) (lf 10134610055)) (node (lf 12416393367) (lf 120410953375891) (lf 3178821) (lf 12416393367)) (node (lf 7315267629) (lf 120960977617098) (lf 3539327) (lf 7315267629)) (node (lf 136901614182553) (lf 136905372803303) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 11476787339) (lf 15906480269) (lf 8658034785) (lf 11476787339)) (node (lf 119857170497674) (lf 14832836821) (lf 3490135) (lf 119857170497674)) (node (lf 96768433111182) (lf 1008927827197329612) (lf 113260167282716) (lf 96768433111182)) (node (lf 12684984476) (lf 129758144512202) (lf 12684984476) (lf 12684984476))) (node (node (lf 13892706439) (lf 53331750412365) (lf 3383707) (lf 13892706439)) (node (lf 1482925) (lf 118211594469526) (lf 3457383) (lf 1482925)) (node (lf 417811) (lf 12987084341976450695248) (lf 131956025983066) (lf 417811)) (node (lf 127008023109831) (lf 131957301805228) (lf 127008023109831) (lf 127008023109831))) (node (node (lf 117108525703317) (lf 132505178579089) (lf 3244331) (lf 117108525703317)) (node (lf 15637749927) (lf 119311441666201) (lf 3178869) (lf 15637749927)) (node (lf 3825524759) (lf 1612345848116068390) (lf 2031736) (lf 3825524759)) (node (lf 15638077641) (lf 1666395641519816786) (lf 15638077641) (lf 15638077641)))) (node (node (node (lf 13355901063) (lf 6241755211) (lf 66527500640313) (lf 13355901063)) (node (lf 1269787) (lf 1089988771796639890) (lf 3359055) (lf 1269787)) (node (lf 12685025453) (lf 1810525) (lf 119856431841296) (lf 12685025453)) (node (lf 3422904347) (lf 136904835915945) (lf 3422904347) (lf 3422904347))) (node (node (lf 13624500363) (lf 44535523106831) (lf 1056865) (lf 13624500363)) (node (lf 157236471218198) (lf 9003002018649834406036) (lf 3490139) (lf 157236471218198)) (node (lf 3288670225) (lf 6510338135) (lf 136349911810076) (lf 3288670225)) (node (lf 175930450837552) (lf 129207784521898) (lf 175930450837552) (lf 175930450837552))) (node (node (lf 14026940557) (lf 62127843434513) (lf 3440927) (lf 14026940557)) (node (lf 6912532487) (lf 66526963769431) (lf 3342697) (lf 6912532487)) (node (lf 1482805) (lf 123709823844560) (lf 128657893703776) (lf 1482805)) (node (lf 963883583378350214) (lf 13577380161132188991536) (lf 963883583378350214) (lf 963883583378350214))) (node (node (lf 204823) (lf 8265082710607389065360) (lf 3408183) (lf 204823)) (node (lf 12416524425) (lf 136903762026649) (lf 3375481) (lf 12416524425)) (node (lf 170427658059798) (lf 127008828350631) (lf 170427658059798) (lf 170427658059798)) (node (lf 58829979639883) (lf 134706483716307) (lf 58829979639883) (lf 58829979639883))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x7222bcc295059d 0x7b4127457b83ea 0x72c1b9457d84a6 0x116e286845a8aff) (w 0x2bc05f45818922 0x16162ac833d0b07 0x124a2c3c267049d 0x140c280449388aa)) (q (w 0x16261b383808a03 0xd6217bc2f70391 0x116c264458b8686 0x163e28a84328b1b) (w 0x164e231859188a6 0x142c21945958186 0x165e27f845788ae 0x142a2ccc50d09fd))) (q (q (w 0x142e21984c90a1a 0x1434243459b86b2 0x16762cb8422890f 0x11f226bc45109ad) (w 0x83418b45998b32 0x168607b83a68b3f 0x9422d1c295062d 0x8a42bd45a5802e)) (q (w 0x7222d4c2510b4f 0x1192133c26704da 0x2bc060826d88aa 0x139a232c4330a2e) (w 0xf1c23584e789fa 0x139c24c45ab81a2 0x160a1e3c1c1078e 0x14e219fc33f0112)))) (q (q (q (w 0xd62273c1bb0362 0x2bc06045ad84c2 0x16a62d482528b5f 0x5e220fc41f07c5) (w 0x9940e445b18312 0x5722d9c1ed03c2 0x121c24845b582ca 0x169e15785a68b6f)) (q (w 0x1292265c4cd0995 0x133425344a589e2 0x113e2278480894f 0x1206264850d0975) (w 0x1222245c4530915 0x16e622e84bb8a12 0x159a245c48b097d 0x16f606385bb887e))) (q (q (w 0x92a2dfc2690391 0xcac2df45c183ae 0x144628884328b7f 0x72217bc2ed05ed) (w 0xd342a845c384c6 0xd3c1a685428b8b 0x11f6286847c8a87 0x117c259c5030965)) (q (w 0x12ba2e4c2c50b8f 0x113c22f44af8a1a 0x173622b84908b97 0x12bc26445cf837a) (w 0x114e2298462895f 0x1592231c2f90859 0x125c0e045d18312 0x34422684708ba7))))) (q (q (q (q (w 0x11c60368318889b 0x11fa2eac50b06ad 0xd9c1dc45d78976 0x1324286849e8bb3) (w 0x143628484bc893f 0xe5c2b944b18962 0x129423045db8ad6 0x12d22eec24508c3)) (q (w 0x22c04e45df89ae 0x178e2e480c28bc3 0xc5a2f2c5030945 0x6c42a045e7841e) (w 0x17ae1b1855e8bd3 0xeea2d9c5b307e1 0xeee103810b079e 0xfc228ac4cd0a29))) (q (q (w 0x13ba2f6c1f503f2 0x140c27a445188a2 0x13cc284847e89df 0x17be12a825089eb) (w 0x119c2f8c5050881 0x13ca2f9c0d10002 0x110400044f38a12 0x7b40f144418886)) (q (w 0x17d600f82508887 0x110e1298443049d 0x14ce0c381890a65 0x222fbc26b0391) (w 0x5640d445f980d2 0x115622a848c8bf7 0x123601d803d077d 0xefa2fec20d04a5)))) (q (q (q (w 0x68a01bc0370072 0x13c427140398bae 0x13c60ac81a489c7 0xa7a270c50909c1) (w 0xd8c1d745d78566 0x1276282849c8bff 0xd7a2dfc3290b7d 0x83418e460184de)) (q (w 0x74417481c88c07 0xb52302c2d705a2 0x1826177860783a2 0xac41af824905a9) (w 0x182430281c9055e 0x182614a831c8c0b 0x94a281c50309a9 0xcac0e4460b83ae))) (q (q (w 0x183e19583168c1b 0xb42308c2b70391 0x8ac18c461383de 0x185e0fb835e8c2b) (w 0xb520a8c0d702a1 0xbbc0e445a78b4e 0x76416b461985d2 0x72415b83188c37)) (q (w 0x187e18081c88c3b 0x1062310c2b10391 0x188e214843102de 0xb3a312c3290c19) (w 0x5940cc46278492 0x10b408083a48c53 0x9a42e1462b8852 0x18b6137824a8b87)))))) (q (q (q (q (q (w 0x70400085f1092d 0x5540ab85f2892f 0x55e13c81c882ab 0xb422f8c2af062d) (w 0xaec202462f852a 0x18ce14883190c63 0x10b231ac20d0495 0xb5a080c4290202)) (q (w 0x16341aa46138c26 0x185418e4637817e 0xd3404080be8c2b 0xdfe1bf836a8c73) (w 0xd5231dc50908b9 0x1434287450b8a16 0x18fe219830b0c7b 0x85a320c2f105a1))) (q (q (w 0x85e18c8317007a 0x172e0bd85cb0185 0xff2321c23507a9 0xa20cfc3af033e) (w 0x3fc014c01503e6 0x7ce1cb83f081ff 0x160c25ec63b0979 0x10ca31dc0af061e)) (q (w 0xbf40e445138a26 0xbec30f42fd8606 0x55e13a81568607 0xfc41f581210c85) (w 0x16462c884be8c3f 0x974060858d06b1 0x28405f458d8096 0x72414682148c87)))) (q (q (q (w 0x191e0eb82d68c8b 0x362324c593017d 0x171c061464b879a 0x96c1ee464d8586) (w 0x17262e480be8c9f 0x142a328c25906b1 0x2bc3244653863e 0x10cc28a84b68cab)) (q (w 0x143c2194515858a 0x126e24d81c08a1f 0x30a32bc3e50851 0x133425b46598112) (w 0x14560448514896f 0x10cc0d484550a2d 0x1426284850e8353 0x145c242c4950909))) (q (q (w 0xb4224ac43302f6 0x92a32dc2cf003e 0xb3a32ec24f0036 0xd5a32fc65b03c2) (w 0x19740f1466184b6 0xbc431541e38496 0x1996178835e8cc7 0x2fa240c48106ad)) (q (w 0x8cc1af46678112 0xe2c1b94669846a 0xe0c07a84308cd7 0x12640e040f5873e) (w 0xe0c01081de8383 0xe1a336c3810933 0x16841c3466f83b6 0x142424445a18702))))) (q (q (q (q (w 0x10a2284c1a70913 0x72c1694671872e 0x19ce10381e285a7 0x183a33ac1c90b86) (w 0x2bc187460f8412 0x102c0b5841a8cef 0x165c2124679880a 0x45e08b83c68b2f)) (q (w 0x197a1e3c4150811 0xbfc216467b85e2 0x12fe26684be8cfb 0xafa266c08902f5) (w 0x12240d2407780ee 0xedc01f82148913 0x179426a467f8772 0x179618f85d489ab))) (q (q (w 0x294219863d0619 0x1a060eb82ce8c7b 0x302341c39707d5 0x177406046858096) (w 0x10fc2c545dd8096 0x160e1a485828d0f 0x16322d6c43b0b59 0xd3c2ee458d869e)) (q (w 0x112622480008bbb 0x2225c44b0001 0x111c0004445888a 0x111e23380d08003) (w 0x342233c46901a1 0x11b4068446988d6 0x34623780d088d7 0x133a219c5170865)))) (q (q (q (w 0x1414239446d8a0a 0x119e283846688df 0x11a2222c4fd0889 0x13f40e0446989fa) (w 0x627580008383 0x1122235c4eb08d5 0x123c2254449898e 0x11ce1a686668897)) (q (w 0x1452247c3490c75 0x177c1b944c7869a 0x240ee829c899f 0x6c40dd44eb80e6) (w 0x14160ff863e89fb 0x141e14e8073080d 0x69228ac23507dd 0x78a28bc1b10142))) (q (q (w 0x12140bd45df840a 0x18fe05184728c77 0x102a318c2b10c61 0xc42333c4070566) (w 0x4841ea46898962 0x19c2345c3eb07e2 0x17340df468d8826 0x1a4622584ac8d1f)) (q (w 0x199414a8229062d 0x164c31c46938656 0x1a5617d868c8b27 0xf5a2e6c5cd0375) (w 0x1a661df8697823a 0x1e416a469b876e 0x119c26e83908d3b 0xeac27184b48723))))))) (q (q (q (q (q (q (w 0x7fc0e683630582 0x83434d44dd8506 0x1a7e140830a8d37 0xb54167806d0541) (w 0x7541cc83808d43 0x1a960ea83808d47 0xfaa353c3670d45 0x19e2354c1f103da)) (q (w 0x3412346ab86ce 0xeda0e7c1cf058a 0x7541c246ad86ce 0x88c10f82408d5f) (w 0x70426183268d63 0x130e12d859a8383 0x1ace1e58209076d 0x91412080310405))) (q (q (w 0x80e12d83588063 0x45a35ac2970011 0xe2c1ee83e3044e 0x89c10f83aa822f) (w 0x1ae622684de8d6f 0x182235dc1d5059d 0x7c41c146bd8166 0x8ac33f46bf870e)) (q (w 0xb52360c3670d5a 0x12440df46c383ba 0xc6c038829e8d8b 0xcac104860f053f) (w 0x7f434f46c7838e 0x1b260e682c08d3f 0x1b2e0e281d50d41 0x1b360e183990d15)))) (q (q (q (w 0x722367c28107f5 0x1a5a198c331065e 0x1a5e1db83bf046a 0x11a623484770211) (w 0xc6018849d0ba5 0x188a23bc0970859 0x12761cb86710566 0x722368c3cb076d)) (q (w 0xbac0e446d38742 0xe741c046d585ea 0x1a961ce86a48daf 0x1b661c081ef0cd9) (w 0x1b6e18382ff0391 0x19c436ec2bb0c45 0x8c42bd46df872e 0xe84311457b856e))) (q (q (w 0xf2c1f546e1838a 0x1b9607c80d88dc7 0x188a14fc29f062d 0xe02373c1c503ee) (w 0x8ac33246e98712 0xa0c36446eb8452 0x1b8e0ab86e28d93 0x572366c1f50d99)) (q (w 0x596204816500de 0x1bb611a822d062d 0x1012377c2310391 0xd9c35245078a0e) (w 0x1a5c0e3829e8de3 0xf2c0e446f38d36 0x1bde0eb83808deb 0x72237cc2af0b3d))))) (q (q (q (q (w 0x119c23d46fb840e 0x169416a4145828a 0x834379446783b2 0x1696198831a88f7) (w 0x92a379c2b70df1 0x81c36846f983a6 0x4f40a0844c8da3 0xe3c06e83748dfb)) (q (w 0xe3e209840481bb 0xfaa2c3c2070b0d 0x9942fb46ff845a 0x1c0614c82d08bef) (w 0xfc2339c1c30ce5 0x2242c1470381f2 0x1bfe37f868a8e0b 0x94a310c22b0c41))) (q (q (w 0x41c1d741db83b6 0x3ce07983848e0f 0x1c261c081f90b41 0x72236bc1d30dad) (w 0xf6c0df470b8466 0x14042488359084a 0x163c28884570996 0xf6e14182c286b3)) (q (w 0x193604082830c99 0x12c618584b1058d 0xa7a245c48b034d 0x1c3618182f10656) (w 0x1c3e0e4823507d5 0xc32388c2b90831 0xd9c2d040a5814a 0x1c5603680088e27)))) (q (q (q (w 0xbcc16a4717803a 0x1c6e1b383be8e33 0x76416a82af0b51 0x2ac225461b8c36) (w 0xccc0e4471d814e 0x1c861af871f866a 0x6360d6818d0375 0x1c8e15c82af0809)) (q (w 0x154129472586ce 0x1ca6157829c8e4f 0x18321bfc3f306fd 0x1c418b460d856e) (w 0x2042f1472b8636 0xbec37183028bc7 0x1cb611482188dc7 0x1a2614186890d91))) (q (q (w 0x39a364c43f0b1d 0xd9c34c472f81ee 0x7e40e446998d5a 0xd9c39286d90e63) (w 0x1cd60e981c88e67 0x61c2e882f90a55 0x1b7636e84288e6f 0x1ce602a80570011)) (q (w 0x10ba39dc26b0495 0xd0c2b3442f881a 0x1cfe00b80088e7b 0x18723a0c22904fd) (w 0x1ac004461d8c2a 0xc6c15886ee8e87 0x572377c1ed063a 0x102c202874582d6)))))) (q (q (q (q (q (w 0x1cb639682508e8f 0x7822d3c5a704a1 0x1d2616b82d103de 0x102a3a5c2950815) (w 0x5ae14a840502d6 0xa540b5815d0815 0xb44309861c82d7 0x1d360eb83868c3b)) (q (w 0x1bbe12986ef049d 0xfea3a7c1d50391 0x5640bc43fb89e6 0x62c21885688ea3) (w 0x169c323418b8302 0x7222b4c1d70c16 0x7c416a45a78c0e 0x6c1c3460783f2))) (q (q (w 0x75416a40198032 0x1d4e1cb83828037 0xfaa2f6c5ed0de9 0x1cc421546f58742) (w 0x101c20280730b6a 0x8b41df47318e46 0x97c2ee47558772 0x14742c9851884bf)) (q (w 0x150c2a5843d04be 0xc6c031809f0ae6 0x72c0ee84eb0052 0x197400c80e5070e) (w 0x1cc0ae80d50012 0x97c263851c8053 0xa42b985bd0a96 0x19740ee81cb05b2)))) (q (q (q (w 0x64094801500c6 0x13ac18d80b5013e 0x1cc00480e5070e 0x8dc1e583a5021a) (w 0x70c11a8233045a 0x1cc3aa815d01aa 0xfbc1c383a4802b 0x141c16481290262)) (q (w 0x541db82090452 0x5742da80d50856 0x1cc39881c30eaa 0x563918407080a) (w 0x14da00cc43b0405 0xf341dc40298142 0x8de04485ca8407 0x10b212fc43d0ae5))) (q (q (w 0x101403980150b6a 0x10ec3274015880e 0x11e62248478874b 0xfc41eac23307a9) (w 0xd9c1c344eb87da 0x14de1b383828a3b 0xfc22a1c2b10539 0x7fc120459382ae)) (q (w 0x177614c87488b7b 0x193e0e181c50671 0x1cc6168865b011d 0xc6a101c10b0405) (w 0x9fa3a4c2130166 0x18c41af4757838e 0xe2c1ef47598e46 0x1d6e1cb83ec87bf))))) (q (q (q (q (w 0x1c0a01ec03d0169 0x55c1af40b58746 0x1d760ff830e8e07 0xdca13dc27b0391) (w 0x140f044d589aa 0x520f0c2a10d42 0x7bc2c442a186ce 0xe7c1c141f983f2)) (q (w 0x77c002829c8d43 0x1d861ce81c88ebf 0x1d8e1388053049d 0x6d60da80d7036d) (w 0xe9a0dbc2830961 0x7c432f44b183ee 0x1ac3a24765859e 0x1c8c14782d1080a))) (q (q (w 0xae42f647458cce 0xae621884eb0856 0x18322f6c3a309d5 0xd2433b42ef85de) (w 0x9ae13586f48cef 0x1a121edc34507b5 0xd242d74685869e 0x19661a686588b5f)) (q (w 0x1982364c3430d91 0x34c2f646618876 0x73e1a581ce8bdb 0x1a222efc1c30bbd) (w 0xd243264689868e 0x178e1a685e28c9b 0x62386c2fb0e19 0x1404940198682)))) (q (q (q (w 0xd0433040918122 0x14161a385048127 0x13720dbc345036d 0x10d408b43458696) (w 0x111422c8050822f 0xd2e18f831880a3 0x11162c483670931 0x1bba22cc36306e9)) (q (w 0xdf43974499841a 0x7342b5437d8042 0x1afc1d344dd8a96 0xe2c2bb46618706) (w 0x1ae41c9472f8ad6 0xee43aa83d68727 0x154c1ed854e8d73 0x14c031454f8ac6))) (q (q (w 0x158e159841880c7 0x76a210c38b0841 0xa5420241db80ae 0x1da614a865a8ecf) (w 0xb4416b81ef0c21 0x7dc0fa84308c23 0x1ae409083b88ed7 0xd2e140834a8773)) (q (w 0x5ea388c7110861 0xfc304476d82b2 0xc4c125403f8076 0x12c2324609859e) (w 0x2bc050853888cb 0x123e0ff848e8edf 0x149e044807f0a4d 0x18723b8c4370b35)))))))) (q (q (q (q (q (q (q (w 0x2240be461d852a 0x1dd63a182d08ee7 0x23a3bbc1870375 0x1de60038003032a) (w 0xc3a347c1890d1d 0xb94328448b8916 0x1946072866e85cb 0xeb2337c01301c1)) (q (w 0x834395477b89c6 0x1dfe10787168efb 0x110232ec20d0cb9 0xe5c21547818156) (w 0x1e16182842c8f07 0xd9c071c0e30d41 0x1d6c08e84ea8d43 0x1e1e1a185cc89d7))) (q (q (w 0x1e261e582090779 0x4da3c5c0870881 0x1e3e06d878d8206 0x10423c6c0450f19) (w 0x11bc22344118552 0x1b3e20686ce88df 0x12223c8c3a10b25 0x10d4210479382b2)) (q (w 0xde40f483948843 0x8d40e441e986ea 0xde6053878086eb 0x2143c54395888e) (w 0xfe420883fc8f03 0x11b427d83650823 0xfe2236c447089a 0x13440688365081e)))) (q (q (q (w 0x134621f878686cb 0xefc01b803b0ddd 0x46c09083bc806f 0xfc41e886d28f0f) (w 0x9dc13d478b87de 0x2723cac78b04f7 0x8841e440238046 0x8860f78384813b)) (q (w 0xfb217ec2fd06bd 0x4fc0df42b98572 0xf3e1e783bc87db 0x523cbc183088d) (w 0x1d6a200c4010806 0x18da08fc123023e 0x31429041238146 0x14862e383da8807))) (q (q (w 0x148a091c3250245 0x110427243258312 0x148e1cb843089cb 0x10b22a6c0890a99) (w 0x14fa31bc195082a 0x6242a447998312 0x6540cb80d88f37 0x101c03985b4832f)) (q (w 0x1d04341479d880a 0x72c37483a48e83 0x3f408d80d8874b 0x1ba6050851a8237) (w 0x1e7e29a82e70aed 0x156a3d0c5af0ab5 0x1c2416a47a3815e 0x1dfc2e047a583ae))))) (q (q (q (q (w 0x168425886810d96 0x19840eb86f70e12 0x1b2e0eb82d48b43 0x14e632185830a71) (w 0x71c1048697053d 0x16f61a385bc8e13 0xb921a1c3430c85 0x10d41ef42e58682)) (q (w 0x8de1a682368683 0x48a1a6c1c50f21 0x10dc1724123867a 0xcf61a3875c85cb) (w 0x1a3a1efc1f50dcd 0x5343ca468f8872 0x1c2635987088dcf 0x1d5a1a3c34708c9))) (q (q (w 0x47406c4465838a 0x1d7639785968eaf 0x152c26e804b0bc5 0x1dfe2a885250a6a) (w 0x15423aec75d0ae5 0x1a723c8c56705be 0x4ac127469d8396 0x186432f412b877a)) (q (w 0x1682307c2950c1e 0x1bdc3a687a501ee 0x1aee35d81c88b43 0x1caa3cac2bb0811) (w 0xfb23d2c20d0d2e 0x17dc12543ed8322 0x1bc038840a8f4f 0x1c6318833680df)))) (q (q (q (w 0x1cf219bc2050605 0xd3c2a547a98c32 0xd261a4855a869f 0xc5a125c2c90495) (w 0x82c18b46278c4e 0x1eb61ad873c8f57 0x85a3d7c0bb0199 0x84c18b47ab8f56)) (q (w 0xa342e14217842e 0x1cf410286188f63 0x186412583168c33 0x171439e835f069e) (w 0x98c3d486268497 0x1ec41a7873d0496 0x17141a7873d0496 0x744304424b8692))) (q (q (w 0x1eb412546098392 0xca419586088c33 0x1cf4125834f0c32 0x1714125873d06ba) (w 0x3ec012424b8692 0x15e2012c3f103f6 0xe5c36c40fb8e9e 0x1a34147867a83f7)) (q (w 0x864129432b85e2 0xd3e0f682ce8693 0x15ca2bcc233076d 0xcf42ad4435886a) (w 0x146a2e2c56f0a96 0x2bc186451b8096 0x12c292430d8496 0x160c25e830c8c13)))))) (q (q (q (q (q (w 0x156c16780790502 0x187c38f81f10c0e 0x1866199831f02ae 0x122a2c7c24b0b1d) (w 0x122e12581ff015e 0x18f2285c24b0a15 0xce2313c65f0502 0x1b041b382350c62)) (q (w 0x187c1be81368c7b 0x149416a827d0296 0x1a14081804500f2 0x17a424585af091e) (w 0x15bc19e84c104da 0x152c2ad876f063e 0xef409483ee8917 0xce41ae86690456))) (q (q (w 0x122c31e865f0562 0xf1c2bb448b8c9e 0x1cc406c868f00d6 0xf3412581390292) (w 0x196c3b286a90b66 0xc341408613059e 0x2bc342845d0a1a 0xc7c2a5855b0a4a)) (q (w 0x32406383330d4e 0xc3624586190e3e 0x1c21e3c4150ce1 0x1c63608367046a) (w 0x145222ec23d0ced 0x16442e2448b8462 0x143422e87a0891f 0x10cc28785d504da)))) (q (q (q (w 0xc7c2dd824b0ab6 0xc362a5830d0ace 0x92c355869f0d31 0xcd43b0842888bb) (w 0xffc1c045158666 0x16d22c8c39d03aa 0xdec20245b380d6 0x92c2f245b58852)) (q (w 0x92c2ea45e584b6 0x18f43b7848e8bab 0xc342b9843d063e 0x11742b7448f8496) (w 0x92c28785050a1a 0x11742c8851488bb 0xcd438f86bb0502 0x152c18f848f0666))) (q (q (w 0xc342b9843d0ab6 0x92c24086768667 0x152c12d856f03fe 0x1c42ad843d0ace) (w 0xc342b9831f0666 0x193c313854080e3 0x15cc21e855b063e 0x1c61258071061a)) (q (w 0x1492199c0c90a49 0x1c421e80c9068e 0xc342b9855b0a96 0x1c42f2856680e3) (w 0xc342b9843d0a96 0x155a186c35b00e3 0x194a19ac54504b6 0x16ec038856705b2))))) (q (q (q (q (w 0x115a038c24b061a 0x1ac205430d8496 0x111a1a3c2d10e8e 0x92c1aa443d831e) (w 0x115e12585ce86ab 0x173222ec4390aed 0xac43ca44818496 0xb4e14082d2891f)) (q (w 0xe1e0ee80e5070d 0x141615882b70cbd 0x1a3a288c24b0a21 0x14140f045158496) (w 0x4da0f0c0710cbe 0x5f409c804501b6 0x9b424281bf0186 0x2fa0bec24b0926))) (q (q (w 0x92c06140bf8496 0xb0612582c08187 0x16b2060c24b0181 0x92c18745918496) (w 0xc2e125830a861f 0xb121abc24b06ad 0x92c16342c58496 0xb0e12582c2858f)) (q (w 0x90a188c24b0621 0x92c12242438496 0x9061258240848b 0x1652123c24b048d) (w 0x92c2e545958496 0x172e12586428b5b 0x167224ac24b0929 0x92c219459d8496)))) (q (q (q (w 0x143e125850e8867 0x6a2289c24b0a25 0x92c32441a98496 0x173e12586b08b9b) (w 0x166a018c24b0061 0x92c052459b8496 0x12261258488814b 0x14222f2c24b0ee1)) (q (w 0x92c3c945098496 0x189e125875c8c33 0x165a29cc24b0a71 0x92c26145978496) (w 0xd6612583588987 0x19522e4c24b0b91 0xe5c388424b8496 0x9b405f463d8f06))) (q (q (w 0xc3c03c84c10c87 0x18160fe86eb0c0a 0x18a20f0c62503c1 0xe5c3c183f101f2) (w 0x362314c3cb06d2 0x12dc1624649828e 0xb640a5877e8c9f 0xda433a830505e2)) (q (w 0xc0c31483ef0d06 0xbc4204840502ae 0xb02314c3050602 0xb0626e856b099e) (w 0x1b8c33a83890aa2 0xc0417882d906d2 0x27c31c44cf86c2 0xeac0ff855b0636))))))) (q (q (q (q (q (q (w 0x12e425a826d09c6 0x14d42a580830586 0x4bc12740838ade 0x8b41f885510106) (w 0x1a0c1cb83670782 0xd840ab8303099e 0xa0418282f105b2 0x35c0ae40838c52)) (q (w 0x5a40a587ae825f 0xe8c09780d902ce 0x8bc37f831507de 0xc0c0398305045a) (w 0xb0c32184b880e7 0xc6c04f85510a4e 0xb6418186b300e6 0x18a42038281060a))) (q (q (w 0x55c17880830a0e 0x20e0a480d880e7 0xc0c2c983eb07a2 0x1cc213841502ae) (w 0x141c20a80d880e7 0x1ce0398702825f 0x10a421884150dc9 0xd3437a83a10242)) (q (w 0x73426a824682cf 0x1cc17d835e82d3 0x30c31f851a845f 0xa0416384b904da) (w 0x2660668099057e 0xb1c25c826d0b05 0x6640b682bf0502 0x2240e68099018e)))) (q (q (q (w 0xbec209842d0202 0x152c34a856b04fa 0x1804195822f0aa2 0x15d403982fb038a) (w 0xa440b283188133 0x104c21680990ab6 0x1ce2ba807305f6 0x2661b48147025d)) (q (w 0x10a41f5841306e9 0x54c31d84da8203 0x10241b981810112 0x104c1588361085a) (w 0x4a41de41658c62 0x19a4115848b0132 0x152c0e681650392 0x15ac2ba80730aa2))) (q (q (w 0x94402282368133 0x10240e5818102a6 0xce42098165085a 0x2640f1822b0c42) (w 0xe8c1c4871f0aa2 0x1cc08083970ad6 0xd6c2ba81670aea 0x744012409980e6)) (q (w 0x1c7c06480c70742 0x1884167402585e2 0x28c30241018c5a 0x119c0128541063e) (w 0x156c2ba807105e2 0x1c02094c0730132 0x15406680090116 0x94094824f0ec6))))) (q (q (q (q (w 0x15d403882f108ce 0x1cc1ae80730132 0x2662e382c6804b 0x1bd407c812101b1) (w 0x10c420a8279069a 0x189418083a10852 0x960398575004a 0x1ce13a83e50cfd)) (q (w 0x3e6381848b0671 0xe4a094c04b0185 0x5961f183e10232 0x6620b3c69d0489) (w 0x72c122416d82de 0x8be23082448457 0x125a123c0a10181 0xd5a13cc2a700ce))) (q (q (w 0x4840f942bf893e 0xf343ad41218d06 0x3c60788392862b 0x10ca195c453017d) (w 0x113c3b9433984da 0x7bc31a434d88be 0x1cb412941ef83ea 0xd6e25e831083eb)) (q (w 0x14d404085210c71 0x1b621bac2d9060a 0xe4e1cb86e306da 0xc1417882d90efe) (w 0x72c02285e2879b 0x15fa1e8c62d049e 0x11425a85a909ae 0x176c32683db06c6)))) (q (q (q (w 0x15bc37f855b0712 0xf341e88207066e 0xfcc1ec80c90102 0x154417d82d9004a) (w 0x9d4182853505e2 0x16ec12f845d0606 0x156c05183748193 0xb6401283d1066e)) (q (w 0xc0c13a82f10aa2 0x14d4064854104be 0xbee2dd845d060a 0xb041b183b70add) (w 0xa0c2b5836b0712 0x8d42ad868307d6 0xb6401283f30c1a 0x9d417885510602))) (q (q (w 0x16ec12f845d0606 0x174066430185f6 0x9d418283ef0472 0x16ec12f845d0606) (w 0xd14386855a80bb 0x1741e083cb0ade 0xb6401283f30ad6 0x152c06482f10aa2)) (q (w 0x1174181830105f6 0xfcc1c985bb04be 0x1174178825f004a 0xf2202ec2fb0b76) (w 0xebc089802f09ca 0x12dc27081cf0756 0xa1426c84d3094e 0xe24160837302d2)))))) (q (q (q (q (q (w 0x942b7836307d6 0x152c10d82d907b2 0x1a0c26e856b03fa 0xc0c13a805d045a) (w 0x1174178855104be 0x1a22089c2fb0b76 0x44c363855b0146 0x7f411686830ad6)) (q (w 0x150417d854b00ba 0xb6401283f30192 0xc0c13a82f10aa2 0x1762dd825f08ba) (w 0xfcc02e86dd0c01 0x16ec22e825f004a 0x72c04481b68147 0x7f418f86250ab6))) (q (q (w 0x154405183a103c6 0xfcc30086df04de 0x117402e85bb004a 0x11432c40c984be) (w 0x130413680c904a2 0x9bc0f181fd0616 0xa0c18f83f30dbe 0xe84312855b004a)) (q (w 0x180422e85510146 0x28e02e825f0b76 0x294260845509e1 0xa0c2f485410ede) (w 0x117412f80250ab6 0x1741af831f0b76 0x1892052c5bb0aa2 0xfcc1af80a50dc2)))) (q (q (q (w 0x97c02e85bb004a 0x1b8438f40a588ba 0x941f9835f014a 0x117412f805d0b76) (w 0x3261ae85ba814b 0x44e254826d0181 0x2fa064c0c90149 0xa0c2ad8319013e)) (q (w 0x97c01282c70502 0x12a413685bb08ba 0x154404484a30966 0x954051854b048a) (w 0x4a2064c0c9014a 0x60404480db069a 0x11741cb8523070a 0x3240e5805d0aa2))) (q (q (w 0x29413e85250096 0x28c2a585bb04be 0x12c06481cd0ad6 0x1494051854b0aa2) (w 0x16ec12f80a504fa 0x13cc0cf83108147 0xd8c250850d09c2 0x12c12140a583fe)) (q (w 0x149412a81ff014a 0xa042b5854b04fa 0x1b8433d828d0ab6 0x55c137802507e6) (w 0x117405185bb04be 0x19fc2b740a580ba 0xa341598657014a 0xfcc370836b0cf6))))) (q (q (q (q (w 0x117402e80a3004a 0x97c0ab826f04ea 0x8bc09440a58b76 0xb3c03c81cb0096) (w 0xfcc052849d05a2 0x117402e80a3004a 0x152c13e852504aa 0x2962dd825f04de)) (q (w 0x1b7c0f084670011 0x941f986e106be 0x117402e85bb04be 0x18a064c0a50146) (w 0x35c3bc80430296 0x25c07f80cd0332 0xac415d82d1085a 0x1b741d18721038e))) (q (q (w 0x1b8436f81e10202 0x117401283f30146 0x16ec052835f04be 0x654066404380ba) (w 0x332031c64900b6 0x10b420c81710bc2 0x9c064806300b6 0x724375824f00b6)) (q (w 0x1c84312804301f2 0xe8c36f81e108ce 0x1b84052835f0dba 0x16ec01283f30146) (w 0x15412f845d00ba 0x10c0e486eb049e 0x2941af86df03c2 0xfcc02e80a30dc2)))) (q (q (q (w 0x16ec12f845d004a 0x7243418672804b 0x10c2013c26b0bee 0x5640bf4043816a) (w 0x176089824280b7 0x1b12031c3970cd9 0xc1a440a3861a 0xedc114867e814b)) (q (w 0x32618f8356816b 0x3e633681ed0701 0x3fe17080810585 0x144c0518451083d) (w 0x44e19584828203 0x143a0abc4b7058d 0x1294289416987f6 0x67e1cd83f082e3))) (q (q (w 0x10c20dbc37b0851 0x144a0b6c42902da 0x81439a41cf89c6 0x786133824f04a2) (w 0xe420f1c26106ad 0x5cc0f4421b81de 0x7a60ff831082e7 0x17ca116c02509cd)) (q (w 0x69c017800d020a 0x163c22985cd0182 0x126a0d3c50f0976 0x163a117c2db05ba) (w 0x9160e682398c9e 0x6ec09d813f0879 0xf418c425f837a 0x94287403d862e))))))))) (q (q (q (q (q (q (q (q (w 0x73e0e783ae84cf 0x6a2135c0af0aad 0xa9414541a982b2 0x9a13ac2c5058e) (w 0x6b406840278796 0xa1619c85ae84fb 0x6140d783950181 0x115c13680870306)) (q (w 0x9421985950146 0x6940d684468563 0x1e5a05ec0bd0f02 0x2f42e6849506f2) (w 0x94219845502aa 0x84408683be817b 0x13402780bc82ab 0xac40d781850583))) (q (q (w 0xc3424881bd037e 0x66c0dd42b1804a 0x9407480ed02f2 0xde1068036858b) (w 0xb52034c06908e1 0x1fc125422b8456 0xb86106857c858f 0xbee04480990cb1)) (q (w 0xb0a180c5eb0ab9 0x1444259850b0696 0x206040852a8607 0x1a343c182ff0331) (w 0x34c06b86e70826 0x94c11482508617 0x76410282528453 0xb7c1aa432b80ae)))) (q (q (q (w 0xce61d183f0866f 0x1eaa0f1c43b03c5 0x179c10b43458bce 0xd2621c83ec842f) (w 0xd621a5c1c50a09 0x10d4313434d887e 0x6f601281bc86ab 0x130a1acc0d70c79)) (q (w 0x9bc039435d8876 0xd5620e835480e7 0x14921bac2f90ed1 0xc2c1ea4391818a) (w 0x93a185c75b03e6 0xb3a1c9c57d0e16 0x162c2a7439b87fe 0x10221d7c4b70996))) (q (q (w 0x104c2da43c98b66 0xfbc08d83ea879b 0x46e3aa83cb016a 0x17121e8c07f0a51) (w 0x2bc0f443d58f46 0x154c163852a83d3 0x4060a1810087cb 0x15c21f5c1890ae1)) (q (w 0x1d5c1df43ed86ba 0x15ec38743b7876e 0x84c35e42b7856e 0xce60a4833887f7) (w 0xc621ffc4150029 0x196c10982d10bf2 0xc2109c5a3052a 0xeda018c241043e))))) (q (q (q (q (w 0x43c234424187fe 0xce0d281a30066 0xb6416f87690aa1 0xe5c15b86de876f) (w 0x15241f68564880f 0x1600285dc87db 0xeaa20fc3f30dc1 0x7ca10ec21d044a)) (q (w 0x9a1d5c75b0466 0xd9c0374027838e 0xa3c17682d0886b 0x199c391877485db) (w 0x1acc08d4439851e 0x10ee3ce842c8237 0x7be37981ef0391 0x1c9a17dc04505f5))) (q (q (w 0x7e40e4443d8422 0xb7c2f241f98e4a 0x14b4063853c887f 0xebe1d7858e88a3) (w 0x120222ec0170be9 0x3540a844618f32 0xbee0e582fa82a3 0xd32230c5e908c1)) (q (w 0x9cc22e446785be 0x7b41cd86a284e7 0x724378868b0392 0xeac36a868d0ce2) (w 0x8a40e4439b872e 0xb441e4842c88e3 0xfba1e4c28f0826 0x99410383cb0256)))) (q (q (q (w 0x10e1d180428257 0x714175828f0cbd 0xd3e1a7865e840f 0xb3a1d1c1d708e1) (w 0xf3416741b7836e 0xd1a238c6d50392 0xb5a1a3c2cf06f6 0x1014204837b00d6)) (q (w 0xb5c213834685af 0x2fc024837885af 0x6341ca43478186 0x17340328310831b) (w 0x2a62c784bf0152 0x7f418f82bf0485 0xc5a15fc31d0632 0x116c0fe84c90192))) (q (q (w 0xafc04f80c100ba 0x32611285aa80bb 0x1fc2e6819d02f5 0x13aa112c433090a) (w 0x15c12942bf872e 0x1cea188c20d03b2 0x3f4079437b83a6 0x12040ce849481e7)) (q (w 0x6ca07ec0250b9a 0xa3c1a7411f823e 0x676300835f0e06 0x4a20b8c1710b79) (w 0x1cca0b3c04b02ce 0x15d20d9c3670d66 0xc8c2e9434f8a3a 0xf240e443218642)))))) (q (q (q (q (q (w 0x1d2c2ba43238daa 0x122e0fc82128793 0x14d221bc4370b15 0x9bc127449780fe) (w 0x102e2058574893f 0x882250c6c10ae9 0x10ec2ba4221873a 0x10ce01284328877)) (q (w 0x15d2251c0c7092d 0x942ca4005800a 0x4841e380d8894b 0x65420b8784878f) (w 0xd9c0398444832b 0x5640c18032882f 0x17642ba403381da 0xffe1b383fe81db))) (q (q (w 0x15d214ac2950ae9 0x10142ba4415882a 0x10262048574880b 0x10621b3c3670ae9) (w 0xfcc1b6441987e6 0x6fe01281be86db 0x1092211c0250845 0xa3c2ba4425804a)) (q (w 0xa461488574851f 0xa8a149c2930ae9 0xa6c2ba42a387e6 0xa6614c85748537) (w 0xf721f0c02507c1 0x941ab43dd804a 0x104e209857486af 0xf8a0ddc0250375)))) (q (q (q (w 0xfcc2eb43e3804a 0xdae1f9836a8953 0x142a25ac3f30c45 0x18cc2ba44b9804a) (w 0x130633c8574897b 0x1252261c0250b19 0x942634495804a 0x133e3498574898f)) (q (w 0x15d2269c6ab0ae9 0x16242ba44d58d4e 0xc36012830c89b3 0x144226dc0250b39) (w 0x942c744dd804a 0x1396012851289c7 0x15d2273c6310ae9 0x942e644eb8cce))) (q (q (w 0x14161f986de89e7 0xa7a285c6ad0ae9 0xfcc1ef429f87e6 0x141e283857487bf) (w 0x15d2287c7130ae9 0xfcc23d45118e46 0x5ae0b5857488f7 0x166a00ac0150ae9)) (q (w 0x1a642ba4513804a 0x14761f986dc8a37 0x15d2290c7330ae9 0x1d642ba42a18542) (w 0x111622285748a4f 0x1752294c7670ae9 0x1d142ba452b804a 0x153e3a385748a7b))))) (q (q (q (q (w 0x122201fc03f0ae9 0x943bb4489804a 0x15fe30e85748abb 0x15d222bc02508ad) (w 0x1a842ba45898e36 0x48e01281228b17 0x1862284c0250a11 0xfcc2d0458d804a)) (q (w 0x165630785748b1f 0x1c222cbc0250b2d 0x94125459b87e6 0x1be03785748497) (w 0x15d2038c0710ae9 0x940be459d8b46 0x3ee07d857482fb 0x1272200c4010ae9))) (q (q (w 0xfcc1ac449d87e6 0x596012816486b3 0x15d2051c0250145 0xfcc2b1412f825e) (w 0x13f601284fc8ac7 0x69a0d4c0250351 0x9416341a7804a 0x14de29b8574858f)) (q (w 0x91212fc02504bd 0x940e74245804a 0xcde0128336839f 0x8e2181c0250605) (w 0xc2c2ba4239804a 0xdd61ba85748617 0x15d20b4c02502d1 0xe3c2ba43cd879a)))) (q (q (q (w 0x84e1098574871f 0x402240c0250901 0x941424101804a 0xede1db8574850b) (w 0xf921fdc3fb0ae9 0x9042ba43e5804a 0x101e1f984068483 0x15d221ac4350ae9)) (q (w 0x11c42ba41f983f2 0x1186012846088e3 0x15d221cc4390ae9 0xbb42ba45a18c5e) (w 0x636012818c85db 0x15d21cdc39b0ae9 0xfcc1d74207840e 0xb5c2ba43af804a))) (q (q (w 0x896012822485af 0x2a202ec02500b9 0x6742ba40a9804a 0xfce2478574833b) (w 0x15d2012c02502e1 0xc8c2ba41718366 0xc8e24585748367 0x15d21e3c3c70ae9)) (q (w 0x105c2ba448b8c6e 0xffe1ff8574882f 0x6bc0d0810f0379 0x6140c18175088e) (w 0x8a0d0c4550926 0x50c0514023860e 0x123e3cf8566860f 0x1dea2bac1590929))))))) (q (q (q (q (q (q (w 0x17ba2d1c4e506c6 0x17c414f45ab808a 0xf6c25984dc853f 0x54e0a9840887b7) (w 0x28a204c2090b39 0xb7c25c45af8302 0x135e26b84e48b67 0x1042272c1890375)) (q (w 0x113427c84df02e6 0x5ce0c1818508d6 0x5e21abc4c906ad 0x15fa235c17b0cde) (w 0x5ac1e4806f00d6 0x1be206815280d7 0x10da0a9c14b0755 0x5bc06c416b895e))) (q (q (w 0x5240a385230ce2 0x55e0ab84e28293 0x18e03181fb083d 0x119a04dc09b0331) (w 0x50c1f043c98312 0x2bc1ad43e184c2 0x10de2a9835b8b06 0x114c06385cb08c1)) (q (w 0x1186048807909c6 0x934189820505f9 0x170c1598476849b 0x2442308305049a) (w 0x1b404a8017003e 0x1b6c23b8090849b 0x5c11484a90122 0xbf60368095003e)))) (q (q (q (w 0x72404880970ed5 0x117411482fd0522 0x1b404a8017003e 0xc163c8857685fb) (w 0x154427184b70586 0x93417e828100f2 0xb7c0b582c2849b 0x9b403c858282d7)) (q (w 0x147c080855685fb 0xd3c31582fd0ab2 0xb0c219801f003a 0x95414084e3096e) (w 0x94c0e3821908ba 0x25400f80170006 0xa8c14e81c50566 0x1544126806d0e52))) (q (q (w 0xb7c2bb410180f2 0xbf622f84b30586 0xbf617e816b0b09 0x10ec1f483b5026d) (w 0x7f421b82fd0852 0x1e422e825304aa 0xa0400b801f003a 0x40439486010aa2)) (q (w 0xa8c2a1829d0566 0x4060368095049a 0x40400b801f0149 0x93414e81c7012a) (w 0x5ac2a940a580da 0x3142a041018ab2 0x404182812302d7 0x18ac2b3855100f2))))) (q (q (q (q (w 0x94c12a8219069e 0x74001828108ba 0x7141518017003e 0x9cc14e82b3038e) (w 0x93405287290196 0x7603680950122 0x1e400fc7a309e5 0x5c21e80088123)) (q (w 0xb3403680910bfa 0x1b439f4017803a 0x741668253012b 0x29600e82cd0e4e) (w 0x1374277815907f9 0x10c40c080fc8203 0x48e29782e70ada 0xd8c296818b0ed9))) (q (q (w 0x40418086870246 0xc342648079011a 0xdb43a68433090a 0x94412a81f70012) (w 0xb2c0368281012a 0xa3410281c9059a 0x5c052820f0e2e 0x3f200bc01d052a)) (q (w 0xd6c2ac80a58312 0x5e00b80908247 0x942048c06d0e71 0x2440fa818b8f62) (w 0x24600b801d059a 0x7d61b583b9026d 0x6ac0ac80390ed9 0x10406685330176)))) (q (q (q (w 0x198c0fa81030216 0x9a4310826f04e2 0x170c14782b3056a 0x66421684b08073) (w 0xed409b815101e6 0x2dc01c83850e9a 0x9c411482530bfa 0x9442e182b304de)) (q (w 0x24404a8715011a 0xb2c03680790e2e 0xe600b801d059a 0xacc04b84630245) (w 0x62c12881fd0b86 0xc04780550e4e 0x7416680170072 0x5e036828100f2))) (q (q (w 0x187a00ec6d10235 0x1a4414540398462 0x9140ab82a500ce 0x13cc016804f039a) (w 0x5c3654041894a 0x1b636a80678d02 0x2361b386d103f1 0xc8a047c6f30f4d)) (q (w 0x1acc29481c90576 0x23a048c36709aa 0x23e106806703ae 0xc62046c08d02e1) (w 0x170204ac2090c8a 0x16a204bc0670af6 0x2de0eb806705d2 0x149c20080730a1d)))))) (q (q (q (q (q (w 0x13641b381c509d6 0x396072834e81e7 0x7e40e480710c2d 0x4d429e8755016e) (w 0xd9c26c834f0262 0x46e149838e816f 0x9442e180730962 0x1ce07b8009042a)) (q (w 0x1c2a780f30539 0x4d42c4875500e6 0xd9c26c834f0262 0x153a039c0b701ca) (w 0x75410a8007053a 0x1d542c481c903a6 0xa8205bc07306ce 0x1112072c0b70826))) (q (q (w 0xe9c01080090422 0xd9c1eb80d30cc2 0x85400181de81e7 0xa4c14780f30c02) (w 0x1d540fc858901da 0x2dc27381c500e6 0x153a072c0e506ce 0x39607280ed86ce)) (q (w 0x1c10a82490a4d 0x1cc3aa858901ca 0x2d205bc367016e 0xb243af40b58b86) (w 0x3ce0e986fa81cb 0x134c33284270889 0x1cc1b380e5080a 0x12840e180e586be)))) (q (q (q (w 0xd9c05a80f30cfe 0xd7a05ac50b00e6 0x1444273867f0492 0xd9c28580b5038e) (w 0xd9c29340b580e6 0x3cc29e841681e7 0x1444273851b0c02 0xecc1b381c5038e)) (q (w 0x392079c0b7016a 0x2d40e482350466 0x49c2c940e581e6 0x70c35f81f10a36) (w 0x2d41d9807306ce 0xe4a07bc0f3016e 0xecc07b80e50266 0x48e07980b7016a))) (q (q (w 0x49e06a839f0835 0xe0c093812f0cc1 0x1b440eb81230a0e 0x3cc07b81c901ca) (w 0x1cc05b80b5023a 0x2b4060407386ce 0x9ec1f740ad809a 0x2fc2c081ba816b)) (q (w 0xdcc16983fc816f 0x3042c081be817f 0x108c207821a81cb 0x15e432e40f3884a) (w 0x72207bc69b041a 0x9e4161411d851a 0x75c26385508247 0x7e400d41278396))))) (q (q (q (q (w 0xd9c1c3401b8392 0xa6421c84d28267 0xb4209ac367000e 0x6e0fc801b051e) (w 0x4cc09a810d0011 0x4d61b3801b0eaa 0xd9c00d810d0ea9 0xb5c0988536821b)) (q (w 0x4d408680090532 0xd9c00d87550266 0x43603c85688037 0x2b4098c7810641) (w 0x144c25c845304b2 0x79c012413389c6 0x5ea012c3530642 0x181c35741138226))) (q (q (w 0x19c17c858e826b 0x8e411f851282a3 0x126417d863482af 0x62e045861082e3) (w 0x95c0e685cf0a55 0x112c23a822f01c2 0x2ac02781570892 0x138c25384f3094a)) (q (w 0x16e428b419981d6 0x1e427941ab8686 0xfac04480b6838f 0x74e04582d0816f) (w 0x1be26d806f0929 0x115a0ebc0a10a11 0x7c609b81df8272 0x2cc2f4809f0b19)))) (q (q (q (w 0xf5c1f3813683eb 0x57406a80d701ce 0xda419d83bd07e6 0x167403586250462) (w 0xc01d80b303ea 0x182c127857d000e 0xc9206ac055041e 0x39e22b81bb0286)) (q (w 0x1bba0aec4330926 0x35602a820f01aa 0x49205bc15d016d 0x38c0ca80d903be) (w 0x6d41e980cd016e 0xc5c148836d0bd2 0x1d8c31285c304c6 0x1544127857d093e))) (q (q (w 0xc02a80d50886 0xd401d809f041e 0xdf40f840358166 0x12a41578429016f) (w 0x15ec05b851c819b 0xec00380cd068a 0xf3205bc0b30bd2 0x2dc14883450af6)) (q (w 0x22404c8472816f 0x72411883170502 0x1c9c0e5857d016e 0x3542218551049e) (w 0x27c107800300aa 0x154418285c88133 0xd404c85510112 0x35410787270396)))))))) (q (q (q (q (q (q (q (w 0x1e1c1eb4035813e 0xdfc119813707ce 0xd401b83bd0b12 0x154221824f0e4e) (w 0x354001803b041e 0xe10780550dde 0x196412a845b06ad 0x1df4004403582e2)) (q (w 0x69c2b740378006 0x58c08a821a8077 0x165c26880a304b2 0x6242a8843f09b6) (w 0x26614a831880ab 0x116202bc0570c35 0xfd40bd40b789ae 0x1c1a066c1890846))) (q (q (w 0x5d427940d58402 0xbc23441258912 0x12240d48285035e 0x4de0c1818502b2) (w 0x3c202ec25b00b9 0x6fc00c816103d6 0x3c624884c9037a 0x5761d586d50ce1)) (q (w 0x5861cb83590571 0x5c61d586d50a45 0x5c60b8816f02b9 0x5d627885b709c9) (w 0x132c05682e50261 0x87c295413188a6 0x138c25382570486 0x53e0a7819e82f7)))) (q (q (q (w 0x6b40d780e90289 0x65627285150b62 0x67e14b80b10c05 0x10220d3c20b0b49) (w 0x1dbc2c641b58662 0x77e03c85748377 0x120f5c017059d 0x27c18140058116)) (q (w 0x7c603c85a08117 0x1b5423881c501f5 0x7de020855483eb 0x6f20abc1570949) (w 0x33416141bd835e 0x336280844f0966 0x4401682230245 0x129425c84b703ca))) (q (q (w 0x154c271823909e6 0x11d2008c3db075e 0x154a070c0e10892 0x6e40194123815e) (w 0x1d420f2c76d0067 0x8061c484250b32 0xac202dc08900b5 0x156a105c08903ca)) (q (w 0xb7c0ab420f8e0a 0x846237846a82af 0x856295823d061d 0x9609987810049) (w 0x15da099c1590329 0x30427982150262 0x4c62b384e308a6 0x4c20b3c2d902cd))))) (q (q (q (q (w 0x156c133850d015e 0x128c2f481ba8263 0xa220cac1310496 0xa9c00084ab041e) (w 0x7fc0f4833d0152 0x2bc142804f0ade 0x138c2868453015a 0x4c40ca807304ce)) (q (w 0x8b406383d08003 0x10cc249818901fa 0x609880010ab2 0x1e4044801b0aa1) (w 0xa14022810c8153 0x83c2a8410d8496 0x138c229854b021a 0x6bc13e40018002))) (q (q (w 0x1104224825f0692 0x6000855a821b 0x1bdc16c80db0401 0x111a098c0670e9a) (w 0x3c41f141958f02 0x14542bb40f184b6 0x42623c81088377 0x144c13684a702cd)) (q (w 0x11aa0b3c43309c6 0x7a623a836509ea 0x1b0c0ffc6b505a1 0xac05584c305b2) (w 0x21404381e90892 0x8dc2d6855100f2 0x5640c4813b027e 0x15dc000836f0a4a)))) (q (q (q (w 0x152c30483a90376 0x2542d2402b8ace 0x1e342fd40958e92 0xcc404a809f01ca) (w 0x1e42a88541026a 0x1db4266851701b6 0x124423e84870b62 0x2560c48159037e)) (q (w 0xb9407980c50f3d 0x120c23e84cb09fe 0x6b40a280e90ea2 0x1641ec836f035e) (w 0x31605085410312 0x3a4087844903d1 0x16c43b681a30026 0x1394248847d090e))) (q (q (w 0xdbc05580a7018a 0x4e0c481590752 0x3042fd804d0211 0x120c23f84530976) (w 0x21c0a280e90ea2 0x44c0d781ad010a 0xea404a801302ea 0x5640a5805907b2)) (q (w 0x401585770312 0x3c2009c5670a96 0x6b4108402b89da 0x5040c4848102b2) (w 0x10cc28a8485027a 0x4c1b785770ae6 0x6b40a082108027 0x55c2bb4059835e)))))) (q (q (q (q (q (w 0x404885510112 0x50416040918026 0x25615884a5027a 0xae24881bd0055) (w 0x55c062c0950ae1 0x24403585510112 0x159c00983670002 0xa0401a40138a96)) (q (w 0x2c4170831d008a 0x2240d5853f0662 0xdc18f80970aa2 0x15940ac81db0012) (w 0x332048c003041a 0x16cc2a840cd8112 0x25e106831f012e 0x25c072c1db006d))) (q (q (w 0x4c0488567041a 0x10d430140918002 0xd9c32880090536 0x400980030122) (w 0x150405081748027 0x2840e340918bd2 0xbbc0ea854105aa 0x25e0008625065a)) (q (w 0x1c6417981dd03fd 0x6242ba8079092e 0x400980910e92 0x2462bb8013012e) (w 0x154404bc0890149 0x2462bb809101e3 0xe6435f812d0b25 0x3b2079c6250652)))) (q (q (q (w 0xd9c25e8291086a 0x234079870281db 0x236076836700d6 0x22404680a50189) (w 0x2441b3806b0aa2 0x2362a580130002 0x39431285bf0df1 0x4009808d041a)) (q (w 0x1e6405084f08027 0x17a4219848108aa 0x15dc19b8566811b 0x1a8c2a8830d0992) (w 0x159a048c01306da 0x13242a585730126 0x2341988091061a 0x472048c31f0002))) (q (q (w 0x2960598319034e 0x2ce29f81590a2d 0x4cc062c25d02cd 0x1374227830d0922) (w 0xf642a585770ace 0x10fc12e813281cb 0x1374227830d0922 0x15442a585770ace)) (q (w 0x22072c3d901ca 0xb5414b81d5014a 0x2242a8838705a2 0x2cc04a82d900f2) (w 0xdb42a4857107da 0x842052c43308aa 0x1d440d781ad01d2 0x56428a84e50167))))) (q (q (q (q (w 0x113c186849107d6 0xe942e740f389ba 0x2e40e04113844e 0xd741558113011a) (w 0x418482e50126 0xc3427684c906da 0x4c07984e3094e 0x56402c408d86de)) (q (w 0x2343cd84d1037e 0x1374227830d0922 0x1392046c36f01e6 0x174428a815900b2) (w 0x113c05280f3011a 0x39418684dd0922 0x244009800106de 0x1744044857480b3))) (q (q (w 0x24608281a2811b 0x332052c1890261 0x2942a884dd05be 0x2942a8808d06da) (w 0x164009836d0aee 0x6c409284fc80b3 0x23618684910142 0xb9416c821b0b2d)) (q (w 0x6b426585a10a96 0x1344364811500f2 0x2960c4851501fa 0x29205cc0870185) (w 0x152a061c3d906de 0x154416f836f00aa 0x406180558aee 0x159c1ec857700b2)))) (q (q (q (w 0x3f416c81f08187 0x2960528189069a 0x2942a883c900a9 0x15dc02c800106de) (w 0x11241b080d480ab 0x13840d680d100d6 0x50404380850aa2 0x25c1338481027a)) (q (w 0x17442b082b1012a 0x30c02a855f0a8e 0x15dc02c80130002 0x22e04584f280ab) (w 0x624323807900dd 0x3c4033829505b2 0x402c857700aa 0x1204046879880ab))) (q (q (w 0x125c2ba40598bd2 0x15402c80c70a66 0x125c17985a080b3 0x25c07e855100f2) (w 0x402c85770312 0x14c0f0400180aa 0x1660d881d680ab 0x2bc142878d0351)) (q (w 0xb94171811680df 0x25e12d835d0126 0x51422383790d09 0x6b40d780df01d2) (w 0x15ac0ac84e50b62 0xf642a585770a2a 0x138c229830d0922 0x29600084dd089e))))))) (q (q (q (q (q (q (w 0x6bc01782c50329 0x145427285fb035a 0x156c3d187a10496 0x138c229830d0922) (w 0x10cc22a84dd089e 0x6b404383948187 0x7942fd83490276 0x1454081813309ca)) (q (w 0x15dc061820d077e 0xc3424883a906d6 0x10cc22a84dd089e 0x29605283d90002) (w 0xc066c3110011 0x152c06187a508f6 0xc3426484ed012e 0xdac2b585770ae6))) (q (q (w 0x159c05280010752 0x1bc2568286812f 0x36c04282a9089a 0xff41fc81ad035e) (w 0x37409c8495099a 0x5640c484e50ea2 0x121428184ef0a2a 0x10cc1b184dd0926)) (q (w 0x25c2b585770ade 0x2740e7406f8002 0x13ec208819b075a 0x6b40d7844d09d2) (w 0x2da04bc4dd09de 0x28c04b80ef01d2 0x30204ec3630902 0x1ec0c68449008e)))) (q (q (q (w 0x111c0a2834700fa 0x4fc199407b81a2 0x14d40c980a300f6 0x17a40d681af018e) (w 0x114c186849107b2 0x56c01d407b89c6 0x31c2a080a10a2e 0x63c0c981910a6a)) (q (w 0x10cc22a807b0902 0xee2bb806f014a 0xd041f181190191 0xe2c0c781910372) (w 0x340ad810880f7 0x91c28b810f005e 0x138c22980590b96 0xcca02cc43308aa))) (q (q (w 0x13b42f4807b060e 0xea42b9856b061a 0x14d40b5852480f7 0x115c0c9814300b2) (w 0x1bc1d4807b0902 0xec2b980010aee 0x8741e183dc80b3 0xab40f3849a80df)) (q (w 0x28c1aa84210dfa 0xc3427f81ad0312 0x15ac2b783630cd6 0x13942b984dd0a06) (w 0x1642b7836300de 0x13842b585730e5e 0xc34133849109da 0xee01d85770002))))) (q (q (q (q (w 0x2202cc08901f9 0xedc1b4818b07f6 0xcbc25c84c1091e 0xa5404c8615063e) (w 0x224181406f86a2 0xd440378551060a 0x3fc2a8406f813e 0x14d418c80990502)) (q (w 0x1bc2b380c7065a 0x138c25b80a10a82 0xec3d1809f0aee 0x4f405e406f8002) (w 0x136158804d0282 0xc1c02387810341 0x43203dc4f30866 0xe4429a4047808e))) (q (q (w 0x21403f8541008e 0x13cc0068491011a 0x15dc2ad8285061a 0x6d417b404780de) (w 0x1ac2d0861306d2 0x15042a88535052a 0x1e4046808900fe 0x1bc01d800109e6)) (q (w 0xc7c109403b808e 0x6600c809305b2 0xcea023c2f70b4d 0xfec01e87890696) (w 0x1e14a8007007e 0x196404f80450931 0x184c2ca403d88e6 0x88c1ee403f852a)))) (q (q (q (w 0x1e8c261406f8786 0xb642b3854b0a4a 0xe5c23284b500fb 0x10c436d80ce8133) (w 0x4e41e580a30302 0xe5c04c81f30d06 0x52c0f940a58076 0x27c02f80ba816f)) (q (w 0xaf42798539023e 0x148c338807902de 0x114c175849d05a2 0xf7c203827b09c6) (w 0xa0c2ad405f8076 0x13bc338840d07ee 0x144c04040bb89ba 0x2ec16c86db003e))) (q (q (w 0x17c2a880f906c2 0x29405b825504ee 0x7ca040c03b072e 0xe5c07c81fb0292) (w 0x2ee09681f2814b 0x2041b687530132 0xec05b80998076 0xdb404c806300be)) (q (w 0x192a02fc03b0102 0x740fc867f01ea 0xf1a040c3ff06ce 0x5241cd40438086) (w 0x7e044801e8133 0xec02f80990aa2 0x16bc215407d80fa 0x53c09c80d9082a)))))) (q (q (q (q (q (w 0x17c1cb812103e6 0xc2a04cc07d0076 0x20403e809900c2 0x13202fc03b00be) (w 0x132030c285001a 0x5ec193407d809e 0x5040df4081898a 0x1e8c03084f28133)) (q (w 0x17c2b9854b0ab6 0x1860c2809880bf 0x6ca04cc04f0171 0xfbc1f883cb0742) (w 0x4e43c740b784f6 0x4dc15885fb02f2 0x2bc022854b02b2 0x115426e844f050a))) (q (q (w 0x2e61d4855b0866 0x149205bc14b016d 0x30e10380b7018a 0x114c19f854d03ed) (w 0x152c061855109c6 0x17e05c803b00be 0x3405cc04d0ae5 0x30e2a5824b050a)) (q (w 0x1e42a6804d0455 0x25404382d9094e 0x15142ab851309c6 0x17e02f80c3066a) (w 0x152c1ea80ad0049 0x92c22984bf0ade 0x17c012c55b09c6 0x12c201853a80bf)))) (q (q (q (w 0x154c1f28285011a 0x1412025c05f0a8e 0x1b5202fc40705ea 0xc6418d849d0412) (w 0x158c16840ad80be 0x30e1d5815d0daa 0x3ea064c6970635 0x33e0e181c505ea)) (q (w 0x34614682eb0cbd 0x77a06ac2f5083d 0x5840b880c30302 0x152c06285250296) (w 0xea410540c38076 0x1154031836d0a96 0x154426e8433089e 0x662061c03b0186))) (q (q (w 0x11cc02d84cd014e 0x138c22981590112 0x5ca06dc4dd089e 0x168c1b1809d020a) (w 0x137427785030ad6 0x52c05a83c10ade 0x10740e486b30a4a 0x344062836b07b2)) (q (w 0x152a05ac54b01aa 0x138405a855101b6 0x12c01d80c304ce 0x13438e80c0816b) (w 0x30e27184530132 0x13406182ab0101 0xc34264835d0126 0x138c2298099011a))))) (q (q (q (q (w 0x1a410b80088103 0x6dc168865b0576 0x1d8425a40c3851a 0x2042b940c38186) (w 0x12c05a80818612 0x2042a540b58a96 0x16740a987408103 0xe5c23880390dda)) (q (w 0x1ac1b380cf052a 0x3161ba80088073 0x2642b9804d00b9 0x152c14a84e308a6) (w 0xec05a804b0072 0x60415f817c8073 0x10cc16c85230292 0x2941b380890116))) (q (q (w 0x154401d80b50096 0x13c05c405d8072 0x1742a58089094a 0x38201cc0390aa2) (w 0x133c0fa404f81d6 0xbe429a405d852a 0x29c027817e814b 0x144a027c1590eda)) (q (w 0x2e609384a50b56 0x33e03382eb0745 0x102a06ac4130cf9 0x167a070c0170e86) (w 0x9c20381ef093a 0x9e106808f06f6 0x1940b1838d0be5 0x6941fe83f9017e)))) (q (q (q (w 0x115426e84ef0a06 0x15da032c0790866 0x19422380a501ba 0x41c1fc878102c6) (w 0x5640d483630222 0x137427785030b1a 0x196279807f010e 0xc9c35b837100dd)) (q (w 0x12b426281e304ea 0x13b4264871d00a2 0x138427184b7061a 0x29c05580a104ce) (w 0x422037c0af0082 0x6a4042802f0222 0x304006c00d0b1a 0xa0418f8034805f))) (q (q (w 0xbdc0f58046806b 0x1542023c1c903a2 0xfe03c8089007e 0x13cc01481290dd1) (w 0xc2014c4e308a6 0xb6c12d8093039a 0xa5c0e9403185ba 0xa5c03482d080ff)) (q (w 0x64018855080d3 0xc617680468033 0x10c421686cf0ec9 0x8bc1e283e0808f) (w 0x48c008839504d6 0x3c24c871d00a2 0x27c01680a7008a 0x11cc32c808900b6)))))))))) (q (q (q (w 0x11a008c5510476 0x3c1ca402d85f2 0x11e32c805b08e6 0xddc0b48389085d) (w 0xb5416881cb0502 0x10cc242817f00f2 0xba028c4dd0a06 0x6b4043844706f2)) (q (w 0x134405180fd022a 0x13ca017c43304da 0x111c0bb80df06f2 0x115c17c81af00a2) (w 0x60c01985350022 0x1840178181030e 0x159c2b58573016a 0x13b4136848508aa))) (q (q (w 0xea418684330922 0xda008c1590076 0xbe10680f70d2e 0x1e843d1800d09e5) (w 0xbc006c43304da 0xcca01bc36b0752 0x23415885410286 0x4401b85730a96)) (w 0xde01e85508023 0xdc001819f0199 0x10cc136808d0a82 0x6f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2031847),(1,14698537099),(2,8486470661086244921458),(3,4888642615820016456493219292733554),(6,14630674538),(8,131957167800435),(9,16644923623),(10,1121530463406276722),(11,14161666199),(12,3925385811234110552867061989478300982734168143),(13,1058472920454709362),(14,1085496717980836020),(15,1785943),(17,75263048690874751508447377),(18,128657491869793),(19,75264524660127114852950131),(20,113260167823382),(21,124523787147847334783213616),(22,7505108117011849831872943969165362),(23,1080993118353580239),(24,7933032308978427805810),(25,1414193512026939441),(26,4766913492551980769938953982369806),(27,15772377295),(28,127008627081313),(29,248),(31,71032878418063696914694167),(32,4206321569051259297814),(33,9187564043225643221106),(35,93702303075705712296689704),(37,15034171598),(38,62127708692486),(39,93695994230652721111842822),(42,1040451924674601105),(43,118211392749703),(44,712760),(45,170432020537382),(46,9187519003931036016754),(47,9187564043225978822771),(48,21475762217),(49,75264524642109967228846195),(50,7932617927781843263514),(51,127008090284239),(52,990912329042026643),(53,124259512541298),(54,1121523315238363340),(55,155187536831861273834486348403394402705414),(56,995415378846400626),(57,1058472921126355058),(59,73752592536779443454320793),(61,62124151939087),(62,7583948815),(63,986407080079597715),(64,131956093861985),(65,132503232192684),(69,986341650614378518),(70,29),(72,1414189110893363245),(74,7583948822),(75,896304860460459356844118745128),(76,19193782279),(77,119309428228264),(78,109412214411677167583551544),(81,458800),(84,129208119345175),(86,616566986015761324875904663667),(89,93695994230671415091544113),(91,75264524660118318289657970),(92,1040445319886340118),(93,1121528813870252199),(94,198180374843572230),(97,616563963406010338278819594355),(98,75263712913272993232273522),(100,8855495625552529277082),(103,9187518998432672448654),(104,75264118759691102709203144),(106,1121513417552896114),(109,63228428869711),(112,8338860649461973041266),(113,136904701657257),(115,1441288229865005116),(118,1058472920723660914),(122,1121523315976634537),(126,458774),(128,7718322258),(141,1121520566324584562),(144,1121528813870252205),(149,132506923425997),(151,616562451916671906465533198450),(168,72544072590571531473723507),(170,129207784562827),(176,9187564043223495475315),(178,61146921975063847792725458119500890152),(180,63779392602162),(182,1121523865060966552),(185,7505377954691264233172928878288940),(203,136901614207129),(206,72846267147486191104483442),(212,7717863450),(213,53329669627926),(237,127007486197895),(252,1058472920589369458),(257,132506923581613),(259,9187514494833447780466),(261,11585951457403116118095),(263,19194921047),(272,1121523315372531878),(274,4094099481),(288,9187537018878160076914),(307,416),(310,3547423),(328,120410819158130),(335,8117553800061971415155),(347,1085495068377948360),(355,745497),(374,968391028141899890),(390,413),(394,9187564045425672847533),(405,986406529787338887),(412,136905372598441),(430,62128917250127),(435,129208120270962),(437,15436898419),(438,15705333875),(444,26105569286),(451,127008761372807),(456,10537345040),(461,9187564043225575850098),(469,1121528813870227632),(477,1058470171139219629),(487,1058458625931321514),(495,136903225057395),(511,1121525515335147634),(520,112443752355270242096021554),(521,136905641074802),(522,136905640812658),(524,134704402956403),(527,1121528812863561843),(537,432),(545,8486466158039661658246),(552,1035951616198672408),(554,3547451),(555,491568),(561,1121530462063755417),(562,1008923428546789520),(566,7504788693721075031186426613301288),(569,19193847834),(576,491576),(578,3547447),(581,1121515066619011186),(582,129207784136843),(588,1058466322848104590),(590,9187564043225643245683),(594,180238),(595,3514703),(602,1121523865061326963),(606,1017933926604423282),(614,170430141235250),(620,1058473471284658290),(622,420),(624,3416427),(625,428),(631,3449203),(633,213014),(641,3449191),(642,9187564043225978830963),(656,71032915275520298536501362),(657,1121528813870317752),(686,21475328025),(701,14832836817),(707,1058459725644046478),(709,1121525515335049330),(712,1585329197751664657),(717,8670987648570161209459),(751,8486488679886492393677),(756,1278013),(758,1121528814071316649),(763,132505379938511),(767,13355960682153647882282),(769,1058466323049865370),(800,1121520016703504534),(808,127008761307271),(812,19193847822),(833,1121528814205984976),(843,1080993118353596618),(850,1121523315976626377),(857,1085496717980950733),(860,1080993118353195178),(870,1085496168560664777),(873,1121528814004502732),(874,136903762043084),(875,1121523315976560841),(876,8560329705974532849870),(877,136903761952921),(886,130306826453197),(887,986402131404865678),(917,120960977551507),(923,1008925627971797049),(937,1121528813870399654),(941,1121528814205984944),(961,1121530463808970936),(962,1121530462734844057),(965,9187564032779745624237),(976,19194920974),(977,1785883)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2332754,get4 s2332754 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2332754 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x149429a85870061 0x1ec163855100f2 0x156c107804509e6 0x442b987a10f46) (w 0xdc01ec43304da 0x152c00c835c80a3 0xea42b3856b0ae6 0x138c253830d0992)) (q (w 0x44028804b0612 0xc6c02280348033 0xd610684990c06 0xfc2b980950a95) (w 0x4600c8011006e 0x1e842a580990099 0x10cc136803d0ae6 0xdc00640118022))) (q (q (w 0xc429a40198752 0x13cc2a882c700f2 0xdc3d1820f0ab6 0x44095843304da) (w 0x1b4c21840198032 0x722018c6db01aa 0xde36a841f01a2 0xf62a580db0acd)) (q (w 0xdac35980370aa2 0xde00880190076 0xdc006c3a90019 0xb60cb802c806f) (w 0x312026c0190a95 0x102002c007000a 0x1544003c56b0112 0x13418480050083)))) (q (q (q (w 0xdc01d80110032 0x61c112855c800b 0xde18684910a6a 0x1600c804b000a) (w 0x1374277802d006d 0x1214105402d82b2 0xb42a8843308aa 0x6401d83a90a96)) (q (w 0xb6008836b0406 0x1c4196803f0051 0xbc4103819d016e 0xc24003804c807f) (w 0x14016803f0aa2 0x83c01d80110032 0x10cc136803f0aa2 0xb400880050032))) (q (q (w 0x2cc05140058076 0x56421984850902 0x460098004800f 0x3d2009c187000d) (w 0x11b200cc39f0db2 0x68c0d78007030a 0x141b783a902b2 0x13bc2198455083a)) (q (w 0x3640af801109ba 0x4435c810301c6 0x1234004402d800a 0x17c36a80ad00d2) (w 0x9c1c080630042 0x4401683970ea6 0xe1c0044021800a 0x32434b872b091a))))) (q (q (q (q (w 0x8435982090b36 0xa0418e4021800a 0x5640d483fd013e 0x40c016c4dd09de) (w 0xb201fc20d077a 0xb61b08103076a 0xf2026c6d50185 0x15441eb8361007e)) (q (w 0x440028021009a 0xf7c0a5827e807b 0xc5a01fc6830eb6 0x882028c49d0a0a) (w 0xa7c15b857b0176 0xe5c01f83b100a2 0x4401e804d004e 0xef2013c021000a))) (q (q (w 0x9c1048021005a 0x1bb41408100805b 0x9c0108361005a 0xac2b94021801a) (w 0x1c22a80330ace 0x9e18684330a96 0x22405881ab0a81 0x15440ac8567006a)) (q (w 0xf3c0ed806d0012 0x440028003041a 0x3600680210216 0xdbc20e83a9004d) (w 0x9e0028011001a 0x12d420c809b0f05 0x48418a814d08ca 0x440068027072e)))) (q (q (q (w 0x8406980d7000a 0xdbc0098534801b 0x11540194013818e 0x17a4219800708ae) (w 0x141b783a90026 0xeec0e4400d801a 0x38400d811b025e 0x162c32881550012)) (q (w 0x441b386d7005e 0x151a009c005001a 0xe4252856100fa 0x1400680130152) (w 0x31c05480288027 0x7241ce816d0196 0x6412082090a42 0x1cc076805d005e))) (q (q (w 0x1400883670026 0x7b40214013801a 0x7420981f90392 0xe5c1ff801509b2) (w 0x4400683670026 0x1b541674005800a 0x15c0ec832b002e 0xdc17c807e801b)) (q (w 0xc01d800d0012 0x7f408285fe801b 0x3c22180bd009e 0x11cc02d80450156) (w 0x121413680890cb2 0x154413384e10866 0x15cc2b780610023 0x1042009c30d0922)))))) (q (q (q (q (q (w 0x13c0c184f706c6 0x11cc26683790156 0x10cc242826d0112 0x15bc26e84ef02b2) (w 0x540058012802b 0x1074002800d0aa2 0x2042b3400d8076 0x1e8c032400d801a)) (q (w 0x2c00a40138ad6 0x18400985510022 0xc34248856f0ae6 0x3401d841d000a) (w 0x1142006c00d0096 0x460038187011a 0x118c09e80470aa1 0x39c22b81810306))) (q (q (w 0x31c06585e90902 0x184219848504da 0x103401b830d0922 0x1374277836307f2) (w 0x34008857302b2 0x13a006c0050ade 0x11cc007c0ab001e 0x4602d80890cb2)) (q (w 0x14c402985910a31 0x54406782d90e6e 0x159a009c6a500ce 0x154200ac00d0072) (w 0x5400980118022 0x9b418684c906da 0x61c0028433090a 0x34000836f000e)))) (q (q (q (w 0x129400784f28027 0x10cc242815902fe 0x5a4140864100f2 0x56429a8785081a) (w 0x4400381870302 0x341b780010026 0x6219848504da 0x1da006c2f900cd)) (q (w 0x104c19782ff0522 0x1ec1c8400f80aa 0x403587a30f42 0x15cc219826d06d2) (w 0x1401b808d0a82 0x149403a80228023 0x2c024800901c2 0xb6c102806f0392))) (q (q (w 0xc04584bd0dde 0x83c0228181013e 0x1964044805908e6 0x401d80110aa2) (w 0x15bc219826d06d2 0x2342a085730ad6 0x102001c005006e 0x262a5830900d6)) (q (w 0xda400080030096 0x59422b4003800a 0xb74292814304c2 0x83c05c8183001e) (w 0x15042a8808900b2 0xe40468037001a 0xdbc01d841d0002 0x10cc13684ed0006))))) (q (q (q (q (w 0x15cc186849100c2 0x31c2a040018ace 0xdc000808d0007 0x25c04881728003) (w 0x140c219845506c6 0x13bc0ac826709c2 0x2e2b5818509ba 0x99c270809d000d)) (q (w 0xf6401d841d0016 0x2e002856f0002 0x7a006c1470f15 0x105423185510bbe) (w 0x122c00680d8801f 0xbb417c80250bee 0x154403c85ed00d6 0x28c02c80fd0272))) (q (q (w 0x4005800506d2 0x3400780d88023 0x35401882650672 0x92006c00b0002) (w 0x440c0800d0012 0x141b48567006e 0xda004c03b0016 0xe004808d0006)) (q (w 0x1c0c0812d02c1 0x141b6875306de 0x1e01d80030002 0x1542004c1470105) (w 0x28c09c839b00b2 0x1c01d80030002 0x72400483aa8017 0x1e0c3668413082a)))) (q (w 0x1400581810a46 0x1c00180010076 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h55 h59 h61 h62 h80 h95 h97 h125 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u87 := (R (R (R Z4033 u23 23) u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u27 := (R (R (R Z4049 u62 62) u91 91) u126 126)
  have u29 := (R (R (R Z4064 u62 62) u93 93) u126 126)
  have u32 := (R (R (R Z4078 u62 62) u96 96) u126 126)
  have good : Claims4 f s2332754 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1868,Z2948,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u15 Z519 15),Z2064,Z3575,(R u15 Z519 15)⟩,⟨(R u82 Z1011 82),Z2266,Z3860,(R u82 Z1011 82)⟩,⟨Z1394,(R (R Z2641 u119 119) u123 123),Z1394,Z1394⟩⟩,⟨⟨(R u65 Z130 65),(R u34 Z1911 34),(R Z3093 u59 59),(R u65 Z130 65)⟩,⟨(R u29 (R u15 Z621 15) 29),(R Z2115 u97 97),Z3682,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1115 82),Z2330,Z3909,(R u82 Z1115 82)⟩,⟨(R (R u29 Z1468 29) u31 31),Z2690,(R (R u29 Z1468 29) u31 31),(R (R u29 Z1468 29) u31 31)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1979 u55 55),Z3317,(R Z296 u66 66)⟩,⟨(R (R (R u15 Z748 15) u16 16) u31 31),(R Z2191 u59 59),Z3741,(R (R (R u15 Z748 15) u16 16) u31 31)⟩,⟨(R u32 Z1200 32),(R u63 Z2390 63),(R (R Z3960 u62 62) u126 126),(R u32 Z1200 32)⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2753,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩,⟨⟨(R u80 Z399 80),Z2031,Z3464,(R u80 Z399 80)⟩,⟨(R (R Z940 u17 17) u23 23),Z2233,Z3803,(R (R Z940 u17 17) u23 23)⟩,⟨(R u18 Z1299 18),Z2488,Z4137,(R u18 Z1299 18)⟩,⟨(R Z1795 u97 97),(R Z2883 u55 55),(R Z1795 u97 97),(R Z1795 u97 97)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1886,(R (R Z2961 u123 123) u125 125),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u27 (R u15 Z531 15) 27),(R Z2088 u33 33),Z3591,(R u27 (R u15 Z531 15) 27)⟩,⟨(R (R Z1046 u17 17) u23 23),Z2276,Z3875,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 (R u27 Z1401 27) 32),Z2647,(R u32 (R u27 Z1401 27) 32),(R u32 (R u27 Z1401 27) 32)⟩⟩,⟨⟨(R Z191 u66 66),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),(R Z191 u66 66)⟩,⟨(R u15 Z631 15),(R u34 Z2125 34),Z3688,(R u15 Z631 15)⟩,⟨(R u95 (R u87 Z1157 87) 95),Z2356,Z3930,(R u95 (R u87 Z1157 87) 95)⟩,⟨(R (R (R u29 Z1473 29) u31 31) u61 61),Z2700,(R (R (R u29 Z1473 29) u31 31) u61 61),(R (R (R u29 Z1473 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z305 15),Z1985,Z3325,(R u15 Z305 15)⟩,⟨(R u80 Z818 80),Z2198,Z3758,(R u80 Z818 80)⟩,⟨(R u87 Z1215 87),(R u63 (R u15 Z2398 15) 63),Z4112,(R u87 Z1215 87)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2779 u50 50) u62 62),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩,⟨⟨(R u65 Z443 65),Z2042,Z3489,(R u65 Z443 65)⟩,⟨(R u18 Z971 18),Z2250,Z3817,(R u18 Z971 18)⟩,⟨(R u82 Z1322 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4156,(R u82 Z1322 82)⟩,⟨(R u34 Z1802 34),Z2904,(R u34 Z1802 34),(R u34 Z1802 34)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1894,(R (R Z2991 u50 50) u62 62),(R u1 Z101 1)⟩,⟨(R (R Z561 u79 79) u91 91),Z2096,Z3614,(R (R Z561 u79 79) u91 91)⟩,⟨(R u18 Z1081 18),(R Z2302 u61 61),Z3883,(R u18 Z1081 18)⟩,⟨(R u32 Z1412 32),(R Z2670 u50 50),(R u32 Z1412 32),(R u32 Z1412 32)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),(R u1 Z207 1)⟩,⟨Z651,(R u98 Z2148 98),Z3718,Z651⟩,⟨(R u95 (R u87 Z1166 87) 95),Z2364,Z3936,(R u95 (R u87 Z1166 87) 95)⟩,⟨(R u32 (R u29 Z1503 29) 32),Z2732,(R u32 (R u29 Z1503 29) 32),(R u32 (R u29 Z1503 29) 32)⟩⟩,⟨⟨(R Z323 u23 23),(R (R Z2009 u111 111) u119 119),Z3335,(R Z323 u23 23)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2219 u111 111) u123 123),Z3773,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1234 u96 96),Z2435,(R (R Z4123 u62 62) u126 126),(R Z1234 u96 96)⟩,⟨Z1777,Z2795,Z1777,Z1777⟩⟩,⟨⟨(R u65 Z450 65),Z2046,Z3496,(R u65 Z450 65)⟩,⟨(R u18 Z985 18),Z2255,Z3830,(R u18 Z985 18)⟩,⟨(R u82 Z1334 82),Z2597,Z4163,(R u82 Z1334 82)⟩,⟨(R u98 Z1828 98),(R (R Z2910 u119 119) u128 128),(R u98 Z1828 98),(R u98 Z1828 98)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1903 u97 97),(R (R Z3016 u114 114) u126 126),(R u65 Z126 65)⟩,⟨(R u80 Z603 80),Z2106,Z3635,(R u80 Z603 80)⟩,⟨(R u18 Z1094 18),(R (R Z2325 u111 111) u125 125),Z3895,(R u18 Z1094 18)⟩,⟨(R (R Z1441 u91 91) u96 96),Z2679,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩⟩,⟨⟨(R u65 Z233 65),Z1955,(R u63 (R u32 Z3271 32) 63),(R u65 Z233 65)⟩,⟨Z671,(R u98 Z2157 98),Z3724,Z671⟩,⟨Z1182,(R Z2380 u126 126),Z3951,Z1182⟩,⟨(R u32 Z1617 32),(R (R Z2748 u119 119) u125 125),(R u32 Z1617 32),(R u32 Z1617 32)⟩⟩,⟨⟨Z353,Z2016,Z3385,Z353⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2223,Z3791,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R Z2460 u16 16),Z4131,(R u29 (R u27 Z1248 27) 29)⟩,⟨Z1790,Z2859,Z1790,Z1790⟩⟩,⟨⟨Z512,Z2054,Z3524,Z512⟩,⟨(R u82 Z1007 82),Z2259,Z3847,(R u82 Z1007 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2620 u55 55) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R (R u27 Z1363 27) u31 31) u59 59)⟩,⟨(R u98 Z1839 98),(R (R Z2934 u59 59) u61 61),(R u98 Z1839 98),(R u98 Z1839 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1877 u33 33),Z2958,(R u65 Z24 65)⟩,⟨(R u27 Z522 27),Z2076,Z3578,(R u27 Z522 27)⟩,⟨Z1023,Z2267,Z3861,Z1023⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z2642 u119 119) u123 123),(R u32 (R u27 Z1395 27) 32),(R u32 (R u27 Z1395 27) 32)⟩⟩,⟨⟨Z185,(R u34 Z1916 34),(R Z3094 u59 59),Z185⟩,⟨(R u15 Z622 15),(R Z2116 u97 97),Z3683,(R u15 Z622 15)⟩,⟨(R u82 Z1120 82),Z2331,Z3916,(R u82 Z1120 82)⟩,⟨(R (R (R u29 Z1469 29) u31 31) u61 61),Z2691,(R (R (R u29 Z1469 29) u31 31) u61 61),(R (R (R u29 Z1469 29) u31 31) u61 61)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1982 u55 55),Z3318,(R Z298 u66 66)⟩,⟨(R (R (R u15 Z749 15) u16 16) u31 31),(R Z2193 u59 59),Z3745,(R (R (R u15 Z749 15) u16 16) u31 31)⟩,⟨(R u32 Z1202 32),(R u63 (R u15 Z2392 15) 63),Z4103,(R u32 Z1202 32)⟩,⟨(R u98 Z1735 98),Z2756,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩,⟨⟨Z402,Z2039,Z3465,Z402⟩,⟨(R u87 Z950 87),Z2235,Z3806,(R u87 Z950 87)⟩,⟨(R u18 Z1306 18),Z2499,Z4138,(R u18 Z1306 18)⟩,⟨(R Z1796 u97 97),(R Z2884 u55 55),(R Z1796 u97 97),(R Z1796 u97 97)⟩⟩⟩,⟨⟨⟨Z88,Z1887,(R (R Z2964 u123 123) u125 125),Z88⟩,⟨Z542,(R Z2089 u33 33),Z3595,Z542⟩,⟨(R u87 Z1053 87),(R Z2297 u61 61),Z3880,(R u87 Z1053 87)⟩,⟨(R u27 Z1404 27),Z2652,(R u27 Z1404 27),(R u27 Z1404 27)⟩⟩,⟨⟨Z194,(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),Z194⟩,⟨(R u29 (R u15 Z632 15) 29),(R u34 Z2128 34),Z3703,(R u29 (R u15 Z632 15) 29)⟩,⟨(R u87 Z1158 87),Z2357,Z3931,(R u87 Z1158 87)⟩,⟨Z1500,(R (R Z2721 u55 55) u61 61),Z1500,Z1500⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z2005 u111 111) u119 119),Z3327,(R u15 Z309 15)⟩,⟨(R u80 Z821 80),Z2200,Z3762,(R u80 Z821 80)⟩,⟨(R u87 Z1218 87),(R u63 Z2399 63),(R (R Z4113 u62 62) u126 126),(R u87 Z1218 87)⟩,⟨Z1746,Z2782,Z1746,Z1746⟩⟩,⟨⟨(R u65 Z446 65),Z2043,Z3491,(R u65 Z446 65)⟩,⟨(R u18 Z972 18),Z2252,Z3823,(R u18 Z972 18)⟩,⟨(R u82 Z1323 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z4157 u62 62) u126 126),(R u82 Z1323 82)⟩,⟨(R u34 Z1813 34),(R (R Z2906 u119 119) u128 128),(R u34 Z1813 34),(R u34 Z1813 34)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1898,Z2994,(R u1 Z102 1)⟩,⟨(R (R Z563 u79 79) u91 91),Z2100,Z3619,(R (R Z563 u79 79) u91 91)⟩,⟨(R u18 Z1083 18),Z2307,Z3884,(R u18 Z1083 18)⟩,⟨(R u32 Z1413 32),(R Z2671 u50 50),(R u32 Z1413 32),(R u32 Z1413 32)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1943 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R u1 Z211 1)⟩,⟨Z653,(R u98 Z2151 98),Z3719,Z653⟩,⟨(R u87 Z1167 87),Z2368,Z3938,(R u87 Z1167 87)⟩,⟨(R (R (R Z1548 u93 93) u96 96) u126 126),Z2736,(R (R (R Z1548 u93 93) u96 96) u126 126),(R (R (R Z1548 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z2010 u111 111) u119 119),Z3337,(R u87 Z336 87)⟩,⟨(R u82 Z906 82),(R Z2220 u123 123),Z3786,(R u82 Z906 82)⟩,⟨Z1235,Z2446,Z4124,Z1235⟩,⟨Z1778,(R (R Z2800 u114 114) u126 126),Z1778,Z1778⟩⟩,⟨⟨(R u65 Z452 65),Z2047,Z3498,(R u65 Z452 65)⟩,⟨(R u82 Z997 82),Z2256,Z3835,(R u82 Z997 82)⟩,⟨(R u27 Z1343 27),(R (R Z2615 u55 55) u59 59),(R (R Z4164 u62 62) u126 126),(R u27 Z1343 27)⟩,⟨(R u98 Z1829 98),Z2912,(R u98 Z1829 98),(R u98 Z1829 98)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1905,(R (R Z3017 u114 114) u126 126),(R u65 Z127 65)⟩,⟨(R u80 Z610 80),Z2109,Z3641,(R u80 Z610 80)⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3896,(R u82 Z1103 82)⟩,⟨(R u29 Z1452 29),Z2680,(R u29 Z1452 29),(R u29 Z1452 29)⟩⟩,⟨⟨(R u65 Z237 65),Z1958,(R u63 Z3272 63),(R u65 Z237 65)⟩,⟨Z722,(R u98 Z2160 98),Z3733,Z722⟩,⟨(R u32 Z1196 32),(R Z2381 u126 126),Z3952,(R u32 Z1196 32)⟩,⟨(R u32 (R (R Z1629 u16 16) u31 31) 32),(R Z2749 u119 119),(R u32 (R (R Z1629 u16 16) u31 31) 32),(R u32 (R (R Z1629 u16 16) u31 31) 32)⟩⟩,⟨⟨(R u80 Z387 80),Z2019,Z3460,(R u80 Z387 80)⟩,⟨Z917,Z2224,Z3792,Z917⟩,⟨(R u29 Z1254 29),(R u80 Z2474 80),(R (R Z4132 u62 62) u126 126),(R u29 Z1254 29)⟩,⟨Z1791,Z2878,Z1791,Z1791⟩⟩,⟨⟨(R u15 Z513 15),Z2056,Z3546,(R u15 Z513 15)⟩,⟨(R u82 Z1008 82),Z2261,Z3849,(R u82 Z1008 82)⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),Z2623,(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩,⟨Z1850,(R (R Z2935 u59 59) u61 61),Z1850,Z1850⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1880,(R (R Z2959 u123 123) u125 125),(R u65 Z25 65)⟩,⟨(R u27 (R u15 Z524 15) 27),Z2080,Z3579,(R u27 (R u15 Z524 15) 27)⟩,⟨(R u29 Z1032 29),Z2268,Z3866,(R u29 Z1032 29)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R Z2645 u119 119) u123 123),(R u32 (R u27 Z1399 27) 32),(R u32 (R u27 Z1399 27) 32)⟩⟩,⟨⟨(R Z188 u66 66),(R u34 Z1917 34),(R Z3096 u59 59),(R Z188 u66 66)⟩,⟨(R u29 Z628 29),(R u34 Z2119 34),Z3684,(R u29 Z628 29)⟩,⟨Z1126,Z2333,(R (R Z3917 u62 62) u126 126),Z1126⟩,⟨(R (R (R u29 Z1470 29) u31 31) u61 61),(R Z2696 u114 114),(R (R (R u29 Z1470 29) u31 31) u61 61),(R (R (R u29 Z1470 29) u31 31) u61 61)⟩⟩,⟨⟨Z300,(R Z1983 u55 55),Z3321,Z300⟩,⟨(R u80 Z814 80),(R Z2195 u59 59),Z3749,(R u80 Z814 80)⟩,⟨(R Z1205 u23 23),(R u63 Z2394 63),Z4104,(R Z1205 u23 23)⟩,⟨(R u98 Z1736 98),Z2769,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩,⟨⟨(R u1 Z421 1),Z2040,Z3467,(R u1 Z421 1)⟩,⟨(R u87 Z962 87),Z2240,Z3810,(R u87 Z962 87)⟩,⟨(R u82 Z1316 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z4139,(R u82 Z1316 82)⟩,⟨(R u34 Z1800 34),Z2897,(R u34 Z1800 34),(R u34 Z1800 34)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1892,Z2965,(R u1 Z99 1)⟩,⟨Z547,Z2091,Z3596,Z547⟩,⟨(R u87 Z1065 87),(R Z2299 u61 61),Z3881,(R u87 Z1065 87)⟩,⟨(R u32 Z1406 32),Z2654,(R u32 Z1406 32),(R u32 Z1406 32)⟩⟩,⟨⟨(R u1 Z205 1),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),(R u1 Z205 1)⟩,⟨(R u15 Z633 15),(R u34 Z2131 34),Z3706,(R u15 Z633 15)⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2359,Z3934,(R u95 (R u87 Z1160 87) 95)⟩,⟨(R u32 (R u29 Z1501 29) 32),(R (R Z2722 u55 55) u61 61),(R u32 (R u29 Z1501 29) 32),(R u32 (R u29 Z1501 29) 32)⟩⟩,⟨⟨(R u15 Z315 15),(R Z2006 u111 111),Z3328,(R u15 Z315 15)⟩,⟨(R (R u80 (R Z824 u79 79) 80) u96 96),Z2211,Z3763,(R (R u80 (R Z824 u79 79) 80) u96 96)⟩,⟨Z1224,(R u63 (R u15 Z2401 15) 63),Z4114,Z1224⟩,⟨Z1763,Z2783,Z1763,Z1763⟩⟩,⟨⟨(R u65 Z447 65),Z2044,Z3493,(R u65 Z447 65)⟩,⟨(R u18 Z981 18),Z2253,Z3826,(R u18 Z981 18)⟩,⟨(R u82 Z1328 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4160,(R u82 Z1328 82)⟩,⟨(R u98 Z1826 98),(R (R Z2907 u119 119) u128 128),(R u98 Z1826 98),(R u98 Z1826 98)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z1900 u97 97),Z2995,(R u65 Z118 65)⟩,⟨(R (R Z564 u79 79) u91 91),Z2102,Z3620,(R (R Z564 u79 79) u91 91)⟩,⟨(R u18 Z1087 18),Z2320,Z3885,(R u18 Z1087 18)⟩,⟨Z1436,(R Z2673 u50 50),Z1436,Z1436⟩⟩,⟨⟨(R u65 Z225 65),(R u98 Z1948 98),(R u63 Z3269 63),(R u65 Z225 65)⟩,⟨(R (R Z665 u79 79) u93 93),(R u98 Z2152 98),Z3721,(R (R Z665 u79 79) u93 93)⟩,⟨(R u95 (R u87 Z1172 87) 95),Z2370,(R (R Z3939 u62 62) u126 126),(R u95 (R u87 Z1172 87) 95)⟩,⟨(R (R (R Z1549 u93 93) u96 96) u126 126),Z2745,(R (R (R Z1549 u93 93) u96 96) u126 126),(R (R (R Z1549 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u87 Z342 87),Z2011,Z3339,(R u87 Z342 87)⟩,⟨(R u82 Z907 82),(R (R Z2221 u111 111) u123 123),Z3787,(R u82 Z907 82)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R Z2458 u16 16),Z4127,(R u29 (R u27 Z1236 27) 29)⟩,⟨Z1780,(R (R Z2804 u114 114) u126 126),Z1780,Z1780⟩⟩,⟨⟨Z486,Z2051,Z3505,Z486⟩,⟨(R u82 Z998 82),Z2257,Z3837,(R u82 Z998 82)⟩,⟨(R u27 Z1344 27),(R (R Z2616 u55 55) u59 59),(R (R Z4166 u62 62) u126 126),(R u27 Z1344 27)⟩,⟨(R u98 Z1836 98),Z2922,(R u98 Z1836 98),(R u98 Z1836 98)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u34 Z1906 34),Z3071,(R u65 Z128 65)⟩,⟨Z615,(R Z2112 u97 97),Z3661,Z615⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3907,(R u82 Z1109 82)⟩,⟨(R u29 Z1453 29),Z2681,(R u29 Z1453 29),(R u29 Z1453 29)⟩⟩,⟨⟨(R u65 Z238 65),Z1962,(R u63 (R u32 Z3273 32) 63),(R u65 Z238 65)⟩,⟨(R u15 Z735 15),(R u98 Z2163 98),Z3735,(R u15 Z735 15)⟩,⟨(R u32 Z1197 32),(R u63 Z2385 63),Z3955,(R u32 Z1197 32)⟩,⟨(R u32 (R (R Z1630 u16 16) u31 31) 32),(R (R Z2750 u119 119) u125 125),(R u32 (R (R Z1630 u16 16) u31 31) 32),(R u32 (R (R Z1630 u16 16) u31 31) 32)⟩⟩,⟨⟨(R u80 Z393 80),Z2020,Z3462,(R u80 Z393 80)⟩,⟨(R u27 Z926 27),Z2228,Z3794,(R u27 Z926 27)⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R u80 Z2476 80),Z4135,(R (R (R Z1282 u81 81) u91 91) u93 93)⟩,⟨Z1792,(R Z2880 u55 55),Z1792,Z1792⟩⟩,⟨⟨(R u15 Z517 15),Z2057,Z3572,(R u15 Z517 15)⟩,⟨(R u82 Z1009 82),Z2262,Z3854,(R u82 Z1009 82)⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2630,(R (R (R u27 Z1366 27) u31 31) u59 59),(R (R (R u27 Z1366 27) u31 31) u59 59)⟩,⟨Z1852,(R (R Z2938 u59 59) u61 61),Z1852,Z1852⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1881,(R (R Z2960 u123 123) u125 125),(R u65 Z28 65)⟩,⟨(R u27 (R u15 Z529 15) 27),(R Z2086 u33 33),Z3589,(R u27 (R u15 Z529 15) 27)⟩,⟨(R u29 Z1043 29),Z2269,Z3868,(R u29 Z1043 29)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R (R Z2646 u119 119) u123 123),(R u32 (R u27 Z1400 27) 32),(R u32 (R u27 Z1400 27) 32)⟩⟩,⟨⟨(R Z190 u66 66),(R u34 Z1922 34),Z3111,(R Z190 u66 66)⟩,⟨(R u29 (R u15 Z630 15) 29),(R u34 Z2122 34),Z3686,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u87 Z1156 87),(R Z2354 u62 62),Z3929,(R u87 Z1156 87)⟩,⟨(R (R (R u29 Z1471 29) u31 31) u61 61),(R Z2699 u114 114),(R (R (R u29 Z1471 29) u31 31) u61 61),(R (R (R u29 Z1471 29) u31 31) u61 61)⟩⟩,⟨⟨(R u15 Z302 15),(R Z1984 u55 55),Z3323,(R u15 Z302 15)⟩,⟨(R u80 Z816 80),(R Z2196 u59 59),Z3756,(R u80 Z816 80)⟩,⟨(R u87 Z1212 87),(R u63 Z2396 63),Z4105,(R u87 Z1212 87)⟩,⟨(R u98 Z1739 98),(R (R Z2778 u50 50) u62 62),(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩,⟨⟨(R u1 Z424 1),Z2041,Z3488,(R u1 Z424 1)⟩,⟨(R (R Z967 u81 81) u91 91),Z2242,Z3813,(R (R Z967 u81 81) u91 91)⟩,⟨(R u82 Z1319 82),Z2525,(R (R Z4140 u62 62) u126 126),(R u82 Z1319 82)⟩,⟨(R u34 Z1801 34),Z2901,(R u34 Z1801 34),(R u34 Z1801 34)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z1893,Z2969,(R u1 Z100 1)⟩,⟨(R (R Z559 u79 79) u91 91),Z2093,Z3613,(R (R Z559 u79 79) u91 91)⟩,⟨(R u18 Z1077 18),(R Z2300 u61 61),Z3882,(R u18 Z1077 18)⟩,⟨(R u32 Z1407 32),Z2656,(R u32 Z1407 32),(R u32 Z1407 32)⟩⟩,⟨⟨(R u1 Z206 1),(R u98 Z1938 98),(R Z3121 u123 123),(R u1 Z206 1)⟩,⟨(R u29 (R u15 Z634 15) 29),(R u98 Z2145 98),Z3716,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2362,Z3935,(R u95 (R u87 Z1163 87) 95)⟩,⟨(R u32 (R u29 Z1502 29) 32),(R (R Z2726 u55 55) u61 61),(R u32 (R u29 Z1502 29) 32),(R u32 (R u29 Z1502 29) 32)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z2008 u111 111) u119 119),Z3333,(R u15 Z318 15)⟩,⟨(R (R u80 (R Z828 u79 79) 80) u96 96),(R (R Z2217 u111 111) u123 123),Z3765,(R (R u80 (R Z828 u79 79) 80) u96 96)⟩,⟨Z1227,(R u63 (R u15 Z2402 15) 63),Z4115,Z1227⟩,⟨Z1764,Z2789,Z1764,Z1764⟩⟩,⟨⟨(R u65 Z449 65),Z2045,Z3495,(R u65 Z449 65)⟩,⟨(R u18 Z983 18),Z2254,Z3829,(R u18 Z983 18)⟩,⟨(R u82 Z1329 82),Z2594,(R (R Z4161 u62 62) u126 126),(R u82 Z1329 82)⟩,⟨(R u98 Z1827 98),(R (R Z2909 u119 119) u128 128),(R u98 Z1827 98),(R u98 Z1827 98)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1901 u97 97),Z3007,(R u65 Z125 65)⟩,⟨(R u80 Z597 80),Z2103,Z3632,(R u80 Z597 80)⟩,⟨(R u18 Z1089 18),(R (R Z2323 u111 111) u125 125),Z3886,(R u18 Z1089 18)⟩,⟨Z1440,Z2678,Z1440,Z1440⟩⟩,⟨⟨(R u65 Z232 65),(R u98 Z1950 98),(R u63 Z3270 63),(R u65 Z232 65)⟩,⟨(R (R Z670 u79 79) u93 93),(R u98 Z2154 98),Z3722,(R (R Z670 u79 79) u93 93)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2376 u126 126),Z3949,(R (R u87 Z1178 87) u119 119)⟩,⟨(R (R (R Z1550 u93 93) u96 96) u126 126),(R (R Z2747 u119 119) u125 125),(R (R (R Z1550 u93 93) u96 96) u126 126),(R (R (R Z1550 u93 93) u96 96) u126 126)⟩⟩,⟨⟨(R u87 Z345 87),Z2013,Z3341,(R u87 Z345 87)⟩,⟨(R u82 Z910 82),(R (R Z2222 u111 111) u123 123),Z3789,(R u82 Z910 82)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R Z2459 u16 16),Z4129,(R u29 (R u27 Z1247 27) 29)⟩,⟨Z1789,(R (R Z2805 u114 114) u126 126),Z1789,Z1789⟩⟩,⟨⟨Z498,Z2053,Z3521,Z498⟩,⟨(R u82 Z1000 82),Z2258,Z3842,(R u82 Z1000 82)⟩,⟨(R u27 Z1349 27),(R (R Z2619 u55 55) u59 59),(R (R Z4167 u62 62) u126 126),(R u27 Z1349 27)⟩,⟨(R u98 Z1837 98),(R (R Z2933 u59 59) u61 61),(R u98 Z1837 98),(R u98 Z1837 98)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u34 Z1910 34),Z3091,(R u65 Z129 65)⟩,⟨Z618,(R Z2114 u97 97),Z3680,Z618⟩,⟨(R u82 Z1113 82),Z2329,Z3908,(R u82 Z1113 82)⟩,⟨(R u29 Z1464 29),Z2682,(R u29 Z1464 29),(R u29 Z1464 29)⟩⟩,⟨⟨(R u65 Z239 65),Z1965,(R u63 (R u32 Z3274 32) 63),(R u65 Z239 65)⟩,⟨(R (R (R u15 Z747 15) u16 16) u31 31),Z2166,Z3739,(R (R (R u15 Z747 15) u16 16) u31 31)⟩,⟨(R u32 Z1199 32),(R u63 Z2388 63),Z3959,(R u32 Z1199 32)⟩,⟨(R u32 (R (R Z1631 u16 16) u31 31) 32),(R (R Z2752 u119 119) u125 125),(R u32 (R (R Z1631 u16 16) u31 31) 32),(R u32 (R (R Z1631 u16 16) u31 31) 32)⟩⟩,⟨⟨(R u80 Z394 80),Z2021,Z3463,(R u80 Z394 80)⟩,⟨(R u27 Z937 27),Z2229,Z3800,(R u27 Z937 27)⟩,⟨Z1288,(R (R Z2482 u111 111) u128 128),Z4136,Z1288⟩,⟨(R Z1794 u97 97),(R Z2881 u55 55),(R Z1794 u97 97),(R Z1794 u97 97)⟩⟩,⟨⟨(R u27 (R u15 Z518 15) 27),Z2059,Z3574,(R u27 (R u15 Z518 15) 27)⟩,⟨(R u82 Z1010 82),Z2265,Z3858,(R u82 Z1010 82)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2636,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z1866,Z2946,Z1866,Z1866⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
