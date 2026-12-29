import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2082451 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 14362001486) (lf 90119) (lf 90119)) (lf 15637815465) (lf 1504246261309030414) (lf 3359007)) (node (lf 43432789794823) (lf 106114751783085) (lf 12691760790363645214744) (lf 3277139)) (node (lf 10330320810210796666888) (lf 1482905) (lf 6912794663) (lf 117657945423896)) (node (lf 4362346525) (lf 1630279) (lf 7852679267) (lf 16107462768))) (node (node (node (lf 2617434119) (lf 14362312790) (lf 2617434119) (lf 2617434119)) (lf 129205167055019) (lf 102158438002440724053245970) (lf 3309867)) (node (lf 936845490254872712) (lf 1466419) (lf 14832853203) (lf 3539297)) (node (lf 50031738724379) (lf 103366643826842) (lf 132506789404841) (lf 10469531676)) (node (lf 434211) (lf 7047159881) (lf 13724904574675183108148) (lf 131953073193006))) (node (node (node (lf 1188989886728839174) (lf 1876092) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 15906218155) (lf 14564368595) (lf 3506491)) (node (lf 12013756563) (lf 1482805) (lf 121510733389981) (lf 3408241)) (node (lf 981886983818403986) (lf 106115557187741) (lf 129758144512170) (lf 12885426206)) (node (lf 1876149) (lf 58829979607051) (lf 1908953) (lf 105565599039546))) (node (node (lf 11476787339) (lf 97318524510375) (lf 5839151127) (lf 3293509)) (node (lf 30238247673863) (lf 3691307031) (lf 1053968771944571042) (lf 3391869)) (node (lf 8117414157133615890572) (lf 581699) (lf 1067481769849749676) (lf 12482723875)) (node (lf 127005338427527) (lf 7315628109) (lf 3482023) (lf 12885729344)))) (node (node (node (node (lf 1204359) (lf 15435874382) (lf 1204359) (lf 1204359)) (lf 1400875) (lf 5436465225) (lf 3490079)) (node (lf 11745222791) (lf 11879702697) (lf 119311441666201) (lf 3359067)) (node (lf 10268893333) (lf 1384601) (lf 127008828350631) (lf 126454038577176)) (node (lf 12953329821) (lf 127008023060679) (lf 63228563054643) (lf 1335420))) (node (node (node (lf 11208302727) (lf 128657491050586) (lf 11208302727) (lf 11208302727)) (lf 8633859947400709554314) (lf 133604958691475) (lf 3506479)) (node (lf 1812127763) (lf 92487031319405306755432466) (lf 14698504347) (lf 3211625)) (node (lf 50029859659787) (lf 35738222026805) (lf 16175145129) (lf 10469810204)) (node (lf 434221) (lf 15638012103) (lf 16443416757) (lf 105565330604086))) (node (node (node (lf 13490266249) (lf 15436054630) (lf 13490266249) (lf 13490266249)) (lf 12684992653) (lf 14832836821) (lf 3350935)) (node (lf 29138736029715) (lf 7852236853) (lf 1794263) (lf 3539313)) (node (lf 51131384569883) (lf 106115557073053) (lf 68727060930667) (lf 14630469662)) (node (lf 56628003282983) (lf 129207314784459) (lf 1711436585663037500) (lf 119859250413626))) (node (node (lf 13624500363) (lf 96768768688294) (lf 14564384967) (lf 3342663)) (node (lf 30238650327047) (lf 12282290327) (lf 827491) (lf 3539325)) (node (lf 1288047087694594062) (lf 696393) (lf 1657386792527921200) (lf 1335363)) (node (lf 8486285992611741450374) (lf 15906480331) (lf 3178761) (lf 131954281152576)))) (node (node (node (node (lf 1335443) (lf 1015886) (lf 1335443) (lf 1335443)) (lf 90068884532266470469812234) (lf 12396716465226540220488) (lf 3227941)) (node (lf 14027202703) (lf 12953460909) (lf 977398781112287384) (lf 3539291)) (node (lf 14563942553) (lf 1414163272303001642) (lf 127558852591782) (lf 10201563160)) (node (lf 352291) (lf 117661167575174) (lf 133605898215603) (lf 11677491246))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 7315234859) (lf 981902380739747986) (lf 3309875)) (node (lf 5570453523) (lf 133602810945683) (lf 6241869901) (lf 3391851)) (node (lf 102814874558611) (lf 68723570860077) (lf 1925227) (lf 131951865233436)) (node (lf 1384611) (lf 14027399305) (lf 942135) (lf 119858981978166))) (node (node (node (lf 2885804043) (lf 133057014022256) (lf 2885804043) (lf 2885804043)) (lf 1433647) (lf 16443416725) (lf 3473729)) (node (lf 117108525703317) (lf 12148170901) (lf 193520221225040) (lf 3252619)) (node (lf 121508719730843) (lf 864795044384964764) (lf 110016382146554406048989228) (lf 15704342558)) (node (lf 88859811120682653817520134) (lf 128657491845258) (lf 3187075) (lf 128655343566906))) (node (node (lf 11611119757) (lf 96218677297294) (lf 14430036119) (lf 3342667)) (node (lf 100615582834835) (lf 1499317) (lf 1876195) (lf 10200834072)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 132507057660081) (lf 14362632278)) (node (lf 3288670217) (lf 14027432077) (lf 3277079) (lf 14362001475)))) (node (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 102815948431499) (lf 1728595) (lf 3162407)) (node (lf 936836692953890952) (lf 132504104607913) (lf 1558296054712647754) (lf 3440993)) (node (lf 32437673631771) (lf 103916399648939) (lf 62129453998121) (lf 95667980976156)) (node (lf 1400995) (lf 4899528713) (lf 1099011914909499570) (lf 11677769774))) (node (node (node (lf 7305658333200028598407) (lf 16108003440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7315234829) (lf 7852433491) (lf 3506487)) (node (lf 12013707411) (lf 133603213598867) (lf 8389369941) (lf 3244397)) (node (lf 120409073885339) (lf 68723839311901) (lf 1630362445917274154) (lf 1335326)) (node (lf 1482921) (lf 1663051) (lf 1684408939645157430) (lf 128655075131446))) (node (node (lf 10403029131) (lf 1360113478899417126) (lf 5973401671) (lf 3178821)) (node (lf 17044108140563) (lf 2007221) (lf 1585317652275527712) (lf 3449251)) (node (lf 8117288054694580748428) (lf 175926223011872) (lf 130307900154029) (lf 11677319203)) (node (lf 127005875314855) (lf 7315497035) (lf 3293443) (lf 12885450816))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 5973401673) (lf 3490127)) (node (lf 118209782145171) (lf 1499305) (lf 1892455) (lf 102264782405656)) (node (lf 2214846489) (lf 1745101) (lf 132506990543024) (lf 15436374118)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 3244315) (lf 15704342595))))) (node (node (node (node (node (lf 155655) (lf 14630469710) (lf 155655) (lf 155655)) (lf 1384585) (lf 1504245711217672206) (lf 3408159)) (node (lf 43433863536647) (lf 11879702701) (lf 14564384981) (lf 3293523)) (node (lf 10330573015638421454868) (lf 12953395353) (lf 128108608643271) (lf 119856968712216)) (node (lf 4362346521) (lf 56630151028807) (lf 7852679251) (lf 16241279011))) (node (node (node (lf 4764917767) (lf 14630559834) (lf 4764917767) (lf 4764917767)) (lf 129204361715851) (lf 120410953392339) (lf 3326251)) (node (lf 1204243) (lf 32439284441139) (lf 14832853195) (lf 3162467)) (node (lf 32437673615379) (lf 103366643761306) (lf 15638257865) (lf 10469621788)) (node (lf 368681) (lf 99135754527527676485877768) (lf 16443662549) (lf 133052584837166))) (node (node (node (lf 10268778631) (lf 128658296356966) (lf 10268778631) (lf 10268778631)) (lf 12685025453) (lf 14832804051) (lf 3522875)) (node (lf 14161240211) (lf 4094074931) (lf 121510666338508) (lf 3457393)) (node (lf 981886983818403978) (lf 103916399665309) (lf 129758144315562) (lf 548894)) (node (lf 1026919682631073954) (lf 99739700883462732043010058) (lf 16376463576) (lf 12482797626))) (node (node (lf 13624270987) (lf 97318524477583) (lf 5839052823) (lf 3342661)) (node (lf 47832447000599) (lf 1396146124410372118) (lf 1089997568963535010) (lf 3416479)) (node (lf 18144022454287) (lf 614467) (lf 1080994217999302828) (lf 12483584058)) (node (lf 127005875298439) (lf 7315496973) (lf 3514795) (lf 15369502784)))) (node (node (node (node (lf 1335431) (lf 15704342606) (lf 1335431) (lf 1335431)) (lf 58827831894059) (lf 7583965263) (lf 3522847)) (node (lf 95667109314694) (lf 132503030849705) (lf 14564384921) (lf 3391835)) (node (lf 10805780631) (lf 864791196094234776) (lf 127558852821190) (lf 128653061865496)) (node (lf 12953329817) (lf 118210990497927) (lf 134706483716307) (lf 100067235512366))) (node (node (node (lf 13355786375) (lf 131956025983066) (lf 13355786375) (lf 13355786375)) (lf 8633913990596238000266) (lf 133605361377491) (lf 3522863)) (node (lf 3422740499) (lf 102816619602099) (lf 990912328639266970) (lf 3309929)) (node (lf 50031738740763) (lf 35738222026781) (lf 132506789159081) (lf 15369207836)) (node (lf 827437) (lf 13490512009) (lf 1103514964915290292) (lf 12214362166))) (node (node (node (lf 900812294652502150) (lf 131957099724906) (lf 900812294652502150) (lf 900812294652502150)) (lf 15906349229) (lf 16443449557) (lf 3375425)) (node (lf 10182981059645553156114) (lf 7852171285) (lf 1786070) (lf 3277173)) (node (lf 85837127663781805736280084) (lf 864795044787683500) (lf 68726792478797) (lf 827422)) (node (lf 30239724199943) (lf 129206375243915) (lf 1711436585662906428) (lf 12483076154))) (node (node (lf 7453250302387237781643) (lf 792729753094504590) (lf 14564384919) (lf 3424585)) (node (lf 47830836371463) (lf 100617327796375) (lf 860261) (lf 3383707)) (node (lf 1288047087694561294) (lf 827465) (lf 1657386792527724592) (lf 639011)) (node (lf 8486322021408760414342) (lf 13758980237) (lf 3326217) (lf 133053792796736)))) (node (node (node (node (lf 89070240874630) (lf 119861129461846) (lf 89070240874630) (lf 89070240874630)) (lf 102816082665643) (lf 16174948557) (lf 3260709)) (node (lf 11879587981) (lf 132504104607917) (lf 1794139) (lf 3318163)) (node (lf 7969714099905612644488) (lf 1414163272303001626) (lf 127008761233574) (lf 10469228572)) (node (lf 417827) (lf 126457260597382) (lf 134156727894226) (lf 11677581358))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 4094042157) (lf 1089990970819895442) (lf 3326259)) (node (lf 82814444134824463330082835) (lf 102816619585683) (lf 8389369947) (lf 3457387)) (node (lf 120407060603027) (lf 68723570860061) (lf 59930564976683) (lf 133051376877596)) (node (lf 1417379) (lf 15638143177) (lf 843863) (lf 12214640694))) (node (node (node (lf 5033287691) (lf 16107143280) (lf 5033287691) (lf 5033287691)) (lf 26941189349415) (lf 9003002018649834406036) (lf 3506497)) (node (lf 810733705035423890) (lf 16443154611) (lf 193520221224992) (lf 3277175)) (node (lf 121508719763613) (lf 1581121) (lf 110016824868412175078228012) (lf 16107044894)) (node (lf 100617059377319) (lf 1679437) (lf 3195139) (lf 131953878499386))) (node (node (lf 13758603405) (lf 1450033) (lf 972895731106496662) (lf 3359055)) (node (lf 118207768879251) (lf 12953510057) (lf 1908965) (lf 10939990040)) (node (lf 35736342749213) (lf 1679561) (lf 132506789224625) (lf 14630469667)) (node (lf 7046832169) (lf 15906611405) (lf 3375385) (lf 14630469699)))) (node (node (node (node (lf 4764803079) (lf 128657222615126) (lf 4764803079) (lf 4764803079)) (lf 129205167038635) (lf 63228026200147) (lf 3211559)) (node (lf 936845489046913160) (lf 16174686377) (lf 1558296054712647706) (lf 3473761)) (node (lf 50029859676187) (lf 102816351084699) (lf 13282128667113555558440) (lf 100066027552796)) (node (lf 1466531) (lf 5973352521) (lf 133605831098546) (lf 15369355310))) (node (node (node (lf 22541666164743) (lf 16241279077) (lf 22541666164743) (lf 22541666164743)) (lf 11879686315) (lf 7852466261) (lf 3522871)) (node (lf 10403111059) (lf 6863008549520194945170) (lf 8389369933) (lf 3309933)) (node (lf 120409073868947) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 11677319198)) (node (lf 1876137) (lf 50033081294923) (lf 16443580633) (lf 131953610063926))) (node (node (lf 11476770955) (lf 1360113478899417102) (lf 48934106488855) (lf 3195205)) (node (lf 17044108140551) (lf 1499191) (lf 1859683) (lf 3187075)) (node (lf 8117414157133615939732) (lf 1441187618913386528) (lf 132507057627309) (lf 11678277678)) (node (lf 127004935774343) (lf 6241787981) (lf 3326211) (lf 12885540928))) (node (node (lf 43432789794827) (lf 62126769446957) (lf 5973401625) (lf 3539279)) (node (lf 118209782145159) (lf 1499289) (lf 7047274567) (lf 105563317338136)) (node (lf 4362346527) (lf 1876173) (lf 132506722107568) (lf 15704342563)) (node (lf 15637749927) (lf 44535523139599) (lf 3375389) (lf 16107044931))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 827470) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1908905) (lf 1712209) (lf 3440927)) (node (lf 43433863667727) (lf 132503030849709) (lf 119311441764505) (lf 3178841)) (node (lf 10330573015638421454856) (lf 1581225) (lf 128108608643239) (lf 10201374744)) (node (lf 10805813401) (lf 43435608825863) (lf 7852679219) (lf 16241680498))) (node (node (node (lf 4765048839) (lf 15369715802) (lf 4765048839) (lf 4765048839)) (lf 129205167022219) (lf 133605092925651) (lf 3359023)) (node (lf 1543675923) (lf 63225475784723) (lf 14698569931) (lf 3309923)) (node (lf 50029859659795) (lf 102816283967642) (lf 15638257833) (lf 117658213859356)) (node (lf 434217) (lf 14027399367) (lf 16443662517) (lf 11677958190))) (node (node (node (lf 13490004103) (lf 131956831289446) (lf 13490004103) (lf 13490004103)) (lf 11879686285) (lf 16443416787) (lf 3277117)) (node (lf 14161436819) (lf 7852171315) (lf 121510666338460) (lf 3482023)) (node (lf 981886983751221386) (lf 103916399599773) (lf 129207784521898) (lf 639006)) (node (lf 1368103) (lf 99740291179273090748661770) (lf 68726792364093) (lf 12482887738))) (node (node (lf 11476885643) (lf 96218744414351) (lf 14564384979) (lf 3162439)) (node (lf 30238650327059) (lf 12282388647) (lf 1089999767986790562) (lf 3473789)) (node (lf 17044242358287) (lf 680003) (lf 1974385) (lf 12885426211)) (node (lf 6715398561535624495238) (lf 14027432139) (lf 3547567) (lf 126456722931776)))) (node (node (node (node (lf 1204363) (lf 16107044942) (lf 1204363) (lf 1204363)) (lf 90067113590792198824411146) (lf 7583965261) (lf 3178789)) (node (lf 10805698701) (lf 12953460911) (lf 14564368537) (lf 3473755)) (node (lf 10268876937) (lf 1531963) (lf 127558852821158) (lf 131951596797976)) (node (lf 105563922071704) (lf 127007083520135) (lf 134706483716275) (lf 102266258800686))) (node (node (node (lf 10134610055) (lf 133055537627226) (lf 10134610055) (lf 10134610055)) (lf 1417261) (lf 133605092909203) (lf 3326257)) (node (lf 3422773267) (lf 133602945179827) (lf 1810525) (lf 3342697)) (node (lf 50031738707987) (lf 68723839311931) (lf 15638012073) (lf 126454307012636)) (node (lf 827445) (lf 14564335817) (lf 942183) (lf 12214452278))) (node (node (node (lf 1006739467) (lf 133056611369066) (lf 1006739467) (lf 1006739467)) (lf 15906218125) (lf 16443482325) (lf 3408193)) (node (lf 86321931657363) (lf 1482931) (lf 6241853521) (lf 3309941)) (node (lf 85837127663781805736280076) (lf 864795044787683484) (lf 68727060930637) (lf 1875998)) (node (lf 56628540203047) (lf 129207314768011) (lf 1711436585126035516) (lf 15369453626))) (node (node (lf 11610988683) (lf 96768768688270) (lf 14430134471) (lf 3162443)) (node (lf 47832447049751) (lf 100617260679318) (lf 893029) (lf 85772107743256)) (node (lf 1288046537603203086) (lf 827469) (lf 1657386792259289136) (lf 1335374)) (node (lf 1384489) (lf 14832771277) (lf 3424531) (lf 12885917760)))) (node (node (node (node (lf 1105927) (lf 14362124374) (lf 1105927) (lf 1105927)) (lf 96218878664843) (lf 16174948553) (lf 3309861)) (node (lf 14027071629) (lf 16174686381) (lf 51133398212635) (lf 3375457)) (node (lf 1269787) (lf 1414163272302936090) (lf 1908841) (lf 10469269532)) (node (lf 811043) (lf 5436416071) (lf 134156727894194) (lf 117659421818926))) (node (node (node (lf 13355901063) (lf 15705350250) (lf 13355901063) (lf 13355901063)) (lf 7315267629) (lf 1744981) (lf 3359031)) (node (lf 10134659219) (lf 133603213631667) (lf 6241869853) (lf 3506539)) (node (lf 102814874558603) (lf 68723839311925) (lf 1630362445917470794) (lf 10469998620)) (node (lf 1482915) (lf 15638012041) (lf 843831) (lf 15369420854))) (node (node (node (lf 2885902347) (lf 16241361010) (lf 2885902347) (lf 2885902347)) (lf 26941189349391) (lf 1761367) (lf 3522881)) (node (lf 954862087250813074) (lf 1548469) (lf 193520221159456) (lf 3309943)) (node (lf 121508719730837) (lf 35738221944865) (lf 132507057873101) (lf 16241279006)) (node (lf 96218610196615) (lf 5436448843) (lf 3227907) (lf 133053390143546))) (node (node (lf 112711552966797) (lf 35737416622125) (lf 1777753) (lf 3408207)) (node (lf 118207768879239) (lf 1581239) (lf 1941733) (lf 95667712540696)) (node (lf 2214846493) (lf 1745097) (lf 132506990739664) (lf 14631067738)) (node (lf 11879653543) (lf 14832738445) (lf 3424537) (lf 1876035)))) (node (node (node (node (lf 1543626759) (lf 131955757547606) (lf 1543626759) (lf 1543626759)) (lf 129204227498123) (lf 63228026216531) (lf 3162411)) (node (lf 936845490254889100) (lf 16174817457) (lf 1558296054712582170) (lf 3490145)) (node (lf 50029725442067) (lf 846779546229620890) (lf 16175145191) (lf 102265050841116)) (node (lf 1859747) (lf 7047094345) (lf 2007157) (lf 126455514972206))) (node (node (node (lf 40133852209159) (lf 16242221170) (lf 40133852209159) (lf 40133852209159)) (lf 12684992683) (lf 5973385237) (lf 3359035)) (node (lf 12013723795) (lf 8929043885775664726162) (lf 8389369885) (lf 3285391)) (node (lf 120409073868939) (lf 106115557187765) (lf 130307900334251) (lf 12214255646)) (node (lf 1482925) (lf 58829979639883) (lf 2007273) (lf 133053121708086))) (node (node (lf 13624254603) (lf 1360113478899384334) (lf 5973401623) (lf 3227973)) (node (lf 30238650343447) (lf 3691405351) (lf 106994141352965631956762658) (lf 3219847)) (node (lf 8117414157133615939724) (lf 175926222913568) (lf 1080994218402152652) (lf 12214255651)) (node (lf 100617059360903) (lf 7315529805) (lf 3350935) (lf 117660629778496))) (node (node (lf 43433863536651) (lf 62126769446953) (lf 5973385241) (lf 3211601)) (node (lf 819738705199775878) (lf 12953493657) (lf 7047274535) (lf 10201096216)) (node (lf 35736342732825) (lf 1876181) (lf 1085497268139327664) (lf 15704809578)) (node (lf 1450153) (lf 1504246261309063238) (lf 3391773) (lf 16241279043))))) (node (node (node (node (node (lf 1138823) (lf 1876046) (lf 1138823) (lf 1138823)) (lf 15637749897) (lf 5436465229) (lf 3473695)) (node (lf 11745222795) (lf 106114751783081) (lf 14564384969) (lf 3211609)) (node (lf 10330573015638421438472) (lf 1581209) (lf 128108608413863) (lf 15369175064)) (node (lf 106113677893785) (lf 98531217821732469624815622) (lf 7718199347) (lf 1015843))) (node (node (node (lf 9597689991) (lf 126458467762266) (lf 9597689991) (lf 9597689991)) (lf 6862972516324592599178) (lf 133605361361107) (lf 3457327)) (node (lf 1812111379) (lf 92487031301390908245950482) (lf 14698569883) (lf 3342691)) (node (lf 32437673615371) (lf 1548349) (lf 16175145161) (lf 119857237147676)) (node (lf 827433) (lf 14564270279) (lf 134706483601589) (lf 102266795671606))) (node (node (node (lf 11342651529) (lf 133056342933606) (lf 11342651529) (lf 11342651529)) (lf 15906250925) (lf 14295916693) (lf 3326269)) (node (lf 7748434236364146507923) (lf 4094074901) (lf 121510666272924) (lf 3506545)) (node (lf 1286173) (lf 106115557138589) (lf 1941613) (lf 14362001438)) (node (lf 30239724216359) (lf 99740291233316286277107722) (lf 1711436585663037532) (lf 117660227125306))) (node (node (lf 13624369291) (lf 792729753094504590) (lf 119311441748167) (lf 3211591)) (node (lf 47830836371475) (lf 12282388631) (lf 1876069) (lf 3506557)) (node (lf 1288047087694594070) (lf 811075) (lf 1657386792527921232) (lf 12886237248)) (node (lf 8486322024707362447522) (lf 14832738507) (lf 3383707) (lf 128655746220096)))) (node (node (node (node (lf 1335435) (lf 16241279054) (lf 1335435) (lf 1335435)) (lf 90068884478223274941366282) (lf 7583965257) (lf 3195173)) (node (lf 14027071631) (lf 16174686383) (lf 14564270233) (lf 3490139)) (node (lf 10805780617) (lf 33539064422427) (lf 1044962122311188646) (lf 133051108442136)) (node (lf 319523) (lf 127008023044231) (lf 134706483585203) (lf 105564793733166))) (node (node (node (lf 11208351879) (lf 14630748250) (lf 11208351879) (lf 11208351879)) (lf 4094009387) (lf 133605361344659) (lf 3162419)) (node (lf 5570256915) (lf 133603213615283) (lf 6241869909) (lf 3359083)) (node (lf 85232590957988797898440714) (lf 68723570860085) (lf 8855486620552901755048) (lf 128653330300956)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 942167) (lf 117659958689846))) (node (node (node (lf 1812062219) (lf 15704490090) (lf 1812062219) (lf 1812062219)) (lf 8707709976289488486540) (lf 14832803989) (lf 3440961)) (node (lf 99516339658901) (lf 12685058227) (lf 5973352481) (lf 3342709)) (node (lf 121506840682651) (lf 864795044787617948) (lf 68727060930605) (lf 15435874334)) (node (lf 56628003266567) (lf 119860459298954) (lf 3162371) (lf 126456320278586))) (node (node (lf 95118293049483) (lf 96768768655502) (lf 14430134423) (lf 3244363)) (node (lf 84023517546404981246148614) (lf 12953510069) (lf 958565) (lf 10200793112)) (node (lf 1318945) (lf 827477) (lf 132507057856721) (lf 14362001443)) (node (lf 3288670247) (lf 15906513101) (lf 3326229) (lf 639043)))) (node (node (node (node (lf 1006706695) (lf 15369683030) (lf 1006706695) (lf 1006706695)) (lf 129204361732267) (lf 131955422757064) (lf 3326245)) (node (lf 792721504878035080) (lf 12953460905) (lf 50033349713947) (lf 3408225)) (node (lf 17044376608779) (lf 1414162721943142426) (lf 62129454243913) (lf 10940022812)) (node (lf 1368227) (lf 7047028807) (lf 134156727763122) (lf 119858445107246))) (node (node (node (lf 13356032135) (lf 16107044965) (lf 13356032135) (lf 13356032135)) (lf 7315365933) (lf 5973385299) (lf 3424567)) (node (lf 10403094675) (lf 133602945163411) (lf 68725718605853) (lf 3539307)) (node (lf 120407060603019) (lf 68723839311917) (lf 1630362445917470762) (lf 286750)) (node (lf 1417385) (lf 8560262142083443769480) (lf 712759) (lf 126456051843126))) (node (node (lf 5033385995) (lf 26941189316623) (lf 5973401683) (lf 3547567)) (node (lf 1237015) (lf 1482901) (lf 193519952724000) (lf 3342711)) (node (lf 6936696433977169445004) (lf 175926223011888) (lf 132507057873069) (lf 1015838)) (node (lf 127005338443943) (lf 6241755211) (lf 3260675) (lf 12483264570))) (node (node (lf 1171471) (lf 35737416622121) (lf 5973401685) (lf 3457359)) (node (lf 118209782161559) (lf 12282306713) (lf 2007269) (lf 100065759117336)) (node (lf 35736342749209) (lf 1876169) (lf 132506990739632) (lf 15435874339)) (node (lf 1384615) (lf 15906480269) (lf 3522841) (lf 15435874371)))) (node (node (node (node (lf 4764852231) (lf 133055269191766) (lf 4764852231) (lf 4764852231)) (lf 102816082649227) (lf 63228026183699) (lf 3244331)) (node (lf 936845490254889096) (lf 8855301943827497320616) (lf 1558295504352788506) (lf 3514795)) (node (lf 50029725442059) (lf 103366643826858) (lf 132506789404873) (lf 105563585773596)) (node (lf 368675) (lf 5436416009) (lf 68727329415221) (lf 128654538260526))) (node (node (node (lf 40134926082057) (lf 1015909) (lf 40134926082057) (lf 40134926082057)) (lf 11611234445) (lf 7852433429) (lf 3391803)) (node (lf 14161207443) (lf 8929061900174174208146) (lf 121510733455517) (lf 3375473)) (node (lf 981870491076804746) (lf 106115557187757) (lf 129758144512202) (lf 12482723870)) (node (lf 1876141) (lf 50033081278475) (lf 2007257) (lf 12214829110))) (node (node (lf 10403045515) (lf 1360112928808026126) (lf 5839151175) (lf 3260741)) (node (lf 47830836387863) (lf 3691405335) (lf 133606435250403) (lf 3375485)) (node (lf 8117414155484147122316) (lf 106115489988768) (lf 1080994218402152620) (lf 12215148598)) (node (lf 127005875364007) (lf 5436448781) (lf 3449251) (lf 119859653066816))) (node (node (lf 25840603750407) (lf 11216124826914795126824) (lf 5973286937) (lf 3162451)) (node (lf 1253401) (lf 1581237) (lf 6913024071) (lf 10201186328)) (node (lf 2214830105) (lf 125358554317000) (lf 1990771) (lf 16107044899)) (node (lf 11879653513) (lf 1504246261309063182) (lf 3490077) (lf 1015875))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfa42bc40b07f9 0x1bac3004859875a 0x59c42ec64b10b7 0x2186375864a90bf) (w 0x1952431c12b02cd 0x178c32946558bca 0xc82432c60906ba 0x137c2854867822a)) (q (w 0x1226244837e90d3 0x135a435c6eb0c49 0x216c34a486d82f6 0x18f2438c16b10df) (w 0x218431248738dd6 0x21de37586be90eb 0x182a43cc3f906fd 0x1b4435c460b8bca))) (q (q (w 0x154e1b885530cba 0x45443dc2090645 0x1804312816904b6 0x21ac35f487d8bce) (w 0x220608a832290ff 0x181a441c27906b9 0xbb2442c6270d8a 0x4ac0b44887838a)) (q (w 0x96a445c17b1113 0xae4009488d8416 0x1b6c317488f8336 0x18be0d782a70c1a) (w 0x12a448c32d06ad 0xe941c948938052 0x225e1428576912b 0x22662a385491056)))) (q (q (q (w 0x5a244dc0630a85 0xc9c433489d910a 0x192c303835902d2 0x189431385e70bc2) (w 0x5e406e816a913f 0x228e16682ba9143 0xc44452c8730c95 0x229e0bd832d06b2)) (q (w 0x1474454c1df0a19 0x1e3c3d487e51157 0x21740b548ad8fd2 0xd043eb48af86b6) (w 0x1b8c34b48b18fda 0x22d626a88b38dc2 0x1b7a45bc7710025 0x1a7c34e48b98bce))) (q (q (w 0x135445ec6531177 0x19de3628676917f 0x18a433cc69f0cf1 0x177e2ef86369183) (w 0x193231bc86f09a9 0x1a22461c6e10dc6 0x231e34a88c58dd6 0x18fa464c5e30c81)) (q (w 0x232e301863f8dc6 0x4a464c8c90d1d 0x231436f47758eea 0x233e3c48012919b) (w 0x4a3b3c7670025 0x177433147638ec6 0x1222468c61706e2 0x77c1344485890a))))) (q (q (q (q (w 0x189e2f086268913 0x972469c65104ba 0x502312c5e70c4a 0x18d20a0c143001a) (w 0xa8418941438dd6 0x180643b86008c6b 0x1f7446ac5b70f51 0x1cf42db874691af)) (q (w 0x1d7e3af801291b3 0x9b2315c5e50c55 0xa041af48db842a 0x237e2db87be91bb) (w 0x1b82470c1df05d9 0x178c30448e38dc6 0x178c34e84d48c13 0x205c3b881c28bc7))) (q (q (w 0x239632c83708ee3 0x1e2642087890385 0x17760d785dd0c2d 0x165230bc05f04e1) (w 0x23a627888e789ee 0x23ae1908065063d 0x150a476c8bd06b5 0x16bc3f548ef8442)) (q (w 0x22e433948f18fba 0x23ce26f85409173 0x9ba47ac8d306b5 0x1bac33948f783be) (w 0x100447dc69511f3 0x1a2a47fc4d511fb 0x137c2cd49018dc6 0x212428e88529207)))) (q (q (q (w 0x241e33b8606920b 0x147440c49098802 0xa4c1af490b903a 0x2426484816a921b) (w 0x9c2487c1df0a21 0xcac39a491183be 0xcac3ea4913865a 0xce43d249158e66)) (q (w 0x21940b549178e32 0x87c30b83229233 0x246e3ad80128c2f 0x164a3b6c76d0025) (w 0x15ea48ec4f109ee 0x65c0f44895912a 0x16cc2d6881e83d3 0x1d3c08c872c923f))) (q (q (w 0xecc2bd49218f9e 0x178436143b3875a 0x8f412585429247 0x13d41f78562924b) (w 0x24a637586ae924f 0x24ae199820b0629 0x24b602d8061012d 0x15da497c8770d5d)) (q (w 0xfbc2b049318a8e 0x6ec102857b0aee 0x24d643086ae9267 0xd6249bc2b30641) (w 0x73441349399186 0x24bc29c493b8f62 0x24f627a8560925f 0x24fe16682d50641)))))) (q (q (q (q (q (w 0x25061ac88a50625 0x18344a1c6db0b9d 0xd6a4a2c1af000a 0x124a3c25b10ea) (w 0x14da2e7c5d10b9e 0x14e22e8c5e70d5e 0x238c36046af8d5e 0x1abe2f386ae9293)) (q (w 0x79a4a5c23b0455 0x179432141e7832e 0x67427884e28bcb 0x190e43986de89c7) (w 0x253603280670a89 0x253e03080630a89 0x1942339c8770ce5 0x82413845e18bc2))) (q (q (w 0x17862f086c290ef 0x9b2361c6c50d65 0x1ac24a8c23d0486 0xa2413746b18dc6) (w 0x21fe43f825a92a7 0x19fe32c86db0cfd 0x1964336c6db0cd9 0x17321e1c3710786)) (q (w 0x15242b549558a92 0x2566199871e92af 0x16aa4adc44906fd 0x170a4aec5c305b2) (w 0xc2a4afc5150b3a 0x8142974961859a 0x7dc0f449638b86 0x4a4b3c2ed12cb)))) (q (q (q (w 0xb541af46f38de6 0x179c36f85cc92d3 0x144a186588bcf 0x6c4009494386e2) (w 0x170c27b895c8363 0x25b615a82ec92d7 0xc8a4b7c2b50649 0x23440d74971867e)) (q (w 0x138627884e091a3 0x1260dd804906fd 0x131a476c8ed09a5 0x1b1a262c4c506f2) (w 0x7dc0e144c78d3e 0xc9417682d50436 0x164a4b9c2b50642 0x8142e14975889a))) (q (q (w 0x3e407d801292ef 0x25ee43784d292f3 0x37c0b3497d82ce 0x260615a859a92ff) (w 0x250a4c1c6e30c05 0x164a4c2c3bb077e 0xce41ac498789be 0x15861f985609313)) (q (w 0x179e24c85e70d11 0x12a4c5c5490a69 0x80c4c6c02b0756 0x264628e857a931f) (w 0x1efa4c9c45d09a5 0x260c3454995865a 0x4ac24e88631307 0xef408d849c932f))))) (q (q (q (q (w 0x15d412385609333 0x1b1434645618af6 0xef429d84990d66 0x15dc2ad837e8d67) (w 0x21bc26b46c58766 0x59a4cec1691337 0x108c1e7499f8232 0x9c025442386fe)) (q (w 0x1272013c0a1013a 0x231c26949a18966 0x1a724d2c49b1347 0xad42ca44c7898e) (w 0x269e14e878e8d3b 0x70a4d4c48308e5 0x25dc4b182cd0aae 0x26b64cd81669357))) (q (q (w 0x168c24189ab0b2d 0x26be20585669357 0x26aa4d8c5b50f15 0x25ba4d5c5a3130e) (w 0x1e6c4d549b3844a 0x148428649ab8eb6 0x102c3d049b583b2 0x26e62d98794936f)) (q (w 0x1e724d5c79d1356 0x1a5c26949bb9372 0x26fe1c98472937b 0x168c2c949c192f2) (w 0x198e33183709387 0x270a4e2c379079d 0x17324d5c9ab09be 0x60c1ac89c79186)))) (q (q (q (w 0x272e3c689c9865a 0x223a4e6c40509a9 0x3411349cf844a 0x10141fe49d18576) (w 0x21be437816693a7 0x275635086551311 0x134a31dc6570c75 0xccc18949d793aa)) (q (w 0x159c26384d093b3 0x1b8c37085cc93b7 0x277e18f878c93bb 0x215c4f0c6730acd) (w 0x5bc139809c93c7 0x26c43ce49e580ee 0x279e205856a9363 0x1d6c4f4c2f90385))) (q (q (w 0x15644d882ad0f36 0x26c63cd89ab06fe 0x16940e182030141 0x13542b5816f04e6) (w 0x1a5c36087930816 0x16742e386e10dc6 0x1d6c25989b10b2e 0xfdc2ac83ef0a8e)) (q (w 0xdfc3d285550f42 0x26e2360c79b1356 0x1b04370c7970992 0x102c4ed46c18f3a) (w 0x7644e789d09363 0x1494285850d006e 0x166c2a282d30386 0x156436084df0b26))))))) (q (q (q (q (q (q (w 0x1d6c4d5837f07d2 0x16944f446c18f36 0x274646384d49357 0x277e193832d13bd) (w 0x26e24f4c2fb0de9 0x27ae2aa837f084a 0xdc435186db0cb1 0x258c2ac89aa8cb3)) (q (w 0x1e2c212846506fe 0x1d6c2d985b50f2a 0x1a8e3ce86c10f36 0x5bc0bd835f0f1d) (w 0x1e6c4f586a293db 0x1432351c79d0d82 0x70a4f5c52503ee 0x11142d2837f0ab2))) (q (q (w 0x27c6113854493df 0x10c41f48559001a 0x14544d849f386fe 0x26c6236850b0f26) (w 0x27cc05f80c312e5 0x1bd24b9c4df0862 0xbec15a878f1396 0x25cc222859505ea)) (q (w 0x26c43ca85b70f16 0x1e6c3ad84930966 0x1a8c26f86c10a8e 0x14940ec850c92e7) (w 0x169415685949363 0x1e2c4d881c31397 0x1e541bf85b70ab2 0x1e6c3ad842b084e)))) (q (q (q (w 0x27ce35184df0d82 0x16dc23d89e90f15 0x15641bf84250f2a 0x27bc2ca82cd0386) (w 0x1e5c3d2897313d6 0x1b043cd875b13e6 0x25ce3d086a309be 0x171a32ec65d06e1)) (q (w 0xe424f7c5671292 0x142c4f9c50d006e 0x27de28e85c293eb 0x144a4f8c3cf13e1) (w 0x27c4003839103ca 0x14840e182ad055e 0x11142ca84df13ea 0x15541bf8427084a))) (q (q (w 0x1e6c3ad89730aae 0x1a8e35184df0d82 0x1b0619682f50f1d 0xc5a4b9c5bf0b2d) (w 0x273c3c689f18256 0xe4c23989730542 0x82426487970e76 0x25cc01b847293f3)) (q (w 0xc524fdc2b512da 0x27ec3c6812b0d82 0x13243cb873b13f2 0x8243ce85b50f16) (w 0x27a60bc89e88d83 0x1bac34a89f989aa 0x1e2c39d86c10c7a 0x1e5c259879d0b6a))))) (q (q (q (q (w 0x8744d5463d8992 0x18f4235897912c6 0x1a8c3cd875b0a86 0x1e2c3d087930816) (w 0x25ca360c79d0b6a 0x25ce4e08013056e 0x215c23a838108e5 0x1b8c34a867509a2)) (q (w 0x1274344868b0dd6 0x25cc4fd878d0256 0x1b041dc83cb12f2 0x1e5c39d875b0966) (w 0x1e843c9840b0992 0x1e943ce85b50f16 0xf2e4dd879b06fe 0x165a345c1fb0a5d))) (q (q (w 0x1272360c5a5055a 0x19841b846eb8256 0x25ce20985788cc3 0x15e429482950385) (w 0x25e63cd875b0aea 0x16d43c586c10826 0x1a8c1bf83cb0f3a 0xb342cb43cb8f36)) (q (w 0x19fe33f83709357 0x269a47ec8fd09ad 0x1a7c34749a782f6 0x150c00383ce8d1f) (w 0xb9c4d4863d0726 0x25e420285b50f16 0x258c24983790d46 0x165c24182cd0f36)))) (q (q (q (w 0x1e943ce83cb0b46 0x18f624984ca8797 0x218434443cb8796 0xf2c370468986b2) (w 0x1a41e743cb8f3a 0x89a370c5410a7e 0x792430c319047a 0xdc00989eb056e)) (q (w 0x164c2de850b0a1a 0x1d6c479859b00d2 0xf2c35184df0a7e 0x1d6e28e85748797) (w 0xf3a443c0d7110d 0x7e4449497980ce 0x13860ce84e083f3 0x79215fc19b057d))) (q (q (w 0x13dc2d541e5832e 0x13960ce84e48b57 0x89a15ec19b0579 0x66411542278332) (w 0x8a60cc82288457 0xaea0f5c19703d5 0x13cc29742bb8336 0x158e27a85628a5f)) (q (w 0x157a2aec4f50ab9 0x66c451455f89ea 0x228e0cc894a9127 0x83a430c19b10c1) (w 0xd841c3420f8322 0xf1e1b183c6870f 0x8421e2c3630789 0x13ac28d42118322)))))) (q (q (q (q (q (w 0x168627785a08a37 0xa9a154c1930551 0x13b42a842a78326 0x10861b284208aa3) (w 0x742106c1910419 0x65426e41d1831e 0x18be0c9862e89bb 0x124a5c3631309)) (q (w 0x176c00245d98bb2 0x174e2e980048bb7 0x122eac5d50009 0x17b405940058bae) (w 0x175e30681ae8167 0x6ba2f6c60f035d 0x184c0d7460d8c22 0x6be30a81ae8c1f))) (q (q (w 0xdc2308c65b06e1 0x19ac1d143718cbe 0x184e36985b88747 0x16e230ac6d50b71) (w 0x1b8c2fe45b98dae 0x17d636c85f48bfb 0xe8a059c6d90165 0x1a7c2ff43a38db2)) (q (w 0x17de32b85f68bff 0x186232bc6db0cc9 0x1b6c30e46198db6 0x174e36e85d28c3b) (w 0x18422f6c6dd0bd9 0x1b442ea46118dba 0x1836368860c8bab 0x1232dc6d10cb9)))) (q (q (q (w 0x1af430740058d7a 0xdc635e83708c1f 0x176232ec6930d05 0x1a4c33045d98d26) (w 0x17ae32485ea8cbf 0x188a2f7c6490bdd 0x192431646238c92 0x18ce32486328c5b)) (q (w 0x176a323c6490c8d 0x65c00945db8c92 0x6d60da8012832f 0x4a0cec19d0025) (w 0x66c00941998332 0x6ce0d980128337 0x4a324c7690025 0x1de400946618e72))) (q (q (w 0x19ae3c280128ccb 0x4a341c7810025 0x1df400946938e2e 0x2e00581c28027) (w 0x70a007c00f0385 0xd9c26e40118022 0x13c427241c389d2 0x13960f182ba89bb)) (q (w 0xc4a34fc9010ce9 0x4844ec46bd8c7e 0x3c005819a8da3 0x1b5619583588da7) (w 0x8a236bc3f30af1 0x2fc4b346d980ca 0x8f411446db8012 0x30c36ec3250642))))) (q (q (q (q (w 0xc3c29c46e3801a 0x1ce64c181688e2f 0x25d23b4c5d90c61 0x11142cd47798886) (w 0x241c0b4477d8b2a 0x24f23c2c4030f03 0x25d62ba857b048e 0x5ac07580e70bb5)) (q (w 0x270619b85dc930b 0x4842e688cd0939 0x27da4ecc333096e 0xd241af49fb8b46) (w 0x27fe25b899893fb 0x10c24e3c9c706b5 0x136c2cd4a01818a 0x281619385cc9407))) (q (q (w 0x3c008800b1235 0x282620c8596940f 0x280e15084191405 0x271a505c51d0ac1) (w 0x15d42bd854704e6 0x3ec48d49c78a3a 0x4e43c64a0d81f2 0x26241ac8719065a)) (q (w 0x284647185ca941f 0xd62509c41f1295 0x22e41fe4a158caa 0x22e62a483bd0b8e) (w 0x179e2a483bd0bcd 0xd6250bc9830935 0x9042b14a1990ba 0x287601781969437)))) (q (q (q (w 0x1aee2a8865f0d75 0x15242b34a1f846e 0x288e28e89f49443 0x28961ae85e10ad9) (w 0x289e08d84b70935 0x281a36dc0c50db5 0x6044764a078f36 0x19fe33f84209453)) (q (w 0xe1a515c3bd0931 0x22ec2684a2d803e 0x58e0b1873a945f 0x106429f83b90931) (w 0x281a518c3cb09be 0x60c1ac4a33852a 0x28de47185c6946b 0x154251cc5490b8d))) (q (q (w 0xa741af45518d72 0x28ee1c4850a8d73 0x15da51ec0af0841 0x1a9251fc579075e) (w 0x2bc0e184210cba 0x24a44d084990a6a 0x19762e386df118a 0x9cc14e835d0f1d)) (q (w 0x268451e84988d4b 0xffc51683fc947b 0x133c3528578945b 0x195433b8a2d080a) (w 0x1a0451e86910d1a 0x152c30883710cce 0xef43c887990cba 0x1a96139835c899f)))))))) (q (q (q (q (q (q (q (w 0x26251ec29d0af5 0x28b2520c02f0052 0x1a04333842106d2 0x7c05780050ba6) (w 0xffc24e8499009e 0x1a5447c88c507fa 0x137c29f40af89a2 0xdfc21383ca86d3)) (q (w 0x27b439d4a438f36 0xff402983c6948b 0x41c340538802 0x29262ee86ac948f) (w 0x134a521c3c91485 0x29362e58a4b9166 0x1a82527c8bd09a5 0x294e1968a51942a))) (q (q (w 0x1dc52ac3b907fd 0x9041b9856294af 0x137c1b485450d46 0x144c1d4850c94b3) (w 0x2976305816694b7 0x137c1b483e70dc1 0x298631b816694bf 0x894531c1350645)) (q (w 0xf3c006843094cb 0x1b8e06286e294cf 0xcfc534c21b0645 0xdcc28f897494d7) (w 0x285e50b816694db 0x24c2537c37512b9 0xfcc50d493184e6 0x135250dc53f0a8a)))) (q (q (q (w 0x271e4e3840514a2 0x14e029866d11c9 0xccc26a88b30b99 0xdc0f2466d897a) (w 0xafa459c50d0a16 0x28ca528c2ed059a 0xdfa519c57703fa 0x120c1bf4a718a4e)) (q (w 0x148c51d4a73890e 0x142c1d389f49477 0x29de32a835c94eb 0x123e247848d06fd) (w 0x1e8c26485af0f29 0x16b43ce4a798f2e 0x29f6226895c94f7 0x216253fc51d13ee))) (q (q (w 0x257242cc44907da 0x2572540c3750a4e 0xcb41ac4a838a46 0x2a1e355851a950b) (w 0xaf2544c32d06b5 0xc7c15ec3230182 0xdd41d7895c9517 0x2a3e28a850a951b)) (q (w 0x246a548c5af0f45 0xacc1764937926e 0x10144c84a9381f2 0x16c417c878a952b) (w 0x16a45198557140e 0x1e6c28e89f712ba 0x257c2b34a978f46 0x238c34d89230b8e))))) (q (q (q (q (w 0x10644d4495f8d2e 0x26a60b3849b01ae 0x3e41938a651235 0x160c23985cb01f6) (w 0x2a662d8878b0832 0x281c3c6834514d1 0x45408d87190256 0x26a629285031352)) (q (w 0x9cc038821b049d 0xcb448b835d0f1a 0x172c503878f064e 0x170c2ce82f905ea) (w 0x1cec3d282f11352 0x245c541837e922f 0x29e4249879b0dc2 0x1c6454c878c922f))) (q (q (w 0x215c08d812b0702 0x23e42598499093a 0x1a5c4718695118a 0x35c20c84729353) (w 0xc82534c1670936 0x281c541c3430556 0x4ac38c878d0436 0x29a454cc1150236)) (q (w 0xee42a1853f0a06 0xde44ae85251352 0x238c4af8547122e 0x1a5c32a860b118a) (w 0x1e6c26a86a10d2a 0x102c2d8878b0966 0x1e9453c873b0f42 0x16c43c589e90f46)))) (q (q (q (w 0x2a443ca873b152e 0x245e3d18a7b0f46 0x262a296c52d140d 0x27bc35f85811252) (w 0x1e8420585490ace 0x14542d6879d0a3a 0x12cc3cf83bd0f46 0x10142f149a994f2)) (q (w 0x171c2bd86e713d3 0x15762a3855d048e 0x1524534c95f09a9 0x157451987a10816) (w 0x281c37a878f0306 0x16a417c82fb05ea 0x170c3c583790b3a 0x1e8c3cd85b112ba))) (q (q (w 0x26a453c84b30f3e 0x284a2aec9170f4a 0x17042ae49178836 0x284e1788a069353) (w 0x28ce2bd82950536 0x2a46202840b0f42 0x172c1938a65126d 0x4542c187190f1a)) (q (w 0x13740f1811b0256 0x144439d89a10932 0x16bc3ca84690a16 0x23143d185b10f16) (w 0x134434b88e30d2a 0xe8a38cc4750966 0x183401e83850a32 0x83c30f85d50cb6)))))) (q (q (q (q (q (w 0x172c18b854f065e 0x107c2c384970b8e 0x1e443cc85830836 0xf61df83bd0eb2) (w 0x28121c2c32d11d9 0xe8e2a183230a8e 0x150c1dfc21b1425 0xf42e3878d0a8e)) (q (w 0xee42d8878b0b06 0xe8a01ec3bd0f3e 0x454095878d077e 0x1e842098a328747) (w 0x7641d1849b007a 0x1e7c23485110e76 0x238c38c83b9077a 0x1a5c34c85e5118a))) (q (q (w 0x2a4426886a10d2a 0x122c1e986f51352 0x16c43ca878b14e6 0x29e43cd84b30b5e) (w 0xf62ae84750f46 0x1e921d1c8c70939 0xf63d18a7b007a 0xe9c53a84670795)) (q (w 0x16521d3c86909be 0x11941e543bf8b7e 0x1e742d98795090e 0xe9e01e85c1074e) (w 0x135220dc8c50931 0x1a5c1ff856d13ca 0xfac1f286771246 0xee4370868d1202)))) (q (q (q (w 0x29643518a310816 0x137c28e85230f42 0x14543d284b30926 0x1b0410e852c88cf) (w 0x121e2378a0d0796 0x125e1e583a908e5 0x162c24d89771531 0x1cec24384970832)) (q (w 0x14662028578890f 0x125c3c689b31419 0x127420c81150256 0x1a5c4fc44978932) (w 0x1cec24b852d9202 0x269c4b944978816 0x14b439d454f89aa 0xee429f8543090e))) (q (q (w 0x15e224bc40b092e 0x1576202852d852a 0x126448086970a9d 0x121c4f689d08a9f) (w 0x14fc2a189250476 0x157439d854f0772 0xf2c20c842506fe 0x1e842948527140e)) (q (w 0xf2e178879b092e 0x102c4af8a4509a9 0x158c3d082470496 0x151c35183730a4e) (w 0x1e2c3d284b30796 0xe9c233879d0b6a 0x119c3ce89b9007a 0x24e42e543cb807a))))) (q (q (q (q (w 0xad410d831e88cf 0xc9c196878d090f 0x281c37a818308ce 0xbd417c82fb0f1e) (w 0x153e4f588b2892f 0x1e2c2da879d09be 0x170c2ce85a5092e 0xe9c01e84b30796)) (q (w 0x290c52c43a78f4a 0x16cc3ce851d0a46 0x15121e5c4c90f2a 0x10bc252891b043a) (w 0xbc41728a070b36 0x187e217859a892f 0x26c428681e3092d 0x16cc3c5879d09be))) (q (q (w 0xf2c26487950b6e 0xe9e01e83a70f2e 0x1e74057851d136d 0x276a1e5c7590f22) (w 0x164a24bc40b0a92 0xf2c27c84e108ca 0xef401e857f08aa 0x1e7c23a84b30b76)) (q (w 0xf2c28e89ba8797 0x1e7c28a84970f42 0x1a821e5c4b308ea 0x1a66269849794ee) (w 0x15ec3c782730306 0x101420587a1147a 0x15fc3ac8791015e 0xa6c2bd46a3807a)))) (q (q (q (w 0x60c19686888e33 0x1a263c784990f1a 0x165417a8419056a 0x1e66259803d0b26) (w 0x1e6e2ad82950af9 0x16d43c585bf0f31 0x115424586f50d46 0x13841de84750966)) (q (w 0x122c37a86a309f2 0x11d43cf83bd08aa 0x271a1e5c3cb0966 0xeb45364799865a) (w 0x1e941e5863c9237 0x117c24c43cb874e 0x1a5447c88c510ae 0x1bd222fc40b09a2))) (q (q (w 0xbd420c82b50d12 0xf42c9859505f6 0x58c24e463d8966 0x1afc47c88c507fe) (w 0x15244af856709aa 0x58e25983bd0816 0x16d43c585bd0c79 0x1e8428e879d09c2)) (q (w 0x14543cf83bd02c6 0x231421b84988c7b 0x13ec26886df0cba 0x58c45c895f0b8e) (w 0x12cc1de840b0a92 0x156c503416388aa 0x1bd44ba85750612 0x1e4405786a3080a))))))) (q (q (q (q (q (q (w 0xef401e857f0eb2 0x2be3d284b30f3e 0x11f432e8547099d 0xef401e857f08fe) (w 0x24c429a44cf8966 0x1a5432a892906ba 0x1e6c4ba465d8d42 0x197426a8689880a)) (q (w 0x1e3c26d873b02f6 0xc2418388b3140e 0x2bc26786f505f6 0x115425983bd0f3a) (w 0x16740b187a10b4a 0x1e7c3d2863d0b86 0x274a057c03d0afe 0x1acc2be867709fe))) (q (q (w 0x824120823b0d1a 0xad420c89df0932 0x119c196878d1302 0x281c37a878f0306) (w 0x1e2c17c82fb05ea 0x2bc27c85b509c2 0x16742d281630f42 0xef401e857f0b86)) (q (w 0x1e9431e84b30f3e 0x117c22c89e2815f 0x14743d0840b0a92 0x1e7425983bd0a2a) (w 0xad443341638b66 0xcb4462878d093a 0x134c2338695064e 0x1bd43c7847b0306)))) (q (q (q (w 0x170c2ce82fb05ea 0x1e2c0b184b3007a 0x1e9405787950b6e 0xe9c1e5879f077a) (w 0x58e06e8166815f 0x1ad21e5c6590385 0x60c26b445f9176 0x1bd43c7847b099f)) (q (w 0x22ec31ec2fb05ea 0x14542a485670d8e 0x1e7428e87a10816 0x197615a83208cb3) (w 0x283c193832d0f1a 0x1a840c1865506b2 0xbd431e86f50f1e 0x102c01ec03d05f6))) (q (q (w 0x13243ca85b70f16 0x1a24503463d8f4a 0x1e8417c82f1007a 0x16cc3c586590c7a) (w 0x1e9426487950b6e 0xe9c05787970f3e 0x2be2058a20807b 0xe9e2d282af0b2d)) (q (w 0x18f610d89250645 0x19662ab82950aed 0x1a262c98a010b29 0x89a351c1650935) (w 0x155c29646c78482 0x1bd617d854e8a5b 0x1d6613d827d0bb9 0x1b3632f86cd0b41))))) (q (q (q (q (w 0x218a3c6c3e712b5 0x10ec366479b8c16 0x171c20682c98592 0x10944e1479d8b9a) (w 0x173416485c68f3f 0x1e8615c83248593 0x4ac24e898302d9 0xac615885968f4b)) (q (w 0x165245cc51d0de9 0x131c26b49318542 0x14424adc567126f 0x131c2b6497583c6) (w 0x26a64478320934f 0x1e4a464c8c90629 0x1ce44ff403d807a 0x26de01980fc9367))) (q (q (w 0x14da4dcc29106bd 0x48424d49bb8412 0x9bc0f084e093a7 0x12cc3df49db8442) (w 0xe16259838493bf 0x275a4f1c17b0e79 0x12f447649d7897a 0x22fc54449e58672)) (q (w 0x137c2a248bf8966 0x27e619985cc93db 0x1eb2500c20904d9 0x8d42e64a05810a) (w 0x21d643a825a846b 0x281e09181270bb5 0x175a506c33506b1 0x1762507c27504ee)))) (q (q (q (w 0xd62509c1250252 0x9dc0d743298652 0xb3c1924a2184ea 0x3c3af4a318646) (w 0x28ce00587b50022 0x15ea521c4db151d 0xa3c2bc4a45851e 0x112c220859294b3)) (q (w 0x29b6044826e94cb 0xc8a53cc28f04d9 0xe8c2684a7b8442 0x15cc13743a38256) (w 0xa141364a8f8a0a 0x2a5e22084309523 0x228e13788a304e1 0x100a54cc1d70a19))) (q (q (w 0x231c24c4a9b8772 0xf3a54fc4d3153b 0x2a862a2854107d2 0x28ca551c8fb07fd) (w 0xa444fe4a338f6a 0x2a9615c832093fb 0x2a9e1a483471465 0x2de0ae80b702c1)) (q (w 0x28410383b5004d 0x2aae0fd81ea9553 0x2ab615785a50b29 0xc7a557c1d704d1) (w 0x5a2558c3230182 0x190c4aa4ab38236 0x170a321c3331256 0x904136492b94fa)))))) (q (q (q (q (q (w 0x21fa2b8c93d0ae2 0xd4243fc9570416 0x66a53ec243059e 0xb4c15d4ab5817a) (w 0x9c255bc59b0b26 0x15da55cc199032e 0x7ec0f24abb8482 0x14fa55ec50b0a26)) (q (w 0x2942363c5450d8e 0x7244a24abf92ca 0x131c26c41c9839e 0x11d42e144d992ae) (w 0x158a561c59d1583 0xbc5284ac58496 0xc42894ac7957e 0xecc1bf4ac9805e))) (q (q (w 0x2b3628e850c9597 0x2b3e151832f0621 0x1512568c5431051 0x21121f4c54107d2) (w 0x1ea2569c81d0b66 0x2b5e3f28ad58b6a 0x2b663d685b51011 0x2b6e3dd85b51089)) (q (w 0x135a4adc40b12b5 0x2b762058aa39546 0x1d1a56fc2791231 0x16d43d74ae1810a) (w 0x16dc3db4ae38b66 0x1d1a571cae31032 0x10ac5714ae582f2 0x11943444ae78b26)))) (q (q (q (w 0x2996532859315ce 0x29d2573c4bd09a5 0x29942c984650b82 0x2ba606e891894cb) (w 0x204a575c5570a81 0xc8a576c7b10b6e 0x92c2a2897992f2 0xfa41bf84270a82)) (q (w 0x25dc16686d30436 0x13cc2ca80c51126 0x2bbe2c98a650b86 0xf3c00383911579) (w 0x164c252868895e3 0x2bcc215897895e7 0x15041258aef06ea 0x224c10d83e90a8a))) (q (q (w 0x13cc4bb82cd0da6 0x164c0628a650b86 0x17c04d49798b2a 0x2bbe016809a94cb) (w 0xc8a579c40b07fd 0x2b161f48541158a 0x2bd63ed80850e81 0x2bde10685d90c41)) (q (w 0x19aa57cc28d0fd5 0x2bee41e800f0016 0x2bf614382810015 0x1f34007800b0ec5) (w 0x2c0634f83fe95ff 0x2c0cc819704d1 0x1d340074b03801e 0x2c1e3a6800a960b))))) (q (q (q (q (w 0x2c165838b050cc1 0x9b4134805f1439 0x2bfe0088afe943b 0x2c0a583cab11439) (w 0x2c1c1914b038022 0x2c0c584c213160f 0x445824b0b8e9a 0x443b34b058e9a)) (q (w 0x84c10f800b161b 0x3c5864b0f8fc6 0x2872586c7e30016 0xfbc49e4b11850a) (w 0x2c4e2bb857b127b 0xc8258ac3bd0fbd 0xe4258bc325047a 0x137c2894b1994b6))) (q (q (w 0x2c7626f850c9637 0x2c7e0fe81f704d1 0x2c8613882171145 0x2c8e10989510645) (w 0x1cd252ac8f914a9 0x1c72592c4b3096a 0xef41fe4b27896a 0x2cae1de83fe9653)) (q (w 0x2a596c1dd05d9 0x20ba597c2ff060a 0x2c965928727097a 0x9ba598c54b0b8d) (w 0x8845504b3383ee 0x2cde1108544966b 0x27d2504c59d1411 0x14da59cc37709e6)))) (q (q (q (w 0x30c2cb4b3b89b6 0x15243a84b3d954a 0x2d061108b12967f 0x105a0eac1d514d9) (w 0x15be1f783af0ade 0x2d0e016803304dd 0x2c2a5a2c2411609 0x92c12381b7037a)) (q (w 0x2d2610b8aea968f 0x2d2e120824704d1 0x8aa5a6c40b09a9 0x2c7c115c26f00c2) (w 0x2d3e0fe81f7036e 0x2d4614a829b1609 0x12725a9c51d0aed 0x10541bf4b55877a))) (q (q (w 0x2d6628e874e96af 0xc525adca73152d 0x21ac439825b009e 0x82c29b4b5d8416) (w 0x2d862d9874696bf 0x14325b1c4b30e91 0x57c3894b658a4a 0x158c4ec824d0496)) (q (w 0x10c25b3c7570a8e 0x19825b4c3910012 0x2da25b5c38f085a 0x19825b4c37f0792) (w 0x299e533842f079a 0x9045b6c9eb1609 0xe3453383690a8a 0x16942d184df06e6))))))))) (q (q (q (q (q (q (q (q (w 0xda42928b4496df 0xdfc5b489f507d2 0x137c3a68b6b16de 0x89a5a2c5a50b46) (w 0x143401b81d7139e 0x2dbe26f8b050a4a 0x22cc01b82b70cc1 0x6dc10b85bd0a1a)) (q (w 0x1d341bf83e916de 0x137c2cd85a50b46 0x2dc62db873c96df 0xe343a38661056e) (w 0x2d142cd8b6f0712 0xab45b84b4589be 0x27125b7c4df0b2a 0x2c843638b69094a))) (q (q (w 0x25e24e2c4df0b26 0x2dbc58289c5056a 0x2b2401b89f50a4a 0x3143a38661071a) (w 0x2d142c9859516d6 0xe421c6c4df0e9a 0x2d6c2e1846d0a46 0x34003874d0b26)) (q (w 0x8742a283cd07d2 0x26a4e2c4df071a 0x168c1bf83a50756 0xfa402e8247138a) (w 0x2c1410e85450a82 0x253c3a682ad1362 0x2c121d5c4df071a 0x148c4f5854f168e)))) (q (q (q (w 0x273c2a083e906fe 0x1d342d185a50576 0xe34006800709be 0x137c1d589790756) (w 0xdfc1c48a668757 0x1c3a6854507d2 0xeac3be859b071a 0x8745b649c589be)) (q (w 0xeac2ca85a5138a 0xdfa1c6c4df071a 0x2c121d5c5550a3e 0x88c10e8abd1396) (w 0x137c28981fb000e 0x19824e2c38d10d2 0x165411380c503c2 0x6f42d28aad0b26))) (q (q (w 0x27141c684df0a26 0xe342de8868939f 0x1396272866094cf 0x299c2ca4b45818a) (w 0x2c1410d89c5168a 0x137c28981fb139e 0x2af2533c38d10d2 0x144c2728009056e)) (q (w 0x1394533859a89cb 0x273c58282170436 0x137c28981fb138a 0xaea4e2c38d10d2) (w 0x273e0de81df168e 0x148c1bf879f11b1 0x27141f4838d10d2 0x2d9a533c74d09be))))) (q (q (q (q (w 0xad439f84e500ce 0x109c223874914ce 0x1de43be8593139e 0x6f4291837f0b46) (w 0x144c434874d0ac6 0xee41f48541071a 0x139626f89c50a8a 0x198402e806702bd)) (q (w 0x27643898af103c2 0x1cfc21284270e92 0xabc16782d10b26 0x1de43be85a7055a) (w 0x147c57583ab160a 0x7ec3a6875709ca 0xfa41c688690a26 0x15042a385450772))) (q (q (w 0xdfa0fdc4df138a 0x164c2d182ad8a46 0xe34434874d018a 0x7ec26f89c507d2) (w 0x7ec3be82ac83f7 0xe3443489c507d2 0x5120fdc74d09be 0x6f41a742ad80ce)) (q (w 0x22d42e542cf869a 0x163c06282be85a3 0xef442742bf85a6 0x1bfc23d8800869b) (w 0xe3623d870e869f 0xeae137806104d1 0x139614c82931609 0x169e39e85b516b1)))) (q (q (q (w 0x271618282ff1609 0x1d3c4e7c1fb0ea9 0x58e0b8816294cf 0x2cbc00780110025) (w 0x2bae18282ff106a 0x13c427081d71605 0x13cc24885c295e3 0x2d161bb84f706fa)) (q (w 0xc84191821f1569 0xa641498a32956b 0x2d66502878a968f 0x135a5adc5b30f6d) (w 0x21456e4b678816 0x1a2e279868a96d3 0x2a42369c0110da5 0x3ec5964b6b842e))) (q (q (w 0x2a061bb8a80965b 0x1b3233fc3650cfd 0x64457b46cd89de 0x27960c089e495ef) (w 0x1b12499c1b71265 0x63c0e446c5837e 0x72615c8b3c831f 0x119a57fc7cd15fd)) (q (w 0x137c4f94b3d8672 0xef44ec49f390d2 0x2dbe1f283ce96db 0x2dc61bd84f50dc1) (w 0x13d42bb4b7389e2 0x152429b4b7589e6 0x2de60328a1c96ef 0x2dee15b80890331)))))) (q (q (q (q (q (w 0x150429f8069044d 0x2926524851a80d3 0x2df62a083e90ac5 0x3c55cc0111571) (w 0x2dfe140828715fa 0x127a58ccb190a25 0xef429d4b81877a 0x2e1605d813e9707)) (q (w 0x12a5c3c21704d1 0x2ec1904b89876a 0x1b6636c83209717 0x99e13382e5063d) (w 0x2c00780110339 0xaac3694b8d89e2 0x2e460088196971f 0x19125c9c4450b55))) (q (q (w 0x19c09f46458c1e 0x1ee25cacab10646 0x2e5e2a3854911de 0x164a5ccc221160d) (w 0x36c2ed442b8856 0x25544a489569737 0xc8c1a28b8e9293 0x2241384b9d864a)) (q (w 0x2e860c4835e973f 0xc725d1c2b5063d 0x1d64331431d8262 0x2e9e193831e974b) (w 0x14425d4c28304d9 0x26ba5d5c4e1071e 0x21c1384bad9246 0xc9402f8950975f)))) (q (q (q (w 0x90c1d54bb1863e 0x2df412385409767 0x2ede147826e976b 0x282624d8a090b95) (w 0x1d3a5dcc13b1439 0x1d425ddc73d0b6a 0x2efe3aa8bbd83f6 0x92c2b8808f06bd)) (q (w 0x15ec2bb83ef0aae 0x2e3418581e50526 0xb640fb82e90066 0x11c44fb850b0a22) (w 0x2e32174c51d08d6 0xbe45c6446b85fe 0x44379457185e2 0x1c1c0058707001e))) (q (q (w 0x2f0e231816a9783 0x4a371c6e30b2d 0x20d4008800f0016 0x2f161098ab08027) (w 0x2f1e008800b0331 0x1db25e4c4c91005 0x201c008800f0016 0x2f3608c87269797)) (q (w 0x22ca5e7c1691112 0x4ac5e64bd18a3a 0x265e1de8996979b 0x211a5e9c20904d1) (w 0x3743804bd58b6a 0x4ac38940ed81da 0x46c38e4bd78242 0x1cfc06f87c697b3))))) (q (q (q (q (w 0x37c3d74bdb8df2 0x1eb2076c0ed0dee 0x19925eec7b91656 0x20cc00780110016) (w 0x2bee0088afa97bf 0x230612d88c107fd 0x2d345f0c08510e1 0x2f96042840297c7)) (q (w 0xd625f3c27906b5 0x1541074be982ee 0x158a5f5c3110626 0x260c5134bed87ee) (w 0x168431986ce97df 0x207a319c2c5054e 0x170a367c5b10b6e 0xa7a5f8c4f709e6))) (q (q (w 0x15245af4bf383fa 0x2640ff829e97eb 0xa341af41ff813a 0xc041848bca853f) (w 0x2fe615a859697ef 0x2d2a464c8c90939 0x91c04e4bfb83be 0x101404e4bfd849a)) (q (w 0x5ec3a34bff82de 0x197a601c7dd1803 0xcd44e04c058972 0x12ec25c86629383) (w 0x24c62ce8930980f 0x3012604c3cd0a89 0x1d643534c058976 0x160420783ca9817)))) (q (q (q (w 0x17244ab84bb0972 0x1944471892312aa 0x135a1e5c35b0c9a 0x160620785670742) (w 0x171a1e5c5490795 0x2bcc4004c05980a 0x303e03b8c0d8772 0x12ec25c840b0785)) (q (w 0x87c5d843c38966 0x255c2c083c29763 0x238c49188bb12aa 0xd6c32686510ca6) (w 0x16d440c43c38a92 0x304e04288009823 0x20625ffc07717fd 0x30562da86cf09be))) (q (q (w 0x9b22a9c3e10aa5 0x2b241c84c178446 0xe1a1c8ca5b0a26 0x306e2ed8c198cd2) (w 0x2bca570cae104b5 0x12f43924c1d8772 0x2b861048ae0983f 0x229a610c08502d1)) (q (w 0x30542ca4c238542 0x173a612c81b0f5e 0x75c5b24c27824e 0x3044614c4df16cb) (w 0x1ebc61285a50ee2 0x1542612c81b042e 0x309436745518c1a 0x904589460d8f5e))))))) (q (q (q (q (q (q (w 0x20744858c2596a6 0xc043b84c2b89f2 0xa1448d84410922 0x207461589f70516) (w 0x14dc50a86b68923 0x8240bd84910a92 0x165c26d84e10a62 0x1d1c3ee832d0b2a)) (q (w 0x12463e3860d0a62 0x246e14582850ee1 0x2242615c81d1856 0x2b3c29b81c31816) (w 0x1b7c32a85e51252 0x30ac2a485c90dd2 0x16742da85a51032 0x1ebc3b788150922))) (q (q (w 0x14c410487dd065a 0x1b3c2bf87c70c1a 0x2ffc20144918f5e 0x23e41c0835907fa) (w 0x91c40088690caa 0x148c37486df049a 0xee41bf85c90ee2 0x30a42ce85a50a8e)) (q (w 0xfa42a085450efa 0x16d460a881912f2 0x1f7419687af102e 0x1b3c3d7460d9036) (w 0x1eba306c60d159f 0x14745224bff9822 0x151c48d8b52948b 0x27dc2ce85a50b92)))) (q (q (q (w 0x2914202886d08ea 0x1454561886c9817 0x1524057840b0b92 0x2004561cc0b103a) (w 0x194c47189231176 0x5ec1ac864d0ca2 0x1f745ff8747065a 0x1ebc24886cf0c1a)) (q (w 0x1df421844918f8e 0x1aec16444318b36 0x10dc1cd86cc8c1b 0x135426982a307aa) (w 0xc4c4d0849b0b96 0x18fc48088e30d2a 0x2ffe259860310b6 0x282647189011411))) (q (q (w 0x2802608c3490ee1 0x28060b4831500ee 0xd7c1a483030ee1 0x30b603b826e9857) (w 0x61e0c382fd1855 0x30a40eb822b155d 0x2e841a383490ee2 0xa342da88191857)) (q (w 0x1f1c3d781190e4a 0x1a545a64c2f8922 0x59c18380ec9863 0xe6c21f86cc9867) (w 0x13540a585cb07ba 0x30d625e84d30b9a 0xa8c40c8c2b0e4a 0x238c34a83130b6a))))) (q (q (q (q (w 0x180c42d85fd0c7e 0x1fc4617828d1866 0x12442bf87470f5e 0xa345d04c2b8f8e) (w 0xc9c3928491185f 0x30ae61587c70666 0xbf414382810ee1 0xd1c6084187830e)) (q (w 0x30466158ace850f 0x5e439281870e01 0x232c0b6418782ea 0x1d1c0c38c1082db) (w 0x30545da44918922 0x20645618c0b1036 0x173a465c8010b6a 0x8241354c0b81d2))) (q (q (w 0xb8c1888077038a 0x216c0a1887302d6 0x1c040768be90c96 0x1eba0a1c32d0f5e) (w 0x248c32688e31196 0x82432988bb0ca2 0xd6c32588730622 0x1244150832d04e6)) (q (w 0x27ec1bf426b8f8e 0x26442098415091e 0x1dc60e85449197 0x82440d826d182a) (w 0x248c45d83111586 0x194c43988f911c6 0xcb4325864d0ca2 0x20741ac85b51032)))) (q (q (q (w 0x16d440c88011196 0xcb415087af102e 0x1f1c13584910e8e 0x1f740bd87dd0e8e) (w 0x9ac0a14ac38e8e 0x1f1c561870102ee 0x1d1c3ee84910542 0x250a0a1c7af0d9e)) (q (w 0x29400e826b8736 0x172c1ef804d087e 0x5a40b384d309aa 0x22ec36f814d0296) (w 0x190443985ff0c12 0xccc08c84bd0626 0xd7c1828286809b 0x29824a1c28d0312))) (q (q (w 0x1c92561c12b0966 0xa840c3804d1286 0x20543b787c70922 0x50e3a381430fe2) (w 0x2aaa0c3c9831331 0xb7c1894491805e 0x12d44e9494390e6 0x2aae184877093a7)) (q (w 0xf1a608c9cd0af1 0x50c4104a47948e 0xcb41e58bf48287 0xe7c60343cb84f2) (w 0x1fc4368105140e 0x271c450816708ea 0x2fcc38080ed13ee 0x1fc40de82d90602)))))) (q (q (q (q (q (w 0x192c42d876f102a 0x194c45d864f0bea 0x20640bd82731512 0x1e543ee832d0b6a) (w 0xb74453439f8f5e 0x23cc40d820b04b2 0x1dc4123823b159e 0x7f42da8819073e)) (q (w 0x192c43587950f5e 0x1d1c0bd82731512 0xb74188439f8fba 0xe7c4104bf584b2) (w 0x167423a89f6873f 0x151c20285c910da 0x20744858b530af6 0x16f42a74c1d9032))) (q (q (w 0xf2c40d8c1512f2 0x24a447188bb183a 0x192c32686531032 0x1fc41ac85b5159e) (w 0xcb43ca87af102a 0xf2e3ee874702f6 0xf2a567c085128d 0x50c3e38821073e)) (q (w 0xf2e13c881c873f 0x30ae2aa84130eb5 0x2fd6435887317e9 0xcb45fa864b1121) (w 0xecc1f9837e9123 0xc1c38043b38af2 0x18a45fac6091142 0xc445fa86409867)))) (q (q (q (w 0x304c619825f05ba 0xe7c3e381430f2a 0x48c6134bf58f5e 0x309c0b68316984f) (w 0xb8416e81c70bae 0x30cc12f416d8396 0x1dbc40a87f102da 0xcbc19887af0f2a)) (q (w 0x50c3ca8bf51826 0x5b61cf87c71042 0xfa41bf85230a9d 0x305440c89790b46) (w 0x824105881b0b6a 0x1ebc3e3881702da 0x1ebc36781430f2a 0x39460541438e8e))) (q (q (w 0x71e25985ca82db 0x146a0e5c0c50575 0x8dc2b58569073a 0x3b43a342378466) (w 0xe7622483b285bb 0xe7e259812b1411 0x59c0b58081140d 0x4ac31a839e8767)) (q (w 0x192c3268873073f 0x2fd61de86ea8a9f 0x135c2ce85151581 0x248c45d85c9135e) (w 0x1934328865311c6 0x151c52c4ac18816 0x13542e6881d080a 0x22ec32688e3169a))))) (q (q (q (q (w 0x101452b4c0b8ca6 0x85c2bc826d0a86 0x1dc252bc2850aae 0x1b32609c2f105f2) (w 0x14a42e487710582 0x10242bc857b0a8e 0x304a619c7f1080a 0x295e32588f914ae)) (q (w 0x14e28b84fb00a5 0x145e1368c0f0a85 0x145e28b82171825 0xe8402983710c25) (w 0x151c28b82730ada 0x20742058ac109ae 0x20543f8853114ae 0x23e4249857f05b6))) (q (q (w 0x22ec32889230c96 0x302c25c84bb0ca6 0x36c0c2870080a7 0x92c1d98a0702ba) (w 0x30cc2bc8c0700e2 0x20543f884050812 0x12e425d84ad0ede 0xdc608a84bd0e4a)) (q (w 0x301c1d980db140d 0xbec38043b388fe 0x28041b884d70766 0x1dbc40a87f1051e) (w 0x21cc42d81430afe 0x22ec32688e30c96 0xdc63e38c0b0ca6 0xdc440e85491581)))) (q (q (q (w 0xcb41ac80531036 0x5ec0a187c71042 0x109c36040539002 0x14a4293837f0ee2) (w 0x15e42bd85570aaa 0x85c2a14371902e 0x184434384808a2f 0x1d1c02984ca8c27)) (q (w 0x8ec123854280a7 0x2d741e185388d0f 0x192c494820b0a92 0xf0e196827906b6) (w 0x172c21c80b10c65 0x240447183130936 0x4ac44486030c7e 0x156c53840b18966))) (q (q (w 0x2d5a319c5790af6 0x280631984138826 0x21ac0b5888704bd 0x229c32582a110b6) (w 0x221e0bd832d06b2 0x2a6a453c81b0416 0x304c2dc86870a02 0x5a412e8021140e)) (q (w 0x216c43588f91036 0x251c457864b0416 0x1dbc3f8827306b6 0x14c3ca8801010a) (w 0xcb42bf874702f6 0x1f1c0a182db1042 0x82452a85428b73 0xd6444385570c96)))))))) (q (q (q (q (q (q (q (w 0x1f1c410832d1826 0x1014042817b0286 0x214058881306e2 0x5ec02987951002) (w 0x2084196857f0e8e 0x16e43e3814305b6 0x1e544008085114e 0x50c410874700a6)) (q (w 0x30342a140b18f8e 0x82440d88f90a8e 0x251c43f864b1582 0x207413c840b06b6) (w 0x1e5440080850162 0xcb43a3817b00a6 0x3042029c7c71042 0x82c18840b18a8e))) (q (q (w 0x6a416286bb06e3 0x172c1ee843b0d9a 0xe6c43988e30b9a 0x22fc1c2864b0c9a) (w 0xb16259832d06b6 0x238c45d80b10b99 0x1dc2058c64d0ca6 0x30721c2c29b052a)) (q (w 0x194c47188bb0b5a 0x15942dcc32d0c9a 0x2084196828f06b2 0x1e54029881f0f8e) (w 0x16b440c46bb8e8e 0xa0c13481df110f 0x14c40f8c13042e 0x272453c1430f2a)))) (q (q (q (w 0x1d642b448bf80e2 0x22a4331859f0a2a 0x12ec25c85c90b02 0x238c49188bb1032) (w 0x1944329891f1392 0xbec1ac87010c9a 0xcb43b788150fe2 0x1e5440f81430f8e)) (q (w 0x206c2a4805309ba 0x1aec40e8821114e 0x50c14a8c128b3f 0x2d4c44346bb903a) (w 0x207c0a18c130aae 0x1f7440e86bb00a6 0x5a41d984d68d77 0x2004042840b169a))) (q (q (w 0x20543f882fb0e02 0x194c45d885b0286 0x9e41ad864b0ede 0x167c3e38821065a) (w 0xece3a387dd0d76 0x304c1ac82950b71 0x1f1c410832d0286 0xf0c40e8053103e)) (q (w 0x1fc43a383b31036 0x167c41087c7102a 0x14e3ee8c010fba 0xece28f84150af5) (w 0x1dc228fc0851111 0xbbc17982871372 0xaa2143c14300a6 0xd1451942a98ed2))))) (q (q (q (q (w 0x21c426b42ef8686 0x2e741098b8e85e7 0x16e610f8a628b3f 0x2c007819705d9) (w 0x1d7a35dcb8f0022 0x8f41a84769810e 0x4ba3b7c321064a 0x97a097c5d50bf2)) (q (w 0x28822eac16b110a 0x90419145f98bb2 0x21440847958496 0x26a438c169102b) (w 0x14a43dd4885880a 0x9bc01e48879466 0x9cc03b81c504ae 0x64c05682a884af))) (q (q (w 0x134c230886e815b 0x117450b42a9934a 0x1002154c2a908ae 0x1a5430588f91786) (w 0x1164484486f8d42 0x116643784d708ba 0xfa2322c6450675 0x15642a1486f89be)) (q (w 0x16dc2d787bc8ab3 0x242619c8722914f 0x285e4298b531091 0x1dc0428b230079) (w 0x1ec040812e94ab 0x295e1108b9e825f 0x271c3dd89d51699 0x12f43d685b30f6e)))) (q (q (q (w 0x298e2db871b0672 0x2d4a538c18502de 0x237a54dc24b0486 0x16bc3994a7194e2) (w 0x2c8e14a8a009583 0x15625abc2fb14e1 0x2d5c46a45598436 0x23c53c48d585f6)) (q (w 0x1edc28e87ba96af 0x25f608d897c96bb 0x144246ac18b11a9 0x53c1904b9f8a4a) (w 0x16dc5ad4c0182a6 0x1c66294871896b7 0x1bda605c2131751 0x281439e4c0d8b6e))) (q (q (w 0x3b40428ade940b 0x235c39e87ad0f76 0x2d6a607c4550b6e 0x24cc20a88a713e6) (w 0x27ce22a8c0f0af6 0x16dc45382b90ebd 0xf413783ab0112 0x7dc0fe820513e6)) (q (w 0x23540b782cd0616 0x3b407186ee914f 0x1a944c840e388aa 0x135c202840b10a2) (w 0x27ce15a864b0d2a 0x37c5adc08502d5 0x27cc42d8755181f 0x23c40b7803d101e)))))) (q (q (q (q (q (w 0xad42d7884708aa 0xbe42cf49f38b66 0x27cc5a284cb0272 0xad42d7838d0e1e) (w 0x63422a88d5114e 0x74c137459f91aa 0x3c5e348a78512 0x2f1e4bb8b8c93e7)) (q (w 0x3046008800f027d 0x307614a829b0da5 0x25f2619ca131441 0x247441e497d896a) (w 0x6f412082bc986f 0x1b6636c831e857b 0x30e6294829b0aed 0x150257dc83d15f5))) (q (q (w 0x1eea61dcb8d13e6 0x14ac2bd4c3d8816 0x279e13c89e6987f 0x2d32620c3cd0a85) (w 0x31164f38c43898e 0x131e5a684c7135d 0x311e3d685b1101d 0x2d32624c27915e9)) (q (w 0x26824d3c40b134e 0x9e44d34c4b877a 0xe161c28578989b 0x313e13c8a011039) (w 0xe125b1cb630ead 0x454202881d0f2a 0x22ec0b484d5169a 0x2624325865310b6)))) (q (q (q (w 0x1d1c39284bd010a 0x6f43ee88011042 0x52c1658c34870b 0x17f447188bb0afe) (w 0x119c3268653188e 0x1c8c08d83391312 0x20443a287db0fde 0xfec26a45fd9792)) (q (w 0x194c46288bb1342 0x1d2438989890c96 0xfee57a80850eae 0x30d6398833910a5) (w 0x2ac404d805f027d 0x30d42bc8241049a 0x13541938273080a 0x1a541ac888306ba))) (q (q (w 0x86c4f64ab18c96 0x16d43a887550e9e 0x119c1dc83bd0b06 0x1c4c4d0849b0672) (w 0x5a43ab873d0e92 0x454558885b118a 0xeec204860c9563 0x13545a684d3086e)) (q (w 0x16c44cc8a271342 0x216c48088e30d2a 0x1c7c3d481690c06 0x1f643f687410fbe) (w 0x4541fd8ab10fc2 0x102426a460d845a 0x1a1421d88bb0902 0x26242e784670ca6))))) (q (q (q (q (w 0x1c4c08e833913ae 0x1d5c39b87430e92 0x2954041807d07f6 0x30d4139851880fb) (w 0xd64441835d09aa 0x20aa041c64b0d2a 0x220a1fdc7310236 0x1aa240cb4d117a)) (q (w 0xe4062819b0432 0x10041dc838108e6 0x101404a808f07fe 0xa545a9857903ce) (w 0x5a2035c795036e 0x1204035875307f6 0x1f4041885b11f2 0x17f4306876f0f2a))) (q (q (w 0x5bc01e83850992 0x2d343f4407d837a 0x216c33b869500d6 0x2bd438f8ab30c0e) (w 0x1dbc03e87410fbe 0x132459285fd0c1a 0x6f401e816f070a 0x444085810f030a)) (q (w 0xc92035c8d501fe 0x252203ec6d313e6 0x1d4c3a8840b04f2 0x1d3c3aa89c703f6) (w 0x1c4c19c85b50b62 0x1dba041c7570e7a 0xc041848c110da6 0x256265848b17e2)))) (q (q (q (w 0x25426483011555 0x23540358185012b 0x43e43e864a80d7 0xd720c3c1871565) (w 0x14cc568410f821e 0x2d341dc84950a8e 0x22ec0b48af313ce 0x82442d88f91246)) (q (w 0x251c32586510ca6 0x1466042827906b6 0x2aca035c2fb00d5 0x16945c645338c16) (w 0xaa609582a88bfb 0x235c0358a7100a5 0x232c407460d85f6 0x48439146859012))) (q (q (w 0xcb45ff487d9006 0x26442da87ce91ab 0x1014325835d04e6 0x2acc42d869509aa) (w 0x295417d87a694ab 0x216c34a8b4d0fa6 0x1c740428b271566 0xc5252ac7c50f92)) (q (w 0x194c320835b04aa 0x2941ef826a84ab 0x218c26a84d3087a 0x182445d814b029a) (w 0xcac25a82550bfe 0x20145e4887d0e46 0x21403c87ef0ed6 0x1c9a052c4c900fe))))))) (q (q (q (q (q (q (w 0x2f3c42d864b0daa 0x1cd2135c4c9014a 0x1c8438d85b111aa 0xbec42d864b0daa) (w 0x2945e7826b0256 0x5bc52a84c9007a 0x1834264806b007a 0x192c1ac40a5830a)) (q (w 0xf7e325835c84d7 0x1c4c041c4b50105 0x1d1426482fb0e92 0xf40b780a5030a) (w 0x10dc30940a58c1a 0x1f8426a84d30812 0x1bac1dd84b50fb2 0x61438f84b513a6))) (q (q (w 0x180c42d89010d2a 0x1f6c57a87df1112 0x132405287c10e82 0x1ac01e860d08aa) (w 0x97a035c0ff02de 0xf7450f40a58412 0x22fa1eec5c70b96 0x16dc3d6443d852a)) (q (w 0xc8a306c8010bff 0x1c40ae46138432 0x1c004813e90fb 0x23564f48652917f) (w 0x274e1ac88831869 0x27a63ca821b0a81 0x55a306c2fb0c19 0x287e1a28323047e)))) (q (q (q (w 0x1eea309c3450c25 0x8ec13c8a010b6e 0x287c191810f01a2 0x29560bd81bf068a) (w 0x2954538c5b71465 0x8ec6274a55810a 0x287c191810f01a2 0x295440b8771068a)) (q (w 0x2140bd893f0612 0x132c0358139007a 0x270460340d18c1a 0x34617d80d08c1b) (w 0x298a52ac4bd0e65 0x344531c8df02f6 0x2aac1c280949557 0x256068803d02f6))) (q (q (w 0x252068c2d30da5 0x240a2409585f6 0xc9c12742d3800e 0x3c5e88664870b) (w 0x2aae0058011171a 0x17fe04a85ff00a5 0x9cc050840508b1 0x5ec0d9804306ba)) (q (w 0x1162558c071010a 0x2bfa568c5b7187a 0xc241ac8789065a 0x192c0358ab10602) (w 0x21408a816910b6 0x132c0bd81370266 0xf404a80530bfe 0x2ffe2db87b49563))))) (q (q (q (q (w 0x1004436845b02d5 0x101442d88f91176 0xd64050864b0ca6 0x5641938243021a) (w 0x436038817b02ba 0x12fc591817b15a1 0x2ffc2658085021a 0xc24538410d807a)) (q (w 0x1ac558810d0602 0xbec04a80530bfe 0x2545318052821b 0xaa204ac2fb021a) (w 0xcb4408410d8966 0xf1602b83c488b7 0x23cc556821b1795 0x151c2a4880b09be))) (q (q (w 0x20143f7840d0592 0x17f225fc39b101e 0x20344fb88b9087a 0x134c26a8405097e) (w 0x194c03b88e31176 0xc241ae810f0c9a 0x16d42d88809101e 0x204425983390e46)) (q (w 0x2f24245817b007a 0x25403583270f5a 0x135425f880c80d7 0x238c25989c711da) (w 0xd6c32988bb0c9a 0x16c440483091022 0x2f240bd806b0b6a 0x1a12035c0950f5a)))) (q (q (q (w 0x9e440685b50b62 0xf43d6806b04e6 0xbec04a848b17e2 0x192c170862480d7) (w 0x12fe1ae843d9232 0x43a2fec08502f6 0x43e042817b064e 0x10ec204894b0805)) (q (w 0x135428081cf024a 0x1edc0b4825d0b96 0x21ac47c88e31176 0x193432989c710b6) (w 0xd6c47687bb0c96 0x1ec4259810f0a32 0x5ec2fe87b30eba 0x1efa087c03d010a))) (q (q (w 0xf4264810f0bfa 0x209c465882c821f 0x20ac5f885b50b62 0x122c26487b1039f) (w 0x1fdc2fc45ff812a 0x28ac2a845f99062 0x102433182c9086e 0x1a5426984d5080e)) (q (w 0x180c42d890111c6 0x4a40b645518966 0x283c2a8816b02d2 0x20dc3bf87fb1382) (w 0x9d413c808502f6 0xb220b6c33504ee 0x26442a388310fee 0x101420384090af2)))))) (q (q (q (q (w 0x238c34a84d309aa 0x17e2312c60310b6 0x135420289910eee 0x82412f86291176) (w 0x3a408a81290646 0x5ac0b482e101ca 0x16d42d8816d0c4a 0x214259827302f6)) (q (w 0x1eda072c335064e 0x1a542d684d5152a 0x1ecc259885b0aa2 0x3a63dd87ab0eba) (w 0x1ee42bd821b110d 0x100c20083bd080a 0x82412f86290cf2 0xc8c18080210046))) (q (q (w 0x5ac0b481151426 0x1eec4e08a2101d2 0x3943d9875d0f56 0x9cc0bd8327066a) (w 0x21413b827504f2 0xfec1a286d281cb 0x25dc1808323064a 0x21ac12f82090162)) (q (w 0xd64233864b0b3a 0x5ac0b482e1022a 0x2145f8817b1432 0xd62074c27904e6) (w 0x39407487bb0162 0x122c264817b0966 0x1e22058c27904e6 0xd32072c735068a)))) (q (q (q (w 0x101455583ff0aae 0x15ec2bb83010612 0x214c2458bf1120a 0x181c33b85b501d3) (w 0x19e4074416d8f7e 0x16d4170825f0c52 0x1efc1918209007a 0x5b40b58169022a)) (q (w 0x392074c03d010a 0xd64325885b1566 0x3a419383010612 0x2140bd85ff0162) (w 0x1ac087827904e6 0x1ae17d803d012a 0x134a058c4b31021 0x9e40e740e593be))) (w 0x2f2401e85fd04e6 0x13243d8848b0992 0xe985f6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1053941280395296874),(19,62871522110316105037971596),(30,1425454),(36,116561924137097),(38,2535548808413768843689140559274013),(41,117660630597718),(52,8707921672960638042284),(53,7084391993102565908511),(62,8412557569709464420506),(65,3691784812662838330360444544598045),(74,7896071250343923032095),(82,1360181098864492558),(86,282270278373146871828672757766),(87,13577366650333239771215),(88,6241869902),(89,127242468005662085500534803),(91,8117414157133615882380),(104,1103507265045233832),(113,819738700904062999),(114,12987327533057390854176),(116,7932883662148949516319),(118,963870386016215063),(134,4612095893826194112543),(151,14955417426364607916704153666395979791),(160,119859250954395),(161,117660227911766),(177,10551785325185745502233),(195,264946977058585738679398146062),(199,2089335797133173826439968242941962),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,99515601338502),(225,194621209362531),(227,1711436585662898236),(228,1099011912359174291),(229,950361788171845811),(232,10847144912192706764806),(234,96768768680071),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(252,109962371203209),(253,133606435250206),(255,594274090083935937877033205900),(262,10994520702001000833034),(263,10994736874783114616842),(264,10994736881380184383498),(275,837765199746654346),(276,1053937981860438154),(277,70729023428980979902275750),(282,14020088496554242351149),(283,111234457569241792030023720),(298,1059696320886729280101571313679),(299,3288653839),(307,56826413428426639160983694),(309,226503757889568),(323,963872585577373782),(335,106115489980576),(339,11289920813158069854226),(340,3394610784961363705887),(342,981896331680506002),(344,1099011913835520147),(349,837769598330101906),(350,73148756690155549895319725),(351,134704335896755),(354,170160127231286657905218005720523048607776),(356,63140865383266934065693321275441217602),(359,105565801365660),(360,4612208486567066959904),(361,119859250946183),(366,963870386016665623),(372,1085494518218948759),(375,6973711533059362496566),(377,3246987262537337323534),(398,6936818042713054355603),(404,1441187618846318624),(422,1053910488633172043),(423,117657945448526),(436,1094504467595583690),(440,11585037196439035723823),(450,8707655931444491026493),(451,12027736550504451858438),(454,1089954680358510679),(456,1040455773099180175),(462,8892357585753643548848),(463,1032536902406527517464153514015),(465,27808651554918638796890143),(467,133604757168309),(469,96768768655499),(473,132506654941360),(479,133605831155890),(481,2535581007247792619714919440703520),(482,12175328513094859710491),(483,12175328519691929477130),(485,8855400972984204533807),(494,517249969260297448407461202620828797698114),(495,226503757791264),(500,129207784546474),(509,8855419025868774957083),(521,132506453704913),(525,1860037229746470986),(528,12470512451469814947858),(529,68916704768357243251392650),(533,1099011914909573335),(536,8966135553199758000274),(542,794777152295140920940162179086),(556,3210093800228508655630),(557,42885316059195),(559,2974049),(563,4612208486566060326944),(565,124807523172520),(576,4169378535259148509216),(578,1026940026482163865),(579,8966176069101918019757),(580,1040432131049119914),(583,125358889861273),(584,1049465169229701263),(587,194068164771872),(607,19647073926784454924427278),(610,14832844956),(611,4169450606598893985824),(615,1585315452715278361),(620,309519165923766793322409361440),(622,16242262243),(624,15705358563),(625,16242229475),(626,1085473625149415454),(651,1062978718233125037),(652,539776012197708243740595060767),(653,1621353597059530792),(655,86441553765684210439553055),(662,132506923434157),(663,1080992019110232232),(665,15975290212992829071374),(679,97025262704693799339647007),(681,2515288693821595332952751874785324),(684,1058458625931436205),(686,132506990256209),(687,131957302050988),(688,8892384613399460028624),(689,131957301805228),(695,15906709713),(696,15235211436),(704,13578388967448719728672),(719,864793944806137943),(720,1675403390463148084),(723,132506789003294),(725,134706416484532),(732,846779546028187787),(743,14351864145614343323654),(744,1860046026913366058),(745,14499438098204019736582),(746,14206428078128464511811598),(747,14315123789751604543522),(748,14942159955973048975366),(749,15089733908562725388294),(750,15089887040847405711394),(751,3449143),(752,3023169),(753,235851418828832),(754,3547451),(755,309519165923766794971811274812),(757,3350793),(758,14499591230488700059682),(759,3350805),(762,3449113),(763,3547417),(766,2914878327861679611935),(768,3023135),(772,3514655),(773,3547423),(774,2535548816574497813508442351271970),(775,14794739135668052885538),(776,14499591248083033849922),(777,842268248611438731),(778,1819516928466272310),(779,846779546028261515),(780,3186983),(782,3186987),(783,1094498968963268755),(785,3350827),(787,3481903),(789,3547439),(790,3350833),(791,282280554095039643588122443794),(793,8892357580805236981933),(794,1414228693312036890),(795,157786093256736),(797,3547447),(798,1058456975657246874),(799,3416379),(801,309519165923766777377276010522),(802,2515266397298923014271456770277404),(803,3350845),(804,80273610948675),(810,3547457),(811,3187015),(812,132506923630765),(813,14647165200672710262850),(814,1094478076094898330),(815,14942313105852063088706),(816,80273610948638),(817,15052993570294320398402),(818,1035908187906162790),(821,1089951383434608754),(822,4612172451171568713757),(825,3023183),(827,3481935),(828,3514703),(831,282280555275775397087943393298),(833,1080944184179867760),(835,129206173704365),(836,9003105606939157643476),(837,1080992019110232231),(839,3514715),(841,702641815480746012),(844,414379548592177184),(846,1099011914909311159),(847,2842959),(849,104575478007447634317598735),(850,175933739245600),(855,1860046026913169450),(856,3416427),(857,32342381650910976496230442),(860,132504104698016),(861,68915671624575129729958038),(862,1878034033922162714),(864,133604757135541),(865,3481963),(866,8892375597952793968813),(867,8670987639222433071242),(870,35365286459720864111280180),(871,16242098231),(872,11585118278274758623261),(873,1026919683100868776),(874,1441187618846146589),(875,1085489020191482032),(876,8633923006042299809964),(877,1035943925054292115),(878,8633918497494601515146),(880,1062978719844090060),(881,73753441168057331587858579),(885,12765561280205473407007),(889,684627416971264024),(890,1044962122310992025),(907,109411771653769707727052827),(908,16174940329),(924,1562766664964194318),(940,123616834470152191827386402),(941,132506990731472),(943,819735405792378934),(945,837749804301860922),(947,864771402066083904),(948,6715403053039013118006),(950,80273610948686),(951,7084391996402779259034),(952,963869287847886934),(954,981864992377716826),(956,133605831188693),(958,133605831123122),(960,1508723469435748366),(962,23879015370781403396653070),(964,98967590600828),(966,1026942225639629000),(970,130304678666394),(972,72846303590543996907642912),(973,15975290227836303171606),(974,517249969219735105684699342343547459797058),(975,133605831139541),(976,1094477525197996179),(978,27808651491856696255627278),(1034,68172875292687),(1067,1504264403250921542),(1068,125359158403281),(1069,3383583),(1070,2629919),(1071,1445673074652561430),(1072,851278747542053002),(1073,10551947470165694996502),(1074,157784281055264),(1075,103366643826715),(1076,1094503917638443206),(1077,3383599),(1078,1585315452715278367),(1079,1094503917571121322),(1080,10552096082356328456218),(1081,3383611),(1082,1445681871819456526),(1083,96218408665131),(1084,584376615431939793531317059724),(1085,103366643630123),(1086,8117414164280642871450),(1087,309519165923712734181814820878),(1088,103366643761179),(1089,1441214007527989280),(1090,792711609139134545),(1091,8597002492448422625334),(1092,10551947470165694996494),(1093,10551947473466041819150),(1094,11142315338119512449038),(1095,1094477525801844870),(1096,37781330205429361757511722),(1097,102266796662930),(1098,8892375605098747134086),(1099,1085497268139057325),(1100,574470071142725062103885766746),(1101,1062978716085379211),(1102,1364608281359892494),(1103,91583030719768197303885838),(1104,1288059732078305294),(1105,8633913992245169733770),(1106,2629947),(1107,100617059377294),(1108,1044962122311065775),(1109,1085494518957400239),(1110,68311392862410090492641326),(1111,19647258394216945615552526),(1112,851266649557827642),(1113,8560329705972183711912),(1114,209463139762208),(1115,963850593868234838),(1116,1085494518957326489),(1117,3514721),(1118,2892097),(1119,119857237680263),(1120,24181431311148993462222862),(1121,3121473),(1122,3383643),(1123,2892123),(1124,27808651491857247890653210),(1125,8966203114341933645977),(1126,3121499),(1127,80273610948732),(1128,2028448957264014187371642338213922),(1129,1445681871819423758),(1130,176485642764320),(1131,117660630564928),(1132,14362787870),(1133,792729753295634571),(1134,869298093920985248),(1135,12214829143),(1136,1040432131183337622),(1137,3416445),(1138,14315123807345938333762),(1139,133606032556210),(1140,16309330098),(1141,103366643826827),(1143,1062978718233223343),(1144,133055269830720),(1145,1094504467595583658),(1146,19647258394225192422604814),(1147,1040432131049119886),(1148,3383631),(1149,2892111),(1150,3246987288378477903886),(1151,3394561240968154316814),(1152,3416411),(1153,1094503917571162290),(1154,128101427052646),(1155,2744607),(1156,702630266581557309),(1157,1049456368438526038),(1158,1085473625686253728),(1159,1044962120432017583),(1160,1040432130981970062),(1161,85766269542459),(1162,8929061886975671803965),(1163,2332724719933924086383570313297926),(1164,2398292919958622093326),(1165,8892294512816187367510),(1166,16309330130),(1167,16242098279),(1168,1035930179346415643),(1169,3481969),(1170,129206173802669),(1171,131957301846188),(1172,3383659),(1173,1089998668475113688),(1174,792727553399939208),(1175,1661887643308867626),(1176,133605830336563),(1177,132506856063145),(1178,2974017),(1179,202865801560096),(1180,209461327659040),(1181,8486484158686758821927),(1182,130307833077932),(1183,12550840474),(1184,2398346977998832664602),(1185,15237280853301016084503),(1186,2028404384168011861222355525255174),(1187,19647258394225192691040270),(1188,37783101309053563100954672),(1189,2028466290842674116885172300431366),(1190,129207784136843),(1191,129207784038539),(1192,103915594293390),(1193,96218610188430),(1194,14020088508102268911676),(1195,13577366650333239574576),(1196,7084252354570109820987),(1197,4169450606598625550368),(1198,1089998668475072724),(1199,106695673137442950270910544),(1200,864791196027125912),(1201,9003092098339969892552),(1202,126455515504774),(1203,8486326530506415587462),(1204,106115020226720),(1205,133056477987028),(1206,1094477526070509718),(1207,1094477526070542490),(1208,869297544030929050),(1209,132506990518448),(1210,1044962120432017543),(1211,16376332457),(1212,1099011915513610422),(1213,157786093322272),(1214,3357703755776613654550),(1215,10551929440923711389721),(1216,1094498968359362743),(1217,2842911),(1218,8296213655892576140887563882840074),(1219,1099011915513651410),(1220,1441220604597633053),(1221,13356005721448725102666),(1222,109412682498185),(1223,13355909257),(1224,132506654998704),(1225,1585317652208025623),(1226,819690870403457078),(1227,264946977058585753522872246294),(1228,104576031414278396255133725),(1229,157785824821280),(1230,3246987262537337356302),(1231,10551803340134145040406),(1232,1558314196654440474),(1233,190771442155552),(1234,3394610785512663023642),(1235,4169432585602442068000),(1236,8965964399367460831366),(1237,134156727763125),(1238,3246987262537337356310),(1239,1657386792527921231),(1240,127008761110697),(1241,2535566147130843000300927109513230),(1242,1085494518957400233),(1243,819746951604134034),(1244,106115489964192),(1245,1630397080600928354),(1246,228704593313824),(1247,69521204589670402100478086),(1248,123617277192009961460531234),(1249,133605831123154),(1250,12953419806),(1251,72846303590543996907651104),(1252,4612172457769041354777),(1253,133605830877365),(1254,193528072994848),(1255,129208119345182),(1256,190771442090016),(1257,11806997156850951381024),(1258,1589839392300859421),(1259,562998336295272477),(1260,4612172457219889520669),(1261,68613440138143526198296711),(1262,1878069771338743868),(1263,100061799997494),(1264,1508768004824694864),(1265,100059920646177),(1266,562998336295403549),(1267,13577312604387052888111),(1268,1058470169796780186),(1269,15503999145),(1270,1094503917571096746),(1271,37783212016548400826384464),(1272,11584965138294637936671),(1273,1026919682631098536),(1274,1044962122311319752),(1275,134156593717464),(1276,14020088505352482938909),(1277,1094507216106094805),(1278,106114483224733),(1279,104576695564619044209549341),(1280,1085492868750377133),(1281,133597307232307),(1282,100059182391311),(1283,123615100291544634567647238),(1284,1032515441575152628765896966170),(1285,8892384612849704214736),(1286,1441220604597805088),(1287,117269494144196338226946082),(1288,1878069771875614780),(1289,122407096840658888262115334),(1290,238048629981216),(1291,1062946277405098086),(1292,157784281153568),(1293,1080993118353596618),(1294,792729753094414482),(1295,6899861494274374975636),(1296,122105197422654854925770786),(1297,1085494518957654216),(1298,4169432579004432777248),(1299,12765709898993713274909),(1300,3394597262067920928797),(1302,827042477460455760500823244872),(1303,235851418894416),(1304,102816485294234),(1305,819754099772031030),(1306,175926223011865),(1307,1878069771875745884),(1308,14020088509751939129436),(1309,127008761372873),(1310,132506722107585),(1311,132506990485680),(1312,936840542452547719),(1313,127006881423459),(1314,132506654998703),(1315,54837267154132689459542323985201561671),(1316,259998239548003133278107533346),(1317,209463139827744),(1318,4612208486567603830816),(1319,176477790994464),(1320,8929061901822569136274),(1321,1589839392301080608),(1322,1089956880120168541),(1323,1058448728514674823),(1324,132506990543023),(1325,127008761258150),(1326,1950076232918056982),(1327,8966180598543021744346),(1328,3394561215127013769238),(1330,7674638253419138211976),(1331,129200267509790),(1332,65286606454174540517474336),(1333,1058452027854921882),(1334,96768768655495),(1335,1089998668475072713),(1337,125358889951436),(1338,1044962122311344342),(1339,238048629882912),(1340,132502896590990),(1341,1058449279075868826),(1342,864795044317896860),(1343,8929309626194514911448),(1344,133057081966793),(1345,842273747780214938),(1346,1441220604597854240),(1347,1819511980663832616),(1348,11806479192865622065184),(1349,8929070911221921120426),(1350,1089996468646453449),(1351,72846377854976078946623630),(1352,1085463729074946190),(1353,968376736504135827),(1355,981904030141407378),(1356,1044962122311000233),(1357,132506654843053),(1358,1589821252104241226),(1359,3394610785512663367712),(1360,1058470171877130378),(1361,3246987288378746339342),(1362,1094478076094660755),(1363,7121294492848293650486),(1364,8597119583838906024076),(1366,133605830910133),(1367,1040428282691272873),(1369,10551947455322220896270),(1370,6936818041062713122950),(1371,8966135548799832473746),(1372,564555066033151200969620537478),(1373,1085495065357689003),(1374,8523413684433464967302),(1375,599232499111764944048062873734),(1376,133051376656412),(1377,37782289530698984778358806),(1378,8855495625550381531290),(1379,599232499111764944048062873743),(1380,127008760782983),(1381,8892357583554284716208),(1382,132506655146150),(1383,195614173465484308626752667679),(1385,131956832125040),(1386,105565330923584),(1387,126456723587136),(1388,15436529742),(1389,131956831862896),(1390,4169360520861242884110),(1391,34154552692529633180172302),(1392,91281795357530870960750639),(1393,15436791990),(1394,117653515804697),(1395,1585335794216992797),(1396,19647073926776208520060942),(1397,128655813869674),(1398,119861130215514),(1399,7674638251220114931847),(1400,70730536080009972552138919),(1401,1504264403250921486),(1402,105557411618831),(1403,163425616307353245215308726278),(1404,1089968428347703360),(1405,1089970077414260850),(1406,8412584591307564245127),(1407,837768498281513018),(1408,1562793056464879630),(1409,8412526042313250930856),(1410,98967590600734),(1411,846779546095444138),(1412,846779546095444141),(1413,56826413414915840278855710),(1414,864790096045736000),(1415,58035339234529919429312576),(1416,8892118868581959295122),(1417,1085496168627437740),(1418,8043645166094993940544),(1419,102816283992218),(1420,1040455773099180166),(1421,1094503917571063974),(1422,1094503917638443174),(1423,11745444009),(1424,6862977020473640075402),(1426,14631010397),(1427,837755298839748666),(1428,12322906976431257542726),(1429,12322906976431257542670),(1430,968374537145409671),(1431,125357278986375),(1432,14020088509751536353357),(1433,96768768680078),(1434,8670987648018593210506),(1435,1058470170803527855),(1436,127008962789590),(1437,1630427866926506026),(1438,4612208486566060097565),(1439,1053911039865626654),(1440,72846340763301508094984363),(1441,96768768532615),(1442,15369683096),(1443,8892199938323725557814),(1444,1085496717980590253),(1445,130303873360038),(1446,1585329197416046624),(1447,128655344132265),(1448,132503232192542),(1449,132506990731440),(1450,12765628834750780792858),(1451,1085482420906836129),(1452,819750793317179407),(1453,10551893420373096783894),(1454,1049438776252481590),(1455,13355929156955920621615),(1456,14362140702),(1457,14630494238),(1458,127008761045161),(1459,1585329197147611168),(1460,34155401386895302713409567),(1461,1085496714558021774),(1462,37782916841612276182507549),(1463,119860794843274),(1464,129207986045146),(1465,15772459226),(1466,16175112368),(1467,13356005721448725102634),(1468,792729752087707787),(1469,73448995856160252102828170),(1470,1080993118353195178),(1471,8412584591307564245134),(1472,12765628834200420999194),(1473,13355924648408021327914),(1474,981870491076845706),(1475,1058442681200779430),(1476,1049431082355728518),(1477,846779546229465235),(1478,124806650757288),(1479,8412557571359201657000),(1480,68915413320611904489603206),(1481,134706416476340),(1482,8043694750228364476572),(1483,500184299868763656465291255862),(1484,1058449279075877039),(1485,1012654900665982928595003260938),(1486,68915671624569631903293594),(1487,127006881947814),(1488,106115489988765),(1489,1094478076094898346),(1490,18777373889419200718953653516160606242),(1491,102816283967549),(1492,96218878656654),(1493,8634121186418619629703),(1494,1914091971288039503),(1495,96218677297291),(1496,842270998598623371),(1497,851276548451647627),(1498,1080993118353236138),(1499,132502896558222),(1500,8080516174183870578843),(1501,15436529694),(1502,133606165790750),(1503,127001244287006),(1504,810742502202212376),(1505,10551929462364255281166),(1506,846779546028318867),(1507,1099003118145142956),(1508,14429143118),(1509,98967590600782),(1510,981870484633411611),(1511,86446239585456102966550542),(1512,8892371099298955641000),(1513,96768768655403),(1514,133056342933559),(1515,85768014356507),(1516,6862891406993494630427),(1517,963872585039691799),(1518,100953939833753197487767566),(1519,1035926881885814886),(1520,13023757126250176700438),(1521,34155548960833047976206358),(1522,12322780866295170981919),(1523,11806425149670160719904),(1524,1441187618913247257),(1525,777516413555760094553181634604),(1526,131957301543053),(1527,10588994098295986184221),(1528,1876184),(1529,1080969475564880044),(1530,104576031414278396255363103),(1531,11543978062),(1532,1099011913835569335),(1533,1067480117562171565),(1534,1067467472507240590),(1536,995398333932773533),(1537,117660629778465),(1538,1002846284386229907804389965890),(1539,15053106169082238533698),(1540,1058470171944239243),(1541,102816082665614),(1542,100065759387672),(1543,86441406191725022686732313),(1545,117660026503254),(1546,1058470721363820599),(1547,1058442681200525451),(1548,15053002578592818323462),(1549,2069018727022511956627962493747206),(1550,1085492866602918065),(1551,963856090553622614),(1552,10551893420373096783898),(1553,6604497364079528460319),(1554,8892384613399660986539),(1555,117570471193471488694116358),(1556,1094503917570875561),(1557,132506923622605),(1558,96768768655375),(1559,106115489980573),(1560,1855545175058276384),(1561,136128068075627420567365118791552516448262),(1562,1080949679992610877),(1563,15369650290),(1564,16175169705),(1565,8707921674059747000488),(1567,1085481872895901865),(1568,1062978719373934731),(1569,1661890391081345056),(1570,34156139315207796238442528),(1572,864753254150823951),(1573,12765709907790410670106),(1574,34155991741255206562029600)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082451,get4 s2082451 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082451 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x218c087c94304d5 0x4ac0bd82550c12 0x5b450c888a82db 0xf43e287ad08b6) (w 0x232c3e9416d82f6 0x73e5f887cf0faa 0x214c42488cb10a9 0x9cc13c81cf065a)) (q (w 0xf42fe85b50b62 0x1e9a135c48b17e2 0x3a40b6826b132a 0x147a135c09500d6) (w 0x9cc0e785519432 0xf42fe85b50b62 0x15443d341cf82f6 0x146424581ce8aa3))) (q (q (w 0x15440bd803d0992 0x3a40b6817b04d6 0xbec01e809500d6 0xd841b1878480d7) (w 0x3a608a8794812b 0x1c410d8557049d 0x73e03588d882db 0x2bc3a9426b85f6)) (q (w 0x1bd228cc5150b4e 0x11cc28c85c30b16 0x4c409a8661071e 0x248c1ae81810e26) (w 0x2684348868d0caa 0x13243a483bd022a 0x1d542da874f0e8a 0x1546245873d0b62)))) (q (q (q (w 0x1d4c2a4892f13cd 0x1e54104823b16a6 0x146428845f98646 0x11c434681e51246) (w 0x4542a889a101ea 0xc241808b050bf2 0x1d142648749077a 0x1d5c39e85b50e9e)) (q (w 0x299a07ac7510e7e 0x126a2a8c5b50b62 0x3d22fcc49d122e 0x9ac17d873d0aa2) (w 0x25ca07ac06b0e76 0xaf418f45fd8aaa 0xaf62bb8b130482 0x28022ffc4b31091))) (q (q (w 0x2c4c15e874f13f6 0x9cc2d385b50916 0x1d4c2a8873d0e9a 0x1cfc17d873d04f2) (w 0x1ac39d80f504d6 0xd141a18b0481eb 0x202c2a4880c84d7 0x189646f8820857b)) (q (w 0x3c00580110d25 0x1c4c0c080828d0b 0x1d143a4830904d6 0x1cec0e784c90e7e) (w 0x211a041c0f500d6 0x3d648f88190b5e 0x20a0e7cac10e49 0x44341408385f6))))) (q (q (q (q (w 0x2342135c00f0016 0x1a4e3bf88370ff6 0x211e42784b31051 0x23461a5824902b1) (w 0x164c2ca80c51125 0x164c0e5859491bf 0x9e4465875291db 0x82c3ab889104e6)) (q (w 0x16c43a8874f0eaa 0x1d3439e85510b6a 0x1ac39d808305f6 0x20e125854080d7) (w 0x2bca39dc06b15ad 0x14543f480af0ce6 0x1f6c1de86f51172 0x235a448c78f15ea))) (q (q (w 0x2244465c7df0992 0x2c32448c06b0e76 0x1f043ad83010f2a 0x1bac3f48405022a) (w 0x1a3c57983ff1342 0x245e25983bd0cf2 0x16742c68ba70b95 0x82410589f70f82)) (q (w 0x1b9c4c5853b0fd2 0x122c18489170d6a 0x132c25983bd09b6 0x2bd43ed87410926) (w 0xee425684aa922f 0x137448b88ca8957 0x1f9c39d87ed1122 0x1baa448c06b0f1e)))) (q (q (q (w 0x1f041dc8af30d3e 0xfa42a3821b06d2 0xdfc25989ef161a 0x1e7c3f6859d0b4a) (w 0x1f8c2d887eb12f2 0x1f6c2058a3b0f52 0x1bd445c85150fd2 0x1d0424984cb0612)) (q (w 0x1e3c57a88910e76 0x1bd603588cb00d6 0x1bd426f85b10fd5 0x1ac3d488910e76) (w 0x5d438f406b85f6 0x1cee10589f08deb 0x2662448c4b50e3d 0x92c2bb48b9896a))) (q (q (w 0x245e46685c69197 0x27ca48fc1350ecd 0x250e100892f8476 0x3c00885b10cd5) (w 0x1cf24b9ca330016 0x26863aa89958b62 0x279e2d885ad0f6d 0x27be4f38bd50f79)) (q (w 0x22e40ba85330d21 0x1b4c00884308a67 0x12d431b8ab293e3 0x28ae36984308c6f) (w 0x298e3e2888d1015 0x299e3e9820b1095 0x29c63eb88890ead 0x2a563a885190ead)))))) (q (q (q (q (q (w 0x1cfa555c33f1371 0x210a558c7c5010a 0x154439e4ac18b5a 0x2a845b889f28aa3) (w 0xc1c0354ad1971a 0xc84475813e80d7 0x5ec0bc86fa9647 0x5ec0c186ee96e3)) (q (w 0x1bdc2da870897ab 0x445c68a2a97ff 0x3c00587749457 0xa445e04c118022) (w 0x5d43764c3d82f2 0x5fc3894c4782f2 0x9aa623cc470dde 0x102c4cd426b9072))) (q (q (w 0x20946084c4f981e 0x27b412083689823 0x2f265e4880093db 0x2c942648c1f1041) (w 0x213c2968852983f 0x214c25e873098a3 0x1c4423d882098a7 0xa4414e826a98ab)) (q (w 0x31662d9884898af 0x11ec3844c5b9042 0x1c340bf873098bb 0x318626f87d098bf) (w 0x318e40882bd0b99 0x1014123c2471321 0x16cc22c855d0fca 0x1f6c57a8c4f0fd2)))) (q (q (q (w 0x2dc437d84c900a6 0x1166128806b0e82 0x1a84305851f0fb5 0x11643ef84b309a6) (w 0x1d045b887c10fda 0x1fa222cc25100d6 0x2d343f384050a5a 0x240434a8b5509aa)) (q (w 0x12cc28f860310b6 0x13243ef87db0256 0x1bec22c847b0fba 0x1d045b887ed0f82) (w 0x2c3222cc25100d6 0xbd422c8c4f85e2 0x11ec4bd8c0e88b3 0x1bec26487dd0fb6))) (q (q (w 0x944035874116e2 0x167c11f815c92f7 0x4e43ee83210646 0x1f7c38f84c9068a) (w 0x1fb425684b3097a 0x319608a897e8b3f 0x97c2d681ef03a1 0xad410487eb04b6)) (q (w 0xd1419083230c36 0x1c7c08a81290ba6 0x2acc0b480a901b6 0x1a84315860b02d6) (w 0x1f643b282db09a6 0x1bec5b8859f0fbe 0x174e17a825100d6 0x319e0b4898316a9))))) (q (q (q (q (w 0x14b43ca87e7022a 0x2d3420287e90aba 0x101c1ff455d89aa 0x4a42ed894b0cc6) (w 0x5ac0b480a901b6 0x1a8434a860b11f2 0x174c23e847f0aba 0x25ec3ef87db15ea)) (q (w 0x2dc41788b0d0b3e 0x94403586fb0e82 0xbd43f087d90eca 0x113c06a445988b2) (w 0x11622aec15702ba 0x182c607445985f2 0xd241a38c108b3f 0x1ae60c486b88ba7))) (q (q (w 0x5824bdc02d12d9 0x6241434c6980e2 0x29c6538882e850f 0x31ae3eb812b105d) (w 0x6724fec18913f9 0x2152636c0f901f6 0x82c4274c6f94aa 0x102c1794c718fae)) (q (w 0x16b442242f3810a 0x203a63ac85118e7 0x213263bc8090b5a 0x2c5c84ac19582) (w 0x4ac4014b91801e 0x5ac0b380851562 0x2c9e59387c898f3 0x1f22290c5211625)))) (q (q (q (w 0x208263dc71d0236 0x16bc3a34c7d897a 0x267c431872698ff 0x764100850c9903) (w 0x227644e825a9907 0x2072342c72b0d09 0x20aa642c70d08f6 0x16cc3924c8792aa)) (q (w 0x11ec3e34c898e5a 0x11ec39247c78df2 0x323625e8c8b8dda 0x232e14988cb06bd) (w 0x25c04e83b10095 0x24361a4890c8763 0x2fb2103c2071711 0x16dc60a4b89849a))) (q (q (w 0x38e16d80e297db 0x315a309c1350c25 0xa1c0294c15852e 0x2e2e05e8b8a850f) (w 0x2dc20b6c29502d9 0xddc5464c3d987a 0x29262758a4886ef 0x154a371c2b90dc5)) (q (w 0x5d4026455389da 0x8de0d18236809b 0x2802319c1bf0c65 0xd140b64a01837e) (w 0xdde1d6837682db 0x28021cecb750739 0x5d44be43ad852a 0x275e0c089d692fb))))))) (q (q (q (q (q (q (w 0x27ca31bc1750c6d 0x8ec1144a018482 0x2a3606f899e8453 0x2c62321c1210c85) (w 0x2c0078011032e 0x323e159819a98af 0x1cc2648c0890365 0x324e3868753151a)) (q (w 0x1c243968a8d0e9d 0x1f4a64ac8190f9e 0x134a649c81d1926 0xd2446e4c978966) (w 0x326610b826c91bb 0xccc64dc1190625 0x1d2425b8642993b 0x1d4c39f87510e26))) (q (q (w 0x186c00181d08c87 0xe0c985ed0c5e 0xc27484ed16bd 0x97c11982c303de) (w 0x82c446873b062a 0x18fc35886270007 0x64e09586030c0e 0x2d520f7c22b04d1)) (q (w 0x48425a8b4d118e 0x2140c9851e8457 0xb0e10989f28327 0x2df2274c087182d) (w 0x8fc1d845ed8332 0x2f543a0461b84da 0x312412f462f96e2 0x60c37c488d84b2)))) (q (q (q (w 0x25944b64c178f82 0x12cc52581c692cb 0x1c7c098891e9497 0x251a48fc74102ea) (w 0xc941908209064e 0xc8415981989893 0x24dc2b64c9f8646 0x1bd637a87409943)) (q (w 0x1f7a604c2231811 0x5ec38948919122 0x1d120c0c6f50302 0x1d3a37ac7db02f6) (w 0x1982651c7e502f6 0x60448f813102f6 0x187e15b861e923f 0x1d5a34fc69f1651))) (q (q (w 0x1b6c55f4ca58256 0x14ac02483b68db7 0x17fe2ff88268093 0x2afe06080c30b35) (w 0x329e3a88b550e89 0x32a65a8817b1619 0x247e0c08135123d 0x1f8a655c7790985)) (q (w 0xe7a656c74d02f6 0xd62657c63f065a 0x7f41614cb18ca6 0x3a161c26f04e2) (w 0x166a46dcb7f11b6 0x32d615b8cb3885a 0x32de27984f50ae9 0x234e441827911a5))))) (q (q (q (q (w 0x2f4a65cc0dd0e15 0x8243574bd384e6 0x38e07182dc8d5f 0xb761048ba70b91) (w 0x17b22e4c549146d 0x16522f6c19d0366 0x29d24b0c97712c2 0x7d44994a758a3a)) (q (w 0x7d65e8851d0a1a 0x27dc4f585a90615 0x1a7e34f8b54974f 0x213c4088b55105d) (w 0x321e64388289977 0x238c4808cbb0936 0x1fb42a48b6c997b 0x1c7c3ef87e70fb6))) (q (q (w 0x4ac24d4b6d8fd2 0x330606e8996997f 0x330e3dc85b51085 0x33163d885b5104d) (w 0x1f7a663c17b0fcd 0x4ac34f4cc982f6 0xcb449c8c628d3f 0x33243a44ccb8fb6)) (q (w 0x333666387509993 0x1f342da8a0b0f9d 0x33464628b54999f 0x334e1de8bd71191) (w 0x1c7c37d81710e81 0x335e0bb86ec99ab 0x336609083331191 0x336e3f381830e15)))) (q (q (q (w 0x1fa44aa85490e2d 0x19545aa83bd150a 0x1a5449488c50d42 0x3376269869711c6) (w 0x337e3ef832d190d 0x102c517ca2f0dcd 0x332a670c82b19be 0x1f9a665c8110dea)) (q (w 0x1a8432a8cdd150a 0x28bc4aa4ce389a6 0xcb40bd87530816 0x1d0420583a2945f) (w 0x33341de8a2f0fd2 0x1d4a1d1cce119c6 0x2d52517c82b17ea 0x24a446283bd0e2e))) (q (q (w 0xa340c4809c8e2f 0x147c444803d00ee 0x2fd61058cd2813b 0x33365f480dd10bd) (w 0x130a669c6351411 0x1262670c37306ea 0x82c1b8853b1406 0x24a44628873077a)) (q (w 0x280c3fc82c49407 0x193447185cb09de 0xcb42bf8a890c96 0x338e2d289f69407) (w 0x169a672c5b51091 0x339e544864d195e 0x130a674ccb71415 0x33a4675c3ed13f6)))))) (q (q (q (q (q (w 0x15e41398ce699d3 0xdec1f683f30ac2 0x33a427087790986 0xf45018bca99cf) (w 0xa6c147829505e2 0xfb41f9857904e6 0x33a427087790986 0x280e2b284ad19ce)) (q (w 0xa3c01e820b159d 0x19545424acf84e6 0xfcc567857899cf 0x13843bc84c307da) (w 0x1d2441488030f32 0x280e256832d1406 0x2b3e2bc85470591 0x10142038409051e))) (q (q (w 0x147c26a84d3007a 0x231430586950dbe 0x1f9c0958b550d22 0x1f7c3ed87d90e82) (w 0x15fc2568a030fc2 0x1d342d385609407 0x2dec1764ced99d6 0x77c13782690756)) (q (w 0x1ac1478ced01ee 0x130a676ca030c5e 0x15e42cb83ed0886 0xa3c150859d0a8e) (w 0xf418985cb0b9a 0x231410585e50dbe 0xef45aa88c90d22 0x23262568cc70256)))) (q (q (q (w 0xfcc2bc828f00d5 0x13843bc84c307da 0x1bd44648ced0c5e 0x18ba464c32d1406) (w 0xeb45894cc785f6 0x33b6147851d13f6 0x1cec3d282df0005 0x13e4676803d15ea)) (q (w 0x1d0409587e70afe 0xbc465485788007 0xfb41f983ad05ee 0x1de42da84c30f52) (w 0x18bc00184e10fca 0x1a442f2862b077a 0x4ac5aa868d0d86 0x12b43f386f50e82))) (q (q (w 0x280c6648a031192 0x137c1f98caa8007 0x18d42cb48c994be 0x1ba4221844d0bca) (w 0x151c1f985cd0986 0x21cc6694a03895a 0x2daa52fc64b0c9a 0xadc0cd86d30112)) (q (w 0x110c226859712ee 0xa3c2fe84e90986 0x155c582419b85e2 0x32a62bd85790a52) (w 0x1014669ca5309a9 0x15441788b511952 0x216c28f4b51895a 0xa3c544803d0c96))))) (q (q (q (q (w 0x1fbc1624ced84e6 0xa3c676803d100a 0x2a12162c56504e6 0x165c1508313114a) (w 0xfb42618443089a 0x4ac50182c50af2 0xcb4001857f16a2 0x1d340cd8550858b)) (q (w 0xb14001862f00d6 0xf2162c2c502f6 0x16d43d4819b08b2 0xc46487e50fc6) (w 0xa5460842c5858a 0xfb436b48a58536 0x2a1446a852c8daf 0x1b5c26187790ae2))) (q (q (w 0x16d43d882f1114a 0xb143ef88271992 0xe00188c9095a 0x282a162c0850079) (w 0x2a9c35c48d599d6 0x280e17a87ac8d73 0x1de4261829d0dad 0x16d45ef4b5189c2)) (q (w 0x2d4646a8b5099d7 0x1b5a676c00317e2 0x25a2677c3e70d0e 0x1ae42da8bdf053a) (w 0x624182890d05ea 0x33b44648003098a 0x2405e89be8007 0x25a62da87b08d73)))) (q (q (q (w 0x6242be83071551 0xfd41f983ed053a 0x1de4678c4c319db 0x13846554cf389c2) (w 0xf414788d50dae 0x32ec348860b0a3e 0x4ac3f6817b1082 0x12b44088757105e)) (q (w 0x32ae17c878891ab 0x1a5426a840518a2 0x66c01e851f10b6 0x21242da87bf05e2) (w 0x5ec46a85311192 0x21042b284ad0fda 0xc41787571022 0x224e35c88928337))) (q (q (w 0x224a46ac84116a1 0x110c226859705ea 0x23544648cf11127 0x131467080030336) (w 0x24c42e54003861a 0xe04594419b8626 0xe861d08a4891ab 0x1354498c4090cfd)) (q (w 0x194c46288bb0932 0x337421d8a850c96 0x17342e5854b077a 0x10dc20389308a97) (w 0x231445d849909aa 0x33742a586df0dce 0x7cc1d0454b877a 0x1afc4ab84d1015e)))))))) (q (q (q (q (q (q (q (w 0x152438b840b0d2a 0x1d943ed87e90fce 0xcc6196832f0662 0x152c2f280ab0625) (w 0x5ec348860310c6 0x1d4c517812b195e 0x1fa4055c57f106e 0x152e52f83588743)) (q (w 0x1f9c3a8812b02f6 0x2bc1c08a429263 0x24a44918b290a6a 0x102c36f86e511f2) (w 0x1b961de89550a92 0xcc466589310742 0x12b422a84f91192 0x245c5aa43318006))) (q (q (w 0x4ac2a543a18a92 0x1f6c3a286f5065a 0x13fc651454b895a 0x24a45a68b290a6a) (w 0x102c36f895f11f2 0xef405589550a92 0x2d32055c4551262 0x15443a98917998e)) (q (w 0x150c10483150256 0xfcc1f385e51176 0x172c26186e90dce 0x152c055859d089a) (w 0x2ae25680030662 0x2ac498cbf112c5 0x2ae0018ce10662 0x258e4aa88cd16a9)))) (q (q (q (w 0x172c37388bb122d 0x1ea449884ad0b3a 0x2ac3f487e50b6a 0xc2a58ce10662) (w 0xe0c1e986cc8157 0x1a7c1d0843b0986 0x13843f383a30ef2 0x1f943ec857f095a)) (q (w 0x1d0409587e90816 0xbec5b88b4c8707 0x106465f88c50d2a 0x31b4239443b895a) (w 0x163459682230726 0x11642a1853f007a 0x130c1f983e70876 0xc3f48ce1089a))) (q (q (w 0x16d43d483831262 0xcb419787410fca 0xcc4670854b0156 0x18fc1cf40ab8006) (w 0x164a198c603065f 0x9a1c1c5c30a06 0xe7e5828291060e 0x1a442f282df0e75)) (q (w 0xe845aa87a50f76 0x10ee042812b077a 0x152e0bc80dd17c5 0xbfc46f89fd1719) (w 0x1a7e182830d05ea 0x1d4a39dc9fd1795 0xe8413547a5967e 0x4ac4fe80138026))))) (q (q (q (q (w 0xfd439d8189073e 0x11342d284c307da 0x3384464869f0b3a 0xc2568305098a) (w 0xc1439d469f8156 0xf421d8cc28e77 0xbd4095801311ba 0x1cec0c48305073e)) (q (w 0xd7a009c9310b3a 0xc1461d83490d0e 0xfd41f380130312 0xdfc2d283ed07e6) (w 0x131467089311126 0xc18684ad0d3e 0x2d32009c0ab17e2 0x337c37388bb1992))) (q (q (w 0x20ac40184ad1192 0xb42055c0130006 0x102c4988cc90b3a 0x1f7c19680ab19c2) (w 0x4c4158803095a 0xc1c61e40ab8006 0x5bc1af874905fe 0x20a42a4895f169a)) (q (w 0x12b418288c90ba6 0x200c20584c50156 0xb4600180131056 0x1c0c3d8854b0079) (w 0x304418382f511ba 0x16943a48189060a 0x131467082d11262 0x4c401882b0156)))) (q (q (q (w 0x1baa009c003095a 0x1d5c055c17b13a2 0x2324205884f077a 0x1fb44178811095a) (w 0xb46001801310a6 0xf420c8b2d137d 0x147c65f89310b1a 0x182c46287bf1436)) (q (w 0x1a542da80d7109e 0x29841dc83bd0d42 0x4ac0bd80ab09aa 0x212467087570816) (w 0x20bc25687ed05a2 0x4c408800310a6 0xc0c17e87888157 0x5e401e871111ba))) (q (q (w 0xffc5a6808502de 0x1a3446286770d2a 0x20bc4278cbb077a 0x1e22168c8110816) (w 0x1efc4fe830505e2 0xb4446488490b6a 0x2ac26287570256 0xc009882f10a6)) (q (w 0x5cc66b4003895a 0x1bd465789bc8027 0x2ae40187db0e8a 0x12b423a8a5309a5) (w 0x59c06e8a0285a3 0x4ac26986a10c16 0x12b437f874502f2 0x1c5c4ee439f88ea)))))) (q (q (q (q (q (w 0x152426886950d2e 0x10ee6618adb0816 0x174e401840b1055 0x15d427085bb0b25) (w 0x2aa34fc91d1416 0xe7c40143a38746 0x1cee517884a873f 0x3302449c3bd1315)) (q (w 0x212c3a987bb02f2 0x1c5c37248df8e1a 0x2baa38bc7510f4a 0x1c5c0958b5513fa) (w 0x102c2688695118a 0x321a38bc2f511be 0x9cc471835f064e 0x134c26c86970312))) (q (q (w 0x1d2441581790816 0x136625687031052 0x136438b82f50875 0x1a7c1d1839f098a) (w 0x216422484c307e6 0x12b423a8465123a 0x15c21cfc0030916 0x10ee01e83a3842e)) (q (w 0x182c2da851f0f52 0x1a843ef87410fca 0x2ac31784d305a2 0x23242458475095a) (w 0x1e341cf85430a7e 0xfcc6708465123a 0x2ae00184490986 0x1a8430581790139)))) (q (q (q (w 0x2ffc2058cc509a2 0xbd456c8adb0aa2 0xe7c46480ab19da 0x130c42c83f50916) (w 0x12b4232891d098a 0x276001844908ea 0x23144178ca51975 0x1c440c184d30d2a)) (q (w 0x2ae25684750916 0xf445382171875 0x1d5c538851f00ee 0x1efc23285430d82) (w 0x2ac46488490b6a 0x60c26986a10c16 0x12b43f6848b0e22 0x20bc4088475061a))) (q (q (w 0x2744208ce10f1a 0xc22484c307e6 0x1bac0bc89a28157 0x213c1de84ad0eae) (w 0x1c4423a8811105e 0x16d43df42d18916 0xb44464884905ea 0xe001809d0156)) (q (w 0x142a04ec28f0765 0x13c4279891d08da 0x33407981128157 0x1d14205875285a3) (w 0xe0e1c18472873f 0x17521d9c20b0d65 0x5bc14f44d981ba 0x1bbc0be87128bab))))) (q (q (q (q (w 0x20420beccd50026 0x26643ab469f9212 0x1c5e4088735109e 0x1d1239acce50f7d) (w 0x1d42420c723144e 0x21041de872f144e 0x2acc3a248df8932 0x230c5f349098e46)) (q (w 0x1d4c1fd89b2922f 0xaf42e349a39096 0x1c6c2da872c9367 0x130c1bd8a0a937b) (w 0x84c36949bf8892 0x300419189d1855e 0x14824eec14f02a6 0x16e44d44521836e))) (q (q (w 0xc8c4e883209353 0x280e0f08a6c93a3 0x282e14a829b15fd 0x25b250dc88f0db9) (w 0x662517c1e301f6 0x2e8c32e80650262 0x130c1f689be9487 0x1b5a224cce90892)) (q (w 0x13843bc84c3051e 0x282c36b49bf8892 0xfb466787a71396 0x13843bc80030986) (w 0x30746244a0b8892 0x169c0428c67022a 0x2b5c1398ad91986 0x2ab425685790ac2)))) (q (q (q (w 0x130c1f983ed06f6 0x112427087791416 0x2b524dfc9bf007a 0x26fc6518bbb02f6) (w 0x16f42b049bf8892 0xdec1f689bf0d3a 0x13843bc8a0b0986 0x8ec2be45618892)) (q (w 0x30441a285bd063e 0x1ec415a869d05f2 0x130c1f683f30b6a 0x15843e48827155a) (w 0xc22484e10ef2 0x11246794561898a 0x672224c561098a 0x16e44d485618262))) (q (q (w 0x26fe237896c8afb 0x255a505c40b1095 0x22ec35f8b4d06aa 0xd5620586b51252) (w 0x255c02a8cd10d7d 0x1a9c3118759041a 0xd544c585390386 0x15242058337066a)) (q (w 0x1f043e983bd0dca 0x1f143e887cb0fae 0x70e12884f90ec2 0x149413882131719) (w 0x7842398511005a 0x31c0ce402d871e 0x163458f8471043e 0x75c29289770a22))))))) (q (q (q (q (q (q (w 0x5440aa8345171a 0xb61d3802d0afa 0x204440582bd0a6d 0x212c66d8b4c818f) (w 0x1b0c34a80c70d66 0x2e3434688c50602 0x45410482130936 0x55626d8321063e)) (q (w 0x5541a183451719 0x10642c8858b12ee 0x93a016c4ad005a 0x14945c682130506) (w 0x5562be81e11756 0x552106c1d7173d 0xe9c1068b8d068a 0x119423483f307ea))) (q (q (w 0x70c278802d14e6 0x144a016c4ad0afe 0xc7a0aac38f03c2 0xcde44781310332) (w 0x1f22bec5b91352 0x15f40a8834516ca 0x2ab4261837b02aa 0x12b40e1802d0ef2)) (q (w 0x131422480030afe 0x102c1aa8948805b 0x1f4c01e889304f2 0x1f143e887d70f82) (w 0x60c527888280fb 0x70e3ed880d0dfe 0x212a1aac9351105 0x1a9e5c187e71106)))) (q (q (q (w 0x1a8434a86551252 0x1574104816f09a6 0x136c0ce81350646 0x4d42b046c388ea) (w 0x10041de8a0a8ac3 0x1e9462249a98806 0x29260a780989417 0x1ee4425854b0e15)) (q (w 0x25dc0de830a949f 0x1b0c23a81c294a7 0x16442c6805b0706 0xc8c0ce80fd055e) (w 0x290c2b08aa50642 0x1444292830a8d87 0xe3c1d384730066 0xc26d807d145e))) (q (q (w 0x1b6252fc4ad00d6 0x297c2c8858b14a6 0x136c03e8a2f00d6 0x329a529c4ad0006) (w 0x1a9a527cb55149e 0x293c08a83230412 0x1a5432a88c51252 0x70c31784d30d42)) (q (w 0x1b0c5178a5308ea 0x136c03e806b007a 0xc22484c5005a 0x1bd45f346a7895a) (w 0x1e4c63186e90caa 0xc92361c7db101a 0x2fcc10186dd125a 0x136c03e89770b1a))))) (q (q (q (q (w 0x214a101c4ad0006 0x14423c9c7ed17ce 0x544101846903ee 0xd0c5c6852502a6) (w 0x136c03e86a7068a 0x12b40018449098a 0x1ac60b407d805a 0x1f4c01e8549188a)) (q (w 0x1f143e887d70f82 0x4d4098876c82a7 0x1a9e48b89548407 0xcda48bca2f1485) (w 0x184c0074337826a 0x294e19b8a1a925b 0x11cc2c78a490db9 0x144c4b080330052))) (q (q (w 0x54c1c78a2f1592 0x544529458f895a 0x27ac496858f1436 0xfd41f6837b00d6) (w 0x163e2568153155a 0x1d4c38680dd16b5 0x23543f34a1b8f76 0x22340e284810a1e)) (q (w 0x182c47c8a1b0816 0x134c35086950c56 0x8640b789f30a4a 0x34191855d0412) (w 0x70c5568a53066e 0x122c5218475007a 0x134c4638a4e91ab 0x11d40e181150c5e)))) (q (q (q (w 0x2f8c1708bdc9493 0x7142878a95010a 0x21ec44642e18816 0x23e44918a1b05c2) (w 0x1a5434d862b0c16 0x15740b784d30d42 0x28bc01e81c31492 0x12b446a8009071e)) (q (w 0x11d455683f506f6 0x25543f341c38916 0x238c3c98a1b17ce 0x1a8434b86550c16) (w 0x11d401e862f09a6 0xefa170c6c30916 0x70c19382e1056a 0x1de426181530b1e))) (q (q (w 0xc256802d00fa 0x2d32016c449098a 0x3324621407d9176 0x7842888515135e) (w 0x26ea0a9c57d071e 0x2d94494826909b6 0x304436f827303ae 0xd0c1a28c871292)) (q (w 0x20a42a48153064e 0x31120a9c82b0816 0x54c3cb81c39992 0x1f7c414882b0a92) (w 0xb4401882f0f92 0x11242628003095a 0x1b941938c2e805b 0x152c18386f882a7)))))) (q (q (q (q (q (w 0xbd43d387c50e7e 0x1f5c3e98153007a 0x2cba0a9c7c50fa2 0x2ac4e8814f11ba) (w 0xb861a083050afa 0x16c15781890ab9 0x294c1918aa50642 0x16e1838341066e)) (q (w 0x201c0c48aab165d 0x2bac4ab8788866f 0x248c60a8aab0816 0x7f41398a4f0d1a) (w 0x8a419143bf85fe 0x6241af83bf022a 0x12b402d8007066e 0x16e01e83070682))) (q (q (w 0x54c1a082e1122e 0x152c3a44153895a 0x245c38187970f62 0x20ac1a0830705c2) (w 0xb40a988030f92 0x11242628003095a 0x215c27f8892805b 0x2d3434a88f91252)) (q (w 0x12b43e0873f02f6 0x1f4c3e287d1077a 0x16d43d341538fae 0x1f3c0a982f50453) (w 0xb8610f819882a7 0x45436f86af0645 0x15241de83a10b8e 0x82458f86d2866f)))) (q (q (q (w 0x24a420c85390b36 0xc9c1a286df0bce 0x2b6c2a483370b8e 0x330c2708aad077a) (w 0x292a1dfc9310b3a 0x167419b83270c5e 0x1194661859315b6 0x1cd41df84750916)) (q (w 0x130c56c837b19c2 0xc0a984e10ef2 0x12b42628449005a 0xefe2e48696866f) (w 0x1b9c45d862f1699 0x258227fc5490b8e 0x13fc2ce859308ca 0x1ac39a8cc315b6))) (q (q (w 0x13842568ad9066e 0xc9219bc449005a 0x2cb4521815105c2 0x29044b64151856a) (w 0x544600846f12ca 0xcdc15a8cb51302 0xc262844902a6 0x1de426183f507da)) (q (w 0xd7a170c02d09c2 0xc1457e89d1029e 0x16a19bc3410afa 0xdec170833705ea) (w 0xc0a98aad0986 0x13843bc8449098a 0x32d40a8405b805a 0x1f2441384c512d2))))) (q (q (q (q (w 0xb4270800300b6 0x12b40e187de805b 0x54641785491006 0x1c0c17a854b0f61) (w 0x1e5c0a883070e92 0x200c414882b005a 0xb6256844900b6 0xd641398327160d)) (q (w 0xfcc1f388ee80b7 0x1cf40bd8b4c82a3 0x130a0a9c7ad0f76 0x2fe20e1c37b06fa) (w 0x1f3a170c443089a 0x232400182298452 0x60c2404337805a 0x1404052832287eb))) (q (q (w 0x23e40b48401022a 0x1a543db862b0c16 0x2142a581790d42 0x102c2a88bff09a2) (w 0x2961a08ad915b6 0x27745c68b11143d 0xe9c2cb89770572 0x110c227844d0ef2)) (q (w 0x8840a884c314e6 0x25dc18544498386 0x113e221844d074e 0x22741a182af10cd) (w 0x15442948085171a 0x9cc10483ed0aea 0x1b5c29f85430ab2 0x113c26183f307ce)))) (q (q (q (w 0x27ca1f6cad90c5e 0xfcc1d385431872 0x1e3453984650ab2 0x1124035803d07da) (w 0x8a40e18ce1098a 0xfb6001802d1192 0x130c539844d1261 0x1202224c1c319c2)) (q (w 0x2b6456b8adb17aa 0x11240a8806b007a 0xc256822907da 0x11aa1f6c02d1192) (w 0x1b5c29f85590532 0x2432227c3f307ce 0x2f1a0a7ca6b029e 0x110c2268779074e))) (q (q (w 0x30ea227c44f0986 0xe741f983a70532 0x113c539885908ca 0x2e320a7c1c3029e) (w 0x11d449885a5060a 0x14fc2ac803d014a 0x11241f983e702a2 0xfb419b8307029e)) (q (w 0x232467084c5095a 0x101447f40a5805a 0xf43438ab10af2 0xc40038b21079e) (w 0xb9c23983810726 0x110c226859705ca 0x2bfc2ab8cef0986 0x338425682f105f2))))))))) (q (q (q (q (q (q (q (q (w 0x2e320a7c0030f8a 0x15d4360853f0a52 0x216423283f319de 0x5ec0a7878d14e6) (w 0xb44648ce10e7e 0x53e00180a50386 0x54613c8ab104b5 0x2d34350862b0876)) (q (w 0x150c39f820902f6 0x11241f983e70a7e 0x1f143e0814f0fa6 0xb44648003095a) (w 0x15642b84003814a 0x130c1f983e70a7e 0x294016800305c2 0x1f9a001c0a505ea))) (q (q (w 0x223a016c71f030e 0x16c1ae40a58756 0x19740328ba280b7 0x2cb407c819880cb) (w 0x2ecc30b414f85da 0xa66161803c8387 0x1cf2170c26d0079 0x3362071c0ed01c6)) (q (w 0xa4c31940ed896e 0x1a242d289f0866f 0x166405c80d2873b 0x168c4bb40d388a6) (w 0x1d445fa873e87cf 0x1c721f6c7450e92 0x1f243e287d1030e 0xfce01781ea830f)))) (q (q (q (w 0x10ee18282ff1605 0x1126134849104d9 0x11360b3886317b1 0x46c227c4c91059) (w 0x374407840b14c2 0x62c4d087330e1e 0x5bc16d86cf0312 0x9e421e888288a7)) (q (w 0xce42e5443d810a 0x1246109824e88d7 0x46450c810f133d 0x43e3ea8733122a) (w 0x214208cc98910a9 0x132454d8b25169a 0x194c45d82131516 0x1fac407810f0232))) (q (q (w 0x27bc1848973060e 0x1ccc41e86cf05b6 0xc040c28755021f 0x9cc25f411982de) (w 0x13744b9855716a6 0x21444fb8bd105b2 0x1e8c4d08085087a 0x27bc41e83090232)) (q (w 0x1b3c245880f05b6 0x4660b783070fd6 0x130e4fb82d91725 0x24ac228832718d1) (w 0x16742de85ab08ce 0xb6c184830112e6 0x1f52262c6cf0916 0x2a1442683271732))))) (q (q (q (q (w 0x9cc32a854906b2 0x2d344d386a112be 0x170c42885150816 0xc0408784c513ee) (w 0x1324035882d0966 0x122c40789ef107a 0x46418387eb0d9e 0x20b2087c2db1342)) (q (w 0x43c42a41198966 0x43c0bd89a0821f 0x43e16d83070fd6 0x21b423f860d10a9) (w 0x15ec5f4840509aa 0x9cc13b864b0d2a 0x214448c885b0a3a 0x20ec21e808516b6))) (q (q (w 0xb6c4f787830ffa 0x1c3c0bb80dd101e 0x14f458f44c5821e 0x2e9c2d484dd0616) (w 0xfbc539837f13ee 0x2741478b530af6 0xd4c367883d0a3a 0x2684262803d021e)) (q (w 0x40204ec2db13de 0x1d642ed80410192 0x11f423f86630bd6 0x2284436807b0102) (w 0x194c42d85f51176 0x5dc06e864b0c9e 0x198a262c27d0816 0x251227fc47d08fe)))) (q (q (q (w 0x1ec04082c7014e 0x182c2fb88a10206 0x3744d684d70d42 0x14e64e088548a1f) (w 0x2fa4287855d89fe 0x20ec13d827d098a 0x1c3c0bb87830ffa 0xf4c407840b021e)) (q (w 0x21b423a895c8b1f 0x289432985151176 0x20f41bc858f06ba 0x102c087870f02ee) (w 0x7b4543458f901e 0x11f423f830b0cbe 0x2d3443682d907c2 0x248c45d85c30ad6))) (q (q (w 0x289432886530a2a 0x102c0bb835306ba 0x13fc29c8be883db 0x7b413e8783098a) (w 0x1b3c41e858f14e6 0x16d4407810f0e1e 0x131641d87fd05b6 0x2704603854d14d1)) (q (w 0x28b41ec89ae8a73 0x1a5434d88f91246 0x278451643d98816 0xf645a683d707c2) (w 0x102c33486ad0a36 0x2fa429c885487b3 0x1e0c0bb827d0816 0x1b3c41e8a7303da)))))) (q (q (q (q (q (w 0x203c087870f10a2 0x20ec3fe82db0b6a 0x104053810087c3 0x59c03d80810bb6) (w 0x193c42d85f51142 0xf642f583e10c96 0x16dc3c1847f098a 0x7b413e817701ba)) (q (w 0x1b3c41e858f14e6 0x16d4407810f0e1e 0x214441d87fd05b6 0x1a8432a8be887b3) (w 0x9f41ec84d70a1e 0x163c53981ed04f6 0x20f404e88510816 0x16d43c187fd1076))) (q (q (w 0x1c3c0bb880f0d9e 0x27616d89a1021e 0xa7a0f6c2d90615 0x155c26e8bd116ae) (w 0xbfc4b98a011536 0xc1414e8a3d16a6 0xb6c4f7883d0a3a 0x25741bc841687b3)) (q (w 0xf6420b43e186ee 0xec220bc09d0fd6 0x21401e8af91406 0x199c52344c580ee) (w 0x11fc32d86110cde 0x2d3426b84b90966 0x1a54057840107fe 0x181c42d89230cee)))) (q (q (q (w 0x114a287c17902d6 0x131429cc18914aa 0x105c1e983f10a1e 0x10141bb83e10a2a) (w 0x16d43fe883b107a 0x1c3c06e880f0b6e 0x26841ec8851021e 0x1fac16d89ef060a)) (q (w 0x10ea1bbc855013a 0xf457c8a030c36 0x1fac41e8077010a 0x9c5548a6e87a7) (w 0xa7c21d824907c3 0xfc63f5883d15f2 0x1c439984bd0a95 0x131617f8972882f))) (q (q (w 0x203c41e83e1082e 0xf64428810f0e1e 0xf8642a82db060a 0x20f41f082910989) (w 0xf2148c2db060a 0xc14087829107e2 0x21541bb85390fd6 0x2743f583d910a2)) (q (w 0x114a148c2db1342 0x75c1e9818918de 0x1dc01e8af904de 0x1a8430588a116b6) (w 0x11d40bc840b09ae 0x37440789ef0522 0xf64428810f0e1e 0xb6c4d0809d0fd6))))) (q (q (q (q (w 0x95c05682e2813b 0x2a141ae8167066a 0x1954305863b17d2 0x217454240ad81ba) (w 0x2c6410b84dc821f 0x6261418a0304d2 0x77c0c482f915f5 0x203a0c4c09d0f7a)) (q (w 0x9e43f54257810a 0xa4604e87bd05ea 0x6321bbc23f0135 0x19fa1e9c09b00e2) (w 0xe321ecc43708ae 0xe3604e87bd05f6 0x10021f0c40b101d 0x8245ce43f1810a))) (q (q (w 0x96c39987d5022a 0x21ac559888b02d2 0x1fac0bd883d10b6 0x105e04e87bd05ea) (w 0x10de20384b109a9 0x20b4042841707bd 0x5ec17c84c9101e 0x2743de82f50fd6)) (q (w 0x105e1c6881f0eaa 0x114e1a280710921 0x2743de82f50fd5 0x131607c866a8923) (w 0x1312287c90715e5 0xbc40c444c581f6 0x62607a809d0f7a 0x2743de82ed098a)))) (q (q (q (w 0x14e6126815e898b 0xbc457d82151751 0x153604e87bd05f2 0x15322c7c4b3089d) (w 0x3642ed454d810e 0x301c02b85da8b33 0x21422d4c4d507fe 0x13342058407159e)) (q (w 0x20ec23f85a9080a 0x1c3c0c187830ffa 0x124404e87bd05f6 0x163c26945ab90aa) (w 0x5ac06d85ab0b1f 0x624407875502d2 0xbe41788afb0506 0x216c03b84910306))) (q (q (w 0x1934471864b11f2 0x19ac05186531176 0xbec38788550112 0x28e2a6809d0f7a) (w 0x19aa0c4c2b30639 0xc9c10981890112 0x2a141ac87330faa 0xbc457d80a31312)) (q (w 0xbec387818305f2 0x2154248809d0f7a 0x254457d40a38a9a 0x2743de82f905e2) (w 0x4645a641898146 0x60c07a880f0992 0x215424882fb0e1e 0x28c04e87bd1222))))))) (q (q (q (q (q (q (w 0x1f5208cc6531176 0xd74542827304ce 0x2bec54888510232 0x1c3c0c182f905e2) (w 0x124404e87bd05f6 0x28e0c480a310aa 0x3d43aa812b089d 0xc5415084c503be)) (q (w 0x2a1432588730622 0x82410987d5065a 0x2bec42a854d0146 0x1c3c0c182f905e2) (w 0x124404e87bd05f6 0x46609c8b9c8147 0x3dc3aa862f1231 0xd4c04e87bd01ae))) (q (q (w 0x5ec3aa41838922 0x28c12b87a28313 0x62424842578eaa 0x203c5f084d684cf) (w 0x28c3d1857b080a 0xc463aa826701ae 0xa6c18ac2f115f5 0x1ef428e8311052a)) (q (w 0x207c1c680f5013a 0xe34179880e8623 0x1e8c06b82670eaa 0x207c18888510146) (w 0x28c20b87a28623 0x40c1638a20863b 0x134c25c8854882f 0x95c0b5885b0d2a)))) (q (q (q (w 0x113e133875501ae 0x20ec0c1841706b1 0x28c3d184910f06 0x1ef418880f70e1e) (w 0x192c30285f5013a 0x35c12b816b10b6 0x203a0c1c75504ce 0x113c0c1865f0812)) (q (w 0x20ec26b84d307b6 0x5ac42d86950ffa 0x1d5413380d704ae 0xf6e203880e8307) (w 0x13541eb83ff101d 0x1a54303867707b6 0x35c12b816b10b6 0xd642ae875504ce))) (q (q (w 0x192c0c1831d04ee 0x1c3c12b816b10b6 0x1ff441d831101ee 0x124404e87bd0f06) (w 0x99c06b80a30f46 0xd7424840f78eaa 0x135c35086550307 0x41c1cc804084af)) (q (w 0x17c40778359058e 0x173c00285e9141e 0x2a45e1802300ae 0x2d6c1f883ff02d2) (w 0x95c13b880f010a 0x195430585f711f2 0x20ec26b86a10d2a 0x124404e87830ffa))))) (q (q (q (q (w 0x2152020c0a30f46 0x100a077c491066a 0x301c28084d311f6 0x15c12f864503a2) (w 0x309c2ec8055022e 0x2d6c054862b010a 0x41e30c85dd0c16 0x82418783230fa9)) (q (w 0x283c083802104be 0xd6419380ef1442 0x2743c187fd1076 0x9dc0208409010a) (w 0x18ac08a849104ea 0x28c3d1860b16b6 0x111c1d640ef901e 0xc404d410788e6))) (q (q (w 0x57c08383930056 0xbc42e08afb00e2 0xd6419381490e66 0x2743de85270a52) (w 0x12b408a80f70922 0x15ec139899101ea 0x3bc35084d304e6 0x3d2015c041080a)) (q (w 0x215413989910b1e 0x101401586531176 0x27041ac402b8082 0x1a542698855180e) (w 0xac0b4885b0c96 0x1e0c3fe883b04ee 0x28c3d180850922 0xae020880f0812)))) (q (q (q (w 0x2a401080550bb5 0x2d6c0b4825d04b6 0x86042885b10d6 0x192c0108c0710a9) (w 0x1e0c3fe883b0306 0x203c20480a30f46 0xac34c802b0082 0x27a010c7550922)) (q (w 0x17c3ca402b87a6 0x2bec36d866b0056 0x259c1788473018a 0x2743de8393040e) (w 0x1ac07b849106a6 0x319c42640418146 0x2e3c3ca852d022a 0x20f40178ac705da))) (q (q (w 0x1d54407808501ee 0x132441688550966 0x15ec29380410012 0x9cc05187a30af2) (w 0x207c04e87bd05f2 0x27e0108475071a 0x319c52881151739 0x2ff442681f9031a)) (q (w 0x20f429682410056 0x12441a9809d0f7a 0x1e8c407808501ee 0x20b4051806b0eaa) (w 0x841c6881f0992 0x104004809f062a 0x20b429388550966 0x9cc26485790af6)))))) (q (q (q (q (q (w 0x1ef417c838d103e 0xc740108475013a 0x9cc4c840418042 0x1060108041063a) (w 0xffc06d80d91295 0x1a5430588f916b6 0x11fc25984d50d42 0x1ac264870f105a)) (q (w 0x1014209843510aa 0x207c40780850082 0x20f43aa8021071a 0x28c3d187831076) (w 0x106123875a8043 0x95a04ec55716a5 0x1e8c01088510522 0x8442883e10146))) (q (q (w 0x2144148831c813f 0x27c05187a30042 0x40c05381668043 0x624010409f81b2) (w 0xfbc2a140218922 0x29e0068b788147 0x1e12077c60b02d5 0x102c47e40f7810a)) (q (w 0x5262598498820f 0x302a0c1c0870ecd 0x19cc1ff4189810e 0x7e60ef851283a3) (w 0x91e03b80850531 0x95e12182490141 0x2ae2133c983093d 0x2dac148c00f0016)))) (q (q (q (w 0xa1455d8a908533 0xc463c083fe861f 0x222218ac11502d1 0x1f22133c12b04ce) (w 0x1b8218ecc81089a 0x2c2219ac53f07ca 0x5dc666438d850a 0xf4e13c8a248733)) (q (w 0xf5e4fa83a50a15 0x28221edc1310861 0x85c5d443e1896e 0x10d65bf826e882f) (w 0x11362a388f30579 0x1adc37482dd018d 0x59a16ec811057a 0xb9452d444f88c2))) (q (q (w 0x11602280a08923 0x58a041c2170105 0xe0428841638236 0x13161a08c2e8973) (w 0x149e2b9850504d1 0x1c94181817f0e01 0x1d1c0ba87248607 0x2b943804287850e)) (q (w 0xd0418142fd85fa 0xbf43b8829706be 0x300c0b782871556 0xa5e2598820850f) (w 0xbf60438bc5116d 0x1d42181cb27030d 0x1cfc3a987490456 0x1ee2115c7130e8a))))) (q (q (q (q (w 0x6d22a6c81b0b6e 0x20822aec3a70186 0x21425f45738a92 0x1ebc1438801097f) (w 0x2ab43b8458f8e8e 0x16ae26f8c2913d2 0x125c5a645c99036 0x26422f3c2871002)) (q (w 0x11d42028ce31236 0x125c14384d309aa 0x2b8c14385e7103a 0x163c01e87af0d9e) (w 0x29e41478b408bcf 0x50c0b480771816 0x2b8c28e8747050e 0xa2c1a189d08bd3))) (q (q (w 0x2c4a2f5c8171236 0x307c2f58b530f2a 0x216c2f481150b56 0xa1c28e835d0c96) (w 0x50c2c7803d0bce 0x16ae3d786cf15c6 0x17222f4ca770d91 0x189460f89570272)) (q (w 0xa5c40988010816 0x1ebc3678ae30286 0x179c2d5881d0bd2 0xa5e2c7803d050e) (w 0x2c1a2c7c1c9152d 0x16ae109833f0502 0x17262d583050ee1 0x179e20589370ad5)))) (q (q (q (w 0x17ae14b83050fb9 0x179e14385730bcd 0x2d4c07180e91359 0x104149806b080a) (w 0x3a60a18ae3050e 0x200407485e71039 0x1dc423a82970fba 0x1f7417f85c90bd6)) (q (w 0x14da2f3c143052e 0x180c40e86b10ae6 0x904497816716a6 0x2c5c18f81150412) (w 0x38c45984db0b1a 0xcfc2f385c3060e 0x205c14385eb0ee2 0xa5c3ee82ff0b92))) (q (q (w 0x50c57187af0d9e 0xcfc3b845e78e8e 0xbfc2e4433d867a 0xa1c61087468bd7) (w 0x45457083228be3 0xcf42f5803d0be2 0x1b24315860b1002 0x149448585730ad2)) (q (w 0x16d457185e70a2a 0xa5c3ee81430f5e 0x86c437837e867b 0x205c45987710a46) (w 0xa5c3ee8aad0b92 0x137c4bc85a30286 0x1b3c19e881b15c6 0xa5c3ee83050f5e)))))))) (q (q (q (q (q (q (w 0x1b3c26f89ea852f 0xf2a19ecae30f5e 0x9cc18287dd1266 0xcf614b803d067a) (w 0x1adc3a380e301dd 0x24cc40e85490a6e 0x9bc03b83090c4a 0x2bc42a684db0412)) (q (w 0xcf46148b65155e 0x2b8c14381b9036e 0xa5c13987af0d9e 0x6e60f685c281df) (w 0xb540e488eb0369 0x20020dac5a5055e 0x153457684b712c6 0x23cc31281150276))) (q (q (w 0x22dc44787250ede 0x21c19383450496 0x1dc41098c0b05fa 0xa5c1398a03036a) (w 0x1ebc36780ef0bd6 0xe320dac14315c6 0x110456541ed9536 0x7b43b883a719c6)) (q (w 0x205c5a9899107de 0xbf40da881c85fb 0x50c3d786cf01de 0x6d6571829704e6) (w 0x38c4008c7d17c5 0x27f418387470e4a 0xa5c14382790fba 0x1d1a17ec1b5007a)))) (q (q (q (w 0x11d4247830b01d2 0x156c18f858d13ee 0x2f445a98a9b1402 0x205c3b882fd103a) (w 0x50c3d786cf15c6 0x6d4077829704e6 0x6f416a86d881d3 0x3a45568bed055e)) (q (w 0x1ebc0a186cf036a 0x220c042887481d3 0xfcc13440ef84f2 0x12cc5a6414384da) (w 0xa5e25a849c836b 0xd7c17ec1fd125d 0x4860908296867b 0x5c11982c71289))) (q (q (w 0xd7404f810303e2 0x2462081c16b020a 0x137c55040e381c6 0x1fa4262806a83e3) (w 0x5e40bd87310e1a 0x5cc36a429782ea 0x74c16a826a8797 0x5a403b895087e7)) (q (w 0x5cc4c4864b10b6 0x1fa442981150ea6 0xfcc1a28731067e 0x5cc4b78c7482e7) (w 0x5ce0ef83f3047a 0xfce5d181df18e9 0x4d609881350d05 0x5ce0b9821307e5))))) (q (q (q (q (w 0x74c0b982f104d5 0xfce10f8bae82e7 0x2b2448844c582e6 0x25b426e8c750ae7) (w 0xaac17c826b0426 0x5cc26282b30d06 0x5cc159868314ae 0x5ce0b982ed098a)) (q (w 0x9aa081c10306b1 0xd62159c2f105f2 0x4540bb84c590be 0xc7c1928753064e) (w 0x84c0b982e701ae 0x1c3417a87e90566 0x190c3ab417385f6 0x1c9c375871c8567))) (q (q (w 0x4ac3e945c98e26 0x2fbc0b145e79056 0x17c62d680208bd7 0x29720e8c1d10ad5) (w 0x824460460d81ba 0x18664978b528c2f 0xcd230dcaf31021 0x268c4154643924e)) (q (w 0x1d3c0bc87088c8b 0xd6c46181c68cc7 0x1d4c0578756838f 0x255a333c7510e8a) (w 0x16bc010466b84f2 0x19fe2d787dc8ce7 0x1cb2051c3e50145 0x2b04413874f0a66)))) (q (q (q (w 0x319c41543e58be2 0x144a299c7531096 0x9a34ccb1908e2 0x31343a046af831a) (w 0x1b065b187530e8a 0x1b0e5ad890717c9 0x1f6c4018279038d 0x282a0e3c80d1022)) (q (w 0x1d143a0875716c6 0x5bc04b46cf8ea6 0x8944a68ac48daf 0x1c03683b08db7) (w 0x3d426483e48e1f 0x24b454d892518ee 0xad415582f90da6 0x17c191806300ee))) (q (q (w 0x24465b406180c2 0x2f7a030c06116ea 0x6fc279850d0be2 0x634387409189e2) (w 0x24b43698061052a 0xbec17282f50122 0x18615582b505f2 0x20ca048c2e507e5)) (q (w 0x1b4c279850d0be2 0xaac15a82f90ae2 0x2c6407a43f385ca 0x17c191473389ba) (w 0x1014036809904ae 0x274c32988bb09aa 0x132422c818d164a 0x86400382070e66)))))) (q (q (q (q (w 0xf92036c61302fa 0x31dc3a784c9048e 0x116212bc5f101ea 0x143412b43e593a6) (w 0x184c0df84dd00da 0x95e0be83e480db 0x86409e87951881 0x18c44283fc87cb)) (q (w 0x92453e89250772 0x1a1c0c680968493 0xc8c5ca805f00b2 0xf9430982190492) (w 0x2102124c98f0702 0x1a7c5e481c70b06 0x2d341fd45f19022 0x1b04592824702d2))) (q (q (w 0x17c412485110a2a 0xf94010867308b2 0x216c47c88c51176 0x138c12b864b0ca6) (w 0x5f401e806d0db6 0x184c17282fb05ea 0x18404883f3037e 0x2d12030c2ab056a)) (q (w 0x8842a0406d85f6 0xe26480028123 0x926408840b10a5 0xf962e5825789aa) (w 0xd3e642840b069d 0xfce2028579073d 0x1cc43a980850c89 0x289a2f8c80d10a6)))) (q (q (w 0x231442d811b089e 0x113c0fd87a4889f 0x192c32688e30b9a 0x1862309c4b70ce6) (w 0x22fc2ae82f91402 0x1c7432e8ba300ca 0xd643958327065a 0xb543b7461993a6)) (q (w 0xc7408a82b50cba 0x1864325885b12fe 0x1bb438f871301be 0x11540be8c890e36) (w 0x186624986730b6e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16309264599),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,702645109115854879),(16,1982578),(19,62871522110316105037971596),(21,62871226962413673927262344),(22,38883813485617791311710777597212483598),(30,1425454),(32,132506654998701),(34,7674750854956036751495),(36,596752388752168830615831494825),(38,309515235402071392051897032733),(41,117660630597718),(45,11806758476523107786784),(48,102816619585675),(50,1094478076094898315),(52,8707921672960638042284),(53,1425561),(54,15369683127),(62,1932106368723574816),(65,1058470169931014317),(72,1062978719843836079),(74,2914887322415409610766),(78,1085496718316142765),(79,86448526675461624815624211),(81,129206643695786),(82,73449143430113391803678854),(83,96768768565387),(85,133606166798551),(86,4828281495608178119291935910309700216530485254),(87,13577366650333239771215),(88,6241869902),(89,127242468005662085500534803),(91,8117414157133615882380),(99,13356523701925722046506),(104,1103507265045233832),(105,40546383056589018126502645403584004248),(113,529893348547038182058183876622),(114,12987327533057390854176),(116,14362787926),(118,4612095886679368613917),(119,34155069282436737415774239),(122,16242229462),(123,23879015370789649801011226),(129,29233222134314316329596799642261265991261227237386),(131,4169360520860974448654),(134,4612095893826194112543),(135,1292601816894627872),(140,68916852234211894783967389),(144,1558295503815794717),(151,14955417426364607916704153666395979791),(154,8855279414832968810608),(160,119859250954395),(161,8486322025807343861928),(164,1558314196654506058),(167,64986515114354248252702858),(168,91280762078642418556985386),(169,12987588791863825932342),(170,1040455773166362759),(177,10551947467966604615705),(182,1085496715363328157),(185,1080966727188471920),(190,105563586494497),(192,12886179873),(193,7084337934513204150336),(195,4746623645332425715597820526059534),(196,102816082665611),(199,2089335797133173826439968242941962),(201,18943669410329915909079727572120764447),(203,91819019944070),(204,94018043199622),(205,7708093149182888012823166202634266),(206,124804368777350),(215,14905419600110310195234),(216,92918531571846),(217,95117554827398),(218,12987070839973460172832),(220,8560262133286075433112),(225,842269349196906635),(227,594277112398223713987824312352),(228,1099011912359174291),(229,950361788171845811),(231,133055269535772),(232,34156139261164601313984526),(234,96768768680071),(242,819750800968704134),(243,1035927981531660455),(244,1035923583082487942),(245,1035927981128999046),(246,1085494516340089005),(247,8633913992795529773222),(248,8966176092743498285194),(250,8892384612849569677486),(252,1040455772025577647),(253,133606435250206),(255,594274090083935937877033205900),(257,842259452384034894),(259,128103306305670),(262,127006881996969),(263,10994736874783114616842),(264,10994736881380184383498),(275,837765199746654346),(276,126456320933946),(277,72544183234991230369923102),(282,14020088496554242351149),(283,13578424996245335941165),(291,68915671611056628024205327),(292,16107143249),(298,1059696320886729280101571313679),(299,1585399018552000544),(307,27506087995559712257204238),(309,1080962878159519856),(323,14362001441),(328,8412526041763293757582),(331,1080966722422579231),(332,72846451628415734097707150),(335,106115489980576),(339,11289920813158069854226),(340,3394610784961363705887),(342,981896331680506002),(344,1099011913835520147),(345,72544183234991230370045982),(349,837769598330101906),(350,1080992561818869838),(351,134704335896755),(353,8412557569709665730702),(354,95662813470735),(356,63140865383266934065693321275441217602),(359,105565801365660),(360,65289927079803932852248712),(361,119859250946183),(366,1069652738125663932754034442318),(368,96768432914478),(372,1085494518218948759),(375,6973711533059362496566),(377,34155401386880458299793430),(382,125356406612139),(385,579421831705618354792619565070),(391,1085495065290580110),(392,24181431311140196295327758),(394,1288114707726852110),(398,86446239720617418101612566),(404,1441187618846318624),(407,126039482375444899532595231),(408,86749393237969451354644511),(410,1062978719844090065),(411,1085484072389058733),(414,8412584595705812050080),(422,1053910488633172043),(423,1080981568514367569),(426,1634868791504920608),(436,1094504467595583690),(440,11585037196439035723823),(443,7674638263316823261320),(449,73753441154562478107672726),(450,8707655931444491026493),(451,12027736550504451858438),(454,1085470876840091821),(456,1040455773099180175),(460,2398346975798534291481),(462,601707776203323071161389383848),(463,16106790942),(464,309520072839559989372977274906),(465,1058470719284175019),(467,133604757168309),(469,96768768655499),(470,16174973101),(472,53198934889711962890010758),(473,264948790484262719457119920175),(479,13023964329771623342172),(481,2535581007247792619714919440703520),(482,12175328513094859710491),(483,12175328519691929477130),(485,1441187618846138397),(489,4169432579004432769056),(491,1044962122311319761),(492,34458075608697675058839570),(493,601707171445247329423250923675),(494,517249969260297448407461202620828797698114),(495,226503757791264),(496,1032515441575152628214060523546),(498,114860940452145351539261472),(499,133605160034473),(500,129207784546474),(502,579421831705618373486196416542),(504,12322785372643577421855),(505,129754183901214),(506,4169378535259148509209),(509,8855419025868774957083),(521,132506453704913),(523,129204361732238),(525,1860037229746470986),(528,12470512451469814947858),(529,68916704768357243251392650),(533,1099011914909573335),(536,8966135553199758000274),(538,8412584591307429953678),(539,1585317101915709472),(541,1026926829725147308),(542,34155069282441135797829663),(548,8597218666330316988586),(550,73451099019169083748622414),(551,124826202971104286670577693),(553,8707705472689995358365),(556,12281446447),(557,42885316059195),(559,2974049),(563,4612208486566060326944),(565,14020088509750529499165),(576,4169378535259148509216),(578,1026940026482163865),(579,8966176069101918019757),(580,1040432131049119914),(583,125358889861273),(584,1040455772226904243),(587,194068164771872),(597,986403777450582091),(604,127558852329543),(607,23878683261842879380979743),(609,1090003616478724307),(610,2398346963154150572054),(611,4169450606598893985824),(615,1585315452715278361),(620,136187610749469958703415500814),(622,16242262243),(624,15705358563),(625,16242229475),(626,1085473625149415454),(628,129204428857483),(639,15052993573043099418649),(647,1292595220764508174),(651,1062978718233125037),(652,111229772407008091563483166),(653,1621353597059530792),(655,86441553765684210439553055),(656,1085496168560328873),(659,72846377854976078946623658),(662,132506923434157),(663,1080992019110232232),(665,4868357726705376113760392634908686),(668,71636972226331059042861204),(677,34155548960837447029350425),(678,128657223237738),(679,97025262704693799339647007),(680,15772074014),(681,307042076882487431396084695084),(684,1058458625931436205),(686,8965959892469365686406),(687,131957302050988),(688,1022419930287661190),(689,131957301805228),(695,15906709713),(696,15235211436),(697,8523413676186657964167),(702,8965964399368870273158),(704,13578388967448719728672),(711,604188189458564977791545606331),(716,1012654900665982928595003195398),(719,130869430062562644857184281),(720,1675403390463148084),(723,132506789003294),(724,263428181326936631277573165434871483868691853077495814),(725,106115422871725),(732,846779546028187787),(740,104580127014836859749089308),(743,14351864145614343323654),(744,1860046026913366058),(745,131956025802833),(746,106115489980449),(747,14315123789751604543522),(748,14942159955973048975366),(749,15089733908562725388294),(750,15089887040847405711394),(751,3449143),(752,3023169),(753,235851418828832),(754,3547451),(755,8855419042361449373723),(756,202864257794080),(757,37782289539703984942719001),(758,1080993112984207494),(759,3350805),(760,72544183234974734742839328),(762,3449113),(763,3547417),(764,57491443542417847953778846112267059206),(766,132506923409584),(767,126458467762269),(768,3023135),(772,3514655),(773,3547423),(774,15975128083406243708953),(775,14794739135668052885538),(776,14499591248083033849922),(777,6511247763811121367257680342941725),(778,1819516928466272310),(779,51684530623402246461054990),(780,475416128800924194493820166172),(781,1504270452846575630),(782,3186987),(783,1094498968963309715),(785,3350827),(786,14362787964),(787,3481903),(789,3547439),(790,3350833),(791,12886147105),(793,1085484072388919469),(794,1414228693312036890),(795,409871548636438542),(797,3547447),(798,1058456975657246874),(799,3416379),(801,8855495625552462225580),(803,3350845),(804,80273610948675),(810,3547457),(811,3187015),(812,132506923630765),(813,14647165200672710262850),(814,1094478076094898330),(815,14942313105852063088706),(816,80273610948638),(817,126454038577185),(818,1035908187906162790),(819,1657456619972001822),(821,111225787599529898595065903),(822,4612172451171568713757),(825,1982551),(827,3481935),(828,3514703),(831,117660630016064),(833,1080944184179867760),(834,810742502202245148),(835,129206173704365),(836,9003105606939157643476),(837,1080992019110232231),(839,3514715),(841,594245071879327059109264850984),(844,1040455769877831814),(846,1099011914909311159),(847,85767141990461),(849,104575478007447634317598735),(850,175933739245600),(851,309519165923766780676683456544),(855,515043509718041376025102975116),(856,3416427),(857,32342381650910976496230442),(860,69521204589670402100715667),(861,68915671624575129729958038),(862,1878034033922162714),(865,23879015370789649801011222),(866,8892375597952793968813),(867,8670987639222433071242),(870,35365286459720864111280180),(871,72544183234994521589940254),(872,11585118278274758623261),(873,1026919683100868776),(874,1441187618846146589),(875,792711609139134497),(876,8633923006042299809964),(877,1080993118353318027),(878,8633918497494601515146),(880,1062978719844090060),(881,9003105611335123452051),(882,571966081251154740567234699324),(885,12765561280205473407007),(889,684627416971264024),(890,12885540897),(903,53199119393185895722107019),(907,12766200827090043633755),(908,16174940329),(922,15436529788),(924,1562766664964194318),(925,856727051368718100774339076155),(941,132506990731472),(943,819735405792378934),(945,837749804301860922),(947,864771402066083904),(948,6715403053039013118006),(950,80273610948686),(951,7084391996402779259034),(952,963869287847886934),(954,981864992377716826),(958,133605831123122),(960,1508723469435748366),(964,98967590600828),(970,130304678666394),(972,72846303590543996907642912),(973,15975290227836303171606),(974,517249969219735105684699342343547459797058),(975,133605831139541),(976,1094477525197996179),(978,1080992561818869790),(995,963872585039945786),(1034,68172875292687),(1059,128657491050589),(1067,1504264403250921542),(1069,3383583),(1071,1445673074652561430),(1072,851278747542053002),(1073,10551947470165694996502),(1074,157784281055264),(1076,1094503917638443206),(1077,3383599),(1078,1585315452715278367),(1080,10552096082356328456218),(1081,3383611),(1083,96218408665131),(1084,584376615431939793531317059724),(1086,8117414164280642871450),(1087,309519165923712734181814820878),(1088,103366643761179),(1089,1441214007527989280),(1091,8597002492448422625334),(1092,10551947470165694996494),(1093,10551947473466041819150),(1095,1094477525801844870),(1096,981890282352779328),(1097,109412398870107956041179215),(1098,8892375605098747134086),(1099,1085497268139057325),(1100,574470071142725062103885766746),(1101,1062978716085379211),(1103,91583030719768197303885838),(1104,1288059732078305294),(1105,8633913992245169733770),(1106,1085487369044762714),(1107,100617059377294),(1108,1044962122311065775),(1109,1085494518957400239),(1110,68311392862410090492641326),(1111,19647258394216945615552526),(1112,851266649557827642),(1113,8560329705972183711912),(1114,209463139762208),(1116,12765628834200219279389),(1117,3514721),(1118,2892097),(1119,119857237680263),(1122,3383643),(1123,2892123),(1125,1085495066498539680),(1126,3121499),(1127,80273610948732),(1128,4462605538907061055616509398958228),(1129,4169256920475211399182),(1131,117660630564928),(1132,14362787870),(1133,68915892971990466314748043),(1135,104580717175522187203534930),(1136,1040432131183337622),(1137,3416445),(1138,14315123807345938333762),(1139,133606032556210),(1140,16309330098),(1141,103366643826827),(1142,9003105606937009897652),(1144,133055269830720),(1145,1094504467595583658),(1146,19647258394225192422604814),(1147,1040432131049119886),(1148,3383631),(1149,2892111),(1152,3416411),(1153,1094503917571162290),(1154,128101427052646),(1156,10552240221736747139086),(1159,1044962120432017583),(1160,1040432130981970062),(1161,85766269542459),(1164,2398292919958622093326),(1166,16309330130),(1167,864793943195303969),(1168,1035930179346415643),(1169,3481969),(1170,129206173802669),(1172,3383659),(1174,8412557569709195894923),(1175,1026919682966642856),(1176,1099010265910542536),(1177,132506856063145),(1178,2974017),(1180,209461327659040),(1181,8486484158686758821927),(1182,130307833077932),(1183,12550840474),(1184,2398346977998832664602),(1185,1049464069583937707),(1187,19647258394225192691040270),(1190,129207784136843),(1191,129207784038539),(1192,103915594293390),(1193,96218610188430),(1194,14020088508102268911676),(1195,13577366650333239574576),(1196,7084252354570109820987),(1197,4169450606598625550368),(1199,106695673137442950270910544),(1205,133056477987028),(1206,1094477526070509718),(1207,1094477526070542490),(1208,869297544030929050),(1209,8929251052458102587560),(1210,1044962120432017543),(1211,16376332457),(1212,1099011915513610422),(1213,8965959893569615552647),(1214,409875946682949654),(1215,10551929440923711389721),(1216,1094498968359362743),(1218,8296213655892576140887563882840074),(1219,1099011915513651410),(1220,1441220604597633053),(1221,13356005721448725102666),(1222,109412682498185),(1224,132506654998704),(1225,1585317652208025623),(1226,12214755358),(1227,264946977058585753522872246294),(1228,104576031414278396255133725),(1229,157785824821280),(1230,3246987262537337356302),(1231,10551803340134145040406),(1234,3394610785512663023642),(1236,100954161428869262558674958),(1237,134156727763125),(1238,3246987262537337356310),(1239,1657386792527921231),(1240,127008761110697),(1241,114856808354456192248676430),(1242,1085494518957400233),(1243,819746951604134034),(1244,106115489964192),(1246,126456052285468),(1247,8966086009753754329254),(1248,123617277192009961460531234),(1249,133605831123154),(1250,12953419806),(1251,72846303590543996907651104),(1252,4612172457769041354777),(1253,133605830877365),(1254,193528072994848),(1255,129208119345182),(1256,73450656103665879947215002),(1258,1589839392300859421),(1259,68725382848541),(1260,4612172457219889520669),(1261,68613440138143526198296711),(1263,100061799997494),(1265,100059920646177),(1266,562998336295403549),(1267,15436529779),(1268,1058470169796780186),(1269,15503999145),(1270,1094503917571096749),(1272,601707776203323071159241900200),(1273,1026919682631098536),(1275,134156593717464),(1276,14020088505352482938909),(1277,1094507216106094805),(1278,12953428125),(1279,104576695564619044209549341),(1280,1067478468093370536),(1281,127005405601927),(1282,100059182391311),(1283,123615100291544634567647238),(1284,1032515441575152628765896966170),(1286,1441220604597805088),(1287,117269494144196338226946082),(1288,1878069771875614780),(1289,122407096840658888262115334),(1290,238048629981216),(1291,1062946277405098086),(1292,157784281153568),(1293,708174244735713846544371671072),(1294,792729753094414482),(1295,6899861494274374975636),(1296,122105197422654854925770786),(1297,1085494518957654216),(1298,4169432579004432777248),(1299,12765709898993713274909),(1300,3394597262067920928797),(1301,73450656238788712510881960),(1303,8966158069546815512711),(1304,102816485294234),(1305,819754099772031030),(1306,175926223011865),(1307,1878069771875745884),(1308,14020088509751939129436),(1309,127008761372873),(1310,132506722107585),(1311,132506990485680),(1314,132506654998703),(1317,4612208486017848016928),(1318,4612208486567603830816),(1320,8929061901822569136274),(1323,1058448728514674823),(1324,132506990543023),(1325,127008761258150),(1328,3394561215127013769238),(1329,91282533294843413626478606),(1330,7674638253419138211976),(1331,8855491099955487432747),(1337,125358889951436),(1338,1085494518957678806),(1339,238048629882912),(1341,1058449279075868826),(1342,864795044317896860),(1343,8929309626194514911448),(1344,133057081966793),(1345,842273747780214938),(1346,1441220604597854240),(1348,11806479192865622065184),(1349,8929070911221921120426),(1350,86441406101644783734988825),(1351,72846377854976078946623630),(1352,1085463729074946190),(1353,968376736504135827),(1355,981904030141407378),(1356,1044962122311000233),(1357,132506654843053),(1358,1589821252104241226),(1359,3394610785512663367712),(1360,1058470171877130378),(1361,3246987288378746339342),(1363,7121294492848293650486),(1365,106115422855328),(1366,133605830910133),(1367,1040428282691272873),(1368,102258474082319),(1369,10551947455322220896270),(1370,6936818041062713122950),(1371,8966135548799832473746),(1374,8523413684433464967302),(1375,133605830647955),(1377,37782289530698984778358806),(1380,127008760782983),(1382,132506655146150),(1384,8670951598329846628490),(1385,131956832125040),(1387,126456723587136),(1388,15436529742),(1389,131956831862896),(1390,4169360520861242884110),(1391,34154552692529633180172302),(1393,15436791990),(1395,1585335794216992797),(1396,19647073926776208520060942),(1399,7674638251220114931847),(1401,1504264403250921486),(1402,105557411618831),(1403,163425616307353245215308726278),(1407,837768498281513018),(1408,1562793056464879630),(1409,8412526042313250930856),(1410,98967590600734),(1412,846779546095444141),(1413,56826413414915840278855710),(1414,864790096045736000),(1415,58035339234529919429312576),(1417,1085496168627437740),(1418,8043645166094993940544),(1419,102816283992218),(1420,1040455773099180166),(1421,1094503917571063974),(1422,1094503917638443174),(1423,11745444009),(1424,6862977020473640075402),(1425,8043627195683594010770),(1426,14631010397),(1428,12322906976431257542726),(1429,12322906976431257542670),(1430,968374537145409671),(1432,14020088509751536353357),(1433,96768768680078),(1434,8670987648018593210506),(1435,1058470170803527855),(1436,127008962789590),(1437,1630427866926506026),(1438,4612208486566060097565),(1441,96768768532615),(1443,8892199938323725557814),(1444,1085496717980590253),(1445,130303873360038),(1446,1585329197416046624),(1447,128655344132265),(1449,132506990731440),(1450,12765628834750780792858),(1452,819750793317179407),(1453,10551893420373096783894),(1454,1049438776252481590),(1455,13355929156955920621615),(1456,14362140702),(1457,14630494238),(1458,127008761045161),(1459,1585329197147611168),(1460,34155401386895302713409567),(1462,72544183234994528905068603),(1463,119860794843274),(1464,105563317084191),(1465,15772459226),(1466,16175112368),(1467,13356005721448725102634),(1469,73448995856160252102828170),(1470,1080993118353195178),(1472,12765628834200420999194),(1473,13355924648408021327914),(1474,981870491076845706),(1475,1058442681200779430),(1476,16108069005),(1477,103366643605651),(1478,124806650757288),(1479,8412557571359201657000),(1480,1026919682631073959),(1481,134706416476340),(1482,8043694750228364476572),(1483,500184299868763656465291255862),(1484,1058449279075877039),(1485,1012654900665982928595003260938),(1486,68915671624569631903293594),(1487,127006881947814),(1488,106115489988765),(1489,1094478076094898346),(1490,18777373889419200718953653516160606242),(1493,8634121186418619629703),(1494,1914091971288039503),(1496,842270998598623371),(1498,1080993118353236138),(1499,132502896558222),(1500,8080516174183870578843),(1501,15436529694),(1502,133606165790750),(1503,127001244287006),(1504,810742502202212376),(1505,10551929462364255281166),(1508,6040502350),(1509,98967590600782),(1510,981870484633411611),(1511,86446239585456102966550542),(1513,96218407903275),(1514,10201079841),(1515,85768014356507),(1517,963872585039691799),(1518,100953939833753197487767566),(1519,1035926881885814886),(1521,34155548960833047976206358),(1522,12322780866295170981919),(1523,11806425149670160719904),(1524,1441187618913247257),(1525,777516413555760094553181634604),(1528,1876184),(1531,11543978062),(1532,1099011913835569335),(1533,1067480117562171565),(1535,126456052252696),(1538,1002846284386229907804389965890),(1539,15053106169082238533698),(1540,1058470171944280203),(1541,102816082665614),(1542,100065759387672),(1543,86441406191725022686732313),(1544,981883686357368922),(1545,117660026503254),(1548,15053002578592818323462),(1549,2069018727022511956627962493747206),(1550,1085492866602918065),(1551,10469744726),(1553,6604497364079528460319),(1554,8892384613399660986539),(1556,1094503917570875561),(1557,132506923622605),(1558,96768768655375),(1559,106115489980573),(1560,1855545175058276384),(1561,136128068075627420567365118791552516448262),(1562,1080949679992610877),(1563,15369650290),(1566,6641625096038660710431),(1567,1085481872895901865),(1571,10470228001),(1573,12765709907790410670106),(1575,864791745313177664),(1576,936843838571282538),(1577,131951865233501),(1578,117657945735257),(1579,69823878815973622005727400),(1580,15436054615),(1581,15436791932),(1582,1035911484024758359),(1583,1080949682677350433),(1584,8966158076143817539642),(1585,14020606488578863251516),(1586,10552235715935009497113),(1587,264946977058585738679398121486),(1588,8117414164280642871444),(1589,981886981669904411),(1590,1022435325195247754),(1592,1053944575707963435),(1593,131956831314032),(1595,16242229326),(1596,86446239720557494717898774),(1597,8043618171433854951451),(1599,14362239006),(1601,1040455771018895529),(1602,1080981568514555993),(1604,126458199769116),(1605,963856092365529116),(1606,7895909108660830969945),(1607,842273747645841542),(1608,788225052344705162),(1609,708174245916458613843268861984),(1610,708171223601909577270332014624),(1611,1585335794418778144),(1612,1058442681200779406),(1613,11584825526706189361181),(1614,11585118260681968443421),(1615,6936818045460759527558),(1616,4169432583403485921312),(1617,126456722931745),(1619,12766200791903456444442),(1620,8892389103801726271518),(1621,100617394946172),(1622,15369502753),(1623,126039482375444899868139551),(1624,235299850911776),(1625,1094498968694833299),(1626,1094498968694874259),(1628,8633760831917237985303),(1629,12766200861174904094746),(1630,1032514536947242088814227193882),(1631,12765561280206010277919),(1633,128658296979562),(1634,126458468417626),(1641,4612100393577933660192),(1647,7707909931336695836263705259753531),(1649,1094507216106094773),(1651,1950127362490720288),(1653,1035926881885814839)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082451 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c19c89c70c25 0x16cc325844f0e82 0x3b43e04613896e 0x137c10483b90d3a) (w 0x412076c8f306d2 0x11d437d80df007e 0x15243f489f705f6 0x1b2c30780ed0fce)) (q (w 0x151c2ce85a10d9a 0x8e41f1843f0596 0x5340a585cd0b96 0x1f843ec8765096e) (w 0x28e43f4403f8236 0x137c5a9859d0fce 0xbe4500892f0b2e 0x4fc2ae80c3157e))) (q (q (w 0x2e8c32e8065117e 0xc9c19987c1056a 0x17cc2fd86df007e 0x1f8c3a087e5089e) (w 0x12dc30989890f52 0x16bc33985b7028e 0x104a01fc4930b66 0xaa43e040ed8fc6)) (q (w 0x27ec22084b317f2 0x1fa43ad80ed0b46 0x57a076c5470a92 0x111c2148443055a) (w 0x51e26f89870d12 0x1d0420c8af504cd 0x118424f414b8772 0x1904304868f02ce)))) (q (q (q (w 0x52c2cd82a1062e 0x86c01e87c10256 0x272c4f8814b842e 0x137c10483b91362) (w 0x3b43f388f306d2 0x124c33984550a8e 0x1d043f185b70f52 0x52a076c5b30fca)) (q (w 0x27b41dc87410412 0x26c43f1845513e2 0x16dc3d484df1396 0x19cc2d987e50926) (w 0xe0407b803c8297 0x148c43488a90fb6 0x1f042d1812b06fe 0x9341258487028e))) (q (q (w 0xee40a5854107d2 0x26c44e589f113da 0x124c339845509be 0x1d043f185b70f52) (w 0x2e8a07bc5b30fca 0xbc45158b0f068a 0x10c20a3c7e305f2 0x2e8c09882091676)) (q (w 0x19cc15a84550cba 0x1b641a18b0c8297 0x182c63286fa829b 0x19740a586b705f6) (w 0x51c17c814d068a 0x1f9c08687c1056a 0x1ea43a080ed01ee 0x19cc2db84550e3e))))) (q (q (q (q (w 0x1d4a076c03f0926 0x1954305888302ce 0x2ddc5c1880c81ef 0x10c426d8ba30412) (w 0x4c424982b508aa 0x220a0a3c6730cba 0x51c425875110be 0x25b406b80f70d6e)) (q (w 0xf45a9819d03c6 0x84c500892f0862 0x1945d181150262 0x11541a284870cba) (w 0x6fc0db81bd0926 0x2e1207bc673056a 0x1862098c8e11762 0x1dbc098803d05f6))) (q (q (w 0x3b401f849301ee 0x3de33982b5037a 0x121c32e84e107b5 0xad422a8c89068a) (w 0xfc24980f70ce6 0x51e141803c81ef 0xeb44fd848d0615 0xf120a5c1b7037a)) (q (w 0x126424d85490cde 0x11dc22b82c90cb6 0x134c5a6840d081e 0x1a4435086e909aa) (w 0x16dc3d987ab0b5e 0x2f8c3d6414d8966 0x59c08a89d1007a 0x52c3dd814d0c16)))) (q (q (q (w 0x1cf40df81b70ce6 0x1c6c1a2845515c6 0x16dc07b84b3007e 0xf413b8a768473) (w 0x173c4e88a0d0bae 0x1a8402b81150caa 0x11844c98a9f134a 0x8e4073845d01d6)) (q (w 0x6dc33980ed0966 0x1eac39e822d037e 0x1c6c1a287b30eba 0x39e01f85b701ee) (w 0x1dc0428c0b0079 0x2ab45b289f081d7 0x117408387ac81ef 0x534305816b1786))) (q (q (w 0x163c67142398b6e 0x28cc17785a5074e 0x1eec5ae8b130516 0x19cc07b84df0472) (w 0x115457184930b66 0x38a07bc5b70f6a 0x7f451540e38602 0x1474589827301c6)) (q (w 0x137c3da873d0926 0x16dc22a8ae30ce6 0x9e453b814c81c7 0x38e2db80e30f76) (w 0x38c55689eb1455 0x19cc24980f7007a 0x1ed422a8ae30e7a 0x75c4a940e38b6e)))))) (q (q (q (q (q (w 0x2d6422a8ae300ee 0x24d45bb40f78b6e 0x338c13987bb06ba 0xc7c54b820913b6) (w 0x1ee45ac857d0392 0x2ab41d384db09be 0x28cc17785a5055e 0x2b8c071807701ee)) (q (w 0x16dc22a873d0e36 0xe72071c6730926 0x1a743be84f705f2 0x27ca07bc571056a) (w 0x38a0a6c1f7127e 0x19cc22a80e701ee 0xfe076803f0926 0x38e13c85e90ad1))) (q (q (w 0x5ac08180510a6d 0x195430585f71252 0x1f1c26986a10d2a 0x1f2c3e187610966) (w 0xbec5ed85490df2 0x137c3e885b70f4e 0x1f3c39f84db0ce6 0x1154076803f0b66)) (q (w 0x182c2fb810280a3 0x298435081290caa 0x101425987c709aa 0x1f0c3b084550082) (w 0x1f4a073c6f90f96 0xbec5ed80e700a2 0x1f3c2b8873f01da 0xfc2db87a70b66)))) (q (q (q (w 0x10457f405188aa 0x26d428e83d705e2 0x29dc35081b481cf 0x22a401e82790f8a) (w 0x16cc3e780e70fa6 0x3de2db87a708aa 0x2c640038ac91641 0xee44f641b583be)) (q (w 0x19ec23187d117ca 0x38c53b8adf0a92 0x6d401e82791562 0x14542928aff0f8a) (w 0x39c3e989cb01ee 0x1e9c3e7873f00a2 0x19cc2db8455007e 0x159a01fc0ed0b66))) (q (q (w 0x10ea028c395072e 0x7ba071c26d0426 0x20ba073cb0303a6 0xc4c24e85c90666) (w 0x2f3c301863f1202 0xd44b640ed979a 0xbc4bd40f7806e 0x5345c688e68393)) (q (w 0x7dc15a896f047a 0xf843ab414d85aa 0x216c0b487490e26 0x180a0f7c64b0c9a) (w 0x1f7c3f6816907c2 0x7bc1ac87410e3e 0xbb40a6865c83df 0xbe44f9414d856a))))) (q (q (q (q (w 0xaa60f08a5a8473 0x15ea156c289125d 0x13d450042cb8a52 0xda644f825e85df) (w 0x5ec3f64395810a 0x5c60b88a8c873b 0x1c3a1e2c17715d1 0x317c64943d7836e)) (q (w 0x31606286b887b7 0x2b2024c3750091 0x226c54840ad82ee 0x1220bbc2170aae) (w 0x12cc3724049882a 0xf8e1398a0287c3 0x2d4c4c8814b1279 0x10a6287816a882b))) (q (q (w 0x24ba21dc2731859 0x25c0b08289019e 0x1214089443f830a 0x16245c1411380e6) (w 0x326401e4441893e 0xd7a221c077010a 0x1272223c28112a2 0x2dcc007444f9602)) (q (w 0x1524336400f95a2 0x145405744578816 0x118e5b0874e88c3 0xf1a23bc05f07ad) (w 0x3e40d943c7880e 0x61c39f448781f6 0xfb450c8bce830f 0x60459281871226)))) (q (q (q (w 0xbd401e84590992 0x1f6c448802c891b 0x244c1ac402d8fbe 0x2f3c42d864b005a) (w 0xbd40c0822b0606 0x151c5a944b78992 0x66c2e6827309c2 0x238c3258cbb06b6)) (q (w 0x180c42d863f1202 0x61c4898bcd179e 0x1b342e540138026 0x11f402683330546) (w 0x1c0c39387b1080e 0x1dcc3f988231006 0x319c391419b8736 0x66c19783330e5e))) (q (q (w 0x1a5465d84d509a6 0x180c42d890111c6 0x15fc0168bcf05ea 0x61c0cdcbcd164a) (w 0x2c940098187988e 0x151c52c803c8027 0x113c4ec83ed080a 0x1cfc5eb83bd0666)) (q (w 0x1d243a887570e26 0x4e59280130e8a 0x1c4c17a89d70e81 0x10942d180d28547) (w 0x14b41d680d389c2 0x10144e382f9160a 0x27545a684d50ea6 0xce4151847505e2))))))) (q (q (q (q (q (q (w 0x12d43a282f50e82 0x1c4c62380030eae 0x170a151c4c90e92 0x2d342ce87530b4e) (w 0xcbe19c89d508ce 0x2c1465480d3066d 0x101418284e51322 0xbfc5a684d50ea6)) (q (w 0x12d4151832f0e82 0x311c00187570e8a 0x34e26487490e26 0x170c1ec859d1661) (w 0x329c46f8519023a 0x248c47185510ea2 0x1a5434d8697118a 0x15fc23a847f01a6))) (q (q (w 0x1d5c25a87450e96 0x1bbc26487490e26 0x13942bb40d38546 0x11ac2a387a50e82) (w 0x384171432f8b8e 0x1a042888005038a 0x165c21084690542 0xcbc2ce84390b86)) (q (w 0x47c20c873f074e 0x146446f8121023a 0x248c47183bd16aa 0x1d443a7863b118a) (w 0x1a8434a869b0d2e 0x34c64b85510b6a 0x12d43ab82a30e7a 0x1bbc3a48713188e)))) (q (q (q (w 0x11543a187370e8a 0x1ee2002c4c90afe 0x34e4cc897d1972 0xf43ef828d01c5) (w 0x1ec04080ad063a 0x228406e8077010a 0x20943f987030f62 0x2314350860b01a6)) (q (w 0x1f7a056c4d30d2a 0x1f9a069c4c913aa 0xbd4069899913ae 0x2314264857f015a) (w 0x1462384d30d2a 0x1a544628716815b 0x134c05684c9105e 0x20457b40ad988e))) (q (q (w 0x14d44508231010a 0x2fe426d871b1706 0x49409484190b26 0x2d542e486eb153e) (w 0x1cbc3768727077a 0x182c26480ad0e42 0x1a5449488c50d42 0x2b60028c4709a6)) (q (w 0x164c30a84f909c1 0x3641e084190bb2 0x25f424e849b003a 0x1c8c48481630236) (w 0x1fbc401876b0dfe 0x15fc22a80ad1016 0x2314350860b0992 0x1462384d30d2a))))) (q (q (q (q (w 0x15e45b78542803b 0x155c10b8177050a 0x34e39c849a815b 0x386196854f1511) (w 0x38e19683311115 0x1b8208ec6db1669 0x2ed4136411f8ac6 0x15d2118c94f0243)) (q (w 0x155419a85791286 0x56c0be428d87d2 0x3743d842a382de 0x1c40af432f8e06) (w 0x1d5c6358cba8663 0x50402c8160866f 0x2142464141828a 0x1c8a1e0c005007a))) (q (q (w 0xf41e08459167a 0x56a1e0c3c11022 0x64c3eb43ed91a2 0x20443ab884f105e) (w 0x13240c380048843 0xcc239418786a6 0x292212c38f0a26 0x2960eb8a990402)) (q (w 0x10e62c985bb08e5 0x1b4c55e85ab0615 0x119e15a80ab13d6 0x16f445985ab0371) (w 0x119c234846d0b26 0xad405589eb0da6 0x1ac0c4888e88cf 0x29423380ab0da6)))) (q (q (q (w 0x2aba052c46700d6 0xb8a100ca990402 0xa845ad86050bbe 0xb8a233c0dd02f2) (w 0xd140af446b8542 0x143e08a84e580e2 0x18240b181670e46 0x119c401846b0c72)) (q (w 0x71400184c901ba 0x26a0b1c1790a26 0x22e438d846780e2 0x7c45ee87b9080a) (w 0x97412f82730412 0x181c48086270cee 0x11ae3d887ad0c06 0x2acc0b4850f0e35))) (q (q (w 0x1eb43d880eb08d6 0xc264817902c6 0x58e28981c5056a 0x58408a816f02d1) (w 0x11ae1a2807102be 0x11ac6238ab30dd9 0x1bb4202846688d7 0x1c2c1de88b907fe)) (q (w 0x97c139820903e2 0x2404313867704ba 0x21423586030c0e 0xc0b187030dfe) (w 0x1e7c06a8ac9000e 0x76c36980290572 0xe3c28981c50156 0x2940aa806b007a)))))) (q (q (q (q (q (w 0x169c33341638992 0x2d8c20d41db8a2a 0x76c21c86bf0832 0x1d240fd8bbd077a) (w 0x144c01981630e8a 0xad4052838f0a16 0x23344d940338992 0x200c40884b30936)) (q (w 0x11b42de850a814b 0xcc0b1c59b0b2a 0x200c09587c48067 0x56462341db8e8a) (w 0x4ac5c041fb82de 0x119e532815e8837 0x11ae40180e10f89 0x20ac42581930fa5))) (q (q (w 0x5bc23b83ec8a1f 0xaec17285128a33 0xcc0b1846d085a 0x153e2de850c8a6b) (w 0x153a21cc4390a15 0x14d40b1859305ca 0x1dc59281868abb 0x13244a883490ac7)) (q (w 0x994046824e8acf 0x9962f18640811b 0x1f4c38e811b0741 0x1f143e487d70fa2) (w 0x2f3413283168743 0x101459280050742 0x82411f83f902be 0xf44001808d04da)))) (q (q (q (w 0x57c2b1408d8992 0x234177824d04da 0xa042b385d506be 0x79400184c90616) (w 0x2db44898940811b 0x60411583a1179a 0x6141f64265964a 0x1324046830704ca)) (q (w 0x85c0f8408d8006 0x2342ad889683e3 0x13240f2850703e2 0x1b4c1bf84390a9e) (w 0x2e405e89eb1476 0x2adc004800d157e 0x14d42c9859d0aba 0x2ac01981630542))) (q (q (w 0xc1431740338f3e 0x1cc5c486e0811b 0x3c10b81428157 0x7961568bb482c7) (w 0x20ac3e980e30fd1 0x16f44bc41f190a6 0xfdc1f5853e855b 0xbf617e8bb487ef)) (q (w 0x2dcc17e8b3302c5 0x13245b981e485fb 0x10e62058ada83cb 0x31621680c50b35) (w 0xdcc06280890bd9 0x88c2df82fd023e 0x7940b181b716fa 0x3164bc80330992))))) (q (q (q (q (w 0x2b6c24080ef16c5 0x2342648ad915ae 0x6dc5be8209060a 0x31401e806b0066) (w 0x2bcc47d8b4c83cb 0x21456c42fd95b2 0x1429ac2fd0a0f 0x7ec0af8adb164a)) (q (w 0x132400482d301aa 0x1ac019879f0006 0x12c04d41fb807a 0xee41b981fb0116) (w 0x90436383350dc2 0x8ec11e821d047e 0x1324007806b0436 0x5bc29a8ada8097))) (q (q (w 0x57c1af8b25000a 0x29cc12580d50372 0x344a683b900ba 0x15141f48541176a) (w 0x794007804b1542 0xab4062806b007a 0x2dcc019879f0006 0x86c11c408b8992)) (q (w 0x26e5b986db1542 0x253c0af818d03fd 0x89c1a583f7129a 0xbd40018643023e) (w 0x32d404d806b01aa 0x316264879f0116 0x1b840c68373004d 0x514013c15f066a)))) (q (q (q (w 0x8f410e823f0482 0xc06281b70476 0x26c03580d505ea 0x13243cf808b196a) (w 0x57c0c683b08137 0x25344a7805d0496 0x15045da81b7000e 0x26c5be8aa10a8a)) (q (w 0xc264806b01aa 0x22c17a8cb50f3e 0x1a542e3825680bb 0x26e301885b11c6) (w 0x3165e78c7b02d1 0x85c08fc2f9001d 0x132404d85470a82 0x3c10b81208137))) (q (q (w 0x26c0628077114e 0x17408e808b000a 0x25340a2409b8992 0x1324592809a8243) (w 0x796041834a8137 0x26a055c0ab02bd 0xc06a80ab0546 0x79465a81210f3e)) (q (w 0xbd402e84c9023a 0x8c4550409b8116 0xbdc00782170243 0x22c02e809b03cb) (w 0x794476405d8992 0x229a045c06b023a 0x88c00781990112 0x4744768121042e)))))))) (q (q (q (q (q (q (q (w 0x16742c9842d0992 0x25dc007409b80ba 0x16742c984c908ca 0x6341eb411d80ba) (w 0x2ed417a824b0156 0x253c10e88ed0a82 0x22c06a86db129a 0x164c216879f0992)) (q (w 0x474001805d0b3a 0xb4c17a80268157 0x12c120823b047e 0x2a8443081b30436) (w 0x26c08e81b70156 0x164c216808b01aa 0x132402e859d0b2a 0x122013c79f0006))) (q (q (w 0x1e7c1bf8a730716 0xa343708557001e 0x12e264802716e6 0x734042817909b1) (w 0x19943b686610de6 0xae42cd405d8ebe 0x12c02e408b885a 0x89c10482f90116)) (q (w 0x155c00780331542 0x13245b9828d0dc2 0x12e013803d00d6 0x126232846d0091) (w 0xa343708557023d 0x26e01384c916e6 0x3c3cf804906fd 0x2dcc14686e10aae)))) (q (q (q (w 0x2252024c0270992 0x124539847303fa 0xdfc295809b01fa 0x1ac0258007001a) (w 0x155c00780330f3e 0x9c5b9828d0dc2 0x104c16540498992 0x3c024828b0f3e)) (q (w 0x2dcc14686e10aae 0x2032013c4c9004e 0x202c40886f50786 0x21455887ef100a) (w 0x5bc0a082a28093 0x26e4df89808097 0x2ae23782e70b35 0x192c47c840b07e1))) (q (q (w 0xc9c0f881c717ce 0xe9436784670092 0x6cc1c9851900de 0x64c3e7411d8702) (w 0x234c27e88271086 0xc9c0f883d3038e 0xac0af8049080a 0xdfc0b780750d9e)) (q (w 0xb4c1c5803107da 0xc2bf8459023a 0xb6c26480270066 0x32d43cf80d505ea) (w 0x6ca015c2f9131a 0xf41d5826f0062 0xbec13284730056 0x164c369859d0b7e))))) (q (q (q (q (w 0x32d401384c9123a 0xa8404d82f905ea 0x3244137402b85da 0x102c53140318756) (w 0x192c13c83d310d6 0xc9c367835903e2 0x1c4050815f02de 0xb4c01c8077091a)) (q (w 0xf422c80030992 0x102c235403985ea 0x9e41e9894718e2 0x119c02481f1064e) (w 0xbd428c806f0d9e 0x12dc02482b280df 0x116401c81b300de 0x3543698031007a))) (q (q (w 0x2fc428a83b5075e 0x13242e1893105f6 0x9c019879f0006 0x119417c82f5196a) (w 0x26c01582bf08da 0xedc43c402b85da 0x2dd41d686d28063 0xbb417c879f0056)) (q (w 0x2c3465680e08057 0x1e2457f8c11160a 0xc540af40398da6 0x124325848d10b6) (w 0xf422c86cf06ba 0xa0c17a80030992 0xc26480d50096 0x90c122827305ea)))) (q (q (q (w 0x17c0a2404b852a 0x12c141806a80bf 0xbb401582730072 0xbd426480270f3e) (w 0x2ac04d82f9196a 0x132400984b68057 0x228c10a82708073 0xbac237859a8097)) (q (w 0x244c65e864c80df 0x9cc5b68bcd06ba 0x854548826d0742 0xf0417a81dd032e) (w 0x16545c884190b3a 0xbe465a88e90b36 0x6042648b250056 0xe403b800505ea))) (q (q (w 0xbec01582e5004e 0x213c1de82668073 0x20443ab882f0fae 0x1f4407187e680eb) (w 0x51204dc7511052 0x2544136815f042a 0x1d9c07187628143 0x21c46787750cc2)) (q (w 0xa0c05040ab80ee 0x119448e40a180e2 0x2ac050411d97e2 0x23d2050c2f503ba) (w 0x1b3c02481f104f2 0x57c1f6832702de 0x7a422c82d3075a 0x2e4403880a1007a)))))) (q (q (q (q (q (w 0xcc00184c9023a 0x71417c82f5004e 0xbec06a80390056 0x29201cccb50f3e) (w 0x15dc22c86cf072a 0x8ec11f803d0dae 0x72401482090482 0xd140cb8ba303ba)) (q (w 0xad40e282f5125a 0x2ec40f440a19722 0x16f4050813f117e 0x13dc20c81151722) (w 0xad44c0814d0b3a 0xac03780390d3a 0xcc2648cb505f2 0x32f434b402b804e))) (q (q (w 0x2f345b6891309aa 0x10fc592822b0742 0x8fc36b8031080a 0x6dc14181430482) (w 0x6dc0dc8951037e 0x298420d832e8073 0x330c34a8bcd118a 0x1426a83a115b2)) (q (w 0xe418389fd164a 0xc4202809702de 0xa0c0a18241047e 0x6dc2648003061e) (w 0x2bc19b4031837e 0x1a5434d88c51246 0x135456d8ad91986 0xebc1bb81428073)))) (q (q (q (w 0x106423280310d16 0x23b42ce8009156e 0x132400383d11816 0x7ac014802f006e) (w 0x9c01581b703ce 0x79c141879f0066 0xa60db80330056 0xa2018c4b31989)) (q (w 0xf2014c79f075a 0xc439a40378096 0xcc26483ad0072 0x14543cf802b004e) (w 0xe61d68ada8063 0x1be01585bf11d9 0xf4202fcabf00bd 0x1a541f2406380c6))) (q (q (w 0x25e301885b11c6 0x31403b8049006d 0xe845b68913012e 0xeb40c08b250456) (w 0x167401480270992 0xde3cf802b11da 0x1dc21a85070079 0xdc1838005030e)) (q (w 0x9c01984c9164a 0xde0158029037e 0x2e42cd40a193fa 0x2ac11e842d02be) (w 0xa0c038808904d2 0x12c264805f0006 0x28401b8029004e 0x35405c8cb2823b))))) (q (q (q (q (w 0xc420580a481ab 0xebc04c816f15b6 0x11940dc82070a5e 0x2afc02f8ab70832) (w 0x9c019811505a6 0x2842ce81b70992 0x23b41d6811d00d6 0xdc038802b0f3e)) (q (w 0xc403781b880bf 0xc9c56d81c70816 0x17c1f6815f02de 0xf406a83ad00e2) (w 0xdc050811d00d6 0xc26488ed0b3a 0x6dc01580330f3e 0xde272818c8063))) (q (q (w 0x91c47c8bdd0f61 0x2ffc56c86950a96 0x102c56c405f89aa 0xeb42f8805f00df) (w 0xf40af8b25000a 0x25c419f8213047e 0xcc001816f006e 0x6fc01584c9004e)) (q (w 0x1e7c06a80310052 0x25c419f833c806f 0x1141bf405f837e 0x1c6a022c40507f2) (w 0x5a4450893b0236 0x214315860b04be 0x13545ff8ad90d42 0x86402e83d1008a)))) (q (q (q (w 0xf4104823b047e 0x6fc0db89d10646 0xb2022cc47164a 0x1a84042865517d2) (w 0x17626a8bff15b2 0x15e4037c06f0be1 0x50c01e805d080a 0x1141938a7d0632)) (q (w 0x2c940028c4700be 0x2c5c3ca8037143e 0x132401380330006 0xc404581b70056) (w 0x4fa01bc79f01aa 0x1161a2824308ee 0x23ac23b8c1d00dd 0xac0138033027e))) (q (q (w 0x22c01b8045037e 0xf431784c90062 0x31a409f89b90386 0xa400184c9008a) (w 0x1e7c06a80310116 0xef46624029806e 0x132456c83111986 0x2d8c1de844e808b)) (q (w 0x2b6402287490ea2 0x141c5dd40458992 0x1dc605803d00bb 0xa4555862f008a) (w 0xc401580270066 0x20ba014c037022a 0x102c01c405f869a 0x3ac56c403995b2))))))) (q (q (q (q (q (q (w 0x5bc5dd8039008a 0x1e7c01b81150052 0xc401580270066 0x84c14181428053) (w 0x6dc018802900d6 0x186a014c02b0066 0xc6408885300be 0x6c201bcceb1465)) (q (w 0xa2413783ab0112 0xac019803700d6 0x1d7a01cc08b0052 0xeac04486650b6a) (w 0x24ca022c28904de 0xa6c589406f8536 0x12cc17e8adb110e 0x1efc0428179077a))) (q (q (w 0x2ffc264873d0f62 0x2b6a04cccc315b2 0x3741de842900de 0x1d3c4138663010a) (w 0x2b6466180990b6a 0x22c022803d17fe 0xac0148039006e 0xe62648033004e)) (q (w 0x1d4a022c1f7006d 0x11401c408b852e 0xe6014802b0066 0x2d32022c3090119) (w 0x330c66284b3077e 0x11456d873515b2 0xda022c4c9006e 0x23b42ce804500de)))) (q (q (q (w 0x9c01580290072 0x104c61f40278066 0x10dc5d2402986fe 0x192c34a856b0652) (w 0x102c303885b1246 0xce20583108057 0x9c5c682831611 0x150c02c8b6e806f)) (q (w 0xa4c2ab824f0af2 0x150c1f583ce8073 0x2e52022c24d00b2 0x3f202cc4c913fa) (w 0x15bc1d4847315de 0x29cc2e18931076a 0x1642ac86870a86 0x137c1858039008a))) (q (q (w 0x16445c684f10992 0x1ac19182b50572 0xe6013858d006e 0x170c02cc4611055) (w 0x135423a88470966 0x17c491869509ae 0x5a4188860710b6 0x1a541648c9680df)) (q (w 0x1034301885b11c6 0x3745308167081e 0x113440686ff0966 0x200c40287ad1022) (w 0x2362bf87450fde 0x214c41584b30a65 0x1be042806f0816 0x1b3c04cc9fd0009))))) (q (q (q (q (w 0x1be264808d00de 0x2860b78aab0c5d 0xa4c362406f80de 0x27dc28e84830616) (w 0xf401c84e100de 0xc8c08a803700d6 0x9c2c682b5171a 0x2d342598030806f)) (q (w 0x22ec5ad8a1b065e 0xc604286090cf2 0x2f8c02f8b77108d 0x17041c180d70852) (w 0x212a01cc0850992 0x132401c882b1706 0x97c0e285110d6a 0x132404280310c52))) (q (q (w 0x325c2c0879c8063 0x22ec35f86df09aa 0x31c25986b51252 0x2014408880d057a) (w 0x15fc01887ef1006 0x117c5a640318992 0x2ef45b187531706 0x132401887450e92)) (q (w 0xf41c78b530142 0x8640cc84e100d6 0x86c1098241125e 0x13c426d80370412) (w 0xad415c8591171a 0x672018c0270b1a 0x2544134802f0312 0xad415c830b00d6)))) (q (q (q (w 0xcfc1a28a7d0632 0xbe0138b8d0062 0x1aba018c06b0615 0xdcc1c984730916) (w 0x2dbc1e78b85085a 0x249445f8067033a 0x11419f83450486 0x132410d84df063e)) (q (w 0x9c5c6802f162e 0x122c0b48004806f 0x14242ce8473012e 0x10b413480770b2e) (w 0x2e14193824312a2 0x84c5d8831f033a 0xdc27081150062 0x2c5c26488bf164a))) (q (q (w 0xe60138b8d005e 0xd1418f82130061 0x2e34017814b0072 0xc6013803709c2) (w 0xe62df84650b2d 0x2c5c37189fd027d 0xcfc26488eb0b56 0x14445c589b6808b)) (q (w 0xfc4063406788e6 0x135434a88f91252 0xfe45928005080a 0xe241c7837f0ac2) (w 0x168c2de80670702 0x2d4c01c80450b16 0x824120823f125e 0x1ac475831f07a2)))))) (q (q (q (q (q (w 0xc42d5833f007a 0x132458b84f109b6 0x13840018b8d005e 0xc7a018c027006e) (w 0x302a022c33f067a 0x247c317806b0112 0xc458b816f008a 0x9c5c6802f09e2)) (q (w 0x101402085f08063 0x216c34a84d5169a 0x116592808502d2 0x1a7c35389c71019) (w 0x1164022880b1022 0x4c4035803d000a 0x28bc2b08b250302 0x2c5c08a803105ea))) (q (q (w 0x13845c6802f0992 0x1cea017c027006e 0x1ac434a80c7169a 0xc74301885b1202) (w 0x167423983a101ae 0x82418785c3085a 0x280c2828509032e 0xe421a826d11b6)) (q (w 0x136c002818700ee 0x2e34140802f09e2 0x1324592802709c2 0xd246174031860e) (w 0xc60138b8d0062 0xc401bc4df02c5 0xbd40138b8d0502 0xa4c5a940318992)))) (q (q (q (w 0x2d7c5c18547018e 0x37463c40398416 0x1163a287ad0dfe 0x10dc096839b07b1) (w 0x329c64b83b309aa 0x147c3a5875716c6 0x182c34788bb008a 0xbd401c86b70d6a)) (q (w 0x2ac44fe83028073 0x27f40cd40458e7e 0x1d444058067810a 0xd4c2bf80450072) (w 0x1d2403387c88073 0x136c27080391006 0x27f44de403986a6 0xbd42598a090666))) (q (q (w 0x222430187350256 0x21466282f50452 0x2b64264809905ea 0x1ac01e803909be) (w 0x9c5c684c90062 0x311a018c2f5005e 0xc4022c9fd060e 0x2e32018c027171a)) (q (w 0x1af2022c027008a 0xa7c3018bcd064e 0x3140c383030316 0x19e2648b2500ee) (w 0x11cc23a81110039 0x19c22384350a12 0x13c4140803709c2 0x16442c682a1171a))))) (q (q (q (q (w 0xbc15d80bd004e 0x2c94022803105ea 0x2d3456c401d8992 0x150c2ab8adb00cf) (w 0x18fc34a83170412 0x3b4301885b0772 0x13245e68b25018a 0xe426f82290a0e)) (q (w 0x132400e806b007a 0xc41508027171a 0x7602282f5005e 0xdc320868f194d) (w 0x2f5c03586d10502 0x1d5c39f80050e26 0x1324592801d0e92 0xbd40178027171a))) (q (q (w 0x2e344fe80310542 0x11ac3ed401d804e 0x1f6a018c7451022 0x21f201cc7c5195e) (w 0xef42e48115030a 0x1f9a022c9ff16aa 0xe402287d1195e 0x135434a8697118a)) (q (w 0x238c66f40458966 0x1be26a869716a6 0x2dc0ae80a70339 0x1f2204bc18500e2) (w 0x231419b804500de 0x132022c4d50d2a 0x212c398899705be 0x1eec3fd88370efe)))) (q (q (q (w 0x2a12026c40b0fa6 0x1be3ed80390c9a 0x174c124804d0f8a 0xa0c02284050af2) (w 0x52c1154045964a 0x13845018097008a 0x280c04b40458506 0x122c239404d8302)) (q (w 0x1424055842d01e6 0x1340228b4b03c2 0x138426480030506 0x173419b409780d6) (w 0x244c301890111c6 0x2c9401680c50606 0xbbc04b826c8133 0x1384001804d008a))) (q (q (w 0xbc00e806b0506 0x1162648027171a 0x42c0848a1d07d9 0x170c2c5847301e6) (w 0xbc01380030916 0x1414284806b003a 0x11411e82cf04d2 0x9c5c684e10506)) (q (w 0x116035801d005e 0xda026c1f10ea5 0x132403580450506 0x1aaa022c027171a) (w 0xe5c28d88e3180a 0xd8c02f84eb03e6 0x2b744ad81070d2e 0x76c046409796ce))))))))) (q (q (q (q (q (q (q (q (w 0x165c23a859d012e 0x13e405a80b908e6 0x28626481f1085a 0x167423a80970119) (w 0x30405d859708e6 0x7c4050815f022a 0x26405b808f0af6 0x151c27c80450006)) (q (w 0x1424282824d0496 0x9b4055842d1696 0x280c017801d05de 0x2e34141803709c2) (w 0x1bba046c4c9004e 0x2d8c39f87411392 0xcbc0b540978eae 0x1b2404d860b077a))) (q (q (w 0x102c0e8856b00be 0xc4047857b03e2 0x25c04c808d016e 0x2d2c13685050156) (w 0x151c12582ef049a 0x11400e802f0006 0x132401b84e11406 0x2360138b8d0506)) (q (w 0x8f40cc808f016d 0x14142938a8f0756 0x4c2bb857900e2 0x4e14184e11406) (w 0x25e3ab87a5012d 0x2044635805f0065 0x1f7c087816a8067 0xe202fc7c9065e)))) (q (q (q (w 0x1a5434b89291126 0x1f1407187da8073 0x17c2598039169a 0x25c02fc0330136) (w 0xc0468013009a 0x11400e802f09b6 0x9c5c68283006e 0xcb41cc40138992)) (q (w 0x76c3e287db0dfe 0x22642e8404d8f5a 0x28d4561864b1052 0x1c0a046c32d01ba) (w 0x1ee204cc70b07c2 0x26404687b107c2 0x2d32046c40b065a 0x1f243e884b30072))) (q (q (w 0x1bec06e8ac28073 0xe404687a90fbe 0x1ada046c04d0816 0x1c445c180dd0f36) (w 0x20bc3df87d7109e 0x12cc4cb40999022 0x1c34415884b01ba 0x13404687d30f76)) (q (w 0x82418780970132 0x1dc137826d0a0a 0x11400e84db0026 0xa0c01b84e1005e) (w 0x4e01384c9171a 0x331411480e315ad 0xde39a804d010a 0x7c2046cc710131))))) (q (q (q (q (w 0x134042805f0296 0x136c01b84df011a 0x52c5dd40378c5e 0x1d0437783f50ea6) (w 0xf401b874516c6 0x9c5c684c90026 0x74022862f005e 0x2ef41058b828027)) (q (w 0xde3a287490e7e 0x38c07082730885 0x1bec38186f90e22 0x2140a340458dfe) (w 0x10142058c5080bf 0x4ac070805f0622 0x11640a3405f84e6 0x14c434383b900be))) (q (q (w 0x2b45a681f080bf 0x11643f6803d0966 0x11f42a9802a812f 0x1a545b38b4d08fe) (w 0x288412e402b90b6 0x11fc23e85010cbe 0xf420284d70802 0x7c405685570af2)) (q (w 0x1e1c41f88490056 0x14c4116843701c6 0x19dc313812b012a 0x192c19486950c0e) (w 0x25c221888910b6 0x110c444885b0d2a 0x18bc270804500be 0x1bc408402b8992)))) (q (q (q (w 0x1f4a015c62f0056 0x13545a684050a5a 0x5a46198a7680bf 0x182c63c808501b6) (w 0x13ec13e856c80df 0x5945098401035e 0xa0c221409581b6 0x5a2050c16b012f)) (q (w 0x102c0508095012e 0x1bc01e80ad0fa6 0x182c47c8923141a 0x1a8434a869b0caa) (w 0x1f043e784b300be 0x1d843e187cb0fae 0x114116802b0f8a 0xae264862f09c2))) (q (q (w 0x17e04281470885 0x200c2708a1902d2 0x2faa037c32d0992 0x283c3108631054e) (w 0x5ac06d85cf0bb2 0x14c411682730886 0x2fac0c788f4812b 0x17643108631054e)) (q (w 0x21cc04a816b01b6 0x14c41168a850c96 0xf1c5f24095865a 0x25e47a850107e2) (w 0x2d9c050c47f0b51 0x1fcc3b9882b0ba6 0x135a052c8031046 0x9cc2bc84050142)))))) (q (q (q (q (q (w 0x2b42ab803d012e 0x194c47c88bb014a 0x19c404a83290c96 0x17c0b580db140e) (w 0x1bc0918127021e 0x1f243ef8827065a 0x1fcc4118803105e 0xb6c2bf802b0ee6)) (q (w 0x18bc27080450a62 0x334c3ab402b8992 0xe7a022c73f0e82 0x2d8c02284050a5a) (w 0x132431784e10056 0xf843cc87528057 0x1cfc3a08bbd065a 0x1d143a4875716c6))) (q (q (w 0x23dc01e40458c5e 0x38c13980770092 0x24e466f406f81c2 0x1be196879900de) (w 0x77c1418c2d18cd 0x1f6c3f3803d0256 0x1be03784590fbe 0x9a41048c23029d)) (q (w 0x2560ef82830756 0x25e1d6848313f5 0x25401e83c30a1e 0x1fcc41188030fbe) (w 0x15fc03788470966 0x1be27c82db0992 0x1f1401c80970fa5 0x137c26d84c900de)))) (q (q (q (w 0x1dc019885280df 0x77c141826f16a6 0x1bc210803d17f6 0x13e416d84c90afe) (w 0x21fc01c403389be 0x7c413c80310816 0xca018c0490136 0xac26480450c5e)) (q (w 0xbc00e801305f6 0x9a2009c027171a 0x229c63682ed16f6 0x4c144802703a6) (w 0xae14481d4803b 0x31442d869500cd 0x2c941a881811732 0x8842b087a0805f))) (q (q (w 0x2b0c06e87a88067 0x1cd46628bff01c6 0x18bc56c84390452 0x1cc24240398992) (w 0x11c0c280b705a2 0xbc019834b0072 0x6dc27880030992 0xac0d8801d09be)) (q (w 0x4c14484e9004e 0xac03b8b328057 0x137c56d80130512 0xa242748027003a) (w 0x14f4224402b8026 0xf9a017c5790af6 0x17f401480338906 0xa2401384f10056))))) (q (q (q (q (w 0x13a400e85510026 0x1f2200ec0130512 0xa6c0094029950a 0xac209857a8057) (w 0xcc294802709e2 0x9e456d402b8026 0xf14388403995ae 0x1a840a940458f7e)) (q (w 0x12fc3d884b314ee 0x2eec56b8039008a 0x1742648ad90c5e 0x1ac01e802709be) (w 0x9a00ec02b003a 0x7400981b70ae2 0x1b3c0188420803b 0x116429084f90afe))) (q (q (w 0x7f44b680e7007a 0x6dc27884db0992 0x7427081d905b6 0x4c17b862f004e) (w 0xac2388b9e8057 0x74270801303b2 0x64c3d3402b804e 0x1eb439e87b10f72)) (q (w 0xac018808c8073 0x9c26d862f003a 0xd5401b40318992 0x18bc26d80310ea6) (w 0x132400e802709c2 0x3741de84288063 0x2bd401bc7e90df6 0x1d043ef87db0fce)))) (q (q (q (w 0x13242bf80390062 0x9c00e84e109f2 0xf2018c62f0056 0x740098031169e) (w 0xc45a7806a8063 0x1d02018c01d0026 0x30c434f402d805a 0x5a40f7885b186a)) (q (w 0x2c943b7802d022a 0xc2431784c9000a 0x13c40eb82c300ee 0x11a44bb858d0062) (w 0x4c00e84e1041a 0x100416e402d804e 0xe6325865511f2 0x1f9c3f483e11161))) (q (q (w 0xe41ac87df0fb6 0x1cc19383f9080a 0x136c001802d0afa 0xe241bf8381061a) (w 0x1dc184862f0066 0x6dc2af84c900c6 0x11a44bb858d0b3a 0xc427882c3041a)) (q (w 0x4c0eb85251756 0xb6013801d09c2 0x1ea43ef80370fcd 0x29dc33d40338e82) (w 0x9e421e87b117ba 0x18bc019840b0d9e 0xa8436c40378992 0x2fa4129832705c6))))))) (q (q (q (q (q (q (w 0x1ac42ef864b1706 0xf14301860510b6 0x1c343dd8a1b01ba 0xdc3a9882b1096) (w 0x6dc26d84c90066 0xc4013801d0026 0xb4035803d0c5e 0x9e41e240338056)) (q (w 0x1eb43ed880d0dfe 0x1ac01580330e8a 0x31a019c02d007a 0x318a01bc3230412) (w 0x45401b83270162 0x216c49488e302ce 0x220c06e864b0c9a 0x1d1440187ad0dfe))) (q (q (w 0xdc04286ce806f 0xde57a862f0992 0xe63a980851019 0x1ac01e8033006e) (w 0x9c26d8031005a 0x1482015c02b003a 0x9c270802b0536 0x4a00ec013003a)) (q (w 0x1d5a009c01d060a 0x1d245de875307c2 0x10c089401d8e8a 0xc1a1857d02c2) (w 0x4c067806b0382 0xbfc0094027830a 0xb618080128057 0xc6009842d0561)))) (q (q (q (w 0xc7406286a3065d 0x2c8c325885b118a 0x165c20c82d506b2 0xb4002802b0302) (w 0x2c9400985a50062 0xce00982cd0992 0x244c38e83390fad 0xdc1578b22806f)) (q (w 0xc42648033064e 0x26aa018c0130b4a 0x1c7c3f685eb0832 0x16943d487df0df6) (w 0x132401680050062 0x56a002c02b0026 0xb34009402d8282 0x1d3c3cc801c8063))) (q (q (w 0x1cf439f832d0b6a 0x1d4200ecb630eae 0x136c20c86b30aa2 0xc7c1048aad074e) (w 0x1d045b1801d0686 0x200a00ec7450e92 0x9cc53b40338162 0xf411089db0fce)) (q (w 0x1acc03b80850d22 0x136c10480d30936 0x298467185d28087 0x1bfa022c32f198a) (w 0x10c34887ad0c1a 0x106455680450936 0xf8c5124043874e 0x137c48286d90816))))) (q (q (q (q (w 0x1efc3f687350b6a 0x2eb441540458a2a 0xe6467186070b8a 0xcbc3818cc502ce) (w 0x11425987b10fbe 0xc7c0de80430066 0xc045568321022a 0x11942d285c30a2a)) (q (w 0xc8455683a70ac2 0x14018801d0686 0x10e26480130056 0xac3ef8029105d) (w 0xba022c0430992 0xef4630402f851e 0x11e65f84990452 0x1261148ce30fa5))) (q (q (w 0x2d7418080dd0e19 0x17627c85c319c6 0x174270802f15b5 0x124431851f007a) (w 0x1a5426a8b4d080a 0x11c34888c50c16 0x20445fb804c805f 0x165c20c8465005e)) (q (w 0xc400e81bd0b2a 0x1324009802b000a 0xbe00985a50086 0x1e64329807d1055) (w 0x20bc3e48cc5008a 0x132401788030fbe 0x162017c0430056 0x119442385c319c6)))) (q (q (q (w 0x16542cb892309be 0x331402285a50ca2 0xbc0198031105e 0x262022c4c90026) (w 0xc04282803d10ee 0x1d42e18077010a 0x136c26f841908ca 0x1cd42d285950b2e)) (q (w 0xbc01980450966 0xac264801d0086 0x760188013000a 0x4c01882d90b2d) (w 0x9c16a802c805f 0x33c017846f085a 0x1400e816f0c5e 0x4c00184c90056))) (q (q (w 0x1512001c01305e2 0x3a2002c53f05de 0x12009c05305ea 0x301a00ec4df13d6) (w 0x9e26984d70812 0xb82015cbcd18f5 0x2a02016c077010a 0xfbc4c8402f8afe)) (q (w 0x2ec470403196a6 0x107c60d4043856e 0x126400f804f083a 0x231459583fd16aa) (w 0x127a00fc3bd11f2 0x8145c740458256 0x1d4a023c4f305da 0x9cc1c2404982f6)))))) (q (q (q (q (q (w 0x532026c35d06b2 0x260421880c3017e 0x22f45b3404f856a 0x2e3456640539106) (w 0xc01040599722 0x1002031c5b100bb 0x19e03b82630972 0x6440ca8b830ef5)) (q (w 0x1ce0f08a5680df 0xc43ad82610145 0xb3447040758aaa 0x2362cc84fe80fb) (w 0x313a04ac51d1849 0x77c1348b1f0506 0x240c478409785ea 0x1d9c05f81df029e))) (q (q (w 0xbd447080970446 0x2cb458d88f0812f 0xbd44708097006a 0xa0c586409783be) (w 0x1f8c16686d28133 0x11ca04dc2f5012e 0x26a050c5030b82 0x1b4a04dc1fd0506)) (q (w 0x9a4166821705f2 0x77c3f180970136 0x2c5204bc2f50f1e 0x1f6c58c84030992) (w 0xe0404b87e703be 0x26e17a878f03f2 0x23e435f80af0fd9 0x2b2445687db0136)))) (q (q (q (w 0x1f9c27c82db00ee 0x25c26e88a90a2a 0x1a6204dc2f50f1e 0x1e3c04b84dd03be) (w 0x34528800705ea 0x25c0ef809b1146 0x2d0a04dc2f50f1e 0x2e3c0238ab51906)) (q (w 0x26c10983190636 0x137445481df0fc6 0x11e17a878f012e 0x24bc1d5814f1631) (w 0xd40ef87e305e2 0x11c4d881f911c2 0xbd43c7809709ba 0x77c07c8b18806b))) (q (q (w 0x25c26e85730306 0xbd43c780351222 0x23841668098808f 0xd41348201008e) (w 0x25c3c781df09ba 0xa24627403585ea 0x11e17a878f0506 0x5ac0b7815702f9)) (q (w 0x152429b86b70c16 0x8fc5a987e90fda 0xbc42b882ef047a 0x1d0403b82090fce) (w 0x3c406b80970086 0x2c6426d88e1016a 0xd43b382b7029e 0x77c13782690756))))) (q (q (q (q (w 0xbd43c780471406 0x12c4472403585f2 0xbfc37d4043895e 0x30f41af404797aa) (w 0x1bbc023816f060a 0x2f02023cbd50df6 0x11c1a48347060a 0x11e6238bd50df6)) (q (w 0xc144fe82ff1781 0x26627b80d0812f 0x185a04dc59b0041 0x28e29f85410772) (w 0x29622c80350fc9 0x29e3ee88d70b66 0x2f5437d40ab8006 0x25c0bc89c48163))) (q (q (w 0x18bc04bcc4713fa 0xa1c2db89e2816b 0xc05a8307014e 0xa42001c0b505f6) (w 0x137205bc2890506 0x2ee5118b530aae 0x8205ec285170d 0x165c01040bf8b4a)) (q (w 0x30e26f80208183 0x1372062c88f0041 0x15fc21940c78afe 0x3462138020819f) (w 0x8206ac42f0041 0x168c01040dd856a 0x38e15b802081c3 0x25aa073c57f09c5)))) (q (q (q (w 0x25b401040eb8afe 0x3c62bf8a7e81db 0x82079c6890041 0x10ac01040f992f2) (w 0x42634e802081fb 0x82085cba30041 0xe9c010410f97f2 0x44e4e580208223)) (q (w 0x25ca08ecc290041 0x15fc07a411f8afe 0x4862bf81ce81eb 0x31da091c9ed0041) (w 0x187c010412d8afe 0x4fe2be80208263 0x130a032c0650041 0x25bc01041418afe))) (q (q (w 0x5162bf8a8a8287 0x820a3c57f1725 0x1974010414b963a 0x54e20a8020829b) (w 0x820abc8e90041 0x270c01040f781ee 0x7600e802082c3 0x82027c04f0041)) (q (w 0xc01040ab8156 0x862bf80ba8007 0x1b4c5c684f30a19 0x58e1de84408177) (w 0x23e400f83971651 0x13542a48695098e 0x1ec43dd87b90f7e 0x16c43d5875d0f5a)))))))) (q (q (q (q (w 0x2acc3a7416f8b5a 0x13243d8417d8e5a 0x160c4628a270307 0x12f45738a4d0d2a) (w 0x1c6c23a87bf0672 0x61e39e848b188e 0xc1417f85ab1465 0x2aca0c3c1870f52)) (q (w 0x60c01e873d140a 0x1efc57386a10c16 0x11d424586f702fe 0x1cf20c1c1870e36) (w 0x29342f28585193a 0xccc57384bd0d42 0x1c6c23a817f0f7e 0x1bda0bfc1830f4e))) (q (q (w 0x3a20bfc17f0916 0x5fe0bf81838b5e 0xee45f38b970079 0x160c4e38a9f0f76) (w 0xd0452585cd0f52 0x19544f384b3064e 0x325c34b88e30d42 0x1bdc18387a8830f)) (q (w 0x266a0c5c17902f6 0x1cf20c6cc0f08f6 0x7d43dd418b8316 0x29cc074418f818e) (w 0x63a0c8c7b50b5e 0x279c0c887bb1856 0x714502825c831f 0x9cc65085150a22)))) (q (q (q (w 0x1a84315840b0f16 0x2e820c9c18b16ce 0x9e43d48305154e 0x281428881c504ba) (w 0x1a84315878b0326 0x10020c9c18b16ce 0x17040c98381140a 0x102c4f3878b02fe)) (q (w 0x63c5b3869511f2 0x63e3d684750316 0x2cd453d80730ac1 0x14540578b5c80e7) (w 0x1cc3dc80c70a16 0x61c34d85b91246 0x62c64b85ad13ce 0x11a43df87b10f5a))) (q (q (w 0x63c0bf84750992 0x2be147803080e7 0x1d7a039c0730305 0x83a09bc133026e) (w 0x161c1898317045e 0x18844ef8cbf16aa 0x3642f288c50bb2 0x2d9c4d686a10d2a)) (q (w 0x1ec05787bb0816 0x1eac3ae87ad0102 0x1bdc4f3812b0316 0x1cc3d381830916) (w 0x11d40c882510e7a 0xaf831e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,933921),(2,1058470170803470504),(5,1026919682631073927),(7,1058465771280498856),(8,1026919682631073939),(9,14362820694),(14,1058472919582539890),(15,562165579976300144974562315531499812175906),(16,72846303991423744821534835),(19,1010265462141132818458998226976),(20,96722109187324727548977184),(21,981886983817388059),(22,792726998207422479),(23,132505648308339),(24,132506654974128),(25,14630494286),(26,127005874454574),(27,102265050898493),(28,131948911910927),(30,1425454),(31,7084112724291507142688),(32,132506654998701),(33,14315123812294747291714),(34,12765556771658043711519),(35,10200817688),(36,131948912058401),(37,8633913992245639692430),(38,96722773211589328304087072),(39,8338910223695779127410),(40,1657386792527667271),(41,4169360520860639027232),(44,8892371100398333034664),(45,11806758476523107786784),(46,1761394),(47,1058441025489723407),(48,102816619585675),(49,1761335),(50,846779546564911218),(51,827014072463364667529470017615),(52,8707921672960638042284),(53,1425561),(54,15369683127),(55,1630431714076123171),(57,977383935691350070),(58,8892389116447787704487),(62,1040432131384664214),(65,1058470169931014317),(69,131953945608225),(70,16617155269953007911884985071055224838),(72,1062978719843836079),(74,1085496168560328875),(75,12953255969),(76,134702188298408),(77,124258908258418),(78,1085496718316142765),(79,86448526675461624815624211),(80,8597223194671573516438),(81,584378731272890501937238499342),(82,105565398024256),(83,14362869824),(85,12885835840),(86,1085496717443719341),(87,8006706646350152777743),(88,105563317084184),(89,127242468005662085500534803),(90,1245217),(91,1026919682966675598),(93,8523206508404574322854),(94,1085496714558021798),(95,16443154546),(96,134154512908402),(97,129208120270962),(98,842271545871089778),(99,15705333875),(103,981901281160478835),(104,120410819158130),(105,27808651527870649867649038),(106,120410684416114),(110,102816619585650),(112,16443416690),(113,100617327632498),(114,12987327533057390854176),(115,15436898419),(116,14362787926),(117,127557846073459),(118,842273746773524594),(119,34155069282436737415774239),(120,8892371100401084858483),(121,9003029041347177382002),(122,15436791923),(123,896319142465953906),(124,1099007516862759026),(126,1099002568590942322),(129,29233222134314316329596799642261265991261227237386),(131,4169360520860974448654),(132,1099002566443196530),(133,846779546565165170),(134,4612095893826194112543),(135,1098993770350174322),(136,115461271756914),(137,124257096343666),(140,68916852234211894783967389),(142,1058472917770510450),(143,8412535051711327567987),(144,117658214096924),(145,1058472919582482546),(150,15435980878),(151,14955417426364607916704153666395979791),(152,1017933924591100018),(154,8855279414832968810608),(155,8080493645739030790198),(159,6936818041062914310258),(160,1085494518286540915),(161,842273747041992818),(162,6936818044912748806259),(163,134704335847539),(164,1558314196654506058),(165,1058473471284396146),(166,846779546565034098),(167,64986515114354248252702858),(168,91280762078642418556985386),(169,72846414748444983100309618),(170,1040455773166362759),(171,15369388146),(176,124259109847154),(177,7343088965789655503642497999257626),(182,1085496715363328157),(183,594281949061030122255939141664),(184,10551929455767118389273),(185,1080966727188471920),(187,1085496714558021771),(190,86446682307337515455217678),(192,12886179873),(193,14362787955),(196,102816082665611),(197,12214255649),(198,26297088411480189311377433),(200,977393281540186166),(203,91819019944070),(204,94018043199622),(206,124804368777350),(215,14905419600110310195234),(217,95117554827398),(218,69823804974938738677637293),(220,8560262133286075433112),(225,842269349196906635),(229,950361788171845811),(237,119859250315291),(246,1085494516340089005),(252,1040455772025577647),(257,842259452384034894),(264,10994736881380184383498),(282,14020088496554242351149),(283,13578424996245335941165),(291,68915671611056628024205327),(298,1059696320886729280101571313679),(309,1080962878159519856),(323,14362001441),(332,72846451628415734097707150),(340,1040455772226838663),(350,1080992561818869838),(354,95662813470735),(372,1085494518218948759),(375,130304208887976),(377,34155401386880458299793430),(391,1085495065290580110),(404,1441187618846318624),(408,8117414164280441520276),(423,1080981568514367569),(436,3793251322183626716508730083762190),(440,11585037196439035723823),(451,12027736550504451858438),(454,1085470876840091821),(456,1040455773099180175),(462,105561438035999),(463,16106790942),(465,1058470719284175019),(469,96768768655499),(470,16174973101),(481,2535581007247792619714919440703520),(485,1441187618846138397),(489,4169432579004432769056),(493,86447051503473951885164656),(494,517249969260297448407461202620828797698114),(495,226503757791264),(496,69820078277728850099691580),(505,129754183901214),(509,8855419025868774957083),(521,132506453704913),(523,129204361732238),(529,68916704768357243251392650),(530,8523413694331284504711),(539,1585317101915709472),(541,96218407903247),(553,8707705472689995358365),(555,37783101309046414865858589),(556,12281446447),(557,42885316059195),(561,15436791838),(576,4169378535259148509216),(579,968374536809668746),(580,1040432131049119914),(583,125358889861273),(584,1040455772226904243),(587,194068164771872),(597,986403777450582091),(610,2398346963154150572054),(611,4169450606598893985824),(615,1585315452715278361),(624,15705358563),(639,15052993573043099418649),(651,1062978718233125037),(653,1621353597059530792),(668,71636972226331059042861204),(678,128657223237738),(681,307042076882487431396084695084),(696,15235211436),(719,130869430062562644857184281),(725,106115422871725),(743,14351864145614343323654),(745,131956025802833),(749,15089733908562725388294),(750,15089887040847405711394),(752,3023169),(754,3547451),(755,8855419042361449373723),(759,3350805),(762,3449113),(763,3547417),(764,57491443542417847953778846112267059206),(767,126458467762269),(768,3023135),(772,3514655),(773,3547423),(776,14499591248083033849922),(782,3186987),(785,3350827),(786,14362787964),(787,3481903),(789,3547439),(790,3350833),(791,12886147105),(793,1085484072388919469),(794,1414228693312036890),(795,409871548636438542),(798,1058456975657246874),(803,3350845),(804,80273610948675),(810,3547457),(811,3187015),(812,132506923630765),(815,14942313105852063088706),(821,111225787599529898595065903),(827,3481935),(828,3514703),(831,117660630016064),(833,1080944184179867760),(834,810742502202245148),(839,3514715),(841,594245071879327059109264850984),(844,1040455769877831814),(847,85767141990461),(850,175933739245600),(856,3416427),(861,68915671624575129729958038),(865,23879015370789649801011222),(873,1026919683100868776),(874,1441187618846146589),(878,8633918497494601515146),(880,1062978719844090060),(908,16174940329),(948,6715403053039013118006),(951,7084391996402779259034),(952,963869287847886934),(960,1508723469435748366),(964,98967590600828),(970,130304678666394),(972,72846303590543996907642912),(1034,68172875292687),(1067,1504264403250921542),(1069,3383583),(1074,157784281055264),(1077,3383599),(1078,1585315452715278367),(1080,10552096082356328456218),(1081,3383611),(1088,103366643761179),(1089,1441214007527989280),(1092,10551947470165694996494),(1106,1085487369044762714),(1107,100617059377294),(1108,1044962122311065775),(1109,1085494518957400239),(1111,19647258394216945615552526),(1113,8560329705972183711912),(1114,209463139762208),(1116,12765628834200219279389),(1117,3514721),(1122,3383643),(1123,2892123),(1125,1085495066498539680),(1131,117660630564928),(1132,14362787870),(1136,1040432131183337622),(1137,3416445),(1138,14315123807345938333762),(1148,3383631),(1152,3416411),(1154,128101427052646),(1156,10552240221736747139086),(1159,1044962120432017583),(1160,1040432130981970062),(1164,2398292919958622093326),(1168,1035930179346415643),(1169,3481969),(1172,3383659),(1174,8412557569709195894923),(1175,1026919682966642856),(1177,132506856063145),(1183,12550840474),(1192,103915594293390),(1194,14020088508102268911676),(1195,13577366650333239574576),(1196,7084252354570109820987),(1199,106695673137442950270910544),(1210,1044962120432017543),(1215,10551929440923711389721),(1218,8296213655892576140887563882840074),(1221,13356005721448725102666),(1224,132506654998704),(1226,12214755358),(1230,3246987262537337356302),(1231,10551803340134145040406),(1236,100954161428869262558674958),(1238,3246987262537337356310),(1239,1657386792527921231),(1248,123617277192009961460531234),(1251,72846303590543996907651104),(1252,4612172457769041354777),(1254,193528072994848),(1255,129208119345182),(1259,68725382848541),(1263,100061799997494),(1266,562998336295403549),(1267,15436529779),(1268,1058470169796780186),(1269,15503999145),(1273,1026919682631098536),(1275,134156593717464),(1276,14020088505352482938909),(1278,12953428125),(1281,127005405601927),(1283,123615100291544634567647238),(1286,1441220604597805088),(1288,1878069771875614780),(1289,122407096840658888262115334),(1290,238048629981216),(1291,1062946277405098086),(1296,122105197422654854925770786),(1297,1085494518957654216),(1298,4169432579004432777248),(1300,3394597262067920928797),(1304,102816485294234),(1305,819754099772031030),(1307,1878069771875745884),(1310,132506722107585),(1311,132506990485680),(1314,132506654998703),(1325,127008761258150),(1328,3394561215127013769238),(1331,8855491099955487432747),(1337,125358889951436),(1338,1085494518957678806),(1339,238048629882912),(1345,842273747780214938),(1346,1441220604597854240),(1348,11806479192865622065184),(1353,968376736504135827),(1357,132506654843053),(1358,1589821252104241226),(1361,3246987288378746339342),(1367,1040428282691272873),(1369,10551947455322220896270),(1382,132506655146150),(1385,131956832125040),(1390,4169360520861242884110),(1393,15436791990),(1395,1585335794216992797),(1409,8412526042313250930856),(1410,98967590600734),(1412,846779546095444141),(1413,56826413414915840278855710),(1414,864790096045736000),(1419,102816283992218),(1420,1040455773099180166),(1428,12322906976431257542726),(1429,12322906976431257542670),(1435,1058470170803527855),(1436,127008962789590),(1438,4612208486566060097565),(1443,8892199938323725557814),(1444,1085496717980590253),(1446,1585329197416046624),(1447,128655344132265),(1449,132506990731440),(1450,12765628834750780792858),(1454,1049438776252481590),(1457,14630494238),(1458,127008761045161),(1459,1585329197147611168),(1460,34155401386895302713409567),(1464,105563317084191),(1466,16175112368),(1475,1058442681200779430),(1478,124806650757288),(1479,8412557571359201657000),(1480,1026919682631073959),(1484,1058449279075877039),(1485,1012654900665982928595003260938),(1486,68915671624569631903293594),(1487,127006881947814),(1498,1080993118353236138),(1499,132502896558222),(1500,8080516174183870578843),(1503,127001244287006),(1504,810742502202212376),(1508,6040502350),(1509,98967590600782),(1513,96218407903275),(1514,10201079841),(1517,963872585039691799),(1518,100953939833753197487767566),(1519,1035926881885814886),(1522,12322780866295170981919),(1528,1876184),(1533,1067480117562171565),(1539,15053106169082238533698),(1540,1058470171944280203),(1541,102816082665614),(1542,100065759387672),(1543,86441406191725022686732313),(1544,981883686357368922),(1545,117660026503254),(1548,15053002578592818323462),(1549,2069018727022511956627962493747206),(1551,10469744726),(1553,6604497364079528460319),(1562,1080949679992610877),(1563,15369650290),(1573,12765709907790410670106),(1577,131951865233501),(1578,117657945735257),(1579,69823878815973622005727400),(1580,15436054615),(1581,15436791932),(1582,1035911484024758359),(1593,131956831314032),(1599,14362239006),(1602,1080981568514555993),(1604,126458199769116),(1605,963856092365529116),(1606,7895909108660830969945),(1607,842273747645841542),(1610,708171223601909577270332014624),(1611,1585335794418778144),(1613,11584825526706189361181),(1615,6936818045460759527558),(1617,126456722931745),(1621,100617394946172),(1622,15369502753),(1624,235299850911776),(1631,12765561280206010277919),(1641,4612100393577933660192),(1651,1950127362490720288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082451 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x222442d869501c9 0x1cf40c58475015e 0x60a039c0730f4e 0x1ce03987b10992) (w 0x27ac5578221018d 0x13c459c40af83fa 0x5fe22c803481cb 0x9bc11080c70721)) (q (w 0xb6402c418784d2 0x63e145828513ee 0xd3c02082f100b1 0x15c462b4193880a) (w 0x39607282f905e2 0xbe5118a75005d 0x6561ba852301d5 0x66e01b89590fd9))) (q (q (w 0x1d320d8c29d16e9 0x24401e80a3010a 0x1dc2051c4f509e2 0x42407e87b50b6e) (w 0x13dc0dd84f10382 0x16b45ef41c7837e 0x1b6264806c8393 0x71c03685b10f69)) (q (w 0x6ec0df81c880db 0xa3c5ba41c78382 0x1ed445481c68393 0x71e27984f10b62) (w 0x2f541398497192d 0x3ac17d8b5308ea 0x16c42d687b51066 0x2c3427a84f306fa)))) (q (q (q (w 0x7040df81bb0f12 0x3ca0e6c06d104a 0x13c403681cd00ba 0x2a22036c37d09ee) (w 0x72c61b40f3995a 0x1c1a0e5c1c102ae 0x194c17d88bb099e 0x11d41ab85b10322)) (q (w 0x13cc1be837b01d6 0x6ec3c48b0d065a 0x3ca075c1c1037e 0xa841b888730c96) (w 0x6ec586832d02ae 0x3ac01e81bf0382 0x10141398069106a 0x13cc278857516ea))) (q (q (w 0x1e2403687cd09ea 0x7240e081bf0376 0x13d4278806880db 0x3f43704069837e) (w 0x22a45ef85b3102e 0x70403481c70396 0x6fc27b81bb09e2 0x1a627a84f306f6)) (q (w 0x32b44aa8ce70dd1 0x205c07e88250966 0x13dc2788bdf0b66 0x1e24196806d1072) (w 0x6fc0e081bb161a 0x71c03488350f9a 0x3ac45481ca81d7 0x3ae27984f1038e))))) (q (q (q (q (w 0x3ac01e8cad0785 0x1f343c48069106a 0x6ec58687f509ce 0x1b441c81bf0382) (w 0x220c2f0866a80d3 0x7040dd8b0d0f12 0x32b40368839037e 0x201c20580a3106a)) (q (w 0x6ec586827900d2 0x1b441c81bf0382 0x4fc39540a3807a 0x1e241f083270672) (w 0x3f40aa8825100e 0x16dc2da88171066 0x71c41a81090f6a 0x13dc27880a30122))) (q (q (w 0x7040dd8b0d09ea 0x1a40368839037e 0xef454e84d080d3 0x20d420584b308ea) (w 0x3e4403882517e2 0x30dc40b841901fa 0x13dc27885b10b6e 0x1e2403482f50f6a)) (q (w 0x20e40e081bf0376 0x1352034c0690362 0xdc3e0406d953a 0x1a41bf40378336) (w 0x28e03484228123 0x2a008c0690021 0x1a4078400b80d2 0x3c60348a7281d7)))) (q (q (q (w 0x1b4a079c069091d 0x1a458140fd80d2 0x4fe0348b8e8213 0x1aea0abc0691739) (w 0x1a44f9419180d2 0x47e034811e8337 0xa620d8c0691259 0x1a412341bb80d2)) (q (w 0x7060348412837f 0x24ba08cc0690231 0x1a45c841c780d2 0x16603480588393) (w 0x63a05bc069016d 0x1a40c9418f80d2 0x64e141845280d3 0x1fc20e5c98b0ffd))) (q (q (w 0x7362d8805d0b6e 0x1161b283630089 0x5220e7c17b0e85 0x215a0a4c36506c6) (w 0x7464c586b50cf2 0x72a0e9c67710ad 0x215c33a86b106ce 0x5820e5c36106c6)) (q (w 0x296c04880d181a2 0xf241e6864903c6 0x4c417c8113000a 0x1fbc0e587f90186) (w 0x1eac3f885b30fee 0x44e26487fb039a 0x1b0a0e5c5570a2d 0x1e4403586fd01be)))))) (q (q (q (q (q (w 0x7563f7836306c2 0x22aa0ebc5b30fed 0x5ec0ea81d70186 0x7343d582f50fb2) (w 0x1743f887430226 0xa1404a848883c3 0x7842d987f701ca 0x44c02e87f103aa)) (q (w 0xbd43ec874302f6 0x1b2089c1cd0f56 0x1ffa036c36506c6 0x75608987f30966) (w 0x1f640ea81cf00d9 0x1fcc0e687ab05ea 0x162036c4050226 0x73e178804105f2))) (q (q (w 0x75c03681cd0f56 0x1fe2036c05d0fe2 0x16cc3fb80c303a2 0x1fec1b3836306c2) (w 0x13c3f887ff00da 0x44c0e687ab00ba 0x74c346404f8fde 0x1fcc1b18361008a)) (q (w 0x1fbc02787c30226 0x1163a1806d0ff6 0x1fda027c32b1935 0x1fc2036c0450b5a) (w 0x44e02285af0992 0x19d448081490ffd 0x1d0c1b1836117ca 0x44e3f781130fe6)))) (q (q (q (w 0x1afc29d8bd30ad9 0x102c33a88f90d62 0x2b343fd87ef10ae 0x77c1b3836306c2) (w 0x14c406388a90a2a 0x1e440e687ab008a 0x5aa022c06d0226 0x1954305835d0876)) (q (w 0x1dc5db87fa8293 0x19ec3f7840310ae 0x1eac0ef836306c2 0x1b40898791039a) (w 0x74e352826e83a3 0x1f643a1817b00ee 0x1b40ef81d10caa 0x1eac17a81130f22))) (q (q (w 0x9cc5c341d5839a 0xb3417c835d01fa 0x7540b580d711c2 0xbd43ec874302f6) (w 0x1e440e687ab03be 0x1143fc806d0226 0x1160e8860b0caa 0x16dc31289d70e35)) (q (w 0x1c6c22e899e80db 0x16dc46c806d0f4e 0x6041ac864b10b6 0x1b600980370156) (w 0x292055c5b10155 0x2ac02e87a90b5a 0x4a40b440a5814e 0x3645cd40a780f6))))) (q (q (q (q (w 0x28c405b40ab808a 0x306a07ec077005a 0x2a4011839700ae 0x2da41798107133a) (w 0x8e022840b010a 0x132a02bc2f90015 0x21940b440a980ba 0x7360b987d28227)) (q (w 0x27aa0a5c5250295 0xbc402b41d18186 0x150429c806c80af 0x6cc10b80830172) (w 0x26c1548099018a 0x129425480e10122 0x3e460483c90946 0x7602e80c3003a))) (q (q (w 0x19ec32a804d0149 0x1b662e8818809b 0x38c04880e10181 0x7740cb8a3f01ce) (w 0x2b41e484a503be 0x72c5a480bd050a 0x135a041c55702ee 0xd6c3f6409988f6)) (q (w 0x264451e8273006e 0x5fa05cc849120a 0x2e442287bb0796 0x192c20584050b66) (w 0x16dc42d869515ce 0x1d5c3eb84c90026 0x2e642d869515ce 0x16cc4908a450079)))) (q (q (q (w 0x4c39f897f181e 0xa745148740817b 0x27e42a383f304e6 0x2b9c199869711c6) (w 0x2f40b88757097a 0x132400980b907b6 0x22ba05cc40b080a 0x1c7c01e8085006e)) (q (w 0x2644139829d051e 0x1cc406f85b30e5a 0x132400980b90e26 0x1c4201bc40b080a) (w 0x9cc14e86fb13ca 0x2f62d987088173 0x1bb438680b91322 0x4c202840b006e))) (q (q (w 0x49c08140378992 0x37c4d6818d006a 0x1ca438e87150e36 0x195426480130e26) (w 0x135c35085f70c16 0x1b540bf4035808a 0x3860b888d90173 0x26b40bf81170205)) (q (w 0x1cfc3b08bdb0f4e 0x195401a80e10f96 0x16cc64a85b70bee 0x1a8430584c90026) (w 0x1bda01ac04509ae 0xd437c86ed0172 0x182c2d985b7192a 0xdc26b86a10caa))))))) (q (q (q (q (q (q (w 0x66a01ac4c90026 0xf407e8c0b114e 0x1a5201bc077010a 0x17fc2038437003e) (w 0x20c43bb84ff08fe 0x211205cc045104e 0x2a8c56e84050af2 0xef438485db0172)) (q (w 0x323c421806b002a 0x1e5458b89e90426 0x2f7c0ab81b1038e 0x2a0c41380e70eee) (w 0x84c1624015808a 0xbe45ef8157002a 0x4943e7872d1506 0x328c095811b0252))) (q (q (w 0x132417a874f104e 0x5608a80f513ce 0x512024c0490fd1 0x4205cc3450436) (w 0x89434182f905e2 0x45431e40118436 0xde425980a301a6 0x28420c80cf10a6)) (q (w 0xbb405d81bf0a46 0xbe417885130a22 0x1eec1c781e301f6 0x20ac3a985b118e6) (w 0x174264808b101a 0x2842003c009000e 0x34c61a86030b06 0x214c08a813502d2)))) (q (q (q (w 0x1860308c8e8117 0x214c259808b064a 0xe441587bb0022 0x174264800700c6) (w 0x134a003c03d0ea6 0xf6c42d869518a6 0x1cc40ba813b190a 0x1eec17d87530266)) (q (w 0x46264881d0b6e 0xf401cc2830911 0x2072031c20914ce 0x28e2db808b8992) (w 0x172a05dc4c915a5 0x1adc374853b0956 0xbe41358063142a 0x2fc4258853065a))) (q (q (w 0x30426d80c30b3a 0xbd407181310fd2 0x3543e980bb0022 0x28e05187ba80c7) (w 0x16bc045406380c6 0x1b72031c0630117 0x26c06180a302e6 0x2404580c501aa)) (q (w 0x18c05d8011001a 0x2417a80488013 0x2cac42540098146 0x12cc669400d901a) (w 0x12602285da8023 0x197a031c0451309 0x114472408b808a 0x2ee02286108147))))) (q (q (q (q (w 0x284a05fc0450b9d 0x11450340cf808a 0x3560228c0681a7 0xf72070c0450aa5) (w 0x11409740e3808a 0x3ee02284fe81f3 0x9a07ec0450205 0x11400f4027808a)) (q (w 0x10e0228042803f 0x2d1a022c0450119 0x5e40c6408d85ea 0x2e60de80b88207) (w 0x21b426a84b101f5 0x4be0e78848822f 0x101420588530b66 0x3f2098c0131022))) (q (q (w 0x49c32a860b0bee 0x4c443689ad0d42 0x20fc3888c5501be 0x5ec18680130f0e) (w 0x214a07ec2f50fda 0x1324312413196ce 0x7b435081308267 0x20440ef80e50292)) (q (w 0x37c62c82f50fda 0x10407241319042 0xbcc202885318b6 0x1f5c098803d0206) (w 0x1c4462a80fd01be 0x4cc17a82fb16e2 0x20443ab84c91042 0x17602e882081fb)))) (q (q (q (w 0x21c2081c2f50739 0x1fb41ac864b10b6 0x1dbc08a803d05ea 0xbd406e81bd068a) (w 0xb546554131864e 0x3bc50b41318262 0x121c41088110b66 0x19401e82f50fda)) (q (w 0x42c17781c70412 0x4c417882f90f12 0x71440a836880cb 0x42c104806501da) (w 0x1fb406e803d0262 0x37c02e406585ea 0x50c1938115098a 0x1e243888213063e))) (q (q (w 0x37417882fb05f2 0x1d5c03282f50fda 0x174081875680bb 0x90c440811280bb) (w 0xbc402b81c7037e 0x31fc1438801015e 0x78c0c382730b5e 0x1965da826880af)) (q (w 0x2fc33e807b0821 0x12bc25880430176 0x3b65c68004815f 0xe7a081c9190149) (w 0x2d8c26a84050082 0x1d3c45d82f1160a 0x1d041ae85ad0ca6 0x1d02085c27305ea)))))) (q (q (q (q (q (w 0x265413982f506ba 0x132405486a10caa 0xa6c08589948263 0x2a409884d5073e) (w 0xd740bf410b8992 0x19542d689950e9e 0x2d8c08541318d42 0xb340a7410b8992)) (q (w 0x4ce24481df0446 0x171a09ac2f11609 0x10142ce8143916a 0x2d4c4c889f70a8e) (w 0xeb424185ad0e9e 0x42c05482f9026a 0x4d63ab84c916c6 0xcb41788b0b0e7d))) (q (q (w 0x19541ac82f9064e 0x9e45a6803d0d42 0xbd43a081350ea6 0x13245b1810b0e8a) (w 0x3c44fb41358eae 0x4d44ca40318062 0x193209ac4c90152 0xd742ce8547146e)) (q (w 0x1d3c0bf803116a6 0x42c05485ad132a 0x4d43ab84c916c6 0x1d4c0988b4c8217) (w 0x2d8c09a87450216 0xc2085c4c90152 0x1d4063413185b2 0x11a407885110a16)))) (q (q (q (w 0x147426480a9031e 0x77c34c807c80eb 0x87c09f814e81e3 0x4d624481df0426) (w 0x1d417c82f10211 0x2a409685b10f5a 0x42626480ad0992 0x4b42d888ab0f59)) (q (w 0x13240548109018e 0x1f140e18c8e8213 0x204401982bd1392 0x2f2c47082fb0dfe) (w 0x5545b280f10d32 0x1eb40bf81df018e 0x1324054812d0b62 0x3c10b8064827f))) (q (q (w 0x13240aa8b6501e2 0x85c01c400f83be 0x1eb409f800f0ae2 0x1324054812d0b62) (w 0x116c22c400f8212 0x2a43e285b10f5a 0xe6007803d0992 0x203465f840f0085)) (q (w 0x72418980410b0e 0xd6c32582f110e6 0x4b40ec8405100a 0x2032032c5b10f5a) (w 0x3c613982791322 0x192c17688730c69 0x1014078835b00ca 0x32c434788bb022e))))) (q (q (q (q (w 0x36405580bf0072 0x4b43b5880501ae 0x76c2d887ad08b2 0x2f2403586ff0f8a) (w 0x1fc26480a908aa 0x3c01e810b00f2 0x182422d82548073 0x1eb422c803902ce)) (q (w 0x42c3e281db0b62 0x3c01e84c90152 0x177420281168073 0x201413b827501e2) (w 0x2a2440840658ed6 0x192c34a832900ca 0x116401c888910b6 0x1f1409685b10f5a))) (q (q (w 0x2f2408584c90152 0x1ac37f803d08aa 0xd7422c4039801e 0x80a084c00f007a) (w 0x1c8c2398157071e 0x111422582f905de 0x4c45a980310c6e 0x203420281c105d2)) (q (w 0x2f24139827901e2 0x55a08bc45908aa 0x96c08a820905f2 0x216c43581691212) (w 0x42c08b81090c96 0x1ac01e84551792 0x126a084c039001e 0x144405084190066)))) (q (q (q (w 0x80c172838f0a26 0x13240ab831f022a 0x6c424383451792 0x115417882f91796) (w 0x2a4c1c781988067 0x96406381c50a26 0x6c401982090436 0x21ac01e84c90152)) (q (w 0xbc417c8bcb118a 0x59c1ea80448143 0x46c26984d5093a 0x192c462885b096a) (w 0xca08bc6531176 0xb045a982f905de 0x9cc13c8065101a 0x22ec08b87230142))) (q (q (w 0x2f243258653118a 0x1bfc3b5880508aa 0x1fc22c803900d6 0xf4085810900f2) (w 0x10941014033801e 0x31c0a3844b0f2a 0x5b40e08b530062 0x2f2c13980f1101a)) (q (w 0xbe4178835d1106 0x116401c84c90152 0xc6019800f007a 0xcc018869f06b1) (w 0x4b4007803d08b2 0x1eb2007c4c90152 0x1324054800f0b62 0xc609280be801f)))))))) (q (q (q (q (q (q (q (w 0x132405485ad025d 0x17e2019cc9710a6 0x59c04080d9015e 0x1ddc00a803982d2) (w 0x17e2032c4090b5a 0x46c55980798102 0x1e603c816880ff 0x26a406d80ab1831)) (q (w 0x2a0c01b800702d6 0x45409585e7039a 0xbd405285ad08aa 0x1dfc085800f014e) (w 0xe2050c4c90152 0x2841fd40398812 0x73c3bf80390143 0x182c47c88c500ca))) (q (q (w 0x102401986a10d2a 0x42c26480a9080a 0x1c0064033801e 0x179c0e68a83006e) (w 0x42c26481150256 0x2dc1374007801e 0x35c01e81df00fa 0x26740b38077010a)) (q (w 0x3626b86a10c16 0x31cc006800707f5 0x1324054800f0216 0x1a5447c82f5014a) (w 0x2a6c198400789ae 0x27dc075805908a2 0x704178848305f2 0x45426480a9039e)))) (q (q (q (w 0x16b400780150073 0x2122032c4c90152 0xbc40dd88431896 0x21401e88a7001a) (w 0x42c032899d00ee 0x132405485ad001e 0x1f626b8695118a 0xee459b804f0f9d)) (q (w 0x1274421803d0b0e 0x12d445c80850936 0x39c00a872d02fa 0x1e545a9404f8b5a) (w 0xbc417c8191052a 0x3408a802b05d2 0x1a54462804f01fe 0x135c350860b0bca))) (q (q (w 0x42c00782f5014a 0x1c03e84c90152 0x46c00640078066 0x2cac39740338816) (w 0xbe40cd80370436 0xac19083230556 0xd640068327022a 0x23e435086550816)) (q (w 0x327a015cb670d2a 0x2a0c0d881e3064e 0x1f4417c851306b2 0x7645cf4037818e) (w 0x13e541863d0322 0xf429f83a30a85 0x84402881510a8e 0x1ab43108387046e))))) (q (q (q (q (w 0x2ac06783590cd2 0xe0401b804f0ec2 0x2cac06b80db0772 0x11540b58add0802) (w 0x29426480a90b5a 0x18ac32a840b05ea 0x1a6c491869511f2 0x2d9c350860b014e)) (q (w 0x42c0958115001e 0xf40ef8148806f 0x3401b808502ca 0x102c17a80a50216) (w 0xac0078b670d42 0x294264810b0066 0xc5a006c00f05ea 0x1f3c421820902c6))) (q (q (w 0x25445848417005a 0xf403b8bdf016e 0xf445382f1010a 0x544ce8077010a) (w 0x17944628929001a 0x2d9c20586a10d2a 0x16b4007810b000e 0xcea003c4c90152)) (q (w 0x3ec02286470342 0x3606d84b30962 0xe1c1dd86570145 0x1a5447c840107fe) (w 0xd6413d800d09aa 0x22240b580db06ba 0x11f432a860b014e 0x36205863708fe)))) (q (q (q (w 0x9ec28d80e1135d 0x5a442d83df04fa 0x2ec25984950d52 0xffc595843709aa) (w 0x3433d86a10d92 0x36205847f08fa 0x1b2459480e10ad5 0x59a015ca770cf6)) (q (w 0x146c092856d0c02 0x67c0d180ab0092 0x195c35483870056 0x12c402180fb0176) (w 0x102c23f847d0966 0xae006808100f6 0x102c015849709a9 0x135446385f88057))) (q (q (w 0x3240598604805b 0x17740b3841f054a 0x10c07d8045017e 0x1ddc00a802d0962) (w 0x9f413d826f03be 0x20401e802b04e6 0x3403b808500f6 0x3623f85ad0816)) (q (w 0x192c42481df03a5 0xf4022816710b6 0x12cc03b808500f6 0x1e04200402b8962) (w 0x4a4018402b8056 0x10c32b83870056 0x4cc076402b88fe 0x122410280c7042e)))))) (q (q (q (q (q (w 0x1324054890f03f2 0x28841948210805b 0xb401e827504be 0x1254424811304e6) (w 0x2cac1c080250772 0x19dc325840107fe 0x5ac303885b0c4e 0xac000808101b6)) (q (w 0x3c17a80a50b5a 0x115426480a90216 0x10c30e808b0966 0x1c23e847f0962) (w 0x282000c4b30f0e 0x1a84305810b0992 0x1a12012c69511f2 0x147417c82f10cb2))) (q (q (w 0x1fc01280650e5e 0x11fc2d6801f00f2 0xbd40528007001a 0x1324054810b001e) (w 0x2314350860b08aa 0x7e00084d50d2a 0xbe4178865900b1 0x7c3bf806f0a3a)) (q (w 0xbd40528007001a 0x1324054810b001e 0x135434a892908aa 0x5403c401f8002) (w 0x182c462801f0eee 0x426a86a10d2a 0x2a42d6800f0216 0x6003847f0992)))) (q (q (q (w 0x7e05380ab02cd 0x2d542c180e31091 0x180c48088e30936 0x562d68015003e) (w 0x160c07181cf10a5 0x2404471849b16aa 0x54202801f0c06 0x4266840701f6)) (q (w 0x115417a80a5001a 0x3c003847d08fe 0x5626480a90216 0x8441ae825f04fd) (w 0x22ba00fc1a9034a 0x28344e081af046a 0x180c471885b0c96 0xec080402582d6))) (q (q (w 0x17bc50680cb004a 0x216c32586050bea 0xef400f402582d6 0x40400d80190806) (w 0xd64119833b058e 0x19dc325802506ba 0x181c42d85f50c4e 0x124040816b0c0a)) (q (w 0x4a4092811b0156 0x29400680150256 0x1324054810b05ea 0x11f404584cd08aa) (w 0x191c316862308fe 0x3c000840701f6 0x73c3bb4015800e 0x420280150efe))))) (q (q (q (q (w 0xbd40528007001a 0x16b4007810b08aa 0x50a000c4c90152 0x10143df85470966) (w 0x16740fe871916a6 0x1eec5ae89f70372 0x5bc5cc87a6800f 0xd7413985b1150a)) (q (w 0xf43df8359064e 0x19542b285b11106 0x277c20584d50d42 0x1cc1a98007001e) (w 0x16b42d8800113ce 0x1e07f84c90152 0x222438d80b90f4d 0x1a84305805f0c6e))) (q (q (w 0x15942058b4d02de 0x362d887bf0966 0x31c047826d1165 0x232c5a9809d0482) (w 0x1eec5ae808d0082 0xbfc51985ad001a 0x279c182810b001e 0x29426480a90b62)) (q (w 0xa2000c001000e 0x19ec1728655063e 0x31c04a8401159a 0x11cc32c88a50702) (w 0x20bc0bf800f0282 0x2a6c0de84c90152 0x120c0e04007880a 0x2140e782e9000e)))) (q (q (q (w 0x1e085800f007a 0x12ec02a80db0089 0x3bc08981030046 0x174c13c83d30902) (w 0x3fc22a80071056 0x209c0bf82f50ee6 0x2a42d887b10b5a 0x21400084c9105e)) (q (w 0x1e085800f007a 0x147441585d307a5 0x5fc01e80070a2a 0x43d885ad104e) (w 0x1e26480a90b62 0x8240a78c230f91 0x132424481350756 0x19a00ac1df02fe))) (q (q (w 0x24440268a250a2a 0x71c122882b0ba6 0x2fec00a827300ea 0x42c0de81b7000e) (w 0x209c0bf82f5001e 0x2a42d887b10b5a 0x1e00084c9105e 0x132417882f91821)) (q (w 0x16c400087b1000e 0x73a000c4c90152 0x1b9c34988bb139a 0x20fc25985c7098e) (w 0xdbc3d988231062 0x6ac0d381ad06d6 0x13bc27584ed06da 0x2a42d685b10002))))))) (q (q (q (q (q (q (w 0x16a000c00f0992 0xf437c86550426 0x2d3424080110d42 0x5a2003c4b30816) (w 0xf430580850072 0x13541c686ed0d42 0x271c20286f90672 0x1c340e78a9b0f32)) (q (w 0x2f0438884b3000e 0xbec38182f105f2 0x3c08584c902fe 0x16b438440078002) (w 0x1324054800705f6 0x16c437b40078002 0x16c44ef87b08023 0x2f7200ac4c90152))) (q (q (w 0x2d7418780ad00ee 0x1ec42d6800d0f76 0xc0408f400d8b62 0x135434a88f9001a) (w 0x440358309002a 0x42c0078001000e 0x279a006c4c90152 0x1eec26480a91322)) (q (w 0x4008806b051e 0x1eec20284c90152 0x1c007800d0816 0x626480a90b62) (w 0x2a417d85b10315 0x2003c0010992 0x302000c007016a 0x34a003c2d9059a)))) (q (q (q (w 0x462a400d8102 0x4600084ca801f 0x5600085af0e01 0x216c0b5800d02cd) (w 0x334c06a83590c96 0x117403682f900d2 0x11e437887050b66 0x11c37786ff0e02)) (q (w 0xbd437d832d0002 0x1c0460686f9001e 0x3234530400d8002 0x2f0458b81150272) (w 0x117403682f900d2 0x1bbc00787010b66 0x41788011008e 0x36006801501ba))) (q (q (w 0x3e08884a7127d 0x4380800d1819 0x417880e8801b 0x4ec09e81b28033) (w 0x8200dc061162e 0x1a846428a7704e6 0x1a40ca84d50902 0xbd43ee8057007a)) (q (w 0x4400d84931792 0x11d400c82f90ee2 0x11ec074801301ea 0x321200fc001001a) (w 0x86c11d80ef012a 0x7c60f81190412 0x1f7407a8057007a 0x1d1c2498bc905ea))))) (q (q (q (q (w 0xbe43b880110036 0x11ec07480130032 0xa1a00cc001001a 0x34000801908f6) (w 0x307c2ce8b3c8033 0x129c09c810f1916 0x1dc458b8c550022 0xbc406e82f90fba)) (q (w 0xa1c074801305ea 0x64006800108f6 0x1a842cf803c801b 0xca42ee80268033) (w 0x9d413b864b0d2a 0x21460788af10b6 0x4200fc32d01be 0x46409040218926))) (q (q (w 0x3407289d70436 0x3a407a82f90026 0x2072011c0010b5e 0x15c017803d00a6) (w 0x394011801b018e 0x84409880101fa 0x4c07480f5001a 0x3a200dc0010b5e)) (q (w 0x275c39240219826 0x400d867e8047 0x8600080208037 0x8458b81390045) (w 0x374006801100ba 0x1f7400080e90026 0x392010c01b0002 0xbc45ef40238002)))) (q (q (q (w 0x124404840258046 0x129404d8161004f 0xa606181230792 0x1f4c3bf8837003d) (w 0x3e2015c0df05e6 0x5ac04f87c50ec2 0x195430585f7150a 0x37c04c89ad0d42)) (q (w 0x2240ce402d93ae 0x77c0da804b010e 0xac205803d0012 0x5c08240098002) (w 0x216c2fa80d300c6 0x192c32780d5024e 0x2a1420789c9098a 0x1f1440682bd065a))) (q (q (w 0x10400488050ed6 0x34014802d080a 0x124c01080df0036 0x344319400981fa) (w 0xa14270802d080a 0xf4249801b0106 0x20243bb87cf003e 0x5e00680211062)) (q (w 0x5c569840b0059 0xbe401280091012 0x294249800d0002 0x4401085b301fa) (w 0x16cc17c80248013 0x16f44ba8c88802f 0x67434a80f715ce 0x25fc04d810f10b6)))))) (q (q (q (q (q (w 0x4ec2538139027a 0x37400b8b17022a 0x400880fd0012 0x26010801b001a) (w 0x4312810d007d 0x1eea00bc5b70f62 0x101420580931322 0x129c250815f02b6)) (q (w 0x1c16a82d7005a 0x124c46b800d006a 0x16dc00b80fd0f5a 0x4571801b0042) (w 0x2400b800f0012 0x2d3a003c01b0042 0x7c01e800f823a 0x1ecc3ae800d0f4e))) (q (q (w 0x7e0008ae30b6e 0x24cc1c081070f75 0x7f40a581bf0a22 0x34292801f03ee) (w 0xc2c2db800115c6 0x5c3d680fd000e 0x42db800911ae 0x72003c0210036)) (q (w 0x12940b0809b004e 0x74406180050792 0x1c0008c7e800b 0x1cfc04a81188013) (w 0x19541ae8a8504e6 0x2644eb86a10e26 0x1d1c0068041080a 0x5e3ab800105f2)))) (q (q (q (w 0x1c4c39f8bfb0325 0x19ac19c832d007a 0x1a6c32a892306b2 0xe7c3a980990d42) (w 0xbe40128757002e 0x43a38bbf09f2 0x443a088d9139e 0x2600480070002)) (q (w 0x24003800108c5 0x6457340078c5e 0x3401a871b0b56 0xbd43d6800101d2) (w 0xc1451989fd000e 0x3a446c85b705fe 0x3f400382f50002 0x25c00340098022))) (q (q (w 0x2600a80078012 0x4e40a640158152 0x1bb432a8a850df2 0x101443689d70d42) (w 0x1bec00680411536 0x8c00386ef0162 0x1be200bc009002a 0xcb4139803d1612)) (q (w 0xd644ab866b064e 0x1a8434d86551246 0x5c386840b16ce 0x8c014870b0e22) (w 0x2405886fb001a 0x303400380150dfe 0x2f400380010e02 0x2600380010e02))))) (q (q (q (q (w 0x1c0400482f51819 0xbec003c001000e 0x3600081830013 0x400581c91631) (w 0x5618080068017 0x54a005cb8d0015 0x1ac14182fb001a 0x115c3dd4017800e)) (q (w 0x1eb43d3871b0f72 0xbec00b80fd0b6e 0x1ac00a800b000a 0x60400380010026) (w 0x3a00cc011001a 0x3e003806b001a 0x3cc4af40198032 0x1c25684c109aa))) (q (q (w 0x254406687688037 0x102c00d815d02b2 0x1eb43dd81370a92 0x1ac00085b70a9a) (w 0x440388007030a 0xc1418a03002e 0x1ac00280010026 0x3400480fd000e)) (q (w 0x4400a800b0032 0x245714003801e 0x2c5a001c0030002 0xa0c0448bb9018a) (w 0x3410981891816 0x16008800700d6 0x1c18083091465 0x2407485b7000a)))) (w 0x1a000c0030002 0x1060e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z893 := (m.upC 17 0 [19, 49] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
  have Z898 := (m.upC 17 0 [25, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [41, 49] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h48 h59 h72 h79 h92 h95 h97 h103 h112 h119 h124 h125 h126 h128
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2082451 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4103 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z1009 82),(R (R Z1983 u47 47) u55 55),Z3460⟩,⟨Z318,Z1210,(R Z2247 u60 60),Z3703⟩,⟨(R Z586 u28 28),(R u124 (R u92 Z1436 92) 124),(R u59 Z2614 59),Z3929⟩,⟨(R u48 Z793 48),Z1746,(R u59 Z2914 59),Z4010⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4123 u126 126),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1064,Z2088,Z3524⟩,⟨(R u72 Z405 72),Z1235,(R u111 Z2303 111),Z3764⟩,⟨Z628,(R (R Z1496 u95 95) u125 125),Z2680,Z3947⟩,⟨(R u18 Z887 18),(R u34 Z1813 34),(R Z2989 u60 60),Z4030⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u8 8),(R Z4152 u126 126),(R (R Z164 u2 2) u8 8),(R (R Z164 u2 2) u8 8)⟩,(R u82 Z1109 82),(R u98 Z2145 98),Z3595⟩,⟨(R u65 Z449 65),Z1288,Z2364,Z3827⟩,⟨(R Z667 u79 79),Z1529,(R (R Z2748 u119 119) u125 125),(R Z3966 u79 79)⟩,⟨(R u82 Z914 82),Z1872,(R u124 (R u92 Z3117 92) 124),Z4050⟩⟩,⟨⟨(R u65 Z232 65),Z1156,(R u59 Z2186 59),Z3639⟩,⟨Z520,(R u59 Z1361 59),(R Z2537 u97 97),Z3874⟩,⟨Z723,(R u34 (R u1 Z1663 1) 34),(R Z2804 u126 126),Z3985⟩,⟨Z962,(R u34 Z1922 34),Z3335,Z4071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4108 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1023,(R u48 Z2016 48),Z3465⟩,⟨(R u72 Z332 72),(R u72 Z1214 72),Z2258,Z3733⟩,⟨(R u92 Z594 92),(R u124 (R u92 Z1440 92) 124),Z2636,Z3934⟩,⟨(R u72 Z817 72),Z1780,Z2932,(R Z4016 u126 126)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4128,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1072,Z2100,Z3542⟩,⟨(R u1 Z417 1),Z1260,(R u111 Z2317 111),Z3794⟩,⟨Z633,Z1501,(R u124 Z2691 124),Z3953⟩,⟨(R u18 Z894 18),(R u98 Z1828 98),(R u124 Z3007 124),Z4035⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4157 u126 126),(R u72 Z186 72),(R u72 Z186 72)⟩,(R u82 Z1119 82),(R u98 Z2154 98),Z3613⟩,⟨Z462,(R u18 Z1306 18),(R u127 (R u111 Z2420 111) 127),Z3832⟩,⟨Z681,Z1540,Z2755,(R Z3971 u79 79)⟩,⟨Z924,Z1886,(R (R Z3199 u61 61) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1177 u95 95) u119 119),(R u111 Z2201 111),Z3651⟩,⟨Z529,(R u92 Z1375 92),(R u34 (R u18 Z2551 18) 34),Z3879⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1720 34),(R (R Z2881 u55 55) u64 64),Z3991⟩,⟨Z966,(R u98 Z1937 98),Z3351,Z4075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4113 u103 103) u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,(R Z2034 u8 8),Z3491⟩,⟨(R u72 Z389 72),(R u72 Z1222 72),(R Z2271 u112 112),Z3741⟩,⟨(R u92 Z610 92),(R (R Z1469 u31 31) u61 61),(R (R Z2645 u119 119) u123 123),(R Z3939 u126 126)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1794 u97 97) u103 103),Z2958,Z4020⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1083 18),(R Z2112 u97 97),Z3560⟩,⟨(R u1 Z426 1),Z1271,(R u48 Z2331 48),Z3803⟩,⟨Z650,Z1509,Z2700,Z3957⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),(R u63 (R u59 Z3031 59) 63),Z4040⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4162,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1129,(R u98 Z2163 98),Z3617⟩,⟨Z498,(R u82 Z1322 82),(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3854⟩,⟨Z707,(R Z1552 u126 126),Z2776,(R Z3976 u79 79)⟩,⟨Z941,(R (R Z1904 u97 97) u103 103),Z3318,Z4060⟩⟩,⟨⟨(R u72 Z287 72),(R (R Z1181 u95 95) u119 119),(R u111 Z2214 111),Z3670⟩,⟨Z541,(R u124 (R u92 Z1424 92) 124),(R u98 (R u82 Z2577 82) 98),Z3920⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),Z2901,Z3996⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),Z3427,Z4081⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4118,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1057,Z2064,Z3498⟩,⟨(R u72 Z401 72),Z1226,(R (R Z2297 u47 47) u61 61),Z3760⟩,⟨Z621,Z1478,Z2666,Z3943⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1803 34),(R Z2962 u123 123),Z4026⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,(R u18 Z1095 18),(R u34 Z2125 34),Z3578⟩,⟨(R u65 Z440 65),Z1280,(R u48 Z2341 48),Z3813⟩,⟨Z654,Z1516,(R (R Z2724 u55 55) u61 61),(R Z3962 u79 79)⟩,⟨(R u82 Z907 82),Z1852,(R (R u59 Z3042 59) u60 60),Z4045⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1151 u31 31) u55 55),(R u59 Z2178 59),Z3632⟩,⟨Z513,(R u92 (R u82 Z1329 82) 92),(R (R u48 Z2461 48) u64 64),Z3861⟩,⟨Z719,(R (R (R Z1629 u28 28) u31 31) u64 64),Z2789,Z3981⟩,⟨Z952,(R u34 Z1911 34),Z3325,Z4065⟩⟩,⟨⟨Z314,Z1191,(R u48 Z2228 48),Z3686⟩,⟨Z554,(R u124 (R u92 Z1429 92) 124),Z2594,Z3924⟩,⟨(R u48 Z784 48),(R u98 Z1739 98),(R (R Z2909 u119 119) u128 128),Z4006⟩,⟨(R u82 Z999 82),Z1955,Z3445,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4104 u103 103),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u92 (R u82 Z1010 82) 92),(R (R Z1984 u47 47) u55 55),Z3462⟩,⟨Z319,(R u72 Z1211 72),(R u124 Z2252 124),Z3704⟩,⟨(R Z588 u28 28),(R u92 Z1437 92),Z2623,Z3930⟩,⟨(R u48 Z796 48),Z1752,(R u59 Z2915 59),Z4011⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4125,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1065,Z2091,Z3525⟩,⟨Z406,Z1236,(R u111 Z2304 111),Z3765⟩,⟨Z630,(R (R Z1497 u95 95) u125 125),(R u124 Z2681 124),(R Z3949 u103 103)⟩,⟨(R u18 Z890 18),Z1824,(R u124 Z2994 124),Z4031⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4153,(R u72 Z172 72),(R u72 Z172 72)⟩,(R u82 Z1113 82),(R u98 Z2148 98),Z3596⟩,⟨(R u65 Z450 65),(R u18 Z1293 18),(R (R Z2376 u112 112) u126 126),Z3829⟩,⟨(R Z668 u79 79),Z1532,(R (R Z2750 u119 119) u125 125),(R Z3967 u79 79)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1874,(R (R u124 (R Z3118 u123 123) 124) u128 128),Z4051⟩⟩,⟨⟨(R u65 Z233 65),Z1161,(R u59 Z2190 59),Z3641⟩,⟨Z522,(R (R Z1362 u28 28) u31 31),(R Z2538 u97 97),Z3875⟩,⟨Z726,(R u34 (R u1 Z1666 1) 34),(R Z2805 u126 126),Z3986⟩,⟨Z963,(R u34 Z1924 34),Z3337,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4109 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1038,(R u48 Z2019 48),Z3467⟩,⟨(R (R Z352 u79 79) u103 103),Z1215,(R u124 Z2259 124),Z3735⟩,⟨(R u92 Z597 92),(R u92 Z1441 92),(R (R Z2641 u119 119) u123 123),Z3935⟩,⟨(R u72 Z820 72),Z1781,Z2946,Z4017⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4129,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1074,Z2102,Z3543⟩,⟨(R u1 Z420 1),Z1262,(R Z2327 u125 125),Z3799⟩,⟨Z634,Z1503,Z2692,Z3954⟩,⟨(R u18 Z896 18),(R u98 Z1829 98),(R Z3016 u126 126),Z4036⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4158,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1120 82),(R u98 Z2157 98),Z3614⟩,⟨(R Z484 u2 2),(R u18 Z1308 18),(R (R u111 (R (R Z2430 u79 79) u103 103) 111) u112 112),Z3847⟩,⟨Z694,(R Z1548 u126 126),Z2761,(R Z3973 u79 79)⟩,⟨Z934,Z1888,(R (R Z3200 u61 61) u64 64),Z4057⟩⟩,⟨⟨Z244,(R Z1178 u119 119),(R u111 Z2203 111),Z3654⟩,⟨Z530,Z1381,(R u34 (R u18 Z2557 18) 34),Z3881⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1721 34),(R (R Z2883 u55 55) u64 64),(R Z3993 u103 103)⟩,⟨Z967,(R u98 Z1938 98),Z3359,Z4076⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4114,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1051,(R u72 Z2053 72),Z3493⟩,⟨(R u72 Z393 72),Z1223,Z2276,Z3756⟩,⟨Z613,(R (R Z1470 u31 31) u61 61),(R (R Z2646 u119 119) u123 123),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1795 u97 97) u103 103),(R (R Z2959 u123 123) u125 125),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1087 18),(R Z2115 u97 97),Z3561⟩,⟨Z429,Z1273,(R u48 Z2332 48),Z3806⟩,⟨Z651,Z1510,Z2710,Z3958⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R u63 (R u59 Z3035 59) 63),Z4042⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4164 u126 126),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1130,Z2166,Z3618⟩,⟨(R Z506 u66 66),(R u82 Z1323 82),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z3855⟩,⟨Z713,Z1606,Z2778,(R Z3977 u79 79)⟩,⟨Z948,Z1905,Z3319,Z4061⟩⟩,⟨⟨(R u72 Z288 72),Z1182,(R Z2220 u123 123),Z3680⟩,⟨Z542,(R u92 Z1425 92),(R u98 (R u82 Z2583 82) 98),Z3921⟩,⟨Z780,(R u98 Z1735 98),Z2904,Z3997⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3432,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4119,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1058,Z2070,Z3500⟩,⟨(R u72 Z402 72),(R u72 Z1227 72),(R (R Z2299 u47 47) u61 61),Z3761⟩,⟨Z622,Z1490,(R Z2671 u60 60),Z3944⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1810 34),(R (R Z2964 u123 123) u125 125),Z4027⟩⟩,⟨⟨⟨Z149,Z4147,Z149,Z149⟩,(R u82 Z1103 82),(R u34 Z2131 34),Z3579⟩,⟨(R u65 Z443 65),Z1282,(R u48 Z2343 48),Z3816⟩,⟨Z663,Z1525,(R (R Z2726 u55 55) u61 61),(R Z3963 u79 79)⟩,⟨(R u82 Z909 82),Z1854,(R u124 Z3111 124),Z4046⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1153 u31 31) u55 55),Z2179,Z3633⟩,⟨Z517,Z1341,Z2488,Z3866⟩,⟨Z720,(R (R Z1630 u31 31) u64 64),Z2795,Z3982⟩,⟨Z953,(R u34 Z1916 34),Z3327,(R Z4067 u103 103)⟩⟩,⟨⟨Z315,Z1197,(R u48 Z2230 48),Z3688⟩,⟨Z558,(R u124 (R u92 Z1430 92) 124),(R u59 Z2602 59),Z3925⟩,⟨(R u48 Z787 48),(R u98 Z1740 98),(R (R Z2910 u119 119) u128 128),Z4007⟩,⟨(R u82 Z1000 82),Z1962,Z3451,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4106 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u92 (R u82 Z1011 82) 92),Z2011,Z3463⟩,⟨Z320,Z1212,Z2253,Z3725⟩,⟨(R Z590 u28 28),(R u124 (R u92 Z1438 92) 124),Z2624,Z3932⟩,⟨(R u72 Z814 72),Z1753,(R u59 Z2916 59),Z4012⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4126,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1069,Z2093,Z3536⟩,⟨(R u1 Z408 1),Z1245,(R u111 Z2313 111),Z3773⟩,⟨Z631,(R (R Z1499 u95 95) u125 125),(R u124 Z2682 124),Z3950⟩,⟨(R u18 Z891 18),(R u98 Z1826 98),(R u124 Z2995 124),(R Z4033 u126 126)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4154,(R u72 Z174 72),(R u72 Z174 72)⟩,(R u82 Z1114 82),(R u98 Z2151 98),Z3602⟩,⟨(R u65 Z452 65),(R u18 Z1297 18),(R (R Z2378 u112 112) u126 126),Z3830⟩,⟨(R Z670 u79 79),Z1534,(R (R Z2752 u119 119) u125 125),(R (R Z3969 u79 79) u103 103)⟩,⟨Z917,Z1875,Z3197,(R Z4053 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),Z1167,(R u111 Z2197 111),Z3642⟩,⟨Z524,(R u92 Z1369 92),(R Z2539 u97 97),Z3877⟩,⟨Z735,(R u34 (R u1 Z1668 1) 34),Z2859,Z3987⟩,⟨Z964,(R u98 Z1932 98),Z3339,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4110 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1044,(R u48 Z2025 48),Z3488⟩,⟨(R u72 Z381 72),(R u72 Z1216 72),(R u124 Z2265 124),Z3738⟩,⟨(R u92 Z605 92),Z1447,(R (R Z2642 u119 119) u123 123),Z3936⟩,⟨(R (R Z826 u79 79) u112 112),Z1782,Z2947,Z4018⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4130,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1076,Z2106,Z3551⟩,⟨(R u1 Z423 1),Z1265,Z2329,Z3800⟩,⟨Z637,Z1504,(R u124 Z2693 124),Z3955⟩,⟨(R u18 Z898 18),(R u98 Z1836 98),(R u63 (R u59 Z3029 59) 63),(R Z4038 u103 103)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4159,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z1121 82),(R u98 Z2160 98),Z3615⟩,⟨Z486,(R u92 (R u82 Z1316 82) 92),(R u48 Z2446 48),Z3848⟩,⟨Z695,(R Z1549 u126 126),Z2767,(R Z3974 u79 79)⟩,⟨Z935,Z1898,(R (R Z3201 u61 61) u64 64),Z4058⟩⟩,⟨⟨(R u72 Z276 72),(R (R Z1179 u95 95) u119 119),(R u111 Z2207 111),Z3661⟩,⟨Z531,(R (R Z1393 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1724 34),(R (R Z2884 u55 55) u64 64),(R Z3994 u103 103)⟩,⟨Z970,(R u98 Z1942 98),Z3405,(R Z4078 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4116,Z88,Z88⟩,Z1052,(R u72 Z2056 72),Z3495⟩,⟨(R u72 Z394 72),(R u72 Z1224 72),Z2285,Z3758⟩,⟨Z618,(R (R Z1471 u31 31) u61 61),Z2647,Z3941⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1800 34),(R (R Z2960 u123 123) u125 125),Z4023⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4144,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1089 18),Z2117,Z3572⟩,⟨(R u65 Z434 65),Z1274,(R u48 Z2333 48),Z3808⟩,⟨Z652,Z1513,(R (R Z2721 u55 55) u61 61),(R Z3960 u126 126)⟩,⟨(R u82 Z903 82),(R u98 Z1841 98),(R u63 (R u59 Z3036 59) 63),Z4043⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4166 u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1132,Z2170,Z3619⟩,⟨(R Z509 u66 66),(R u92 (R u82 Z1325 82) 92),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z3856⟩,⟨Z716,Z1620,Z2782,(R Z3978 u79 79)⟩,⟨Z949,(R u34 Z1906 34),Z3321,Z4062⟩⟩,⟨⟨Z293,Z1184,Z2223,Z3682⟩,⟨Z547,(R u124 (R u92 Z1427 92) 124),(R u98 (R u82 Z2586 82) 98),Z3922⟩,⟨(R u48 Z781 48),(R u98 Z1736 98),(R (R Z2906 u119 119) u128 128),Z3998⟩,⟨(R u82 Z997 82),(R u98 Z1949 98),Z3434,Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4120,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1059,Z2076,Z3517⟩,⟨(R u72 Z403 72),(R u72 Z1228 72),(R (R Z2300 u47 47) u61 61),Z3762⟩,⟨Z625,(R Z1494 u95 95),(R u124 Z2678 124),Z3945⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1811 34),Z2965,Z4028⟩⟩,⟨⟨⟨Z150,Z4148,Z150,Z150⟩,(R u82 Z1107 82),(R u34 Z2132 34),Z3589⟩,⟨(R u65 Z446 65),Z1285,(R u48 Z2345 48),Z3823⟩,⟨Z664,Z1527,Z2733,(R Z3964 u79 79)⟩,⟨(R u82 Z910 82),Z1866,(R u124 (R u92 Z3112 92) 124),Z4047⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1154 u31 31) u55 55),(R u59 Z2180 59),Z3635⟩,⟨Z518,(R u59 Z1356 59),Z2512,Z3868⟩,⟨Z721,(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z2800 u126 126),Z3983⟩,⟨Z960,(R u34 Z1917 34),Z3328,Z4068⟩⟩,⟨⟨Z316,Z1200,(R u48 Z2236 48),Z3690⟩,⟨(R Z559 u79 79),(R u92 Z1432 92),(R u59 Z2603 59),Z3926⟩,⟨Z789,(R u98 Z1742 98),(R Z2911 u128 128),Z4008⟩,⟨(R u92 (R u82 Z1007 82) 92),(R (R Z1979 u47 47) u55 55),Z3452,Z4097⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4107 u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1012 82),(R u48 Z2013 48),Z3464⟩,⟨(R u72 Z329 72),Z1213,(R u124 Z2257 124),Z3726⟩,⟨(R Z591 u28 28),(R u124 (R u92 Z1439 92) 124),Z2630,Z3933⟩,⟨Z815,Z1770,(R u59 Z2928 59),(R Z4015 u126 126)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4127,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1070,Z2096,Z3540⟩,⟨(R u1 Z411 1),Z1259,(R u111 Z2315 111),Z3774⟩,⟨Z632,Z1500,(R u124 Z2690 124),Z3951⟩,⟨(R u18 Z893 18),(R u98 Z1827 98),Z3001,Z4034⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4155,(R u72 Z184 72),(R u72 Z184 72)⟩,(R u82 Z1115 82),(R u98 Z2152 98),Z3604⟩,⟨Z455,(R u18 Z1305 18),(R (R Z2379 u112 112) u126 126),Z3831⟩,⟨Z671,Z1538,Z2753,(R Z3970 u79 79)⟩,⟨Z922,Z1877,(R (R Z3198 u61 61) u64 64),Z4054⟩⟩,⟨⟨(R u65 Z238 65),(R Z1176 u95 95),Z2198,Z3644⟩,⟨Z525,(R u92 Z1370 92),Z2541,Z3878⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R (R Z2880 u55 55) u64 64),Z3988⟩,⟨Z965,(R u98 Z1936 98),Z3341,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4111 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1046,(R u48 Z2028 48),Z3489⟩,⟨(R u72 Z388 72),(R u72 Z1218 72),(R u124 Z2269 124),Z3739⟩,⟨(R u92 Z608 92),Z1455,(R Z2644 u123 123),Z3937⟩,⟨(R u18 (R u1 Z833 1) 18),Z1792,Z2948,Z4019⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4132 u126 126),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1081 18),Z2109,Z3553⟩,⟨(R u1 Z424 1),Z1268,(R u48 Z2330 48),Z3801⟩,⟨Z643,Z1507,Z2696,Z3956⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),(R u63 (R u59 Z3030 59) 63),Z4039⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4161 u126 126),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1126,(R u98 Z2161 98),Z3616⟩,⟨Z497,(R u82 Z1319 82),(R u48 Z2453 48),Z3849⟩,⟨Z701,(R Z1550 u126 126),Z2768,(R Z3975 u79 79)⟩,⟨Z936,(R (R Z1900 u97 97) u103 103),Z3317,Z4059⟩⟩,⟨⟨Z281,(R (R Z1180 u95 95) u119 119),(R u111 Z2209 111),Z3665⟩,⟨Z536,(R u92 Z1421 92),(R u34 (R u18 Z2561 18) 34),(R Z3919 u79 79)⟩,⟨Z777,(R u34 Z1726 34),Z2897,Z3995⟩,⟨(R u18 Z971 18),(R u98 Z1943 98),Z3420,(R Z4079 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4117,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1053,(R (R Z2058 u103 103) u112 112),Z3496⟩,⟨(R u72 Z400 72),(R u72 Z1225 72),Z2294,Z3759⟩,⟨Z620,(R (R Z1473 u31 31) u61 61),Z2653,Z3942⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1802 34),(R (R Z2961 u123 123) u125 125),Z4024⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4145,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1094 18),(R u34 Z2119 34),Z3575⟩,⟨(R u65 Z437 65),Z1277,Z2339,Z3809⟩,⟨Z653,Z1515,(R (R Z2722 u55 55) u61 61),(R Z3961 u79 79)⟩,⟨(R u82 Z906 82),Z1850,(R u63 (R u59 Z3037 59) 63),Z4044⟩⟩,⟨⟨(R u1 Z212 1),Z1135,(R u59 Z2173 59),Z3620⟩,⟨Z512,(R u92 (R u82 Z1328 82) 92),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z3857⟩,⟨Z718,(R (R (R Z1628 u28 28) u31 31) u64 64),Z2783,(R (R Z3980 u79 79) u126 126)⟩,⟨Z950,(R u34 Z1910 34),Z3323,(R Z4064 u126 126)⟩⟩,⟨⟨Z300,Z1187,(R u48 Z2224 48),Z3684⟩,⟨Z548,(R u92 Z1428 92),(R u98 (R u82 Z2587 82) 98),Z3923⟩,⟨Z783,(R u98 Z1737 98),(R (R Z2907 u119 119) u128 128),Z4005⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z1950 98),Z3439,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4121,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1063,Z2083,Z3521⟩,⟨(R u72 Z404 72),Z1230,(R (R Z2302 u47 47) u61 61),Z3763⟩,⟨Z627,(R (R Z1495 u95 95) u125 125),Z2679,Z3946⟩,⟨(R u18 Z886 18),(R u34 Z1812 34),Z2972,Z4029⟩⟩,⟨⟨⟨Z161,(R Z4151 u126 126),Z161,Z161⟩,(R u82 Z1108 82),(R u34 Z2137 34),Z3591⟩,⟨(R u65 Z447 65),Z1286,Z2362,Z3826⟩,⟨(R Z666 u79 79),Z1528,(R (R Z2747 u119 119) u125 125),(R Z3965 u79 79)⟩,⟨(R u82 Z912 82),Z1867,(R u124 (R u92 Z3113 92) 124),(R Z4049 u126 126)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1155 u31 31) u55 55),(R u59 Z2184 59),Z3637⟩,⟨Z519,(R u59 Z1357 59),Z2525,Z3873⟩,⟨Z722,(R (R Z1656 u95 95) u128 128),(R Z2801 u126 126),Z3984⟩,⟨Z961,(R u34 Z1918 34),Z3333,Z4069⟩⟩,⟨⟨Z317,(R Z1205 u8 8),(R u48 Z2241 48),Z3697⟩,⟨Z565,(R u124 (R u92 Z1433 92) 124),(R u59 Z2608 59),(R Z3928 u103 103)⟩,⟨(R u48 Z790 48),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2912,Z4009⟩,⟨(R u82 Z1008 82),(R (R Z1982 u47 47) u55 55),Z3456,(R Z4101 u126 126)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
