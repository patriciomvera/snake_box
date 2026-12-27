import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s2568089 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614280857) (lf 132506722107568) (lf 141838208024582)) (node (lf 14161207443) (lf 126457260597382) (lf 3350935) (lf 14161207443)) (node (lf 4362346525) (lf 14564368595) (lf 3457383) (lf 4362346525)) (node (lf 4362477609) (lf 193519952724000) (lf 126456722931776) (lf 4362477609))) (node (node (lf 110510650499207) (lf 846779546229620890) (lf 13724936101522781667380) (lf 110510650499207)) (node (lf 47832446984211) (lf 15772262603) (lf 3506479) (lf 47832446984211)) (node (lf 6912663591) (lf 118761685926086) (lf 3424633) (lf 6912663591)) (node (lf 1466419) (lf 66528037642343) (lf 1466419) (lf 1466419))) (node (node (lf 13624369291) (lf 139101174472885) (lf 1693419988130136120) (lf 13624369291)) (node (lf 101715094462601) (lf 14832738445) (lf 3522881) (lf 101715094462601)) (node (lf 8560118009301034123400) (lf 8120901657) (lf 1245208) (lf 8560118009301034123400)) (node (lf 16443154611) (lf 7181262891) (lf 16443154611) (lf 16443154611))) (node (node (lf 9664848010) (lf 12953526449) (lf 2072701) (lf 9664848010)) (node (lf 12550643867) (lf 114912656949392) (lf 3424599) (lf 12550643867)) (node (lf 11611234445) (lf 120960373571738) (lf 1917034) (lf 11611234445)) (node (lf 1515577) (lf 139104127639725) (lf 1515577) (lf 1515577)))) (node (node (node (lf 9799024774) (lf 136901614182553) (lf 7852679219) (lf 9799024774)) (node (lf 7748434236364146507923) (lf 14564270279) (lf 3547567) (lf 7748434236364146507923)) (node (lf 88521223381137) (lf 14832836821) (lf 3342701) (lf 88521223381137)) (node (lf 7583703057) (lf 15705358563) (lf 128657222615126) (lf 7583703057))) (node (node (lf 110511187435657) (lf 68723839311925) (lf 139104664576213) (lf 110511187435657)) (node (lf 100615582834823) (lf 1679437) (lf 3309875) (lf 100615582834823)) (node (lf 100066833784966) (lf 118211594469526) (lf 3187075) (lf 100066833784966)) (node (lf 133603213615283) (lf 136905372803303) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 95118293049483) (lf 139100905971869) (lf 136905574121688) (lf 95118293049483)) (node (lf 119309428007061) (lf 183623811121166) (lf 3260741) (lf 119309428007061)) (node (lf 102815948431499) (lf 119311441666201) (lf 117657945423896) (lf 102815948431499)) (node (lf 12685058197) (lf 129207851638955) (lf 12685058197) (lf 12685058197))) (node (node (lf 7674638247921714299016) (lf 1679561) (lf 139104664527069) (lf 7674638247921714299016)) (node (lf 103914386186389) (lf 14430150867) (lf 3318163) (lf 103914386186389)) (node (lf 15906250925) (lf 8389369933) (lf 2064508) (lf 15906250925)) (node (lf 35737953558553) (lf 1080994218401956012) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 13355786375) (lf 12685107371) (lf 133605898215603) (lf 13355786375)) (node (lf 117108257235091) (lf 15638077641) (lf 3195173) (lf 117108257235091)) (node (lf 105563922071704) (lf 9003002018649834406036) (lf 3457393) (lf 105563922071704)) (node (lf 132503030833297) (lf 1612345848116297766) (lf 133056342933606) (lf 132503030833297))) (node (node (lf 5033287691) (lf 106115557187757) (lf 139104933028021) (lf 5033287691)) (node (lf 118209782145159) (lf 14027432139) (lf 3473719) (lf 118209782145159)) (node (lf 12416524455) (lf 5973401673) (lf 83572547584016) (lf 12416524455)) (node (lf 837769598330101906) (lf 136904835915945) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 112711552868493) (lf 1581243) (lf 1121530463204868280) (lf 112711552868493)) (node (lf 7969822190145161576596) (lf 7583965261) (lf 3244363) (lf 7969822190145161576596)) (node (lf 102266125508746) (lf 977398781112287384) (lf 136349643374616) (lf 102266125508746)) (node (lf 1396146674501828646) (lf 1062978719843958954) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 1204243) (lf 1630279) (lf 139104597410012) (lf 1204243)) (node (lf 8117288054694580748428) (lf 16309215443) (lf 3514795) (lf 8117288054694580748428)) (node (lf 8707709976289488486540) (lf 16980353229) (lf 105565599039546) (lf 8707709976289488486540)) (node (lf 35737953542169) (lf 1657386792527724592) (lf 35737953542169) (lf 35737953542169)))) (node (node (node (lf 11208417415) (lf 103916399583387) (lf 1099011914909499570) (lf 11208417415)) (node (lf 1237015) (lf 15638012041) (lf 3309867) (lf 1237015)) (node (lf 1482921) (lf 1540279456911376406) (lf 3277173) (lf 1482921)) (node (lf 132504104607889) (lf 127558852821158) (lf 138554169589866) (lf 132504104607889))) (node (node (lf 13624254603) (lf 103916399599773) (lf 1135043461982617780) (lf 13624254603)) (node (lf 84628054252200188107210760) (lf 14832771277) (lf 3375425) (lf 84628054252200188107210760)) (node (lf 11879653513) (lf 66526426882073) (lf 105562780467216) (lf 11879653513)) (node (lf 7852171315) (lf 1080992019110232232) (lf 7852171315) (lf 7852171315))) (node (node (lf 1171471) (lf 1441187618913452064) (lf 942187) (lf 1171471)) (node (lf 102814874558611) (lf 7583965201) (lf 3490127) (lf 102814874558611)) (node (lf 7315234859) (lf 14832722075) (lf 1523770) (lf 7315234859)) (node (lf 12416639155) (lf 139104396091627) (lf 12416639155) (lf 12416639155))) (node (node (lf 10134659219) (lf 118210990497927) (lf 3162371) (lf 10134659219)) (node (lf 1318945) (lf 1089988771796639890) (lf 3309923) (lf 1318945)) (node (lf 166029074677774) (lf 1135028616360984732) (lf 133053390143546) (lf 166029074677774)) (node (lf 136901614297257) (lf 132507057660081) (lf 136901614297257) (lf 136901614297257))))) (node (node (node (node (lf 1138823) (lf 106115288604825) (lf 1085497268139327664) (lf 1138823)) (node (lf 12013756563) (lf 1646665) (lf 3449251) (lf 12013756563)) (node (lf 2214797329) (lf 14832804051) (lf 3506535) (lf 2214797329)) (node (lf 7583703081) (lf 1859683) (lf 128655746220096) (lf 7583703081))) (node (node (lf 92919001325703) (lf 1548349) (lf 139104933028083) (lf 92919001325703)) (node (lf 47832446984199) (lf 13758980235) (lf 3522863) (lf 47832446984199)) (node (lf 127005875314855) (lf 972895731106496662) (lf 3449251) (lf 127005875314855)) (node (lf 11289920815357093109778) (lf 66527500754985) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 13624500363) (lf 106115557073053) (lf 1693419987324829752) (lf 13624500363)) (node (lf 119307817394325) (lf 15906480269) (lf 3547567) (lf 119307817394325)) (node (lf 1400875) (lf 136903762043093) (lf 100065759117336) (lf 1400875)) (node (lf 12685090997) (lf 130307900334283) (lf 12685090997) (lf 12685090997))) (node (node (lf 9664848006) (lf 869298094524989600) (lf 8389566557) (lf 9664848006)) (node (lf 12550627475) (lf 1728595) (lf 3473751) (lf 12550627475)) (node (lf 15906218155) (lf 14094516378) (lf 1966192) (lf 15906218155)) (node (lf 35737953558581) (lf 130307900154029) (lf 35737953558581) (lf 35737953558581)))) (node (node (node (lf 1543626759) (lf 7084382990303170461848) (lf 7718330419) (lf 1543626759)) (node (lf 29139004497941) (lf 15638012103) (lf 3490073) (lf 29139004497941)) (node (lf 106113677893785) (lf 16443449557) (lf 3285391) (lf 106113677893785)) (node (lf 62126769446953) (lf 16242229475) (lf 136353804124246) (lf 62126769446953))) (node (node (lf 110512261243017) (lf 35738221912093) (lf 139104664576181) (lf 110512261243017)) (node (lf 118207768879239) (lf 6241755211) (lf 3326259) (lf 118207768879239)) (node (lf 126455112851590) (lf 1777753) (lf 3219847) (lf 126455112851590)) (node (lf 133603213631667) (lf 132506789404873) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 112710479093899) (lf 139100905906333) (lf 136905574121656) (lf 112710479093899)) (node (lf 119309428007049) (lf 183623408467982) (lf 3293509) (lf 119309428007049)) (node (lf 129205167038635) (lf 136903762043033) (lf 126454038577176) (lf 129205167038635)) (node (lf 16443220149) (lf 129758144512202) (lf 16443220149) (lf 16443220149))) (node (node (lf 7674638256168252850316) (lf 1745097) (lf 139104664527037) (lf 7674638256168252850316)) (node (lf 103914386137229) (lf 133605092925651) (lf 3375457) (lf 103914386137229)) (node (lf 12684992653) (lf 8389369885) (lf 105565330604086) (lf 12684992653)) (node (lf 66524816023607) (lf 1135039063399170220) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 10134610055) (lf 12685107355) (lf 134156727894226) (lf 10134610055)) (node (lf 99516339658901) (lf 14027399305) (lf 3260709) (lf 99516339658901)) (node (lf 105563922071696) (lf 1761367) (lf 3482023) (lf 105563922071696)) (node (lf 106114751733905) (lf 1612345848116068390) (lf 138553901154406) (lf 106114751733905))) (node (node (lf 9597722763) (lf 106115557187741) (lf 1135043461982863572) (lf 9597722763)) (node (lf 819738705199775878) (lf 14832738507) (lf 3506487) (lf 819738705199775878)) (node (lf 11342766217) (lf 8120901719) (lf 85771570872336) (lf 11342766217)) (node (lf 1089971177462849682) (lf 136905372803273) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 112711552966797) (lf 1581239) (lf 1024115) (lf 112711552966797)) (node (lf 7969822186296669536392) (lf 663625) (lf 3342667) (lf 7969822186296669536392)) (node (lf 128654404575370) (lf 1117012018828214424) (lf 1277980) (lf 128654404575370)) (node (lf 1396146674501828630) (lf 129207784521898) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 3422724115) (lf 5839069255) (lf 139104597409980) (lf 3422724115)) (node (lf 8117414157133615939732) (lf 14430134419) (lf 3539297) (lf 8117414157133615939732)) (node (lf 166029477363750) (lf 14832738461) (lf 117660227125306) (lf 166029477363750)) (node (lf 66524816023577) (lf 1657386792259289136) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13355901063) (lf 12550824107) (lf 133605831098546) (lf 13355901063)) (node (lf 30238247673875) (lf 8560262142083443769480) (lf 3359023) (lf 30238247673875)) (node (lf 1482925) (lf 1540278906820018198) (lf 3342709) (lf 1482925)) (node (lf 864788446778294416) (lf 127558852591782) (lf 138554706460786) (lf 864788446778294416))) (node (node (lf 11476787339) (lf 139100906021037) (lf 2039929) (lf 11476787339)) (node (lf 84122774184073) (lf 15906513101) (lf 3440961) (lf 84122774184073)) (node (lf 15637815465) (lf 5973385241) (lf 131951059927056) (lf 15637815465)) (node (lf 12416622771) (lf 1117020816129196200) (lf 12416622771) (lf 12416622771))) (node (node (lf 139279) (lf 1441187618913386528) (lf 942139) (lf 139279)) (node (lf 10537361555) (lf 132505178579089) (lf 3293523) (lf 10537361555)) (node (lf 7315267629) (lf 14765670602) (lf 1572928) (lf 7315267629)) (node (lf 101717107957911) (lf 132507057873101) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 14161191059) (lf 127007083520135) (lf 3285391) (lf 14161191059)) (node (lf 35736342732825) (lf 6241820755) (lf 3342691) (lf 35736342732825)) (node (lf 1450033) (lf 193520221225040) (lf 136351925076026) (lf 1450033)) (node (lf 136901614297241) (lf 132506990739664) (lf 136901614297241) (lf 136901614297241))))) (node (node (node (node (lf 1204359) (lf 136902151184553) (lf 1990771) (lf 1204359)) (node (lf 14161240211) (lf 7047028745) (lf 3482023) (lf 14161240211)) (node (lf 4362346521) (lf 16443416787) (lf 3539303) (lf 4362346521)) (node (lf 4362477585) (lf 194621209395299) (lf 131954281152576) (lf 4362477585))) (node (node (lf 110511187370119) (lf 35738222026781) (lf 136905641320661) (lf 110511187370119)) (node (lf 100615582834835) (lf 15772246155) (lf 3162419) (lf 100615582834835)) (node (lf 127004935774343) (lf 118761685926038) (lf 3506553) (lf 127004935774343)) (node (lf 133602945179827) (lf 66528037642281) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7453250302387237781643) (lf 139101174472877) (lf 136905641238745) (lf 7453250302387237781643)) (node (lf 101715094446217) (lf 183623811153990) (lf 3178821) (lf 101715094446217)) (node (lf 7181131819) (lf 119311441764505) (lf 102264782405656) (lf 7181131819)) (node (lf 12416622741) (lf 130307900334251) (lf 12416622741) (lf 12416622741))) (node (node (lf 6493974569610265067656) (lf 696397) (lf 8389566525) (lf 6493974569610265067656)) (node (lf 12550627467) (lf 47834460741651) (lf 3490135) (lf 12550627467)) (node (lf 12685025453) (lf 1810525) (lf 1982578) (lf 12685025453)) (node (lf 66524279136309) (lf 139104396091597) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 10134560903) (lf 1531963) (lf 134706483716307) (lf 10134560903)) (node (lf 46731190542357) (lf 13490512009) (lf 3522841) (lf 46731190542357)) (node (lf 106113677893777) (lf 16443482325) (lf 3375473) (lf 106113677893777)) (node (lf 106114751766673) (lf 1892455) (lf 128658296356966) (lf 106114751766673))) (node (node (lf 900812294115631238) (lf 68723839311917) (lf 134706483601589) (lf 900812294115631238)) (node (lf 118209782161559) (lf 7315497035) (lf 3359031) (lf 118209782161559)) (node (lf 7046832169) (lf 5973401685) (lf 3244411) (lf 7046832169)) (node (lf 133602945163411) (lf 132506789404841) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 95118293082253) (lf 7084401006900703232156) (lf 136905573990584) (lf 95118293082253)) (node (lf 6789122479188201341064) (lf 1712209) (lf 3342661) (lf 6789122479188201341064)) (node (lf 129204227498123) (lf 136903762026649) (lf 128653061865496) (lf 129204227498123)) (node (lf 9002857885867424759956) (lf 129758144512170) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 7674638256168252850312) (lf 1745101) (lf 139104664395965) (lf 7674638256168252850312)) (node (lf 121508719730837) (lf 118211795902611) (lf 3440993) (lf 121508719730837)) (node (lf 15906349229) (lf 16980353237) (lf 126456051843126) (lf 15906349229)) (node (lf 66524279136297) (lf 1657386792527921232) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 11208351879) (lf 103916399648939) (lf 134156727894194) (lf 11208351879)) (node (lf 117108525703317) (lf 15638143177) (lf 3326245) (lf 117108525703317)) (node (lf 160532187676712) (lf 1540279456911474758) (lf 3506545) (lf 160532187676712)) (node (lf 132504104607913) (lf 1612345298024710182) (lf 133056611369066) (lf 132504104607913))) (node (node (lf 10403029131) (lf 103916399665309) (lf 1135043461982863540) (lf 10403029131)) (node (lf 963870385950048390) (lf 15906480331) (lf 3522871) (lf 963870385950048390)) (node (lf 15637749927) (lf 5973401625) (lf 1179664) (lf 15637749927)) (node (lf 1089973376620322962) (lf 136905372803241) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 918828891648401546) (lf 1532087) (lf 1024107) (lf 918828891648401546)) (node (lf 7969822190145161576584) (lf 925777) (lf 3359055) (lf 7969822190145161576584)) (node (lf 1417261) (lf 14832787659) (lf 126454307012636) (lf 1417261)) (node (lf 1396146674501730326) (lf 1941613) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 3422740499) (lf 6912925767) (lf 139104597278908) (lf 3422740499)) (node (lf 8117414157133615939724) (lf 133605092909203) (lf 3162467) (lf 8117414157133615939724)) (node (lf 166029477363726) (lf 16980353181) (lf 126456320278586) (lf 166029477363726)) (node (lf 101717107974297) (lf 132507057856721) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 13356032135) (lf 12550824091) (lf 2007157) (lf 13356032135)) (node (lf 30238247673863) (lf 1663051) (lf 3440943) (lf 30238247673863)) (node (lf 12081004712) (lf 119311441748167) (lf 3252619) (lf 12081004712)) (node (lf 1080969475564863656) (lf 127008761233574) (lf 1080969475564863656) (lf 1080969475564863656))) (node (node (lf 13624270987) (lf 139100906021021) (lf 1693419988130267224) (lf 13624270987)) (node (lf 101715094462613) (lf 14027432077) (lf 3473729) (lf 101715094462613)) (node (lf 15637881001) (lf 66526426865689) (lf 138548129792016) (lf 15637881001)) (node (lf 12685058227) (lf 1117024664621220008) (lf 12685058227) (lf 12685058227))) (node (node (lf 122891) (lf 1441187618644951072) (lf 876603) (lf 122891)) (node (lf 102814874558603) (lf 132505178546321) (lf 3342675) (lf 102814874558603)) (node (lf 11879686315) (lf 14765670554) (lf 1753174) (lf 11879686315)) (node (lf 12282290327) (lf 132507057873069) (lf 12282290327) (lf 12282290327))) (node (node (lf 10403111059) (lf 127008023044231) (lf 3293443) (lf 10403111059)) (node (lf 2214830105) (lf 7852433491) (lf 3359079) (lf 2214830105)) (node (lf 4362477613) (lf 193520221224992) (lf 138550948364346) (lf 4362477613)) (node (lf 106115288703129) (lf 132506990739632) (lf 106115288703129) (lf 106115288703129))))) (node (node (node (node (lf 1204363) (lf 136902151184537) (lf 7852679267) (lf 1204363)) (node (lf 14161436819) (lf 14027399367) (lf 3514795) (lf 14161436819)) (node (lf 4362346513) (lf 14295916693) (lf 3211625) (lf 4362346513)) (node (lf 7583834161) (lf 133606435250403) (lf 136352327729216) (lf 7583834161))) (node (node (lf 92919001391241) (lf 35738221977629) (lf 136905641320629) (lf 92919001391241)) (node (lf 118207768879251) (lf 128656552321162) (lf 3277107) (lf 118207768879251)) (node (lf 127005875298439) (lf 118761685827734) (lf 3539321) (lf 127005875298439)) (node (lf 102816485367955) (lf 13282160193960348811304) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 86321394720907) (lf 139101174472861) (lf 136905641238713) (lf 86321394720907)) (node (lf 119307280490633) (lf 183623811153934) (lf 3227973) (lf 119307280490633)) (node (lf 10994736881380184383498) (lf 136903762043081) (lf 105563317338136) (lf 10994736881380184383498)) (node (lf 16443187381) (lf 130307900137643) (lf 16443187381) (lf 16443187381))) (node (node (lf 7674566190327676371080) (lf 178126521466952) (lf 8389369917) (lf 7674566190327676371080)) (node (lf 837755303000948874) (lf 1522279351851835410) (lf 3539287) (lf 837755303000948874)) (node (lf 11879686285) (lf 8389369941) (lf 2031736) (lf 11879686285)) (node (lf 35737953558569) (lf 139104396091565) (lf 35737953558569) (lf 35737953558569)))) (node (node (node (lf 11208302727) (lf 12685107379) (lf 134706483585203) (lf 11208302727)) (node (lf 86321931657363) (lf 14564335817) (lf 3178789) (lf 86321931657363)) (node (lf 106113677861009) (lf 14832803989) (lf 3441009) (lf 106113677861009)) (node (lf 132504104607917) (lf 1612345848116297798) (lf 131956831289446) (lf 132504104607917))) (node (node (lf 2885804043) (lf 68723839311901) (lf 139104933028053) (lf 2885804043)) (node (lf 118209782145171) (lf 6241787981) (lf 3424567) (lf 118209782145171)) (node (lf 11879653543) (lf 66526426882133) (lf 3383707) (lf 11879653543)) (node (lf 133603213598867) (lf 136904835915977) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 112710479126669) (lf 9298010295745849426076) (lf 136904768684216) (lf 112710479126669)) (node (lf 7969714099905612644488) (lf 663629) (lf 3162443) (lf 7969714099905612644488)) (node (lf 129205167022219) (lf 136903761928345) (lf 131951596797976) (lf 129205167022219)) (node (lf 1499191) (lf 129758144315562) (lf 1499191) (lf 1499191))) (node (node (lf 7674638256168252833928) (lf 14228750536) (lf 139104127525053) (lf 7674638256168252833928)) (node (lf 6936696433977169445004) (lf 16309199059) (lf 3490145) (lf 6936696433977169445004)) (node (lf 15906218125) (lf 14832803997) (lf 136351656640566) (lf 15906218125)) (node (lf 66524279136281) (lf 1657386792527921200) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 13355835527) (lf 103916399648923) (lf 134156727763122) (lf 13355835527)) (node (lf 954862087519248530) (lf 14564270217) (lf 3162411) (lf 954862087519248530)) (node (lf 1417385) (lf 1540279456911474710) (lf 3539313) (lf 1417385)) (node (lf 132503030800529) (lf 127558852821190) (lf 136355146301546) (lf 132503030800529))) (node (node (lf 11476770955) (lf 139100906021045) (lf 1117027414004367540) (lf 11476770955)) (node (lf 84628054252200188107210772) (lf 13758980237) (lf 3350935) (lf 84628054252200188107210772)) (node (lf 12416589993) (lf 66526426882121) (lf 102264245534736) (lf 12416589993)) (node (lf 1482805) (lf 136904835670185) (lf 1482805) (lf 1482805))) (node (node (lf 918828892453707914) (lf 12886425782) (lf 1024059) (lf 918828892453707914)) (node (lf 7969822190145161560200) (lf 663569) (lf 3457359) (lf 7969822190145161560200)) (node (lf 4094009387) (lf 14832787611) (lf 1490998) (lf 4094009387)) (node (lf 1396146124410372118) (lf 13429788191944845393964) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 5570224147) (lf 127008023060679) (lf 139104060407996) (lf 5570224147)) (node (lf 8117414157133615890572) (lf 16309182611) (lf 3228003) (lf 8117414157133615890572)) (node (lf 166029477330958) (lf 139103053652125) (lf 128655343566906) (lf 166029477330958)) (node (lf 136901614297269) (lf 132507057856689) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 84122371432583) (lf 12550758555) (lf 68727597867061) (lf 84122371432583)) (node (lf 47832447000599) (lf 1486246156249423882) (lf 3457327) (lf 47832447000599)) (node (lf 1368103) (lf 118211661586583) (lf 3375481) (lf 1368103)) (node (lf 1080961228892078224) (lf 1908841) (lf 1080961228892078224) (lf 1080961228892078224))) (node (node (lf 11476885643) (lf 106115557138589) (lf 1693419988130267192) (lf 11476885643)) (node (lf 119307280507029) (lf 15906611405) (lf 3506497) (lf 119307280507029)) (node (lf 15637749897) (lf 5973286937) (lf 85772107743256) (lf 15637749897)) (node (lf 12148170901) (lf 1925227) (lf 12148170901) (lf 12148170901))) (node (node (lf 122887) (lf 12953559225) (lf 1702428836518248506) (lf 122887)) (node (lf 10537361547) (lf 131955422757064) (lf 3359063) (lf 10537361547)) (node (lf 12684992683) (lf 14765605018) (lf 1884262) (lf 12684992683)) (node (lf 828762948696850582) (lf 139104127639757) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 12013723795) (lf 117661167575174) (lf 3326211) (lf 12013723795)) (node (lf 2214830097) (lf 7852433429) (lf 3424615) (lf 2214830097)) (node (lf 7583703085) (lf 193520221159456) (lf 117660629778496) (lf 7583703085)) (node (lf 136902151184565) (lf 132506990543024) (lf 136902151184565) (lf 136902151184565))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14e60c481870a71 0x9ba2cec2d50589 0x14bc27e459f851e 0x168e29784b88b43) (w 0x974260c4890981 0x169e29185208b4b 0xa3c1a945a98976 0x16b61c383968b57)) (q (w 0x126a2d7c34904dd 0x148c27645b18a5e 0x16ce1c085218a42 0xe8421e45b58882) (w 0x16e6297851e8b6f 0x147a2ddc52f09d5 0x121428045bd8b42 0x126e2d1849a8b7f))) (q (q (w 0xef22d1c5b90959 0xac42cf45b9826a 0x170e297850c8b83 0xf2a2e2c12102e5) (w 0x16c428645c7881a 0x172e0c3825c8b93 0x5d22e6c0ab064d 0x220a2c559028a)) (q (w 0x14a425245cf835e 0x17460f581d0894b 0x60e0c183a507dd 0xe96143828f064d) (w 0x11ca2e9c1bb0361 0xfea2eac15f02c6 0x91c07a45d787b2 0x176e1a5844e8bb3)))) (q (q (q (w 0xf2a2eec423082d 0x13c427745df87b2 0xdfc2f1c4bf0bc3 0x135e28984d68bcb) (w 0x128426cc4f109b1 0x120e24184ae8a27 0xc82257c3450b5d 0x178c12d45af85e2)) (q (w 0x5dc242849e8bcf 0x14bc256449f897a 0x168e2d181d4895b 0x12e22f4c5a90881) (w 0x17b60ea85eb895a 0x1382243c4870965 0x14bc26f44e18a46 0x122624484a289bf))) (q (q (w 0x13aa251c37104dd 0x11ec25345ef89be 0x99a23dc4930346 0x120424a4493898a) (w 0x108c2264481822a 0x129e1798324892b 0xf322f8c4230829 0x127c12d45f3870e)) (q (w 0x14be29784d48beb 0x108c22445f789d6 0x17ee1f283fe8bf3 0x25a271c5bf09c5) (w 0x7260e4830f01da 0x115c2b281ab0ab1 0x15522fec56908a6 0x3c22ffc575044a))))) (q (q (q (q (w 0xbb4192460186e6 0x4d42004603868a 0xa441dd4605825e 0x1002303c3ff07fa) (w 0x1442304c28f052a 0x5b41e7460b890a 0xaec1f5460d82be 0x18460c2825c8c1f)) (q (w 0xc8a2e4c5c907dd 0xba4137432385d2 0x185609e829a8c27 0x4247852908f1) (w 0xa5c0164479822a 0x186618183788c2f 0x186e0f481eb0aa1 0xe5230ec1ef0881))) (q (q (w 0x121425843958242 0xec01e83d28c3f 0x18861ec83cc8077 0x12f226ac5c309a9) (w 0x11d2242c511090a 0x11c2288c41d0446 0x7ac2ad45c387b2 0x128e1b684a28c47)) (q (w 0xbcc1b1462586b6 0x17ac0e9462781c6 0x18ae071835c8c53 0x18b623b81cb08e1) (w 0xfea280c61f0a01 0xc3423b461f8756 0x18c61cf838e8c5f 0x161a267c529099d)))) (q (q (q (w 0xbc41b1463383de 0x13fe29184fe8c6b 0x10fa291c5c902ed 0x7419445a38b46) (w 0xc2413745c98032 0xffc09d83ba8c6f 0xc2c13743bb87f6 0x18ee15a82a68c73)) (q (w 0x75231ec041054d 0xee2280c3930a02 0x18fe224844d027a 0x190623681cb0871) (w 0x190e024824301dd 0xd6a322c30b08e1 0x179c1be46478602 0x145627885148c93))) (q (q (w 0xd7a325c2f10649 0x1732326c3710542 0xcd41be45cd895e 0x112409e844c8c9f) (w 0xca414483248ca3 0x19562f5825c8ca7 0x102423dc47b0229 0xacc1ae46578372)) (q (w 0xa1c1cd465986c6 0x18f41ad465b8522 0x17a412c463d86ba 0x19760ca83fc8bd3) (w 0x17be18c85ef0701 0xe841a085b30885 0x197e1ef83ca8b67 0xf4a277c51509dd)))))) (q (q (q (q (q (w 0x121c2724515854a 0x198616a83ec890f 0x4aa331c3ad0731 0x1334133412b825e) (w 0x199600f80cc899b 0x4741f581250cc5 0x139627884e4824b 0xc82331c14f0b9d)) (q (w 0x130c25a46678502 0xc8400d8324896b 0x167426a83ec8cd3 0x19a433344d585aa) (w 0x19ae16a83f08ccf 0x19b615f82b506b5 0x99c27a85290989 0x13d6177826e898b))) (q (q (w 0x19be27684e1062d 0xec41cc8131089d 0x19ce0ec84148ce3 0x19d61d881230731) (w 0x9fa263c4c704cd 0x19de1cb8399003a 0x16e61cb85b90739 0xf3a33cc42308e1)) (q (w 0x19e233dc143053a 0x132c133467d8946 0x19fe150835a8997 0x104c20d81c10871) (w 0x1a0e290843c8d03 0x1a1616385f706fd 0xd8a343c34d0899 0x254188468981ca)))) (q (q (q (w 0x1a2e1b684708623 0xd6a27ec5bb09f9 0x9d42ce45bb8572 0x1a3e150826e8d1b) (w 0x972348c3a907f5 0xc34320469383d2 0x180e05386028c83 0x223ec47d0001)) (q (w 0x123c08a400188fe 0x456248811488ff 0x117a133c4c904cd 0x13c4245445f8a5a) (w 0x1236261848c8917 0x452247c529092d 0x147427b41158a56 0x125e28e84c68923))) (q (q (w 0x136a133c50b04cd 0x13a423e44c389d2 0x131e27484ca88fb 0x2255c4b70955) (w 0x138c1c74001896e 0x49e09381b0896f 0xffa0edc1db0ba5 0xc1420d44c9857e)) (q (w 0x8b424044cb882a 0x136e30583f0845b 0x110a271c00109f5 0xe7c274c25d0b52) (w 0x13c61ff83fb02f6 0x11d227bc4c104b1 0x58c1f544fb860a 0x27c18b450b87a6))))) (q (q (q (q (w 0x96428884408a3b 0x141c1d345298a3e 0x10bc2384115822a 0x97424283f2874f) (w 0x14ae0e584768a0f 0xca2296c1cb086d 0x14b423b45a9802e 0x404324452d88e2)) (q (w 0x191618486448d2b 0x41412c46978a5a 0x1a6e1d583968d33 0x1a76145828707f5) (w 0x1a7e1ff829107f9 0xf2a261c4c309f1 0xbac20946a1870e 0x10ac20a46a38852))) (q (q (w 0xc400580008d4b 0x1374005c2c9058a 0xc5418c807705ce 0x1376152835e80ef) (w 0xa841e546a781be 0x472355c3db0d53 0xc414f46ad847e 0x19a018c2c9058a)) (q (w 0x11a41fd429f856e 0x1ac62f1837c8d5f 0x7741cd46b384b2 0x77613b83ab0ca6) (w 0x137235ac0df0c69 0x2c26944dd81ca 0xe7414583988017 0x1ade109847689a7)))) (q (q (q (w 0x54a337c66f06f9 0xfea35cc1630086 0x171c2e146bb859a 0x26419445c787b2) (w 0x9f419346bd84e2 0x1b0634e83208d7f 0x1b0e14782950bad 0x1b02204c40903a5)) (q (w 0x222360c3d90d86 0x21417c46c5811e 0x1e404b46c786be 0x96203cc0d501ae) (w 0xdbc13745118a22 0x133c249436f86e6 0x7409444938062 0x112a267c399072e))) (q (q (w 0xecc13746c983c2 0xd1c1a1826e8d97 0xd3c1a6826e8687 0xc2415c859e8d9b) (w 0x1b1e363835a8b3f 0x18361f0860d08ed 0x113a367c3df04dd 0x36c1ae46d1840e)) (q (w 0x1b5612384768da7 0x1b5e21881f70895 0x11da32fc2a10cbd 0x11d236cc3e10476) (w 0x1ada36dc431046e 0x11da36ec64d07be 0x7e422746df8496 0xff409b844e8dc3))))))) (q (q (q (q (q (q (w 0x352371c3d9076a 0x66a372c209004e 0xb3420046e782ba 0x1bae33884ce8dd3) (w 0x100a376c2f70835 0x5b423a46ef8322 0x1bce277837e8de3 0x19e227bc22309ed)) (q (w 0x19b41a146f586e2 0xae413746f785e2 0x109c0d484168df3 0xd0c37b86f48df7) (w 0x131626283848deb 0x11ca37bc04d00c9 0xc05946fd87ce 0x1c060b181508dff))) (q (q (w 0x18fe135842f0c7d 0x9ba28ec3350a39 0xd7a1d3c4a3074e 0x244044470386de) (w 0x1486290837c8113 0xd72382c2b30c6d 0x2bc19247078106 0x1094209470985ea)) (q (w 0xbdc07183628e17 0x1c3e17784128e1b 0xf64361864504dd 0x16962d284f28c8b) (w 0x6c2361c1370801 0xeb432e4711837a 0x106410b835c8cbb 0x85e21482ef08ea)))) (q (q (q (w 0xfb4389c4ef0701 0x1b4e17b86d28e2b 0x16e61cb82950b71 0x14b2341c6830701) (w 0x113a296c26d07ca 0x112238bc3b10412 0x10ac23a47198b3e 0x1c7621584728e37)) (q (w 0x1c7e13782bf07f5 0x15ba15bc2b700a9 0x60423f456f83e6 0xb6c2fd472182fa) (w 0xc2c18084128bf7 0x11d2392c3870e47 0xe842744727837a 0x16f41c944e9830e))) (q (q (w 0x5a423b45bd8886 0x169c2db472982ca 0x1a841c3850a8b6f 0x1cae14a826e8a17) (w 0x1cb60d484270829 0xfb2397c16507fd 0x136416882c5055a 0xab62d0850d0a06)) (q (w 0xd72168c0ff0aa5 0x11bc11047318946 0x1cd60e081b28e67 0xd7239bc2b105c1) (w 0x97239cc26f0612 0x1fc00445ed8bda 0xd7c18186f88e77 0xa2414046f986c6))))) (q (q (q (q (w 0x106a140c329064a 0x70420d473d85e2 0x11e239fc2f10826 0x6c420d447982ae) (w 0x1ce239fc2f10e7e 0x7a42f647398cb2 0xe7409a81288bdb 0x1c041e54741872e)) (q (w 0x194c39c470187a6 0x9dc1374743864a 0x11fe247847e8e8b 0x5ca247c1870d25) (w 0xa2c193449b8936 0x12b40e84693852a 0x5c1ce47478972 0x9dc39c4015802a))) (q (q (w 0xc9a39cc329064a 0xdd41af474984ee 0xdb427d87308e97 0x18c422444fb84d6) (w 0xf341f0811c8c63 0x19442e981bb0436 0xd5423a474d889a 0x105410d820f07a6)) (q (w 0x112a3a7c4230826 0x1d3c395c5d30e56 0x105420980870e9a 0x8540d8474d8846) (w 0x11cc15981bd07a2 0x11ca0dec3df08e2 0x6ec08e83e10476 0x85622686510ba6)))) (q (q (q (w 0x6f410a87230e99 0x108c20a8413010e 0x4dc20083ea837b 0xa54225820b022e) (w 0xf4c366826f0b82 0x86c3968251079a 0x104c04381bd0e56 0xf4a10ac723082a)) (q (w 0x9fa1e8c3cd056a 0x5440018741063a 0x46413483db0772 0xf4410d81b10236) (w 0x174c22586a9010e 0x21c10a83d10436 0x14d210ac4150826 0xb641f946a980b6))) (q (q (w 0x1c5616a87148e57 0xf323a6c36b06f9 0xf4427a474f87ba 0x6ec08e85d30296) (w 0x21c10a8651089a 0x135227ac4150826 0x15742b1855f04ea 0xebc17883d5053a)) (q (w 0xe7c1e983cd09ea 0x4742e9814b0e9e 0x1124328844d0376 0x10542098087042a) (w 0x13561788412842b 0xe7227ac5210881 0x9d42bf4521870e 0x16841c8457f8b02)))))) (q (q (q (q (q (w 0x18be31784368ea3 0x11c23a9c025019d 0xf841e646f18de2 0x10d631784348eab) (w 0xff2028c05100dd 0xbd4140462f87b2 0xd8c32c82a68eaf 0x7fc102811c8eb3)) (q (w 0x1d7621184728eb7 0x1d7e19286690165 0x4723b0c3cf0ac1 0x128c23b476382c6) (w 0x1d9e09b83fc8ecb 0x4723b4c2d506fd 0x1db60c8876b832e 0x43c3b7c029019d))) (q (q (w 0xf6429585c28ee3 0x1cbe1f3872e8a57 0xb1c14e83c10ec1 0x13ac244852f02ea) (w 0x574354837f09e6 0x154c07f869f02f6 0xf9c23b836506ea 0x1d8616e8535059a)) (q (w 0xf9c3b081650d3d 0x1dce22e85608ec3 0xb8439b82b90c1a 0x1d843b2823b0ab2) (w 0x104073460d87ce 0x180c1ad873101cf 0xccc1a0855d0a82 0x159c1fe839f0d06)))) (q (q (q (w 0xdb42388305083a 0xb6c1378101074e 0x9142a9855b0c1a 0x1d9411d824b02ca) (w 0xc161f382cd0ec2 0xe9e218823708e5 0x1b6c20083b30945 0xfd61fa871888e3)) (q (w 0x156c08285a506f9 0x1b340f081ff0a82 0x10c4224844b0656 0x5ec1fb85a586ca) (w 0xe9c15f83f508e2 0x1d9a1fac4310db6 0xed4328844f08d2 0x167c1da86c288e3))) (q (q (w 0x180c357844a8c07 0x11c61da84710b3e 0x12fc2f086e90701 0x156c2a0810504b2) (w 0x81410481370446 0xed4225847503c2 0x11642b046038656 0x1abe2b283d90c1b)) (q (w 0x12fc2f086bb0701 0x96c0bd83fc8d77 0x8f42a981010d76 0xcac35784770446) (w 0x11c43018423076a 0x180c128855a8c07 0x1abe22c85648c07 0x1b8c32885610846))))) (q (q (q (q (w 0xfd61fa811d0c06 0x108c301c45b0ac9 0x1aee32883f50ab2 0x11d2361c4310891) (w 0x10c40e186e38946 0x10c4361844d0766 0x1dca35dc6bb023a 0xecc25184450b86)) (q (w 0x1b0e35d83f50ab2 0xf94200817b0b49 0x16962cf83fb0b3e 0x1aec2d284710239) (w 0x175c3b944718d86 0x179c1c045a58ab2 0xcac3b28223020e 0x14d42ad828f059a))) (q (q (w 0x5ec3b6819507f2 0x1b2412c43f98b4a 0x4141c084f30982 0x156c102844a8bcf) (w 0x10bc23a82230bce 0xf94366826f0a82 0xb3419583f907fa 0xfd408e85a5051e)) (q (w 0xfd623886c30d76 0x10c423a81c30895 0xfd6361847107ea 0x11d21fcc2dd04dd) (w 0x19cc10a42498492 0xa242d64471870e 0x1c38045a5852a 0x4742f3c1230362)))) (q (q (q (w 0x104c20d84270cc6 0x179c1cc4673870e 0x58c331811d075a 0xe1c35083d30a16) (w 0x1aee39c827e8bcf 0x1aea361c04302a1 0x1b0c08b84cf0516 0x21c0d6808300fe)) (q (w 0x6c2364c387000a 0x104c21684290bfa 0x9ec150826f05de 0x10c1c386c90012) (w 0xbd400445fd8436 0xbdc00446c984fa 0x106c265868f04f6 0x17f61c380430bfa))) (q (q (w 0xbdc374c2a50011 0x1ce628981768e33 0x94435485390596 0xec01c81b100d2) (w 0x22165c29d000e 0x4bc09182cb0e0e 0xf842348563023a 0x106c34081c107b2)) (q (w 0x134c08f87190826 0x9ac143827b051a 0xe1c2fe83cd04e2 0x20c03f86ba8247) (w 0x1d3c1de42cb800a 0x9f40928677022e 0x10b421482cb0012 0xf3415282ef0826)))))))) (q (q (q (q (q (q (q (w 0xf44091826f0996 0x179a091c3870bfa 0xbac3518413085a 0xb2e1c3826d0996) (w 0x1b2416586cf0d01 0x48c350838704fa 0x10b421481248597 0x49613682ef0826)) (q (w 0x13441978337092d 0x14bc26f8031062a 0x14d416c83ed0a1a 0x1a0409d82e300d2) (w 0xaec1ef8563077a 0x9bc15486ab0586 0xe7c00a8011024a 0xefc2ae867704fe))) (q (q (w 0x58c1ea856704e2 0xe1c09183d30d42 0x18d401f82ca824b 0xe1c09183d3024a) (w 0x1aa40bd8068824b 0xb220bcc17902e6 0x1a429a86a905ae 0xaa622b856884ff)) (q (w 0x133c0d284150856 0x136413f812f023a 0xdc2ac81790942 0x58c138803b029e) (w 0x48c1e981430d42 0x47c146828b050e 0xb2e1c3812509a6 0x1a04041846906c1)))) (q (q (q (w 0x2417b84130836 0x494135827b0596 0x48e1c381230d42 0xf4c0b186710239) (w 0xa2413d87190d42 0x4960918427070e 0xf4435083b10ec5 0x494137868f0cee)) (q (w 0x109c21283870d92 0x7433941258246 0x58c08e83b10732 0xa8409183870d42) (w 0x109c212826f07a2 0x156200ec3870246 0x9ec2e782cb88ae 0xe1c092841b003a))) (q (q (w 0x69410a401d8ad2 0x1a3a092c387082a 0x76422687010e4a 0x104c20a80870362) (w 0x6ac10a42d9870e 0x2413d812505b2 0x742098415010e 0x17ca00ec123070e)) (q (w 0x19d408e83e10baa 0x108c0de8415034a 0x53428a4125870e 0xe1c0918125003a) (w 0x48c0d28675023a 0xebc375427b870e 0x198c1e8826f0512 0xe1c21284270362))))) (q (q (q (q (w 0x49400e80070006 0x9ec10a827b0246 0x5e213dc123070e 0x4bc099827f0a26) (w 0x58c01b811d0c1e 0xf4a01bc11f0286 0x49400e80030e32 0xe1c13d841b0246)) (q (w 0xec13880368267 0xec41cc80430d42 0x74099814d023a 0x9ec20a8427024a) (w 0x19c201bc3870246 0xdc1ed826f0c12 0x4741d88399025e 0x4cc021814d0d42))) (q (q (w 0x9ec20a84cb084e 0xe1c0918125003a 0xf6c1d5826e803b 0xef4134850a806f) (w 0x109c091c42b006e 0x4740d284150996 0x10c0a686a10e82 0xe1c1ce81350006)) (q (w 0x542097c01d0b5a 0x6a40a841338e5a 0x10b40914179882a 0xf1c08e813302f2) (w 0xe1c1ce813502c6 0x48e097801d0b5a 0x5ca13dc25502a1 0x1d40d184a50e42)))) (q (q (q (w 0x122425a81d503a2 0x156c0f5843f0a4e 0x10140a8820d04a2 0x50c08f85ad073e) (w 0x155c2b3841d036e 0x46c099817904f6 0xe1c00e839d025e 0x49e09380088267)) (q (w 0xebc3474179810e 0x5e420a84cb0872 0x52c09186a1025e 0x4d4099811d08c2) (w 0x742d68387073a 0x140d6874082f3 0x1bb4093c39d024e 0x4cc08e814b025e))) (q (q (w 0x16b41c3839d026a 0xc141ff427b803a 0x16c4286872a84ff 0x1a429a818902e6) (w 0xa4414c8009002a 0x9fc2b183bd04f6 0x106c0bc85690846 0x5840a58127082a)) (q (w 0x48c099811d02ba 0x47c1cf8143025e 0x16b41c3839d026a 0x146c2104123803a) (w 0x10fc0bf8481067a 0x147c1f781830886 0x74425884ad0c16 0x64069854103de)))))) (q (q (q (q (q (w 0x155c1ce811f0e82 0x6840d281bb037e 0xa640db842b082a 0x158c1de85b9023a) (w 0x4941ec83e10ace 0x4d41cf840508c2 0xf5400e85ad073a 0x4961c38123079a)) (q (w 0x14d435481890a45 0xe7c093803b00d2 0x741ce811f0b5a 0xe1c09183cd07aa) (w 0x7940f6847e8077 0x5dc0e8802f028e 0x145c24484b502e6 0x1a429a818907de))) (q (q (w 0x6ac2ab8741002a 0x10540d0803b041a 0x9ac14882990872 0xe7c1df8567077a) (w 0x16b41ce8135023e 0x46c2b183d5003a 0xfac0b7816902aa 0x48c1e6812507a2)) (q (w 0x10943874015870e 0x16b400a83af04de 0xe1c09183d1003a 0x474216870e802b) (w 0x4d400a874f006e 0xf3400e85ad073a 0x156200ac3870246 0xcd42a8401d8552)))) (q (q (q (w 0xd042a440378666 0x48e1a085408077 0xde01b803b0b15 0xee190828b0ccd) (w 0x11dc01a82c300a9 0x158201ac0f301ee 0x5140ba82c70cf6 0x15629a86a905ae)) (q (w 0x14d2092c0150ac9 0x10ac1244127820e 0x4ce1ef8476825f 0xf6c0a2c2a1079d) (w 0x5be37983f282c3 0xe020bcc09301ad 0xaec31c417f85aa 0xa3c2cf876508ea))) (q (q (w 0x9a413683508307 0x6ae01c82b68313 0x1a2a093c1270ab5 0xdb410b42498852) (w 0x1840018062842f 0x18e1b886dc80c3 0x10520b1c16307d1 0x16a213dc4cb0872)) (q (w 0xb5c29e427f8026 0xb0e13a8392856f 0xf2a16cc2750b25 0x112a182c3cd0d86) (w 0xe842b341cb8396 0xcde03e80b2865f 0xcf61f384350df9 0xd7a1b0c2f10cd1))))) (q (q (q (q (w 0xa94344439381c2 0xe7621a84728733 0xc9419482890c6d 0x10bc184844c877b) (w 0xfae03e800887d3 0x158203bc27500ed 0x114c22a8565002a 0x7dc0fc811c802b)) (q (w 0xfc021863487db 0x112c23583fc885b 0x113c0c18400886b 0x125e0ca83b508d7) (w 0x10bc13783e50ec9 0xf941f4826e894b 0xecc252847308ea 0xfdc22543e988d6))) (q (q (w 0x4721fbc3e908e6 0x63c24b83f70862 0x91408e43e987d2 0x11ae1f483f78482) (w 0x10d224bc4230895 0xfa42358195076a 0x7fc1f3811c87d3 0xfa221ac3e9040a)) (q (w 0x11642bb446b8eb6 0x111c1fe44a588b6 0x9140c783e908e6 0x14021f4c43508d6) (w 0x3f429844358242 0xbc43a140ff81fe 0xa2c14a85ae888f 0xa1c14785ae8517)))) (q (q (q (w 0x5cc017847888d7 0x101c1c8447982ee 0x52c3aa4391887e 0x132e0c3825a880f) (w 0x672255c4ab0a35 0x4e40ce44cf826e 0x123a035c06b00ce 0xb2209cc1e90c52)) (q (w 0x130434c419d84ea 0x131e1b384c689a3 0x51a114c2290459 0xd9c266402f805e) (w 0xbc0bb422d86d2 0xda4263402f82e6 0x7b40f2848086cf 0x7b617b862a83cb))) (q (q (w 0x131e21381ff0899 0x2d2269c3ad0c5d 0x1a7c2514501811e 0xc2c23a450b88de) (w 0x144e21184748617 0xffc30482bf04dd 0x146e1f2826e8a2b 0x187a291c3870379)) (q (w 0x146421045318cb6 0x14e61ec83fe8a33 0x6c228ac3090a29 0xf3a209c41305ee) (w 0xfe20b4c15d02d2 0x70c23942db85b6 0x16c16343f9838e 0xe1c0d286a480b7))))))) (q (q (q (q (q (q (w 0x152616e861e834b 0x15462c4845d0ae5 0x15ce1d582dd0801 0xe6a2c4c3650ed1) (w 0xe6a2c5c3510512 0xf8c1e745a984e2 0x16b613a839487c7 0x103e20784110429)) (q (w 0x9bc2dcc3b7089d 0xcc416985ee8bcf 0x52c1f1427384e6 0x17f614c802c87c7) (w 0x14ee16b82d50a75 0x112c184829506a1 0x15bc2a1460b889a 0x18cc2a345438c36))) (q (q (w 0x47c2d4456f8c36 0x183e04f85408b53 0x13aa30dc14b0e9d 0xf1c31d461f8ea2) (w 0x61c33543c78086 0x18cc27787688c67 0x1da427786608c6f 0x5be16a816e89df)) (q (w 0x18e63b485e30b95 0x18ee09087390339 0x118e23384630bd1 0x14aa233c0930199) (w 0xeb420045e986ca 0xf84125875c875b 0x199e04980d08cc7 0x5c2335c04700cd)))) (q (q (q (w 0x5c6026814b07ba 0x14ca163c3c1058d 0x1132083c101020e 0x1da1e0c201084e) (w 0xb0a338c52f09be 0x82408e42c38242 0x18fc2f346738402 0x112e213844a8bcf)) (q (w 0x165231fc15d0239 0x1296252857908ba 0x165a2cac2450679 0x15622bdc57b08ba) (w 0x5d22cbc56108ba 0x13ac244852f058e 0x115c2bb42c789e6 0x117422a857c8aef))) (q (q (w 0x158422a85688ceb 0xb4616885348cef 0x166e22d84570b35 0x166c2be84530af1) (w 0x153c08285848af3 0x166e08285408afb 0x3f62a080fd0aa5 0x163a32ec3d90cb9)) (q (w 0x1abc2b0467b84ea 0x14fc08185328d13 0x63413140ff81fe 0x19d42bb4103821a) (w 0x1c8c1db8350821b 0x16521a8c497092a 0xf6418245338236 0x19d40868598860b))))) (q (q (q (q (w 0x15d422e858c821b 0x15de39186808a7f 0x1ab2081c2430205 0xb542b1458d8486) (w 0x11c06f80ee8b2b 0x14ce1f485328b33 0xcf20b8c19102e1 0x8e40b8433d8236)) (q (w 0x19d613a855e82e3 0x1512340c2750ae9 0x1d622a2c54d08ba 0xccc2db454d8102) (w 0x1a2e178835a8b6f 0x17ba301c6030ab1 0x129a347c27505aa 0xb540ce40af815e))) (q (q (w 0x166e2cd855a833b 0x722bcc2550af1 0x7cc2a0469984aa 0x13a62af81f389d2) (w 0x13a212dc49b04b5 0x126e129855b0246 0xd7c17183650cdd 0xccc34744e986c6)) (q (w 0xccc27482a50a7e 0x26424d80ad0aba 0x1c4c1f9449b84aa 0xe840c382d50a7f) (w 0xd7c1b2816e8cdf 0xc9417884a5054a 0x19bc19583330aba 0x19220b7c1870742)))) (q (q (q (w 0x17fe1b283750bfe 0x126c2ad816f0abd 0x160a0b7c25504a6 0xa942cb449b88ba) (w 0x4042a9837506be 0x1a64129816f0ab6 0x94c2ad416f84aa 0x23c08480cc8b07)) (q (w 0x157405780088d1f 0x1a86337832b0666 0xcac19987090ab9 0x164417b835d0bfe) (w 0x1a842ba800908b6 0x61c0b782550d32 0xdd436945918b06 0x40400485530c06))) (q (q (w 0x1a640b785830b22 0xc942ae416f84aa 0x156a2c1c32b0666 0x16462af82530cde) (w 0x1292056c0ad0a81 0xc94178838b07a6 0xccc1a0855d015a 0x10401f85910656)) (q (w 0x157a056c25502de 0x21400445918cde 0x2b42c883eb0b06 0x2b6129816f0ab6) (w 0x2b408080df0aa5 0x160e129816f0ab6 0x160c00480db0aa5 0x5bc2ad80ad0202)))))) (q (q (q (q (q (w 0x9d418a40ad84a6 0x2b6056856282df 0x105a2c1c0270239 0x4042a9459185d6) (w 0xdd41ae45ff8ab6 0x34430b80cc8cdf 0x37c06d800881a3 0x2b605685668c2f)) (q (w 0xc14310815f0679 0x4d409e81de8d33 0x4d61ec862f0c0e 0xc12095c1df0256) (w 0x142a09ec62102be 0x88c1b2864902f6 0x2bc374836283bf 0x2be19583330aba))) (q (q (w 0x156a0e0c1c10e4d 0x1a6425241df83be 0x15e41c580ad04aa 0x15e616e83fa894b) (w 0x66a317c2550b2d 0x46c1cf86070af2 0x10e421e826f0232 0x105c1e1841d061a)) (q (w 0x13b40d685a70836 0xd94152837d0012 0xd7432c8363015e 0x1294056862f04a6) (w 0xb6422b86808337 0x13ac26f831505b3 0xccc1af836506fa 0xbc4004855d054a)))) (q (q (q (w 0x9540cd82e305ee 0x1520cdc62f094a 0x14bc239842b0eda 0x13ac0ef817b0912) (w 0x128c1be869f09e6 0x94c1ae80af06ca 0x12940cd825507b2 0x93202ac0ad0c5e)) (q (w 0x534095847307f2 0xdd404c840d0822 0x171c27483cb079e 0x242ae82a50666) (w 0x95402a82f705e2 0x1294317819b07b2 0x106a02ac0ad04a6 0x72057c083010a))) (q (q (w 0x10401f83cf07b2 0x2b402a82550012 0xd640b4414d8c5e 0x4d409b811d0e52) (w 0x105c00e842b0256 0x20c03e808501c6 0x18bc02a80ad029a 0x9543014055894a)) (q (w 0x74152874a80fb 0x1b12042c5ff0b2e 0x2417b81ad014a 0x166c03e8255010a) (w 0x185c12980550bfe 0x15602a82530bfe 0x164203ec1f30ac5 0xa8c1ad40858852))))) (q (q (q (q (w 0x172c0c3849e814b 0x4d6179862a8257 0xfba052c0a50c79 0xa941ad414d830e) (w 0x15720d6c63d0337 0x3c09441df8c1e 0xeac1cd829b0c0a 0x1b40b38056801f)) (q (w 0x1d142d7416780ce 0xa1e143832083e7 0xc9a14dc56f0ad5 0x5da009c0170026) (w 0x16c29e40178b52 0xf7408e405b856e 0xade20083ff076a 0x5a41e5c2b90991))) (q (q (w 0xed437042b38566 0x76e03f81da87df 0xfea200c2790b99 0x29c06742b98572) (w 0xf6434f4411811e 0x11c62118470887b 0x127e0d885d302f1 0x154a252c2d50af9)) (q (w 0x3ee2ad854101f6 0x1d92264c3830c3d 0xed41fd44e987b2 0x77e0ef85568a7b) (w 0x174a25bc4b70629 0xcfc266456b83b2 0x71c105433b8676 0xcfe13882c8838f)))) (q (q (q (w 0x9ba266c5e30701 0x167c037456f856a 0xaec1e74579819e 0x3c4063806e8afb) (w 0x133616a84cc818f 0x172a294c4b90a51 0x17dc16444cd899a 0x108425581a28b23)) (q (w 0x12ae11784ca8843 0x142a2a6c0e30a99 0x5ac037450b82ca 0xfd42b345a982ca) (w 0xa6e2a1829a8b8f 0x112204bc097019d 0xf9c36f403b8076 0x35400c85008a87))) (q (q (w 0x9c2ed814101ae 0xed41f781970412 0xfbe0c385068283 0x25a280c1e10c71) (w 0x72a04bc26b051e 0x7fc22541cb8386 0x11240e3844e83ff 0x21e04381b2838f)) (q (w 0x114208ac12d0229 0x44c04b412d8d9a 0x182428d40978526 0x105c09b830107fa) (w 0x108c1da84970bf2 0xa4e15083928227 0x994172800b0061 0x14bc26f8671062a))))))))) (q (q (q (q (q (q (q (q (w 0x9d41c084eb08ba 0xd6c073835c8017 0x45c1f386068063 0x5ce0c3817281cf) (w 0x15a132c4850c65 0x73c12b40338066 0xa7e158829e85cb 0x1dba132c2650995)) (q (w 0x4ec2eb444b8212 0x1ec06944518a72 0x8242ed82f90102 0x9ac134802b0d9a) (w 0x9a4200407b876e 0x7ac32a85d08103 0xede06c80ee81a7 0x10d2200c2d50b65))) (q (q (w 0xf7c09644358742 0x4b610083a70862 0xe4628285270721 0xe3a218c10f00dd) (w 0xb2416982cf098a 0xd8a242c4d70b7e 0x1452262c35f0c32 0xac42be45078b3e)) (q (w 0x158c0c3855a8a2b 0x149e38a85628a37 0x15d62ba84570b25 0x15f619a809f0631) (w 0x14b22c9c0830011 0xccc1be452d86e2 0x172a2e9c3650b67 0x10bc37145db8e8e)))) (q (q (q (w 0xccc1c045f784d6 0x9ac17487308c0f 0x183e35c82208c13 0x157224dc49b0ae1) (w 0xad423b46198666 0x10a41778416856b 0x18ae33785fe8c3f 0x18ce0c9820304c5)) (q (w 0xdd423b860f06bd 0x17fa307c23d01c2 0x183e2cb860f04a2 0x165a083c1070ab5) (w 0x183c33b464984a2 0x43e08786328c1f 0x5022a6c0070a99 0x10ec02a41418212))) (q (q (w 0x18ce1a5836080ab 0x43232ac32b02fd 0x7f408e468184a2 0xa742ce46998406) (w 0xbfc03984208b3b 0x187405b81d30372 0x123419c809f03de 0x137c28f84e7096a)) (q (w 0x6e619984f480e7 0xbfe11d82370239 0xd5c15f81630441 0xea417f84750eba) (w 0x108c2fc86510712 0x165c33b86890be2 0x11d415f875c8673 0xec41d782ff04de))))) (q (q (q (q (w 0xc09443b18846 0xa240a981130736 0x88413785d502c6 0x11d43ae8357057e) (w 0xc041d884230c5e 0x165c2f883890672 0x162a089c6890cee 0x44c17f81310412)) (q (w 0xe2418083b1092e 0x1a242b385f10672 0x44e2cb83130cee 0x1ada098c2690c79) (w 0x9bc2cb835d0cda 0x159a0a9c4170852 0x44c33b81638bba 0xd940dc41138d12))) (q (q (w 0x1a240a986768513 0xc06311855682a7 0xa220a9c13102a5 0x105c20e81530602) (w 0x1924307862f0d12 0x8ac08a41538226 0x96412e8443044e 0x13cc27684c10b4e)) (q (w 0x154c19985b30c72 0xa0c1ba83650ab6 0x178c2d94115871a 0xa22113c55b04b2) (w 0x4541c48415083a 0x44c324860f0d12 0x192431783010cee 0x19dc1b8826f0226)))) (q (q (q (w 0x456344815305de 0x13cc2da84c10a21 0x156c2b1817f05aa 0x103417f84748457) (w 0xeac2b98397032e 0xb6c27883e504de 0x13cc27b84748507 0xb5c2da8381083a)) (q (w 0x19d411582830a6a 0x14a426f831504e2 0xccc2ad82ef05c6 0x165c32486770c1e) (w 0x45434481530226 0x44c324862f0602 0x4562f585d08227 0x1cc431282a307d5))) (q (q (w 0xc941c4827703e6 0xbc439e83610b5e 0x44c2ae8677010a 0x11b41ae41538d12) (w 0x15bc23b422b8426 0xbc4042868b0262 0x19dc34481130aba 0x12bc14d84f48263)) (q (w 0x8ac098836506e2 0x10ec33b860f04a2 0x105c20e81530656 0x18bc089855d05e2) (w 0x58a098c5970d12 0x19dc089855d05e2 0x1c6a098c1310d12 0xb641c741538482)))))) (q (q (q (q (q (w 0x6bc20d41638b42 0x3d42ff41af85ea 0xc042b3428381f2 0x151c20085848513) (w 0x159a151c5810b0e 0x19e203ec55f00fa 0x1a3a0b6c51302da 0x12bc20842f5814e)) (q (w 0x7ac25685288627 0x121c18d43398ba2 0xa74346438d83ae 0x9740bd85068763) (w 0x41432784f30982 0xd1c24d85450aa2 0x17e40f08645069e 0xd94301849707d2))) (q (q (w 0x41600e83b304d2 0x9a6184859f0e3d 0x10941bc82bf0571 0x180c134844906de) (w 0x9bc159811c84d3 0x4343018425084e 0x95a15cc269076a 0xf2c159826107da)) (q (w 0x184429b42b3821a 0x33c22b80f90ae2 0x1db4105802d00b6 0x6ec0ed81e104c2) (w 0xffc2b5800503b2 0x140c26c82c5059a 0x58c14e838f0972 0xf742ae84c505b2)))) (q (q (q (w 0x15ac08e83250106 0x105c1c181db0376 0x9bc177830f0e16 0xed41cf844d0566) (w 0x9a41d4857506de 0x414301810d0572 0x15d416c84b680b7 0xfc32c82e30aba)) (q (w 0x5841c18151085a 0x1c1413781690d56 0x16c19583090a0e 0x434134839f0752) (w 0x41425181050c06 0xee40d28522807f 0x47202dc1190396 0xc6a082c5dd0376))) (q (q (w 0xe3c28184e503be 0x404277415184ea 0x5442c785810aaa 0x7dc10081bd0706) (w 0x1574171811d098e 0xe7c14583af020a 0x108c2fc84950ca2 0x12941bd41018c06)) (q (w 0x54626f84eb06fa 0xc5c2b6809f0a95 0x27e171815102de 0x4640ff86d7020a) (w 0x41601f83650c06 0x17741b180830ad5 0x8140de83c3013e 0x182c082811d03f2))))) (q (q (q (q (w 0xd3c1a382950aba 0xf84080832b0b4a 0x180c211803f06ca 0x1d742cb83d50946) (w 0x93204fc3750c06 0xfe408e820506ea 0x17841be410188de 0x54619586b0820b)) (q (w 0x58e16a800b0631 0x11c426f85810afe 0x161424d857109d6 0x10140a882590c9e) (w 0x157419581e10c06 0x16a407f4151868e 0x1acc2a340ff81f2 0x92c12280ff02a2))) (q (q (w 0xd3c14782970202 0x128c01f83650656 0x40604f81e10446 0x5462a786390a8d) (w 0x96425f85e10c9d 0x15fc26f816282d3 0x1604327833509d6 0x5440b485850ae2)) (q (w 0xfc1b2840501fe 0xa441d781e10446 0x474122824b0532 0x11bc1fc84230ca2) (w 0x128c145855d013e 0x3fe30181010bf2 0x15fc3b484fd071d 0x126c2c081bd0706)))) (q (q (q (w 0x17e41cf83650b0a 0x16424241518c06 0xb54034858f0cf6 0x104a034c3bf0a76) (w 0x58e30181310712 0xdf41bf832d00d1 0x96425e84bf0bc2 0xe7c1b2840502a2)) (q (w 0x1a6301855d0bf2 0x1a407c85a9020d 0xa2c07f81fb02c6 0xebc0f08223007e) (w 0x92c2fc82990522 0x474122816b02ca 0xfe421181010ca2 0x27c30184a308de))) (q (q (w 0x1a614a8494807f 0x180c251803f092e 0xa9435a403f803a 0xc941f5835c813f) (w 0x1a2c1788669054a 0xb14155849281ff 0x139c26885408203 0x77c17183170ab6)) (q (w 0x7e40de83c306b6 0x144c11181e1040a 0xd0c2ae86cd0656 0x19e42cb83df0ca2) (w 0x7401f86030846 0xf0c323826e82a3 0x54424b8351052a 0x108c32886cd0686))))))) (q (q (q (q (q (q (w 0x7433c859707be 0x16a0a8c03f0c06 0x4740e181cb00d2 0x144c2cb83d902a2) (w 0xfc00e816d0cf2 0x19d418a403f8c06 0xe04169822c80b7 0xfac192406986fa)) (q (w 0xd842ae41518cd2 0xeda0b1c32b0666 0x7140674169811e 0xcc036416b81aa) (w 0x69621186508067 0x4720ddc1a10261 0x61c1f841c5834a 0x76600287568397))) (q (q (w 0x76e34481a90261 0x12540d281c30239 0xdc423b41c38a26 0x77409441f787ca) (w 0xe6c30282f10b92 0x7dc13782770756 0x14b432241dd8306 0x7ee178827e83f3)) (q (w 0x17f20e1c16d0385 0x1694137413f827e 0x1cdc2dd41ff8e4a 0x81623582f105c2) (w 0x19a20fac1f508cd 0xdd41c9422d8aee 0x8ec1f384768497 0x31e08480c6849b)))) (q (q (q (w 0xd7414e83650d09 0x8040e6410986c6 0x9a61ac847684c3 0x105a13fc43d09d1) (w 0x159214ac30d0606 0x6f42b242998a42 0xa761ba85d8837b 0x179a155c73d0ac9)) (q (w 0x173c34442b38686 0xae600380050262 0x15920ecc1d90ac9 0x48c2b342bf8be6) (w 0xb1617885648247 0x15920d4c1a90ac9 0x105c2b242d38856 0xb8620c856485b3))) (q (q (w 0x10ca178c3870ac9 0x101421b4303880a 0xc5e2068564861b 0x15920d9c4050365) (w 0xbac2b2431b8846 0xbbe177856485d7 0x159217cc40505f1 0x10140da42f785ee)) (q (w 0xd1e2128564836b 0xe2a1a8c6350ac9 0x19e42b24359880a 0x926124856486f3) (w 0x15921c3c5af0ac9 0x1014363438b8dea 0xea63868564871f 0x15921d5c4050d2d))))) (q (q (q (q (w 0x1cfc2b24217842e 0x85610a8564876b 0x159213dc27b0ac9 0x13542b2436186c2) (w 0xcf6202833c876f 0xe721dcc75d0ac9 0x1bec2b2439d880a 0xf7621685648797)) (q (w 0x15921f2c67d0ac9 0x111c2b243e988d6 0xa2e145856487d7 0x15921f6c5130ac9) (w 0x148c2b243f1892a 0x7b60f6856487f3 0x1592200c4050a65 0x10142964085810a))) (q (q (w 0x10462028602881b 0x1592057c0af0ac9 0x198c2b244138d16 0x7ce0f98564882b) (w 0x1cd2207c40f0ac9 0x101403d4417880a 0x1066319856480f7 0x159220dc61f0ac9)) (q (w 0x7142b2416d82da 0x3fe07f8564838b 0x15920a9c1530ac9 0x6942b2412f825e) (w 0x58e0b18564834b 0x159204fc09f0ac9 0x7742b241af835e 0x7fe0ff856483bb)))) (q (q (q (w 0x15920e1c1c30ac9 0x8142b244218c96 0x21e2028086840b 0x7e2116c22d0ac9) (w 0x7ec2b241f9880a 0xa5614a856483f7 0x1592202c71d0ac9 0xb143ac43c18782)) (q (w 0x5161ef81448847 0x9b41508371071d 0x5b428583b884db 0xa2c1f483fa82db) (w 0x159c31181b88517 0x5940838473083a 0xd941f38191031e 0xf9c2ae869f06ea))) (q (q (w 0xf9c251828b0946 0x11dc0b280e68323 0x1a0a073c3e70322 0x41c209857b0c32) (w 0xb3416d8737073e 0xafc34f872f07fa 0x5940af841d01ce 0x150c12686f1048a)) (q (w 0xf9c124819108ee 0x1bba073c3e702da 0x186c01f410785ba 0x57e07383590c1a) (w 0x4a40028019012d 0x1a44298859f038e 0x45c08d81cf02be 0xf9c25183b3020e)))))) (q (q (q (q (q (w 0x25e073840106ea 0x25e04b824d007d 0x25c19e823b04ad 0x25e0738401039e) (w 0x10c2073c69d0d35 0x66416d826f0052 0x45e0cc85fa820f 0x98c06b82410b05)) (q (w 0x4a6184830f0d32 0x9bc08380290065 0x66407e812905b6 0x25c07c82d1022e) (w 0xdd42ff82530aae 0x41e12884108067 0xbf40b741178bfe 0x4a626f82d50ce2))) (q (q (w 0xaac057807f07d5 0x9ba057c3b500ff 0x1aac1ec824901ce 0xe0c31840e785e2) (w 0x5b617d816e82bf 0x5e29780170591 0x962011c0230199 0x5640a3416f83d6)) (q (w 0x64608580f0828f 0x24c21c849f05b1 0x3d4077830f0176 0x12c08586008177) (w 0x2fc06f84af0097 0x94c00180b3016a 0xba41b781ac817f 0x2d4025802b04de)))) (q (q (q (w 0x12e12980030166 0x6d41ba83030399 0x1b441298251070e 0xb409f826b051a) (w 0x474023810b01e6 0x12c2c680ef0092 0x2cc08580b50182 0xb605f82530006)) (q (w 0xb406b86430d31 0x94c00180b30216 0xa94340402d817e 0x40c0308045053a) (w 0x42c131804902ba 0xe436880ba808b 0xb141a882510cde 0x4ec083810b04a6))) (q (q (w 0x2f41318093023a 0x2fc05a80450216 0xc059802d017a 0x1a9c098400384a6) (w 0x3b412982330e22 0xe06f802d0006 0xb62016c3430ebd 0x36c07940398c82)) (q (w 0x88c13f404586de 0x7ac12e816f02f6 0x12e1ba81168093 0x10fa030c2db07fd) (w 0x2d62d384830812 0x2ee1eb81e50a11 0xef205ec4530ad1 0xc2c13740bf86aa))))) (q (q (q (q (w 0xc943a186530426 0x157c19785628183 0xf541e183970a4e 0xd0c18e859b0756) (w 0xa8405e832b095e 0x9e400440ed8c1a 0x1a4c2eb80ed064e 0x4d40608613074a)) (q (w 0x104405e8251017e 0x44205fc60d0542 0x1aa4060c16704a2 0x4440b340ed80b2) (w 0x42e2e685ab0207 0xe94040802101d9 0xf4c10f860904de 0x18c05f86a90496))) (q (q (w 0x4ee20880bd0c1a 0xba41a980210215 0x1afc19485cd0686 0x18c09d835904fa) (w 0x1aa405e824b04a2 0x183402c8411017e 0x104405f86270012 0x2fe31380088043)) (q (w 0x1f209dc7330799 0x60c143407d8246 0x944360811100d6 0x101c09d80570422) (w 0x38c05382f300b2 0x1aa409a84a306ea 0x170414b816680d7 0x94413b81110642)))) (q (q (q (w 0x128c354806b06b2 0xbcc053860906ea 0xa8400480e3026a 0x2f4306873b017e) (w 0x1ae208802100b2 0xa3c267844f00f9 0x44416f80650522 0x15c354805901da)) (q (w 0x6ca03ec0fb0ab6 0x196c03e40bf8382 0x6400682df00fb 0x8403580ab01c2) (w 0x3ec295876a81f7 0x1aa4128811100ca 0x8400680ab00b2 0x15c30680bd00d6))) (q (q (w 0x183405e86d901c2 0x16435480e10182 0x1ac010800d0156 0x3060a2860c80af) (w 0xb43af82510215 0x30402b836d06ae 0x340588005017a 0x1ac00d86a90156)) (q (w 0x87c07080590042 0x40c16d807c8037 0x1aa40558019001a 0x182413780590042) (w 0x1ac306801b0c9a 0x2f411d823d04a2 0xf1c05f8220805b 0x141af802d08ee)))))))) (q (q (q (q (q (q (q (w 0x2f400d80210162 0x94403e405780d6 0xf841ec807d81da 0x840558019001a) (w 0x6c326860904de 0x15c1ba806b0c1a 0x52c11040bf817a 0x11cc16d841700fa)) (q (w 0x14128802d0206 0x2ac00c800d0162 0x9bc02c80210d52 0x183400d864d0c12) (w 0x2f402b837500d6 0x1622d8559017e 0x45c2ad86370ac5 0x9441b283d507b2))) (q (q (w 0x53c26e824b079e 0x183400282a50822 0xbb40444005817a 0x104312810c801b) (w 0x20c13e800901ca 0xb141f586530652 0x7fc3a4401b8262 0xb14194402184de)) (q (w 0xbac192402d84fa 0xaaa010c1ff0042 0xf441ee83eb0b26 0x86178802d0042) (w 0x106053834b094d 0xb400c827d0531 0xb605383bc8033 0x159a001c0070005)))) (q (q (q (w 0x154a02bc289044e 0x1ae2ad85690956 0x2ba03ec2c506b9 0x7c14f4083835e) (w 0x2c60cb83ac8113 0x2fe055801f02d5 0x165c20983c3015d 0x3f41ba847704a2)) (q (w 0x72076c253020e 0x72076c0ed04a2 0x3f40768233048e 0x3ee001800881db) (w 0xac437c40fd8156 0x3ac0638349095e 0x33407480d50392 0x9c10182f501fa))) (q (q (w 0x3e40768193021e 0x3dc0648012818f 0x1632064c04d0012 0x31c08e40e9818e) (w 0x3e4074826303fa 0xdbc06440eb81da 0x2400f80810dee 0x3141d2806e8193)) (q (w 0x37c07a80ef06de 0x3ac02680c90006 0x3e4074826301da 0x1141a487708007) (w 0x3a400180a7011e 0x1992001c0f901da 0xa4022406f8156 0x22022c09305ea))))) (q (q (q (q (w 0x24c03780450b32 0x3e4076811d03fa 0x1ab4001818d018e 0xe0638003031a) (w 0x12bc065818300a1 0x29c2518030808b 0xb141c3842104ee 0x26421a855e8063)) (q (w 0xe1c210803104e2 0x115c2b4804508b6 0x159c129855703c2 0x15640c68263040e) (w 0x43c08e80f904a2 0x72018c00301da 0x9440188563012e 0x94c2ab810f023a))) (q (q (w 0x11612f803181da 0xc412282310039 0x214048871080a3 0x19fa037c07901ae) (w 0x12bc2cb82c50946 0x9c129806f0692 0x3e408e8251049e 0x11402880310006)) (q (w 0xd62001c10701da 0x35a018c3050cba 0xb1401482d9037e 0x128c1a482d30946) (w 0x3e400e841102a6 0x944076800303fa 0x7401980348007 0x46c08c819f04a2)))) (q (q (q (w 0xb4411f82630126 0x3e407681fd0006 0x1a64011811c806b 0x29c07d40238156) (w 0x11600182d101da 0x1c0a028c61705a1 0xac02881910356 0x11412f80d1019a)) (q (w 0x3b407c82430046 0xae01a800305a2 0x94008832304dd 0x8c02984af019e) (w 0x3cc07b80510156 0xb4407680f90056 0x1d4a011c0350006 0xc9a012c3490156))) (q (q (w 0x9402280cf051a 0x3b407c836f0692 0x8e011800305a2 0x4fa012c2510595) (w 0x3f406a83270022 0x3e41a582070da2 0xb440768023011e 0x2ac02240118006)) (q (w 0x12bc210402b81da 0x11d418681310266 0xac008809506ea 0x23c12982510362) (w 0xb4412380350046 0x3b400180250ad2 0x1b415e80648007 0x6e010801a8023)))))) (q (q (q (q (q (w 0x166c0938089095d 0xd8400180f90826 0xd242cd402383f6 0x17fc1b0802306de) (w 0x2041b740238006 0x96001859b0bfe 0x384015c4110045 0x19da01ac0030bfe)) (q (w 0xc2ff8293047a 0x13c01a80f50822 0x9401180f9095e 0xc2cd81270bfe) (w 0x47413c86148047 0x96027804d04de 0x254012801300cd 0x8c05f80cf01aa))) (q (q (w 0x17fc09380ab003e 0x8e00180f90b36 0x166a012c003024d 0x960018025003e) (w 0x15a422a85150ac1 0x59431f82bb08ee 0x2fc06a8137023a 0x4c040826f0022)) (q (w 0x9405580cf012a 0x49c01185ff0b36 0x9bc1b980f90006 0x2ac06780950102) (w 0x17fc2cd802501f2 0xe4c01540118006 0xd142e0859f0bfe 0xc011859b0022)))) (q (q (q (w 0x36c31585688023 0x4e00185ff05e6 0x762011c65304dd 0x27c0044025814e) (w 0x115c22e80130ac2 0xc20885ff0ab2 0xf433540138022 0xdbc004802907d2)) (q (w 0x1f41a88659005a 0x4407c80e1058a 0xc09385ff0b36 0x8d4077402b8026) (w 0x6cc110402d8126 0x52401ec255006b 0x8e40b4800901ba 0x4407c811b009a))) (q (q (w 0x49c2ff859b0026 0xf2022c02b0006 0xf607c8013005a 0x1c01e823d0179) (w 0x166c2ff80dd0056 0x15a2003c0030026 0x17fc00984550496 0x53c02185610006)) (q (w 0x15e2003c013000e 0x47401382f5026e 0x29c047802d01e2 0x3e4003800901b2) (w 0x17fc2cd80130022 0x1e0228003024e 0x9bc08e81a70019 0x29c047844b004e))))) (q (q (q (q (w 0x24257831301b2 0x1140038047009e 0x3e42cd85ff024e 0xe00980110006) (w 0x2ca003c3df06f1 0x99c28c400d8106 0x2340458285055e 0xdf43a6861d0886)) (q (w 0x147c05b80b90702 0x12cc256848b0bc2 0x4c430681a103a6 0x13c2008c34103de) (w 0x2c2f74013859a 0x9e23281b88017 0x122015c2010ccd 0xf7c1f2402d8972))) (q (q (w 0xe1201ec34f0d9a 0x4bc08e404389c6 0xda41bf40458a86 0xcec034404d859e) (w 0x1340f8848100a3 0xfa40ee800e80a7 0xc5c09e400f84ee 0x1961ec85c308ee)) (q (w 0x1a61ec86c10775 0xd6a036c0a50011 0x184251873700ca 0xf64124843d0a72) (w 0xb14102806880c3 0xcac1b280fe80cb 0xb6a037c17f0ed2 0x1e61ec84510492)))) (q (q (q (w 0x143428781290b6d 0x10bc137407d8666 0x79c0c5825c810b 0xc6c1c5803a8113) (w 0xba43a2403b858a 0x1a1a045c325064e 0xdd436a408d868e 0xfdc202811c8123)) (q (w 0xf640308195031e 0x1da413a81008127 0x256198832d05aa 0x1be03784c9015d) (w 0x157433a83330015 0x94c2ac83a100de 0x16542b181250abe 0x1bc01f856680df))) (q (q (w 0x1be092855f0242 0x165c03780930039 0x1be12985570822 0x1572005c2750015) (w 0xab405d40938006 0x56c09082c30b7a 0x165403e866107e6 0xccc1df84610cea)) (q (w 0x159c2b183a10126 0x7403784110abe 0x4740188078813f 0xcc048862d05a2) (w 0x74037809707b2 0x15643b9803f013e 0xebc042844c8063 0xc4208812480df))))))) (q (q (q (q (q (q (w 0xc612985570b2e 0xdec049816d00ed 0x14bc26f85e102fe 0xe84221851f0a4a) (w 0x21601882e480ef 0x4e19980130c0d 0x19416282db00d1 0xe52034c3d90492)) (q (w 0x12b42d081d50d7a 0x130c17340918242 0x11041c280a105fa 0x147c2d68319062a) (w 0x12cc25685bf09ca 0x13041c8409f8962 0x712052c3a10b96 0x472053c4150782))) (q (q (w 0x1a015c02b0dca 0x1e05386cd06ee 0x113a053c15f0429 0x236366808d0d96) (w 0xbbc1a682950621 0x178c00940af868e 0x1bc22740b78092 0x23c17c406f8d9a)) (q (w 0xdd433780f3060e 0x17842c48378811f 0x132c13284bf07aa 0xd941ea86368173) (w 0x88c1f683b90177 0x2e62ad85630172 0x2e0b1800b0ab9 0x156a05fc0850aad)))) (q (q (q (w 0x58c29f40c58062 0xb542b380ad0742 0xaa2056c55f0ac6 0x4940c380ad0172) (w 0x2fc06285590ac6 0x2b62cb80310822 0x2fe20881250b2d 0x61c1f9841100f9)) (q (w 0x156c05680930b2a 0xc42b3855f0742 0x1f601f8563017e 0x165a056c39f0299) (w 0x112062c01d00c2 0x742cb837500f2 0x2a022c07d0822 0x154208859700ca))) (q (q (w 0x155c2b3807d05ae 0x115c2b4855f010a 0x114005c5590a6a 0x17a434a4045817e) (w 0x2c02a81630eda 0x742cb806102f6 0x155c2b3807d0822 0x1142a98225010a)) (q (w 0x2fc01885590ab6 0x1db420880c48017 0x154054801f03ea 0x159c03e85ff024e) (w 0x2c07c80850aae 0xc4005859b0062 0x134028400b817e 0x2e01f800a803b))))) (q (q (q (q (w 0x9440054031841a 0x1160d4800a807f 0x2a026c2370015 0x53c00540518296) (w 0x186072800a80ab 0x2a032c0e30015 0x884005407981c2 0x21611e800a80fb)) (q (w 0x2a054c0310345 0x86c00540bf84aa 0x31e10e800a818b 0x2a064c21f0015) (w 0x84400540cb841e 0x33e11c800a819b 0x195a068c2190015 0xc422f40d58062))) (q (q (w 0x18e031800a81af 0x2a06cc3a90015 0x1b6c00540db8db2 0x37e10b800a81bb) (w 0x2a070c3a70015 0xc401740e38732 0x3961e5800a805f 0x2a074c1ed0015)) (q (w 0x5c400540eb87c6 0x3be2a6800a81db 0x2a078c22b0015 0xc423d40f385fe) (w 0x3de30d800a81eb 0x1ca07dc12d0015 0x76c00540738062 0x3fe15c800a81fb)))) (q (q (q (w 0x2a018c031028d 0x92c00541018526 0x2e01a800a8207 0xb14041822d0011) (w 0x128c15a8624806b 0x1da041c6530046 0x159c2ca82890666 0x5fa03bc5630abe)) (q (w 0xe40744095812a 0x4540b7403985ee 0x41e03c85fe81d3 0xd9402586370ab5) (w 0xe7418683d508ea 0x158c01f80cd09f6 0xfc2ad404b817a 0xc0409080a48217))) (q (q (w 0x42c2af85570ace 0x17fa052c563007e 0x18ac043807d010a 0x2f4025803f014a) (w 0x2c03884788097 0x55c23f802e8017 0x15741d8836280e3 0x7842a082b300f6)) (q (w 0x13ec2e5848f04de 0x16c411184d90972 0x171412d811d0942 0x1934025814300a2) (w 0x48408581870c1a 0x113203dc5570abe 0x1b341e6835d08d2 0x7a403e8541010e)))))) (q (q (q (q (w 0x17d4095822303c2 0x21e2ab81870c9a 0x25626c85e10129 0x61c2e280a58942) (w 0x102c2d08394821b 0x4842e585db0972 0x56423f8030821f 0x88c244800a8063)) (q (w 0xc40e582650a2e 0x43c0f181e70b2a 0x17c2ae8675021a 0x1ec043800500ba) (w 0x61c2af85570242 0xd6430684590216 0x2e05e85630096 0xc2ff8085011d))) (q (q (w 0x15a4001c0f90b36 0xfc005804b88a6 0xf64066839c8017 0x114c2b483f50c42) (w 0xd64005860d01ee 0x12e01f804a8017 0xfc2d8802d0ab5 0x171c31081430b8a)) (q (w 0x114c306811b0ad2 0x3ec1ea80ac805b 0x123c144854101c2 0x143401f855b0256) (w 0x4840bb85b10972 0x2ec06e407b8ac6 0x156c087828901c2 0x142ae803f0cea)))) (q (q (q (w 0xb42b1856900f6 0x2c30684530abe 0x9fc28d402d86b2 0x5ec2b4804d007e) (w 0x114c306800b005a 0x9a2005c04b0aae 0x18841ec85df01a2 0x5cc03884ca805b)) (q (w 0x1572025c1870112 0x197c137819d0102 0x88c26c85f70a82 0x17d4250828903d2) (w 0x61c09081770256 0x136c25e404d8ab6 0x61c0b9804b0062 0x79c0f18595014a))) (q (q (w 0x1742ae8675021e 0x242b1804d000a 0x156c0328061005a 0xd642af8121007e) (w 0x155c05e83bf0016 0xb3419f400b8c1a 0xe7c08f85d70736 0x22c04c80b503aa)) (q (w 0xb4009855c805b 0xfd41ec840d03f2 0x12e429784ad0976 0x171c02484bf0bc2) (w 0x4e01f855b012e 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,224851335921670),(1,1139516269176709153),(2,14429347855),(3,9335174026807401980018),(5,126456051949600),(6,68312241727916948677771378),(7,5132046386646207308121320438808690),(8,70726624807237218069585942),(9,5132046387855722986617420944506894),(10,1892477),(11,124832733753593095369654286),(12,1058472920454586482),(13,127008022642802),(14,1837662170402521113),(16,1058472920454709362),(17,968390482211733654),(18,1035946122064060530),(19,37783396389401997989052448),(21,616559427904779190493594697873),(23,11143175551486863441958),(25,139104395960353),(26,76171477238713923444752498),(27,136353804386393),(28,1116996623383289970),(29,1139547610359193714),(30,9335174026811428511858),(31,193),(32,136903627317395),(33,4206335084793312657414),(34,12148170866),(40,15772000427),(41,871547568987104129643635277849),(42,15771984011),(43,74960485185537028854874144),(45,1540357522304196690),(49,16980467917),(52,76473708761182573487120498),(53,11807051219843796574240),(54,1053963273177809030),(55,9335174024611533095065),(57,849264348114804446112893894681),(59,74962256289195869042786391),(60,1286299),(62,103366039781530),(63,124259243548786),(65,9335020891779244720278),(66,16980091037),(69,1040450275608461462),(70,9187564028380088311922),(72,124829523920974710569369655),(73,704545),(74,15827815380281717350432),(75,139104395567159),(79,51676192789983015702968931220764164151),(83,7261719206000008070234621592002630),(84,1378164161628233746),(87,9187437913295058837618),(88,1085494517749325969),(90,127243907144476693860114454),(91,42041724011791171932260833528505622560),(92,9335174029558529540128),(94,2064499),(95,183),(96,139101979623539),(98,1466539),(99,1466523),(100,1400987),(101,1548467),(102,1548459),(103,12684992669),(105,36572404367797585294180384),(106,526949196901974034),(107,217711624732778),(108,13557194866),(109,139103993299117),(110,139104932823221),(111,139103389261938),(113,15772303499),(114,136903292002418),(115,1139543212648358002),(116,36572404390318332344320032),(117,129206375235757),(118,1085496714423672977),(119,15704711315),(120,139104664305853),(121,16980091048),(122,4206091864026900660242),(126,1917109),(127,1917075),(128,129207381893277),(129,16980197533),(130,235851418894368),(131,12886171681),(132,945840589512114190),(137,15704932439),(146,15772475506),(147,12886081569),(149,4169256925423013724174),(152,1917106),(156,34154552728568325870919702),(160,75264524574524632911257745),(168,972895731106144394),(176,132506923409578),(188,65288783476248604570755208),(196,119311374590104),(205,129207381934219),(210,1139547609419292786),(221,1916979),(222,9335174026812032729202),(225,1139547609688113266),(226,9335174016363585175666),(238,626470506182407361891413753970),(239,117659959230487),(249,8523368657785053610098),(251,139104395829436),(276,1842040971433844776),(304,75264635128894884081246356),(310,1139539912703975539),(313,47833655017494),(317,9298276030114096889970),(320,1035946125889290374),(321,8117432186925086769185),(324,136352328237113),(333,1116998272919207993),(337,614090803521092542702476001312),(341,124259243802738),(347,9187564045424129376432),(353,1612345848116207671),(354,14430134386),(355,1589829497702973454),(364,134154512908402),(365,132505379938449),(368,1099002567986659442),(376,129208120270962),(397,139104933027954),(411,819740354534367366),(412,5131994359914411147643331310567456),(419,136905641074802),(424,118211057238130),(432,118761685311602),(435,222659493994568),(454,26297162157928486757777430),(458,1612345298024710199),(475,134155586953330),(476,1139547610761625714),(480,1121515066619011186),(501,118207835979890),(503,4169432579004432842784),(504,1139547609419415666),(506,139104932995244),(508,9335174026812368273522),(519,9187537010630480781426),(524,1121514514984001650),(525,139102516559986),(529,1053960520640577650),(561,37783396393906147640672288),(574,222652312666118),(580,3547439),(584,3252579),(593,16980353224),(598,3383607),(599,119311441690777),(614,508955140767023136),(617,9335137998015349260457),(619,3481935),(624,3449175),(637,139102516641946),(639,3449191),(640,833228059645059104),(654,1540278906819895321),(661,1139543212648267957),(670,1121528814205796521),(676,1085497268072161425),(702,1540278906014588953),(712,194069171585038),(714,1966161),(717,12886147105),(718,183632065863750),(720,3383655),(721,36574286156372784414244886),(723,3449209),(726,1612345298024849463),(728,3383599),(732,1121515067961442473),(734,36573843430029008950460454),(739,139104395559032),(741,1441214007528063008),(744,11437526296992653131814),(745,1585388572990169120),(749,34154552733074675485425696),(752,3514721),(754,176477790928928),(758,19647073926779507122053142),(762,2398346971950713405454),(767,12886179873),(771,1585333595127021600),(772,139102651064474),(774,1917043),(786,139102315430088),(788,1445686270402904086),(796,508957339790278688),(797,3800421136335905357838),(802,1139543212648243404),(810,193528610037792),(812,14094540954),(823,139102315061402),(825,136901614207129),(826,15435751495),(827,2064618),(831,129207381934285),(852,1179663),(870,136903761952921),(883,864788446711185552),(892,114912522731674),(895,819738705199775883),(907,1121523315305160857),(920,139102315413658),(925,98416425255046),(950,132503232192657)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2568089,get4 s2568089 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2568089 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x14ac08e876d09a5 0x4c35485490946 0x25c1ec83f50512 0x4e005860d007e) (w 0x128c398819b02a1 0xe7c1cd8277063e 0x19540458099016a 0x172c25f85e10976)) (q (w 0x181a016c03f0ab6 0xb42ae80318b2a 0x17840ba81430182 0x12e425f811f0b62) (w 0xa242b385cb0256 0x156c0098563030e 0xb6005860d007e 0x12e41cf85b1002d))) (q (q (w 0x5e0c385cb07de 0x7840f4806f0a81 0x18c2ca80170093 0x156c0098563005a) (w 0x5e005860d007e 0x172c25f85e10061 0x15742ad82890ace 0x4c2b1803f000a)) (q (w 0x1c5c08e402d802e 0xcd406d80dd0a82 0x18e426683650656 0xb4024803f0ab6) (w 0x156c002855d04da 0x158c005860d007e 0x162ab80170026 0x1400580150ad1)))) (q (q (q (w 0x8a412c4005817e 0x740be818100a6 0xa005c4b909d6 0xfc05e8005020e) (w 0x161e4807c8007 0x4e02880cf00f9 0x56001859b0171 0x3941e2835700f9)) (q (w 0x3cc1058473008a 0xc6c1f881a50386 0x6243224017837a 0xfe401d8017002a) (w 0x1200ac003017e 0x2cc39d807f0072 0xb141a883eb01c6 0x3401040058006))) (q (q (w 0x54002400d85e2 0xc32a8360800b 0xa8c2e584bf0bc2 0x5414d80050032) (w 0x1600185630b36 0x3419b82c50501 0x157a002c0050006 0x35c24883850122)) (q (w 0x12e400182c50aae 0x1400c82a30b96 0x11841df80030ac6 0x162cd80150536) (w 0xa6c15184cd0ac5 0x1401b81250b36 0x1a2002c0150006 0x6400640178006))))) (q (q (q (q (w 0x39a006c003002e 0x1cc2be40178006 0x15042ab86750ace 0x342ae801708c2) (w 0x54001859b000a 0xc0924005817e 0x15040f48556801b 0x754256800a802b)) (q (w 0xe0c15540178bda 0x74416281a10122 0x15a4001800b095a 0x174000400b8242) (w 0x16c42f08177003a 0x2c12e84b9097e 0x48400b809b013a 0x15042ab855f0ad2))) (q (q (w 0x8c06481608003 0x2005c2c507d6 0x342ad859b002a 0x48400b4001800a) (w 0x15042ab855f0ad2 0x156c00081df002a 0x2fc00680050b36 0x1602e80428003)) (q (w 0x1bfa00ac1bb0271 0x31c1f5842301de 0x5e00080030262 0x31c28e82e30cdd) (w 0x4408980730aa6 0x158c23080970b8e 0x15740ef80150cee 0x156c2a08557002e)))) (q (q (q (w 0x2fc00080030b36 0x155c05b85668003 0xfc000401187b2 0x3cc1f083b88003) (w 0xc1e081a5038a 0x4001803d0002 0x1040718008802b 0xc0008419058a)) (q (w 0x16541b585e4802f 0x158c2b4855300d6 0x2542814019802a 0x113c1b38500803b) (w 0xb0c1c2839f09f2 0x157c139801d0b5a 0xc1df855b0ad2 0x3400a80170aba))) (q (q (w 0x18ec00285ac8043 0x156c2ca8187003a 0x842af80a10146 0x157400683bf0006) (w 0xdcc0804005802e 0x1b340028562803b 0x155c0008019003a 0x1be406483ce800b)) (q (w 0x4366834f0576 0xb342c8837e8033 0x862fa817b056e 0xd1c27585a1014d) (w 0xadc16682db06fe 0xdac01086a90eda 0xc00083c1045e 0x14d416b81088043)))))) (q (q (q (q (q (w 0x4c076840f0d52 0x740468209023a 0x484010855300f2 0x156c33a85690abe) (w 0x5400080030782 0x2fc00b855d000a 0x1640ba4015801a 0x30c27380670912)) (q (w 0xb0400f826100b6 0x5ec373844505c6 0xfec32c835f023a 0x334004853d07fe) (w 0x50c02a80c50192 0x58407580d90032 0xcac36683db0542 0x5c2ae80030002))) (q (q (w 0x5c00a8556802f 0x1600680bf000a 0xb1407183610011 0x41428140158006) (w 0x2ac1948271072a 0xd9401a80090706 0xd24150867f0c4a 0x157c00a832b095e)) (q (w 0xc162802501c6 0x5600680050002 0xc00a80770ab9 0x562ab8005001a) (w 0xd8405583450015 0xb1401280e30012 0x15a004c0010006 0xccc2b48463004e)))) (q (q (q (w 0x156c14485670022 0x1400a80090aba 0x1a002c0bf001a 0x11da003c0010006) (w 0x16f2004c3d90066 0xccc09083a104ea 0x158c092855f0512 0x21400385670012)) (q (w 0x24c2ab80030bfe 0x16e408e4007800a 0x4c137802902f2 0x743668079015e) (w 0xd8a004c0030002 0x12c417184d70b3a 0x22005c1d7071a 0x2c0d080130ce6))) (q (q (w 0x1e42af81210002 0x2600181250cea 0x12642828489005d 0x10c23e81550b5a) (w 0x2404c80a10056 0x61c31d805d00be 0x3e41df85630b2a 0x157c090855b0126)) (q (w 0x743668557024a 0x400180050bfe 0x5041e0811c8013 0x74366800901da) (w 0x49c00185ff0002 0x16842d64009800a 0x110413d851f0706 0x5f407a80d5036e))))) (q (q (q (q (w 0x684090800302ee 0xb8c1c182e08017 0x110402d85ad083a 0xc2d384e109fe) (w 0x147c20f8440801b 0x16b425485a10152 0x46001804308fa 0x1274008805d0015)) (q (w 0x68403a80a3001a 0x27c1d185d103aa 0x15a41df86750b7a 0x157c090855b000e) (w 0xa242ab8003024a 0x24c00485670666 0x972002c0bf000a 0xc05c40078c52))) (q (q (w 0xfd2004c0050cee 0x155c0048677012e 0x61c0034009800a 0x18240078730800f) (w 0xc16280c70196 0x3616d80b08017 0x3c40ee81f703e5 0xb14005841b05b2)) (q (w 0xb1c303400b8006 0x11a4201400f85ae 0x4e2e983388023 0x6c2b18099000d) (w 0x1e2ab80030016 0x14d43548185001d 0x31c06584fb001a 0x13342b18097023a)))) (q (q (q (w 0x155c003855d0666 0xe7c00840078342 0x26405585a300da 0xb141db8083083a) (w 0x600180df0002 0x42ae83330025 0x178429a80df05b6 0x5ec0c282230ac6)) (q (w 0x34c07485db0966 0xe242af81210ba2 0x3f407f81a1000e 0x15842ab80030262) (w 0x159c144855b000a 0x400286768003 0xa9a000c0bf0012 0x40c1418047009e))) (w 0x49c002808506ea 0x19dc00085ff00f2 0x3f000a 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h15 h23 h39 h48 h55 h59 h61 h79 h95 h97 h103 h109 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u87 := (R u23 Z1129 23)
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have good : Claims4 f s2568089 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1436,(R (R Z2910 u119 119) u128 128),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R (R Z1795 u97 97) u103 103),Z3328,(R u65 Z447 65)⟩,⟨(R u48 Z793 48),(R u98 Z2145 98),Z3789,(R u48 Z793 48)⟩,⟨(R u23 Z1187 23),(R (R u48 (R Z2460 u47 47) 48) u64 64),Z4073,(R u23 Z1187 23)⟩⟩,⟨⟨Z174,(R Z1498 u125 125),(R Z2990 u50 50),Z174⟩,⟨Z528,(R u109 Z1886 109),Z3542,Z528⟩,⟨(R u23 Z935 23),(R (R Z2217 u111 111) u123 123),Z3860,(R u23 Z935 23)⟩,⟨Z1235,Z2652,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z238 65),Z1539,(R (R Z3094 u59 59) u64 64),(R u65 Z238 65)⟩,⟨Z599,(R u98 Z1949 98),Z3619,Z599⟩,⟨Z1021,(R u48 Z2242 48),(R (R Z3919 u15 15) u79 79),Z1021⟩,⟨(R u82 Z1323 82),(R u61 Z2720 61),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R (R (R Z350 u79 79) u87 87) u103 103),(R u95 Z1637 95),Z3177,(R (R (R Z350 u79 79) u87 87) u103 103)⟩,⟨(R u109 Z654 109),(R (R Z2059 u103 103) u112 112),Z3719,(R u109 Z654 109)⟩,⟨(R u82 Z1108 82),(R (R u109 Z2327 109) u125 125),(R (R Z3976 u15 15) u79 79),(R u82 Z1108 82)⟩,⟨Z1394,Z2788,Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1440,(R u61 Z2919 61),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z455,(R u98 Z1827 98),Z3339,Z455⟩,⟨Z814,(R u98 Z2154 98),Z3817,Z814⟩,⟨(R u23 Z1192 23),(R (R (R Z2537 u81 81) u97 97) u114 114),Z4119,(R u23 Z1192 23)⟩⟩,⟨⟨Z185,Z1513,Z2997,Z185⟩,⟨Z546,Z1905,Z3560,Z546⟩,⟨(R (R Z964 u81 81) u87 87),(R (R Z2222 u111 111) u123 123),Z3866,(R (R Z964 u81 81) u87 87)⟩,⟨Z1268,Z2678,Z1268,Z1268⟩⟩,⟨⟨Z281,Z1545,(R (R Z3118 u123 123) u128 128),Z281⟩,⟨Z607,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3637,Z607⟩,⟨Z1057,Z2258,Z3929,Z1057⟩,⟨(R u82 Z1331 82),Z2745,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z402,(R u98 Z1735 98),Z3220,Z402⟩,⟨Z703,(R u109 Z2091 109),Z3756,Z703⟩,⟨(R u82 Z1115 82),(R u48 Z2343 48),(R (R Z3980 u15 15) u79 79),(R u82 Z1115 82)⟩,⟨Z1400,(R Z2802 u114 114),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u95 Z1475 95),Z2958,(R u65 Z118 65)⟩,⟨Z489,(R u98 Z1837 98),Z3489,Z489⟩,⟨(R (R Z826 u79 79) u112 112),Z2166,Z3829,(R (R Z826 u79 79) u112 112)⟩,⟨Z1224,(R (R Z2616 u55 55) u59 59),Z4155,Z1224⟩⟩,⟨⟨(R u1 Z207 1),Z1528,Z3004,(R u1 Z207 1)⟩,⟨Z558,(R u98 Z1932 98),Z3577,Z558⟩,⟨(R u82 Z998 82),(R u48 Z2228 48),Z3895,(R u82 Z998 82)⟩,⟨(R Z1282 u81 81),Z2682,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨Z289,(R u127 (R u95 Z1583 95) 127),(R Z3123 u128 128),Z289⟩,⟨Z614,(R u39 Z2014 39),Z3665,Z614⟩,⟨(R (R Z1070 u81 81) u87 87),(R Z2271 u112 112),Z3938,(R (R Z1070 u81 81) u87 87)⟩,⟨(R (R Z1363 u31 31) u59 59),(R Z2751 u125 125),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨Z406,Z1746,(R (R Z3224 u125 125) u128 128),Z406⟩,⟨Z719,(R u109 Z2102 109),Z3763,Z719⟩,⟨Z1126,(R u109 Z2363 109),Z4050,Z1126⟩,⟨Z1406,(R (R Z2883 u55 55) u64 64),Z1406,Z1406⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1481,(R Z2963 u125 125),(R u65 Z128 65)⟩,⟨Z512,(R u98 Z1841 98),Z3524,Z512⟩,⟨(R u82 Z907 82),(R (R Z2195 u47 47) u59 59),Z3847,(R u82 Z907 82)⟩,⟨Z1228,(R (R Z2642 u119 119) u123 123),Z4161,Z1228⟩⟩,⟨⟨(R u65 Z227 65),Z1534,(R Z3017 u114 114),(R u65 Z227 65)⟩,⟨Z590,(R u98 Z1942 98),Z3614,Z590⟩,⟨(R u82 Z1008 82),Z2233,Z3903,(R u82 Z1008 82)⟩,⟨(R u18 Z1297 18),(R Z2696 u114 114),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩,⟨⟨Z300,(R (R Z1629 u31 31) u64 64),(R u63 (R u61 Z3135 61) 63),Z300⟩,⟨Z650,(R u39 Z2021 39),Z3686,Z650⟩,⟨(R u18 Z1083 18),(R u109 Z2311 109),(R (R Z3965 u15 15) u79 79),(R u18 Z1083 18)⟩,⟨(R u95 Z1368 95),Z2781,(R u95 Z1368 95),(R u95 Z1368 95)⟩⟩,⟨⟨(R u65 Z434 65),Z1781,Z3317,(R u65 Z434 65)⟩,⟨Z777,(R Z2114 u97 97),Z3773,Z777⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),(R Z2381 u112 112),Z4062,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩,⟨Z1429,Z2901,Z1429,Z1429⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1437,(R Z2911 u128 128),(R u65 Z24 65)⟩,⟨(R u65 Z449 65),Z1799,Z3333,(R u65 Z449 65)⟩,⟨(R u48 Z795 48),(R u98 Z2148 98),Z3791,(R u48 Z795 48)⟩,⟨(R u23 Z1189 23),Z2488,Z4074,(R u23 Z1189 23)⟩⟩,⟨⟨Z175,Z1500,Z2992,Z175⟩,⟨Z532,(R u109 Z1887 109),Z3543,Z532⟩,⟨Z952,(R Z2218 u111 111),Z3861,Z952⟩,⟨(R Z1260 u17 17),Z2656,(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),Z1540,(R (R Z3096 u59 59) u64 64),(R u65 Z239 65)⟩,⟨Z604,(R u98 Z1950 98),Z3620,Z604⟩,⟨Z1023,Z2252,Z3923,Z1023⟩,⟨(R u82 Z1325 82),Z2732,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R (R (R Z351 u79 79) u87 87) u103 103),(R Z1658 u128 128),(R u61 Z3183 61),(R (R (R Z351 u79 79) u87 87) u103 103)⟩,⟨(R u109 Z663 109),Z2064,Z3721,(R u109 Z663 109)⟩,⟨(R u82 Z1109 82),(R (R (R u109 Z2328 109) u111 111) u125 125),(R (R Z3977 u15 15) u79 79),(R u82 Z1109 82)⟩,⟨Z1395,Z2789,Z1395,Z1395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1441,(R u61 Z2930 61),(R u1 Z99 1)⟩,⟨Z471,(R u98 Z1828 98),Z3437,Z471⟩,⟨Z815,(R u98 Z2157 98),Z3823,Z815⟩,⟨Z1200,(R (R (R Z2538 u81 81) u97 97) u114 114),Z4122,Z1200⟩⟩,⟨⟨Z187,Z1514,Z2998,Z187⟩,⟨Z547,(R u34 Z1910 34),Z3561,Z547⟩,⟨(R (R Z966 u81 81) u87 87),Z2223,Z3868,(R (R Z966 u81 81) u87 87)⟩,⟨Z1274,Z2679,Z1274,Z1274⟩⟩,⟨⟨Z282,Z1546,(R (R Z3119 u123 123) u128 128),Z282⟩,⟨Z611,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3639,Z611⟩,⟨Z1058,Z2259,Z3934,Z1058⟩,⟨(R u82 Z1332 82),(R (R Z2747 u119 119) u125 125),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z403,(R u98 Z1736 98),Z3221,Z403⟩,⟨Z714,Z2093,Z3758,Z714⟩,⟨(R u82 Z1119 82),(R u48 Z2345 48),Z4035,(R u82 Z1119 82)⟩,⟨Z1401,(R Z2805 u114 114),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u95 Z1476 95),(R (R Z2959 u123 123) u125 125),(R u65 Z125 65)⟩,⟨Z497,(R u98 Z1838 98),Z3493,Z497⟩,⟨(R (R Z827 u79 79) u112 112),Z2170,Z3830,(R (R Z827 u79 79) u112 112)⟩,⟨Z1225,(R (R Z2619 u55 55) u59 59),Z4157,Z1225⟩⟩,⟨⟨(R u65 Z221 65),Z1529,(R Z3012 u114 114),(R u65 Z221 65)⟩,⟨(R Z559 u79 79),(R u98 Z1936 98),Z3578,(R Z559 u79 79)⟩,⟨(R u82 Z999 82),(R u48 Z2229 48),Z3896,(R u82 Z999 82)⟩,⟨(R Z1285 u81 81),Z2690,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z293,(R u127 (R u95 Z1586 95) 127),(R u63 (R u61 Z3125 61) 63),Z293⟩,⟨Z615,(R u48 (R u39 Z2016 39) 48),Z3670,Z615⟩,⟨(R (R Z1072 u81 81) u87 87),(R Z2275 u112 112),(R (R Z3940 u15 15) u79 79),(R (R Z1072 u81 81) u87 87)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R Z2752 u119 119) u125 125),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z414 1),(R u39 Z1751 39),(R (R Z3225 u125 125) u128 128),(R u1 Z414 1)⟩,⟨Z720,(R u109 Z2103 109),Z3764,Z720⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),(R u109 Z2364 109),Z4054,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩,⟨Z1413,(R (R Z2884 u55 55) u64 64),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u95 Z1484 95),(R (R Z2964 u123 123) u125 125),(R u65 Z129 65)⟩,⟨Z515,Z1850,Z3536,Z515⟩,⟨(R u82 Z910 82),(R (R Z2196 u47 47) u59 59),Z3849,(R u82 Z910 82)⟩,⟨(R Z1229 u87 87),(R (R Z2645 u119 119) u123 123),Z4166,(R Z1229 u87 87)⟩⟩,⟨⟨(R u65 Z232 65),Z1535,Z3071,(R u65 Z232 65)⟩,⟨Z593,(R u98 Z1943 98),Z3616,Z593⟩,⟨(R u82 Z1009 82),(R u48 Z2236 48),Z3914,(R u82 Z1009 82)⟩,⟨(R u82 Z1316 82),(R Z2697 u114 114),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u39 (R u23 Z310 23) 39),(R (R Z1630 u31 31) u64 64),(R u63 (R u61 Z3137 61) 63),(R u39 (R u23 Z310 23) 39)⟩,⟨(R u109 Z651 109),Z2053,Z3704,(R u109 Z651 109)⟩,⟨(R u18 Z1089 18),(R (R (R u109 Z2323 109) u111 111) u125 125),(R (R Z3966 u15 15) u79 79),(R u18 Z1089 18)⟩,⟨Z1370,Z2782,Z1370,Z1370⟩⟩,⟨⟨(R u65 Z441 65),Z1782,Z3324,(R u65 Z441 65)⟩,⟨Z789,(R u34 Z2122 34),Z3774,Z789⟩,⟨Z1182,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z4063,Z1182⟩,⟨Z1430,(R (R Z2906 u119 119) u128 128),Z1430,Z1430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1438,Z2912,(R u65 Z25 65)⟩,⟨(R u65 Z450 65),(R u34 Z1815 34),Z3335,(R u65 Z450 65)⟩,⟨(R u48 Z796 48),(R u98 Z2151 98),Z3792,(R u48 Z796 48)⟩,⟨(R u23 Z1190 23),(R (R (R Z2513 u17 17) u33 33) u50 50),Z4075,(R u23 Z1190 23)⟩⟩,⟨⟨Z176,Z1503,Z2994,Z176⟩,⟨Z541,(R u109 Z1898 109),Z3553,Z541⟩,⟨Z953,(R (R Z2219 u111 111) u123 123),Z3863,Z953⟩,⟨Z1265,Z2665,Z1265,Z1265⟩⟩,⟨⟨Z244,Z1541,Z3111,Z244⟩,⟨Z605,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3632,Z605⟩,⟨(R u23 Z1038 23),Z2253,Z3924,(R u23 Z1038 23)⟩,⟨(R u82 Z1328 82),Z2733,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z400,(R u34 Z1723 34),(R u61 Z3184 61),Z400⟩,⟨(R u109 Z664 109),Z2068,Z3722,(R u109 Z664 109)⟩,⟨(R u82 Z1113 82),Z2329,(R (R Z3978 u15 15) u79 79),(R u82 Z1113 82)⟩,⟨Z1398,Z2793,Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1447,Z2946,(R u65 Z116 65)⟩,⟨Z472,(R u98 Z1829 98),Z3439,Z472⟩,⟨Z817,(R u98 Z2160 98),Z3826,Z817⟩,⟨Z1222,Z2594,Z4153,Z1222⟩⟩,⟨⟨(R Z190 u66 66),Z1515,Z3001,(R Z190 u66 66)⟩,⟨Z548,(R u34 Z1911 34),Z3572,Z548⟩,⟨(R u18 Z983 18),(R u48 Z2224 48),Z3869,(R u18 Z983 18)⟩,⟨Z1277,Z2680,Z1277,Z1277⟩⟩,⟨⟨Z287,Z1547,(R (R Z3120 u123 123) u128 128),Z287⟩,⟨Z612,Z2011,Z3641,Z612⟩,⟨Z1059,Z2265,Z3935,Z1059⟩,⟨Z1337,(R (R Z2748 u119 119) u125 125),Z1337,Z1337⟩⟩,⟨⟨Z404,(R u98 Z1739 98),Z3222,Z404⟩,⟨Z716,Z2094,Z3760,Z716⟩,⟨(R u82 Z1120 82),(R u109 Z2361 109),Z4044,(R u82 Z1120 82)⟩,⟨Z1403,(R (R Z2880 u55 55) u64 64),Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1478,(R (R Z2960 u123 123) u125 125),(R u65 Z126 65)⟩,⟨Z498,(R u98 Z1839 98),Z3496,Z498⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R Z2191 u47 47) u59 59),Z3831,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1226,(R (R Z2620 u55 55) u59 59),Z4159,Z1226⟩⟩,⟨⟨(R u65 Z225 65),Z1532,(R Z3013 u114 114),(R u65 Z225 65)⟩,⟨(R Z564 u79 79),(R u98 Z1937 98),Z3579,(R Z564 u79 79)⟩,⟨(R u82 Z1000 82),(R u48 Z2230 48),(R (R Z3897 u15 15) u79 79),(R u82 Z1000 82)⟩,⟨(R Z1287 u81 81),Z2691,(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨(R Z296 u66 66),(R u127 (R u95 Z1592 95) 127),(R u63 (R u61 Z3126 61) 63),(R Z296 u66 66)⟩,⟨Z616,(R u48 (R u39 Z2019 39) 48),Z3680,Z616⟩,⟨Z1076,(R u109 Z2307 109),Z3955,Z1076⟩,⟨(R (R Z1366 u31 31) u59 59),Z2753,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z420 1),(R u39 Z1763 39),(R (R Z3226 u125 125) u128 128),(R u1 Z420 1)⟩,⟨Z721,Z2106,Z3765,Z721⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),(R u109 Z2365 109),Z4059,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩,⟨Z1423,Z2897,Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u95 Z1485 95),Z2965,(R u65 Z130 65)⟩,⟨Z520,Z1852,Z3539,Z520⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2198,Z3854,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R Z1230 u87 87),(R (R Z2646 u119 119) u123 123),(R Z1230 u87 87),(R Z1230 u87 87)⟩⟩,⟨⟨(R u65 Z233 65),Z1536,(R (R Z3092 u59 59) u64 64),(R u65 Z233 65)⟩,⟨Z594,(R u98 Z1944 98),Z3617,Z594⟩,⟨(R u82 Z1011 82),Z2239,Z3917,(R u82 Z1011 82)⟩,⟨(R u82 Z1319 82),(R Z2699 u114 114),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u39 (R u23 Z316 23) 39),(R (R Z1631 u31 31) u64 64),(R u63 (R u61 Z3139 61) 63),(R u39 (R u23 Z316 23) 39)⟩,⟨Z652,Z2056,Z3706,Z652⟩,⟨(R u82 Z1103 82),(R (R (R u109 Z2325 109) u111 111) u125 125),(R (R Z3970 u15 15) u79 79),(R u82 Z1103 82)⟩,⟨(R u95 Z1384 95),Z2783,(R u95 Z1384 95),(R u95 Z1384 95)⟩⟩,⟨⟨(R u65 Z443 65),Z1792,Z3325,(R u65 Z443 65)⟩,⟨(R u48 Z790 48),(R u34 Z2125 34),Z3784,(R u48 Z790 48)⟩,⟨(R u23 Z1184 23),(R (R u48 (R Z2458 u47 47) 48) u64 64),Z4064,(R u23 Z1184 23)⟩,⟨Z1432,(R (R Z2907 u119 119) u128 128),Z1432,Z1432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1439,(R u61 Z2917 61),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u98 Z1826 98),Z3337,(R u65 Z452 65)⟩,⟨(R u48 Z797 48),(R u98 Z2152 98),Z3794,(R u48 Z797 48)⟩,⟨(R u23 Z1191 23),Z2525,Z4077,(R u23 Z1191 23)⟩⟩,⟨⟨Z184,Z1512,Z2995,Z184⟩,⟨Z542,(R (R Z1901 u97 97) u103 103),Z3559,Z542⟩,⟨Z963,(R (R Z2221 u111 111) u123 123),Z3864,Z963⟩,⟨Z1267,(R Z2670 u50 50),Z1267,Z1267⟩⟩,⟨⟨Z275,Z1542,Z3112,Z275⟩,⟨Z606,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3635,Z606⟩,⟨(R Z1048 u17 17),Z2257,Z3925,(R Z1048 u17 17)⟩,⟨(R u82 Z1329 82),Z2736,(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨Z401,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u61 Z3187 61),Z401⟩,⟨(R Z665 u79 79),(R (R Z2089 u33 33) u45 45),Z3724,(R Z665 u79 79)⟩,⟨(R u82 Z1114 82),(R u48 Z2341 48),(R (R Z3979 u15 15) u79 79),(R u82 Z1114 82)⟩,⟨Z1399,Z2794,Z1399,Z1399⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u95 Z1474 95),Z2948,(R u65 Z117 65)⟩,⟨Z486,(R u98 Z1836 98),Z3488,Z486⟩,⟨Z820,(R u98 Z2161 98),Z3828,Z820⟩,⟨Z1223,(R (R Z2615 u55 55) u59 59),Z4154,Z1223⟩⟩,⟨⟨(R u1 Z206 1),Z1516,Z3003,(R u1 Z206 1)⟩,⟨Z554,(R u34 Z1916 34),Z3575,Z554⟩,⟨(R u82 Z997 82),Z2226,Z3881,(R u82 Z997 82)⟩,⟨Z1280,Z2681,Z1280,Z1280⟩⟩,⟨⟨Z288,Z1551,(R (R Z3122 u123 123) u128 128),Z288⟩,⟨Z613,(R u48 (R u39 Z2013 39) 48),Z3661,Z613⟩,⟨Z1069,Z2269,Z3936,Z1069⟩,⟨Z1341,(R (R Z2750 u119 119) u125 125),Z1341,Z1341⟩⟩,⟨⟨Z405,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3223,Z405⟩,⟨Z718,(R u109 Z2096 109),Z3762,Z718⟩,⟨(R u82 Z1121 82),(R u109 Z2362 109),Z4048,(R u82 Z1121 82)⟩,⟨Z1404,(R (R Z2881 u55 55) u64 64),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1479,(R (R Z2961 u123 123) u125 125),(R u65 Z127 65)⟩,⟨(R Z510 u66 66),(R u98 Z1840 98),Z3517,(R Z510 u66 66)⟩,⟨(R u82 Z906 82),(R (R Z2193 u47 47) u59 59),Z3832,(R u82 Z906 82)⟩,⟨Z1227,(R (R Z2641 u119 119) u123 123),Z4160,Z1227⟩⟩,⟨⟨(R u65 Z226 65),Z1533,(R Z3015 u114 114),(R u65 Z226 65)⟩,⟨Z588,(R u98 Z1938 98),Z3613,Z588⟩,⟨(R u82 Z1007 82),Z2231,Z3902,(R u82 Z1007 82)⟩,⟨Z1288,Z2693,Z1288,Z1288⟩⟩,⟨⟨(R Z298 u66 66),(R u95 (R (R Z1600 u79 79) u87 87) 95),(R u63 (R u61 Z3128 61) 63),(R Z298 u66 66)⟩,⟨Z617,(R u48 (R u39 Z2020 39) 48),Z3684,Z617⟩,⟨(R u18 Z1081 18),(R u109 Z2309 109),(R (R Z3964 u15 15) u79 79),(R u18 Z1081 18)⟩,⟨(R (R Z1367 u31 31) u59 59),(R Z2778 u50 50),(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u1 Z421 1),Z1780,(R (R Z3227 u125 125) u128 128),(R u1 Z421 1)⟩,⟨Z723,(R u109 Z2109 109),Z3769,Z723⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2375,Z4060,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩,⟨Z1424,Z2898,Z1424,Z1424⟩⟩⟩,⟨⟨⟨Z172,(R u95 Z1487 95),Z2978,Z172⟩,⟨Z522,(R (R Z1877 u33 33) u45 45),Z3540,Z522⟩,⟨Z917,Z2211,Z3858,Z917⟩,⟨(R Z1231 u87 87),Z2647,(R Z1231 u87 87),(R Z1231 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1538,(R (R Z3093 u59 59) u64 64),(R u65 Z237 65)⟩,⟨Z595,(R u98 Z1948 98),Z3618,Z595⟩,⟨(R u82 Z1012 82),(R u48 Z2241 48),Z3918,(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),Z2700,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u39 (R u23 Z319 23) 39),(R u95 Z1633 95),(R u61 (R Z3149 u45 45) 61),(R u39 (R u23 Z319 23) 39)⟩,⟨(R u109 Z653 109),(R (R Z2058 u103 103) u112 112),Z3716,(R u109 Z653 109)⟩,⟨(R u82 Z1107 82),(R (R (R u109 Z2326 109) u111 111) u125 125),(R (R Z3975 u15 15) u79 79),(R u82 Z1107 82)⟩,⟨(R Z1391 u123 123),Z2787,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1794 u97 97) u103 103),Z3327,(R u65 Z446 65)⟩,⟨(R u48 Z792 48),(R u34 Z2137 34),Z3787,(R u48 Z792 48)⟩,⟨(R u23 Z1186 23),(R (R u48 (R Z2459 u47 47) 48) u64 64),Z4068,(R u23 Z1186 23)⟩,⟨Z1433,(R (R Z2909 u119 119) u128 128),Z1433,Z1433⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
