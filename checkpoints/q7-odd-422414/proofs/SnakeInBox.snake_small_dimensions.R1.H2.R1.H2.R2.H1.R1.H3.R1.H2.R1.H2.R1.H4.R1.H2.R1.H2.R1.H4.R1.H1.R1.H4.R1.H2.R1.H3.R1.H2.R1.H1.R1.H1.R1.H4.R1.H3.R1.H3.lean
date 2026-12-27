import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2048960 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 16241279011) (lf 90119) (lf 90119)) (lf 12550774955) (lf 6241755211) (lf 1121530463204868280)) (node (node (lf 43433863536647) (lf 704590) (lf 43433863536647) (lf 43433863536647)) (lf 132504104607917) (lf 14832803989) (lf 3211559)) (node (lf 47832447049751) (lf 1515577) (lf 1908965) (lf 3342691)) (node (lf 319523) (lf 139101174472877) (lf 62129722695729) (lf 12482723864))) (node (node (node (lf 4765048839) (lf 131953073193006) (lf 4765048839) (lf 4765048839)) (lf 11611234445) (lf 44535523106831) (lf 139104664527037)) (node (node (lf 97317584773263) (lf 16912449622) (lf 97317584773263) (lf 97317584773263)) (lf 102816619602099) (lf 66526963769417) (lf 3424567)) (node (lf 10537361547) (lf 136901614297269) (lf 1908841) (lf 3506545)) (node (lf 1876141) (lf 106115490054304) (lf 7852679267) (lf 102265050841116))) (node (node (node (lf 1812045835) (lf 138550679928886) (lf 1812045835) (lf 1812045835)) (lf 97318524477583) (lf 62128917192777) (lf 3350935)) (node (node (lf 3422724115) (lf 16913309820) (lf 3422724115) (lf 3422724115)) (lf 7852171315) (lf 120960373571738) (lf 3260741)) (node (lf 8117414157133615939724) (lf 11584825526706189451290) (lf 132506789159081) (lf 3309947)) (node (lf 127004935774343) (lf 1630279) (lf 66528306159701) (lf 12214255646))) (node (node (node (lf 42334217805837) (lf 12885688384) (lf 42334217805837) (lf 42334217805837)) (lf 62125695688721) (lf 133055135768722) (lf 3244315)) (node (lf 29139004497941) (lf 1499191) (lf 53332555800657) (lf 3424599)) (node (lf 35736342749201) (lf 68723839311925) (lf 68727060930637) (lf 9664315408)) (node (lf 11879653543) (lf 14027399367) (lf 9298276040562678857908) (lf 12214255651)))) (node (node (node (node (lf 1335431) (lf 16912449571) (lf 1335431) (lf 1335431)) (lf 11745452171) (lf 7315628109) (lf 207816020082746)) (node (node (lf 79174434898054) (lf 15435874382) (lf 79174434898054) (lf 79174434898054)) (lf 132503030800529) (lf 1540278906820018198) (lf 3309867)) (node (lf 84628054252200188107210772) (lf 35737953558553) (lf 57731273252903) (lf 3506535)) (node (lf 1368227) (lf 7084401006900703232156) (lf 1657386792527724592) (lf 704536))) (node (node (node (lf 11208351879) (lf 102266795671606) (lf 11208351879) (lf 11208351879)) (lf 15906250925) (lf 1504246261309063182) (lf 139104597409980)) (node (node (lf 114909770817677) (lf 16241279072) (lf 114909770817677) (lf 114909770817677)) (lf 133603213615283) (lf 16644776148) (lf 3359035)) (node (lf 837755303000948874) (lf 136902151184565) (lf 66528037642313) (lf 3342709)) (node (lf 30239724216359) (lf 614467) (lf 7718199347) (lf 10469687324))) (node (node (node (lf 5033385995) (lf 12482953274) (lf 5033385995) (lf 5033385995)) (lf 792729753094504590) (lf 132505178546321) (lf 3547567)) (node (node (lf 3422773267) (lf 138553901154406) (lf 3422773267) (lf 3422773267)) (lf 7852236853) (lf 68725987057741) (lf 3162443)) (node (lf 1288047087694594070) (lf 102816351084699) (lf 9150634525732254580904) (lf 3416479)) (node (lf 127005875298439) (lf 47834057990151) (lf 139104933028083) (lf 639006))) (node (node (node (lf 112711552835723) (lf 131954281152576) (lf 112711552835723) (lf 112711552835723)) (lf 62126769446953) (lf 7852433491) (lf 3359007)) (node (lf 116558702747794) (lf 1396146674501828630) (lf 1585320401323098144) (lf 3244381)) (node (lf 35736342732825) (lf 106115557187765) (lf 16980517101) (lf 15369109520)) (node (lf 12416589993) (lf 14564335817) (lf 1693419988130267224) (lf 12885426211)))) (node (node (node (node (lf 89070240874630) (lf 105564793733166) (lf 89070240874630) (lf 89070240874630)) (lf 4094009387) (lf 14832738507) (lf 8389566525)) (node (node (lf 1187857) (lf 16912449614) (lf 1187857) (lf 1187857)) (lf 8855301943827497320592) (lf 53332287348809) (lf 3506479)) (node (lf 17044376608779) (lf 66524279136281) (lf 1612345298024710182) (lf 3342697)) (node (lf 10773348927599370633250) (lf 35738222010417) (lf 132507057660081) (lf 16107044888))) (node (node (node (lf 13356032135) (lf 12214517814) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 53331750412365) (lf 1139544861982818492)) (node (node (lf 6493974569610265067656) (lf 15436914790) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 133602945163411) (lf 1810587) (lf 3408193)) (node (lf 85835946946058649289785356) (lf 1116998273120764072) (lf 108807751488355205353373736) (lf 3449251)) (node (lf 88858040197222780681601030) (lf 11953940565911115726914) (lf 133605898215603) (lf 126454307012636))) (node (node (node (lf 13624254603) (lf 126456320278586) (lf 13624254603) (lf 13624254603)) (lf 1450033) (lf 131955422724240) (lf 3522833)) (node (node (lf 10403094675) (lf 136355683172466) (lf 10403094675) (lf 10403094675)) (lf 12685058227) (lf 16980353237) (lf 3359055)) (node (lf 1318945) (lf 846779546229620890) (lf 15906463915) (lf 9663922192)) (node (lf 8486322021408760414342) (lf 13423403142) (lf 139104664576181) (lf 1875998))) (node (node (node (lf 1171471) (lf 639043) (lf 1171471) (lf 1171471)) (lf 132503030849709) (lf 6241820693) (lf 3490079)) (node (lf 17044108140551) (lf 101717107957911) (lf 13060808269526108487714) (lf 3440993)) (node (lf 53330676293661) (lf 103916399665309) (lf 16980484269) (lf 136349106503696)) (node (lf 8560118009301034123400) (lf 14564270217) (lf 136905641238745) (lf 704547)))) (node (node (node (node (lf 4764803079) (lf 11677728814) (lf 4764803079) (lf 4764803079)) (lf 7315267629) (lf 14027432077) (lf 68727329366109)) (node (node (lf 44533509398537) (lf 15435874390) (lf 44533509398537) (lf 44533509398537)) (lf 32439284441139) (lf 66526426882073) (lf 3309875)) (node (lf 10404224881745549475850) (lf 35737953443865) (lf 127558852821158) (lf 3375473)) (node (lf 1417385) (lf 1441187618644951072) (lf 132506990543024) (lf 10469228572))) (node (node (node (lf 9740205152083657170950) (lf 126456051843126) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1360113478899417102) (lf 53331750412305) (lf 3260675)) (node (node (lf 7674638256168252850312) (lf 16242221170) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 8929061900174174208146) (lf 1728715) (lf 3522881)) (node (lf 121506840682645) (lf 4094124059) (lf 136904835915977) (lf 3162491)) (node (lf 96218610196615) (lf 1745101) (lf 1099011914909499570) (lf 138548935098396))) (node (node (node (lf 11476885643) (lf 138550948364346) (lf 11476885643) (lf 11476885643)) (lf 35737416622121) (lf 63227757748243) (lf 3424537)) (node (lf 14161207443) (lf 16443187381) (lf 16980353181) (lf 3539279)) (node (lf 53328528793629) (lf 35738222026797) (lf 15839346858) (lf 100065222246416)) (node (lf 7046766631) (lf 7047028807) (lf 139104664330421) (lf 16643981342))) (node (node (node (lf 25840603750411) (lf 16107044931) (lf 25840603750411) (lf 25840603750411)) (lf 106114751783057) (lf 16443416787) (lf 3260709)) (node (lf 30238650327059) (lf 101167352135846) (lf 860261) (lf 3539297)) (node (lf 106113677893777) (lf 139100906021021) (lf 132507057627309) (lf 286744)) (node (lf 102816082665643) (lf 1486229663507824650) (lf 136905574121688) (lf 15435874339))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16241680498) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11611234443) (lf 7315497035) (lf 1024115)) (node (node (lf 43433863667727) (lf 786510) (lf 43433863667727) (lf 43433863667727)) (lf 132503030833297) (lf 1540279456911474758) (lf 3309863)) (node (lf 10134634630) (lf 35737953558581) (lf 1941733) (lf 3359079)) (node (lf 352291) (lf 139101174472861) (lf 62129454063665) (lf 12885426200))) (node (node (node (lf 10134560903) (lf 133052584837166) (lf 10134560903) (lf 10134560903)) (lf 15906218155) (lf 43435743043599) (lf 139104664395965)) (node (node (lf 114909770817679) (lf 1876064) (lf 114909770817679) (lf 114909770817679)) (lf 100617462112403) (lf 53332287234073) (lf 3473719)) (node (lf 12550643867) (lf 106115288719529) (lf 66528037642343) (lf 3539313)) (node (lf 1876149) (lf 106115489988768) (lf 7852679251) (lf 105563585773596))) (node (node (node (lf 1812062219) (lf 105565599039546) (lf 1812062219) (lf 1812062219)) (lf 96218744414351) (lf 53331750363153) (lf 3449251)) (node (node (lf 1812127763) (lf 131956831289446) (lf 1812127763) (lf 1812127763)) (lf 4094107701) (lf 1810525) (lf 3293509)) (node (lf 8117414155484147122316) (lf 103916399648939) (lf 136904835670185) (lf 3342715)) (node (lf 100617059360903) (lf 47834058006599) (lf 68727597867093) (lf 12482723870))) (node (node (node (lf 9887797121271134789642) (lf 12885729344) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416605713) (lf 1744981) (lf 3277083)) (node (lf 46731190542357) (lf 31339772796951) (lf 53332555800609) (lf 3473751)) (node (lf 53328528793617) (lf 35738221912093) (lf 68727060930605) (lf 9664380944)) (node (lf 12416524455) (lf 14564270279) (lf 2039929) (lf 12215148598)))) (node (node (node (node (lf 1204363) (lf 16912769148) (lf 1204363) (lf 1204363)) (lf 12550758539) (lf 6241755149) (lf 2072701)) (node (node (lf 95667176464522) (lf 16107044942) (lf 95667176464522) (lf 95667176464522)) (lf 132504104607889) (lf 1777753) (lf 3359023)) (node (lf 84628054252200188107210760) (lf 66524816023607) (lf 1612345848116297798) (lf 3539303)) (node (lf 1400995) (lf 9298010295745849426076) (lf 1657386792259289136) (lf 786456))) (node (node (node (lf 13355835527) (lf 105565330604086) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 1504246261309030414) (lf 139104597278908)) (node (node (lf 114910844559501) (lf 16643981408) (lf 114910844559501) (lf 114910844559501)) (lf 133602810945683) (lf 16644776136) (lf 3391803)) (node (lf 1286173) (lf 136902151184553) (lf 66528037642281) (lf 3252619)) (node (lf 56628540153895) (lf 680003) (lf 134706483716307) (lf 10469769244))) (node (node (node (lf 5033517067) (lf 12483035194) (lf 5033517067) (lf 5033517067)) (lf 96768768688270) (lf 131955422757064) (lf 3326217)) (node (node (lf 5570256915) (lf 133057014022256) (lf 5570256915) (lf 5570256915)) (lf 7852171285) (lf 53332555702301) (lf 3244363)) (node (lf 1288047087694594062) (lf 103366643826858) (lf 9150666052578913616040) (lf 3383707)) (node (lf 6715398561535624495238) (lf 98531217785703672605851654) (lf 136905641320661) (lf 704542))) (node (node (node (lf 112710479126669) (lf 133053792796736) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446929) (lf 5704933397) (lf 3408159)) (node (lf 116560313360530) (lf 1396146674501730326) (lf 1585320401323032608) (lf 3318163)) (node (lf 53328528777241) (lf 106115557187757) (lf 16175177933) (lf 126453501706256)) (node (lf 15637815465) (lf 15638077641) (lf 1693419988130267192) (lf 12886237248)))) (node (node (node (node (lf 1105927) (lf 11677491246) (lf 1105927) (lf 1105927)) (lf 3020251149) (lf 15906480331) (lf 8389501021)) (node (node (lf 44531361898505) (lf 786518) (lf 44531361898505) (lf 44531361898505)) (lf 8855301943827497287824) (lf 66526963769431) (lf 3522863)) (node (lf 32437673631771) (lf 35737953542169) (lf 128108608643239) (lf 3244397)) (node (lf 1384611) (lf 1441187618913452080) (lf 132506789224625) (lf 16241279000))) (node (node (node (lf 7305658333200028598407) (lf 12214599734) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349415) (lf 62127843434573) (lf 3162371)) (node (node (lf 7674566190327676371080) (lf 16107044965) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 133603213598867) (lf 14832787659) (lf 3440961)) (node (lf 103914654638235) (lf 1531963) (lf 136905372803303) (lf 3473785)) (node (lf 88859811084653856798556166) (lf 1679561) (lf 134156727894226) (lf 131951865233436))) (node (node (node (lf 10403045515) (lf 131953878499386) (lf 10403045515) (lf 10403045515)) (lf 35737416622125) (lf 1728595) (lf 3178773)) (node (node (lf 12013707411) (lf 138554706460786) (lf 12013707411) (lf 12013707411)) (lf 12148170901) (lf 14832803997) (lf 3440975)) (node (lf 18144022470681) (lf 102816283967642) (lf 15235375275) (lf 9663963152)) (node (lf 1384489) (lf 15436669062) (lf 134706483601589) (lf 15435874334))) (node (node (node (lf 25840603766799) (lf 704579) (lf 25840603766799) (lf 25840603766799)) (lf 106114751783081) (lf 7852433429) (lf 3522847)) (node (lf 30238650343447) (lf 101717107859607) (lf 16309346531) (lf 3473761)) (node (lf 53328528744465) (lf 139100906021045) (lf 15906480301) (lf 138548129792016)) (node (lf 1400875) (lf 15638012041) (lf 136905641238713) (lf 1335382)))) (node (node (node (node (lf 1543626759) (lf 11677769774) (lf 1543626759) (lf 1543626759)) (lf 7315234829) (lf 15906611405) (lf 68727329235005)) (node (node (lf 82209907429036952849072140) (lf 16107044950) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 32439284424723) (lf 66526963769429) (lf 3326259)) (node (lf 102814874558611) (lf 66524816023593) (lf 1044962122311188646) (lf 3441009)) (node (lf 1482921) (lf 106115557171377) (lf 132506722107568) (lf 10469269532))) (node (node (node (lf 110512261177481) (lf 131953610063926) (lf 110512261177481) (lf 110512261177481)) (lf 1360113478899384334) (lf 62127843434513) (lf 3285391)) (node (node (lf 7674638256168252833928) (lf 16643981413) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1482805) (lf 1728667) (lf 3547567)) (node (lf 103914654638221) (lf 3959840811) (lf 136904835915945) (lf 3187075)) (node (lf 127005338443943) (lf 1876173) (lf 133605831098546) (lf 286750))) (node (node (node (lf 13624369291) (lf 12885450816) (lf 13624369291) (lf 13624369291)) (lf 62125695688745) (lf 12470512450370236071954) (lf 3490073)) (node (lf 12013756563) (lf 16443220149) (lf 139103053717661) (lf 3277139)) (node (lf 18144022437905) (lf 35738222026781) (lf 129757540335786) (lf 102264245534736)) (node (lf 3825606697) (lf 5436416009) (lf 9298276040563618513076) (lf 16912449566))) (node (node (node (lf 43432789794827) (lf 16241279043) (lf 43432789794827) (lf 43432789794827)) (lf 132504104607919) (lf 14832836821) (lf 3309861)) (node (lf 47830836371475) (lf 101167352135830) (lf 893029) (lf 3162467)) (node (lf 10805805200) (lf 106115557138589) (lf 139104127393965) (lf 1335320)) (node (lf 96218878664843) (lf 1679563) (lf 136905574121656) (lf 15436374118))))) (node (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (lf 102816082649227) (lf 5167996941) (lf 1024059)) (node (node (lf 96216999387275) (lf 827470) (lf 96216999387275) (lf 96216999387275)) (lf 106114751733905) (lf 1540279456911474710) (lf 3326247)) (node (lf 12215050386) (lf 66524279136309) (lf 2007269) (lf 3424615)) (node (lf 417827) (lf 139100905971869) (lf 1657386792527921232) (lf 548888))) (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (lf 12685025453) (lf 1504246261309063238) (lf 139104127525053)) (node (node (lf 114910844559503) (lf 15435874400) (lf 114910844559503) (lf 114910844559503)) (lf 133602945179827) (lf 66526963769369) (lf 3506487)) (node (lf 12550627475) (lf 136902151184567) (lf 62129454243913) (lf 3277173)) (node (lf 1026919682631073954) (lf 106115221553312) (lf 7852679219) (lf 10469531676))) (node (node (node (lf 2885804043) (lf 12482797626) (lf 2885804043) (lf 2885804043)) (lf 792729753094504590) (lf 62128917192721) (lf 3482023)) (node (node (lf 3422740499) (lf 133056342933606) (lf 3422740499) (lf 3422740499)) (lf 7852204085) (lf 68725987057749) (lf 3342661)) (node (lf 17044242358287) (lf 103916399648923) (lf 9150666052579048063144) (lf 3375485)) (node (lf 127005875364007) (lf 56630151028807) (lf 68727597867061) (lf 12885426206))) (node (node (node (lf 86321394720907) (lf 15369502784) (lf 86321394720907) (lf 86321394720907)) (lf 62126769446957) (lf 5973385299) (lf 3326235)) (node (lf 10182981059645284720658) (lf 31339772698647) (lf 53332555735073) (lf 3490135)) (node (lf 53330676293663) (lf 68723839311917) (lf 62129722466349) (lf 9664462864)) (node (lf 11342766217) (lf 15638012103) (lf 66528306077753) (lf 12482723875)))) (node (node (node (node (lf 1335435) (lf 100067235512366) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 100344827939109294114947084) (lf 8389566573)) (node (node (lf 95667176464518) (lf 16241279054) (lf 95667176464518) (lf 95667176464518)) (lf 7084346957107568115856) (lf 53332287348821) (lf 3440943)) (node (lf 1269787) (lf 31339772715033) (lf 1612345848116297766) (lf 3178857)) (node (lf 1466531) (lf 9298023808193998979228) (lf 132507057856721) (lf 1875992))) (node (node (node (lf 11208417415) (lf 12214362166) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 1504245711217672206) (lf 139104060407996)) (node (node (lf 97317584773257) (lf 16912449632) (lf 97317584773257) (lf 97317584773257)) (lf 102816619585683) (lf 1810643) (lf 3350935)) (node (lf 33537051025429) (lf 864792845495992488) (lf 108807456308923179341512744) (lf 3375481)) (node (lf 56628540203047) (lf 811075) (lf 134706483716275) (lf 10469810204))) (node (node (node (lf 9597722763) (lf 12483076154) (lf 9597722763) (lf 9597722763)) (lf 96768768655502) (lf 114912656949392) (lf 3293453)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 93091568025198314593337364) (lf 68725987057693) (lf 3342667)) (node (lf 1288047087694561294) (lf 103366643826842) (lf 15906660555) (lf 9663873040)) (node (lf 8486322024707362447522) (lf 98531217821732469624815622) (lf 136905641320629) (lf 786462))) (node (node (node (lf 918828891648401546) (lf 136352327729216) (lf 918828891648401546) (lf 918828891648401546)) (lf 106114751783085) (lf 6241853525) (lf 3440927)) (node (lf 1237015) (lf 1396146124410372118) (lf 1585320401054597152) (lf 3375457)) (node (lf 35736342732817) (lf 106115557187741) (lf 16175177901) (lf 131951059927056)) (node (lf 15637881001) (lf 14027399305) (lf 1693419988130136120) (lf 639011)))) (node (node (node (node (lf 1006706695) (lf 11677581358) (lf 1006706695) (lf 1006706695)) (lf 7315234859) (lf 14832771277) (lf 8389500989)) (node (node (lf 26940249612303) (lf 827478) (lf 26940249612303) (lf 26940249612303)) (lf 8855301943827363070096) (lf 53332287348761) (lf 3162419)) (node (lf 32437673615379) (lf 66524816023605) (lf 127008828350631) (lf 3309933)) (node (lf 1417379) (lf 1441187618913452064) (lf 132506990739664) (lf 16643981336))) (node (node (node (lf 40133852274697) (lf 12214640694) (lf 40133852274697) (lf 40133852274697)) (lf 26941189316623) (lf 53331750412361) (lf 3187075)) (node (node (lf 7674638247921714299016) (lf 16108003440) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 6863008549520194945170) (lf 14832787611) (lf 3473729)) (node (lf 121506840682651) (lf 4094124083) (lf 132506789404873) (lf 3506553)) (node (lf 88859811120682653817520134) (lf 1745097) (lf 134156727894194) (lf 133051376877596))) (node (node (node (lf 11476787339) (lf 133053390143546) (lf 11476787339) (lf 11476787339)) (lf 26941189365777) (lf 63227757764691) (lf 3326229)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 16443154611) (lf 16980353229) (lf 3457359)) (node (lf 18144022470673) (lf 1548349) (lf 15839543498) (lf 10939924496)) (node (lf 3825541159) (lf 1646665) (lf 139104933028053) (lf 16107044894))) (node (node (node (lf 43432789811215) (lf 786499) (lf 43432789811215) (lf 43432789811215)) (lf 97318524493969) (lf 14564368595) (lf 3178789)) (node (lf 47830836387863) (lf 100617327796375) (lf 1089997568963535010) (lf 3490145)) (node (lf 53330676293657) (lf 103916399599773) (lf 139104396091597) (lf 10469212184)) (node (lf 32438747488267) (lf 8560262142083443769480) (lf 136905641107641) (lf 1335392)))) (node (node (node (node (lf 2617368583) (lf 15369355310) (lf 2617368583) (lf 2617368583)) (lf 11879686315) (lf 15906480269) (lf 14020088509751603462204)) (node (node (lf 82209907429036952849072136) (lf 16241279062) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 63225878470707) (lf 53332287332377) (lf 3375413)) (node (lf 10537361555) (lf 66524816023577) (lf 127558852591782) (lf 3457393)) (node (lf 1876137) (lf 106115557105825) (lf 1085497268139327664) (lf 95667980976156))) (node (node (node (lf 92368641532038) (lf 133053121708086) (lf 92368641532038) (lf 92368641532038)) (lf 1360112928808026126) (lf 62128917192781) (lf 3293443)) (node (node (lf 1204243) (lf 16644874360) (lf 1204243) (lf 1204243)) (lf 3825639475) (lf 1663131) (lf 3178821)) (node (lf 121508719763613) (lf 3959840795) (lf 136905372803273) (lf 3219847)) (node (lf 100616656707719) (lf 1876181) (lf 2007157) (lf 1335326))) (node (node (node (lf 13624500363) (lf 12885540928) (lf 13624500363) (lf 13624500363)) (lf 35737416622097) (lf 16309199059) (lf 3522841)) (node (lf 14161240211) (lf 16443154581) (lf 139103053652125) (lf 3342675)) (node (lf 35736342749209) (lf 68723839311931) (lf 15168258218) (lf 105562780467216)) (node (lf 3288670217) (lf 7047159881) (lf 9150688575524852891828) (lf 11677319203))) (node (node (node (lf 25840603750407) (lf 16643981379) (lf 25840603750407) (lf 25840603750407)) (lf 132503030849681) (lf 16443449557) (lf 3326245)) (node (lf 30238650327047) (lf 101167352037526) (lf 958565) (lf 3260771)) (node (lf 12886220956) (lf 139101174472885) (lf 9298240007367613317292) (lf 11677319192)) (node (lf 11745468587) (lf 1663115) (lf 136905573990584) (lf 16107044899))))) (node (node (node (node (node (lf 1204359) (lf 16644333688) (lf 1204359) (lf 1204359)) (lf 12550791339) (lf 6241787981) (lf 942139)) (node (node (lf 96216999387271) (lf 1876046) (lf 96216999387271) (lf 96216999387271)) (lf 132504104607913) (lf 1540279456911376406) (lf 3162411)) (node (lf 12215050374) (lf 35737953558569) (lf 1892455) (lf 3457383)) (node (lf 811043) (lf 139100905906333) (lf 1657386792527921200) (lf 639000))) (node (node (node (lf 10134610055) (lf 138550143057966) (lf 10134610055) (lf 10134610055)) (lf 11879686285) (lf 12322785372643846045710) (lf 139104597410012)) (node (node (lf 97317584773261) (lf 16107044960) (lf 97317584773261) (lf 97317584773261)) (lf 102816485367955) (lf 14564360392) (lf 3522871)) (node (lf 12550627467) (lf 136901614297257) (lf 66527500755017) (lf 3309941)) (node (lf 1368103) (lf 581699) (lf 64329148424243) (lf 10469621788))) (node (node (node (lf 5033287691) (lf 12482887738) (lf 5033287691) (lf 5033287691)) (lf 96768768688294) (lf 132505178579089) (lf 3514795)) (node (node (lf 5570224147) (lf 136354877866086) (lf 5570224147) (lf 5570224147)) (lf 4094074901) (lf 53332555767837) (lf 3162439)) (node (lf 10551681742394114621454) (lf 103916399583387) (lf 8855486620552901755048) (lf 3391869)) (node (lf 127005338427527) (lf 56630687948871) (lf 112434676543674628493180980) (lf 548894))) (node (node (node (lf 95117487743115) (lf 126456722931776) (lf 95117487743115) (lf 95117487743115)) (lf 35737416572945) (lf 6241820755) (lf 3391773)) (node (lf 10182981059645553156114) (lf 1396146674501828646) (lf 1585320401323098192) (lf 3539287)) (node (lf 18143888220177) (lf 68723839311901) (lf 13429788191944442740780) (lf 9664503824)) (node (lf 15637749927) (lf 13490512009) (lf 66527500640313) (lf 12483584058)))) (node (node (node (node (lf 1335443) (lf 102266258800686) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 14027432139) (lf 8389566557)) (node (node (lf 95667109314694) (lf 16643981390) (lf 95667109314694) (lf 95667109314694)) (lf 8855234388183685070992) (lf 66526426882133) (lf 3457327)) (node (lf 17044376608787) (lf 66524279136297) (lf 1612345848116068390) (lf 3309929)) (node (lf 1859747) (lf 1581121) (lf 132507057856689) (lf 15435874328))) (node (node (node (lf 13355901063) (lf 12214452278) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 1712209) (lf 1139544861982818492)) (node (node (lf 114910844690577) (lf 15435874405) (lf 114910844690577) (lf 114910844690577)) (lf 133603213631667) (lf 1810635) (lf 3375425)) (node (lf 51131384569883) (lf 1116994424628740264) (lf 108807751456828358694338600) (lf 3424633)) (node (lf 56628540137479) (lf 696397) (lf 134706483585203) (lf 15369207836))) (node (node (node (lf 11476770955) (lf 15369453626) (lf 11476770955) (lf 11476770955)) (lf 96218677297294) (lf 131955422757008) (lf 3457297)) (node (node (lf 10134659219) (lf 138554572243056) (lf 10134659219) (lf 10134659219)) (lf 12416622771) (lf 12839492372788570325020) (lf 3391821)) (node (lf 1288046537603203086) (lf 103366643761306) (lf 15906660523) (lf 85771570872336)) (node (lf 8486285992611741450374) (lf 127007083520135) (lf 139104664576213) (lf 827422))) (node (node (node (lf 918828892453707914) (lf 138551351017536) (lf 918828892453707914) (lf 918828892453707914)) (lf 97318524526737) (lf 7852499029) (lf 3473695)) (node (lf 17044108140563) (lf 101717107957927) (lf 1859683) (lf 3408225)) (node (lf 53328528777233) (lf 139101174472891) (lf 16980484301) (lf 133050571571216)) (node (lf 15637749897) (lf 15638143177) (lf 1693419987324829752) (lf 1335374)))) (node (node (node (node (lf 2617319431) (lf 11677646894) (lf 2617319431) (lf 2617319431)) (lf 4094042157) (lf 15906513101) (lf 8389369917)) (node (node (lf 44533509398541) (lf 1876054) (lf 44533509398541) (lf 44533509398541)) (lf 1466419) (lf 66526426882121) (lf 3277107)) (node (lf 32437673615371) (lf 66524279119897) (lf 127558852821190) (lf 3285391)) (node (lf 1482915) (lf 1441187618913386528) (lf 132506990739632) (lf 16912449560))) (node (node (node (lf 9740205152083120300038) (lf 15369420854) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 1360113478899417126) (lf 62128917192783) (lf 3227907)) (node (node (lf 7674638256168252850316) (lf 16241279077) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 8929043885775664726162) (lf 14832722075) (lf 3506497)) (node (lf 103914386186381) (lf 4094124075) (lf 132506789404841) (lf 3539321)) (node (lf 100617059377319) (lf 1876169) (lf 134156727763122) (lf 136349911810076))) (node (node (node (lf 13624270987) (lf 136351925076026) (lf 13624270987) (lf 13624270987)) (lf 62125695688749) (lf 47834460741651) (lf 3375385)) (node (lf 12013723795) (lf 12685090997) (lf 14832738461) (lf 3490127)) (node (lf 35736342749213) (lf 35738222026805) (lf 15839543466) (lf 95667175669776)) (node (lf 2751782921) (lf 5436416071) (lf 139104933028021) (lf 16241279006))) (node (node (node (lf 43433863553039) (lf 15435874371) (lf 43433863553039) (lf 43433863553039)) (lf 132503030849705) (lf 14832804051) (lf 3195173)) (node (lf 47832447000599) (lf 828762948696850582) (lf 827491) (lf 3514795)) (node (lf 53330676293649) (lf 139100906021037) (lf 139104396091565) (lf 245784)) (node (lf 10994520700901422022666) (lf 1663051) (lf 136904835801273) (lf 1876131)))) (node (node (node (node (lf 4764852231) (lf 126455514972206) (lf 4764852231) (lf 4764852231)) (lf 12684992683) (lf 44535523139655) (lf 139104664527069)) (node (node (lf 88520417992845) (lf 16643981398) (lf 88520417992845) (lf 88520417992845)) (lf 92487031319405306755432466) (lf 66526426865689) (lf 3359031)) (node (lf 102814874558603) (lf 106115288719541) (lf 127008761233574) (lf 3482023)) (node (lf 1482925) (lf 106115490054320) (lf 1990771) (lf 100066027552796))) (node (node (node (lf 109962438189190) (lf 136351656640566) (lf 109962438189190) (lf 109962438189190)) (lf 97318524510375) (lf 53331750395921) (lf 3326211)) (node (node (lf 1812111379) (lf 16912449637) (lf 1812111379) (lf 1812111379)) (lf 3557187605) (lf 14161633435) (lf 3227973)) (node (lf 8117414157133615939732) (lf 3959775259) (lf 136905372803241) (lf 3277179)) (node (lf 127005875314855) (lf 125358554317000) (lf 68727597867123) (lf 11677319198))) (node (node (node (lf 7453250302387237781643) (lf 12885606464) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62126769446959) (lf 16309182611) (lf 3162395)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 1135028616360984732) (lf 3359063)) (node (lf 53328528793625) (lf 35738221977629) (lf 1941613) (lf 9664225296)) (node (lf 7046897705) (lf 5973286921) (lf 9298262528114529304756) (lf 11678277678))) (node (node (node (lf 43432789794823) (lf 16912449603) (lf 43432789794823) (lf 43432789794823)) (lf 106114751766673) (lf 16443482325) (lf 3162407)) (node (lf 47830836371463) (lf 100617260679318) (lf 1876195) (lf 3309923)) (node (lf 12886220944) (lf 106115557073053) (lf 1974385) (lf 12214255640)) (node (lf 102815948431499) (lf 1679437) (lf 136904768684216) (lf 16107462768))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x235e3b282611031 0x204246cc4fb0acd 0x1d7246dc26104d6 0x236e46d875704be) (w 0x1e4246ec4370849 0xfa41df48df863a 0x238e3a5870291c3 0x1abc334c74b0cd1)) (q (w 0x22aa473c14911cb 0x1aba474c8a50a46 0x12943c848eb8e96 0x1cca476c8cd114e) (w 0x1cce38385eb0c8a 0xe6435cc6490d71 0xe6432386b691df 0x4341a648f18ce2))) (q (q (w 0x23d6398872e91e7 0x23e62f588f78d66 0x1cc438d48fb8732 0x192439b471b8e5e) (w 0x145a47ec6730bda 0x1d2c34548ff89e6 0x240e39886f09203 0x241e27689058e5e)) (q (w 0x59427649098bda 0x243629185e89217 0x534487c6690dd9 0x244e3a5872c9223) (w 0x1cb248ac74b0dd9 0x2434285891791c6 0x1d2c35449198a46 0x246e32287068d53)))) (q (q (q (w 0x247617f81e305f5 0x1a7a345c8eb0d15 0x12943c448eb9226 0x24860f3854a923f) (w 0x1c62491c40f11c1 0x192433949258e96 0x1afc3958712924f 0x93a2b3c3b10ace)) (q (w 0x6b411b4713840e 0x24ae0f9834e9253 0x1c622d5c5ab0aa9 0x12643c5492d9202) (w 0x24c6086834e925f 0x19ba499c25f0731 0x1f0a49ac68f0e3e 0x20ea49bc7bf040e))) (q (q (w 0x1d9249cc8c3037e 0x162a49dc16502c2 0x1c641cc84ed0bce 0x422f3c6af0dda) (w 0x1a5249ec18d0566 0xc2c17346958e76 0x250616c85e0927f 0x250e12d852b0b0d)) (q (w 0x25162c289250e05 0x1c6e2f7871b0b0d 0x251e12580570ab1 0x25260fe82710ada) (w 0x23ca4a5c9350295 0x3cc0a648f386aa 0xb3c15a494d82be 0x87c1118628929f))))) (q (q (q (q (w 0x254e2b4859492a3 0x14624aac3830281 0x25662998957838a 0x15524adc5c90b6d) (w 0x23940a6495d8ad2 0xdb442c495f872e 0xde4421496190de 0x17e24b0c9610706)) (q (w 0x1fcc00849638a7a 0x259e37b86f492cb 0x25ae27589698d6e 0xe924b6c71f0da9) (w 0x1bdc36b496f850e 0x1a824b8c6910daf 0x243c27546a18c86 0x474090801092e7))) (q (q (w 0x1aae3a486aa8243 0x424bac96b072d 0x1fac00849779016 0x25e63fa80108fd7) (w 0x1b123f3c7e70021 0x25ee33e83b10c82 0x8ec347c6450d1d 0x1fdc008497d8d6a)) (q (w 0x1d2c34f47f7877e 0x260647b85ec92ff 0xbac4c1c97f0d5d 0x261e32386a4930b) (w 0x189a4c4c67105d6 0x1b824c5c5030a0a 0x263e336898d8e62 0x1d2c36f4991890e)))) (q (q (q (w 0x19b24cac72d1327 0x192439149978d42 0x261c17649998b16 0x1f8c008499b8ce2) (w 0x192632486928fc7 0x121c4cec98d0da5 0x9b41d1499f8856 0x227a4d1c3811343)) (q (w 0x269642f88310616 0xefa4d3c1c505fd 0x264c37649a989aa 0x1d1e3a487469357) (w 0x692323c6470ce1 0xc2c455467183ce 0x6924d6c83310c2 0x1fcc40b836904e6))) (q (q (w 0x26be1128849112e 0x51a4d8c26d0349 0x18ec34b41479322 0x69231dc679053e) (w 0xec233cc8970fe6 0x141431447f38d7a 0x202c0d249b38a06 0xe041d1480b9182)) (q (w 0x644320867c936b 0x44029824e8c83 0xd3c1a580db05de 0x17242fe467d83f2) (w 0x26e6093834e936f 0xd2a4d8c2731361 0x26ee1b5839f043a 0x17fc28285cd0ce1)))))) (q (q (q (q (q (w 0x16d2338c1890bfa 0x26fe27f89bd8a0a 0xd2a4e0c36f0699 0xe5a4e1c34d00b2) (w 0x81c12349c592d2 0x27261038558938f 0x16d24e5c27b073d 0x162c3c849cd8b92)) (q (w 0x27462798556939f 0x1b424e9c97d072d 0x275e37689d58e96 0x14cc46749d98856) (w 0x1c1428749db9192 0x277e2e485f893bb 0x27724f0c96d0cdd 0x14cc44c49dd8c86))) (q (q (w 0x15d42cc49e39136 0x6944d889b493cb 0x1fd445188ad1032 0x26d648d86e28feb) (w 0x279e1c082810745 0x27a60c4818d05f1 0x5324f5c2d105f1 0x267c3e449ed9322)) (q (w 0x27ac4d849ef8f96 0x14724d8c9e9038a 0x71412749e9838a 0x1f5c15787c293d7) (w 0x27c63ed86030c0a 0x27ce3da835b10a9 0x5324fac5230a1d 0x10ac44049f791e2)))) (q (q (q (w 0x191437086d5090e 0x534336866f0c86 0x1f7c008464393de 0x217c4cf885c93df) (w 0x1fbe3f78010933f 0x27e627f85050b65 0x5324fdc2050495 0x73a4fec23b126a)) (q (w 0xfac2a441cf8312 0x1ec24ffc5990b2e 0x280642887d30226 0x280e28085050bf5) (w 0x28161f483ef0b35 0x2092503c6450e39 0x1562504c8170926 0x15f2505c21f0456))) (q (q (w 0xcba506c503082e 0xe62507c199033e 0x24b42c34a1184ba 0x284e0f689fe925b) (w 0x7cc50ac2970695 0xb3c16b834c942f 0x286e0ba87889433 0x19d450ec73b0c65)) (q (w 0x17aa50fc1910006 0x17042f64a218a42 0x288e25285ec8b83 0xe5a512c3090f11) (w 0xa513c2390d16 0x17ba319c6350c66 0x1e2231ac2eb11d6 0xc2c3ca4a29863a))))) (q (q (q (q (w 0x6240e64a2b8612 0x20341858810839b 0x28be1888776945b 0x288a518c3110bd9) (w 0x13fc27a4a238622 0x16c2ae44f5831e 0xfac226405b80b2 0x1572519c5970b32)) (q (w 0xe6251ac05500ae 0x148c2f74a378616 0x28ee2b485569473 0x162c492c9250da1) (w 0x191632286b4947b 0x1c7251fc5bd0c4d 0x1c761cc86458c8a 0x29062de83550c55))) (q (q (w 0x1e22521c5690c4d 0x13444d44a458622 0x260e4c182e89353 0xb6c3134a47872a) (w 0x8941254a498c5a 0x7841254a4b843e 0x293e191839e949b 0x1652528c55f0c59)) (q (w 0x11fc3164a538a6a 0x295e290850a94ab 0x2242364c73b0d91 0xdbc3154a598b7e) (w 0x29762cd87d494b7 0x1db252fc59b10d1 0x8c412f882104ba 0x298e188886c94c3)))) (q (q (q (w 0x8ea382c7310e09 0x244c368492d925a 0x16640f585489227 0xfc41df4a658b2a) (w 0x6641984a6788fa 0x245e48b850c94d3 0x17e42ff82d90bbd 0x29b624c85ec94d7)) (q (w 0xa4614981990521 0x151a149c5210bfd 0x29be2fc85fd03da 0x8e2538c1eb0bfd) (w 0x26643494a738d1e 0xbec0f181ce8d27 0x4253ac2ff1333 0x1a84174477b8ef6))) (q (q (w 0xe9416b83a294ef 0xc50e86bc94f3 0xa6c50f4a1d8762 0xb6c2f0429b8532) (w 0x64c0084a7b8c46 0xe840f4832e8327 0x13bc2da4a7d8746 0x2a0615782fe94ff)) (q (w 0xd4a541c5210bf5 0xdac1a74a85855e 0x25ee4bd8190950f 0x17e2544c47d0c4d) (w 0xf8c1e84a8b8a86 0x27164e284e8951b 0x1c82547c44509d9 0x11fc2d94a918dee))))))) (q (q (q (q (q (q (w 0x2a5624a84e89527 0x2a5e2fc81ed0bf9 0x121231dc63b0321 0x13a254cc149131e) (w 0xd140944a9b921e 0x3d40a4412981b6 0x2a7e15785ba953b 0x2a861f583e10a39)) (q (w 0x532551c4f30b65 0x692552c2e9132e 0x2a5c31382d70456 0xd9c1ca4aa78bfa) (w 0xb542d785dc9553 0x26064c083949557 0x16cc29085bd0bd1 0xa1c2cb4aad8a2e))) (q (q (w 0x2ac6299859a955f 0x2ace24389ab09d9 0x17bc12885210b35 0xd2a55ac31d0732) (w 0x13b255bc2d505b6 0x2ae60a5890f921e 0x52255dc0750872 0x241c2f74abd8226)) (q (w 0x2642483c523094a 0x2afe54e80f5092a 0x1552526ca4d049d 0x2a4437a4ac18ade) (w 0x2b0e15785b49523 0x149629284410b09 0x172c0d2856d0a95 0xff42ae4ac58ba6)))) (q (q (q (w 0xad2564c4f3158f 0x16cc2dd820b0ba6 0x2c3ef84f31592 0x6941be857c9597) (w 0xe841d28a0b0516 0x2b3e0af877c959b 0x2b4627689d70849 0xba44c3c9870dc9)) (q (w 0x2b561aa834e95a7 0x5244cbc99705d1 0xb3c2b681a495af 0x2b662fe8a9714de) (w 0x14842fd830105d1 0x1bdc35287090a16 0x203456dc4870dca 0x3dc3be4add852e))) (q (q (w 0x205c1e38add15bf 0x16dc2778ad90916 0x20743ef85cb0b66 0x13a256ec81f101a) (w 0x564481c6e11206 0x2824080879d090e 0x1efc26184d3078e 0x2b7426088171032)) (q (w 0x2034565881f102a 0x12144c7814c95c3 0x2b96487814895c7 0x522573c4370b09) (w 0x3dc56d4ae9959e 0xa5c56c848b0efa 0x20743ef85cb0b6e 0x52256dc80d103e))))) (q (q (q (q (w 0x2bb60808aeb9322 0x1efa577c10d0f7e 0x4843ce4af182be 0x2bbc3df87df02b2) (w 0x2b6c40c88171412 0x13bc4068817078e 0x205457080590aba 0x2a12090cacb103e)) (q (w 0x14dc28c4acb8416 0x15f4570c1bf15b7 0x80c2e985cf034a 0x1f7c2798ac90b66) (w 0x13b2577c3b9103a 0x12942744af3886a 0x2bde578877c95eb 0x2b3656682850749))) (q (q (w 0x134457cc605104d 0x2bf64078afb8982 0x2bf257fc1590f39 0x2b92580c1211596) (w 0x2afc3df4b0381ea 0x43440c877d15e2 0x2054577881f078e 0x48609088171602)) (q (w 0x482577c1430f39 0x153c1a9412187fa 0x2bc657e893d0b76 0x49457ec605101d) (w 0x36c2db85cf104e 0x1f7c090801115e2 0x16ec49e8afc95e3 0x15342d985cf104e)))) (q (q (q (w 0x1e72090c12115e2 0xc945664af186f2 0x5cc0ba87571022 0x2b3640e87df02a2) (w 0x13043df810d157d 0x20541e38819159a 0x1df440a8add102e 0x172c2db8ad908f6)) (q (w 0x207c1dc881d0fbe 0x174c50581a4959b 0x153c2db81bd0696 0x2b6654f82af1502) (w 0xe32362c6c50761 0x282c09181a50646 0xd4c2e985cf05f2 0x153c2db802d0696))) (q (q (w 0x2b6654f82af15b2 0x1df256ec5cf15f1 0x1efc57d810d157e 0x1efc56c8acf101e) (w 0xf1c40e87df101a 0x52256cc815102e 0x2be6086812315fe 0x130c2698aff09d1)) (q (w 0x13040868ae895f7 0x1cc4376866d15f6 0x121c36f86e10e96 0x282456c87bf0202) (w 0x206440a8817078e 0x2b3640f8121159a 0x16cc54f8add101d 0x13341b6879c95b3)))))) (q (q (q (q (q (w 0x1d142f6861d145a 0xd5436f874b0e5a 0xad4080834f090e 0xf1c5048ad9101a) (w 0x205c40c88150f7e 0x173c4128827097a 0x16ec2de85d30b96 0x2b342a685510b66)) (q (w 0x1c2af87df103e 0x70456d47458242 0x1462566c1a50afa 0x66456285170062) (w 0x16cc2e985cf159a 0x4843a283b909e6 0x1a7a090c81d0fbe 0xba4274869f922a))) (q (q (w 0x5323a2c0f302be 0x10bc2754ac580e2 0x25164a2850a95b3 0x2b6e07b81751565) (w 0x251256ec4950ef9 0x1b924a2c523086e 0x82c49e4ae98dee 0xad4005820c95f7)) (q (w 0x1be435c8aa895ff 0x1a9e35d86a69603 0x2c16243871f0dc5 0x2c1e2c28a9109cd) (w 0x832584c3551261 0x240c2434b0b8692 0x2c36143839e9207 0x1d5a587c6a705d9)))) (q (q (q (w 0x2540a88251016e 0xc9c2ff409580e2 0x2c4e21b85889623 0xbec58ac02d039d) (w 0x2c143834b1785f2 0x19c407685110916 0xc9c17c82fb034e 0x2c52582c5cd034a)) (q (w 0x2c5617c82fb0336 0x16ec2ae80591615 0x2c66091879c9617 0x2b943028159101e) (w 0x29ba58dc10d0202 0x2c7640e85ad094e 0x2c144068add1635 0x25144128b1d0b6e))) (q (q (w 0xf1c21b8b0b09de 0x205c40c88150f7e 0x104c2af87df0982 0x209c41085730836) (w 0xefc2b5881f0ade 0x2c1a585c81d0242 0x2bec57f4b1b886e 0x145c28c8031037e)) (q (w 0xb540d285e10a76 0x13cc2d985bb0aba 0x104c2b785731616 0x20743ef8121077e) (w 0x162404a842a8243 0x1bb438c86d309da 0x1b7c370874b0e62 0x2b7404ac4370906))))) (q (q (q (q (w 0x52236fc815078e 0x1cec35e46e18202 0xefa35ec3b10df6 0x107436f4aff88ba) (w 0x484229855f082e 0x1b7e40b8821103e 0x5440b283a31021 0x1b0c37587269617)) (q (w 0x2bfa58ec3b10b8e 0x1b7e090881d0dbe 0xbf258fc5230a15 0x1b7c40c4b2183d2) (w 0x2c8e2b58afe8dbf 0x1b7e090881d0dbe 0x2c9628f802f05fd 0x14ec28c81e30bfd))) (q (q (w 0xefc2b981a4964f 0x1462594c4790b9a 0x2cb629d8b2b837e 0x2cbe2e682a50b69) (w 0x11d423b8aa70c55 0x2a9e2b785c9077e 0x2bba35fc6bf0761 0x13342da82d305a2)) (q (w 0x14ec5838b29034a 0x2541e085170a42 0x1b7c27984530abe 0x20740908aa7104e) (w 0x107456e84370fbe 0x206440a84170ae6 0x11742568817077e 0x2084090881d0976)))) (q (q (q (w 0x146401883d0954f 0x147a594c51715df 0x2052490c5171242 0xefc20b841d012a) (w 0x157c22e88171412 0xf04410812108a6 0x1b7c2798aa71242 0x17e204ac819103a)) (q (w 0x2c8c04a46df8a66 0x189a04ac121103a 0xfdc2ac41218b92 0x151a591c1f3154f) (w 0xa942db4b3183ce 0x26a40904b338b9a 0x139a59bc827166b 0x2b7459cc4871356))) (q (q (w 0x133458c84c09677 0x18144078b3b0986 0xf1c41084370202 0x2c142db4b19903e) (w 0x203457e82af0402 0x1efc27783c71632 0x20642aa8559102a 0x20741df87df07f6)) (q (w 0x2cdc40f8095102e 0xec2582c81d012a 0x1bac1e286c38d86 0x644277867b0a16) (w 0x170c2e281db0b66 0x24342f7858b0b7a 0x1bdc39a87090e42 0x2c1c27385630dea)))))))) (q (q (q (q (q (q (q (w 0x17821e2c4370a46 0x158e2d985bb05aa 0x1bb427384c30c4d 0x246438185bd0e96) (w 0x10dc40f85230a16 0x130c51f4b199042 0x1cb4273890d147f 0x8642b34b378dda)) (q (w 0x162c250849b0433 0x204c38c8b370b0a 0x2cde41385231036 0x13a259dc9050bd1) (w 0x18642734b3d82b2 0x1c0c3a586ed166e 0x10dc28589451232 0x205450484ef078e))) (q (q (w 0x205c1fd88190aaa 0x208458288250a46 0xefc1ff881f012a 0x111c2cc4b05903a) (w 0x14440ec8530966f 0x14fc0d241d98a16 0x10541688a0b0b2a 0x4842db86290822)) (q (w 0x19cc0a64b3f8b92 0x13aa339c6bb01da 0x58c03a842913ae 0xaa457e4b418872) (w 0x8740d285cd0b6e 0x1f7c2ca85990a7e 0x19bc0a54afd903a 0x10ac36ac6d50e3e)))) (q (q (q (w 0x4340b18b4380ea 0x105422384c10eae 0x1efc1e38afd085e 0x209c40b8819102a) (w 0x156440e87df167e 0x27642764afd87f6 0x1d5c0b1807513b3 0x10bc2238493078e)) (q (w 0x205c40c88150f7e 0x2c1457e882514ca 0x207c04a881d077e 0x2c161cb881095fb) (w 0x58c408828b0ead 0x13440904b3f82ca 0x2d1e1c08810968b 0x2d2607a815f1565))) (q (q (w 0x10dc2458b4b8efa 0xf1c40e882114de 0x1c2452b4b4d903e 0x1b9421786f70b2a) (w 0x3d40af84871566 0xba2372c48b0efa 0xabc4068a578202 0x1a8c14b8605101e)) (q (w 0xc0428587070e3e 0x1b942fc85fd0a42 0x20543df83c7169a 0x2d1441388171032) (w 0x172c2d985b709de 0x1b9657e881f012a 0x1c1e46e89131219 0x189a489c561160d))))) (q (q (q (q (w 0x2c042744b4589a2 0x207c58f88209603 0xf1421b8912969b 0x186448c43c58a46) (w 0xf161e383c5128a 0x20841e28b19104d 0x13bc40d87dd1026 0x244e40f83c70b66)) (q (w 0x142c27689150e05 0x207c2cb8521159e 0xa94080880c8e07 0xa0c59f81a51566) (w 0x11343df87030512 0x28244898a65085e 0x1f7c40a83c71032 0x209440f83b9103a))) (q (q (w 0x16cc27785b7102e 0x244e04a8afd0dca 0x1c1c27783f70aa9 0x2b421e2c3c7078a) (w 0x1c1e2aa83f7159e 0xa0c0d249158f7e 0x245427787030512 0x2994217844d0f7e)) (q (w 0x20541e383c51042 0x206c3ef87dd1026 0x2064504881f103a 0x16f42e985cf104e) (w 0xee441288171226 0xf16372809515fa 0x2032372c36d0699 0x1834486470395be)))) (q (q (q (w 0x139c37a86f70e6a 0xf1c46e460d960e 0xd0c10f820c8deb 0x24561fd83be9227) (w 0x2ca450485210bd1 0x1d2c3968919904a 0xfdc40a88dd0da2 0x207449083c11042)) (q (w 0x1d2e21784ec8da3 0x8743788b0b0b32 0x14dc39781a50e62 0x2ca450489190f7e) (w 0x17448982d5103a 0x20642e586d10fbe 0x27442dd85b30b7a 0xf1404a84f30aaa))) (q (q (w 0x13cc2aa881d122a 0x16521e2c3c5012a 0x265424146d18a66 0x1f7e18e89808e5f) (w 0x10aa48cc0750295 0xc241cc49458782 0xbec01682f895bf 0x2c2e19285fc95fb)) (q (w 0x72a15cc18d0571 0x14142ee41cb8312 0x177e28285de8bbb 0x83215bc18d056d) (w 0x6240e8420d8316 0x176e28285da83a3 0x250215ac18d0569 0x14142f049418a0a)))))) (q (q (q (q (q (w 0x151628085448bc3 0x152a2a3c5010a8d 0x140c2be454b8a02 0x152628085488afb) (w 0x299a4a7c18d129d 0x14145554a678a0a 0x29ee23f8a7a9557 0x14b2489c18d1225)) (q (w 0x13f42e3452d89f2 0xf361d383cc8b8f 0x7da1fcc3a907f1 0x13e429741838306) (w 0x14be27c853083ef 0x6c214fc185053d 0xeac22d41b18302 0x6d60c081b488b7))) (q (q (w 0xf2a0c0c1810365 0x61c27841b3874e 0xf2e522889e830f 0x19f2278c39b1361) (w 0x125456d4531832a 0x26c60048acc8cfb 0xa31ec63d0005 0x18dc001463f8c7e)) (q (w 0xe31c80028c6f 0x64231cc6750321 0x19ec0c846758cee 0xb3634e82cc8323) (w 0x10321d8c6c10761 0x1cfc304440d8d9e 0x19ee3a086088cef 0x182234ec7430c11)))) (q (q (q (w 0x1d2433346098e72 0x10363a4840c8ccf 0x193a32cc7310cb1 0x1bdc32d464f8e3e) (w 0x194635d86508cb7 0x1bea32ec6bb0cb9 0x1cec36346bb8e76 0x197e39d865e8d83)) (q (w 0x1a1a33fc73b0cfd 0x1cec30446878e76 0x19d639e86748c13 0x1afa31bc72b0c6d) (w 0x1c5c37e46bf8e56 0xe38b80028d8f 0x19321d8c7170761 0x1bac31e464d8dd6))) (q (q (w 0x1b0e37586c28c7b 0x1952325c6ad0c95 0x1ab433246558d5a 0x1a1635686848ccb) (w 0x18fa34dc6ad0d35 0x624008463f8d5a 0x65e0cb80108313 0x420c7c18f0021)) (q (w 0x634008418b8316 0x6560ca8010831b 0x42356c7bd0021 0x200c00846cf8ff6) (w 0x1bde3ff80108dd7 0x4237dc8070021 0x240d240118eaa 0x3600681a48013))))) (q (q (q (q (w 0x61a007c00f0349 0x2aaa0c3c4f7075a 0x141453d41a588f2 0x1bf60b18aba89ef) (w 0x26c238bc15f157d 0x26d4285471f8a06 0xf1440e8afe8e57 0x1cbe397890c8e63)) (q (w 0xad239cc3fb0aa9 0x240c6473b8392 0xd6c1ca473d801a 0x1d0635c83968e7f) (w 0x1d0e1cb86450b11 0x12123a4c63d0d31 0xba23aac5ed132a 0x11dc54947bd8d4e))) (q (q (w 0x16d423c85ba88ef 0x1fee36a842c88f3 0x53407f80fb0c7d 0x200e1b286408fff) (w 0x17ba403c37f0745 0x148447bc39911ee 0x26562cc859504a2 0x34007800913dd)) (q (w 0x29ee22985b69363 0x29fa36ac6d50851 0x144c17c4a7f852e 0xdbc3164a938bf6) (w 0x16f41aa89809557 0x3d454c4abb8c5a 0x2b3635c8394957f 0x26c23aac0f70ea9)))) (q (q (q (w 0x2b6e40e83290656 0xe8a58cc8e50729 0x2ae1b681410156 0x2b5a5a7c55f0aa9) (w 0x88c2be4b51853a 0x6225aac55d16a7 0xc443aa4b578052 0x3d40ad8ae28eab)) (q (w 0x29042f64b598932 0x1ae43968b5b872a 0x51a5aec6e71326 0x17b20a3c3c700ea) (w 0x2ad25afc2e90b4e 0x19b433488f50d5e 0x1e741c1813e96c3 0xe84112828e96c7))) (q (q (w 0xb5c4d84b65874a 0x17f4313862b0ae2 0x2d9e40e85d5152e 0x165a5b4c5d50c4d) (w 0x19142c54b6b8ada 0xb6c31646458732 0x2dbe16d85dc96db 0x18b25b8c5210b29)) (q (w 0x26c25b7c62716de 0x5c44e249b1903a 0x2dd611289b096e7 0x28725bbc01f0799) (w 0x77c2964b7980fe 0x2dee55789b083bf 0x136e26d84dd077d 0x1e7440883830c5a))))))) (q (q (q (q (q (q (w 0x2df640e815902ca 0x26c2544c47b1511 0xe525bfc2890506 0x76c2f54b8182ea) (w 0xe8a0edc52b0b16 0x14d428b4b838706 0x2e1e14583a2970b 0x20443ab879d0706)) (q (w 0x5440ba817302d6 0xf941f085949713 0x16641f585969717 0x10a45bb8424971b) (w 0x2e3e145859a96ef 0x158a5c4cb890ef9 0x6c2164b9189e6 0x15525c9c3c9090e))) (q (q (w 0xb142e34b9589e6 0x13b25cbc5e90bde 0x17442da4b899712 0x165c5bf844c9733) (w 0x2dbc1da83b90b2a 0x16f416d85e90a42 0x2dfe412862d0c4e 0x1094023801b0c7d)) (q (w 0xc6c0c84b9b8856 0xe5c1cc82bb06c6 0xa2c14488111362 0xd8e3ee881b04a2) (w 0x120c24380c708b5 0x116c5cd86dc973b 0x31e2418487018e 0x2e7e04a853511fd)))) (q (q (q (w 0xefc29b8b8b11fd 0xb6c2e783fb1362 0x189c4e88b95043e 0x2e8640e85690c5a) (w 0x1b6c1e283d50761 0x206c2418b9d08a6 0x27ba1d8c8231026 0xa0c1b143d5879e)) (q (w 0x10e427285990eae 0x1ba42678b89085e 0x204c40d86bf0d86 0x10d45c44363904e) (w 0x13b45be87be89cb 0x259c2728363080e 0xed439b87350d72 0x209c2b48b6f16fe))) (q (q (w 0xd8e50484c3104a 0x77e2f481df0bd9 0x1302272c1790745 0x18642f446db8a9a) (w 0x5ac3be46198b0a 0x1afc37484ce9713 0x1ba62b58738899f 0x1ce60bc828b0749)) (q (w 0x10ac212804707f1 0x2e9656784ec9747 0x16142c584090431 0xdf45bd42198a46) (w 0xd5411289c51022 0x19043884b7b84a2 0x2ea61fd8730974f 0x23fc5cf8535172a))))) (q (q (q (q (w 0x15405987569757 0x27bc21c8151009e 0xf841e784e709d2 0x263404a86f107ce) (w 0x12cc2418b950aba 0xf04279845308be 0x254c29a89a8975b 0x25a42744baf9486)) (q (w 0x1be25d9c3951763 0xed41e24acd959a 0x2dba5c8c81d1722 0xa0c4d489b10bb2) (w 0x16643ab85350a6e 0x10bc21c8baf12a6 0x2dba5d7c569103a 0x15a4261836308c6))) (q (q (w 0xd8e4118603104e 0x18a41a682d51361 0x2cfc5bd81e10402 0x2e345c585590a3a) (w 0x26a425784b10a6a 0x139c37888f516fe 0x20742b48baf06c6 0x203c30188271412)) (q (w 0xd8e3df88230c0e 0x2dee09383fd0981 0x145a5bfcb9b0d99 0x16141a785210a9e) (w 0x10325d7c55f0c4a 0x18e426580610aca 0x1fcc33183170232 0x18cc00181db0bda)))) (q (q (q (w 0x10c2d1845908aa 0x23d40a684850846 0x1bc44938993140e 0x1be437686f30dde) (w 0x2b9427683c30792 0x181c07a815f1566 0xe410877d086e 0x1f74409881b06c6)) (q (w 0x208c5048817104a 0x12bc5b740618f7e 0x15a45328555076a 0x207421784371042) (w 0x15a438341db89ea 0x13d41e381db0006 0x206c3df8061103e 0x205c41287dd1026))) (q (q (w 0x208c30188271412 0x1861fb84288007 0x12120edc6830301 0x82c1ea43178b46) (w 0x13cc5ca855d012a 0xff41ea873086c7 0x117c407836307f6 0x2e844138b910c0a)) (q (w 0xecc2be43639756 0x2e542ae80950446 0x2e4425c83d589e6 0x147a206c00306c6) (w 0x148447f4423879e 0x108e0e484228acb 0x198e27982b113de 0x5440ac8b631021)))))) (q (q (q (q (q (w 0x2ab2383c4ed1216 0x275447a88dd0782 0xfdc38386ed0de2 0x10dc06d80d30982) (w 0x1302383c4f30b76 0x198c56483fd00b2 0x16cc16a8707056a 0x1efc27983c50b76)) (q (w 0x16141e085648cc7 0x1bcc4c98a070906 0x25543ce45658dda 0x242c0a881591022) (w 0x834027856509da 0x2e542ae855f0ae2 0x198c22984b90976 0x198e21b84f30f7e))) (q (q (w 0x147c39b81a7161d 0x20341e78101155a 0x2a7c5bd8297127a 0x1c1e27983c50b76) (w 0x2e542af85651749 0x1efc38384530972 0x208420684370cc6 0x282440b882506c6)) (q (w 0x2e7c1ea43638006 0x2e442598bad172a 0x10362618a09102e 0x159628f83e50a31) (w 0x16cc30f84af1729 0x2c6c410466389e6 0x23fc5d5855f0a42 0x198c2598bad172a)))) (q (q (q (w 0x205c1b184c3081a 0x2d721b1c0031412 0x10364088a2d02ca 0xd32331c36f069d) (w 0x2dd2383c5b70c46 0x18b45c685d10a82 0x20842b48a4312a6 0xfe24aac42f086e)) (q (w 0x31c366807b075e 0x264c5cd810d0296 0x3ec260892713aa 0x2acc1fb86f90dda) (w 0x255457b8ad109da 0x209c1e287bf12ab 0x1f74409880f0c0a 0x299640f83c70b3e))) (q (q (w 0x2ab62f089411629 0x16dc1e283b512aa 0x167c3ee8813055e 0xd8c532881f078e) (w 0x1efc40b8a090006 0x15345b8850a92ab 0xf141da856309de 0x15a43164ac9903a)) (q (w 0x103458ac36f161f 0x1094410842f1592 0x2be426083f70dea 0x1b8c493896d1236) (w 0x203408084870dce 0x209453287bf12aa 0x207c1e380031412 0x2432206c81706c6))))) (q (q (q (q (w 0x23d4063848308d2 0x1bb437889d51326 0x25561e3843709ce 0x13dc532c1230699) (w 0xecc1da85b709be 0x181440783c5055e 0xd6c5b94ac9904e 0x17441be86289637)) (q (w 0x204414082871362 0x15a45c682511636 0x148459f859a96c7 0x1bc4277850b09d2) (w 0x263421785631236 0x121c59c83b50dc6 0x2b244068101078a 0x130c5048817103a))) (q (q (w 0x203408084869593 0x1c1c37682af1326 0x2d8c0ac880f09d2 0x2b244d484d90f3a) (w 0x255441084b10f7e 0x204c40e840d0986 0x167c50488250fba 0xd8c40f83c70006)) (q (w 0x133459e440d902e 0x1c1e091879d0f7e 0x1484276842f0b29 0x153c5a6850b159e) (w 0x2ab41a985b509de 0x2ab640f8825055e 0x1d5c5168521171d 0x10bc21c85ed0bd2)))) (q (q (q (w 0x1bc427484ed0c1e 0x2bdc4c9872d131a 0x18644aa4a2d904a 0x28b441084370a46) (w 0x203c38387bf155a 0x1f7440988270c0a 0xc22e859f104a 0x1bc43718a071236)) (q (w 0x120c4c9872d131a 0xf1c504840d08a6 0x186640b8363103e 0x16ae2b485ab1485) (w 0x1612383c07b1439 0x10dc29184ef169e 0x207c2d58821169a 0xc41286190972))) (q (q (w 0x120c3718a071236 0xf1c504840d08a6 0x12b440b8363103e 0xb4415b4003881a) (w 0x10361a9834f06c7 0x254a2d5c9730291 0x16d230cc3e907de 0xd3a412c5d10552)) (q (w 0x28261058955823e 0x207a516c3c70905 0x8042be4aad91fe 0xd3a564c55d0aaa) (w 0x2cf61b58acf8402 0xe5259fc2af05f1 0xc40c4a419482 0x135c26983be8007))))))))) (q (q (q (q (q (q (q (q (w 0x157420d8b5289af 0x9445824b4d8aaa 0x26c429e8b8d155e 0xd541fd821f077e) (w 0x15542ab85d50bae 0x20742b48a430c5a 0x2d4e36487f2960b 0xf1c2008b639746)) (q (w 0x11b421b86f50922 0x2e24578820c88db 0x15542ab83fd043e 0x254a578c5690c5a) (w 0x10bc21b88210a7a 0x2dce492858896e3 0x16625bac325073d 0xc40e54b898516))) (q (q (w 0x17ea5c8c5190a2e 0x12225cfc3990602 0xefa22cc45901f6 0x10c43834ba18a7a) (w 0x10942168455086a 0xf1c5c984590906 0x131424684e68e0f 0x145c1f18b289727)) (q (w 0x4340af8b02974b 0x122c23a84c10efa 0x123403d8b789607 0xf1c22c8707085a) (w 0x2382383c431086a 0x26c2470c47b082a 0x17fc1128b7983d2 0x14cc31685970bae)))) (q (q (q (w 0x26c25d5c5691486 0x282c3164bad85ae 0x1d044084bb58ae2 0x26c42768aaf0df2) (w 0xd541288225085e 0x165c2ca85d716fa 0x290c29986190c5a 0x2c123a0c48b0ad2)) (q (w 0x1c1c2124af195e2 0x1c1e1e38ae90dae 0x2c162eb83210bf5 0x18b2560c3fb1581) (w 0x18aa5bec57106ee 0x205a5dbc5d706e6 0x147440883c10cfa 0x78c56d877d101a))) (q (q (w 0x26c429d85ff064e 0x208421b8b7d176e 0x12543a24bab9756 0x26c4193877d101a) (w 0x15641a68201052e 0x130c18084af0962 0x187c31188170006 0x14e42ff85f905b2)) (q (w 0xc40e8bab1352 0x1adc1fb87068e8b 0x206c2b48af10aaa 0x1c1e00187dd1026) (w 0x20443be867d1019 0xefa56dcadb064e 0x2d9c2ff85431582 0xf1c21b8adb103a))))) (q (q (q (q (w 0x13d43838821102e 0x205c3a2881f1046 0x20645be8bb71362 0x2bc6413880f0006) (w 0xd2c1a780db056d 0x180c3038af096cf 0x16144104af19046 0x26c25d5c5210a7a)) (q (w 0x187c2ad820115b6 0x2eac2fc85ff0bae 0x18fc3668ba30806 0x11641fb807b00fe) (w 0x204c1e384250856 0x27543a2881f0fba 0x1bcc50386ed1326 0x13643ce815909d6))) (q (q (w 0xc40e89a916e2 0x13d457888170986 0x203c3df88190e8a 0x208c30188270c0e) (w 0x2b9431089308807 0x78c0af80f50bf6 0xefc1f1851d0efa 0x15bc2a6854f1606)) (q (w 0x26c429d848b103a 0x2d222ccbb716fa 0x10a4533806f00e2 0xfdc1fd83fd1246) (w 0x40417d880c8e8b 0x114c230848501b2 0x15641a383430982 0xe5c12888db0e8a)))) (q (q (q (w 0x1bb435c89d51326 0x20440b2890b0df2 0x17d41aa836f06f2 0x1164313862d1512) (w 0x14ec4108ba5086e 0x26c4245881d0e82 0x205c0018bb716fa 0x208421b8b4a88b3)) (q (w 0x207c27a83c70e0e 0x122c411881708b2 0x1186100855888b3 0x6fc5d789b1095e) (w 0x69c176880d160a 0x2be42d4881f0a3a 0x264c5038485078e 0x3d45a489270d4e))) (q (q (w 0x205c37c86ed0de6 0xfbc27388210efa 0x26a45b8861907c6 0x100c24584590986) (w 0x180c3038827101e 0xc40e88190f7e 0xfac53544039046 0x18fc3664459876a)) (q (w 0x1d0619085fc8e0f 0x1d161b882a10699 0x18b2491c2db0bbd 0x2c42533c571070e) (w 0x7a42ff4adb8a76 0x15a429f859715e3 0x151c0cd85de95f3 0x1c0e19387029607)))))) (q (q (q (q (q (w 0x2d2e1c283871361 0x2a325b8c42f0b35 0x13cc5d24bab805e 0x2ee62178598975f) (w 0x2e423a0c5cd0e81 0x2ea41ea4bbb964e 0x117c2dd4ba98a72 0x207404a8b34977b)) (q (w 0x2efe115862a903b 0x1e741c081711021 0x1e7616b8b4b1362 0x129a5a5c0f30291) (w 0xee42534bc18766 0xd325e2c3b31787 0x13bc2aa4bc7855e 0x120c371891b0a16))) (q (q (w 0xfec5ca881f078e 0xf1404a873108a6 0x122c29083ef012b 0x1efa1e2c8170806) (w 0x10dc245877d1692 0x2ebc40f83c71032 0x1cc640b8403078a 0x121c3be80f50f7d)) (q (w 0xaa42db4bc98916 0x2bdc2764bcb8b9a 0x2e7a5e6c48b15ef 0x26c43be85cd02ea) (w 0x9445c782891022 0x16542cd87570ada 0x1bc45e6842f0872 0x2f24373898d0d72)))) (q (q (q (w 0x207c1e387311042 0x100c40c8003175e 0x31a1e2c3c5102e 0xf1c55647319726) (w 0x115c5bf47578782 0x264c1d88ba30906 0x2c1c376856113aa 0x1f7440984e71672)) (q (w 0x1af40c34561886e 0xf1c56e85608d7b 0x167c2bf8ba9103e 0x158640b8521104e) (w 0x148429e8add0129 0x11b43984095902e 0x1c844ea899312ce 0x184c1e385850e32))) (q (q (w 0x2ea421b8561103e 0x148440b80951042 0x167c3ee88131036 0x1c1c1fc4095904e) (w 0x11c00d83af08ae 0x237421580c70906 0x2ce437689d51326 0x2b74023c43709ce)) (q (w 0x1d5c2cf87dd1026 0xc40c8095102e 0x804553446d8806 0x27544d884250ada) (w 0x139c59c86ed0e06 0x166c2b68b788ac3 0x2b742b047038b2a 0x17fc2e68703085e))))) (q (q (q (q (w 0x1d5c23688210bf2 0x209c302880f102e 0x100c40c83c5012a 0xf5440f446d8006) (w 0x23745b183f70a4a 0x204c40d896d140e 0xec21eac4370afe 0x167c1ea86e315ba)) (q (w 0x1d5c26484c50c26 0x254413846d102e 0xf5620180031032 0xec44c686f115ed) (w 0x1734381842f15ba 0xf5441085f90bfe 0x131426488170eae 0x167c413809508da))) (q (q (w 0xf1440c80030806 0xe545a389b0812b 0x18a41aa879d05ae 0x2c1c37c855f0d72) (w 0x205c56e830109ce 0x17f454b8819086e 0xf142e485f90a42 0xec600180950806)) (q (w 0x20721eac5770c51 0xf142e485f90a7a 0x208400180950806 0x8ac5d643b18762) (w 0xec426181210c56 0x2542e48a970bfa 0xe0018403078a 0x2c5a04ac36b073d)))) (q (q (q (w 0x1aec31c43b1855e 0x7ac2a343c5830e 0x11b62b583be8807 0x29ba273c2230419) (w 0x18a2292c3b50baa 0xa0c2cc45618ae2 0x2da41df47038ada 0x4443ff47079352)) (q (w 0x2a442c447318296 0x13a23bec4eb0eaf 0x9a4320479d920a 0xdbc1a547dd84ca) (w 0x169e2d382e88fff 0x254a407c1010299 0x5e41d0481b885e 0x207e19283a0903b))) (q (q (w 0x2b2a410c5210a39 0x172c2d94827824e 0x2b7622e85b2955b 0x15a430c8a89077d) (w 0x23be47786f89513 0xd4a57bc537155d 0xc40a4b078566 0x2ce636187268007)) (q (w 0x2d1e2c28a9109d9 0x13b25b4c49309d9 0x15d45b74b3b9676 0x2a442c54b6f8772) (w 0x5325bcc445151e 0x175c2fe4b9381ea 0x189c47085f8973f 0x2eb60798aa49753))))))) (q (q (q (q (q (q (w 0x18a25d7c5d10c55 0x11f42ef4bc98ba2 0x2a3a5e7c5fb179b 0x16d23abc4450eae) (w 0x13cc4904bd189e6 0xb406c81889243 0x18e4343818297a7 0x2f5e104855897ab)) (q (w 0x23be18e88ef09d9 0x2c025ecc205069d 0x12643bf4b01899a 0xc7441f4bdb907e) (w 0x2f7e103835297bb 0x20a25f0c4f30ab9 0xc745d94be38c0a 0xd841ca4bb3894a))) (q (q (w 0x96431c4be5862a 0xc4c1ca4be784a6 0x111c4f24be986ae 0x94c12c819093cb) (w 0xd3c168835297d7 0x3c00687e297db 0xc6c3204bef906e 0x2fce091834e97e3)) (q (w 0x16ca5f7c00917dd 0x91a5fac47d08ea 0x21c1264bf783ce 0x2fee07a877e97f3) (w 0xd3a5fec27d0495 0x13cc5fa4bff840e 0x300e138824a9803 0x27b2602c2d10c55)))) (q (q (q (w 0x9f412649ed81ea 0x302626184e8980f 0x10a2605c2a90695 0xed425549d793ae) (w 0x2ce45cb44a98952 0x2ce641b8bee8957 0xd32403c27f100d 0xdec1d04b978566)) (q (w 0x97c29188f697df 0x30360f381d091ef 0x2d52306c5230c19 0xefa5aacb9509e6) (w 0x30045d28c0f87de 0x24f45de4c1189e6 0x17342da47e38fc6 0x6ec1234c138552))) (q (q (w 0xd3c06d834a982b 0xa7c30285c6982f 0x1a6616086990e4e 0x180c42582af1151) (w 0x5bc3cc47278c0a 0x29ac5818a6e9833 0x29be16a82b694d7 0x18d2581c55f0b11)) (q (w 0x145c28f8521034e 0x66413889fe9837 0x1a4e349823a983b 0xe3260fc40f0899) (w 0x26141cc4c2185a2 0x308e06b818c930b 0xbf2612c2050819 0xd344244c27838a))))) (q (q (q (q (w 0x93a614c35506ba 0x165a615c18b0312 0xc244c24c2d8446 0x147c0f381ca930b) (w 0x5b41cb41cb8a2e 0xda415b416d86b6 0x1552617c34f06a6 0x1ea2273c55d09ce)) (q (w 0x280c45e4c3189b2 0x30d634386389867 0x8da56fc25f15bd 0xa0404a468b8d16) (w 0x30e605a8760986f 0x15f2491c6231245 0xac28f4c3b8456 0x6b44524c3d8052))) (q (q (w 0x31062998518987f 0x11b22bdc57b0c59 0x14f42ca446d940a 0x68c60785fa9887) (w 0xad2607c2b5129e 0x1044168855b0686 0x31162b786270c52 0xd0c623c4ad0c55)) (q (w 0x17ec4a784b90aba 0x37c62283bf07de 0x2fd42e485b50b66 0x18a41b7832c988b) (w 0x6742818c33056a 0x37c2f18c450346 0x31162e485b50b66 0x1cf42b883770c51)))) (q (q (q (w 0x17e44a782cf0a02 0x37c62285fd152e 0x31162e485b50b66 0x104e2ab84130ab9) (w 0x1d6c3e1843b1685 0x20c3a84b43908e 0x1cc3b04c4980ee 0x129a625cc490f92)) (q (w 0x10aa626c3ef17ea 0x10ec2c54c4f878e 0x2d1e21b8b4698a3 0x13b261fcc3f1065) (w 0x27da4ebc43713ae 0xf1c4f64c5384be 0x315e080848498ab 0x2b221b3c3670f55))) (q (q (w 0x2fd46228bc10972 0x37c62685fb129e 0x1e9a564c5b50b66 0x2f0642387c90226) (w 0x214c3ea81130f65 0x1f3408987aa989b 0x2f046268b471096 0x316e26684e898b3)) (q (w 0x17ea62ec0f313ed 0x150c5028c5f83d2 0x804281873d077e 0x303c2aa855d1826) (w 0x2fd456486e90972 0x2b262da85b301be 0x2a92607c56d0aad 0x12e42d94c618202)))))) (q (q (q (q (q (w 0x1cf44a782010aba 0x140454b85fd059e 0x16cc06f8ac90bf2 0x10dc2144ac98b6a) (w 0x230c1e3842c98c7 0x97c42e4c659116 0x319e2c28587086e 0xd3a634c1710f31)) (q (w 0x30ee20985571876 0xf1c37a89dd0da5 0x217404187c493bb 0x157c5b988dc98d7) (w 0x10dc2ae855707ee 0x31b624a877696e7 0x21aa344c63d0d11 0x1baa637c76f04f2))) (q (q (w 0x31c645c800d0012 0x31ce139826d0011 0x31d6139826d0e79 0x213c00680090fcd) (w 0x62c0c4824698ef 0x2d5a63cc00d0012 0x2d5e125824700a6 0x2d5a63bc00f18ed)) (q (w 0x3c63c4c7b982e 0x31ee63d834e98f3 0x1f4463c8c7d83f2 0x2400686ac98ff) (w 0x32063e8800f0fa2 0x320e314847f0bb9 0x24006800f0fd5 0x11e44a04c8590ca)))) (q (q (q (w 0x10e427549418b6a 0x1e763ce85ec990f 0x32261a9821f0699 0x147a645c56507a1) (w 0xf1c42f4c8d89e6 0x13cc28c4c8f90ce 0x324e16b834a9923 0x32560f481e3048d)) (q (w 0xddc2b88c8316f9 0x325e471850c9907 0x177264cc37716cd 0x2efc31345dd94aa) (w 0x2efe0fe824e94ab 0x155a64dc5771839 0x327e0fe8c9d8ae2 0x32860fc8a4b069d))) (q (q (w 0x176a649c2cf1925 0x111444545db8bba 0x111448345dd8872 0x27542144ca382e6) (w 0x329e2b48596994b 0x32a6194832b0011 0x2232655c43909d9 0x17243144a5994b2)) (q (w 0x32be1038c92995b 0x32c61b48c930741 0x31e2659c2070ab9 0x32d61b58369192a) (w 0x13fc1db85011651 0x32e61038c94996f 0xe8265dc32b0749 0x1d5a657c369195e))))) (q (q (q (q (w 0x93265ec4a502e6 0x91265fcc3d038e 0x91613a81b9010e 0x105c1f5858d0895) (w 0x9c016824c8b1b 0x330e1118c809983 0xbe4660ccc11845 0x8043e14cc585fa)) (q (w 0x67c63f4cc78c0a 0x31fe11582290332 0x3c27a81fd181d 0x2cc2664c2b10546) (w 0x332e2fd85fd07de 0x11f41da8b310bfd 0x1f2a598cccb0bbe 0xecc2284ccd98da))) (q (q (w 0x12943bb444f889e 0x333e1dc844c88a3 0xb6c55b80590699 0x10dc2754cd185aa) (w 0x3356291858699a7 0x26742124cd784be 0xde45f9499d8906 0x33661b7839e97e7)) (q (w 0x10ac1ef80190071 0xe621c809d09da 0x1ba41548479077d 0x180c30287d70f86) (w 0x2db452143df8fa2 0xf7c3ed8b6d8ad2 0x336e4d4862c87bf 0x10a266ec5330b2d)))) (q (q (q (w 0x13ac37689d5154e 0x9c410e87bf1896 0x13643cc816f171a 0x10bc2bb862d0986) (w 0x11243a887c90f9a 0x5bc1128b8c82df 0x10545da416f8aee 0x10560b7844d183e)) (q (w 0x2cea553c6070fad 0x1f642cb852108a2 0x1c1c26886270b7a 0x111c3e683bf02e2) (w 0xe043cc87c5082a 0x5bc66d8387044a 0x5be2bb87d1085e 0x10562eb83730c51))) (q (q (w 0x10525dac53d1351 0x23844a94cdf8ad2 0x14fc3e88af919c3 0x33863e88ce099c7) (w 0x3362672c1750eed 0x19f43bb4ce78656 0x259c40d84ec99d3 0x9442cb481b8d6e)) (q (w 0xde43cc8171072e 0x206a675c62d06aa 0x18b4675837918d2 0x14fc671848b0ad2) (w 0x1f141438cd89037 0x338c52185f51036 0x337c6408af90f9a 0x1f0c2e48aa68beb)))))))) (q (q (q (q (q (q (q (w 0x17e240dca970bea 0x26a43154c698bae 0x175c3e882d719bf 0x15a43144ce38a7a) (w 0x31a467185fc99d7 0x206e40d8c810bae 0x14f44d485f11485 0x206a2f8c81b0fa2)) (q (w 0x2a9a40dc5f119c2 0x254c3e185910242 0x206c2f885f5194e 0x17c622483be8b23) (w 0x1dda2fac3850c55 0x23fa40dc79902d6 0x139a634c3ef07c6 0x6fc0dd82b50016))) (q (q (w 0x16ec2e68afb1902 0x3202670c4f30b66 0x14ec28c4ce3964e 0x14640f5824c99db) (w 0x33c651785ea99df 0x320410681bb1915 0xf42679c05d09e6 0x6640fe8b9107ca)) (q (w 0x1c15582b119e6 0x7b417e4cf389e6 0x173c4f882b499eb 0xefc22e85b30ba6) (w 0x33cc35683cf07f6 0x33ce02e84f30fa2 0x1f343e2843719d1 0x1f2c3e483c1073e)))) (q (q (q (w 0x14dc0f681eb0faa 0x1f041e78c811652 0xabc1a1893d0402 0x1742798cf30552) (w 0xf3c22f86ac99d3 0x33a42dd8479122a 0x33a627987d100ba 0x33ce22f83fd0d59)) (q (w 0x2dca67bc9710475 0xe7c3e687c504be 0x78c0f081bb0f7e 0x15c431087d51902) (w 0x16ec2b182d50ad2 0xf3c2b28cf30b66 0x1f241e087d1076a 0x2dce2798ce90aae))) (q (q (w 0x152a67cc00707a1 0x1c7c5948199181e 0x174c2e78cf90d5a 0x155c1fe845d0b66) (w 0x33a42098b73077e 0x14625b9c4f30fa2 0x9341064ce999ea 0x174c2e7871e99eb)) (q (w 0x1c7e1dc845d0b66 0x1b2c24784970d7d 0x27544c98ba30906 0x1d4421d85850e32) (w 0x158c0f58453016a 0x105c2b787d50a96 0xefc1ff86e9083a 0x148461e80250e3e))))) (q (q (q (q (w 0x1f443e58b2907a2 0x1f241e087cf0f8e 0x2e54111855f0fb2 0x962798b730aba) (w 0x8dc62582510169 0x10ec52e43ff847a 0x2d43a88c490856 0x125e30287da891f)) (q (w 0x2e4415285b50ba2 0x1b5c24781e11902 0x1efc3e183ff0d22 0x28d4104820b009e) (w 0x2e5411187c90782 0xf845b9855d03e6 0x15940d383e707ca 0x13021f2c4f3004a))) (q (q (w 0x16ec2b180db0c3e 0x1d521f3c45f0b66 0x1afe3bb85858932 0xf3c1f283e70d59) (w 0x2dcc5ca8025076a 0x338a012c4f30fa2 0x33cc5ca855d0446 0x173427983e3079e)) (q (w 0x14ec66143e5804a 0x24545948413172a 0x13cc3e883e5077e 0xf9601285cd0b96) (w 0x14ec28c803119c1 0x13cc5ca82231902 0xefc20983fb004a 0x942e685cb0fa2)))) (q (q (q (w 0x18143e143e789e6 0x16ec1f383cf127a 0xf963ed84f307ca 0xf9e2da82a51591) (w 0x12e427346cb89e6 0x139e27985b3177e 0x320427382af1591 0xc4594853b0d96)) (q (w 0x37c35683cf187a 0x13cc1f285b30b6a 0x25444e84031804a 0xa945968c810ae2) (w 0x13cc2e48c450b6a 0xc41018ac687cb 0x3204279802507ca 0x13cc01282a5165a))) (q (q (w 0x2eec63f8c8089cf 0xefc1f18539164e 0xad457d85570826 0x13cc3e885cb0b9a) (w 0xf94018800b000a 0x139c56484e7004a 0xffa1f1c02509e6 0x7840f2848f12e2)) (q (w 0x13c6408a0d0f7e 0x1f240f982230412 0x33cc2ae43ff834e 0x941f28031000a) (w 0x123e27983e30b76 0x2e5451a83c107fd 0x320429d851900ba 0xf94018848f0406)))))) (q (q (q (q (q (w 0x941f185b50b9a 0x281459343ff89e6 0x7841ff856b077e 0x2e54640853b0a32) (w 0x1734247805d0406 0xc41f185b508f2 0x13cc3e8802507ca 0x15ac29a83be804b)) (q (w 0x152c1d98b548063 0x17341f1c5d10062 0x320415285b508f2 0x8241018b950396) (w 0x79c3e8800500ba 0x9447f84f30a3e 0x37c0e386ac87ff 0x304c2d985b5041a))) (q (q (w 0x71c106448f8b9a 0x16d406f82a90d5a 0x174c1f144e78b66 0x1544640848f09ce) (w 0x147c0f387d10446 0xffc01288ff09e6 0x1f0435f87ca87c7 0x158c2298bd305f6)) (q (w 0x174c16a82d90ba2 0x123c27387d90b7a 0x13cc28f87d1033e 0x1ab2247c3ff004a) (w 0x331c64044e78e76 0x13cc28f81e7091e 0x72a35fc02511fe 0x147c27380070562)))) (q (q (q (w 0x1b2e261862c89cf 0xffc0fe84e71779 0x79c2478c810402 0x9447f84f30a3e) (w 0x5be0b785988e3f 0x8dc34688f519e1 0x2d43e0875104c2 0xfcc3568c3d0392)) (q (w 0x1f542a5871f07d6 0x1f6c2e487d902de 0x139c2da85bd0d7e 0x8840fe82010f7e) (w 0xf8c2478c81043a 0x69c29081f307fe 0x23fc279851f03ce 0x1ca42e343e3804a))) (q (q (w 0x17ac12b8641093e 0x1cb42c389430bde 0xb9c351897f140e 0x1f3c3dd87770622) (w 0xffe3e0851f034e 0xffc3df81c719e5 0x16cc2da8297054a 0x1f5464082bb0ba2)) (q (w 0xf942b485710fb2 0x79c290859f0c16 0x157401288ff0a3e 0x13cc1f185570abe) (w 0x71463f82b487cb 0x98449643ff833e 0x28d405a87511896 0x69c47f852109ce))))) (q (q (q (q (w 0x155c2af80250a3e 0x123e3df84f307c6 0x60c182830f1869 0x8dc11d82e7008a) (w 0x161c39186490d4e 0x30f405a875104c2 0xccc15787c10396 0xa5c1ff87bf091e)) (q (w 0xfac1f985e10b6a 0x1eec3ec854b076a 0x79c0d385210f9e 0x157c01288ff0a3e) (w 0x8a4107819f0faa 0xf94209857d045a 0x72e27983e30aae 0x14e41df85cb15b9))) (q (q (w 0x9447f87d10396 0x72e27983e30826 0xc4640847707bd 0x1f440e58535181e) (w 0x9447f851f03ce 0x72e27983e30aae 0xc464082ab08f1 0x147c0f387d1181e)) (q (w 0xf8c2ab802511fe 0x2482018c1cb09e6 0xefa1efc3b50b96 0xf7c2b183e58a72) (w 0xaac2d98c810ae2 0x147c0f387d101be 0x104c2ab802511fe 0xc40e584f307c6)))) (q (q (q (w 0x32042b885e08397 0x67c2e8857c8557 0x11e41df85390556 0x104c01881cb0b6a) (w 0x147c0f383e30aae 0x1f44279802511fe 0xc624b87c2804b 0x2520e5c36906fa)) (q (w 0xe1c31842ab864a 0xc9417c43df89b6 0xfce24c878087c7 0x24ba1ffc3250bfd) (w 0x125445544778926 0x224a247c4770f2a 0xc8c1d24497923e 0x16bc06f82b8893f))) (q (q (w 0x125c44f44e785aa 0x1254440448f891e 0x125445445638f0e 0xe041cf46318f26) (w 0x15412346bf84da 0xbe406b82b88e3f 0xdec640473b85fa 0x8244a3475586fe)) (q (w 0x1c7e38f824c922b 0x10a2036c41d00d9 0x312c21c82391646 0x247e3df87510f92) (w 0x248614382811901 0x24b619583291901 0x11b2497c0250fad 0x11b62ff85fb08fa))))))) (q (q (q (q (q (q (w 0x9324a1c0f70eed 0x2d2a4a3c1eb03ce 0x17fc247497182a6 0x129c2fc4a0d8916) (w 0xedc28283bd0a02 0xd3c1028c2294bb 0x5dc3e64afb869a 0x20ba49dc93b0ea2)) (q (w 0x2fec4184b238106 0x20c21b8ab8965b 0x2dce21b84ec9697 0x25d61ad817112e9) (w 0x125a491c47f1245 0x173c5a2447788ee 0x1cf6007873c892f 0x326a34cc5a50d31))) (q (q (w 0x7f46014b458342 0x2efe0cf8c829777 0x2d221dec3bd0a49 0x280c6654525892a) (w 0xf7e0d083de9693 0x22e04580050119 0x2360828007020d 0x3092082c1a11839)) (q (w 0x5e405541078016 0x2ece0ba8bb28157 0xf1c21c80770855 0x30764278c7697f7) (w 0x309623c85e10b69 0x2bbe47f84f315dd 0x6c2624ca0f073d 0xdf41cf40218042)))) (q (q (q (w 0x1dca63bc31f0363 0x1e9a63fc8910872 0xe7a641c74f0872 0x143a64dcc79063e) (w 0x18144504cc3878e 0xc8c18f89b09997 0xae400381ce99c3 0x140428185968573)) (q (w 0x22441e388c899c7 0x33ce27687cc99e3 0x33e60e281b713fd 0x2d2267dc02705f9) (w 0x7ec0ca4cfd838a 0x7ee15282b1190a 0x2d5a67fccfd05f9 0x15942a54d0180b2))) (q (q (w 0x10dc3e64d038a32 0x232429188d49a0b 0x155402e820c9a0f 0x832685c5571a13) (w 0x27445ca805d043a 0x38e071897a9a1b 0x7da687c39b0c51 0xb6c2fd41f7974e)) (q (w 0x1d9421d8882974f 0x344e0b987769a23 0xbe268ac7550741 0x33f417c4d17854a) (w 0x15f267ec2a50b9a 0x234268cc5570826 0x30aa68dc8c50a46 0x31cc0068c2b801e))))) (q (q (q (q (w 0x1bea68ec26d04e6 0x22f4004800d001e 0x322e645851e9a3f 0x2422690c20718f5) (w 0x15dc0b74d238b7a 0x34960fe824682df 0x31e220ec41d00dd 0xd32693c36b06d2)) (q (w 0x50c0bd4d2981aa 0x293e1438a4e9a57 0x2502696c54f0b2d 0x15dc3164d2f855e) (w 0x15dc2ed83d49a63 0x34d6111834a9a67 0xec61d881e1167d 0x22f445c85bf1181))) (q (q (w 0x25dc2df8c709a6f 0x24006800f0df6 0x3c0c74d399a6e 0x34ee27f8009001a) (w 0x1cf269ec1f30695 0x3c0c44d3f8542 0x2526a1c00d1a83 0x14843004d4584da)) (q (w 0x351e139839e8c03 0x43c31f4d498656 0x3c431f410f8222 0xd3c1ba8d3e81e3) (w 0x21c1274d4b86a6 0x9fc1428d3e9a9b 0x3546157834a9a9f 0xabc59f802d05f5)))) (q (q (q (w 0x6f469f82fa9aa7 0x176c3144d55805a 0x1ddc24c87ca8bb7 0x8046a88bbe9aaf) (w 0xd541a54d5986d6 0x11144844d5b852e 0x175423d85fc9abb 0x33ee0148cfa9abf)) (q (w 0xfae1f583e90bfd 0x358615782a10bbd 0x91a6b1c1c3049d 0xbc0814d6594e2) (w 0x35a611485569acf 0x9843a84d6b9a32 0x35be0f58d029adb 0x24326b8c1c505f1))) (q (q (w 0x6fc69f4917922e 0x322a6b9c2fb05fa 0x154c2604d75837e 0xecc2dd84df1aef) (w 0x2f3408184a701b2 0xdb41ff85fb08fa 0xbec0f381bd06de 0xda46408323068e)) (q (w 0x180c3eb4d7986d6 0x148c2de89169af7 0x2f4c3ea85b71aae 0x13bc2a78acb0b2e) (w 0x1f6430187d7184a 0x69c1b787db1af2 0x6fc3e981e703c2 0xda4640832305f6)))))) (q (q (q (q (q (w 0x14321a3c34706d6 0x49c35649178a46 0xbec1a3835301aa 0xda464081bd0646) (w 0x2cfc6bd434786d6 0xc8c1b787db068e 0xd1e1b583691902 0xd1e1a3836f13e1)) (q (w 0x3052565cbcf07fd 0xdb440d4bcf84e6 0x35e651a80889aaf 0x1f226bdc12516ad) (w 0x14443e58d7d878e 0xe940518d7909de 0x92c64a81a70372 0xccc3df8937138e))) (q (q (w 0x320414380250fa6 0x14423dfc36b06d2 0x943e984ef1afa 0x31e1e380c6926f) (w 0x170c2288d798f92 0x1f2c49b8ac90fb2 0x943e987bf035a 0x187430185bd0fae)) (q (w 0x1eec3e385970abe 0xa1c1a387c106aa 0x27541b583691902 0x1d1c37688e31326) (w 0x355c21784eb0dde 0xdbc3ed87cd099a 0x35e2228c36d0f32 0x1f2c24985e90b86)))) (q (q (q (w 0x14dc3ec87d30c06 0x23d422885210a7e 0x1bb437889d51326 0x1eec3e3842f09d6) (w 0x13341b583691902 0xdb43cc836f0fb6 0x17ba228c7cd1aae 0x13a437888f5145e)) (q (w 0x14fc3ec87cb0926 0x1f04228859b0a42 0xdbc3ed84cd068e 0x3204143836d0f32) (w 0x1f346ab836b06d2 0xf1c6368046868f 0x1eec3e386030f96 0x1f6c3e684cd0f92))) (q (q (w 0x1f541b6879906de 0x24ba1a3c7d3068e 0xdbc3ed83470c06 0x17ec5e685fe868f) (w 0x170e195853b08a3 0x18d23dfc207179d 0x18d6188849901ee 0x34ea49bc29d05d1)) (q (w 0x34ea517cc93192a 0xd325e7c321064e 0x3c3bd4c6d86e6 0x1e34004878d001a) (w 0x355e0fc8c168f1b 0x35e600780090315 0xbfc17d82d703c6 0x3400487ee9aff))))) (w 0x20ba6c0c887001e 0xbe26c1c889035a 0xd858546 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,657604719695413264),(16,10847005300604660940839),(18,16309346334),(24,16912957470),(28,3925385817382702699704222881551757502893400078),(35,18943791092408439989870880025708347426),(45,15167873163),(48,1504313881341321230),(54,1067447679351627914),(69,11678122127),(70,1491095),(74,869297544769175725),(85,66498631687124958158471313),(99,465561775529117575319551556915063255744546),(113,136125575894832257351907518491613175422997),(120,1012654900665982928595003260938),(130,9150670557827942441133),(131,8929066404873044705419),(135,123615100178952994481725446),(144,1139547611231781084),(148,851278746333962378),(163,2089306092920087586909012038434833),(182,11806208973588706598929),(183,1139543208688459806),(192,10847144907794660253702),(193,1342104577746755594),(195,23757471843),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,14905419600110310195234),(201,92918531571846),(202,95117554827398),(203,99515601338502),(210,136355885244595),(216,1139516820946329776),(217,12027736546106405347334),(218,10847144912192706764806),(229,106115557138462),(230,1035927981531660455),(231,1035923583082487942),(232,1035927981128999046),(236,7302553858654636807934968194465862),(237,14905428604010761609222),(239,931039717331005828323848421448),(251,2434149150677748454006948261855266),(253,4929100957977402469016370397888576),(262,837765199746654346),(268,500916249596007452038377671161135122415682),(290,788223404620783751),(328,1080969475564880016),(329,136903694680169),(333,16616688732438838669006218255830958086),(335,11289920815357093109778),(341,9187347846252058771629),(346,837769598330101906),(347,1089971177462849682),(348,599232499111751435999570624679),(358,124523639335178673135697940),(395,12618099930801560543254),(419,106115557187614),(433,1089975025887764626),(435,702630267789516861),(472,73450729886136926427553966),(478,9335174029561080512725),(482,34458075653716626754568226),(485,136345213673527),(486,12027736550504451858438),(490,1139544862318100653),(495,9335151509361906786461),(497,1121502422369714342),(498,9187528014429429596364),(499,1121530463943147701),(501,136903225057464),(505,837736057117794362),(508,181424519471114),(511,1121523865061171383),(513,1080992019110232241),(518,8929066404872709161106),(521,15168282794),(522,1139547610761617589),(526,1067447680156934282),(529,1040455772226904199),(551,16107839632),(552,9298280542513306992820),(556,76171514204266814009647305),(557,1522279351851835410),(560,129755929600173),(566,75264524669134864467296432),(571,991321),(572,133605831123122),(583,2031705),(587,139104530301141),(591,869295345208991904),(596,2031833),(597,511805285337479959051515661745160391819330),(615,307039356319737415769300418588),(619,125359158263965),(621,1139536064882999453),(626,869298093987963025),(627,134704335896755),(632,69823878667341090608521391),(634,16242229475),(635,136355885326525),(658,3579060207452397232153),(662,13282160193960348811304),(663,13282196226605859799080),(664,56826413437437686706446470),(674,1117024664621465768),(675,1080992019110232232),(676,1117020816129196200),(677,1117024664621220008),(688,139104597016749),(689,6510288974),(690,127008761258150),(691,307042076661085965716877230124),(701,1139531665762648237),(702,1135039063399170220),(706,4464634531228745654297),(710,15906709713),(712,1139547611097038878),(723,93696068076206599713513494),(725,29319845686869884500394006),(736,13872496542212319518776),(737,76171514204268461733347497),(739,13724936101522781667380),(749,9335169527061367193780),(750,131947905556497),(751,1135041812513849524),(752,1135043461982617780),(755,1020099166546597742856454406176),(760,8892357580805304320145),(762,1139544860908757149),(768,1121530462130864233),(772,213863334035514),(774,309521583996816496009782427728),(780,139104395927753),(792,133048558100567),(793,14351864145614343323654),(794,4464580488031405129753),(795,14647012050793696149510),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(800,15089887040847405711394),(801,3246987283428125360142),(802,34155991687204313848217632),(803,3514655),(804,3547439),(805,3350793),(806,3318029),(807,3481873),(808,3547409),(810,3350805),(812,3449113),(813,3514649),(814,3547417),(815,3186971),(817,1139516821147566234),(818,3350811),(819,3416349),(820,3383583),(824,9187573042176412975271),(825,1950141653927059470),(826,14499591230488700059682),(827,219910647988282),(828,98967590600790),(829,222109671243834),(830,29319661219450040407744537),(831,3186983),(834,3350823),(835,3186987),(836,11031450212346624032774),(837,1445681871819456550),(839,3481903),(841,34155991687194967395319822),(842,3186995),(844,1819518576525467666),(845,3350835),(846,224308694499386),(847,2892087),(848,3449143),(851,3547447),(852,3383611),(853,3416379),(854,80273610948638),(860,3547457),(861,3187043),(862,34458075653734221088358466),(863,1139516820946280621),(864,3187015),(865,14942313105852063088706),(866,15052993570294320398402),(867,3285347),(868,3187019),(869,139104060145757),(871,1035908187906162790),(872,1121528814205984976),(874,24181431311140196295327758),(875,3514703),(877,1067477921022230682),(879,1121530463808970968),(880,10551929453568162258970),(882,869297544366366874),(884,16175087821),(885,1089951383434608754),(890,100949475365906288218857546),(891,1080944184179867760),(893,1116972981198831736),(894,3579064710499651502097),(897,132505111208081),(898,3449191),(899,9335174027361922941128),(905,102816082608270),(907,3579060201952221806617),(909,36574175493949131160223792),(910,1661864000386105376),(911,96768768655499),(915,100617327452256),(917,1544791853705740358),(919,299616552525258930575983132742),(920,8296213655892576140887563882962958),(921,1616858794464968760),(924,1085473625417687185),(925,8929061902373466046630),(926,1026919683100868776),(927,11806208973589243494429),(928,1121529912375042229),(929,34156139261156903793066016),(930,842273747780214938),(931,3416445),(932,11326598117525976858630),(933,1585381974309797920),(938,869298643206905886),(939,34156139337730741036646417),(957,80273610948632),(958,34156139337732942207516704),(966,98967590600728),(974,36574286124867380446691360),(990,1950089428668399638),(991,1040437629345456297),(1006,123616834470152191827386402),(1007,36574286084320138514137113),(1009,73450582312183234219262006),(1011,837749804301860922),(1013,864771402066083904),(1015,80273610948686),(1017,14315123807345938333762),(1018,58337312380965099768905774),(1019,7822338331537795268742),(1021,23879015370781403396653070),(1023,1139516821147631786),(1025,1012672734756945604285477224482),(1027,869289846577012881),(1029,1135006073687965820),(1031,10551929453568162258958),(1037,85768416796702),(1038,869298094524833937),(1039,1121502422705299616),(1040,127006881923177),(1042,1139544311555645621),(1043,133603213631627),(1131,783705507583754289),(1132,1639378441399271468),(1133,864786795631353905),(1134,12322934001327489499206),(1135,1080930438539124793),(1136,125359158403281),(1137,3383655),(1138,2629919),(1139,1445673074652561430),(1140,1117019159009239136),(1141,3088695),(1142,136355548889177),(1143,299610809205174961963494801433),(1144,1292568830941724704),(1145,102816283074587),(1146,3449209),(1147,299615645461891771489036132384),(1148,1445722008624889912),(1149,36574286156377732283760672),(1150,1292599621294161976),(1151,133606233923782),(1152,3383599),(1153,29319845722928920706416662),(1154,3088737),(1155,299615645461932312132019552281),(1156,36574286124865180886564896),(1157,12986944725439260139551),(1158,13872496542763753201752),(1159,1292586425275514912),(1160,1589788262728384526),(1161,851278747542053002),(1162,129754184671371),(1163,13208413754460270772262),(1164,10551893412126692425745),(1165,3481959),(1166,100617260703894),(1167,827035228849661836432723279902),(1168,1085473625149415454),(1169,134706416558269),(1170,3023183),(1171,3547423),(1172,11142297321521979711530),(1173,103366643630123),(1174,1121502422503882782),(1175,15503081502),(1176,103366643761179),(1177,11806425149669892284448),(1178,2482463),(1179,11437499272096421175318),(1180,8855198355534348337206),(1181,9664208929),(1182,1094477525801844870),(1183,11437526296992653131814),(1184,9298276039463032791218),(1185,47832447041559),(1186,1504311682318065678),(1187,128104850071694),(1188,132502896615563),(1189,1364608281359892494),(1190,10551974489564368805902),(1191,837771247731761298),(1192,139104596893867),(1193,139104396050640),(1194,846779545692643467),(1195,1044962122311065775),(1196,9187564043226314105007),(1197,1139547611231568050),(1198,139104396001482),(1199,19647258394216945615552526),(1200,851266649557827642),(1201,1121530463808848073),(1202,80273610948694),(1203,3514721),(1204,2892097),(1205,1445708812874547232),(1206,3481935),(1207,1085473625417785504),(1208,10551785325185745502233),(1209,1292586425543950368),(1210,29319845686888028321480733),(1211,1134987379708313724),(1212,80273610948704),(1213,2028448957264014187371642338213922),(1214,1445681871819423758),(1215,3383607),(1216,36574286084320138514333728),(1217,1445686270402904086),(1218,19647073926779507122053142),(1219,2810167),(1220,1292563883072208918),(1221,16980418780),(1222,3449175),(1223,2810143),(1224,1292581477405999126),(1225,3383639),(1226,596758433233301074223644999712),(1227,1292563883072307222),(1228,69519986937908557633470598),(1229,1292563332980850710),(1230,26599578134329822517215302),(1231,58031686328785630658740238),(1232,869298093920985248),(1233,1139516820342284448),(1234,1116998272918667321),(1235,1040432131183337622),(1236,139103523545288),(1237,2892119),(1238,1116998272918749241),(1239,7121294490094010843182),(1240,810743601982406702),(1241,16980418748),(1242,2941271),(1243,1139547611231617208),(1244,103366643761291),(1245,869297544769192109),(1246,133606032556210),(1247,16309330098),(1248,1139516821147631770),(1249,103366643826827),(1250,29319845722916825407553568),(1251,102816149790886),(1252,129755929600175),(1253,1085473625686343855),(1254,1139547611231699122),(1255,13577884559340772655128),(1256,133606502359210),(1257,19647258394225192422604814),(1258,3383631),(1259,34155733468823776722681870),(1260,29319698112943135964528654),(1261,9298280537558256320614),(1262,279805884750272098667825020966),(1263,1139547611231748312),(1264,2744607),(1265,1121524407836917846),(1266,1139543210634641553),(1267,1139543209829310624),(1268,1044962120432017583),(1269,1040432130981970062),(1270,26599578080260235488075790),(1271,783706608773414958),(1272,138550747488286),(1273,8929061886975671803965),(1274,13208413754460270542886),(1275,19647110820264355939139598),(1276,16309330130),(1277,842269899086741643),(1278,14508844000472858901004302),(1279,74962293209726508034556072),(1280,1035930179346415643),(1281,16711983288),(1282,132505715417264),(1283,3481969),(1284,103366643654795),(1285,13557538989),(1286,15570763865),(1287,136351858475181),(1288,11806208971939372072977),(1289,614091105974093065720966881456),(1290,103366643761203),(1291,103366642786347),(1292,102816753819802),(1293,53332085841953),(1294,2028448957264014187361744988487686),(1295,2028404384168011861222355525255174),(1296,1693481561117065272),(1297,13872496542762679066649),(1298,47283362537527),(1299,19647258394225192691040270),(1300,66526225375289),(1301,136343804387383),(1302,12618036865563303231567),(1303,8375664084311025746090),(1304,13872496542762075086873),(1305,1085497266260017296),(1306,15167774859),(1307,11806461178466844147744),(1308,13872496541113814548536),(1309,139104396001450),(1310,1508768004556062768),(1311,139104059564125),(1312,96723400612527874823880736),(1313,139104597450972),(1314,66526225309751),(1315,19647258430258388293386262),(1316,139104060407989),(1317,103915594293390),(1318,96218677321870),(1319,1085473625686335657),(1320,139102986403949),(1321,1085497268072218825),(1322,139104597278893),(1323,11437373169657520209951),(1324,1135040155125456974),(1325,1139544860908855483),(1326,2040037),(1327,8560226104488653357120),(1328,1080943079768596527),(1329,9150449786876590481433),(1330,103366643826845),(1331,139102986281117),(1332,1116998273120764077),(1333,5111783787408652626005325860470984),(1334,13872496542762007986201),(1335,1103514961828012178),(1336,1121515066820534441),(1337,1914056233065988110),(1338,8486326530506415587462),(1339,1896046233139953686),(1340,106115020226720),(1341,134156727500883),(1342,9150454358654328406176),(1343,134156726853683),(1344,1094477526070509718),(1345,136905573728361),(1346,1094477526070542490),(1347,869297544030929050),(1348,1139543212178481356),(1349,1121530462131003561),(1350,14564253830),(1351,12987016787981636993041),(1352,3023201),(1353,75264635322574957228515506),(1354,12986944727638752886809),(1355,136905573990569),(1356,26599578134303431016529942),(1357,1292586425544015904),(1358,10551929440923711389721),(1359,1094498968359362743),(1360,127007620407462),(1361,134156727935186),(1362,16926990841650492131688462),(1363,16240828446),(1364,11806479192865420607517),(1365,1139540462862344379),(1366,1121529913046376658),(1367,1085497268139204777),(1368,1121528813870252208),(1369,29319698144468883111936022),(1370,7626978365443625745080110658355225),(1371,134702725243050),(1372,29319698112917294823981070),(1373,5132056291677862923232846442594336),(1374,10551803340134145040406),(1375,26599578134303431016529945),(1376,16980394189),(1377,1099011914909311159),(1378,1288108110657085462),(1379,15167996043),(1380,1121530463943147702),(1381,623997044361371742119478616244),(1382,1589806406616678432),(1383,103366643785882),(1384,29319698112943136233275424),(1385,1544765462205054998),(1386,102815746965565),(1387,16926990841650492131721238),(1388,1585381974309830688),(1389,1121523315305275561),(1390,134156727894229),(1391,96718234826095207838384153),(1392,1085494518957400233),(1393,26599578134303431016497166),(1394,29319698112917294823981078),(1395,13577312604388730871887),(1396,3514711),(1397,26599578080260235488083990),(1398,26599578080272879938953242),(1399,133606233923784),(1400,1121523865061040297),(1401,12986944725439193096224),(1402,12987052816778924392473),(1403,1085497268072095913),(1404,1139547611097399465),(1405,6936818041062713122950),(1406,101167352135815),(1407,1094500067938238664),(1408,37782510927659966457446429),(1409,1657454962584191024),(1410,1139547610493149365),(1411,1094477525197996179),(1412,102815746203675),(1413,1121530462130938039),(1414,1085473625686343849),(1415,139104395952316),(1416,1121523865061089449),(1417,13577312604388260962352),(1418,1139543211641413819),(1419,8486331036855090659496),(1420,1292568831210225696),(1421,29319845722916825340444701),(1422,2515308503280075497729613917339700),(1423,13208413754460270772294),(1424,824256049930616982),(1425,819684822149750799),(1426,8523413676186859257991),(1427,1121523315976634537),(1428,127558852821192),(1429,1044962122311065769),(1430,100059182260247),(1431,1121529913046130869),(1432,5111783787408652626005323712725159),(1433,1121529911972389045),(1434,9335174031210750705864),(1435,1085497266327126161),(1436,819754099772031030),(1437,36574286156395326617550880),(1438,106115422855322),(1439,1094477526137757862),(1440,3579082724901046706193),(1441,56220363783318729667117082),(1442,9335169526511208620205),(1443,34156139369260888915304480),(1444,9187577558973266985127),(1445,279803768576604364068803043354),(1446,1135039062661112010),(1447,15168258157),(1448,284744042757759830836367278102),(1449,12212194982943049449538),(1450,9298253519815964197066),(1451,792729753094414482),(1452,36573216146123571549315086),(1453,7626978369070845925781767211909152),(1454,849303339624973870246088081440),(1455,7626953570371634206016490371997718),(1456,710650428004830577800832614425),(1457,6774572421017909044438524787998786),(1458,72542670448848202592682128),(1459,8929070911221921120426),(1460,12987052816778589241376),(1461,132506721845421),(1462,139104395952309),(1463,9335169527061703000269),(1464,132506721845329),(1465,12987016787981637378080),(1466,1121502422705299632),(1467,827042477460455760500823244872),(1468,34155991763778151360233489),(1469,120960373448843),(1470,139102986395821),(1471,6775144348107096136484854834585618),(1472,11806353092076122865689),(1473,1139516820409286813),(1474,1085494518957547718),(1475,1085473625686147217),(1476,1085497266528592017),(1477,132506990485703),(1478,132506990485680),(1479,1085495067505336465),(1480,8560329705972183711912),(1481,10551929440923711381518),(1482,133606502359242),(1483,1094478076094660755),(1484,1139544311555596466),(1485,8296332496021207130562548075782162),(1486,103375628089503363965288518),(1487,1139547609419415733),(1488,9187564044325960188108),(1489,12323911273100780077126),(1490,127558852821209),(1491,1121523863249158325),(1492,76473745668182069678473425),(1493,14564253847),(1494,16926990841650492131713038),(1495,1139544311153000629),(1496,1445708812874612768),(1497,4464548965583463874585),(1498,9335174030111037751517),(1499,1139547609687875765),(1500,132506990280785),(1501,132502896615566),(1502,133605830836371),(1503,1139547061408456877),(1504,102265051004955),(1505,14564303048),(1506,1777869),(1507,1094478076094898330),(1508,1139544312226742453),(1509,1121529911972421813),(1510,1135041812513890484),(1511,1121521114201645228),(1512,134156727935154),(1513,116009685147786),(1514,247605539200120032794440384522),(1515,129755929501835),(1516,846779546028163211),(1517,1116992769119412278),(1518,9150404751430072582169),(1519,102816284008602),(1520,133606166577322),(1521,102266796220470),(1522,11806479223652350337056),(1523,117269494144196338226946082),(1524,11806208973589042167833),(1525,122105197422654854925770786),(1526,102816485294234),(1527,869295895300276381),(1528,1012671525831125987457279295522),(1529,139100771664029),(1530,133605831155925),(1531,1049435481946013865),(1532,792729752825897095),(1533,100949106403997718168330257),(1534,1085463728873414798),(1535,103366643802266),(1536,133606166700245),(1537,1085463729074946190),(1538,1139544860908757171),(1539,1085463728604979342),(1540,1585388571379564576),(1541,1094478076094881962),(1542,1049465169229701254),(1543,132506319167658),(1544,1094501718346637516),(1545,1121529913046163637),(1546,1040428282691272873),(1547,103366643761299),(1548,702614870398582801),(1549,571996609764109550677930729494),(1550,837768498281513018),(1551,114912589840528),(1552,9298023808193931870364),(1553,98416425255046),(1554,9298276039463032750258),(1555,1040432681274695830),(1556,6567734513308464062525),(1557,564555066033151200969620537478),(1558,1085495065357689003),(1559,73147133372170714242826386),(1560,139103052677148),(1561,15369437304),(1562,11031603344631304355874),(1563,1085473625619234989),(1564,62870636513462784874889232),(1565,9298240001317547622554),(1566,127008760782983),(1567,1035927976296177703),(1568,1121528813870399654),(1569,1121528814205796553),(1570,1139547611231699126),(1571,139104597205180),(1572,9150454358654328373421),(1573,9664061455),(1574,1080966175620202523),(1575,12322888959833724805134),(1576,13577312602188029493265),(1577,279794095989311702883513843726),(1578,255042247670909129261354000398),(1579,12617969311018801094687),(1580,594267439663465209145850069019),(1581,12987070831177165439005),(1582,160949132097932079029763121166),(1583,1121530463204548777),(1584,26296202859679909463449614),(1585,12322934001327489499150),(1586,100954161410866409458188302),(1587,111228259463236327041671215),(1588,133606166700233),(1589,105557411618831),(1590,1139513522210095258),(1591,8929021365024385925136),(1592,8929034874177625145458),(1593,8412584591307564245127),(1594,68915892971992665942253714),(1595,1139516820879220912),(1596,8412526042313250930856),(1597,846779546095444138),(1598,846779546095444141),(1599,1134986279256858705),(1600,98967590600734),(1601,702640713217220636),(1602,864790096045736000),(1603,12986944727638216015889),(1604,102816283992218),(1605,127008760971398),(1606,133606166544550),(1607,1035933472713662528),(1608,133606233923750),(1609,102816753819818),(1610,101716571013289),(1611,1860043827621675046),(1612,76473487157030168680571050),(1613,564558995521729838427049132200),(1614,139103388934314),(1615,139103388950701),(1616,842269349196808334),(1617,36574175471427282584936465),(1618,1860030631871332366),(1619,139104396050608),(1620,9187505475537685807239),(1621,12986944725439192760337),(1622,1139547611231781052),(1623,869297544567840928),(1624,869297544567799968),(1625,124258371461295),(1626,564558995558641345920847175850),(1627,1892581),(1628,102816753770665),(1629,1121502421899878560),(1630,36574175493945280184918033),(1631,1040455770549117063),(1632,806241102067851402),(1633,13208337187767973437478),(1634,6789226074625692450954),(1635,95119232442398),(1636,596756620582720688440323932307),(1637,16912138299),(1638,6510288926),(1639,117112015749264),(1640,134702725243019),(1641,12987016787981905813536),(1642,13577348635934797389872),(1643,111225640025577860217970735),(1644,1139516821147680944),(1645,1139540463399272636),(1646,1121528814205984944),(1647,1139544861445783740),(1648,7121276478999942758446),(1649,16175112368),(1650,53330676293662),(1651,9335174003719671251113),(1652,8523413676186255278230),(1653,139104597450940),(1654,1121523315976249510),(1655,8523413671788208767118),(1656,1135033558256771143),(1657,1585315452715008030),(1658,56221544640707357679141002),(1659,1508732266602610702),(1660,614091105974070521880817033383),(1661,101167351849095),(1662,75264598469595566888624303),(1663,75264635363083714307678358),(1664,792729752087707787),(1665,9150666051479267508390),(1666,62127843434526),(1667,9298276032309361516649),(1668,8707881118572953829547),(1669,1062973769357050028),(1670,8966180596340978229422),(1671,9335151509361437122737),(1672,79172421288017),(1673,53328528785425),(1674,7121271967153038532638),(1675,1094475876803190950),(1676,1135039062660710570),(1677,9150675058121249792105),(1678,8412584591307564245134),(1679,1116991675178483832),(1680,103366643810479),(1681,74051171000359422397972512),(1682,96768768712870),(1683,68915893012529460567990440),(1684,846779546229465235),(1685,66497856779740531735527564),(1686,1085495068780265643),(1687,76171477315281164759933111),(1688,1139543211641372845),(1689,76473708765689468830515373),(1690,1067456478330634413),(1691,1135043461781430389),(1692,76171477310752275358351477),(1693,124806650757288),(1694,103366643826731),(1695,8412557571359201657000),(1696,68915413320611904489603206),(1697,8412526040113757872262),(1698,869297544769167533),(1699,869298094524981417),(1700,1121502422705234089),(1701,68915671624569631903293594),(1702,788223404419457159),(1703,68915893003520062491336849),(1704,1094478076094898346),(1705,1094477526137757831),(1706,68915671629080378624761991),(1707,846779546028318867),(1708,9335169500120043937965),(1709,102815746203699),(1710,299616552525231908976138125329),(1711,1139547609755197624),(1712,9298262511619103187123),(1713,824254950485901447),(1714,75263602093209058765250726),(1715,13355901074),(1716,124256693625002),(1717,1135039062660751530),(1718,648580472037040158),(1719,74962256302728111354945702),(1720,1040432681274720431),(1721,69823878640316744065187990),(1722,1040455771018829958),(1723,1022438075786420378),(1724,8412526040113959207050),(1725,842269899086971035),(1726,56630687883294),(1727,564557786411420262863350186122),(1728,98967590600782),(1729,1035927975088218151),(1730,828762948898177171)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2048960,get4 s2048960 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2048960 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x246c3c18b1475 0x175c69d800f001a 0xa045868ceb0a0a 0x181c60e4b0d873e) (w 0x2734638836f1b13 0x30cc0078d3b0e7a 0x2c341be83810bc6 0x362e2e485fa961b)) (q (w 0x2c34143853f194d 0x363622383be961b 0xca41958d3b1b0d 0x83451d4d87961a) (w 0xca41958d3b0666 0x18a26c7c231161a 0x363c4278d9186de 0xca46c380090a0a))) (q (q (w 0x361e2b48b0d0656 0x14142808d0f194d 0xcac2b48d87001a 0x329a687cb0d0652) (w 0x343c00785010736 0x18a458683290656 0x15a4687800f0a0a 0x343e586832b0652)) (q (w 0x9ec6c3cce318f1 0xcac1948d0f1362 0x17cc6534d0f961a 0xe041408b0d0c52) (w 0x2312687c5691a1e 0x20f26c7c8510c0e 0x1e226c9c8290c0e 0x5ea6cac10101e6)))) (q (q (q (w 0x244bc4d9789b2 0x1e2a6ccc00d001e 0x59e3b287ab02ce 0x1e043e180f51091) (w 0x2cb66ca8b2c9b37 0x36760ad815f0ec9 0x3662008c00d0021 0x243674d999146)) (q (w 0x1b3e458800d001e 0x1e3a6cfc37d0741 0x3c6384da18622 0x368e188879298e3) (w 0x231a6d2c1ad13f9 0x24426d3c83f035a 0x25c26d4ccd30106 0x20c21648fd91fa))) (q (q (w 0x36b608082ea9b57 0x335a6d7c11312e1 0x29fa38ec25f0e3a 0x17ac49f850d0b7a) (w 0x29fe47a86a10e0a 0x354264ec2011939 0x23943704cd78402 0x1eac3e681571552)) (q (w 0x8da6d8c10d0246 0x97c1cb4db383e6 0x36de0ae878a9b6b 0x36e6184815d0729) (w 0x181c45685d11151 0x36f64258dbb8c0a 0xb6c6688d290311 0xb6417c82fb005a))))) (q (q (q (q (w 0x36fe6de8cd185aa 0x27f26e0c0831105 0x18144564dc38106 0x22b430188a89b8b) (w 0x37262eb85cd1b8f 0x8e40f9834b1b79 0x20c0a6866f0d1e 0x1f3444988830202)) (q (w 0x36fc419881905aa 0xe7c12883a102a2 0x224a6dec2db05b2 0x20cc2e888ad1b62) (w 0xb5416d834d10c2 0x36f44d68dbb1096 0x55c6294db19b7e 0x2db43d58083114e))) (q (q (w 0x12c409187cd1106 0x218440c8603115a 0xb5416d834d1b7a 0x36fc4d68db11152) (w 0x37246dd884b1b7a 0x97403989f69033 0x1f3408088929b63 0x20666df88331032)) (q (w 0x18aa34dc69b0e51 0x14042fc4dbb89b2 0x236c4344dbd8a0a 0x9e41d148db94c2) (w 0xd2c177824694c3 0x372615785b69b7f 0x372e184898315bd 0x29a26e6c27f0745)))) (q (q (q (w 0x15a45c44a69833e 0x20c45968b509713 0x227c24788ee96a3 0x932477c7891126) (w 0x1cc0a54dcf8372 0x374e03987ca9ba3 0x1b0a6eac5c50789 0xc745c04dd7898a)) (q (w 0x200e1b088029bb3 0xf1630383590789 0x376e21e821909d5 0x377624d84a10d8a) (w 0x61c37f8ddb0d85 0x17ac24d84a10b42 0x23d450389670bde 0xe5435986b50d6e))) (q (q (w 0x168618a83570a46 0x1ca237fc48f0bdd 0x126c16485c70fba 0xb261ca85ef0bd6) (w 0x19e2394c0450305 0x8ea6edc26f04ea 0x2bca394c2370e52 0x13246eb4af38942)) (q (w 0x255c0e28d6e9baf 0x8e400e81b49adf 0x85446c4ddf846e 0xd641ab8bf091b3) (w 0x2fc612f83971266 0x378628c89471a05 0x1e226f1cb2d0f95 0x15941df4de582ba)))))) (q (q (q (q (q (w 0x37a621b88809bcf 0x1a1438a88d91bbd 0x126c20486c50d86 0x13b4275852b0a52) (w 0x281c4b3858b0b12 0x23da295c6b50d6e 0x40c14715891e 0x8428648d9836a)) (q (w 0x159a010c523163e 0x82412545678812 0x17bc3428ddc9bbf 0x23d450389670042) (w 0x1acc35a86b711c6 0x82342c5230d5e 0x1cb431c88e30cfe 0x1a141ca82c906ae))) (q (q (w 0x148c134825f04ca 0x1c646ee84ec8593 0x8438488e312ce 0xc543ee86390cfe) (w 0x9a412f82650592 0x9a604289fa84cb 0x1cb4164ca230f11 0x1a1661e8c8a86af)) (q (w 0x1e224fdc4cd0f51 0x20c0a54ddd9766 0x37b624789809bd7 0x17ea6f7c45f0b6d) (w 0x6ec6764df18a66 0x37ce33c8ced89e6 0x19e26fac1130f51 0x31426fbc27704e2)))) (q (q (q (w 0x18144244df984d6 0x37f60d382ec9bf7 0x9326ffc37f0cf1 0xdec6ff4e0180e2) (w 0x380e0af87889bff 0x38162e683290bf9 0x3576449848f1ab9 0xc244c1c9831b71)) (q (w 0x381e4188789165a 0x1392319c0fd0c65 0xb3c4e544e584f2 0xe1c33c4e0985a2) (w 0x14dc6534e0b870a 0x13ac2af86ca9c1b 0x1adc50389670b12 0x16f451046cb8d6a))) (q (q (w 0x2f465e888989c1f 0x26a2708c49b0d89 0x15c433c4e13971a 0x30360148c0c9c2b) (w 0x52270bc4ad0b6d 0x381c70cc669067a 0x1f2c59683950d5e 0x381e41887890612)) (q (w 0x524336833514ed 0x20c41848e070672 0x217c3c487cb165a 0x1abc6dc43359092) (w 0x181c44e4a778cd2 0x386e2eb86789c0f 0x19e270ec56919b9 0x379419a4e1f8aee))))) (q (q (q (q (w 0x226a19ac85f0f96 0x16f45214de59486 0x388e2e4862a9c43 0x357631585bd1ab9) (w 0xdf431585d11c0d 0x389613682730cf2 0x329a713c2d90c55 0x357444d4e2983da)) (q (w 0x1d8c71386791c52 0xe7c0bc8301141e 0x37ec45083830746 0xcd44498e03113e) (w 0x2b6656c85989abb 0x228270fce291c3d 0x241a713cdfb1486 0x36bc6184e2b886e))) (q (q (w 0x123c27486f9124e 0x224c26188310f12 0xa5c5e84e2d9c06 0x17bc174889b0a46) (w 0x16f447a86a11c4e 0x2d4447e866d113a 0x123c59683111b5e 0x35743d481130f12)) (q (w 0xcd471288311c06 0x224c4248dfb1142 0x228471687cb113e 0x1f2c44988491bf6) (w 0xdf42eb862a91fb 0x2d46139826d0cf2 0x33b42a78b49048d 0x227462281210b92)))) (q (q (q (w 0xe0433c832b0c0e 0x23f45a88d0f06fa 0xcd44248dfb1142 0x2d447118e0696a3) (w 0x37ec45088fd1092 0x2f461c0867896a3 0x1ea40898de90b55 0x224c7018b2d09b2)) (q (w 0x23f4687889b1092 0x2d443e584c3066a 0x32b247ecdfb1142 0x2d46303889d0ae2) (w 0xf642974ced8cf2 0x17fa1ecc50d0a22 0x106c1df452f8a72 0x28826aec599140a))) (q (q (w 0x3e43194a2191ea 0xf660c383d881f3 0x2122319c3290741 0x15a451f4daf9996) (w 0xefc2e78adc947f 0x311256ec1a70aca 0xdf45e84dfb89e6 0x2a865508a5297a3)) (q (w 0x16645c684971b19 0x95444d87630ad2 0x95e128889704ae 0x27fa6c6c0790f95) (w 0x74c12d889b0ad2 0x94412b8d8d0536 0x21cc11e82370036 0x141c3f88897112a))))))) (q (q (q (q (q (q (w 0xa1c6534e03835a 0x389629085231136 0x2f4433c85691791 0x2f262918e251136) (w 0x126c36387250b8d 0x14342f585ef030e 0x226c1408ca68e4b 0x2f2629085231792)) (q (w 0x389647a87050e49 0x380e0d68e0305d5 0x25fc48d872d0e49 0x38943468e030d46) (w 0x6b444e889f0c16 0x2f2419d8a450532 0x224c19a8607113a 0x212447e88171b5e))) (q (q (w 0x1bfa14cc831113e 0x6b4173897f0e5a 0x2f2447e88171062 0x227c4248607113a) (w 0xf2c14c8daf066a 0x14d444d42999062 0x205c0e9825b1722 0x363400d829a8e4b)) (q (w 0x1fc444a887305d6 0x2f244bf83569793 0x8f411b82570e4a 0x20c444c84f3102e) (w 0x1a3447a82c886af 0x2b041df883106ae 0xb2644c889709e6 0x20640b80811101)))) (q (q (q (w 0x95c0408d8d0535 0x2254439823d046e 0x205c41888490fe2 0x2202040cdaf11fa) (w 0x191c0a7829b8106 0xc3c17180810d22 0x16d423c85bd0592 0x20c414b833d0676)) (q (w 0x224c6d788fd102e 0x227444c87cb09e6 0x205a040c8490c0e 0xc1431c42c98536) (w 0x1a9c0a782e701f2 0x96c63186d9124e 0x28ec1fb889b1102 0x7cc0fa833f17c2))) (q (q (w 0x21cc11d823d04ae 0x13cc44987f1112a 0xbb207cc607113a 0x3e434686a1165a) (w 0x36bc40b88310102 0x22643e582c9113e 0x2b7447e88490532 0xa6444c84f31582)) (q (w 0x212444b8607113a 0x1e431e40819b5e 0x2f4467640f980fa 0x22020a7c3290656) (w 0x238c2af871915ce 0x14841f7850d166a 0x6b40a789b71b16 0x31146fd84ef1132))))) (q (q (q (q (w 0x343c44d8607113a 0x20c442488970102 0x224c6d788fd102e 0x37c15a4081866a) (w 0x7d62b48598829f 0x95e27985cf1bcd 0x96e42f8a251061 0x322a14cc9350471)) (q (w 0xc9c33c430589e6 0x8a42ac430f8642 0x15e45d04335843a 0x17c219dc5990b36) (w 0x17c619d8357888e 0x1c9614482830cf1 0x309c17c871f1981 0xb5459848fd838a))) (q (q (w 0x24546624add9692 0x321c4404b3199f2 0x2f2616b86289743 0x9dc7144c878ba2) (w 0x7f467c82469983 0xb645e44ced84e2 0x15a467686791793 0x311c2db4d8d912e)) (q (w 0x311e16c82cf05ae 0x33060408cc11b19 0x363615285d11c2d 0x9dc33c8b6d1c0e) (w 0x225c2b48b3119da 0x3312598c0811092 0x33045984ced8e3e 0x2e3466d4b319136)))) (q (q (q (w 0x2cc65988dae9983 0x259c27584c314a9 0x1ea41ad83950d6e 0x2e342f9842f07be) (w 0x37dc70f85970b32 0x21241808321061e 0x2c6c3d443df8102 0x17f426184db0916)) (q (w 0x2c142eb8b6d0a7a 0x212444b82511bee 0x1ba438345f38102 0x122c4db84f51bcf) (w 0x44c17d80ed15ca 0x382c4b287a91992 0x14fc6628cdb0386 0x329c48a8b8d085e))) (q (q (w 0x15a42f988fd03ea 0xf7c0408849112e 0x224c59887cb1136 0x1b2a1efcdaf10be) (w 0x9bc1128763088a 0xe640f48c470cf2 0x381c449830104a2 0x311c70345f39092)) (q (w 0x241c3c44b319092 0x224c44c83011bd2 0x13cc7034c47913e 0x19e40f689571993) (w 0x71412381fd1662 0x2042f98849188e 0x205c1ef8daf10be 0xf1434080208be7)))))) (q (q (q (q (q (w 0xc6c18a83590cea 0x1c8c35c8399072e 0x37a42f3858b11c6 0xb8442487f1112a) (w 0x1f72010c5230102 0x9940c387010b42 0x226401086071bd2 0x21243f8889510e6)) (q (w 0x8644f808105c2 0x8447e8cc91add 0x20440b88931092 0x217c2f9860b0afe) (w 0x8640b83df1b5e 0x7f42ac84af0241 0x10dc36542658ae2 0x94411288810732))) (q (q (w 0x99427a81c5048e 0xc3c2b881fd0aae 0x100a1e2c0810602 0x100e4db8d8b07de) (w 0x16862bf88491c0e 0x362c71183ef09b5 0x7f470d45f3936e 0x93412581b71692)) (q (w 0x175c70a85568ceb 0x33140db8b490486 0x33b233ac675146a 0x19d427a85c91692) (w 0xf14040857f0b42 0x33f41328df28b43 0x19d629c8cde84cb 0x1cec58285d705a2)))) (q (q (q (w 0x16840e28d7104ca 0x15fc4498897078a 0xfbc2fe42658102 0xf1658285d70a8e) (w 0x205c1ef82650041 0x2e82010cdaf10be 0x8943b1862d0986 0x227464386790506)) (q (w 0xe6435b860712ce 0x15a4180825103d2 0x9945098ca684cb 0x34ca132c569112e) (w 0x34341efc679044a 0x16862b48bc903d2 0x259c2f58a3f09d5 0xe5435986b711ea))) (q (q (w 0x10bc2908cdb06aa 0x16840fa8ca7171a 0x212444b856904ca 0x996180889f0462) (w 0x226c44f87151131 0x1686180889304ca 0xb5c315848f1811 0x7b4595468185b2)) (q (w 0x69c6d989d08e2b 0x1c5433c8d030ae2 0x1a04703808109e6 0x1adc48089670b42) (w 0x226c12f89330d5e 0x224c424830104ca 0x18a41aa8ddc84cb 0x28ea2d0c4c30ba2))))) (q (q (q (q (w 0x2db42d084f51a12 0x227c1188893033e 0x846d7856910be 0x100403b84288b43) (w 0x128424d84cf1102 0x27544b384eb09da 0xe5c09586af0d6e 0x225443983550712)) (q (w 0x36bc305885f1126 0x25d46184401885e 0x10bc200862d0986 0xa240f5876312a6) (w 0x217c44988490cf2 0x12861288daf0ad2 0x28ec1ea85ad162d 0x12840cc821d044a))) (q (q (w 0x2040108daf0462 0x1d8c12e84008943 0x290c2e783bf088e 0x66466d838909b6) (w 0x12840fa89ff171a 0x217c132889f112e 0x16840108daf0ad2 0x83410f8d328803)) (q (w 0x13d451d855500ba 0x8411885a10802 0x2e6202ecdaf0ad2 0x294a106c4f3054a) (w 0x83470344018892 0x12866d780811092 0x2e3433c821f19b5 0x225c68689d11c1a)))) (q (q (q (w 0x10bc47745a18ad2 0xf7c128853712a6 0x1cea1efc2310b42 0x336c10f8a3b0a26) (w 0x329c7068b8d0cf2 0x17425085a107be 0x8c404088970ad2 0x217c6d7802104ca)) (q (w 0x281c6f4858a80bb 0x224c1aa83970d6a 0x148c010885f04be 0x1ea42478b1a84cb) (w 0x224c31684c309b2 0x157c514871c87bf 0x212412f826507be 0x36bc44d889f1132))) (q (q (w 0x99602e802110be 0x14aa1efc1a70a1d 0x21cc35789011bd2 0x141c04082e1112a) (w 0x18ac2b782568943 0xd6c3d484db0c5a 0x1594250839706aa 0x212444b8679037e)) (q (w 0x834279825f0c16 0x110470842578102 0x179c2748bf1087a 0x240426189670d5e) (w 0x87c11b862d0d22 0x340c4e881a703e6 0x13cc12b81990ae2 0x21243f8889510e6)))))))) (q (q (q (q (q (q (q (w 0x381c44d825f113e 0x224c424805d04ca 0x1760108daf10be 0x95e29a84490b35) (w 0x10bc132c22503e9 0x259c4db84eb061e 0xe5c4e286b70916 0x32b409083550986)) (q (w 0x212470385690102 0x136e22387068943 0x9740fa8b8d0ec6 0x225c2b484a104a2) (w 0x157c09044a19126 0x14844e285870986 0x14ae4db8d8b0916 0x4842618cd31101))) (q (q (w 0x2274295830f0ae2 0x281c44d80810c0e 0xe5c35b89670d6a 0x1686449884906aa) (w 0x1682340c21f13a1 0x174250889b04be 0x16866d7802110be 0x181c503852b1139)) (q (w 0x381a295c3970d6a 0x14ac1ad87a90be6 0x224c4248897061e 0x97c4248b510102) (w 0x1742d084a11136 0x286c010885f1b5e 0xbe2010c85f1126 0x2ef202ec2d105ae)))) (q (q (q (w 0x6dc39d44a18562 0x69c07682fc8a57 0x180c44e45a1829a 0x1c5602b83348be7) (w 0x19e2236c46d0b2d 0xc7c1918dff1b9a 0x37fa38ec0810042 0x1c741d083a5050a)) (q (w 0x9ec58b471d8042 0xa7a3eec3250a66 0x1b40a147498e92 0x23be12e8a3680db) (w 0x34fa4abc91109d9 0x33b2509cd4b03f2 0x8144aa4a1b8386 0x28a6301886a92ab))) (q (q (w 0x17b41ca861b09d1 0x23d435786ed0c37 0x186a51bc66d0cd2 0x25fc4b386af0e5a) (w 0x62417f461b8d4a 0x34fc0078009001a 0x10e469c8908947f 0x34ec6c084931a5e)) (q (w 0x223a595c3011a3e 0x13a427584930872 0x18dc33081189663 0x53449a823c8c6f) (w 0x3b449ac1f30cc3 0xbe417d8353034e 0x2e66111834e96a3 0x199436e4ba18456))))) (q (q (q (q (w 0x1996065845b0232 0x2ef61d383ab0911 0x69c11a824d0005 0x1d225f8c25100e2) (w 0x166a0c2c1850192 0x265c3704c098a7e 0x14fc68c4c318202 0x311e2fe85ff0b5a)) (q (w 0x13e1a7804f0285 0x104a643c07312bd 0xc0c5f5441389e6 0x332629f846c998b) (w 0x32840014cfd8512 0x29ca684c0710106 0x18da1c8c66f0722 0x3532539c07b00fe))) (q (q (w 0x81c1224d0d840e 0x20c68480031672 0x16bc2d88ac89a13 0x35362a185fe9a73) (w 0x1c4a6b7c4cd0f31 0x89466e4db3834e 0xe444074de98456 0xe460808083154a)) (q (w 0xf0c24884351565 0x7145fe8adc8787 0x214102824f1406 0x37ce3508dfc8923) (w 0x19b2643c25d190d 0x1c44074df39be6 0x13a424987709bff 0x320c5b44b319662)))) (q (q (q (w 0x31fc5b44e038f6e 0x2cc470184cd11aa 0x33261438cc89663 0x17743b084370ed9) (w 0x25410e8a868bbb 0x382e29d851c9c07 0x1e0a34fc69f05d1 0x3dc5234e11892a)) (q (w 0xfbc2534e158612 0x17f42fd847b1c3f 0x3896144859a88f7 0x9bc1254e278a7e) (w 0x2f32717c1f91c5b 0x373c2ff85fb127a 0x280c39e8275128e 0x71c5a44dcf9c5e))) (q (q (w 0x65c103824f17fa 0x25546e782d5054e 0x2cb41c8895e832f 0x1dfc3bb879104be) (w 0x2b3a1c8c7870f06 0x1ac1df4e318246 0x29ac15980eb0286 0x1ae0918a03094e)) (q (w 0x1e1c3bb80830721 0x21ac6e588ca8723 0x372c4454a6b907a 0x180c5354e33905e) (w 0x372a535c003165a 0x1f143e087d501ee 0x11746bb85b29c6b 0x29ac71a4e378b96)))))) (q (q (q (q (q (w 0x14ec03583911c6e 0xc14b85430a7e 0x38e6091834f03e6 0x1e406587ed0c6d) (w 0x1b845de84850106 0x1a3c3238ae9047a 0x38ee17686a30d4a 0x20bc68489d71075)) (q (w 0xccc71a8b2d1c76 0x7c40d383910026 0xfdc49e80a70b36 0x3ac260804f0286) (w 0xacc2d783eb0076 0x17ec23e8bcd094e 0x4ac14b8a0d0bfe 0x48c1a781f30006))) (q (q (w 0x5440bf8e310e7a 0x10dc33e40139406 0xe4443788411122 0x14ec71c88cf19e2) (w 0xc14b80130a7e 0x1cf4091834f03e6 0x280c0a8817f1c62 0xee2a184d68027)) (q (w 0xfac5a682891ab9 0x16b401d85ff094e 0x11ec25784d30bbe 0x280c718873d0026) (w 0x372c467401382fe 0xee535886f1082 0x16641c88e35165a 0x2a423a84c10aa2)))) (q (q (q (w 0xfbc0a184a7014e 0xb542fe85fb08f6 0x7cc00982a905a6 0x48c14b8151069e) (w 0x257a009c17f0006 0x1e440418b2d04be 0x13e3c387830eee 0x33c2054c4a7188d)) (q (w 0x31942748c670c26 0x19a4503896d0dda 0x1c44f6814d0cde 0x112c26080b507ee) (w 0x125405483b908ba 0xd540278e35165a 0x2cb401d8151052e 0x14ec0f5804f1c6a))) (q (q (w 0x14842a181ef0a7e 0xd54001829702a2 0xfac7128d188077 0x11f45e684a70b5a) (w 0x1cf401d85ff0bf6 0x4f409d83750686 0x48c501801306e2 0x11ec0a1401382fe)) (q (w 0xada01dc2d305aa 0x50c03580d31c6e 0x135c091803b069e 0xec63c85430a76) (w 0xd3c04f80a103f2 0x13e0918a03032e 0xd0c39e827517ed 0x31e2035c37106ea))))) (q (q (q (q (w 0x2840fc853f0076 0x65c1a7804f013e 0xee0918a0300d6 0x25540cb80870319) (w 0x64c042824a809f 0xd0c39e824504ea 0x2f34159804f06ea 0xec2ff85fb05aa)) (q (w 0x4e0bf8a030026 0xee63580831c65 0x31844158c531075 0xee71a8b2d0076) (w 0x1dfc3bb808318c1 0xee01d804f8f0e 0x2cb40a682e91645 0x1f0407b82e880d7))) (q (q (w 0x1be449386a700d6 0x10bc027849509da 0xa01dc03b0b36 0x7a40f6803b1972) (w 0x4c18082cf065a 0x1dfa009c29702a2 0x1e0a01dca2b17ba 0x250a027ca2b14c6)) (q (w 0x1084630406b965a 0x2a63ec888f013f 0x186c3e2809f10b9 0x2a42f784f9099e) (w 0x13b41eb8467080e 0x121c2428bbd09d2 0x25fc57489670e5a 0x13c03582e90d4a)))) (q (q (q (w 0x12144c98656813f 0x29cc05f80cb0212 0x2cb451b8a9d029a 0x1f04417883f063a) (w 0x20b43bf882b1082 0x4c247809f0fc2 0xa5c0a883330256 0x804607401382fa)) (q (w 0x2a63018796813f 0x4c15784950c62 0xabc2488dce81a7 0x180c3c9413b8542) (w 0x4c122c2af032f 0xe461898bea85a7 0x185c6eb895f072a 0x1abc37684e907af))) (q (q (w 0x20c1e1814d0cd2 0x21ec40088b7111a 0xc15780f50c06 0x124615789f11452) (w 0x32c021801f0c6d 0x2a740a68485090e 0x1be437689271326 0x40c17e40cb81ea)) (q (w 0xc9c13a81b71436 0x48c16984911426 0x4c156815102fe 0xa169c0d314ba) (w 0x1c404183010276 0x249c32e814d0212 0x115423884850dce 0x13a42768407099e))))))) (q (q (q (q (q (q (w 0x1f6c07a80cb0786 0x21fc0a8833302fe 0x1e5c4488809117e 0xb4c00982af11a6) (w 0x642069c12b01a6 0x20c0a6413b8632 0x5f218cc0f505a7 0x65c3cb40d381a6)) (q (w 0xc7451b8318832f 0x2344435888d0fae 0x233a248c0030c06 0x13b4217843716c2) (w 0x22443ed80cb0632 0x21fc437880911aa 0x123c00181970922 0x65e0be81510256))) (q (q (w 0x124613a81b70499 0x284c07a8a37158a 0x21ac45c87d7063a 0x91430182af11a2) (w 0x1c7c0438976848b 0x284c13a81b70922 0x48c12282ad1182 0x123c0a8817f02fa)) (q (w 0x4c15780d3032e 0x180c40540138666 0x5fe0068d7881a7 0x65e1bb83731b31) (w 0x91614182890e79 0x34d2269c5691199 0x334431445af86ee 0x27e445c45df86e6)))) (q (q (q (w 0x16f4261879c8c37 0x1c7e314862d0caf 0x88c52a84b1069d 0x12c41a6494386ee) (w 0x385c09049558c5a 0x22e463849778b92 0x34ec0bf855693f3 0x286e1bb8ace9427)) (q (w 0x289a514c3771731 0x3302515c25d00ee 0xddc514834f043a 0x298e1bb8d30946f) (w 0xc2c3ac4a6b8962 0x15442604a738ee2 0xd3431681a50aa3 0x13641bc81230c56))) (q (q (w 0x97c58941a597e6 0x2c4e1fe8558958b 0x34591c18905f1 0x28a42ed4b998012) (w 0x26cc1a6873d055e 0x2d460418b509453 0x12141e385a31189 0x2f7624985e9090e)) (q (w 0x2a466698a9115cd 0x24ca339c6730df1 0xd4a5f5ccd312d2 0x1b12623c73d02fe) (w 0x13aa629c4cb098e 0x33dc6274c678986 0x1a240c14c71835a 0x1a260df873a8307))))) (q (q (q (q (w 0x13f627e84f90bd1 0x34ea67bc5330bfd 0x16bc0bf4d098ae2 0xa0c50945af8696) (w 0x162a698c56903ea 0x122c27085ff0a42 0x185c30789809a6b 0x35e60ff834e9abb)) (q (w 0x373e5d082010aad 0x38c60068d3f18d9 0x38ce09381250fdd 0x24f26bcc3751af1) (w 0x4271ac34d1412 0x311a008c009001e 0x1ed2623c37306ee 0xd541174e378c06))) (q (q (w 0x233c30288529c73 0x38f6303888c9c77 0x13761c384dd0af5 0x17fc4db81e70e75) (w 0x2e6639e8b988af7 0x2db2591c18d1645 0x23fc4444e3f8986 0x16645d08d3e9c83)) (q (w 0x331666283949c87 0x14626bac4f31ae9 0x2cda722c1ed03c6 0x264c0634b378ad6) (w 0x183c2f640c793aa 0x330e0d68cc29c8f 0x392618584930bdd 0x334a35dc6bb17cd)))) (q (q (q (w 0x19e2725c39712d2 0xc2c4474e4d86e2 0x13420e4e4f905e 0x1362cc80bb0172) (w 0x39461c383851839 0x1bda67eca0319f9 0x394e0068009001e 0x25ea72ac1710f4d)) (q (w 0x25ee3fe88b310f2 0x264c06384670905 0x148c023858b0e32 0x11e1e38493086e) (w 0x395e2ab821f1a15 0x16cc2da80df129d 0x396e11585569cb3 0x14cc2b48ba912a5))) (q (q (w 0x1664141875c9cbb 0xbb272fc42f0872 0x17342fd4e61852e 0x3986730834a9cc7) (w 0x395c732c4af0c59 0x12f41a94e678aaa 0x39ae0ac87a29cd3 0x10dc43485771cbd)) (q (w 0x39b630388429cbf 0x5fa737c6051085 0x313c3e94e71843a 0xe046994e738f92) (w 0x39de089814a9ceb 0x39e61c0837d1a75 0x78428c4e7b850e 0x1d3a73fc1eb1cfb)))))) (q (q (q (q (q (w 0x347a740c15902c6 0x2552741c38106fa 0x1f2a2d7c9b30b5e 0x249c4ea814b1ce6) (w 0x1f52742c6f90dda 0xb6c2da4d6d9ada 0x181446a4e8785a2 0x3c5cc4e8990ae)) (q (w 0x17446c6862a9733 0x3a2e1fb84c09b1b 0x3a360cd819f051d 0x1d42633cc670c59) (w 0x1f0a60cce811832 0x2af2740c8470106 0x192c01c4e8f82b2 0x1814405403998a6))) (q (q (w 0x18144694e91983a 0x180c42a4e938c0e 0x60a74ace9310b2 0x30e02580c301fa) (w 0x399a07ec4cd19a5 0x2e620c1c5691cf2 0xdf473c8e670a06 0x37d44244e678702)) (q (w 0x27bc6e186ac9beb 0x270c07681a71c66 0xbec17c8afd069a 0x3a5e6e2884a9cf3) (w 0x1f621fec3fd0325 0x1f543e587d3008e 0x11e3e487bb0f8e 0x3a661c0837d1731)))) (q (q (q (w 0x18aa74dc281073d 0x3a7e2eb8e9d88f6 0x3a860b2815f0f05 0x347a672c16519c9) (w 0xe8413f8285063e 0x1e32751c1790746 0x58c0af874d04fe 0x14ec6c5873a9d4b)) (q (w 0x3a7c5cc4ea7837e 0xe840bd828504fe 0x8cc2c34ea996ea 0x57c0ac87748467) (w 0xa2c0bd481b9036 0x2e62755c3a1073e 0x22d47294ead9366 0x347c2b4871e9ca7))) (q (q (w 0xc6421b890e8e3f 0x14842918e409d5f 0x223454a84c70956 0x181c1e088f50dda) (w 0x19b43348441087a 0x2f047478ae50e2e 0x221443887a7111e 0x12ae07a8eaf108e)) (q (w 0x232c49c8c8d1185 0x1c5c30383c1078e 0x12ac4458853189a 0x10dc0898ab89273) (w 0x1e443c387810106 0xb8449c4e418eea 0x2d2a49cc48f1c82 0x24e4440889b1bea))))) (q (q (q (q (w 0xa1c0fa4939891e 0x13d42e78a429697 0x15a472b89a9077e 0x37aa758c19d1c1a) (w 0x11247584deb9bea 0xe940bd89e51696 0x182c49c82871697 0xdbc733836f0462)) (q (w 0x181c46549398462 0x12ac758c8531ccf 0x34a473c4eb39c82 0xe7c1288d4f05f6) (w 0x3ad670388489cf3 0x68c6c68e791d66 0x5ec13f82851d5a 0x24e475583a1073e))) (q (q (w 0x24e63058231091e 0x484286855f0465 0x130c29084ef0682 0x362c2e485b3052e) (w 0x1bb4446895b09d2 0x114c3558705140e 0x19b433786690c0e 0x222455e8abf0cd6)) (q (w 0x211c44587a71782 0x230a119ce4101ea 0x3abc4f686ab878e 0x8ce72082330106) (w 0x20c21b8e8509d9 0x8cc440889b1bea 0x3a642bd8ea70916 0x2c341aa836f06fa)))) (q (q (q (w 0x2974754893914ba 0x60c72942339272 0x2f446c0878d1d5e 0x8c4247836f0702) (w 0x12ae255888a8307 0x232c46185bd1545 0x181c22983c714da 0x19b455f871711ea)) (q (w 0xc644668853189a 0x182c72084ab1d5e 0x24e62bb8cc08957 0x12ac38f81a10502) (w 0x12c45be8d3e8957 0x12ac4d98a290b5e 0xc8c0c1848f0602 0x12ae119831f064a))) (q (q (w 0x226a38fcd590cf1 0x130c21b862d0aee 0x19a437684e909da 0x20c38f8df50296) (w 0x60c25588810cf2 0xc7c1928323091e 0x129444741838466 0x241453642338f0e)) (q (w 0x18a426185bd09d2 0xc043e585710c5a 0xc8c18f8c810702 0x1ddc19287d9094a) (w 0x1c7e55387c28957 0x157c31485df0ba2 0x13b43798a070b12 0x1f62482c777094a))))))))) (q (q (q (q (q (q (q (q (w 0xa1464089051d3e 0x5ec1288d0504fe 0x3aac1d0839f0faa 0x148c11a850e920b) (w 0x1f4c7398047078e 0x275447187d7004a 0x10dc27686ed0c0e 0x1f643e187c90faa)) (q (w 0x24845a540258f96 0x3a641be8347004a 0x1f4425587c9120a 0x60c3bb87d9094a) (w 0x157c59a40258462 0x362c290854315ce 0x1bcc3038a070fae 0x1f54245843709da))) (q (q (w 0x1f0c0128b0d0af6 0x24141a3837d1d32 0x60c3e887c90956 0x299c6c040259036) (w 0x60e2ee8908808f 0x1e5444f8eaf1199 0x3abc7294905891e 0x5e438e8a670f1a)) (q (w 0x11c24789050306 0x15a41c1862b0b7a 0xe0c26c81a50c5a 0x60e0bc8dcc808f) (w 0x60c2bb82811465 0x11a26ec38309ba 0xc0418f83250646 0x4d43164047804a)))) (q (q (q (w 0x249c2d0823a8e3b 0x177463345a18c92 0x13761c184dd0452 0x1d32482c3831d59) (w 0x8cc21c8771094a 0x38fc519c4e909d6 0x8c41478d0f120a 0xe840bc86f909ba)) (q (w 0x23b2482c383073e 0x130c2ff862d1606 0x177427684eb0916 0x1c8c482828703d6) (w 0x94462585a10df2 0x11c1d0839f02f2 0x3a92023c0250706 0xe841d1831f0646))) (q (q (w 0x941c1804702a2 0x247a255c4ab008f 0x1be4376864913aa 0x1f445cc822909ba) (w 0xe7c12883a102f2 0x148c5bc44dd8706 0x29465288756920b 0x13740f58a0d09b2)) (q (w 0xe7c12889210faa 0xe0c1d081790ea2 0x18c326819089bb 0x12c10981d7080a) (w 0x8e404e809b0852 0x192432889d50476 0x129427686f90dda 0xaec7468d0f0fb2))))) (q (q (q (q (w 0x312c3a8843909ba 0xe841cf817904a2 0x941c1812b0956 0x1f3c3dd82310eee) (w 0x3202031c0470f92 0x1d4418f832304fe 0x5440b983a10746 0xe0c023877700c6)) (q (w 0xc6442f4025804a 0x1be4031c927008f 0x13ac2618a66813b 0x32140c8ce5f013a) (w 0x297a0ebcea10f06 0x13b2109c42f086e 0x21b42528213013a 0x1e0c19381e903da))) (q (q (w 0xb646dd44059d42 0x217420281d705ae 0x21720ebc0250f8a 0x1f1475087830322) (w 0x2db44344191804a 0x13b427484370986 0x12945cf886c880b 0x19a437684050916)) (q (w 0x3a843c1885d008e 0x75e0eb80250f8a 0x15041df8463099d 0x1d74144821313ca) (w 0x10dc21c843510d2 0x182c27684e90862 0x218c42d886510ba 0x217a231c7c51d42)))) (q (q (q (w 0x1be423184ab892a 0x6440eb8c8500c6 0x3a843c1885d0256 0x13b2031c0250f8a) (w 0x397c04e81918956 0x101204ecea10f06 0x3a8402386690dda 0x943e2885d0f06)) (q (w 0x10161908b9e83af 0x75c24584a510da 0x1320ebc0250f06 0x1d74144821303de) (w 0x10bc21b843910d2 0x1bb40eb8c850322 0x5f404e80470cd2 0x21743c18ea100c6))) (q (q (w 0x1ffa012c0250f8a 0x1da4008404782fe 0x2f841118b948023 0x32040c18750809b) (w 0x1e340c1874c80c7 0x19e40c18762813b 0x1e5c18c87da8323 0x1f9442280ca83af)) (q (w 0x75c30287c30f02 0x532065c6f9124e 0x360407a81831896 0x249c06587c90f0e) (w 0x1dc2065c12b0df2 0x391c63f42139d46 0x19b474888f50306 0x18c109809d0632)))))) (q (q (q (q (q (w 0x13a427683010872 0xc7c1928daf0196 0x84e30288468197 0x32e06584639122) (w 0x12ae4408deb0f95 0x12aa26ec9fb1141 0x137427486f9124e 0x1f0c18c87808c9b)) (q (w 0x1be449381d70c0a 0x1e1c5e08a9c8ca3 0x1944490c7c90f9f 0x123c32686f9124e) (w 0x35bc18c877493cb 0x1eda4fdc1d7099a 0x1c0c4674a5f899a 0x133430287a0954f))) (q (q (w 0x10bc21b8e91154e 0x1e9c2668890954f 0x2cc4553caa7157f 0x19344f284ed09d2) (w 0xc7c24780cb1607 0x18c3cc40cb864a 0x3a943bb816b02e6 0xc7c06581510746)) (q (w 0x2c36039814c8197 0xa043ee82d51731 0x1f7658583ff1406 0x1e1a5a5c5a10f95) (w 0x2d2c32887c91726 0x94437c89271896 0x220421c87628ca3 0x2f46302875a9727)))) (q (q (q (w 0x5e41098d058872 0x123c2768c7f0742 0x84e1d0817902a2 0x34d424587dd1135) (w 0x2e4c39184ed09d6 0x2d2e62582511696 0x27f444681a71a2d 0x1e1c42380f50c0e)) (q (w 0x31fc1408b991a0a 0x94450184ed0bba 0x14842ee89ce9a0b 0x122c24a8a0d0fba) (w 0x9442d087231a0a 0x341624a8caa939f 0x273c3bb87510f92 0x194462582131696))) (q (q (w 0xe7c1d0815102f2 0x13343d942138196 0x2afc7578651919e 0x1e4a4e7c4e91c82) (w 0x1d045a5c7810c0e 0x345e4e7848b092a 0x1f243ea8d6f19a5 0x345c3c64d358fb6)) (q (w 0x345e4e7848f092a 0x13744408cd31c75 0x1f3a68bcd351a2e 0xc449385a10106) (w 0x1be449384ab04a2 0x3aac0bd827f1a2e 0xe841cf81510426 0xffc24740cb8196))))) (q (q (q (q (w 0x177427642138916 0x247c2af87569a2f 0x312c2d087510faa 0x27543abc6490462) (w 0x84c68b86f90dda 0x944142828703d6 0xc8c1d0839f02a2 0x10e43b440cb8196)) (q (w 0x48c3a28b991b02 0x122c3ee848e8427 0x84e140821309da 0x84c14781231c05) (w 0x22d2109c23102f6 0x13a455f8e79086e 0xa2c1d0817909da 0x36f473c47dd873e))) (q (q (w 0x84c3ee848b091e 0xe7c1d080cb0462 0x1e5c24a88a08427 0x247e6718e428fbb) (w 0xa045958769147d 0x48c1a682f1123e 0xc7c68b8b931662 0x1da6276842f064a)) (q (w 0x3abc48fc28b1ca5 0x18c0c883a31b02 0x2440bc8183013a 0x27613f891e80c7) (w 0x233a0c1ca5f11a9 0x17b4290860f171e 0x19b447a81830bde 0x137455f843713f6)))) (q (q (q (w 0x13a4217876900c6 0xc04065848f09da 0x18e1098325063e 0x48c70187451731) (w 0x312c0bd85a10fa2 0x221c04185a08323 0x9441188e790fa2 0x9441d08191073e)) (q (w 0x3d45864191873e 0x1d8c6e887ca8427 0x360418c86788b43 0x22023b4cc810f1a) (w 0x524041878701ea 0x331c6a8491f8296 0x247c3ed86030fae 0x249c3b48b3d021a))) (q (q (w 0x18c37c8191063e 0x48c49540638196 0x13b437c86490472 0x2b2c62585dd091e) (w 0x7840f5817b167e 0xe7c1288285050e 0x18c0cd83230742 0x9fc3a840638196)) (q (w 0x3a943bb8c8102e6 0xe841d1831f0646 0x342a031c06302a2 0x14e425383b90afa) (w 0x2c2c2fd85131be2 0xb4416d805d162e 0x2afc27440cb833e 0x2ee44e741738ac6))))))) (q (q (q (q (q (q (w 0x1e420c8c64d09da 0x334a07ec77501fa 0x3f424a889b09ba 0x172c71b40fd8fba) (w 0x111c27583bf099a 0x3f42cc8b8d085e 0x122c58581730fba 0xe940bd8a030322)) (q (w 0x34d46b78ad88323 0x1e020c8c1910fb6 0x1f3c18c87750226 0x249c2558031123e) (w 0x8941bf81910df2 0x32c5cc80630456 0x32e03182311406 0x3a4c42c84cd0f41))) (q (q (w 0x13a408180d90b6e 0xbec57e89e5091e 0x18c1bd82d105b6 0x34ec2818e568323) (w 0x13a21dcc2311732 0x279424784ed154e 0xdfc11283a502f6 0x18c06581910772)) (q (w 0x2b0c30188b88197 0x2e644058d3b0a0a 0x18c065836906d6 0x6461bf8e908197) (w 0x6460c8848f1605 0x34bc1dcc60313f1 0x6441b5880b1a76 0x18c065831f064a)))) (q (q (q (w 0xdfc0af878c8197 0x32c40d837b0eaa 0xa1c60440cb80c6 0xa140bc8cba8323) (w 0x345c2178190888f 0xff426044ab89da 0x32ec27382b1027a 0x6f40f085fb1596)) (q (w 0x3b417e82fb03ce 0x66c48f814d021a 0x111c625836d0646 0x33246b687568afb) (w 0x1bb449389d50afa 0xc8c0ce84ab0df2 0x12ae065844700c6 0x25b426080610ac5))) (q (q (w 0x534666457d8bba 0x3b4273857d0cde 0xbf417c813d0266 0x7ac0f3853f1976) (w 0x12ac2458b0b07fe 0x312c031836d0646 0x215a09ec0cb088e 0x16cc2de85e90c0a)) (q (w 0x121422984c10a9a 0x53433688f5131a 0x312c5c98c7f01da 0x4cc0bc82fd0e76) (w 0x166c1d2852103ce 0xc8c0cd82870b32 0x10bc031836d0196 0x123c27484c309da))))) (q (q (q (q (w 0x5e41d24133827a 0x4cc68b43ff850a 0x123c065832307fe 0xcfc11e4133827a) (w 0x3b46cd82fd034e 0x1924493814d0296 0x18c1b681330df2 0x32c19183ff1896)) (q (w 0x4ce031836d0062 0x10dc21781910ca1 0x4f60b984e909da 0x64626e89fb157d) (w 0x75e45081d71121 0x187411b85810a19 0x22242de81f309de 0x6fc5a483530b76))) (q (q (w 0x2cfc1578453034e 0x222c44680f5090a 0xbf2255c7871102 0xabc07685c315ba) (w 0x12ac0418b51029a 0x33240c881d70c06 0x238c3a3891f021a 0x1bbc32489271326)) (q (w 0xd5409e86f90dda 0xe2c1a38323033a 0x32c0cc819b0266 0x19cc17e413d80c6) (w 0x79c29f80fd0106 0xc8c09e8a0d0ac6 0x66c099838b068e 0x3f603180cb0332)))) (q (q (q (w 0xbf459f80ed17b9 0x2e3c29081e70a6e 0x23d44c686510646 0x6442178b310cda) (w 0x13b421b84dd0306 0x4cc1c5817309d2 0x18c06581990336 0x2aba09ec0fd091e)) (q (w 0x79c1a98c250a9e 0x66c4468b3f055e 0xc643c941738646 0x5cc5a882af113a) (w 0x75c07e83230c06 0x1be4493891f021a 0x4cc1c58347027a 0x18c06581990336))) (q (q (w 0x2224277891682e7 0xabc0d381bf184a 0x223c445888d167e 0x3abc3c941918336) (w 0x2d4415788cb113a 0x4340b986030322 0x249c471891f03ae 0x123c09e86f90dda)) (q (w 0x4cc1c583470646 0x18c06581990336 0x58c689406381fa 0x1d440af874c81fb) (w 0x206c1ff80fd81fa 0x18e065832300c6 0x1e3a065c32312dd 0x328c4444133892a)))))) (q (q (q (q (q (w 0x1e1c44787611116 0x18c737886e827b 0x48c3a24173804a 0xc620c8c4cd0f46) (w 0x217c42e84951536 0x75e3e28ea10f06 0x94031886f0322 0x4c11081408323)) (q (w 0x48c42f834d069e 0x130c26687a306ea 0x64464281d710de 0x4e0b9802500c6) (w 0x323c435853711fd 0x27b430188690782 0x125442e8c6b1d5e 0x4c3c1886f0f8a))) (q (q (w 0x9403187c51d42 0x4e012806310be 0x2e1a012cc330e79 0xe0c40e406382f2) (w 0x5ce39e89cc8283 0x26dc5fa8543094d 0xe3c00941919b16 0x8860cf8e7483af)) (q (w 0x31521c5c5691a15 0x1a2427a44ab8106 0x20c5e044e78336 0x201a2bec14d0292) (w 0xee4405458182f2 0x223421c876e8bd3 0x19462f988a08c9b 0x19ce46786031195)))) (q (q (q (w 0x2342344c19b0d11 0x255a3aac8d50c06 0x22823abc083086e 0x10e465247698c06) (w 0x82c2ae47cf8dda 0x20761c08e9a900f 0x245e00680091a81 0x2d222b0c3810ac1)) (q (w 0x36244fc491f8b92 0x255e30388d09257 0xbec17e81e11a7d 0x25be1b789b319b2) (w 0x27363c086050f2d 0x1cea147c229051d 0x299a15ccb170572 0x7ac28c49cf89b2))) (q (q (w 0x252e4a5823893cb 0x320a4fdc0830f0d 0x226a52fcc7f099a 0x2122553c791092a) (w 0x1ea2565c781092a 0xfa56cc775092a 0xfe05880b707da 0x2c63b88077111d)) (q (w 0x236a05bc22d0839 0xb84035422d8462 0xfb608f8d7880d7 0x394204ec2850139) (w 0x343c110441d86f2 0x35e06b8d288443 0x27fa2e1c19b0b85 0xedc22c48db99c6))))) (q (q (q (q (w 0x7de27c81f688b3 0x35fa27cc19f1a65 0x13ec2b349ff843e 0x159e0d08a3689f7) (w 0x321a2bdc3270af5 0x5846d84a3782c2 0x2c2e1938ea69607 0x17c219dc1a10675)) (q (w 0x12dc1a745f18342 0x2b765018adc961b 0x1162236cce308d9 0x66c2bd445987d2) (w 0x2c2e0cd8b0a8af7 0x2c022f8c2830be1 0x6746644b0182e2 0x2cae21c8428962f))) (q (q (w 0xd4a5a8c3b5199d 0x88c0bf4b8f831a 0x11e39e80468447 0x367a24fc285093d) (w 0x18144254b93863e 0x2f76303884a9773 0x1b925fac1d71b8d 0x35f43e94c878246)) (q (w 0x21441e388469947 0x332630387c2994b 0x1dbc666c6070eb5 0x342e3038780999f) (w 0x313a689c0f51579 0x54c3d94d1792da 0xda468f4d298faa 0xda44fc4d2f86d6)))) (q (q (q (w 0x2f744544d3386d6 0x35065de88729a6b 0x3400781891915 0x6dc4e34d598012) (w 0x35b6156818c938f 0x21226b7c1c51a05 0x344c3d943f387e6 0xa6bcc7910faa)) (q (w 0xc8c2f44d7d91fa 0x59e60c81669aff 0xc13d8a791b0d 0x344c3e940cb8196) (w 0x2264428878f0f62 0x226c6bc88529b0f 0x22b424988a09af3 0x26861bf89a09b3f))) (q (q (w 0x249c4b3814d19e5 0x1e4239ac7370e6a 0x180c4674cf39a52 0x36c60a987aa9a53) (w 0x36ee46182610ed5 0x3736444843b0ed5 0x92a6e8c37f1b31 0x66c2954deb83fa)) (q (w 0xdfc136839e8a57 0x1a2619186889beb 0x38de3c981530f69 0x14aa5f7c31f17dd) (w 0x38f44234e3f8646 0x347c2498d989c7b 0x181c4284e418cf2 0x391e30388529c87)))))))) (q (q (q (q (q (q (q (w 0x2344728c60710ad 0x124c70383f29cbf 0x31e2703cd351cbe 0xfcc42b4e738646) (w 0x39d60b18a8e87e7 0x2bee08180d515f5 0x39e617c823f0695 0x39e2742c1f902fd)) (q (w 0x2146ef4e799a7e 0x3a4e0c58d189bbf 0x1dea47bc31d11ed 0x1f1274cc7eb063a) (w 0x5f274dcea119ca 0x19605c80b500ca 0x3a8e42181750f01 0x266615789991501))) (q (q (w 0x2716308860f1389 0x2a061a783771c61 0x2a0654081ff1c61 0x289a317c55f0c5d) (w 0xd4c1a681f306aa 0xd34156818a9c63 0x1a2c1cb4ea5869e 0x3a9e09286f68d17)) (q (w 0x181c4354ea9824e 0x39ae73587c49d57 0xd4a563c209158d 0x211a756c207055a) (w 0x5943cc4eaf8c0e 0x3a92735ce6b02e2 0x13643db4eb386f2 0x3ae60428bfc9d6f)))) (q (q (q (w 0x2e3e7568207171d 0xe2c51d821f09f1 0x3aee5fe876e9d5b 0x9dc75ec1b7048d) (w 0x4162b681049d7f 0x384a5eccbd91d49 0xb546024e138c4a 0x3a96647885c980b)) (q (w 0x3b0667886051949 0x3b0e43784cd0f45 0x3b1606d80dd0b75 0x2192763c475077d) (w 0xbda764c7d102ca 0x23dc3bb42f785ae 0x7a47424ecb8faa 0x50a742c24d049e))) (q (q (w 0x150c58841438246 0x140428185949d9b 0x24cc12f897c9d9f 0x1806180860092fb) (w 0x378a768c251048d 0x378e175806b80d6 0x5fa749c1951d25 0x15041a68c6d06ee)) (q (w 0xedc4a98ead1476 0x3a4e0c78e929da7 0x37e276ac22700dd 0xc443c84df9940e) (w 0x1e040b487a09daf 0x3b6e027882a9db3 0x1f3276ec60510dd 0x3f607e878b1b3a))))) (q (q (q (q (w 0x220c42e81770ec1 0x3b7e1bd863282ef 0x1e5a770c15f0f21 0x3b963ed8ee382be) (w 0x306a773c0751299 0x3cc4734ee98622 0x1f3c2754eeb9b72 0x32023e7c43900ee)) (q (w 0x166c2cc853f0ada 0x10e44b989189ddb 0x3bc653c8d989ddf 0x2c42779cedf1b31) (w 0x3cc6d44ef58a7e 0x29c465d4ef782be 0x55c3e64a718656 0x39ae73588610f56))) (q (q (w 0x36de4308db70f99 0x26240a44ef99d36 0x95e13e82569df7 0x1f5277ec5691719) (w 0xca77fc7c9086e 0x2c6455e4f01834e 0x298407e4b1986b6 0x38643de4a6182a2)) (q (w 0x3c0e37c86ed0f7b 0xe6272ace5510b9 0x6b43ac4f058076 0x7e439e4f078ed6) (w 0x3c261a7834d0552 0x30725fcc1c717f1 0x212a60ec2830512 0x27844a64ea39d46)))) (q (q (q (w 0x382e0dd8e0a9e17 0x24f408d818b0695 0x5d45d88ade9e1b 0x2174445882f0f0e) (w 0x47c7864bb19106 0xfb61f6800c823f 0x31ea786c0f305a5 0x3c3e1ca825106aa)) (q (w 0x104620d84111391 0x246253fc30b14fd 0x57c3c04f1182c2 0x1ca661a87289e27) (w 0x30d612f8e810471 0x1aca4c4c98905a5 0x148c53f4f158cb2 0x3cc4c44f178d66))) (q (q (w 0x3c3e78783989e33 0x220a72ace551105 0x15a466d413d827a 0xaa4139873c9e37) (w 0x26cc10387ff18f6 0x7a420147ff86de 0x5ce69d81729e3b 0x354278fc53f0b29)) (q (w 0x36d202ccbc700b2 0xe0c2724f2191ca 0x296652c888e89cb 0x94403881a70491) (w 0x1a9c1cc814d05d6 0xbea124c6b9124e 0x3c8e51f8d3f1926 0x3c8c0db8c9505f9)))))) (q (q (q (q (q (w 0x634013824e9e47 0x358a792c2ad05ea 0x3a140014d63804e 0x3ca612580029e4f) (w 0x1f02795c2511b85 0x120a035cb2d00d6 0xa94012472b8e56 0x3cb604189ec804b)) (q (w 0x1f224c7c98f0911 0x3cbe440882f18c2 0x22643e98c611071 0x3cce01481d09e63) (w 0x30361238c0d0495 0x1f2c4188da51131 0x374e6e987629b4b 0x1e4a79ac0750299))) (q (q (w 0x69c4fe415b82b6 0x1d4135895e9e6f 0x127425186c49e73 0x3cee16c832c8d8b) (w 0x35f24b4c96909d9 0x36d41ca830104a2 0x10cc1fc4d7d872e 0x41e4842b085a)) (q (w 0x18e4366867f036a 0x25b411c82110c82 0x19bc0ea82c30d1e 0xc646e1895f13ee) (w 0x6d612f808301ea 0x249c17e80ed1e69 0x31443498723034e 0x23940a542398106)))) (q (q (q (w 0x1e4a219c3950587 0x27846314641894a 0x1b2e36583988d27 0x14aa366c1231a95) (w 0xa640a6472383d2 0x40a472c0730533 0x28726a5c0050016 0x422238c471017e)) (q (w 0x1b7a50ec9331e2a 0x8a45584f158baa 0x15b466e4f3d8da2 0x42405f81489e7f) (w 0x170c46240bf81de 0x3d060af87928b87 0x34027a1c30b1079 0x81c5264d018016))) (q (q (w 0x3d160388003149b 0x29b24b4c43712d1 0x19a447a86af1482 0x2d6a520c31d0cda) (w 0x19b433488f50d5e 0x3d1e21b888c96b7 0x10f458e4f4989da 0x14a44e2846f0596)) (q (w 0x17bc2f684ed09d2 0x1acc35b88f512ce 0x97c18e8933143a 0x14a62ec86268597) (w 0x18ba2ecc43713b1 0x281c1cb8ac506aa 0x13b437c86f30d72 0xa7a317c43704be))))) (q (q (q (q (w 0x1fca2e3c5c70d36 0x365441e46098c12 0x271607987928d37 0xbf24ecc6311139) (w 0x81c0db82f91e4a 0x1bb41eb8a94943b 0x3d41e186690d5e 0x20c3c98e9b0632)) (q (w 0x22dc41181d70026 0x22a43eb880110f6 0xf1c4f588c487af 0x264c0a6848700e2) (w 0x2c7637c86ed124e 0x1b344658277138d 0x316c27687b5086e 0x1e4c31880f5163a))) (q (q (w 0x1f5c10388a91172 0x182c74a888d113a 0x132c26386c28d9b 0x3d458e83c3152a) (w 0x1f5c3da87930c62 0x22dc5f9867b113a 0xccc36688d310f6 0x12c450d467b840e)) (q (w 0x19ea58ecb7d0d9b 0x22343eb88a91e82 0x1ed45c1886a8cf7 0x2e0e0a8815902ca) (w 0x365671f8c7713f1 0x175c5a388fd1a35 0x18ac465855f05b2 0xe143188b6d0c5a)))) (q (q (q (w 0x29040a64b479152 0x1c43c988d101ea 0x6dc295824d064e 0x36544358b4713f2) (w 0x227444684d914ce 0x3a543eb88a91706 0x1c42194b478cf6 0x6dc295824d0602)) (q (w 0x18ac2618bb28867 0xb6416b879311a2 0x1c5c3c9452b8642 0x14ac47e88c5078e) (w 0x21ac4f9843313f2 0x2e0c44e888d1b2a 0x1ed40898e951152 0x19ec3eb8855168e))) (q (q (w 0x155c0e284f48867 0x10cc0fe8571048e 0x3992219c67b1d2a 0x14ae2b88335044a) (w 0x44c58d86fd18dd 0x94426184d90f6a 0x242c73a8c6e968f 0x10dc2c4872112ce)) (q (w 0x2db452488cb0abe 0x14ac4fc8631168e 0x22a421982510e46 0x3a54446889d0fae) (w 0x2182219c67b10aa 0x70c389467b9c22 0x1c8e2298dc88e43 0x2d1e15680d506a5))))))) (q (q (q (q (q (w 0xbea5c1c0f50f05 0x40a68dc2ad168e 0x1c541274d959ac6 0x81417a8d3f048e) (w 0x249649284288e2b 0x1c8a71fc9ab090d 0xc9c17d47238b7a 0x39d600988609ccb)) (q (w 0x30ee2ab856d1875 0x2c9208fc11f1c69 0xfac2534b258392 0x14fc2cb81e90bfe) (w 0x136e22484da9c6b 0x3c9e03880831e4d 0xf041e3851d1149 0x14fc62f859a9e97))) (q (q (w 0xa740898c3098bf 0x3d3616b862a9863 0x17f27a7c5d70bfa 0x1f627a8c5d71792) (w 0x2edc33c4f538b22 0x246154f558042 0x2eee5dd8c2b801a 0x300e1388c2d1805)) (q (w 0x30b62fe82d702fd 0x30b27abc3090f21 0x324c5b34c2d952e 0x14be29784f49eb3) (w 0x3b6a7adc3ef0bf5 0x57418c4edb8076 0x267e752899e9ebb 0x379a7afc10d0ff5)))) (q (q (q (w 0x259c6334de78ad2 0x205450886b718cf 0x1d84441817704e2 0x17c46f48cdd085e) (w 0x21746c085771e7a 0x1b7c2eb8af91e2a 0x1eaa36fccf70602 0x2846430884b0e7e)) (q (w 0x24ee60c893b10c1 0x189e2fc8bb50c4d 0x10146c08577110e 0x9c463e4bb59dea) (w 0x211c1008a3a9833 0x172427a888d0c0e 0x3bd42028d81176a 0x3bd64438de6976b))) (q (q (w 0x319a5dac6df1769 0x8dc345869106aa 0x5dc10388151b06 0x10bc1ab88471106) (w 0x3bf4621860704a2 0x3bd444681f3076a 0x21744438c451476 0x172431341778ad2)) (q (w 0x221c2b4817709ea 0x156a0bbc6df176a 0x15c44a88a550966 0x311419081ed1b02) (w 0x26dc4ef85c90b66 0xa5c1aa89548967 0x1a8435782e70726 0x97c11b868d1202))))) (q (w 0x7cc10388151b06 0x155c4178607108e 0x2c442ff888d0602 0x222c42e8d810a86) (w 0x221c383841502ee 0x223430388471582 0x6278966 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,810742502202146832),(9,100611824025647),(16,12886425686),(18,73449032767664997121982584),(24,16912957470),(28,17678366104435189346673272208154565777410110947572537050144782),(29,136351656190009),(31,53198934889708114599313542),(35,76472970675220451356410024),(38,133606166577325),(39,136352327213111),(44,1094478076094898315),(45,15167873163),(46,103916131229862),(48,1504313881341321230),(49,1085473625686122641),(50,62871226962398280093360264),(53,1490967),(54,4807475826508591366795195292188810),(64,12483739734),(69,11678122127),(70,1491095),(74,869297544769175725),(78,869293696008462448),(79,132506319282349),(84,16912375832),(85,66498631687124958158471313),(88,1116971880478531599),(91,130302598029450),(95,708186330525489717430808944659),(97,12462851243135096229352136712359469079),(99,68623707732133345900019043124610875426),(101,8892199938872944361518),(105,1135006073687965811),(107,103366643605651),(113,136125575894832257351907518491613175422997),(120,1012654900665982928595003260938),(124,122406174417886809864421391),(126,1179681),(130,1117025214175502509),(131,8929066404873044705419),(135,123615100178952994481725446),(143,1094478076094685318),(144,1139547611231781084),(148,851278746333962378),(153,1035883995898519639),(157,1000285777286411091199117246489),(158,9150666050924008030264),(160,1139516820946133137),(161,8117414171977022865548),(163,2089306092920087586909012038434833),(167,950361788171845811),(173,1089933784201289745),(179,10470162465),(182,11806208973588706598929),(183,1139543208688459806),(185,76473745663674068514472104),(187,9335174030109896605774),(191,1026919682631098536),(192,10847144907794660253702),(193,9298275991627162722397),(194,282270278373146871828672757766),(195,23757471843),(196,91819019944070),(197,94018043199622),(198,98416089710726),(199,124804368777350),(200,9335174031210079256745),(201,92918531571846),(202,95117554827398),(203,1139514622124294240),(210,139104865443997),(216,1139516820946329776),(217,12027736546106405347334),(218,1260130955539798662951000489987805245998358553),(229,106115557138462),(230,1035927981531660455),(231,1035923583082487942),(232,1035927981128999046),(235,106115153797167),(236,7302553858654636807934968194465862),(237,14905428604010761609222),(239,931039717331005828323848421448),(250,139104395854000),(251,297137347494716228791800496162),(253,4929100957977402469016370397888576),(262,1139544311891157173),(265,86441406047601588206510097),(268,500916249596007452038377671161135122415682),(272,1139543762806513837),(273,1067478468093370536),(278,1080969473349263407),(281,136345952133198),(284,250478230436384089981877696714356117725201),(290,8892357563211104788625),(292,8782716688776668839248514517295126),(299,1085494517279613073),(301,105565330784313),(306,1139543210836074669),(308,842269899086766219),(327,8855504605810728960144),(328,1080969475564880016),(329,136903694680169),(332,14508844018487257410486286),(333,47282154364943),(335,11289920815357093109778),(341,9187347846252058771629),(346,837769598330101906),(347,1089971177462849682),(348,599232499111769452597506064552),(353,1445673074652561422),(356,95663283232783),(357,1349350272047792569611518550783156927389179926),(358,124523639335178673135697940),(361,10551893420373096783894),(379,6973693518111768363158),(386,133606166282374),(391,1121498024323154006),(395,12618099930801560543254),(396,86441406191725022686732313),(410,13557440685),(413,9187564032779745624237),(419,106115557187614),(427,1085492868750647441),(433,1089975025887764626),(435,702630267789516861),(453,9335137993064527020204),(456,1000285777286411089550051131417),(472,73450729886136926427553966),(476,1089970077414260861),(478,9335174029561080512725),(481,3579060206902842753046),(482,626472924366146514227314466984),(485,136345213673527),(486,12027736550504451858438),(490,1139544862318100653),(491,73146764378711105055940687),(492,7302553929377092452842147573727270),(495,1612380482799722566),(497,1121502422369714342),(498,9187528014429429596364),(499,1121530463943147701),(501,136903225057464),(502,8412557569709195894923),(505,136351924822074),(508,181424519471114),(510,111611772813446),(511,869295894494945425),(512,1085497268072161425),(513,76473745663680668939780273),(514,1139547609419407541),(518,8929066404872709161106),(520,121509793718447),(521,133606166601898),(522,1139547610761617589),(526,1139514620849135674),(529,1040455772226904199),(537,133053189316722),(547,1121502421430018193),(551,16107839632),(552,9298280542513306992820),(556,1135044011537080521),(557,1522279351851835410),(560,129755929600173),(561,16912957518),(566,1121528813937164464),(568,16617236399593237087901235419493253126),(571,991321),(572,133605831123122),(573,136905574031544),(583,2031705),(584,824254950418817166),(587,139104530301141),(591,869295344739156113),(592,133605830877331),(596,2031833),(597,255042247670909137507758366745),(601,9335174031210079518798),(615,307039356319737415769300418588),(617,1139547061072363632),(619,125359158263965),(621,76473745654671270527770769),(622,1134992874514653270),(626,1139516820342153361),(627,8929246551057766998185),(632,69823878667341090608521391),(634,16242229475),(635,136355885326525),(636,9335169527061702738093),(637,37480722217142522764345388),(638,206716307021912),(658,3579060207452397232153),(660,1139540462862508213),(661,16979992749),(662,13282160193960348811304),(663,9187568544626247278776),(664,56826413437437686706446470),(674,1117024664621465768),(675,1080992019110232232),(676,1117020816129196200),(677,1117024664621220008),(680,1067474072060125338),(688,139104597057709),(689,6510288974),(690,127008761258150),(691,1139543209426657434),(701,9335174016363987919017),(702,86445058993828788485480470),(704,106114483200145),(706,4464634531228745654297),(710,15906709713),(712,1139547611097038878),(720,10552186175790359248922),(723,93696068076206599713513494),(725,29319845686869884500394006),(727,9334899280843397021864),(736,13872496542212319518776),(737,76171514204247569401266278),(739,307044495029234019142147137554),(748,34155733468823776454246414),(749,9335169527061367193780),(750,131951059804241),(751,1139540460647669941),(752,1135043461982617780),(755,1020099166546597742856454406176),(756,1135040159085330600),(760,1121528812594897041),(761,16241369174),(762,1139544860908757149),(768,1121530462130217017),(772,307043587818360484003345612858),(774,309521583996816496009782427728),(780,139104395927753),(781,15369650290),(787,5132066195198546614104857968476238),(791,42041784819369028507202486142413168672),(792,133048558100567),(793,1121502422705283232),(794,4464580488031405129753),(795,163425615864559321056148537350),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(800,1089937637928345689),(801,3246987283428125360142),(802,34155991687204313848217632),(803,3514655),(804,3547439),(805,3350793),(806,1089950282312065105),(807,3481873),(808,16913416278),(810,3350805),(811,74054860457265503704383520),(812,3449113),(813,3514649),(814,3547417),(815,3186971),(816,14206428078128464511811598),(817,1139516821147566234),(818,34457485285851971472023562),(819,3416349),(820,3383583),(824,9187573042176412975271),(825,138554707411056),(826,76473745668180420343922876),(827,219910647988282),(828,98967590600790),(829,105559089668160),(830,29319661219450040407744537),(831,3186983),(832,1094504467326804141),(834,127008760971407),(835,3186987),(836,8929264569304701395113),(837,19647258394225192691089440),(839,3481903),(841,10588940058398791647246),(842,3186995),(844,1819518576525467666),(845,1089971173032452119),(846,224308694499386),(847,1589801458478759958),(848,3449143),(851,3547447),(852,3383611),(853,8855473044873370263623),(854,80273610948638),(860,3547457),(861,107295856132375647535620130),(862,34458075653734221088358466),(863,1139516820946280621),(864,3187015),(865,14942313105852063088706),(866,123314123386405014953541657),(867,3285347),(868,3187019),(869,5131915129334377353029298560565280),(870,139103053504685),(871,1035926881885814886),(872,1121528814205984976),(874,24181431311140196295327758),(875,3514703),(877,1067477921022230682),(880,10551929453568162258970),(882,869297544366366874),(884,16175087821),(885,1089951383434608754),(890,100949475365906288218857546),(891,1080944184179867760),(893,1116972981198831736),(894,3579064710499651502097),(895,1693489807454175288),(897,132505111208081),(898,3449191),(899,9335174027361922941128),(905,102816082608270),(906,564557181948514960797456326795),(907,3579060201952221806617),(909,36574175493949131160223792),(910,9335115454173991379099),(911,16241868830),(912,842273747377438855),(913,1094477526070108243),(914,1085466478122246230),(915,100617327452256),(916,50180385225457701733019337768825045026),(917,31435871780660690543067206),(919,299616552525258930575983132742),(920,8296213655892576140887563882962958),(921,1616858794464968760),(922,13909241392326823297038),(924,1085473625417687185),(925,8929061902373466046630),(926,1026919683100868776),(927,11806208973589243494429),(928,1121529912375042229),(929,34156139261156903793066016),(930,842273747780214938),(931,3416445),(932,2312358120432819174024336059219974),(933,1585381974309797920),(938,138555110080632),(939,279803768576604364068803043350),(948,16912375894),(957,80273610948632),(958,34156139337732942207516704),(966,98967590600728),(974,36574286124867380446691360),(990,1072180897788982561040507330582),(991,1040437629345456297),(999,29319845682389375690997777),(1006,138546787393625),(1007,36574286084320138514137113),(1009,73450582312183234219262006),(1011,837749804301860922),(1013,864771402066083904),(1015,80273610948686),(1017,14315123807345938333762),(1018,58337312380965099768905774),(1019,7822338331537795268742),(1021,23879015370781403396653070),(1023,9335146982121907019948),(1025,123617277192009961460531234),(1027,124258371461259),(1029,1135006073687965820),(1031,10551929453568162258958),(1036,134702322532448),(1037,10469777441),(1038,1139543209829400749),(1039,1121502422705299616),(1040,127006881923177),(1042,1139544311555645621),(1043,133603213631627),(1131,783705507583754289),(1132,6044886001461046055642087851098151),(1133,9150670557827942449320),(1134,12322934001327489499206),(1135,1080930438539124793),(1136,125359158403281),(1137,3383655),(1138,14508844018487257410486289),(1139,1445673074652561430),(1140,1117019159009239136),(1141,3088695),(1142,136355548889177),(1143,96718529974000387191210001),(1144,1292568830941724704),(1145,102816283074587),(1146,3449209),(1147,299615645461891771488432029721),(1148,1445722008624889912),(1149,36574286156377732283760672),(1150,1040432681274704047),(1151,133606233923782),(1152,3383599),(1153,29319845722928920706416662),(1154,299615645461932316529529192465),(1155,299615645461932312132019552281),(1156,36574286124865180886564896),(1157,12986944725439260139551),(1158,13872496542763753201752),(1159,1292586425275514912),(1160,1589788262728384526),(1161,851278747542053002),(1162,129754184671371),(1163,1026919682631073959),(1164,10551893412126692425745),(1165,3481959),(1166,100617260703894),(1167,76473745663680668939780263),(1168,10552375365460300513312),(1169,134706416558269),(1170,1661872248267030542),(1171,3547423),(1172,11142297321521979711530),(1173,1089973376486047912),(1174,1121502422503882782),(1175,15503081502),(1176,103366643761179),(1177,11806425149669892284448),(1178,51683312953622706023219214),(1179,11437499272096421175318),(1180,9335137994164172882093),(1181,105563586428961),(1182,1094477525801844870),(1183,11437526296992653131814),(1184,9298276039463032791218),(1185,1139544862049657005),(1186,1504311682318065678),(1187,128104850071694),(1188,132502896615563),(1189,14508844018487257410519054),(1190,10551974489564368805902),(1191,837771247731761298),(1192,139104596893867),(1193,139104396050640),(1194,1139540460714811570),(1195,136355683172411),(1196,9187564043226314105007),(1197,1139547611231568050),(1198,139104396001482),(1199,19647258394216945615552526),(1200,851266649557827642),(1201,1121530463808848073),(1202,80273610948694),(1203,3514721),(1204,11843318655411645177888),(1205,1445708812874547232),(1206,3481935),(1207,76471679376112044857458838),(1208,10551785325185745502233),(1209,1292586425543950368),(1210,29319845686888028321480733),(1211,1139547611231781042),(1212,80273610948704),(1213,594245071879327059109264850984),(1214,34154552733070276633559054),(1215,3383607),(1216,36574286084320138514333728),(1217,160950341060676716899353174038),(1218,19647073926779507122053142),(1219,2810167),(1220,195611453197918226425913270294),(1221,16980418780),(1222,3449175),(1223,1292580927314640918),(1224,1292581477405999126),(1225,3383639),(1226,596758433233301074223644999712),(1227,1292563883072307222),(1228,73450729886136376067539078),(1229,1292563332980850710),(1230,26599578134329822517215302),(1231,69520318573926233982287886),(1232,869290946961080477),(1233,1139516820342284448),(1234,1116998272918667321),(1235,1040432131183337622),(1236,139103523545288),(1237,2892119),(1238,1116998272918749241),(1239,7121294490094010843182),(1240,810743601982406702),(1241,16980418748),(1242,2941271),(1243,1139547611231617208),(1244,103366643761291),(1245,869297544769192109),(1246,133606032556210),(1247,16309330098),(1248,1139516821147631770),(1249,103366643826827),(1250,1089933785677684759),(1251,842273747444818089),(1252,129755929600175),(1253,1085473625686343855),(1254,16912957464),(1255,16979959965),(1256,133606502359210),(1257,19647258394225192422604814),(1258,3383631),(1259,34155733468823776722681870),(1260,16241279065),(1261,9298280537558256320614),(1262,279805884750272098667825020966),(1263,1139547611231748312),(1264,2744607),(1265,1121524407836917846),(1266,1040455770616176806),(1267,1139543209829310624),(1268,1044962120432017583),(1269,1040432130981970062),(1270,26599578080260235488075790),(1271,783706608773414958),(1272,138550747488286),(1273,8929061886975671803965),(1274,13208413754460270542886),(1275,19647110820264355939139598),(1276,1089970077414260850),(1277,25840603824143),(1278,14508844000472858901004302),(1279,68915745411550324989280394),(1280,1035930179346415643),(1281,16711983288),(1282,132505715417264),(1283,3481969),(1284,103366643654795),(1285,13557538989),(1286,15570763865),(1287,136351858475181),(1288,96721149956649937485103136),(1289,1062974868466008232),(1290,103366643761203),(1291,103366642786347),(1292,102816753819802),(1293,139100771688602),(1294,6899911046515867852938),(1295,2028404384168011861222355525255174),(1296,1896143544348737592),(1297,13872496542762679066649),(1298,47283362537527),(1299,19647258394225192691040270),(1300,626472620216036571570293244058),(1301,23878683284360327426474001),(1302,12618036865563303231567),(1303,8375664084311025746090),(1304,13872496542762075086873),(1305,12987624799770459734048),(1306,15167774859),(1307,2398346971400487747601),(1308,13872496541113814548536),(1309,139104396001450),(1310,1508768004556062768),(1311,68915671624575129729958038),(1312,710654055225011278907630157849),(1313,139104597450972),(1314,66526225309751),(1315,19647258430258388293386262),(1316,139104060407989),(1317,103915594293390),(1318,102816082632846),(1319,1085473625686335657),(1320,5131994380164841107525385347923985),(1321,1085497268072218825),(1322,139104597278893),(1323,11437373169657520209951),(1324,1135043461780512846),(1325,1139544860908855483),(1326,2040037),(1327,9297861653862831333457),(1328,106115489980449),(1329,1139543211641364653),(1330,103366643826845),(1331,139102986281117),(1332,136352328261805),(1333,1139543209426657435),(1334,13872496542762007986201),(1335,1103514961828012178),(1336,1121515067424448672),(1337,9150404794861318774800),(1338,8486326530506415587462),(1339,10588723865274101784601),(1340,106115020226720),(1341,134156727500883),(1342,9150454358654328406176),(1343,1042418959786412277015595376678),(1344,76472970648196653763477643),(1345,136905573728361),(1346,1094477526070542490),(1347,869297544030929050),(1348,1139543212178481356),(1349,1121530462131003561),(1350,14564253830),(1351,12987016787981636993041),(1352,34156139369260889183739936),(1353,75264635322574957228515506),(1354,12986944727638752886809),(1355,136905573990569),(1356,26599578134303431016529942),(1357,1292586425544015904),(1358,10551929440923711389721),(1359,1094498968359362743),(1360,1085497268072161446),(1361,134156727935186),(1362,16926990841650492131688462),(1363,131948912320601),(1364,11806479192865420607517),(1365,1139540462862344379),(1366,1121529913046376658),(1367,1085497268139204777),(1368,1121528813870252208),(1369,29319698144468883111936022),(1370,7626978365443625745080110658355225),(1371,134702725243050),(1372,29319698112917294823981070),(1373,5132056291677862923232846442594336),(1374,10551803340134145040406),(1375,1134992874514653262),(1376,16980394189),(1377,1099011914909311159),(1378,111225344855148633803726895),(1379,15168037003),(1380,1121530463943147702),(1381,102261091672122),(1382,1589806406616678432),(1383,103366643785882),(1384,29319698112943136233275424),(1385,1544765462205054998),(1386,102815746965565),(1387,16926990841650492131721238),(1388,85768417255452),(1389,1121523315305275561),(1390,623997044361407791257462661287),(1391,96718234826095207838384153),(1392,1085494518957400233),(1393,26599578134303431016497166),(1394,29319698112917294823981078),(1395,13577312604388730871887),(1396,3514711),(1397,26599578080260235488083990),(1398,26599578080272879938953242),(1399,133606233923784),(1400,1121523865061040297),(1401,12987052816778052313120),(1402,12987052816778924392473),(1403,1085497268072095913),(1404,1139547611097399465),(1405,846779546028138630),(1406,101167352135815),(1407,1094500067938238664),(1408,4612122915974116999197),(1409,2398328957001978265617),(1410,1139547610493149365),(1411,1094477525197996179),(1412,102815746203675),(1413,9335174024610325127337),(1414,995407130697097386),(1415,139104395952316),(1416,1121523865061089449),(1417,15839084683),(1418,1139543211641413819),(1419,1121528811319918761),(1420,19647221536757595215470614),(1421,29319845722916825340444701),(1422,16980074669),(1423,13208413754460270772294),(1424,824256049930616982),(1425,828762946549137542),(1426,1040455771018903687),(1427,1121523315976634537),(1428,127558852821192),(1429,12322861933837510909966),(1430,12214067223),(1431,1121529913046130869),(1432,871585959133831136440144814112),(1433,1121529911972389045),(1434,9335174031210750705864),(1435,132504909906065),(1436,819754099772031030),(1437,36574286156395326617550880),(1438,106115422855322),(1439,1094477526137757862),(1440,3579082724901046706193),(1441,56220363783318729667117082),(1442,9335169526511208620205),(1443,842273747041968275),(1444,9187577558973266985127),(1445,16241868824),(1446,1135039062661112010),(1447,15168258157),(1448,14295900304),(1449,12212194982943049449538),(1450,9298253519815964197066),(1451,792729753094414482),(1452,36573216146123571549315086),(1453,710654055225011279457386168352),(1454,849303339624973870246088081440),(1455,7626953570371634206016490371997718),(1456,710650428004830577800832614425),(1457,6774572421017909044438524787998786),(1458,72542670448848202592682128),(1459,8929070911221921120426),(1460,12987052816778589241376),(1461,132506721845421),(1462,139104395952309),(1463,9335169527061703000269),(1464,132506721845329),(1465,12987016787981637378080),(1466,1121502422705299632),(1467,827042477460455760500823244872),(1468,34155991763778151360233489),(1469,120960373448843),(1470,139102986395821),(1471,6775144348107096136484854834585618),(1472,11806353092076122865689),(1473,864738961506164759),(1474,1085494518957547718),(1475,1085473625686147217),(1476,1139543210836107409),(1477,132506990485703),(1478,132506990485680),(1479,6899906538516784431238),(1480,8560329705972183711912),(1481,1139516820879220896),(1482,133606502359242),(1483,1094478076094660755),(1484,8412544060560386654376),(1485,8296332496021207130562548075782162),(1486,103375628089503363965288518),(1487,1139547609419415733),(1488,130304678666394),(1489,12323911273100780077126),(1490,127558852821209),(1491,1121523863249158325),(1492,76473745668182069678473425),(1493,14564253847),(1494,16926990841650492131713038),(1495,1139544311153000629),(1496,72542633546307770572718127),(1497,4464548965583463874585),(1499,1139547609687875765),(1500,12483272800),(1501,8892357563210836279438),(1502,188022327369750),(1503,1139547061408456877),(1504,102265051004955),(1505,14564303048),(1506,1777869),(1507,1094478076094898330),(1508,139104060121269),(1509,1121529911972421813),(1510,1135041812513890484),(1511,1121521114201645228),(1512,102264246083600),(1513,116009685147786),(1514,247605539200120032794440384522),(1515,129755929501835),(1516,6936818045462168944774),(1517,1116992769119412278),(1518,12483190880),(1519,102816284008602),(1520,133606166577322),(1521,102266796220470),(1522,11806479223652350337056),(1523,117269494144196338226946082),(1524,11806208973589042167833),(1525,279803768724178326555694850080),(1526,102816485294234),(1527,869295345544462493),(1528,3288653839),(1529,139100771664029),(1530,1135040159957835823),(1531,1049435481946013865),(1532,1040428282691068039),(1533,100949106403997718168330257),(1534,1085463728873414798),(1535,103366643802266),(1536,133606166700245),(1537,1085495065290580110),(1538,139102986346675),(1539,1085463728604979342),(1540,1121528812326486185),(1541,1094478076094881962),(1542,8597218666330316988586),(1543,132506319167658),(1544,1094501718346637516),(1545,1121529913046163637),(1546,1040428282691272873),(1547,103366643761299),(1548,1085470876840091821),(1549,571996609764109550677930729494),(1550,8892168412026620747834),(1551,114912589840528),(1552,9298023808193931870364),(1553,98416425255046),(1554,9298276039463032750258),(1555,1040432681274695830),(1556,6567734513308464062525),(1557,8412526041763293757582),(1558,75264635309058111367905451),(1559,73147133372170714242826386),(1560,284752505349182113926925770781),(1561,15369437304),(1562,91280762078642418556985386),(1563,1085473625619234989),(1564,62870636513462784874889232),(1565,9298176929481348169882),(1566,127008760782983),(1567,1035927976296177703),(1568,1121528813870399654),(1570,1139547611231699126),(1571,9335079425928473149594),(1572,9150454358654328373421),(1573,9664061455),(1574,1080966175620202523),(1575,12322888959833724805134),(1576,13577312602188029493265),(1577,123314123386407213708361757),(1578,255042247670909129261354000398),(1579,12617969311018801094687),(1580,594267439663465209145850069019),(1581,12987070831177165439005),(1582,160949132097932079029763121166),(1583,1121530463808782505),(1584,26296202859679909463449614),(1585,12322934001327489499150),(1586,100954161410866409458188302),(1588,133606166700233),(1589,105557411618831),(1590,1139513522210095258),(1591,8929021365024385925136),(1592,255041945181199821217651351566),(1593,8412584591307564245127),(1594,68915892971992665942253714),(1595,1139516820879220912),(1596,8412526042313250930856),(1597,846779546095444138),(1598,846779546095444141),(1599,1134986279256858705),(1600,98967590600734),(1601,702640713217220636),(1602,864790096045736000),(1603,106115422896285),(1604,102816283992218),(1605,127008760971398),(1606,133606166544550),(1607,1035933472713662528),(1608,133606233923750),(1609,102816753819818),(1610,101716571013289),(1611,1860043827621675046),(1612,76473487157030168680571050),(1613,564558995521729838427049132200),(1614,139103389049005),(1615,139103388950701),(1616,842269349196808334),(1617,126449676247070),(1618,1035930174715650106),(1619,139104396050608),(1620,9187505475537685807239),(1621,12986944725439192760337),(1622,1139547611231781052),(1623,869297544567840928),(1624,869297544567799968),(1625,124258371461295),(1626,564558995558641345920847175850),(1627,1892581),(1628,102816753770665),(1629,1121502421899878560),(1630,36574175493945280184918033),(1631,1040455770549117063),(1632,9335137998564903846064),(1633,108202698242195238399959087),(1634,67132504405819075231679726134323593248),(1635,95119232442398),(1636,12483190814),(1637,16912138299),(1638,102264246001680),(1639,133053390389264),(1640,134702725259445),(1641,12987016787981905813536),(1642,13577348635934797389872),(1643,1094478076094898349),(1644,1139516821147680944),(1645,1139540463399272636),(1646,1121528814205984944),(1647,1139544861445783740),(1648,7121276478999942758446),(1649,16175112368),(1650,6510092321),(1651,9335174003719671251113),(1652,8523413676186255278230),(1653,139104597450940),(1654,828762948562706598),(1655,8523413671788208767118),(1656,1135033558256771143),(1657,131951865233441),(1658,56221544640707357679141002),(1659,1121528813870317752),(1660,614091105974070521880817033383),(1661,101167351849095),(1662,1121528810715816081),(1663,75264635363083714307678358),(1664,96768768565387),(1665,9150666051479267508390),(1666,106389051186294267465375761),(1667,9298276032309361516649),(1668,1139541013087813800),(1669,12483190808),(1670,842269348726972551),(1671,139104932995265),(1672,79172421288017),(1673,86441406101644783734988825),(1674,7121271967153038532638),(1675,15680196381248863199246),(1676,1135039062660710570),(1677,842274297670353043),(1678,8412584591307564245134),(1679,1116991675178483832),(1680,103366643810479),(1681,74051171000359422397972512),(1682,96768768712870),(1683,68915893012529460567990440),(1684,138554572169328),(1685,66497856779740531735527564),(1686,1085495068780265643),(1687,9150454359204419666040),(1688,76473450448203899634778257),(1689,8929093430319905046642),(1690,16241868896),(1691,1135043461781430389),(1692,1121529912039489715),(1693,124806650757288),(1694,103366643826731),(1695,8412557571359201657000),(1696,22951780374),(1697,8412526040113757872262),(1698,869297544769167533),(1699,869298094524981417),(1700,1121502422705234089),(1701,1237131),(1702,1121515067961442473),(1703,68915893003520062491336849),(1704,1094478076094898346),(1705,1094477526137757831),(1706,68915671629080378624761991),(1707,846779546028318867),(1708,8523422707025748263080),(1709,102815746203699),(1710,37783396393906147640672288),(1711,1139547609755197624),(1712,9298262511619103187123),(1713,824254950485975175),(1714,75263602093209058765250726),(1715,13355901074),(1716,124256693625002),(1717,1135039062660751530),(1718,842273747645841542),(1719,74962256293718160435437736),(1720,1040432681274720431),(1721,69823878640316744065187990),(1722,1094501715326345350),(1723,1022438075786420378),(1724,10552618576337483726880),(1725,842269899086971035),(1726,96722588789153246367678496),(1727,76171255729149758619943084),(1728,98967590600782),(1729,1035927975088218151),(1730,828762948898177171),(1731,10552573540341209940000),(1732,837768498281513075),(1733,1139547611231748280),(1734,1139544309005476021),(1735,133056343523430),(1736,1139544861982597307),(1737,133053390700598),(1738,824254950485975186),(1739,139103053291664),(1740,98967590600800),(1741,12482723863),(1742,79167052046361),(1743,138546787590233),(1744,1035894441594265655),(1745,1089937637928017975),(1746,569507427369123571381873852430),(1747,9150620988537844391975),(1748,279803768724178316658479456278),(1749,12322780866295170981919),(1750,11437373169657520111647),(1751,16912957526),(1752,702614320642777113),(1753,102816082411559),(1754,11806425149670160719904),(1755,12885688353),(1756,11806208974138932191257),(1757,8855473062466562695215),(1758,16711983320),(1759,56826413437437686773571754),(1760,52779712503823),(1761,23878056036510077672480790),(1762,16912220219),(1763,16913416288),(1764,1099011913835569335),(1765,279794095952431733781381193750),(1766,1035907086716551249),(1767,124257364713626),(1768,7121294491748782022752),(1769,79170608947215),(1770,2535600817311252396811032652480546),(1771,122408351372412926619615298),(1772,11806461196059701379097),(1773,810745251450986582),(1774,4464548965584873201724),(1775,96768768483467),(1776,74962256293718159898493070),(1777,1396215943801528358),(1778,1139544860908191830),(1779,9335174030110702190792),(1780,1121528813870096557),(1781,96768768712846),(1782,74957865450626141473144864),(1783,134156727500947),(1784,1121530463808970936),(1785,1292624905967648790),(1786,869295894897729693),(1787,1085466478122491990),(1788,15680241426590918516753),(1789,1139547611231740086),(1790,1396207697397170198),(1791,10552181672741024563231),(1792,96768768655375),(1793,869297544769151130),(1794,1121529912375124149),(1795,136355683713113),(1796,1085473625216540847),(1797,1121523314097250473),(1798,1139543212379472041),(1799,1693488165703065656),(1800,864744460742484032),(1801,9335137994166387581104),(1802,26296534923593984359268377),(1803,134156727853234),(1804,15237276345301798739990),(1805,9335174032305966874710),(1806,1139547611097522352),(1807,15638143188),(1808,139104395952245),(1809,1139547611231649980),(1810,1085495067505139857),(1811,1121528812326428817),(1812,1139543209292464297),(1813,299615645461932311582263738393),(1814,788225053955334286),(1815,842269349196734606),(1816,463043377573595008880301309966),(1817,102814740168782),(1818,9187564045974153863337),(1819,1089956879381307423),(1820,8707655931444491026493),(1821,138554572750960),(1822,16241868878),(1823,1589819052812451862),(1824,1116991675178483801),(1825,126456320385126),(1826,127008761127081),(1827,131953878524016),(1828,113643491624268673533354039),(1829,279803768724178326555963293728),(1830,6973711527561804357718),(1831,1116992768381034553),(1832,136351925076083),(1833,1080962878159519856),(1834,105563585888289),(1835,1062973769558474926),(1836,9003105606937009922230),(1837,124257498931370),(1838,9335174031760842088676),(1839,136355683713144),(1840,93698687838172068329078806),(1841,1121529913448792245),(1842,1121496924475957398),(1843,133057014005819),(1844,111612981035178),(1845,12886179873),(1846,105565599457344),(1847,105565599539264),(1848,1026919682966642856),(1849,564558995411049376183882211500),(1850,105565397712943),(1851,10551803340134145040398),(1852,4624854911611423452702424729747624),(1853,9335137993614752719025),(1854,1044962122311016617),(1855,127008761061545),(1856,102258474082319),(1857,9335169500120178032760),(1858,68915671633582329186009230),(1859,133605830926517),(1860,138555109621880),(1861,120960373178443),(1862,1080963428250927248),(1863,10551974491763392094230),(1864,1135009372759752872),(1865,1135039057291722886),(1866,16913416378),(1867,16912957536),(1868,7084207325725359808569),(1869,12885696545),(1870,1139547611298496696),(1871,1139547607540367541),(1872,105559626096671),(1873,105565598990369),(1874,126456722677824),(1875,8855279413732316332144),(1876,1080966725309087856),(1877,133053792387131),(1878,76473708765689471380701358),(1879,12483190862),(1880,133057014612080),(1881,76471457997153916479946886),(1882,16241868886),(1883,1139547059998621724),(1884,1085463728873414795),(1885,73148904205551995882192912),(1886,824255500577489065),(1887,1085468127255675049),(1888,1135033562417520711),(1889,9298023790046486437952),(1890,133605830647955),(1891,1026940026213728456),(1892,125906967076897),(1893,594247792663451506172773007390),(1894,1121515067961434281),(1895,16175112400),(1896,96218677297201),(1897,42041866003515495228469052210712789146),(1898,918831641232777354),(1899,1080930438539059255),(1900,837755296960430113),(1901,136352328237113),(1902,138551350526011),(1903,1121502422235349149),(1904,1080925489729904671),(1905,1134975282328117279),(1906,138546787393569),(1907,86441775126610894857117713),(1908,571996609764109550677863374870),(1909,19647258425742143007178777),(1910,9187564030578843320350),(1911,29319845682366284873023505),(1912,7121235940555579719776),(1913,75262753488934623635546208),(1915,279803768724178321057532600345),(1916,1572897),(1917,16926990787607296603275286),(1918,139104395796656),(1919,131947905556510),(1920,7305586271207541497895),(1921,106689880549023540245159958),(1922,11807033199941621514272),(1923,8486322008206566809616),(1924,73450656103665879947215002),(1925,12359755408787904864270),(1926,86441110935733452277014553),(1927,96720965439677298989531168),(1928,10551893430268634284049),(1929,837722860897443871),(1931,794830951929376754432416866342),(1932,195611453197918226425913270297),(1933,1139543212178342076),(1934,76473745663680668939722921),(1935,1121528814205796521),(1936,10588940040805330313248),(1937,68915671624572380950904982),(1938,56524034381555443589898378),(1939,564557182022306435738145906703),(1940,96768432914478),(1941,53497882315201062444982294),(1942,217903743965704388027491803161),(1943,6714966154390892969998),(1944,69519949702081959495467022),(1945,1035927981128999055),(1946,10551893412126692392977),(1947,50474424068028620913950734),(1948,279798327561780294207553060881),(1949,1103487474238668968),(1950,1121528813870252205),(1951,1121528813869990061),(1952,1089933788496273439),(1953,8929043853335708835897),(1954,102815678971919),(1955,1089933789570539601),(1956,106394400863691529234612256),(1957,8560036900521772703815),(1958,1139544860908789941),(1959,1139547609688113333),(1960,1139547610761855157),(1961,1139543208419590174),(1962,76473745560071485338746966),(1963,1080925487582617655),(1964,8929070911222122463402),(1965,1121530462198112440),(1966,86441406191734919298015257),(1967,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2048960 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2df41bb8b0d0ab5 0x181c42386270402 0x36022adc4b3111a 0x26a454585fd1926) (w 0x189e2b888870c3e 0x29bc6c08ecd077d 0x189c3158bb70baa 0x2b04443834b182e)) (q (w 0x5744c246278ae2 0x26163c386df81e6 0x22343038627108d 0x2a5c6c046278966) (w 0x211c313862106e6 0x15c4259888d0c0e 0x188461646278ab6 0x360c4c287c894df))) (q (q (w 0xefc2a18b11105e 0x18ac5db85d50446 0x22343038847110e 0x18042c34985902a) (w 0x180635787190732 0x360c2028a970445 0x39543008901046e 0x29bc4c2861f09b2)) (q (w 0x7cc103881504be 0x156c2af85710c4e 0x223430388471582 0x222c443885d0966) (w 0x12bc505440582ee 0x32b40908bc91a76 0xb3c70b8e228ab7 0x17242b88d3b05ae)))) (q (q (q (w 0x7b42ad81ed09ea 0x101427a89b713be 0x12ce27984b2880b 0x35ec63d8c15188d) (w 0x175c64985fc8ab7 0x360429d8af08c03 0x81c58e855b0c02 0x12cc4468607108e)) (q (w 0x19d42fc455b910e 0x211a300c5d706e6 0x12cc4468607163a 0x12544414627880a) (w 0x26163c384c31762 0x29be316854f16cd 0x264c6e585a90911 0xe4c3d386af02d2))) (q (q (w 0x2614537835506f2 0x222c12f888101ee 0x2234303884710ba 0x14741e08787105e) (w 0x2c9c2ff830103c6 0x189c6c0853b15b6 0x223430388470c02 0x10142ad88150966)) (q (w 0x3baa0b4c88702ee 0x6dc676439382ba 0xf8428b4405864e 0x393c42e44b39652) (w 0x126407a84848a2f 0x340c3428cee8ab7 0x189e0fe8e2c8c03 0x2a72342cd1d0499))))) (q (q (q (q (w 0xe54479881582ba 0x23ce0ae86b9124e 0x16da4c2c10d17bd 0x396a537c2db05a2) (w 0xc8c6a34a8b83fa 0x2b6c73c839e95b7 0x68c1b48af19a8a 0x1dd407a8f34961b)) (q (w 0xe4e1c987889653 0x2c0448ddb048d 0xd3c1a982d1000e 0x1f2c0a5810d0042) (w 0x217c1cb86af0cd2 0x2eac2ff4bb580e2 0x32d41d24bab85fa 0x30b6103827b18f6))) (q (q (w 0x164e2c98513048d 0x19e2621c4eb1125 0x91c60a851316d6 0x1f2a5b5c2071bee) (w 0x319e3c4889302be 0x52a65ac36d069d 0xdd472648f191e2 0x351e29b859a99df)) (q (w 0x17bc1cc858309d9 0x19a447a86af0dda 0x33144af45838cda 0x33160a686690d5e) (w 0xe625d3c2d7174d 0x1d2a6e5cc67144a 0x3d544ef8c5f0916 0x1d2e6338a630b92)))) (q (q (q (w 0x7e41b5826d18f5 0x38b61948e629c2f 0x19e2726c02b07a1 0x2c9a727c36906d6) (w 0x395629d8ba5974a 0x396e2fc8f3b0bfd 0x304a6f4cde91831 0x1a02731c08109e6)) (q (w 0x13cc72a86790456 0x13cc72a46819cc6 0x8d611a82ea9cab 0x2e4420985cb07c9) (w 0x20427982011592 0x398c72a8679112e 0x104e11489d087cb 0x3c246ab81f916ae))) (q (q (w 0x1a0472a867907ca 0xf9604088971cc6 0x1c4340c9450a39 0x6ec60a824f03d6) (w 0x391473f8cd8928b 0x13cc64e88250cf2 0xa5c5d6878896af 0x2d5c2798c67184a)) (q (w 0x2d5e40b88810106 0x3a1c1a684bb0b75 0x13cc5ab8d578552 0x1e2403582ca96af) (w 0x21cc44a8893091e 0x217c6338817113e 0x167c41887cb16ae 0x20c4522808107ca)))))) (q (q (q (q (q (w 0x3482165c3e5113e 0x30521f2c22b0452 0x19e44f2c1bb13ca 0xb2c10389d107ca) (w 0xb2e04084f31aae 0x281c0d38ed119a9 0x3c3c35986b514fe 0x227c42f89a50a46)) (q (w 0x34642af8c450ffe 0x20c463382070aae 0xb2c44c857f0102 0x19142228892948b) (w 0x319c44f89a50a46 0x29fe42f826b10be 0x91a522c1991489 0x35a45abc24b1e66))) (q (q (w 0x355c522867903f2 0x3c22522c2cb0102 0x225c1128335097a 0x12ec2db4cd58102) (w 0x81c1548ab717be 0x335433c4d698102 0xd541c987ca99ab 0x16b45ef834b021a)) (q (w 0x7ac42f8a7f0bf6 0x1d8c66a8c9504e6 0x22644188d691bb6 0x2041658a45040e) (w 0x81c6bd8bde8727 0x334c3098ae694ff 0x259c38c88811126 0x319c286870911c6)))) (q (q (q (w 0x2d242d68a7e8e33 0x15fc38c8523113e 0x91c0d384ef1132 0x3c5c78745ad840e) (w 0x247c42f89a5113e 0x319c2d688a10ffe 0x69c44c857f1062 0x2d5c0cc824703c6)) (q (w 0x20452282070726 0x97c36f43938596 0x1c6672783a08b5b 0x205c3ffc29b0f95) (w 0xe941428718948b 0x217c512897c8e33 0x205c41881ad18ce 0x133477b888092fb))) (q (q (w 0x36941288cd91142 0x1f2c3d4878900d6 0x25f438c889302f2 0x20c42838c670102) (w 0x369238cca45102e 0x9842838c6700d6 0x291440b87190ec6 0x226416585f28e33)) (q (w 0x1ac14c45f38e32 0xdbc7468b6703e6 0x9842f988a119b2 0x15fc63387631ba6) (w 0x20416587cb102e 0xa622f9c7191132 0x319c33181f30536 0x128c10a81f692fb))))) (q (q (q (q (w 0x16242c581a908ee 0x10dc6e187570532 0x19bc50388810106 0xaec4be810d0292) (w 0x944142827f0cf2 0x1e2463387f119b2 0x17cc03586511126 0x205c41880810596)) (q (w 0x6a63e587191132 0x1e24035830913ed 0x7de3e5883118ce 0x7da06fc0df056d) (w 0x97c3e588170536 0x205c0d4885f03ef 0x85622284ea8353 0x224a0fbc1f7102d))) (q (q (w 0x220214dc48f09d2 0x22640d6806b1312 0x205c4188c670596 0x224a2f9c1a90602) (w 0x169433688f51446 0x227c1648bad029a 0x2274180883118ce 0x1ac3c481a90be6)) (q (w 0xca4100817e8593 0x3d6444b82c90656 0x217c1b781a90be6 0x3d620fbc08103ee) (w 0xb2610e8229195a 0x26220fbc1f70f95 0x20c463387cb00d6 0x226416586508be7)))) (q (q (q (w 0x7dc40b8831035a 0x7dc2f9888083ef 0x6a60d48301102e 0x1cb42868dd50bd5) (w 0x7de351897f1236 0x1abc165c2071e1d 0x6a41c9889c8e33 0x15bc1fd89c892fb)) (q (w 0x155c29787069393 0xb9c1038a148a5f 0x319c38c49f792fe 0x2040d4885f04b6) (w 0x52c03887128e33 0x4346bd87cb03c2 0xdcc14b867917be 0x27dc173820706ee))) (q (q (w 0x319c38c866912fe 0x96c04081a91062 0x1c664be859f0ca2 0x13d24bec3930351) (w 0xdbc7278d190f7e 0x1f2a3dfce17040e 0x25f432849f78296 0x71c0938964942b)) (q (w 0x81c5ff8c170e26 0x1bb410a8892948b 0x319c038814b0cd2 0x29143e584c3021a) (w 0x2ffc63d82790ec6 0x12dc2ae4a45840e 0x28546028a4509ea 0x1efc5ff834b16ce))))))) (q (q (q (q (q (q (w 0x15fc38c820712fa 0x364238cc0810352 0x10ec2c486510abe 0x52c3378881140e) (w 0x2adc08682a90f96 0x19e45ff834b0ec6 0x94413989af04f2 0x1c4c70b824700e2)) (q (w 0x8c41998c67040e 0x1c640d380810352 0x52c1b189848f7f 0x1abc33487cb176a) (w 0x362c5b38355072e 0x2edc7aa81e903d6 0x1efc42f8c6716fa 0x91c128871300e2))) (q (q (w 0x1c640d38081040e 0xf3c546497d8352 0xefc29c851d0bfe 0x13d458e8a2f1abe) (w 0x1c640d38207112e 0x6a450a897d0822 0x12bc2ae43cf8102 0x6a40408207079e)) (q (w 0x6a41c98a1512fa 0xd545da8362879f 0x94438987bf18ce 0x69c0408207048e) (w 0xa52208c1a90e32 0x25940cd819f1a1a 0x2ffc60b8b6700a6 0x91c38987bf0afe)))) (q (q (q (w 0x1c640d38081040e 0x4344fb42958352 0x10445ef497d98ce 0x1c4c038829512fa) (w 0x1abc3348719034e 0x217c1e789a50596 0x20463381a90f7e 0x18a20d4c1a90726)) (q (w 0x28ea14ac373156e 0x2f242ed4393840e 0x146c1f08e4c879f 0x14dc0dd8d47049a) (w 0x226c1c9808087c3 0x23e455444118352 0x178c633885f134a 0x104620886508e33))) (q (q (w 0x81c32885690529 0x20420884f516d6 0x2202208c1a91136 0x14b438686c116ee) (w 0xfdc2f685eb07ba 0x290c2618c4287bb 0x227c4d283dd0b7a 0x2be44ea88f512ce)) (q (w 0x2a2435786b30d6e 0x217c217840f072e 0x2bdc1aa895304a2 0x2d9c0e985371c1a) (w 0x319c14a8c990cf2 0x156427a8507112e 0x6a444d85690102 0xd5c1468efc852b))))) (q (q (q (q (w 0x148447d43dd99b6 0x14b62cc859504a2 0x175c44f89a507ba 0x217c44b8c670cf2) (w 0x18a4316847f0b7a 0xf760d4889b0ad2 0x18b42ed88e115f1 0x14dc4a9819b0ad2)) (q (w 0x28ac440447f89ea 0xa243b1847f06aa 0xa2642f889718ce 0x20433c837307b9) (w 0xf741448e0c87bb 0x6a444d8411102e 0xa5410081f309ea 0x4d40bd42898102))) (q (q (w 0xb541458c6d052b 0xf3c1d085db19b2 0x343c1b78aab1b22 0x226c04085690512) (w 0x2f3467b42898352 0x2884359447f9be2 0x1efe6e588308e1b 0x2e02144c2890ca1)) (q (w 0x1e2418486c51006 0x21cc3f888950992 0x48c05544c99062 0x4342d040ab8f52) (w 0x26946f645a198ce 0x28ac3b184db113e 0x18b42de885f06aa 0x319c0408a43162a)))) (q (q (q (w 0x226c2b48817112e 0x1d8a26dc1f30352 0x13441ab88930f9e 0xfdc44084db0986) (w 0x194451d85690aaa 0x6a444d889718ce 0x136e1448411102e 0x26a425b82d51da5)) (q (w 0xf7452484151b22 0x8042aa81eb0cf2 0x28ec2b481f512a6 0x6a444d88970ca2) (w 0xa2604082890822 0xa22208ca2505cd 0x15a45e4428989b6 0xdbc714839e89b7))) (q (q (w 0x6a444d82870102 0x283c40e46c58cf2 0x1f3e0d4889b1a1e 0x1b142e885691b21) (w 0xa240d4889b0f9e 0x123c48446c58102 0x15042cd8893085e 0x225c6338575077e)) (q (w 0x37dc2e785bd113e 0x19e46fb8cc10ba2 0x225c4d28ceb0ba2 0x6a444d86c50512) (w 0x2a5c4708c5e8aeb 0x1f3c2588f088f9f 0x225c2ba85c91c46 0x20414481a91136)))))) (q (q (q (q (q (w 0x224c566874a8aeb 0x14fc6c587cf0602 0x23e642f889718ce 0x310a47dc1a91bc9) (w 0x130c3128599085e 0xe5435b896711f6 0xa2463388f9134a 0x37dc1aa86c510be)) (q (w 0x6a444d808106e6 0x165c386839491f3 0x1724310889f134a 0x19e46fb88f90b7a) (w 0x2042ba835506e6 0xa240d4889b18ce 0xe22bac6c510be 0x2bcc12e84eb1446))) (q (q (w 0x22043b1889300ee 0x275447a864f12ce 0x1ad435b842f06ae 0x1ea429686af0d66) (w 0xd541bc8621072a 0x225c6338873112a 0x25ac47740398b7a 0x10bc1ab87631126)) (q (w 0x319c316852d0986 0xd5c2cd425d912e 0x23bc1cc876304a2 0xe42b4825c8e1b) (w 0x17242e7889f134a 0x6a444d88310b7a 0x1b1442f80810512 0xe60e98575102e)))) (q (q (q (w 0x1c3644b8c670e19 0x1c3435b89670535 0x225c63383bf0a82 0x18a4315841b0986) (w 0x18ac26885e3102e 0x225c3e7889e8537 0x106c185829a8837 0x3774449429b8c56)) (q (w 0xa6c52183550986 0x217c41881a91136 0x1d2c44944d18d8a 0x134444f841b0a7e) (w 0x319c1ca86b712ce 0x1b1442f829b06aa 0x20c40d4889b0512 0x14fc6c5429b8102))) (q (q (w 0xe414d8301134a 0xa240d4889b0cf2 0xf7201cc5750d8a 0x15d436280390336) (w 0x227c4d2825c8073 0x32b42de85cf102e 0xddc2bb83d51832 0x6a444d88310072)) (q (w 0x1b1442f80810512 0x1ba457f85b88073 0xb9c286829709de 0x6b4357897f11c6) (w 0x15044d28899072a 0x20c4633853f0a6e 0x6a444d8289112e 0x1a5a12ec85f0a42))))) (q (q (q (q (w 0x31414f81870d8e 0x6b417382eb0a1a 0x2a8c3748afe8537 0x303a1eac53509e6) (w 0xaec2778679043e 0x22640d6829b0a1a 0x14842cf889707aa 0x2aa435788e312fe)) (q (w 0x217c450833318ce 0x9745128cef0f52 0xe4144883110be 0xd5404081a91136) (w 0x226c29f83ca84bb 0xa6a1e5c8310352 0x1a8438285eb0b8a 0x123c62d43d591ea))) (q (q (w 0xf543788c671126 0x167c19988310796 0x148401c88a10512 0x2264040853f113e) (w 0x1ea40d4889b0a6e 0x97472783cb86da 0x81c606425d8102 0x26bc727853707bb)) (q (w 0xc0d4889b0666 0xa2220dc08104ba 0x226c5ab8df71ad2 0x97400182070352) (w 0x3a1c1c644d18102 0x33bc26884f31516 0x97400180390512 0x2fda20dc41b0102)))) (q (q (q (w 0xc103841b04ee 0x6a444d808104ba 0x33bc38c87a884bb 0x278c29b889f1c9e) (w 0x6a444d80811132 0x16f429080391142 0xf54359441b84ba 0x319c42f89a5072a)) (q (w 0xa242cf83331062 0x227c04080391142 0xed42a483cb07ab 0x148401c80810bc2) (w 0x141c12e82db06aa 0x103c19d43cb8836 0x19e41df82251416 0xf2c29f853d0b96))) (q (q (w 0xa240d4889b112e 0xf721e5c25d05b6 0x226c1e580031bee 0x97416d80810352) (w 0x1bfa12ec41b0a0e 0x4340a4866d11ea 0x1f2c035832f1432 0x204633839f0602)) (q (w 0xf2e44f825d0a42 0xba402180c90231 0x249c3538149029a 0x197c30885eb0e6e) (w 0x2f947828aa917ce 0x17140c24119872a 0xbac2f58043003a 0x23d40a4814d05d2)))))))) (q (q (q (q (q (q (q (w 0x1abc359866912fe 0x1fc444a8b2d0232 0xccc4188c6710e6 0xe445082890b3e) (w 0x217c44f85210102 0xa08cc7cb134a 0xf2c08c83dd9a42 0xa6a1e5c25d0102)) (q (w 0xd8430881f70e66 0x205c0d683d506ca 0xe7c42f89a51a42 0x74c29b81ed1132) (w 0x1fc444a889f0796 0xa242cf83331062 0x6a444d80391142 0x7de12e85210102))) (q (q (w 0x1a5435c8be70731 0x31414d829f0e16 0xa6e0d682eb05ce 0x303c35784ef192d) (w 0xd8433c83950402 0x61a14fcc670576 0x1abc28683990d76 0xa6c351897f1236)) (q (w 0x319c3f88895053e 0x289414dc1ad0666 0x14840fb853f13c6 0xa242cf80391142) (w 0x20441881a91136 0xcec20c822e853f 0x19e41df82010ada 0xcee44b85cd0b96)))) (q (q (q (w 0x1c2c18086a71bc5 0x13bc42f850d073e 0xa2419d8ac9053e 0x14fc12e85210102) (w 0x20c40d6889b0a7a 0xf740d481f713c6 0xd2a0fbc25d0102 0x37dc154829f840e)) (q (w 0x156425f83508677 0x1c2c324823703e6 0x304c5e584ef0a1a 0x192439443518552) (w 0xa6c38583070606 0x1fc444a84ef0a1a 0x217c60781ad0666 0x19e4738820f0502))) (q (q (w 0xcec40b81ad06a2 0x167c44b883113c6 0x20401c88a10512 0x7ac128825d0a42) (w 0x6a444d81f70b1e 0x1a4432385a0841f 0x355a11bc1ad046e 0x7cc11b889909e6)) (q (w 0x19e4154834b069a 0x20c408c82810516 0x2040d4889b0512 0x7dc0f5825104ba) (w 0xcec0014119841e 0xa2412e81f70232 0x46604081a91136 0x319c3e589191101))))) (q (q (q (q (w 0x1abc3348bdf021a 0x9446338355072e 0xa240408df70552 0x9ec42f827d0ec6) (w 0xaa414f81a91136 0xa240d4889b1bee 0x13cc5c841f78102 0x7cc11b820f9132)) (q (w 0x19e4154834b069a 0xa1c140828b1c9e 0x6a444d82891062 0x205c12881190102) (w 0x83c144423783ee 0x24a2107c1f70232 0x1abc480820f1a7a 0x204418819b0f7e))) (q (q (w 0x217c0fb881704a2 0x23bc1ec425d846e 0x1c1435787010e22 0x74c34689011006) (w 0x7cc73889290d16 0x1fc444a81ad0696 0x1d8c128889718ce 0x39f214dc89b0e4a)) (q (w 0xa2444c820f09e6 0x374c4e9420f8232 0x319c392829b06aa 0x217c128889b1142) (w 0x3143a4429b835a 0x96c17582e70036 0x274c357804512fe 0x9741aa87bf0d16)))) (q (q (q (w 0x21cc3f8829b0576 0xa242cf833318ce 0x94404081a90072 0x83c0d6823710be) (w 0x6e0fb88171062 0x8ec34686a10821 0xa5c15482451ba6 0x217c10781ad0036)) (q (w 0x9440fb8817046e 0x226c14488971062 0x11b200dc0810352 0x24fc173889f0602) (w 0x6b411d868d0d42 0x4640d4889b0ffe 0x11614b88310036 0x1bb448584c909d5))) (q (q (w 0xe44508c670d5e 0x8f40618428818b 0x24044ea814b029a 0x1f2c44980c50cd2) (w 0x22043ff859b085e 0x1fc4022825304b2 0x2041998c6710e6 0x6c08c81a91136)) (q (w 0xbb2022c831035a 0x2aa061c83100d6 0x319c27584c3099a 0x259c2cd8893085e) (w 0xe445080c30d4a 0x46404081a91136 0x9545ea40ab8036 0x2cac11d823d0096)))))) (q (q (q (q (q (w 0x1874162888100ee 0x1bb437789d50e8e 0xdb43d484cd09d6 0xb9c180839f06aa) (w 0x1fc444a86490d4e 0x10bc3b1833318ce 0x32a449e404b835a 0xdb4504839f091e)) (q (w 0x13ac27684cd0f52 0x19e40e9804b0df2 0x10bc2cb855f0ada 0x217c05588930b36) (w 0x225c6338297008a 0x226c01c88a10512 0x6c08c80810352 0x17ca022c831035a))) (q (q (w 0x217c44087890612 0x13343d481230dca 0x1be42cd842f09d6 0x226c01c88a118ce) (w 0x6c08c80810352 0x1f2a025c831035a 0x17cc63382e305a6 0x20c40d680c31102)) (q (w 0x224c02589270d4e 0x12a022c0450097 0x20414480450552 0x12e27984b2808b) (w 0x6c02288990b36 0x6a444d82890232 0xd4c08d838c808b 0x66c49e8965185a)))) (q (q (q (w 0x377c5ab81b90146 0x166c44b844915de 0x91c2cb856d1a42 0xe408c82070496) (w 0x6a444d801b0512 0x2ae0408045102e 0x30e1258d010111 0x217c4d2806b0491)) (q (w 0x137c275836d0df2 0x224c5a884c10986 0x15c2d887cb08da 0x30c5ef893d146a) (w 0x10bc20b883118ce 0x2ac2cb8d210b36 0x2d5c64a824b0052 0xe408c8207048e))) (q (q (w 0x6c0d4889b0512 0x12c0408045102e 0xa2408c801b0b36 0x31e200dc1a91136) (w 0x2ad201cc37506e2 0x2e72022c6af0e5a 0x1b7424184690b46 0xe840f48e708097)) (q (w 0x125427640818746 0x30e30388288157 0xebc22b8b7f1745 0x27544c980c70906) (w 0x3161e384ed0dda 0x5410b82c7143d 0xe6405f810903ba 0xe7a08cc14d0216))))) (q (q (q (q (w 0x3b84453411b9d1a 0x7760ab873e8353 0x305c0fbc1270ded 0x3a9a107c1c317b2) (w 0x70c5ec820f040a 0xdcc1bb8e52841f 0xbea107c1b7041e 0x22d469f8e5305ae)) (q (w 0x1c45254217836e 0x2aa435786690296 0x1f540ab82fb0602 0x83c467810d068a) (w 0xdd43d9836b10d2 0x2a143394237842e 0x83c10b821f046e 0x83c0e18bd8841f))) (q (q (w 0xbf4107c1c31d52 0x32541128e52842f 0x83c11bc2d7048e 0x2f6211ec217040a) (w 0x8f4002824f00a6 0x39ca11ec20f040a 0xab463a8ced1c2e 0x91645a820f0542)) (q (w 0x1abc33489311231 0x91c11b82510732 0x1f540b0888b0602 0x83c74280870eda) (w 0x1bdc45a82170542 0x914434823d055a 0x83e10782ff040e 0x271a08cc1190729)))) (q (q (q (w 0x2bea10bce5303d2 0x1c4c16b820f004e 0x85e10782f3042e 0x57411bc8e70729) (w 0xd4c3ea8355021a 0xbc418080ed0696 0x21a410b81f9041e 0x29a211ec791064a)) (q (w 0x7e41a5823d06d6 0xbe410782f1042e 0x85c0e181f6842f 0x7de1078b4706a6) (w 0x21a43ea816112bd 0x2141288c750eda 0x93c1238f2500e2 0xd540fb82a105ea))) (q (q (w 0x83c5a380ed116a 0x93c0298f2483ef 0xd2c1a7821785ea 0x7de103820f03ee) (w 0x236a107cea110c1 0x305211ec1990aee 0x349c64d424584ee 0x96618f8b0c84ab)) (q (w 0x9b40fc836b1b7d 0x32bc746425b9a8a 0x2a240bb425d94f2 0x1224232845a82ef) (w 0x44c3da4289890e 0x252c19c8a268537 0xcfc1618396853f 0xa7e041829f066e))))))) (q (q (q (q (q (q (w 0xa7a161c5431255 0x24942c4429f84be 0xa0414389f8858b 0x7a416c89f8858f) (w 0x2ff2171c3a30742 0x30740fa42e7840e 0x7d40f5895285e7 0xc1e0af8b4a8607)) (q (w 0x2d9a19dc30918b9 0x3c6a19fc62b156e 0x325450e43519dfa 0x5745d64361840e) (w 0x7cc4a543658612 0xe36718834b021a 0x52a1d7c2511c19 0xe3408683551e42))) (q (q (w 0x29b21c6c25f1c62 0x16f43ce43cb862e 0x2c5432b8cea87ab 0x16942d4858487b3) (w 0x103e03989fc87bb 0x203a208c0830bb1 0x156220bc101131e 0x1be05b806f07f6)) (q (w 0x10d421886bd0a15 0x10664b6891b0856 0x22b220dc1611e71 0xc22bc1d70e4e) (w 0x1196138873c88b7 0x12fe1508ebf048e 0x35b467d82f50e25 0x48c09f44c985e2)))) (q (q (q (w 0x2cc76a837909b2 0xde426c81428167 0xa14059817d014e 0x224c62a878a814f) (w 0xa42059c8a50f9a 0xc059895303ae 0x5dc148413f81fa 0x312c09f888303ae)) (q (w 0x33ec0f88003014e 0x122c1f583b31406 0x1c740bd40a787de 0x380c66c8b65051e) (w 0x2209fc3771a1e 0x114427a80a7193a 0xbd415783ef0a3a 0x1324501802f0046))) (q (q (w 0x35b41da80eb05e2 0x3272053c2a1055a 0x150c29c800909ea 0x29c2fe85ff1ac2) (w 0xed41788a03055e 0x3cb2053c2a11ada 0x18c4075c3c702be 0x22a43c9889d1046)) (q (w 0xe920a1c8c50fae 0x57410741f19a9e 0x3f40f88ef8841f 0x122c1de41f182a2) (w 0x20c56080b3077e 0x226a148c7cd115a 0x1f543c888c30956 0xef42ea848b0c5e))))) (q (q (q (q (w 0xef656089a9077e 0x1f744508cf10821 0x4c1de87db119e 0x33c479642918522) (w 0x1f6c3ee88a10f2e 0x379c14843bd915a 0x50c0018603077a 0x280c0f880a70992)) (q (w 0x50e15784f505e2 0x7ac51b806f1871 0x4c1aa834306f2 0x112c2ea8cdf0bf6) (w 0x2b046f3873d077e 0x22343018891193a 0x3b415087c91106 0x280c053802319f6))) (q (q (w 0x50c15784f505e2 0x8e26480031ada 0x1e5a037c9a916f9 0x224445f8809036a) (w 0x180c1eb888c8287 0x19cc4f886510286 0x1bc6e3801305c2 0x14ec69d85330006)) (q (w 0x8c283851f0a3a 0x280c26480a703e2 0xbd417882a1055e 0x1d32009cd6d005e) (w 0x81425f4023892a 0x29e55388a680df 0x40a0a1c1ff045d 0x4e1568013000a)))) (q (q (q (w 0x6d616989e11b55 0x228a0f8c36710c1 0x3444453422f9d92 0x19c01f42918bba) (w 0x11fc0e7403f800a 0x14fc228406785fa 0x282c39e42f1864e 0x15c15782a105e2)) (q (w 0x15602a8053069e 0x15467180a51d9d 0x6842f440558116 0x7fc11289b88117) (w 0x17c1a28142814b 0x113460f857900d2 0x1164052817d007e 0xfb439e81ff00aa))) (q (q (w 0xbc403383250116 0xa841578013000a 0x3cf427a8c0e807f 0x22c39e81ff007e) (w 0xfe15782a105e2 0xedc1dd844d1d9d 0x1544a48f2280ab 0x4c01f82051d72)) (q (w 0xbf419385e8807f 0x15600982a1055e 0x280c02fcd7315b9 0x4c157805505de) (w 0x49c5d08b1280ab 0xfe01f805503fe 0xc9c178805f05f9 0x4c15082af0e7a)))))) (q (q (q (q (q (w 0xabc5fa800280ab 0xc945df405f84b6 0x4fc2ed4067855e 0x19c04a82291a9e) (w 0x6840cc82a1055e 0x17e02f825b06d6 0x4c033c1a502f5 0xe841cf896f1a9e)) (q (w 0xdbc4d9873d0646 0x115c034c05f0542 0x148c7208b3a8117 0x446b784451162) (w 0x13fc45e8d371146 0x2bc413c827303ee 0xa84157808b0006 0xe840a8806900be))) (q (q (w 0x75c4d8408b873e 0x22c527827b1b32 0x22e02f82a1073e 0xabc2f482731d79) (w 0x22c1a1845b0542 0x155a045c06900be 0x35fc04540a5840e 0x1a402f82a1055e)) (q (w 0xc9461980548117 0x17c034808b0bc6 0x9640db8b9880ab 0x25e40eb89ee80bf) (w 0x2bf417d89c301ae 0x3704330406980aa 0x75c0818d1b03e6 0xe940a88003068e)))) (q (q (q (w 0x1a41b48b9903c2 0x69c57e89bb00be 0x15417d80ed05f2 0x13fc56183b880bf) (w 0x23040ce89bb0346 0x17c28285031b22 0x36442f4405f80aa 0x14140d085031586)) (q (w 0x17c191831f09fe 0x5fc1cd834a80d3 0xc8c18f825b04aa 0x36640eb8ce08117) (w 0xd2a09fc323063e 0x22c09f836b0402 0x15602f805500d2 0x35c411f84f50aad))) (q (q (w 0x2f2463b82d505f2 0x2e6202fc6290ba2 0xc041ea40698d7e 0x17c2478a6100d2) (w 0x2b6c314862d0986 0x12b42d9405f9366 0x6dc1918cec80d3 0x1a469d808b84e6)) (q (w 0x50e1be83810c46 0x7fe63c839b1731 0x7fc4c581431255 0x17c045838106fa) (w 0x22c0ff405f80aa 0x50e281838106fa 0x394c0088cbd0f19 0x31e4128827b04f2))))) (q (q (q (q (w 0x31dc13c8d968023 0xc7c17c8c051726 0x8162ee877c83ff 0x33c16f861f00d9) (w 0xa8c17d817b01aa 0x144695406d9646 0xb7427a855d00b6 0x5ea028c62b0ba2)) (q (w 0x14430f82df0272 0x3014261820480a3 0x714128815100a2 0x70c4e5823f00da) (w 0xc7c63b827903fe 0x157c56d80111726 0x33e02f81430a06 0x214c02882a51ccd))) (q (q (w 0x71411f806d019e 0x272c13c81ff0386 0x445c9831f18ee 0x50c56d855f0a06) (w 0x17c2b8805500be 0x1f646898eb68023 0x13a437c8927113e 0x268c0a8805510ae)) (q (w 0x123c00884c30f2a 0x1461c085710c5a 0x54407681490fb1 0xbec012895680bf) (w 0x85437c892700be 0x272c13c88cd0ee2 0x2e4c18f8c7702a2 0x4442b8adb1a3e)))) (q (q (q (w 0x3a0a012c05100aa 0x123c528405f8116 0x2ebc72f406d89b2 0x1edc08980250986) (w 0x23343b887d900da 0x5444e5825104f2 0x347c5c9831f18ee 0x215c028805f15b6)) (q (w 0x3a22008c0550022 0x2772012c01100aa 0xfdc46788c91a0e 0x181450588a11122) (w 0x214c1e385d880a3 0x2144424884707e6 0x292c46d807100a2 0x37d41cf881b0456))) (q (q (w 0x9b402a80110116 0x57c1e3890280a3 0x1f0c42387811b36 0x309202fc8511092) (w 0x181c288843309de 0x13a437688e3078e 0x160479a876a80db 0x1e3c3e98d8701ea)) (q (w 0x13a437c892700da 0x268440d406d833e 0x29ec2ad40cf82a2 0x16f43e4878714b2) (w 0xc04177879d00da 0x264c69281a700a2 0x9b424984e90dda 0x1540088025019e))))))))) (q (q (q (q (q (q (q (q (w 0x17a028c0111996 0x14602a805107e6 0x14402fc1c51a49 0x9b4692405184da) (w 0x2bfc260406d838a 0x245402b83f50ae6 0x224227803d1a02 0x2784632403d8342)) (q (w 0x1e4202bc9d71af2 0x10dc77f841f13da 0x282c1cf83011212 0x16dc2de805707ee) (w 0x2afc74982b108be 0xf42c0808509ba 0x130c067848f0952 0x4142a284f500e2))) (q (q (w 0x91c0e183d30116 0x144036826d03fa 0xf602a8011004a 0x2b1c12381c30111) (w 0x1b601e826d03fa 0x124c2ae83f700ad 0x14426e8abf007a 0x1540088025019e)) (q (w 0x714082858100e2 0xf613681fd048e 0x18140a581510fe9 0x6640cf870b124e) (w 0x27d41e3889280a3 0x2294453811300a2 0x22ac3e688830f56 0x714082803d1096)))) (q (q (q (w 0x1540fe8247034e 0x1604038826d0462 0x9b40fe824b00da 0x28c60f8a0a807b) (w 0x1461158b8d0b32 0x137455f8c6318c9 0x29c21b856280af 0x15c27484eb00db)) (q (w 0x25b40288a0b07ee 0x37d433486ed0cde 0xc9435f80cf074a 0x91c0e28a4b00e2) (w 0xf41368b75043e 0x1ee473b87da80a3 0x166477f405790b2 0x366c0a640a3885e))) (q (q (w 0x1c402b86050f86 0x33c35f8df51496 0x9b402a832516ea 0x371201ec03d00a2) (w 0x212c19280518d7e 0x212a02bc055007a 0x14601e805500a2 0x212c067c3811b89)) (q (w 0x17ba082c03d00aa 0x4e633688f508ee 0x50e4258d131125 0x7fe30289cf1159) (w 0x4e43e681430f56 0x1e2c455884b11d2 0x17c13683a302a2 0x229c0288301020a))))) (q (q (q (q (w 0x15c02a803d04da 0x22b41c0893880a3 0xf442580510c0a 0xf602a81a104da) (w 0xf456d8d8d1b31 0x212c30288ad1a6a 0x22c6cc405180aa 0x1814456805106fa)) (q (w 0x14602a884b007a 0x29bc25c8bd717a5 0x17e79a888280af 0xa9467f80111d29) (w 0x15417d8e0905aa 0x2322082c31f00a2 0x1dca09cc8510c0a 0x50e6cf88cf120a))) (q (q (w 0x214c3ad83f31209 0x9409c81430c0a 0x94402880550022 0x387a012c27904f6) (w 0x2ccc3a08e2d08ba 0x3a7c0a1c0551d2a 0x54418f839d004a 0x1bb45988dae840b)) (q (w 0x377c038814d0cd2 0x15c2a78bd30496 0x72c74a8e8714de 0xdec02e805100aa) (w 0x3b41028c77073e 0x50c18f8151020a 0x3a5202bc20518ee 0xbc28f854f0c52)))) (q (q (q (w 0x13c402a81031b2a 0xa9416a8d850346 0x71447e81051ae2 0x9202bc31f00ae) (w 0x17416d84f11692 0x32c1d283a11036 0x68c18f805717de 0x96028803d0462)) (q (w 0x15e1928a5d1731 0x3a4202ec025007a 0xf402a80110116 0x172008c02500a2) (w 0x3a5a008c0110116 0x4402a800303ae 0x78478e873a804b 0x482028cb0b007b))) (q (q (w 0x11ec09485b10db6 0x1cec2e48d4b0322 0xe7c1c183e305fa 0x30cc5cc8d0f00a2) (w 0x9419280550bc6 0x18842738e5680bb 0xe7c02e8b49123e 0x946878b0b00a2)) (q (w 0x30cc02a80111732 0x182012c3250bc6 0x2dd4337833512da 0x344407e837f00be) (w 0xc945b2817b0eca 0x220c04188a70332 0x1f3444980f50006 0xe7a028c0110f16)))))) (q (q (q (q (q (w 0xc94028827f019e 0x103a028c0551096 0x1763b288d701fa 0x3712028c0510049) (w 0x1544258051103a 0xc0eb8025064a 0x75c3e640258022 0x18b4257804c80a3)) (q (w 0x181445683810ae2 0x212c24780b31a6a 0x1eac0a9804d9106 0x7fc44180830f16) (w 0x3f202fc0031096 0x3232030c151093e 0x20c05983c1037e 0x220c2478893090e))) (q (q (w 0x52469a866d131a 0x14402f8d9900c2 0x154001802503ae 0x3d4449408b8022) (w 0x1eac089878b0116 0x17c09f8d9907fe 0x940eb884b00a2 0x22e02a80110006)) (q (w 0x27b429081bf1e95 0x123c44982390166 0x1d9403988831a22 0x3664030808b11ae) (w 0x1e2c453805f027e 0xc012805103ae 0x2b8202fc0550022 0x3662045c68909e6)))) (q (q (q (w 0x20c02f808b009a 0x154001802500a2 0x123c05988830022 0x9402888830106) (w 0x1eaa026c0110006 0x54c0308b871ba2 0xc028815101fa 0x134008878b00be)) (q (w 0x136008800303ae 0x33ac028c1d71031 0x44026800306fa 0x44028800280bf) (w 0x17c6e24051809a 0x15400181d71096 0x28640bf405f8022 0x2814253406183c6))) (q (q (w 0x22e6f88cf708fa 0x1254065c0f7090d 0xe941128d42819f 0x84c3d44105893e) (w 0x39dc3cc874f0eea 0x46a094c14d1b36 0xc7c1bd8bef02f2 0xc0eb88828237)) (q (w 0x4c17e413f8022 0x18469d89bc8027 0x78c1578a85043e 0x35c0c5406185ae) (w 0x29b43c140d79aa2 0x23d4357839510da 0x2f1a0a1c66d0cd2 0xabc17d82ff00c2))))) (q (q (q (q (w 0x62e093819480c3 0x1baa0cac19f1931 0x124c48641cb824e 0x816041838c83ff) (w 0x27e20e5c1250395 0x124c274421386ee 0x8fe13e859a8473 0xc5a009c01305f1)) (q (w 0xc9c00942559326 0x16406b41bd837a 0x35e041866080b3 0x40a111c5030445) (w 0x211431b425988be 0x10c00a812d0fca 0x2fc08581090672 0x249c32e8395029a))) (q (q (w 0x2a6424286e70d72 0x26a2096c0f502ba 0x24cc001425b8a72 0xb6e1bc8a648547) (w 0x1d5216ec5c90b65 0x54c68942ef89a6 0xbd626a8b6e85e3 0x29218bc15d0675)) (q (w 0x26cc66d432387ca 0xd161958b168677 0x3bba1a3c3031a61 0xd2410b436782c6) (w 0x5de6878176842f 0xf82164c2250591 0x81c125437f84ee 0xe3619083c48703)))) (q (q (q (w 0x1e5a1cdc2071875 0x10c407439d8622 0x20c00143a58c6e 0x11cc06085c68773) (w 0x28c408482e90582 0x197424c80f70622 0x264c39686e70d4e 0xf1636186988583)) (q (w 0xf121e9cb5d0909 0x148c31a43c58182 0x16da1ebc1ad07ab 0xdbc1a68a5b096a) (w 0xf96249879c87c3 0x34ea096c4990259 0x5321f6c37706e6 0x94479b43ff8d26))) (q (q (w 0xfb4315440f8106 0x112e1288e008823 0x14746c28d6705f9 0x8ec29088e9034e) (w 0x19bc503868f0b0e 0x157c3e680831cee 0x31dc314815104a2 0x4fc18f837d1726)) (q (w 0x2064453811b0f56 0xc0eb884b009a 0x212c6e280550022 0x154008800303ae) (w 0x37ac001404d80be 0x11a08dc0710106 0xf2023c36f1366 0xf60cd804d064a))))))) (q (q (q (q (q (q (w 0xc9429d8d8b0d11 0x15c026431f809a 0xf618f803c80af 0xaac5ba836900ad) (w 0x1afc15c42ab809a 0x100c01e838d00ae 0x9201ec04d064a 0x19d202bc04d18ee)) (q (w 0x30cc2eb8b0506fa 0xf402683250bc6 0x154026802500ae 0xc940288b48804b) (w 0x1c9c1f1403d809a 0x22b4026803d00a3 0xf6012800303ae 0x75c45680510099))) (q (q (w 0x116a028c0250006 0xdec0824055804a 0x5440a9881f0f56 0x13419285e31866) (w 0x9441558bb880af 0x1f3402e80571b86 0x15417d80ed0f16 0x1440d381bf0392)) (q (w 0x75c45388ad007a 0x134192813f0006 0x4602f8011004a 0x1e2a012c49515a1) (w 0x1f6201ec81b1b62 0x1cf2026c7cd15ea 0x35ac1254051980a 0x1e0418e885680ab)))) (q (q (q (w 0x54465d8e9a80af 0x17465d8db680bb 0x7f45ab405d82a2 0x4160f08b2080bf) (w 0x4fe003800b0111 0x1f520a9c2bd0309 0xc7448341858352 0x1e0c6358bac8353)) (q (w 0x1f620ebc7c51056 0x3f2155c7d31d96 0x8ac09042b98b02 0x9bc3ad42bd9c46) (w 0x46e0a68f350236 0x2cfa18fc26b0d95 0xc960db89c703d2 0x1e1c447823311ed))) (q (q (w 0x222a119c8891116 0x5321f1c7d50106 0xc4471544039e8a 0x367479a8764889f) (w 0x115e2e885f488a3 0x37ba22cc27708c9 0x96c7a7445b8566 0x96e0d185d70bf2)) (q (w 0x11962aa82230ab9 0x11ce17689870911 0x24aa23ec6ab1115 0x11fe0d1819d0342) (w 0x1c7a244c6ed16e5 0x34d45a584370a4a 0x18f418681da893f 0x45c3538a5705da))))) (q (q (q (q (w 0x1d5c37c833d022a 0x2d2c0af8b7315ca 0x1c7c69a8101086e 0x122c24f83c70792) (w 0x76e42a880110f6 0x11fc54486191785 0xa7c001430d9d2a 0x21ac42a84330e3e)) (q (w 0x34d45a581750022 0x76c41e801110d6 0x76e1868eb51196 0x6c613c83290361) (w 0x11ec4148c051ae1 0x210c08c83010612 0x1d6c61585d70362 0x3cd408d807100f6))) (q (q (w 0x1ae4493865d029a 0x214437c80031c16 0xf041e38b730eae 0x366c21b852502be) (w 0x3a5454488531696 0x21143f2848b08fe 0x76c30387c3109a 0x38f45e28d351d6a)) (q (w 0x140158cf48363 0x78c0f4851d07a2 0x2b0427a853b0bfe 0x1564524821f1256) (w 0xfec2b784d50c5a 0x76e0d88e950766 0xf041e38e0b1b1d 0x93424a807113da)))) (q (q (q (w 0xcac0f48b4b1df2 0xefc2a185ff03c6 0x7f44958a970baa 0x76c0d8847f1d2a) (w 0x34d475a871f1c7a 0x333c1a38eb0853f 0x1bb4276842f0872 0x57c18c87570cd2)) (q (w 0xc5a5849501ea 0x1c7c71e847f1d2a 0x21aa186cd351d6a 0x1ae46dc87b509ca) (w 0x2b9437c83390226 0x232c21b8b73093f 0x3b9a264c607068e 0x38f4667864d121e))) (q (q (w 0x13b2268cd350e3e 0x1344264842f093e 0x3a5430384331b26 0xc3469a8e3d08fe) (w 0x127e75a871f01ea 0x27544a2811b1255 0x1be43768d8f124e 0x38f455984ed078e)) (q (w 0xc3469a8eb50e3e 0x214c1798cce8237 0x46c21784370872 0x38f474a80f5093e) (w 0x46e69a8eb50e3e 0xbb434181d50301 0xf24353863d14ae 0x45c19e8115078e)))))) (q (q (q (q (q (w 0x13b45728ab30df2 0x181c400887b0202 0x46e08d8b4a8303 0x75669a83070e3d) (w 0x17542b882c3077d 0x3a542ff85fd0a5e 0x76e0ed81b108fe 0x3ad408d84951695)) (q (w 0x6c47a781d51a6a 0x3d3c186829f1d2a 0x342208dc1b11d2a 0x76c2ac855d192a) (w 0x12bc74a830d053e 0x316438b41d58236 0x363c24a8521078e 0x15a45a5803d0bf2))) (q (q (w 0x3d442eb825b0abe 0x34d408d84d903aa 0x3a5471e871f1d6a 0x16a4242411b8362) (w 0x75675588428363 0x277a0edc445063d 0xedc1d9811b1512 0x2f8c420425b8a7a)) (q (w 0x11247128e90853f 0xb0e29e83b50be2 0x1caa179ca950f05 0x6a183c1391d82) (w 0x26a2010c0210022 0x8346fd430d94ba 0xc7e0cd8ba70a8e 0xb744ad82cf1a75)))) (q (q (q (w 0xcac26c838885bb 0x18945e4811b02e6 0x11265e887728793 0x127e45f86051099) (w 0x13bc279850b0271 0x3a8c0ba8edc8993 0x10dc42e44d1939a 0x3b0401044d390d2)) (q (w 0x46c1e088ff09bb 0x139e0b2803089cb 0x2fc41cb86150b11 0xfdc5a684ef0a22) (w 0x27544718a0711ba 0x1be437686f30d72 0x210c21b84e719a6 0x139e261885910a6))) (q (q (w 0x18da278c15f1399 0x249c0a680fb01fe 0x10e402484eb0df2 0x58c1b38b4100ea) (w 0x3fc024863686cf 0x52c0a6842901f6 0x1be4376892713aa 0x17342fc404989d6)) (q (w 0x3ee08d853d0586 0x16042238e051d21 0x59402440ff8236 0x137407f884309ce) (w 0x214c5aa84370272 0xd9c3ad84af01f6 0xecc1da84df0256 0x211423180311d2e))))) (q (q (q (q (w 0x130c08d80210fca 0x3fe71f8a948093 0x27346cd8ec102be 0x130c024848b18d2) (w 0x3a5c018811b0042 0x273456580fe8093 0x1e840ac84c30042 0x3a5c427804909ae)) (q (w 0x2d3207fcd9b0062 0x3b0457784f30a66 0x84257804901fe 0x13cc03440498236) (w 0x3fe08d80490b92 0xd9e2b88a0b1959 0x3fe01080ff1949 0x214c21b85250f01))) (q (q (w 0x212c12d88470f86 0x12401080ff061a 0x26dc54b82dc8093 0x2c6c3d940ff8b92) (w 0x312c11680b317d6 0x32540018bb103ae 0x32b405b854f0176 0x3c7402e817d0016)) (q (w 0xcac5e7894f0792 0xfc423d830105ba 0xd9c07f848b11c2 0x13fc02484c309e6) (w 0x12bc26c85c900d2 0x256c14b830d04b6 0x23fa02ec11b095a 0xf0476084d70a72)))) (q (q (q (w 0x264c74784870f72 0x13a437c86ed124e 0x27343ee80f502be 0x230408d80210986) (w 0x3a5c01880490c0a 0x2c9c232404980ba 0x14944e6405d89e6 0xc474b80b3886e)) (q (w 0x2de01084631d82 0x68c0ce81a11d21 0x3fe13b8c088177 0x1ba20ebca83060d) (w 0x96e29085470992 0x1c4216ec5cd07cd 0x10e401b81d90c96 0x2dcc276810b0786))) (q (q (w 0x17ec716830109a2 0x144429081ab035e 0x197448d86ed0992 0x33c37386e31326) (w 0x122c24f85e301ee 0x4e423185cd139a 0x2f1474b8c111d82 0x46c16e84ef0176)) (q (w 0x2f3c22981d6806f 0x13bc01b829f1666 0x30442e6848b05ba 0x2ec08d819f178a) (w 0x43438b8030806f 0x38ec78f8bba8357 0x27b4217843700e2 0x1534018815f0a4a)))))))) (q (q (q (q (q (w 0x273424581ab0982 0x2ab474b8463006e 0x129c6008ec108ba 0x6ae08d80490176) (w 0xc0d7c0eb0061 0x129c60081390356 0x118c4e6848b1d2e 0x122c0d741ab8236)) (q (w 0x4e474b8463139a 0x6be08d81ab18d2 0x6ac08d8c69016d 0x166c1388e90816f) (w 0xc05b8e3b01fe 0x6ac1f783e9035e 0x9201bc021006e 0x118c1fb89cd09a2))) (q (q (w 0x3ec71d40259d2e 0x9421c84370892 0x118c01b80211d2e 0x3b0429c84e4804b) (w 0x14841ef40b78042 0xc27881b481f7 0x300a0d5ce970062 0x27b47488e3b00e2)) (q (w 0x12540af832b086e 0x844e680250a4a 0x2dc74b803108c6 0xdc2fc85cd0bfe) (w 0x8408081ab0236 0x2dc018846307ee 0xa7c00880248357 0x38ea012c0b70356)))) (q (q (q (w 0x2dc012853d0166 0x3a5c01884630042 0x3d424a8486804b 0x142c38489cd15d2) (w 0x17e409c84dd0a42 0x2ab42e584ef09e6 0xc474b8025077e 0x8405d83fb0972)) (q (w 0xefa012c11b006e 0x14fc299845d04b6 0x1b8c71d84c11236 0x1c5c2438437021a) (w 0x118c01880f50a4a 0x8424a80250176 0x273474b811b0092 0x2de29280308167))) (q (q (w 0x14f471d8463086e 0x27340108e970166 0x38ec16184488167 0x173429284370872) (w 0x842fc84630062 0xefa09cc11b006e 0x16542fc856b0b96 0x46c21784371c76)) (q (w 0x2dc23180370176 0x8474b80b30272 0xb7402e40b3939a 0x840598ec109e6) (w 0x96012811b006e 0xc7a01bc2dd08c9 0x3d3c5d383ef0ad2 0x1302059ce230242))))) (q (q (q (w 0x4e615a80b781b6 0x312c3a1847d0c85 0x9c05a8291045a 0x40c2c68ef9026e) (w 0xbf41c480ed0982 0x4e400882b11cea 0x153c4ad82470006 0x129c0c884750a9a)) (q (w 0x7ac29d81e703de 0xd542af83ef0bee 0x15a424580211c46 0x2cc0b98a970242) (w 0x1724024898b057a 0x253a05ac11b004a 0x31142a6895b016e 0x2d46c58121064e))) (q (q (w 0x262c15e80b302e6 0x2de08d80250092 0x21842698c6b133d 0x121437386b9072a) (w 0x2dc2298ef900d6 0x31142a782470006 0x78c19583271922 0x2d46c5830103d2)) (w 0x388c1aa81210ad2 0x5cc54b848b0042 0x1244c582bd0166 0x9608d80250b92))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1425454),(4,1026919682631073927),(6,1026919682631073931),(7,1026919682631073939),(8,1581239),(9,1121499123901980838),(13,1491030),(16,1523798),(17,648571678628700176),(18,2039994),(24,16912957470),(27,1121529913046286504),(28,68915745429563624255717533),(29,136351656190009),(30,10469253151),(31,9298280512273448853643),(34,1020135437826175646525613670425),(35,9334921798841533825192),(37,15054083459546891345990),(38,12987624771178794827801),(39,136352327213111),(40,9335079442970366541992),(42,9298240001316742316174),(43,1116994966531817529),(44,8965964399369407094918),(45,15167873163),(46,9187573050424897913012),(47,8486322025807343886504),(48,1094477526070411414),(49,1085473625686122641),(50,62871226962398280093360264),(51,1139547057717256336),(52,134156727894237),(53,1490967),(54,131947905622097),(55,596756014607177867081553330315),(64,8412584595705812050080),(69,1121528813870055600),(70,1491095),(74,869297544769175725),(78,869293696008462448),(79,132506319282349),(81,1062946275592904734),(82,129757540212911),(83,16107044953),(84,16912375832),(85,12986944724889504055321),(88,1116971880478531599),(93,16913309882),(95,708186330525489717430808944659),(97,102266796138550),(98,155185875094005305429377127046687840534551),(99,68623707732133345900019043124610875426),(101,12617969311017995788313),(103,12618009843414642122777),(105,1135006073687965811),(107,23878019120503932116525078),(111,1089987120515678387),(113,136125575894832257351907518491613175422997),(117,255044967790932804961032200217),(120,1012654900665982928595003260938),(124,122406174417886809864421391),(125,1612416770911297606),(126,1179681),(127,1121528812326477993),(130,100617193595030),(131,8929066404873044705419),(135,123615100178952994481725446),(140,239478555724302879372056982676053456799775627191435274),(143,1094478076094685318),(148,708157923277882292683315339278),(150,460550267830307604527801688089),(153,1035883995898519639),(157,1000285777286411091199117246489),(158,9150666050924008030264),(159,9866182799),(160,1139516820946133137),(161,710652543034696574494954684448),(163,2089306092920087586909012038434833),(167,950361788171845811),(169,282270278373169389826809610246),(173,1089933784201289745),(179,10470162465),(180,1139547609419481166),(182,11806208973588706598929),(183,1139543208688459806),(185,76473745663674068514472104),(187,9335174030110702010446),(191,1026919682631098536),(192,329409449853984795607119475728595363823647),(193,9298275991627162722397),(194,16107044897),(195,23757471843),(196,91819019944070),(197,842268248477155462),(198,98416089710726),(199,124804368777350),(201,92918531571846),(202,9335142475223409205418),(203,1139514622124294240),(210,139104865443997),(212,299615645461932312132623532057),(216,12618090908758831423510),(217,12027736546106405347334),(218,23879015370789649801011222),(222,1121499123834757255),(229,1089973924563828850),(230,1035927981531660455),(231,1035923583082487942),(232,1035927981128999046),(234,133053793386560),(237,626454483561325352230267912209),(238,11806208973589243486237),(239,931039717331005828323848421448),(248,864776898751496253),(250,139104395854000),(251,1080966727188471920),(253,4929100957977402469016370397888576),(255,113643491678320666228826199),(258,463043376061025054576750100511),(262,1139544311891157173),(263,105555331112985),(265,76473487166040116714340466),(266,12987016787981905428497),(267,6899906540717217112215),(268,500916249596007452038377671161135122415682),(272,1139543762806513837),(273,130304208887976),(279,15369502753),(281,614090803520664660056012611616),(282,93693817303194937204064271),(283,19647258430245742634549270),(284,12987052816778924843040),(286,9335169526511208628397),(287,1085495067505189009),(290,1085494515534741673),(292,8782716688776668839248514517295126),(298,15237537589268316872726),(299,1085494517279613073),(300,133604823982214),(302,8855306452925152493712),(306,1139543210836074669),(308,842269899086766219),(324,103375628089502813068115986),(327,8855504605810728960144),(328,16107307089),(329,136903694680169),(330,121506840666256),(332,14508844018487257410486286),(333,8928926755893415239707),(335,138550948839478),(337,11806699895636045004832),(341,614090803520624120511332614174),(347,1089971177462849682),(348,106114483200033),(350,1139547611231649965),(352,6957173539756478022558477596229657),(354,34156139261164601313984526),(355,8929309605300572397682),(356,76473745411448850015985837),(357,11806758476516061282336),(358,124523639335178673135697940),(361,10551893420373096783894),(365,139100771729565),(369,74055635544825806093287538),(371,1085470326278725774),(375,1117025764400627824),(376,10551929455767118389273),(377,106392556112711419070775328),(378,1139547061408899277),(379,6973693518111768363158),(385,139104395853993),(386,133606166282374),(391,1121498024323154006),(395,2398324453952106733582),(396,86441406191725022686732313),(401,124257364730029),(402,1094477526070583465),(410,13557440685),(413,139104060244156),(415,76473487305652255388516522),(418,136905372475561),(419,9335137994165515092113),(424,1139543212178243760),(427,1085492868750647441),(432,842273747377660042),(433,1089975025887764626),(434,2398324455051618361358),(447,1085494518957334697),(448,102816149790862),(453,9335137993064527020204),(454,76473745650164369345388712),(456,1000285777286411089550051131417),(457,1139543212044017839),(461,9298176929481482412186),(462,1134975283938926647),(466,3189124992620875076991142087282901426303549446),(471,1139543212379414577),(472,73450729886136926427553966),(476,95662813470735),(478,9298194909238932135968),(481,3579060206902842753046),(482,289708195437664667597495754773),(485,7627032798534148470356282938957846),(486,12027736550504451858438),(487,9335169527061367193785),(489,42041297796418856933272514776873041942),(490,36574175471421784959795225),(491,36574175471421784959868953),(492,42041723905314126110461015705703088160),(494,4464630027627306311705),(496,9335151513209727836338),(497,131948911910927),(498,36574286124867380379582496),(501,136903225057464),(502,1139535512979595432),(505,136351924822074),(508,181424519471114),(510,111611772813446),(511,279803768244540444497489870862),(512,1085497268072161425),(513,86445095945863181304586262),(514,1121496924341788841),(518,8929066404872709161106),(519,53501129086278171204247574),(520,9335151504415446753448),(521,1094501714923724970),(522,1139547610761617589),(523,26297162157928485549760526),(524,578498967374160967593516761373591434969102),(525,34155069282443883503075345),(526,1139514620849135674),(529,1040455772226904199),(537,133053189316722),(547,1121502421430018193),(548,138550948528144),(549,96218407903247),(551,299615645461932311582196629529),(552,86443509197128211359801366),(555,1139544311152943261),(556,8892357563211104788655),(557,134156727574675),(560,129755929600173),(561,16912957518),(562,124258371403944),(566,1121528813937164464),(568,16617236399593237087901235419493253126),(569,26297162157928486757777430),(571,991321),(572,133605831123122),(573,136905574031544),(574,1080990361923018823),(575,16242221242),(580,15200626076826783572000),(583,2031705),(584,824254950418817166),(587,139104530301141),(591,16912957541),(592,133605830877331),(596,2031833),(597,255042247670909137507758366745),(601,127558852821201),(607,596756014607177867081553363110),(615,307039356319737415769300418588),(617,1080969470195408960),(621,139104395665589),(634,16242229475),(635,136355885326525),(636,9335169527061702738093),(637,37480722217142522764345388),(638,206716307021912),(651,1116998272918601785),(658,3579060207452397232153),(660,1139540462862508213),(661,16979992749),(662,596758433233301089616807788576),(664,56826413437437686706446470),(677,1117024664621220008),(680,1067474072060125338),(685,12618117929806504124441),(688,139104597057709),(690,127008761258150),(691,1139543209426657434),(701,9335174016363987919017),(702,86445058993828788485480470),(704,106114483200145),(705,710614156725252678529719926816),(712,1139547611097038878),(713,72846377854976078946623658),(723,93696068076206599713513494),(725,29319845686869884500394006),(726,34154552728566677006180377),(727,9334899280843397021864),(736,13872496542212319518776),(737,76171514204247569401266278),(748,34155733468823776454246414),(749,9335169527061367193780),(751,1139540460647669941),(755,1020099166546597742856454406176),(760,1121528812594897041),(768,9150666051479267565734),(772,307043587818360484003345612858),(774,309521583996816496009782427728),(780,139104395927753),(781,15369650290),(787,96218878451854),(791,42041784819369028507202486142413168672),(792,133048558100567),(793,1121502422705283232),(794,4464580488031405129753),(795,163425615864559321056148537350),(796,14315123789751604543522),(797,2312442300355490579888528234397714),(798,14942159955973048975366),(799,15089733908562725388294),(800,1089937637928345689),(802,34155991687204313848217632),(803,3514655),(806,1089950282312065105),(807,3481873),(810,3350805),(812,3449113),(813,3514649),(814,3547417),(816,14206428078128464511811598),(817,1139516821147566234),(818,34457485285851971472023562),(819,3416349),(820,3383583),(824,9187573042176412975271),(827,219910647988282),(828,98967590600790),(829,105559089668160),(830,29319661219450040407744537),(831,3186983),(832,100953866267494516076961806),(834,8412584591307429953678),(835,3186987),(837,19647258394225192691089440),(839,3481903),(844,1819518576525467666),(845,1089971173032452119),(846,224308694499386),(847,1589801458478759958),(848,3449143),(851,3547447),(852,3383611),(854,80273610948638),(860,3547457),(864,3187015),(865,14942313105852063088706),(867,3285347),(868,3187019),(869,5131915129334377353029298560565280),(870,139103053504685),(871,1035926881885814886),(872,1121528814205984976),(874,24181431311140196295327758),(875,3514703),(877,1067477921022230682),(879,2398324453952576544793),(880,10551929453568162258970),(884,16175087821),(890,100949475365906288218857546),(891,1080944184179867760),(893,1116972981198831736),(894,3579064710499651502097),(897,132505111208081),(898,3449191),(899,9335174027361922941128),(905,102816082608270),(906,564557181948514960797456326795),(907,3579060201952221806617),(909,36574175493949131160223792),(912,842273747377438855),(913,1094477526070108243),(919,299616552525258930575983132742),(920,8296213655892576140887563882962958),(922,13909241392326823297038),(924,1085473625417687185),(926,1026919683100868776),(928,1121529912375042229),(929,34156139261156903793066016),(930,842273747780214938),(938,138555110080632),(939,279803768576604364068803043350),(948,16912375894),(957,80273610948632),(966,98967590600728),(974,36574286124867380446691360),(990,1072180897788982561040507330582),(1006,138546787393625),(1007,36574286084320138514137113),(1009,73450582312183234219262006),(1011,837749804301860922),(1013,864771402066083904),(1015,80273610948686),(1017,14315123807345938333762),(1019,7822338331537795268742),(1021,23879015370781403396653070),(1027,124258371461259),(1029,1135006073687965820),(1031,10551929453568162258958),(1034,10551929459065653248025),(1036,134702322532448),(1037,10469777441),(1038,1139543209829400749),(1040,127006881923177),(1042,1139544311555645621),(1043,133603213631627),(1132,6044886001461046055642087851098151),(1133,9150670557827942449320),(1134,12322934001327489499206),(1135,1080930438539124793),(1136,125359158403281),(1137,3383655),(1138,14508844018487257410486289),(1140,1117019159009239136),(1141,3088695),(1142,136355548889177),(1144,19647110820264355939172366),(1145,1072112597870639041122626953241),(1146,3449209),(1150,1040432681274704047),(1151,133606233923782),(1156,36574286124865180886564896),(1157,12986944725439260139551),(1159,1292586425275514912),(1160,1589788262728384526),(1161,851278747542053002),(1163,1026919682631073959),(1164,10551893412126692425745),(1165,3481959),(1166,100617260703894),(1168,10552375365460300513312),(1169,134706416558269),(1171,3547423),(1174,1121502422503882782),(1175,15503081502),(1177,11806425149669892284448),(1178,51683312953622706023219214),(1179,11437499272096421175318),(1181,105563586428961),(1182,1094477525801844870),(1184,9298276039463032791218),(1185,1139544862049657005),(1186,100953829121806994521063503),(1187,128104850071694),(1189,14508844018487257410519054),(1190,10551974489564368805902),(1192,139104596893867),(1193,139104396050640),(1194,1139540460714811570),(1196,9187564043226314105007),(1197,1139547611231568050),(1198,139104396001482),(1199,19647258394216945615552526),(1200,851266649557827642),(1201,1121530463808848073),(1202,80273610948694),(1203,3514721),(1204,11843318655411645177888),(1206,3481935),(1208,10551785325185745502233),(1209,1292586425543950368),(1210,29319845686888028321480733),(1211,1139547611231781042),(1212,80273610948704),(1213,594245071879327059109264850984),(1215,3383607),(1216,36574286084320138514333728),(1217,160950341060676716899353174038),(1220,195611453197918226425913270294),(1221,16980418780),(1222,3449175),(1224,1292581477405999126),(1225,3383639),(1226,596758433233301074223644999712),(1227,1292563883072307222),(1228,73450729886136376067539078),(1229,1292563332980850710),(1230,26599578134329822517215302),(1231,69520318573926233982287886),(1235,1040432131183337622),(1236,139103523545288),(1237,2892119),(1238,1116998272918749241),(1241,16980418748),(1242,2941271),(1243,1139547611231617208),(1247,16309330098),(1248,1139516821147631770),(1250,1089933785677684759),(1252,139101979762863),(1254,16912957464),(1255,16979959965),(1256,133606502359210),(1258,3383631),(1260,16241279065),(1261,9298280537558256320614),(1264,2744607),(1266,1040455770481967273),(1267,1139543209829310624),(1268,1044962120432017583),(1269,1040432130981970062),(1270,26599578080260235488075790),(1272,138550747488286),(1273,8929061886975671803965),(1276,1089970077414260850),(1277,25840603824143),(1278,14508844000472858901004302),(1279,68915745411550324989280394),(1280,1035930179346415643),(1282,132505715417264),(1283,3481969),(1285,13557538989),(1286,15570763865),(1287,136351858475181),(1288,96721149956649937485103136),(1289,1062974868466008232),(1291,103366642786347),(1292,102816753819802),(1293,139100771688602),(1297,13872496542762679066649),(1300,626472620216036571570293244058),(1302,12618036865563303231567),(1303,8375664084311025746090),(1304,13872496542762075086873),(1305,12987624799770459734048),(1306,15167774859),(1308,13872496541113814548536),(1309,139104396001450),(1310,1508768004556062768),(1311,68915671624575129729958038),(1312,710654055225011278907630157849),(1313,139104597450972),(1315,19647258430258388293386262),(1316,139104060407989),(1317,103915594293390),(1318,102816082632846),(1321,1085497268072218825),(1322,139104597278893),(1323,11437373169657520209951),(1325,1139544860908855483),(1327,9297861653862831333457),(1329,1139543211641364653),(1331,139102986281117),(1333,1139543209426657435),(1334,13872496542762007986201),(1336,1121515067424448672),(1337,9150404794861318774800),(1338,8486326530506415587462),(1339,10588723865274101784601),(1342,9150454358654328406176),(1344,76472970648196653763477643),(1346,1094477526070542490),(1347,869297544030929050),(1348,1139543212178481356),(1351,12987016787981636993041),(1352,34156139369260889183739936),(1353,75264635322574957228515506),(1354,12986944727638752886809),(1355,136905573990569),(1356,26599578134303431016529942),(1357,1292586425544015904),(1358,10551929440923711389721),(1359,1094498968359362743),(1360,1085497268072161446),(1361,134156727935186),(1362,16926990841650492131688462),(1364,11806479192865420607517),(1365,1139540462862344379),(1367,1085497268139204777),(1368,1121528813870252208),(1369,29319698144468883111936022),(1371,134702725243050),(1372,29319698112917294823981070),(1373,5132056291677862923232846442594336),(1374,10551803340134145040406),(1375,1134992874514653262),(1376,16980394189),(1377,1099011914909311159),(1378,111225344855148633803726895),(1379,15168037003),(1381,102261091672122),(1383,103366643785882),(1384,29319698112943136233275424),(1385,1544765462205054998),(1386,102815746965565),(1387,16926990841650492131721238),(1388,85768417255452),(1391,96718234826095207838384153),(1393,26599578134303431016497166),(1394,29319698112917294823981078),(1396,3514711),(1397,26599578080260235488083990),(1398,26599578080272879938953242),(1399,133606233923784),(1401,12987052816778052313120),(1404,1139547611097399465),(1408,4612122915974116999197),(1409,2398328957001978265617),(1410,1139547610493149365),(1411,1094477525197996179),(1412,102815746203675),(1413,9335174024610325127337),(1415,139104395952316),(1416,1121523865061089449),(1418,1139543211641413819),(1420,19647221536757595215470614),(1423,13208413754460270772294),(1425,828762946549137542),(1426,1040455771018903687),(1427,1121523315976634537),(1428,708148853788291758570403495953),(1429,12322861933837510909966),(1430,12214067223),(1431,1121529913046130869),(1432,871585959133831136440144814112),(1433,1121529911972389045),(1434,9335174031210750705864),(1435,132504909906065),(1436,819754099772031030),(1437,36574286156395326617550880),(1438,106115422855322),(1439,1094477526137757862),(1441,56220363783318729667117082),(1442,9335169526511208620205),(1444,9187577558973266985127),(1447,15168258157),(1449,12212194982943049449538),(1451,8486322025807343861928),(1452,36573216146123571549315086),(1453,710654055225011279457386168352),(1454,849303339624973870246088081440),(1455,7626953570371634206016490371997718),(1456,710650428004830577800832614425),(1457,6774572421017909044438524787998786),(1459,8929070911221921120426),(1460,12987052816778589241376),(1462,139104395952309),(1464,132506721845329),(1465,12987016787981637378080),(1467,827042477460455760500823244872),(1468,34155991763778151360233489),(1469,120960373448843),(1470,139102986395821),(1472,11806353092076122865689),(1473,864738961506164759),(1474,1085494518957547718),(1475,1085473625686147217),(1476,1139543210836107409),(1477,132506990485703),(1478,132506990485680),(1479,6899906538516784431238),(1480,8560329705972183711912),(1482,133606502359242),(1483,1094478076094660755),(1484,8412544060560386654376),(1485,8296332496021207130562548075782162),(1487,1139547609419415733),(1490,1121523866068074665),(1492,76473745668182069678473425),(1493,9187523493234663153830),(1494,16926990841650492131713038),(1497,4464548965583463874585),(1499,1139547609687875765),(1501,8892357563210836279438),(1502,188022327369750),(1503,1139547061408456877),(1504,102265051004955),(1506,1777869),(1507,1094478076094898330),(1508,139104060121269),(1509,1121529911972421813),(1511,1121521114201645228),(1517,1116992769119412278),(1518,12483190880),(1519,102816284008602),(1520,133606166577322),(1524,11806208973589042167833),(1526,102816485294234),(1529,139100771664029),(1532,1040428282691068039),(1533,100949106403997718168330257),(1535,103366643802266),(1538,139102986346675),(1539,1085463728604979342),(1541,1094478076094881962),(1542,8597218666330316988586),(1545,1121529913046163637),(1546,1040428282691272873),(1549,571996609764109550677930729494),(1552,9298023808193931870364),(1553,98416425255046),(1554,9298276039463032750258),(1555,1040432681274695830),(1556,6567734513308464062525),(1557,8412526041763293757582),(1559,73147133372170714242826386),(1560,284752505349182113926925770781),(1562,91280762078642418556985386),(1563,1085473625619234989),(1566,127008760782983),(1567,1035927976296177703),(1568,1121528813870399654),(1570,1139547611231699126),(1571,9335079425928473149594),(1572,9150454358654328373421),(1573,9664061455),(1574,1080966175620202523),(1575,12322888959833724805134),(1576,13577312602188029493265),(1577,123314123386407213708361757),(1579,12617969311018801094687),(1581,12987070831177165439005),(1584,26296202859679909463449614),(1585,12322934001327489499150),(1586,100954161410866409458188302),(1587,704545),(1589,105557411618831),(1590,1139513522210095258),(1591,8929021365024385925136),(1592,255041945181199821217651351566),(1593,8412584591307564245127),(1594,68915892971992665942253714),(1596,8412526042313250930856),(1598,846779546095444141),(1599,1134986279256858705),(1600,98967590600734),(1601,702640713217220636),(1602,864790096045736000),(1603,106115422896285),(1604,102816283992218),(1605,127008760971398),(1606,133606166544550),(1607,1035933472713662528),(1608,133606233923750),(1609,102816753819818),(1610,101716571013289),(1614,139103389049005),(1615,139103388950701),(1616,842269349196808334),(1617,126449676247070),(1619,139104396050608),(1621,12986944725439192760337),(1622,1139547611231781052),(1623,869297544567840928),(1624,869297544567799968),(1625,124258371461295),(1626,869297543829495962),(1627,1892581),(1628,102816753770665),(1631,1040455770549117063),(1633,108202698242195238399959087),(1634,549912921612689062071761653171611609776142),(1635,95119232442398),(1636,12483190814),(1638,102264246001680),(1640,134702725259445),(1643,1094478076094898349),(1644,1139516821147680944),(1646,1121528814205984944),(1649,16175112368),(1650,6510092321),(1651,9335174003719671251113),(1652,8523413676186255278230),(1653,139104597450940),(1656,1135033558256771143),(1657,131951865233441),(1660,614091105974070521880817033383),(1661,101167351849095),(1662,1121528810715816081),(1665,9150666051479267508390),(1666,106389051186294267465375761),(1669,12483190808),(1670,842269348726972551),(1671,139104932995265),(1674,7121271967153038532638),(1675,15680196381248863199246),(1676,1135039062660710570),(1677,842274297670353043),(1678,8412584591307564245134),(1679,1116991675178483832),(1680,103366643810479),(1681,74051171000359422397972512),(1682,96768768712870),(1683,68915893012529460567990440),(1684,138554572169328),(1686,1085495068780265643),(1687,9150454359204419666040),(1689,8929093430319905046642),(1692,1121529912039489715),(1693,124806650757288),(1695,8412557571359201657000),(1696,22951780374),(1699,1085494517749383337),(1700,1121502422705234089),(1701,1237131),(1702,1121515067961442473),(1704,1094478076094898346),(1705,1094477526137757831),(1706,68915671629080378624761991),(1707,133605830910133),(1708,8523422707025748263080),(1709,102815746203699),(1710,37783396393906147640672288),(1713,824254950485975175),(1714,75263602093209058765250726),(1718,842273747645841542),(1720,1040432681274720431),(1721,69823878640316744065187990),(1722,1094501715326345350),(1723,1022438075786420378),(1725,842269899086971035),(1726,96722588789153246367678496),(1728,98967590600782),(1729,1035927975088218151),(1731,10552573540341209940000),(1732,837768498281513075),(1739,139103053291664),(1740,98967590600800),(1741,12482723863),(1743,138546787590233),(1744,1035894441594265655),(1745,1089937637928017975),(1747,9150620988537844391975),(1748,279803768724178316658479456278),(1749,12322780866295170981919),(1750,11437373169657520111647),(1753,102816082411559),(1754,11806425149670160719904),(1756,11806208974138932191257),(1757,8855473062466562695215),(1758,16711983320),(1761,23878056036510077672480790),(1764,1099011913835569335),(1766,1035907086716551249),(1767,124257364713626),(1771,122408351372412926619615298),(1772,11806461196059701379097),(1776,74962256293718159898493070),(1780,9187564043223696793773),(1784,1121530463808970936),(1785,1292624905967648790),(1786,869295894897729693),(1788,15680241426590918516753),(1789,1139547611231740086),(1790,1396207697397170198),(1791,10552181672741024563231),(1794,1121529912375124149),(1795,136355683713113),(1797,1121523314097250473),(1798,1139543212379472041),(1799,1693488165703065656),(1800,864744460742484032),(1801,9335137994166387581104),(1802,26296534923593984359268377),(1803,106115422871725),(1804,15237276345301798739990),(1805,9335174032305966874710),(1806,1139547611097522352),(1808,139104395952245),(1809,1139547611231649980),(1810,1085495067505139857),(1811,1121528812326428817),(1813,299615645461932311582263738393),(1815,842269349196734606),(1816,463043377573595008880301309966),(1817,102814740168782),(1818,9187564045974153863337),(1819,1089956879381307423),(1820,8707655931444491026493),(1821,138554572750960),(1824,1116991675178483801),(1825,126456320385126),(1826,127008761127081),(1827,131953878524016),(1828,113643491624268673533354039),(1829,279803768724178326555963293728),(1832,136351925076083),(1833,1080962878159519856),(1836,9003105606937009922230),(1837,9187523502581048852648),(1838,9335174031760842088676),(1840,93698687838172068329078806),(1842,1121496924475957398),(1844,111612981035178),(1845,12886179873),(1846,105565599457344),(1847,105565599539264),(1848,1026919682966642856),(1850,105565397712943),(1851,10551803340134145040398),(1853,9335137993614752719025),(1856,102258474082319),(1861,120960373178443),(1862,1080963428250927248),(1864,1135009372759752872),(1866,16913416378),(1867,16912957536),(1868,7084207325725359808569),(1870,1139547611298496696),(1872,105559626096671),(1874,126456722677824),(1878,76473708765689471380701358),(1879,12483190862),(1881,76471457997153916479946886),(1885,73148904205551995882192912),(1887,1085468127255675049),(1888,1135033562417520711),(1889,9298023790046486437952),(1890,133605830647955),(1891,1026940026213728456),(1896,96218677297201),(1899,1080930438539059255),(1900,837755296960430113),(1901,136352328237113),(1902,138551350526011),(1903,1121502422235349149),(1905,1134975282328117279),(1906,138546787393569),(1907,86441775126610894857117713),(1908,571996609764109550677863374870),(1910,9187564030578843320350),(1912,7121235940555579719776),(1913,75262753488934623635546208),(1916,1572897),(1917,16926990787607296603275286),(1918,139104395796656),(1919,131947905556510),(1920,7305586271207541497895),(1921,106689880549023540245159958),(1923,8486322008206566809616),(1925,12359755408787904864270),(1926,86441110935733452277014553),(1928,10551893430268634284049),(1929,837722860897443871),(1932,195611453197918226425913270297),(1934,76473745663680668939722921),(1935,1121528814205796521),(1937,68915671624572380950904982),(1939,564557182022306435738145906703),(1940,96768432914478),(1941,53497882315201062444982294),(1943,6714966154390892969998),(1944,69519949702081959495467022),(1946,10551893412126692392977),(1950,1121528813870252205),(1951,1121528813869990061),(1952,1089933788496273439),(1953,8929043853335708835897),(1955,1089933789570539601),(1956,106394400863691529234612256),(1958,1139544860908789941),(1959,1139547609688113333),(1961,1139543208419590174),(1963,1080925487582617655),(1964,8929070911222122463402),(1965,1121530462198112440),(1966,86441406191734919298015257),(1967,46848790428935384109146126)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2048960 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17446028ec70b6d 0x3c23c87f68093 0x3439e80091a76 0x26ac51640498092) (w 0xc743ec40b396e6 0x172454b40b58eee 0x46e56f8002816f 0x100a090c2cb0545)) (q (w 0x20c79441378632 0x1264022413980e2 0x6461438d46808b 0x31ac3ae84910005) (w 0x29f20d5c0711056 0x5ca0d7c0110706 0x6fc00941d7816e 0x1f540ab87b283b3))) (q (q (w 0x6cc360865283df 0x11ac15f803501ce 0x33432c81090216 0x12640a68b590cda) (w 0x6432c810a806b 0x2eb40a680350cda 0xd6188849901e6 0x13aa066c2d91e99)) (q (w 0x281c4b385890c26 0x39e1cc86b50d6e 0x165c2cc85930aad 0x227c17887948367) (w 0x202116c7b710ae 0x96e1a6834f0552 0x264c4bf85a70909 0x375c30b8cc4850f)))) (q (q (q (w 0x36f416b81728547 0x2de71189b7016e 0x340a15ac4f31d89 0x345c33742c399d2) (w 0xb5e79a843900ea 0xb760388db31085 0x24dc00e80430c6d 0x25340a480bf05d6)) (q (w 0x1cdc493865d0d4e 0x21bc2df8c5b0bda 0x216c276842f12a6 0x3cc10784a50fd2) (w 0xbac49b82dc860f 0x3cc49386a7129a 0x148418384d285bb 0x1be439b84ed0bde))) (q (q (w 0x20ac43684a505ba 0xb763c1820f1db6 0x21bc183c95309a5 0x288c2f785bf0a42) (w 0xc3621784a50e6e 0x1e418fc3db08e1 0x42c08482eb003a 0x1974353894d0292)) (q (w 0x13a4203830d124e 0x1fa442d886309da 0x76079820f094a 0x288c2e080f90d31) (w 0x23d44a680bf05d2 0x1bc4493865d0d4e 0xb74001801d0df2 0x1fa442d820f01e6))))) (q (q (q (q (w 0x20ac4368783094a 0xc0c146401d9db6 0x313c42f40f983ea 0x83e0a5866f12da) (w 0x1e0a146c7170f05 0x1f140388e1113da 0xac6468ea510be 0xa677c88610052)) (q (w 0xb76029811d0fd5 0x9f442181f51db9 0x22421784d3024a 0x14c10787eb011e) (w 0x21843e28071021a 0xa32029c02910ba 0x141c75288610226 0x14842178306841f))) (q (q (w 0x1c144b6850b189e 0x1b1c336866f030e 0x21bc34e86770e62 0x3a9442e87e910b6) (w 0x1bb417941878a0e 0x182146c8610cd2 0x203c0a6882b01da 0x61c266828c85e7)) (q (w 0x14c107884305e6 0x167c03887a31cd6 0x1d72029c8610f8a 0x10e426985211c4a) (w 0x13146278419085e 0x19bc1468c8512da 0xbcc4b0837106ea 0x167c0388843023e)))) (q (q (q (w 0x2184014885b10c6 0x47e2838ea510ba 0xc0c21780c5133d 0x115c2ec8c8510d2) (w 0x21b426c8a670926 0xccc302802510de 0x216c2cf8071023e 0x217443087c50fd2)) (q (w 0x14c16e85071d4a 0x3b72029cef90052 0x210c4e88c850ae2 0xb5415982430376) (w 0x2a8c2dd8c8b011e 0x13cc51a87eb08be 0x217c014805310ce 0x14e15e80b68053))) (q (q (w 0x339a047c3691815 0xf84047873d1e3a 0x172423d40b78b92 0x61e2498482823f) (w 0x83e3b680730fa9 0x22644638b691149 0xe541288e388487 0x11dc3ef428d8732)) (q (w 0xb765e483308567 0x2ffa179c3c1019d 0x1562183cbdf1842 0x71c6f0430d8ada) (w 0x72416141c7987a 0x14640f68d028587 0xda64b4893286cf 0x31021b8c3231a31)))))) (q (q (q (q (q (w 0x22921c4c9171a76 0x90434041338266 0x23c27a424180e2 0xe0413d8d1d00aa) (w 0x18d44554055840e 0xdc21d9c8330f16 0x7cc4724371840e 0x1e4c0bd80f3196a)) (q (w 0x4441e882304c2 0x5443b780db0fae 0xdb41a28b3084c3 0xe7c66c889d13f2) (w 0x19a418086ed186e 0x4441e82d3154a 0x2234163876f00e6 0x1f5c008883d138a))) (q (q (w 0xa9c14b88a902a2 0x98641182611196 0x34cc163c1ad0b85 0x1a841d082ed06de) (w 0xb4c18088d10cda 0x20f40798bad0622 0x22340ad87930022 0x208c3b7807304c2)) (q (w 0x22a20adc7d7052e 0x9864468083129a 0x3cc17486a50c8e 0xbb466c82c6876b) (w 0x19b44fc86a1050a 0xc444688261167a 0x1e4c07983b50602 0x208c06d82a702b6)))) (q (q (q (w 0x1f5c14b8011107a 0xa64041888c82b7 0x944008840d03e6 0x3cc1d08151073e) (w 0xd8c3eb883d1046 0x440ad82b7059e 0xb1e2498c5a84c3 0x3c02130c2610f25)) (q (w 0x370c05080ad0782 0x5ec12887930e2e 0x2cb4046888d1152 0x32c41cf8151113a) (w 0xb3c1b187d71046 0x434008815b056e 0x9840e581230692 0x25c4188899682b7))) (q (q (w 0x18c43ab41cb81e6 0x3cc446889d1152 0x9863c98011107a 0x11bc220843d0789) (w 0x288c27484ed0212 0x1f5a1dac311094a 0x98641188cb04c2 0x38da1e2c6330101)) (q (w 0x9841e4c7d7190e 0xc643eb426182b6 0x13a437c889d124e 0x133458a88d287b7) (w 0x22a44ec83db0986 0x56c1e482610f26 0x321c3da888d1046 0xb8c315415b82b6))))) (q (q (q (q (w 0x10bc5c4864c84c3 0x12943ab84ed1196 0x3a5401286ed11a2 0x3cc0af894d0cd2) (w 0x1e4c0418011107a 0x22a4411815b0fae 0x1604130415b911a 0x98626c838302f2)) (q (w 0x24cc35b89671e91 0x21ac18e81751046 0x290a171c4a502b6 0x357446985691576) (w 0x33ac46943c98986 0x2ecc2de83550c22 0xb8c46583c90f3a 0x1e4c0ba831d094a))) (q (q (w 0x1f5a171c15b10d6 0x208c446889d1eba 0x1be4493815b10d6 0x56c435817509d2) (w 0x2c421edc79313b2 0x2df45b989f90916 0x234c2908967176e 0x24cc07386450d6e)) (q (w 0x208c0ad886b04be 0x3d46e143df886e 0x4c0d387d7113a 0x208c12f83df0602) (w 0x130c0ad886b02ea 0x2ac21efc88d004a 0x147421781a71e56 0x1bb41e0853309da)))) (q (q (q (w 0x3ac33489ed118a 0x125407a8f5d0106 0xf7c465889d0fae 0x21ac0ba8823111a) (w 0x387446243df82b6 0xc5c0d688d304a2 0x20c4c483c30546 0x1f5c446889d00d6)) (q (w 0x208c45b887b1002 0xf7c41e830902ea 0xf6c0ad886b0f26 0x1822151c2e311a2) (w 0x39c204849d0946 0x21ec21b8ac516e6 0x21ac12f8175116e 0x259c446882302b6))) (q (q (w 0x2b7c35a86b7140e 0x20f418482a31196 0xf6c012833307be 0x5d441182e311a2) (w 0x22a40ad886b0f26 0x9440f9829881cf 0x121a0adc1f51476 0x13e20bac3c70926)) (q (w 0x215207cc0f904ca 0xe5c435426597fe 0xb401387128547 0xb618882ea804f) (w 0x81c6498ab70bf5 0x94413d82a285c7 0x32e24c80ca8547 0x84a1edc207156d))))))) (q (q (q (q (q (q (w 0x384c521421386e6 0xa8e15180e687bf 0x15541fb86d50fad 0x251c29b807109ea) (w 0x87c2c943e781ce 0xf9c46d89f9193e 0xd444d4888d16da 0x329c0fa8efd085e)) (q (w 0x942b480e71172 0x1ed4326897487cf 0x2db426184d91152 0x9c413b886b13f2) (w 0xf9c128827b04fa 0x1814469833301ce 0x1ed47a3897487e3 0x234c26184d91152))) (q (q (w 0x21ac1f888cb0c0a 0x10cc7a186ca8807 0x9446880e7070a 0x4c406080e48813) (w 0x314c252821b0caa 0x259c5798b7309f6 0x131c35886b70cce 0x25d41cb87430682)) (q (w 0x1aa420487b513e6 0x232c45b887b0bce 0x234c15d886b07e2 0xccc01288d10c0a) (w 0x10dc45440c19152 0xfc4465888d0182 0x18b2060c25113f2 0x30411282290806)))) (q (q (q (w 0x306128860511a6 0xc2c072c4331079 0x9446880e703b6 0x2a3a0edc8cb0666) (w 0xe5c35b89671c0e 0x232c45481db06aa 0x9d43b7886b04a2 0x234c199802501ce)) (q (w 0x30606083f10c0a 0x23443208da31211 0x20f431585bd0bae 0x9b44fc837d0022) (w 0x111430288d304e6 0xe3c63783f11196 0x1f5a0edc0e70182 0x1be4493888d1232))) (q (q (w 0x22a40ed84c3042a 0xe3c63783f11196 0x2342060c0e70182 0xccc01241db804a) (w 0x223422788a8842b 0x232c462821511a2 0x39c072879307e2 0x39c219869a81cb)) (q (w 0x9340e280e4842b 0x52c3708071107a 0x3d22060c0c101ce 0x19a437680251c0e) (w 0xfc446588a90182 0x81c060c89d10aa 0x232a072c0e703e6 0xfdc03881b318c6))))) (q (q (q (q (w 0x282c52582250456 0x67c1918b6709ea 0x84c183421b81ce 0x9146bd80391a4e) (w 0xd5407388b90546 0x23441ed85fc8427 0x2514245849313f2 0xaee073843716e6)) (q (w 0x12c40288df11661 0xd2c1ed827d0246 0x84c4fc8d21069e 0x22e415d88cb048a) (w 0x27e2028c88d01ce 0x84e0738c93192a 0x17fc09c858f1195 0xfdc24587fb0dea))) (q (q (w 0x157405288d115da 0x231427a8175078e 0x1bb410d821300a2 0x19a44c6896d0d5e) (w 0x524446866d0cde 0x39c2198215107a 0x14644e80e51152 0x76e5b9849303b5)) (q (w 0x52c48c80711d75 0xa8c1f3421381ce 0x19a43578e95066e 0x522109c8550426) (w 0x86e37c8927042a 0x223410981db1195 0x144060889d0436 0x532028c8a901ca)))) (q (q (q (w 0x1c412382971be6 0x3061c0820717be 0x102c1fc848d16a5 0x10a427584ed0082) (w 0x193c4b686ed0136 0x1d479a866f0cd2 0xb445ff40418872 0x60442a809b97be)) (q (w 0x232c4fc843713b2 0x1043b7827d04ea 0x20f444e888d0786 0x22dc43d8433042a) (w 0x14408680e70462 0x39612888a91e82 0x434073833904c9 0x10c33241db86aa))) (q (q (w 0x3d040ed80508427 0xb44690421b9152 0x4340738e9517be 0x3944548f4100a2) (w 0xa6e14d885484cb 0x21aa151c373070a 0x1ed470a864d04c2 0x2154089833d0302)) (q (w 0x2274446863117fe 0x39c1188433107a 0x22a47a08051021a 0x99415181818f26) (w 0x22a47a080510436 0x253403886848437 0x441cf883d03c6 0x602130c0e71172)))))) (q (q (q (q (q (w 0x22a47a0805103b6 0x9414b8bde8303 0x20f40798309148e 0x14408680e7080a) (w 0x3943c988a91e82 0xba20edc21b13f2 0x259c465883d076a 0x8544bf88f50cb2)) (q (w 0x1acc35b83c90866 0x2ecc18e84a50d5e 0x21ec0ed88d11bb2 0x22a47a080e7116e) (w 0x9960c083550f26 0x21ac1b783830535 0x3d04028818104ca 0x99674a81819152))) (q (q (w 0x316c37c8927026d 0x1ed4446889d0c62 0x22a47a0826506da 0x604469821b13f2) (w 0x1e4c008883d01e6 0x17b430784e884cb 0x19a425288f50dda 0x98418088d10cda)) (q (w 0x39c132839f1a92 0x3943c988a91e82 0x604469821b13f2 0x86e5ff8e9481cb) (w 0x3d04028810d01ce 0x3572130c1811152 0x9965d9831d094a 0x9841aa81db11a2)))) (q (q (q (w 0x60446980e510d6 0x3964548f410f26 0x22340d983ff1195 0x8545058b5707ee) (w 0x6644548f410866 0x1c4115821f044a 0x60607380e51496 0x44c3da89cf0435)) (q (w 0x4340738c7d10aa 0x3944548f4100a2 0x14ac46940e78302 0x8741a788550c0a) (w 0x434072818101ce 0x1464548f4100a2 0xdfc12285371a59 0x1f5a073c27701cb))) (q (q (w 0xdbc690405180a2 0x2ddc00083f88303 0x2d8c36086c9079a 0x126c26582190fe6) (w 0x259c27684eb15e6 0x1ad435b89d5140e 0x13b2000c4370d5e 0x28ba04cc10b0132)) (q (w 0x1b7414441db844a 0x35c46498c84842b 0x219425f824504e2 0x8660e282470022) (w 0x91c6b881db0695 0x148451e41db838a 0xac21d851d0852 0x9bc29883f70eba))))) (q (q (q (q (w 0x7a469f8225066a 0x944389807110ca 0x21a40e2885d048e 0xae00882070432) (w 0x10ec79a89e11289 0x21bc1bc875d1276 0x180c5ff80850e2a 0x33ec07682171646)) (q (w 0x21743e2802b184e 0x219415682af00a2 0x86443481c50e26 0x1faa015c011040e) (w 0x76c06a8d6300b6 0x81c01589a717be 0x352c4d3402b8022 0x3144290824080b7))) (q (q (w 0x4402d87ea83b7 0x2c137808880b7 0xb642db81d48433 0x16c06c8219190a) (w 0x7144f58247192a 0x269c6b880110056 0x3be4488823880b7 0x21b426084c310c2)) (q (w 0x35c46458bcf0aa6 0x71442f81fd01da 0x1f143f580d501b2 0x444d3805b0412) (w 0x2a8c0ea421980e2 0x9340f4817f05b2 0x8243f580d90432 0x714432805b03fa)))) (q (q (q (w 0x35c44d380110056 0xbc64681d480b7 0x71400889a700b6 0x7b40fd402f8056) (w 0x4447e8247197e 0x104c642405b838a 0xa9402d81eb1ce2 0x444328c9109e6)) (q (w 0xac0ea802f038a 0x1162015c0111022 0xbe6b888fd054a 0x218477c84950ead) (w 0x52202dc7c50f06 0x323402840d9874a 0x1e2a0fdc3c103ab 0x3b7c3c6420999ca))) (q (q (w 0x20ba10cc4470b02 0x223a10dc75900ea 0x23a115c77100ea 0x9cc1368047040e) (w 0xa545ff408f8302 0x32bc13c836f14b6 0x11c1ed8273008e 0x81c7ac418184e6)) (q (w 0x23c0c0839f0022 0x7e40ca418186de 0x23e008808f0302 0x60600882010329) (w 0x254410e85c91891 0x29f20fcc36f0022 0x441d083a30592 0x312210ec19f06de)))))))) (q (q (q (q (q (q (q (w 0x445558e23051e 0x9fc14a819906de 0x8740478cd9103a 0x7e60c081f9150e) (w 0x67c19785c90ac1 0x440c081f90332 0x31142a780b68303 0x26cc0088cad1bf6)) (q (w 0x2de687818106de 0x11c67382851b2d 0x445b380810302 0x7e61b789b3016e) (w 0xb3c23d421d8bae 0x3a20fcc21d03f2 0xb7a068c48101a2 0xa140bd40e98652))) (q (q (w 0x344074804719ce 0xd341a583c5026a 0xdbc4d9821d03f2 0x48c0bd40d18302) (w 0x2d9c4d98081069a 0xa141b780b70022 0x3445db804719ce 0xd242a840818302)) (q (w 0x2edc5b3808101be 0x4405b80d11556 0x285c552408186de 0xf543b540d18532) (w 0x1cc3a687711e0e 0x6b46d040e9841e 0x3a44fe80d11b4e 0x1f641eb87d281a3)))) (q (q (q (w 0x4d63bb87c10faa 0x6b435083011b59 0x9446dd866d073e 0x4d407480d1029a) (w 0x1a8473040d18022 0x534330866d03e6 0x12c452d40e9835a 0x29f40fcc2d91432)) (q (w 0xdbc00883a1041f 0xcc719421d8102 0x252c57580830782 0xd341a5810d03e6) (w 0x1e1c6c183d48473 0x222c4178889111e 0x90404182988483 0x30142588c2f03e6))) (q (q (w 0x4d41b78239054e 0xaa41f042398022 0xc11c82458ba2 0x23405080ad00d6) (w 0x7e466c82511d1a 0x4400d819b039a 0x20410e8151091e 0x148c1d941cd811e)) (q (w 0x22ac61f88a5114e 0x2a94041824083f3 0x344142839f0602 0x902068c011026a) (w 0xa5c068883b0eae 0x8740a8848f06de 0x7e40c081cd008e 0x23c001813500d6))))) (q (q (q (q (w 0x346008801b0102 0x2bac120875708f9 0x4d4068834d021a 0x544247836f00d6) (w 0x23c00181f9043a 0x346008801b0102 0x220a09ac01100d5 0x1a945748487078e)) (q (w 0x20cc3c5831105d6 0xc4558c3f114a 0x4400d8081091e 0x13a20e6c135011e) (w 0x1a94087896718a6 0x1e9c29382eb1df6 0x5e431a831100fa 0x21c43f6888501d2))) (q (q (w 0x360c3b08889111e 0xc0a8836f0f92 0x6c040848f043a 0x73409a808f0022) (w 0x259c04c823a83f3 0x1a8c352868f0cb6 0x3a47a9831105d6 0x24c2764099835a)) (q (w 0x1a9432d89670216 0x1cc7a9831105d6 0x27b2049c1ad0132 0x1f4c4638073006a) (w 0x2440bd812b0126 0x5440c0836f03f2 0x123c10e80d10006 0x23c008801b0102)))) (q (q (q (w 0xf6201ac1cd026a 0x1ce1b788c70622 0x3c3417583111ea5 0x121c37389270d4e) (w 0xd403981ad078e 0x34400181510302 0x6c040848f043a 0x73409a808f0022)) (q (w 0x1ddc4fd80e8806b 0x5441b780350f1e 0x4d4047821d0006 0x1f04075882e806b) (w 0x23c00d848f0006 0x20e43bf8081039a 0x2aca01ac011006a 0x972039c3c70872))) (q (q (w 0x2461d08a7d09b6 0x20ca049c011105d 0x20ca04cc41f09da 0x25b437680991656) (w 0x3cd44f6866f0cd2 0x2f6c0a8806b0f82 0x1dc3bf80810036 0x24c0478011101a)) (q (w 0xdbc00887590122 0x14845c840918102 0x20ec2af854f0e36 0x9440f48c931792) (w 0xe8c53e8b870602 0x2f6c01a836f0742 0x44040883f0036 0x11a04cc091011e)))))) (q (q (q (q (q (w 0xe7c21784db0322 0x20ec376828b09da 0x1f0416987570cd2 0x2640a8883300d6) (w 0x2f6c40680930122 0x23c1b780110036 0x24601a80810302 0x1b843bb83dd0fb1)) (q (w 0xba414b834d021a 0x121c37389270d4e 0xf3c2a7851b0782 0x7b464880511eb2) (w 0xa141cf830103c6 0x132049c01106de 0x3bec352877712ce 0x69c1b3404d85d6))) (q (q (w 0x296c2a784c3009a 0xb646498bc9021a 0x11c0a883011432 0x1e1c31a888e809b) (w 0xa642b28083034e 0xcfa04cc1f30a9e 0x94404c834f0962 0x9141b7804d19b2)) (q (w 0x152c2908003008e 0x544247806b0126 0x60404080350122 0x266008801b011e) (w 0x26431482d512a9 0x123c0358093008e 0x4400d809102a2 0xd41b781810102)))) (q (q (q (w 0xf041fa89a88133 0xb541a6810d15d6 0x4400d8aab0c52 0x2e42068c36f1366) (w 0x23c00886630a9e 0xcc0c7851a8257 0x1a842d482ed034e 0x2bac33683c11532)) (q (w 0x43409381250292 0x4400d80d10256 0x144254848f0122 0x6040408047048a) (w 0x2840468099006a 0x13466c80ad015e 0x544247806b0126 0x6c04080350122))) (q (q (w 0x1bb2019c1810022 0x3bfc48484ed050e 0x1ddc3ec87cd0622 0x11c12280510066) (w 0x544247806b0126 0x6c04080350122 0xe7a019c1810022 0x11c019828b09b6)) (q (w 0x6c247806b0126 0x44040818106de 0xce0a88091006a 0xce019808100cd) (w 0xe840408011041d 0x231a019c36f0066 0x20fc44780b118e2 0x1360b38128806b))))) (q (q (q (q (w 0x64a033c5bb00a1 0x2e3419d40818382 0x2464ad8050811b 0x309c68f82250a61) (w 0x25b40ed4093820a 0x3b40a6866f140e 0xa84466843b0126 0x71400288bd00de)) (q (w 0x1dc40b0825100e2 0x8c401587d9010a 0x24e080889e80df 0x1dc443688cd0836) (w 0x91c0428c7508b2 0xd4c583888f049e 0x2fb43ec834f06aa 0x216542883f117a))) (q (q (w 0x24e049899b1e69 0xd4c14b888f02c2 0x1dc40d3883f0fb2 0x140e881e104d2) (w 0x24a04cc085150a 0x21b41b687b702aa 0x78413487710132 0x1f6404281a703a2)) (q (w 0x2a1441f834f111e 0x2160028353052e 0x31cc69781b9048d 0x3b6c4c14093917a) (w 0x1e54079809310da 0x2fb441f87d906aa 0xd4c14b8a85069e 0x2161a98085127a)))) (q (q (q (w 0x10ec3a1855f0aad 0x1c84043877102c2 0x12fc76888cd0fb2 0xd8c00881c310da) (w 0x13d444788bd06aa 0x24e1a78007010a 0x40404cc2750181 0x29343ec8089113e)) (q (w 0x347c43688ab02e2 0x2fcc0ca86630f6e 0x20fc15380850eaa 0x2b1c04986fb055a) (w 0x2161a9808509ea 0x2fb41a783771a3d 0x21427987548127 0x328468f40a1840e))) (q (q (w 0x2b61038bed149a 0x24c68f80a10735 0xd8a049c20717da 0x22409f8027184e) (w 0x3254056834f06a6 0x9d40dd81eb1922 0x81c0498085182a 0x28403781068143)) (q (w 0x30540dd81eb1922 0x2141a980ad0126 0x142037c207111e 0xf0c6294085960e) (w 0x24e03f8145021e 0x210a050cb8310bd 0x44c3ae84d305ce 0x28457582d71566))))))) (q (q (q (q (q (q (w 0x1e8c42e8ea50052 0x39ac3e2886110be 0x39d401588670006 0x218442f8e110143) (w 0x2be33d885e815b 0x2bac1e088ff1d49 0x251c52688430226 0x94402040b190be)) (q (w 0x189c572824b0eba 0x2eec64284d303fa 0x2174432886310b6 0x44c04d88428083) (w 0x174c1df409b821a 0x134c22982571546 0x2b9454c875d1d4a 0x10404d86fd15d6))) (q (q (w 0xf0c01488650162 0x56a060c85f10ba 0x13b42798ec3085e 0x3ac376886709d2) (w 0x1d5c3c1866910d2 0x3040018c6b05a6 0x20ac08080af10ba 0x1f147358861015a)) (q (w 0x219a056c85f0f46 0x21a4075856b172a 0x1f1400187570f06 0x2be42e886110be) (w 0x1d74269827d166d 0x10404d86fd15ca 0x21741e180af0162 0x20ac080802907f6)))) (q (q (q (w 0x2b442f87a30142 0x384473587c510c2 0x47a020c85f10c2 0x26e05b8411065a) (w 0x1be412689271bfd 0x4043ab8b730006 0x2b610487828143 0x8640af892d1a29)) (q (w 0x206c07e82b9088e 0x9bc61540af82a2 0x1c8c53640b184ea 0x23cc37387370ab6) (w 0x349205bc051055e 0x25cc79a40c184e2 0x274402840d18872 0x43e30187da820f))) (q (q (w 0x14208fc0330049 0x17340284129854a 0x4d62da80508257 0x14209fc5b300a1) (w 0x13cc02841458b6e 0x56e49e805082ab 0x1420b0c59f056d 0x173c02841818b92)) (q (w 0x6e622e8050832b 0x1420e6c45f00a1 0x172c02841d1855e 0x7ae158805083b7) (w 0x13d20fcc67100a1 0x2a7c02841fd8b3e 0x8665998050841f 0x14210ec49700a1))))) (q (q (q (q (w 0x304c02842398e82 0x9163f180508483 0x142125c59f1245 0x167c5df424f972e) (w 0x9864a0805084bb 0x142134cc2500a1 0xec4028426d95de 0x9ce2cf84f884df)) (q (w 0x14213acd5300a1 0x354402842779586 0xa1659f805084ff 0x176a144ccad00a1) (w 0x3724028428f8b3e 0xa665e58050852b 0x14214dcb3500a1 0x209402842a199ae))) (q (q (w 0xa964db80508547 0x142106c20d00a1 0x37ec02842a7965e 0xabe5f080508553) (w 0xbba158c97700a1 0x167c5b342b78b3e 0xb2672c80508577 0x142167cd7500a1)) (q (w 0x167c74a42d19546 0x8862cf822085ab 0x14216fc99900a1 0x167c75642e78942) (w 0xbd62cf82f485df 0x142183c59f1c0d 0x3c74028432f9a72 0xcfe5428050866f)))) (q (q (q (w 0x1421a0ce0500a1 0x324402843499aae 0xd4e2cf83ce869b 0x1421b1cbc700a1) (w 0x184028406980d2 0x16602c805080c3 0x14212cc25900a1 0xaf40284367937e)) (q (w 0x5ce0b98050857b 0x1420ebc1d700a1 0x115c028405d80ba 0x96e12d805086df) (w 0x1421bcc45b00a1 0x167c23f40498092 0xc96192805086fb 0x14201bc03700a1))) (q (q (w 0xa402842b5856a 0x3e62cf80f88053 0x142029c05300a1 0x167c06f437f904e) (w 0xbe017805081bf 0x142182c30500a1 0x26c02840418082 0x26e539875c80a3)) (q (w 0x2b420cdc19b0719 0xb2c0014383886e 0xc6424a890e870b 0xe3e0aa8370871b) (w 0x5e60bc836d04b5 0x2cec28b84390135 0x14b204dc49307ca 0x148404d8861135a)))))) (q (q (q (q (q (w 0x10e401a409b8b2a 0x26c4558771111e 0x26e5c6825114a6 0xf9201ac1550069) (w 0x90a12dc93b009e 0x1adc638896702aa 0x1d94441828d00ee 0xd412d8861135a)) (q (w 0x16f400d809b085e 0x89c49d80030c52 0xa041388e71044a 0xb845c682510506) (w 0x130c2bb8199033e 0xd60d089a909b2 0x6640cf8e711475 0x6844d48efd0342))) (q (q (w 0x89411e4035806a 0x41c2bb80350c5a 0x15dc01a862d043e 0x14f45d4859c806b) (w 0xa2426a82250e0e 0x68401a82bd0302 0x27c01240358aee 0x396a03bc03503fa)) (q (w 0xb8403b86d111c2 0x6844d4853d0332 0x1de01a82210aee 0x1de03b8a630049) (w 0xddc0fe8b4505dd 0x26e01a807704e6 0x26c2bb821f0365 0xd403b8273044a)))) (q (q (q (w 0x4040a1857c8137 0xe1c1bb835502de 0x8940d083df0b7a 0x26c001807704e6) (w 0xb8400d80350442 0x181c76c88428137 0xddc1c3804f0136 0xd4110807704e6)) (q (w 0x67c1bb828e806b 0x1de5c58b84809f 0x329c6758e7b0715 0x50e40d87cc8137) (w 0x136401e416f807a 0xf426c8142807b 0x31c2348a2c807b 0xefa063c993086e))) (q (q (w 0x1ba42b4821d00ee 0x18644b1407782aa 0x50e2b4829b0302 0xf1c41c8077053d) (w 0x233a0d9c01b106e 0x10bc63f89db047e 0x89e73a802a8443 0x3562011c0230ec9)) (q (w 0x32dc1938321179e 0x125440c85fc847b 0xc2c1ca423f8916 0x31c404187d08487) (w 0xc21b86cf04be 0x221c1368679106e 0x34c05d8277014a 0x140428283b709fe))))) (q (q (q (q (w 0x68c0ce8c850a06 0x2ee45a88a30342 0x14040ce84ff1721 0x1ebc0b88e4a84b7) (w 0x262c1aa841d0986 0x68c0ce8c851366 0x97c44388a30342 0x13fc19980a50006)) (q (w 0x68c0ce8c850a06 0x2ee05d88b50342 0x9b4367822f0165 0x19e47208453110e) (w 0x2ec012837d0c36 0x68c0ce8501076e 0x2ee45a88a30342 0x34c23284af1485))) (q (q (w 0x14140ce84ff0346 0x12e423241718342 0x13fc05d81710c36 0x186a05dc1a3033a) (w 0x36240d18367029e 0x68405d8011008e 0x1832023c19d0346 0xf1c21b872f0c1e)) (q (w 0x390412d88870d9e 0xcbc05288bd0cf2 0x34c1b3861b08a6 0x2ec008850309fe) (w 0x6840ce80471016 0x68c74888b50346 0x11e02381a1033a 0x1654671828b0899)))) (q (q (q (w 0x140c28083bb076e 0x11e45180bb008e 0x1f1205dcd9f11a9 0x3c4c3e1401d803a) (w 0x11cc14b813481a7 0x53e0d383c10a2a 0x26a20b8c047077d 0x11c007419d808e)) (q (w 0x36023800c801f 0x2a22004c0470011 0x11c39e41a1808e 0x8be0238c788347) (w 0x33e212dc0471a7d 0x11c6aa426d808e 0x9ce02389fe84e3 0x28fa13bc0471ae5))) (q (q (w 0x11c5094281808e 0xa260238c468507 0x5fa145c047068d 0x11c5cc417f808e) (w 0xa6e0238e5c851b 0x3c9a177c0471501 0x11c1ab432f808e 0xd5e0238f22868f)) (q (w 0xe21b3c0471855 0x11c0bb4039808e 0xdb6023891682ef 0x5ca1bec047097d) (w 0x11c0eb4173808e 0x126023804883af 0xe221a8c04706a1 0x11c02a4387808e))))))))) (q (q (q (q (q (q (q (q (w 0xe2602383de80ab 0xba058c0470161 0x11c0bc402f808e 0x1de023807682f3) (w 0xb2023c0470285 0x16f40a2402d81ee 0x55c0808b188287 0x30fc1848f1882af)) (q (w 0x1e2c44188610f9a 0x42a1c5cef91066 0xc7e2038109063e 0x196c35b82350731) (w 0x1e403e8309063e 0x217443888850fda 0x3cc786894d0292 0x13a4276897f0cd2))) (q (q (w 0xc84138801280f3 0x4046a0407d833e 0x12543c2423590e6 0xe7e07b87848737) (w 0x9ec79f8a0f1be9 0x3b9c4f084268743 0xea41d380750872 0xe962a78e448747)) (q (w 0x8bc29b8aaf182a 0x1d7c031873906f6 0x9ec3c283a10746 0x3482031c87105c2) (w 0x264c6a040398072 0xdee0798db90d5e 0xd541ae835110fd 0x39401c884506f6)))) (q (q (q (w 0x21c41d1875f04fa 0x21d43c2806310b6 0x2af41c088448073 0x1b9c3af892704fa) (w 0x105c5de807100ea 0x21cc1d583a70202 0x21c401c87a502b2 0x3c2c3c2403990ea)) (q (w 0xe440980831b56 0xea41d3887510e2 0x9441aa83508073 0x18e18583990486) (w 0x216a01cc0390f8d 0x166c128827b0732 0x13b42f7842f0a42 0x264c35c86ed0e5a))) (q (q (w 0xe9c24984830dce 0x181443f40e58756 0x14843898953108a 0x142c0d38071085e) (w 0xbac216842502b3 0x1b8c353896d1236 0xea41d38d410dce 0x90e01c8877075a)) (q (w 0x10b421281590a21 0xe9c371896d1236 0x90a0acc3ad0752 0x90e4398871073e) (w 0x21c41aecdab0f8d 0x1c2436b83a9074e 0x6b41d383ad0a22 0xe443b82431026))))) (q (q (q (q (w 0xdee18487848487 0x166c1cfc27b10b6 0xe7c60643a18486 0xe7e103803905c2) (w 0x1c1428882e51a81 0xe8421784250da6 0xea41d38159073e 0xe443b8243075a)) (q (w 0xe7e188878485cb 0x1c2436b83a906b9 0xeb440981ad0a22 0xe601c8877074e) (w 0x21c21aec39f10f9 0xb9443840398072 0x941ae40398072 0x1e1201cc0390486))) (q (q (w 0x57c0da424382ba 0x1f1c3c2806b10ea 0xb9640983a9074e 0x21c21aec0cb0f09) (w 0xd72172c2e105ca 0x61a1aec873074e 0xd720c3c3ab074e 0x9443e8b1f136a)) (q (w 0xe443c83ad074e 0x237443a439f90ee 0xea41d386d70743 0xe8e438803910f2) (w 0x1b4c4c682350f8d 0xea43898071085a 0x69c1cf887105ca 0xeb41d187090a22)))) (q (q (q (w 0x9221cfc877074e 0x40412186e706f6 0x23c42d87c7046a 0x180c43f82e510e6) (w 0xb943038845040e 0x27941b68d02811f 0x81c15482a3193a 0xe8211ac155071e)) (q (w 0x25b443883a9074e 0x9443e835d0dc6 0xe443c82e1046a 0xe61cf808f05ca) (w 0xe9c21b839b1339 0x21c443983ab0752 0xe6c241408f90ea 0x23e0478878846b))) (q (q (w 0x204c3c280f50369 0x6d643883a9074e 0x8d2121c15512b1 0xe9c121887702b2) (w 0x5940da88710756 0xe4416801110b6 0x21cc3e3808f10ea 0x21dc0ac8870846b)) (q (w 0x23c0728301005e 0x1f1c439818702ca 0x20b4008885b10ea 0x59443981b50072) (w 0x20b4008885b0f8e 0x21f2017c8750072 0x3502017c02f046a 0x23e43b887102b2)))))) (q (q (q (q (q (w 0x2374369898d1a81 0xe9c438808f10f2 0xd5a047c8750752 0x181c42282070646) (w 0x3b40178039105a 0x23e01781fd011e 0x1f1c0b281b510e5 0xe4416801110b6)) (q (w 0x23e04780e590ea 0x249c1cc844b0299 0x301c3af41598d72 0x237421c807110f2) (w 0xea41d38425085a 0x1fec5848396830f 0x1b6403882510d72 0x81c0c38713048e))) (q (q (w 0x5941d483a7038a 0x21d4008885b0f8e 0x181c422808f10e2 0x39401c882d005e) (w 0x2e3c0928188805f 0x12a01cc1c3158e 0x10dc0ff81751736 0x2ba43968bdd060e)) (q (w 0x143c38488e30dae 0x39440108523078e 0x1f9c0128eaf017a 0x69c0e180390fca) (w 0x141c0fe8ac70c0e 0x168c59d404b805e 0x33240b2808f8166 0x210c5ee8307086e)))) (q (q (q (w 0x394429186070022 0x2ce7578021004a 0x23e21b8523011d 0x3965638e33171d) (w 0x3274072802706ad 0x61e103857f06e2 0x2e3c7358f5f0f99 0xa444498087078e)) (q (w 0x9440c382c5086e 0x91c2af83f700e2 0x294659871317e6 0x12c059820706e2) (w 0x141c0fe857f158e 0xcc430404b8022 0x18fc10a4087915a 0x1d7460384d28167))) (q (q (w 0x219c64780731566 0x22c434418790ba 0xc0476d825110ce 0x370c24a84ab00b6) (w 0x218442e885f1312 0x20ac3c180f31df2 0x16e0d380031cea 0x22e01780ef01e1)) (q (w 0x1c409c8bed0161 0x3be0de80088163 0x3c63c388151101 0x281c0258dcd0b11) (w 0x1c4128814b0cde 0x29438982470abe 0x214a09cc1fd040e 0x85c56a41b583ee))))) (q (q (q (q (w 0x1abc17c82fd072e 0x52c47886690602 0x1c4c123807104a2 0x714118802b040e) (w 0x19bc2908df88387 0x33341e08f110a3a 0x7140e18b431d5e 0x7de11886070056)) (q (w 0x7fe0fb804b1c85 0x7f40ff80390271 0x4e630381b503ee 0x9c40582f70695) (w 0x2241c9837d1d7e 0x1c4c56386030272 0x81c12380a50452 0x318c4bc40a58072))) (q (q (w 0x3945c781b5024a 0x25b40528d0d04fa 0x1c41fb814b0cde 0x81c3898cb3048e) (w 0xe656386070072 0x390c303804b0369 0x1c421786d4814b 0x396136824d0b32)) (q (w 0xf1c66680750ff5 0xfdc072802104fa 0x390c052895d0ad2 0xe40128eaf05aa) (w 0x14a4141403983fa 0x2a840738171033a 0x714060856905ea 0x10dc6cd8ae4814b)))) (q (q (q (w 0x6d47578bdd07e6 0x9416a80a50c0e 0x236201cc0390386 0xc6c31c867f0d0e) (w 0x36d411d8211062a 0x1f9412f8c351266 0xcea060ce81109a 0xe5c0d383551542)) (q (w 0x87c18640e58476 0x2db436a8d8907ee 0x38342cc819d085e 0x3941288efd011a) (w 0x1abc06088530ad2 0x52c33786690d1e 0x3abc16a8e511d02 0xb8430380251cda))) (q (q (w 0x141c01c80030022 0x13c1b982828073 0x15a4706835119ba 0x166402282b6809f) (w 0x22b41c6842f1562 0x180c02788a10152 0xd7c07082cc811b 0x119c4bd84cf0626)) (q (w 0x10d457185a30b52 0x242c27480f50862 0x29c44d8791114e 0x1bb4301808d1166) (w 0x57c45640c1805e 0x57453b8f0c81c3 0x39c6ad836481cf 0x169434f40e78106))))))) (q (q (q (q (q (q (w 0x3cc0af879d09d2 0x20c15541398622 0x1c4c1dc415d8466 0x1c435681890fde) (w 0x4e625281388313 0x29346508bed06cd 0x3b5c46641c3840e 0x17e0cc805e83ef)) (q (w 0xbb46d6804302a5 0x249c35386e1101e 0x14ec1a64153805e 0x8460aa8ba483ff) (w 0xbf403542158a7e 0x2eac28e421781da 0x6fe29d8327037e 0xba422982970121))) (q (q (w 0x87e4c9897f090a 0x3592114c155164d 0x66465c820703f2 0xf044a3851c83f3) (w 0x264c407848700e2 0x6ec37c86ed124e 0x55413441bb8202 0x38607087da846b)) (q (w 0x5541a68e0f0269 0xba41758297034e 0x28ea09ac6a111ea 0x1f4077423b8416) (w 0x12f45ff802481df 0x17e02f8335044a 0x3468c827d0111 0xd9c69d8009045e)))) (q (q (q (w 0x360eb81f9040e 0x1d42044c1331131 0x361c02687cd17f6 0x840018c4b1242) (w 0x15a403b88da809b 0x28042498ab88267 0x2da41164225918e 0x1b644ea89270dda)) (q (w 0x8966278224845b 0xf1c08980c515d5 0x1d6c3a9874f0926 0x89403a822b0ed6) (w 0x4442e422f805e 0x2de4080826b105e 0x222c249852315ca 0x22245e08761111e))) (q (q (w 0x59c010822d045e 0x314039422d8522 0x1eec3a884930487 0x8b43e987c90fb2) (w 0xbc14881670042 0x6cc0e281d4845b 0x29406141b38782 0x89421581b305aa)) (q (w 0x275437c8927101e 0x6ce24984ed0dda 0x33342248077045d 0x1bb44ea81b300ea) (w 0x1f4a0d9c49309da 0x1eec3a8892f0486 0xbc24981b31992 0xc0c5b68d808367))))) (q (q (q (q (w 0x896594879883ab 0x1d479a8e771b35 0x1f246828776845f 0x38c09842438f9a) (w 0x2fa404b826304ce 0x19ac333835b02da 0x25e01786690d5e 0x38e430831d1421)) (q (w 0xa5c14e814314d9 0x4441981cb0622 0x1cd4357845301c6 0x1d4089866915c6) (w 0x212c3d584511156 0x9424780ab1106 0x840b3824301ea 0x3a5c5ee807680eb))) (q (q (w 0x1eac0898147114a 0x8407a88831096 0x279c0ea40e38522 0x2484261809710ba) (w 0x22143f688471782 0x2cc4641843f0886 0xa4407184391466 0x841218075085e)) (q (w 0x94247817b02ce 0x25e303892e80eb 0x25c11681b30099 0x1f0c3ec84390c0e) (w 0x2484112822f0f9a 0x1be4376892713aa 0x13601281670042 0x1d43c58cab0f0d)))) (q (q (q (w 0x59c012848f009a 0x5d471081de809b 0x10d421b80210ee2 0x1b0c387802515ca) (w 0x13a42618a5f098e 0x10c447a898d0dda 0x19b43348291086a 0x44c07a82f115ca)) (q (w 0x1d6c3a887670e9e 0x1d943b080230e9a 0xbc0108167009a 0x1fc31e813a8047) (w 0x45c5f4811906b2 0xac6be814d022a 0x1e7c07a8ae5071a 0x1e643d687a10f36))) (q (q (w 0x197449386b90042 0xae01784ed0df2 0xc9c58881e70025 0x38bc248817e809b) (w 0x1c404180030162 0x914173896480eb 0x1c408681c2812f 0x45640786e101c7)) (q (w 0x19a098c4bd055d 0x70437b815b039a 0x554120817f03fe 0x4ee012820b0402) (w 0x8042b884b70ab1 0x6f403e800916fa 0x1f610082ba8013 0x1c5a0a1c27910d1)))))) (q (q (q (q (q (w 0x8c453a414788fa 0x59e06d80d5000e 0x189c3b68f111115 0x1abc3348e7700e2) (w 0xb640f1836d03ba 0x21a417d82ff0602 0x59c001416d8022 0x354086814502da)) (q (w 0x214c3ea80dd01b6 0x21a40f787b3024a 0x494723811d0022 0x59e0928e4681bb) (w 0x11f403d807f0165 0x1b84336898d1116 0x1ff405e889b0202 0x37441d87d5021a))) (q (q (w 0x229a059c02f02ce 0x226c080888b02ea 0x19b44c68025119a 0x49408680b30296) (w 0x37441d88c30faa 0x391c15a811d19e6 0x29c4f640b3824a 0x11f400183e30f22)) (q (w 0x1f5444d813b17be 0x56c0598185010a 0x35da05ec0070016 0x51405e80dd89ee) (w 0x56c0338085049e 0x734059800b000e 0x2f60fb883a810b 0x2f452b88eb0bd9)))) (q (q (q (w 0x226c14b81eb1076 0x9447688cd0faa 0x1e4205ec0850b7a 0x5d44c9872d1462) (w 0x21a208ec8cd0202 0x18b209dc01111be 0xf941aa84c30db6 0x21a40b2813b1302)) (q (w 0x230c08e883b0022 0x16f405e806702aa 0x226c44581cd0166 0x233471d87d5114e) (w 0x19e042802511da 0x246c52b85e50a15 0x5d437386e30d4e 0x11f441d8101023a))) (q (q (w 0xa5c0f584ef1186 0x19c0a2813f05a2 0x21401288cd11da 0x222c44d88a70faa) (w 0x168c2f64067839a 0x25fc574872d18ae 0x23b40fb8a570d4a 0x1f5414b8067119a)) (q (w 0x108405540859136 0x1e44057894d019e 0x259c57486470faa 0xc1c08e46817b) (w 0x3184169825100e2 0x222c03381650732 0x1a943238101114e 0x1f5452b897f0d5e))))) (q (q (q (q (w 0x2f4434411d9136 0x222c52b86a5023a 0x2f644d87d5114e 0x47672380331a51) (w 0x2f408e8f5710d1 0x21614b8067010a 0x21441d8d6d1c8d 0x1e003800b00ce)) (q (w 0x94c33480c108f9 0x74c7ae89ed04a2 0x1e4405388691c62 0x226c0c287d51ca6) (w 0x2704636888b07c6 0x34a45ef80031912 0x391c00380670166 0x6b4016400780ce))) (q (q (w 0x19e01784ce8017 0x18da042c02f1bad 0xbc08c40b3805e 0x30601780c4817b) (w 0x362000c02f0001 0xbc04940c5805e 0x31e01780c68127 0xcfa017c02f063d)) (q (w 0xccc01040d98246 0x4760088e748233 0x34209dc011044d 0x57c1c640d182c6) (w 0x5161448a28827f 0x4da075c49501d5 0x11c099413781ea 0x264c2108486808f)))) (q (q (q (w 0x23545b08045029a 0x94022c42f01ea 0x5944488437119e 0x1e5c3ee801110de) (w 0x9446a41338042 0x249c32e80bd063a 0x2b9437c81170d72 0x1f7407a81331216)) (q (w 0x8440488bf0f2e 0x4443781650666 0x2ac4207851c8267 0xf041e388cf13b6) (w 0x27b43ab83bd085e 0x1e5c3ee815f027e 0x40445680030106 0x52e45087db1082))) (q (q (w 0x2ac0dd82e31015 0x233c4ed82211bd2 0x4520adc5071dc6 0x2dcc37c8163924e) (w 0x56e771889102b6 0x281c1e088210b15 0x284379852504a2 0x27b2050cb73086e)) (q (w 0x59e678871701c6 0x22843cb87dd02b6 0x1b9a0adc7db1dc6 0x58e080848702c6) (w 0x52a0b6cb73119d 0x2244420802502b6 0x1be40b6414b915a 0xc0411e81591bd2)))))))) (q (q (q (q (q (q (w 0x21bc44881c50026 0x228407a81670022 0x202c6688df082b7 0xef40df8f3d047a) (w 0x4fc3ab842f119e 0x3d442c815b0006 0x3a843cb87dd0266 0x1f6c450814b0022)) (q (w 0x233a0a5c8ad1122 0x3d409f8757008a 0x2ec45080030f2e 0x5620adc8ad02ca) (w 0x2ac67886f9038a 0x4443781650a4a 0x1140da416781ea 0x4cc18e8167086e))) (q (q (w 0x235444888a10f2e 0x56c008886f02ca 0x22443ed801110de 0x1160a580bb115a) (w 0x392428981590e6d 0x166c1e885211836 0x31fc13e825717f2 0x228408080bb085e)) (q (w 0xc2c45687db02ca 0x52c46a80451082 0x1bc414381348267 0x56627689090dda) (w 0x22b40b2830b0266 0x4040a580bb11aa 0x22843ed80451082 0x210408081588267)))) (q (q (q (w 0x37fc60341599142 0x18d439b81a7124e 0x31fc2cd85210bde 0x57c1888159085e) (w 0x4cc437827b0f2e 0x235445687db1142 0x114420814b0176 0x31842d481348267)) (q (w 0x57c188866d15c6 0xc0418797129a 0x22b20adc101115a 0xe740ac41659dca) (w 0x56c09988cf086e 0x22b444887db1142 0x21040a580bb11aa 0x166a099c165008a))) (q (q (w 0x1c413e8c0701f6 0x233c169880f0006 0x10bc21b89271236 0x2acc37386e30ee6) (w 0x2324678817505ae 0x210408081650266 0x52c46a80bb008a 0x22843ed8891115a)) (q (w 0x2ee188802e808b 0x74413a805905f5 0x3ee1858b5e80b3 0x312013c027184d) (w 0x42c05f84870032 0x1a9432d864715d2 0x2ca00cc0f314ae 0x10c08580bf002a))))) (q (q (q (q (w 0x10e0aa8260802b 0x27b2059c27d0285 0x32a05fc3c7092a 0x2b5a062c79108fa) (w 0x2ae2079c31101e6 0xc9c0ec4101885e 0x9f43b841339616 0x27a447e81b50a66)) (q (w 0x52e026857a8287 0x56626c836f035d 0xc40adc12302f1 0x59e06681ae82cb) (w 0xa0b6c5811de1 0x259c055417984fa 0x183c518417b885e 0x6be3768c5a830b))) (q (q (w 0x6ce1908cd10bf9 0x920dac01b0042 0x123c30f84af08c2 0x6f65be80248377) (w 0x123c3c587dd0376 0xcbc14b8aa48377 0x78c6188acb12aa 0x150c56c8a0d0602)) (q (w 0x13643c3877700d6 0x187c01e824b033a 0x1e240c085d70f16 0x122c247814b0efe) (w 0xc08680988383 0x29c0368da90b56 0x9401980ad15f2 0x1dfc3c580d10e9a)))) (q (q (q (w 0x1e1c245848f0296 0x32e46a6817080db 0x36c74540999392 0x8141ff80df02c2) (w 0x29c04c80030106 0x94019878315f2 0x1ddc035806d09c6 0x1e340a581c10f0e)) (q (w 0x6042ea85d70376 0x1e2c3ee848f0916 0x3d3c52a878c80db 0x2d3c54840db952e) (w 0x14f429c80a703fa 0xf4257819d0f0e 0x36c26185f90a42 0x123c3c587dd00da))) (q (q (w 0x94247403d8916 0xc84111827e81bf 0x286425a829882c3 0xfb4314816100a2) (w 0xf406f805180d2 0x122c2fe8a9701b6 0x123c3c587dd00da 0xfe01f8d6c807b)) (q (w 0x2a2034c0af0159 0x1e2a036c03d0c16 0x282c150406980d2 0x36e0e88c89097a) (w 0x8e406d804d0f19 0x37c036848f0916 0x12ec50c85fc82c3 0x17a0ddc2990256)))))) (q (w 0x29c6d48003071e 0x1e2c068874d0be2 0x1ddc3c3803d0c16 0x37c036848f00d2) (w 0x2fc16100d6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,53337788649276247558649678742748921885),(1,1425454),(3,16107331696),(4,9335174000420867760263),(5,93696215596118192817561625),(6,75263602106722606762000498),(7,98967590600851),(8,1581239),(9,1121499123901980838),(10,26127463991406715145169588564263474929107327959055),(12,119793849687142923019997385145995940298777),(13,1491030),(14,9150449851751669178432),(16,1523798),(17,12483526800),(18,2039994),(19,8523238036351483240583),(20,105562713768000),(21,2575989266433514221342231312811119729677926425),(22,11437526309087280939033),(23,25577393817150391245278141298661327990851740188678),(24,16912957470),(25,16980123835),(26,139104395567159),(27,1121520565586559090),(28,69822329095762210667618330),(29,136351656190009),(30,8322228248),(31,9298280512273448853638),(32,105563586183232),(33,9298276032863211503730),(34,2064508),(35,1139543208688418930),(36,626464158805286995980201558130),(37,824254946794676327),(38,1121515067021910185),(39,9335137995813373214835),(40,626472924513679936069746098290),(41,1139547609688113266),(42,9298194947179332100238),(43,1116994966531817529),(44,846779546632380530),(45,864786797174456351),(46,9187518998982092554354),(47,954858234933092376),(48,842273745968218226),(49,96723400707105666021908512),(50,62871226962398280093360264),(51,37480390175749196260900892),(52,16710377496),(53,1490967),(54,7718248472),(55,1116995523670392952),(57,255044967790932804960025493521),(58,463044889690501092694963773455),(59,139104396042354),(60,68628535165975062110234630031233245209),(62,6936818044912748830835),(64,1040424433863508106),(66,14942425704640249831496),(67,102812659482688),(68,15435874393),(69,15089589791725851959306),(70,4594281581484271776510119927948103668421885983),(71,2454456322406842629050850762940448),(72,1139547609016713330),(73,136129065544303796074289267346410903396367),(74,869297544769175725),(75,68311208512080539250507830),(76,76473745542068082952233129),(77,626471413245774496235523522732),(78,869293696008462448),(79,132506319282349),(80,314448490808012149424359133748101055242265),(81,1062946275592904734),(82,76473708761180371309420659),(83,16107044953),(84,16912375832),(85,12986944724889504055321),(86,12885172248),(87,136902150463521),(88,463042471469926981962423328783),(89,797233351043711040),(90,136343804387358),(91,3793263718511453111298992850067481),(93,209531928449054416897175884165599798392596960473333766),(94,29233222134314316329594321042099601097795785900042),(95,255044967754003262176997089294),(96,18943588268311194510422012576793886743),(97,102266796138550),(98,103372013050100617287753783),(99,68623768606604394096035633998932336674),(101,12618117929805699014681),(102,139102986379445),(103,12618009843414642122777),(104,3579082724898160951313),(105,102261091418145),(107,23878019120503932116525078),(108,842273747042017394),(109,102816619536498),(110,74962440743135703331070106),(111,1523801),(112,138546786869273),(113,102816081469455),(114,435611613147688501965275832565887179948046),(115,463040956954944172413809844249),(116,3813556026193075980536481566605326),(117,31133418915283602346598425),(119,1121499123834781831),(120,1288072378743775258),(121,36572035410388216220696601),(124,626472622171486023923079970931),(125,7626953570371634206016490975977494),(126,1179681),(127,1121528812326477993),(128,63169953139549035506647054),(130,100617193595030),(131,129757875617906),(135,16912375838),(138,86445095972907320600690719),(140,704571),(141,96720485545050480612474905),(142,12281446447),(143,16980582593),(144,11806758442431200821280),(148,100617462112370),(149,136905640812658),(150,460550267830307604527801688089),(152,127005002784882),(153,1139547610426040489),(154,127247965455200005283831830),(155,708158225988695854670483283993),(156,36574249231379230812790809),(157,15503646784),(158,9150666050924008030264),(159,29319661219454987001913369),(160,1139516820946133137),(161,4685726898316432877320507836809232),(162,76473708517959602950963354),(163,594280736224117942634756128793),(165,1139547609419407529),(167,4949479931739378680936744920473622),(169,71946777681972486200700469567958466566),(170,15504007282),(171,26296534919090934823247901),(172,9335169500118231785586),(173,869297542956982386),(174,5030631862441284940214851588063247),(176,12281651224),(177,463042468444359171465726394399),(178,9298028294199091019806),(179,76473708666583888547807389),(180,1139547609419481166),(182,58337164807012512307486816),(183,1277985),(184,14228750536),(185,9335173996571838972018),(186,103367622153040725921095702),(187,1139547611097301070),(188,132503030603822),(189,15828247720897068400665),(191,98967590625448),(192,139104933027954),(193,9298275991627162722397),(194,113643639274780257918836761),(195,313091682588994944019785061682944581828630),(196,842253403929231375),(197,842268248477155462),(198,98416089710726),(199,124804368777350),(200,1085494517749522601),(201,92918531571846),(202,139104664330354),(203,1139514622124294240),(205,9335174029561080242357),(206,16980353224),(208,139104395927756),(209,98968060395688),(210,139104865443997),(212,299615645461932312132623532057),(213,7084310867829489532943),(215,15200680120022311632925),(216,12618090908758831423510),(217,1121515067021910197),(218,136903694655574),(220,14295916658),(221,1121515067021893746),(222,139104932823213),(223,136904701305001),(225,102816082509966),(227,9150666051479267565703),(230,14161174642),(231,1035923583082487942),(232,102816619585650),(234,9335137989767468515406),(235,9335174016363585175666),(237,136905641074802),(245,100617327632498),(248,864776898751496253),(250,139104395854000),(252,9187451429042951364722),(253,127004734013511),(254,15436898419),(260,4362346520),(262,1139537711600148594),(263,1017928977057505394),(264,1121523866067607666),(265,34457485285851971472023567),(266,1121528813869932658),(267,12349390871),(268,1121511768218574962),(269,819734300642762767),(270,139104060350578),(271,8377261639227856812533385364168726),(276,1121523315305160818),(277,1116971880478400527),(281,614090803520664660056012611616),(282,9298276032862875959410),(283,19647258430245742634549270),(284,1121515066753458290),(285,1139543212044017803),(286,1121523313224900780),(287,75262421488076987279532057),(298,15237537589268316872726),(300,116008611266674),(301,842273747646120104),(302,1139547057717354611),(306,37783396411907901430693913),(308,9298276030114096889970),(311,69520134538887693547716722),(312,6899911046515666509959),(313,6973693516462031028362),(314,842274297670066290),(315,8523238036351483216022),(320,6899906541266771706006),(321,129754453082280),(322,842274297670320242),(324,1139514622124294298),(325,1139543210836000913),(326,828762948831117480),(327,9335169523759611019379),(328,16107307089),(329,136903694680169),(330,1098993770350174322),(332,1121511768487010418),(333,1139547611298930919),(335,138550948839478),(336,846779546565189746),(338,1139547609419415666),(339,1121520564311597170),(344,1139547610761543794),(345,4464634519132641165337),(347,1117023007769780336),(348,106114483200033),(350,1139547609687761010),(352,6957173539756478022558477596229657),(353,74962256293718160435232903),(355,106390084357094681826557981),(356,9003029023753044934770),(357,11806758476516061282336),(359,1040432130579021938),(360,134155922456690),(361,10551893420373096783894),(363,255044967754003262176997064721),(365,139100771729565),(366,9335169523759879495848),(367,69520134534379144305754226),(371,124257096065138),(375,9334894775043940892811),(377,12618469216075332902937),(385,139104395853993),(386,127004734177394),(391,1121498024323154006),(395,2398324453952106733582),(396,86441406191725022686732313),(402,842273747377660018),(407,56524108173030384145260559),(410,13557440685),(411,76473745650164368942637170),(415,842273747041992818),(416,1121515067424546930),(418,136905372475561),(419,132505379938449),(420,124257364779122),(422,127558852329586),(425,9335169523759611060339),(432,842273747377660042),(433,846779546565034098),(436,279803768576604373966018437152),(438,98967590600871),(439,1139531664151781490),(444,134152969150578),(447,102816619257970),(448,102816149790862),(449,34155733468823776722993184),(450,11806758416042317692960),(451,9187564043223227007144),(452,1139544862318108848),(453,1035933479626080303),(455,9298240004066326732914),(456,1000285777286411089550051131417),(457,1139543212044017839),(466,1067480117696356521),(471,1139543212379414577),(481,3579060206902842753046),(485,7627032798534148470356282938957846),(489,42041297796418856933272514776873041942),(494,4464630027627306311705),(498,36574286124867380379582496),(501,136903225057464),(510,111611772813446),(512,1085497268072161425),(514,1121496924341788841),(522,1139547610761617589),(529,1040455772226904199),(547,1121502421430018193),(561,16912957518),(562,124258371403944),(566,1121528813937164464),(573,136905574031544),(574,1080990361923018823),(580,15200626076826783572000),(583,2031705),(584,824254950418817166),(591,16912957541),(597,255042247670909137507758366745),(601,127558852821201),(617,1080969470195408960),(621,139104395665589),(638,206716307021912),(658,3579060207452397232153),(691,1139543209426657434),(705,710614156725252678529719926816),(712,1139547611097038878),(726,34154552728566677006180377),(727,9334899280843397021864),(748,34155733468823776454246414),(751,1139540460647669941),(768,9150666051479267565734),(791,42041784819369028507202486142413168672),(797,2312442300355490579888528234397714),(803,3514655),(813,3514649),(814,3547417),(820,3383583),(828,98967590600790),(830,29319661219450040407744537),(837,19647258394225192691089440),(839,3481903),(846,224308694499386),(848,3449143),(851,3547447),(860,3547457),(870,139103053504685),(871,1035926881885814886),(879,2398324453952576544793),(880,10551929453568162258970),(884,16175087821),(893,1116972981198831736),(897,132505111208081),(898,3449191),(930,842273747780214938),(939,279803768576604364068803043350),(948,16912375894),(957,80273610948632),(966,98967590600728),(974,36574286124867380446691360),(990,1072180897788982561040507330582),(1006,138546787393625),(1027,124258371461259),(1031,10551929453568162258958),(1140,1117019159009239136),(1146,3449209),(1156,36574286124865180886564896),(1161,851278747542053002),(1166,100617260703894),(1168,10552375365460300513312),(1171,3547423),(1175,15503081502),(1177,11806425149669892284448),(1178,51683312953622706023219214),(1185,1139544862049657005),(1190,10551974489564368805902),(1193,139104396050640),(1194,1139540460714811570),(1198,139104396001482),(1199,19647258394216945615552526),(1202,80273610948694),(1203,3514721),(1206,3481935),(1212,80273610948704),(1222,3449175),(1224,1292581477405999126),(1225,3383639),(1226,596758433233301074223644999712),(1237,2892119),(1254,16912957464),(1270,26599578080260235488075790),(1272,138550747488286),(1278,14508844000472858901004302),(1282,132505715417264),(1285,13557538989),(1287,136351858475181),(1292,102816753819802),(1293,139100771688602),(1303,8375664084311025746090),(1304,13872496542762075086873),(1308,13872496541113814548536),(1309,139104396001450),(1312,710654055225011278907630157849),(1313,139104597450972),(1316,139104060407989),(1318,102816082632846),(1331,139102986281117),(1333,1139543209426657435),(1336,1121515067424448672),(1347,869297544030929050),(1353,75264635322574957228515506),(1354,12986944727638752886809),(1355,136905573990569),(1357,1292586425544015904),(1358,10551929440923711389721),(1362,16926990841650492131688462),(1364,11806479192865420607517),(1369,29319698144468883111936022),(1375,1134992874514653262),(1376,16980394189),(1383,103366643785882),(1385,1544765462205054998),(1387,16926990841650492131721238),(1388,85768417255452),(1391,96718234826095207838384153),(1393,26599578134303431016497166),(1394,29319698112917294823981078),(1397,26599578080260235488083990),(1398,26599578080272879938953242),(1404,1139547611097399465),(1408,4612122915974116999197),(1409,2398328957001978265617),(1410,1139547610493149365),(1415,139104395952316),(1425,828762946549137542),(1426,1040455771018903687),(1436,819754099772031030),(1438,106115422855322),(1444,9187577558973266985127),(1453,710654055225011279457386168352),(1454,849303339624973870246088081440),(1464,132506721845329),(1465,12987016787981637378080),(1469,120960373448843),(1472,11806353092076122865689),(1476,1139543210836107409),(1487,1139547609419415733),(1497,4464548965583463874585),(1499,1139547609687875765),(1506,1777869),(1518,12483190880),(1519,102816284008602),(1535,103366643802266),(1549,571996609764109550677930729494),(1553,98416425255046),(1556,6567734513308464062525),(1573,9664061455),(1574,1080966175620202523),(1575,12322888959833724805134),(1586,100954161410866409458188302),(1587,704545),(1590,1139513522210095258),(1600,98967590600734),(1603,106115422896285),(1604,102816283992218),(1614,139103389049005),(1617,126449676247070),(1625,124258371461295),(1628,102816753770665),(1633,108202698242195238399959087),(1635,95119232442398),(1636,12483190814),(1653,139104597450940),(1662,1121528810715816081),(1669,12483190808),(1677,842274297670353043),(1681,74051171000359422397972512),(1693,124806650757288),(1701,1237131),(1710,37783396393906147640672288),(1718,842273747645841542),(1720,1040432681274720431),(1728,98967590600782),(1729,1035927975088218151),(1740,98967590600800),(1741,12482723863),(1748,279803768724178316658479456278),(1750,11437373169657520111647),(1767,124257364713626),(1772,11806461196059701379097),(1790,1396207697397170198),(1797,1121523314097250473),(1798,1139543212379472041),(1803,106115422871725),(1804,15237276345301798739990),(1805,9335174032305966874710),(1811,1121528812326428817),(1813,299615645461932311582263738393),(1817,102814740168782),(1818,9187564045974153863337),(1825,126456320385126),(1826,127008761127081),(1833,1080962878159519856),(1842,1121496924475957398),(1844,111612981035178),(1846,105565599457344),(1847,105565599539264),(1867,16912957536),(1868,7084207325725359808569),(1870,1139547611298496696),(1874,126456722677824),(1879,12483190862),(1881,76471457997153916479946886),(1888,1135033562417520711),(1901,136352328237113),(1908,571996609764109550677863374870),(1910,9187564030578843320350),(1913,75262753488934623635546208),(1916,1572897),(1917,16926990787607296603275286),(1919,131947905556510),(1921,106689880549023540245159958),(1935,1121528814205796521),(1943,6714966154390892969998),(1944,69519949702081959495467022),(1946,10551893412126692392977),(1959,1139547609688113333),(1965,1121530462198112440),(1966,86441406191734919298015257)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2048960 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x7060918375159d 0xcb42fe81db00bd 0x1e340e08ad9099a 0x37c0b0848b0376) (w 0x1e2c01e848f00da 0x27c0aa808880bf 0x36a404180a701d2 0x17c70b836b0006)) (q (w 0x1e340e08ad9099a 0x1ddc3c3803d0f16 0x5843bf806b00d2 0x123c03680df0376) (w 0x10bc713403d8916 0x36a4275874d014e 0x19a4376878b01a2 0x664006800305a6))) (q (q (w 0x1b406f81bb007a 0x58403587870916 0x17e24780690eee 0x10a404483f700b9) (w 0x25b402f84e1189e 0xc16980830cde 0x6ec01e8199001a 0x122c06f816100d6)) (q (w 0x1ddc3c3878b0f12 0x36036848f00d2 0xbba01eca6b0acd 0x2450d405d824e) (w 0xab402e89650013 0x19e43ee83770b5e 0x6c010804d036a 0x122c247800d092a)))) (q (q (q (w 0x3224092818a80bf 0x180c02f403f807e 0xab4004818c80bf 0x65c02e80098b5e) (w 0x123c06f81b31b32 0x112034c05f0916 0x1a6034806d8c06 0x3d3c5cf84b11431)) (q (w 0x29c03e8d98814f 0x180c24588ad032e 0x17c2478069004a 0x26408d88a680d3) (w 0x19a42ea8af90d5e 0x4dc45680871066 0x1f340128603009a 0x224c0348a971106))) (q (q (w 0x34247848b00be 0x9e4194823e80bf 0xae4538816d1b32 0x125477c816f01fa) (w 0x122c02f815118ce 0x14202fc00d091e 0x19e2034c2a50302 0x8411c804d01b6)) (q (w 0x123c24584950036 0x14a03ec05f001a 0x7c411b405380d2 0x9d408681230602) (w 0x74401f88611912 0x1a602287cd0022 0x1abc00186690229 0x2661848aa901ce))))) (q (q (q (q (w 0x4c404180e90111 0x385c543836b0006 0x1eac100809910c2 0x11403488330382) (w 0x3d444180531b32 0x1f4449800d0f9a 0x123c02f80df0376 0xcac14940538916)) (q (w 0x8a4044838b1986 0x4dc001866d0e0a 0x14c026883303f2 0x122c44187cd01be) (w 0x224c02f800d091e 0xae46cc400d80fa 0x3be40b7834114e2 0x17c03e800d02a2))) (q (q (w 0xa006c48f0916 0xb4c00140539c16 0x1be45ff892700bf 0x12c45d984e906aa) (w 0x81c05840698986 0x5340018763021a 0x2d6c1698f350292 0x1f2c440802100d2)) (q (w 0xe941a7407d863a 0xd542de81450c52 0x12c45d9879d1432 0x24ca044c31d0986) (w 0x69444d87a90002 0x41465c8e0d0006 0x9dc04480cd0502 0x3b444088950042)))) (q (q (q (w 0x217c450831d00fa 0x9ca000c89f0022 0x12bc31680999226 0x15a411d8a3b0726) (w 0x7f4715889b12ba 0x1f407680011132 0xc7430188a104ba 0x84449888110be)) (q (w 0xc62000c011113e 0x1bc37c8003124e 0x223c26184b1152a 0x292414540a78fb2) (w 0xadc466814301f2 0x2dcc1e0842f0872 0x263437684870156 0x181c008866d0cd2))) (q (q (w 0xc086806e8163 0x2332037c319153a 0x2dcc1cc8331075e 0x1abc3768301019a) (w 0x29c03786690162 0x22ac44787d910ae 0x1143038011001a 0x19a053c13b0c06)) (q (w 0x1e744848407025e 0x4b422a85a30566 0x332442683c30072 0x181c3018bdd1d5e) (w 0x10844844039863a 0xf4c0a684870b46 0x1140348a4116ba 0x1bb2033c31d0c06)))))) (q (q (q (q (q (w 0x2c654a83e504aa 0x24241aa8b0f1dfd 0x130c1e985a30566 0x11400680670162) (w 0xf2a033c31d0c06 0xa068c8f5131a 0x19c3e682cb0632 0xc74068866d0d66)) (q (w 0x4bc3d34067801a 0x1f2407881a50162 0x37e1ca80671106 0xe406886b30cda) (w 0x3409d80a7063a 0x264201cc603008a 0x215c463806f078e 0x2d72053c88f0fb2))) (q (q (w 0x15c0ba80b10986 0x2f747578e6d1c86 0x8ca02bc607001a 0x130c001842f03aa) (w 0x1bc405882cb0156 0x19c06888830d66 0x3430380a7063a 0x19e301804504ba)) (q (w 0xc292839309a5 0x21843e2811d1d4a 0x7f4053805700ce 0x181c008800d0072) (w 0x18ba01cc603008a 0xc3ea8eff1a46 0xcc40828cb9009e 0x3413b8089019a)))) (q (q (q (w 0x1f1405a87d90f92 0xa3a02bc25d0022 0xe4c51d85df0132 0x23c3ea85690476) (w 0x1f6402b81fd0fa6 0x3d46cd87cd0f92 0x181c022803901da 0x600680010c06)) (q (w 0x1a844c681b105d1 0xcc3368edb0073 0x1f6442b883f00de 0x181c035801b111e) (w 0x3cc0498aa480af 0xf7409c83110032 0x30c66487e5109a 0x19e3038bdd1d5e))) (q (q (w 0x19b406f801d10c1 0xcc76d80d10d66 0x180c022805700ce 0x34000801b00d6) (w 0xcc0698bdc8003 0x3be4301860701c2 0x197405e40018002 0x1be408b86b9124e)) (q (w 0x13a200ec0ab15ca 0x5ec35b402f805e 0x15e2b48063132a 0x41a031c2970031) (w 0xb3c1b685710406 0x16002820d060a 0xd5437c86b91bb1 0xc7405b40678156))))) (q (q (q (q (w 0x1d5c0e380028113 0xb9c46686fb0127 0x223c0aa800500ee 0x9f402340998fb2) (w 0xc21b8491119a 0x3ac29280710456 0x26446383c7017e 0x227c3ec80f5111e)) (q (w 0x266000800d008f 0x215c04c86050089 0x257c1c88b808133 0x1d14001835500ea) (w 0x364091820706c6 0x10e40c180850ee2 0x1bb405584e9086a 0x22ec03786690d5e))) (q (q (w 0x223c008886d100a 0x11444f87d901ea 0x40068099008e 0x5545928096808f) (w 0x841bf81d105c2 0x1ec088810080eb 0x1f42b4808b132a 0x182c16d87a90d3a)) (q (w 0x1f2c3f881190042 0x99203ec31d1102 0x2c043d481231852 0x38ac44d807d008a) (w 0x220400680751132 0xc74000802103a2 0x1d6023801110be 0x53419c812f0425)))) (q (q (q (w 0x1cdc2338927153a 0x16f42f682b30f3a 0xc74096845305a2 0x4ec497807d81ea) (w 0x13645214085801a 0xd1c48480230b7a 0x15a410e8995085e 0x22bc3fc801c8047)) (q (w 0xc74715843710a2 0x13645ae408b81ea 0x11f40a38c4d090e 0x360204bc0f5063a) (w 0x299c001849106de 0x4f4119807109b2 0x160c045814d1242 0x8c04280f5012e))) (q (q (w 0x40238075063a 0x6a43e94099801a 0x8c04c87d51dfe 0x1d4042800d063a) (w 0xdb204cc001008e 0x61c16b836f0356 0x136453380f513da 0x217401488670006)) (q (w 0x47402087c51d4a 0x44170800d0132 0x40238075010a 0x2ecc30883e4810b) (w 0x39bc04cc31d1aba 0x440068085008a 0x19a042c075008e 0x15a44ca8955085e))))))) (q (q (q (q (q (q (w 0x24bc3e98e2b0faa 0x26404480450f92 0x70a033c1d1063a 0x10401480030246) (w 0x340428067023a 0x1d402380110002 0x25e42118170808f 0xb441738ac1032a)) (q (w 0x1eaa033c155000a 0x2bac5ae811309b2 0x1d63e68893090e 0x1d41e380671149) (w 0x212c74b812d08a6 0x220c3e680f50112 0xc744498001001a 0x4402388611156))) (q (q (w 0x2b4a023c0111df2 0xf0437080cf067a 0x55409a8ee90cda 0x1cb2033c31101ee) (w 0x26a042c7370f7a 0x306a01ac03504f6 0x5c05d408982aa 0x1bb408582eb09d2)) (q (w 0x264c08b865d0d4e 0x33c57685250dce 0x26e1638014802f 0xf0414b8ad3019d) (w 0x554044834904d2 0x25a058c31101ee 0x7403e8023086e 0x4006803b053e)))) (q (q (q (w 0x20d43f0806b0036 0x20bc3e08829107e 0x50410d40b5808e 0x249c089814d0056) (w 0x2dcc21b86f915ca 0x1f0441480771076 0x2e2441d402b905e 0x14943ac842f086e)) (q (w 0x2ce205bc3c700e6 0x283c72282c905b2 0x2dc41c81550056 0x1f0400080b51056) (w 0x6c035829f105e 0x2332015c00d008e 0x13641b787710516 0x10bc21c8437008a))) (q (q (w 0x55c00e86050f6e 0x201442b888f0fb2 0x21451c401d9176 0x25c04588471112) (w 0x264022805700fa 0x3bfc559407d801a 0x15c03e892f1946 0xec00e8099008a)) (q (w 0x1ac00d8001001a 0xbb200ec02b008e 0x1bb40d386a71c32 0x23345b980a10df2) (w 0x1814022888f00ee 0x2e24466407d8fb2 0x14943b8842f086e 0x1f446383c700e6))))) (q (q (q (q (w 0x223c3ec8605008a 0xbca03ec86d10ae 0xc4403380890582 0x210c752801680cf) (w 0x22e18887e910c6 0x211c160817510a1 0x33ac01a8388812f 0x11f43fe8016806b)) (q (w 0x2dcc44440178622 0xd400b8f030a46 0x13f42f785bd0a42 0x22c04b80851462) (w 0x5e305831100ce 0x10bc77f8b890ea1 0x1f143e98ab300e6 0x5c3e4892f1946))) (q (q (w 0x1b9c32e8014802f 0x33c57689ed058e 0x4d41e0866d0de2 0x5630283110112) (w 0x1fc32e86ed005d 0x1494373899300f6 0x3b040678aed13da 0x127c30287e5002a)) (q (w 0x5c022803108c6 0x3400e807d0622 0x11c000806b0036 0xa245ff40158056) (w 0x4dc00bc10d0006 0x1145208a9d1eba 0x6c00680690132 0x20bc3e0883f00d6)))) (q (q (q (w 0x14dc2598190803b 0xa015c09f1672 0xac41d838f0eae 0xcc41781550692) (w 0x10dc05983808057 0x14943ac80710006 0xf1c03980bf0956 0x74415802b1072)) (q (w 0x1f0441780150002 0x34023801b00d6 0x19a424488cc803b 0x19c447806f00ee) (w 0x2014031402b8c16 0x11405882351602 0xccc0aa83490056 0x203c0ae8002805f))) (q (q (w 0x15c0628583022a 0x29c04c80450582 0x4006803b005e 0xccc023806b0036) (w 0xaa017c01d002a 0x1ac00d8001001a 0xae00e8015008e 0xbb406781a703f5)) (q (w 0xa5c33686a1131a 0x2c411a888f00de 0x340aa83490056 0x11c035801b0002) (w 0x33a015c01d002a 0x182c01982c11d4a 0x70c00140318666 0x10443381230956)))))) (q (q (q (q (q (w 0x1a8401640298052 0x454123866d034e 0x1ec201dc20704f6 0xa5c3768c87058e) (w 0xc640758f310cd2 0x11f202bc01b0106 0x27b4376806396e6 0x45401d80710cd2)) (q (w 0xa402b800300aa 0x6c01880450622 0x259c04d880e80ab 0x3bec352865b0c8e) (w 0x1fb41888d830016 0x23d451c400b9112 0x45401d866d1116 0x2174444800b0006))) (q (q (w 0xc44018804500aa 0x34017802b014e 0x11c035801b0002 0x2e00e80150666) (w 0x1bb4396818509d1 0x328c06789930582 0x3400587d9125e 0xccc023801b0002)) (q (w 0x53a005c01d002a 0x224168834d08a6 0x1d401a8860802b 0x229447483c7114e) (w 0x17bc2de8521002a 0x212c74b80851462 0x22ac18887cd1106 0x7608a805e802b)))) (q (q (q (w 0xb406585091149 0x1a844c681350bde 0x52015c31111ea 0x19b43e68883003a) (w 0x2c41988ab0056 0x6c000800d00d6 0x13640b3400b808e 0x3f40b280158282)) (q (w 0x54400087991df2 0xae005816b02be 0x3f40ac815b1d2d 0x5440008ef902de) (w 0x308a000c00b0056 0x392005cd71004e 0x1abc046856904a2 0x19bc33487910d1e))) (q (q (w 0xc16987570106 0x3413b8d4b0016 0x8243c587870eee 0x177c145400b9a16) (w 0x2acc3a68569085e 0x23c1e380730f22 0x1e243ca800d0f1e 0x1802013c0011a16)) (q (w 0x2940e28207145e 0x10040ce402b84ba 0x1e445ad874d0ad2 0xc1b482d31606) (w 0x9c00583010056 0x1e540068d0b04ba 0x8243c587870eee 0x3ec242400b8002))))) (q (q (q (q (w 0x19b447a86a1131a 0x2a2013cd0b003a 0x34013877f0016 0x1e1c3bb87950f12) (w 0x7d2005c0010412 0x249c3c882d302f2 0x1b9c3a6842f086e 0xf1c0ba80731566)) (q (w 0x1e44049877a804f 0x55403b800505ce 0x1e2400680270f1e 0x43c587870f2a) (w 0x35406e8d1a805b 0x9643bd820f052a 0x413a805905f6 0x5d2017c37f03a2))) (q (q (w 0x35743c784e91356 0x74401783010086 0x340168045139a 0x1e1c3bb87890f2a) (w 0x2c00082090f16 0x1bc45b98790805b 0x9c3c7813500ee 0x357454d801c8063)) (q (w 0x3b6c0188045139a 0x34005802d0efe 0x1e1c3bb87890f2a 0x43c182090f16) (w 0x35b41fe88068017 0x9c412d82ad03fa 0x3b410b82fb04ee 0x414198402d80d6)))) (q (q (q (w 0xda43c8804f09b6 0x1e1c006802b0006 0x3b43c182090f16 0x974016830100d6) (w 0xae000800b1a16 0x8ec1a9834304e5 0x23c3c885691476 0xb4015878f03fa)) (q (w 0x1e240068d0b04ba 0x8243c587870f2a 0x1ac07680010f06 0x72474c402b8016) (w 0xa2c3c84031800a 0x10bc21c84370e9a 0x7ac018878f0182 0xc0410b82fb0252))) (q (q (w 0x1e543c48779001a 0x1e0c104878b0f0e 0x2c03580ed0002 0xb0c3bd40318056) (w 0x55403b800505ce 0x247416e40058002 0x15a401181d1005e 0x8243c58795001a)) (q (w 0x1ac07680010f06 0x8e018802b0016 0x10dc37680c71211 0x1e3c011879116e6) (w 0x340158031000a 0x1e1c3c487950ef2 0x43c182090f16 0x16005806b01da)))))))) (q (q (q (q (q (q (q (w 0x2732011c0010151 0x1ac0118301005e 0x48c030402b8002 0xac5808775139a) (w 0x1ac00280450046 0x343c5800b01da 0x1802002c0010f06 0xc3538e191bfa)) (q (w 0x2dcc3ab86f90dda 0x342c0aa80770f22 0x1ddc03580270f1e 0x1dfc3c48795001a) (w 0xcc3c0878b0022 0x43c38001000a 0x5bc00a80fc8017 0x2e002800b02a2))) (q (q (w 0x1d3200ac0010152 0x13b43ba843902b6 0x7433486ed058e 0x443bf8795139a) (w 0x2732011c7770f2e 0x8c0b780fd02b6 0x343c5806b002a 0x2c00280110f12)) (q (w 0x600087870002 0x8401e8e1b0535 0x2b92002c01b037e 0x226c21b8757002e) (w 0x6fc010800d000a 0x224c440801b0002 0x6c1878276800b 0x2c043d4400b8042)))) (q (q (q (w 0x73a00bc301002b 0x2b041c981a1009a 0xf418780ef0026 0x7f4010801b0002) (w 0x1d5c02580028047 0x1444c80231136 0x224c00d800d1102 0x67c1bb8008800b)) (q (w 0x4099800b00ba 0xb2004c0210036 0x240fe8c9d061e 0x6c000800501da) (w 0x2002c7690042 0x3546364009804a 0xa3412d82771646 0x2e09980ef047a))) (q (q (w 0x2a011c6cd0379 0xa0a005c13300ba 0xcbc05f4027882a 0x66c146836d0d9e) (w 0x121a015c0270ad2 0x19a44c686ed00c6 0x4dc0d0802f8cda 0x7f4560802b0296)) (q (w 0x3d4000800d0016 0x5f2015c0010046 0xfa405c80651d66 0x17540388c4b02e2) (w 0x2d240f081e513fa 0xc009825f034e 0x22246c0804b064e 0x2c0cd888b1c66))))) (q (q (q (q (w 0x8c5e281a101de 0x4015885d02d2 0xae004800501ea 0x2bac018c0e30005) (w 0x22941e384ab13da 0xac44180230016 0x3d4000800d0012 0x394a015c06d000a)) (q (w 0x2a545b984c3176e 0x53418c80308067 0xca018c0f5153a 0x2a542618bb7070e) (w 0x147400380808067 0x8c019853b0606 0x2ac217800d16e6 0x401886690dda))) (q (q (w 0x1b3c2b48f1e8067 0x2dec01983c718ca 0x10bc210841f176e 0x2dcc22983c10986) (w 0x12142438a950156 0x19a44c6896d0dda 0x34018866d0cde 0xce000802301ea)) (q (w 0x175c2588a1908f5 0x2b8a01ac001176e 0x1e201dcf2f0b52 0x2b7c35786b712ce) (w 0xec0388a4d0006 0x2f140bb888b1b02 0x217441781690612 0x8c07a800d0066)))) (q (q (q (w 0x19b201dc0350002 0x20cc09b83090072 0xec6cc80871106 0x43058023006a) (w 0x1407a802b0012 0x40a002c06d001a 0x7344a1806101de 0x60404882b10976)) (q (w 0x6c01081d10002 0x81c06b80028057 0x69c0818d1b03e6 0xc3c077801305f6) (w 0x6c01081d10002 0x48c00b40399102 0xe401f8c8904ea 0x34449802b008a))) (q (q (w 0x6c01081d10002 0x48c00a8044802f 0xbec18088930056 0x74400b80ed00c2) (w 0x3400d802110be 0xfbc0244015800a 0x8645828bc5095a 0x5e00081730472)) (q (w 0x4ac15381291525 0x5c2010c23d051a 0x2f142fd81b907de 0x8e409582190642) (w 0x8600080210d9e 0x4ac1538379031d 0x2fc6cc402b86fe 0xac6c0800f0312)))))) (q (q (q (q (q (w 0x84012837f01de 0x97c345400f8002 0x346c23681f3000e 0x69c02d81e70206) (w 0xc16f826f06aa 0xc9407780590026 0x3c0df8327004a 0x1e00280150002)) (q (w 0x1400380db0011 0x6041bb8e9c800f 0x28647ad400f8002 0xa6423a84bb094e) (w 0x86000812b0376 0x68c0bf8e6908c9 0x482015c0211a76 0xc24445821f0d5e))) (q (q (w 0x2f1442e882f02ee 0x9401081d70066 0x5407a8007001a 0x20e2019c0050002) (w 0x2dcc1e3883b042a 0x19a44c686ed090e 0x3441780310cda 0x84201cc0f50002)) (q (w 0x312c18b403b8a76 0x33f407f82510006 0x76c25383eb140a 0x429f85fb0bfe) (w 0x3d40178030807b 0xc0d685ac805f 0x64091829717be 0x1fb444487a71116)))) (q (q (q (w 0xc24580803d005e 0x401d8333001a 0xa442e403d808a 0xbc5b8813e8053) (w 0x196c15f8108807f 0x94c35280c90c76 0x6436f8dad1df6 0xfc44287ed1b06)) (q (w 0x7a40f68cb90006 0xe4184803d1602 0xa40e98033008a 0x3d4199802b0076) (w 0x540008007004a 0x58a014c00d000a 0xe2c4528003078e 0xec01488831066))) (q (q (w 0x1c01280050056 0xa60068001002a 0x70433481af0f3d 0xce006882f0062) (w 0x1abc18480e70709 0xc40e086690082 0x48c64440318402 0x2c0400c87a7052e)) (q (w 0xc43f6885d0612 0x3c02283330066 0xa40108199065a 0x3400a8007004a) (w 0x20ca007c0050002 0xa400788830062 0x1400a8007004a 0x6dc14640058002))))) (q (q (q (q (w 0xd408740078026 0x8c022400f8012 0x5600080138c06 0x19f41b483c100a5) (w 0x1142c88eff0faa 0x6fc3e083090c06 0x243e680151902 0x1f243e58001001a)) (q (w 0x2600287c5001e 0x9430180350089 0xc9c016400f8002 0x164477f8ab300d6) (w 0x180c00980451902 0x1f343e58ca3004a 0x14000800d001e 0x1449740098012))) (q (q (w 0x14401240158012 0x40c082bd08f6 0xc23d862e8033 0xcdc20283270faa) (w 0x340c080170b22 0x5e3e687c90002 0x3b42a780a31565 0x39941738d1b04de)) (q (w 0x32040c98361064e 0x27c4010837f01de 0x40068017004a 0x5e3e58ca30f9a) (w 0xa8419f84bd1415 0x643ed8025198e 0x43e280170332 0x5e00a8009000a)))) (q (q (q (w 0x8471387031901 0x10bc77f80250ea2 0x328c035867d00e6 0x1f043e687c50fa6) (w 0x3400b801b0f92 0x5400480050002 0x47c00040059df2 0x1400ac06d0013)) (q (w 0x8040988dce802f 0x9401d81550056 0x54a00bc001002e 0x121c00f80031b06) (w 0x249c4c9894d022a 0xa4200cc6f90dda 0x2a542768abf088e 0xd1401c802f0032))) (q (q (w 0x14008801b001a 0x2b5a00cc001004a 0xcd414b80950602 0x80408684bd0696) (w 0xac59e803306d6 0x181400080250032 0x4400d806b002a 0x1400b8009008a)) (q (w 0x10dc04e8eec8033 0x2acc3a8842f1dfe 0x1f243e98ca300e6 0x3401280210032) (w 0x44035801b0002 0x560028017002a 0xf1c01281630005 0x1f3445288830956))))))) (q (q (q (q (w 0x3400b80151066 0x14008801b0002 0xae42238ef2802b 0x4057816f01fa) (w 0x1600a8151000a 0x15a43c685d51c69 0x2a4009829b12a6 0x42998005004a)) (q (w 0x1dfc035801c802b 0x1be4009800b124e 0x1e445b980250152 0x343c3800f002a) (w 0x1e24056878b0002 0x9a005c0050eee 0x1ba42b481a115f2 0x140548001004a))) (q (q (w 0x20c6598002801f 0x1e441c185d907ee 0xf1c0128013001e 0x2c3c781fd0f0e) (w 0x1e24000800d0eee 0x2e00280ad0f16 0x3e00080210049 0xdc3c684bd1b9d)) (q (w 0x4012803b02aa 0x2c009c00f000a 0x3b40418934802b 0x399400181a71a36) (w 0x1c07782850ef6 0xc9c012837f03a2 0x3c3bb80010f1a 0x92001c0050f0e)))) (q (q (w 0x2b4000800301b6 0x72001c0050016 0x121c01286e7124e 0xc3bf806b000f) (w 0x1ddc00a878f078e 0x400680ad0f0e 0x2a2001c0050f12 0x4c00280030012)) (q (w 0x1e3c1e380068013 0x1ddc057806b0012 0xc008877f0f0e 0x1e24000800d0f16) (w 0xa 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h59 h61 h76 h95 h97 h109 h111 h117 h123 h128
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u119 := (R u127 (R u111 Z3260 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have good : Claims4 f s2048960 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4011,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u117 Z1058 117),(R u34 Z1910 34),(R Z3123 u128 128)⟩,⟨⟨Z319,(R (R Z4103 u103 103) u107 107),Z319,Z319⟩,Z1223,(R u98 Z2161 98),Z3500⟩,⟨Z531,Z1394,(R u98 (R u82 Z2583 82) 98),Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),Z1541,Z2872,(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4030,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1108 82),Z1965,Z3221⟩,⟨⟨Z387,(R Z4123 u107 107),Z387,Z387⟩,Z1262,Z2240,Z3575⟩,⟨(R u109 Z653 109),Z1424,Z2647,Z3831⟩,⟨(R u82 Z912 82),(R (R Z1655 u95 95) u128 128),(R u61 Z2917 61),Z3945⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4049,(R u1 Z199 1),(R u1 Z199 1)⟩,Z1161,Z2028,Z3328⟩,⟨⟨(R u1 Z414 1),Z4152,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1297 18),(R (R u109 Z2327 109) u125 125),Z3637⟩,⟨Z721,(R Z1468 u31 31),Z2692,Z3871⟩,⟨Z953,Z1746,Z2968,(R Z3964 u79 79)⟩⟩,⟨⟨⟨Z267,(R Z4070 u112 112),Z267,Z267⟩,Z1192,(R (R Z2114 u97 97) u107 107),Z3445⟩,⟨Z471,Z1341,Z2446,Z3719⟩,⟨Z785,Z1513,Z2767,(R Z3906 u103 103)⟩,⟨(R u82 Z997 82),(R u98 Z1826 98),Z3017,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4015,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u117 Z1065 117),(R u34 Z1922 34),(R u61 (R (R Z3149 u45 45) u53 53) 61)⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R Z4108 u103 103),(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1227,(R (R Z2196 u47 47) u59 59),Z3524⟩,⟨Z588,Z1400,Z2604,Z3791⟩,⟨(R u82 (R u65 Z859 65) 82),Z1547,(R (R Z2883 u55 55) u64 64),(R (R Z3929 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4034,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1115 82),(R (R Z1982 u47 47) u55 55),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z394,(R Z4138 u112 112),Z394,Z394⟩,Z1268,(R (R (R Z2272 u76 76) u107 107) u112 112),Z3589⟩,⟨(R Z665 u79 79),Z1433,Z2664,Z3849⟩,⟨Z922,(R u34 (R u1 Z1666 1) 34),(R u61 Z2931 61),(R Z3950 u107 107)⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4054 u107 107),(R u1 Z212 1),(R u1 Z212 1)⟩,(R Z1178 u119 119),Z2056,Z3339⟩,⟨⟨(R u1 Z423 1),Z4157,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u18 Z1306 18),Z2343,Z3661⟩,⟨(R (R Z747 u31 31) u47 47),Z1490,Z2697,Z3875⟩,⟨Z963,Z1764,Z2992,(R (R Z3969 u79 79) u103 103)⟩⟩,⟨⟨⟨Z283,Z4075,Z283,Z283⟩,Z1200,(R u34 Z2125 34),Z3460⟩,⟨(R (R Z507 u66 66) u76 76),(R (R Z1364 u31 31) u59 59),(R (R Z2458 u47 47) u64 64),Z3745⟩,⟨Z789,Z1527,(R u117 Z2781 117),Z3911⟩,⟨(R u82 Z1007 82),(R u98 Z1836 98),(R (R Z3092 u59 59) u64 64),Z3987⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4019,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z1081 18),(R u98 Z1936 98),(R u61 Z3184 61)⟩,⟨⟨Z353,(R Z4113 u103 103),Z353,Z353⟩,Z1232,Z2228,Z3542⟩,⟨Z620,Z1404,(R (R Z2620 u55 55) u59 59),Z3800⟩,⟨(R u18 (R Z900 u2 2) 18),Z1617,Z2901,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4039 u107 107),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2013,(R Z3229 u128 128)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,Z1277,(R u111 (R u109 Z2306 109) 111),Z3615⟩,⟨Z692,(R Z1446 u76 76),Z2673,Z3861⟩,⟨Z938,(R u34 (R Z1729 u2 2) 34),Z2958,Z3955⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4059,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1182,(R (R Z2062 u103 103) u112 112),Z3399⟩,⟨⟨(R u65 Z437 65),Z4165,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1319 82),(R u109 Z2361 109),Z3680⟩,⟨Z777,(R Z1498 u125 125),(R u117 Z2736 117),(R Z3897 u79 79)⟩,⟨Z967,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2998,(R Z3974 u79 79)⟩⟩,⟨⟨⟨Z300,(R Z4079 u103 103),Z300,Z300⟩,Z1212,(R u34 Z2135 34),Z3465⟩,⟨Z517,Z1370,(R Z2513 u53 53),Z3760⟩,⟨Z793,Z1532,(R u117 Z2788 117),Z3916⟩,⟨Z1021,(R u98 Z1840 98),Z3111,(R Z3995 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4025 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1089 18),(R u98 Z1944 98),Z3194⟩,⟨⟨Z372,(R Z4118 u107 107),Z372,Z372⟩,Z1236,Z2233,Z3560⟩,⟨(R Z643 u45 45),Z1411,(R (R Z2642 u119 119) u123 123),Z3826⟩,⟨(R u82 Z906 82),(R (R Z1631 u31 31) u64 64),(R (R Z2909 u119 119) u128 128),(R Z3940 u79 79)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4044,(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1153 u31 31) u55 55),Z2020,Z3323⟩,⟨⟨Z404,Z4148,Z404,Z404⟩,Z1286,(R u111 (R u109 Z2313 109) 111),Z3619⟩,⟨Z710,(R u61 Z1457 61),Z2681,Z3865⟩,⟨Z949,(R u98 Z1739 98),(R Z2963 u125 125),Z3960⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4064,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1187,Z2080,Z3434⟩,⟨(R u65 Z447 65),(R u82 Z1329 82),(R u109 Z2365 109),Z3688⟩,⟨Z781,Z1502,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3901⟩,⟨(R u18 Z974 18),(R u34 Z1802 34),Z3010,(R Z3979 u79 79)⟩⟩,⟨⟨⟨Z314,Z4095,Z314,Z314⟩,Z1216,(R u98 Z2151 98),Z3493⟩,⟨Z524,(R (R Z1389 u95 95) u123 123),(R u34 (R u18 Z2557 18) 34),Z3764⟩,⟨Z817,Z1536,Z2795,(R Z3920 u76 76)⟩,⟨Z1051,(R (R Z1877 u45 45) u53 53),(R (R Z3118 u123 123) u128 128),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4012,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u117 Z1059 117),(R u34 Z1911 34),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z320,(R (R Z4105 u103 103) u112 112),Z320,Z320⟩,Z1224,(R (R Z2191 u47 47) u59 59),Z3505⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1395,(R u98 (R u82 Z2586 82) 98),Z3784⟩,⟨(R u18 (R u1 Z836 1) 18),Z1542,Z2878,(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4031,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1109 82),Z1971,Z3222⟩,⟨⟨Z388,(R Z4134 u112 112),Z388,Z388⟩,Z1264,Z2241,Z3577⟩,⟨(R u109 Z654 109),Z1425,Z2652,Z3832⟩,⟨(R u82 Z914 82),(R (R Z1656 u95 95) u128 128),(R u61 Z2918 61),Z3946⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4050,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1167,Z2029,Z3333⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1299 18),Z2329,Z3639⟩,⟨Z722,Z1478,Z2693,Z3872⟩,⟨Z960,Z1751,Z2977,(R Z3965 u79 79)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4071,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1196,Z2117,Z3446⟩,⟨Z472,Z1344,Z2448,Z3721⟩,⟨Z786,Z1514,Z2768,(R Z3907 u107 107)⟩,⟨(R u82 Z998 82),(R u98 Z1827 98),Z3071,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4016,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u117 Z1069 117),(R u34 Z1923 34),Z3177⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4110 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,Z1228,Z2223,Z3536⟩,⟨Z590,Z1401,(R (R Z2615 u55 55) u59 59),Z3792⟩,⟨(R u82 (R u65 Z862 65) 82),Z1551,(R (R Z2884 u55 55) u64 64),(R (R Z3931 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4035,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),(R (R Z1983 u47 47) u55 55),(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z395,(R Z4139 u112 112),Z395,Z395⟩,Z1271,(R (R (R Z2274 u76 76) u107 107) u112 112),Z3591⟩,⟨Z671,Z1438,Z2665,Z3854⟩,⟨Z926,(R u34 (R u1 Z1668 1) 34),Z2946,(R Z3952 u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4056 u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2058 u103 103) u112 112),Z3359⟩,⟨⟨(R u1 Z424 1),Z4162,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u18 Z1308 18),Z2344,Z3665⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),Z2699,Z3881⟩,⟨Z964,Z1769,Z2994,(R (R Z3970 u79 79) u107 107)⟩⟩,⟨⟨⟨Z288,Z4076,Z288,Z288⟩,Z1202,(R u34 Z2126 34),Z3462⟩,⟨(R (R Z509 u66 66) u76 76),(R (R Z1366 u31 31) u59 59),(R (R Z2459 u47 47) u64 64),Z3756⟩,⟨Z790,Z1528,(R u117 Z2782 117),Z3912⟩,⟨(R u82 Z1009 82),(R u98 Z1837 98),(R (R Z3093 u59 59) u64 64),Z3988⟩⟩⟩,⟨⟨⟨⟨Z88,Z4020,Z88,Z88⟩,(R u18 Z1082 18),(R u98 Z1937 98),(R u61 Z3185 61)⟩,⟨⟨Z360,(R (R Z4115 u107 107) u112 112),Z360,Z360⟩,Z1233,Z2229,Z3543⟩,⟨Z621,Z1406,Z2624,Z3813⟩,⟨(R u82 Z901 82),(R (R Z1628 u31 31) u64 64),Z2904,(R Z3937 u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4041 u112 112),Z139,Z139⟩,Z1130,Z2014,Z3317⟩,⟨⟨Z401,Z4145,Z401,Z401⟩,Z1280,(R u109 Z2307 109),Z3616⟩,⟨Z700,Z1447,Z2678,Z3862⟩,⟨Z940,(R u98 Z1735 98),(R (R Z2959 u123 123) u125 125),Z3957⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4061,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1184,Z2064,Z3412⟩,⟨⟨(R u65 Z440 65),Z4166,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1322 82),(R u109 Z2362 109),Z3683⟩,⟨Z778,(R (R Z1499 u95 95) u125 125),(R u117 Z2745 117),Z3898⟩,⟨Z970,(R (R (R Z1798 u97 97) u103 103) u107 107),Z3001,(R Z3975 u79 79)⟩⟩,⟨⟨⟨Z308,(R Z4081 u107 107),Z308,Z308⟩,Z1213,(R u34 Z2137 34),Z3467⟩,⟨Z518,Z1375,(R u117 Z2525 117),Z3761⟩,⟨Z795,Z1533,(R u117 Z2789 117),Z3917⟩,⟨Z1023,(R u98 Z1841 98),Z3112,(R Z3996 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4026,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1095 18),(R u98 Z1948 98),Z3196⟩,⟨⟨Z377,(R Z4120 u107 107),Z377,Z377⟩,Z1247,Z2235,Z3561⟩,⟨Z650,Z1412,(R Z2643 u119 119),Z3828⟩,⟨(R u82 Z907 82),Z1643,(R (R Z2910 u119 119) u128 128),Z3941⟩⟩,⟨⟨⟨Z186,Z4046,Z186,Z186⟩,(R (R Z1154 u31 31) u55 55),Z2021,Z3324⟩,⟨⟨Z405,Z4149,Z405,Z405⟩,Z1288,(R u111 (R u109 Z2315 109) 111),Z3620⟩,⟨Z711,(R u61 Z1465 61),Z2682,Z3866⟩,⟨Z950,(R u98 Z1740 98),(R (R Z2964 u123 123) u125 125),(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4065,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1189,(R Z2089 u45 45),Z3437⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),Z2374,Z3703⟩,⟨Z782,Z1503,(R (R u117 Z2751 117) u125 125),Z3902⟩,⟨(R u18 Z981 18),(R u34 Z1812 34),Z3013,(R Z3980 u79 79)⟩⟩,⟨⟨⟨Z315,Z4097,Z315,Z315⟩,Z1217,(R u98 Z2154 98),Z3495⟩,⟨Z525,(R (R Z1390 u95 95) u123 123),(R u34 (R u18 Z2560 18) 34),Z3765⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),Z1538,Z2799,(R Z3921 u76 76)⟩,⟨Z1052,(R u117 (R u109 Z1886 109) 117),(R (R Z3119 u123 123) u128 128),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4013,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1063,(R u34 Z1912 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z329,(R Z4106 u103 103),Z329,Z329⟩,Z1225,(R (R Z2193 u47 47) u59 59),Z3506⟩,⟨(R (R (R Z561 u76 76) u79 79) u107 107),Z1398,(R u98 (R u82 Z2587 82) 98),Z3787⟩,⟨(R u18 (R u1 Z838 1) 18),Z1545,(R (R Z2880 u55 55) u64 64),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4032,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1113 82),(R (R Z1979 u47 47) u55 55),Z3223⟩,⟨⟨Z389,(R Z4135 u112 112),Z389,Z389⟩,Z1265,Z2242,Z3578⟩,⟨(R u109 Z663 109),Z1427,Z2653,Z3847⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R Z1657 u95 95) u128 128),(R u61 Z2919 61),Z3947⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4051,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1176 u95 95),Z2031,Z3335⟩,⟨⟨(R u1 Z420 1),Z4155,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u18 Z1303 18),Z2341,Z3641⟩,⟨Z735,Z1479,Z2695,Z3873⟩,⟨Z961,Z1752,Z2978,(R Z3966 u79 79)⟩⟩,⟨⟨⟨Z275,Z4072,Z275,Z275⟩,Z1197,(R u34 Z2119 34),Z3449⟩,⟨(R Z483 u2 2),Z1349,Z2450,Z3722⟩,⟨Z787,Z1515,Z2769,(R Z3909 u112 112)⟩,⟨(R u82 Z999 82),(R u98 Z1828 98),Z3086,Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4017,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,Z1929,(R u61 Z3182 61)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R Z4111 u103 103),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,Z1229,Z2224,Z3539⟩,⟨Z618,Z1402,(R (R Z2616 u55 55) u59 59),Z3793⟩,⟨(R u82 (R u65 Z864 65) 82),Z1552,Z2897,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4036,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),(R (R Z1984 u47 47) u55 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z396,(R Z4140 u112 112),Z396,Z396⟩,Z1273,(R u111 (R u109 Z2303 109) 111),Z3613⟩,⟨Z677,(R Z1441 u76 76),Z2670,Z3858⟩,⟨Z935,(R u34 (R u1 Z1669 1) 34),Z2947,Z3953⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4057,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2059 u103 103) u112 112),Z3378⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1311,Z2345,Z3670⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1496 u95 95) u125 125),(R u117 Z2732 117),(R Z3895 u76 76)⟩,⟨Z965,Z1770,Z2995,(R (R Z3972 u79 79) u112 112)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4077,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1210,(R u34 Z2128 34),Z3463⟩,⟨Z512,(R (R Z1367 u31 31) u59 59),(R (R Z2460 u47 47) u64 64),Z3758⟩,⟨Z791,Z1529,(R u117 Z2783 117),Z3914⟩,⟨(R u82 Z1011 82),(R u98 Z1838 98),(R (R Z3094 u59 59) u64 64),(R Z3993 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4022 u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1083 18),(R u98 Z1942 98),(R u61 Z3186 61)⟩,⟨⟨Z361,(R Z4116 u107 107),Z361,Z361⟩,Z1234,Z2230,Z3553⟩,⟨Z630,Z1407,Z2636,Z3816⟩,⟨(R u82 Z902 82),(R (R Z1629 u31 31) u64 64),(R (R Z2906 u119 119) u128 128),(R Z3938 u76 76)⟩⟩,⟨⟨⟨Z159,Z4042,Z159,Z159⟩,Z1135,Z2016,Z3318⟩,⟨⟨Z402,Z4146,Z402,Z402⟩,Z1282,(R u109 Z2309 109),Z3617⟩,⟨Z701,(R u61 Z1454 61),Z2679,Z3863⟩,⟨Z941,(R u98 Z1736 98),(R (R Z2960 u123 123) u125 125),Z3958⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4062,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1185,Z2067,Z3420⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1323 82),(R u109 Z2363 109),Z3684⟩,⟨Z779,Z1500,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3899⟩,⟨(R u18 Z972 18),Z1799,Z3003,(R Z3977 u79 79)⟩⟩,⟨⟨⟨Z309,(R Z4085 u112 112),Z309,Z309⟩,Z1214,(R u98 Z2145 98),Z3488⟩,⟨Z519,Z1381,(R Z2538 u97 97),Z3762⟩,⟨Z796,Z1534,Z2793,(R Z3918 u76 76)⟩,⟨Z1037,Z1850,Z3113,(R Z4000 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4027,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1103 82),(R u98 Z1950 98),(R Z3203 u64 64)⟩,⟨⟨Z378,(R Z4121 u107 107),Z378,Z378⟩,Z1248,Z2236,Z3563⟩,⟨(R u109 Z651 109),Z1413,(R (R Z2645 u119 119) u123 123),Z3829⟩,⟨(R u82 Z909 82),Z1646,(R Z2911 u128 128),Z3943⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u76 76),Z4047,(R (R Z188 u66 66) u76 76),(R (R Z188 u66 66) u76 76)⟩,(R (R Z1155 u31 31) u55 55),Z2025,Z3325⟩,⟨⟨Z406,Z4150,Z406,Z406⟩,(R u18 Z1290 18),(R u111 (R u109 Z2317 109) 111),Z3632⟩,⟨Z713,(R u61 Z1466 61),Z2690,Z3868⟩,⟨Z951,(R u98 Z1742 98),Z2965,(R Z3962 u79 79)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4067 u103 103),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1190,(R u109 Z2096 109),Z3439⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),Z2375,Z3706⟩,⟨Z783,Z1504,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3903⟩,⟨(R u18 Z982 18),(R u34 Z1813 34),Z3015,Z3981⟩⟩,⟨⟨⟨Z317,Z4099,Z317,Z317⟩,Z1218,(R u98 Z2157 98),Z3496⟩,⟨Z529,(R (R Z1392 u95 95) u123 123),(R u34 (R u18 Z2561 18) 34),Z3771⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),Z1539,Z2805,(R Z3922 u76 76)⟩,⟨(R u117 Z1053 117),(R u117 (R u109 Z1898 109) 117),(R (R Z3120 u123 123) u128 128),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4014,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u117 Z1064 117),(R u34 Z1916 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨Z332,(R Z4107 u103 103),Z332,Z332⟩,Z1226,(R (R Z2195 u47 47) u59 59),Z3517⟩,⟨(R (R (R Z563 u76 76) u79 79) u107 107),Z1399,Z2594,Z3789⟩,⟨(R u18 (R u1 Z840 1) 18),Z1546,(R (R Z2881 u55 55) u64 64),(R (R Z3928 u76 76) u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4033,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1114 82),(R Z1980 u47 47),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z393,(R Z4137 u112 112),Z393,Z393⟩,Z1267,(R (R (R Z2271 u76 76) u107 107) u112 112),Z3579⟩,⟨(R u109 Z664 109),Z1429,Z2655,Z3848⟩,⟨Z917,(R u34 (R u1 Z1663 1) 34),Z2922,(R Z3949 u103 103)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4053 u103 103),(R u1 Z207 1),(R u1 Z207 1)⟩,(R (R Z1177 u95 95) u119 119),Z2053,Z3337⟩,⟨⟨(R u1 Z421 1),Z4156,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u18 Z1305 18),Z2342,Z3642⟩,⟨(R Z746 u47 47),Z1481,Z2696,Z3874⟩,⟨Z962,Z1763,Z2990,(R Z3967 u79 79)⟩⟩,⟨⟨⟨Z276,Z4073,Z276,Z276⟩,Z1199,(R u34 Z2122 34),Z3452⟩,⟨(R Z484 u2 2),(R (R Z1363 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3724⟩,⟨Z788,Z1516,(R Z2778 u53 53),Z3910⟩,⟨(R u82 Z1000 82),(R u98 Z1829 98),Z3091,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4018,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u98 Z1932 98),(R u61 Z3183 61)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R Z4112 u103 103),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,Z1231,Z2226,Z3540⟩,⟨Z619,Z1403,(R (R Z2619 u55 55) u59 59),Z3799⟩,⟨(R u82 (R u65 Z866 65) 82),Z1606,Z2898,(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4038 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,Z2011,(R Z3228 u125 125)⟩,⟨⟨Z399,Z4141,Z399,Z399⟩,Z1274,(R u111 (R u109 Z2304 109) 111),Z3614⟩,⟨Z681,(R Z1444 u76 76),Z2671,Z3860⟩,⟨Z937,(R u34 Z1723 34),Z2948,Z3954⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4058,(R u65 Z226 65),(R u65 Z226 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2061 u103 103) u112 112),Z3395⟩,⟨⟨(R u65 Z434 65),Z4164,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1316 82),(R Z2354 u45 45),Z3672⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1497 u95 95) u125 125),(R u117 Z2733 117),Z3896⟩,⟨Z966,Z1782,Z2997,(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4078,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1211,(R u34 Z2134 34),Z3464⟩,⟨Z513,Z1369,Z2488,Z3759⟩,⟨Z792,Z1530,(R u117 Z2787 117),Z3915⟩,⟨(R u82 Z1012 82),(R u98 Z1839 98),(R (R Z3096 u59 59) u64 64),(R Z3994 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4023 u107 107),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1087 18),(R u98 Z1943 98),(R u61 Z3187 61)⟩,⟨⟨Z369,(R Z4117 u107 107),Z369,Z369⟩,Z1235,Z2231,Z3559⟩,⟨Z632,Z1410,(R (R Z2641 u119 119) u123 123),Z3823⟩,⟨(R u82 Z903 82),(R (R Z1630 u31 31) u64 64),(R (R Z2907 u119 119) u128 128),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R Z164 u2 2),Z4043,(R Z164 u2 2),(R Z164 u2 2)⟩,(R (R Z1151 u31 31) u55 55),Z2019,Z3321⟩,⟨⟨Z403,Z4147,Z403,Z403⟩,Z1285,(R u109 Z2311 109),Z3618⟩,⟨Z705,(R u61 Z1456 61),Z2680,Z3864⟩,⟨Z948,(R u98 Z1737 98),(R (R Z2961 u123 123) u125 125),Z3959⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4063,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1186,Z2068,Z3432⟩,⟨(R u65 Z446 65),(R u82 Z1325 82),(R u109 Z2364 109),Z3686⟩,⟨Z780,Z1501,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3900⟩,⟨(R u18 Z973 18),(R u34 Z1800 34),Z3004,(R Z3978 u79 79)⟩⟩,⟨⟨⟨Z310,Z4091,Z310,Z310⟩,Z1215,(R u98 Z2148 98),Z3489⟩,⟨Z522,(R Z1388 u95 95),(R u34 (R u18 Z2551 18) 34),Z3763⟩,⟨Z797,Z1535,Z2794,(R (R Z3919 u76 76) u79 79)⟩,⟨(R Z1048 u53 53),Z1852,Z3117,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4028,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1107 82),Z1959,Z3220⟩,⟨⟨Z381,(R Z4122 u107 107),Z381,Z381⟩,Z1260,Z2239,Z3572⟩,⟨Z652,Z1421,(R (R Z2646 u119 119) u123 123),Z3830⟩,⟨(R u82 Z910 82),(R (R Z1654 u95 95) u128 128),Z2912,Z3944⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4048,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,Z1156,Z2026,Z3327⟩,⟨⟨(R u1 Z411 1),Z4151,(R u1 Z411 1),(R u1 Z411 1)⟩,(R u18 Z1296 18),(R u109 Z2320 109),Z3635⟩,⟨Z720,(R u61 Z1467 61),Z2691,Z3870⟩,⟨Z952,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2966,(R Z3963 u79 79)⟩⟩,⟨⟨⟨Z244,(R Z4068 u107 107),Z244,Z244⟩,Z1191,(R u109 Z2109 109),Z3441⟩,⟨(R u65 Z452 65),Z1337,(R Z2381 u112 112),Z3716⟩,⟨Z784,Z1512,Z2753,Z3904⟩,⟨(R u18 Z985 18),(R u34 Z1814 34),Z3016,Z3982⟩⟩,⟨⟨⟨Z318,Z4101,Z318,Z318⟩,Z1222,(R u98 Z2160 98),Z3498⟩,⟨Z530,(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2577 82) 98),Z3773⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),Z1540,Z2859,(R Z3923 u76 76)⟩,⟨Z1057,Z1905,(R (R Z3122 u123 123) u128 128),Z4010⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
