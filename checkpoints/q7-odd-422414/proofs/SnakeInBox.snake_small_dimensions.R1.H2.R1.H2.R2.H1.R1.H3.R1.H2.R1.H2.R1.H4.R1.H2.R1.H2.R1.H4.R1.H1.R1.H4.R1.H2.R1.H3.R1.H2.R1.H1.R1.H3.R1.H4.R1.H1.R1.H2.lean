import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s2546959 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 138549069316126) (lf 155655) (lf 155655)) (lf 1482925) (lf 1876169) (lf 138005152948451)) (node (node (lf 87420906365067) (lf 13825998912) (lf 87420906365067) (lf 87420906365067)) (lf 1360113478899384334) (lf 114912858284177) (lf 139104127525053)) (node (lf 30238650327059) (lf 7852171315) (lf 1126020867820241050) (lf 3178821)) (node (lf 1288046537603203086) (lf 102816351084699) (lf 130857454813382) (lf 102264245534736))) (node (node (node (lf 13355786375) (lf 1335402) (lf 13355786375) (lf 13355786375)) (lf 1384489) (lf 15638012103) (lf 68727329415221)) (node (node (lf 6420178585566483398790) (lf 16912449603) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 62125695688721) (lf 1728595) (lf 3482023)) (node (lf 50029859676187) (lf 1499191) (lf 123709890977949) (lf 3408225)) (node (lf 35736342749209) (lf 68723839311925) (lf 59930564976683) (lf 11677319192))) (node (node (node (lf 9597722763) (lf 15369355310) (lf 9597722763) (lf 9597722763)) (lf 1400875) (lf 119860459298954) (lf 991287)) (node (node (lf 7674638256168252850316) (lf 136354072559706) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849681) (lf 1745107) (lf 3178789)) (node (lf 120407060603019) (lf 1515577) (lf 9298167940976811278492) (lf 3244397)) (node (lf 106113677910173) (lf 139101174472877) (lf 1135039063399366860) (lf 10469269532))) (node (node (node (lf 112709673787531) (lf 133053121708086) (lf 112709673787531) (lf 112709673787531)) (lf 7315365933) (lf 114912858267791) (lf 16846315739)) (node (node (lf 14161207443) (lf 16107044970) (lf 14161207443) (lf 14161207443)) (lf 92487031301390908245950482) (lf 2040033) (lf 3277107)) (node (lf 121506840682651) (lf 136902151184553) (lf 860261) (lf 3539321)) (node (lf 417827) (lf 106115288670369) (lf 132507057856689) (lf 10603487262)))) (node (node (node (node (lf 1204359) (lf 12215148598) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 125358554317000) (lf 134706483585203)) (node (node (lf 96216999387271) (lf 12885770304) (lf 96216999387271) (lf 96216999387271)) (lf 1071953480082866342) (lf 132506252353741) (lf 1139548160517701820)) (node (lf 10671546515) (lf 7852171285) (lf 53332555817045) (lf 3342661)) (node (lf 87421577519247) (lf 1126003273486450858) (lf 130857051930790) (lf 119856431841296))) (node (node (node (lf 11208417415) (lf 16241680498) (lf 11208417415) (lf 11208417415)) (lf 3825606697) (lf 14027399305) (lf 136905641320661)) (node (node (lf 7600842271574581174406) (lf 1876174) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 35737416572945) (lf 16309199059) (lf 3244301)) (node (lf 32437673615379) (lf 3691405351) (lf 121510733389981) (lf 3539297)) (node (lf 53330676293663) (lf 106115557187765) (lf 1630361895557480490) (lf 548888))) (node (node (node (lf 10403045515) (lf 136351119769646) (lf 10403045515) (lf 10403045515)) (lf 58827831861259) (lf 7315496973) (lf 8121131113)) (node (node (lf 1812111379) (lf 131956428636256) (lf 1812111379) (lf 1812111379)) (lf 106114751733905) (lf 2007253) (lf 3309861)) (node (lf 102815008776331) (lf 35737953542169) (lf 193520556802128) (lf 3375473)) (node (lf 123708011454623) (lf 7084401006900703232156) (lf 1974511) (lf 102265050841116))) (node (node (node (lf 112710479126669) (lf 12482797626) (lf 112710479126669) (lf 112710479126669)) (lf 11611234445) (lf 1071970524325265550) (lf 2072701)) (node (node (lf 7748434236364146507923) (lf 133057014022256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 133603213615283) (lf 136354475966664) (lf 3359035)) (node (lf 121508719763613) (lf 1116998273120780456) (lf 1908965) (lf 3391869)) (node (lf 1466531) (lf 106115221553312) (lf 1085498367919587504) (lf 102265185058846)))) (node (node (node (node (lf 1335443) (lf 1335363) (lf 1335443) (lf 1335443)) (lf 100616656707719) (lf 1695943) (lf 133605898215603)) (node (node (lf 113811198713999) (lf 138551351017536) (lf 113811198713999) (lf 113811198713999)) (lf 1071952929991475342) (lf 123709085524113) (lf 3162371)) (node (lf 12282224791) (lf 16443154611) (lf 68725718605909) (lf 3277139)) (node (lf 87971601760398) (lf 1548349) (lf 16712081641) (lf 131951059927056))) (node (node (node (lf 110512261177481) (lf 100067235512366) (lf 110512261177481) (lf 110512261177481)) (lf 12416524455) (lf 58829979607051) (lf 139104933028053)) (node (node (lf 82209907429036952849055752) (lf 16644685944) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 106114751783085) (lf 14698569875) (lf 3490073)) (node (lf 50031738740763) (lf 101717107957911) (lf 139103322218701) (lf 3211625)) (node (lf 35736342732817) (lf 103916399665309) (lf 68727060930637) (lf 827416))) (node (node (node (lf 13624369291) (lf 12214362166) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 13758980237) (lf 16712114409)) (node (node (lf 3422773267) (lf 1876074) (lf 3422773267) (lf 3422773267)) (lf 7084346957107568115856) (lf 1728711) (lf 3309863)) (node (lf 120409073868939) (lf 66524816023577) (lf 1585320401323032608) (lf 3506545)) (node (lf 123708011454609) (lf 1581121) (lf 1958063) (lf 119857237147676))) (node (node (node (lf 918828891648401546) (lf 12483076154) (lf 918828891648401546) (lf 918828891648401546)) (lf 15906250925) (lf 62128917192777) (lf 1711436585663037500)) (node (node (lf 117110136348821) (lf 138554706460786) (lf 117110136348821) (lf 117110136348821)) (lf 133602945163411) (lf 1558296054712582170) (lf 3522875)) (node (lf 8117414157133615939724) (lf 1414163272303001642) (lf 15638225095) (lf 3539325)) (node (lf 434217) (lf 598083) (lf 1085497268139327664) (lf 119857371365406)))) (node (node (node (node (lf 2617368583) (lf 14631067738) (lf 2617368583) (lf 2617368583)) (lf 12282355879) (lf 7047094345) (lf 1099011914909499570)) (node (node (lf 96217938911367) (lf 868419) (lf 96217938911367) (lf 96217938911367)) (lf 26941189333009) (lf 8265082710607389065360) (lf 3260675)) (node (lf 10330428900450345598996) (lf 12685058197) (lf 68725987057693) (lf 3490139)) (node (lf 18144022470673) (lf 68723839311931) (lf 16712016041) (lf 10469212184))) (node (node (node (lf 1812045835) (lf 13825851438) (lf 1812045835) (lf 1812045835)) (lf 11879653513) (lf 113813212455051) (lf 9150688575524852891828)) (node (node (lf 114910844690577) (lf 15369715802) (lf 114910844690577) (lf 114910844690577)) (lf 97318524493969) (lf 1744981) (lf 3408159)) (node (lf 120407194837147) (lf 101167352135830) (lf 139103053652125) (lf 3391851)) (node (lf 53328528744465) (lf 139100906021021) (lf 139104396091597) (lf 16241279000))) (node (node (node (lf 9887797121270329483274) (lf 12214640694) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 1417261) (lf 15906611405) (lf 136905574121656)) (node (node (lf 12013707411) (lf 16643981413) (lf 12013707411) (lf 12013707411)) (lf 8855301943827497287824) (lf 14094483606) (lf 3457327)) (node (lf 8043618172539877081226) (lf 106115288719529) (lf 1859683) (lf 3342709)) (node (lf 1008911880453079184) (lf 1441187618644951072) (lf 1657386792527921200) (lf 131951865233436))) (node (node (node (lf 17043571204103) (lf 133053390143546) (lf 17043571204103) (lf 17043571204103)) (lf 8707709976289488486540) (lf 132505178595533) (lf 139105067180253)) (node (lf 1237015) (lf 8929061900174174208146) (lf 121510733373595) (lf 3473729)) (node (lf 17044242358287) (lf 103916399648939) (lf 16040878279) (lf 86871082516496)) (node (lf 1482915) (lf 696393) (lf 7852679219) (lf 10604068894))))) (node (node (node (node (node (lf 548871) (lf 11677319203) (lf 548871) (lf 548871)) (lf 1876141) (lf 1745101) (lf 138005152948403)) (node (node (lf 96216999387275) (lf 119859653066816) (lf 96216999387275) (lf 96216999387275)) (lf 1360112928808026126) (lf 132506252353743) (lf 1139548161054703836)) (node (lf 30238650327047) (lf 4094107701) (lf 1126020867820175514) (lf 3195205)) (node (lf 88521357615255) (lf 138001260109979) (lf 130857454813350) (lf 105562780467216))) (node (node (node (lf 10134610055) (lf 16107044899) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 13490512009) (lf 68727597867061)) (node (node (lf 7600770206283894702214) (lf 14631419994) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 35737416605713) (lf 63228026200147) (lf 3514795)) (node (lf 50029725442067) (lf 3825655859) (lf 139103053766869) (lf 3473761)) (node (lf 53328528793625) (lf 68723839311917) (lf 1630362445917470794) (lf 12214255640))) (node (node (node (lf 10403029131) (lf 11677810734) (lf 10403029131) (lf 10403029131)) (lf 32438747504683) (lf 119860593516682) (lf 942135)) (node (node (lf 7674638256168252850312) (lf 138553095848026) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 14832804051) (lf 3195173)) (node (lf 120409073885339) (lf 35737953558553) (lf 9298154428528259072156) (lf 3260781)) (node (lf 123705863954589) (lf 139101174472861) (lf 1135039063399366828) (lf 10940022812))) (node (node (node (lf 95118293049483) (lf 136351656640566) (lf 95118293049483) (lf 95118293049483)) (lf 7315234829) (lf 1071971074416656582) (lf 16846315707)) (node (node (lf 12013756563) (lf 16241279082) (lf 12013756563) (lf 12013756563)) (lf 102816619602099) (lf 2040009) (lf 3309875)) (node (lf 103914386186381) (lf 864792845495992488) (lf 893029) (lf 3187075)) (node (lf 811043) (lf 106115490054320) (lf 132507057660081) (lf 10940039198)))) (node (node (node (node (lf 1335431) (lf 12482723875) (lf 1335431) (lf 1335431)) (lf 10846928731713944436742) (lf 13893181639) (lf 138005018599635)) (node (node (lf 113809185431687) (lf 131954281152576) (lf 113809185431687) (lf 113809185431687)) (lf 8781442908838841073806) (lf 123709085556881) (lf 1139544861982818492)) (node (lf 12282159251) (lf 12416622771) (lf 53332555817037) (lf 3162443)) (node (lf 720663361889681550) (lf 1126003273486450842) (lf 1908841) (lf 123154966773776))) (node (node (node (lf 13355901063) (lf 16643981347) (lf 13355901063) (lf 13355901063)) (lf 7046832169) (lf 1908937) (lf 136905641320629)) (node (node (lf 7600842271574514024582) (lf 1687658) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 62126769446953) (lf 14295916691) (lf 3457297)) (node (lf 50029859659795) (lf 3691405335) (lf 139103053766813) (lf 3309923)) (node (lf 18143888220177) (lf 106115557187757) (lf 1941613) (lf 1687576))) (node (node (node (lf 11476787339) (lf 138550143057966) (lf 11476787339) (lf 11476787339)) (lf 90068884478223274941366282) (lf 14027432139) (lf 8121131065)) (node (node (lf 3422724115) (lf 133055940280416) (lf 3422724115) (lf 3422724115)) (lf 132504104607913) (lf 1745045) (lf 3326245)) (node (lf 120407194820747) (lf 66524816023605) (lf 193520556802080) (lf 3408241)) (node (lf 106113677893777) (lf 9298023808194401697964) (lf 16175194319) (lf 105563585773596))) (node (node (node (lf 112711552966797) (lf 13825949754) (lf 112711552966797) (lf 112711552966797)) (lf 15906218155) (lf 1712209) (lf 68727329366109)) (node (node (lf 1220629) (lf 136355548954736) (lf 1220629) (lf 1220629)) (lf 133602810945683) (lf 1794139) (lf 3391803)) (node (lf 6936696433977169445004) (lf 1116998273120764072) (lf 1941733) (lf 3416479)) (node (lf 1859747) (lf 614467) (lf 8892402629997261095088) (lf 105563719991326)))) (node (node (node (node (lf 89070240874630) (lf 1687587) (lf 89070240874630) (lf 89070240874630)) (lf 12282306727) (lf 13893165191) (lf 1126034063570518226)) (node (node (lf 96217938911371) (lf 1687619) (lf 96217938911371) (lf 96217938911371)) (lf 1450033) (lf 132505178546321) (lf 3187075)) (node (lf 12282159239) (lf 12685090997) (lf 68725718605853) (lf 3359067)) (node (lf 87421510402190) (lf 35738222026805) (lf 16175145161) (lf 133050571571216))) (node (node (node (lf 109962438189190) (lf 102266258800686) (lf 109962438189190) (lf 109962438189190)) (lf 11342766217) (lf 12175256454401242972170) (lf 139104933028021)) (node (node (lf 97317584773263) (lf 16913121404) (lf 97317584773263) (lf 97317584773263)) (lf 97318524526737) (lf 16309182611) (lf 3391773)) (node (lf 87421711769747) (lf 101717107859607) (lf 123709890863261) (lf 3309929)) (node (lf 53328528777233) (lf 139100906021045) (lf 68727060930605) (lf 1875992))) (node (node (node (lf 13624500363) (lf 13825916982) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 14832771277) (lf 136905641238713)) (node (node (lf 5570453523) (lf 16108003440) (lf 5570453523) (lf 5570453523)) (lf 8855301943827497320616) (lf 1728663) (lf 3244331)) (node (lf 6862900449933387776138) (lf 94300641405253634983526424) (lf 15101304993) (lf 3539313)) (node (lf 864779649745649808) (lf 1441187618913452080) (lf 16040714415) (lf 123155772080156))) (node (node (node (lf 918828892453707914) (lf 15369453626) (lf 918828892453707914) (lf 918828892453707914)) (lf 12684992653) (lf 53331750363153) (lf 1711436585662906428)) (node (node (lf 116558702747794) (lf 138555109113976) (lf 116558702747794) (lf 116558702747794)) (lf 133603213598867) (lf 1558295504352788506) (lf 3350935)) (node (lf 8117414155484147122316) (lf 1414163272303001626) (lf 15638225063) (lf 3383707)) (node (lf 10773348927599370633250) (lf 630851) (lf 1990771) (lf 123155906297886)))) (node (node (node (node (lf 2617434119) (lf 15033720928) (lf 2617434119) (lf 2617434119)) (lf 11745419399) (lf 5436416009) (lf 1126033512673722546)) (node (node (lf 113810124955783) (lf 16107044931) (lf 113810124955783) (lf 113810124955783)) (lf 62125695688745) (lf 8855446076609906966672) (lf 3293443)) (node (lf 10330428900450345598984) (lf 16443220149) (lf 123709890978005) (lf 3539291)) (node (lf 35736342749213) (lf 68723570860085) (lf 136905372803273) (lf 10603446296))) (node (node (node (lf 2885787659) (lf 119858445107246) (lf 2885787659) (lf 2885787659)) (lf 15637815465) (lf 120410282221707) (lf 9298262528114529304756)) (node (node (lf 6493974569610265067656) (lf 14630600794) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849705) (lf 7852433491) (lf 3473695)) (node (lf 102814874558611) (lf 828762948696850582) (lf 9298167940976811344076) (lf 3457387)) (node (lf 53330676293657) (lf 106115557138589) (lf 139104396091565) (lf 16643981336))) (node (node (node (lf 9887797121271134789642) (lf 15369420854) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094009387) (lf 14832738445) (lf 16980599027)) (node (node (lf 14161191059) (lf 16644874360) (lf 14161191059) (lf 14161191059)) (lf 8855301943827363070096) (lf 1843413) (lf 3506479)) (node (lf 1286173) (lf 136902151184567) (lf 13060808269526108487714) (lf 3162487)) (node (lf 1008911880453062800) (lf 11806208974138999439392) (lf 1657386792527724592) (lf 133051376877596))) (node (node (node (lf 25840603766799) (lf 136351925076026) (lf 25840603766799) (lf 25840603766799)) (lf 1433647) (lf 114912858316945) (lf 139105067180221)) (node (lf 17044108140563) (lf 8929061901273685835922) (lf 138003407855819) (lf 3506497)) (node (lf 1288047087694594070) (lf 103916399648923) (lf 16040878247) (lf 10939924496)) (node (lf 1417385) (lf 11953940565911115726914) (lf 64329148424243) (lf 131951999451166))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11678277678) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 1876173) (lf 134706483716307)) (node (node (lf 113809185431691) (lf 123158187999296) (lf 113809185431691) (lf 113809185431691)) (lf 97318524477583) (lf 123709085573265) (lf 1139548161054703804)) (node (lf 10256632912558071889926) (lf 7852204085) (lf 1126020317460381850) (lf 3227973)) (node (lf 88521357615247) (lf 138001260044443) (lf 127558517047462) (lf 9664225296))) (node (node (node (lf 11208351879) (lf 16107462768) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 1712329) (lf 112434528969722038816768052)) (node (node (lf 7600842263877932630150) (lf 15034073184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 62126769446957) (lf 12470512450370236071954) (lf 3547567)) (node (lf 32437539397643) (lf 3825655847) (lf 121510733455517) (lf 3490145)) (node (lf 35736342749201) (lf 68723839311901) (lf 1630362445917470762) (lf 12482723864))) (node (node (node (lf 11476770955) (lf 131953073193006) (lf 11476770955) (lf 11476770955)) (lf 58827831877675) (lf 1679437) (lf 205616728391734)) (node (node (lf 7674638256168252833928) (lf 15369764960) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607917) (lf 16443416787) (lf 3227941)) (node (lf 102815008776339) (lf 66524816023607) (lf 9298167940976408625308) (lf 3342701)) (node (lf 106113677910161) (lf 139100905971869) (lf 1080994217999302828) (lf 95667980976156))) (node (node (node (lf 112710479093899) (lf 138550679928886) (lf 112710479093899) (lf 112710479093899)) (lf 11879686315) (lf 1071971074416656526) (lf 16846119099)) (node (node (lf 14161240211) (lf 16643981418) (lf 14161240211) (lf 14161240211)) (lf 100617462112403) (lf 16711950549) (lf 3326259)) (node (lf 121508719730843) (lf 1116998273120780468) (lf 958565) (lf 3219847)) (node (lf 1368227) (lf 106115490054304) (lf 132506789224625) (lf 95668115193886)))) (node (node (node (node (lf 1204363) (lf 12483584058) (lf 1204363) (lf 1204363)) (lf 100617059377319) (lf 13893181639) (lf 138005018599603)) (node (node (lf 96217938927759) (lf 133053792796736) (lf 96217938927759) (lf 96217938927759)) (lf 1071953480082866318) (lf 132505178579089) (lf 2056431)) (node (lf 100615985488007) (lf 12685058227) (lf 68725987057755) (lf 3244363)) (node (lf 87971601793174) (lf 1126003273486385306) (lf 66528037642281) (lf 15369109520))) (node (node (node (lf 13356032135) (lf 16644333688) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 1646729) (lf 139104664576213)) (node (node (lf 1187857) (lf 16107815024) (lf 1187857) (lf 1187857)) (lf 62125695639569) (lf 133605361361107) (lf 3522833)) (node (lf 32437673615371) (lf 3691307031) (lf 139103322218709) (lf 3342691)) (node (lf 35736342732825) (lf 106115557187741) (lf 68727060930667) (lf 14630469656))) (node (node (node (lf 13624270987) (lf 102266795671606) (lf 13624270987) (lf 13624270987)) (lf 102816082665643) (lf 14832738507) (lf 8121032761)) (node (node (lf 1812127763) (lf 136354475212896) (lf 1812127763) (lf 1812127763)) (lf 132503030800529) (lf 16443482325) (lf 3162407)) (node (lf 120409073901723) (lf 35737953443865) (lf 1585320401323032608) (lf 3457393)) (node (lf 123705863938193) (lf 9298010295745849426076) (lf 16175194287) (lf 10469531676))) (node (node (node (lf 774704907479523466) (lf 119859250413626) (lf 774704907479523466) (lf 774704907479523466)) (lf 12685025453) (lf 62128917192781) (lf 68726792364093)) (node (node (lf 15944596496403) (lf 138554572243056) (lf 15944596496403) (lf 15944596496403)) (lf 102816619585683) (lf 1558296054712647754) (lf 3473723)) (node (lf 8117288054694580748428) (lf 1531963) (lf 2007269) (lf 3473789)) (node (lf 434211) (lf 680003) (lf 1085498367919390896) (lf 10603749406)))) (node (node (node (node (lf 1006706695) (lf 1687715) (lf 1006706695) (lf 1006706695)) (lf 11342766215) (lf 13893165191) (lf 1126034063570518194)) (node (node (lf 113810124955787) (lf 14630469699) (lf 113810124955787) (lf 113810124955787)) (lf 35737416622125) (lf 132506252353681) (lf 3195139)) (node (lf 819742003734659206) (lf 12416622741) (lf 68725987057749) (lf 3391835)) (node (lf 1318945) (lf 35738222026797) (lf 16175145129) (lf 136349106503696))) (node (node (node (lf 109962438246537) (lf 105564793733166) (lf 109962438246537) (lf 109962438246537)) (lf 15637749927) (lf 12175328511995280900106) (lf 136905641074869)) (node (node (lf 114909770817679) (lf 123159932829786) (lf 114909770817679) (lf 114909770817679)) (lf 132503030849709) (lf 133605361344659) (lf 3522845)) (node (lf 87421711769739) (lf 100617327796375) (lf 139103322218653) (lf 3342697)) (node (lf 53330676293661) (lf 103916399599773) (lf 110016382146554406048989228) (lf 868376))) (node (node (node (lf 7453250302387237781643) (lf 119858981978166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 783720904639398026) (lf 15906513101) (lf 16712114361)) (node (node (lf 10134659219) (lf 16241279077) (lf 10134659219) (lf 10134659219)) (lf 8855234388183685070992) (lf 1630359) (lf 3359023)) (node (lf 8043492070650799079562) (lf 106115288719541) (lf 15101206689) (lf 3277173)) (node (lf 1008894837821505680) (lf 1441187618913452064) (lf 1974385) (lf 15369207836))) (node (node (node (lf 1171471) (lf 12483117114) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 62128917192721) (lf 1711436585126035516)) (node (lf 116560313360530) (lf 6863008549520194945170) (lf 138003542139091) (lf 3375425)) (node (lf 8117414157133615890572) (lf 1414163272302936090) (lf 16040927399) (lf 9663873040)) (node (lf 1384611) (lf 696387) (lf 7852679267) (lf 10604027934)))) (node (node (node (node (lf 9597689991) (lf 1335397) (lf 9597689991) (lf 9597689991)) (lf 12282290311) (lf 7047028745) (lf 2007157)) (node (node (lf 113811198697607) (lf 16241279043) (lf 113811198697607) (lf 113811198697607)) (lf 35737416622097) (lf 8855446076609906933904) (lf 3326211)) (node (lf 1269787) (lf 16443154581) (lf 123709890977997) (lf 3318163)) (node (lf 53328528793629) (lf 68723570860077) (lf 136905372803241) (lf 286744))) (node (node (node (lf 1812062219) (lf 123156980039726) (lf 1812062219) (lf 1812062219)) (lf 12416524425) (lf 120410416439435) (lf 9298276040562678857908)) (node (node (lf 7674566190327676371080) (lf 131956025983066) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783057) (lf 5704933397) (lf 3490079)) (node (lf 120407060603027) (lf 101167352037526) (lf 8265136760400524181660) (lf 3506539)) (node (lf 53330676293649) (lf 139101174472885) (lf 132507057627309) (lf 16912449560))) (node (node (node (lf 86321394720907) (lf 12214681654) (lf 86321394720907) (lf 86321394720907)) (lf 7315234859) (lf 15906480269) (lf 16980599003)) (node (node (lf 10403111059) (lf 16912449637) (lf 10403111059) (lf 10403111059)) (lf 1466419) (lf 2040021) (lf 3522863)) (node (lf 85837127663781805736280084) (lf 136901614297257) (lf 133056209641634) (lf 3211639)) (node (lf 319523) (lf 106115557171377) (lf 1657386792259289136) (lf 136349911810076))) (node (node (node (lf 25840603750411) (lf 138550948364346) (lf 25840603750411) (lf 25840603750411)) (lf 1360113478899417126) (lf 123709085573321) (lf 139104664527037)) (node (lf 17044108140551) (lf 3825639475) (lf 1126020867820241098) (lf 3522881)) (node (lf 1288047087694594062) (lf 138001394393267) (lf 15235342503) (lf 95667175669776)) (node (lf 1482921) (lf 1679561) (lf 7718330419) (lf 133051511095326))))) (node (node (node (node (node (lf 1138823) (lf 12214255651) (lf 1138823) (lf 1138823)) (lf 1026919682631073954) (lf 1876181) (lf 134706483716275)) (node (node (lf 87420906365063) (lf 15369502784) (lf 87420906365063) (lf 87420906365063)) (lf 96218744414351) (lf 132505178595473) (lf 1139548161054572732)) (node (lf 100615985488019) (lf 7852236853) (lf 1810525) (lf 3293509)) (node (lf 88521357582479) (lf 846779546229620890) (lf 130857454583974) (lf 13825605648))) (node (node (node (lf 13355835527) (lf 16241279011) (lf 13355835527) (lf 13355835527)) (lf 7046766631) (lf 15638077641) (lf 139104933028083)) (node (node (lf 7600842271574581174410) (lf 1687653) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 62125695672337) (lf 14698586323) (lf 3178765)) (node (lf 50031738724379) (lf 3825655831) (lf 139103053766861) (lf 3514795)) (node (lf 53328528793617) (lf 68723570810909) (lf 1630362445917274154) (lf 12885426200))) (node (node (node (lf 13624254603) (lf 133052584837166) (lf 13624254603) (lf 13624254603)) (lf 58827831894059) (lf 6241787981) (lf 2039929)) (node (node (lf 1204243) (lf 15033253984) (lf 1204243) (lf 1204243)) (lf 132503030833297) (lf 1810645) (lf 3260709)) (node (lf 120407194820755) (lf 66524279136281) (lf 1843297) (lf 3285391)) (node (lf 123705863954577) (lf 139100905906333) (lf 1135037413527748780) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 105565599039546) (lf 95118293082253) (lf 95118293082253)) (lf 12684992683) (lf 1071971074416623758) (lf 1135045111048782010)) (node (node (lf 14161436819) (lf 16912449642) (lf 14161436819) (lf 14161436819)) (lf 133602945179827) (lf 16711950537) (lf 3211577)) (node (lf 103914654638229) (lf 1116994424628740264) (lf 1876195) (lf 3375485)) (node (lf 1400995) (lf 106115489988768) (lf 1085498367919587536) (lf 100066161770526)))) (node (node (node (node (lf 1335435) (lf 12886237248) (lf 1335435) (lf 1335435)) (lf 11745435815) (lf 1646791) (lf 138005018468531)) (node (node (lf 113810124972175) (lf 136352327729216) (lf 113810124972175) (lf 113810124972175)) (lf 1071953480082833550) (lf 132506252353737) (lf 2048238)) (node (lf 10671546503) (lf 12148170901) (lf 53332555816989) (lf 3162451)) (node (lf 87971601793166) (lf 1126002723126591642) (lf 13282196222757233557544) (lf 9664544784))) (node (node (node (lf 7305658333200028598407) (lf 16912769148) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11879653543) (lf 1663051) (lf 139104664576181)) (node (node (lf 82209907429036952849072140) (lf 16242032754) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 62126769446929) (lf 16309248211) (lf 3211543)) (node (lf 50029859659787) (lf 101717107957927) (lf 123709890928797) (lf 3178857)) (node (lf 53328528777241) (lf 139101174472891) (lf 68726792478765) (lf 15033171992))) (node (node (node (lf 11476885643) (lf 105565330604086) (lf 11476885643) (lf 11476885643)) (lf 96218878664843) (lf 15906480331) (lf 1693419988130267192)) (node (node (lf 3422740499) (lf 138553498501216) (lf 3422740499) (lf 3422740499)) (lf 132504104607889) (lf 14832803989) (lf 3211559)) (node (lf 120409073868947) (lf 66524816023593) (lf 193520556703776) (lf 3482023)) (node (lf 123708011454621) (lf 9298023808193998979228) (lf 1958095) (lf 13825703964))) (node (node (node (lf 918820095555379338) (lf 123157785346106) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686285) (lf 53331750395921) (lf 1711436585663037532)) (node (node (lf 99516339626131) (lf 136355683172466) (lf 99516339626131) (lf 99516339626131)) (lf 133603213631667) (lf 1558296054712647706) (lf 3506491)) (node (lf 8117414157133615939732) (lf 33539064422427) (lf 16040927459) (lf 3506557)) (node (lf 368681) (lf 811075) (lf 1085498367650955440) (lf 13825720350)))) (node (node (node (node (lf 1543626759) (lf 14630469667) (lf 1543626759) (lf 1543626759)) (lf 100617059360903) (lf 1630343) (lf 1126034063570387122)) (node (node (lf 113811198697611) (lf 15033172035) (lf 113811198697611) (lf 113811198697611)) (lf 35737416622121) (lf 8855446076609906966728) (lf 3227907)) (node (lf 31337759301653) (lf 16443187381) (lf 68725987057741) (lf 3473755)) (node (lf 18144022470681) (lf 35738222026781) (lf 16712016073) (lf 138548129792016))) (node (node (node (lf 1138699) (lf 11677491246) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 120410416455883) (lf 9298276040563618513076)) (node (node (lf 114910844559503) (lf 14630559834) (lf 114910844559503) (lf 114910844559503)) (lf 106114751783081) (lf 1089990970819895442) (lf 3359007)) (node (lf 102815008792731) (lf 101167352135846) (lf 139103053717661) (lf 3359083)) (node (lf 35736342700049) (lf 139100906021037) (lf 110016824868412175078228012) (lf 16107044888))) (node (node (node (lf 1155085) (lf 123157516910646) (lf 1155085) (lf 1155085)) (lf 837764100167843978) (lf 14027432077) (lf 16712016057)) (node (node (lf 10403094675) (lf 16242221170) (lf 10403094675) (lf 10403094675)) (lf 8855301943827497320592) (lf 14161600663) (lf 3408175)) (node (lf 8043618171440365453450) (lf 136901614297269) (lf 123709823778976) (lf 3309941)) (node (lf 1008911880453079196) (lf 1441187618913386528) (lf 1657386792527921232) (lf 10469851164))) (node (node (node (lf 17043571204107) (lf 131953878499386) (lf 17043571204107) (lf 17043571204107)) (lf 15906218125) (lf 123709085573325) (lf 139105067245757)) (node (lf 116560313417877) (lf 8929043885775664726162) (lf 121510733439131) (lf 3408193)) (node (lf 1302559) (lf 1414162721943142426) (lf 15637995687) (lf 85771570872336)) (node (lf 1417379) (lf 630857) (lf 7852679251) (lf 15369224222)))) (node (node (node (node (lf 11208302727) (lf 1876131) (lf 11208302727) (lf 11208302727)) (lf 6715398561535624495238) (lf 1646791) (lf 68727597867123)) (node (node (lf 113811198828687) (lf 16643981379) (lf 113811198828687) (lf 113811198828687)) (lf 62126769446959) (lf 8855446076609772716176) (lf 3350935)) (node (lf 32437673631771) (lf 9002857885867424759956) (lf 139103322218715) (lf 3375457)) (node (lf 18144022437905) (lf 68723570860061) (lf 9150666052578913616040) (lf 1335320))) (node (node (node (lf 2885902347) (lf 11677769774) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 113263389532298) (lf 991347)) (node (node (lf 7674638247921714299016) (lf 133055537627226) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 132504104607919) (lf 6241820693) (lf 3522847)) (node (lf 102814874558603) (lf 100617260679318) (lf 9298167940976811344028) (lf 3539307)) (node (lf 88521357631633) (lf 106115557073053) (lf 139104127393965) (lf 86871887822876))) (node (node (node (lf 95117487743115) (lf 131953610063926) (lf 95117487743115) (lf 95117487743115)) (lf 4094042157) (lf 8707854109071898132620) (lf 16980598971)) (node (node (lf 12013723795) (lf 16913309820) (lf 12013723795) (lf 12013723795)) (lf 63225878470707) (lf 1843401) (lf 3162419)) (node (lf 85837127663781805736280076) (lf 136902151184565) (lf 827491) (lf 3252619)) (node (lf 352291) (lf 106115557171361) (lf 132507057856721) (lf 138548935098396))) (node (node (node (lf 25840603750407) (lf 12885450816) (lf 25840603750407) (lf 25840603750407)) (lf 1360113478899417102) (lf 132505178595529) (lf 139104664395965)) (node (lf 30238650343447) (lf 4094074931) (lf 990912328639266970) (lf 3547567)) (node (lf 1288047087694561294) (lf 138001394393259) (lf 16040648871) (lf 100065222246416)) (node (lf 1876137) (lf 1745097) (lf 7718199347) (lf 136350046027806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23d63c582a11079 0x20d22dbc5630b6d 0x1e0a47bc2a1055e 0x23de47b877d053e) (w 0x1ada47cc4250811 0x23ee37a86b78ee6 0x1dcc37a48fd82f6 0x240647d83d691ff)) (q (w 0x6a4481c13102f5 0x241646087ff10f6 0x1bea37ec6a50df9 0x241e35e83d90d46) (w 0x13a2484c13110dd 0x1dcc36a490b884a 0x243e0d4854e921b 0x5fc488c6b70e3d))) (q (q (w 0x1ba63b986e89227 0x11d43bc49158e3e 0x23fc36a49178ff6 0x23fe1a083388dab) (w 0x23e248cc2350b3d 0x246e23388f98896 0x247623d84810811 0x1afa48fc4390811)) (q (w 0x24343a446bf8d4a 0x248e14f83d89243 0x249645e850f0fb1 0x249e36c874f0d75) (w 0x153a494c3970fb1 0x5f2495c4750372 0x24be0d4892d8262 0x9fa48dc91b08d1)))) (q (q (q (w 0x6943c54931848e 0xbcc00949338352 0x1214233493583d2 0x24e60e38190926f) (w 0x1b0436fc7630dbd 0x64a49dc1f305c2 0x10e4231493d8222 0x25061cc83d2927f)) (q (w 0x17624a1c3170c79 0xca14dc29b0b1a 0x1a3449f458d803e 0x2516493817c927f) (w 0x251e0d180ff02fd 0x1a124a4c30b05e9 0x1bd24a5c26704d6 0x7240c8494d8dd2))) (q (q (w 0x1a8436c8280929f 0x5fc4a9c6bb12a3 0x255e26088f892ab 0x185a4acc2190b05) (w 0x23ec0bf495b8c4e 0x1dac390495d87ae 0x27c0c7495f8ed2 0x258e04f885292c3)) (q (w 0x1bec4b2c7270e49 0xfa24b4c54d12cf 0x24442a6496b8596 0x1da43b586f692db) (w 0x4a4b8c3d712df 0x1c4a4b9c13d0282 0x25d638f87138ee6 0x1baa4bbc6a30ddd))))) (q (q (q (q (w 0x25ee35c89798ed6 0x21b24bbc9770e31 0x4a4b9c80d12e6 0x4ec09f88199032) (w 0x1d9a4b9c9730286 0x20bc009497d8e26 0x203e407801292ff 0x4a40dc81b0025)) (q (w 0x9b41e6480d901a 0x118a4c0c3e507d2 0x14b420449838822 0x91c3fc49858a62) (w 0x262613883e6930f 0x140a4c5c3c10d12 0x263632e8527086e 0x1b624c7c96707ad))) (q (q (w 0x254437c46d98d42 0x229404f883c92a3 0x264e23b84089323 0xdca40fc81f0025) (w 0x15b4341499585ba 0x115434149978ad6 0x22c432088529333 0x202640480129337)) (q (w 0xa3236ec6a50db9 0xac41f3499d849e 0xcfa4d0c3c1133f 0x174434749a38432) (w 0x269e2938408934b 0x1af24d4c76b0ed1 0xac410346a38d46 0x26ae04f828c8d7b)))) (q (q (q (w 0x1a124d6c70107f5 0x81a4d7c56b0ada 0x1ffa417c8df105e 0x1b2a4d8c7e70c82) (w 0x63a34fc1f30d3e 0xadc35e46cb8126 0xf8c13283888d7b 0x15b430a49b38756)) (q (w 0x26de025838e936b 0xa044dcc90d0e3d 0x26f604a880e9377 0x26fe04a80931071) (w 0x27060f281e9067d 0x22024e1c0930325 0x27c0c949bd937a 0x213c320888e938b))) (q (q (w 0x215c32088cc938f 0x272e15f83e29393 0x18522a8c95f0aa1 0x197434749cd8c4e) (w 0x27464a883d6939f 0x1c524e9c1470319 0x104423349d58ed6 0x123c454898493af)) (q (w 0xb141f349d98906 0xcda4eec3c113b7 0x2824efc1e503d2 0x27862338463009a) (w 0x155c231844d0811 0x2796186833693c7 0x1af24f3c47713c5 0x1af64ef821913ca)))))) (q (q (q (q (q (w 0x161a4efc43d09f9 0xa424f2c2190ba2 0xe5c3ef49e98432 0xe5c43c49eb8732) (w 0x241c0bf49ed8fb6 0x27c6402801293df 0x4a4e0c9c10025 0x15b43094815902a)) (q (w 0x94c14649f38ace 0x14e41e3817293eb 0xc4430182f893ef 0xea4171838893f3) (w 0x15a42b6865893f7 0x109421585ee93fb 0x1094225849e93ff 0x1d32500c46708d2))) (q (q (w 0x144c45a4a038d42 0x127a502c7d3119e 0x1cda503c3ff0806 0x105423347378ee6) (w 0xe7c12383748ee7 0xda40fe83649413 0x7ec100836686cb 0x282e14e83d886d3)) (q (w 0x1762506c95107b1 0x112c2204a0f9242 0x11402580ba9423 0x17a422a85c69427) (w 0x28560ff823f0bde 0x1404282844d087d 0xb4250cc09f142f 0x4cc0c64a1b846e)))) (q (q (q (w 0x287e18983cc943b 0x288608781090025 0xe2a511c56b0b8d 0xdca512c30b0626) (w 0x1a42513c3d5129a 0x143608a298ec6 0x91c1414a2b83e6 0x9fc36a83d6945b)) (q (w 0x1a4c3488004945f 0x1a4e4d4874a8d23 0x19c2518c02b08cd 0x99412b4a338c3a) (w 0x28de3b586d6946b 0xd143dd46eb8dd6 0x25341ea43458686 0x28ee4a683749473))) (q (q (w 0x28f643d82471091 0x140251fc3431099 0x11fc2044a41829a 0x1a9635286f09487) (w 0x1d9a378c5ab0ce9 0x26c0c84a458dd2 0x292628c866e948f 0x1a863a686a10df1)) (q (w 0x13f4291c523134d 0x269e507827e8e9b 0x1402507c4c90c71 0x1d3c39d4a4b829e) (w 0x1a0a527c6ed149b 0xa32528c6890636 0xdd2529c26704da 0x1ce2527c5a7149e))))) (q (q (q (q (w 0x178c2e24a558ed6 0x295e2d586888bc7 0x1ce2490c92104fd 0x13343444739946e) (w 0x1c043b1870e946f 0x1c2e3b1870a8e1f 0x29661fd84330e02 0x27c252dc1c90319)) (q (w 0x31252ec09b013e 0xa743c84a5f885a 0x9ec14f8a61908a 0x298647b8a6094c7) (w 0xce2532c5ad0ce9 0xd1c4474a6785ba 0x29a626d8408868f 0x1412535c4d90816))) (q (q (w 0x176a536c661095e 0x10442344a6f8b5a 0x173c4c14a718b9e 0x29ce28e84089307) (w 0x136253ac39f0f95 0x102253bc029005a 0x114c2128a79898e 0x27c2e9846494f7)) (q (w 0x29fe205846294fb 0x26f6440809b1379 0xb6a540c1470325 0x13242044a838402) (w 0x13242168408950b 0x136c26f8408950f 0x2a2e20984d89513 0x1022546c1c30aad)))) (q (q (q (w 0x7ec1b544e789ce 0x29ce28d8a72951f 0xb5e16c81fb05ad 0x9fa16cc47d1325) (w 0x262223ec6ed0db2 0x27c234498984ea 0x120c23149938ba6 0x1e7c0094a918b96)) (q (w 0xfa418983e68f3f 0xb2401980bc9527 0x1c0254ac0810182 0x1c061fd80051452) (w 0x252417a830d07c9 0x19fc18d863c9293 0x7d60fa80129453 0xf9c1f2823706cd))) (q (q (w 0x123e2478408952f 0x5d254cc081031d 0xbbc19f4a9b877e 0x63c06e894e953b) (w 0x1a34177838e953f 0x2a8e1d5838c9543 0x9b41f24aa58d1a 0x10942ab4aa787d2)) (q (w 0x2aae1c886889553 0x63a556c4c90d05 0x1022557c081038e 0x152a018c1ff0062) (w 0x100c2a0498f931e 0x11d42a7453f8a7e 0x2ac602884688a83 0x184a559c7270ea1))))))) (q (q (q (q (q (q (w 0x116c05f4ab5899a 0x24442a5445b88a6 0x141c55cc17b156f 0x29b455dc4fd023a) (w 0x140255ec4af0cc2 0x54a55fc505089a 0x186a560c0e306f6 0xce2561c66305de)) (q (w 0x1dac35c4ac585ca 0x2b264bd817c958f 0x2b2e1cc81a506e6 0x2b360e8848b0aad) (w 0x10fa567c97b06e9 0x2b4628084fd00a2 0x18e2569c3a507a9 0x171a56ac3110c12))) (q (q (w 0xb2c2f445c788b2 0x2b662d685a295af 0x8601084230065 0x1c52211c5910bdd) (w 0x13c44818715958e 0x13942734ac78262 0x1226244848e89cf 0x17bc2f382710b8d)) (q (w 0x1cec3a78716891f 0x1cee2d484ed0b8f 0x5f456dc9110a9d 0x2b7e08f817a95bb) (w 0x1e62570c6630d1d 0x1a0a571c7750332 0x740194ae58cb6 0x136200ec0c50182)))) (q (q (q (w 0x944f04ae78822 0x1242324ae988ce 0x25d42a54aeb80a2 0x1c92577c4ef15db) (w 0xbbc30a47259566 0x2bc60d187a09567 0x5ea579c3910719 0x4d43e24af595b6)) (q (w 0x2bde0d181af0fca 0x2be610985950b05 0x20c257dc3c307c9 0x2bc43f24afd8c82) (w 0x1c2638483fa95e3 0x19d257fc0950325 0x6ec1ea8b0192de 0x257c3374b038732))) (q (q (w 0x2c1e488817a960b 0x152c39486fd15a5 0x2c2e1cf83729613 0x2c362eb87250a91) (w 0x1da63b587690ce9 0x5f2587c2cb07c5 0x70c3f24b119222 0x8dc19e4b138f8a)) (q (w 0x2c5e1ac8336962b 0x160a58cc0e10671 0x2c762cc8b1b8426 0x1622382c70507f5) (w 0x24642c44b1f882a 0xd6c19e49198b02 0x2c8e3138ae49643 0x20164028a2115e1))))) (q (q (q (q (w 0x13c2510c13106ed 0x1c1c1fd4af18262 0x2c962ac86128e0f 0x184c30d83110c79) (w 0x1c3e38783fa964f 0x141238cc7270e31 0x24541bb4b2982a2 0x2b962968ae49657)) (q (w 0xf8a596c4c70aad 0x29143394b2f847e 0x2cce2c885e69663 0x163259ac34307b1) (w 0x7a417c42338466 0x87e0f2821e85f3 0x18ea2c6c56d0c71 0x7ac2ae46398ada))) (q (q (w 0xbde0f482f68abb 0x95212bc1e704ad 0x7a417d425583ce 0x18de2b6863685f7) (w 0x250a17ac1e905e9 0x15b431e463b8ada 0x17162b585c48c7b 0x17022cfc5690b3d)) (q (w 0x15ac2e145c18ad6 0x250e0f489f88b87 0x29724fcc3d114c1 0x15b45434a5d812a) (w 0x283e2b68a0e94c3 0x2b5251ac1e71469 0x13345144a878ada 0x92e0ef824a9453)))) (q (q (q (w 0x10ca21ac3eb0869 0x15842c7443387d6 0x18962b286248b1f 0x16d2170c1e105c1) (w 0xfb425245b58ac6 0x82e0ee820a894b 0x27da0f1c1e30ab5 0x15ac2f1455b80d6)) (q (w 0x25260f489488bc7 0x1af249dc1e11275 0xff44f346bd87ba 0x1a6e34d800493cf) (w 0x1234ec69d0009 0x1a5c00246958d2a 0x1634c80048d2f 0x7ca34cc6c103e5))) (q (q (w 0x1b140f946c18d86 0x1b1636381f28d87 0xfea0f9c6c903e5 0x1d7432243fb8e06) (w 0x19163ad86448d8f 0x1aaa359c76b0d65 0x1c9c35846ab8e9e 0x1ab637f86ac8d63)) (q (w 0x1b3235ac6ff0d69 0x1d8c32246c98ec6 0x1a563b286948c8b 0xfea360c7650d81) (w 0x1d7c34b43fb8eca 0x1b0e3af86c28d2f 0x1d0a366c75f0e09 0x1d1c00246ff8e8e)))))) (q (q (q (q (q (w 0x1b163a386c4800b 0x1c1a34dc71d0d35 0x1bcc37247038e3a 0x1a76379869c8dcb) (w 0x4a0f2c1e50025 0x7ac00941f983f2 0x79e0f3801283d7 0x4a0f4c1e90025)) (q (w 0x204400941f783ee 0x1c1640e80128de7 0x4a383c7e30025 0x2094009471d9052) (w 0x1d0e3e180128e4f 0x4a3a3c82d0025 0x1dec009474f9042 0x2e00582068027))) (q (q (w 0x81a007c00f040d 0xfbc0f140118022 0x159c2ae41e38abe 0x15762628a86840f) (w 0x178a3adc56d1451 0x10144f345e388aa 0x1d7e18780f48ebb 0x1d8e073841703d1)) (q (w 0x20c23b2c1271615 0x196c347476b8222 0x3c00581e88ef7 0x1f8e1cb83d48f87) (w 0x952408c04f04a9 0x20761c7838b04ce 0x169a410c00d01ca 0x1a842ed482586de)))) (q (q (q (w 0x1c540be482987ae 0xb8434d86e2905b 0x27de2618ab493cf 0x131630a84c50c35) (w 0x20e4514c5cf0d1d 0x2ad62e4868e950f 0x110256ac17d0fc9 0x2c2e2338463009a)) (q (w 0x179c2f782711445 0x1c5638a84f2966f 0x2ce634382750b89 0x25f42784ae595ca) (w 0xe7c28981270cea 0x19043b587e49677 0x1040b6476b9206 0xf9a59ec135031e))) (q (q (w 0x21045344b3f877e 0x2c962508b2494d3 0x3d25a0cb0107ad 0x5b40b880d50632) (w 0x7342ab4b43831a 0x9525a2c5330916 0x260c41c4b478096 0xf5a5a5c42f1693)) (q (w 0x2b241ba4b4d8526 0x4400589f09593 0x128430b4b4f801e 0x2d4e35f817e96a3) (w 0x2d562c582090b0d 0x20e25abc00902ad 0x2d225acca6908ee 0x2d26534844d08a6))))) (q (q (q (q (w 0x299a5adcb591695 0x20c42f6837307c2 0x3e407f88450d4a 0x2b1c2d585ad0e36) (w 0x144c1cf8b3b09e2 0x73c3f287c50262 0x5f2533c1950392 0x1df43f2800500f2)) (q (w 0x12945a281c30e22 0x144428980d30f8a 0xdcc27884f30492 0x654401883706ea) (w 0x4c40938b12800b 0x1adc3748713000a 0xe641a883d50dea 0x2d6c3d08a67106a))) (q (q (w 0x2d245ac8557032a 0x29a442185f31092 0x20cc32d884b0d1a 0xce2002ca870cc6) (w 0x123a288c2f1020e 0xb7447f47118b22 0x16ac1498b4091ff 0x299e2c885e70bde)) (q (w 0x1a22002c4e10009 0x10dc41c4a87875e 0x147433084af09fa 0x42c08989f09627) (w 0x14589883a9683 0x12cc26c400594d2 0x2c4e20b84d894d3 0x2d26149839107cd)))) (q (q (q (w 0x21225acc6fd07a9 0x1bf41ed4b5b8c7e 0x17ec27743db8ee2 0xf525aec6730eca) (w 0x19ca5afc17b11f6 0x187c28983a512e2 0x2d860bd87e492e3 0x7925b1c3b90d0d)) (q (w 0x21c0c84b65804a 0xf9413682d496cf 0xeac1f34b6987d2 0x16b42eb4b6b858a) (w 0x17dc598876496db 0x1a0a598c5130bfe 0x2dbe3188b399672 0x2dc6217811d0a05))) (q (q (w 0x2d76289812716b9 0x13ba5b9c3330b05 0xb525bac1210a26 0xc6c2c64b7786b2) (w 0x5c406b80f496f3 0x13625bec17516f7 0x2de43444b7f804e 0x21045a74b798d06)) (q (w 0x2e060da898e969f 0x160a252c70f0949 0x14e4204470f8412 0x100c27445378a6e) (w 0x2ab62638aac9707 0x6ec1ea4b7996f2 0x2e1e2d6866e970b 0x103c2e485930b01)))))))) (q (q (q (q (q (q (q (w 0x2e2e16783e69713 0x2e362f684270bd1 0x184a5c7c2cf0bdd 0x196c3168b918952) (w 0x2e5631786149727 0x3a5cbc2130679 0xb3c1f44b998776 0x44c5894b9b8396)) (q (w 0x2e7e20f84e8973b 0x42c30b84d90992 0x1cd634f87349743 0x19cc5d1c95f0a95) (w 0x2e9e3308ab4974b 0xf545d4c9670a95 0xe645ac87289757 0x2eb610e833e96b3))) (q (q (w 0x10862c484210b05 0x9525d7c21d1539 0x5ea5d8c38f076e 0x2b825d9c0f90d7e) (w 0xebc1c64aa19542 0x2e061cb8b80976b 0xe3c1c6830d05ed 0x2ee61fe8b82976f)) (q (w 0xe324b6c96d02f5 0x38c19c4bbb827e 0x2efe2448556977b 0x2082412c82509e1) (w 0x136c5df482181ce 0x17242c98b369783 0xbbc19b4bc387fa 0x14a42928408978b)))) (q (q (q (w 0x2f1e30e86588a4b 0x26a41ea86730682 0x153439487210dfa 0x92a533ca6708d6) (w 0x299a125c6c30da6 0x6e43be46d38b22 0x63c40287a10102 0x299e0ca87e5031a)) (q (w 0x19d25e4c35b07c5 0x14641cf854d12be 0x2f2e016821e92bf 0x16025e6c5b90d05) (w 0xbe25e5c5831796 0x2f3e19f833d0616 0x1c425e8c10d043a 0x4244f847118b92))) (q (q (w 0x2f561a0865897a7 0x10222cdc59b0811 0x16025ebc4e309ba 0xe641ea4bd98b2e) (w 0x2f7609e850097b7 0x19625efc39907ad 0x1b425f0c63306ae 0xecc3434be38d36)) (q (w 0x38c17b4be58c66 0xcfa5f3c389071a 0x2fae0858be985da 0x1a225f6c31b0c71) (w 0xf1c5a74bef878e 0x4445b04bf1878a 0x15dc19e4b6181f2 0xe644c74bf389b2))))) (q (q (q (q (w 0x2fde25a861a97eb 0xce25fcc5ad1619 0xb1c2f84bfb89a6 0xe6436945f18b7a) (w 0x2ffe2128bc297fb 0x163a600c7250a99 0x1d54398862507f2 0x97c1fcc6c50d82)) (q (w 0x1d5607f817a8d8b 0x300e22c844f09f9 0x5d2602c5271645 0x300c5eb4c0784de) (w 0x153a604c661095e 0x3d40b94c0b92ca 0x303e177838a981b 0x304631582e90c2d))) (q (q (w 0x30165eb8c091809 0x2c8a604c5bb0d09 0xf8a609c4090b72 0x5e42774c158756) (w 0x305e2448bc282f3 0x2d7260cc0070229 0x6fc0c74b5d873e 0x39c4f84c1b811e)) (q (w 0x2d0410e8ae70672 0x20c4208893f0b12 0x211c49fc68d0c86 0x307641c8a29040e) (w 0x11ac23c8bf91089 0x20e44208bd7183a 0x210c32b858b1096 0x10442c04bf9907a)))) (q (q (q (w 0x20140c84c1d8b9e 0x299c3be8af7011e 0x6540d181b90fca 0x299e60e8838900b) (w 0x299a57bc08f031d 0x1a0a533cbf9040e 0x260c49f844d089e 0xdcc2ff8aee927f)) (q (w 0x1a943e28833024e 0xe445f881b90cbe 0x1a2c3be86830e52 0x29ec23d84550a92) (w 0x1664103893f08d6 0x211c533883d1072 0x195c3d0884117ae 0x81c60e46838ca2))) (q (q (w 0x1a0e41c86830efb 0x10dc32889991305 0x21045eb877d0a4e 0x297456a49998cba) (w 0x266441d4a5d80ea 0x1a0e53388390d06 0x1e824ccc2070b11 0x2f4c3f24a67900a)) (q (w 0x26b4385843495ab 0x16445b68844886b 0x2dbc204470b8b16 0x2f4e06f838a96df) (w 0x176a52ec11d14b9 0x5fc56a4bf98e4a 0x119256ac0f90046 0x42c5734c1f8096)))))) (q (q (q (q (q (w 0x27c410f84a71843 0x10dc21e80250812 0x21044c184670856 0x308e11a84110b9e) (w 0x152a612c61f0ce5 0xaac34f4c2794ce 0x1a0c5ad42ab854a 0xbf449d4683908e)) (q (w 0x30ae21784649853 0xd6c616c025043d 0x1c2c32c858706c2 0x10445a5846908d6) (w 0xa4c2ec470b885e 0x30be32c83e30b16 0xe6441a870b1049 0x198c33088331076))) (q (q (w 0x13b2385c5ad0d1a 0x1b12592cad9164a 0xc1c2eb85db0456 0x2c9421b883a8457) (w 0x11ac4c1842f17ae 0x200c41f88410456 0x1cdc38988490be6 0x19d43918a030e3e)) (q (w 0x1c844d4866f0c3a 0x1c4c424870b0b5a 0x1c8c501871f0e6e 0x26a4337861d0cea) (w 0x8ae42185ad0e42 0x20e2183c1cb07c9 0xf92115c84b0456 0x1d5c31246c586b6)))) (q (q (q (w 0x299c41c470b8e06 0x1a0c41e822b0a96 0x196c514422b908a 0x8ae341822b1072) (w 0x2d2a3abc44d14f1 0x2094401cb0d08d6 0x26a433786750c92 0x1c7c39087130e6e)) (q (w 0x211441c8c270b5a 0x1984419883b1086 0x200c59248258cc6 0x26a4337861d0c92) (w 0x1c7c39087130e6e 0x21144218c270b5a 0x1a0c115884b104a 0x2af2401c839107a))) (q (q (w 0x1e8421e87e5100a 0x3e441c8b410222 0x12bc57387e595fa 0x1a0c41e88031076) (w 0x1a0a115c8390456 0x8ac41c85cf0ef6 0x200e22785e68457 0x11e42e585911306)) (q (w 0x210441fcbd7104b 0x290a55ec22b1072 0x11fc53f4a4388f2 0x2af655e884894ff) (w 0x2c3655e86471771 0x2b9a592c4111615 0x13459284af15aa 0x10444c1846700ea))))) (q (q (q (q (w 0x152c39486bf0b96 0x20f458687a1100a 0x2b5641c822b0d06 0x1dae57380f90ed5) (w 0x198c33088331076 0xbbc57e4b0d9072 0x1dac3f2883a9683 0x185c5738b411066)) (q (w 0x132435f8805161a 0x102439487a10952 0x11ac23c847f0a92 0x1a0c41e884115aa) (w 0x8ae55e88390456 0x11a423cc051031d 0x1a0e2058b0a88ff 0x2cda3b5c30d05e9))) (q (q (w 0x7041f347a19006 0x200e2ca8ad68fcb 0x153a402c2f3071d 0x308c23585d70e4a) (w 0x104460e85890b16 0x20ce2c88c1c8baf 0x168a55ec63f1092 0x173c2eb44338866)) (q (w 0x20e442182070b5a 0x20f4115850d1076 0x11a22ebc84b108a 0x2af441c4843882a) (w 0x175e42385d7040e 0x2124545811315f9 0x10dc09e8bd713e2 0x12bc27e89df0a02)))) (q (q (q (w 0x14643e285071082 0x20ec2eb86611072 0x20f4115884b0a1a 0x211610e8b1e8baf) (w 0x27c633084b517b9 0x2af610e84150b0d 0x81c3458455127d 0x195c328859917e2)) (q (w 0x18fc424877d17ae 0x12da3bec8471082 0x374573493f8982 0x1df441c4ad581ca) (w 0x143c3e285d70a0e 0x1df641e822b1076 0x1f162c0842b1231 0x29dc08e8b61043d))) (q (q (w 0x11a241dc50115ce 0x102421b898d14ba 0x210441d84a70962 0x2b6c20885cf0cba) (w 0x308c11a846b084e 0x10441038c1d0b12 0x1df41158507107a 0x8ae41c85cf0bae)) (q (w 0x1df62e7840d17b1 0x8aa41dc22f043d 0x1962115c5d70ef6 0x17122ebc59906ba) (w 0x173c11548418806 0x11ac57a422b9072 0x2b6e39285dc94bb 0x8aa57ec4750a82))))))) (q (q (q (q (q (q (w 0x8ae41c883d14ce 0xe2a41ecb451511 0x13845ad4a67926a 0x137c0024b0d8456) (w 0x8ae1158b0d108e 0xdd2586c1070319 0x1984347497792ee 0x2d0632f868e963f)) (q (w 0x1a0a5a5c2dd066d 0x172c3474b5b87fa 0x2f66317868696c3 0x2f7620484590bcd) (w 0x16025adc5cb16b5 0x9c43424bf18b22 0x309e14983e29847 0x18e2618c04100d9))) (q (q (w 0x30d632c8c338992 0x2fe623a8bf90a81 0x30de28c81b31749 0x64256dcadb0a9d) (w 0x8ec2cf4c39811e 0x11440384c3b8856 0x30f626084e880e3 0x218a61fc12709dd)) (q (w 0x14345fa4c418c7e 0x310e0db87a297eb 0x263a584c5191611 0x218a622c3a50a32) (w 0x13c0f34c4786a2 0x14344b48bde9893 0x31360d787a29897 0x2192627c1ad0f45)))) (q (q (q (w 0x11ec2204c51874a 0xe7c33a444188d2 0x2c065808bde98a7 0x2eaa62ac6a114dd) (w 0x28ec5ef4c5786a2 0x4bc34d4c598732 0x14bc204412b8256 0x198c55a4c5b8a66)) (q (w 0x317e2878b8098bb 0x31861c6830d071d 0x216c008800f1011 0x14c462887c698c7) (w 0xa1441d4c518a66 0x12cc573483b804a 0x319e2878aee98cb 0x2e42631c00b18c5))) (q (q (w 0x2241474b918992 0x31ae15a828c98d3 0x179a636c09708d1 0x28d41484c6f8ae2) (w 0x19945254a35851e 0xbae17586189497 0x119a638c1c3031d 0x25d42764c73813e)) (q (w 0x5240a2880898eb 0x318e42d8c6298ef 0x2cfa63cc4850aad 0xbcc1c54b3f8586) (w 0x31f609d816e98f7 0x318a63fc3bb07c9 0x31f2640c3bf0776 0x35c0ba40ef81de))))) (q (q (q (q (w 0x24d45fb40d782e2 0x7141f44bf79012 0x320e107828898fb 0x32161d583a918c5) (w 0x321e1c680e30711 0x5f2644c1271411 0x10342044c8b8242 0xd611e8034991b)) (q (w 0x1d32647c1b30f7d 0x2914532474d8cba 0x119a522c39f1412 0x1402648c4130116) (w 0x186a649c65d0a46 0x12427f4c958cc2 0x10f4231846914f6 0x11d42a88a64992f))) (q (q (w 0x32662d585da8aa3 0x326e06f802303d1 0x2482594c6651651 0x2a02490ca6f048e) (w 0x28ec1eb4a818212 0x327e18683ce993b 0x7a2650c10f1035 0xc4417a4ca381be)) (q (w 0x119a652c61b0c26 0x264e4c98a119422 0x329e148804f1469 0x274a4abc95708cd) (w 0x12bc30d49d38212 0x184c188861a9953 0x96c5154cab895e 0x32ac17a861a9457)))) (q (q (q (w 0x31545ef4cab895e 0x86419e4c55855e 0x79c0f28290995b 0x32c62e989d6995f) (w 0x87a23fc09508fd 0x87e2c08589046a 0xf5a659c6eb06e9 0x2a2a65ac3970362)) (q (w 0x121c3c54cb78982 0x32e614f829d1192 0xdc23b9c5cf0ee5 0x1ce42d346eb8dd6) (w 0x32ee084818c8e73 0x1e7a65ec42b0b0d 0x10442c44cbf8212 0x330e0a5818e9983))) (q (q (w 0x32aa662c411043d 0x24fc26c4cab8cc2 0x30066008a6e998f 0x1a1c34284590a79) (w 0x332e15087809993 0x9f2666c9fd11b5 0x15a460e4ccf8dba 0xa7c59a4cd18ace)) (q (w 0x29c44ab8ae699a7 0x134448d49578822 0x1b5413e4cd58982 0x335e1628c148dab) (w 0x161a66cc42f0b51 0x1aa402c4cdb8822 0xe7c3ec40598d2e 0x19fe33f8bec8d2f)))))) (q (q (q (q (q (w 0x1622354c6eb0505 0x1a0a5f6c025004e 0xe2a341c3fd084a 0x11ac6154bb19762) (w 0x337613885c49857 0x2d2a66fc3e30d0a 0x1a9413e83710412 0x4346514b4b8dba)) (q (w 0x324a670c33d066e 0x160a671c409095a 0x26c3b94ce58b22 0x33a63ab855699cf) (w 0x32f62e7840d1979 0x3a206c40d1309 0x4d40c74ceb84f2 0x48c076815c99db))) (q (q (w 0x197c3138ab281db 0x269e14f89a68247 0x33be3f7807b0f0d 0x22143f581a70f05) (w 0x33ce09b818c99e3 0x21ac3f7811f0f9d 0x1fec08f87d899eb 0x14642a54cf790ee)) (q (w 0x33ee07f89ee99f3 0x176467ec29f1101 0x1e4c15e888c99ff 0x2a1e32f8a869a03) (w 0x235c007800b0e39 0xadc158800a9a07 0xadc15887c29a0b 0xa2413382569a0f)))) (q (q (q (w 0x3c005880c9a13 0x17441464d0b90e6 0x79c0f282889a1b 0x2d92687c00f0016) (w 0x2d9614682890092 0xbda685c0111a15 0x34461c683870cc6 0x343a5b2cc8716c9)) (q (w 0x2d941c64d0f8022 0x12da689c24d16cb 0x1c1a68ac4f70986 0x443fb800b001e) (w 0xf6c5324d178fee 0x34661d281b10a26 0x2c0078011101d 0x131431d4d1b910e))) (q (q (w 0x17341444d1d8c2a 0x17bc22a8a229a3f 0x2640f34d218bd2 0x347c2e6828f049e) (w 0x5244074d23856a 0x8c41444d25828a 0x28dc2c64d27846e 0x11642e685c4946f)) (q (w 0x252c343868504aa 0x173412a494b8d1a 0x1334344826b0b8a 0x34a64a5868d0806) (w 0x140a695c0e3067d 0x18da696c5070cca 0x11d44564637946e 0x143428787de946f))))) (q (q (q (q (w 0x5240a2881a9a5f 0x12bc0ab4d3190de 0x34d6270836a9a67 0xf6c6124d3783b6) (w 0x10fc27f866687b7 0x34ee2e489fe9a73 0xd601784e30069 0x1cb634f872d03c5)) (q (w 0x5d269ec1331975 0x34fe299855708ae 0x29da65dc1451975 0x2640c94d41927e) (w 0x28645404d43821e 0x19946a181e70962 0x270250cc253029a 0x85c19f4d458222))) (q (q (w 0xd7c1b0800a9a8f 0x352e32b8c1c9a93 0x2a226a6c4ab0811 0x21c4e04d4f889e) (w 0x2e726a8c1110102 0x5240a689c1127e 0x355601381929aa7 0x328c6abc0a50325)) (q (w 0x35560878d549ab3 0x230a63dc66318f5 0x356e69787d10a32 0x14f26aec61f11c5) (w 0x12c1c64d5f898e 0x331a6b0c149031e 0x326c1c54cc78cc6 0x189c3424c9b831e)))) (q (q (q (w 0xe1c06f8d109ac7 0x326e6b08c9a9acb 0x1dfa6b3c4c70a85 0xea41f24d698356) (w 0x1a3c1c282909ad7 0x35b622c85c4870b 0x150a5a8c61d16a1 0x28126b7c3fd07fe)) (q (w 0x35bc5544a059ab6 0x35c61b083e89ab7 0x1a1a6b9c5ad0ff1 0x35d63428d6d9ada) (w 0x160a6bbc1b917f1 0x1e6a6bcc663040e 0x12442044d7b836e 0xa41474d7d8916))) (q (q (w 0x148c29e4d7f8046 0x133429b8453130a 0x126c1fe849c9b03 0x127620184988937) (w 0x360e042808b0e0d 0x349c147804b04ad 0x349e11b823103f6 0x305a6c2c3af07c5)) (q (w 0x36043444c1787fe 0x17242f44d818d0a 0x17b26c4c5911b0f 0x1440a94d8b8b92) (w 0x1ff432187e69b1b 0x36462e485ee9b1f 0x19626c9c1bb0f35 0xd8432c4d958626))))))))) (q (q (q (q (q (q (q (q (w 0x18cc6ca868a9b2f 0x366624381d49b2b 0x36626cdc4930811 0x14026ccc5ed0906) (w 0x1a1a6cec1430cca 0x10ac2cf43c5878a 0xb826cfc657047e 0x1b44371820b03e2)) (q (w 0xdd400c80d10d36 0x1ba413e827f06e2 0x91c1e986f5121a 0x9fc01e83749b43) (w 0x1bd46d1c90d0dd2 0x368612383d31b42 0x16926d1c2471b45 0x14343f84da5848e))) (q (q (w 0x1efc0d7879a9b4f 0x36ae2cc85829b53 0x11926d6c05102b1 0x17ba6d7c4850122) (w 0xd6c60a4db18b96 0x14dc1e3868a9b67 0x273632d89cc9b6b 0x167a6dbc35b066d)) (q (w 0xd641f44427884e 0x41c6958b0c9b73 0x182407382f89a57 0x52c0f24dbb8622) (w 0x17444f44dbd828e 0x147421d84fe93d3 0x370600781e49b7f 0x370e15883c107c5)))) (q (q (q (w 0xbe26e2c04b0511 0x371e19e833701be 0x14b46e4c5c50d15 0xeec68b4dcb8806) (w 0x25c6584dcd877e 0x37166e2828e9963 0x373e16582c51a2d 0x33ba6e8c5911361)) (q (w 0x345a6e9c483092a 0xcda6eac36106be 0xa3a6ebcdc706fa 0x27026ecc23b046a) (w 0x44449e8149028a 0x37762ce8d209bb7 0x358a3aac1970ea9 0x24c4fa4d638cb6))) (q (q (w 0xe341298ca29bbf 0xc1054de18716 0x1cbc39886c907f6 0xe2b082270b1e) (w 0x24cc3bc81bd0fe5 0xb2c1628c6287f7 0xb0c1648c628e63 0x378e0cf87a29267)) (q (w 0x37962ab84db05b1 0x3ac16e861d063d 0x26a40ae83730ce6 0x3ae1cf86b312f2) (w 0x29ca6f1cde30fcd 0x9c42f14de789be 0x19fe266867e8bc7 0x1c268ac0e51a29))))) (q (q (q (q (w 0x197c5f24071808e 0x2cce2e48b3297cb 0x200a1fdc3fb19e1 0x23c6c148038b92) (w 0x360e2e98dae99e3 0x17c2654c6611951 0x198c40245f1891a 0x3be1d880ee900b)) (q (w 0x320a3e1c0110f85 0x1a346bc4c838ba2 0x33062e78cc09af3 0x2d6a6a3c1131a8d) (w 0x100c3ae4b5b884a 0x2c9e4f98b268ebb 0x2f42252c3ed0949 0x15943854bd18012))) (q (q (w 0x10d61f584348e17 0x3112662c5cf1989 0x80c6da4c45836a 0x36d60fd8ddc9b5f) (w 0x2fda54ac0071529 0x17343474bf78cc6 0x2b9632d8ae49bbb 0x1b4a6f4cae7142d)) (q (w 0x1c05446d38b92 0x172c53f40a7814e 0x29fe32f8bb48153 0x2c925dac665198d) (w 0x173c4ab4b258b9e 0x2a560e28a9492af 0x315a598c39f1661 0x27c4c94c578376)))) (q (q (q (w 0x331e1578d189327 0x342a68cc26b0b89 0x18f430a487390e6 0x8c5bf44c5898a) (w 0x2d5e0038b5696ff 0x152a685c36907c5 0xef41f14deb92ca 0x9ac12b4ded86aa)) (q (w 0xf8a6f7c2891b8a 0xd546874df186aa 0x41c5624df386b2 0xd641aa8b4e958b) (w 0x15a42b585e89beb 0x37e6011833c9bef 0x37ee39089a914c9 0xcfa6fec1331619))) (q (q (w 0x38060838dff85e2 0x167a701c1af0f95 0x42702c5830842 0x2ef45864ac5958a) (w 0x24c6764bbd820e 0x2bee0e08afa9c0f 0x185239ac7350b1d 0x70463f4e098af6)) (q (w 0x383618d86589c17 0x1c1a49cc08d1271 0x1e6a707c09d012e 0xc4419c4e118372) (w 0x86419b4e138cb2 0x3c0088cae9c2b 0x341615882b71a0a 0x2c00780110e8d)))))) (q (q (q (q (q (w 0x2fe270cc8db1c2f 0x196c5ca4e1b8b5a 0x179c22e8b36972b 0x2dd44be86729c3b) (w 0xeac1d48d0e92fb 0x38861628db29c3f 0x8044fd88110715 0x198c1c448118752)) (q (w 0x388e1778d1c93f7 0x3022712c2131789 0x2a22604c5bb0c6e 0x187c46f4e278a66) (w 0x340a46fc8db11ae 0x443a3897f0c3e 0x237e46f800b001e 0x1be2e0806f04f1))) (q (q (w 0x2c007801103d5 0xb8c3e14e298ace 0x38b600881e49c57 0xac460a4e2f801e) (w 0x1f7428988c09c63 0x38d6332868e9c67 0x38de1b082b707c5 0x1a3a421c09d1085)) (q (w 0x16b442e4e398ba6 0x38f625786129c77 0x140a34ec0fd0d39 0x345a71fc6650286) (w 0xfa41d583a90592 0x6540d9877907ca 0x29ba720c1b50fd6 0x38aa349ca650d26)))) (q (q (q (w 0x390e1c7838d076a 0x39161d882e3070d 0x391e16182c91c55 0xe1a4fdc2ef13f5) (w 0x392e1d68e498276 0xbbc5e280290671 0x84471583389c9b 0xaac3844e4f8052)) (q (w 0x39460e582d48557 0x1c1a729c65f0d09 0x18dc7294e558092 0x157468a86869caf) (w 0x136420f8a788abb 0x3966021827894f3 0x35b632f8d6d1ca5 0x197c72b88410b19))) (q (q (w 0x946fc48419ada 0xbbc17186389adb 0xe1c06e83389bf3 0x8c72a4e5b85da) (w 0x21041388e569cab 0x397e15087789cbb 0x38aa730c10b0671 0x398e19c833d0426)) (q (w 0xeac1d482131a2d 0x13bc5a886729ccb 0xd64732833696a3 0x39961d583a91a2e) (w 0xcf2733c59d1869 0x166461a4e698226 0xd6431f87ff1cd7 0xeac1d48d170ffa))))) (q (q (q (q (w 0x1ffa736c3af05de 0x39b47324e6f8c7e 0x320e15b8c829ccb 0x17a2736c3ad1b51) (w 0x345c16583910de2 0x1c844d483ab0752 0x1464736846b0a9a 0x1efc1d788010fe6)) (q (w 0x1bc67328dd1075a 0x39943788dd10bdd 0xeac1d48d170596 0x39042a546f18b92) (w 0x1dbc4b289b106c2 0x1fec28c87f914ca 0x1efc1c887f30de2 0x345c1d78801075a))) (q (q (w 0x1bc673283ab0752 0x32b26e8c3611cd5 0x1a345f84e418222 0x365c1af8e2897e3) (w 0xd747144d978cb2 0x174412a4e6586ae 0xe2a738c26b1cdb 0x29b2739c65f0766)) (q (w 0x32fa73ac04f00a6 0x443cf4cbf821e 0x1ecc00587b3001e 0x3c005874e9cef) (w 0x321a468c8d10022 0x2c0f34c87849a 0x38a42624e798022 0x205273dc35b06b2)))) (q (q (q (w 0x22a4008800f0016 0x39fe08f87d09cfb 0x254c740c17d125a 0x3a162c886589d07) (w 0x1ce612387391261 0xe22743c3370e61 0x190c7434e898cbe 0x3c0058d0303ca)) (q (w 0x189c31987c30022 0xb145878e850ada 0x162c5e34b0f87c6 0x27343218d02978f) (w 0x33340088e290f86 0x2c3c1de83c10c8e 0x3a1c19b8c629d0f 0x1f0c008800b03ca))) (q (q (w 0xf043238ccd001e 0x1f5a743cb0f077a 0xdc41b98247023e 0x3a2e74086b912f2) (w 0x167432c867d1005 0x19622cece87161e 0x91c527467d8c4e 0x293e0988e7e9007)) (q (w 0x1c741ad864318c5 0x273400780110016 0x16ec714856b0f86 0x2c3e2ce836106be) (w 0x3a22743c5c91795 0xebc7294e8d875e 0x3a462c88e869d1f 0xd84714835b04f6))))))) (q (q (q (q (q (q (w 0x343a749c59d06be 0x2d3c15f85cd1bee 0x16741b0835f1d26 0x3a4e2e6822a969f) (w 0x1a1432982c51b0d 0x2c3c5a783c10b3a 0x2134123885c8ca7 0x1a342c885e89b0f)) (q (w 0x2c3c5a782c50ca6 0x1c7431f87468ca7 0xc5c00780110016 0x17a434582c50ada) (w 0x196c346865315ae 0x385c1aa8e86961f 0x81c7434b4f840e 0x4431f8d029c2f))) (q (q (w 0x2d3c70b83551d2b 0x206c2878818969f 0x3c008800b0e86 0x44005881a9d2f) (w 0x6bc3ba4e99801e 0xafc5a741b38366 0x160a74dc56b046e 0x2d3e1038b4f0462)) (q (w 0x3a76477864310c5 0x3a7431f864110c1 0x3a7e31f87b89d3b 0x3a86465863f1199) (w 0x1a345a78df31d39 0x4c43df4b4f8ad6 0x18fc4604df3824e 0x2d3a752c8bf1d47)))) (q (q (q (w 0x194c58785bb1d36 0x19ec2f44b0f8cb6 0xf7634683dd169f 0x3a6e0cf81a30f15) (w 0x3a9e13f89271259 0x1ec3c68e950f29 0x276474d8ea51d4e 0x196c32e86531b9e)) (q (w 0x91c73b82cf0526 0xb1432f887311a2 0x1d45b981908f1b 0x3a564628e9896e7) (w 0x2dcc2a489b904fd 0x3a524dcc46b0a0e 0x91c3c689b913b2 0xd546fa88d110e6))) (q (q (w 0x2b5c32d82070cbe 0xb1415f83e10526 0x2c3c33c85e70bd2 0xafc5e5868d07ba) (w 0x2c3c33c8ad70bd2 0x196c103868d07ba 0x1a345a783e287bb 0x18fc465467987ba)) (q (w 0x26e61de83e48f1b 0xdd24ecc0111a05 0x91c6f98dd308fa 0xb2c32d8e1688fb) (w 0x21ea56bc679057e 0x2d3e43c8b0f8c7e 0x1f2403d89531915 0x6540e481cf0fd2))))) (q (q (q (q (w 0x1e0443983bd07ca 0xddc496898692a7 0x1b5c36d89790d46 0x104467749878502) (w 0x6540e78df3130e 0x160c10489530b02 0x8ac346865b040e 0xb2c16782c5057e)) (q (w 0x197c1ee86790526 0x234423e85e6930f 0xe441e183bd0cf6 0x8244a9898707ca) (w 0x1a3432d82070b06 0xb3c16282bf0456 0xf7433c82930596 0x135419c447d8cbe))) (q (q (w 0x2ef41de82f90cf7 0xf7432f81c907ca 0x196c103868d0b02 0x11f416e867a92a7) (w 0x81c346858112a6 0xdd223ec3dd0cb6 0x19ee1c883c31cfe 0xf940ca81cf1d01)) (q (w 0x1b6c4bc86a30cf6 0x1fc403d89310dae 0x21b43c4824712a6 0x197c115847d1176) (w 0xb3c14983dd0cba 0x3a9a23ec679057e 0x11f4750467b80f6 0x11f632d865315ae)))) (q (q (q (w 0x1bb436c870f04f9 0x44419c46ed848e 0x91c376837705ba 0x1f7431f87da8ddb) (w 0x1bb674386ed024e 0x254e471863f11c9 0x81c34686530dda 0x8ac16582930cb6)) (q (w 0xf7457d8679057e 0x197c32d8653169e 0x196c32e86531d4a 0x91c0d3867a87bb) (w 0x238c3c987fd0ddb 0x1e5437687fe930f 0xa4c4c3863f11ca 0xf747528b4f059e))) (q (q (w 0x19e415f847d0456 0x194c32f865d0cb6 0x11f62e4858287bb 0x140233cc4871b61) (w 0x2b5e2578abf14f2 0x1404536842b0ead 0x1d525a7c4af0cc2 0x7141f34b73823e)) (q (w 0x340e11b8e949797 0xf5a6d8c4c90c75 0x6843d74df5853e 0xd0c0d083d49c2f) (w 0xa7403d89ee9cff 0x189437287589d0f 0x33aa312c30105c2 0x222a372c04b0082)))))) (q (q (q (q (q (w 0xb4a3acca6311ee 0x16b46d242d3846e 0xeac12889fa91ef 0xe94289897c94c7) (w 0x33ae177861692fb 0x2a3a74cc2c307cd 0x25dc2784a8f8402 0xe4c1a58da092ef)) (q (w 0x5f2754c63f0c82 0x3ab60988eab80f6 0x19ea757c1c9031d 0x14543814eb1848e) (w 0x326e64d818c9d67 0x9f2759c5171d65 0x1cac0f146eb8dd6 0x187c311872c9d6b))) (q (q (w 0x9fc00c820a8c3f 0x11c42a7462384fa 0x145c28a8a588e5b 0x2594532872d0a1a) (w 0xf5c37b86fb1352 0x1b26364862294b3 0x3e40bd4eb78d32 0x3aee04587729d73)) (q (w 0x95a4fac08313e9 0x14342a64257951e 0x3afe09a8a989d7b 0x2eae5d2864b1755) (w 0x95e1448dc504ad 0x1cdc1ba8b710b51 0x70464d4b718dd2 0x1a4264dc3ad026e)))) (q (q (q (w 0x83c6d5412d825a 0x17bc2b884669b57 0x4744e24ec18906 0x19d42d084f0938b) (w 0x3b1627284889d87 0x2d464d489d516a1 0x382a75ec4751d79 0x40c3484ec786be)) (q (w 0x37ae6f586ee8207 0xe7c08f851906e6 0x4c4286896c9d93 0x3b36137816a9d97) (w 0x30fa155c46d0555 0x13945df4ecf8a1e 0x3b4e26581749da3 0x3b5632d86270d0d))) (q (q (w 0x3b5e1ea832306e5 0x1a2a4d5c5d31355 0x19f276cc5570bc6 0xca41b84edb8b32) (w 0x16ac6d24edd84fa 0x24343748edc9dbf 0xc8c19286ea9dbb 0xe6476e86f51282)) (q (w 0x27fc22c8408864b 0xb3c33c46eb8bda 0x4a6094812c93ff 0xf92080c1010205) (w 0x1434339410386be 0x3b762d58d88825b 0x155c770c53309cd 0x3b9614982809dc7))))) (q (q (q (q (w 0x163a773c0e705e9 0x9842ed85d90832 0x12542ab4ee984be 0x74463c4eeb838e) (w 0x1bae26386ea9ddb 0x1612777c4830bdd 0x249c13f4ef1840e 0x14340988b509de7)) (q (w 0xdd24cac131132a 0x3bde4d48ef59d86 0x169a77cc6e90e26 0x91c2d68da314b2) (w 0xa7c1eb86f50e6e 0x16f42cd45a78732 0x366a2cdc5ed0bde 0x91c1b8448d891a))) (q (q (w 0xdc40688c288b7b 0x35fc6514a5986ea 0x86465683371b8a 0x3b5421585369853) (w 0x8fc58d4d9b8cfa 0x164c24985ee9637 0x368e32685d88927 0xcda094c01b0251)) (q (w 0x176277dc30d0626 0x144c5a84efd8c92 0x3c061068dc69dff 0x3c0e29784891dc5) (w 0x32ce1238cb31261 0x3c162868ab71d59 0x112401d826300b1 0xdd433a80fb01fa)))) (q (q (q (w 0x1a944d48adf02be 0x1ca439086bf0d6a 0x230201dc11f073e 0x153a02cc8f30a1a) (w 0x94c5dd42639226 0xe3c13383ce9777 0xa3c1154f078716 0x3c2e23a88ec9e13)) (q (w 0x1f3a786c07b12b9 0x9b46c44f0f874a 0x2741484f1184ea 0x3c3614e8f0c9e27) (w 0x1e1a78ac59110bd 0x48455c4a37946e 0x3c5e2cc85869573 0x228a78cc07f0255))) (q (q (w 0xa3a78dc54b0a1a 0x311c3d14f1d846e 0xd1c3d34c47868a 0x13246fc4345868a) (w 0x3c73c43479d0a 0x15b42b58e529bf3 0x1a8635085d89ca7 0x276255cc50f1571)) (q (w 0x333c39449d991ae 0x176c4454ccf8412 0x1bf450183d71cf3 0xcda78fc7290e46) (w 0x14343c44f2183ca 0x114c24c4f238f2e 0x369e6d388009e4b 0x3c9e3ec83a511d9)))))))) (q (q (q (q (q (q (q (w 0x3ca63ec81211179 0xa0a4b3c9671245 0x2bf2795c2410412 0x49c3e74f2d8b16) (w 0x84c6e34f2f9146 0x8241a0833c9e63 0x1f72799c28107b2 0x176279ac7c70c82)) (q (w 0x240aa4f379406 0x38ac7394f39800e 0x53c40a4e73801e 0x14643ed4f3b82a2) (w 0x1f741d288f29e7b 0x1c00481589e7f 0x3d0e098884c9e83 0x20527a2c29d1d61))) (q (q (w 0x3c827a3c141027a 0x28f44724f2183d2 0x3d2631f88ae947b 0x3b5a082c6af0209) (w 0x1ae435b89790dea 0x3b5e10e81ea8d5f 0x3d2e45585ad1159 0x3c00580110e85)) (q (w 0x3d3e29586889e9b 0x3c00580110e4d 0x17a413a8d209ea3 0x239c28688ba9ea7) (w 0x3d5e22a82789eab 0x19627acc62b1d09 0x181c32c4f5b8c56 0x3d7e0ce87ca9ebb)))) (q (q (q (w 0x1f2a510c2471441 0x16e45994f618a1e 0x3d9613a85e89ec7 0x10c6097843109e5) (w 0x1c727b3c2651bf1 0x2c00780110c86 0xf046044f6998c6 0x3db608f817c9ed7)) (q (w 0x3dbe3f78ead0f0d 0x38a27b8c2c51c51 0x23927b9c3c1077a 0x21527bac87b048e) (w 0x3dca7bbc8c10c82 0x69c3bb4f738b32 0xef470c4f79833a 0xef46ba4f7b8782))) (q (q (w 0x397c3fd4f7d8402 0x1afc140817d1cbf 0x47c5044f7f8dba 0x23cc3ee87ff1f03) (w 0x322c4514f8390f6 0x21ac49888aa9f0b 0x21dc12388e09f0f 0x219432088f29f13)) (q (w 0x5fc4bd83709f17 0x7f410082d49f1b 0x3de464787789f1f 0x18fc4c38878991f) (w 0x1aa612386a8930f 0x1e1a665cccb10ed 0x2b7a7bcc8ad0542 0x3e143e44adf833a))))) (q (q (q (q (w 0x190443d4f859d02 0x1f4a7c9c84d1f23 0x47c3bb4f958332 0x3e5e67b82a10f02) (w 0x3b264598ec90f9d 0x36127ccc3ab1d31 0x37341f24f9b8596 0x3c160d38f049f3b)) (q (w 0x18927cfc2c507c5 0x2d7433980cb097a 0x26a40ae876516ea 0x1ae4359897913aa) (w 0xe7c03d81991916 0x6a40d187a68197 0x2d760d48d92897b 0x364e42f864111d5))) (q (q (w 0xb0c16483551c31 0x20627d0c3e707ca 0x3e8e008800f0016 0x3e964608ab90fb9) (w 0x3e9e0d1819d0f31 0xb3c0ea4da99b52 0x3d427d4c3e507c6 0x18fc3fe48d391a6)) (q (w 0x2304098887a9ea3 0x22e645c8fa29f57 0x3a327d1c2c31795 0x3a367298e2b1bf2) (w 0x6cc3cc81b90eed 0x3e8e1e08fa28367 0x22ca7d6c5190fb9 0x22ca7d7c7cf0a32)))) (q (q (q (w 0x204c01d4fb18a1a 0x345a7d9c7cf1166 0x3ecc40087bf01d6 0x21ac6f984ef07da) (w 0x1c4c3908d2f0f56 0x3eb44794d2f8e3e 0x3d267a488b09f5b 0x27627dacf510ffd)) (q (w 0x72c6b84fb78c7e 0x72c1f44fb98592 0x30d27dec2c91f77 0x7f4117823b178a) (w 0x69c7084fbf86b2 0x1de40d187749c23 0xd644b54fc19c22 0x23ac2a888e492d7))) (q (q (w 0xc4474245518f2a 0x3f1615082809f87 0x1f3a7e3cf4b1165 0x1f627e4c7ab035e) (w 0x371a7e5c7b7035e 0x3d2c33a4fcd9df6 0x1ae475c4fcf9166 0x3ae08f80eb0672)) (q (w 0x5ac0b884cf01e9 0x143455b890282d7 0xb0c1628a36899f 0x3f4666687c29d73) (w 0x2a9a7e9c5cf163d 0xeec45c4fd58396 0x133c4514fd7877e 0x28dc1314fd990d6)))))) (q (q (q (q (q (w 0xa8470d426399de 0x14347918f55117a 0xf0c1834e1b8cd2 0x3f6e3e189cc860f) (w 0x2d02798c1fd1e61 0x3d3c0ea4fdd8b9e 0xf941f182c304e2 0x3dae1008f6a9e9f)) (q (w 0x38ac74488111bf1 0x394c32f86531ed6 0x15ec30d4f6b875e 0x3d727f0cdb71fbf) (w 0x15fc26c4f5d8ade 0x16127f2c33d1fc7 0x3f7c19b4fe789aa 0x3fa655d85049fbf))) (q (q (w 0x98c0e584c70a89 0x3fa421d8ad10a8e 0xb9c3e18ca3154e 0x27cc7f280f91fbe) (w 0x198458f84af173a 0x3fae67a817a8a8b 0x3fb60d18ba70a89 0x12bc3308db10c2d)) (q (w 0x15e45c884e89fdf 0x3fc619884d9081e 0x151c58f84af1fde 0x2b427f9c35b0cc2) (w 0x133631d8403099a 0x33d27f6cff31fd9 0x5fc0bd8cef1f7a 0x141c2a587290d7e)))) (q (q (q (w 0x3fa465180510a02 0x2e747f28fdf01f2 0x12bc1ac8661163e 0x24827f6c1a31fda) (w 0x3fce03d84750542 0x42c64b81eb0f89 0x3fd65ce8ae70822 0xf941f182c903a9)) (q (w 0x3fde0fd81fd079a 0x228a7f6cfd31fd9 0x1afc7fcc86b1206 0x9bc0b94ffb8e52) (w 0xf8a7fec3bf07c6 0x3ffe16180bf04e6 0x14ec7fecffd03a9 0x10043e18aa71ffe))) (q (q (w 0x7c274890b07fa 0x3d040898d6d067a 0x28147fd854a803f 0x9e41f081749e83) (w 0x3d027fdc3bf00c6 0x5e44514f418a8e 0x1c7c35f87131f0a 0x28147a0854b0e52)) (q (w 0x28dc56e41798a8e 0x5d408e81cb19de 0xd6c5fd500182e6 0x134c2ba833ca007) (w 0x1a3c8018dbb0cb2 0x19447f3500586b6 0x3f7c19a8f5d0c26 0x1a3c1ad90051fca))))) (q (q (q (q (w 0x40162178ac69ebb 0x3e12803cf1b1165 0x2fc39480750d7e 0x2ada804c42d0a96) (w 0x5e2805c547140a 0x39441f2500d8346 0x1854100831b1be2 0x172419b857b098a)) (q (w 0x14340988aee9ca3 0x68c45c882f10e6 0x5842268054a01f 0x400405382650a76) (w 0xefc03181cb07c6 0x7c0f4900f154e 0x151c72882e701ea 0x128480684a90966))) (q (q (w 0x3fb413d81a31eba 0x116a00fc68f0b92 0x5fc13180750586 0xff439480330d7e) (w 0x4004283853b0a96 0x3e408981f700c6 0x39ec2bd83bf067e 0x3d42e485471a3a)) (q (w 0xf8476640a786aa 0x3de413f445b877e 0x14ec22c82790482 0x33bc1df85472002) (w 0x394680387290dba 0x1d8c766c42b0b09 0x80c03580630812 0x5f408e845a8ec7)))) (q (q (q (w 0x1ca435f8cef1ca2 0xefc80085070a96 0xb0c0e5801c88b7 0x14ec22983fd08b6) (w 0x403c1df87632002 0x3d40538611065e 0x151c2e4801f06aa 0x403425484b30d1e)) (q (w 0x3fb40d18f5d0942 0x2a9c0e58262803f 0x3e417387c31e82 0x3fb40d18fe51fbe) (w 0x1a3c2e4801f13e6 0xd543e18e7a814f 0x185c264863c88b7 0x151c05383551fe2))) (q (q (w 0x7e00f8f5d0d1e 0x29e6778913200d 0x3e431ecfd91165 0xa02553c3390ec7) (w 0x1362728ccef1ef2 0x183c5fd4f5d8afa 0x19642b9861897f7 0x25541df8c269fb3)) (q (w 0x9ec5b48cef03aa 0x3fc63288580984f 0x36dc7ec860109aa 0x3f665fd868d0672) (w 0xcd4808c4d50b11 0x40562bb84d8a027 0x180c32c901317e5 0x1a345fd8fd90c1a))))))) (q (q (q (q (q (q (w 0x2a9e0d18aa697e7 0xf8a3b1c1a30ec5 0x2fee34682c51eca 0x3d961df80632001) (w 0x3e14435807b1f65 0x5e4805854b07da 0x2fec7b28179940a 0x101c26584c70f86)) (q (w 0x2704207857709d2 0x2e743b1833d09b2 0x2a9c17382f10c1e 0x68c7f6854717e6) (w 0x135c2c44763803e 0x2e2427444d78666 0xb0c0e580c4954f 0x1ca411986dd1ca2))) (q (q (w 0x14ec229854b07fa 0x18c5538f650a0e 0xcfc104821d03ca 0x403480780f509ae) (w 0x128425984a90c16 0x1a340d18fed0a8e 0x1d8c1ad8355003e 0x135e0d1863c8467)) (q (w 0x15f427484c90c31 0xcfc31ec4d9081e 0x3e42a382331ecb 0x3fb43b1835b09ae) (w 0x33bc58890068467 0xf9c0b981cb023a 0xb140bc83bf00c6 0x270426584c70f86)))) (q (q (q (w 0x160c5ce84e90ad2 0x183c1978e050842 0x3e411982f10c1a 0x1d8c1aa835b09ae) (w 0x1a340d18fed0a8e 0x3ef47a0401f803e 0x84c19e80f9014e 0x36ec32c40a786b2)) (q (w 0xb247dd8ff682f3 0x68c053801e8467 0x386c785401f9fda 0x29e2a7854b1e46) (w 0x135e43e81311185 0x7a3b1cbf31451 0x3c418f4b119452 0x179460e86011486))) (q (q (w 0x3072078c3bb07c6 0x386e16285e51c52 0x3f5c4178ecb10e5 0x3c470d83e3077e) (w 0x40143c04e1b88d6 0x1d403d84690f12 0x151c502900b02fe 0x281c4854f0b8346)) (q (w 0x2ba46688f0b1c36 0x151c13d83370822 0x1a3400f8fed0346 0x18346604e1b9622) (w 0x2c4470d8f41866a 0x386e07c801f0ec6 0x2c944c1844f0bd9 0x37027c2c487059e))))) (q (q (q (q (w 0x72c1f28fb38776 0x3b2c4734fbd9faa 0x21f27ecc8751176 0x3f6456c85a9048e) (w 0x120439b89190ab2 0x119c38f842f08d6 0x1d4794854b08d2 0x2814805817f02f6)) (q (w 0x10446688f851f7a 0x3e40d18547066e 0x386c7a0810b0226 0x7c3b18b110d1a) (w 0xa8460044819fda 0x2c4621389e08ec7 0x386e514860f15cd 0x7c2408f418672))) (q (q (w 0x3f6608e81728903 0x11ac1df806315ea 0x278478584cb098e 0x367c65e8f8509d2) (w 0x33042c381eb1c52 0x151c13d85cf0822 0xccc1ad83550346 0x3e408581130902)) (q (w 0x290a65ecfed003e 0x1284254900f0406 0xefc03181729e17 0x2cfe0e58b3e80c7) (w 0x3e147858ae9067d 0x172c5738e1b0822 0xd5465e801f04f6 0x246270dcfed0902)))) (q (q (q (w 0x104466886830c16 0x1a0e2e78a2915ce 0x24667fd804f00c5 0x3fb465e8e1b0d05) (w 0x1206240835b003e 0x2c5a489c0751225 0x16546904cbd8426 0x7ec16585cb1c37)) (q (w 0x1e2409887809e17 0x1afc0bf817b00f6 0x3e478580a70e52 0x8cc00f8fed0346) (w 0x2e5c2a3848106b2 0x39ea00fc48106b2 0x400c7f040a786aa 0x120657082ef0cc6))) (q (q (w 0x3745cbc11303d5 0x38a41d58a630716 0x198c4088481098a 0x15ec711448185de) (w 0x198c19c8a9d06b6 0x2b842408e7b85de 0x2e5e0858b968903 0x7c1778cbd0901)) (q (w 0xeec6f8401f84f6 0x8045b482d503aa 0x3ebc07587ce9e17 0xc6c7de886b1166) (w 0x30d432c8e611e16 0x1a3c5148ab50aea 0xd6c13d89fd0a8e 0x13545f840eb9b6e)))))) (q (q (q (q (q (w 0x3c2c613800e9fc3 0x29143e74c2784f6 0x22cc4568faf19ea 0x309c7de88ab10d6) (w 0x151c7308fe1102a 0x81c104835b13fa 0x3e46db802901d6 0x7942698c96984f)) (q (w 0x47c5224fed8052 0x1d3c3a18ff78a32 0x3fee406897f0e4e 0x309c73084111fd9) (w 0xa4075868d0cce 0x27f400f81a31b6e 0x10ec55d40eb86b6 0x34bc4514abb957e))) (q (q (w 0x2f5c55d8a050a96 0x3c2c05681cb1ff6 0x16247428cc10d1a 0xd6c4fe854704f6) (w 0x134c26a86c50402 0xc3418882070226 0x3ac06f833505f2 0x3ae07c801f0346)) (q (w 0x2cfc613cfb71c31 0x7541df8b989a5f 0xa4c6fb83e307d2 0x23925ccccef12aa) (w 0x3cf44784f839f06 0x3e0c31f854b1e7b 0x1ae435b89790e3e 0x20545cc8b9b1fd6)))) (q (q (q (w 0x3e40d185470216 0xefc7d94b99803e 0x177c1f183e91b32 0x307466889e10bca) (w 0x81c13d810b0822 0x36662e48029003e 0x9d4511843708c5 0x27fc2f683e30aee)) (q (w 0x2e646cc8487059e 0x7c55a85c90cce 0x27fe014820901d6 0x152a511c1a304c5) (w 0x1adc38f8b999f5e 0x18fc46b4fb39fd6 0x3ef47d94ccd999a 0x68c0858a23199a))) (q (q (w 0x288e014801f01f2 0x9ec2088b111839 0x33443e24b118b9e 0x3fb62e78ccd8822) (w 0x3ac19b89ff1446 0x40424ffc01f040e 0xccc00f82070b92 0x81c6604a2393fe)) (q (w 0x400631f87949ff7 0x25ec7c150038f26 0x44c5888262a00b 0x2c4610380f90346) (w 0x33040d18d2f1f65 0xd541998a231622 0x3e400f820713fe 0x1b647c340eb81d6))))) (q (q (q (q (w 0x33bc0bf89ff8d76 0x13fa511c0f90346 0x3fec5114b118282 0x3bec6f88293059e) (w 0x7c06f82f9066a 0x33040d18fb29447 0x81c5118f0b0396 0xcd417c8efb07ca)) (q (w 0x3e407580df0662 0x3ae00f854704f6 0xbe42bb80e709b1 0xcf419c8f0b186a) (w 0x384c61a4a2386b6 0x2e422f4f8786b6 0xc342e18bc90d8a 0xbe44e080610402))) (q (q (w 0x39c27d84f517ae 0x199c1ad833909b2 0x8742ba85770d1e 0xcf47c385911446) (w 0x151c13d835b13fa 0x21ac7b788a289eb 0x401c27dc7290d7e 0x10227d9c1a31447)) (q (w 0x8745c481f900ca 0x1c427f84a7040a 0x152c08e850702e6 0x1b6c351896502fa) (w 0x37c47d482930502 0x80418682e5061e 0xcf410483390a8e 0x1f0a038ccef040e)))) (q (q (q (w 0x15dc2748bfb080e 0x38c50b84d91712 0x1c417c800d0962 0x68c27a85471f66) (w 0x81c075833d0672 0x179460e4071803e 0x8744e0843d1306 0x81c18682e51be2)) (q (w 0x402e2588ae69f67 0x3ece7d9900d85f2 0xce419e8b610cce 0x3f942bb85e8a01f) (w 0xf34073827509b2 0x2e6c1f1830d05f2 0xcf48078071059e 0x1c600f80eb0672))) (q (q (w 0x334457484c11485 0x34e2807cae70822 0x100c1038ab51982 0x136420f84e9098e) (w 0xcfc00680e301ce 0x15dc2f74d39979e 0x100c253849909b2 0x403c61382c5154e)) (q (w 0x2e242e4854704f6 0x257c3ed5013840e 0x3e0c31f887911e2 0x16ac2a787290d4a) (w 0x15dc5c785e908d6 0x2a9c59f84a709b2 0x17241038547184e 0x2ad43339013059e)))))))))) (q (q (q (q (q (q (w 0x1c42a383551a72 0x68c00f80eb09ea 0x1f0c24b8ffe80e3 0x103c27484070806) (w 0x39c05584d90042 0x8619c82f9001a 0x21aa055c63f11d1 0xc341f281cb1d92)) (q (w 0xd54785833905ba 0x1f7224bc54704f6 0x20ac4798fad0076 0x2e3e0d1887b113e) (w 0x34073868d1bd1 0x3b265e7833f1c0a 0x47476482091ca1 0x1ca436e86bf02fa))) (q (q (w 0x81c6778a370a9e 0x7c07584f500e2 0x125c0104e518346 0x9ec2a3833d043a) (w 0x7c07584f500e2 0x146401d44978346 0x21e441388f10fb6 0x68c5c7863f113a)) (q (w 0xd546138b3f1732 0x3ac27a80ad092e 0x288a01dc01f0346 0x3fb40d1803b1ca2) (w 0x3ac27a8071040e 0x91c473403b803e 0x18fc478407190fa 0x125e10e89c081d7)))) (q (q (q (w 0xd6479844f5979e 0xee00f803b1447 0xd6c1a38fe10671 0x7c1038f49068f) (w 0x36625c7c03b156a 0x2e6600f8ffb0666 0x19946ccc5c91f09 0x2e648078cc09ca3)) (q (w 0x172413d8b8f1ca2 0xec55a801f040e 0x20461718810971f 0x2e667158e471b65) (w 0x1a3c40885751869 0x4844514db386b6 0x1ca435f817b0f9e 0x36cc3328a050a96))) (q (q (w 0x42c5cc8db71f7a 0x9ec07c82630226 0x2e661ad89fd0a8e 0x15dc1768bb51b65) (w 0xd6c7c38339067a 0x114c22b8fd89ca3 0x127c1d68af501ea 0x2ba40ea846b140e)) (q (w 0x281e2a38b691e16 0x119c764c47b17ad 0x1ca435f817f00ea 0x281c7de8a050a96) (w 0x104466081130216 0x1df42e78a290cca 0x81c72880f91732 0x151c13d835b13fa))))) (q (q (q (q (w 0x38ac7238c14940f 0xcdc4d98dc09733 0x281c7a44b999732 0x7c01d8b8f0346) (w 0x394677283e29b83 0x270420b8d9f0b09 0xe34176832f04a2 0x15a42c04ee58716)) (q (w 0x2ae05588ea9f07 0x3f662e782071999 0x7c0d18a071b82 0x2ad201dcb8f0076) (w 0xf8c0fe82131bae 0x399a5c7c3590596 0x23aa6e0c35903fa 0x33047a44e678c7e))) (q (q (w 0x84c6e882071fff 0x37ec2a5501383fa 0x404c01d4dfb8a32 0xf047cf401f803e) (w 0x3e7e2e4877a8077 0x5860b084f71e71 0xc1c149867b0f29 0x28f44608fa507c6)) (q (w 0x13de13d8f7b10f6 0xc1c14989871d49 0x194c2a38fa907c6 0x2c71649878cba) (w 0xef46eb8e2d801e 0x194c01d84f7130e 0xf742b4865d171e 0xccc7ff44f7956a)))) (q (q (q (w 0x81c32980f909ee 0x3e1480744f79f3e 0x3d244c3c5c91982 0x9ec55a865d09ee) (w 0x13de7cf82070ca6 0x1a1c34585e107b9 0x17861de8df10622 0x13de0d184f7003d)) (q (w 0x13dc7b583591f35 0x13de00f827b1f3e 0x184a6ebc5c91681 0x15d42b7833d09a6) (w 0x3a9632d86270cfa 0x3fa428080511945 0x44c07c84af1fbe 0x228c55c87ce9ed7))) (q (q (w 0x152c2838f6b1f37 0xc1c7f586b70e3e 0x196c51480f904c6 0xf043e14f6b8ef6) (w 0x13a41fe840119be 0x15ec7f28b931b76 0xce419e82e70426 0x1dec2a38ea51ed6)) (q (w 0x109405f4cdf8cb6 0x1440268ce314c2 0x2aec30b82c300be 0x159c5cb8e291fd2) (w 0x3e432d8ca9095e 0x21ac76f88aa94c3 0x1c7c2a585070d12 0x3fac35c86b714aa)))))) (q (q (q (q (w 0x98c2ac8e29167e 0x21ac09888a299c7 0x338c269861a9dbf 0x3a5a671c0f90cb6) (w 0x338c74bc3c30782 0x1c7c2a58507132e 0x98c5308ff90d6e 0x28a42a380f90662)) (q (w 0x337c1ac83550cb6 0x15e45c984e894c3 0x3dfa671c4d9083e 0x153c0318729023a) (w 0x151c51b81d519de 0x228c28787ce80c7 0x9dc0318b3f2012 0xf044c5868907c2))) (q (q (w 0x152c59f84fa80c7 0x3c03185070a7a 0x13a4485856d07fa 0x8742bd81e50c2a) (w 0x196c514833f0412 0x12a407a84af06b2 0xd6c67184b306aa 0x3b32031c5470ef6)) (q (w 0x1a1422c8409081e 0x39f410183c10d0e 0x18c19786111b76 0xd645308ce30952) (w 0x28a466f835506b6 0x196c27b81a30a8e 0x35d2031c01f0ef6 0x2e7c26c440f9846)))) (q (w 0x324c55d815289f7 0x197427184d317ae 0x3d244fe810b01f2 0x3e413183071f36) (w 0x262e1ad8f489217 0x13dc00f81a31216 0x90b80c6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,36271648783038509220282407),(2,1094498417932353582),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,62871522110316105037914252),(15,623980117222848017455126929433),(16,12455253478300517331248564669490402079472821765590283816411270),(24,954875282531164297),(26,616553988218233288327626342535),(29,1139543209829400749),(44,9298276025712023183453),(49,4929103434764322901838598037037081),(55,41875550150666088433361839619449159818),(56,1135009369000632363),(83,623997346629544489140610285740),(84,132505044336841),(85,136355684155504),(101,170161123746613011926532778396934891323409),(107,8117414157133615882380),(117,138554706460793),(118,703177750965524787600633831443),(119,8117409665079062012051),(120,341683876577619462448846160784378293534877),(128,117570471175457090184601610),(129,1121502422705283232),(130,14462490561363849658374),(145,9335174031210079281335),(148,963137300016940955029874106391),(149,122407096840658888262115334),(150,14020088509750865256508),(176,8154411228622287495303),(181,56826155070416369027793036),(188,9187523499831867146419),(217,85771571437601),(241,23757471843),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(249,14905419600110310195234),(250,92918531571846),(251,95117554827398),(252,99515601338502),(259,1982691),(261,1324087979945549830),(271,8781668101465398689926),(277,1425454),(281,623989486767011060931932438673),(293,2150183021712667094620374800023562),(298,95669055742090),(299,614090197656203182337657528486),(305,4868288383930469452366684025511958),(333,13577348635934796931113),(341,153824247165813226898073070772647151149090),(361,8855301948225745174700),(363,1080969475564880016),(364,1026944424327389391),(368,11289920813158069854226),(373,9003105606938620502163),(378,837769598330101906),(379,1089971177462849682),(380,1089973376486105234),(381,1089973376620322962),(387,1139516820946133137),(402,37781330205429361757511722),(418,136352327213111),(419,623997649082576517005191897271),(434,136352328261814),(436,136351858475181),(450,8781492448434473623694),(482,9335178535359059763357),(493,2535600816705977672617048215519264),(494,1139548710609158337),(508,2434178864865653355518960026845218),(509,1008911880251637793),(518,9335079445721964470471),(519,9335178535360401998001),(528,130857051955366),(529,1121528814340014256),(531,1117024664621293736),(536,12765628834200420605963),(537,896368328807712184897381171210),(538,32040223946946570214768650),(544,589325352868681384936845983882),(557,5111786263590519763154935995531432),(572,914318695957905547),(574,132506722255014),(575,8781582533071002132619),(576,76171292622639005550624936),(580,1085492869623087313),(582,1085492868750647441),(583,76171219038349435975999696),(585,1085498365570318481),(587,824250551097245834),(589,1080987069898670224),(590,8265100726655300206736),(594,34458075586179676921987090),(606,105559626096671),(610,76171551124784806201032882),(614,623997346814246135751838908601),(615,37782510941167465194053654),(619,9298140900131283918875),(627,136904500322508),(634,8929061901821495361674),(635,596745436358569651407346196505),(637,1117015867118993558),(648,1094475876803010707),(657,1139536064883155144),(658,1026942225773822109),(667,1139536064882999453),(671,1135030266232520860),(672,1585329197751205905),(674,188590986487486926615015821530400199500156580911120415),(680,5030631836450412980301235348799520),(685,9334975834338937225364),(686,626473226892803381103231918235),(710,1117027414004367540),(711,1621361843598065704),(717,616566986126428274670519582893),(718,1139547611097211064),(719,1117024664621220008),(723,20771479611373918284407259527203119136),(730,13429734148749316948012),(731,13429788191944845393964),(734,11585037196439035723823),(736,138554573168844),(737,138554573168812),(738,131957301805228),(739,2974043),(747,136905573720233),(752,76473450412166856480039091),(753,15906513073),(760,1085495067303846033),(783,309521584144376938896866738210),(785,91284746309640615218200616),(786,36272091640008663909163026),(795,75567014414489848808702132),(796,1135041812513849524),(797,1135043461982617785),(798,74962366942648608872521878),(802,213863065600054),(809,139104932995265),(828,1085495067438088337),(829,225322920576877649162462814225),(830,1139547611231748280),(831,134706416558269),(833,9150679567225415393430),(840,14351864145614343323654),(841,37783101309053563100954672),(842,14499438098204019736582),(843,8855139785649448001595),(844,14315123789751604543522),(845,14942159955973048975366),(846,1012654900665982928595003260938),(847,15089887040847405711394),(848,1445717610041507888),(849,3514655),(850,3547451),(852,32340979549720044529565710),(853,3481873),(854,3547409),(855,86742825904327642453377050),(856,3514649),(857,3416349),(858,3547421),(859,3383583),(862,8412584596255769239727),(863,3547423),(864,14499591230488700059682),(865,14647165183078376472610),(866,1121502422705299616),(867,215512333041718),(868,117579178034163979120885800),(869,788217906391629963),(870,14647165200672710262850),(873,616566981956874076480680198176),(874,1445681871819456550),(876,3481903),(878,3547439),(879,3186995),(882,584376614251204040031361687691),(884,3383611),(885,8892402625598476386480),(886,264948488215770193770485899281),(888,8265010643666361106462),(889,80273610948675),(894,3547457),(895,3285357),(896,2028448957264014187361744988487686),(897,14942313105852063088706),(898,80273610948709),(899,711649014735487006),(900,15052993570294320398402),(901,297140974714950986839901093940),(903,130857454813223),(904,9298280541963283046608),(905,3383643),(906,1292583126337929242),(908,3514715),(910,1089951383434608754),(914,3023201),(915,1080944184179867760),(918,1585329197751541792),(920,8892199938323725557814),(922,297137347420929252496962289698),(923,3383659),(924,32644945066125572801159182),(925,32342381650910976496189482),(929,702641815480746012),(931,1116972981198831736),(934,9335079442422691348680),(935,80273610948714),(938,10551785325185745502233),(939,125359158288584),(940,8855301942176215605295),(941,136355885326525),(942,8781663602815117344928),(943,116560246251666),(945,2535581007247682056352313026805777),(946,11585118278274758623261),(948,1878069771338743868),(949,851282596369686674),(953,114363101986951),(957,16980533486),(958,136904365957321),(966,133055940337760),(975,80273610948632),(976,9298244511517264969931),(993,1026919683100868776),(994,9150666055327692898502),(1009,11806208973589243494429),(1010,869298093987979421),(1025,32644945066126123295170586),(1026,1094477525197996179),(1028,819735405792378934),(1030,837749804301860922),(1031,864771402066083904),(1032,9224241334399477915822),(1034,113259496685702),(1036,981864992377716826),(1037,1008886590141939808),(1038,9224214307853307166858),(1039,125903880405126),(1040,1126015917870137491),(1042,136905372590285),(1044,34156139261156903793066016),(1046,1562766664964194318),(1047,1135006073687965820),(1049,136905372745935),(1053,100067437764751),(1054,125359426347153),(1055,136905372762319),(1056,626472622208523625060424384684),(1057,1071970524325077127),(1058,1071980970021150855),(1081,837768498281513018),(1116,981883686357368922),(1128,98967590600810),(1129,1080962878159519856),(1135,76171477310752275358351477),(1146,8264925050529462878257),(1147,109412398870107956040917039),(1148,125358554357963),(1149,2629919),(1150,1445673074652561430),(1151,100615380738099),(1152,1292568831210160160),(1153,10551947470165694996502),(1154,5801383230797183359292692140400662),(1155,1292568830941724704),(1156,8264979067335235330075),(1157,34231535857084097299924909334353666073),(1158,3383599),(1159,1585320400517603359),(1160,2892063),(1161,1589849285690908694),(1162,2892091),(1163,8855148803293056737310),(1164,584374196584054767858239045771),(1165,8781677116362912743566),(1166,1026937277300465809),(1167,8412670174545636294795),(1168,309519165923712734181814820878),(1169,11806425149669892284448),(1170,8855419025868775497821),(1171,2482463),(1172,8855139778499468304443),(1173,1585329197751148561),(1174,10551947470165694996494),(1175,86441775180659589822799886),(1176,11142315338119512449038),(1177,7121262966551994310710),(1178,1094477525801844870),(1179,8781663602814647148686),(1180,1013406134097330321),(1181,282280554095039643588122443794),(1182,100615985512590),(1183,133055538421906),(1184,11806479192865622130736),(1185,1130538209128112274),(1186,1364608281359892494),(1187,10551974489564368805902),(1188,7121280982050149761170),(1189,9335151511010368905354),(1190,2629947),(1191,1013416029701980302),(1192,1445681871819423758),(1193,16644980842),(1194,14508844000472858901004302),(1195,125358218330254),(1196,1071984269831102639),(1197,9335178538109382574258),(1198,19647258394216945615552526),(1199,37782916796570231252451357),(1200,932341340871843994),(1201,819751350120341558),(1202,3514721),(1203,13023910258534722691104),(1204,1445708812874547232),(1205,1085473625350676640),(1206,29319845686869884500394006),(1207,3121473),(1208,309521584070549411513952895005),(1209,707150362641645626),(1210,2892123),(1211,27808651491857247890653210),(1212,3416379),(1213,2580767),(1214,37783211917454912755327005),(1215,1134987379708313724),(1216,76169447916704787734986908),(1217,13960339658),(1218,1139536065151606984),(1219,596755411288074286424529289366),(1220,130305081319584),(1221,1089984372474847415),(1222,1139531116141191322),(1223,3579082717203525926944),(1224,1008893737302753326),(1225,71939129979840559521718410),(1226,69292378575947752997978706248991203359),(1227,139105000005852),(1228,133056880492710),(1229,16644686006),(1230,8781442908839042203787),(1231,869298093920985248),(1232,1139516820342284448),(1233,100617260753046),(1234,2048175),(1235,34156139369243293977493518),(1236,3416445),(1237,932341891634380959),(1238,14315123807345938333762),(1239,139105000005820),(1240,136351656951838),(1241,9224241334399545000109),(1242,1126033512875180210),(1243,9224214307851964899467),(1244,1139516820946329760),(1245,1589797059895279630),(1246,864778549428609088),(1247,87420772114478),(1248,824241204979908742),(1249,788217356300238987),(1250,932341340804661275),(1251,136352328237120),(1252,136354475720800),(1253,1085473625686343855),(1254,1139547611231699122),(1255,16980492507),(1256,19647258394225192422604814),(1257,120407261962387),(1258,3416411),(1259,130855844044942),(1260,1089970077414260850),(1261,1085473625686253728),(1262,1139543209829310624),(1263,9224362949183415115915),(1264,589322330480304826479157575814),(1265,4827778054336911403977479103758496),(1266,127556637876399),(1267,2312358119223893354409706884513798),(1268,100617059385486),(1269,1134992872366907451),(1270,8929061886975671803965),(1271,19647110820264355939139598),(1272,1094495670428213395),(1273,137455262802130),(1274,8781492448984833335435),(1275,1126033512673812693),(1276,1080959577744744497),(1277,1094478076094898346),(1278,16711983288),(1279,10589358942090323943438),(1280,72544330835976965502140558),(1281,3481969),(1282,1135030266030686301),(1283,23021427560172149958599235814960325531101986816031),(1284,94905289007684416478355482),(1285,11806208971939372072977),(1286,19647110820272602746191886),(1287,136355885498548),(1288,71939129979843309844152458),(1289,6494024117452704669832),(1290,76171219038323593962684585),(1291,9224358440635716550794),(1292,986391134476787871),(1293,7084382987553988771984),(1294,720663362091008147),(1295,9298010295746184970396),(1296,94904624852840169098043423),(1297,1089977225179488425),(1298,1126002723596443802),(1299,19647258443769736931311642),(1300,2048207),(1301,16616688737389691836617105506075492358),(1302,11142315338119445266446),(1303,19647258394225192691040270),(1304,8781587041617827709063),(1305,1711502556964683836),(1306,8781487944834846146698),(1307,1080977169931051089),(1308,1418669620776599584),(1309,1445688469694529562),(1310,1116994973847191595),(1311,6863008486290155315225),(1312,9224362949183414952095),(1313,1085492868750647503),(1314,309519165923766777377276010522),(1315,932333094467453063),(1316,14020088509751603503133),(1317,990912328639144083),(1318,3481963),(1319,981870484633411611),(1320,1139548160517701813),(1321,1071960626908471438),(1322,3416427),(1323,1139548159443697773),(1324,52174511276858908223245567086349860904),(1325,1013416029702013078),(1326,7711175889568714145814),(1327,7674750854956036792460),(1329,8965986917367544127627),(1330,14020088508102268911676),(1331,75566829690313690879967366),(1332,133603951558803),(1333,8412728722990328021142),(1334,133605361270938),(1335,13577366650333239574576),(1336,13893189774),(1337,1026944424931451080),(1338,7084252354570109820987),(1339,14094229639),(1340,1026942225169875094),(1341,15302631633),(1342,936862535503962271),(1343,1139516821147566234),(1344,120407194755214),(1345,8855301946026721869968),(1346,134705476894920),(1347,1139540462862344379),(1348,15302664396),(1349,115462613680263),(1350,1013430876397363357),(1351,136352328261805),(1352,1085491219147604166),(1353,106115020226720),(1354,62871522186872349894213771),(1355,9150454358654328406176),(1356,720663361889640587),(1357,66498041301227763498385548),(1358,1094477526070509718),(1359,8301904115868982468750),(1360,1094477526070542490),(1361,9224241334398806737050),(1362,8818412964777196601498),(1363,1117025213907468500),(1364,123709823721632),(1365,1139548160517701693),(1366,139105000063189),(1367,1013397337668722827),(1368,8781582533070666449035),(1369,9224471048769685119159),(1370,2048241),(1371,157786428899360),(1372,3579078195460010385430),(1374,1071984268556034183),(1375,1126020317460406426),(1376,6973675491067398676618),(1377,1094498968359362743),(1378,68915560944106289157628051),(1379,27808651491856696322809878),(1380,18136064199188913963876366),(1381,309504657042854804172140847118),(1382,1013430876196315281),(1383,1292566082363932698),(1384,9224362949183415107788),(1385,11806479192865420607517),(1386,13892804755),(1387,9224466536923250507926),(1388,13356005721448725102666),(1389,4169432588351288246304),(1390,3579028655864109285390),(1391,10551974491763392094230),(1392,16309403835),(1393,702640708921843736),(1394,626471413319597518921848758476),(1395,14094557334),(1396,589322330480304826479761670288),(1397,1071971074416271499),(1398,190771777732640),(1399,3579082731498653351962),(1400,12765561280205473407007),(1401,1126002722589589565),(1402,3579028655864109285398),(1403,932333094467485841),(1404,1085498367248097449),(1405,1139516820946149533),(1406,4169432588349140631569),(1407,932332544376094859),(1408,309517654212968340240143351840),(1409,309517654397557380915957006361),(1410,1589839395724034140),(1411,1589788262728417302),(1412,4612122903329129103389),(1413,8781632078167615832262),(1414,824246703410593939),(1415,136351925035066),(1416,8117553796212875042955),(1417,14094090375),(1418,824256049930616982),(1419,869295345343209638),(1420,950360688727310483),(1421,1071980968544755881),(1422,1121527164267061417),(1423,16309403867),(1424,1121502422369616022),(1425,1139547611231781084),(1426,119860727767244),(1427,76171551124784806201295058),(1428,986403780672577675),(1429,1589803107410591770),(1430,123709354016928),(1431,1049444828667314345),(1432,4612203982417885093917),(1433,136905372827856),(1434,11806208971389683367961),(1435,9298244511517264969932),(1436,9335178535360402260172),(1437,4612172457219889520669),(1438,8117288055794293702795),(1439,106114483200145),(1440,16980492475),(1441,66498742218955219549765772),(1442,123708816728209),(1443,95669055742095),(1444,106113609998385),(1445,1072111691360620170398830813226),(1446,1441249191900184608),(1447,1094502817858281626),(1448,8458383848191200402402953375744026),(1449,1950076232918024206),(1450,130855172120615),(1451,981886983818403975),(1452,13023964301730452537376),(1453,132505782575305),(1454,86867928686625),(1455,19647258430245742634549270),(1456,16779190479),(1457,9335178535359059812509),(1458,75566645222872955261149354),(1459,720663361621205127),(1460,72542670448848202592682128),(1461,1085473625619144864),(1462,13577366650333239771216),(1463,626473226929687871399392805064),(1464,8377254202826782809875593961103402),(1465,10551803352778528759833),(1466,12765709898993713274909),(1467,594269556353898501132059508880),(1468,9335178537559559864540),(1469,544757697290793403921059717260),(1470,66498742345067554189582476),(1471,14094033031),(1472,3579082717203458818077),(1473,136354475909320),(1474,11806353092076122865689),(1475,14020088509751939129436),(1476,16175087817),(1477,1085473625686147217),(1478,1085498367919333552),(1479,1090003613928317097),(1480,137455262777557),(1481,139104530219221),(1482,1139544311555596466),(1483,124806851911818),(1484,340320253833786432262557511321839406817414),(1485,1085473625417687185),(1486,14094360711),(1488,619044982009632786058770268307),(1489,209463475404832),(1490,4612208489316651335712),(1491,16309428443),(1492,176478126571552),(1493,37783396411922745173442592),(1494,100617260548231),(1495,1094477526070378631),(1496,76473782304933148607332490),(1497,1950141653927059482),(1498,1130512370671730834),(1499,75566792792319196128297106),(1500,16644833485),(1501,9224218816400803995787),(1502,828762947488833683),(1503,8892357587952868163744),(1504,1085492869623152800),(1505,138554640040137),(1506,1094477526137757862),(1507,136901546647657),(1508,1121502422705299632),(1509,869298093987979409),(1510,9335178535360469369037),(1511,8929061901822569136274),(1512,1089973376687267975),(1513,9224218816399394660499),(1514,136905574121529),(1515,16711975116),(1516,9335178534809304006837),(1517,11806479192865622130720),(1518,596759038582136555363808968904),(1519,11806479192865622065184),(1520,1139547610493149365),(1521,10883876259756947619846),(1522,1139547609687875765),(1523,75566792796825545340256426),(1524,842273746773524627),(1525,102816619479187),(1526,130857051480199),(1527,9335178530961013186717),(1528,1130540411842740422),(1529,9261387054913026457783),(1530,37782510941170765541015584),(1531,601707171482019217629267410998),(1532,4169450602747650113553),(1533,9261351020068693541037),(1534,5050916750343899878843975983390752),(1535,16913408201),(1536,309519165923789313519569469472),(1537,1126030213669077197),(1538,1139547611231715547),(1539,66497856851808571939332244),(1540,626473226892803397595906343085),(1541,235851754373152),(1542,544757697290793402271590924428),(1543,9224466514930870706330),(1544,9224493566766748229813),(1545,626472924476876542457211945160),(1546,869297544769175725),(1547,1135039612551176393),(1548,819742003734659211),(1549,932332544577454225),(1550,15571108047),(1551,8781587041621250498699),(1552,115462613950611),(1554,14020088512500852293692),(1555,1117025760575848616),(1556,1071957878666297519),(1557,1071970520297775179),(1558,819750800968704143),(1559,911199133549191299056666550380),(1560,774704907479539853),(1561,138554908754100),(1562,9298280542513306992820),(1563,4612208489314503598097),(1564,932333094467453073),(1565,136355549880497),(1566,136354475958472),(1567,12765561280206010277917),(1568,136351656599606),(1569,819690869933482001),(1570,563003284097728541),(1571,136351656190009),(1572,94018647244934),(1573,309514329630138468605683433504),(1574,819708462119526429),(1575,819690869933482013),(1576,68010231737541454230691894),(1577,14020088505352482938909),(1578,309519165923712737481087778833),(1579,4464548965583463874585),(1580,37781330205425513064038426),(1581,1026944424931295389),(1582,16309428411),(1583,3579078213603831447581),(1584,1126002723327918234),(1585,819754099772031030),(1586,133604555538579),(1587,3579078222947868188698),(1588,8781442908838572466311),(1589,8892402596458196713614),(1590,8781582535272575656075),(1591,8892402629996925550791),(1592,1013397337870123150),(1593,8781587041620982096031),(1594,1589821252104241226),(1595,6899902026121131114550),(1596,1013430876330262673),(1597,1094478076094660755),(1598,869295894964723857),(1599,869295895300276381),(1600,7121294492848293650486),(1601,106114617524393),(1602,7121294495598012334134),(1603,9224218816400804126867),(1604,94905289007702009469853725),(1605,10551947455322220896270),(1606,1026937277166223559),(1607,711654512695975969),(1608,1071971074416189575),(1609,9335079442422691332250),(1610,1094498968963530930),(1611,71939498968771828458766475),(1612,1657454962584191024),(1613,1126006022265364637),(1614,19647258443765338347929626),(1615,9298023808193931870364),(1616,8264857500385557954656),(1617,98416425255046),(1618,75566829861463123251609746),(1619,8781487944834846253198),(1620,133605831172274),(1621,8966135553747634798738),(1622,101167352111254),(1623,8781438389294415822982),(1624,114363102257291),(1625,32340979549718945017839630),(1626,11806208973588706598929),(1627,117111881121927),(1628,67707557569739948162424879),(1629,102815075917971),(1630,106115154460841),(1631,87421308977176),(1632,15168299174),(1633,986376289995833483),(1634,1017927327454445702),(1635,309519165923762277076787503121),(1636,626473226745148367570164220060),(1637,8855274904080005603375),(1638,1117024664956977359),(1639,1589862480904314922),(1640,1876175),(1641,96718234826095207838384153),(1642,1071982069801410702),(1643,1085473625619234989),(1644,1630414672719790122),(1645,130857454657702),(1646,131957301805233),(1647,2821375061955525818761047675198163289916047391),(1648,828762947891486858),(1649,76473708770191971362422934),(1650,1121528814340161702),(1651,114363102126215),(1652,8412728721890547925152),(1653,9224471048768611377335),(1654,720663362090942603),(1655,927828394320977935),(1656,932325396946477086),(1657,842261101920100502),(1658,927843788424183835),(1659,8855274911783164182555),(1660,1585335794820972573),(1661,160949132097932079029763121166),(1662,927847083938291759),(1663,111228776327857510518947887),(1664,8929021365024385925136),(1665,8264974609920868843616),(1666,71939498851661743459262606),(1667,68915892971992665942253714),(1668,71938059974096597565096074),(1669,9150454358654328373421),(1670,96768768688270),(1671,71939498793112749145948328),(1672,56826413423925238221193362),(1673,75566645222872955261149357),(1674,133055739748507),(1675,810742502202261534),(1676,131957301805227),(1677,864790096045736000),(1678,76171551124784806201073842),(1679,1085464278964977830),(1680,9298244511517264707756),(1681,8892118868581690892434),(1682,7084391984856363483200),(1683,1071958978312134825),(1684,9335128978718580891786),(1685,824250002012627091),(1686,986399381619163229),(1687,74962329909532379659346065),(1688,8264857502583775559738),(1689,73450028905343130795131018),(1690,1013415481691242664),(1691,58035265447549775629222032),(1692,5111781311528610921688233757950102),(1693,16174882992),(1694,87971601817747),(1695,8301958174457740894356),(1696,1089990967799464071),(1697,96217939001479),(1698,824246152782233734),(1699,100617260753031),(1700,9187505475537685807239),(1701,136904365957305),(1702,1026936727209050259),(1703,130307430555851),(1704,824246152782291087),(1705,73146911993214785828339858),(1706,109412078534791),(1707,510083890325488161882828259462),(1708,510085402036187522577743298694),(1709,9298172442926029996188),(1710,1089939837421527146),(1711,1008927827197264028),(1712,9224218816399797379211),(1713,1139547611231781052),(1714,56826413423925238221193367),(1715,1135028616763637916),(1716,6715263390865646919705),(1717,869297544769216672),(1718,101167351849095),(1719,1135028616763613340),(1720,1121502421899878560),(1721,711637468185468958),(1722,9335178535360401997996),(1723,4169450602747650056209),(1724,138004280074406),(1725,711604477467279377),(1726,1026944424327389329),(1727,1071953480082710663),(1728,76473782525637020488368316),(1729,1013423729169260689),(1730,1139516821147680944),(1731,837769589873303595),(1732,136905372827824),(1733,132506990543024),(1734,7490215850328657715346),(1735,133053122068510),(1736,132506722107568),(1737,136355549462640),(1738,9335174027362191507637),(1739,9187577554575019221164),(1740,1085487370856833169),(1741,76473745663674069051441309),(1742,990912328639144093),(1743,16108036281),(1744,155186539079191546771280519075977541050402),(1745,13577348635934797013040),(1746,13355929156955920621615),(1747,9298140884736309698590),(1748,86871888371745),(1749,1121527164266995881),(1750,8043694749126906568850),(1751,9335151509361906786461),(1752,138555110105273),(1753,5111786265404425001412043136680103),(1754,9298280541963953766569),(1755,1121502422369714342),(1756,869295345208991904),(1757,134704335896755),(1758,986380138286637190),(1759,8302021236950171861131),(1760,76171514204273959291510953),(1761,1139516820946280621),(1762,1071953480082833547),(1763,8929061902373466046630),(1764,76473561182718136101077164),(1765,76473561182720885484126380),(1766,7121294485151041167390),(1767,8892199937224012447774),(1768,9298280542510689714345),(1769,8892344068353730928655),(1770,9187347845151808798750),(1771,16980517051),(1772,1071984816164249742),(1773,842273746303697030),(1774,16779190447),(1775,8781492448984833450123),(1776,75564800543955386132258950),(1777,819741997224173585),(1778,1026944424864243872),(1779,125359426871515),(1780,9224358440632226857098),(1781,173179591688224),(1782,1139516820879220912),(1783,8781717634463827353766),(1784,869298094457921712),(1785,711654509138894875),(1786,11806425149670160719904),(1787,132507124932784),(1788,1026919682631098536),(1789,37783101309056310537617437),(1790,824246703410618515),(1791,1094475325906272403),(1792,1094475325906346131),(1793,7084252339176946802713),(1794,9150666055327558205606),(1795,788217906391654539),(1796,9224471048770557460647),(1797,869295895300268189),(1798,1121523863249158325),(1799,7637740263321761865758),(1800,86867928424465),(1801,9187523484988258820246),(1802,101167352135855),(1803,1008859097451470879),(1804,1116991675178483832),(1805,9298244511513506578601),(1806,9298244511517264969869),(1807,589328374592853540312551121064),(1808,9187564022332975931565),(1809,623997346814237132399331188919),(1810,1094477526137757865),(1811,125359426871453),(1812,124806650757288),(1813,8412557571359201657000),(1814,1026919682631073959),(1815,8412526040113757872262),(1816,869297544769167533),(1817,9150566931049000927325),(1818,15973703867),(1819,1121502422705234089),(1820,16778911919),(1821,819723859242360886),(1822,1126034063570518235),(1823,990912328102273181),(1824,101167352111263),(1825,619038935314314707081465405594),(1826,6899906541816393212058),(1827,68915893003520062491336849),(1828,6936818042713054355603),(1829,7121285483450149871763),(1830,1094477526137757831),(1831,68915671629080378624761991),(1832,91281020670894842747076622),(1833,139103590383803),(1834,5829869268257387700254),(1835,626473226892803394847127330996),(1836,71333560125763489681858699),(1837,6936818046012461760659),(1838,5132068674705845428602065605001393),(1839,8855148803289835233310),(1840,101167352135827),(1841,8412557571909225906326),(1842,1121521114201645228),(1843,136355548913776),(1844,101167352037511),(1845,9298280542510085734569),(1846,131403183644810),(1847,136350045986846),(1848,131407545720970),(1849,626466575550026989830371754123),(1850,133605361016971),(1851,98967590600728),(1852,111230030706451772110012464),(1853,76171292829807887213060246),(1854,113261778665640),(1855,11806208974138932191257),(1856,86446239585456102966550542),(1857,4421951548721748129503201106059278),(1858,136905574195384),(1859,19647110815760756311769105),(1860,1139514072368562346),(1861,4421951549024385426292226694307854),(1862,626455997486016870419141066920),(1863,1139544861982597307),(1864,9187564040474582171816),(1865,16175194158),(1866,1008905284121591904),(1867,5132014198089676298798023736361053),(1868,869298093786661009),(1869,1008885483583037465),(1870,16644980918),(1871,16241336344),(1872,136355684024416),(1873,136354072518746),(1874,9335174031210951671991),(1875,225322920576877649162462814222),(1876,2454436501159933558788927737159714),(1877,10551749296938616569873),(1878,86441553675605619815735313),(1879,1013416029702013070),(1880,264946673646399610962649014289),(1881,122408351372412926619615298),(1882,27112915043),(1883,50180385215554181418736295569766285346),(1884,7600927850414807457873),(1885,114363102011527),(1886,106390084321065885076029457),(1887,720663362090967179),(1888,72846562304401317886820494),(1889,7708172341677700124820318760296474),(1890,1121528813669064913),(1891,1121502422235340957),(1892,1121521665568268433),(1893,309514329630138465305336471574),(1894,124258304442534),(1895,12765583798204147130397),(1896,9187564041576979857568),(1897,8117526762517664342156),(1898,1139547611231649980),(1899,1022417731935420554),(1900,76473561115164140616687776),(1901,1139547611231355049),(1902,136905372336237),(1903,981897980946931739),(1904,1121521666642124957),(1905,9187505493131415257245),(1906,41543243206189221599575039915045634198),(1907,950361788171845811),(1908,111234457600773036735569960),(1909,1085491220019667089),(1910,1013430876330533009),(1911,8892402627797768069296),(1912,133056477839526),(1913,1292559484488859662),(1914,63145348290970494991996903881989120026),(1915,69293027771475730904177011535785713690),(1916,8458787380978076171463203540656154),(1917,103916131229862),(1918,13577348638134156230704),(1919,8458383848191200402402401539301402),(1920,73146875104243433854066857),(1921,75264524628598619060306077),(1922,37782510941167466200686609),(1923,623997344747949569275357003930),(1924,1071953479478657070),(1925,39881383611199166665471813224833990800),(1926,19647258389713345988182033),(1927,927827293534429245),(1928,136905372442797),(1929,8781582520427289559175),(1930,1121524412534620214),(1931,1121527162387898534),(1932,1002758937318736161087940681743),(1933,12987489725868378169376),(1934,8781483441235420299406),(1935,874058210368691508877979942944),(1936,828762946549137542),(1937,9298140877039728304144),(1938,8265136755452319170704),(1939,9298239962829606625341),(1940,8855419025868774957083),(1941,1360181106917629966),(1942,8596691698436079353873),(1943,981897978933895195),(1944,1089973376754573481),(1945,6491118844266153468700924303376398),(1946,136351656935452),(1947,1914091971288039472),(1948,981871590655615111),(1949,986401580642427014),(1950,9298248970028995846237),(1951,9298275991627162460221),(1952,1094488521254035606),(1953,6863008500583537827867),(1954,264946673867810079443064709137),(1955,986401578629161094),(1956,16644980942),(1957,131955220783213),(1958,8412526040113757782044),(1959,5132068667451441749017717229592734),(1960,133051511152670),(1961,9298244511517264814256),(1962,1135026959979126877),(1963,63173938086708093874684044),(1964,1121529914052772021),(1965,1121529913448792245),(1966,124808663982230),(1967,7084252339176946802719),(1968,7084252339178893434944),(1969,1139547611097333965),(1970,74962366942648609208156310),(1971,1026919682966642856),(1972,8929251052458102587560),(1974,10551803340134145040398),(1975,708163967980767366315094958112),(1976,8892353066758370107560),(1977,9335174025712588300477),(1978,1116994970222714923),(1979,136354073067610),(1980,1080977169930657839),(1981,9335169500120178032760),(1982,9335178535360402038965),(1984,94905289007684416478371869),(1985,130857253486790),(1986,8892402620099978600593),(1987,76171514204269011489185942),(1988,1080966172666880043),(1989,138555109589116),(1990,148570638214948524917793144846),(1991,1080963428250927248),(1992,136351924568119),(1993,136351925583930),(1994,8264843959342521901073),(1995,4868238866329340970683740094455835),(1996,869297544030847121),(1998,58337459954917691727519774),(1999,16980533489),(2000,74960522106096806716907640),(2001,1139516820207952017),(2003,85768416796703),(2005,9150566947541339070491),(2006,9298275991627162722397),(2007,1135020366264803421),(2008,1135020362305347675),(2009,40214035475488491447354934926553440406),(2010,136355683483678),(2011,1089970077414260857),(2012,1121502421430018193),(2013,869295894964707473),(2014,4624867290104531573915252033724550),(2015,76171513983567890065268905),(2016,86871083065377),(2017,1121528810715914419),(2018,11142342353119535570958),(2019,138554572914797),(2020,113260167438369),(2021,1080949679992872993),(2022,8929075414271926919334),(2023,14020660535080577105980),(2024,6789212565475876470904),(2025,16309248207),(2026,869295894763380881),(2027,8043649714780571410522),(2028,136355684155599),(2029,626472924476817994559859818664),(2030,16980238523),(2031,75566829920009918273216690),(2032,1130540411842740375),(2033,131405733748886),(2034,1076475772011995286),(2035,127558516785303),(2037,708163969013848120569928867862),(2038,136355549823183),(2039,9298276039462563029170),(2040,1121531013363417286),(2041,309519165923789295375412879377),(2042,614090803816402614311852826807),(2043,309519165923789295375412879389),(2044,86446239810705903323439126),(2045,16242040998),(2046,37222846489990919943957541051497087120),(2048,136349106462736),(2049,136355683368976),(2050,710653754026866816392620867631),(2051,12987642854858214350880),(2053,120410416005267),(2054,73148092692936739381469334),(2056,130857051668631),(2058,128107198865558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c2c18f830701e5 0x173c48d4a61877a 0x3a5c2a54abb8822 0x1adc149871f1792) (w 0x2aec03a817f12aa 0xcd47f884dd14c2 0x10440858cc10412 0x273c07c854713fa)) (q (w 0x3cc4103827b0b9e 0x298610385cf199a 0xd6c1ac83331c09 0x242c2e7820714c2) (w 0x18c27b801f0346 0x39c26e84b69217 0x156c16181d494c3 0x38c06c8bc90d8a))) (q (q (w 0x196417c87c30cee 0x13645eb857717c2 0x3cc44e7868f14c2 0x19de4fe833d0672) (w 0x19dc7f2857502f1 0xce4031801f0a8e 0x1a2a0bcc90b067a 0x8041de85c50986)) (q (w 0x36ec17c8bb9096e 0xef46e444c381ce 0x3ff45b445758402 0xbe43e1802101c6) (w 0x132426584c70aea 0x3cc427d84070806 0x8619e821d0672 0x19741de840f1be1)))) (q (q (q (w 0x39c6dd84c305f2 0x9ec19c81790042 0x7c48580630a8e 0x86031898b09ee) (w 0x173c10386771999 0x5e41ad8ccc82f3 0x151c48580210b9e 0x13dc00f8063040e)) (q (w 0x79441084fa8043 0x5ec07c8a9d043a 0x141c2a587290d7e 0x39c46948a871ac6) (w 0x4743bd854704f6 0x197c177838b009e 0x18e0d183af13f6 0x2a1c1f3816103cd))) (q (q (w 0x7c031802082c3 0x98c1648b9880c7 0x204407c81130216 0xbb425b417984f6) (w 0x398c19c8fe51e9e 0x2f24207863102f2 0x394c32f854706b6 0x1a1a0bccb41075e)) (q (w 0xcc42ae8a0f14f2 0x16fc1358e8914fe 0x39744208e571b0a 0xebc729817904c7) (w 0x5e613d865f1022 0xce419e822f1c55 0x130e1d78e531b0a 0x8427b81a302f1))))) (q (q (q (q (w 0x82031c063003e 0x7e00f80631fba 0x861ad8bf31569 0x3e1c031c2071fc1) (w 0x13de55a81798b22 0xa4c72f8fbb0f7d 0x1fec2d68a6f12be 0x15d62c58c348abb)) (q (w 0x3732318c01f0fdd 0x19de5cd8b8b06b2 0x21063628fb91b99 0x242e1f282331b99) (w 0xd541ac8b3f1a2d 0x21060e5884092bf 0x36a4708898b8ef2 0x7c3fb883e94c3))) (q (q (w 0x11d44c5483f8c62 0x280c644855d0f7e 0x152c39487230d4a 0x19843fc87f11b4e) (w 0x15763fd835b1002 0x1de4785857515f9 0xd6c2a3827b1cbe 0x1fe22bac01f0ff6)) (q (w 0x1c844c5c9a914ca 0x1efc28c839f0a96 0x157479885751082 0x18c440087e91452) (w 0x7c41f87fb06b6 0x397c5fc87788abb 0x29842ae45758ff6 0xb9c078455d803e)))) (q (q (q (w 0xf8c0898dcf13c2 0x2ad43fb8dcd1e82 0x386a078c4110b96 0x2c2a41fc1fb0596) (w 0x260c6c58b99889e 0x24625cdc4110b96 0x132c38385870bbe 0x2e74199810b14f6)) (q (w 0x2e6c52184a915ce 0x3c41aa8dcf1a2e 0x1a9464487bf107e 0x369c2a587290822) (w 0x9ec58f87f90fe2 0x7c40087e90fee 0x3302078c6310b96 0x3c47a8491995d2))) (q (q (w 0x3c600f855d0ffe 0x3d442e58b1f1f09 0x15743ff863101e2 0x19dc3bc40f1803e) (w 0x3c40ca8da91c22 0xe7430f40f1803e 0x23dc14d8a650cde 0x1c8439b8a031352)) (q (w 0x16b42a5871f0e46 0x173c2578ff48537 0x1fe414d8da7073b 0x20043fa87e10fee) (w 0x39bc3fe87fb0ffe 0x1de44af890a8537 0xa6c0ca8da91c22 0x1fa4318855d01e2)))))) (q (q (q (q (q (w 0x1dea078c547003e 0x15761ad829b9d4a 0x3c2c4958ccf1b8d 0x151c13d8e5f0ef2) (w 0x17fc595461f8ff6 0x37cc2878aef0a96 0x1fc430f83070f7e 0x298431885cf139e)) (q (w 0x1fa43fc82470b3a 0x1574798801f0ffa 0x1fba2aec35b01e2 0x7c078877b0b9e) (w 0x7c2ae87ff1ea2 0xce406e8c4881e3 0x3934378838b0712 0x39ba2aec66305de))) (q (q (w 0x30ba1a3cab5068e 0x19bc532861d0722 0x1c8c3908a031352 0x21043df85190a96) (w 0x16b42ba8e6f0b5a 0x20043fe83470ff6 0x1fe42a3855d040e 0xf921a3c01f01e2)) (q (w 0xd1c0ca8da9075a 0x2e5c73d434781e2 0x198c5318ae11c46 0xd5468b863f0ffa) (w 0x3c41ad87ff06b2 0x1fba1a3c01f068e 0x5822aec65f1452 0xe2c132826b01ca)))) (q (q (q (w 0xbbc53189fb1586 0xd1a0b0c3af0cbe 0x7e00f80f10aba 0x1e441cf807b1965) (w 0x21dc4708cf70fb2 0x181c7f340f191da 0x166419e8db70cb2 0xeec6d443478426)) (q (w 0x3c143d6455d9cee 0x2ad416786610eea 0x1dd40e587988aeb 0x15d43db8ff31fee) (w 0x15d63da83e507c6 0x4c42a5891506e9 0x28a42a2459d8a1a 0x16743d68661156a))) (q (q (w 0x1ed412385750722 0x151600f87a50f7a 0x1dd41c8807b1f19 0x1ed411982470aea) (w 0x3e42a387a50f7a 0x84c19b82dd067a 0x15722a2c01f0a8a 0x9b42a387750466)) (q (w 0x69c0ca83e507d2 0x26ea119c01f0a8a 0x151603d85410542 0x21b22aec27105a9) (w 0x3e1a2bac7c90242 0x2ad45f8859109aa 0x17fe31f87ba8b3b 0x7c10387b90b3a))))) (q (q (q (q (w 0x31fc73b46078466 0x1dd43cc8fd50396 0x1edc3da8ff31fee 0x7c30387a50f7a) (w 0x32a119c2331e62 0x1e543ee88c1023e 0x2822065c8f310f6 0xc6c5e4460792f2)) (q (w 0x3fcc3ba461f9f1e 0x1e943de87b70f6a 0x19de2d68d5c8c63 0x1e6a378c47514dd) (w 0x1eb2119c01f0466 0x2cfc3ba8f05174e 0x39dc3d287bd0f36 0x7c119835906aa))) (q (q (w 0x1e6c59f86309083 0x21041ac83551cee 0x1eec74f801f0466 0x8ce00f823306b6) (w 0x1ed428c8deb1411 0x8cc7d38799023e 0x7c3cd87a50f7a 0x1eec7cf8e9e8467)) (q (w 0x18c61198653003e 0x1e6c1f2819519bd 0x8cc1e1801f0c62 0x371c10485449083) (w 0x6543ba8f8f1082 0x9ec1f283e3060e 0xf0c31887b70f36 0x1eaa183c01f0466)))) (q (q (q (w 0x1ee42a2c77b0b9e 0xc1c1ad87bb0c7e 0x8ca183c233003e 0x1eaa2a2c01f0a8a) (w 0x75405984dd1576 0x1ecc2a383e507c6 0x39da183c01f060e 0x3cc418383c1077a)) (q (w 0x17fc00f85450466 0x8ce00f85450f72 0x3a7a183ca290f55 0x8cc1ad87bb0a8a) (w 0xa8457e4233803e 0x20444d98e768a8b 0xd6c33182ef068e 0x18c600f87aa868f))) (q (q (w 0x18c42e78b1d140d 0x8cc1a382070b3a 0x7c3dd827b003e 0x1eec1d686c4868f) (w 0x7c1a381951f4e 0x389424043478466 0x8cc13d863f0f72 0x3a7a2cec01f068e)) (q (w 0xd641a3827b0902 0xd1e00f82330b3a 0x2b84408857b0989 0x120633182ef178a) (w 0x1676109823b0b05 0x3d32318c94504fd 0x197c18348418faa 0x1e6c119801f068e))))))) (q (q (q (q (q (q (w 0x101c27d401f803e 0xce4173860f0f86 0x183c80a42338222 0x8cc19c833d17f6) (w 0x172441f8ab50222 0x862a38021003e 0x4e4119c1110319 0x18fc79e43078382)) (q (w 0xc3472843479f5a 0x3439482f90dba 0x1d413d80a50a96 0x36f40c98fb3068e) (w 0x44419c833d0412 0x199c18381b317a2 0x8455a8179003e 0x1a34306859c8043))) (q (q (w 0x84c088833c82f3 0x70413d802116d2 0x16b46bb4307803e 0x17745e38c369217) (w 0x1e3c3eb839f0542 0x245643a88e711c2 0x91c5a58a6f0d2d 0x16bc14c893a8d2f)) (q (w 0x159418080d10f22 0x16f41ba8a650cea 0xa4c1f183910ce6 0xc841238faf0d2e) (w 0xa663528a370be6 0x1f2443b85190ec5 0xa6651b82990f02 0x280c4d489151166)))) (q (q (q (w 0x153c39487230e42 0xc1c0d98a29146e 0x11d448a45af8042 0x1f623b1c8e10f1e) (w 0x22f248ac77708ea 0x2fcc2d7495f94ca 0xe7c32486728b5f 0x1f5c47285450a32)) (q (w 0xa6443a88e10f1e 0x26a43918a030e52 0x22cc51b854f0e42 0x198408886828533) (w 0xa644d9c01f1452 0xc1c0d980210b5e 0x1f6415086968533 0x242a2d7c7770fae))) (q (q (w 0x1e0443a88770542 0x242e43e86978f4a 0x26ee61a861f0cb1 0x281e3bb85450fb1) (w 0x16f453285f911d1 0x280c4d487630ce6 0x1ca439187210d4a 0x1d8e28c839f0a96)) (q (w 0x29863cb854511d9 0x1d8c3c0854510ed 0x26ec2c58a0714c2 0x8418381b304f6) (w 0x24542d747638532 0x154433b86748b5f 0x26a42d7839f0ce6 0x1ca439187211406))))) (q (q (q (q (w 0x1a5c05583470a96 0x3ac47943478366 0xa641838763068e 0x20466140218042) (w 0x3c8410e8ce081d7 0xc1e04084788533 0x6421a3c10d16cd 0x2ef423ccd510222)) (q (w 0x86010801f038a 0x7c0e08dfd1a89 0x70409a82328aa3 0x17243068bec8467) (w 0x301c1f345af956a 0x100429d800b077e 0x12a427480f507fa 0xd6c1aa854716fe))) (q (q (w 0x63409c8dfd06b2 0x15440e0810d0322 0x8ce00f80210466 0x3d922a8c111003d) (w 0x151c4e082f10966 0x19de2a8802106b6 0x26a43e78c531165 0x100c55346978e42)) (q (w 0x2e342f484990ae6 0x172434b85ab0bda 0x2544ab4763940a 0x126420184fa940f) (w 0xcfc2f68b8d0c1e 0xd6c34b87630b56 0x198450285c907c2 0x6cc2a5886b156a)))) (q (q (q (w 0x151c55a8661140a 0x17246fb8a070466 0x154433b802107c2 0x27cc56b4763803e) (w 0x27ce33084af0296 0x22e44688c890fa9 0x39623eac00f105e 0x80c372893d009e)) (q (w 0x1a5c35285ab0faa 0x27cc50290070e52 0x7c2a3890b1366 0x6cc1ac835b06aa) (w 0x841f083df0466 0x15463b186770aa2 0xcfc55a860f1739 0x7c2a8810d043a))) (q (q (w 0x19de30885848c1f 0x183c20b8b9d1b3e 0x434010821d067e 0x27022a8c01f0aa2) (w 0x183e02480a515aa 0x183c0048d331739 0x4440c681910092 0x1544119801f04f6)) (q (w 0x15462578b7e8467 0x207c1ac81f708b5 0x304214803288b7 0x18f469544298176) (w 0x44423c82f10966 0x714010835b0a8e 0x292119c01f0466 0x29e457384ff009a)))))) (q (q (q (q (q (w 0x64c5538403094e 0x2f441038d391b7a 0x17246fb86670222 0xd6c2a3827b156a) (w 0x7c119802107c2 0x8cc5148f488c7b 0x3d2234bc02106b6 0x1a5c3468207199a)) (q (w 0x841ad82330c7a 0x1a5e1df89da8c7b 0x4440c6860f0321 0x9ec3b1cbd10dcb) (w 0x18f631e8233003e 0x11e40c68ad51e91 0x8cc31e81c50222 0x8600f802106b6))) (q (q (w 0x2fb419f83830325 0x12dc27d4233843a 0xce473182ed080e 0xe0e55a866519ae) (w 0x4444e08a071e91 0x2fa479583868c7b 0x1d4088863d05da 0x1b74010801f1bb6)) (q (w 0xf846fb854b0e52 0x376c0c2838307be 0x199450281110466 0x65455a85c9040e) (w 0x7c62e84f70382 0x383a1c1c5470042 0x198471e44f7813e 0x1f563318cea8c7b)))) (q (q (q (w 0x39523acc27b0eb1 0x15a45a7490b8312 0x276e2e48af89367 0x2aca200c401182d) (w 0x17444ac4a618cc6 0x2a9e3318c1092b3 0x3c4a249c5c90925 0x6fc75f4ab38ba6)) (q (w 0x264e2e9899295f3 0x374257ec3571c25 0x17446144b1d83fa 0x2d3e3298dc09657) (w 0x2ec2296c52d15c9 0x158439a4ae58cbe 0x2e361008c088e6b 0x3c325cfc65f1cad))) (q (q (w 0x6947434bb1834a 0x2fce7cb8e5e978f 0x3b020f6c1ed1d51 0x7bc7744bfb8b96) (w 0x166e101859a83df 0x3972603c35b1869 0x1a341194c098cbe 0x242e06e890a8467)) (q (w 0x2a7a608c5d318e5 0x198456b4a9f8392 0x14b6316852c95af 0x2ae2375cdf70dd5) (w 0x6d4584419d833a 0x2c262e48bfc9573 0x63411981491381 0xe0c119c1111976))))) (q (q (q (q (w 0x8462e8ab5040e 0xffc24e4383803e 0x32ec6a9818c893b 0x30541328aa497fb) (w 0x21042d68a48982f 0x2344469882f11be 0x43408381e6905f 0x237e7e385da9083)) (q (w 0x20ba611c00f0531 0xcf40e08aa30426 0xa4c46f88ac905f 0x26a4417837d07c6) (w 0xb8c39187211406 0x79404a8a370096 0xcf419c82ed1ada 0x20be0e2893d0222))) (q (q (w 0x20bc2a58d2d200d 0x35b40f28095009a 0xbb419e8195127a 0x376a417c1110672) (w 0x237e0c2814d1a82 0xcf419c82ed105e 0x15dc5da482f8222 0xbb441789bb1b66)) (q (w 0x7140888339067a 0xe347728b46905f 0x309a4ddc93d0222 0x2704020804b04f2) (w 0x2ee45da85c11aaa 0x170649e81110a8e 0x240068fd90149 0x24f44dd85c104f6)))) (q (q (q (w 0x81c1ad835506b2 0x1bc61345c184f6 0x237c5dc833f0702 0x151c2e08149028a) (w 0xd640e281c10222 0xf7c1ad83e106aa 0x8400f827b105e 0x24fc5bf406f8706)) (q (w 0x840378bfc8703 0x116a037c01f0222 0x298c1c5821d028a 0x2a7419c80a70756) (w 0x444037866305de 0x37e2010c01f0042 0x100c66e406f84d6 0x3e3c207858d0c6e))) (q (q (w 0x9ae0938c66814f 0x16ec5c6868d0bd9 0x16365628c228707 0x17061de8f8f1be1) (w 0x95231bc2a11261 0x27ec1f38d6104ca 0x36e2417c65b075e 0xd544dc4ac58592)) (q (w 0x26ec68a8a789373 0x81c34383e308b2 0x44450780a7173e 0x197c1d78e530b82) (w 0x13c0a28496814f 0xbbc54e89fb0716 0x4441d7865f014e 0x2b9c6ac40a7838a)))))))) (q (q (q (q (q (q (q (w 0xbe400680e301ce 0x162c60e8f48892f 0x65405590030a8a 0x26ee00f8207038a) (w 0x1c4c4518ecf0f9d 0x28dc435854f0e3e 0x338c51484a1095e 0x7140e081950222)) (q (w 0x9ec2a3801f014e 0x844dd877b0cb6 0x17845dc8d5e9377 0x44419c803b0b1a) (w 0x1dec5c789cf0382 0x2ad41ee85690b92 0x15dc61e84d88077 0xec1aa8497067e))) (q (q (w 0x1dec1ee8bd10856 0x26ec6eb85c9156a 0x444010854704f6 0x305a01dc01f038a) (w 0x2d0426182ed11be 0x130e088833d0672 0x130c17c8009092d 0x1704088835b0672)) (q (w 0xd6c14d81c50ca6 0x7c010827b0076 0x9c46a88b768077 0x2e7c65d83e507ce) (w 0x4214dc9b9075e 0x3e8c56284fb080e 0x2f4427a860f01ca 0x64402489b90536)))) (q (q (q (w 0x270214dc111031a 0x6440248bbd1ada 0xf9a24bc111031a 0x18241e186850aba) (w 0x94257833f02ae 0x1246a889c116fe 0xd64088818d0322 0x338a261c65b092e)) (q (w 0x1dec41784c30966 0x4214dc1110536 0x2ad427a83dd0ad2 0x6340c880491372) (w 0x277424b83590222 0xd6c14d8dd71f3e 0x7c010803b092e 0x231a00fc27b0a8e))) (q (q (w 0x32243f8403b8b5a 0xa6e33186610fd2 0x140427e82f11b19 0xa843c744f58c36) (w 0x25e41ba82471f12 0x206a2aec3910d72 0xd546b5458d95f2 0x178653788748b83)) (q (w 0x182643685130f91 0x3b4a307c2ed1c95 0x67c3bb452f8a5e 0x1ec0cc8c8a8d0b) (w 0x1ff43c988bf0fb6 0x237e0988cb2905f 0x38624ddcae30f35 0x3a52571c3ab0752))))) (q (q (q (q (w 0xeec70c4b778776 0x3cc44ec4b8d967e 0x26ec0cb8684973f 0x440f28db68d0b) (w 0x3efc7e8800b001e 0xd6c4fe86470752 0x8ec6034bfd84da 0xc6c7424c1783fa)) (q (w 0x3b62614c35b1847 0x382458f4c37941e 0x47c3184c498cc2 0x31ce0938a4498cf) (w 0x3a3252fca5f0039 0xebc4fd83e704ca 0x147c2ab4cc39372 0x333e17681e8999b))) (q (q (w 0x335e10c85d11c09 0x2cac1154cdd8456 0x33861aa83e499bf 0x335c2b38e290d7a) (w 0x1fca671c2b1056e 0x323e647878b1f2a 0x152a675c5d10455 0xefc4cf4d158a1a)) (q (w 0xf9c6e28d08933f 0x342667182190ba2 0x21064208dff1a45 0xa3c6bf85af067d) (w 0x16be15f85c90432 0x1e52691c1970fa5 0x11d47914d29833e 0x1ffc088894e9a5b)))) (q (q (q (w 0x3c026a0c07500f6 0x1d44964d5383fa 0x14cc5bd8d3e9ab3 0x7c3c64b7b9512) (w 0x81c7f68f489abb 0x35861038cd69abf 0x13147148a6308b5 0x204424081130216)) (q (w 0x198c2e88e7b197a 0x229222dcae105de 0x72414c88c5140e 0x13f2240c5110222) (w 0x10bc262c4af0cc2 0x29144018507140a 0x231c1cf811f0b5a 0x14463e9886f0fe6))) (q (q (w 0x282416e8eff1175 0x25e41cf811f1d16 0x200e3e78e810d72 0x298e1cf811f06e5) (w 0x298c3eb86370eed 0x1ae435d89790db2 0x3f7c07c82dd1fd6 0x21ac40184af1fca)) (q (w 0x1a3c5148cef0fde 0x1fc42898c728c6f 0x31ce3f487f90f7e 0x26a45018efd0cdd) (w 0x1ec64586b90d76 0x1e04304886d0b5a 0x32f63e488751996 0x1a0c089855513c1)))))) (q (q (q (q (q (w 0x35de330868d0822 0x28241048fc50f1d 0x47c74582dd066e 0x1b6435c8979073e) (w 0x33bc3e78e810d76 0x19846398cbd1aee 0x65428881d10c6e 0x116c115801f0902)) (q (w 0x1a8c75546379abe 0x28240e886ef0f22 0x238467b87fb1192 0x18dc3c7c8770fb2) (w 0x8ac00f8481032a 0x18c231bcd5f08b6 0x7443cb82a100f6 0x233c67bc801023e))) (q (q (w 0x23b443e87df00e2 0x7c0ca84810c6e 0x12066af845b0456 0x2314452839d0d05) (w 0x1fba31bc1110392 0x35fe3fb8c73073a 0x32f26c2ca2910d5 0x35fc0ca8d850cc2)) (q (w 0x15e426c4db38456 0x3fbc26683310c26 0x33bc40184af099b 0x28226dcc68f1452) (w 0x33bc49887cf17e6 0x1aec4bc86d91156 0x35dc6778e810d72 0x35fc6d98db90cc2)))) (q (q (q (w 0x12040ca851103a2 0x116c115801f0c6e 0x65431b878f1abe 0x357c22d822b003e) (w 0x233c0e48cf68903 0x23b443e87df00e2 0x654115801f0902 0x3812240cd5f08b6)) (q (w 0xcdc595860d056e 0xcfa31bc5d10432 0x335c6e2860d172e 0x174431b835907c2) (w 0x357c24089a50432 0x1e3e00f8ea08903 0x199c26c857f0d1d 0x11e4695814701ca))) (q (q (w 0x2f44088818d0dca 0x33de1618e7c8aff 0x1fea6bbc48b1511 0x1d746b34c7398e6) (w 0x14444644d679dda 0x10446b34511919e 0x1a347044d678b9e 0x1ae430388aa9aff)) (q (w 0x36ce08f8feb0c0f 0x21ac6d981970f55 0x359c4598c730f9e 0xce462480f90a22) (w 0xb9c77d831b1f1e 0xf941f4826d079a 0xf36115801f092e 0x1240048d3316fd))))) (q (q (q (q (w 0x15f46d886189893 0x12cc69582f109b2 0x6440248c491382 0x1a0a624c111031a) (w 0x33441ce85870666 0x3faa199c5cf0822 0x27fe6398cef13fe 0x200c346860d1c09)) (q (w 0x27fc07c833f197a 0x200e6398cef01e2 0x2fcc1f3855d1d01 0x3a0a2aec2931996) (w 0x3c44018cbd0412 0x33bc63986850aba 0x198426640f19166 0x3f3a266cb1f095e))) (q (q (w 0x35dc52f48039352 0xf9c50f82730406 0x14441ac835519ee 0x3c44ffc22b003e) (w 0x137c2cf8333099a 0xf341ac8c490a22 0x357c22d822b003e 0x99c50f40f18902)) (q (w 0xfa41f3828906fe 0x8644d285d119c6 0x8aa078c48101e2 0x12060e7837f9aba) (w 0x12dc5ce863f0e39 0x50c09f878d0a5e 0x9bc132860f02d6 0xf9c1ac835505aa)))) (q (q (q (w 0x12041f2822b003e 0xd541ac8d2f075a 0x116c1d6848107ca 0xe7445a448181e2) (w 0x232c46388a51d62 0x23243c588f50c7e 0x70443787f3118a 0x3c40ca81cf0396)) (q (w 0x1446240822b003e 0x183e6e68ce11a2d 0x105c6cf8677067d 0x6444e08b7f043a) (w 0x125c6fe818d026a 0xdcc2f046778222 0x1ae435d89791406 0x5b4235811d0302))) (q (q (w 0x3d429980650aae 0xb7445284db1512 0x67c753453381f2 0x1ef43cb88c30bc3) (w 0x22f2038c87d00e2 0x3e243db87910bc2 0x1c6038853310ee 0x50428085211149)) (q (w 0x33bc3f78071095e 0x5e40898a291e42 0x84c58b833d05e2 0xe441dd829303fe) (w 0x19dc1f283e916d2 0xff459240718456 0xe74199859f084e 0x34fc544417999a2))))))) (q (q (q (q (q (q (w 0x3f5c46f88d08667 0x2dea299c391077e 0xb5413782030a5e 0x2294435853307ce) (w 0x1fbc2668cef06aa 0x7c038835902f2 0x5e47bc822b0cee 0x8ac00f807106b2)) (q (w 0x3ef43e1833680e3 0xf94089810b0776 0x33441ce81790d06 0x39f21cecb3f158a) (w 0x133659f83e50776 0xe7426683551cf9 0x357c0388ac5167e 0x1c607884810a22))) (q (q (w 0x3c61ac82b71655 0x2e5a1cec0711ac2 0xcfc68483e11b8a 0x1206306845b0c6e) (w 0x17440788cd7073a 0x1c60388219134a 0x1c41038fed1161 0x10bc4c188b0873b)) (q (w 0x3504490873908d6 0x3122266c5ad0542 0x27fa288c4970cee 0x144456283cd02f2) (w 0x21ec266879503a2 0x233447988eb11ca 0x116c0388849003e 0x3e845628b8d073a)))) (q (q (q (w 0x21ec266879503a2 0x23341ce845b11ca 0x23ac4798849003e 0x12041ce407180e2) (w 0x26942e880f11c0a 0x233a038c0710432 0x1e2a0bcc84b003e 0xd5463f439d9d5a)) (q (w 0x21e47c088e2879b 0x338470c44818fb6 0x13364b58b6b15c6 0x144600f81c90f19) (w 0x1d46e989d719dd 0x104454845338b92 0x22bc31bc42f0bc3 0x144c09089d509e2))) (q (q (w 0x1ff441788bf0d72 0x74431f88f10fb6 0x2ad433285110f1a 0x1e3233bc071003e) (w 0x7c33b8683839e 0x144411546778456 0x1ae44bc84808a23 0x21e43fe811f02fa)) (q (w 0x2462240c8f10fb6 0x120239cc4110906 0x74429984818c7e 0x654038851106fe) (w 0x7c34186770456 0x18dc45845118456 0x322c35c89d509e2 0x19944608e330242))))) (q (q (q (q (w 0x40140be46778fba 0x14cc33b887b023e 0x7240e887dd0ffe 0x212400f88cd039e) (w 0x2ad40ca851111e6 0x81c119451180e2 0x3eda119c57f156a 0x15fe5c78b6b0b82)) (q (w 0x3d4429986850901 0x9dc50f44818afe 0x12541f4801d0bda 0x17245c582cf0926) (w 0x15fc1bf8481003b 0x1c42888233171e 0x155c16786ea84ef 0xdfe2e48dd30a66))) (q (q (w 0x9dc34b83cd1f6d 0x9de0388511171e 0x146c28e84010811 0xc8400e80ca8903) (w 0x2f042408507099a 0x1c400f88cd11b6 0x1a5c1e68e188197 0x8ac13b87ff0196)) (q (w 0x1c45c785110466 0x1e0403d8c8a8197 0x30fa119c86d0f92 0x229438c8ae70942) (w 0x22d45028c890dde 0x21bc0bc87d3118e 0x7c08881c90382 0x36641ce42778456)))) (q (q (q (w 0x322437788a50d46 0x1fcc3e988c7116a 0x8ac00f886f02f2 0x3dba1cec277032a) (w 0x25dc351842f0bc2 0xa6c6f985130dde 0x1fe43f88247073e 0xa6e3f487bf1002)) (q (w 0x2754278863710d5 0x1f2411981210d72 0x8ce43e886d0c12 0x24ec36780010415) (w 0x3692000c1e10d82 0x88c000855f0ac6 0xdd4141825f05fe 0x612389311442))) (q (q (w 0xb842da86ff0dc1 0x19cc12184490612 0x57c0ae80ed0cea 0xe7c531851306ea) (w 0x447387d70f6a 0x22ec50487d081db 0x1b6452780ed1186 0x1acc4bc8a551352)) (q (w 0x8cc74086b90d76 0x744299829b01db 0x17cc2ea8321073a 0x57e13b81950456) (w 0x25e452a86d90001 0x3ab4000c6b90d76 0x22d43c5813100f6 0x72c43787f3118e)))))) (q (q (q (q (q (w 0x65413b815f039e 0x8ac00f85f30642 0x27047148bec82bf 0x312409980490d2e) (w 0x125c0c6819106aa 0x7862e4883f0222 0x36643c58c8f1d59 0x322437788a50d46)) (q (w 0x1fcc3e988c7116a 0x8ac00f886f02f2 0x1de40d5829a82f3 0x3b2111c7bf0f36) (w 0x7429982230d0a 0x17cc2ea832102f2 0x2c7c0af822b107e 0x200ecab50b92))) (q (q (w 0x261c73e40018262 0x4c4000818101f2 0x234474a88b906fe 0xf34439860f1c52) (w 0x57c0f0801d0d2e 0x20fc58f822b003e 0x17cc2e48ab508b6 0x7603883210196)) (q (w 0x34e2065c3591aa5 0x2fb405181110392 0x3082076c2071982 0x79c051815f8966) (w 0x2d407685af1082 0x9341338d8b07ce 0x2cac1aa8d0f00de 0x347c1478dc501e2)))) (q (q (q (w 0xafc2e68df70432 0x98a00ec071003a 0xebc729865f1022 0x3b628f84f480e3) (w 0x1e5408f8d410c61 0x3c61158a3d0fba 0x3b632d84af01d9 0x23ac3ca82a101e1)) (q (w 0x6ac3bc40f18456 0x5e634289bb0f7e 0x720c0c2bd07c5 0x181426c407180e2) (w 0x29c0b08579172e 0xe2c02782551296 0x2d0403882ef13f6 0x1c600e83af0cbe))) (q (q (w 0x2292053c78f0455 0x7c053877b0b9e 0x330a053c01d0456 0xf9c1f28c0906b2) (w 0x18c20b0c9b9075e 0x7866778cf51ef2 0x400c3ed82a118cd 0x3ed407880ab0c7e)) (q (w 0x254c1158cef048e 0x81c7f6886b01e3 0x7240e881cf032a 0x1fba111c071014e) (w 0x2e5c26c42338392 0x140427e857900a2 0x196c257851f01da 0x91c0f0823281db))))) (q (q (q (q (w 0x7240e881cf032a 0x196c514886b1156 0x74038822b0446 0x3e8c6134071814e) (w 0x288c00e89b90ec6 0xf0c61b83e683c3 0xf0474c42238a6a 0x8cc0bc80f08467)) (q (w 0x7844358223184e 0x29c1038a231fda 0x7403881611372 0x12cc7f18d2a81e3) (w 0x36120f0c1110986 0x293c31842238cb6 0x33bc12387ef0aba 0x88c07681791156))) (q (q (w 0x584115877b03c2 0x196c0538a2900e2 0x1a22076c01d01e2 0xf0c2ab83e70bc6) (w 0x8cc73e41618a6a 0x28a40b080ed158a 0x1c44dc80f10cb6 0x335a038c01d014e)) (q (w 0x1dec5a082070196 0x1c600e80710ba2 0x7447a485c90e71 0x1dec10380a70392) (w 0x29e00e80710b92 0x277474a89851781 0x8ac00f80a71372 0x15a42e4877b171e)))) (q (q (q (w 0x7455a83dd0b26 0x127427d40a780e2 0x28c19f81c901ce 0x7dc05a84610216) (w 0xf044ee8383004e 0x343c2c48dc5051e 0x29c15f82191bda 0xf745c782070ad2)) (q (w 0x1c42e48ab50ef6 0xbb47304071803a 0x32e0d38540814f 0x2cac17682e31a0d) (w 0x1eea076c219066e 0xbc45d040f18346 0x2d743f541618966 0x1740eb4179897a))) (q (q (w 0x1e0a02ec0c3017e 0x6ec3d241a78372 0x6fc58641d790ce 0x14345d1812c83c3) (w 0xcfc0738bce8447 0xe341db8e728467 0x2340ed425f8cbe 0x97c1288e7284c7)) (q (w 0x102c4c6840884bf 0xe2c17681e684ef 0x1b541eb429b871a 0xc2637e892285ff) (w 0xc221aac35112cd 0x153c56d87290c9a 0x69c3d34309853e 0xd667af87ea834f))))))))) (q (q (q (q (q (q (q (q (w 0x10d21bfc1471a89 0xe0e27884ef0976 0x185a1cec5d308d1 0x7e41b543cd8952) (w 0x220a1eecf2103ea 0x6a43df44359ec2 0x1fba1acc359036a 0x1402224c8810352)) (q (w 0xee414d44818a56 0xc3c0b9429b8cbe 0x1256049893c8927 0x12f617884b51929) (w 0x64a261c053183d 0x2eaa131c18d04c6 0x39c58c44cd8732 0x1446521846289eb))) (q (q (w 0x186a1bfc14b06fd 0x1dd2299c0e301ca 0x12022aec1bd0376 0x42c56b44818cba) (w 0xf5447f83728abf 0x6422b1c6fb0dde 0x174c51a457f8386 0x2a2a2c9c217013a)) (q (w 0x12de0048cb7096e 0xcea1c0c0090701 0x173c30885871b3e 0x182c55a45af9982) (w 0x174c04f8cae8b6b 0xf3631683cc8b83 0x3a2f0c04d08cd 0x2b922f1cd05133a)))) (q (q (q (w 0x29aa304c14f05da 0x13f2307c4df1a9a 0xe7c3e7462d8876 0x15a42b585e68c63) (w 0x10ec0a885028bcf 0x10f457585028877 0x193635283748c6f 0x19de491829f12a1)) (q (w 0x29a2341cf830f89 0x1a1610381eb172e 0x2b42359c4b11495 0x5244db462d8c5a) (w 0x3cc2367cddb05de 0x11e437246d59636 0x1b9621b8a888dc3 0x16a237fc0f91625))) (q (q (w 0x14b416c4739848e 0x2c923b1c48308ee 0x1b23c6c983089a 0x6c43ba406d8086) (w 0x1f160878b668f1f 0x198420184ad15a1 0x6b40db8776895b 0x1e3e3c787988faf)) (q (w 0x20be3c881b70f6d 0x21060f281f51c09 0x4a424c3a514c9 0xd8c4fe484b836e) (w 0x36d20ffc20503fe 0x3a442c8847d045e 0x11f6157878086c7 0xf92439c0db01e9))))) (q (q (q (q (w 0x27a411548b99a92 0x1e3e3eb878e918b 0x1f5e79a839f1f15 0xdd2468c345109d) (w 0x257c45d48df9472 0x24666f785ec91ff 0x1dda490c2471155 0x236a3bbc1a50336)) (q (w 0x1904472494b8c82 0x254e09884ee92a3 0x1eaa4a8c95110b9 0x91c192495f98ae) (w 0x228c3768786864b 0x8ac45287ef1156 0x3a6c3f946ed857e 0x228a4bbcfc10f5e))) (q (q (w 0x22924c3c8a51d96 0x2be440a44498892 0x40e1dd8102933b 0x29924dbc1a30f55) (w 0x26a476149b99692 0x2f6c37a86f70e26 0x316c1a88f2f11be 0x137c1cc88b10f56)) (q (w 0x22a4451888109c2 0x141c45288ab1166 0x27764b78bda9377 0x1f3a4ffc65b1375) (w 0x137c62d87ab035a 0x282645288a91102 0x27fa50fc71109d1 0x65c3f549ff9412)))) (q (q (q (w 0x8aa511c7cb0f4e 0x6843cc4a39848e 0x382c32b84e89497 0x297e038899a949f) (w 0x27fc4528a6989c2 0x29ae0dd87aa93ff 0x114c20283fd143d 0x27fc26385470a76)) (q (w 0x29ac2a54a1f8cb6 0xe647e7876f12ca 0x29ae459876f9102 0x29aa548c2af1669) (w 0x196c4ff8507143e 0x15264ba854894d7 0x1a5c11d8a4f1cf9 0xff4346848f0dd6))) (q (q (w 0x131c29d8453080a 0x196c2a3853f0382 0x39f41af88b0891f 0x30042ec8eb90c92) (w 0xf941f382370526 0x26a47e7866f0722 0x152c39187211406 0x22ac45688b31e96)) (q (w 0x3b1c7dc8e7c92eb 0x1eac0dc8787167e 0x131c283897509d2 0x14fc24781c10a8e) (w 0x27fc2a3853b07fa 0x123e53584c70cb6 0x3fc1498bc910a5 0x1eac50189870bb6)))))) (q (q (q (q (q (w 0x72c3918a3709d2 0x141c4ba854b02d2 0x151c29d83fd0a7e 0x22b44598f4b098e) (w 0x29ba4c3c7ef136e 0x287c4c349b79372 0x196c4ff8a6b091e 0x26e6320884c891f)) (q (w 0x123e331848f10d5 0xd443d549ff956a 0x39fc07f88fc943f 0xff41ff853a91fb) (w 0x1ebc0db878a949f 0xb2c6b8455d8aba 0xdcc4a68bda94d7 0xa4c16786ec929b))) (q (q (w 0x2b8e5498e948ddb 0x8aa572c1a10ee9 0x68c2a54b0d934a 0x2c5e45287ef0f56) (w 0x19ba326c64d0ee1 0xcac5104b199e96 0x2d266b987fa966b 0x26ee2a38a091375)) (q (w 0x26ea525c19b1495 0x293c27449bb94d2 0x22925bdc9bb098e 0xec464476f8ede) (w 0x2dec388876e8077 0x14ec22984050a0e 0x11e229dc9bb098e 0x1c44e444799bfa)))) (q (q (q (w 0x29ac34b8e7c8edf 0x39f234bcec70382 0x1e1c7dc8a6b967e 0x1eac34b89750372) (w 0x1a5e2838ec70382 0x214c5e486ed130d 0x26540bd839101fe 0x1ca439086bf0d4a)) (q (w 0x1fbc0d181310a96 0x14fc34b85070f56 0x2dec451848f114a 0x14ee459853b1376) (w 0x1a5e0d48aed15e1 0x6b41a8824711bd 0x1f3c3d588ab072e 0x2c3444088b11e5e))) (q (q (w 0x1bb629d848f0a6a 0x1eea46fc3970ac5 0xe5c4af49758c82 0x229444088b10f9e) (w 0x1f4c0cd87f292bf 0x257a1acc359110a 0x1fca376c6ed0a0e 0x5e44afc8851c2e)) (q (w 0xd2e1a58698930f 0x69e2ae81a71109 0x1f3a4cac4df1309 0x24a444549bb98be) (w 0x1bb429a88a49253 0x259c1154aed8a76 0x6ec1a889e50a96 0x220445888ad0f56))))) (q (q (q (q (w 0x13a4215841f1336 0x14d44ff84c70a0e 0x297c576853b0dda 0x1bb627088a48857) (w 0x1ca43528f2f06e9 0x22ac7e4854b048e 0xe4428386ed161a 0x14ec31384c71992)) (q (w 0x259e247842b09c2 0x14ec4b388a90a6d 0x35c2215c42b09c6 0x212479a453b8592) (w 0x26a47c589511b26 0x271c62383d50dee 0x31443208f3e9093 0x21262838849138e))) (q (q (w 0xd445698b510ded 0x1f643db87fb1e52 0x200c37b496791d6 0x22044b3829f07ae) (w 0x4445d648039166 0x29a4b3ccbb0dc2 0x13c0f38255151e 0xe444fd838b1e72)) (q (w 0x212417789671006 0x21ac4d280050a86 0x35bc24785070856 0x200e29f89ff0aa6) (w 0x292c3cd81ad0f7d 0x282440148499446 0x22ca401c53f0a8e 0x136c4014a099e1e)))) (q (q (q (w 0x6b43d648038a7e 0xa4c1a08b2a9447 0x141eb83d51eee 0x1bf429f8d6f1bea) (w 0x1f441d288ff0ee2 0x22f428388831186 0x220c3e889ff1446 0x744dc40059006)) (q (w 0x76002842b10f6 0x1400e845b1335 0x218c0908754800b 0x763dd87dd0ffe) (w 0x48608886cf1381 0x1629f84e10009 0x116e174824d0f85 0xe2a3aacbbb14cd))) (q (q (w 0x31a222dc38d08b6 0x24d440e47d18436 0x8740898a9c9007 0x13c09d81e691ff) (w 0x21ba4dcc9fb181e 0x159c71341d783ae 0x29843ad89b89447 0x288c525c99b11fe)) (q (w 0x33bc51788809447 0x284c115875907f6 0x259c169823d0482 0x1a145e28aa11c52) (w 0x5941d883b502d2 0x26e42bc857b0722 0x266c17788ff15c2 0x27fc4358a23134a))))))) (q (q (q (q (q (q (w 0x292c247842b000a 0x14215848f10d6 0x22ac7a585a485a7 0x83c78b46859166) (w 0x86c2c4420f8ba2 0xe224b3c5d1082e 0x24d649a813b03ce 0x36aa3aacbbb0eaa)) (q (w 0x123c4d24a138ba2 0x6ec5d48cd29447 0x220445688530f56 0x299e1158a4b914a) (w 0x2bb627085071372 0x21ac57688ff14cd 0x1416984e11446 0x141c21589ff091e))) (q (q (w 0x2bc601d88ce95db 0x6ec0c68af9197d 0x1bf451b8df50892 0x3f3c14f87710d26) (w 0x220445588ad1072 0x112628388a51166 0xbbc7328213066d 0x5941c884488d27)) (q (w 0x142708aed02d2 0x59651182d313fe 0x200c0b4c13f1269 0x389c4a5885a85a7) (w 0xadc597444980e2 0x105c10d85870b3e 0x174443583ad0eaa 0x8ac0108f928b3f)))) (q (q (q (w 0x26e44cd402190de 0x293c2cf8021075a 0x123c21589ff0892 0x266a3aac00502ca) (w 0x167c215802111fe 0x5940028449149e 0x1d54247842b13fe 0x1e1c7bc8bf88043)) (q (w 0x22944598f4b115a 0x5ac0ca81cb0893 0x31ec1c5804505d2 0xeb40b482d3071a) (w 0x3e6445c41698456 0x1eac0d184490396 0xeb445288a90fde 0x269464d822b02d2))) (q (q (w 0x59401084e110d6 0x27fc002842b091e 0x8612981e6800b 0x27ba0b2c42b10d5) (w 0x6c43bc4169855e 0x1afc39f416b8f7e 0x114c5998a668363 0x131c664853d0d02)) (q (w 0x266c27086270a0e 0xb4e511848f000a 0x2f5a215ce291fb5 0xebc74789af08b2) (w 0x189c0b2848f05a6 0x2f5a169c0051336 0xb4c29c83b9135e 0x1424781651336))))) (q (q (q (q (w 0x29842b6899485a7 0x11242b389948893 0x11260b282d3000a 0x14f612a8a8f1c99) (w 0x22b43d58355162d 0x27ea1aac8811162 0xd522cfcc0f009e 0x23fc090822b06b2)) (q (w 0x112462e8507134a 0x58424782d302ca 0x586169848f0892 0x27ec2cf8d470a79) (w 0xbbc0b083b91372 0xb4c002848f02ca 0x38a20b0c2d300e2 0x167c1d983b70d26))) (q (q (w 0x12cc09188ff03d6 0x5840b286270faa 0x16247800505a6 0x23ba091c77702d5) (w 0x79a0b0c6410c86 0x59619f8d470216 0xcfc1a082dd144d 0x30ca0b5c219195a)) (q (w 0xb4e6c48e850b76 0x304a1aac23713b1 0xbd2224c65b132e 0xf8c1868fd10756) (w 0x14f61738fd0891f 0x1a061b0835f1a1d 0x1a4e1f189fd1c3d 0x1cd23aac5cf115d)))) (q (q (q (w 0x1dde2ee85db04c2 0x28423eac4371305 0x10442e784b70046 0x10dc5eb4839800e) (w 0x58441c88b991ae 0x1e4c07f81689073 0x87c60880911b1e 0x6ec1a188e9040e)) (q (w 0x23e43dc882500ea 0x13745eb88cb1576 0x173c0b088d709c2 0x5a641c83210822) (w 0x1a4c0ea83c30ccd 0xa141f483e30d1e 0x284c6a58c110122 0x23e4103821f1982))) (q (q (w 0x235c27084dd1576 0x223445c84110b9e 0xc840b0883902d2 0x2b6c5aa828082d3) (w 0x1ff404f88470542 0x1ca436e86bf128e 0x23a43c981b91256 0x232c28887b908f6)) (q (w 0x235c27084dd17ae 0x11ac20885cf02c2 0x5a453880751306 0xcac1938a2682c3) (w 0x1a4e32f88f082d3 0x1c7241cc65f1349 0x6440c680e50092 0x22e646b8e2681cb)))))) (q (q (q (q (q (w 0x2f6a0b0c161115d 0x337a495c92d11f6 0x23c249ac3410526 0xe944f6894b9fba) (w 0x24d41ea49978fb6 0x22ba49ac3d71bea 0x368447149ff8822 0xcf45f4834110f2)) (q (w 0x211c38e89d10412 0x27c04a81870136 0x2184413889d00ea 0xa744cb819502c2) (w 0x39442390030386 0x2b9c04f808f0136 0x1c444688d712ae 0x13840b088610222))) (q (q (w 0x88410540e5915e 0xcfc3688a8f1c56 0xfc104869b067a 0x24340be828104fe) (w 0x3e407d80fd0d6e 0xa741ec8bc70dea 0x2c6a105c1a500f6 0x2a3c7158997840e)) (q (w 0x8642e88cad067e 0x27a403a89ee9447 0x1c746e282530526 0x288c07c81130216) (w 0x82c11585d10432 0x227446b87b906a2 0x22340d288ef104e 0x58443084e100e2)))) (q (q (q (w 0x138480180e50ffa 0x2cac10c82568417 0xf6450582930456 0x69435b86f50eaa) (w 0x1ee41a880e50ffa 0x5844308071111a 0x3c7212bc4e111de 0x34573836b0146)) (q (w 0x2f3c119830b0012 0x174410c8cad067e 0x243449888e28eab 0x1ec14e8a0b0dea) (w 0x1ff40d28755108e 0x1ee41a8887901ca 0x5844308071111a 0x1d56270900311de))) (q (q (w 0x22fc505c43d14e1 0x240c38e88af00ea 0x3e4089810b02fe 0x82c43c82570eaa) (w 0x1c44469003034a 0x1ff40b0886109c2 0x23ec0be420b81ca 0x24da12bc11f196a)) (q (w 0x1d5603a88af0b9e 0x27b249bc08508cd 0x1f6c1ea8ad30d26 0x22fc33288788d27) (w 0x1adc0be8c8b023e 0x6843ed86930dea 0x22341a880e50ffa 0x23bc0b0886100e2))))) (q (q (q (q (w 0x22e45e040e589c2 0x235c55a80e5039a 0x22ba072c7b90416 0x39427086939fb2) (w 0x3944ff875481cb 0x275c45740e58416 0xb94730420b80ea 0x7c14f888c8eab)) (q (w 0x394465816110c2 0x1dcc21e871c9173 0x19624ffc5cf08ca 0x1b1418881951e5a) (w 0xa4c68086bd1b8e 0x86459580ed066e 0x232c00f822b11ae 0x2184446835b01ca))) (q (q (w 0x1c444640ed82c2 0x3b4188c16110c2 0x1af61ad8b2a81db 0x3b447482bf0622) (w 0x2184446801f0456 0x3b607288cb02c2 0x22ba188c10b0e39 0x141c5324a23812e)) (q (w 0x293e0298a70944f 0x4042188c1130621 0x174410c8a67840e 0x2184656816110c2) (w 0x235c5eb4aed82c2 0x47c13187fc961b 0x2e1437a86e906e6 0x2c342ad87db13da)))) (q (q (q (w 0xcc417c80e301b2 0xf4407288cb05ba 0xd5c4ec834101da 0x218457687b906ba) (w 0xcfa131c87902c2 0x8640b088610622 0x58443082630ab7 0x1c7455988ae84c7)) (q (w 0x197c1c48c87065e 0x2764131824d076e 0x2184576835d06ae 0x25c4f4426382c2) (w 0x2764131824f115e 0x2184576835d06ae 0x27a4430426382c2 0x93c4f44b0d82c2))) (q (q (w 0x2bb41ae835713b2 0x288e511816110c2 0x23a258bc09d115d 0x13742cd4b1b855e) (w 0x150423588e9056a 0x1ff405185d3121e 0x6ec1ae835713b2 0x5844308aed0f72)) (q (w 0x259407680e51196 0x22ba051c7930df6 0x27c457459b8122 0x288c58b859b0146) (w 0x166e1768e488147 0x22468f8b1b0f25 0x9342cd871d004a 0xa4c3ed88790722)))))))) (q (q (q (q (q (q (w 0xf645698bdb07aa 0xd5c4ec83410146 0x2bb43dc81bb06ba 0x394465816110c2) (w 0x288c13188f101da 0x17346354089961a 0xdc416e855a8147 0xe645ed86f50dd2)) (q (w 0x224120824d10f2 0xd0413188f11446 0x6ec1ae835713b2 0x5844308aed0f72) (w 0x22607680e51196 0x354a131c1431c85 0xd444f7455b846e 0x3e43fe81790f72))) (q (q (w 0x3944658cad1c82 0x1d447780ed07a2 0x1744144829313d2 0x58443080890432) (w 0x1ff40bc89ee8113 0x58443080f90222 0x3b41e880e51196 0xf6460586fa8b37)) (q (w 0x23a43c981bd08ea 0xc2c4ec82b50566 0xd042cd833f046e 0xa2403a82930112) (w 0x3b407288cb13d2 0x58443082190ba2 0xd5613283548113 0x14de0b9853711e1)))) (q (q (q (w 0x38c21089ed0732 0x2f3c103837101b2 0x934134826710f2 0x9042e880ed11ae) (w 0x86419f82dd0112 0x27622cdc16110c2 0x1bd4374859b132e 0xcf419f830b0ba2)) (q (w 0x166e0b088610432 0x86419e85d1132d 0x14da4cbc16110c2 0x2f6c06c80e30842) (w 0x21e45e789ed040e 0x265c4ec824d04d2 0x235c2cd83d50722 0xd0404485d101da))) (q (q (w 0x86419e833f0616 0x1e4a210c16110c2 0x6a40de87fd011a 0xc2c1aa828f0842) (w 0x394465833d067e 0x218410c85d101da 0x22ba1aac08902c2 0xc44025805314e2)) (q (w 0x584430808906aa 0x1ec779817e8113 0x10860dd87b886ab 0x14de07680e51196) (w 0x58443081110ff9 0x265e112827c8b37 0x235c1038bd71fd9 0x22bc243847b115e))))) (q (q (q (q (w 0x12fc064870093b3 0x27642e7820a8193 0x11ac2a7420b915e 0x2142e7841108ce) (w 0x218418880e51196 0x5fc35b871f02c2 0x166c29b80f90416 0x9dc45f420b915e)) (q (w 0x278457584b90a12 0x3acc2e5870911e2 0x152c23588af08e6 0x235c18881130a9e) (w 0x232c0b08861113a 0x7cc34f817701ca 0x2f1c4aa82250606 0xa741aa825b104e))) (q (q (w 0x1c7c46a80ed1762 0x1e4c03d817f0d6e 0x3e404488470416 0x232a13bc59b0a6e) (w 0x1adc38f80e50a82 0x82c3c9807b02fe 0x14dc07c8089108e 0x11bc2a743118b36)) (q (w 0x1c7c18888e904ee 0x1e4c03d817f0d6e 0x3e429b859b0416 0x22442380e51196) (w 0x6c1128a2a8417 0xa0413f80cd007e 0x1afc36e817f02fa 0x1724211401b8606)))) (q (q (q (w 0x8965998271019b 0x235c5eb8825115d 0x82c57388ae84e3 0x9c41038b89187a) (w 0x6fc0c6427181ca 0x91c5ef85b684ef 0x21e43a083f70623 0x398c36187351d6e)) (q (w 0xd04181822d04c2 0x1bf436e83d907ae 0x15042a28bf90e52 0x218441388d511ae) (w 0x3b407288cb02c2 0x9c447488b90416 0xfde3238089108e 0x107413c80570161))) (q (q (w 0xe4475b87770482 0xf641eb8303045a 0x1bf436e86ad1406 0x2fe439487230b56) (w 0x96423a85410a8a 0x209c46a864707ee 0x22e407288cb02c2 0xb5c3c9884711d2)) (q (w 0x22413880ed07a2 0x1e4c23a830911de 0x9c447480e51196 0x15e0768089108e) (w 0x8b413086450d31 0xf641eb85db0606 0x1ca439186fd1406 0x209c46a8adb0a9e)))))) (q (q (q (q (w 0x3b407288cb02c2 0x211c13888e91172 0x8b439a40b18112 0x107603a895687ef) (w 0xcf410484238502 0x22e410588d70682 0x23a44578089108e 0x11be0b0886104e2)) (q (w 0x23c43ed813f04bd 0x1c7445f850d0a1e 0xcf472d821d13fe 0x82c07288cb11ae) (w 0x108a239c16110c2 0x22e410588d7044e 0x211c13888e9115e 0xe844a542278112))) (q (q (w 0x11c441382270e6a 0x9c447480b1115e 0x108e07288cb01da 0x23c425cc65f0d11) (w 0x141c1c885ab0cda 0x96c364872e897f 0x176411384230b1e 0x1bec4b2854b097e)) (q (w 0x3b40b0846f1246 0x11c404488471172 0x23a407288cb0162 0x904239422784e2) (w 0x824140827d00ea 0xd04731833d03f6 0x1bf44b283d90a96 0x235c11387530ea2)))) (w 0x211c45c820b01da 0x2c4457846b0112 0x9c447480e51196 0x89e0b088610722)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5821333838919109726230351664373774),(1,36271648783038509220282407),(2,133605495619790),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,589385676195802809921743210661550512922638),(14,86447346507248549999083611),(15,106115153797167),(16,842269349062525062),(24,954875282531164297),(26,616553988218233288327626342535),(29,1080987064260730976),(43,133050571571232),(44,9298276025712023183453),(46,4543774792309250200223153719959688),(49,1130540411909972119),(54,774704908217745549),(55,1067478468093370536),(56,16644579511),(68,16241778802),(81,1085463729074946190),(83,102816686727315),(84,132505044336841),(85,136355684155504),(88,1089937088172392480),(100,16617236399593237087901235419493253126),(101,1585329197751197713),(102,136905372598448),(107,8117414157133615882380),(114,16242188402),(117,986376289995858059),(118,16241279040),(119,8117409665079062012051),(120,1116958684795379743),(128,117570471175457090184601610),(129,1121502422235349149),(130,14462490561363849658374),(144,75566829685807892564951174),(145,711654512695713825),(148,963137300016940955029874106391),(149,122407096840658888262115334),(150,14020088509750865256508),(175,133604555808915),(176,16241279031),(178,6752310067930112245898),(180,19647258443769185967489047),(181,453138950417373309717425946650),(188,105563720261665),(192,869298094524981393),(206,436899193714614294),(211,123158188392481),(216,2973983),(217,85771571437601),(235,1008911882129981473),(240,6752224489640446550161),(241,23757471843),(242,91819019944070),(243,94018043199622),(244,98416089710726),(245,124804368777350),(246,299613830707999702000601530415),(247,13578425000094364835885),(249,14905419600110310195234),(250,92918531571846),(251,95117554827398),(252,99515601338502),(255,136904567161014),(259,1982691),(261,16241582194),(263,136902486646953),(271,8781668101465398689926),(273,4612208489316584226848),(274,136905372598445),(275,91282828447275286780157984),(277,1425454),(281,8929174493463661822102),(293,2150183021712667094620374800023562),(298,95669055742090),(299,160950038533970314825782403086),(303,76472970648196653763477643),(305,619038936494924349344346079389),(309,3579078222949680152605),(312,16242319474),(315,716158662750683281),(332,828762947421618314),(333,76471457997153916479946886),(341,153824247165813226898073070772647151149090),(361,75264561580611018895524013),(363,1080969475564880016),(364,1026944424327389391),(368,11289920813158069854226),(373,9003105606938620502163),(378,837769598330101906),(379,1089971177462849682),(380,1089973376486105234),(381,1089973376620322962),(383,19647258394225192691089440),(387,914318695957930123),(388,36574175444396339576037408),(392,495504297567688632768814535452146192965664),(402,37782879758955350617096239),(409,8412728710892545613972),(418,136352327213111),(419,824246703410520199),(421,960678044181140015910979174434),(426,14508844018487257410486289),(428,1008911880251736097),(433,76171514199768712611283118),(434,136352328261814),(436,136351858475181),(447,986388934379659398),(448,133055537864839),(449,57491484122094753617131020108429475850),(450,8781492448434473623694),(462,932356186829086862),(482,9335178535359059763357),(486,1139548160987406514),(493,2535600816705977672617048215519264),(494,9150449852303505703046),(507,36271648728984866989113378),(508,2434178864865653355518960026845218),(509,1008911880251637793),(512,138554640179401),(518,9335079445721964470471),(519,9335178535360401998001),(526,125358218330127),(528,1089933788496535585),(531,1117024664621293736),(532,53198934889708114599313542),(533,76473745663674068514472104),(536,12765628834200420605963),(537,896368328807712184897381171210),(538,8043645193034236928064),(541,9224362949183079407755),(544,589325352868681384936845983882),(548,76473745663681218024734920),(557,619043470298793803329509327002),(572,824246703410618513),(574,6862837375893064073265),(575,8781582533071002132619),(576,1139531116342124698),(580,1085492869623087313),(582,1085492868750647441),(583,477900472467280142984973271160),(585,66497856869826268782346380),(586,824254949747802251),(587,101167351988383),(589,1080987069898670224),(590,1008923428546789520),(594,34458075586179676921987090),(598,1094495670428672206),(603,1089990970483851399),(604,1139540462862303419),(606,1094498968963309715),(607,8929066367485219676221),(609,1071971074416402571),(610,133605428519114),(614,37783396411922745173434400),(615,37782510941167465194053654),(619,9298140900131283918875),(627,136904500322508),(634,116010826260627),(635,932341339932188702),(637,1117015867118993558),(648,72846562308897770688823494),(657,1139536064883155144),(658,1026942225773822109),(662,9335147007962980720844),(663,8301994203254759858316),(665,1126033512673271955),(669,1121502421430042769),(670,73449032767664997121982584),(671,1135030266232520860),(672,1585329197751205905),(674,4169432588349073522705),(676,190771777732688),(680,133605360787591),(685,8929061901823307538601),(686,123154966519841),(687,8966144560946687983763),(689,1059731987518848873676346228762),(698,8043618171433854951451),(703,1013397337870090382),(710,67705712670180088998838368),(713,7637789816663504404615),(718,1071980968410489001),(719,9224466514930870706315),(723,20771479611373918284407259527203119136),(727,601711402427330044443686650006),(730,133606837870803),(734,11585037196439035723823),(736,7637740263871517638790),(737,138554573168812),(738,131957301805228),(739,2974043),(747,136905573720233),(752,8781587041621317828747),(753,589328374592813001318297878667),(755,132507124932816),(760,1085495067303846033),(767,16643940376),(771,86748028178890403789119514),(772,76472638606803327394144394),(775,8412728721340858810515),(783,616568195125877223662843969680),(785,91284746309640615218200616),(786,36272091640008663909163026),(790,9224362949183415107723),(792,927827293534396475),(795,75566645367005737670795403),(796,1135041812513849524),(797,1135043461982617785),(798,134156727894235),(802,213863065600054),(806,1715904447336759322),(809,139104932995265),(827,34154552733070276633559054),(828,1085495067438088337),(829,225322920576877649162462814225),(830,1139547611231748280),(831,134706416558269),(832,616566079062971041391935086764),(833,1117024664956977350),(834,13356577748427033296938),(840,14351864145614343323654),(841,136355684155506),(842,14499438098204019736582),(843,29319845736432572427624479),(844,14315123789751604543522),(845,14942159955973048975366),(846,1012654900665982928595003260938),(847,15089887040847405711394),(848,1445717610041507888),(849,3514655),(850,3547451),(852,32340979549720044529565710),(853,3481873),(855,86742825904327642453377050),(856,3514649),(857,120960977428627),(858,3547421),(859,3383583),(862,1121502422369697967),(863,3547423),(864,14499591230488700059682),(865,14647165183078376472610),(866,1121502422705299616),(867,215512333041718),(869,788217906391629963),(870,14647165200672710262850),(871,75566829685807892564893830),(873,616566981956874076480680198176),(874,8929296112644034846889),(876,3481903),(878,3547439),(879,3186995),(880,6752292045284460085382),(882,1026944424797135051),(884,3383611),(885,1085498366912757936),(886,16711794784),(888,111225787599529899735777297),(889,80273610948675),(894,3547457),(895,14093967383),(897,14942313105852063088706),(898,80273610948709),(899,711649014735487006),(900,15052993570294320398402),(901,297140974714950986839901093940),(903,130857454813223),(904,9298280541963283046608),(905,3383643),(906,1292583126337929242),(908,3514715),(910,1089951383434608754),(914,3023201),(915,1080944184179867760),(918,1585329197751541792),(920,8892199938323725557814),(922,36271648728982117673140258),(923,3383659),(924,13355924648406880313391),(925,32342381650910976496189482),(929,702641815480746012),(931,1116972981198831736),(934,9335079442422691348680),(935,80273610948714),(938,101167352160403),(939,125359158288584),(940,1080969473349263407),(941,136355885326525),(942,8781663602815117344928),(943,116560246251666),(945,9335147001365910921423),(946,11585118278274758623261),(948,1878069771338743868),(949,851282596369686674),(951,136354475810912),(953,114363101986951),(957,16980533486),(958,136904365957321),(966,121510666305743),(967,85771571175457),(975,80273610948632),(976,9298244511517264969931),(993,1026919683100868776),(994,87971601719431),(1000,1071953480082661511),(1002,120410483581133),(1003,9298276005923229507643),(1009,11806208973589243494429),(1010,869298093987979421),(1025,75566829685802944427016326),(1026,1094477525197996179),(1028,819735405792378934),(1030,837749804301860922),(1031,864771402066083904),(1032,9224241334399477915822),(1034,113259496685702),(1036,981864992377716826),(1037,1008886590141939808),(1038,9224214307853307166858),(1039,125903880405126),(1040,1126015917870137491),(1042,136905372590285),(1044,34156139261156903793066016),(1046,1562766664964194318),(1047,1080943082922844193),(1049,136905372745935),(1052,16980074671),(1053,100067437764751),(1054,125359426347153),(1055,1135039613222002857),(1056,74962256325243355343700102),(1057,1071970524325077127),(1058,1071980970021150855),(1060,105563720744993),(1061,44131105699797613446176793),(1081,116562393989269),(1116,1089933789570146351),(1122,100616723611694),(1128,1116998272918487097),(1129,1080962878159519856),(1135,1059731987518848873124778450970),(1146,8264925050529462878257),(1147,109412398870107956040917039),(1148,125358554357963),(1149,2629919),(1150,19647258425742143007178777),(1151,133603213631623),(1152,1292568831210160160),(1153,10551947470165694996502),(1154,5801383230797183359292692140400662),(1155,1292568830941724704),(1156,8264979067335235330075),(1157,85222285762590),(1158,3383599),(1159,1585320400517603359),(1160,2892063),(1161,1589849285690908694),(1162,8855139796093801996316),(1163,8855148803293056737310),(1164,72846562218811482409656486),(1165,8781677116362912743566),(1166,1026937277300465809),(1167,8412670174545636294795),(1168,113253657468971),(1169,11806425149669892284448),(1170,8855419025868775497821),(1171,2482463),(1172,8855301932278463569979),(1173,309512515282083774287235506190),(1174,10551947470165694996494),(1175,86441775180659589822799886),(1176,11142315338119512449038),(1177,7121262966551994310710),(1178,11806740428032691372064),(1179,8781587041620981850251),(1180,1013406134097330321),(1181,282280554095039643588122443794),(1182,100615985512590),(1183,133055538421906),(1184,11806479192865622130736),(1185,1130538209128112274),(1186,1364608281359892494),(1187,10551974489564368805902),(1188,7121280982050149761170),(1190,309504657079788838461712367642),(1191,1013416029701980302),(1192,16644489322),(1193,12765561280206010277919),(1194,14508844000472858901004302),(1195,125358218330254),(1196,127558516924591),(1197,9335178538109382574258),(1198,19647258394216945615552526),(1199,1008911880251244577),(1200,932341340871843994),(1201,819751350120341558),(1202,3514721),(1203,15168036999),(1204,1445708812874547232),(1205,1085473625350676640),(1206,29319845686869884500394006),(1207,3121473),(1208,309521584070549411513952895005),(1209,707150362641645626),(1210,16643448856),(1211,123155906691105),(1212,3416379),(1213,2580767),(1214,37783211917454912755327005),(1215,1134987379708313724),(1216,76169447916704787734986908),(1217,13960339658),(1218,1139536065151606984),(1219,123158188507169),(1220,130305081319584),(1221,126036346428964465684217886),(1222,1139531116141191322),(1223,3579082717203525926944),(1224,1008893737302753326),(1225,8043712770123626700938),(1226,139103523578077),(1227,11142090152090762821673),(1228,133056880492710),(1229,16644686006),(1230,7600774717030549037190),(1231,869290946961080477),(1232,1139516820342284448),(1233,100617260753046),(1234,2048175),(1235,34156139369243293977493518),(1236,3416445),(1237,932341891634380959),(1238,14315123807345938333762),(1239,139105000005820),(1240,136351656951838),(1241,133606300934298),(1242,1126033512875180210),(1243,7708226831593123118503808989888592),(1244,75566829690313692826280070),(1245,62265435531203595874033712),(1246,864778549428609088),(1247,87420772114478),(1248,824241204979908742),(1249,788217356300238987),(1250,932341340804661275),(1251,136352328237120),(1252,136354475720800),(1253,1085473625686343855),(1254,1139547611231699122),(1255,16980492507),(1256,19647258394225192422604814),(1257,120407261962387),(1258,3416411),(1259,130855844044942),(1261,132506319249577),(1262,14056981969858187427872),(1263,9224362949183415115915),(1264,589322330480304826479157575814),(1265,4827778054336911403977479103758496),(1266,127556637876399),(1267,2312358119223893354409706884513798),(1268,100617059385486),(1269,1134992872366907451),(1270,8929061886975671803965),(1271,19647110820264355939139598),(1272,1094495670428213395),(1273,1094495116645810315),(1274,8781492448984833335435),(1275,1126033512673812693),(1276,1080959577744744497),(1277,1094478076094898346),(1278,16711983288),(1279,73148092697451881598926962),(1280,72544330835976965502140558),(1281,3481969),(1282,1135030266030686301),(1283,1026934525165486219),(1284,1135020366264541245),(1285,120410415939723),(1286,19647110820272602746191886),(1287,136355885498548),(1288,71939129979843309844152458),(1289,136904365695145),(1290,76171219038323593962684585),(1291,9224358440635716550794),(1292,986391134476787871),(1293,7084382987553988771984),(1294,720663362091008147),(1295,113257818366009),(1296,94904624852840169098043423),(1298,1126002723596443802),(1299,14020520860263969022012),(1300,2048207),(1302,11142315338119445266446),(1303,19647258394225192691040270),(1304,8781587041617827709063),(1305,1711502556964683836),(1306,8781487944834846146698),(1307,1080977169931051089),(1308,95664692748331),(1309,1445688469694529562),(1310,1116994973847191595),(1311,6863008486290155315225),(1312,9224362949183414952095),(1313,1085492868750647503),(1314,309519165923766777377276010522),(1315,932333094467453063),(1316,14020088509751603503133),(1317,72543814246069860930650159),(1318,3481963),(1319,113810930253963),(1320,1139548160517701813),(1321,1071960626908471438),(1322,3416427),(1323,1139548159443697773),(1324,52174511276858908223245567086349860904),(1325,1013416029702013078),(1326,7711175889568714145814),(1327,16644686017),(1328,1099011914909311159),(1329,11585118260681968443421),(1330,14020088508102268911676),(1331,133056880230551),(1332,15101182145),(1333,7600927852063739846801),(1334,133605361270938),(1335,13577366650333239574576),(1336,13893189774),(1337,1026944424931451080),(1338,7084252354570109820987),(1339,14094229639),(1340,1026942225169875094),(1341,15302631633),(1342,936862535503962271),(1343,1139516821147566234),(1344,120407194755214),(1345,8855301946026721869968),(1346,134705476894920),(1347,1139540462862344379),(1348,15302664396),(1349,115462613680263),(1350,1013430876397363357),(1351,136352328261805),(1352,96718234826095206831693841),(1353,106115020226720),(1354,62871522186872349894213771),(1355,9150454358654328406176),(1356,720663361889640587),(1357,66498041301227763498385548),(1358,1094477526070509718),(1359,1013416029701955726),(1360,1094477526070542490),(1361,9224241334398806737050),(1362,8818412964777196601498),(1363,1121529911972421813),(1364,123709823721632),(1365,1139548160517701693),(1366,139105000063189),(1367,1013397337668722827),(1368,8781582533070666449035),(1369,932341341542989959),(1370,2048241),(1371,157786428899360),(1372,563003284097794077),(1373,125358554341518),(1374,1071984268556034183),(1375,1126020317460406426),(1376,6973675491067398676618),(1377,1094498968359362743),(1378,869295344739156113),(1379,27808651491856696322809878),(1380,18136064199188913963876366),(1381,309504657042854804172140847118),(1382,1013430876196315281),(1383,1292566082363932698),(1384,9224362949183415107788),(1385,11806479192865420607517),(1386,13892804755),(1387,1094500068474699926),(1388,13356005721448725102666),(1389,4169432588351288246304),(1390,3579028655864109285390),(1391,10551974491763392094230),(1392,16309403835),(1393,67706967134359789363265632),(1394,648554082684100624),(1395,14094557334),(1396,589322330480304826479761670288),(1397,1071971074416271499),(1399,3579082731498653351962),(1400,1135039062525976672),(1401,1126002722589589565),(1402,3579028655864109285398),(1403,932333094467485841),(1404,87421711687819),(1405,1139516820946149533),(1406,1121523862846480534),(1407,932332544376094859),(1408,309517654212968340240143351840),(1409,309517654397557380915957006361),(1410,1589839395724034140),(1411,1589788262728417302),(1412,616566981956874076480680189984),(1413,8781632078167615832262),(1415,136351925035066),(1416,8117553796212875042955),(1417,14094090375),(1418,824256049930616982),(1420,14020606473187915366492),(1422,1135044011536949417),(1423,16309403867),(1424,1121502422369616022),(1425,1139547611231781084),(1426,119860727767244),(1427,76171551124784806201295058),(1428,986403780672577675),(1429,101167352119471),(1430,123709354016928),(1432,4612203982417885093917),(1433,136905372827856),(1434,777458686794466667999950790679),(1435,9298244511517264969932),(1436,9335178535360402260172),(1437,4612172457219889520669),(1438,8117288055794293702795),(1439,106114483200145),(1440,16980492475),(1441,66498742218955219549765772),(1442,123708816728209),(1443,95669055742095),(1444,1080950780377014302),(1445,1072111691360620170398830813226),(1446,1441249191900184608),(1447,9187568552321285021865),(1449,1950076232918024206),(1451,981886983818403975),(1452,13023964301730452537376),(1453,132505782575305),(1454,86867928686625),(1455,19647258430245742634549270),(1456,16779190479),(1457,9335178535359059812509),(1458,75566645222872955261149354),(1459,720663361621205127),(1460,72542670448848202592682128),(1461,1085473625619144864),(1462,13577366650333239771216),(1463,626473226929687871399392805064),(1464,8377254202826782809875593961103402),(1465,10551803352778528759833),(1466,12765709898993713274909),(1467,67706967192906584519057504),(1468,9335178537559559864540),(1470,66498742345067554189582476),(1471,14094033031),(1472,3579082717203458818077),(1473,136354475909320),(1474,11806353092076122865689),(1475,14020088509751939129436),(1476,16175087817),(1477,1085473625686147217),(1480,137455262777557),(1481,139104530219221),(1482,1139544311555596466),(1483,124806851911818),(1484,71939831005660456091738310),(1485,1085487370924056752),(1486,14094360711),(1487,73146875104243433854042226),(1490,4612208489316651335712),(1491,16309428443),(1493,37783396411922745173442592),(1495,1094477526070378631),(1497,1950141653927059482),(1498,1130512370671730834),(1499,75566792792319196128297106),(1500,16644833485),(1502,828762947488833683),(1503,8892357587952868163744),(1504,1085492869623152800),(1505,138554640040137),(1506,1094477526137757862),(1507,2398328957001978265617),(1508,1121502422705299632),(1509,869298093987979409),(1510,9335178535360469369037),(1511,8929061901822569136274),(1512,1089973376687267975),(1513,9224218816399394660499),(1514,136905574121529),(1515,16711975116),(1516,9335178534809304006837),(1517,11806479192865622130720),(1518,596759038582136555363808968904),(1519,11806479192865622065184),(1520,1139547610493149365),(1521,10883876259756947619846),(1522,1139547609687875765),(1523,75566792796825545340256426),(1524,842273746773524627),(1525,102816619479187),(1526,130857051480199),(1527,9335178530961013186717),(1528,1130540411842740422),(1530,37782510941170765541015584),(1531,601707171482019217629267410998),(1532,4169450602747650113553),(1533,8892353084352368083086),(1534,76171513983568989845381297),(1535,16913408201),(1537,1126030213669077197),(1538,1139547611231715547),(1539,76171514204269011489185972),(1542,544757697290793402271590924428),(1543,9224466514930870706330),(1546,869297544769175725),(1547,76171514204247570341306537),(1548,819742003734659211),(1549,932332544577454225),(1550,15571108047),(1553,1121528811051483317),(1554,14020088512500852293692),(1556,9187564022333110149301),(1557,1071970520297775179),(1558,819750800968704143),(1559,911199133549191299056666550380),(1560,774704907479539853),(1561,138554908754100),(1562,9298280542513306992820),(1564,932333094467453073),(1565,136355549880497),(1566,136354475958472),(1568,136351656599606),(1569,819690869933482001),(1570,563003284097728541),(1571,136351656190009),(1573,309514329630138468605683433504),(1574,819708462119526429),(1575,819690869933482013),(1577,14020088505352482938909),(1578,309519165923712737481087778833),(1580,37781330205425513064038426),(1581,1026944424931295389),(1582,16309428411),(1583,3579078213603831447581),(1584,1126002723327918234),(1585,819754099772031030),(1586,133604555538579),(1590,8781582535272575656075),(1591,8892402629996925550791),(1592,1013397337870123150),(1594,1589821252104241226),(1595,6899902026121131114550),(1596,1013430876330262673),(1597,1094478076094660755),(1598,869295894964723857),(1600,7121294492848293650486),(1601,106114617524393),(1602,7121294495598012334134),(1605,10551947455322220896270),(1606,1026937277166223559),(1607,1008893188419747873),(1608,1071971074416189575),(1609,9335079442422691332250),(1611,71939498968771828458766475),(1612,1657454962584191024),(1613,1126006022265364637),(1614,19647258443765338347929626),(1615,9298023808193931870364),(1616,8264857500385557954656),(1617,98416425255046),(1618,75566829861463123251609746),(1619,8781487944834846253198),(1620,133605831172274),(1621,8966135553747634798738),(1622,101167352111254),(1623,8781438389294415822982),(1624,114363102257291),(1625,32340979549718945017839630),(1628,67707557569739948162424879),(1629,102815075917971),(1631,87421308977176),(1632,15168299174),(1634,1017927327454445702),(1635,309519165923762277076787503121),(1636,626473226745148367570164220060),(1638,1139534415481405600),(1639,842273747645841542),(1640,1876175),(1641,96718234826095207838384153),(1642,1071982069801410702),(1643,9150666048727602815144),(1644,1630414672719790122),(1645,130857454657702),(1646,9150666048727602757678),(1647,101167352119342),(1650,1121528814340161702),(1651,114363102126215),(1652,8412728721890547925152),(1653,1957934),(1654,720663362090942603),(1655,927828394320977935),(1656,932325396946477086),(1657,842261101920100502),(1658,927843788424183835),(1660,1585335794820972573),(1661,160949132097932079029763121166),(1662,927847083938291759),(1663,111228776327857510518947887),(1665,8264974609920868843616),(1669,9150454358654328373421),(1670,96768768688270),(1671,71939498793112749145948328),(1672,56826413423925238221193362),(1673,75566645222872955261149357),(1674,1585335794821455904),(1676,131957301805227),(1677,864790096045736000),(1678,76171551124784806201073842),(1680,9298244511517264707756),(1681,8264843959342521901081),(1682,7084391984856363483200),(1683,1071958978312134825),(1684,9150233644879191466009),(1685,824250002012627091),(1686,76170370064718250629636177),(1688,8264857502583775559738),(1690,1013415481691242664),(1691,58035265447549775629222032),(1693,16174882992),(1694,87971601817747),(1697,96217939001479),(1698,824246152782233734),(1701,136904365957305),(1703,130307430555851),(1704,824246152782291087),(1706,109412078534791),(1707,510083890325488161882828259462),(1708,10552181674940316254239),(1709,9298172442926029996188),(1713,1139547611231781052),(1714,56826413423925238221193367),(1716,6715263390865646919705),(1717,869297544769216672),(1718,101167351849095),(1720,1121502421899878560),(1722,9335178535360401997996),(1724,138004280074406),(1725,711604477467279377),(1726,1026944424327389329),(1727,1099011915781652647),(1728,76473782525637020488368316),(1729,1013423729169260689),(1731,837769589873303595),(1732,136905372827824),(1734,7490215850328657715346),(1735,133053122068510),(1736,132506722107568),(1737,136355549462640),(1738,9335174027362191507637),(1739,9187577554575019221164),(1741,76473745663674069051441309),(1742,990912328639144093),(1743,16108036281),(1744,155186539079191546771280519075977541050402),(1745,13577348635934797013040),(1746,13355929156955920621615),(1747,9298140884736309698590),(1748,86871888371745),(1750,8043694749126906568850),(1751,9335151509361906786461),(1754,9298280541963953766569),(1755,1121502422369714342),(1759,8302021236950171861131),(1761,1139516820946280621),(1762,1071953480082833547),(1763,8929061902373466046630),(1765,76473561182720885484126380),(1770,9187347845151808798750),(1771,16980517051),(1772,1071984816164249742),(1774,16779190447),(1775,8781492448984833450123),(1776,75564800543955386132258950),(1777,819741997224173585),(1778,1026944424864243872),(1779,125359426871515),(1780,9224358440632226857098),(1782,1139516820879220912),(1783,8781717634463827353766),(1786,11806425149670160719904),(1787,132507124932784),(1788,1026919682631098536),(1789,37783101309056310537617437),(1792,1094475325906346131),(1793,7084252339176946802713),(1794,9150666055327558205606),(1795,788217906391654539),(1797,869295895300268189),(1798,1121523863249158325),(1802,101167352135855),(1806,9298244511517264969869),(1807,589328374592853540312551121064),(1808,9187564022332975931565),(1810,1094477526137757865),(1811,125359426871453),(1812,124806650757288),(1813,8412557571359201657000),(1814,1026919682631073959),(1815,8412526040113757872262),(1816,869297544769167533),(1817,9150566931049000927325),(1818,15973703867),(1819,1121502422705234089),(1820,16778911919),(1821,819723859242360886),(1823,990912328102273181),(1824,101167352111263),(1825,619038935314314707081465405594),(1826,6899906541816393212058),(1827,68915893003520062491336849),(1830,1094477526137757831),(1831,68915671629080378624761991),(1837,6936818046012461760659),(1839,8855148803289835233310),(1841,8412557571909225906326),(1843,136355548913776),(1844,101167352037511),(1845,9298280542510085734569),(1846,131403183644810),(1847,136350045986846),(1850,133605361016971),(1851,98967590600728),(1852,111230030706451772110012464),(1854,113261778665640),(1856,86446239585456102966550542),(1858,136905574195384),(1864,9187564040474582171816),(1865,16175194158),(1866,1008905284121591904),(1870,16644980918),(1873,136354072518746),(1878,86441553675605619815735313),(1879,1013416029702013070),(1880,264946673646399610962649014289),(1881,122408351372412926619615298),(1882,27112915043),(1883,50180385215554181418736295569766285346),(1885,114363102011527),(1886,106390084321065885076029457),(1890,1121528813669064913),(1891,1121502422235340957),(1892,1121521665568268433),(1893,309514329630138465305336471574),(1894,124258304442534),(1896,9187564041576979857568),(1898,1139547611231649980),(1899,1022417731935420554),(1900,76473561115164140616687776),(1901,1139547611231355049),(1902,136905372336237),(1903,981897980946931739),(1904,1121521666642124957),(1905,9187505493131415257245),(1907,950361788171845811),(1909,1085491220019667089),(1910,1013430876330533009),(1911,8892402627797768069296),(1912,133056477839526),(1914,63145348290970494991996903881989120026),(1915,69293027771475730904177011535785713690),(1916,8458787380978076171463203540656154),(1917,103916131229862),(1919,8458383848191200402402401539301402),(1921,75264524628598619060306077),(1922,37782510941167466200686609),(1923,623997344747949569275357003930),(1924,1071953479478657070),(1928,136905372442797),(1930,1121524412534620214),(1932,1002758937318736161087940681743),(1933,12987489725868378169376),(1935,874058210368691508877979942944),(1938,8265136755452319170704),(1939,9298239962829606625341),(1940,8855419025868774957083),(1942,8596691698436079353873),(1943,981897978933895195),(1945,6491118844266153468700924303376398),(1946,136351656935452),(1947,1914091971288039472),(1949,986401580642427014),(1953,6863008500583537827867),(1954,264946673867810079443064709137),(1955,986401578629161094),(1956,16644980942),(1957,131955220783213),(1961,9298244511517264814256),(1962,1135026959979126877),(1963,63173938086708093874684044),(1964,1121529914052772021),(1965,1121529913448792245),(1966,124808663982230),(1969,1139547611097333965),(1971,1026919682966642856),(1972,8929251052458102587560),(1974,10551803340134145040398),(1976,8892353066758370107560),(1977,9335174025712588300477),(1978,1116994970222714923),(1979,136354073067610),(1980,1080977169930657839),(1981,9335169500120178032760),(1982,9335178535360402038965),(1987,76171514204269011489185942),(1988,1080966172666880043),(1989,138555109589116),(1991,1080963428250927248),(1992,136351924568119),(1993,136351925583930),(1996,869297544030847121),(1998,58337459954917691727519774),(1999,16980533489),(2001,1139516820207952017),(2005,9150566947541339070491),(2007,1135020366264803421),(2008,1135020362305347675),(2012,1121502421430018193),(2017,1121528810715914419),(2019,138554572914797),(2020,113260167438369),(2021,1080949679992872993),(2022,8929075414271926919334),(2023,14020660535080577105980),(2024,6789212565475876470904),(2025,16309248207),(2030,16980238523),(2033,131405733748886),(2035,127558516785303),(2038,136355549823183),(2044,86446239810705903323439126),(2045,16242040998),(2048,136349106462736),(2051,12987642854858214350880),(2053,120410416005267),(2054,73148092692936739381469334),(2058,128107198865558)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x398c11682590e69 0x12fc1a083030bb2 0x1bd43a4854b07b2 0x89c36d890d12ca) (w 0x584430882711ae 0x211c45c820b01da 0x232c05884710112 0x89e13888e901ca)) (q (w 0x28840718c1b0ff9 0x21e410088e305f2 0x18cc5cf422d85ba 0x197419c88bf045a) (w 0x17642d5868b0d12 0x1bd41ec834107ee 0x209c36b890d12f2 0x82c076816110c2))) (q (q (w 0x211c13888e91172 0x8b647780570112 0x8b4471841d1261 0x211c45c820b11ae) (w 0x2c445784710112 0x9c447480e51196 0xe4c1ca89ed0722 0x89c43c839911e2)) (q (w 0x3ada116c50701da 0x91c4714259932e 0x1b741ec825904b7 0x235411687530dfa) (w 0x211c45c8161104e 0xe5413888e90112 0x3b411388790726 0x1ee41a686c2845b)))) (q (q (q (w 0x9642ec83110e82 0x1b7450183d907ee 0x152c39487230dfa 0x21e41ca8393045a) (w 0x58441388d5044e 0x22442388b901da 0x232c058846d08e2 0x89e13888e901ca)) (q (w 0x8b6044825b108d 0xf4068801913cd 0xdd41b882ff145e 0x584413889d045a) (w 0x37d437a86e91172 0x211c13888e901da 0x645f1425b8112 0x28bc311803d01a2))) (q (q (w 0x8b41ba837105fe 0x209c44e825b03e2 0x1ba448688b902c2 0x23a40768df50dea) (w 0x66044884704e2 0x197c1db8a570bb1 0x143428488f10006 0xd744ff8e2b117e)) (q (w 0x1d419e8be9067e 0x235c17f8a2f0412 0x22e410580e51196 0x1be4501850711de) (w 0x9c447480ed1bea 0x5844308089108e 0xe3c073871c807b 0x19946ce86371d76))))) (q (q (q (q (w 0x14343ed88bf0286 0x9047ee88f1188a 0x141c00c8879007a 0x22bc2e78227131e) (w 0x2c4235847108da 0x22e407680e51196 0x224423827111d2 0x824506401980ae)) (q (w 0x643238692807b 0x6c1eb401984e2 0x3cca00dc6fd07b2 0x6202bc6fd0dba) (w 0x39446580ed0842 0x5cc265875e8033 0x341c6838b008a 0x10b40194089827e))) (q (q (w 0x143c14f898e8163 0x3960e18cf281a3 0xe3a076c50d09d9 0xe720f8c2ed01ba) (w 0x38450b420b9422 0x289a070c665029e 0xd7419c42278722 0x96e10c8588845b)) (q (w 0x1fca138c3850325 0xe163c588c71d62 0xa16142877b1331 0x2c2a0e9ca7d03a5) (w 0x25c02a440d881a 0x15621e8aeb0986 0x2342210c65b0c25 0x14c22f4423988e)))) (q (q (q (w 0x35f42ab4045808a 0x16ec5f7442d838e 0x4c438a892c88df 0x173415a8d1288e7) (w 0x130e0d088fc897f 0xed41ea819b0f9d 0x198c60745378722 0x166e2ca8d908b1f)) (q (w 0x2d922dbc3131c19 0x16ee12683ab0562 0x3452309c35f1eb5 0x12fa31bc50d160a) (w 0x10dc64644bf9e22 0x19b648e846508ce 0x2aca349c50f09e1 0x18cc6ba46ad8436))) (q (q (w 0xabc37846c38402 0x1bc66198e848d93 0x1f9a380c83b08cd 0x26545bc471d82fe) (w 0xf9411b8f668e5f 0x49c349473587ce 0xa8c154834a8d27 0x1c8a1a5c3d707aa)) (q (w 0x2be057854f0d56 0x1194233841f0ead 0x13f46c685008d57 0x25e44ea8ef68e83) (w 0x21dc1cf892d0d72 0x1f8a3abc66311c2 0x25c456475f8336 0x86412985d10522)))))) (q (q (q (q (q (w 0x86459080708eef 0x86454e80aa8f27 0x17445f689e88157 0x234c1268a9d040e) (w 0xb8c65680ab06ba 0x8643bb82ed0e4e 0xb6a055c219067e 0x94c6e282910106)) (q (w 0x1f6e0d087b68f73 0x209e08581130e4d 0x135410740ab8156 0x2ae3bb80aa9077) (w 0x1dde45e813110ed 0x29c42f280531a19 0x211e0498cb1183a 0xfa2430c29f04f9))) (q (q (w 0x21e61ad86c517fa 0xb7c5b9897b14c5 0x127e212849e85bf 0xfac1f785a31131) (w 0x3140208072913b 0x17444e740738186 0x53c4108a168187 0x3745e948af801a)) (q (w 0x22fe0e18aa89173 0x2552465c34319f5 0x29ec37548d180f6 0x1245528a668dd7) (w 0x38c41328e470142 0xb8c17787c3182a 0xcc44fe8023066a 0x235e26a8ef091ab)))) (q (q (q (w 0xcd417788d50b32 0x238e51b88a491ab 0x5fc35d8a030bba 0x37846bc858b0fde) (w 0x1ee4149826d0156 0x3e42e88b2b0de2 0x25c024802300ea 0x20ec041809307f6)) (q (w 0xcd419882e305de 0x1f0a378c09311aa 0x138437847b9856a 0x20ee2cc87c28de3) (w 0x25dc4c38e4707d1 0x25bc09648d5832a 0x44c66748e987ae 0x23c65a284e691df))) (q (q (w 0x81c47ec5c919c9 0x390a4a5c33505de 0x1554500496f827e 0xa44115497b88ce) (w 0x23bc12989e8932f 0x1bc4509825e93b3 0x23bc10389d90092 0x8ac177833113fa)) (q (w 0xe3422e8d188de3 0x14d409f84b902e2 0x252c477865f1092 0xcc40ca83e50222) (w 0x5c40328bd693b3 0x165c424813f18b6 0xb8c17789d9186a 0xf9408889fd11de))))) (q (q (q (q (w 0x44446a8331032a 0x2222cbc33113fa 0x197c4fe8bd70a72 0x23563288ef08113) (w 0x100c32f85271992 0x276446a868693b3 0x22432f8bd709aa 0x27f4477833505de)) (q (w 0x134c59440898662 0x9e6128827891ab 0x22417183311cd5 0x280c67f49d985de) (w 0x5ec7a5801f0d76 0x1fbc45688b3114a 0x1624346838d023a 0x9442c580f909aa))) (q (q (w 0x27643e18207186a 0x23bc19a82e305de 0xcc44fe81111296 0x22604485970de2) (w 0x222128ccfd1159 0x235429f408989c2 0x11342cc825f12de 0x19fc32c8bd709c2)) (q (w 0x10ec5eb453f93fa 0x67445e443b93fa 0x22922cbc8c90fb2 0x220414f867f931e) (w 0x3e41ac87ef0b2e 0x14fc21d8a050722 0x2241bd837d06f2 0x23bc4a581110de2)))) (q (q (q (w 0x20ea2cbc33105de 0x27f461a85971546 0x2241bd837d06f2 0x165e17782e30662) (w 0x1f3c452819d1145 0x1efc06887f09077 0x20ec3fd87f30fd6 0x3e42cb83af06b2)) (q (w 0xde429f843b0722 0x1bc4044837b06fa 0xcc4477894b0222 0x39ac72140d185de) (w 0x27f417180d10772 0x2241bc837b06fa 0x22627082ef0662 0x23a2068cda70fe5))) (q (q (w 0x229444088a3053e 0x3302198c8ad1166 0x2241778207066a 0x1c02f84288113) (w 0x1f0c1ae8e6280bf 0x33e219ac08905c6 0xac435e43599222 0x23d44bb88d08877)) (q (w 0x5f229fc1770f16 0x3892000c1310002 0x3b14112459786ba 0xb6477142038406) (w 0x10641fb46f190a6 0x28946fc43f78bb2 0x10bc56c44198462 0xd5c7ac483b8e6e))))))) (q (q (q (q (q (q (w 0x93434083e291a3 0x21e246ac28d1c3e 0x25ea43cc6c5075e 0x174c5a048ef89aa) (w 0x10ee21d80709297 0x14f426a85d11331 0x36dc1ad8647056e 0x10ec10c8b2b00e2)) (q (w 0x10ee3c9807106b6 0x1f6447685130ead 0x19843fd88bd1e52 0x11a422584668a7b) (w 0x19642bb897a8eaf 0x2aea3c9c07106b6 0x1b144ecc7930992 0x8bc717826d0586))) (q (q (w 0xa4038835b13fa 0xfa40e888ee93cf 0x23be038835b13ce 0x1fcc29f8ec9017d) (w 0x9cc104801f11de 0x27f471780b107c6 0x1c41ad89e701f2 0x2c611580290426)) (q (w 0xfa40588c7d13b1 0x279c038835b13fa 0x18e403d853c8163 0x13943fd87930f22) (w 0x2c446481c903a2 0x84c71783c1077e 0xa4115801f13fa 0xfa40ca83e30d1e)))) (q (q (q (w 0x2c6038835b13ce 0xd6c30f879316d1 0x246a139c1fd00e2 0x27f432c857709ba) (w 0x24744eb453d86b6 0xd6c4fe853d0c6a 0x2c6058827300e2 0x232447a89550fe5)) (q (w 0x2da40ca818709c2 0x82407c835b0426 0x8ac00f827380ea 0x2f2405986c48a7b) (w 0x744085881a8a7f 0x42c0fc461f803e 0x2c429e80850052 0x38ba31cc0710b9e))) (q (q (w 0x187c56283e904da 0x14f4042853f0c72 0x27f401485cf0162 0x2c6115807106b6) (w 0x14f601180851945 0x27f45eb84031575 0x14f66db853d06b6 0x21bc1c885bd118d)) (q (w 0x14f629e80708a7f 0x103e32d8627081d 0x1d4c3b88a33185d 0x233c578839f1696) (w 0xd543f981c10fa6 0x1e2c46488c7048e 0x65400f835b10de 0x103c2708bc90526))))) (q (q (q (q (w 0xd6c5e48f8f1b8e 0x2c429e807101f2 0x1384038461f8456 0x1e4e5028a648c73) (w 0x173c3bd8b1f119e 0xd543b387f30382 0x231c29f82470dd2 0x21bc3c588c911ea)) (q (w 0x187c1c88fcd0c72 0x3e400f835b032a 0x14f40388db705ba 0x28a21aac22b0162) (w 0x3f3411d86590c06 0xd5436283e916d2 0xd6c0588db70a7a 0x9b47e840b180e2))) (q (q (w 0xfa41178b6886ab 0x22d44e788ce8a7b 0xdc41bb839f024e 0x91c13e86d712f2) (w 0x7c3e985cf118e 0x14f447a81c104fb 0xce416e833d0412 0x21bc038835b0162)) (q (w 0x8ac00f86391192 0x14fe0e28c3886ef 0xd521bbc0b106ee 0x1b141f48ac5061a) (w 0x3f421aac35b0c8e 0x5f2301c22f0586 0x298c37786a3083a 0xb747e883c1119e)))) (q (q (q (w 0x1fcc3e9811f0672 0x180c1f1821310de 0xddc19e89fd0c8e 0xce41aa81cb032a) (w 0x18e4038835b0162 0x9f21e0c22b003e 0xf041868bc90526 0xcf410483550396)) (q (w 0xd6c058833905ba 0x7c31c886f00e2 0x3e3c806427d8456 0x1aa41c88ad71792) (w 0x3ab408e88b5118e 0xa0436d86a302fa 0x1e2c47a819500f6 0xddc3f9827d0a7a))) (q (q (w 0xb7431c886f1192 0x2c419e83390412 0x7c038835b13fa 0x8ac00f86ed0456) (w 0x3ca058c0710876 0xef418f84cb01aa 0xb0c71740d58c66 0x1a3453340f38592)) (q (w 0x3df46568219081e 0x39f431983bd1bda 0x3a1213ec35b1b86 0x36dc19e80df1286) (w 0x2c45b0807106b6 0xd561ad8fc2863f 0x172c08884d513c1 0x18d41ad89fd1486)))))) (q (q (q (q (q (w 0xd5419c80291d0a 0x2f221aac35b059e 0xd561ad83551846 0xce40148f111c5d) (w 0xddc7888fd086ef 0xd6c4fe86471792 0xddc1628e2c86ef 0x1c41aa835b13fa)) (q (w 0x1c218fc0b1063e 0x172c18f82cb1b6a 0x2d6c4c242cb8162 0x120c2f38ccd0aae) (w 0x194c038431f8b96 0xb2e05882cb06ab 0x39f21aac3550161 0xfa46148377858a))) (q (q (w 0xf061ad896b0d8a 0x33d467786071ed9 0x73c0e487cf0fde 0x1c41e0819503a2) (w 0x8ac05883551166 0x22920e8c2cb10d6 0x8ac16581d1003e 0x254c2fd812c83a3)) (q (w 0x74415f86bc825b 0x9f2058c0b100e2 0xebc4a580711c6e 0x28a445241d18162) (w 0x8ac058865f003e 0x8d460341d183a2 0xdf41d48e95066e 0x198c038835b0756)))) (q (q (q (w 0x2cc05c89d6846b 0x2ac40f240b985aa 0x9cc72d83870aee 0x8041618265180e) (w 0xcdc19c821d0172 0x2f2460b887906b6 0xcf449f90148173 0x2e404482ed1f0e)) (q (w 0x1a343318665046a 0x8ac00f88a51452 0x2c40e8807106b6 0x38c419a8e14803f) (w 0x1c41ad89fd003e 0xcf200fc6390162 0xd6c6db80898112 0x2b842e4801e8173))) (q (q (w 0x18c40841d18162 0x2d3c71783a91396 0xcd4727833903a2 0xd6c4fe80b91c42) (w 0x7e038801f0162 0x18e0f882671171 0x5ec73a812b1145 0x3e440988930fde)) (q (w 0x106471489b480e3 0xbbc3318aa104ce 0x79a058c3130462 0x2e633189fb1172) (w 0x198c0f880631cd9 0x2c42c74063801a 0x2c61778339067e 0xcfc058857b0a65))))) (q (q (q (q (w 0x18e177866300c6 0xbbc19f857b15c1 0x1f3c4be87ee8257 0xedc45188811166) (w 0x4fc0a481510b9e 0x2ebc0f28e2f0b3e 0x2c45708063003e 0x2b0c250833f0462)) (q (w 0x185418b856d0c3a 0xbbc19c86630256 0x3cec1a08e4c8257 0x3bfc37a88a30a6e) (w 0x66c0bd86b90d6e 0x22043e788b30fde 0xed4783811d0722 0x7c10083b705de))) (q (q (w 0x44407c85cf0cc6 0xc6c6bf8efa83a3 0x8d6088812a83e3 0x90403886d10c45) (w 0x5ec03f811d1542 0x68435b890d12ba 0xd041e987ab0dea 0xa7c1108213178a)) (q (w 0x220473e87ef102a 0x17442e7822b115a 0xbbc00f832103e2 0x7441c880f900c6) (w 0x8d462e8ae10256 0x2e2038c12b0226 0x4ac038859f0226 0x235c73140718cc6)))) (q (q (q (w 0xd740fd85990426 0x22604483368173 0x64a095c00d0c11 0xd7404441d18136) (w 0x172c28841f18422 0x1be2b5806e8423 0x88665484af1eb9 0x3e2211ac93713c1)) (q (w 0x6643c14267853e 0x48e09187cb0fd6 0x29020b0c64302c1 0x189c21041998cca) (w 0x9f6201852c84e7 0xf32165c5c9107d 0x174c63642d58cb6 0x78609981e08637))) (q (q (w 0x3bba19ac5d10fa1 0x277c31643558b96 0xdf600386ce86b7 0x116a1d4c6631371) (w 0x3407043c18cc6 0x1562e9805481c3 0x232a131c66504c5 0x37dc37543cd8342)) (q (w 0x17e0fd805e87c7 0x482207c9af1b01 0x174c10541218cc6 0x92e0ef824a8417) (w 0x22ba0cdc19b04ad 0x1c11a42578cca 0x10662e68918846b 0x1bc220ec6631005)))))))) (q (q (q (q (q (q (q (w 0x16bc573442190b6 0x97612e83108877 0x2e206ac35f01a9 0x15941c140b98b2e) (w 0x23c2e784648623 0x3f9c19e4383890a 0x116e2cc821306ba 0xb4a1bec66306f9)) (q (w 0x17241b142d38402 0x10ee208843a86c7 0x5f2142c5d10509 0x144603d829d1202) (w 0xa4c296c9ab0455 0x51c20b81ea8a6f 0x12bc4f98ad709b2 0x159648e8c908a7b))) (q (q (w 0x15ae6628bed1575 0x147c3978d4f0a05 0x49c3e9457b8cba 0x165e1de8bd88b1f) (w 0x26922cfcf8906e9 0x25cc3e445af8cc2 0x13ac28385190a06 0x36a469187ae8bcf)) (q (w 0x45e08b815c8bf7 0x1eaa0aec82d09dd 0x3fc42a460381fe 0xd4443d46078f5a) (w 0x19043d146098f4a 0x200462587ea8c3f 0x1fba311c7f10fd2 0x35c40bc462d9dbe)))) (q (q (q (w 0x35c44af4179832a 0x5f20bcc19502f2 0x2c522bace810aea 0x1342214633845e) (w 0x18d635f8d588887 0x18e676a82751645 0x1de2354c3990985 0x1af63f587fb055e)) (q (w 0x1aa444246238c46 0x1f241d2887c8d8b 0x18bc1e246cf93d6 0x1b467d888a2878b) (w 0x38e2375c2bb0f71 0xa743c446ed8cc6 0x1cbe0df83468de3 0x2c023dccfc70bb1))) (q (q (w 0x33a41c147d18732 0x203a242cd5b090a 0x2f72401c14b028e 0x2a2408c4c714f6) (w 0x172c2058a430bc2 0x280c6d183d28153 0x17863b8876d0dfa 0x2a12326c64d0ce9)) (q (w 0xbea3b6c5351552 0x194430c42fb81be 0x20fe0028666905b 0x91c14e8d7b145d) (w 0x13dc678822b0ef2 0x57c55d84f780ea 0x1fac3fb84db0ff2 0x21e603887e9003e))))) (q (q (q (q (w 0x1fac3f486cf09ed 0x1fe400f807102be 0x13dc27089b089ef 0x29cc0028c5b130a) (w 0x29ec23344f78fee 0x22be3fb85cf0822 0x13de45784df09ed 0x1fdc27b8de70009)) (q (w 0x1efc4248ad289ef 0x172440848af8fd6 0x262c37b48b98b22 0x22e43fd8849126a) (w 0x7c3f583a50a0e 0x26144008c5b0f7e 0xd4445748b98fee 0x1dc437e87eb0f36))) (q (q (w 0x7c3f583a5184a 0x22be3ff88010f7e 0x22bc3fe88790009 0x7c3f583a51172) (w 0x26144008a730a0e 0x1fde3fb8c5b0f7e 0x13de3fb84f71b1d 0x1ca3fbc64310a5)) (q (w 0x2202018c2c90062 0x2a5a039c7cf072e 0x220a3fec01f0786 0x1ff243cc7ad0686) (w 0x3640b647fd862e 0x22e67a18854915f 0x2d7a465cc8b10a9 0xcde19b80f90682)))) (q (q (q (w 0x1cd246bc29f0bb5 0x198c1c5838d05d2 0x362422a80cc85d3 0x6545df83fa8e6b) (w 0xa04194885687f7 0x25e436c801f14c6 0x66c35c86bb110a 0x1fcc150807b1eda)) (q (w 0x323c46788c90fa6 0x33e447648ef815a 0x2b7435b84750e3e 0x23d603d811f1eda) (w 0x20043fd8b4917f1 0x23d605688f51cbe 0xa040bf81290d4d 0x1b7435f803900b6))) (q (q (w 0x16cc2d880af15ba 0xa845fc807b0e52 0x1f7c3e687c10a82 0x23d43ec89150f7e) (w 0xe60568c8f11de 0x16e1cb8a3b0ebd 0x1eec44783451709 0x4a61658f70815f)) (q (w 0x75e1ec894103ad 0x1e643d781b50f4d 0x16c60d687d2868b 0x9d618982751d29) (w 0x2a32064c41b0191 0x190c427441b98b6 0x22046a58a8e8b67 0xa1c10382550d4f)))))) (q (q (q (q (q (w 0x12c0f380a717d6 0x13ac2f985b30702 0x1a9c68d41e78326 0xbb411883870626) (w 0x4440588207014e 0x16ce31f888e8627 0xc4e49e83131379 0x24f41898be91379)) (q (w 0x14a40b943138222 0x130454780f517ae 0x203c5bf8d6d1a6e 0xde40fd82691aa2) (w 0x20745a382ed05c6 0x79c44186651432 0x63444683130096 0x221c088893d0162))) (q (q (w 0x36241178e9083cf 0x173c55e426991fa 0xc4e09884f285c7 0xde6445875914dd) (w 0x2112353c10d03a1 0x1ec00d475f8b9e 0x1ec3fd47c1853a 0x164417147df8f22)) (q (w 0x1d7c7e9820685c7 0x2e5c21d84b6908b 0x12de3af821d000e 0x240a171c2e3108a) (w 0x28c2422cbdb11f6 0x1c2c948878046 0x223614f8ada8b27 0xcea477c1131515)))) (q (q (q (w 0x63c42448f5951e 0x24060fe8a8291f7 0x24562c1823f1c09 0x365a48cc63f0fb9) (w 0x3f41a949419ee6 0x24ec34d86e70c7e 0x33c17e81f30d82 0x218c76e867081fb)) (q (w 0x1a4434c834b060a 0x214440388590732 0xc1615182a90526 0x2b2c03a895710a5) (w 0x216c42c824901fa 0xaa407c8851100e 0x3ec3d142a38546 0x5f403b8079060a))) (q (q (w 0x1ba435186f50ece 0xe6415183750dde 0x1a541a6810480ef 0xdcc03c80cf01fa) (w 0x91435b86e902fa 0xf5c62c86f50492 0x201c42c839900ee 0x216c4ab407790a2)) (q (w 0x1adc0be885300ea 0x217a03cc0f90dea 0x2f7c1ea82af00ee 0x348203bc39900f2) (w 0x17cc74e859105a6 0x1e432386c680f3 0x3f633483410b9a 0x202410d8b7f0515))))) (q (q (q (q (w 0x215433084af06b6 0x19cc2d0850709e6 0x3f4431864b0ce2 0x6417080c701a6) (w 0x217c36f85cd00f2 0xabc1a086990d82 0x91417e82930552 0xdcc5ef83d50482)) (q (w 0x27544d486f506ea 0x5ec35c86b712f2 0x19a442c880700ee 0x1de1cc85110456) (w 0x1dc357816902f5 0x4243a340778732 0x5346554079821e 0x34e56b853d028e))) (q (q (w 0x329431e875b0719 0x3f625786610a02 0x1984282843d1161 0x34c03c814b095e) (w 0x190c00c864111b6 0x2c7c00c41058642 0x4d4040818a82d3 0x86e04789568317)) (q (w 0x190c122cc5d0031 0x236c4ab88b08493 0x211c213428b8c82 0x30746628cb11bb2) (w 0x1e4458810f0b9e 0xa2e32083210516 0x1e40288a711161 0x1904151c18f0322)))) (q (q (q (w 0xb4e32088b08553 0xdbc3ee81c1015d 0x1cdc27886930b52 0x1ca438f86fd0e26) (w 0x119c217846b0a9a 0x3ddc169841114e2 0x654145855911ca 0x17243bd80590552)) (q (w 0x41419086430032 0x92443d40af8c82 0x3be2057c641015e 0x21ec37a86f7024e) (w 0x38cc62e8ad3074a 0x70c44784231e6a 0x65405789c90392 0x17243bd8f8b0552))) (q (q (w 0x4147bb86430032 0x2be32088e50642 0x196c124ca291161 0x3cd43ca8cc71f16) (w 0x70c0e3888f0846 0x3ddc32180190392 0x23ac4728321020a 0x922154c641015e)) (q (w 0x6432d82498c82 0x20ec53842d38c86 0x3ddc75e899b0e3e 0xbf632088e50642) (w 0x108c581866310f5 0x1e540e2888f0492 0x3e2c02c85ad05fa 0xaa44e487bb05a6))))))) (q (q (q (q (q (q (w 0x190c00c8321032a 0xa2c2ac88e5020a 0xa8c32080af11d6 0x31943a340af8c82) (w 0x22c404d809500f2 0x190c00c8079815e 0x1e43ff41058c82 0x1e632180190c82)) (q (w 0x4a124c4e111c5 0x4240878cbf0372 0xb2c30983768517 0x6ec5fa42a38b22) (w 0x112445982a31102 0x1eac5d388111146 0x13842e488a9114a 0x164414984dd09c6))) (q (q (w 0x20946688bd68547 0xb4e39a8bd68553 0x6415482a31152 0x41608282a38c86) (w 0xb4e2e48df705a5 0xbf67168e2911f9 0x3e2c7bb813100ed 0x64190865b0cc2)) (q (w 0x2722182c1a50c86 0x140454485070a96 0x4c44b28f77157e 0x2f7c03b86fb023a) (w 0x69432088db0642 0x3e7c7c54077860a 0xafc3ca888f00ee 0x190c00c83210582)))) (q (q (q (w 0x41432082a30ffe 0x389c5e040778526 0x32cc0ca89770fae 0xb3c3ca807b0cf6) (w 0x3ddc1928131138e 0x2ad432d86611f16 0xdb4190822b147a 0xa4c46d81050ffe)) (q (w 0xa8c321801911ca 0x16d403b407b8c82 0x190c00c88e500f6 0x6203bc6410546) (w 0x1794380407b9f3e 0x17242088c1d1982 0xa8c19080771162 0xe6435740778c82))) (q (q (w 0xcac193894c860b 0xcae1cc83051206 0x6545e080f11391 0x190446d87ff0642) (w 0x190415188b081e3 0x3e476589c88697 0x119c4ab846b0906 0x236c08287ff0b92)) (q (w 0xc8420886410546 0x2e6c2aa8bc086a7 0x1adc38f8d151392 0x236c1a98075125a) (w 0x19043ff83211eee 0x414151807701e2 0xdbe3ab840886a7 0xd2c1a9877b1f15))))) (q (q (q (q (w 0xa8c2e486430032 0x14cc280434b8642 0xd2c33084af1956 0xdb432180190642) (w 0x23e460185ea8697 0x13642568ad10ae2 0x14042e480dd15aa 0xd4e33084af09fa)) (q (w 0x2b4447c8c030bd9 0xdde33084fd095a 0x2724224c97715e9 0x221c5fd846b090e) (w 0x105c26c80f906ee 0x4741a9874716fe 0x1984257850106b6 0x236c3ff85c90642))) (q (q (w 0xd4e32180190c82 0x25dc556805912d9 0x120c24385df1392 0x1ffc190846b1486) (w 0x4c45cd864111b6 0x1dc1a583531eee 0x41432082a30ffe 0x2e642f540598642)) (q (w 0x121c224437788c6 0xd544e4837708d6 0x104457380f900b2 0xd4c7bb81310b92) (w 0x1ffc19080770696 0x22c408286410546 0x272202cc2a30c82 0x22c45cd84831a2a)))) (q (q (q (w 0x3ddc32086b70e3e 0x41403b834b06a6 0x6402c865b1f16 0x16615183210c86) (w 0x5ea1bbc0ff0f75 0xd4c7bb813100b2 0x1ffc03b834b06ee 0x190419082a3020a)) (q (w 0x16608282a301e2 0x3c6151810501e1 0x119c217807508e5 0x22c42088a430422) (w 0x16425084a901e2 0xc841a583531eee 0x1ffc2e486430032 0x190415188db020a))) (q (q (w 0x1e34002405980ee 0xf8a082ca7b01e3 0x16602c80770b92 0x1daa03bc4b305d5) (w 0x196c13986150966 0x3fc48142eb8c4e 0xd4e0848ae68697 0x27c2b5860b03d6)) (q (w 0x246c347809b012a 0x11262088cd10b9e 0x13f6084810f1029 0x126c22f89890b85) (w 0x13f4040804117ae 0x196c330883f0886 0x2cf227ec18709c2 0x2afc07a8981000a)))))) (q (q (q (q (q (w 0x2f5c315865503d6 0x13f430b8ca512b6 0x13740c381891292 0x13f6084810f09a6) (w 0x22ca282cced1301 0x152c39089a91632 0x91c3424555940a 0x2afc2aa45a19156)) (q (w 0x195428281c10306 0xbd430b895b0c3a 0x2f5c2b781eb0c26 0x134c270868f194a) (w 0x112427e8109021e 0x1640bb807909ba 0xc84321801906da 0x14162d0822a8307))) (q (q (w 0x238c2a7871f0e6e 0x15cc02282908b6b 0x178c10086130b86 0x7ac5eb85b5041e) (w 0x42408784d50ab2 0x198441f868d09fa 0x126c0c1865b06da 0x137422484e100b2)) (q (w 0x190c00c817700f2 0x20b42c045b58642 0x8ac2ee859e8bbf 0xf9414882930722) (w 0x166432b85730852 0x17a2b9c36d0b16 0x184c2c38d9701e6 0x1c8c3528a030ae6)))) (q (q (q (w 0x13c2a5846b0e52 0x63c5028a95023a 0x2f5c0e28af900c2 0x138430081eb0b6a) (w 0x42408784d509c6 0x1e426e844909fa 0xc841b6805902ee 0x60c330865b0d1a)) (q (w 0x1f62027c6430032 0x1ee447688bd0eca 0x1ca439186a51406 0xaf476388e30a9e) (w 0xb7424782f50526 0x177c2c585990cae 0x19840278581043e 0x19040c1868d0cb6))) (q (q (w 0x1124270805906da 0x640bb807909ba 0x43c26a84d30c86 0x1862027c3210212) (w 0x8142b3856d05ea 0xc842698109009e 0x13e1b686430032 0x1a342c48bed03c9)) (q (w 0xbd430c861509a2 0x6340c881350266 0x38c30c405f8382 0x64402481570966) (w 0x18c47e74061831a 0x281402c80f39166 0x30b44e181f68307 0x87a247c18517da))))) (q (q (q (q (w 0x64c5ab81570bc6 0x16242cc8e2d091e 0xbd430a868d0b02 0x17c03084b309a2) (w 0x26a40c1448f81a6 0x34c270854f0e42 0x22a4247827300be 0xdb402784dd0892)) (q (w 0x640bb80790642 0x1840e288e30c86 0x34c270836d00be 0x1e426e84491152) (w 0x64027805902ee 0x126a02fc3210c86 0x58c2e1845f016e 0xf941f48443077e))) (q (q (w 0x15540e0818d0322 0x17c30e86270caa 0x34c0028bd709c2 0x112402780591152) (w 0xc840bb807909ba 0x117a02fc6430032 0x117a0b1c4431862 0x64c036815700a2)) (q (w 0x196c2cb406d82c6 0x71424d806d0b86 0x18ac763807700c2 0x2f5c002805f0402) (w 0x1641b688a901a6 0x1e426e844909c2 0x190c00c804f02ee 0x182c347405f8642)))) (q (q (q (w 0x1862b8856f09b2 0x37bc1158da51155 0x1b639b836d0b56 0x1c844d48a0501e5) (w 0x29203bca050a96 0x2cfc0c68191026a 0x105c03b81c1133e 0x182c30084d91b2e)) (q (w 0x112427080590cb6 0x1842b3853d09ba 0x5dc03c804f00be 0x1de19086430032) (w 0x3ce0e0806b1535 0x55e38f87370b41 0x18e40798a050a96 0x12cc30280f51b2e))) (q (q (w 0x1a3c115857909b2 0x1843098077134a 0x159c29e8bd7000a 0x1124027805f0ab2) (w 0x138402c86430032 0xc840bb807909ba 0xdcc0938798809f 0xf5419188790686)) (q (w 0x27ac39486fd0d4a 0x17e50288810a96 0x10d414f89bb1145 0x26941158a4b124a) (w 0x138402c805f0cb6 0x13c190817700f2 0xd4a030c6430032 0x26c04a81eb0966))))))))) (q (q (q (q (q (q (q (q (w 0x7aa03bc5671576 0x2afc08781090296 0x159c33084af01a6 0xbd43b5849281a7) (w 0x8ac1c8833081e7 0x18ac07a89a502e6 0x1644ad86170c3a 0x3cc269804f09c2)) (q (w 0x43c0f58065026a 0x34c03080050212 0x137403b856717ae 0x190c00c817700f2) (w 0x1412079c32106da 0x3d40b983cb14a6 0xa34282416386da 0x8042e182db008a))) (q (q (w 0x1c7c39b816303fa 0x126c47181870a9e 0x1a3432d8af91686 0x7ac032813501e6) (w 0x138402c810f0212 0x140308559009e 0x1dc2b38bd701a6 0xc840bb807909ba)) (q (w 0x1c7a022c6430032 0x110c2a7845f00da 0x64c16b849b11c6 0x19409a89c315f2) (w 0x136420b857d03d6 0x138402c868d0c16 0x140308559009e 0x1dc2b38bd701a6)))) (q (q (q (w 0xc840bb807909ba 0x1b602286430032 0x16447181570a9d 0x55e0df818a81e7) (w 0x280c6d285db11c1 0x1c7c39185ab0e6e 0x1d64079854f1646 0x270c115815711c6)) (q (w 0x13c2708059026a 0x34c00280610ab2 0x137403b856717ae 0x64190817700f2) (w 0x153a0abc0450c86 0x21c47187591e3e 0x85432c823d005e 0x38a41c8822b0b32))) (q (q (w 0x3b541e289a50b56 0x138402c8b230c72 0x34c0028061009e 0x137403b856717ae) (w 0x1814036817700f2 0x55c0f5841709b2 0x190c00c8321008a 0x3cc0df8b66805f)) (q (w 0x7ac01789a50456 0x1842ac84e100da 0x137403b8157008a 0x1e42b38bd701a6) (w 0xc84321801902ee 0x138413b80f2805f 0x34c03081330ab2 0x137403b856717ae))))) (q (q (q (q (w 0x114017817700f2 0x1b632180190642 0x1bf450183d51cf1 0x1d642a787290e46) (w 0xd040b681bf11c6 0x16ac22e839101b2 0x2c8c76a895b0cfa 0x138402c806d0cb6)) (q (w 0x1840998005009e 0x1dc2b38bd701a6 0x15c40bb807909ba 0x11401784b309b2) (w 0x18632180190642 0x1eac4408a910f0d 0x153c39486fd115a 0x8ac51a808d11c6))) (q (q (w 0x13642be857900c2 0x1140ab802f0966 0xdb4321801900ee 0x1e426e84e100b2) (w 0x1e5a017c04f02ee 0x2f6c1ec88ed055e 0x1ed462a8774808b 0x1141a187b70f7a)) (q (w 0x4cc02f404580b2 0x13c27081931502 0x5dc03c802f04e6 0x64259810915ce) (w 0x11444040618c86 0x238c2a787290dfa 0x2b9c030808d00db 0x64259810904e6)))) (q (q (q (w 0x1e427080590c86 0x186017804f02ee 0x2aea036c05900d9 0x3b52046ccd1013e) (w 0x267403640d385d6 0x23400280d300be 0x644b380611956 0x1374270836d0c86)) (q (w 0x13c190817700f2 0x169c4074061805e 0x1c9c38286f30e9e 0x135450e806d92fe) (w 0x6fc57c87c5043e 0x4cc457861a81b3 0x2f5c03680690966 0x1a3457c87c503fe))) (q (q (w 0x1402f81bf01b2 0x138402c86430032 0x13c190817700f2 0x17e030822b005e) (w 0x51c00681091bd1 0x36633084af1956 0x3ce66885cf0ad5 0x3cc00280d300bd)) (q (w 0xbc06c84dd00c2 0x641b6817700f2 0x222202fc3210c86 0x280c022889106f2) (w 0x153c39487230dfa 0x14069805f11c6 0x18411580d901e6 0x190c00c804f005e)))))) (q (q (q (q (q (w 0x1374270805906da 0xbe190817700f2 0xbc26e80f31149 0xc840bb807909c2) (w 0x11404688a4808b 0x5dc03c84e109ba 0x1dec4674045805e 0x137403b88a4809f)) (q (w 0x13843218019008a 0xbe017817700f2 0x1162088cd106dd 0x4202fc1c119d9) (w 0x96a030c3bb077e 0x311c1ed40d98ba2 0x7045ab415790c6 0x58e08781910326))) (q (q (w 0x12620c1c1c11a79 0x81c2128bf108c2 0x93405184bf0cc6 0x38c405180b506d2) (w 0x348422a824d16d6 0x173400f85e90bde 0x3a7433189a48147 0x19a40518591003e)) (q (w 0x2dac11f8d0e8147 0x17346fb83e91526 0x14bc0338dca816b 0x155c5a28d7d0eda) (w 0x26c0b140678a6a 0x62e14983e2830f 0x268a051c2bf0145 0x14c10541ff8616)))) (q (q (q (w 0x197c6ee420b873a 0x87e10c8be8842b 0x79a12dc01f06cd 0x22020f3c01f1a4a) (w 0x20d410c82071982 0x57c4074277803e 0x7c41a809d012e 0xb9c37542eb84ee)) (q (w 0x220217ace151656 0x2202175c01f05d6 0xb6c11d89e50822 0xbac14789e904ca) (w 0x7c41a85d10432 0x27a452788808617 0x7c41a82eb0647 0xaec68d82e702ca))) (q (q (w 0x27a414782650616 0x20d42e8821905d6 0xc8a15dc01f04ee 0x24544d18b970106) (w 0xb9c70a83570432 0xacc15c8d1b04ee 0x7c41a82c10ba2 0xbc40b240838576)) (q (w 0xa246e28335101e 0x174413b82bb0106 0x20e00f88350432 0xf2a13bc5cf19b5) (w 0x89c1c642b39e22 0x169421782410a06 0x89e33285ad15b2 0x3d1215cc4e10bfd))))) (q (q (q (q (w 0x8ac3cd877507f6 0x164c6738565096e 0x57c3d387a50f3e 0x1ed43d9801f00e2) (w 0x187c3d687ab0b9e 0x10dc22682b90032 0x1eec54489830872 0x1ecc3d582d909c2)) (q (w 0x17244e742b989b6 0x17b437e8b4c8577 0x49c27885ab0e36 0xb9e1cc85131676) (w 0x19c437c86491e6d 0xc2e51a822a85d7 0x3482191c37b0d11 0x173415f8f531a16))) (q (q (w 0xffc0544331803e 0x74e15f81d28153 0x58216ec2dd1c29 0x1eaa0b0c9a50cc6) (w 0x1094539435394e2 0xf5c2f082ea86df 0xdbe1b7800485d7 0x26b21bcc2c10cf1)) (q (w 0x1e7a1bdc5090a16 0xe7657c87c51a7a 0xf441a28b5d032a 0x621a2c55d0f5e) (w 0x3ee473b43bf9952 0xf4634689988797 0x1e7c040830706a5 0x23c3d543078f8a)))) (q (q (q (w 0x36a418381090322 0x1032183c7af032a 0x198c00c43538a3e 0xf8e07f82b887b7) (w 0x16441b18613040d 0x120c23243fb803e 0x1dec00c43ff8b96 0x196c3178f7c881b)) (q (w 0x110e4ad8018886b 0x3d4a224c0051645 0x150a05ac3e7016a 0x12147768405080e) (w 0x1d1c028831a880b 0x101e3568ad50822 0x160423385e5084d 0x2bc08a8956884f))) (q (q (w 0x3404b89e910c6 0x1d1a057c8db000e 0x2bc74e86ad100a 0x8645f5874688bf) (w 0x2bc22f89e9013a 0x2fac74e40af880e 0x1d1c05782870dda 0x2be4588097013a)) (q (w 0x3f3a1a9c53106a5 0x130c3d544079412 0x11861a287a688bf 0x2df2232c1b90f3d) (w 0x1de2242c26f04da 0x6943cd448f95ca 0xdca247c48f036e 0x2c42249c1310732))))))) (q (q (q (q (q (q (w 0x3dda24dc43d0a4a 0x3ac7c58a450a26 0x25446c987c7109a 0x20f463b8809086a) (w 0x1dfc08e810f059e 0x3abc0e48a9f129e 0x7c4e480791362 0xd7c6b54205840a)) (q (w 0x12be2578018896f 0x6217cc5f305f1 0x18ac00c44bf8cc2 0x13f6317801889e3) (w 0x62282c6150031 0x17cc103450b8c2e 0x14be3088018840f 0x62298c60d0031))) (q (q (w 0x181400c453d8c02 0xbde2f982f68aab 0x622aec65b0031 0x12a400c45658c4e) (w 0x12d625a80188953 0x199a259c4b30031 0xbbc00c456d8be6 0x15c6314801885df)) (q (w 0x62179c2f30031 0x29b400c42f185e2 0x15e62f98a0e8ae7 0x622becb270031) (w 0x2c8c00c459795c2 0x168654e80188b3f 0x6213ec27d0031 0x27dc00c45b59726)))) (q (q (q (w 0x17762f98bd08b87 0x622f0cc050031 0x27c400c45e39722 0x17ae65580188bcb) (w 0x622f6c5f3179d 0x31ec00c45ff97ee 0x181668e80188c03 0x62305c9cd0031)) (q (w 0x27ec00c460d94c2 0x18566b180188c23 0x2c7230bcb950031 0x19f400c46198be6) (w 0x187e55380188c37 0x62313ce750031 0x2b5c00c46299366 0x18be76a80188c57))) (q (q (w 0x3da2318cd9b0031 0x17cc7a4463d8be6 0x12f625e80188c93 0xe0216ac2d50031) (w 0x17cc11943818be6 0x10ee21d80188467 0x1b522afc55f0031 0xdf400c464b8be6)) (q (w 0x14ce299801886fb 0x6232dc5f31d39 0x23fc00c4005800a 0x12b625680188cc3) (w 0x62262c4c50031 0xf0400c43a98752 0x48609080188783 0x3bc220ec41d0031))))) (q (q (q (q (w 0x2a8400c46638be6 0x156e2f9855a8ccf 0x62334c5f317cd 0x184c00c427384e6) (w 0x1c603880188c27 0x62339c8d10031 0x17cc61a45af8b5e 0x15ee2f9857a8cf3)) (q (w 0x2eda058c0b10031 0x17cc49f467b8be6 0x88611080188cfb 0x3fea031c0630031) (w 0x57c00c46938be6 0x18e631c801882bf 0x6217dc5f305f5 0xf1400c442b8856))) (q (q (w 0xba61748018878b 0x62082c1050031 0x3c400c40d381a6 0x177e2ef801881e3) (w 0x6203bc0770031 0x13c00c4695974e 0x1ab63b18018809f 0x6207ec0fd0031)) (q (w 0x154400c46af9c02 0xbd617a80188aa3 0x62360cfd30031 0x17cc1e8436f86de) (w 0x17ce76d801887a3 0x6221ac4350031 0x81400c44498892 0x81649488768033)))) (q (q (q (w 0xa8e151824510dd 0x2cec0ca8d3d0fa5 0xf6c578886f005e 0x17444d2840d009e) (w 0x27c4ab46c78546 0x58e04c81628dab 0x2ed236fc1c11c0d 0x243478271005a)) (q (w 0xb62e88099021e 0x2d62e682bf0169 0xafc6fb82cb1c3d 0x7ec50a42718b9a) (w 0x109404f849883f7 0x17a4198845511aa 0x7140e48df70bde 0x9c44e581fb016a))) (q (q (w 0x196a198c2bf0b9a 0x7ec1e083310b22 0x37dc00f82711396 0x7ee10a85cd057e) (w 0x1fda10ac3db1349 0x2802138c215003e 0x258475781c50822 0x7ec138809f0ba6)) (q (w 0x5242e0881483f7 0x7ee01681fb028a 0xe241e7856500f1 0x4841ed850518ee) (w 0x7ac09b81fb02ee 0x7dc0fc81e90042 0x4860a28149005a 0x4dc0fd8839079d)))))) (q (q (q (q (q (w 0x52401681f703f2 0x270431e4271828a 0x207c3468caf0312 0xb40fb81f503f2) (w 0x48609081450292 0x7a409082710711 0x52401681450042 0x4862578a168043)) (q (w 0x132c0b3831901ed 0xbcc30084b301d2 0x2022074c1091976 0x258c0c940f79a8a) (w 0x42410f81090042 0xb6016816101ee 0x26a43698a6510bd 0xf5c28686f702ae))) (q (q (w 0x217442a886510ae 0x1b2c0ca8161109e 0x12540fd865f07b6 0x377c14986650042) (w 0x55e01689a50d1a 0x1f1c4b884e110c5 0x190c427885510ca 0x1b2c0ca815718e2)) (q (w 0x19940fd865f07b6 0x8424a8ddf0526 0xb404989a50d1a 0x240442388528127) (w 0x21941d287c715f2 0x377c32f81fb109e 0x26941ed82070d1a 0x125404983911a22)))) (q (q (q (w 0xb4129800d0042 0x864d283db0c86 0x49c289839f1de9 0x24e09a89c2805b) (w 0x35e06b815902e1 0x15720abc3f70bb5 0x11c415541598c86 0x6262df8dae82cf)) (q (w 0x16320fdc1bb0689 0x56442942718f8a 0x33046cf84d5067a 0x81c34685830b12) (w 0x260c42941598aba 0x2f5c18cc44d0557 0xcc632d885b14f6 0x2dd440486b310a9))) (q (q (w 0x17dc38989f5066a 0xabc5d2871f0efe 0x311428c8cf90526 0x174441c8865074a) (w 0x1f9c2fd83310f8e 0x196c27088570042 0xe9428c86d2866b 0xd1441c8864868b)) (q (w 0x17ec3e3833510be 0x138442b80210fce 0x1bc33443358cb6 0xebc5438be51c6e) (w 0x6040ea406f8cbe 0x232a0c0c4b706be 0x16ec146866500ea 0x604631824d0562))))) (q (q (q (q (w 0x174430c86bf190a 0x1bc4328cf90e52 0xcc43e38335109e 0x215c01087e70bf6) (w 0x214a0c0c65b09c2 0x137410381d581e6 0x9a20c0c65b0302 0x219432d82070b72)) (q (w 0x4744c68852851b 0xa7c62f8c9d10aa 0xe5c0da828d10be 0x361c432884d0f8e) (w 0x196a146c22b0302 0xcd642b833189c2 0x30c42a428d851a 0x2b7a1c4c7c70a1e))) (q (q (w 0x214a08bc11f022e 0x45c3f383a5811a 0x1bf435f86b507aa 0x1e8c1c4854b0e52) (w 0x21343e38397036a 0xa3419a84030302 0x2f5c32d411790ca 0x494125428d90b6)) (q (w 0xdcc14f82a514ca 0x217c35289a906e2 0x1ca439086210bf2 0x33e45d28229068a) (w 0x146455c8c451882 0x1f1c1cb8859036a 0xa3408b8181109a 0x30c0ea4117866a)))) (q (q (q (w 0xe7c6fd40c3840e 0x21340618865024b 0xcc442b81af0302 0x217432d84dd0f8e) (w 0x1cd415f83628187 0x370c68741d58ca6 0x367c2cc828501aa 0x2aec2e780f305f6)) (q (w 0x2b9c4328411183a 0x9ac2508b3110a6 0x75442f80c310aa 0x6bc0c0884d040e) (w 0x2f5c3e3833110ae 0x213c32d84dd10b6 0x1e8a061c7a3022e 0x313c42740d59ad2))) (q (q (w 0x102422b8b42822f 0x22fc2ab84db0303 0x7560e181390a42 0x36c07a830f0715) (w 0x1994061814302de 0x11445eb416f8982 0xec4439816d1882 0x38fc6ce84c102de)) (q (w 0x5b6061814310b6 0x5b429284e30cb5 0x2df20b6c0c310b6 0x14e425c8be508ba) (w 0x196c1dc8bd709ba 0x20220b7c0c310b6 0x5d4103806512ce 0xaaa125c0ef063a)))))))) (q (q (q (q (q (q (w 0x9ae0ba845108ae 0x3a1442f86c910b9 0x8ac125826b062a 0x201c42c877f0f82) (w 0x12dc427886510a2 0x5ec37f88088497 0x1a40b8811d027e 0x30c077867d0496)) (q (w 0x1c8c50187290d7e 0x219432d8bd71a2a 0xcc442b816d10aa 0x260c3fb424b90b6) (w 0x92c5be845108ae 0x137442d8bd70186 0x1e8c0d1816f0cb6 0x217a125c33110ae))) (q (q (w 0x19d442786d31c76 0x196c2868391075a 0x9ae68a87211352 0x9ac1258a7b0631) (w 0x5bc432865b17ae 0x5b442a87a30346 0xcc442b80c310b6 0x2be4404416d8fce)) (q (w 0x1f1c0b7c7c50306 0x6bc3f3884f0efe 0x6540d181bb0372 0x60c4ca88568307) (w 0x2a220c1c85b0f46 0x6bc4278857159a 0x60c42d87c7035a 0x11742e2424b8f46)))) (q (q (q (w 0xc5c18a868b02ea 0x2bec5e58b8b1266 0x9f2135c3c31f46 0x215c2168eeb0662) (w 0x216c135884f0376 0x92c3d18183032a 0x1db476c83e684d7 0x215c4278b450786)) (q (w 0x9ac3f381a30342 0x65442d87a30496 0x378c3bf424b8306 0x19543fe426b8496) (w 0x6e442b83c31db2 0x1dfc0c181950f46 0xf0c3f28afb0496 0x310c427418384d6))) (q (q (w 0x60e125877f0306 0x60c3e381ab0f45 0x1e8a0c1c24b0efe 0x215a125c7e7032e) (w 0x136c216426b989a 0x216c3d181af10ae 0x92c3e380d50f8e 0x9ac3e341af8f8e)) (q (w 0x1014198800484d7 0x6bc0c181950a3a 0x216c273427d84d6 0xdba142c27d04d6) (w 0x216c2a18b2d0c7e 0x9f413581af0306 0xaae0ca828510c6 0x29cc28d84910061))))) (q (q (q (q (w 0xc420282aa8063 0x2a4c142836906ce 0x60c0ca885b07d2 0xc613e826b035e) (w 0x2cb405b865b0031 0x6bc0c181950a86 0x2b413581770a8e 0xaf4418893304fa)) (q (w 0x6bc42d8de70062 0x35413584e104d6 0x45c3e3824b0f8e 0x38c28540198f8e) (w 0x2b642d883c8063 0x9dc42940b78032 0x3204118823f01ab 0x213c0ca87e507d2))) (q (q (w 0x1dfc0cf87e7036e 0x35208bc0190f46 0x2a5c61d8c81045e 0x45c3988019032a) (w 0x2dc3bf81b7109e 0x139421040b78f46 0x2de00c8195016e 0x1f9c0dc816f0efd)) (q (w 0x6ec42781950346 0x1e8c05b80d590ae 0x35400c40b78032 0xc5419940d58f46) (w 0x65442d83bb1c16 0x2de06a80b70032 0x213c0db883d0efd 0x1e8c00c885b016e)))) (q (q (q (w 0x2b406a40b781aa 0x2dc3f3819f0efe 0x379200cc0190f46 0x193a05bce27039e) (w 0x219427685a30cd6 0x2d8c38d873f0ec2 0x15642aa87c10b16 0x2fb41ed88310b0e)) (q (w 0x2024426809d004a 0x216425084b308e6 0x173c00c8851100e 0x2e6c42f40d580ea) (w 0x3e44f78293055e 0x10e442a80d509b2 0x21743f3842f0dca 0x11dc03a841b1306))) (q (q (w 0x389c26f84db1576 0x2dc42784231512 0x6442d865b0822 0x2b643180ad0efe) (w 0x3e4a06ac4e110a6 0x6ec230411780b2 0x6be2c788b482df 0x8fe3ee81271181)) (q (w 0x92e2fd8da90fe5 0x60e00f86430305 0x203a135c35f1d29 0x9de69e8af90f8a) (w 0x16c213ec1091941 0x380c44242858376 0x206a142c461050a 0xaae3e280eb13a6)))))) (q (q (q (q (w 0x1a8217dc3bd1d29 0x18aa187cdf5053e 0x17ac1df853301be 0xc8c55f40df897e) (w 0x2a242be851d1806 0x178c1df84af09c2 0x3b342744317897e 0xa418b85e304e6)) (q (w 0x12fc28081510bfe 0x12bc26c885b01be 0x21945838cf88053 0x1f1c08e87e70052) (w 0x646ce85010332 0x12bc26c80f9097e 0x216c06f831710ae 0x12fc55f8bd68053))) (q (q (w 0x214a18cc85b095e 0x640bd80f91516 0x1c7c0a686b70fce 0x4740a885ff0a96) (w 0x12bc00c857d0632 0x170c283885b01be 0x2ecc53c431d897e 0xc742a585270e52)) (q (w 0x5343f3831710ae 0x216c06f84af0032 0xac2c243178a0e 0x216c315862914ee) (w 0x189c07e431d895e 0xbcc18c831d1012 0x3f642d80df077e 0x3f607e811d062d)))) (q (q (q (w 0x5442ff841310a5 0x37c07e85010052 0xa625784bf10b6 0x131407ec43710a5) (w 0x2b4452e877285e7 0x3e425f8501023a 0x6643f385510032 0xbcc5448857095e)) (q (w 0x2a2c568419990b6 0x12bc25f82f30332 0xbce2578b128333 0x2bd4235877310a5) (w 0x1f9c3a080d510ae 0x66417980f9021e 0x47400c80090aa2 0x66625784bf0a02))) (q (q (w 0x107c26480fd0811 0x37407184d90a16 0x140402881991012 0x12bc25f885b098a) (w 0x3e4084871c80a3 0x13e421e862b03d6 0x152c39486bf0052 0x6442d8de710ae)) (q (w 0x1d442980510a0e 0x51c3f340dd8aa2 0x474575817d03d6 0x1d42a880dd0ae6) (w 0x1afc53d80290d56 0x379c42b854b0e52 0x144283801910b6 0xa642985cf10a6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2312459641489936854962547059843086),(1,36271648783038509220282407),(2,121510666289266),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(12,12214255649),(13,71946493676246668789299004826024402958),(14,86447346507248549999083611),(15,1581239),(16,12550791327),(20,120408737988662),(22,940939013525403961419945697309),(23,87415134281760),(24,9224471030622978203762),(26,616553988218233288327626342535),(28,623994323613861535828511416337),(29,1080987064260730976),(30,50475051297868320851886094),(34,1071973273439895694),(39,1071979864938922080),(42,8080610766818475344011),(43,1072111387911702669827462397966),(44,16173719607),(45,19647221536763092773609498),(46,4543774792309250200223153719959688),(47,869282149794168971),(48,8412584596254762442899),(49,1076463127560872050),(51,626470203840308007741984841873),(54,41875550120942832367278529289457623072),(55,626472923628110119741919977587),(56,12550856818),(57,927847086824071227),(59,1022433677538484338),(60,16643448862),(61,16980516978),(65,12281446446),(68,1121499123901980838),(70,116562125512863),(73,788217356501565579),(81,8892339555959957741693),(83,102816686727315),(84,1085492868415037579),(85,1080966727188471920),(86,9150598484287764537398),(87,1116995523670302840),(88,842273745968218226),(90,9298244486775233175712),(91,1026944423991713949),(92,1121521664091676841),(97,100066028052534),(100,136128400686889749762659555718424179056646),(101,1585329197751197713),(102,136905372598448),(104,9298167939323516395550),(105,76473745587108477205397618),(106,123707273224246),(107,4462669911486872350414054800588938),(108,124258102993071),(111,8412733231536348250226),(112,986401580642394259),(114,1013412731167154326),(116,842260551828660338),(117,986376289995858059),(118,12765709902292852555850),(119,8117409665079062012051),(120,121510666305650),(121,1017930077911302318),(123,716152614362857526),(128,117570471175457090184601610),(129,1121502422235349149),(130,125359158411378),(139,1117025211222769719),(144,9224358438433203503218),(145,864778000343892001),(146,37783101309056310470508573),(148,9298244505467333542065),(149,9335038892432046801043),(150,517286689366230118061172669833153459150879),(171,7464223873909382364845528995692578),(172,139105067204774),(174,27808651527870649867649038),(175,113811735601266),(176,12550791223),(177,8043649713131773747335),(178,6752310067930112245898),(179,18777373921608059924054163248659177506),(180,15973703794),(181,453138950417373309717425946650),(182,6899902026671088099382),(183,1008911876157349921),(188,9187487451792253632545),(192,4624934147330646503386982835789978),(193,139101173866529),(195,8043712767375585828999),(196,9335151492319476555933),(197,132507124867121),(205,19647221500728248306376718),(206,436899193714614294),(211,123158188392481),(215,8265123215508995792923),(216,2973983),(217,85771571437601),(232,932332544376094855),(233,4888575760105759737261836163317904),(234,1026944424796741789),(235,792349332072929257728221052976),(240,824246153520504977),(241,23757471843),(242,91819019944070),(243,842273746303631424),(244,98416089710726),(245,124804368777350),(246,299613830707999702000601530415),(247,13578425000094364835885),(248,1121499123834757255),(249,14905419600110310195234),(250,92918531571846),(251,95117554827398),(252,99515601338502),(253,123151812403233),(255,833266548525621398),(257,136905372737709),(258,8855301948774091194429),(259,1859699),(261,8043712770123626799246),(263,136902486646953),(264,8892357580805170086086),(266,12550791282),(269,1026934525165486225),(271,842273747377504403),(272,986386186137419890),(273,4612208489316584226848),(274,136905372598445),(275,7708211984171665776226566818062434),(277,1425454),(278,1121496924475957398),(281,7785363769252576936051),(282,71938761044959085263569035),(287,9150566931048664883227),(290,16174768242),(292,1121528262436192337),(293,123155906789409),(296,1080977173151883311),(298,95669055742090),(299,986401580642582675),(300,50180385222982426264936842372453842978),(301,1116998822876577960),(302,60486364449180741304786930597185806368),(303,76472970648196653763477643),(305,68916852234211894783967389),(307,8855274860648692310059),(308,9187564045975093166254),(309,75263897281652132456759392),(312,67705749572681483053834336),(313,1139547610090717298),(314,8744765601171123798112),(315,7084270387666558787648),(316,71333560175304735051579531),(318,1008893737839968352),(322,123158188490785),(325,5866744738157469376545),(326,112162400788534),(332,828762947421618314),(333,76471457997153916479946886),(337,9187564039370506502199),(340,16712081615),(341,8265127721311874981984),(345,76171514199743421360849076),(348,1843224),(349,16980517083),(357,138554639917225),(361,16712081584),(362,139102516559986),(363,1080969475564880016),(364,1026944424327389391),(366,101167352111155),(367,37783174879836731571675161),(368,11289920813158069854226),(369,136903090692231),(371,40047821101527098401009962182148096029),(372,68915893008025859866706034),(373,309521583996838996413585424416),(375,102816619585650),(376,100617327632498),(378,8892357565410396463218),(379,819754100241612915),(380,837768498751094899),(381,76472823101268960654721120),(382,9187564041573959565480),(383,19647258394225192691089440),(386,86745039536134485736423450),(387,1008892088169013272),(388,36574175444396339576037408),(389,8781487939885433176110),(391,34156139369243294849949728),(392,7018003432872599576236663391862794),(393,12765556771658043711519),(397,932356186829086859),(399,1139543211977072800),(402,37782879758955350617096239),(405,309512515282083773737479692314),(408,15100985459),(411,3712121714298234006444545384112154),(419,824246703410520199),(421,86441553675610017862246425),(425,76473339767748805978095823),(426,1085495068646301872),(428,1292601819041890333),(429,1126020867820241035),(433,9298280541963148509358),(434,136352328261814),(443,1116958681976791063),(444,1085495067438080145),(445,117269494288334069109948482),(446,842273746303672434),(447,986388934379659398),(448,119856365101171),(449,1013423729169129617),(450,4543650983795260045979859840000032),(462,720663362090967064),(466,954863188306026550),(468,6936818045460960821362),(479,124259512238194),(482,9335178522162302787698),(485,75262753524965619476340760),(486,2398324453952106733582),(488,138001998200947),(493,16845856882),(494,9150449852303505703046),(497,123698749366295),(508,2434178864865653355518960026845218),(509,9298280541960933908654),(511,1085491219147604110),(512,138554640179401),(515,114857251103380091947417665),(518,16980492402),(519,9335178530960275210428),(524,8892267494516890919078),(525,8412728721890346262685),(526,6899865994574192230514),(529,136352328237113),(531,614090198910676362088974450830),(532,53198934889708114599313542),(533,76473745596093685287944306),(534,8412728728488221335697),(536,12765628834200420605963),(537,896368328807712184897381171210),(538,1139542660073562226),(541,8855369501119905710194),(544,589325352868681384936845983882),(545,9335178538107167719538),(548,9335174027361251868786),(557,136904365760681),(559,7600351325333154422810),(560,123158187483160),(562,5387070839945555091473),(567,9335178533709792256157),(569,27506087995559712257204238),(572,824246703410618513),(574,6862837375893064073265),(575,8781582533071002132619),(576,1139531116342124698),(578,66498742309037108775616669),(580,1085492869623087313),(582,1085492868750647441),(583,86871082803233),(585,94905288935630121780789279),(586,824254949747802251),(587,101167351988383),(589,68916852337807882366197899),(590,1008923428546789520),(591,1080987069898653840),(594,34458075586179676921987090),(596,14295916658),(598,990912328840626290),(599,14698569842),(601,14161174642),(602,120410684416114),(603,1121502422638174368),(606,1017933924591100018),(607,16846119026),(609,2398346975798534291481),(610,120960977551474),(614,37783396411922745173434400),(615,37782510941167465194053654),(619,9298140900131283918875),(632,136905640812658),(634,116010826260627),(635,1013431425616298014),(637,1117015867118993558),(638,139104664068210),(642,1126034062429274226),(645,1126034061355532402),(648,19647258389713345988214801),(657,1139536064883155144),(662,932341891298746414),(663,124808731189362),(664,138003944464498),(667,932338592024764462),(669,1121502421430042769),(670,138005152817266),(671,932351236409311377),(672,1585329197751205905),(674,4169432588349073522705),(676,190771777732688),(685,6863013051470286495859),(686,16980598898),(687,8412701686545599586418),(689,1059731987518848873676346228762),(690,139104933027954),(693,71939499000298125361856686),(694,1135045109437907059),(696,136905641074802),(697,120410080493682),(698,86446239720617418101612558),(700,136355884990579),(701,76473708702630280034467955),(702,76171551124775459412918386),(703,1013397337870090382),(713,932347389729431687),(715,15973441650),(717,132505111232681),(718,1071980968410489001),(719,1139547610761887858),(720,842273746773524594),(723,20771479611373918284407259527203119136),(727,14698274930),(729,136352327688256),(730,139103389261938),(731,136904768463029),(734,11585037196439035723823),(736,7637740263871517638790),(739,2974043),(747,136905573720233),(750,837770146676269171),(751,75264413939118729667690610),(752,1139547610225008754),(754,990912325082046578),(755,5071144679707741285432487968481338),(758,6863013045421294633075),(760,1085495067303846033),(761,1139547607271809138),(769,113253388902423),(770,76171551124775457600716914),(771,981884780364947479),(772,1116994966531817529),(773,1139547610090455154),(774,1099002566443196530),(775,8412728721340858810515),(776,846779546565165170),(777,1121523863517569138),(778,1139547610761625714),(779,1139534962686836850),(781,1139547610493157490),(783,1121511768487010418),(785,343044507118220237439298888728319677956126),(786,36272091640008663909163026),(789,1026941121899708530),(790,981897980947972123),(791,1139547609687883890),(792,76473745596098084139671666),(793,100617193595030),(794,15975524432610924429343),(795,4612208495364301086752),(796,1139547609687761010),(797,1135043461982617785),(802,213863065600054),(804,16644685939),(805,8781668094868395991155),(806,37782916774041237999403034),(809,139104932995265),(813,16644489331),(816,102816619225202),(817,127556637737075),(819,842273747041992818),(822,71939498968772927969960078),(825,1121528810648805490),(827,34154552733070276633559054),(828,9298280537012527595635),(829,75564763627946491797192819),(830,119860928594035),(831,67707446371344505991725088),(832,616566079062971041391935086764),(833,1117024664956977350),(834,13356577748427033296938),(840,14351864145614343323654),(841,13892894835),(842,16175030386),(843,29319845736432572427624479),(844,14315123789751604543522),(845,14942159955973048975366),(846,1012654900665982928595003260938),(847,15089887040847405711394),(849,3514655),(850,3547451),(851,932345738851205255),(852,37781330205429360616488985),(854,9335079445721159164018),(855,824250001945419890),(856,3514649),(859,3383583),(862,8855301933380122583070),(863,3547423),(864,14698537074),(865,9335178538109181067445),(866,4543735157975533664551676160458777),(867,41376765061883798493374957470695899191),(870,14647165200672710262850),(871,1135009371148263485),(872,1135026966690013277),(873,616566981956874076480680198176),(874,1026934526239301782),(876,3481903),(878,3547439),(879,869290946021531787),(880,6752292045284460085382),(882,1026944424797135051),(884,3383611),(888,8043428983966091583535),(889,80273610948675),(894,3547457),(897,14942313105852063088706),(899,711649014735487006),(900,15052993570294320398402),(901,297140974714950986839901093940),(903,130857454813223),(904,9298280541963283046608),(905,3383643),(906,1292583126337929242),(908,3514715),(914,3023201),(915,1080944184179867760),(918,1585329197751541792),(919,824246153520488583),(922,136905372573872),(923,3383659),(924,13355924648406880313391),(925,32342381650910976496189482),(928,619036518643388704525888225426),(929,702641815480746012),(931,1116972981198831736),(934,9335079442422691348680),(935,80273610948714),(938,101167352160403),(939,1071970524526592142),(940,1080969473349263407),(942,8781663602815117344928),(943,124258706972807),(948,1878069771338743868),(951,136354475810912),(955,8855419042361449373723),(958,136904365957321),(966,121510666305743),(967,85771571175457),(969,7707939638875323974224144726057020),(975,80273610948632),(976,9298244511517264969931),(988,111230473644536201537716272),(992,8782530966338704681682979587874833),(993,1026919683100868776),(994,87971601719431),(1000,37782916774043986778521632),(1002,120410483581133),(1005,1080925487582421023),(1007,8855148803294063091727),(1009,11806208973589243494429),(1019,13825917043),(1025,8080538682834816122944),(1028,819735405792378934),(1030,837749804301860922),(1031,864771402066083904),(1034,113259496685702),(1036,981864992377716826),(1037,1008886590141939808),(1038,9224214307853307166858),(1040,1126015917870137491),(1042,136905372590285),(1043,1080964526017429616),(1044,34156139261156903793066016),(1047,1080943082922844193),(1049,136905372745935),(1054,125359426347153),(1056,74962256325243355343700102),(1057,1071970524325077127),(1058,309512515282083774287235506198),(1060,105563720744993),(1061,44131105699797613446176793),(1072,11142342363015744405542),(1091,1071971074416238727),(1094,34155991763773754454695968),(1102,24294293571),(1116,8043618185727237677083),(1119,1013430875927601309),(1122,100616723611694),(1129,1080962878159519856),(1131,13577312604387119996975),(1135,1059731987518848873124778450970),(1137,1080987069696835665),(1140,309520072249192106574746091552),(1143,115462613950599),(1144,1121521666641600657),(1146,74960485190087913254469782),(1147,109412398870107956040917039),(1149,7084270386017089994785),(1150,136905372745894),(1153,10551947470165694996502),(1154,5801383230797183359292692140400662),(1155,1292568830941724704),(1156,8264979067335235330075),(1157,85222285762590),(1158,3383599),(1159,1585320400517603359),(1160,2892063),(1161,1589849285690908694),(1162,9150666055327558344870),(1163,8855148803293056737310),(1164,136349911769116),(1165,8781677116362912743566),(1166,1026937277300465809),(1167,8412670174545636294795),(1168,113253657468971),(1169,11806425149669892284448),(1170,8855419025868775497821),(1171,2482463),(1173,309512515282083774287235506190),(1174,10551947470165694996494),(1175,86441775180659589822799886),(1176,11142315338119512449038),(1178,11806740428032691372064),(1179,8781587041620981850251),(1180,1013406134097330321),(1182,100615985512590),(1184,76473745668177119258583212),(1186,1364608281359892494),(1187,10551974489564368805902),(1188,7121280982050149761170),(1192,16644489322),(1194,14508844000472858901004302),(1195,125358218330254),(1196,127558516924591),(1198,19647258394216945615552526),(1202,3514721),(1203,15168036999),(1204,1445708812874547232),(1207,619038935314314707081465405579),(1210,16643448856),(1211,123155906691105),(1212,3416379),(1213,72544330759410821551489166),(1217,13960339658),(1219,123158188507169),(1223,3579082717203525926944),(1224,1008893737302753326),(1225,8043712770123626700938),(1227,1071950180943773742),(1229,16644686006),(1231,869290946961080477),(1232,1139516820342284448),(1233,100617260753046),(1234,2048175),(1235,34156139369243293977493518),(1236,3416445),(1243,7708226831593123118503808989888592),(1246,864778549428609088),(1247,87420772114478),(1248,824241204979908742),(1250,932341340804661275),(1251,136352328237120),(1252,136354475720800),(1256,19647258394225192422604814),(1257,120407261962387),(1258,3416411),(1261,132506319249577),(1262,14056981969858187427872),(1263,9224362949183415115915),(1264,589322330480304826479157575814),(1265,4827778054336911403977479103758496),(1268,100617059385486),(1271,19647110820264355939139598),(1276,1080959577744744497),(1280,72544330835976965502140558),(1281,3481969),(1282,1135030266030686301),(1283,1026934525165486219),(1284,1135020366264541245),(1285,120410415939723),(1286,19647110820272602746191886),(1288,71939129979843309844152458),(1293,7084382987553988771984),(1295,113257818366009),(1296,94904624852840169098043423),(1300,2048207),(1302,11142315338119445266446),(1303,19647258394225192691040270),(1306,8781487944834846146698),(1307,1080977169931051089),(1308,95664692748331),(1310,1116994973847191595),(1311,6863008486290155315225),(1313,1085492868750647503),(1314,309519165923766777377276010522),(1315,932333094467453063),(1316,14020088509751603503133),(1318,3481963),(1320,1139548160517701813),(1322,3416427),(1324,52174511276858908223245567086349860904),(1325,1013416029702013078),(1326,7711175889568714145814),(1327,16644686017),(1330,14020088508102268911676),(1332,15101182145),(1333,7600927852063739846801),(1335,13577366650333239574576),(1336,13893189774),(1338,7084252354570109820987),(1339,14094229639),(1340,1026942225169875094),(1341,15302631633),(1343,1139516821147566234),(1348,15302664396),(1351,136352328261805),(1353,106115020226720),(1356,720663361889640587),(1365,1139548160517701693),(1367,1013397337668722827),(1370,2048241),(1371,157786428899360),(1373,125358554341518),(1375,1126020317460406426),(1376,6973675491067398676618),(1379,27808651491856696322809878),(1380,18136064199188913963876366),(1382,1013430876196315281),(1383,1292566082363932698),(1384,9224362949183415107788),(1386,13892804755),(1388,13356005721448725102666),(1389,4169432588351288246304),(1390,3579028655864109285390),(1393,67706967134359789363265632),(1395,14094557334),(1396,589322330480304826479761670288),(1397,1071971074416271499),(1399,3579082731498653351962),(1400,1135039062525976672),(1401,1126002722589589565),(1402,3579028655864109285398),(1403,932333094467485841),(1404,87421711687819),(1406,1121523862846480534),(1407,932332544376094859),(1412,616566981956874076480680189984),(1415,136351925035066),(1426,119860727767244),(1433,136905372827856),(1434,777458686794466667999950790679),(1435,9298244511517264969932),(1436,9335178535360402260172),(1437,4612172457219889520669),(1439,106114483200145),(1440,16980492475),(1441,66498742218955219549765772),(1444,1080950780377014302),(1449,1950076232918024206),(1451,981886983818403975),(1452,13023964301730452537376),(1457,9335178535359059812509),(1462,13577366650333239771216),(1463,626473226929687871399392805064),(1464,8377254202826782809875593961103402),(1465,10551803352778528759833),(1467,67706967192906584519057504),(1470,66498742345067554189582476),(1471,14094033031),(1472,3579082717203458818077),(1473,136354475909320),(1475,14020088509751939129436),(1476,16175087817),(1477,1085473625686147217),(1483,124806851911818),(1485,1085487370924056752),(1486,14094360711),(1493,37783396411922745173442592),(1500,16644833485),(1502,828762947488833683),(1503,8892357587952868163744),(1504,1085492869623152800),(1505,138554640040137),(1507,2398328957001978265617),(1509,869298093987979409),(1510,9335178535360469369037),(1514,136905574121529),(1515,16711975116),(1517,11806479192865622130720),(1519,11806479192865622065184),(1520,1139547610493149365),(1522,1139547609687875765),(1524,842273746773524627),(1525,102816619479187),(1528,1130540411842740422),(1530,37782510941170765541015584),(1532,4169450602747650113553),(1535,16913408201),(1537,1126030213669077197),(1542,544757697290793402271590924428),(1548,819742003734659211),(1550,15571108047),(1557,1071970520297775179),(1559,911199133549191299056666550380),(1566,136354475958472),(1573,309514329630138468605683433504),(1577,14020088505352482938909),(1578,309519165923712737481087778833),(1580,37781330205425513064038426),(1584,1126002723327918234),(1585,819754099772031030),(1591,8892402629996925550791),(1594,1589821252104241226),(1596,1013430876330262673),(1598,869295894964723857),(1601,106114617524393),(1608,1071971074416189575),(1609,9335079442422691332250),(1611,71939498968771828458766475),(1612,1657454962584191024),(1613,1126006022265364637),(1614,19647258443765338347929626),(1615,9298023808193931870364),(1617,98416425255046),(1619,8781487944834846253198),(1622,101167352111254),(1628,67707557569739948162424879),(1629,102815075917971),(1632,15168299174),(1634,1017927327454445702),(1636,626473226745148367570164220060),(1639,842273747645841542),(1641,96718234826095207838384153),(1642,1071982069801410702),(1643,9150666048727602815144),(1644,1630414672719790122),(1646,9150666048727602757678),(1647,101167352119342),(1653,1957934),(1654,720663362090942603),(1655,927828394320977935),(1656,932325396946477086),(1658,927843788424183835),(1660,1585335794820972573),(1665,8264974609920868843616),(1674,1585335794821455904),(1683,1071958978312134825),(1684,9150233644879191466009),(1685,824250002012627091),(1686,76170370064718250629636177),(1688,8264857502583775559738),(1690,1013415481691242664),(1693,16174882992),(1694,87971601817747),(1697,96217939001479),(1698,824246152782233734),(1701,136904365957305),(1704,824246152782291087),(1706,109412078534791),(1707,510083890325488161882828259462),(1714,56826413423925238221193367),(1720,1121502421899878560),(1729,1013423729169260689),(1731,837769589873303595),(1732,136905372827824),(1737,136355549462640),(1738,9335174027362191507637),(1739,9187577554575019221164),(1743,16108036281),(1744,155186539079191546771280519075977541050402),(1747,9298140884736309698590),(1748,86871888371745),(1750,8043694749126906568850),(1759,8302021236950171861131),(1761,1139516820946280621),(1762,1071953480082833547),(1770,9187347845151808798750),(1771,16980517051),(1774,16779190447),(1779,125359426871515),(1780,9224358440632226857098),(1786,11806425149670160719904),(1788,1026919682631098536),(1802,101167352135855),(1806,9298244511517264969869),(1811,125359426871453),(1812,124806650757288),(1813,8412557571359201657000),(1814,1026919682631073959),(1818,15973703867),(1820,16778911919),(1824,101167352111263),(1826,6899906541816393212058),(1831,68915671629080378624761991),(1839,8855148803289835233310),(1843,136355548913776),(1844,101167352037511),(1847,136350045986846),(1851,98967590600728),(1854,113261778665640),(1864,9187564040474582171816),(1865,16175194158),(1866,1008905284121591904),(1873,136354072518746),(1879,1013416029702013070),(1881,122408351372412926619615298),(1882,27112915043),(1885,114363102011527),(1886,106390084321065885076029457),(1891,1121502422235340957),(1893,309514329630138465305336471574),(1896,9187564041576979857568),(1899,1022417731935420554),(1904,1121521666642124957),(1907,950361788171845811),(1921,75264524628598619060306077),(1922,37782510941167466200686609),(1924,1071953479478657070),(1928,136905372442797),(1930,1121524412534620214),(1932,1002758937318736161087940681743),(1933,12987489725868378169376),(1938,8265136755452319170704),(1939,9298239962829606625341),(1940,8855419025868774957083),(1942,8596691698436079353873),(1943,981897978933895195),(1946,136351656935452),(1949,986401580642427014),(1954,264946673867810079443064709137),(1955,986401578629161094),(1957,131955220783213),(1962,1135026959979126877),(1963,63173938086708093874684044),(1969,1139547611097333965),(1971,1026919682966642856),(1974,10551803340134145040398),(1978,1116994970222714923),(1979,136354073067610),(1980,1080977169930657839),(1981,9335169500120178032760),(1989,138555109589116),(1992,136351924568119),(1993,136351925583930),(1996,869297544030847121),(1998,58337459954917691727519774),(2001,1139516820207952017),(2005,9150566947541339070491),(2007,1135020366264803421),(2012,1121502421430018193),(2019,138554572914797),(2020,113260167438369),(2021,1080949679992872993),(2023,14020660535080577105980),(2033,131405733748886),(2038,136355549823183),(2044,86446239810705903323439126),(2048,136349106462736),(2051,12987642854858214350880),(2053,120410416005267)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x100c028c20701e5 0x1ba06ec853051a 0x162c5b6406f8a72 0x280c60e847501c7) (w 0x28c391885310be 0x269433288551a2a 0x215c00c885d040e 0x72c3bf806f10ca)) (q (w 0x28e0488aba80df 0x2ee403781d910a6 0x100c19880c310b6 0x1be0b680dd051a) (w 0x3f609e81411011 0x216c03a8abb10a5 0x1dfa0a3c28d0806 0x217c23a88530146))) (q (q (w 0x1c7c68a88651ec6 0x24b456e86b708d6 0x216c00c8131028e 0xa34201833110ae) (w 0x1bc42687e701ba 0x28e3ea885280df 0x28c146414788d6 0x318a051c06f10aa)) (q (w 0x103c26883c7041e 0x216c32e8a510e9a 0x1604071885e82db 0x3f427f84d117e2) (w 0x14a442e820712ce 0x1c8c50185d10186 0xa3406e81470a9e 0x269419888570032)))) (q (q (q (w 0x1154225816d10ca 0x14a406e83fd0146 0x1bc42a828d0186 0x1bc5dc828c80df) (w 0x100c1d2406f8662 0x28e037828d01ba 0x2242061c6550af1 0xb206ec6cf14ea)) (q (w 0x22a2071c7131352 0x3f62b48567183a 0x264a0a3c9590455 0x31d42a6416d88fe) (w 0x2a448f82108333 0x4c438a40a981fa 0xe443342119206 0x1b3c433428d8f06))) (q (q (w 0x241444740dd81ba 0xc5e321801885e7 0x11d453787251d79 0x17e04a805e8633) (w 0x20f218ec01f1ac9 0x3f4204432381fa 0xcce07e89e28663 0x148a19ac0fd14f5)) (q (w 0x3f416c434581fa 0xd9e07e8a8885b3 0x246a1b4c0fd0911 0x3f4388436f81fa) (w 0x4607e80108713 0x2a007c0fd001d 0x3f45eb400b81fa 0xe7e07e8b6e8717))))) (q (q (q (q (w 0x17821d2c0fd1781 0x3f45df43ad81fa 0xf0607e8c968777 0x1f0a1e3c0fd12ad) (w 0x3f464943cf81fa 0x101607e8cd487ef 0x38aa204c0fd1485 0x3f4727440f81fa)) (q (w 0x108607e8a78883f 0x18c2212c0fd0c55 0x3f4770443981fa 0x122607e8df8889b) (w 0x2aea248c0fd140d 0x3f412f449981fa 0x12e607e860e84bf 0x1b92264c0fd0abd))) (q (q (w 0x3f471344d181fa 0x123607e848c89cf 0x10b2276c0fd0d01 0x3f4131442d81fa) (w 0x13e607e8f6684c7 0x25ba28dc0fd1239 0x3f405c451d81fa 0x148e07e8e2c8173)) (q (w 0x15ea292c0fd0ad5 0x3f4215452781fa 0xba607e82e88857 0x19b2299c0fd11e1) (w 0x3f4082453981fa 0xbf607e82fc820b 0x106a030c0fd00c1 0x3f410d441b81fa)))) (q (q (q (w 0x19e07e80668437 0x3b422a1c0fd0d59 0x3f417a455181fa 0x155607e8f0285eb) (w 0xd4a24dc0fd0935 0x3f436a435381fa 0x60607e81808abf 0x2da0eac0fd03a9)) (q (w 0x3f406f40b781fa 0x3f607e8de681bf 0x2cec40d86df0fa5 0x58c45a804f0d8e) (w 0x174432189c902d2 0x7c42b802110de 0x22944c88a7082c7 0xa8c5788163085e))) (q (q (w 0x272432185d1081a 0x58e00f885704f6 0xfa41f282b705f5 0xadc5bb42a39b86) (w 0xbee4cf83e907ca 0x267c17d8d2704d5 0xf6c437802d0fa6 0x17440b4868f116a)) (q (w 0x1a9438989a90c86 0x231c3a987490e96 0x9ae467801f10ae 0x174401681691169) (w 0x1ae44bc89d51352 0xeac43782df16e6 0xac44cf83e70fa6 0xd7c1b087af1d2a)))))) (q (q (q (q (q (w 0x184a16fc01f10ae 0x176474a858b0c86 0xfa414982b70562 0x233c578826b05be) (w 0x58c3f9801f10ae 0x3a52135c8c71192 0xa8c4d0835f06c2 0x9ae00f89c904d6)) (q (w 0xafc1f383af0169 0x2d4693825a816b 0xafc54985cd07d2 0x349c13a8d8904d6) (w 0xafc1f383e9016a 0xb4a05ac26b0b9a 0x96e00f89c9057e 0x58600f816110ad))) (q (q (w 0x10bc3b8863514e1 0x1f4c5028b3b18a6 0x1ac7ab426b916a 0x10bc1f084ed1306) (w 0x169456c8c2f0482 0x328c2ef85590a7a 0xe2c03084b309b2 0x1a3c04b809d1036)) (q (w 0x280c4bd8411041e 0xd2c35c86bb14aa 0x22d413581cb0f5e 0x104420681690076) (w 0x231c4e48643009e 0x6543f9801f10ae 0x96c0b0886f1192 0x17444528163016a)))) (q (q (q (w 0x464064811a8077 0x107c044404f888e 0x37d2030c20106ae 0x197c53f887f15e6) (w 0x16a4120824710d2 0x2b640be88a1023a 0x243452a86a30dea 0xfbc1f586d70db6)) (q (w 0xcf41ae889e80d7 0x31841db83cf0c7e 0x2144058838d071e 0x197c10480f9065a) (w 0x274579895c813b 0x27632f8a7f10fe 0xb8c05ac63f113d 0x227a064c89300e2))) (q (q (w 0x21443218641075a 0x53c0a886f30192 0xfb41f584f3112a 0x4740be86b913aa) (w 0x274035893110d2 0x90449888690502 0x2c204ec06b04fe 0x47400188510c7e)) (q (w 0x5f42ec80f9065a 0x1cdc35f874902fe 0x22842d68ad90e7e 0x24c41408869013a) (w 0xfcc1f783eb00d6 0x1ea2001c3f507e2 0x1cfc35f817f01fe 0x36241fd812880d7))))) (q (q (q (q (w 0x164434409d86c6 0x32632185968163 0xc4a058c5c90162 0x3b208cc3ed07d6) (w 0x1fb2076c3ed07d6 0xfac08c84f3138a 0x6843d4412987da 0x1e14299889682c3)) (q (w 0x1fb442481a50352 0x173c449416390fe 0x1ce444c40c98192 0x137403b80f2841f) (w 0xc840bb864300f2 0x1ac10740f39126 0x1ea43ab81a300ea 0x1044270838b112e))) (q (q (w 0xfac32085cf113e 0x324434883707de 0x1ae07987ed1126 0x1aa064c55d1349) (w 0x171c076406b934a 0x2264450889515b2 0xfac035855d097e 0x190c058889b07de)) (q (w 0x1904270889e80d7 0x224a035c06b112e 0xd9c07e84c5086e 0x3ce1cb8c9c8163) (w 0x212443487cd048e 0x4740a581510282 0x1ac428801f10fe 0x15441b829f1132)))) (q (q (q (w 0xd6c2b98043066a 0x57c47786f3087a 0x21fc44d84af1126 0x12fc0358851003e) (w 0x15cc19a8aea80ab 0x12fc2e5843d13be 0x83e44984af00aa 0x12bc0358b9d10a1)) (q (w 0x300c2258c6e84b7 0x12f42e4843f09b2 0x96c379815f0216 0x12fc0358851098a) (w 0x96e10784af00aa 0x21a43e6818b1701 0x13240a7813d0b92 0x1ac428801f10fe))) (q (q (w 0x141c02a80b1112e 0x1084294815280ab 0x29dc08984250b42 0x12bc03588510de6) (w 0x96c02a825b041e 0xdfc209889280ab 0x154088842509b2 0x1560358851095e)) (q (w 0x2c61f683eb0331 0x44005800f0de5 0x1f342ae83c508de 0x141c286850f1142) (w 0x225c3c281bd0162 0x7c43f8369091a 0x15444a806b10a2 0x38a42da401188d6))))))) (q (q (q (q (q (q (w 0x1f342ae83c508de 0x141c286850f1142 0x2c209ec055112a 0x21fc2a3813d03f6) (w 0x22540358851003e 0x120c44940b180aa 0x11ac00880b1112e 0x2c62868baa8023)) (q (w 0x165c3f6811910d1 0x1f3438c84010836 0x1434289873d112e 0xfbc1f5873b0b52) (w 0x225445085c907da 0xdaa09ec89900aa 0x1c4434414f9a4e 0x377441b813d048e))) (q (q (w 0x54e44c806b10a2 0x226441b82470279 0x4f60a983db10d2 0x225c3e6841b0fd9) (w 0x26a4076802d0232 0x1bd437b86e90e26 0x10641a0829307a6 0xe6409e821905ea)) (q (w 0x54c1ed8bc310d2 0x1ac428801f10fe 0x226402a88951142 0x104444940118022) (w 0x16541098587027b 0x172403588510022 0x3b428685488023 0x4603d801081db)))) (q (q (q (w 0x15942ae8bcd0715 0x1ac038885082a7 0x1fb40b184728317 0x11cc0d287848333) (w 0x2540cc41a58fda 0x7c1f683eb00ea 0x15444a806b10a2 0x666449818b10d2)) (q (w 0x46408e893d0fd9 0x66439e871909e6 0x57c12386f30b52 0xfb41f783eb1132) (w 0x15444a818b10d2 0x224c035885105c6 0x1c6446f87cc8333 0x4a4049811d032a))) (q (q (w 0x21fc08884950322 0x22540c58869003e 0x1ac428889300aa 0x16ac30a88a08253) (w 0xfac44c889d15b2 0xe44008889b07de 0x1c6407c8a4d0ac6 0x46409882110e2e)) (q (w 0xfac09487ed02c6 0x21a400f887f07da 0x20dc02a88950316 0x25c03588510332) (w 0x66441b815f0de6 0x224c035885105c6 0x58e10589e88253 0x1ac42880970822))))) (q (q (q (q (w 0x1fb20ccc89300aa 0xf1c38c81110232 0xfac12385a90e7a 0x21a4035885107de) (w 0x224c02a88950316 0x4660cc8899106e 0x1d404a80850349 0x21fc1f683eb0232)) (q (w 0x22540358851003e 0x224c0c5886900aa 0xfac0b084728233 0x214400f887f07da) (w 0x21a402a889500d6 0x57c37940558316 0x1d402a87ed0136 0x464449806b10a2))) (q (q (w 0xf1c5cb868280ab 0x46402a85cf0822 0x1ac42888930252 0x19f453b40118022) (w 0x4d409985ed0de6 0x4440088139026e 0x226a02ac06b10a2 0x227c1c588250a82)) (q (w 0xa7402b87290c7e 0x21fc449809f106e 0x24f403a8011003e 0x6340df8785032a) (w 0x1ac428811100aa 0x39c3794055912e 0x224c1718ae70922 0x444008863f113e)))) (q (q (q (w 0x2832073c06b10a2 0x20dc03a8785053a 0x21fc4d183c70436 0x82419c8341003e) (w 0x1ac4288111067e 0x22846eb88688233 0x46444941299136 0x1543e681b501ce)) (q (w 0x1ac428801f10fe 0x1d41e34055912e 0xcd44c140e781f2 0x3b410881288233) (w 0xf042358895111a 0x307437982350b16 0x3e4269810b0822 0x1fb40d483ed07d6))) (q (q (w 0x225c00f887f00aa 0x21443af85cf04f6 0x3b6008820700d6 0x1fb40d4829f0005) (w 0x214400f887f00aa 0x2d2001c89700d6 0x1d4001889b1066 0x441038899078e)) (q (w 0x362001c89301da 0x21440088207027a 0xe001883700d6 0x173c20884db06dd) (w 0xc27080b480ab 0x3ec34e40038022 0x81c1ed40118006 0x1cbc57c880e80d7)))))) (q (q (q (q (q (w 0x3b60028152816b 0x19e205ac1e10169 0x2a094c59906ba 0x68419b400b83e2) (w 0x203c3cf81e51382 0x4fc09d811d0e0e 0x1984177801f026e 0x5f209bc6110722)) (q (w 0x42c6f4413d920e 0x21c0c9413f8962 0x172c2438c9082a7 0x62e0df847882c3) (w 0x1faa0cccacf02f5 0x123c3d38783033e 0x68648b8622833f 0x2fd41ec8a3f0f49))) (q (q (w 0x69668a87290dfa 0x355a0dac10b2015 0x4cc006800903c2 0x6b43f14133820e) (w 0x7c64938574837b 0xc0bf8f1902f5 0x83e21c88ec8417 0x127a005c0610015)) (q (w 0x11a4231808506ce 0x96e3178d9280c3 0x9ae53885cf1421 0x9d61ed8a291159) (w 0x22b213fcad51159 0x217c258882715ce 0x2afc1c5429d801a 0x364c25f84b50547)))) (q (q (q (w 0x9fc14e83210c86 0xf541148a5884ff 0x8a637e86a507ae 0x152a14ec2190d5d) (w 0x2f6a158c9251f96 0x217a15bc50d12d2 0xd0401e42bf8c86 0x20bc4fc8075007b)) (q (w 0x86c1e384f50466 0x222c2af822b15ce 0x86e1b682bf003e 0x2b9a119c1951a79) (w 0x86e084821b0966 0x23b2119c233005d 0x234c1c580c30312 0xd041ab835d056e))) (q (q (w 0xa7473384e31c82 0x222c13f88bd0266 0x654119885f003e 0x6fc0e188e31192) (w 0xdaa061cd3d0436 0x23220c4c60b0c2e 0x27e46d0421b8562 0xd4414e88e10456)) (q (w 0x208c27088eb1cce 0x158c4b2821b0642 0x6b4093836d040a 0x1edc3ec801f1116) (w 0x9fc0618107117a 0x28b447042338006 0x8241ea86f5121a 0x34ac11580750682))))) (q (q (q (q (w 0x71c49c8191177a 0x158c4b2821b0466 0x41c4458205035a 0x49c1b687b7003e) (w 0x9fc45e80c30fb2 0x86e2708d92840b 0x3f2c0174233840a 0x81442f82331192)) (q (w 0x190c07440c38186 0x3a60618877028a 0x28343ac808f1159 0x2fac0f383410412) (w 0x3a442f801f014e 0x64c115819500ea 0x2408480211976 0x30e0618877028a))) (q (q (w 0x139c2ab847706cd 0x18e031859681d3 0x22b2074c0e91159 0xe44261420582be) (w 0x15945b186870eee 0x222c3db855d0a6a 0x1ddc3544233839e 0x23b410a82b190ee)) (q (w 0xf8c5e3822b0466 0x1fec13f820510be 0x73c44587b70186 0xd0407481cd0f22) (w 0x8cc10283648467 0x83a119c0e9039e 0x8aa107c3910732 0x38e445642b79c2a)))) (q (q (q (w 0xd0c5e3822b07b6 0x1e440e7888b0f6e 0x81442f83e3039a 0xb7e06187fb01d2) (w 0x1ddc261820f1b25 0x81442f82df10ee 0x73c3db888b0466 0x30c3fd827f01d2)) (q (w 0xe641d4887681d3 0x7c44580090722 0x1e44288822a839f 0x34413832302d6) (w 0x7c44580c30ff6 0x1fec43b87770732 0x7c445827f0186 0x3be0778d34840b))) (q (q (w 0x7344fc87df1419 0x84c273834101de 0x8ac5f580a70412 0x222c06182050156) (w 0x4ec14d40ab803e 0x4f2077c00d0012 0x1fec11589f90fbe 0xb946938d34840b)) (q (w 0xd0410289a30ba2 0x1fec3bb801f1116 0x34413827f0186 0x28402a88ac840b) (w 0x30c0048205195a 0x23b4077800d104e 0x222c3ed83230156 0xafc06187fb003e)))))))) (q (q (q (q (q (q (q (w 0x138473340ab81d2 0x3be00f821a81d3 0x3c9c2a1835304b5 0x3ca442f84c30722) (w 0x22b40af85cf1116 0x1fec05587b701de 0x2ae074827f0186 0x222c47681cf1e4d)) (q (w 0x157422140e9803e 0x1a94312837281df 0x88c57787290976 0x23b4074850d1a2a) (w 0x191c031887701de 0xc8413f88bd018e 0x7c44581a905e2 0x2ac46480c30ff6))) (q (q (w 0x3a405840638966 0x23ac27d82d511da 0x22f4259810b00c6 0x222c0d482f104fe) (w 0x232406187fb003e 0x3a66c980638156 0xe441e184c31115 0x345428388ed0c5e)) (q (w 0x1adc3ec871f0a96 0x68c07f817b033a 0x18c42f80e90f6e 0x30c3fd827f117a) (w 0x1a6a031c0ab1192 0xc36640ab8006 0x6a6001870281d3 0x1a420e7c0030e11)))) (q (q (q (w 0xc38542058006 0x86e0018eb2841f 0x169a0f6c00303d9 0xc08042238006) (w 0x6e001801a8203 0x1f020b3c00302cd 0xc1bd42338006 0xe001804e84b7)) (q (w 0x452027c1370ccd 0xc8408b4115801a 0x4de2ae83c4822f 0x252205ac01f0169) (w 0x804242429b803e 0xb7e2aa8550857f 0x112172c01f07b9 0x173c21340458b9e))) (q (q (w 0xbee33e8ae685eb 0x29c2189c43d0ae5 0x10f4189832d8092 0x2a426083c08627) (w 0x282a054c5cb0822 0x7c47d43378092 0x254091433d832a 0x48e00f833d010a)) (q (w 0x18fc01c84e10ffd 0x1f7201cc7790fd2 0x18fc800887b0336 0xc4c00f84e10b66) (w 0x4641e885028337 0x10f44e882090822 0xe40cd828d0626 0x25404b822b0eb2))))) (q (q (q (q (w 0x2a41898075010a 0x7c06e83370246 0x7c2ad82da8073 0x66e26a8afc8247) (w 0x18201cc0391415 0x10f424d83fd0816 0x5c418682f880c3 0x30746cf81d90672)) (q (w 0x130416c84d3040e 0x1840428041012a 0x173c53881191306 0x10f400680390282) (w 0xe60548313003e 0x1994030c1190a05 0xe601c8151087a 0xe432e843d00c1))) (q (q (w 0x25c5054039866e 0x219462a877e80c3 0x217c42e884f109a 0xe425380508153) (w 0xe621e857300c2 0x10f401c811909fd 0x140201cc43d065a 0x2e72028c4bf095e)) (q (w 0xfc1b940618a5e 0x4bc001403f86e2 0x251c2a5854f002a 0x1a8c4b2811b02f6) (w 0xe07f81a30d62 0x1a6200ac4650025 0x7fc6564119840a 0x406080825a8237)))) (q (q (q (w 0x1ca2097c2cd0b35 0x4c443341418466 0x7c32d41719106 0x640d1807883ff) (w 0xa2c523428d803e 0x2cfc6ea40138026 0x3ee47ce431392ee 0xc4e4bb8da90626)) (q (w 0xa340d18547032a 0xcde26e8498865b 0x17c009433d811e 0xcf40ca81b31a7a) (w 0x4e14681b9065a 0x14ec0098ec714d5 0x4c7e4828d032a 0x644676828a865b))) (q (q (w 0xcb43c3428b832a 0xa3418980130372 0x4e2a381950346 0xf2c6d481950205) (w 0x151c0098da912ee 0x36a42a38977167e 0x4c00f801912ea 0x151c18381b28347)) (q (w 0x17c04d80148367 0xe7469e828b0f56 0x4c0d181950366 0x5615c87ae8027) (w 0x206a0d1cd3d04e1 0x34f402f827d148e 0x17e0098195114a 0x32ec6988a991035)))))) (q (q (q (q (q (w 0x231a0d9c7c506da 0x22d43e98513148a 0x33220d7c86f035e 0x60c16a855d09fa) (w 0x2e2c46481af119e 0x1f4c0d5878b032a 0xa6c1158013002a 0x6540fe8429057a)) (q (w 0x543e981ab0f16 0x340c1f241838026 0x6bc4678fa31796 0x1f145c588c90306) (w 0x10c00681b30556 0x8ac0ca8081031e 0x1f4c0d5878b0076 0x60e009801500be))) (q (q (w 0x3a540d783bd119d 0xb3c16482c31192 0x2ec11e8c7c835f 0x8ac0c181af0852) (w 0x2040c780430076 0x1e2c0d982ab0f8a 0x5402f87d30356 0x2292021c1950026)) (q (w 0x1e2c021827d0a7e 0x5402f87d30356 0x138403c40438026 0x7c00c817700bf) (w 0x122c1b340438086 0x136c2738b428177 0x65459f8ae28307 0x5e44e441af8026)))) (q (q (q (w 0x6bc0218013003e 0x40c3b741798646 0xb2416183231d2a 0x40e009819502f2) (w 0x5e600f81971e69 0x137c1b384f71599 0x54021824b02f2 0x92c27081030026)) (q (w 0x1ffa081c0430206 0x25dc27086411a52 0x4c00a80430206 0xc2009c01f0032) (w 0x19f426c40158966 0x26f40db87868063 0x291c0c881a70572 0x2400981950f8a))) (q (q (w 0x6ac3e54043821e 0x67a081c78f0f06 0x4c0bcc8490646 0x10c00989870086) (w 0x4c0bc89868087 0xa4411b84f882f3 0x1e3c4074197851e 0xd9c07e842d1b7e)) (q (w 0x7544e9804309b6 0xae20d7c013032a 0x4e44018743035a 0x10c00981af0296) (w 0xc5a09cc19513a6 0x4e4257804306fe 0x7d40d68e768297 0x10c3a181f903ee))))) (q (q (q (q (w 0x1e3a0d7c19513a6 0x6be0ca81af01d6 0xae40d580eb0f05 0x4c0d787cb101e) (w 0x6ae0ca89d30086 0x148445f81810835 0x4e4253814b0356 0x5bc4074139832a)) (q (w 0x274c02180131036 0x52e0bc8139032a 0x52c0ca80eb034d 0x3ae0bc81390026) (w 0x68a09cc0130509 0x9da0a5c139032a 0x4e4009819503f6 0x8e401941398296))) (q (q (w 0x69a05ec0bd0182 0xae2060c0130272 0x60a081c0130206 0x203a032c13500ca) (w 0x34f415c80651096 0xd9c0218013032a 0x155a032c0c10206 0x155a081c195000a)) (q (w 0x6b448c4139832a 0x4c09c84e70b66 0x4e15c810309c2 0x137c1b384510179) (w 0x23c1c18043032a 0x30407580bb0026 0x8aa009c17900ca 0x170466240438122)))) (q (q (q (w 0x34f440a818b03d6 0x19657c81bf0f8a 0x23e435802f10a5 0x110205dc40509b1) (w 0x2f60038ebb082a 0x306117823b0b0d 0x7c42e86430b5d 0x10bc4c188aa81d7)) (q (w 0x3fc7658ac708d6 0x239c7aa802f0ff2 0x17442cb840d10ea 0x4c07588bb0c86) (w 0x3ae3da801f10ba 0x260c7aa844f0b3d 0x153c283846b0faa 0x5fc35b871f0a96))) (q (q (w 0x81c03b87f901fe 0x13743ab852500ea 0x217400984110716 0x173c07587b5003e) (w 0x7c4a880eb9156 0x4e6126822a8207 0x34520a5c15104bd 0x3ac463415196b2)) (q (w 0x5be48488b481d7 0x233a0bcc64b19ad 0xde20c0c16f18b2 0x9fc39341838b22) (w 0x77c0ee82828347 0x6b60cb8cac8357 0x6be14182670501 0x6b610c811b0359))))))) (q (q (q (q (q (q (w 0x27220d9c3510379 0x218c7c583990162 0x3e40b540b1938e 0x124c1a082dc836f) (w 0x240c35c8979108a 0x6de0988399036e 0x2adc7b680e71205 0x86466041b98a1e)) (q (w 0x1a405980d6837b 0x2e6c3c682f5126e 0x121c2e48411164a 0xe441498c9c837f) (w 0x400424381bf1736 0x28f40dc87dd1e8a 0x5dc31f88cd11ca 0x16cc098822b040e))) (q (q (w 0x19240de89db161e 0x2cc57441b9840e 0x15466084111736 0xc7c0dfc4830b92) (w 0x81c32481bd0372 0xeea0dec65b02ee 0x120c26d81bf0f1a 0x15b40dc8e39037f)) (q (w 0x6f40bb8649040e 0xddc57a41b98cb6 0x79466041bd919a 0x7760dc807a83ab) (w 0x77e45986d11755 0xae4123835100b5 0x229419188ab0f9e 0x8ac288878703be)))) (q (q (q (w 0x22cc1cc88b1036e 0x117c42941f59102 0x18b4459839903ea 0x7740bb888110d6) (w 0x25e04b816283eb 0x20320b1c593101a 0x7de2438161126e 0xcec0608a8f05a1)) (q (w 0x27845748b9700c2 0x120c0df8b9b046a 0x8cc3948d1510de 0x58c11581f70f02) (w 0x17240bb841102be 0x21f4433880b10e2 0x58e0dc81dd03ea 0x164c06c809703d5))) (q (q (w 0x3665dc8b24812f 0x3e457a8cb90709 0x121c20484a915ce 0x4c40bb80d908d6) (w 0x2a3c030833a83ef 0x2cc16880a1172e 0x2e6c11a8ed70182 0x120c02a81bf074a)) (q (w 0x4140af84110b92 0x1e0c782888480c3 0x3640fb84871122 0x57c04b822b00c2) (w 0x7740fa81770822 0x233a060c1630372 0x2b9c07c8af5108a 0x11ac20484a90846))))) (q (q (q (q (w 0x4f2082c13101b2 0x2e6c03a84230526 0x4c4082848300aa 0x7740dc8f93138e) (w 0x3a8c060c0c103ea 0x57c04b410580f6 0x228c75180978822 0x28bc0b086f082c7)) (q (w 0x119c11a80751032 0x5043c441618456 0x58423584870a9e 0x10440af8061116a) (w 0x22dc40b85c902ee 0x8ac123822b1106 0xe6475188bb02c6 0x21b445181051186))) (q (q (w 0x3047bb80c11106 0x73403340c18026 0x41603a8adc80cf 0x23343ca8a0108ea) (w 0x5861038fec8283 0x1c9a0b1c6490182 0x46c0a741b9810a 0x46e11585d1195a)) (q (w 0x6b20a7c0c11159 0x14240d441ad8ba2 0xd3c2a581a983e6 0xc24491846d08e2) (w 0x22cc2ae89a50456 0x24d41ca83990726 0x204c45386f50e3e 0xb8405586e2837f)))) (q (q (q (w 0x1f451081ed019e 0x22ac0d6822b053e 0x240c03a801701f2 0x6fc35b86e9125a) (w 0x21ac4588813114a 0x58c451899b0642 0x3d141154017829e 0x19c4d28787019f)) (q (w 0xe6403988b30aba 0x91c08d41bf8722 0x1ba4481837501f2 0x6fc49a86f50d6e) (w 0x5dc435862d1156 0x58c00b814f0182 0x2ea00bc99b1146 0x457a807501f2))) (q (q (w 0x25c06c822b08d6 0x1ddc464841111c2 0x2ee19085cf10ee 0x8d43c0808b1019) (w 0xc24235847508ce 0x10440af80970456 0x53e2e7887b10de 0x28f414f82591245)) (q (w 0xe541c980970456 0x1adc36c86f5126a 0x20ac46c83210d76 0xbcc073892e837f) (w 0x2ec0a788cd037e 0x5dc0608163002e 0x11c0b987d281cf 0x9ac1c883971b5a)))))) (q (q (q (q (q (w 0x132c03a8c9d14e2 0x231c28d8001048e 0xa7c1848335070a 0x25c06c822b08d6) (w 0x4c4073841102be 0x3040bb80bb029e 0x11e00b832102c6 0x25c03a80010455)) (q (w 0xc8443b88e100aa 0x82407c843a8177 0x182433b829f13de 0x15404b80750456) (w 0x38e4067879481cf 0x23cc3ee855d00ce 0x19e1c88399072e 0x1d407c81ad1479))) (q (q (w 0x1ba4496890306ea 0x19c49a86f50d6e 0x4f2033c13111ca 0x8ac15c829f06a2) (w 0x19c02a809700ea 0x11c05d80e70262 0x11e00b81630182 0x119c3c4808b1031)) (q (w 0xc242358475046a 0x1cfc66c40678456 0x1d416c801b1306 0x19c45a805509b6) (w 0x25c115829f048e 0x57c34185591176 0x21b446088bd0822 0x5dc0238817116e)))) (q (q (q (w 0x5c2e781630182 0xf1c08a826a808f 0x19e2e78091017a 0x1d43bf847515b9) (w 0x364c0a08a010c82 0x218a045c9c90822 0x3642358309037a 0x272404580670456)) (q (w 0x10446c985cf02ee 0xf52045cf770262 0x113c37a855d1556 0x260c3c686b71f16) (w 0x108c16c892d1256 0x15426d836700ea 0x3047bb8f930116 0x5e023801702c6))) (q (q (w 0x3e452e40479102 0x1541e38467110a 0x1044444800100ea 0x58c04183210b9e) (w 0x5c43381711106 0x4c00b89c7008e 0x11e0bc822a802f 0x412045c11d1939)) (q (w 0x14c51a409188d6 0x17440bc40bb93d2 0x1d7c0da8746817b 0x196c00b8039040e) (w 0x33040da81e48183 0x302067c75f0072 0x2b9a060c6490c7e 0xe425780cf172e))))) (q (q (q (q (w 0x4162e7840c81cf 0x30445886c1002d 0x6646ee8a38822b 0x5dc4558cf500e6) (w 0x21ac00b80c1097e 0x91c50f805a829f 0x1f3c039816b0456 0x3e4212811d1156)) (q (w 0x5c4358115029e 0x7ac2be414f8182 0x12fc25685e506b6 0x141c26688b282c7) (w 0x53c7a380510902 0x12bc5ce886b022a 0x53e45280c1002e 0x22b4123829f1939))) (q (q (w 0x5dc4558cf500e6 0x7a40f583be82d7 0x12fc29585e506b6 0x2e740b58179895e) (w 0x5c2d7822b095e 0x3f3c1cc88b2836b 0x141c2a587211352 0x12bc5ce816b02c6)) (q (w 0x5c0da85af0456 0x53e0a7886b0182 0x22920b5c5af0455 0x53e0bb8987029e) (w 0x5c0dac6410051 0x39c0a781150182 0x221a0a7c0170182 0x2b5457a81eb08d6)))) (q (q (q (w 0x6f607c85cf023a 0x30408a814f0369 0x39c4408115802e 0x4544e380170182) (w 0x42c11088f4822b 0x1a243a08ac10792 0xd6c601817914a2 0x12bc0288ad1173a)) (q (w 0x192408a851f097e 0xcea0a7c177002e 0xbc400a82210c76 0x58c2be8741172e) (w 0x3f4256805106b6 0x53c25f84af173a 0x5dc00b8649022a 0x81c0678016802b))) (q (q (w 0x5c00a80e7002a 0x134426240159336 0x5c06080fd81fa 0x67a00ac015022a) (w 0x124a00bc19518f2 0x1ba438989a9025a 0x3061cc86f50dee 0x14347658c2b158d)) (q (w 0x2df40f88280822b 0xad411581d919de 0x8bc6ca85231e22 0x16e422984570526) (w 0xe2c20187351ec6 0x23f4104859102ee 0x15b4347412d802a 0x81c2e4812d029f))))))))) (q (q (q (q (q (q (q (q (w 0xb045f08e90825b 0x894066812f05fa 0x137424641638b22 0x19fa0b1c16302f3) (w 0x53a0cfca0501ba 0x1724103812d02c6 0x3743b4412d802a 0x75c0ba86f7140a)) (q (w 0x16dc32c8341062a 0x2df40cf414f89e2 0xe240ec814f0566 0x16ac06682931c3a) (w 0x172459b84031666 0x5dc459859100f6 0x21aa066c01500f6 0x1cd437e829317be))) (q (q (w 0x22cc48783310e52 0x11ac24e88a517fe 0x54096807b019a 0x21ac02c8852819b) (w 0x89409782fd0ce6 0x4b60668015025a 0x281406e86d31149 0x3340bc812c825f)) (q (w 0x190c05140cd802a 0x8640ac89a4825b 0x1b740d5801a829f 0x56610389588037) (w 0x8140bac25b0a95 0x1adc4b2890301f6 0x1bd437d807d00fe 0x204c31687ab027a)))) (q (q (q (w 0xa7c49188a710d6 0x6a20bcc17708e2 0x67e64e898f0486 0x73c251850915dd) (w 0xd240cf83950d3e 0x18b43d58179069a 0xa7c453886b1026 0x22b40bb846d08e2)) (q (w 0x53c11588a51146 0x9720cfc12d019a 0x1eac00882590e8a 0x6c435807d1026) (w 0x235c2b0830304c2 0xa7c44689231bea 0x3fe41c58445115a 0x1bf436e86bf1406))) (q (q (w 0x4648787290e46 0xc840a7822b114a 0x54066819f0fee 0xe640608934829f) (w 0x22b443588b30da2 0x53c3fb88a51146 0xd742f940c1819a 0x4de31c81370856)) (q (w 0xc3c0bc858b17a9 0x18bc2d5822b0722 0x15940028449134a 0x4445188ad0aba) (w 0xc844d2822b114a 0xe4422f40118aba 0x21ac09880050c5e 0x4600888531146))))) (q (q (q (q (w 0x6dc11582231155 0x21ac45688a71166 0x30400888a51146 0x3f3a0a7c015019a) (w 0xc14481832713ba 0x1b4445983990262 0x4442988a310d6 0x53c00a80cd0182)) (q (w 0x233c195885682f3 0x5e443788b502de 0x3340608011029e 0xd5c3aa4011802a) (w 0xbfc14982d28183 0x2564104822b048e 0xe6410388ab11fa 0x442c882bb1166))) (q (q (w 0x39f2066c86b002a 0x53e36186890b7e 0x1ba45b885fd0b79 0x53c1c889350dea) (w 0x116c4568345073e 0x22ac123865d040e 0x19744d2822b09c6 0x1454310816682f3)) (q (w 0x3f3c3388b6d0f72 0x25644d48a030b16 0x24d411586f70df2 0x22cc1cc82230b5a) (w 0x229c10388ab02f2 0x540668813115a 0x263a066c86b0022 0x59e283852b00e6)))) (q (q (q (w 0x16ac5f0858b061d 0x18bc2cf8e7d0722 0x8ac14f81670c72 0x12fc2b285d7134a) (w 0x78c01f843282cf 0x83c395870d0602 0x145c28a821b01d2 0x25947e786710e5a)) (q (w 0x1bec37487371352 0x3d2c49a86f50dee 0x22b40b388b30732 0x33445588a70d2a) (w 0x13ac00a864710d6 0x58a01fc8a50022 0xfc3fb40cd840e 0x2afc08e84c281d3))) (q (q (w 0x22cc1cc838b0f56 0x12bc01483ad10d6 0x3a401f8011097e 0x7c42940e9802a) (w 0x22ac01687ce82c7 0x229426788b282cf 0x25020bcca691146 0x1594069862f0c72)) (q (w 0x180c0bc40d3803e 0x297c435800501a6 0x67e2068f8a82f3 0x190c00f817910a5) (w 0x1a120bcc01f10a6 0x274123817b0362 0x2afc60180eb023a 0x37c1d6838b0ab2)))))) (q (q (q (q (q (w 0x2694115801f095e 0x190c301886b097e 0x58c0bc8a6914be 0x58e0f581d4813b) (w 0x1d4303892d0f49 0x5e607c80ff078e 0x4b2022c4dd0089 0xc6c0b141a9803e)) (q (w 0x4217822b1086 0x1d425084b308e6 0xf1c573885510ba 0x173c07c84110052) (w 0x7c42681a9013a 0x153c23580d88357 0xb40cf40d98a8e 0x1dbc05687c710ba))) (q (q (w 0x27544d4871f01b2 0x240c35c86b712f2 0x173c0d5802910aa 0x7c42681a9013a) (w 0x6a4360809c815b 0x11c438f8174833f 0x217c57a86450d6e 0x22e441288571206)) (q (w 0xa41c584e110aa 0x213405686470356 0x6a404e801f10b2 0x152c4898498815b) (w 0x6f40288507098e 0x12bc57380f90072 0x7c06f80fd0ede 0x240a028c1a9013a)))) (q (q (q (w 0x1afc352822b166a 0x3640a0872900ce 0x10442e781770a8e 0x254432088eb1eee) (w 0x320c7bd40d9803e 0x90451e855d0d12 0x113c01685a91f16 0x275452a89a9085e)) (q (w 0x154c35c898312f2 0x1d7479a801d08ee 0x3643b780b706ce 0x3eac7f6855912a2) (w 0x7c3208f77022e 0x104405685cf02ee 0x3e4c04e81a900a2 0x11c4080401d803e))) (q (q (w 0x275456e815d0862 0x1edc35c81310942 0x2b9c07587b10f3a 0x3e407f81790c0e) (w 0x2094270819f015a 0x7c1c5875700ea 0x27420885cf003a 0x2b6410d8eb480a3)) (q (w 0x22dc45e88c308e2 0x12940638162816f 0x23b4250847116fe 0x3454284821111ba) (w 0x10bc02680eb016e 0x11ac283898301a6 0x295438f854f0a96 0x1440bf86b90d6e))))) (q (q (q (q (w 0x1114270819f0352 0xe2c3ab8075104a 0x27420885cf003a 0x28841948a2c80a3) (w 0x1b64075803b0456 0x24b435c86bb12f2 0x1d42708051116a 0x10442e7838b0eae)) (q (w 0x27400e80ad033e 0x141c069887c8077 0x1adc38f854b1a2a 0x21b443787a5128e) (w 0x13843ab80750076 0x740cf84110716 0x2742e781a9015a 0xe48058162803b))) (q (q (w 0x34ec61e8ae68077 0x27544bc816680a3 0x181c5a9409d9352 0x2b742a781310e52) (w 0x76009801c815b 0x22ca05bc103118d 0x58a04ec8a3013a 0x130423f84d90212)) (q (w 0x10440c38cc500ee 0x3c2063c5cf003e 0x34e06983ad08a6 0x1f5421b84530989) (w 0x2143c680d681b3 0x10443ab847b00d2 0x245c4db40d78b9e 0x19d43df839101ae)))) (q (q (q (w 0x1c4c50189a9005a 0x1c7c39187210d4a 0x1fec68a8b490e52 0x1fcc3f8880101a2) (w 0xb605b801d0fd2 0x364016808d018d 0xe2c154840301a6 0xb600e80790c86)) (q (w 0x23600f80a30d81 0x5b406340d1805a 0xc62063c5cf0822 0x7c05140d38542) (w 0x1f9c06880c7005a 0xb600e801f005a 0x1fba068c01d00f1 0x7c04740d7803a))) (q (q (w 0x21b40698780811f 0xb404780d681bf 0x23e3298078805b 0x314a04ec09d10d5) (w 0x9ca06bc5ad0a32 0xe2a075c60b1dce 0xf7c31c861508b2 0x10342b7861b1b2e)) (q (w 0x7c21a856501d6 0x3c632180d1005a 0xfe207ec1250ff5 0x369c31b8a650736) (w 0x8ac5b685af0fe2 0xab41538a031352 0x2fe439187211cbe 0x72c3bc89170a9e))))))) (q (q (q (q (q (q (w 0x20045a480fd0f7e 0x1fd43f087e90ff6 0x1f2207ec647003a 0xe9c1fc4101805e) (w 0x292453282ad054e 0x280c4d48b6d14de 0x11d42a687230e42 0x21f43c085ad0a32)) (q (w 0x40401788711016 0x3f40e281c10c8e 0x2dc06880f1005a 0xbc43b41018c86) (w 0xb407880fd0202 0x3c606880b70c86 0x3c43f9802f10dd 0x7404780f1803a))) (q (q (w 0xb4c16282fc811f 0x1e42c886430c26 0x3c404782cb003a 0x3c627383a4811f) (w 0x8aa07ec1eb1081 0x85c1154101841a 0x26604c822a8207 0x282052c27b0149)) (q (w 0xa2411540a184f6 0x49613d8254822f 0x8aa0a0c27b05a1 0x864115415d84a6) (w 0x5b6143822a82cf 0x8aa04fc09f0455 0x9ec16b41758ba6 0x61e127822a82f3)))) (q (q (q (w 0x286a0cfc27b13c1 0x9ec57441ab84f6 0x6de13d88208363 0x8aa0dec27b1989) (w 0x360c11541bf9a4e 0x73e6e2822a839b 0x1b820eace410455 0x9ec1b141d784f6)) (q (w 0x77613d881c83b3 0x8aa0f1c27b0839 0x9ec12b416582ca 0x7c610a822a83db) (w 0x14920fac27b0469 0x9ec09541f784f6 0x7e613d82688257 0x8aa0fdcd430455))) (q (q (w 0x2bc11541fd843e 0x74e0e9822a815f 0x8aa010c0210455 0x329c11540938126) (w 0x326064822a840b 0x8aa099c27b0265 0x48c115420d853a 0x60e0c1822a8247)) (q (w 0x1820cbc1970455 0x564115406184f6 0x2ee05d822a82b3 0x8aa0d6c1ad0455) (w 0x25c115406780ce 0x2f605e822a812f 0x2174047c013011d 0x23c046420f803e))))) (q (q (q (q (w 0x8460518104811b 0x38a10ac01f011e 0x1ca438f87210d4a 0x2194046885519f2) (w 0x1f1c42b884d042a 0x1f9c00c802d0382 0x83c00f808f003a 0xb600f808f10a6)) (q (w 0x23601684e101a1 0x18fc0e486c1018d 0xb400e87e710c6 0x234429808d003e) (w 0x7601684e1003e 0x5a016c2410a6d 0x744c34017889a 0x5e00b8848811b))) (q (q (w 0x23e00e81a10fe5 0x5a063c50d1611 0x10c3c14017803a 0x220c765811508ea) (w 0x34644288911116 0x38e00e80e910cd 0x4562d683a302ad 0x182c075830d0d85)) (q (w 0x3ae321855d0642 0x1d4021847d0799 0x104426e836f0f4a 0x21dc00e886701c6) (w 0x55e1908ceb1f26 0x27c20887570715 0x55c3f4886b19d6 0x3e4c27083211f26)))) (q (q (q (w 0x173c07141578642 0x21aa0d0c7e9081a 0x3ac26e81a100ee 0x21b2075c6431f22) (w 0x38c1c580d9034a 0x21bc14f86430642 0x3ac320887b10fa 0x74433887702ae)) (q (w 0x100c03b81f681c7 0x21ac075c5cf0716 0x190443d80e30fd2 0x38e0ab86430642) (w 0x38c32084e110f5 0x5403c40e38026 0x25940654157803a 0x3a2065c3d90df6))) (q (q (w 0x173c44081a1803a 0x706321801d081a 0x1fba0fbc6430209 0x38c0e081f7005e) (w 0x3fc06841c18026 0x33ac1c580d90f4e 0x190c01787eb1102 0x740e0815701c6)) (q (w 0x24441a540d18026 0x3643d388831a2a 0x224444288810716 0x190c07181c102ae) (w 0x3ac44041f7803a 0x190c19081f70fd6 0x4c068801d02ae 0x1e24217869681a3)))))) (q (q (q (q (q (w 0x11ac23a8d2d1306 0x1d5c0338075015a 0x3a41c5841101b2 0x3440e08643003a) (w 0xbc0ab832119d6 0x19c04740ad81c6 0x190c1c5841101b2 0xbc0ab83210382)) (q (w 0xbc05687ef01c6 0x364158406781c6 0x3a41c587b7011f 0xbc03388ed0ff6) (w 0x7040718643003a 0x1b12033c0d102ae 0xe2c3d780d902de 0x55c0718643003a))) (q (q (w 0x1b12056c1c1119e 0xe2c3d78abf023a 0x2b400884bf095e 0x19c467802f0fe6) (w 0x7040718643003a 0xf32008c0d102ae 0x1ef4400875700ea 0x173c075838b0822)) (q (w 0x70432188b30642 0x44068829f02ae 0x3641a588ba805f 0x3ac1c587b50ff2) (w 0x1bd435b88ab0642 0xa7c0178bdf064a 0x3440ab80e30c86 0x23c3fd402f8022)))) (q (q (q (w 0xc84075838b0f6e 0x23b406881570c86 0x4401788ad0382 0x13840ab40118026) (w 0x2202008c011005f 0x190c2064067803a 0xe2a047c0111d26 0x3b2056c1f90b72)) (q (w 0x2b410382a9075a 0x55c0088321011e 0x3460e182de811f 0x4400e805910cd) (w 0x6940b4886c81b3 0x21f443782d30526 0x1724047832100b2 0x190c06c801102ae))) (q (q (w 0x23f2008c02f0026 0x196a017c1eb03ca 0x1f9a02cc207017a 0x1f9c04b801101ce) (w 0x4400e801500b2 0x5ac0588854811f 0x7402c884d081a 0x6b202cc01102ea)) (q (w 0x23c04f80590222 0x23e0b3869280b3 0x3cb430d40bd825a 0x1dfc15780cb0682) (w 0x7442783370086 0x16405e885710be 0x11d405440cb8022 0x4442f801d0efe))))) (q (q (q (q (w 0x2a402183368153 0x4402c88570196 0x14b4120822880b3 0x1f443b88293054a) (w 0xe642d6850d14ca 0x10340b4886510aa 0x215c42e80590fce 0x213c426885910be)) (q (w 0x2f40ba8011003a 0x25e360809680b3 0x1660098059017a 0x1643f384e10029) (w 0x1f42054c011003a 0x49c289864d005a 0x5ac43288550b5a 0x2174054812d0192))) (q (q (w 0x217c06a87c7072e 0x4400e884f109a 0x81c023402d80b2 0x1af40218f08808f) (w 0x2d241cc82eb0526 0x1fec02380c91002 0x7400a87ff0fd2 0xb4041816702ea)) (q (w 0xada021c05909c2 0x28a42ce81bf0a62 0x61c0e6812305b6 0x265c1858f090176) (w 0xb40b38043013e 0x4c02c8175003a 0xb4096807a805b 0x31c0b588548087)))) (q (q (q (w 0x213c016804310ca 0x1f9c00a812d109a 0xeea021c01d0022 0x1ec1c487a103a6) (w 0x120c06a84e506aa 0x3c540c1804310ae 0x5d400e87e7002a 0x4b4008802d0baa)) (q (w 0x215c21181508087 0x2194426801d109e 0x10bc17340598022 0x120c06a83ff0f8e) (w 0x215c06380588153 0x103442a88650152 0x4b4021809f02d2 0x4400e884f109a))) (q (q (w 0x23c016c02d02ea 0xb6009802d012e 0x4340a9872f16ad 0x206c57c87d28087) (w 0x7d40b14059834e 0xc2423589171d76 0x23e20887fb0b9e 0x6c40cf88870875)) (q (w 0x1541b38cf108ee 0x10440af808f0fe6 0x1f9c3ff85cf0c7e 0x20046d384cc811f) (w 0x1f9c31f80e700f6 0x1fa43f5808f0ffe 0x44016801d002a 0x18fc0738060812f)))))))) (q (q (q (q (q (q (w 0xb404780970fe6 0x1fac3ff80110fce 0x186009801d002a 0x6d442a840d0161) (w 0x744268863025a 0x13a2047c5cf0022 0x33c26c82fb0956 0x10440888fed1712)) (q (w 0x25e030808f040e 0x12441e3809b1381 0x25c04fc11102be 0x6f2047c061011e) (w 0x136c04d8077013e 0x184016863f00aa 0x58404f4077811e 0x8fc14980f2812f))) (q (q (w 0x33c20d8b9b0fba 0x27c24182071712 0x218c4478f75012e 0x74047807710f6) (w 0x4c030802d0022 0x1de051840c80c3 0x2174111821110c9 0x6442c884d109e)) (q (w 0xb4008885f003a 0x47c6c38c9c811f 0x215c06a87c7072e 0x213c42f829f011e) (w 0x443f38019109a 0x2152047c01d005a 0x103425f8865018e 0x74427868f0146)))) (q (q (q (w 0x172c0088019109a 0xd2408c409780c2 0xa5c03f807d01f6 0x2b240cc805b052a) (w 0x47c3d18d87193a 0x215c06a87c7072e 0x643f3808f012e 0x213c426880710b2)) (q (w 0x16e0168011003a 0xc42047c4e100c1 0x23a4238846d0e26 0x312c01b81310dea) (w 0x3d5445d8bdf0732 0xde46388e70e9e 0x8240be89271459 0x33c660807502e2))) (q (q (w 0x1840168207066e 0x25e00e888910ce 0x2e1c3e585070bc9 0x23dc39b876701ae) (w 0x3bc28588910c3a 0xbc425e84b50ab2 0xb8c01c84bf101e 0x2c603a83368153)) (q (w 0x25c05488830002 0x219c4458889110a 0x16c0308011003a 0xc0c08a4001805a) (w 0x141c0348172812f 0x36c2a583910142 0x5bc49a838b001a 0xbec57387770aea))))) (q (q (q (q (w 0x5fc08e80f90076 0x1a8c4b286f502fa 0x1d40d786db121a 0x1df466080450412) (w 0xb403082e3040e 0x179a01dc05b0002 0x1dc456c8b87085e 0x14e43c040458e7e)) (q (w 0x11400d823300ea 0x142c43e861d0ae2 0x12f425a855901de 0xe425f880d05e2) (w 0xa7c2e7806105c6 0x116438880b005a 0x2032034c03b0209 0x37c0af8337010a))) (q (q (w 0x21bc022806910fa 0x18402d82e310ea 0x11601680010076 0x2860f581e90a09) (w 0x104419b809103e9 0x1b440d40918b9e 0x7401c815f00db 0x2a6016806105c6)) (q (w 0x4c426b88b70445 0x1b412381810122 0x184171801d006e 0x1a4054802d053e) (w 0x16c000803b008a 0x601d805b02be 0xb401c87770121 0x1ddc031403780c2)))) (q (q (q (w 0x232401b87270346 0x16c171803b0002 0x1e34345400180c2 0x269c1c8846b0b56) (w 0x194403a82ff15b6 0xcdc06782090b16 0xa7c1038cc1183a 0x88c1238801020a)) (q (w 0x1fac3fd87f30ff2 0x7400087e90fea 0x23c016805b00c2 0x18400b808d0003) (w 0xaa403040018002 0x2192000c001002f 0x217c42e822300ee 0x213c426885910ae))) (q (q (w 0xb42e78011003a 0xee0888ae6806f 0x1a3c32e811105f5 0x401b85cf081a) (w 0x74036880c808b 0x16c04a833680b7 0xb8c0168001008a 0x13d2016c061006e)) (q (w 0x27c01d82071a96 0x18401b802d0077 0x18427080170002 0x3a43f340018026) (w 0x4008801d109e 0xb60008066802f 0x220201bc0010fdd 0x5c000801d007e)))))) (q (q (w 0x192200bc0010fde 0x44429403f8002 0x195c0a340458002 0x11400b81d500b7) (w 0x3da030c207007e 0xfdc28184b1009a 0x153a026c65d068a 0x15c3948d5111c6)) (w 0x4441bf893d00ea 0xb414f80170bba 0x18e03080450002 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1695930),(1,8701401337294232373236341236031513),(2,121510666289266),(5,1121499123834781831),(7,98967590600843),(8,1523767),(9,33),(10,136352328269855),(11,123157785853984),(12,12214255649),(13,1072086299564922611997035716622),(14,1581242),(15,1581239),(16,12550660142),(20,120408737988662),(22,1523776),(23,1121528808165425286),(24,981893580485443699),(26,616553988218233288327626342535),(27,12483543070),(28,14698537099),(29,1121510118950953107),(30,55918980662457585532928014),(31,16644522099),(33,8043618186284040855687),(34,1523894),(35,74962256325221367593984046),(38,626463855946440106542837579830),(39,842273747042017394),(40,9150670551229329178774),(42,15101190286),(43,1072111387911702669827462397966),(44,554655171905914080014148837404),(45,1121520564445831214),(46,4543774792309250200223153719959688),(47,15099944990),(48,1008908578830270496),(49,4868332968209552222395637483446304),(50,10671595665),(53,16846184635),(55,100066162270262),(56,12550856818),(57,927847086824071227),(60,16643448862),(61,16980516978),(65,12281446446),(68,1121499123901980838),(69,46848273857044879218393120),(73,716158662482157614),(75,61147023404446352143169496717835239458),(76,87420772081710),(78,15385719584440456790172),(80,9224470995437465157746),(81,12214755382),(82,7600707155339020124207),(83,102816686727315),(85,1823976541990764550),(86,9335174030110567612463),(87,1116995521522630702),(88,16711802895),(90,824246153520488512),(91,15033966698),(92,136901748514985),(96,136901480063123),(97,131952066846832),(102,1139547611096817779),(103,124259512475831),(104,1121528813467197597),(105,309519165923789312967598931985),(106,123707273224246),(110,1135012671697158205),(112,986401580642394259),(114,1013412731167154326),(120,132506251952285),(123,716152614362857526),(126,9150666055322189250694),(128,100616656707630),(129,100616522227758),(139,1071953479747289134),(141,9150449853955256270894),(144,9224358438433203503218),(146,94569476735023),(148,9298280510074224189555),(149,9335038892432046579759),(150,1491059),(151,2810232856299848943119042561388280330095960096),(153,7600882804521855770671),(155,9335174018562809634930),(156,102815948431406),(158,19647110820264355939172366),(159,9224358425788819857546),(160,7084346956007787855919),(165,9335038892432046751883),(167,5132068675008003006467332325736616),(172,127555630686254),(174,102815813951534),(176,136355549667443),(178,6752310065730753216558),(179,12282290222),(180,15973703794),(182,94019452526638),(188,1080969475564634159),(196,76472896883739457244954738),(197,100615985537169),(203,8781483443983997845550),(205,1121523863920238773),(206,436899193714614294),(208,8265069188804061167647),(211,123158188392481),(212,1581171),(213,7084382987553854324783),(214,100615381434414),(216,589322330480304822630866878511),(217,11806461178467112427545),(219,1126015917869916207),(220,72543186786529536023511152),(222,1017927327454117935),(231,1071953479478632494),(232,932332544376094855),(235,6752228994339048570927),(236,9298280541963148509231),(238,9224214307851964858415),(239,623987673857604203093103706144),(240,824246153520504977),(241,6899775913785283199023),(242,91819019944070),(243,842273746303631424),(246,986401580642361391),(247,13578425000094364835885),(248,12550291502),(249,14905419600110310195234),(253,87421510279214),(254,842273745699758126),(255,16644579443),(257,136905372737709),(258,8781487939886305624110),(259,1859699),(261,1002817873374779577945752330262),(262,824246152849145902),(273,2535581007247792759326507889188896),(274,136905372598445),(275,7708211984171665776226566818062434),(278,1121496924475957398),(281,1072086299564918101250582765585),(290,16174768242),(292,1121528262436192337),(296,1080977173151883311),(300,50180385222982426264936842372453842978),(305,8080516178031825715357),(314,131953945624688),(316,71333560175304735051579531),(322,123158188490785),(332,828762947421618314),(337,1126036810738843802),(340,16712081615),(345,76171514199743421360849076),(348,1843224),(351,8117522252871595458717),(361,16712081584),(367,1121528813467205789),(369,136903090692231),(370,1116993322700849286),(372,7121289991996908454002),(373,309521583996838996413585424416),(375,102816619585650),(379,819754100241612915),(380,837768498751094899),(381,981898528287768691),(382,1121528810447405224),(388,36574175444396339576037408),(396,309519165923789312967666040849),(398,58337607614449670245531799),(409,589327468599550683531280171168),(411,16711803022),(418,139103053766856),(419,824246703410520199),(428,1292601819041890333),(446,842273746303672434),(447,986388934379659398),(448,119856365101171),(453,2040012),(470,139104932814962),(493,16845856882),(515,114857251103380091947417665),(518,16980492402),(519,842273747646120104),(530,120406859235442),(533,9335173996571838972018),(548,9335174027361251868786),(560,123158187483160),(580,98967590625448),(583,86871082803233),(587,101167351988383),(590,1008923428546789520),(599,14698569842),(603,1121502422638174368),(604,1013423729303273619),(654,75564763632450092364177547),(657,98967590600871),(659,9335169517714377228403),(663,124808731189362),(665,136904298438801),(669,1121502421430042769),(670,138005152817266),(674,4169432588349073522705),(690,139104933027954),(703,1013397337870090382),(718,1071980968410489001),(720,842273746773524594),(729,136352327688256),(747,136905573720233),(750,837770146676269171),(758,6863013045421294633075),(760,1085495067303846033),(770,76171551124775457600716914),(774,1099002566443196530),(781,1139547610493157490),(783,1121511768487010418),(791,1139547609687883890),(793,100617193595030),(796,1139547609687761010),(804,16644685939),(813,16644489331),(817,127556637737075),(819,842273747041992818),(825,1121528810648805490),(827,34154552733070276633559054),(828,9298280537012527595635),(829,75564763627946491797192819),(830,119860928594035),(851,932345738851205255),(859,3383583),(862,8855301933380122583070),(863,3547423),(865,9335178538109181067445),(878,3547439),(894,3547457),(899,711649014735487006),(903,130857454813223),(905,3383643),(940,1080969473349263407),(969,7707939638875323974224144726057020),(988,111230473644536201537716272),(994,87971601719431),(1031,864771402066083904),(1034,113259496685702),(1044,34156139261156903793066016),(1060,105563720744993),(1072,11142342363015744405542),(1122,100616723611694),(1137,1080987069696835665),(1150,136905372745894),(1157,85222285762590),(1158,3383599),(1162,9150666055327558344870),(1168,113253657468971),(1169,11806425149669892284448),(1178,11806740428032691372064),(1182,100615985512590),(1186,1364608281359892494),(1194,14508844000472858901004302),(1202,3514721),(1219,123158188507169),(1229,16644686006),(1236,3416445),(1247,87420772114478),(1248,824241204979908742),(1256,19647258394225192422604814),(1261,132506319249577),(1281,3481969),(1282,1135030266030686301),(1284,1135020366264541245),(1288,71939129979843309844152458),(1300,2048207),(1307,1080977169931051089),(1325,1013416029702013078),(1327,16644686017),(1335,13577366650333239574576),(1351,136352328261805),(1367,1013397337668722827),(1370,2048241),(1403,932333094467485841),(1404,87421711687819),(1406,1121523862846480534),(1407,932332544376094859),(1426,119860727767244),(1436,9335178535360402260172),(1440,16980492475),(1444,1080950780377014302),(1473,136354475909320),(1475,14020088509751939129436),(1476,16175087817),(1485,1085487370924056752),(1486,14094360711),(1507,2398328957001978265617),(1522,1139547609687875765),(1524,842273746773524627),(1525,102816619479187),(1528,1130540411842740422),(1542,544757697290793402271590924428),(1548,819742003734659211),(1550,15571108047),(1612,1657454962584191024),(1613,1126006022265364637),(1614,19647258443765338347929626),(1615,9298023808193931870364),(1632,15168299174),(1639,842273747645841542),(1641,96718234826095207838384153),(1646,9150666048727602757678),(1647,101167352119342),(1653,1957934),(1655,927828394320977935),(1656,932325396946477086),(1674,1585335794821455904),(1698,824246152782233734),(1704,824246152782291087),(1706,109412078534791),(1720,1121502421899878560),(1731,837769589873303595),(1743,16108036281),(1771,16980517051),(1812,124806650757288),(1818,15973703867),(1826,6899906541816393212058),(1844,101167352037511),(1847,136350045986846),(1854,113261778665640),(1865,16175194158),(1879,1013416029702013070),(1899,1022417731935420554),(1928,136905372442797),(1933,12987489725868378169376),(1938,8265136755452319170704),(1943,981897978933895195),(1949,986401580642427014),(1980,1080977169930657839),(1996,869297544030847121),(2007,1135020366264803421),(2019,138554572914797),(2033,131405733748886),(2038,136355549823183),(2048,136349106462736),(2051,12987642854858214350880)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2546959 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x374346870f13a1 0x18c0068133027e 0x13410387b90b16 0x24f403a80570ea6) (w 0xa7c008801d06fe 0x401684e30bba 0x5c088803f00c2 0x2484435404d808a)) (q (w 0x243443080638002 0xce41a089230dea 0x8242bb819b05f2 0x19e08885ed0062) (w 0x3cbc03180731939 0x1a6000801d10d6 0xa7c00080670266 0x18401f802d009a))) (q (q (w 0x15a026c017008a 0x44403a8d510eb2 0x19e00088ac80c3 0x4452404d809a) (w 0x26fc4e0404d809a 0x44410681ad0132 0x5c026804500db 0x10945ce837e80ef)) (q (w 0x22c212408d895e 0x238c0c5806900e6 0x21ac45880630612 0x44414f8001003a) (w 0x5c03b802d008a 0x4440464063809a 0x88c09b88b280e7 0x21ac45388ab00d2)))) (q (q (q (w 0x1cc002829f0002 0x5c031802d008a 0x19c026800100ee 0x21aa00bc001114a) (w 0x8c40c4404d8002 0x19e0fd8d4480c7 0xa4c1cc8b4905d5 0x103407e81cf1002)) (q (w 0x46c085811302ce 0x1fec3f487eb0c7e 0x5400887ff0fce 0x11a03bcceb003a) (w 0x1dc022806d19d6 0x7400a8036808f 0x361c0938c9c802b 0x1f1c014839710aa))) (q (q (w 0x213406a865b053e 0xa6008801d109e 0x161201bc29f00d1 0x2e746cf833f0a5e) (w 0x75c24b8027004a 0xdc09981c30afe 0x5c00080730222 0x5c014802d007e)) (q (w 0x44568015008e 0x5e009801709c2 0x78405a81bb00b1 0xd1c230828502b6) (w 0x6400e81a7032a 0x56405140198022 0xa600b85910022 0xde01680010341))))) (q (q (q (q (w 0xda023c0110145 0x43f7801509c2 0x212416f8986806f 0x7400a8037032a) (w 0x70c0784015802e 0xfa01bc015002e 0x3c9460640298052 0xbf41128f11093a)) (q (w 0x84c0c98afd0082 0x17b409a859109c6 0x5c03281111a8a 0x5c06880010266) (w 0xa400a8047007e 0x16600a80470bba 0x75c0c8800d0149 0x444000801d03b6))) (q (q (w 0x4a416382fc80d3 0x44457e80cd05a6 0xfc02380170b22 0x1384034406d802a) (w 0x5402385dd00da 0xa60148059007e 0x19c04c81030409 0x17240148168807f)) (q (w 0xe640ef4047802e 0x443588b11166 0x1034000802d114a 0x11c00b85c90052) (w 0x6ca01bc03700b3 0x22c43e7809d0dee 0x5a415c804d0002 0x103401b802d00b2)))) (q (q (q (w 0x4c00b85c90052 0xa403d8016806f 0x4401f80f6809b 0x5c7498045002a) (w 0xa40888093041a 0xba008c015008a 0xdc00b804315f2 0xd2017c015008a)) (q (w 0x270414c8417043a 0xafc0b98185026a 0x9bc112849d01ea 0x1416986330282) (w 0x13400e82b30222 0x5c01b80290ce6 0x40088133005e 0x460238045002a))) (q (q (w 0x44026812f1165 0x7400c802d008e 0x5c01b80150002 0x175c29e89da8003) (w 0x19cc55a820305fa 0xa401b80450002 0x465a08001802e 0x200ac3b30001)) (q (w 0x50c00040178762 0x760a680008033 0x2014c1490001 0x4ec000402d828a) (w 0xd61c68000805f 0x201bc65f0001 0xe1c000403f8772 0x11633280008087)))))) (q (q (q (q (q (w 0x2023c3db0001 0x4e4000404d85de 0x19e0ae800080b3 0x2034c3af0001) (w 0xbb4000406d8756 0x1de1db800080e7 0x2045c3b50001 0x6dc000408d8b42)) (q (w 0x2465f28000811f 0x2049c2450001 0x103c000409597d2 0x27672280008133) (w 0x204fc60d0001 0x3cec00040a38c3e 0x2d67cc80008153 0x2053c0a70001))) (q (q (w 0x77400040bb9936 0x31e0f18000817b 0x2064cdd70001 0x199c00040cb97d6) (w 0x34671a8000819b 0x206ac0e10001 0x7b400040d784c6 0x36e28e800081b3)) (q (w 0x2038c0710001 0x7c400040b98172 0x226044800081bb 0x206fc2790001) (w 0x4ac00040e18cf6 0x39e174800081c7 0x2074c37d0001 0x7f400040eb83ce)))) (q (q (q (w 0x3be113800081db 0x2078c4b70001 0xc7400040af815e 0x86010800081e7) (w 0x2072c0e50001 0x1ac00040f5999e 0x2e005800080d7 0x2027c04f0001)) (q (w 0x52c00040fd84ea 0xd7408080888003 0x12241ab80888203 0x40e080805902da) (w 0x372057c63f015d 0x5c29141058cb6 0x167466f40178116 0x59c6758cdd122a))) (q (q (w 0x44c035868e8227 0x592035c10519d6 0x19c10389db0132 0x414035816700b2) (w 0x16405788c480b3 0x1ba02cc0dd020a 0xc643bc40678c86 0x1af43f987f90fe2)) (q (w 0x372035c7fb1002 0x81c02d406780ce 0xd5c0cb8103019a 0x33ac02c81670112) (w 0xe04383405b80ce 0x123a037c075027a 0xbc03789870a66 0x20c00f804f01ae))))) (q (q (q (q (w 0x45c14983410202 0x16c024811d0206 0x2241ab8ceb032e 0xbe033816700b2) (w 0x242c07680d102a9 0x1240178849027a 0x20c00f805b023a 0x45c14980750682)) (q (w 0x2241ab81970206 0x33ac033816700b2 0x1e4c05b40218042 0x1260228502805f) (w 0x13e29d80b51cf9 0x7ca02cc3371fd9 0x13a02dc73303de 0xf4053404f81e2))) (q (q (w 0x220201ec10b012a 0x1dc0a74067803e 0xd1440a838b0016 0x1f3a000c0370002) (w 0x141c287814f007e 0x4451838b0a96 0xdc00d803d0e52 0x8427180b9053e)) (q (w 0x38c000400b914e 0x9b400740018042 0xcc02e8091029e 0x2e742358507102a) (w 0xe2c33e854f0a96 0x44528037003e 0x6e09680b909c6 0x42c0478fe30195)))) (q (q (q (w 0x2ac07d820a8067 0x248c181834d00b6 0x1bf435f8a03126a 0xcc00d87290e46) (w 0x1f403f80011146 0x1eac005807519de 0x138c4538813114a 0x2e43238067006e)) (q (w 0x1924010812d0022 0x105c3314001915a 0x14c06d400b843a 0x19bc2838faf0092) (w 0x205405480ef0bea 0x22ac459804501b2 0x1ee42c5800b1e36 0x1ca439f87530ee2))) (q (q (w 0x9444528fc70172 0x3c6a005c8b3003e 0x1d44120896501ae 0x28241d1809704b2) (w 0x1b7449a89230742 0x191c190800b0dfa 0x22cc40988a70172 0x8400f82511102)) (q (w 0x409688ab114a 0x192427088ad0c92 0x5436140018fde 0xa0408e89448017) (w 0xb1c1328cef0086 0x3c4419782d30526 0x8240cd82fd0cf2 0x164447e80b917e2))))))) (q (q (q (q (q (q (w 0x4b41038ab50192 0x1fbc32480210002 0x203c04287828003 0x367c2c580a70a8a) (w 0xcdc60e88851116 0x7c01084e10552 0x3e44aa401585c6 0x330401e820905f6)) (q (w 0xa7c00dc021019e 0xce10380150042 0x367c3ac80a70371 0xcc19b8c1d0036) (w 0x54171801f0042 0xcbc0214015840e 0x405880148037 0x5600082a9025a))) (q (q (w 0x11401c80f50179 0x58400040338042 0x34544794039802a 0x2c9201fc8cd1182) (w 0x8cc80084871706 0x16cc064803f0e52 0x2e2446c882b003e 0x6c201fc63f040e)) (q (w 0x136c5cd83330166 0x2e2401f848300aa 0x81c20880cf1982 0x172c00a812d0042) (w 0x33c200ac0010072 0x440358657014e 0x33c60e805909c2 0x81c00a801f1fda)))) (q (q (q (w 0x4600085cf025a 0x5400082a91cdd 0xc2000c0130022 0x566a28011882e) (w 0x38417b82010249 0xa7c0614039817a 0x1d4088805700c2 0x37c64c88ac807f)) (q (w 0x76c04e800f0116 0x5e43ac88e30ea6 0x2040258041007e 0x24f407581d71a8a) (w 0x19dc075403f8172 0xce410480750682 0x30c0838095127a 0x198a01fc03f00e6))) (q (q (w 0xa6449e80271b3e 0xfc0038009043a 0xfe09680010042 0xb400081110029) (w 0xfc00ac029003a 0x11a201fc001025a 0x106022868d1422 0x44457f803b1a89)) (q (w 0xfc000803b85c6 0xb46a24043825a 0x4b417180430052 0xfe0098001007e) (w 0xfe01f81610c92 0x43400e802d0021 0x46014802d05ca 0x762021c0451569))))) (q (q (q (q (w 0xfc1038021015a 0x355401840498cb6 0x114004810f00a7 0x40108039008b) (w 0xfa02ac009000e 0x6c33c40438086 0x12c0ed8afd002e 0x354405c88fd0b22)) (q (w 0x63449e832101ee 0x17c417e40178222 0xe2c052822d0b22 0x5c00680730182) (w 0x24f4088803f0042 0x32410386490002 0x14a006c03f0092 0x10c0068009021a))) (q (q (w 0x82006c0010092 0x5e103800d037a 0x10200dc1250069 0x26c0e880390056) (w 0x8400b80070012 0x200bc00d0002 0xf2015c0170222 0xec07580510526)) (q (w 0x794010819300ea 0xac57f80f5067e 0x3400b803f0002 0x400680170d4e) (w 0x360248001002a 0x3200ac04b01c1 0x1b4007400d8026 0x3e0c680f101e6)))) (q (q (q (w 0x35c41b0823b0cf1 0x63c078804b001e 0x5e0e287c4801f 0xe2006c1a90019) (w 0x71c57b4015802a 0x3427086488057 0x2a3c0d58b9a806b 0x12e405384771fda)) (q (w 0x44401d8aff1382 0x3401582070042 0xd409680330002 0x6a019c0550057) (w 0xcfc2938a8f193e 0x1c02280311cd2 0x9401380e50012 0xcc270810d0326))) (q (q (w 0x3400080210056 0x42432180f6800f 0x296c7578023155e 0x7fa004c00d0002) (w 0x8c0e480a5001e 0x296c0848015006e 0x840de801f1d5e 0x296c7578023003e)) (q (w 0x24103800d0002 0x13840064007800e 0x24008865a8013 0x214a000c001000e) (w 0xeb2003c7ab0686 0xc45140098002 0x1c66986fb0012 0x22943d588531336)))))) (q (q (q (q (q (w 0x8407e88a71026 0x261c000807b0002 0x35460c40039102 0x3602384250242) (w 0x25940bd811d1e36 0x334c37a86fb0d6e 0x261c000802101fa 0x3fc45988a51102)) (q (w 0x401a007c8530f56 0x1bec0518965095e 0xb3416383d91c52 0x3c16981d90526) (w 0x1c07f8bc70f0e 0x22943d588531336 0x444089870042 0x266a001c7ef0006))) (q (q (w 0x4038800309c2 0x1e00080928007 0x6140408087018d 0x8f411b80c5017e) (w 0x20a42cc82490c36 0xe44215845d08aa 0x16ac34386391672 0x2c0048449000a)) (q (w 0xa7c00980470aca 0x2e010800101fa 0x28dc0328faf080d 0x1be44d48a0314de) (w 0x22cc4558cd30dee 0x2c45287ab10a6 0x3f414f80130006 0x266c01088810002)))) (q (q (q (w 0x1e4cd84e1000e 0xce40168ed700c5 0x3a408880bd011a 0x13400180470042) (w 0x1812005c001000e 0xb476b809f0caa 0x44405e808d0672 0x134023802101d2)) (q (w 0x1c001800b0002 0x1e0238a288007 0x12001c0010006 0x16000862f0012) (w 0x26001806914be 0x640bd83590f9d 0x7c000800d023a 0x2e00488b30006))) (q (q (w 0x13c0e5819d0f9d 0x8445180d30f0e 0x229400588b301fe 0x2445580ff0006) (w 0x1a3c2e488ad09c2 0x214c3d58001008e 0x26001801f0fde 0x260048a5f0005)) (q (w 0x1e0048001000d 0x402384af0545 0x173c03480048013 0x1600080470d1e) (w 0x22ca004c01d0011 0x2e0738391005e 0x238c4598f7914dd 0x280c4d4800b038a))))) (q (q (q (w 0x2dc2a587230e42 0x3f434785cf0042 0x2ec0048a050126 0x2e0028001008e) (w 0x153440a8017146d 0xa842778788801b 0x238c26c8a6f0942 0x28400b810f082e)) (q (w 0x26a44598b870c3a 0x1c8c39087131406 0xa4016800d0e3e 0x2dc010800b023a) (w 0x24c07e868f0b9e 0x11c05d8009140a 0x173c45280050002 0x1c00080470d1e))) (q (w 0x1c0bb80790006 0x16003817700be 0x11c34785cf10a5 0x14001801f0002) (w 0x26 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h39 h59 h76 h95 h97 h107 h108 h111 h115 h117 h128
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3980,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z910 82),(R u98 Z1737 98),Z2943⟩,⟨⟨Z328,(R Z4067 u39 39),Z328,Z328⟩,(R (R Z1154 u31 31) u55 55),Z2044,Z3223⟩,⟨Z524,(R u18 Z1297 18),(R Z2325 u111 111),Z3632⟩,⟨(R (R Z750 u31 31) u47 47),Z1490,(R (R u115 Z2641 115) u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4008 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,Z970,(R u98 Z1828 98),Z2972⟩,⟨⟨Z347,Z4101,Z347,Z347⟩,Z1192,Z2064,Z3335⟩,⟨Z622,Z1341,Z2359,Z3759⟩,⟨Z783,Z1513,Z2710,(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4027,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1023,(R (R Z1903 u97 97) u117 117),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z403,Z4131,Z403,Z403⟩,Z1218,(R u108 (R u98 Z2145 98) 108),Z3488⟩,⟨Z653,Z1394,Z2379,Z3813⟩,⟨Z806,Z1541,(R Z2800 u117 117),Z3941⟩⟩,⟨⟨⟨Z277,Z4047,Z277,Z277⟩,(R u18 Z1094 18),Z1991,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z447 65),(R Z4158 u117 117),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1259,(R u108 (R u107 Z2255 107) 108),Z3559⟩,⟨Z701,Z1438,(R u34 (R u18 Z2557 18) 34),Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),Z1649,Z2898,Z3961⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3984,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2948⟩,⟨⟨Z332,(R Z4074 u117 117),Z332,Z332⟩,(R Z1177 u95 95),Z2051,(R Z3227 u128 128)⟩,⟨(R u107 Z551 107),(R u18 Z1308 18),Z2330,Z3641⟩,⟨Z761,(R Z1495 u95 95),(R (R u115 Z2646 115) u123 123),Z3908⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4012,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z981 18),(R u98 Z1838 98),Z2994⟩,⟨⟨Z351,(R Z4107 u39 39),Z351,Z351⟩,Z1199,(R u107 Z2093 107),Z3375⟩,⟨Z630,(R u59 Z1356 59),Z2364,Z3764⟩,⟨Z787,Z1527,(R (R Z2726 u55 55) u61 61),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4032,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1043,(R u34 Z1924 34),(R u59 Z3073 59)⟩,⟨⟨(R u1 Z411 1),Z4137,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1225,(R u108 (R u98 Z2157 98) 108),Z3495⟩,⟨Z658,Z1406,(R (R (R Z2456 u44 44) u47 47) u64 64),Z3826⟩,⟨Z813,Z1547,(R u127 (R u115 Z2837 115) 127),Z3945⟩⟩,⟨⟨⟨Z288,Z4051,Z288,Z288⟩,(R u82 Z1108 82),(R Z2010 u111 111),Z3177⟩,⟨⟨Z455,Z4162,Z455,Z455⟩,Z1268,(R u108 (R Z2275 u76 76) 108),Z3589⟩,⟨Z713,(R Z1445 u76 76),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z1657 u95 95) u128 128),(R Z2907 u128 128),Z3965⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,Z951,(R u115 (R u107 Z1789 107) 115),Z2958⟩,⟨⟨Z336,Z4078,Z336,Z336⟩,(R Z1181 u95 95),Z2055,Z3317⟩,⟨(R u107 Z557 107),(R u82 Z1323 82),Z2335,Z3703⟩,⟨(R (R Z775 u95 95) u111 111),Z1500,(R u115 Z2678 115),Z3914⟩⟩,⟨⟨⟨Z186,Z4017,Z186,Z186⟩,(R u82 Z998 82),Z1872,Z3003⟩,⟨⟨Z379,(R Z4112 u39 39),Z379,Z379⟩,Z1210,(R u107 Z2103 107),Z3437⟩,⟨Z634,Z1370,Z2369,Z3794⟩,⟨Z791,Z1532,Z2767,(R Z3932 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4036,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R u98 Z1938 98),(R u108 Z3111 108)⟩,⟨⟨(R u1 Z423 1),(R Z4144 u117 117),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1229,(R u108 (R u107 Z2198 107) 108),Z3505⟩,⟨Z664,Z1413,(R (R Z2461 u44 44) u64 64),Z3831⟩,⟨Z823,Z1606,(R u127 (R u115 Z2850 115) 127),Z3951⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4057,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u82 Z1115 82),Z2028,(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z504,Z4166,Z504,Z504⟩,Z1277,(R (R Z2300 u47 47) u61 61),Z3596⟩,⟨Z721,(R (R Z1469 u31 31) u61 61),(R u115 Z2623 115),Z3879⟩,⟨(R u18 Z891 18),(R u34 Z1714 34),(R Z2911 u128 128),Z3971⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3998,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u115 Z961 115),(R u34 Z1811 34),(R Z2962 u123 123)⟩,⟨⟨Z343,(R Z4093 u117 117),Z343,Z343⟩,Z1188,Z2059,Z3323⟩,⟨(R Z588 u44 44),(R u82 Z1331 82),Z2345,Z3739⟩,⟨Z779,Z1504,(R u115 Z2682 115),(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4022 u39 39),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1008 82),Z1882,Z3015⟩,⟨⟨Z399,Z4126,Z399,Z399⟩,Z1214,Z2117,Z3462⟩,⟨Z648,(R (R Z1390 u95 95) u123 123),Z2375,Z3803⟩,⟨Z795,Z1536,Z2793,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4042,(R Z270 u2 2),(R Z270 u2 2)⟩,Z1076,(R u98 Z1948 98),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4149,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1233,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3540⟩,⟨Z670,Z1425,Z2488,Z3849⟩,⟨(R Z828 u76 76),(R (R Z1631 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z3957⟩⟩,⟨⟨⟨Z305,Z4062,Z305,Z305⟩,Z1126,Z2040,Z3211⟩,⟨Z512,Z1286,Z2311,Z3617⟩,⟨Z735,Z1478,(R u115 Z2632 115),Z3897⟩,⟨(R u82 Z903 82),(R u34 Z1720 34),(R u59 Z2916 59),(R Z3976 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3981,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z912 82),(R u98 Z1739 98),Z2945⟩,⟨⟨Z329,Z4069,Z329,Z329⟩,(R (R Z1155 u31 31) u55 55),Z2045,(R Z3224 u128 128)⟩,⟨Z529,(R u18 Z1299 18),(R Z2326 u111 111),Z3633⟩,⟨Z751,Z1492,(R (R u115 Z2642 115) u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4009,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),(R u98 Z1829 98),Z2978⟩,⟨⟨Z348,(R Z4104 u39 39),Z348,Z348⟩,Z1196,Z2070,Z3337⟩,⟨Z625,(R u59 Z1345 59),Z2361,Z3761⟩,⟨Z784,Z1515,(R (R Z2721 u55 55) u61 61),(R Z3923 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4029 u117 117),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1025,(R (R Z1904 u97 97) u117 117),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z404,Z4132,Z404,Z404⟩,Z1222,(R u98 Z2148 98),Z3489⟩,⟨Z654,Z1400,Z2380,Z3814⟩,⟨Z807,Z1542,(R Z2801 u117 117),Z3942⟩⟩,⟨⟨⟨Z281,Z4048,Z281,Z281⟩,(R u18 Z1095 18),(R Z2005 u111 111),(R u127 Z3163 127)⟩,⟨⟨(R u65 Z449 65),(R Z4159 u117 117),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1262,(R u108 (R u107 Z2257 107) 108),Z3560⟩,⟨Z705,(R Z1441 u76 76),(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1654 u95 95) u128 128),Z2901,Z3962⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3985,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z941 u51 51),(R u107 Z1777 107),Z2955⟩,⟨⟨Z333,Z4075,Z333,Z333⟩,Z1178,Z2052,(R Z3229 u128 128)⟩,⟨(R u107 Z554 107),(R u82 Z1316 82),Z2331,Z3661⟩,⟨(R Z772 u111 111),(R Z1496 u95 95),Z2647,Z3909⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z983 18),(R u108 (R u98 Z1839 98) 108),Z2995⟩,⟨⟨Z352,(R (R Z4109 u39 39) u117 117),Z352,Z352⟩,Z1200,(R u107 Z2094 107),Z3395⟩,⟨Z631,(R u59 Z1357 59),Z2365,Z3773⟩,⟨Z788,Z1528,Z2753,(R (R Z3928 u39 39) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4033,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1046,(R u98 Z1932 98),(R u59 Z3075 59)⟩,⟨⟨(R u1 Z414 1),Z4138,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1226,(R u108 (R u98 Z2158 98) 108),Z3496⟩,⟨Z659,Z1407,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3827⟩,⟨Z817,Z1548,(R u127 Z2840 127),Z3946⟩⟩,⟨⟨⟨Z293,(R Z4053 u39 39),Z293,Z293⟩,(R u82 Z1109 82),Z2011,Z3194⟩,⟨⟨Z459,Z4163,Z459,Z459⟩,Z1271,Z2276,Z3591⟩,⟨Z718,(R Z1446 u76 76),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2908,Z3966⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3993 u39 39),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u115 Z952 115),(R u107 Z1790 107),(R Z2959 u123 123)⟩,⟨⟨Z340,(R Z4079 u39 39),Z340,Z340⟩,Z1182,Z2056,Z3318⟩,⟨(R u107 Z558 107),(R u82 Z1325 82),Z2339,Z3733⟩,⟨(R (R Z776 u95 95) u111 111),Z1501,(R u115 Z2679 115),Z3915⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u76 76),Z4018,(R (R Z191 u66 66) u76 76),(R (R Z191 u66 66) u76 76)⟩,(R u82 Z999 82),(R Z1874 u39 39),Z3004⟩,⟨⟨Z387,(R Z4113 u39 39),Z387,Z387⟩,Z1211,(R u107 Z2106 107),Z3452⟩,⟨Z645,Z1375,Z2370,Z3799⟩,⟨Z792,Z1533,Z2768,(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4038 u39 39),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,(R u98 Z1942 98),Z3112⟩,⟨⟨(R u1 Z426 1),Z4146,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1230,(R u108 (R u107 Z2200 107) 108),Z3521⟩,⟨Z665,Z1418,(R u108 Z2474 108),Z3832⟩,⟨(R Z824 u76 76),(R (R Z1628 u31 31) u64 64),(R u127 Z2852 127),Z3952⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4058,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z1119 82),Z2029,(R (R Z3200 u61 61) u64 64)⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4167,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,Z1280,(R (R Z2302 u47 47) u61 61),Z3613⟩,⟨Z722,(R (R Z1470 u31 31) u61 61),(R u115 Z2624 115),Z3881⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1715 34),Z2912,Z3972⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4000,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u115 Z962 115),(R u34 Z1812 34),(R Z2964 u123 123)⟩,⟨⟨Z344,Z4095,Z344,Z344⟩,Z1189,Z2061,Z3325⟩,⟨(R Z590 u44 44),(R u82 Z1332 82),Z2356,Z3741⟩,⟨Z780,Z1507,Z2690,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4024,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1009 82),Z1887,Z3016⟩,⟨⟨Z400,(R Z4128 u117 117),Z400,Z400⟩,Z1215,(R u34 Z2125 34),Z3464⟩,⟨Z650,(R Z1391 u123 123),Z2376,Z3806⟩,⟨Z796,Z1538,Z2794,(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4043,(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1081 18),(R u98 Z1949 98),(R u127 Z3151 127)⟩,⟨⟨(R u65 Z441 65),Z4150,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1234,(R u108 (R u107 Z2250 107) 108),Z3542⟩,⟨Z671,Z1427,(R Z2512 u51 51),Z3850⟩,⟨(R Z829 u76 76),(R Z1632 u64 64),(R (R Z2883 u55 55) u64 64),Z3958⟩⟩,⟨⟨⟨Z308,Z4063,Z308,Z308⟩,Z1129,Z2041,Z3212⟩,⟨Z513,Z1287,Z2319,Z3618⟩,⟨(R (R Z747 u31 31) u47 47),Z1479,(R u115 Z2633 115),Z3899⟩,⟨(R u82 Z906 82),(R u34 (R Z1729 u2 2) 34),Z2922,Z3977⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3982,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u98 Z1740 98),Z2946⟩,⟨⟨Z330,Z4070,Z330,Z330⟩,Z1161,Z2046,(R Z3225 u128 128)⟩,⟨(R Z536 u43 43),(R u18 Z1303 18),(R Z2328 u111 111),Z3635⟩,⟨Z752,Z1493,(R (R u115 Z2644 115) u123 123),Z3904⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4010,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),(R u108 (R u98 Z1836 98) 108),Z2989⟩,⟨⟨Z349,(R Z4105 u39 39),Z349,Z349⟩,Z1197,(R Z2088 u43 43),Z3339⟩,⟨Z626,(R u59 Z1350 59),Z2362,Z3762⟩,⟨Z785,Z1516,(R (R Z2722 u55 55) u61 61),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4030,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1032,Z1905,(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z405,Z4134,Z405,Z405⟩,Z1223,(R u98 Z2151 98),Z3491⟩,⟨Z656,Z1401,Z2381,Z3817⟩,⟨Z811,Z1545,(R Z2802 u117 117),Z3943⟩⟩,⟨⟨⟨Z282,Z4049,Z282,Z282⟩,(R u82 Z1103 82),(R Z2008 u111 111),(R u127 Z3166 127)⟩,⟨⟨(R u65 Z450 65),(R Z4160 u117 117),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1264,(R u108 Z2261 108),Z3561⟩,⟨Z707,(R Z1443 u76 76),(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1655 u95 95) u128 128),Z2904,Z3963⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3986,(R u65 Z28 65),(R u65 Z28 65)⟩,Z948,(R u115 Z1778 115),Z2956⟩,⟨⟨Z334,Z4076,Z334,Z334⟩,(R Z1179 u95 95),Z2053,(R u127 Z3254 127)⟩,⟨Z555,(R u82 Z1319 82),Z2332,Z3665⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1497 u95 95),Z2665,Z3911⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),(R u108 (R u98 Z1840 98) 108),Z2997⟩,⟨⟨Z353,(R Z4110 u39 39),Z353,Z353⟩,Z1201,Z2096,Z3399⟩,⟨Z632,(R u59 Z1361 59),Z2367,Z3774⟩,⟨Z789,Z1529,Z2755,(R Z3930 u76 76)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4034,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1051,(R u98 Z1936 98),(R u59 Z3080 59)⟩,⟨⟨(R u1 Z417 1),Z4139,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1227,(R u98 Z2160 98),Z3498⟩,⟨Z660,Z1411,(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨Z818,Z1551,(R u127 Z2841 127),Z3947⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4055,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u82 Z1113 82),Z2025,Z3197⟩,⟨⟨Z460,Z4164,Z460,Z460⟩,Z1273,(R (R Z2297 u47 47) u61 61),Z3594⟩,⟨Z719,Z1447,(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨(R u18 Z887 18),(R u34 (R u1 Z1668 1) 34),(R Z2909 u128 128),Z3967⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z3994 u39 39),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u115 Z953 115),(R u115 Z1791 115),(R Z2960 u123 123)⟩,⟨⟨Z341,Z4083,Z341,Z341⟩,Z1184,Z2057,Z3319⟩,⟨(R Z559 u76 76),(R u82 Z1328 82),Z2341,Z3735⟩,⟨Z777,Z1502,(R u115 Z2680 115),Z3916⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u76 76),Z4019,(R (R Z193 u66 66) u76 76),(R (R Z193 u66 66) u76 76)⟩,(R u82 Z1000 82),(R Z1875 u39 39),Z3007⟩,⟨⟨Z388,Z4124,Z388,Z388⟩,Z1212,Z2109,Z3458⟩,⟨Z646,Z1381,Z2371,Z3800⟩,⟨Z793,Z1534,Z2776,(R (R Z3935 u76 76) u117 117)⟩⟩,⟨⟨⟨Z244,Z4040,Z244,Z244⟩,(R Z1072 u117 117),(R u98 Z1943 98),(R u108 Z3113 108)⟩,⟨⟨(R u65 Z434 65),Z4147,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1231,(R u108 (R u107 Z2205 107) 108),Z3536⟩,⟨Z666,Z1421,(R u108 Z2479 108),Z3847⟩,⟨(R Z825 u76 76),(R (R Z1629 u31 31) u64 64),Z2859,Z3954⟩⟩,⟨⟨⟨Z300,(R Z4060 u117 117),Z300,Z300⟩,(R u82 Z1120 82),Z2031,(R (R Z3201 u61 61) u64 64)⟩,⟨(R (R Z509 u66 66) u76 76),Z1282,Z2308,Z3614⟩,⟨Z723,(R (R Z1471 u31 31) u61 61),(R u115 Z2627 115),(R Z3895 u76 76)⟩,⟨(R u82 Z901 82),(R u34 Z1716 34),(R u59 Z2914 59),Z3973⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4003,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u115 Z963 115),(R u34 Z1815 34),Z2965⟩,⟨⟨Z345,Z4097,Z345,Z345⟩,Z1190,Z2062,Z3327⟩,⟨Z618,(R u82 Z1334 82),Z2357,Z3756⟩,⟨Z781,Z1509,Z2691,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4025,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1010 82),Z1893,Z3017⟩,⟨⟨Z401,Z4129,Z401,Z401⟩,Z1216,(R u34 Z2126 34),Z3465⟩,⟨Z651,(R (R Z1392 u95 95) u123 123),Z2377,Z3808⟩,⟨Z797,Z1539,Z2795,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z275,(R Z4045 u117 117),Z275,Z275⟩,(R u18 Z1083 18),(R u98 Z1950 98),(R u127 Z3153 127)⟩,⟨⟨(R u65 Z443 65),Z4151,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1235,(R u108 (R u107 Z2252 107) 108),Z3543⟩,⟨Z694,Z1429,(R (R Z2539 u97 97) u117 117),Z3852⟩,⟨(R u18 (R u1 Z833 1) 18),Z1643,(R (R Z2884 u55 55) u64 64),Z3959⟩⟩,⟨⟨⟨Z314,Z4064,Z314,Z314⟩,(R (R Z1151 u31 31) u55 55),Z2042,Z3221⟩,⟨Z517,(R u18 Z1290 18),(R Z2323 u111 111),Z3619⟩,⟨(R (R Z748 u31 31) u47 47),Z1480,(R u115 Z2636 115),Z3900⟩,⟨(R u82 Z907 82),(R u98 Z1735 98),(R u59 Z2927 59),Z3978⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3983,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 (R Z916 u66 66) 82),(R u98 Z1742 98),Z2947⟩,⟨⟨Z331,Z4072,Z331,Z331⟩,Z1167,Z2047,(R Z3226 u128 128)⟩,⟨Z550,(R u18 Z1306 18),Z2329,Z3639⟩,⟨Z755,(R Z1494 u95 95),(R (R u115 Z2645 115) u123 123),(R Z3906 u39 39)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4011,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z974 18),(R u98 Z1837 98),Z2992⟩,⟨⟨Z350,(R Z4106 u39 39),Z350,Z350⟩,Z1198,(R u107 Z2091 107),Z3372⟩,⟨Z628,(R u59 Z1351 59),Z2363,Z3763⟩,⟨Z786,Z1519,(R (R Z2724 u55 55) u61 61),(R Z3925 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4031,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1038,(R u34 Z1916 34),Z3071⟩,⟨⟨Z406,(R Z4136 u117 117),Z406,Z406⟩,Z1224,(R u108 (R u98 Z2154 98) 108),Z3493⟩,⟨Z657,Z1404,Z2435,Z3823⟩,⟨Z812,Z1546,(R Z2804 u117 117),Z3944⟩⟩,⟨⟨⟨Z287,Z4050,Z287,Z287⟩,(R u82 Z1107 82),(R Z2009 u111 111),(R Z3175 u117 117)⟩,⟨⟨(R u65 Z452 65),(R Z4161 u117 117),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1265,(R u108 Z2266 108),Z3582⟩,⟨Z709,(R Z1444 u76 76),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1656 u95 95) u128 128),(R Z2906 u128 128),Z3964⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3988,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u115 Z950 115),(R u115 (R u107 Z1780 107) 115),Z2957⟩,⟨⟨Z335,Z4077,Z335,Z335⟩,(R Z1180 u95 95),Z2054,(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨(R u107 Z556 107),(R u82 Z1322 82),Z2333,Z3697⟩,⟨(R (R Z774 u95 95) u111 111),(R Z1499 u95 95),(R Z2671 u51 51),(R Z3913 u117 117)⟩⟩,⟨⟨⟨Z139,Z4016,Z139,Z139⟩,(R u82 Z997 82),Z1852,Z2998⟩,⟨⟨Z377,(R Z4111 u39 39),Z377,Z377⟩,Z1202,(R u107 Z2102 107),Z3424⟩,⟨Z633,Z1369,Z2368,Z3793⟩,⟨Z790,Z1530,Z2762,(R Z3931 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4035,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1052,(R u98 Z1937 98),(R (R Z3097 u44 44) u64 64)⟩,⟨⟨(R u1 Z420 1),Z4140,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1228,(R u98 Z2161 98),Z3500⟩,⟨Z663,Z1412,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3830⟩,⟨Z819,Z1552,(R u127 (R u115 Z2849 115) 127),(R Z3949 u39 39)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4056,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u82 Z1114 82),Z2026,(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z491,Z4165,Z491,Z491⟩,Z1274,(R (R Z2299 u47 47) u61 61),Z3595⟩,⟨Z720,Z1455,(R u115 Z2621 115),Z3878⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1669 1) 34),(R Z2910 u128 128),(R Z3969 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3997,(R u1 Z99 1),(R u1 Z99 1)⟩,Z960,(R u115 (R u107 Z1792 107) 115),(R Z2961 u123 123)⟩,⟨⟨Z342,Z4085,Z342,Z342⟩,Z1187,Z2058,Z3321⟩,⟨Z568,(R u82 Z1329 82),Z2343,Z3738⟩,⟨Z778,Z1503,(R u115 Z2681 115),Z3917⟩⟩,⟨⟨⟨Z194,Z4020,Z194,Z194⟩,(R u82 Z1007 82),Z1880,Z3013⟩,⟨⟨Z389,Z4125,Z389,Z389⟩,Z1213,(R Z2115 u97 97),Z3460⟩,⟨Z647,(R (R Z1389 u95 95) u123 123),Z2374,Z3801⟩,⟨Z794,Z1535,Z2778,(R Z3936 u76 76)⟩⟩,⟨⟨⟨Z247,Z4041,Z247,Z247⟩,(R Z1074 u117 117),(R u98 Z1944 98),(R u108 Z3117 108)⟩,⟨⟨(R u65 Z437 65),Z4148,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1232,(R u107 Z2211 107),Z3538⟩,⟨Z669,Z1424,(R (R Z2485 u111 111) u128 128),Z3848⟩,⟨(R Z826 u76 76),(R (R Z1630 u31 31) u64 64),(R (R Z2880 u55 55) u64 64),(R Z3956 u117 117)⟩⟩,⟨⟨⟨Z302,Z4061,Z302,Z302⟩,(R u82 Z1121 82),Z2039,Z3210⟩,⟨(R (R Z511 u66 66) u76 76),Z1285,Z2309,Z3615⟩,⟨Z724,(R (R Z1473 u31 31) u61 61),(R u115 Z2630 115),Z3896⟩,⟨(R u82 Z902 82),(R u34 Z1719 34),(R u59 Z2915 59),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4004,(R u65 Z117 65),(R u65 Z117 65)⟩,Z964,(R u108 (R u98 Z1827 98) 108),Z2966⟩,⟨⟨Z346,Z4099,Z346,Z346⟩,Z1191,Z2063,Z3328⟩,⟨Z621,Z1337,Z2358,Z3758⟩,⟨Z782,Z1510,Z2699,(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4026,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),(R (R Z1901 u97 97) u117 117),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z402,Z4130,Z402,Z402⟩,Z1217,(R u34 Z2135 34),Z3467⟩,⟨Z652,(R (R Z1393 u95 95) u123 123),Z2378,Z3809⟩,⟨Z805,Z1540,Z2799,Z3940⟩⟩,⟨⟨⟨Z276,Z4046,Z276,Z276⟩,(R u18 Z1087 18),Z1955,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1248,(R u108 (R u107 Z2254 107) 108),Z3553⟩,⟨Z695,Z1433,(R u34 (R u18 Z2551 18) 34),Z3854⟩,⟨(R u18 (R u1 Z836 1) 18),Z1644,Z2897,Z3960⟩⟩,⟨⟨⟨Z317,Z4065,Z317,Z317⟩,(R (R Z1153 u31 31) u55 55),Z2043,Z3222⟩,⟨Z518,(R u18 Z1293 18),(R Z2324 u111 111),Z3620⟩,⟨(R (R Z749 u31 31) u47 47),Z1482,(R u115 Z2639 115),Z3901⟩,⟨(R u82 Z909 82),(R u98 Z1736 98),(R u59 Z2928 59),Z3979⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
