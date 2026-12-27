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
private def s2546959 : Store4 := (node (node (node (node (node (lf 90119) (lf 11879653543) (lf 5436432399) (lf 139105067180253)) (node (lf 2080514063) (lf 132504104607919) (lf 6510288969) (lf 3350935)) (node (lf 819742003734659206) (lf 1515577) (lf 123709555343520) (lf 119856431841296)) (node (lf 87971601793174) (lf 1441187618913452080) (lf 138005152948435) (lf 138553498501216))) (node (node (lf 13355786375) (lf 96218878664843) (lf 132506252353737) (lf 3293443)) (node (lf 783713206245908614) (lf 32439284441139) (lf 138003407855819) (lf 3457359)) (node (lf 87421711769747) (lf 1116998273120764072) (lf 130857454583974) (lf 136349911810076)) (node (lf 6509830173) (lf 14228750536) (lf 68727329415221) (lf 6509830173))) (node (node (lf 2885787659) (lf 11879686285) (lf 133605361361107) (lf 3391773)) (node (lf 5570224147) (lf 1089973376486105234) (lf 123709890978005) (lf 3539297)) (node (lf 6862900449933387776138) (lf 1126002723126591642) (lf 68727060930605) (lf 102266795671606)) (node (lf 123708011454621) (lf 15638012103) (lf 991287) (lf 123708011454621))) (node (node (lf 9887797121271134789642) (lf 1450033) (lf 14564368533) (lf 3309863)) (node (lf 3556941843) (lf 1499191) (lf 9298167940976811344076) (lf 3449251)) (node (lf 8117288054694580748428) (lf 103916399599773) (lf 1657386792527921200) (lf 138550948364346)) (node (lf 1324087979945549830) (lf 14631395466) (lf 136905573990584) (lf 1324087979945549830)))) (node (node (node (lf 1204363) (lf 12416589993) (lf 183623408467982) (lf 139104127525053)) (node (lf 3154370575) (lf 132503030833297) (lf 15101272265) (lf 3506497)) (node (lf 10330573028833030750216) (lf 4362543145) (lf 15638225095) (lf 133050571571216)) (node (lf 1318945) (lf 106115557171377) (lf 134706483585203) (lf 2064508))) (node (node (lf 11208417415) (lf 102266125508746) (lf 1080987069898653896) (lf 3514795)) (node (lf 82209907429036952849072136) (lf 11289920813158069854226) (lf 1126020867820175514) (lf 3293523)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 1621361843598065704) (lf 105563719991326)) (node (lf 4362346513) (lf 13490512007) (lf 136905641320661) (lf 4362346513))) (node (node (lf 10403029131) (lf 15906218125) (lf 133605361344659) (lf 3408159)) (node (lf 10403094675) (lf 7852204085) (lf 139103053766869) (lf 3178861)) (node (lf 8043618171440365453450) (lf 68723839311931) (lf 139104396091565) (lf 1490998)) (node (lf 1008911880453079196) (lf 14027399305) (lf 8121131113) (lf 1008911880453079196))) (node (node (lf 95118293049483) (lf 62126769446959) (lf 9003002018649834406036) (lf 3408175)) (node (lf 116560313417877) (lf 3691405351) (lf 9298154428528259072156) (lf 3391869)) (node (lf 8117414157133615890572) (lf 139101174472885) (lf 132506789224625) (lf 131954281152576)) (node (lf 11342766215) (lf 7315496973) (lf 16980599003) (lf 11342766215)))) (node (node (node (lf 1543626759) (lf 15637881001) (lf 6510223433) (lf 1139548160517701820)) (node (lf 96216999387271) (lf 132504104607889) (lf 136904298930377) (lf 3195205)) (node (lf 50029725442067) (lf 136901614297269) (lf 15637995687) (lf 100066027552796)) (node (lf 2214846481) (lf 106115490054320) (lf 133605898215603) (lf 136355683172466))) (node (node (lf 1140924423) (lf 7315234859) (lf 1080987069898621072) (lf 3375377)) (node (lf 114910844690577) (lf 133603213615283) (lf 53332555817037) (lf 3539291)) (node (lf 120409073885339) (lf 138001394393259) (lf 16712016073) (lf 131951999451166)) (node (lf 88521357631633) (lf 7047028807) (lf 139104933028053) (lf 88521357631633))) (node (node (lf 11476787339) (lf 1360113478899417102) (lf 5973385237) (lf 3522847)) (node (lf 12013723795) (lf 12148170901) (lf 139103053766813) (lf 3375473)) (node (lf 85837127663781805736280076) (lf 68723839311901) (lf 138554573168812) (lf 138550679928886)) (node (lf 160532187676712) (lf 8560262142083443769480) (lf 8121032761) (lf 160532187676712))) (node (node (lf 112711552868493) (lf 62126769446929) (lf 14161600663) (lf 3277107)) (node (lf 3691241495) (lf 101717107957911) (lf 1585320401323098144) (lf 3539325)) (node (lf 1288047087694561294) (lf 139100905971869) (lf 1085498367650955440) (lf 1785946)) (node (lf 12282290311) (lf 13758980237) (lf 16846119099) (lf 12282290311)))) (node (node (node (lf 4765048839) (lf 32438747504683) (lf 62128917192721) (lf 3162371)) (node (lf 6420178585566483398790) (lf 8855301943827497320592) (lf 1558296054712647706) (lf 3342663)) (node (lf 32437673615371) (lf 136902151184565) (lf 16040648871) (lf 123155772080156)) (node (lf 53328528793617) (lf 178126521466952) (lf 1099011914909499570) (lf 53328528793617))) (node (node (lf 109962438189190) (lf 11879686315) (lf 1522279351851835410) (lf 3424537)) (node (lf 7674638256168252850316) (lf 133602945163411) (lf 68725987057749) (lf 3408225)) (node (lf 120407194820747) (lf 846779546229620890) (lf 136904835670185) (lf 105564793733166)) (node (lf 123705863954577) (lf 7047159881) (lf 1117027414004367540) (lf 123705863954577))) (node (node (lf 13624500363) (lf 1071953480082866342) (lf 16443416787) (lf 3309861)) (node (lf 14161436819) (lf 16443187381) (lf 123709890863261) (lf 3539313)) (node (lf 103914654638229) (lf 106115557187741) (lf 16175194287) (lf 1523770)) (node (lf 12081004712) (lf 1486237360156401674) (lf 136905641107641) (lf 12081004712))) (node (node (lf 918828891648401546) (lf 106114751783081) (lf 14497136790) (lf 3506491)) (node (lf 100615985488007) (lf 101167352135830) (lf 123709890896033) (lf 95667175669776)) (node (lf 88521357582479) (lf 9298010295745849426076) (lf 7852679219) (lf 1835104)) (node (lf 7046766631) (lf 15906611405) (lf 1711436585662906428) (lf 7046766631))))) (node (node (node (node (lf 141838208024582) (lf 12416524455) (lf 183623811153990) (lf 139104664527069)) (node (lf 3154255887) (lf 132503030849681) (lf 8120967257) (lf 3375425)) (node (lf 5972877321) (lf 4362543159) (lf 1013430876934635680) (lf 123154966773776)) (node (lf 87971601793166) (lf 1441187618913452064) (lf 138005152948403) (lf 1966192))) (node (node (lf 10134610055) (lf 102815948431499) (lf 123709085524113) (lf 3326211)) (node (lf 783713206178758790) (lf 32439284424723) (lf 1126020867820241098) (lf 3490127)) (node (lf 87421711769739) (lf 1531963) (lf 130857051930790) (lf 138548935098396)) (node (lf 35736342732817) (lf 1630279) (lf 68727597867093) (lf 35736342732817))) (node (node (lf 5033287691) (lf 15906250925) (lf 16309248211) (lf 3490077)) (node (lf 5570453523) (lf 1482805) (lf 123709890977997) (lf 3178857)) (node (lf 8043492070650799079562) (lf 1548349) (lf 1639371844329504812) (lf 105565330604086)) (node (lf 123708011454609) (lf 13490512009) (lf 942135) (lf 123708011454609))) (node (node (lf 86321394720907) (lf 35737416622125) (lf 16443482325) (lf 3162411)) (node (lf 5704491029) (lf 3825655859) (lf 8265136760400524181660) (lf 3187075)) (node (lf 8117414157133615939732) (lf 139100906021037) (lf 1657386792527724592) (lf 119859653066816)) (node (lf 100617059377319) (lf 1679437) (lf 1121530463204868280) (lf 100617059377319)))) (node (node (node (lf 9799024774) (lf 11879653513) (lf 1712209) (lf 1139548161054703836)) (node (lf 87420906365067) (lf 106114751733905) (lf 16711950553) (lf 3522881)) (node (lf 1269787) (lf 66524816023593) (lf 15638225063) (lf 136349106503696)) (node (lf 2214846493) (lf 106115557171361) (lf 138005018599635) (lf 133057014022256))) (node (node (lf 13355901063) (lf 1417261) (lf 1008921229187940496) (lf 3547567)) (node (lf 114909770817679) (lf 102816619602099) (lf 1126020317460381850) (lf 3359067)) (node (lf 120407060603027) (lf 103916399648939) (lf 16712081641) (lf 119857371365406)) (node (lf 6509830161) (lf 1630343) (lf 136905641320629) (lf 6509830161))) (node (node (lf 11476770955) (lf 8707709976289488486540) (lf 1089990970819895442) (lf 3440927)) (node (lf 12013707411) (lf 7852171285) (lf 121510733455517) (lf 3244397)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 132507057627309) (lf 131953610063926)) (node (lf 1008911880453079184) (lf 15638143177) (lf 8121131097) (lf 1008911880453079184))) (node (node (lf 112710479093899) (lf 62125695688721) (lf 14564352199) (lf 3457327)) (node (lf 1237015) (lf 3691405335) (lf 9298167940976408625308) (lf 3416479)) (node (lf 1302559) (lf 106115557073053) (lf 1085498367919587536) (lf 136352327729216)) (node (lf 100617059360903) (lf 14027432139) (lf 16980598971) (lf 100617059360903)))) (node (node (node (lf 2617368583) (lf 15637749897) (lf 7584096337) (lf 1139544861982818492)) (node (lf 96217938927759) (lf 7084346957107568115856) (lf 1117015867454554312) (lf 3227973)) (node (lf 50031738724379) (lf 106115288719529) (lf 16040878279) (lf 102265050841116)) (node (lf 4362346527) (lf 106115490054304) (lf 1126034063570518226) (lf 138554706460786))) (node (node (lf 2751602697) (lf 3288702989) (lf 1728595) (lf 3490065)) (node (lf 6493974569610265067656) (lf 133602810945683) (lf 68725987057755) (lf 3244381)) (node (lf 102815008776339) (lf 102816351084699) (lf 16712016041) (lf 133051511095326)) (node (lf 106113677910173) (lf 4899528713) (lf 139104933028021) (lf 106113677910173))) (node (node (lf 13624270987) (lf 1360113478899384334) (lf 7852433429) (lf 3178789)) (node (lf 14161207443) (lf 16443154611) (lf 139103322218709) (lf 3457393)) (node (lf 121506840682651) (lf 95509714816837451367415836) (lf 131957301805228) (lf 105565599039546)) (node (lf 1417385) (lf 1663051) (lf 8120901689) (lf 1417385))) (node (node (lf 112711552966797) (lf 106114751783085) (lf 14497235142) (lf 3309875)) (node (lf 100615985488019) (lf 101717107859607) (lf 1585320401323032608) (lf 3383707)) (node (lf 1288046537603203086) (lf 139100905906333) (lf 1085497268139327664) (lf 131956025983066)) (node (lf 819750800968704134) (lf 14832771277) (lf 1135045111048782010) (lf 819750800968704134)))) (node (node (node (lf 9597689991) (lf 32438747488267) (lf 132506252353741) (lf 3187075)) (node (lf 711647915559436422) (lf 8855301943827497287824) (lf 1558296054712582170) (lf 3162443)) (node (lf 50029859659787) (lf 136902151184553) (lf 130857454813382) (lf 1277980)) (node (lf 53330676293663) (lf 1679561) (lf 1126033512673722546) (lf 53330676293663))) (node (node (lf 109962438246537) (lf 12684992683) (lf 14698586323) (lf 3522841)) (node (lf 7674638256168252833928) (lf 133603213598867) (lf 68725987057741) (lf 3473761)) (node (lf 120409073901723) (lf 1126003273486450858) (lf 1117024664621220008) (lf 1425454)) (node (lf 123708011454623) (lf 5973286921) (lf 1135041812513849524) (lf 123708011454623))) (node (node (lf 7453250302387237781643) (lf 1071953480082866318) (lf 14295916693) (lf 3326245)) (node (lf 7748434236364146507923) (lf 12685058197) (lf 139103322218653) (lf 3211639)) (node (lf 121508719763613) (lf 139101174472891) (lf 1958063) (lf 131953878499386)) (node (lf 1368103) (lf 120410282221707) (lf 136904835801273) (lf 1368103))) (node (node (lf 1171471) (lf 97318524493969) (lf 14094483606) (lf 3522875)) (node (lf 10671546503) (lf 828762948696850582) (lf 123709823844560) (lf 100065222246416)) (node (lf 87421577519247) (lf 9298023808193998979228) (lf 64329148424243) (lf 131956428636256)) (node (lf 3825606697) (lf 14832738445) (lf 1711436585126035516) (lf 3825606697))))) (node (node (node (node (lf 1138823) (lf 11342766217) (lf 183623811153934) (lf 139104664527037)) (node (lf 2080497675) (lf 106114751766673) (lf 15101272277) (lf 3408193)) (node (lf 5973155863) (lf 8120639543) (lf 1982691) (lf 1179664)) (node (lf 87971601760398) (lf 1441187618913386528) (lf 134706483716307) (lf 1982578))) (node (node (lf 11208351879) (lf 102816082649227) (lf 132505178546321) (lf 3350935)) (node (lf 1187857) (lf 63225878470707) (lf 990912328639266970) (lf 3539279)) (node (lf 102815008792731) (lf 33539064422427) (lf 1908841) (lf 100066161770526)) (node (lf 53328528777233) (lf 179225227747334) (lf 68727597867061) (lf 53328528777233))) (node (node (lf 2885902347) (lf 12684992653) (lf 14698569875) (lf 3522845)) (node (lf 82814444134824463330082835) (lf 4094107701) (lf 139103322218715) (lf 3211625)) (node (lf 8043618172539944263826) (lf 35738222026797) (lf 1639378441399271468) (lf 119858981978166)) (node (lf 864779649745649808) (lf 14564335817) (lf 205616728391734) (lf 864779649745649808))) (node (node (lf 95117487743115) (lf 35737416622121) (lf 14832803989) (lf 3309867)) (node (lf 98966516703378) (lf 3825655847) (lf 9298167940976811344028) (lf 3219847)) (node (lf 8117414157133615939724) (lf 139100906021021) (lf 1657386792259289136) (lf 123158187999296)) (node (lf 11745435815) (lf 5436448781) (lf 136904768684216) (lf 11745435815)))) (node (node (node (lf 1543577607) (lf 15637815465) (lf 6510223437) (lf 1139548161054703804)) (node (lf 96216999387275) (lf 132504104607913) (lf 16711885001) (lf 3547567)) (node (lf 32437673631771) (lf 8120705081) (lf 16040927431) (lf 138548129792016)) (node (lf 35736342749213) (lf 106115288670369) (lf 138005018599603) (lf 136355548954736))) (node (node (lf 13356032135) (lf 3288703019) (lf 1080978823225868432) (lf 3195149)) (node (lf 114910844559503) (lf 100617462112403) (lf 1810525) (lf 3391835)) (node (lf 102814874558603) (lf 103916399648923) (lf 16175145161) (lf 123155906297886)) (node (lf 6510092321) (lf 1646665) (lf 139104664576213) (lf 6510092321))) (node (node (lf 13624254603) (lf 1433647) (lf 7852433491) (lf 3473695)) (node (lf 14161191059) (lf 12416622771) (lf 139103053766861) (lf 3260781)) (node (lf 1286173) (lf 68723839311925) (lf 139104127393965) (lf 133053121708086)) (node (lf 1008911880453062800) (lf 14564270217) (lf 8121131065) (lf 1008911880453062800))) (node (node (lf 95118293082253) (lf 62126769446957) (lf 14564352151) (lf 3506479)) (node (lf 2080563219) (lf 3691307031) (lf 1843297) (lf 3473789)) (node (lf 1288047087694594070) (lf 139101174472877) (lf 1085498367919587504) (lf 138551351017536)) (node (lf 12282355879) (lf 14832738507) (lf 16846315739) (lf 12282355879)))) (node (node (node (lf 2617434119) (lf 8560118009301034123400) (lf 6510223377) (lf 2056431)) (node (lf 96217938911371) (lf 8855301943827497320616) (lf 1794139) (lf 3342661)) (node (lf 32437673615379) (lf 136902151184567) (lf 16040878247) (lf 105563585773596)) (node (lf 6509830175) (lf 106115489988768) (lf 1126034063570518194) (lf 138555109113976))) (node (node (lf 4899086345) (lf 7315365933) (lf 63228026200147) (lf 3522833)) (node (lf 7674566190327676371080) (lf 102816619585683) (lf 53332555816989) (lf 3318163)) (node (lf 120407194820755) (lf 138001260109979) (lf 136905372803273) (lf 136350046027806)) (node (lf 123705863954589) (lf 5973352521) (lf 136905641074869) (lf 123705863954589))) (node (node (lf 11476885643) (lf 1360112928808026126) (lf 14564368595) (lf 3227941)) (node (lf 12013756563) (lf 12685090997) (lf 123709890928797) (lf 3482023)) (node (lf 103914386186381) (lf 106115557187765) (lf 138554371571884) (lf 119859250413626)) (node (lf 1482921) (lf 6107537483) (lf 136905641238745) (lf 1482921))) (node (node (lf 774704907479523466) (lf 97318524526737) (lf 118761350283414) (lf 3359035)) (node (lf 10671546515) (lf 100617327796375) (lf 1585320401054597152) (lf 85771570872336)) (node (lf 88521357615255) (lf 7084401006900703232156) (lf 1990771) (lf 136354072559706)) (node (lf 1384489) (lf 15906513101) (lf 2072701) (lf 1384489)))) (node (node (node (lf 10134560903) (lf 1342104577746755594) (lf 123709085556881) (lf 3195139)) (node (lf 783705509597364358) (lf 8855301943827363070096) (lf 138003542139091) (lf 3195211)) (node (lf 50031738740763) (lf 864792845495992488) (lf 130857454813350) (lf 131951865233436)) (node (lf 2214830097) (lf 1745097) (lf 2007157) (lf 2214830097))) (node (node (lf 1138699) (lf 15906218155) (lf 16309199059) (lf 3244315)) (node (lf 1543675923) (lf 837769598330101906) (lf 68725987057693) (lf 3490145)) (node (lf 120409073868947) (lf 1126003273486450842) (lf 1941613) (lf 131953073193006)) (node (lf 106113677893777) (lf 14027399367) (lf 1135043461982617780) (lf 106113677893777))) (node (node (lf 1155085) (lf 1071953480082833550) (lf 14832836821) (lf 3162407)) (node (lf 1220629) (lf 16443220149) (lf 139103053717661) (lf 3252619)) (node (lf 121508719730829) (lf 103916399665309) (lf 1974385) (lf 133053390143546)) (node (lf 30239724216359) (lf 14631403723) (lf 136905574121688) (lf 30239724216359))) (node (node (lf 1140973575) (lf 132503030849705) (lf 1777753) (lf 3277117)) (node (lf 12282224791) (lf 101167352037526) (lf 123709823844512) (lf 102264245534736)) (node (lf 720663361889681550) (lf 1581121) (lf 7718199347) (lf 133055940280416)) (node (lf 3825541129) (lf 15906480269) (lf 139105067245789) (lf 3825541129))))) (node (node (node (node (lf 1204359) (lf 15637749927) (lf 183623811121166) (lf 139104664395965)) (node (lf 2080497671) (lf 132504104607917) (lf 16711885013) (lf 3473729)) (node (lf 10330573028833030750228) (lf 4362543157) (lf 16040927459) (lf 131951059927056)) (node (lf 87421510402190) (lf 1441187618644951072) (lf 134706483716275) (lf 2031736))) (node (node (lf 13355835527) (lf 95669055742090) (lf 132506252353681) (lf 3482023)) (node (lf 82209907429036952849072140) (lf 63225878437907) (lf 1126020867820241050) (lf 3277139)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 66528037642281) (lf 102265185058846)) (node (lf 53330676293661) (lf 1646791) (lf 139104933028083) (lf 53330676293661))) (node (node (lf 9597722763) (lf 15906349229) (lf 16309182611) (lf 3359007)) (node (lf 10134659219) (lf 3825639445) (lf 123709890977949) (lf 3342697)) (node (lf 8043618172539944263818) (lf 35738222026781) (lf 139104396091597) (lf 123157516910646)) (node (lf 1008894837821505680) (lf 15638077641) (lf 2039929) (lf 1008894837821505680))) (node (node (lf 112709673787531) (lf 35737416622097) (lf 16443416725) (lf 3359023)) (node (lf 116560313360530) (lf 3825655831) (lf 9298167940976811278492) (lf 3375485)) (node (lf 8117414155484147122316) (lf 106115557138589) (lf 132507057660081) (lf 1572928)) (node (lf 12282306727) (lf 7315628109) (lf 16980599027) (lf 12282306727)))) (node (node (node (lf 4764803079) (lf 12416524425) (lf 7583965261) (lf 1139548161054572732)) (node (lf 87420906365063) (lf 132503030800529) (lf 136904298930389) (lf 3178821)) (node (lf 50029859676187) (lf 106115288719541) (lf 16040927399) (lf 86871887822876)) (node (lf 53328528793629) (lf 869298094524989600) (lf 138005018468531) (lf 138554572243056))) (node (node (lf 7305658333200028598407) (lf 4094009387) (lf 1080987069898653840) (lf 3244301)) (node (lf 97317584773257) (lf 133602945179827) (lf 53332555817045) (lf 3490139)) (node (lf 120407060603019) (lf 138001394393267) (lf 16175145129) (lf 1294366)) (node (lf 53330676293649) (lf 5973286983) (lf 139104664576181) (lf 53330676293649))) (node (node (lf 10403045515) (lf 1360113478899417126) (lf 6241853525) (lf 3490079)) (node (lf 10403111059) (lf 12685058227) (lf 121510733389981) (lf 3285391)) (node (lf 85837127663781805736280084) (lf 68723839311917) (lf 138554573168844) (lf 136351656640566)) (node (lf 368681) (lf 15638012041) (lf 8121032793) (lf 368681))) (node (node (lf 112710479126669) (lf 62126769446953) (lf 14564253847) (lf 3522863)) (node (lf 2080563207) (lf 101717107957927) (lf 1585320401323098192) (lf 3506557)) (node (lf 1288047087694594062) (lf 139101174472861) (lf 1085498367919390896) (lf 123159932829786)) (node (lf 11745419399) (lf 15906480331) (lf 16846315707) (lf 11745419399)))) (node (node (node (lf 4764917767) (lf 1400875) (lf 7583965201) (lf 2048238)) (node (lf 96217938911367) (lf 8855234388183685070992) (lf 51133398212635) (lf 3162439)) (node (lf 50029859659795) (lf 136901614297257) (lf 15235342503) (lf 119857237147676)) (node (lf 35736342749201) (lf 106115221553312) (lf 1126034063570387122) (lf 35736342749201))) (node (node (lf 109960827576454) (lf 7315234829) (lf 63228026183699) (lf 3424531)) (node (lf 7674638247921714299016) (lf 133603213631667) (lf 68725718605853) (lf 3375457)) (node (lf 102815008776331) (lf 138001260044443) (lf 136905372803241) (lf 138549069316126)) (node (lf 106113677910161) (lf 7047094345) (lf 1135043461982863540) (lf 106113677910161))) (node (node (lf 13624369291) (lf 96218744414351) (lf 14832804051) (lf 3260709)) (node (lf 14161240211) (lf 12416622741) (lf 139103322218701) (lf 3506545)) (node (lf 121508719730843) (lf 106115557187757) (lf 1974511) (lf 123157785346106)) (node (lf 1482925) (lf 6107521035) (lf 136905641238713) (lf 1482925))) (node (node (lf 918820095555379338) (lf 132503030849709) (lf 14497235094) (lf 3391803)) (node (lf 12282159251) (lf 101167352135846) (lf 123709890961569) (lf 86871082516496)) (node (lf 88521357615247) (lf 9298023808194401697964) (lf 7852679251) (lf 138553095848026)) (node (lf 3825541159) (lf 14027432077) (lf 68726792364093) (lf 3825541159)))) (node (node (node (lf 11208302727) (lf 102816082665643) (lf 132505178579089) (lf 3227907)) (node (lf 783713206245908618) (lf 1466419) (lf 121510733439131) (lf 3359055)) (node (lf 85232590957988797898440714) (lf 1116994424628740264) (lf 127558517047462) (lf 133051376877596)) (node (lf 4362346525) (lf 1745101) (lf 68727597867123) (lf 4362346525))) (node (node (lf 1006739467) (lf 12685025453) (lf 14295916691) (lf 3293467)) (node (lf 1812127763) (lf 1089971177462849682) (lf 105181121517887267174711324) (lf 3514795)) (node (lf 120409073868939) (lf 1126003273486385306) (lf 68727060930637) (lf 138550143057966)) (node (lf 123705863938193) (lf 14564270279) (lf 991347) (lf 123705863938193))) (node (node (lf 9887797121270329483274) (lf 1071952929991475342) (lf 16443449557) (lf 3211559)) (node (lf 1946329107) (lf 9002857885867424759956) (lf 139103053652125) (lf 3342711)) (node (lf 6936696433977169445004) (lf 139100906021045) (lf 1657386792527921232) (lf 136351925076026)) (node (lf 30239724199943) (lf 13691871370) (lf 136905574121656) (lf 30239724199943))) (node (node (lf 25840603766799) (lf 106114751783057) (lf 6510288981) (lf 3326269)) (node (lf 12282159239) (lf 100617260679318) (lf 123709823778976) (lf 105562780467216)) (node (lf 720663361889681550) (lf 11806208974138999439392) (lf 138005152948451) (lf 136354475212896)) (node (lf 7046897705) (lf 8707854109071898132620) (lf 139105067245757) (lf 7046897705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ce23cbc44308e5 0x1bfa39cc26b04e2 0x1be639c86f904d2 0x191a39cc3c50741) (w 0x1e6e34187998de6 0xe123cec6f30d05 0x120c3bd479f8f36 0x4740b647a18f1a)) (q (w 0x1a2e315868a8f47 0x193c1c386290d11 0x1e9e08e87568f4b 0x199a3d4c3c50925) (w 0x66c27a47ab8de6 0x1ebe3cc86b68f5b 0x1bcc33a47b182e2 0x199e3ce86668ceb))) (q (q (w 0x14ea3d9c30105f1 0x17043a447b5840e 0x1ee622184a28f6f 0x1b423ddc3eb0e71) (w 0x18ac32847bd8de6 0x1a4c36e86ca8f7f 0x18ca3e0c3990a8a 0xcfa319c6d70d7e)) (q (w 0x9a41c347c3842e 0x1dcc25a871c8f8b 0x19ac36a864c8f8f 0x1f2e08e816e8f93) (w 0x65c38147cd8336 0xaec00547cf8336 0x1f4e0dc81848fa3 0xe023eac0fd030d)))) (q (q (q (w 0xb642de47d78692 0x15c41fa856c8fb3 0x7c01c47db8c2a 0xef41e284788fbb) (w 0x185c28c84788fbf 0x1f8e3e4816e8fc3 0x18323f2c2cd0579 0x1a0a3f3c23b047a)) (q (w 0x6ec0c247e98cea 0x189c33582528fd7 0x5c43f7c64d0fdb 0x13fc22a87ba8fe3) (w 0x1eee25484a709fa 0x165a3f9c1ed0a39 0x1e6c0b847f58b4e 0x1bac35c47f7870a))) (q (q (w 0x1afc35e47f98dd2 0x13cc3fec6890ff7 0x1a8636a86a08fff 0x13ca36ac4210a01) (w 0x1bac34248018f5e 0x4bc00548038dd2 0x1bcc35548058256 0x19e2404c6b7100f)) (q (w 0x1bac33b480b8c52 0x1aba406c6490cef 0x20143aa480b9016 0x4a4096800a900b) (w 0x1b9a402c805101f 0x8fc1bc4811900e 0x1a52409c393072e 0x205632d83990c4a))))) (q (q (q (q (w 0x205e26b84d30741 0x184440cc2430729 0x1ff41c2481b86da 0x19ae313866a903b) (w 0x5123f6c7ed0d0d 0xc9a0a2c1470012 0x1ef43234147853e 0x159431586d88c8f)) (q (w 0x2086315866e903f 0xe52411c22104b5 0x7b417f482584e6 0x20a62ad8616904f) (w 0x1ba2415c4cd0741 0x18a4327482d8dd6 0x20be13981d88c9f 0x9e439f48318e7e))) (q (q (w 0x1a3c1cc473f9062 0x744312865a9063 0xe6416386950c4b 0x196e04a8182858f) (w 0x20ba419c5a70bc1 0x8e419d482f84f2 0xcf241ac3570722 0x1441a0483786b6)) (q (w 0x20ee3d586b69073 0x4cc005483d84a6 0x61a420c137107f 0x17043b54843812a) (w 0x17043bf48458e86 0x169c2ca48478e8e 0x212e2f486169093 0x602426c7ed0709)))) (q (q (q (w 0x1bcc34f484f826a 0x101c428c6b70de7 0x215637586ac90a7 0x193242bc5a70bb9) (w 0x216e20388598d42 0x101a42ec2870729 0x18a633686290d46 0x16a351c2cf05ed)) (q (w 0x217e1f684c3028a 0x1a8e0f686a3105d 0x21860f6855b0a41 0x1c8a431c1ed04bd) (w 0x5c2432c349068e 0x89412d48678f4a 0x21ae13b87da90d3 0x21b626f837302cd))) (q (q (w 0xcea437c43f08ed 0x15c2438c3550556 0x1b4a439c3c50796 0x12dc3b748758c4e) (w 0xc7a43bc7190f02 0xe1a43cc1d303ae 0x1fb41c3487b84ce 0x12c02880b290fb)) (q (w 0x15b41fa855490ff 0xfb41ef48818ae2 0xe0a441c4a70956 0x4840c048859006) (w 0x222616a8378910f 0x222e16682d50679 0xe0c446c7e9064d 0x22463718618911f)))))) (q (q (q (q (q (w 0x224e0e880030ca6 0x225612886670709 0x186630d86190005 0x8a230dc1350015) (w 0x1fa41c148978472 0x226e18187409133 0x17ea315c62b0cf5 0x19d4373467b8a7a)) (q (w 0x1a7e3de869e913b 0x189e36986270d0d 0x16e2264c4c91055 0xb7430546d388be) (w 0x8fc12d47bd8c22 0x80412d482b8476 0x159e2b38552913f 0x1a6a450c4630c21))) (q (q (w 0x6ec0c0469b8dc6 0x22961e680ba9147 0x1cf639e82670e0d 0x1cf2453c24d04d2) (w 0x85c1a0473d8df2 0xc16182876a9153 0x22ae2f684430955 0x1c52456c4c30741)) (q (w 0xb423d48af8696 0x11741d048b18052 0xfcc3ef84771167 0x22de09a8186916b) (w 0xe8245cc1d70539 0xf341d048bb88be 0x12241d043cd88be 0x6d427f48bd890a)))) (q (q (q (w 0x230624883a0917f 0xe82461c1d30641 0xb642dd48c588ae 0x22b2463c5dd0bca) (w 0x74c14c48c98982 0x82418e42998536 0x14942ce85dc8537 0xc0429285e49197)) (q (w 0x233e166831c919b 0x824468c20d0bc9 0x97412f8221053a 0x2066123881891a7) (w 0xe52337c81f0cdd 0x2d240fc39705aa 0x22c05c828b0072 0xc448868e91ab))) (q (q (w 0xd4018868f8732 0x41c08480e301be 0xb3c1c94891833a 0x224a46bc7e5057a) (w 0x16f2150c2a10546 0x13f2151c60705ba 0xc7a46cc47708ae 0xc7e1ca83930412)) (q (w 0x60a210c4210741 0xdac0b448db8116 0x237e15b82fe91bb 0x238628083f309f9) (w 0x1fae0c180cf0fd5 0x238e30a82b70681 0x1854472c357067d 0x205640a81d091cf))))) (q (q (q (q (w 0x23a61cb823f0725 0x23ae27f83c509f9 0x182a476c3430c21 0x6e40c148ef88be) (w 0x207427848f18116 0x13941cf84e691e7 0x139e20c84f489cb 0x11da47ac6bf0dad)) (q (w 0x118c2c948f78886 0x23ee22084a711f3 0x23f62ee82110bc1 0x23fe23d83bf08ed) (w 0x24061f983fb016d 0x13c2481c27f04b5 0x12b4482c16d0f5e 0x129a483c4a30216))) (q (q (w 0x502484c4ab07da 0x166a485c0d5065a 0x1922486c5ef056e 0x107427f490f8dd6) (w 0xf5c34749118386 0xef4290491387aa 0x122c23b4915878e 0x2466123860a922f)) (q (w 0x129c251805707bd 0x24761a883829237 0x247e16985890b71 0x13ec27e81bf0859) (w 0x1552490c39f073a 0x11bc234492387f2 0xa342b6492588e2 0x101442884ee924f)))) (q (q (q (w 0xf0c01c49298826 0xf0e10780218042 0x1ab2495c52b0ae1 0x123c46046ad921e) (w 0x108620d84209183 0x15c42b582431245 0x2c11081d8921f 0xe82496c1ef03ca)) (q (w 0x1ebc27a492f8a96 0x1054499c16f1263 0x4340b649358102 0x24e62f78616926f) (w 0xe249dc5e70c15 0x6e05d80b90036 0x97a49ec4b30935 0x2024278489f913e))) (q (q (w 0x23d435e493f8932 0x23d615b85948d7b 0x157a498c93102d9 0x14bc28e49418826) (w 0x120c278494383ce 0x22c0db817c928b 0x251e1b7839282fb 0x17ea34ac6950731)) (q (w 0xac23b49499006 0xd2c193402b88e6 0x1bac37485fa9297 0x253614683908dd3) (w 0x17924a7c7af02dd 0x104c2b14951862e 0x255624584fa92a7 0xe841fc83f509f5))))))) (q (q (q (q (q (q (w 0x256610482fc92af 0x17924adc31305ed 0x2576299851d0406 0xe624afc1e70a39) (w 0x1ed429146938d26 0x14ac2ee47b58a36 0x258e2d3893a92c3 0x11da4b2c5d905f1)) (q (w 0xb4c2de49678926 0x23824b4c5930b36 0x19440b8496b8376 0x13ca328c68d01d6) (w 0x13d24b6c40510a2 0x1afc357496f90a6 0x25c609f84aa8d5f 0xe0c355c79d0d55))) (q (q (w 0x24ee269893a8f3b 0x17e24b9c2110721 0x14ac2b5489d913a 0x25de040816e92eb) (w 0xe1a4bcc3a3080d 0x216c0b7497b8606 0xc542f0497d8102 0x81610287dc92ff)) (q (w 0xa8a1bec37d0e79 0x1cc43642a388c6 0x1f762f688fa8e7b 0x2482351c3890d45) (w 0x136442f486d89aa 0x234e04a88d290bf 0xa310c6210005 0x187400146238c46)))) (q (q (q (w 0xe30f80028c3b 0x742062c6370189 0x19540e8461f8ca6 0x194e32b81d08c6f) (w 0xe620e8c65903a1 0x1b6c2e243998d22 0x171636f85c48cab 0x18e2320c6eb0c81)) (q (w 0x1b8406246398dc2 0x190e35f8642818b 0x18ea31ac68d0c69 0x1a34322463b8d1a) (w 0x195e37186968c8b 0x198a32cc6e30cb9 0x1b94316465d8dc6 0x198e372869c8c5b))) (q (q (w 0xe6230ec6e50c39 0x1b7400143998dca 0x18de36e86368007 0x1b32346c6dd0d25) (w 0x1b3c32946918d9e 0x18fe35a863e8ca7 0x1882349c6b50d51 0x1a0433f46218d6a)) (q (w 0x188e34086228cff 0x159a340c459123d 0xfec42f456787ea 0x1a760cc89348d2f) (w 0x2a354c2d101cd 0x1afe06c86b58756 0x1f92366c1131295 0x179c30b46cf85e2))))) (q (q (q (q (w 0x1b761a383828db7 0xaa421c86930ce5 0x1a4e02a82268ce7 0xd0419e823b044d) (w 0x1b8600480d70dbf 0x1b8e1c286270ac5 0x166a372c45711f1 0x5ba375c59508b2)) (q (w 0x23e6204885f90b2 0x155247dc5570c2d 0x15562b585710486 0x247e30782470aa5) (w 0xd3c31249219276 0x24ee2d48960926b 0x48c0c1804702c1 0x26061b583949297))) (q (q (w 0x260e1a486270709 0x39a4a4c9490709 0x5840b280c705b6 0x6fc27f49858302) (w 0x89a4c3c4d9083a 0x10cc2cb498980a2 0x10124c6c29f1317 0x1c0a4485f90be)) (q (w 0x20420b885e931f 0x264e1fa89549323 0x243a4cac1911321 0xa7c3d949978a56) (w 0x14f413089488f67 0x2526295856b0ae2 0x1ee24ccc35b0c21 0x130c2f6895507d6)))) (q (q (q (w 0x1ee6223847a87d7 0x24ea4cdc3ab08f5 0x10dc489499d891e 0x20464088498933f) (w 0x185a401c8030bf1 0x20442fc49a18a1a 0x1262408c34b0226 0x268e2fc86cd0af6)) (q (w 0x26960b6879b0705 0x2a4d3c0eb08f1 0x23c0c249a9804a 0x204625b88109357) (w 0x14fe2a0853f1029 0xe5c1c9823f052d 0x186e09c861a902b 0x15f42bb889d0d99))) (q (q (w 0x247c3054577896e 0x11da44ec5b10afb 0x4744bb491f8866 0x12dc08989a2935b) (w 0xe1c31385649347 0x232e4658564935f 0x26c608784b70931 0x16e24d9c313052d)) (q (w 0x32407349b585ba 0x26de0b480c982ca 0x18424dcc02708f5 0x23ca4dac60b136a) (w 0x76c28e49bb834e 0x137426f83a0937b 0x270634586a4937f 0x23be4da845d11dd)))))) (q (q (q (q (q (w 0x112a4dac1ad0705 0x270e23c847301a6 0xe9c2ab852d0a35 0x271e1488394938b) (w 0x15b24e4c3a70a35 0x15c24e5c56f078e 0x10f42c949cd8522 0x12fa4e7c5e70b5a)) (q (w 0x76225fc68d0d66 0xa441cb468d86ce 0x10c1ec46b3837a 0x266a021c4070806) (w 0xefc24943d981fe 0x165c23d845f0807 0x1894363499b81ee 0x27461d384728d8f))) (q (q (w 0x17e44e9c7f909e1 0x275e2f688fa93ab 0x27661c187fd09e1 0x10124edc1f105fd) (w 0xf0428e49dd87a6 0x238c49c49df8a46 0x27861ad833e91c7 0x11e24ddc3471375)) (q (w 0xb3c15f49e38756 0x5b24f2c341067e 0x4b419f49e79002 0x27ae06a82f893d3) (w 0x1b824f6c42109fd 0x9bc1c046e181b2 0x16942d1853f0616 0x13f2185c5fb0bf2)))) (q (q (q (w 0x27be4f6853f890a 0x27c61ce83bd1385 0x27ce1ce83a71385 0xe6c2ab852d0aa9) (w 0x27de15b82f693eb 0x27e626784cb0741 0xc044fdc59d0bbd 0x1a2c41683830bf2)) (q (w 0x102c27986c10d72 0x3ec4f149499292 0x2526295894893fb 0x1a6e021869b1061) (w 0xe421d4c3a908f1 0x1fe42fd49ff862a 0x1fe625e834b09e6 0x147428d802d03e5))) (q (q (w 0xbf416682c09403 0x3e40f88a0385fe 0x265e2ab8996940b 0x281e1d3848d08f1) (w 0x61c23c807b12f1 0x123424383a09413 0x272629889c89417 0x231a506c0ff13c5)) (q (w 0x14ac4b08a0f88c6 0x11741f987389423 0xe7429a88c68e73 0x2a408181708a6b) (w 0x284e1a483828207 0xe12095c12b094d 0xbcc0f94a158692 0x11e428f80290406))))) (q (q (q (q (w 0x26864d08478942f 0x28662d983110bbd 0xe9c50dca170bc9 0xe741e388c6943b) (w 0x288629981d8943f 0x1782511c2b505fd 0xb742dd4a258622 0x28a62d885dc944f)) (q (w 0x1262515c53312a1 0x260c2b24a2d9016 0x10d621a899e9307 0x267e23d851105f9) (w 0x1652517c34911e5 0x16ac512496592ca 0x221644285f8944b 0xbe2518c5310bb9))) (q (q (w 0xd243ce4a3388da 0x152c14485728f3b 0x15ce1e289f48a97 0x13ca51ac2470c1d) (w 0x3c40b64a378d7a 0xfe41f784a29473 0x28f626689629477 0x282a51fc24102d1)) (q (w 0x29062f684431476 0xcf2521c0e702cd 0xac42cb4a45856e 0x290451e4a478b56) (w 0x151c4b14a3d9416 0xd5c1c84a418742 0x292e35284069493 0x268a4fac42113e9)))) (q (q (q (w 0x141429149a38696 0x293e2d883a0949b 0xcf244ec89d0741 0xc042f14a5181a2) (w 0x29561ce84e294a7 0x295e136826f0c49 0xe4a52cc02503e5 0xc541c94a5b837a)) (q (w 0x297e1f688b294bb 0x298622380f708ed 0x15c2531c44708ed 0xb3c15e4a658412) (w 0x29a60d9839494cf 0x13d2493c52f124d 0x278a2afc55f0d7a 0x11240954a6b8046))) (q (q (w 0x1154225412b8bda 0x14cc18b85de8893 0x29be1cf855294db 0x139c538c6bd0ac9) (w 0x111c2394a738832 0x29de3e8833c94eb 0x140253cc0f30301 0x202c1944a7b917a)) (q (w 0x29f62f686169017 0x178253fc5eb0c2d 0x118c1d04a818b66 0x2a162d7860e9507) (w 0x2a1e1d083f90ad5 0x231a544c52b0a35 0xc6c2f24a8b8bda 0x2a3e121860c951b)))))))) (q (q (q (q (q (q (q (w 0x1d2548c2610721 0x117c2dd4a93808e 0x275254bc5df152b 0x13d20d2c4bd034a) (w 0xfc403c4a7194e2 0xfc6089849880f3 0x34e01480d30015 0xb1a517c4b3145d)) (q (w 0x7ec11983e508a2 0x1d3a119c151029e 0x214c27742c7861a 0x2a6602a800a88a3) (w 0x2a6e25987ff1429 0x276254ec34b0bf5 0x94254fc483061a 0x46431146678cce))) (q (q (w 0xb242fc4aa1822a 0x187a164c34d0706 0x1882551c26304ca 0xe82552c1170236) (w 0x13ec553c4d909aa 0x2aae2f788fa9553 0x7424ddc4b51375 0x164a0e8c26304ca)) (q (w 0xcfa556c45f08aa 0x11744564aaf86ca 0x97444b825e915b 0xace1598598912f) (w 0x2ac609281b50305 0x1012559c4ad09e1 0xa144c0485190a2 0x2ade15d833c956b)))) (q (q (q (w 0x1a3255cc3670725 0xf3c00d4abb86d6 0x1652109c0bb0426 0x11e2158c2b10b56) (w 0x7621e7c185004e 0x35419d4abd86aa 0x43c0b74abf867e 0x2b0e22c85b89583)) (q (w 0x129a01dc20f0075 0x1772562c5e90992 0x14f42b14a0f941e 0x11cc0698478958f) (w 0x344011800a81a7 0x25c62f889709593 0x22da337c66f04a5 0xb3c1bd48b781ea))) (q (q (w 0x2b3622484789597 0x2a567c0fb0015 0xb4c15e4ad181a2 0x732569c59b0b26) (w 0x15444b4ad5871a 0x3d44274ad784be 0x2b66221859a909f 0x110c2c982d30b35)) (q (w 0x8be117889295b7 0x110c56d82bd0b35 0x2b6e0f682fc9127 0x3ec56ec0f50015) (w 0x148c10381f295bf 0x68c1c242078a36 0xc0c3a341a3868e 0xd041aa82be95c3))))) (q (q (q (q (w 0x602571c5f1067e 0x4e40c14ae581ea 0x2ba61d383a095cf 0x11ea449c5ed1125) (w 0xfe42714aeb959a 0xcb4576c60f0c1a 0x197430f4aef8b2a 0x25ee134897a8cbb)) (q (w 0x11e2578c2871491 0x17a579c3cb0782 0xc7202fc0030c5e 0x178447e82d50716) (w 0x289e3038a268c5f 0x2bd601280270a45 0x225257bc3a708f1 0x117423b4af98686))) (q (q (w 0x99c50a4afb887e 0x2bfe121855295fb 0x2b42580c3910c1a 0x2c0e17e82f701f2) (w 0x2c161d084411589 0x1842583c52b0a39 0x92c0ec4b098a9a 0x187432f81e09617)) (q (w 0x197e09181828c3b 0x44608880df029d 0x1bda586c41712f9 0x1592587c0830112) (w 0x104c2af4b11882e 0x104c42884f48abf 0x2c4e134886690a3 0x1d9439481990dfd)))) (q (q (q (w 0x2c5609281808333 0x1d6c398810d0e39 0x2c660788866962f 0x266258dc0890e51) (w 0x8ec11449998bd6 0x156c12d4b1d84b2 0x96402789a8963f 0x17bc15f49a984b6)) (q (w 0xcfa590c33f0672 0x115c2254b23826e 0x1bac3ec4b25893e 0x25c0054b278b2a) (w 0x2cae2ac82589653 0x2ca2596c0951651 0x2cac2ac825d0442 0x4dc0054b2984ee))) (q (q (w 0x2cc616a833a965f 0x2cce104820304b1 0x154a450c8a10b71 0x183411383f90ab2) (w 0x2cd630a87e70c1e 0x8f42a98559044d 0x18541cf84630c22 0x35417f4b37966a)) (q (w 0x12b42f884a89673 0x2cf637989dc9677 0x16da598c2cd1661 0x12d439148a19142) (w 0x21043ab4b3f8966 0x28de51b85649683 0x1c825a1c4430291 0x120c3ba4b458906)))))) (q (q (q (q (q (w 0x2d262108570968f 0xf7e1ef84a50be5 0x11e4017848d0075 0x2d2e1c6831c8077) (w 0x2b925a6c6f30809 0xfdc0b44b4f8242 0x2b925a8c4d909fe 0xb45664ae58266)) (q (w 0x25c0c348b19162 0x11144414b5381f6 0x2d5e0f582fe96ab 0x2d6618c831b03b1) (w 0x22f25adc41509e9 0x23c0054b5d87de 0xf625b0c08b16bf 0x4ec0058027159a))) (q (q (w 0x9c0c34b63826e 0x2d9e04e818696cb 0x3ec5b24b6995a2 0xe7c225896696cb) (w 0x17bc55b49678736 0x1c5c25e8776956f 0x167c3c24b6b967e 0x60c028833e8b3f)) (q (w 0x17bc5754b6d826e 0x13f447084e895d7 0x2dc6166833896df 0x2b260c18ac90679) (w 0x2c825b9c5a70c19 0x2b225bac33901a2 0x20b433d4ac996da 0x2dde04186fa8cf7)))) (q (q (q (w 0x97a5bcc3550725 0x154a19bc617066e 0x16744c54b7b87f2 0xe6c1ce84e89317) (w 0x21de5b5887696fb 0xe5a5b5cb7d11d5 0x2dec3074b7f8636 0x4025c0c60d16f7)) (q (w 0x2a5c1c4770056 0x1472048c091011a 0xe825c2c5ef0a0a 0x9725c3c41d0846) (w 0x7625c4c0230052 0x2e3613e8b8b84ee 0x10be217839b0861 0xcf2218c39f0855))) (q (q (w 0x104c2794b8f80aa 0x97402882289723 0x82410181d31666 0x2e4e1ad83909667) (w 0x15b24fac39d13e9 0x2e5e2958b958aae 0x15ba516c1131459 0x15c0a04b998aae)) (q (w 0x1ccc2e187249737 0x2e762ab85708e67 0x282a5cfc42109f5 0x94a5d0c60b0a8e) (w 0xb542ef46298c52 0x2e9618d85de9747 0x2e8e2d98ba30c25 0x2dba5d3c4250741))))) (q (q (q (q (w 0x129a5d4c4fd08c6 0x183a5d5c1310be2 0xf2c29d437186e2 0x2ebe2ed8211175b) (w 0x1c3a5d8c4b30e55 0x14cc28e4bb38342 0x2ede223859a976b 0x29225dcc5310741)) (q (w 0xdcc3094bbb862a 0x179c4244bbd937e 0x2efe18a82f69093 0x2f06002802d01a5) (w 0x17925e1c3c70a75 0xc4c1cb4bc5862a 0x3cc59c8a78978f 0x13f41e38a829673))) (q (q (w 0xb02541c50111c2 0x2f26169858901b2 0x2f2e1ce839f0859 0x4e40054bcd89f6) (w 0x2f4616982f6979f 0x218a5e9cbc905f1 0xf6c25248638ab6 0x14412c4bd58986)) (q (w 0xbdc06882c097af 0x154c3094bd985fa 0x2f5e5eb825c97b7 0xa345eec28703b1) (w 0x2f862138b0e97bf 0xbda5f1c31903b1 0x1f525f2cbd9065e 0x14dc4404be79082)))) (q (q (q (w 0x11cc1e085e497d3 0x2dce2f38b7297d7 0xcf419f822515a1 0x14a41cc86c497db) (w 0x6bc3964bef83f2 0x1d2a3e7c7cf0dee 0xa2c0ec4bf18826 0xa5a5fac28517e7)) (q (w 0xb7a5fbc421170e 0x17e406e829f0b3a 0x19dc416814f064e 0x13d216fc34b0c82) (w 0x6443924bf98826 0x22b624488ac97f7 0xff403783750c21 0x159e121856697fb))) (q (q (w 0x2c92513c463144d 0x13403c4b2581ae 0x1e62ab8974809b 0x249a0ccc7cf0331) (w 0x17b456c47cf8aae 0x152e20f854a924f 0x2e12158c5ef0561 0x3fc5ab49758c2a)) (q (w 0x27c61e289f095b3 0x28125abc48d17d5 0x74c5f44a05800e 0x235600288d4970b) (w 0x24825f4c5590c2d 0x1c45fe49218bce 0x2bbe2f58aee80e3 0x2824a4c5571291))))))) (q (q (q (q (q (q (w 0x278204fc09f000a 0x17c457540a18bd6 0x2a2e2f48a8a93c3 0x15da46ac1b711a9) (w 0x6b454f45778696 0x1c61fd8070953f 0x1652575c23d0aa5 0x26e2375c6eb0b7a)) (q (w 0xd4444249b98046 0x263e002898e97d7 0xe425fec7fb09e1 0x1c325ffc30f06d2) (w 0x8f41144c01882a 0xe42114c25917ae 0xc3c0ec4c03861e 0xb3c17c4c058626))) (q (q (w 0x302601182fc980f 0xbfa605c12114f1 0x303e0798c0d8572 0x26a2608c1a10e29) (w 0x277c29d4c1380aa 0x70c37b4c158a3a 0x27ac53c4c178e5a 0x25432f4c1981e6)) (q (w 0x307630d87d49837 0xe7c22b842d09f5 0x1f40544c1f873a 0x251e0d9894680fb) (w 0x1652363c6c70a51 0x6cc55c4c218a2a 0x309616e85de9847 0x1f4a613c4170e05)))) (q (q (q (w 0xb4c17c47d38126 0x7b417b4c298bbe 0x27ae07989ea9857 0x30b62b583fd0aa9) (w 0x26a617c45908ed 0x30c612e8bd70046 0xcf2619c48712fd 0xd540eb88710d26)) (q (w 0x30d62f7833a90e3 0x27da61bc2b7164d 0x136445e4c3983ce 0x30f6292851e9877) (w 0x1de2a780770495 0x762319c6330151 0x9cc5244c3f8556 0x310e22c85ba9883))) (q (q (w 0x19f2622c5f10c2d 0x110c2c9467d8ca6 0x3126221802a988f 0x30fa625c0ef0c45) (w 0x31361a0833f06c2 0x313e1ae82ab0671 0x3146142828b187d 0xce261ac2b71869)) (q (w 0x31561ac8c538252 0xadc4fb802905f1 0x315e41a81d88053 0x183262cc1bd052d) (w 0x13c0054c5b8bd6 0x317e4508c5a98bb 0x31863408b250c1d 0x11dc23d83bf1165))))) (q (q (q (q (w 0x318e2928b109167 0x316a632c0490495 0x16e25bdc5eb16f6 0x2dec2f58c5f14de) (w 0x30260128c0894df 0x319e1e383c50bc9 0x31a615b82ab0b75 0x317a62ec02318b9)) (q (w 0x1bda635ca6f0486 0x3dc17c4c6d84d6 0xbf40f38c3e98df 0x79c0ec4c7185f2) (w 0x12644c585f898e7 0x2a5e54b8bc49317 0x1cd263ac0ff05f9 0x2a542f24c778b7e))) (q (q (w 0x31ee2998c798bbe 0x3f456d4c7d8636 0x2a2630a8a8898ff 0x2e962ef8ba517c5) (w 0x2f8e188831703b1 0x8f4640c55b044d 0x17ac1af833c9907 0x15402c88aa990b)) (q (w 0x322618e85e0990f 0x322e2f786e10b2d 0x17a448c85e90c1d 0x323618981d89233) (w 0x1f2c647c10d0e2d 0x1fbe3f78c9182de 0xcea649c52b0bbd 0x16cc0ec4c958bd6)))) (q (q (q (w 0xe44143894d1926 0x27ee29289fa929b 0xda464bc36d03b1 0x1c6a64dc94d1933) (w 0x192433b8327021a 0x18143e74c9d9922 0x326c4a685370bbe 0x1f3e2d385de8c0b)) (q (w 0x7624a6c11d191d 0x181418d83190a92 0x326e2ab8a00991f 0x326a62dc35b18b5) (w 0x327e1268c9b8a56 0xaa650cb590c09 0x156439d48c5918a 0x175c1438b949947))) (q (q (w 0x32841b686050c1a 0x14ac2b64605991e 0x328414386050c2a 0x170c3a34605991e) (w 0x1e442e1874e972b 0x16fc2e0874c8e9f 0x16fc3bf474d8e9e 0x44c08e870e8e9f)) (q (w 0x32860878712991f 0x32960c881950e05 0x329e12887c90f95 0x1df241dc83b04a1) (w 0xda41c9477d8b7e 0x329e03f8ca69953 0x1e1a655cbfd0cd9 0x32be3c28cad8b7e)))))) (q (q (q (q (q (w 0x1472658c5e70c0a 0x22cc2534cb38aae 0x1e5a65ac4431212 0x1e5a1e0c3c10796) (w 0x1e5a65bc3bd078a 0xe8452f86e50a12 0x129c48488ab0782 0x1ec21e0c4430bda)) (q (w 0x32ee5c88cb98112 0x76265ec1b70729 0x117c3ec4cbf8412 0x330e01181809983) (w 0xe0a662c2690709 0x14a2663c3030326 0x14cc54641f983f2 0x332604487f0951b))) (q (q (w 0x219a665c18d1625 0x1792666c26700fe 0x2c2a541c5e11506 0x1da2585c051008e) (w 0x1d9a37cc8a70df2 0x2ea2453c7890fae 0xa522fec4fd0bfa 0x82c14a4ba98412)) (q (w 0xe52667c0b9016a 0x88c61a4cd184fe 0xadc2cb4cd386ae 0x335e068847699ab) (w 0x230a66cc2850729 0x51c17f48c383ae 0x92412180b899b7 0x47403f816e99bb)))) (q (q (q (w 0x33860dd818299bf 0x60249ac34d1269 0x12e434a4ac99592 0x15d45ec4ce38976) (w 0x1f763ee83a099cb 0x93c128801303c1 0x5b2009c61f0cb2 0x24c0c14ce781d6)) (q (w 0x1f061f387c099d3 0x13ca434c08d10d1 0x48c46d4ceb8966 0x1bbc2e98bfc91b7) (w 0x27625fec5f9110a 0x172e5fe85cd0b96 0xd6409281b31591 0x276608c86188b9b))) (q (q (w 0x2c425dac1e51769 0x26742104bfd84e2 0x20b442a898a99db 0x16ac18c85e09317) (w 0x33ae20c8cea99df 0x1402678c3191845 0xed43474cf3970e 0xfc22980bd0022)) (q (w 0x13c427985f907ca 0x5440a7816f02da 0x190c32787fb0dce 0x12f419386790cea) (w 0x279a008c34b021a 0x331a01fc11d0966 0xfc205ec7990d06 0x123c27e43e5896a))))) (q (q (q (q (w 0x11840b4445393da 0x179c2d3860e8c87 0xe0c17183268d1f 0x13fc2b3861285c7) (w 0x1b9e29987ce8acf 0x15bc43983f90741 0x45608a89d890e7 0x17e24ecc3190725)) (q (w 0x136446049ed8966 0x94a663c4ff0a02 0x36415e4cf584c2 0x6e421384fe99ef) (w 0x21ce22e887299f3 0x147a67dc81709f9 0x1f241284cfd8a0a 0x12cc08e898a99ff))) (q (q (w 0x2e9a680c11d028e 0x2e24568441f883e 0x7b456d82f717ae 0x257e108895e974f) (w 0x21d4681c4130ac9 0x14b421285709a0b 0xb3c16a82f6884b 0x342604487ca9a0f)) (q (w 0x2f62685c4b71315 0x16cc5ec4d0d83c6 0x344646084fc9a1f 0x344e26a8421198d) (w 0xfa4020823700bd 0xca42fd80ed01de 0x18ac416893702a2 0x1b0435c87bf0c8a)))) (q (q (q (w 0x13d2020c10d0696 0x8944f4405f8f62 0x19161d18520846f 0xcf41a0823b06f5) (w 0xc31e811e86f7 0x18f64c586488007 0xd4a4f4c25d0e75 0x8fc5cb467d8cfa)) (q (w 0x104c3834d15848e 0x43c4824d17882a 0x34662998520920b 0x1c9268dc46318d1) (w 0x2245894d1d8112 0xb1e18182c69a3f 0x1912182c3030609 0x117c634464583b6))) (q (q (w 0x34862958c930bca 0x762691c08902e1 0x2412692c36306be 0x158c3b44905896a) (w 0x1a2c43a83851a4f 0x2252694c6c10d76 0x254a695c2670106 0x1af45c8495384d2)) (q (w 0x1af44a04d2d92a6 0x9a458d46bd9722 0x28de2098a369a5f 0x34c638684b30e01) (w 0x1cda699c3f30855 0xd443c74bb19762 0x43c3b94d358e3a 0x1ff43e24d378e3a))))))))) (q (q (q (q (q (q (q (q (w 0x12b42794d399722 0x85c0ed82549a77 0x34fe0f38bd89a7b 0xe1c0ed830105f9) (w 0x17043904d4184a6 0x14ac2f24d438e22 0x18640fe861e9a8b 0x14003814283fb)) (q (w 0xe0c3e28d348c3f 0x76461f8c849a8f 0x352625e871e990b 0x52e00280070295) (w 0x17826a5c11d0e81 0xb9c6644d4d8b62 0x1a0c1714d4f85ca 0xb8e32487990cee))) (q (q (w 0x12626a8c1f10015 0x76221ac49b086a 0x1e3224dc36106ba 0x13443084d539722) (w 0x1e2425987709aab 0xddc12281609aaf 0x356e2d58c929ab3 0x177a6aec5ab0bbd)) (q (w 0x63c38a4d5f8b0e 0x358e2a380789ac3 0x7626b2c2470ad9 0x4340b74d678472) (w 0x1c126b5c18f1ad3 0x337e3ac872f19be 0x1cbc38d80891ad5 0x63c6484d6b8eb2)))) (q (q (q (w 0x1d5439587170112 0x12d44008ac09adb 0x1dd42e087449adf 0x75c1b48b809ae3) (w 0x5bc63687309ae7 0x31b641087bf04a6 0x1e52560cac11ad9 0xa5a6bac7510b82)) (q (w 0x1e126bbc1d503ae 0x2243934d798b7e 0x35f625e8cba9af7 0x1c4a33dc67b0add) (w 0x35fe6488ac19582 0x36063a085c10ebd 0x1dc210ac1db0429 0x2aec1c94cdf99be))) (q (q (w 0x1d2c2e0878c9b07 0x2ece0ca8bb29b0b 0xe4c1c88291038d 0x1b043df8d6a9b0f) (w 0x35ae3c1841309ea 0x362637e8d090e01 0x159412985270c39 0x34243b9461d84d6)) (q (w 0x120c3af4d8b8eb6 0x363e5a38d091b1b 0x13cc20a84830e15 0x18d40814d9189e2) (w 0xc4454041038f7e 0x36561428cbc9b27 0x365e0d081ab0de9 0x1e526ccc36d1b29))))) (q (q (q (q (w 0x35ec5604d9b8906 0x12f43904ac18e4e 0x13c42598c009b3b 0x12f438e4d9f89ea) (w 0x1efc6844da18f1e 0xb7c0ec4da38d82 0x323c6d187370e1e 0x1ae424a8b3f1582)) (q (w 0x366a16fc6c10f7e 0x76259fcd910966 0x36743ca4da5850a 0x2cfe59f8d9e9b3b) (w 0x369e14581bd16fd 0x36a614581bd072d 0x80410689f7152d 0x1e826d5c31303aa))) (q (q (w 0x13b427884f30826 0x6ac0ca86f69b5b 0x36c604187009b5f 0x36c46d9c26b04a5) (w 0x1c726d8c7730e02 0x11940734db58342 0x345a0afc15f02ca 0x2602232c285050e)) (q (w 0x6f44744981837a 0x2c3c68b805e9b6f 0x296e1b78a5a9b73 0x71a69fc1d51a7d) (w 0xe4414282431aaa 0x1ebc6d64d558726 0x128c08584ad02da 0x36ee28a859a8f5f)))) (q (q (q (w 0x141c6af4dbd977e 0x2f1428687969abf 0x370628c847a9b7f 0x11bc28f4dc385fa) (w 0x36fc2ea82f51b8b 0x17b46de8d5f188e 0x36ec17b4c478886 0x1ebe3d784aa9b77)) (q (w 0x36e40de845d09d5 0x1f72275c4ed08fa 0x13ac3cb83a70a26 0x1ebc1ed80571236) (w 0xabc0ec8ad111d2 0x370c0758c471b76 0x17b453e844307b2 0x1e5a275c19513ae))) (q (q (w 0x165c28987d908be 0x1f7622185ed164e 0xe9c2898aad0925 0x2ab6178847b08ee) (w 0x13b453e84430fba 0x246a6dec3150bda 0x36fe3ec839f08c6 0x36b2275cdbd09d5)) (q (w 0x15c25384ad1972 0x3ac62387af15a2 0x29f41ec8dc31b76 0x275c22183130bda) (w 0x71a275c19509d6 0xde41c983910516 0x35b2623c1d303aa 0x1b043df8ac10f46)))))) (q (q (q (q (q (w 0xe4412081669b7b 0x9141c84dc786d6 0x71a6e4c285016e 0x37242708dc79b8e) (w 0x1ea41cd81d911d2 0xb400f84790926 0x52c07f8c0905fa 0x21dc6de8dac803f)) (q (w 0x9ac6c5414b89da 0x2cfc5a347a99b12 0x5bc3cc86b709ea 0x42c0de8b0f1a2e) (w 0x2f126c4c16702d2 0xbe45df846d0a1e 0x143c17e4d8b862a 0x2f244bf85df08da))) (q (q (w 0x362e18a86171b16 0x2f146dec50d08e5 0x372c2ea8dc49b97 0x36ec17a8d5f0b26) (w 0x185c18a8d8b1b86 0x367c5ad87009b8b 0x34c45a38b5a9b3f 0x1e1a59fcd91167e)) (q (w 0x21dc3cc86b7128a 0x47449f494589da 0x25146c78ac11ada 0x2d6e0ca84ed10ee) (w 0xb746018c590725 0x1454375859503ae 0x16a375c55705ee 0x8e4270815307da)))) (q (q (q (w 0x6f41c88d89013e 0x764474836b00d2 0xabc073801f0016 0x10f422384ed0dd6) (w 0x6546e2843316b6 0x185c2ab84eb049a 0x1ec1428900803f 0x1efc6c781711b72)) (q (w 0x36b41cd86c10072 0x1a46c484ad09c2 0xbfc07580ff0016 0x2c9c646851506d6) (w 0xc3c073855709da 0x14ec4bc851e8dd7 0x13b46c484e10736 0x1bcc68b8b0f06d6))) (q (q (w 0x147a62ccb3f0d6e 0xe8435f8c8d95e6 0x6a35fc07300d2 0xe6c62c8285037a) (w 0x1afc6c484e107e6 0xbbc17881d906d6 0xc3c07386eb0b22 0x185c2768557003e)) (q (w 0x10cc5ad843d088e 0x7e27581951b8a 0x98436081030e09 0x2c3c68b8b3f1b72) (w 0x23a41b581bd0722 0x3ac15781d90296 0x6546e28dc31b76 0x185c2ab801f09d6))))) (q (q (q (q (w 0x16f422f84728207 0x2ab459385970a26 0x185c2768103061e 0x2cfa00fc01f1b8a) (w 0xe3a081cb0f0f62 0x6f466482611576 0xbdc07581db0206 0x345c203438f85f2)) (q (w 0x145c23d45bd961e 0x163c519897e8d7f 0x142c2cc46eb8b02 0xdac54847b18bbe) (w 0x205458781c70fe2 0x175428d48e9849a 0x14445e24a3388e6 0x1ec42bf8a3308de))) (q (q (w 0x1bac30a82f9177e 0xbd423785228f63 0x2ab6288847a9523 0x25fc2ef8a91133d) (w 0x1bac3d8858d0b06 0x2246bf45838c2a 0xe3e0ca838f128a 0x1acc044894502e1)) (q (w 0x3ac17a8103182a 0x35941c846eb832a 0x36223d8c615050e 0x35b24cfc36b00d2) (w 0x36b4548cac11b46 0x1ec44cf8877128a 0x124c230845d03b2 0x11dc00583a70a22)))) (q (q (q (w 0xf6437582fd08f6 0xabc15c858d0b1e 0x13ac2768583071e 0xe3e00f8615032a) (w 0x1bae17984710a45 0xe8423c85110fb5 0x1f6e4e282870926 0x16f414281bd0175)) (q (w 0x1ed410286f30746 0xfcc6d6839b0d6e 0x1f6c4cf84ad09c2 0xbfc0f8800b00d2) (w 0x2d6c0ec80e70dd6 0x10cc223843d0b16 0x18540ca84eb09da 0xe3c18a830f003e))) (q (q (w 0x5c44c08944840b 0x40c0ec82850112 0x117c2cc45bd832a 0xe9c28b84930dd7) (w 0x81417f847b08ee 0xc542de80eb09da 0x816275838f061e 0x42c587894f167d)) (q (w 0x1a41ca8167037a 0x2a4427847b586d6 0xa1c3da8877128a 0x11f4230845d03b2) (w 0xf6423b84930016 0x163c1778c1513be 0x3ac10282b90b1a 0xe3c18783150b7a))))))) (q (q (q (q (q (q (w 0x18540ca84eb09da 0x369c6dc401f803e 0x13b45468c4708fa 0x40c6d4814a840b) (w 0xbf407588fb040a 0x40a0a5c31303ce 0x52c2c18c471b52 0x13b40f382fd01d6)) (q (w 0x2f242ef414b8626 0x1efc3d48252840b 0x2c3c59f86c11042 0x6540a5801e871f) (w 0x4743bb401f89d6 0x120c3c3414b8ec2 0xfbe1f7856e89d7 0x36dc0de868d0725))) (q (q (w 0x1a361f984e08b7b 0x1ea61b5806902cd 0x256a3dac1bd1569 0x14bc440494583ce) (w 0x1c0408e86fc929f 0x26060b8816d00fe 0x33c4cfc0ff0015 0x7641ab8cd3067a)) (q (w 0x2a4615b85ef10e2 0x237c18a8515186d 0x2ad615b85ef05f2 0x267a548c9391522) (w 0x25145484ac181ee 0x7e126801f056e 0xa5c0e383671805 0x3322548c1d7102a)))) (q (q (q (w 0x177c16e89ff04c2 0xc5430b850f152e 0x2f125adcbbf03b6 0x30de2958a8908de) (w 0x93454888e903b1 0x1e0c6be871a91d3 0x42c4984c478f12 0x35962de8c4698b3)) (q (w 0xc542768c3711d2 0x2efc5ad850503b6 0x2d6e00f819501d6 0x241e48483db120d) (w 0x1b0416f87bf1ad9 0x282c483887709e2 0x185454881bd0016 0x13b412685231926))) (q (q (w 0x11f452e81d7062a 0x3fc236846f12fe 0xb3c169897f0a0a 0x2d6c06882f50582) (w 0xb7e075801f032a 0x2d1c5a289a30f21 0x13c46c68d9b0906 0x19dc42a882d0d6e)) (q (w 0x21dc0b886490f32 0x13b408186b30112 0x1ed40ec4103832a 0xe5c55d81c696b7) (w 0x2c3c3f882610722 0x35266a487929adb 0x1e1c24185bf09e2 0x1acc69187990d6e))))) (q (q (q (q (w 0x3ac0ca84ed1ada 0x35b60ed82df003e 0x23a60ca84ed11d1 0x13d42df84130f15) (w 0x348c3cc86b70f0e 0x6546b288e89afb 0xbdc6b681db01d6 0x2494497856e91d3)) (q (w 0x13d406e82870816 0x16dc075810703b2 0x16de2df870a81bb 0x12b406e49258e12) (w 0x1e6431c86b709e2 0x3ac0ca8d230c96 0x155c4ef852309d6 0xc0400f82df0a0a))) (q (q (w 0x37647482f3061e 0x3ac0ca84eb1b71 0x32ec3da8d9c8c73 0x35f424187a103b2) (w 0x37431c819509da 0x3ac00f88e9061e 0x104c6d040dd85be 0xf4c252463989ea)) (q (w 0xe8c238812f0812 0x3442ab85230016 0x1a8435b8d91095a 0x3fc0b8864d0f32) (w 0x3ac0ca8103161e 0x7c28282f505e2 0xbc42768d870522 0xb0417a8d071806)))) (q (q (q (w 0x311a081c01f01a2 0x40c54881bd032a 0xbd41608d070726 0xb7c06e80d105e2) (w 0x7c276824d01d6 0x40e06c847a81bb 0x2a4454b82c10a22 0x4be18a82fd05f2)) (q (w 0xb7e18a8c29152d 0x27fc52e80b107fd 0x19c0eb82cf0aa2 0x127450582c10016) (w 0x11ec23c80d90942 0x185c2f9831505f2 0x4bc0f8850f0a22 0xc5417e82df0a56))) (q (q (w 0xe42097c4ed049a 0x35fc12982611576 0x2cfc36088210f7e 0xe82204c195161e) (w 0x7c44e2800b00d6 0x59c02684a50876 0x5bc6c8810b095a 0x94c336864f0ff6)) (q (w 0xb446018d8704c2 0x13b40eb82cf055a 0x141417e81db05f2 0x1ec40ec404d961e) (w 0x354441847b0a22 0x1341608009088a 0xbe40ca812f0812 0x7c06e82fd03b6)))))) (q (q (q (q (q (w 0x370c288856c809b 0xde406c824708f6 0x1acc1c882cf0582 0xbe417e804d0522) (w 0x23ea026c01f01ba 0x124c22e839f07be 0x36423d8477077e 0x280c17f800901aa)) (q (w 0x11ec288857087bf 0x1f6c1cf843b0856 0x155c27681d9050e 0x1c7a143c505138a) (w 0x16fc3ae87930ff2 0x15b4205853d0f0e 0x10ec23d8511139a 0x13b40ec87db0f6a))) (q (q (w 0xa1c14885570a0a 0xc3c1ef88fb0be6 0x374097804d09da 0x2cfa026c195003e) (w 0xa1e5878d1710a6 0x1d7c3ca80110e41 0x1d6c3e587728023 0x7642148dc88813)) (q (w 0x841d38493073e 0x364051847b08ee 0x8617c82c10012 0x94a051c5bf0f15) (w 0x18e4278449d8112 0x98424e866d0ff6 0xb3c1c98391037a 0x9341878a9105f2)))) (q (q (q (w 0x28c6ce449d89da 0x1c82250c4f117f2 0x1d7c3ca8d9d0082 0x2244284571832a) (w 0x36430a88828c73 0x280c17f8c150012 0x18742df87088f17 0x9543c180450f0e)) (q (w 0x5bc085878b03b6 0x1aec41087bf10ea 0x13d407680ef0d82 0x13ac5878d171b72) (w 0x4bc026850505c2 0x13ae0ca801f01ba 0x127424185bd0021 0xa7c0ed81f10042))) (q (q (w 0x93427682f905fa 0x7c06e812f009a 0x3543c54011832a 0x10224eca0305fe) (w 0x1d743c9871f097a 0x1060ca85710b7e 0x36b425084831b39 0xc3c0ec87b50082)) (q (w 0x37409780a50022 0x46026801f032a 0xe8c501810305fd 0x13ac1c7828703b6) (w 0x7c06e812f0022 0xe92008c04d032a 0x1c8434c89f9075a 0x42c0868aa10952))))) (q (q (q (q (w 0x5bc20380ef0eea 0x1efc37981711a12 0x13d41e986c10d6e 0x65404484130c72) (w 0x1362df87928083 0x1e32052cd511405 0x34fa020c75f0082 0x7c00880dd8626)) (q (w 0x348461b82f88023 0x7c2828caf062a 0x17a081c01111f6 0x21c202fc0890826) (w 0x31445dd412f8556 0x143c54b4287987e 0xe3e18a8617025e 0x21dc250ccb909e1))) (q (q (w 0x2efc2de838f0be2 0x9340758db9050e 0xe3a275c31509da 0xbf428882b513c2) (w 0x13ac18a82df05f2 0x314452444eb849a 0xe422b8cc57187e 0x2ebc28f45bd99ea)) (q (w 0x88c00583ab13c6 0xcf419f82b505de 0x442758cae8c3b 0x13ae0818195003e) (w 0x2efa051c0a30f19 0x2f9447d4639850e 0xa341c881d503ce 0x104c05146998626)))) (q (q (q (w 0x1e2e2df878c8e13 0x31f463880eb1af9 0x1a6418981d303aa 0x65400f801109d6) (w 0x1adc20a8b4c89d7 0x16ec22c8dca8d33 0x17841268617025e 0x270a3c9c47d062a)) (q (w 0x2efc2da87a18a22 0x17845e28c3f03b2 0x4b40b345b5862a 0x9042318467038e) (w 0x2eec2dd8a5d050a 0x2c2da81d706ae 0x1e4c2f88a0d01ee 0xc5423e85e109da))) (q (q (w 0x20542338dc68b6b 0xa1c19a8d1b18d2 0xbf417c8c71071e 0x93418a85e10b6a) (w 0x12a2143c47d09da 0x201435085f113ba 0x12cc6ce864d168e 0xc8c65d8171095a)) (q (w 0x16d620980891b36 0x2d1c01e84450015 0x36b425e84b30006 0x1bcc3df86b702de) (w 0x11e41d184070d4a 0x3ac07680ef08ee 0x283404484130b6a 0x6541438d9b0f1a)))))))) (q (q (q (q (q (q (q (w 0x11f40088323003e 0xe08184eb0906 0x1e3407580ff0b69 0x74c23e8a8d18e2) (w 0x120c00181030626 0xe0ca801109d6 0x187a008c5570db5 0x23ea00fc153093e)) (q (w 0xa1e00181039962 0x164a24fc55714fd 0x143c28382fd08da 0x179c2d387cf1066) (w 0x129c02b8ad089d7 0x3ac2218dbb0f5e 0x104c3e345b581fe 0x13d425685b50f27))) (q (q (w 0x348c3cc86b709e2 0x179c0758db914b6 0x2c022dac6db09d6 0x2f24249839b192e) (w 0x145423c8dc3139e 0xbf415781e70a32 0x13b427585b505f2 0x2da2dac5e70db6)) (q (w 0x14c58283cd196e 0x165c142806500ae 0x7643d7890708e6 0x249c22185131582) (w 0xf3607585e70db6 0x1adc278879309e9 0x7643da8d230f32 0x36e41e680eb1b72)))) (q (q (q (w 0xc5418780eb05e2 0x124a1e6c5b50626 0x11ec1df8513139e 0x42c63647af88ee) (w 0x13d43d487f98d82 0x13b468b81c7161e 0x214e3da8d6a90a3 0x206e40d885190a2)) (q (w 0x1ed436087bf19bd 0x206c25684e309e2 0x1f84249839b03b2 0xbfc0ed81f10016) (w 0x39c22183130bce 0x1ebc223830f087a 0x206e27686db062a 0x21c65c0836f1ad5))) (q (q (w 0xfe41d083a71919 0x21c41b6860f0c1a 0x206c17785911792 0xc541e687af087a) (w 0xa1c0ca84ed0b6a 0xf3600186db0bce 0x11ea2daca8f1701 0x1e1a201c4770806)) (q (w 0x1e1a40dc6db09d6 0x120c40d8871862a 0x23a610083909037 0xf36001881b0799) (w 0x2f142f0850f1a1d 0x2b1448381409037 0x206c246846d1416 0x3dc07585e91096))))) (q (q (q (q (w 0x13c427a87930e12 0x296c69187990d6e 0x35f20a0c0eb1b72 0xc0ca8141062a) (w 0x50607583cd050e 0x3645e48c330895 0x1cf414281c68f27 0x35406589ff14ba)) (q (w 0x177c16081d90bfe 0x11ec50585111432 0x212c30b879308ee 0x17fe17e82f91a7e) (w 0x17fc6e1850f0409 0xbe41e6800309da 0x184a102c14105fa 0x75c1b4855308ae))) (q (q (w 0x2f2416089670896 0xda45ed45ff81b2 0x371c40a479383ae 0xb040ec802101aa) (w 0x117c230845d0f26 0x34fc23b8403073e 0x8617e81f105f2 0x17a41b485b51805)) (q (w 0x3645e485ff0582 0x93417c82050042 0xc0a083cd09da 0x2ebc28d4021850e) (w 0x21441ca420588d6 0x7641b686130486 0x294225845b08ae 0xe8439e8d6a814b)))) (q (q (q (w 0x29421f80d7019a 0x8144f98ac303b2 0x30540ed884b061e 0x2961898505062a) (w 0x2c3c27a87f902cd 0xe544298d17038e 0x117430982490486 0x11dc20186d308c2)) (q (w 0x76c0ec836d014a 0xc3c28284ed182a 0x102052c313062a 0xc5405286151af2) (w 0xf3414381950042 0x2f62010c1410006 0x16cc2d8884b0f42 0x11f45e285e11036))) (q (q (w 0x120c43884830f0e 0x861e680030042 0x1063698c2f0b71 0x7c400586e10805) (w 0x1efc0b680eb11be 0x2dcc25684f10d82 0x9346418b371332 0x15408586db09da)) (q (w 0x30d42f582b7067a 0x283400540a586b6 0x654052847d14c2 0x17ac15b833d00aa) (w 0x2a052c35b186a 0x7e4cc8395003e 0x29600180a50041 0x3ac6dc828b0ae1)))))) (q (q (q (q (q (w 0x112a0a0c24d025e 0xbe46e18d55056a 0x16d42d8814118e2 0x17ac276831513fe) (w 0x183a0a0ca7f06b6 0xbc463080411166 0x153411e8c950142 0x31ac5378c5f1726)) (q (w 0x4bc1ad8141040b 0x26620a0c24d0bd6 0x8e41218c4d02a6 0x2efc31c8c3f038e) (w 0x29745468bc50a1e 0x71e1ad85eb13fe 0x2841788c6108ed 0x317c5c9823d192a))) (q (q (w 0x11f40e38c6b14de 0x93453f812f0282 0x5061ad85eb09da 0xbe417e8201187d) (w 0x6540a041c79726 0x2940018021050e 0xc542c188fa8007 0xb7c2828c368043)) (q (w 0x50647d80a58a56 0xc39740218042 0x74c146894e8007 0xa3627586da850f) (w 0x8e411e80d7003d 0x334c61a890d067a 0x7e1ad85eb056e 0x1d521e6c243052d)))) (q (q (q (w 0x27fa21fc713021e 0x29ca22dcd7705ba 0x1e8c38b448384d6 0x105420344eb926e) (w 0x79c106851c8ae3 0x18e63f182508bff 0xbe4369c2af03b1 0x163c556479381fa)) (q (w 0x1e4c17c82fd0f62 0x155c14388fb01fa 0x3f40c047938006 0x1fe60d981270f63) (w 0x206e6ce85bf1a91 0xb0441082cf0b79 0x2746c880090d82 0x206c2dec07b049a))) (q (q (w 0xbf40ed861b030e 0x365c50280fd05f2 0x29400185f30ff2 0x17fa052c79311f6) (w 0xbf22ffc6150b1a 0x29440a81e701fa 0x1e4e00181b3049a 0x9ac2b289fb0349)) (q (w 0x1e0c382871b0696 0x21d40d2c7590f12 0x1fe668b84f50d76 0x1fe423e8d8b1b95) (w 0x2943c98d970c2e 0x1c1420c81a48ff3 0x160c3fc41a58f06 0x21462e485f88ff3))))) (q (q (q (q (w 0x1e1c24184bd0696 0x1d643c187050e36 0x345c27a86b9105a 0x163c3f048538f12) (w 0x3f417c82fd08ee 0xc3fc885308fa 0x1fe63c98d97014a 0x214e54b845b0bbd)) (q (w 0x21c637a84830e39 0x13c435d88750349 0x120c3c741a5897a 0x69643881a50e1a) (w 0x143c28884591465 0x178422d8bd90b76 0x214c29281a508fa 0x1e4c2828d97049a))) (q (q (w 0x1e1a052c7f9014a 0x1c6c1a585f90b3e 0x206c27886b9105a 0x1e520d2cd970eb2) (w 0x30720d2c1a5009a 0x76c3f085f30b7a 0x12f407e82f905fa 0x69423e8d9b168a)) (q (w 0x365c0018a05014a 0x1b32052c7f90f26 0x22c57341a5945a 0x2c0f88b028b3f) (w 0x153c1fa8cdc8b77 0x3e44d545bd8aa2 0x2d8407e81848f27 0xc0db8c190ff3)))) (q (q (q (w 0x302c00540a5814a 0x1ec2438c0030366 0x2bd23d8c1b30246 0x241e47d85570b1a) (w 0x7641b58a3f0729 0x124c073839b09c2 0x13b423c89b9087a 0x302c1898315061e)) (q (w 0x6140138181024e 0x1ec443881b301f2 0xa3d8c003014a 0x145c375487181fa) (w 0xbfc375c47b0806 0x2c15c844714c2 0x21c4052831509da 0x1c6c54e8788925f))) (q (q (w 0x1f6a4ccc6b9105a 0x15b4215850b073e 0x266429e856f1396 0x100a2b6c8770aae) (w 0x272c2c7842b073e 0x15b429e82ff0ade 0x155c1c683151332 0x100e47d85ed10ee)) (q (w 0x21dc6cb84f10eb2 0x1ec427688fb0bda 0x294187831303b2 0x100c6c6442b90e2) (w 0x17b40ec842b167e 0xc5418784ed11f6 0x2943d88d970626 0x4e465a440390e2))))))) (q (q (q (q (q (q (w 0x1454593442b8bda 0x154632456d85fe 0x14f40ec8b0b0faa 0x10ac43b8b3f1332) (w 0xc3c00184ed0eb2 0x1ec46cb8313062a 0x21c4052838d0716 0x164428f4871925e)) (q (w 0xeac1ec8baf125f 0x7c417f8403141a 0xc43880f9014a 0x21c6027809c8807) (w 0x21c40038b4307b1 0x3f40c08185009e 0x100c3d88003049a 0x2e41e480388807))) (q (q (w 0x1bac59c40b38166 0x1fe415c844714c2 0x29418a84ed01fa 0xf260018403036e) (w 0x1c843c889a30ee9 0x272201c75f0f2a 0x10ec45984a500a6 0x1f6c0ec46eb873e)) (q (w 0xf7c30d81870dd6 0x3f447d8a050a0a 0x13b412688fb0be6 0x2941898315061e) (w 0x1272375c0030792 0x1b04410825303b6 0x24946c8826b0106 0xc4c28280a31036)))) (q (q (q (w 0x6240d986eb01fa 0xc05283150792 0x1d7e041883c893b 0x17e43ae834b0e3d) (w 0x100c2e4804d0b7e 0x120c3158807105a 0x249436086b70d72 0x13b443b84f10146)) (q (w 0x201c35b8b3e809b 0x2d1c23b843307e2 0x13423e8b451b1a 0x1bac07e849d10ee) (w 0x62400181b309da 0x13605283150792 0x612201c36b10b9 0x127607e818110e2))) (q (q (w 0x11c0af836b03b1 0x302c00581230306 0x934502849c8b93 0x13602683c90006) (w 0x23ec3fc884f0be5 0x13400181b70792 0x6dc3c985c88dd7 0x11f438484508b93)) (q (w 0x35c23d84770746 0x614427807b10ee 0x172407e87f90302 0xf2402681b70dd6) (w 0x29418783150626 0x61a026c00309da 0x7c457a82ff066a 0xcd65788c70814b))))) (q (q (q (q (w 0x3f44f083a30ae1 0xce21e4cbe700f6 0xf2415a8a231a7a 0x2f9c03d80fd124a) (w 0x2084379804d0006 0xf2627886c10d6e 0x1adc49286f30ae1 0x11f423c83a3167e)) (q (w 0x5dc19a838b0792 0x3f40528be700f6 0x155c28285f110ee 0x5040d9818911f6) (w 0x13b402680031556 0xcd62f78cd48283 0x250a1e4c24d0df1 0x17bc47a44518aae))) (q (q (w 0x17262ad87f28ae3 0x1092375c5ef148d 0x6c446d44258aae 0x1c261888c288df3) (w 0x2e9a38fc1d518f9 0x134c490475d8ab6 0x1e5616a8c068f23 0x317a22ac455183d)) (q (w 0xaec64547b18bd6 0x1fce0cb8ccc8fb7 0x2a5a2c1c3150b05 0x17ac635481b862a) (w 0x29630a80a490bb 0x1faa46dc0cf18b9 0x17b465a47eb8376 0x1e462d6879091eb)))) (q (q (q (w 0x24121e2c3c5143d 0x63c6b74905831e 0xc0db8140831f 0x6040528b2e8283) (w 0x14140a080fd15ca 0xc0268aab11f6 0x5061ce8430814b 0x2b940c08b630309)) (q (w 0x292411c88e68863 0x3e4079800a9243 0x14944bc851a9287 0x239463949998aca) (w 0x25e44f049a385fa 0xaac35b86f31346 0x2c68b805100f6 0x3f417c82b51812))) (q (q (w 0x2cfa4bcc1b70faa 0x14c4bc8dad1676 0x6243ea8c090016 0x3f417c82b5036e) (w 0x4ec4588be692f3 0x25e4458c0fd02ee 0x3f417e82f9056a 0xe3c28889e092f3)) (q (w 0xbf415a897910a6 0xe3e0db80fd05f2 0x3f419f861d1311 0x2c2c005461d8faa) (w 0x259c4f0854f16ca 0x153e3ea80fd09da 0x93400380090139 0x214c2f8854e90a7)))))) (q (q (q (q (q (w 0xc3c18987d50c3a 0x153e1268505062a 0xbfc199807703b1 0x4dc09988b112ce) (w 0x3f4276854f0276 0xc3c18981b70366 0xe3c1c58315071a 0x2940268003049a)) (q (w 0x26e40138acc80ef 0x13403b8430814b 0x20fa03bc00301fa 0x334c19e838f83e2) (w 0x237c17c8c0506ae 0x3f403b85ef056e 0x762026c003009a 0xe7c57f4077847a))) (q (q (w 0x35dc2da85b91142 0xda46bb8c028863 0x2db411c82268a9f 0x179c1ad8c35072a) (w 0x214e1458bc6907f 0x22ca450c30f1951 0xe441fc861d164a 0x10c43d885050c1e)) (q (w 0xd6c2a780fd0082 0x1541c744318bd6 0xadc46f8c35067a 0x3f41ad85eb0862) (w 0x3545b4438f836e 0x139a218c2c10012 0x28c492826b0ebe 0x281421882ff03b6)))) (q (q (q (w 0x6dc2a7818901fa 0x934001804d071e 0x139e4048dac8147 0x17a45a384b507ca) (w 0x281421882ff0fc2 0x2d146c684770866 0x62407e80a308fa 0xe3c0db854f0366)) (q (w 0x28e1268003009a 0x16240f38c9715d9 0x9342a782f905fa 0x1ebc21e84430bce) (w 0xf9438d461d8db6 0x1a0417f81db1b62 0x201c30e838b15da 0x13d436086b71042))) (q (q (w 0x110c21e8d170eb2 0x62407e87af0866 0xc1c781b70366 0x1b6c2f3824d09da) (w 0x36421c5c04d0146 0xf9425a88070d6e 0x11dc2198443168e 0xe2c23e8b451b1a)) (q (w 0x134126838f0146 0x6dc0d9818901fa 0x44c38d40a38006 0x13408180a28717) (w 0xad445889208147 0xbf417c8a7f038e 0x1c21841c781fa 0xc5417c81c70582))))) (q (q (q (q (w 0x6dc302854f01fa 0x9340518315051a 0x26ca051c003009a 0xe4c1ca824316c2) (w 0x22841ad87b115ca 0x366442981d8838f 0x22840e38a0510e2 0x71e07e8181030a)) (q (w 0x13c60c8c090015 0xa3607e8181030a 0xdbc30683cd0729 0x110c17f81490b12) (w 0x2d8400589b9004a 0x3f40c08185009e 0xf962f3828d0626 0x20fc1f284470f5d))) (q (q (w 0x40c07e81c70db6 0x134051828d062a 0x28e12684ed0006 0x129c25182b91735) (w 0x9ac38241038b36 0x1be400541c78f06 0x153e08987228863 0x3152306c4c10841)) (q (w 0x190c27e461d856a 0x64437a464389aa 0x36ac0ec46818316 0x206a3afc23f06aa) (w 0x6a3d7c1d5041a 0xe523d8c501114a 0x22841ad8c351ace 0x206e15a800a8fc3)))) (q (q (q (w 0x20fe0f6855b1829 0xe4a438c75d0e75 0x76435188a5861e 0x1cea351c27304f2) (w 0x12cc27848b18ab6 0x20961b58824924b 0x156c1ca8bd71639 0x2ca24b3c6a303da)) (q (w 0xbfa4a1c943181a 0x7b412e8b89120e 0x1c62483c2810aae 0x64438549798316) (w 0x269e1d189a69347 0x1cc458b89770e0d 0x272e0758d229367 0x201c193898d07e1))) (q (q (w 0x32dc280498d8cea 0x26ca4e6c48916d6 0x26ce0c481bb0386 0x2d424e7c1d51a19) (w 0x32645e84d90192 0x20fa4eec0a30ef9 0x334c00549df8a0a 0x4bc07f80f703b2)) (q (w 0x17bc2ad8ab5128a 0x1de24a2c939056e 0x17b425149fb8376 0x342c3b84a1f8886) (w 0xd2c0868c9d053e 0x28b638d8c910c92 0x28ce1a5810d064d 0x348c32486770e36)))))))))) (q (q (q (q (q (w 0x370c6dd80eb053e 0x1cbc3ac8a2d0886 0x1c1251fc617161e 0xa7c17b81db1b66) (w 0x1934335834b193a 0x1d64587871b1922 0x70c51f85ed0e5e 0x28c4fd81890ef2)) (q (w 0x1e0c6bc89450e76 0x144c23d4a3f8f12 0x1f746df82f10b26 0x2c3c51684430fbb) (w 0x12dc4284a478c2e 0x1dc41a5826b1622 0x20b443a871b0e0a 0x2c3c64886490c9a))) (q (q (w 0x1cbc3ac8a470bda 0x28fc0c487790386 0x251439d80a313f6 0x21463c487831af2) (w 0x1d742c682791829 0x28fe2ad81ed05ee 0x2f5c2c68ac105fd 0x28fc189838d107e)) (q (w 0x214441481ed0ab6 0x22f446c48519af2 0x308246cc41d170e 0x62c6644a478c2a) (w 0x76c075872f0e36 0xde41578d0705f2 0xe4c1cb8261047e 0x26e21bcc73b051a)))) (q (q (q (w 0x296e02780071686 0x11ec28b8cc10b31 0x111c59c8a610572 0x6140278a5b0016) (w 0x2c3252dc0fd0302 0x1c6c38283a3021a 0x1d6451686150a42 0x28b63c1872f161e)) (q (w 0x28b43ac81db0fdd 0x2c3c3978681038e 0x17b43ee47ef8f12 0x5ca3eeca7d0886) (w 0xe8c3ac885b129a 0x2e1c45e843d08e6 0x3ac07f80b300f6 0x1ec4205841d11b2))) (q (q (w 0x36941ca8889048a 0x1de4189830f0e5e 0x1f743f7873b0146 0x296c3bc89cd0a76) (w 0x1cec05183790626 0xde64288d79128a 0x964198823b1111 0x156c3518397072a)) (q (w 0x21441bc81ed1052 0x7044ee873a8663 0x112c1ec800a86f3 0x4c4096877d0c86) (w 0x90411c861d02be 0xe54189830f052e 0xde41c9873b0146 0xc3c1898b5b06b2))))) (w 0x25141ac83790726 0x3798662 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,869295344000442415),(8,16980533489),(9,747732106145612065822313103400),(13,62871522110316105037914252),(15,626471110460741626682739630238),(16,1135044011469840567),(20,1094477526137757831),(21,14497235079),(29,616553988218233288327626342535),(31,309514329630138465305336471574),(32,1117027414004105366),(33,12323911278598405324870),(38,1135013221251162159),(47,34155733468806181718056982),(56,626473225306158197038409457805),(59,130304208887976),(60,136905372827856),(62,82209907429036952849022983),(72,96217066512527),(79,95668115996815),(80,1139516821147566234),(81,106115153797167),(82,8929205998867360899207),(89,53198934889708114599313542),(94,1292568831210217503),(98,127242468005662085500534803),(100,557138609726401480286914453644),(105,118760544723082),(110,1089977225179488425),(129,41543304053427705141847441148231270556),(136,85837127803408787548905491),(138,1751932692720738310),(149,1094495670428213395),(151,9224241334399477915822),(160,123159598211216),(162,981886983952629915),(163,1414228693312036890),(165,9298140900131283918875),(175,56826155070416369027793036),(190,7121159369465101688971),(199,3579078221848289452046),(204,1008911880251637793),(209,11806208973588706598929),(210,37782326473739374294351901),(227,131951059410991),(232,1819489987075645487),(252,1621361843598065703),(254,17229111589060411413045254),(258,42041906583190285751130639984533889204),(259,8781668101465398689926),(265,8597119583838905966732),(266,8560118009301033877543),(276,8781717634463827353766),(279,18438037404183536125165574),(281,386576056749472643801173466243810168381466),(283,9224218816400803995787),(323,1135039613222002857),(326,101167351988383),(332,1080969475564880016),(333,864792845495992497),(336,17833685210871661313736710),(337,136355885326525),(344,1121529913046163637),(345,9003105606938620502163),(355,136351656190009),(356,114859759342597481028821024),(367,76171514204269011489185942),(369,86742825904327642453377050),(386,136352327213111),(389,7708107968796173888456230609363004),(399,9150454358654328406176),(408,76171477301752223667290233),(410,1099011913835569335),(411,8781492448434473623694),(440,9335178535359059763357),(444,623996742055954218483277217913),(445,623997344747949569275357003930),(446,1080959577744744497),(453,85768014356507),(455,5132063720526028628238954220757151),(460,216059672625224),(468,118760745910407),(480,133606300934298),(481,13356179593),(482,1135044011537080521),(484,1080969473349263407),(486,8855504605810728960144),(487,972865491113787527),(492,14094360711),(495,5111781311528610921688233757950102),(498,42041764586501208227287905092699938962),(501,1121529912979316941),(503,8892402614602286325936),(504,12765561280206010277917),(513,1085473624679514269),(516,708174246064032542235635736590),(527,132505379938449),(528,132506252378321),(530,132504641470609),(533,1094495116645810315),(535,131956429430928),(536,716158662213771398),(538,104576326562183575138156550),(543,8043618171433854951451),(548,1089990971155439762),(552,132506319249577),(553,1121528813467697312),(554,1080987619922960528),(557,616568195125877223662843969680),(562,869292046472192081),(577,34155991763778151293124625),(589,103916399558813),(590,6752292045284460068998),(591,16980517051),(592,29319845722906927923716118),(607,37480131907821365445066780),(612,139103053766856),(626,1135030266232520860),(627,12803157411809922351136),(629,86446239585456102966550550),(666,9298280542513911234761),(671,123709823819936),(677,1085495067303846033),(679,9297861642867312123931),(682,9298244511517264969932),(687,4169450606599229603872),(691,76473561115164140616687776),(694,5111786265102230647161016609554582),(696,1099011914909311159),(697,138554640113865),(699,4612203982417885093917),(702,9335178535360402260172),(705,1130540411976687799),(719,986376289995858059),(730,9335178535360401998001),(731,136349106462736),(733,828762947421618314),(734,9298240007363049431182),(738,224308426063926),(740,127558516924591),(741,37783396411922745173442592),(742,1126006022265364637),(766,75869135098843875815719068),(767,9261360000328973820073),(770,139104932995265),(774,1085491220087267537),(780,213856219643910),(781,120407194820742),(783,981871590655615111),(784,222652312666118),(785,224851335921670),(786,224853617901608),(787,3023169),(788,2951794330158877687822),(789,3547451),(790,3219725),(791,9187577545776375972001),(793,111526358554691710335696904),(794,3547409),(795,218256548134952),(796,14508844018487257410519054),(797,3547417),(798,5821670599716483247289810708561946),(799,3318043),(800,3416349),(801,8301994203254759858316),(802,130857453543463),(803,3023135),(807,3514655),(808,1950141653927059470),(809,220455571390504),(810,215512333041718),(811,3187015),(812,3186983),(813,788217906391629963),(814,164380478373928),(815,720663362090942603),(817,3219787),(819,1445681871819456526),(821,3481903),(823,34155991687194967395319822),(825,34457485285849774059577362),(826,3383611),(827,3416379),(829,1032514839326225955247297888316),(830,37478951172067865624117276),(831,3350845),(832,85771570913311),(837,3547457),(838,9298167940976811344081),(839,1139547611231649980),(840,3285357),(841,95669055742107),(842,224306009833544),(843,557139818393957665187208216715),(844,1589823999741927438),(845,100948626730101158072352838),(846,436897544447148049),(847,3023183),(848,3481935),(852,116560246251666),(853,2842945),(854,2842911),(855,3514715),(857,1085473625417687185),(858,13355860106),(862,4169450606599229636640),(863,124808663982230),(867,4427691495237074911272),(870,11585118278274758623261),(871,837771247530205330),(873,1094475326778867880),(874,1085491219751575712),(877,16980533486),(878,11806208973589243494429),(879,9224214307853307166858),(880,1126015917870137491),(881,34156139261156903793066016),(882,1126033512673812693),(883,1139547611231355049),(884,1878069771338743868),(885,1121529911972421813),(889,3383631),(892,87421711687819),(900,1121523862846480534),(911,1135044011536949417),(921,133053122068510),(924,14832836817),(926,9334975834338937225364),(927,9298028306845622304814),(934,16644980918),(935,136354475171936),(942,101167352119471),(943,76171513983568989845381297),(965,136355548913776),(968,9335147007962980720844),(969,824246703410520199),(970,103916131229846),(971,133605361385670),(972,3383583),(973,2629919),(974,12802603372845937917984),(975,1292568831210160160),(976,8929273590249864986791),(977,10551947470165694996502),(978,1292568830941724704),(979,8264979067335235330075),(980,66498041301226114029617291),(981,3383599),(982,12986944725439260139551),(983,76171514204247570341306537),(985,100615380738099),(986,106114483200145),(987,1491065),(988,133603951558803),(989,9224385467731911377050),(990,1139548160517701813),(991,3547423),(992,4575283473772280610860),(993,1126003273486254123),(994,11806425149669892284448),(995,8855419025868775497821),(996,2482463),(997,10551947470165694996494),(998,86441775180659589822799886),(999,1139547611231748280),(1000,1094477525801844870),(1001,1013406134097330321),(1002,100615985512590),(1003,11806479192865622130736),(1004,1135043461982617785),(1005,1099011912291958931),(1006,9298276039462563029175),(1007,14027399318),(1008,76473524077542662844252320),(1009,1364608281359892494),(1010,837771247731761298),(1011,1139548161054187691),(1012,2629947),(1013,1013416029701955726),(1014,1445681871819423758),(1016,14508844000472858901004302),(1017,2398328957001978265617),(1018,9335178538109382574258),(1019,19647258394216945615552526),(1020,824246703410528401),(1021,3514721),(1022,2892097),(1023,1445708812874547232),(1024,1292586425543950368),(1025,1445724207648047164),(1026,707150362641645626),(1027,3383643),(1028,2892123),(1029,1562782060006162458),(1030,2580767),(1031,102814874558598),(1032,4612208486017445355549),(1033,76169447916704787734986908),(1034,72542670448848202592682128),(1035,139103322218696),(1036,130305081319584),(1037,842273747645841542),(1038,1589806406616612896),(1039,106115020226720),(1040,3547439),(1041,8781442908839042203787),(1042,869290946961080477),(1043,100617260753046),(1044,2048175),(1045,1071960626908471438),(1046,3416445),(1047,106114953126063),(1048,213310893555784),(1049,1139547611231617208),(1050,9224241334399545000109),(1051,9335178507319298637978),(1052,9224214307851964899467),(1053,1589797059895312398),(1054,1589797059895279630),(1055,9150666048727602815144),(1056,102815008776326),(1057,788217356300238987),(1058,136352328237120),(1059,136354475720800),(1060,1139547611231699122),(1061,16980492507),(1062,19647258394225192422604814),(1063,120407261962387),(1065,869295344739156113),(1066,3416411),(1067,1139547611231748312),(1068,2744607),(1069,157785287868430),(1070,626472622208523625060424384689),(1071,2951812335760220307470),(1072,127556637876399),(1073,100617059385486),(1074,1134992872366907451),(1075,19647110820264355939139598),(1076,8781492448984833335435),(1077,9261351020069498773677),(1078,1080987620124303517),(1079,118761551216787),(1080,101167352119342),(1081,8892402621749917253808),(1082,3481969),(1083,1135030266030686301),(1084,136351858475181),(1085,11806208971939372072977),(1086,19647110820272602746191886),(1087,6494024117452704669832),(1088,9298244511517264707756),(1089,1126020317459988618),(1090,37783211921949166198521888),(1091,720663362091008147),(1092,9298010295746184970396),(1093,1126002723596443802),(1094,1445688469694595098),(1095,19647258443769736931311642),(1096,693273021172001792512732831754),(1097,8966135553747634798738),(1098,19647258394225192691040270),(1099,8781487944834846146698),(1100,1418669620776599584),(1101,837769590611591225),(1102,76473782584190413452181704),(1103,1071952929991499918),(1104,1139516820879220896),(1105,1013416029702013078),(1106,869298094457921696),(1107,11807051219837286547504),(1108,1126002723126460459),(1109,133605361270938),(1110,123709890978009),(1111,7084252354570109820987),(1112,1957934),(1113,121510129402006),(1114,121510129442966),(1115,120407194755214),(1116,8855301946026721869968),(1117,134704738697416),(1118,15101272268),(1119,1013430876397363357),(1120,136904298930380),(1121,136352328261805),(1122,995414278596526215),(1123,9298280542513307254996),(1124,123709890977992),(1125,111230362855936439955882032),(1126,136903694032953),(1127,864792845495984296),(1128,1121515066820534441),(1129,41377089736435130723470888428345884811),(1130,62871522186872349894213771),(1131,7121280982050149761170),(1132,1013424825862111377),(1133,10403111055),(1134,66498041301227763498385548),(1135,1094477526070509718),(1136,123709555318944),(1137,1094477526070542490),(1138,9224241334398806737050),(1139,8818412964777196601498),(1140,869298094524932263),(1141,123709823721632),(1142,1139548160517701693),(1143,76473782579687914410311897),(1144,1013397337668722827),(1145,29319845722916825407553568),(1146,133605360877718),(1147,133605361385622),(1148,2730433392477196206094),(1149,2048241),(1150,136905573990569),(1151,14094508182),(1152,8154384215269987958920),(1153,8781519470032506200206),(1154,3579078226246335963158),(1155,8966203093448192811143),(1156,1126020317460406426),(1157,6973675491067398676618),(1158,1094498968359362743),(1159,9298244511517265076432),(1160,1013430876196315281),(1161,3357685765020355543046),(1162,130855911104678),(1163,136904298872982),(1164,1139544860909068461),(1165,1126020867820241100),(1166,11806479192865420607517),(1167,14496743507),(1168,8818412964777934823578),(1169,138554371711148),(1170,12987070831177367224352),(1171,133605831172274),(1172,4169401060405654667278),(1173,1121528814340014256),(1174,810744151671103634),(1175,8966162570948157792422),(1176,29319698112917294823981078),(1177,29319698112917294823981070),(1178,1842040971433844776),(1179,10551803340134145040406),(1180,16309403835),(1181,1121529914053034197),(1182,12765709902292852490266),(1183,29319845736440270149648410),(1184,1657386792527921249),(1185,601711703625623151040133324938),(1186,1135040709713682615),(1187,1139516820946149533),(1188,616566981956874076480680198176),(1189,8117288055794293702795),(1190,981870484633411611),(1191,9298244511513506578601),(1192,1121523865061089449),(1193,13577312604388260847663),(1194,136904298954960),(1195,1067476821242183880),(1196,824256049930616982),(1197,869295345343209638),(1198,1121527164267331753),(1199,1071980968544755881),(1200,136905574195416),(1201,1139547611231781084),(1202,619045284241096700763609383062),(1203,869296994946244768),(1204,76171551124784806201295058),(1205,1013428677173059743),(1206,3579082725450802528270),(1207,3579064711052024610830),(1208,986403780672577675),(1209,1049444828667314345),(1210,138004280074406),(1211,1288047087694594065),(1212,1008892084880678943),(1213,11806425149669825175584),(1214,2951794321361710825489),(1215,1121530462130938039),(1216,708167595791243854139286085654),(1217,309519165813032273038830600224),(1218,66498742218955219549765772),(1219,123708816728209),(1220,95669055742095),(1221,8458383848191200402402953375744026),(1222,68626466488985379665682959290887020570),(1223,981886983818403975),(1224,4169297444625050714129),(1225,1121526614444441805),(1226,508947441903681553),(1227,1135044011470069968),(1228,911224823001645758591151767566),(1229,5071216492622911814933487172337811),(1230,1121529914053107925),(1231,100615448576138),(1232,137454591606934),(1233,1116971880478416927),(1234,19647258430245742634549270),(1235,14496096279),(1236,8781442908838840983698),(1237,720663361621205127),(1238,10551947470165694996497),(1239,34155991687204313848217632),(1240,12765709898993713274909),(1241,708174246322318525155549347952),(1242,1441205211435073592),(1243,66498742345067554189582476),(1244,14094033031),(1245,29319808829428677921341469),(1246,130857454813223),(1247,139103053611165),(1248,2744641),(1249,1089990971088339142),(1250,16175087817),(1251,1085473625686147217),(1252,136905171419337),(1253,1288112509710237727),(1255,8929061902373466005673),(1256,14497235145),(1257,1715924790516842528),(1258,37783211944482009621430304),(1259,16309428443),(1260,1121502422705283232),(1261,100617260548231),(1263,9150675063623438950568),(1264,1130512370671730834),(1265,14496743559),(1266,75566792792319196128297106),(1267,29319845686869884500394006),(1268,1071953479478657070),(1269,828762947421692051),(1270,14020088509750865256508),(1271,132506252443808),(1272,133055538405577),(1273,133055538462921),(1274,138554640179401),(1275,1094477526137757862),(1276,121510733349021),(1277,106113677910112),(1278,14496817287),(1279,1121502422705299632),(1280,8781695138456325701800),(1281,8929061901822569136274),(1282,1089973376687267975),(1283,16711753878),(1284,12323397906179002908752),(1285,16711885004),(1286,14497013895),(1287,9298280542513307295960),(1288,9298280542513911275736),(1289,11806479192865622130720),(1290,11806479192865622065184),(1291,8560307182477562552494),(1292,1139547610493149365),(1293,9187523508080217735342),(1294,9187523508080217759918),(1295,133605428519114),(1296,136904835498156),(1297,842273746773524627),(1298,1121529912375042229),(1299,134706416558269),(1300,1139547610493419733),(1301,136903694672041),(1303,309514329630174497402702397472),(1304,136905573990601),(1305,11585118260681968443421),(1306,9335178535360200933549),(1307,4169432588352093552672),(1308,1288059732145463322),(1309,1126030213669077197),(1310,1139547611231641817),(1311,621520862088275594856824758447),(1312,76473745663681218024734920),(1313,544757697290793402271590924428),(1314,9224466514930870706330),(1315,1099011915781652647),(1316,869297544769175725),(1317,237499880882190),(1318,133056880492710),(1319,1139547611365736648),(1320,9224218816399394660499),(1321,1121530463204868153),(1322,8265136760399987286172),(1323,1842034374364004401),(1324,819750800968704143),(1325,5111781311828813059101746722496668),(1326,1121502422705299616),(1327,121510599155912),(1328,133605159788691),(1329,133605159518355),(1330,8892402627796627038377),(1331,851282596369686674),(1332,869298093987979421),(1333,14496686215),(1334,136905573720233),(1336,34155991763778153507848224),(1338,133605159911571),(1339,75566829690313690879967366),(1340,824246703410593939),(1341,123709018439840),(1342,16309403867),(1343,16980492475),(1344,1139547609419415733),(1345,1121520016770400416),(1346,9335178534809304006837),(1347,72846562326917117336223944),(1348,1130540411842740422),(1349,9261387048867457597652),(1350,136903694753961),(1353,774704907479539853),(1354,1135041812513890484),(1356,94018647244934),(1357,309514329630138468605683433504),(1359,544988887400325180),(1360,1842004685268148230),(1361,1747432393037717551),(1362,1824007878944710662),(1363,123709890822301),(1364,1013428677374443677),(1365,16309428411),(1367,9335178504019622731930),(1368,1013412731167154318),(1369,1585388571379564576),(1371,1094478076094660755),(1372,869295895300276381),(1373,106115557032093),(1374,869298644482097320),(1375,1126003273486385299),(1376,12282159242),(1378,1139531116342476954),(1379,1657454962584191024),(1380,9224218816399797379226),(1381,9298023808193931870364),(1383,87421309042826),(1384,98416425255046),(1385,75566829861463123251609746),(1386,8264974608270527529104),(1387,8781487944834846253198),(1388,100617260753031),(1389,101167352111254),(1390,87421308977286),(1391,10671546506),(1392,1008906378532102201),(1393,599229174824033439647664390290),(1394,102815075917971),(1396,14228750535),(1397,131957301805227),(1398,626473226745148367570164220060),(1399,42041784876348427154792627861454028955),(1401,15638012054),(1402,130857051480199),(1403,14497161366),(1404,57124143269719434202447886),(1405,121510330286227),(1406,96718677547955175890878481),(1411,1121528814340161702),(1412,9335178522163913654445),(1415,86871082655759),(1416,1657386792259026961),(1417,279794095989311702883513843726),(1418,842261101920100502),(1420,19647110851798349490937870),(1421,864777994169081871),(1423,96768768688270),(1424,56826413423925238221193362),(1425,9224218816400468467851),(1427,76171551124784806201073842),(1429,1085464278964977830),(1430,96217938935951),(1432,1126002723596443818),(1433,1071958978312134825),(1434,9335151511010368905354),(1436,824250002012627091),(1438,227062774890510),(1439,106394770402113081007939616),(1440,8264857502583775559738),(1444,8892402627797768110256),(1445,6826115061372641673377),(1447,87971601817747),(1448,8301958174457740894356),(1449,96217939001479),(1450,1126020313701834890),(1451,136903292166328),(1452,136902151184556),(1454,130307229163723),(1455,716152614832693386),(1456,87420973490319),(1458,109412078534791),(1459,52594139911488624389079174),(1461,9298172442926029996188),(1463,76170628652458287555674268),(1464,6936818046562083356826),(1465,1139547611231781052),(1466,56826413423925238221193367),(1467,819734300642893839),(1468,869297544769216672),(1469,9335151511560124850348),(1470,1135028616763613340),(1471,1121502421899878560),(1472,9335178535360401997996),(1473,972892980448051346),(1474,9298280541963953766569),(1475,123709286916241),(1477,1085466478122492072),(1478,132503232192687),(1479,9224218816401005437067),(1480,1585329197751697440),(1481,1139516821147680944),(1482,123157517066336),(1483,136905372827824),(1484,132506990543024),(1485,7490215850328657715346),(1486,132506722107568),(1487,1085491220020134100),(1488,76473782584192613884854489),(1489,9335174027362191507637),(1490,1121530463204679852),(1492,8855301948225745174700),(1493,990912328639144093),(1494,1117024664621359272),(1495,131957033476281),(1496,9298140884736309698590),(1497,86871888371745),(1498,1121527164266995881),(1499,1126033512673460371),(1500,136904835760332),(1501,9187347846252058771629),(1502,9335151509361906786461),(1503,1121502422369714342),(1504,14496882823),(1505,1117024664621293736),(1506,1121523865061171383),(1509,131955691233424),(1510,8855450586257519452304),(1511,986375739971616902),(1512,1103483076057931942),(1513,9039854957905986379926),(1514,8302021236950171861131),(1515,1071953480082833547),(1516,8929061902373466046630),(1518,1085473625149415592),(1519,132504104632497),(1520,8892344068353730928655),(1521,136901614297260),(1523,842273746303697030),(1524,16779190447),(1525,37783211921949165929889821),(1526,75564800543955386132258950),(1527,4427691501835755520039),(1528,1080963972637270070),(1529,869293696008683665),(1530,106114953126033),(1531,68009899714159784504950952),(1532,1585329197751664672),(1533,819741997224173585),(1534,1657386792259166225),(1535,1139516820879220912),(1536,1134986279256858705),(1541,824246703410618515),(1543,1094475325906346131),(1544,864776896872185889),(1545,8781442908837834277003),(1546,9150666055327558205606),(1547,7121168378859754864656),(1548,828762947488833683),(1549,788217906391654539),(1553,869295895300268189),(1554,1121523863249158325),(1555,1008885488952279121),(1557,101167352135855),(1558,9298244511517264969869),(1560,71937580309205586516566160),(1562,1094478076094898346),(1564,1094477526137757865),(1565,123709890961565),(1566,124258102853737),(1567,842273747646120104),(1568,869297544769167533),(1569,1135041812513841332),(1570,15973703867),(1572,133605361385607),(1573,1841989291568414730),(1574,75564763632450092364177562),(1575,6899906541816393212058),(1576,7121285486199533084817),(1577,6936818042713054355603),(1580,46849454574777929994330134),(1581,1139544861982597307),(1585,1657452763560673297),(1587,136903225057464),(1588,9298262511619103187123),(1591,101167352135827),(1592,842274297670369430),(1594,101167352037511),(1595,136350045986846),(1596,9298280542513306992820),(1597,9298280542510085734569),(1599,101167352111263),(1600,131403183644810),(1602,9334894775044209442970),(1603,133605361016971),(1604,75264635255001721230229672),(1607,711654509138894875),(1608,86446239585456102966550542),(1609,136905574195384),(1612,139101174472872),(1613,9187564040474582171816),(1614,539789007449265799106931187726),(1615,9187564040474582122543),(1616,6862891406993494630427),(1617,16175194158),(1618,123154966257695),(1619,225322920576877649162462814225),(1621,1364644019581943840),(1622,2031731),(1623,2031858),(1625,132506722255014),(1627,133605361328329),(1629,34155733486820580227538966),(1630,869298093987979409),(1631,101716906614956),(1632,1135043461982658745),(1633,720663361889624199),(1634,11806425149670160719904),(1635,1121520016233332893),(1636,1771099121151472033814),(1637,279794095989311702333623812110),(1639,4868293345967603203088656224075916),(1640,869298093920878737),(1643,118761350127763),(1644,869298093786661009),(1645,94907429095759373452927002),(1647,86446239720618525129564192),(1648,1013416029702013070),(1649,1837537373954220104),(1650,6863017558368784269427),(1651,1288112508703596570),(1652,788217906391629969),(1653,106390084321065885076029457),(1654,1121529914053107921),(1655,1121529912375124149),(1656,1121502422235340957),(1657,1013428677642551441),(1659,950361788171845811),(1660,1085491220019667089),(1661,1139534415280013472),(1662,133056477839526),(1663,1292559484488859662),(1664,69292378575947752997978706248991203359),(1665,1657386792259428400),(1666,1914091971019546672),(1668,10551947470166701637663),(1669,8458383848191200402402401539301402),(1672,1121520017038999712),(1673,9187564039927443488925),(1674,136905372442797),(1675,131951059804241),(1676,1121527162387898534),(1677,9298262516566905512115),(1678,819741997224288271),(1679,34154552733070276230897686),(1681,1288055334098952214),(1682,139100906021032),(1683,111230030706451772110012464),(1684,874058210368691508877979942944),(1685,2398346971401226027025),(1686,34156139337732941200875552),(1687,7084261355171288047631),(1688,9298140877039728304144),(1689,1008927826593251472),(1690,9298239962829606625341),(1691,8855419025868774957083),(1692,34155733486830477442932768),(1693,1585388571379499040),(1695,1089973376754573481),(1696,6491118844266153468700924303376398),(1697,136351656935452),(1698,136905372663992),(1699,792357796324418850233786949664),(1701,6863008500583537827867),(1702,1139547609419653304),(1703,2103176548773827706911),(1704,100616522317962),(1705,106394622792077815088644128),(1707,138553095626845),(1708,41875144472763757057525538908229812372),(1709,1121529914052772021),(1710,1121529913448792245),(1711,9187573054823682474163),(1712,7084252339176946802719),(1713,1139547611097333965),(1715,98967926169768),(1716,10551803340134145040398),(1720,136354073067610),(1721,9335178535360402038965),(1722,138555109589116),(1724,1982585),(1725,837756396002205711),(1728,136351925583930),(1729,869295894427861149),(1730,136355549462640),(1734,1116994968679555130),(1736,12987624799770459734048),(1737,1139547609419407541),(1738,869298093786652817),(1739,85771571437601),(1740,1139516820207952017),(1743,106394770266964407102406688),(1744,9298239962829606887517),(1747,1121502421430018193),(1750,12987624852547017867296),(1751,86871083065377),(1752,91282754799923772919242790),(1754,1080949679992872993),(1758,131407277654226),(1760,131405733748886)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546959,get4 s2546959 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546959 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcc430ec1c10ef1 0x762351c73b0146 0xbfa3becabb114a 0x7c41d58baf125e) (w 0x61400589b913c6 0xa3460581810246 0x21b44b447b181fa 0x1fbe28f846f08e2)) (q (w 0x192433b83270eb1 0x1ac0b0810b02e6 0x121445e80e709b2 0x1fbc289859108e6) (w 0x1cbc075829f0ef2 0x3fc30b800b161e 0x83417e82b90bfe 0xd0c1b381e712b6))) (q (q (w 0x1ec41c98397102a 0x2bdc1d045ff8e76 0xbc40738b51117a 0x1f642c98b27088e) (w 0x205624c87708fdf 0x12b4324885190aa 0x10cc085816902e6 0x3dc2cb815f01ce)) (q (w 0x229632180eb05e2 0x229423d85910ad9 0x190c3ec87ef0a26 0xc3c1c482970482) (w 0xc4c3ee87b1161e 0x27441d043898c2e 0x162c5a888bd0adb 0xbcc07b8c1501ce)))) (q (q (q (w 0x238457447dd8c2a 0x190c3ee80c908f2 0xe5414b82410712 0x1cbc18787791576) (w 0x1ec405185ff0626 0x1ed43be40c98e76 0x1a8c6bc80c910a6 0x1d72064c33106f2)) (q (w 0x277c198c31304f2 0x2f5c56043798192 0x28fc17f8967071a 0x20fc1bc858d128a) (w 0x7b4414855b0662 0x296a064c7870192 0x2ae21bcc28d0f62 0x9244444389861e))) (q (q (w 0x109c1cb801b0ade 0x155c4e38291084a 0x1636201877c8493 0x17fe39d80a313f5) (w 0x190e39d80a30ef1 0xaa42a186910ce1 0x17e410c83e90596 0x5440a781110bf6)) (q (w 0xd2c51984b70652 0x25343b887890e36 0x19243208677105a 0x1cbc0a7c7591922) (w 0xb8432181c3161e 0x62439d85750aba 0x1cec051861d0bfe 0x296c20181d88147))))) (q (q (q (q (w 0x155c143828d061e 0x1cbc340814e8553 0xb843218249161e 0x1cec14385750aba) (w 0x16342ab8a7d0146 0xa1c53e80a30552 0x3246578557128a 0x53e18989ce8147)) (q (w 0x26c07e81bb07bd 0x26a124c50515ea 0x2ac12489071286 0x87c11d8b99072a) (w 0x1d7418781d900ee 0x2cac12e8bd70662 0x28c140855903da 0x4bc10240a38192))) (q (q (w 0x40a055c35b0bd6 0x3262f38443098a 0x1a04387819d0ded 0x4be0e089b28207) (w 0x11ea055c0ab0145 0x7c2898ac10b0a 0x1541138b35071e 0x2ac15b8c35067a)) (q (w 0x28c1ad85eb14fe 0x217418987e0803f 0x22841ad83950726 0x15c560847a8157) (w 0x32425384a30a26 0x3262f38443098a 0x149c0f086590d91 0x158c12980190a8a)))) (q (q (q (w 0x25f410c83d51622 0x664ca88750cd6 0x19341358417194e 0x1e1c3978705023a) (w 0x3243b88cdf0f06 0x32bc36d8b0f0eb2 0x7040e1801f0e76 0x17d417081890376)) (q (w 0x336200fc6430146 0x370459c420586da 0x92607e83e5088e 0x13fc30883f51179) (w 0xaa626d836f09fa 0x816429820503b1 0x105c65380190c99 0x1dc466f81c7129a))) (q (q (w 0x1e0c3c3872f0e0a 0x17d417080c90206 0x1b6c1248b0f0eb2 0x190c00f80ab0e76) (w 0xaa410280a3195e 0x7c4508caf0bce 0x20fa00cc0a30c86 0x1b6c53f8505029e)) (q (w 0x6605180190ab6 0x7e2ab86db195d 0x31ba00cc0a30032 0xae44cd40a3856a) (w 0x1ca2055c44714c2 0x952064c195035a 0x1d4a0a7c24f1a5e 0x6c453c4205835a)))))) (q (q (q (q (q (w 0x12cc4e989ec8493 0xbfc06c8a028553 0xcfc1b18c848597 0x24c0e6430f8bd6) (w 0xc3c1118c848627 0x14455781cc861f 0x17ac0c381810116 0xcf410b8af8871f)) (q (w 0x4b438743df8682 0x1a2c3e243e5826e 0x13d453886c10ba2 0x189c3e243e984d2) (w 0x9a42e785d30aca 0x150e6b087288a4f 0x15922c6c47d08ed 0x165a2e7c3870ba2))) (q (q (w 0x66c38745d1887a 0x2a7a2a1c543034e 0xb440b345fb868e 0x17fe04a87d485a3) (w 0x166c2cc85e71981 0x119e23381668c3b 0xc4e0c08313030d 0x12cc338c3490b95)) (q (w 0x9f40f182588d03 0x35c2cd45598ab2 0xd24680469181aa 0x1ecc19346a38cee) (w 0x1b2634486790706 0x2923bec1b50309 0x162c47d40a5800e 0x1ece1ed84a88f63)))) (q (q (q (w 0x7622d6c5ad0ba1 0x2eda2e8c82f1046 0xf6c25147dd8572 0x98412d837c8fc3) (w 0x208e1e2842c8fdf 0x12a23d9c1390f65 0x1fb21edc3db027e 0x1ee23f6c7c504d2)) (q (w 0x1ee6282800b1582 0x20e23f0c7e11235 0x20e65f382b7026e 0x11e42c7851105fd) (w 0x154252485388ee 0x257c69f44a5912e 0x12763fc849c90bb 0x26aa03ac04900e9))) (q (q (w 0x110448d48a181f6 0x1bd2220c5ed073e 0x298a452c19f0352 0x2ba43cb490781ea) (w 0xc042ce8884925f 0x16624a1c5e50bba 0x16a421e85e10fca 0x23f44678594928b)) (q (w 0x2ff43a548cf8bc2 0x8045c2495b8df6 0x257e64d852b1966 0x259e22b84630b31) (w 0xf3a4b4c1bb09f9 0x33407343cf81f6 0x1d2c4c18740819b 0x17043c349958ea2))))) (q (q (q (q (w 0x1fbe30a87ee9337 0x185448788530e91 0x12646d849b38bce 0xe1c34187ab100e) (w 0xbfc39d830103b6 0x1d243f7886305f2 0x10cc256899b1366 0x1cea3f7c4770b1e)) (q (w 0x1fbc3b349b390c6 0x1a0c40388148fdf 0x1f1469a837e939b 0x1cec1e48767139a) (w 0x1774180851111a6 0x1543f789610bc2 0x10cc22385810292 0x5dc0ba847708f2))) (q (q (w 0x6240da81b90376 0x179c30a84ad0a02 0x2bea1bfc10b0bde 0x1fbe5b7814901ea) (w 0x48456787df0741 0xfcc27c87ef09aa 0x234e4cd87488fbf 0xe024e8c2670e09)) (q (w 0x1c4a446c865111a 0x3f446949d3833e 0x1f7c027818513bb 0xdfc27c85ef0bce) (w 0xc1618287428fbf 0xef42ee858108e5 0x3f44a249df878e 0x2445a84730a12)))) (q (q (q (w 0x17f43f784570bba 0x1f7c4ef8aa70742 0x179c1bf84f907e6 0x9c005437f8bde) (w 0x11dc23c8187088e 0x1dda3efc37f15be 0xfb41ee454f8a9e 0x1d8c1f8871487bb)) (q (w 0x215434183870ea6 0xf2412986690f56 0xbfc487830103b6 0x1cec469885305f2) (w 0x210c219858f00f6 0x12b44ee8477030e 0x179c47885ef0c2a 0x1fbe0dd84f90312))) (q (q (w 0x13e445ac5e7132d 0x277e1bf87df0fde 0x96c44f82410539 0x226419449fb80b6) (w 0x28b61c587709133 0x21944fd82171132 0x1c6c02e815093f7 0x219444c821700b6)) (q (w 0xe043428641145a 0x23c443289fb06fa 0x277c3a483030eb2 0xf742f78615095a) (w 0x1f7c0dd81890bce 0x1760dd876706fe 0x21d43c18b110e09 0x1d6443283810d0e))))))) (q (q (q (q (q (q (w 0xc0429283c90ece 0x16042f085dd12c2 0x5e404a84770e76 0x179c47885ef00ba) (w 0xdfc3ef87ef0376 0x160442985dc80bb 0x1fbc02e80fd08ee 0x234a02ec7df06fe)) (q (w 0x2dbc21680fd133a 0x17428088e10302 0x1f7c47885e716fa 0x162c28d405d86fe) (w 0x10b41e383bd08e6 0x1364280842102a3 0x23c402e81b509aa 0x17630a837f0fbe))) (q (q (w 0x234a1bfc51101a5 0x1f7e27c85e7132e 0x8b435381fb0ca5 0x113421c8a150592) (w 0x1dc20fdc3830bf2 0x1a0c3cc822d9a12 0x9a43c14439870a 0x1cec3978439089b)) (q (w 0x18544a1837f112e 0x10e63c488650312 0xca4329c34b0e35 0x253427586490cee) (w 0x96c07582170d4f 0x1794223838d08ee 0x225c5e0837f0016 0xdfe0c485ef0c2a)))) (q (q (q (w 0x1dc438d82a10d99 0x77c0ee82190436 0x19dc4a682530c72 0x3244326866b0c92) (w 0x1cec5878749038e 0x1e240c4872f06fe 0x179c21c87670386 0x30c0fd41dd8bde)) (q (w 0x21941948851064e 0x1e64341882d0cee 0x253464880c38c92 0x1d9c3c481df8e5e) (w 0x1ec535809b0386 0x6242f3857503ba 0x12b43ef88d30eb2 0x13a20eec5ef00ba))) (q (q (w 0x273210dc2170d2e 0xb1c5c183830866 0x25340c485e710ca 0x1abc40a42a18e5e) (w 0x1bd21bfc3290cf2 0x32441bf834b0102 0x1a5c10b88510c92 0x2e0c219845709d2)) (q (w 0x12b415088450386 0x240c485ef0bce 0x2e0a150c72f129a 0x324432488510866) (w 0x1cbc4a682a100f6 0x35d40048189095a 0x86c1bf42a18bce 0x2e0c10dc43308ae))))) (q (q (q (q (w 0x17bc2f384ad10ca 0xdfe397894d0012 0x32445eb8b0f0e75 0x17742888649071a) (w 0x160423c88510bc2 0x70c5c181010866 0x2400281890c2a 0xdfa1c6c72f129a)) (q (w 0xe343b381df00f6 0x6242f38575095a 0x1d642f387890542 0x77602e85ef03ba) (w 0x2c2c78bc105fd 0xa86530899f08ee 0x13ac075821b08ed 0x21940ef807b0186))) (q (q (w 0x17bc2f38575095a 0x620efc72f129a 0xa840ef87670b06 0x179c02e87890312) (w 0x7762f7875903ba 0x2f84397885b1301 0x77e213840b0bde 0x26c44b851712cd)) (q (w 0x86e2f7861515a2 0x1cec10d80091705 0x3ac47088c503be 0xe8c5be842708ee) (w 0x179c5b7845708e6 0x40c02e81dd0a02 0x774280842700ba 0x224481873a8437)))) (q (q (q (w 0x1a843b3840700f6 0x1a9c32680c3042e 0x1e24397894d09d6 0xa860c5872e8187) (w 0xe8c07580c31a86 0x12b42ba86150bce 0x2514068896686ff 0x11cc2f785dd0a12)) (q (w 0x10b21c6c45708ee 0x238402e821b06fe 0x11cc23b85010816 0x17f45be8457071a) (w 0x86e2f381dd16de 0x9841408a150ecd 0x85c0f682590d06 0x13ac353873b0f32))) (q (q (w 0x1d6430a872f03be 0x25f438641df8bde 0x40c0ef87370a9e 0x102c3ac85e7084e) (w 0xa8438d41df8bde 0x86c0ef842d0186 0x11dc1d180eb0eb2 0x2dbc205845708e6)) (q (w 0x2df40ee850111c2 0x179c30a8575095a 0x2a9a061c05d0bde 0x47424c41dd93ea) (w 0x86e3d186ad03bf 0x1e1c3c183490615 0x1e6441686830ece 0x1c12150c7a30c92)))))) (q (q (q (q (q (w 0x77c35887bf12ee 0xa8407584770866 0x229a150c771023a 0x1d9c3c1870504e2) (w 0xc043d187990d06 0xc2e23b8b5701d6 0x86c2ee80eb15e5 0x179c18584330b02)) (q (w 0x2aa41d682a10ee2 0x13e40e081bf0e5e 0x30c0ee84ad0312 0x54202ec5e700ba) (w 0x1742808b870c2a 0x30c0ee84d909aa 0x1d642f387890bce 0x2cfc423405d8bde))) (q (q (w 0x30e50a86890ff6 0xe0c130867b0d09 0x21141a482c70186 0x1e1c1a48a9e8187) (w 0x214a0a8c7790ece 0x185406181dd81fa 0x105454d40c38bce 0xa863bc87670e0a)) (q (w 0x12b448789970185 0x13940d981b10c2a 0x30e0c485e700ba 0x30c185c1410d19) (w 0x179c02e84e50362 0x17425681508187 0x234a1bfc5e7132e 0x1854487899703ba)))) (q (q (q (w 0x265c0a841dd8bce 0x1be456e8476871b 0xfcc270814108ae 0x139406183cf03ba) (w 0x13ca061c5e700ba 0x6bc27941dd8312 0x1e221d6c7810eda 0x72c061c5e70186)) (q (w 0x26b4382443980ba 0x364436087bf0e5e 0x6427ccd710ef2 0x12b40c48439116a) (w 0x179c02e830b0186 0xc2c256838c8873 0x13e21c6c5e700ba 0x2f7c1b383930632))) (q (q (w 0x36bc652872c89f3 0x2f7c1c484f88a9f 0x100c491856f0a9e 0x13942568439071a) (w 0x185402e830b0186 0x30e2f387890bce 0x1d9a185c03f0ef1 0x1d8a1c4c7790336)) (q (w 0x25840a8438d8336 0xdfc1f984e108c6 0x54602e85e7095a 0x207c440821103b1) (w 0xa443da86b3037a 0x1e221bfc5e70c2a 0x1394061837f02a2 0xa82061c5e700ba))))) (q (q (q (q (w 0x1d9c3c1870504e2 0xf3c00541518ee2 0x5460a881b10df2 0x6be3b381af0e09) (w 0xf3c21882a18ef2 0x139448381510312 0x54602e85e70186 0x1ae4075891f10a1)) (q (w 0x4742098b9113ce 0x1de439787710f06 0xe361c6872a86ff 0xdfc1c4c3890e5d) (w 0x17406184ad02a2 0x345a0a8c5e70f12 0x15fc2ee437f8862 0x15944cc88d30a4a))) (q (q (w 0x1cec03d80fd04d6 0x196c32f81810e0a 0x1e0c00581230df2 0x1adc35d86f310ea) (w 0xf3c3bc837f09e6 0xdfe30a89070366 0x11dc403843303bd 0xfc27980eb0d6e)) (q (w 0xd9e1b389d88873 0x1dc43c184130871 0x12b41bf87790e5e 0x1c121bfc5e709ca) (w 0x2c37c84398356 0x62448383cf0ef2 0x13e60ca872e879f 0x13941bf83cf0ef2)))) (q (q (q (w 0x30c0a887890bce 0x17bc3ac85e700ba 0x1704088867280bb 0x19d43208851064e) (w 0x16942d186830d0a 0x1c6c4428a130226 0x1e1c5538349061a 0x12243c487710ece)) (q (w 0x179c2ba84ad0916 0x1c6a061c77900ba 0x265c2494111833e 0x546270839b07e6) (w 0x12243b38aa70221 0x30e02e80c30ef2 0x44638a818b0e51 0x444397818d0e35))) (q (q (w 0x1d9c0c9872e8223 0x308c2ed849286ff 0x643db43cf83b2 0x160e245856f8f0e) (w 0x30e061805d0ef2 0x54622e84ed02a1 0x1d9a2c7c1ad0ec5 0x54402e45a3835a)) (q (w 0x2e20a8c5e70186 0x1cec38280930362 0x28bc134827104c2 0x11f43b887670f06) (w 0x13940a887890b46 0x13b427083fb07e6 0x179c061805d08ba 0xca406081fa82a3)))))))) (q (q (q (q (q (q (q (w 0x4743d181df0692 0x201c416872f0ece 0x1ae434587bf0c56 0xe2427886c10d6e) (w 0x5443c484ed0ee2 0x11f42f38575095a 0xf3a060c0c300ba 0x243c4398403041a)) (q (w 0x13841f9839b0c2a 0x13b427281b308ba 0x191412941518bce 0x209439d8083080e) (w 0xd0c2ce82a883f7 0x3652154c3930bbe 0x2d640fd870506d6 0x28dc292856f0552))) (q (q (w 0x1b0441081b30c2a 0x104c27886b70de6 0x2d6424941fb8f06 0x9841cb839506d6) (w 0x13b423e877103f6 0x369c0ec41fb8366 0x6ac38282a98f6a 0x1e240fd856f19e2)) (q (w 0xe6c27284ad02a2 0x179c06184ed09c2 0x546060805d08ba 0x1c1413f81bd0171) (w 0x1f2c4bb873b00f6 0x1cbc3b8811d1a12 0x12b427886c10f7e 0x3040a884f908fa)))) (q (q (q (w 0x139427083f307f6 0x11742f380c309da 0x9dc39d405d80ba 0x17bc02e87588183) (w 0x2674210899680bb 0x54602e88fa8187 0x1c141f886ab15f9 0xa7c31e41fb8e36)) (q (w 0x634194cc9d1a12 0x323c397871b0112 0x51c4c543cf8692 0xfc63248677028f) (w 0x1382201c05d0c2d 0x13ca27cc39b073a 0x169620a80830d32 0x1c0a2fec5ab12c1))) (q (q (w 0x1c3231ec1ad0352 0xeb63c08c01075a 0x1a0c3428675028d 0x1a0c3cc8d08828f) (w 0x1fa450946458e76 0x20044bb465b864e 0x2f5c0054673882a 0x77a33cc1ed141a)) (q (w 0x76233dc11d1016 0x14dc4a8468d903e 0x20a40fd873a8d2f 0x11dc0da84330ece) (w 0x12b446980fd06f2 0x234a0fdc32300ba 0xc8c0fd818906f2 0x6e41bc41fb82a2))))) (q (q (q (q (w 0x544469832303f6 0x20a439d41fb8e5e 0x12b41e7c3cf0d33 0x1ec04489b28d4f) (w 0xe9c23c80eb02e6 0x214410b8649154e 0x13642b684330cf6 0x12b41a486a709aa)) (q (w 0x1d9c08e816b00ba 0x5ce3b881fb11a6 0x6243c386810ef1 0x7ee469832306f2) (w 0x66c2e586b91aa5 0x7ec3bc872f0d46 0x1d9c256805d0692 0x15bc0a881730ee2))) (q (q (w 0x66e211850082e7 0x17720fdc4470579 0x19ee26a84d91772 0x285418081891505) (w 0x51c3c182690702 0x12b43b3838b0692 0xe9c2c28a1a8d03 0x19ec553856d0a62)) (q (w 0x1cec34084d509b2 0x5cc0a8805d1052 0x146c2ad8a168d03 0x14c41d385850bca) (w 0x1a8e33d8aa70ada 0x17e43bc8d050dd9 0x17842f2859d0a4a 0x1a9e13483810602)))) (q (q (q (w 0x1de42fc84131195 0x1a14343882d10ea 0x1cec3c182690d4e 0x1d9a353c7671052) (w 0x12b434086a70692 0x1a060b9815100ba 0x16a353c0d10d9d 0x141c2ee46ab813e)) (q (w 0x285a356c4630dca 0x14c41d38c670b0a 0xe842b6867b0d67 0x140441486ad09d2) (w 0x1a0430b81bb12d6 0x1652367c05d02e6 0x25fc2ee88d70a0e 0x2e443da84388ddb))) (q (q (w 0x1fec3c1877903b2 0x2a21cc5f90dde 0xd0c0af812313fa 0xfec376859d0872) (w 0x12b454686ad09c2 0x17430b89070646 0x1b3c2728cf10366 0x1b3e0b9868102a2)) (q (w 0x2dbc0c480890651 0x185c41486ad0e76 0x1cbc647805d095a 0xca60b986cf0ca6) (w 0x19ec2b686b30a01 0x135426c81c1154e 0x1a0402e88290652 0xfc43e5432982e6)))))) (q (q (q (q (q (w 0x6f43978b0f023a 0xfec10943f18312 0x143453a421387e6 0x19ee30b85dd0dda) (w 0x19ec2ce85ab0871 0x139454684ad07e2 0xc8c02e88290e76 0x1774284859287e3)) (q (w 0x1e0c20987788873 0x10cc23b80eb0616 0x1f2c324885503be 0x6240de872f161e) (w 0xc2a0dec8290e76 0x1d24209819501e2 0xc2e39787830ef2 0x19ee0ca80f11975))) (q (q (w 0x1cbc3c187790e92 0x6f452e830a8d5b 0x17425683f10686 0x1a040a8832909ca) (w 0x7ea0b9c6cf02e6 0x17842c985950632 0x22439d41bd92fe 0xc6c4688b7e83f7)) (q (w 0xca621c84728617 0x1dc21f8c45708c6 0x51a0b9c78902e6 0x9a416383810716) (w 0x1d9c1bc87830692 0x12b4414873b11f6 0x5cc02e848b09ee 0xf3c3b341478646)))) (q (q (q (w 0x1dc402e84ad028e 0x5ca0a3c1731876 0x124a0a3c1470b06 0x51c0b9845d09f2) (w 0x9a40d68a9a86f3 0x1de43c184130ece 0xde44cb87710d32 0x117427083f300ba)) (q (w 0x1fe21c5c14702e6 0x54c0c243cf9816 0x211a2c1c0fd0faa 0xfcc4cb46818032) (w 0x18431686c48d67 0xf5c01a854103f2 0x2a42b18253014e 0x9ac2d284830106))) (q (q (w 0x21d436086351042 0x18620984ef0d76 0x182053ccf10551 0x53405387050356) (w 0x185c3c188b10b8e 0x1861f184ad0d66 0x1e0c3a4867b0e5d 0x7e6414873b014f)) (q (w 0x1acc0fc80030d31 0x139423e84ad00c2 0x1743bc845d09c2 0x5cc0a383790ee2) (w 0x104c3b940038716 0x1dbc684872c80c3 0xe0018788828f 0x205c1d389dd08f1))))) (q (q (q (q (w 0x2bc1e841738006 0x714212852d074e 0x205c26986d50842 0x2be0b9800309b6) (w 0x1cc434583471989 0x86c358870f0e52 0x347a0fccc8f0932 0x1d8c3958773061a)) (q (w 0x20a439d81f90eea 0xe9c219847901d6 0x66c08141f98ada 0x5cc05781f90312) (w 0x205c26984d7095a 0x2be001805d09b6 0x211c42281a71a85 0x66e2d1877882e7))) (q (q (w 0x1d9438c83470d91 0x201c35786b71b5a 0x22c3ea810b0932 0x12740058433039a) (w 0x234c07e84771052 0x1dba0d3c9fd120e 0x1dd43b187170bf6 0x20a424e41a7834e)) (q (w 0x6240b989fd120e 0x2bc02e84ad034e 0xe9c4df417382a2 0x5cc46980fd08f2) (w 0x17ec3c341738006 0x69e3bc87670e36 0x1d9438c818d0e59 0x12b40d341f98a86)))) (q (q (q (w 0x77c39741a7815e 0x15b4219877909ce 0x12b400184df09ba 0x1d940c9872c8437) (w 0x2bc1c4821a8553 0x69e0a881a702e6 0x9a439d855b0cf1 0x21d453085cf04c2)) (q (w 0x1b0435d8d710d16 0x1dcc1c684131722 0x69c3ba87630ede 0x12b4057817302a2) (w 0x5ce1cd8a54815f 0x205a0d3c0ff0751 0x86e2d385dd0a62 0xc721bcc0fd1341))) (q (q (w 0x1f942d68aed05aa 0x23f42ee883306f2 0x2a1bcc9070b4e 0x283441482130d56) (w 0x1f9c1fd81c9063a 0x2bb416a8375047e 0xca4223845709c6 0x177441983dd11fa)) (q (w 0x86c1bc81450b4e 0xc8c02e8003015e 0x51429889be828b 0xc05785a70bba) (w 0x11ca0a2c56f015f 0x14c428483a108ae 0x6f464c8b7307f2 0x5142d385dd11fa))))))) (q (q (q (q (q (q (w 0xc191805d015e 0x5162448816815f 0x51422e81730925 0x26ea0b9c003015e) (w 0x1d9c38d878304d2 0x5cc26d8778837b 0xc9441d42138006 0x18f449f84ef11e6)) (q (w 0x2d8421983c91a2e 0x3f42c188b300f6 0x34243974325895a 0x6b427886c10f7e) (w 0x1cec3b384ad064a 0xefc46980ab10c2 0x11f402e84930796 0x136c0a880af08ba))) (q (q (w 0x84c001817309be 0x1cec4308d708427 0xefc2c7830d1a72 0x1dbc3b989bf0796) (w 0x136c10987750ec6 0xc256815102e6 0x1de20b9c56f015e 0xfcc03c42138916)) (q (w 0x122c22e84e307f2 0x1a62192c0af02e6 0x84c23e8325037a 0x6f602e80af02e6) (w 0x1adc38d81131319 0x13bc2098db486f3 0x6f4302837909e2 0xd0c23e84ad0426)))) (q (q (q (w 0xc2d3845d15da 0x17405781730916 0x1dcc1348870837b 0xc041818745064a) (w 0x984360868b136a 0x12b43b188f309e2 0x1174576834308fa 0x68402e80030b4e)) (q (w 0x122c0de876f0e2e 0x1b9a0dec0af02e6 0x35cc1b681d90636 0x17457681bd0c0a) (w 0x169c057848b08ba 0xc4df800302e6 0xe0578173091a 0xc3448e898b0d09))) (q (q (w 0x1e3438e87311a6e 0x1cbc04483de815f 0xe14342898b0216 0x1e243b380af04d2) (w 0xd0c5c78c34815f 0xadc0058839015e 0x6244698a61141a 0x1d64414873b16de)) (q (w 0x139402e84ad0006 0x127407e89da82e7 0x230c05141bd95ca 0x187c02a800b044e) (w 0x2bc1a18c35067a 0x1cec46982b7037a 0x12b400187591052 0x5440b984f700ba))))) (q (q (q (q (w 0x23c445240af89ca 0x5ac0cf800b07ca 0x61404788a48427 0x84e572821301f6) (w 0x64c109819f0e1d 0x6f40884213908a 0x13dc0578213056e 0x1d64272882902e6)) (q (w 0x2be02e800302a2 0x5ce23985130805 0x2bc22b86e5090a 0x15bc3b884e500ba) (w 0x1c6c4d8872e815f 0x2bc06184e48427 0x1e0c63185dc8187 0x21d42fc859d0e0a))) (q (q (w 0xe143428687105a 0x1c6c1e4876706a2 0xde63c48189064b 0xde21c5c8390015) (w 0x1e221bcc48b0372 0xc0c3a54325864a 0xe361a88cc5123a 0x17e4219859d0651)) (q (w 0x1a14403882d0426 0xe361a8838d0d06 0x22407883031625 0x1c3c388871d0753) (w 0xe363c48767071a 0x154480823f1869 0xe40a181d9009e 0xadc5308a0d06f6)))) (q (q (q (w 0xc941c68a2b144a 0x20a439d83790eb2 0x30c5be8003095a 0x122c1f884e90312) (w 0x1dc402e84e5015e 0xde624583f0864b 0x215423984330425 0x5bc4be86490746)) (q (w 0x1c143978417021e 0x1c6c58781890f06 0x20a439d87710f12 0xc944b581c30916) (w 0x30c1bc84e916de 0x1394057848b00ba 0x30e66b8b82815f 0x84e2ab81d3129d))) (q (q (w 0x1c12192c23714ed 0x1f4436f43798ce6 0x7c407f88de86f7 0xefe094800a871b) (w 0xf5e61a8a4500aa 0x2592102c2050ead 0x30ec2b643dd88da 0x1d9a1efc4d509b2)) (q (w 0x1eac34183818702 0x21fc1e48b0f04a2 0x30e41808ba9041e 0x1cec1a081d9042e) (w 0xd0c1ae836102b6 0x3f43dc83d7025a 0x164423c88d3071a 0x30ec55383df074e)))))) (q (q (q (q (q (w 0xa8c1eb43df9052 0xf96469838d0ae2 0x22543b343df87be 0x1cec1e48199161e) (w 0x2ea4107821710fe 0x27dc47181d9037a 0xd741b0815b0f72 0x144c28a834302ae)) (q (w 0xadc1c6893907ae 0x1d641ef882911a6 0x17400180af02a2 0xf7e2098782837b) (w 0x1743ac81bd07c9 0x1a8a0dec0af0006 0xf9626a84d90916 0x34621bcc3790e5d))) (q (q (w 0x148a0f2c55b03ca 0xfc62ad83ab03de 0x8de11b83bf0649 0x20a2192c55b1769) (w 0x25ec3c143bf80ba 0x1b0434587670e92 0x57c0c4877909e2 0x100e23e800b025a)) (q (w 0x100e2018129156d 0x1cea212c3df080d 0xf9425683d70806 0x100e50583fb0dd6) (w 0x2d40cc83790ef1 0xde6256810b02a6 0x1efc249cd230e5d 0x6243bc84f10d82)))) (q (q (q (w 0x7439d837902be 0x26e423d80eb01f6 0xfec20180070756 0x5cc23e8a0b0e72) (w 0xf941df87590dd6 0x54402e80af037a 0xcf20b9c4ad0006 0x5bc3974379901e)) (q (w 0x1ac40cc8b0f0f7e 0x42c0a98499016a 0x7419e8153895a 0x1cec4fe89e314d6) (w 0x1de40cd84f08807 0x42c24c88070d6e 0xde4201847d067a 0x164427083f307f6))) (q (q (w 0x1d640b9843308ae 0x2bc0de83e5077e 0x5ce256800300ba 0x1094352868b0701) (w 0x11cc2f183a30602 0xd041e485910b0e 0x2c03d89890df2 0x1cec3bc89070306)) (q (w 0x30c00486de86f3 0x2c3c44a40c39706 0x14466787670792 0x13841a083f3042e) (w 0x111c22b85910016 0xc3ac805d0186 0xde43bc80c90e76 0xc3ac853300ba))))) (q (q (q (q (w 0x2f8c0f382f68187 0x1d640618379856e 0xb941c040c38006 0x1a2c41082530e92) (w 0xf2468b84ef0d82 0x60c005807b0df2 0x33143c1438195ca 0x13c4360868b0ece)) (q (w 0x1de41a183810192 0x55c1a180c308fa 0xde439d815b02ba 0x5cc1b0835d03b2) (w 0x54405783e50eb2 0xefc0de84ad0006 0x1cbc3fb87668187 0x3ac1e48199161e))) (q (q (w 0x11ec39c8ccf0306 0x1b7c2c8802b1372 0x1cec06180050756 0x55c0ae836102b6) (w 0xc3ac81730686 0x2bc0de83e502a2 0xf5a061c3bf00ba 0xc0410a415d871a)) (q (w 0x1a2c4108387049e 0x1de468b81dd0d82 0x88c3b381d90a66 0xf2401b87d1042e) (w 0xcf419f81890532 0x1cec0928ac90362 0x5ce2c488ce806f 0x2adc19e81dd9706)))) (q (q (q (w 0x9a451b4215901e 0xac401b8214849f 0x85625683e50eb2 0x740a981730679) (w 0xac4f18a6b0866 0xfcc39d821513fa 0x5741f2875907f6 0x20743b3401d8eb2)) (q (w 0x345c0cd802b89e6 0x1f4437c83c90ef2 0x1cec0c189890682 0x34ac667870482a7) (w 0xd020b9c21700a2 0x5ca0eec00903ba 0x14466787670332 0x54c39d837b03ba))) (q (q (w 0x7620a9c3610686 0xac40a981739456 0x14cc28f415386c2 0x141d581d901a6) (w 0x55c1b0815b02a6 0xac41fd83f3003a 0x7625683e50eb2 0x2c62069c80f06f5)) (q (w 0x2b8439682690112 0x54e3b287470ef6 0x1cc40eec0f11a45 0xb9400942158e96) (w 0x34b466282c5046a 0x53c3b382691a72 0x1a2c41087bf042a 0x7d40a984f10d82))))))))) (q (q (q (q (q (q (q (q (w 0x85c111818903b2 0x203c004833f02be 0x11f439d82b101a6 0x4e158803707ae) (w 0x1d94396819302a5 0x29e09280a7006f 0x1ec3bc8cab04a1 0xcfc1e48187042e)) (q (w 0x34e0c481b101f6 0x1cbc65d82ed0e91 0x54c3e1814e82a7 0x1b0441087bf042a) (w 0x624069803709e2 0xe3439d80a702be 0xf942568013000e 0x4e23e82b107f6))) (q (q (w 0x20b43fd85f90759 0x76c12986690cda 0xf24299859d0a3e 0x11b437c81d90b26) (w 0x6041bd807b08de 0x29e39d82b10306 0x1efc10a8cc50ecd 0x32427886c10d16)) (q (w 0x11f439d80a7006e 0xadc1ee890c806f 0x14cc0f4851e814f 0x29c01b83ab03b2) (w 0xd0c0ab836102b6 0x1d64158801d0026 0xefc06186e509c2 0x12b40de83e509f2)))) (q (q (q (w 0x544057800300ba 0x21e45fb40138ee2 0x82426a8c3b0a02 0x36041ac83950726) (w 0x760e080191052 0x148429d827912e5 0xd6411b83ab03de 0x360201bc55b0eb2)) (q (w 0x1363ab873b009a 0x1341ac83d711a5 0x54400e84f9006e 0x2bc009805d0006) (w 0x1341c688d2814f 0x7427c80370006 0xc0a88013015e 0x1ab200ec0a700ba))) (q (q (w 0x5742e6873b095a 0xf943ac83591052 0xc02e8013003a 0xcd2009c151015e) (w 0x322200ec45708c6 0x115c23186eb11fa 0x1365058a30806f 0x1e0a001c0030eb1)) (q (w 0x1402053c71b1996 0x86a057c4230372 0x117401b40c38916 0x83c5b080b6806f) (w 0x141c0ec87cf1752 0x61c1c78b5e81a7 0x34c2c98aef08da 0xd8c1af81cd0c5e))))) (q (q (q (q (w 0xaa0a7c5a715da 0x1de41e48d971a2e 0x34e39d80d30057 0x2bbc467846d0301) (w 0x5440a780d30b26 0xefc25686db0fb6 0x2bb41b1835f0686 0x138c1fd83f30b4e)) (q (w 0x234c0618003006e 0xaa069c05d0026 0x2ea4107802b8176 0x72439d85330f9e) (w 0xfec06980791a4a 0xd0c304836307e6 0x12b401b8aed09c6 0x234c06185a70006))) (q (q (w 0xde1df805d0026 0x205c30f810115e5 0x115c19440c38376 0x2afc1ca80c315da) (w 0xc6403b85b50142 0x282c41985dd11fa 0x18141ad8c5b07f2 0x169c001805d006e)) (q (w 0x13201bc01311a6 0xdc4df84df0b4e 0x2a6201bc01311a6 0x5145228c35034e) (w 0x1f742b882a3102e 0x1d9c053872e809b 0x83c1e88b87161e 0x230c5bd835f03b2)))) (q (q (q (w 0x27dc39d80eb0602 0x29841c584790b0a 0xe9c2b685150a0e 0x155c40b8145071a) (w 0x17426b804d0ab6 0xdc49c801d0026 0x230c014404d8006 0x30d203bc2270053)) (q (w 0xaa050ca4500aa 0x27dc104820f0392 0xd7c1b18a4703b2 0x1cec05083430c0e) (w 0x20a41c6838b0016 0x24e415b8013095a 0x7427183fb07e6 0xdc001804d1556))) (q (q (w 0x17402680ab00ba 0x2b6403b401d806e 0xd941eb8c350142 0x17400182b7003a) (w 0xdc00c80370026 0xd8c1bc81d8803b 0xe3400580a106be 0xc2d38335088e)) (q (w 0x1740098037003a 0x2a9c61d89f28007 0xc0414f888e8027 0x760f68adb05fe) (w 0xb3c0ec83570579 0x1e8c650402b8722 0x2f4c4bf403782da 0x2040b8404d862a)))))) (q (q (q (q (q (w 0x1de01180a480bb 0x310a052c9a7080d 0x29e4b08d4505b2 0x4a055c4c513e1) (w 0x120434a4013898e 0x14144ae40c388fe 0x53e16c831c81a7 0x358a0a8cc3d0905)) (q (w 0x152403c41538836 0x1a5c2d881d90842 0x28640a988c112c2 0x1f2c3cd8a1282a7) (w 0xc0429289ae82af 0x21c20adc5e10bba 0x21c20aec30104c2 0xe0a0dec26104d6))) (q (q (w 0x5761c28cc502ba 0x7be1888bd10bc1 0x21ba0fac2ad18dd 0x224203421581ee) (w 0x103425884f2846f 0xa8e23785e484f3 0x1414291846f03dd 0xc760768622855b)) (q (w 0x3132194c2b518a5 0x8244e741318262 0xd7611c8cbe866b 0x1fc1bcccff02e1) (w 0x3600681fc8703 0x11400a81f7045d 0x5bc1298251017e 0xb143df882102e2)))) (q (q (q (w 0x8be0f0825483fb 0x188a1c5c5571255 0x94405f8015008a 0x1eac691816f04a6) (w 0x24d2128c0890f32 0x1a0c1c383850612 0x16c44b0438f84a2 0x1e4121838a875b)) (q (w 0xf460d88180877f 0xfa21ebca150a89 0x7fc36343dd8a4e 0xfa62f5861087cb) (w 0xe12201c1db10f9 0x7f6345838703fa 0x106e34588211a81 0x58222bc0091825))) (q (q (w 0x1aa2231c0630246 0xcf4025816708c2 0x13760968009067e 0x23ca270c41312dd) (w 0x2c52271c4b504d2 0x33c1a044e7836a 0xd841944341856a 0x13a618b82f88653)) (q (w 0x61a27cc1ed0a45 0xe8c11b4337866e 0x8fc12280ba8a4f 0x14b60858498848b) (w 0x246a29dc5e70b25 0xb1c18245418bd2 0x12c02c83fe858f 0x6e45c384fe860b))))) (q (q (q (q (w 0x136c0df84fc8a87 0x6e40578cfa8a8b 0x15c62eb8bd88adb 0x160e26d81b509f9) (w 0x14dc42b855701a5 0x162609b830e81a7 0xde27580370ea9 0x13ae2d98b310bc1)) (q (w 0x2c222c7c269135d 0x17bc52245a386c6 0x4946618ab08b4b 0x16d65e589848b5b) (w 0x3092297c52f1739 0x14242ee45cf85aa 0x219c176887c8bf7 0x3572303c0891a9e))) (q (q (w 0x53c2f246098632 0xc641c8414f8bba 0x1f1404486668c5b 0x1064279462f84d2) (w 0x75c2d98b808833 0x324c54a8d448b67 0xcf4349833a8ccf 0x19a64ad8742867b)) (q (w 0x23ba0e3c1c704a5 0xd741c94673828a 0x2e6c2534679872a 0x63436e46938946) (w 0x97c046829c831b 0x79234bc22517ae 0x1c6a351ca2b08de 0x1d6a354c789096e)))) (q (q (q (w 0xe5a355c773023a 0x1ab618a8a5d0ebe 0x254a357c80d1465 0x1b8444146b18c4e) (w 0x294209ec009027a 0x1ac466246b3819e 0x10a643684288d63 0x25da363c1b511d5)) (q (w 0x27a364c2710f3e 0x7645248c4118a2 0x27e17882ab1456 0x13c473846f1499) (w 0x310411c8c510132 0xaac15b81d91492 0x27c178802305ea 0x1b3e2378cfc8133))) (q (q (w 0xadc04f80990a66 0x345c613409985ea 0x5c432688750aca 0x2fb44ba85250e5e) (w 0x1a5c130823f0f06 0x3ac2ad875d0cce 0x664027802300f6 0xadc351808d012a)) (q (w 0x26417a82f10556 0x2e2c5954099812a 0x31a204fc2ab0ab2 0x122c2f08d1b179a) (w 0xbd411282f1013e 0x179204cc08d0132 0x31441cb409f8a62 0x6660c4854f0712))))))) (q (q (q (q (q (q (w 0x344207fc0ff1035 0x15665538987037e 0x168e26b85eb0b45 0x1414333c557160d) (w 0x313234bc2f5056e 0x119c63446a3825a 0x89443144679a36 0xc94187422581fe)) (q (w 0x1414112804f0132 0x112a04cc2b701fe 0x26439d422588b2 0xcfc1fe8aea8133) (w 0x136c09683e902ca 0x1a5c07f85eb0222 0xbc40c4839301fa 0x282c411850288b3))) (q (q (w 0x2a9c0b2806b00c6 0x31e42988111025a 0x3fc15582b708b2 0x6241c9869701fa) (w 0xbc407e819905e2 0x14e44df8a4280c7 0x137c26e41658bca 0x2dec2d881651416)) (q (w 0xc3c19f81d30096 0x33f2025c5eb025a 0x133457681658baa 0x183a0ccc39f0bd6) (w 0x282c237819902ca 0x15340b941658bd6 0x17842d88bb90556 0xaac02581650bca)))) (q (q (q (w 0xad417a80ff0d2e 0x5ce1f482f1056e 0x6663c18a370ef1 0x28ac0ec824b04c2) (w 0x1494031833f0092 0x178430184ad0bca 0x12c0b982f502ca 0xad415582f10d2e)) (q (w 0x5ce15b80ff0bd6 0x5cc1998a2b061d 0xad415b804b02ca 0xbc407f82f50556) (w 0x11b44b8404b8d2e 0x148c30a8c4c82cb 0x31e417a820d1ace 0x4b415582f1056e))) (q (q (w 0x88c125417381fe 0x13940b98a210497 0xfb41fd83f902ca 0x346c2f08a0b08de) (w 0xaac1788c7901fe 0x5ce15b804b0a0a 0x59c2f0846101cd 0xcce15582b508ce)) (q (w 0x12c15582f118f5 0xe443b343f9856e 0x6643c1826104d2 0x14942868c4510ee) (w 0x7242de83c887f7 0x66413083910496 0x13c09f804910ee 0xfec2918615067e))))) (q (q (q (q (w 0x141463c82230a4a 0x4b403483328333 0x5cc1fc81d90332 0x3fc17a82ab056e) (w 0x26417880fd0d2e 0x149a025c04b00c6 0x1a844aa84730816 0x310c0758d230c9a)) (q (w 0x2552034c48b0bc2 0x1a4397412d9046 0x178468d80630132 0xaac07e804b0916) (w 0x2baa031c2f1056e 0x18c1f486971326 0x2d5c4ab41738096 0xcfc09f82250916))) (q (q (w 0x183c1f485b102e6 0xbc407f82b5056e 0x5ce03185eb0096 0x5cc40b8491013d) (w 0x12e178804b00c6 0xc3c351816509c9 0x282c24583ed0a66 0x18e51385e10bbe)) (q (w 0x28ac2f0830f1885 0x27e1ed84a71416 0x59622482250bc1 0x27c30b85e51b7a) (w 0xcb4197832b00c6 0xad415580ff0096 0x1ca20b9c2f1056e 0x666398872d049e)))) (q (q (q (w 0x1dec38e89050ee5 0x9a404487f6849f 0x664127c24f0ece 0x11f41a180eb03f2) (w 0x18c04f887702e6 0x12c196832f0656 0x3fc34b80fd0132 0xbc415b8c790a4a)) (q (w 0x239451041998556 0xcbc1958c790332 0xaac178804b065a 0x138c3954199856e) (w 0x1cc439687290e1e 0x6641ad81f9049e 0xd0c075817308fa 0xcbc1958063013e))) (q (q (w 0x3f404c804b065a 0xaac17880ff0d2e 0x31ec626409f856e 0xcbc155809f06ca) (w 0xbc4025832b065a 0x62427e409f856e 0xcac196832f00c6 0x3fc04f848b0096)) (q (w 0x200a0b9c2f1056e 0x1cdc3958cc5096e 0x1a439887290e1e 0x1a624585e10b3a) (w 0x31e403485331899 0x310c253834302e6 0x27c155848b0bc2 0x3f404c832b00c6)))))) (q (q (q (q (q (w 0xadc17880ff0d2e 0x1a6025832d065e 0x1a435681c30259 0x122c2f08c69073e) (w 0xcac196832f00c6 0xbc407f86970096 0x3532031c09f056e 0x122c5154069891e)) (q (w 0xcb404f8063061e 0x1cb2025c0ff0096 0x309c3bd40639762 0x19405940999a2e) (w 0x9a43b34065800a 0x6e43fc409f8aca 0x4b618b8c3881ff 0x1cea0b9c79919cd))) (q (q (w 0x33b41df419984ea 0x93e20b840683f3 0x9d62b083b707c9 0x80e101888b03b1) (w 0xe5a155c3111ab5 0x1ab2178c1c304fe 0x24da17aca5d06b6 0x13423b430f8d5e)) (q (w 0x25fa026c0190916 0xc3a195c2dd0916 0x2efc17e829f01d6 0x3244397432d862a) (w 0x15ec4f643338f7e 0x2154416832703be 0x1f2c08e86490cee 0x12c17e41df8966)))) (q (q (q (w 0xb7e28782de86cb 0xe461a0823b0d65 0x17bc471823b0405 0xd041c88c808407) (w 0x16921a0c0090bde 0xadc17c82ff0406 0x80c28a86908407 0xadc2f7834105fe)) (q (w 0x79c3678c708683 0xc5c0e98a2b0a66 0xede18687868723 0x1afa17bc36505ed) (w 0x2821b2c9270886 0x169c29d40a18bde 0xfe61cf879087db 0x1eca143c557050d))) (q (q (w 0x48412443fb8986 0xf6e2f883da8493 0x16b222cc1b108c5 0x1441c44638376) (w 0x123e2478a2888cf 0x192098c5f10261 0x17ac275406583a6 0x4f62f8813c8923)) (q (w 0x10a21bdc5ef06f5 0x8c41eb4429873a 0x4b6096839087af 0xbf428f846f12a1) (w 0xe4629981e7062e 0x257a233c5ef08cd 0xe7c21444cd8aae 0x137623e8bf88853))))) (q (q (q (q (w 0x23d423d81350d69 0x11ea215c4430856 0x161423944df81f6 0x19cc5ae84a889c7) (w 0x13f2272c5e9098a 0xda454244eb8382 0x1456023815e86d3 0xc5429987cf01b9)) (q (w 0x212a06ec1d90032 0x2f6428889c30a1e 0x122c2f28d931066 0x1a600c831500d2) (w 0x3112293c0830e0d 0x42c69b820305be 0x5c40b782f701d6 0x62400c8315025e))) (q (q (w 0x1cc40e187070102 0xcac0ec412f8376 0x297418a8397047e 0x161c1c842df8032) (w 0x1ebc1068bbf0bbe 0xc541cb82df0402 0x17439742df8032 0x149458886d90f7e)) (q (w 0x1342f281bd01d6 0x62400c83150916 0x1363c182df0376 0x71a0dec5ed1051) (w 0x2c3c6b4864d0cd6 0xcb40ed81ed0e76 0x1bd437e870d182e 0x62400c84ed009a)))) (q (q (q (w 0xb7c0e081c30376 0xb7c0e18704809b 0x7642f788348657 0x117c22d8a9518d2) (w 0x7b40f385df178a 0xcb600c831505ee 0x193c3688b11025d 0x704129866d0f56)) (q (w 0xcb4292832b03b6 0xbdc0f6873b161e 0x70c00c8315009a 0x27fa097c2df0376) (w 0xb7e00c8bbb157a 0x79c16f8261025d 0x6418a804d05ee 0x4be28785e4809b))) (q (q (w 0xf3430884f714fe 0x17ac10081ed0386 0xc5417b82f506b6 0x13216fc04d0032) (w 0x372034c2df00d2 0x27fc5ff8b9306da 0x6418a804d00d2 0xab2034c643009b)) (q (w 0xcc4139882f0da6 0xbf4034875d0ab6 0x1a600c8315177e 0x13403481ed0c85) (w 0x1a6044872c809b 0x6402686050041 0x8635385968033 0x25e2026c5a90871)))))))) (q (q (q (q (q (q (w 0x35640b140dd9766 0x7cc100821282c7 0x1c3454d870083e7 0x182a109c6fd0dfe) (w 0x2dfc06442ad946a 0x2dfc15440c98312 0x5ba064c1890192 0x2562154cc91087e)) (q (w 0x14c1f042df8402 0x1c004809a85eb 0xc5623283948137 0x91e347824712c5) (w 0x84a195c2e71425 0x1cc2196c7031a2e 0xd443b043318112 0xdc21e6c8650e26))) (q (q (w 0x6c43c943718b5e 0x69e0d3800a87c3 0x10e622e8739150d 0x179221fc4130ed1) (w 0x104c3ad445b9182 0x13d42088ce288bb 0xed4119441189e2 0x331c21185588467)) (q (w 0x2e1c2138428876b 0x151447588ba8847 0x22f4211442989b6 0x1662211c98714f6) (w 0x1804487445f8baa 0x17ca232c6150ad6 0x10e450844f78006 0x292a29cc52b0aae)))) (q (q (q (w 0x1cec3ac8b0f0666 0x102c275896b04e6 0x13ec27e80b10312 0x7b42b885c884e7) (w 0x75c1cf85b90a0a 0x8945c143338532 0x53c3d0825f0136 0x16e411c81d30666)) (q (w 0x2c414c81d7073e 0x19a431381a28667 0x1d0c38886fb0e82 0x53c29287850b86) (w 0x17242eb8c7e8a77 0xa6419985830a76 0x18541f481d304c2 0x13f405885050bd2))) (q (q (w 0x179c309839f0b72 0x90c30884fb03ae 0xe8c4e14333847e 0xfa41cf833304e6) (w 0x90c30885e70bd2 0x293c5e14273847e 0x1d32199c1d3078e 0x9cc19985e7091e)) (q (w 0x90c309861109f6 0x2d2c22d43c7847e 0x74c0eb83c70b72 0x9cc19984fd0bce) (w 0x90c309861109f6 0x172414c43c7847e 0x9cc19983c70032 0x2c42f385050c26))))) (q (q (q (q (w 0x90c30884fb09fa 0x2c3c3144273847e 0xe8c0ed804101fa 0x1cec28d851d1402) (w 0x2e7c2b48277091e 0x74c0eb826104e6 0x179c28286150c26 0x13ec27e80b10816)) (q (w 0x10611f82430c22 0x2dcc4e183a7102d 0x1314269823f0486 0x323c38940418082) (w 0x2c64a68755021e 0xdb41ca8041063d 0x23f2020c01903ae 0xdbc18f410f8b4e))) (q (q (w 0x1b220e9c2d90032 0x32c0b04197832e 0x9ce6a587448487 0x245a0b9c1730d05) (w 0x12c55f82ad044a 0xd8c308823d0676 0x23040d342258bd6 0x168c112813f113a)) (q (w 0x8f419f8abf0a92 0x4fe1b185eb0c22 0x32ba0d3c2690ac5 0x22f44f9413f827e) (w 0x4fc26285a3102e 0x2c5b98028827f 0x30d40508341047a 0x641b1813f1272)))) (q (q (q (w 0x13cc11984f08053 0x1a0c35b83850706 0xd1c32487990c82 0x4fe45580028143) (w 0xe2a112c5750a69 0x1592119cb9707ea 0x8f61dc83bb0c66 0x20cc08782d503b1)) (q (w 0x1ff40ae410f8d1e 0xc7e1438bdc85ab 0x8161c387d70409 0x22fa199c19f0e31) (w 0x16fc3b5433b954e 0x43e123810e8683 0x199c5cb82011935 0x64c0c886fe86c7))) (q (q (w 0xbfc1088c3e86db 0x1e6c3d1421185fa 0x9a453843a79426 0x183c15683748777) (w 0xf1e46182fa855b 0x22e21f4c8d90a01 0x16fc390445b83aa 0x1f143fe8bf8891f)) (q (w 0x14d653e878489a7 0x5fe091808b02fd 0x26229dcaab0f09 0x1d9a2a4c40b12aa) (w 0x24b22acc70504e2 0x7cc48a456999de 0x282c1d0810f13fa 0x7ce2ab814107ea)))))) (q (q (q (q (w 0x1de40cd8a2f0ecd 0xa1c3048bdc8337 0x29043c4819b050f 0x122c23e84950006) (w 0x14ac1308487091a 0x66e2e187851336 0x1e140cd89d70ee1 0x8cc505419b8b86)) (q (w 0x2fa20cdc99b0336 0xe840f989c50afe 0x2e5c1c58233083e 0x27120f9c9d70006) (w 0x15541d083bd09c6 0xc7c0a744e38aae 0x82429588570bfa 0x2d240f9431f9a8a))) (q (q (w 0x66c49d8961063e 0x1e14170899b0a56 0x138a0cdc5570b86 0x282c49d896110ae) (w 0x1d9a0f9c52b0466 0x1cec1c4872f0c0e 0x29042458261050e 0x121c29585570872)) (q (w 0x66c0f9831f091a 0xa1e17085c30f0a 0x138e28d846b0b31 0x229c34487fb1b3d) (w 0x1ec42cb87790bda 0x324c18082cd09c6 0x10e40ec8a410b56 0x9f413b82810a9e)))) (q (q (w 0x123424382870506 0x98418f847d0916 0x1e14170852b03e6 0x66e0cd85570b86) (w 0x1e1a008c0110f09 0xb8a0cdc5c10336 0xb9c32d427d8692 0xd2413e87a305d6)) (q (w 0xa1e24585008503 0x1662171c0210bc1 0x11da175c5e10d4e 0xb8e21e85a905c6) (w 0x10f42d482eb08ed 0xace22382b2863f 0x10e629b8a650bc9 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16309264602),(6,17229111589063160728993801),(8,16980516978),(9,133056008265885),(12,1581239),(13,62871522110316105037914252),(14,453138950417373309717425946650),(15,16980574449),(16,75566866831512464336035991),(20,1139534413333717165),(21,58337460017978533079220370),(27,86446239720617418101612566),(29,616553988218233288327626342535),(31,309514329630138465305336471574),(32,9335065929973400707232),(33,12323911278598405324870),(37,1121499123834839191),(38,75567051298956501778579655),(46,1288047087694561297),(47,34155733468806181718056982),(48,1080983763846643793),(49,9298167939323516395550),(50,6494033124651959435403),(52,1008893184392421391),(56,626473225306158197038409457805),(58,774704908217745549),(59,133055537864839),(60,136905372827856),(62,82209907429036952849022983),(72,96217066512527),(76,131956428898385),(77,86871284777103),(79,13577668391508072071215),(80,710606902395427608525661249562),(81,102816686727315),(82,1504321028166443022),(83,9298280542513911234771),(85,9335142496116747673801),(87,1013428676904345745),(88,8043618172539943247899),(89,53198934889708114599313542),(94,1292568831210217503),(96,132503030833198),(97,224306882355276),(98,127242468005662085500534803),(100,9187487451792253632545),(102,116562393989269),(105,1139547611097399465),(110,1008893188418838559),(127,1013410532143808657),(129,86871888756769),(135,1139547611231650008),(136,105563720744993),(138,1751932692720738310),(149,1094495670428213395),(150,136901748514985),(151,1121527713351794855),(152,8080516178031825715357),(158,120409074024595),(159,133605495488666),(160,123159598211216),(162,139103322218713),(163,708169410360627974135089586208),(165,9298140900131283918875),(167,9187523502581048852648),(168,4584314844855425441466253473742865),(169,9335174030110970618039),(171,309512515282083774287235506190),(173,616567892008618259864667684896),(174,11806740428032691372064),(175,56826155070416369027793036),(177,5111711971772808855189187672096916),(178,9187568539678109270162),(185,1445738495661563930),(190,7121159369465101688971),(191,5903674262249538723979),(198,11806208973589243486237),(199,3579078221848289452046),(203,4169256927621567168529),(204,97318390079534),(205,16173719607),(209,11806208973588706598929),(210,37782326473739374294351901),(211,13577312604387119996975),(215,105562780737569),(222,16309248175),(227,11142914363599129722894),(232,1819489987075645487),(233,76473708779173879232069789),(238,1288059733152104479),(239,2535585955985303143781221217329166),(242,136902486646953),(247,1121515066753458342),(249,136905507086512),(250,101167352160403),(252,1121529914053107885),(253,11677196303),(254,130868618266211813188427790),(257,1094477526070411414),(258,792349332072929257728221052976),(259,8781668101465398689926),(264,8597025012095827361942),(265,41875103907943641509919635093391147024),(266,118761551487123),(269,9335174031210012451032),(274,9298280541962477576307),(276,8781717634463827353766),(278,10552519427319377690655),(279,747804641768571413518958575622),(281,136905372573872),(283,1504246260704862239),(286,279801350429790208583092281358),(289,66497524733845255006347404),(290,7674696810111240904840),(291,1139547611231649965),(292,824246153520504977),(293,71333560175304735051579531),(295,1504264402646474766),(296,15238852603523117613087),(313,8043618185727237677083),(314,7464223873909382472934669100122156),(316,1585320401255899168),(318,86745039536134485736423450),(320,309512515282083773737479692314),(323,136904298856608),(326,101167351988383),(332,1080969475564880016),(333,864792845495992497),(336,123158188392481),(337,1121523863920246935),(340,86446239720617418101612558),(341,1121529914052763829),(342,626473226745130338876258680988),(344,1121529913046163637),(345,1099011914909261971),(355,136352328237113),(356,114859759342597481028821024),(357,8929174493463661822102),(360,66497856869826268782346380),(362,13024225536897521778720),(367,100617193595030),(369,9224493566767151095994),(373,616567893005251421379398942871),(376,1013416031379906705),(378,14631395471),(379,1121499123901980838),(386,8707854109071897878667),(389,1121515067424448672),(391,37781108803955435071840278),(393,67706930236360894685855894),(394,7121289984300326592593),(398,1841989291568349190),(399,9187573047676118933690),(402,136904365695145),(404,6899906537418346700947),(405,96718677547955176427749399),(406,41875550200192757538778503187186057232),(408,1080950779504091151),(409,1008892084880941089),(410,8929061901823307538601),(411,71937986137575208193802382),(413,1013424278790725789),(414,9224218816401005461676),(416,136352327688256),(430,101716906614955),(433,9187564045975093166254),(434,1094495117921018006),(435,1121502422235349149),(436,9335178534809304047797),(438,105562780213279),(440,9335178534809303949469),(444,14508844018487257410486286),(445,8965959888621007880326),(446,1080959577744744497),(447,12886196257),(448,14508844018487257410486289),(452,123158188507169),(453,136905372598448),(454,133603213631623),(455,123617277034374627714138143),(456,136904365760681),(460,216059672625224),(467,309512515282083774287235506198),(468,4169256924873861890079),(470,1139547611097399509),(474,1121520013012082833),(475,16643530809),(477,279805884528870633537433624608),(479,136905372598445),(480,133606300934298),(481,13356179593),(482,1135044011537080521),(483,74960485190087913254469782),(484,1080969473349263407),(486,1135009371148263485),(487,824246703410618513),(488,716158662750683281),(491,7383589410300383460056998363881504),(492,14094360711),(493,990912328303599755),(494,36574175444396339576037408),(495,16106922065),(496,824246153520488583),(498,4427691495237410521132),(500,1013428674152808593),(501,1121529912979316941),(502,1139547611231699154),(503,8892402614602286325936),(504,15168036999),(508,1139544312495481045),(509,9224385467181216030859),(513,50475051297868320851886094),(516,708174246064032542235635736590),(520,15054128499941815549984),(524,12987016787981905428497),(525,1072111387911702669827462397966),(527,132505379938449),(528,132506252378321),(529,123705796829329),(530,1504334223447212046),(532,76473598008643490063556753),(533,133605360918678),(535,131956429430928),(536,716158662213771398),(538,104576326562183575138156550),(540,9187564047073933918377),(543,1080969470195408960),(544,133605428519125),(548,1089990971155439762),(550,131945757810735),(552,132506319249577),(553,1121528813467697312),(554,1080987619922960528),(555,1071953480082743435),(556,8117283551094550700171),(557,1080969475833340048),(558,1080966171660525626),(559,75264598438093461523153074),(561,8301904130712389525639),(562,1130536013192208592),(563,1094477526070452363),(577,34155991763778151293124625),(583,136349911769116),(584,9335174016364055011498),(585,1288116358000934934),(589,103916399558813),(590,6752292045284460085382),(591,16980517051),(592,29319845722906927923716118),(594,39548995546995263852230228404205830286),(607,37480131907821365445066780),(612,139103053766856),(614,9298280541963148509358),(617,34155733468816078933450784),(622,1585386373430124576),(623,115462009774215),(624,4169401058205423108110),(626,76473708765680674818171034),(627,1013412731167154326),(628,1121496924475957398),(629,1013430876934512797),(635,1135045109639495866),(636,1071980969417171119),(650,465519862336850895075680575627),(659,1080943082922696719),(662,1558330689396105298),(663,132505111232681),(666,15973703794),(668,9298280542513911275720),(669,16174768242),(671,123709823819936),(672,1139531666702352588),(673,1013430876665798801),(674,1139534415279661201),(676,1121528263375716433),(677,1085495067303846033),(679,123155906691105),(682,9298244511517264969932),(684,105562780868657),(687,4169450606599229603872),(691,76473561115164140616687776),(692,616567589777523696411480481938),(694,1139534415279677585),(695,2031809),(697,138554640113865),(699,4612203982417885093917),(702,9335178535360402260172),(708,9334894775043940933771),(710,14094090329),(711,34155991687204313848209440),(719,986376289995858059),(729,9335178538109181067445),(730,4868323061665964218194920108851340),(731,136349106462736),(733,828762947421618314),(738,224308426063926),(740,127558516924591),(741,37783396411922745173442592),(742,1126006022265364637),(743,136904768463029),(744,71938207521027039251513483),(765,1121530462869323975),(766,1121529914053034165),(767,824254949747802251),(771,2398324453953180532767),(772,1121529913448865973),(774,1085491220087267537),(780,213856219643910),(781,120407194820742),(782,74962366951659658565591218),(783,981871590655615111),(784,222652312666118),(785,224851335921670),(786,224853617901608),(789,3547451),(790,1121502422705283248),(791,34154552733070276901994527),(794,3547409),(795,218256548134952),(796,14508844018487257410519054),(797,3547417),(798,123154966519841),(799,3318043),(802,11843593371688433352735),(803,3023135),(808,1950141653927059470),(809,85770296074299),(810,215512333041718),(811,3187015),(812,3186983),(814,164380478373928),(815,720663362090942603),(817,3219787),(819,136905372745894),(820,111230030706492458335535158),(821,3481903),(823,34155991687194967395319822),(824,37783396411922745173434400),(826,3383611),(827,3416379),(828,869298094256513184),(829,4169401060403439853599),(830,37478951172067865624117276),(831,3350845),(832,136354475810912),(837,3547457),(838,869291496649851040),(839,1139547611231649980),(840,1126033512673271955),(841,619036518643388704525888225426),(842,224306009833544),(844,2048046),(845,100948626730101158072352838),(846,436897544447148049),(847,3023183),(848,3481935),(852,138548934844507),(853,8855419042361449373723),(856,34156139337718097458356256),(862,4169450606599229636640),(867,1013430875927601309),(870,11585118278274758623261),(874,1085491219751575712),(877,16980533486),(879,9224214307853307166858),(881,34156139261156903793066016),(884,1878069771338743868),(889,3383631),(892,87421711687819),(900,1121523862846480534),(911,1135044011536949417),(921,133053122068510),(926,9334975834338937225364),(927,9298028306845622304814),(934,16644980918),(935,136354475171936),(942,101167352119471),(958,1013397337870090382),(965,136355548913776),(970,103916131229846),(971,133605361385670),(972,3383583),(974,12802603372845937917984),(977,10551947470165694996502),(978,1292568830941724704),(979,8264979067335235330075),(980,66498041301226114029617291),(981,3383599),(982,12986944725439260139551),(986,106114483200145),(987,1491065),(989,9224385467731911377050),(990,1139548160517701813),(991,3547423),(992,4575283473772280610860),(994,11806425149669892284448),(995,8855419025868775497821),(996,2482463),(997,10551947470165694996494),(998,86441775180659589822799886),(999,1139547611231748280),(1001,1013406134097330321),(1002,100615985512590),(1004,1135043461982617785),(1008,1126020867820241035),(1009,1364608281359892494),(1013,1013416029701955726),(1014,34154552733070276633559054),(1016,14508844000472858901004302),(1017,2398328957001978265617),(1018,9335178538109382574258),(1019,19647258394216945615552526),(1020,824246703410528401),(1021,3514721),(1023,1445708812874547232),(1024,1292586425543950368),(1026,707150362641645626),(1027,3383643),(1028,2892123),(1031,102814874558598),(1032,4612208486017445355549),(1033,76169447916704787734986908),(1035,139103322218696),(1036,130305081319584),(1037,842273747645841542),(1040,3547439),(1041,76171514204273410609610896),(1042,869290946961080477),(1043,100617260753046),(1044,2048175),(1045,1071960626908471438),(1046,3416445),(1048,213310893555784),(1051,9335178507319298637978),(1054,1589797059895279630),(1055,9150666048727602815144),(1056,102815008776326),(1057,788217356300238987),(1058,136352328237120),(1059,136354475720800),(1060,1139547611231699122),(1061,16980492507),(1062,19647258394225192422604814),(1063,120407261962387),(1064,1878120897555611674),(1067,1139547611231748312),(1068,2744607),(1070,8929296112644034846889),(1071,2951812335760220307470),(1073,100617059385486),(1074,1134992872366907451),(1075,19647110820264355939139598),(1076,8781492448984833335435),(1077,9261351020069498773677),(1079,118761551216787),(1082,3481969),(1083,1135030266030686301),(1085,11806208971939372072977),(1086,19647110820272602746191886),(1089,1126020317459988618),(1090,37783211921949166198521888),(1091,720663362091008147),(1092,9298010295746184970396),(1094,623968930305139101836910133274),(1096,693273021172001792512732831754),(1097,8966135553747634798738),(1099,8781487944834846146698),(1101,837769590611591225),(1102,76473782584190413452181704),(1103,1071952929991499918),(1104,87971601719431),(1105,1013416029702013078),(1106,85771571175457),(1107,11807051219837286547504),(1108,1126002723126460459),(1109,133605361270938),(1110,123709890978009),(1111,7084252354570109820987),(1112,1957934),(1115,120407194755214),(1118,15101272268),(1121,136352328261805),(1123,9298280542513307254996),(1124,123709890977992),(1126,136903694032953),(1129,2031798),(1130,62871522186872349894213771),(1131,7121280982050149761170),(1133,10403111055),(1134,66498041301227763498385548),(1135,1094477526070509718),(1136,123709555318944),(1137,1094477526070542490),(1139,8818412964777196601498),(1140,869298094524932263),(1142,1139548160517701693),(1144,1013397337668722827),(1145,29319845722916825407553568),(1146,133605360877718),(1147,133605361385622),(1148,2730433392477196206094),(1149,2048241),(1151,14094508182),(1155,133605159592083),(1156,1126020317460406426),(1157,6973675491067398676618),(1160,1013430876196315281),(1161,3357685765020355543046),(1163,136904298872982),(1164,1139544860909068461),(1165,1126020867820241100),(1166,11806479192865420607517),(1168,8818412964777934823578),(1170,12987070831177367224352),(1171,133605831172274),(1172,4169401060405654667278),(1175,1094495120471523532),(1176,29319698112917294823981078),(1177,29319698112917294823981070),(1178,1842040971433844776),(1179,10551803340134145040406),(1180,16309403835),(1181,1121529914053034197),(1182,12765709902292852490266),(1183,29319845736440270149648410),(1184,1657386792527921249),(1187,1139516820946149533),(1188,616566981956874076480680198176),(1189,8117288055794293702795),(1193,13577312604388260847663),(1194,136904298954960),(1200,136905574195416),(1201,1139547611231781084),(1204,1013430876934512799),(1205,1013428677173059743),(1206,3579082725450802528270),(1207,3579064711052024610830),(1214,2951794321361710825489),(1217,309519165813032273038830600224),(1218,66498742218955219549765772),(1219,123708816728209),(1223,981886983818403975),(1224,4169297444625050714129),(1226,41875550106098430973608688668591390752),(1227,1135044011470069968),(1229,2031671),(1230,1121529914053107925),(1233,1116971880478416927),(1234,19647258430245742634549270),(1236,8781442908838840983698),(1237,720663361621205127),(1239,34155991687204313848217632),(1241,100616723611694),(1243,66498742345067554189582476),(1246,130857454813223),(1247,139103053611165),(1248,2744641),(1249,1089990971088339142),(1251,1085473625686147217),(1252,136905171419337),(1253,1288112509710237727),(1254,1445775333328044058),(1256,79169199677487),(1257,837755296960430113),(1258,37783211944482009621430304),(1259,16309428443),(1260,1121502422705283232),(1264,1130512370671730834),(1266,75566792792319196128297106),(1267,29319845686869884500394006),(1268,1071953479478657070),(1269,828762947421692051),(1270,14020088509750865256508),(1271,132506252443808),(1272,133055538405577),(1275,1094477526137757862),(1276,121510733349021),(1278,14496817287),(1281,8929061901822569136274),(1282,1089973376687267975),(1283,16711753878),(1284,12323397906179002908752),(1285,16711885004),(1286,14497013895),(1287,9298280542513307295960),(1288,9298280542513911275736),(1289,11806479192865622130720),(1290,11806479192865622065184),(1292,1139547610493149365),(1293,9187523508080217735342),(1294,9187523508080217759918),(1295,133605428519114),(1297,842273746773524627),(1298,1121529912375042229),(1301,136903694672041),(1302,119857236893723),(1303,309514329630174497402702397472),(1307,4169432588352093552672),(1308,1288059732145463322),(1309,1126030213669077197),(1310,1139547611231641817),(1313,544757697290793402271590924428),(1317,237499880882190),(1321,1121530463204868153),(1323,1842034374364004401),(1324,819750800968704143),(1327,121510599155912),(1328,133605159788691),(1331,851282596369686674),(1332,869298093987979421),(1333,14496686215),(1334,136905573720233),(1336,34155991763778153507848224),(1341,123709018439840),(1343,16980492475),(1344,1139547609419415733),(1348,1130540411842740422),(1349,9261387048867457597652),(1350,136903694753961),(1353,774704907479539853),(1354,1135041812513890484),(1357,309514329630138468605683433504),(1360,1842004685268148230),(1361,1747432393037717551),(1362,1824007878944710662),(1363,123709890822301),(1368,1013412731167154318),(1369,1585388571379564576),(1371,1094478076094660755),(1376,12282159242),(1378,1139531116342476954),(1379,1657454962584191024),(1381,9298023808193931870364),(1385,75566829861463123251609746),(1386,8264974608270527529104),(1387,8781487944834846253198),(1389,101167352111254),(1390,87421308977286),(1391,10671546506),(1393,599229174824033439647664390290),(1394,102815075917971),(1396,14228750535),(1402,130857051480199),(1415,86871082655759),(1416,1657386792259026961),(1421,864777994169081871),(1423,96768768688270),(1424,56826413423925238221193362),(1425,9224218816400468467851),(1430,96217938935951),(1433,1071958978312134825),(1436,824250002012627091),(1438,227062774890510),(1440,8264857502583775559738),(1447,87971601817747),(1449,96217939001479),(1450,1126020313701834890),(1452,136902151184556),(1456,87420973490319),(1458,109412078534791),(1459,52594139911488624389079174),(1461,9298172442926029996188),(1464,6936818046562083356826),(1465,1139547611231781052),(1466,56826413423925238221193367),(1467,819734300642893839),(1468,869297544769216672),(1470,1135028616763613340),(1471,1121502421899878560),(1473,972892980448051346),(1475,123709286916241),(1478,132503232192687),(1480,1585329197751697440),(1482,123157517066336),(1488,76473782584192613884854489),(1489,9335174027362191507637),(1490,1121530463204679852),(1493,990912328639144093),(1494,1117024664621359272),(1495,131957033476281),(1497,86871888371745),(1502,9335151509361906786461),(1504,14496882823),(1509,131955691233424),(1511,986375739971616902),(1514,8302021236950171861131),(1515,1071953480082833547),(1520,8892344068353730928655),(1524,16779190447),(1525,37783211921949165929889821),(1527,4427691501835755520039),(1528,1080963972637270070),(1529,869293696008683665),(1530,106114953126033),(1532,1585329197751664672),(1533,819741997224173585),(1534,1657386792259166225),(1543,1094475325906346131),(1544,864776896872185889),(1548,828762947488833683),(1549,788217906391654539),(1553,869295895300268189),(1557,101167352135855),(1558,9298244511517264969869),(1560,71937580309205586516566160),(1565,123709890961565),(1567,842273747646120104),(1569,1135041812513841332),(1570,15973703867),(1572,133605361385607),(1573,1841989291568414730),(1574,75564763632450092364177562),(1575,6899906541816393212058),(1580,46849454574777929994330134),(1594,101167352037511),(1595,136350045986846),(1596,9298280542513306992820),(1599,101167352111263),(1603,133605361016971),(1613,9187564040474582171816),(1615,9187564040474582122543),(1617,16175194158),(1622,2031731),(1625,132506722255014),(1627,133605361328329),(1630,869298093987979409),(1634,11806425149670160719904),(1636,1771099121151472033814),(1640,869298093920878737),(1645,94907429095759373452927002),(1648,1013416029702013070),(1649,1837537373954220104),(1650,6863017558368784269427),(1651,1288112508703596570),(1652,788217906391629969),(1653,106390084321065885076029457),(1655,1121529912375124149),(1656,1121502422235340957),(1657,1013428677642551441),(1659,950361788171845811),(1660,1085491220019667089),(1662,133056477839526),(1665,1657386792259428400),(1668,10551947470166701637663),(1669,8458383848191200402402401539301402),(1673,9187564039927443488925),(1674,136905372442797),(1675,131951059804241),(1678,819741997224288271),(1681,1288055334098952214),(1683,111230030706451772110012464),(1684,874058210368691508877979942944),(1686,34156139337732941200875552),(1688,9298140877039728304144),(1689,1008927826593251472),(1692,34155733486830477442932768),(1693,1585388571379499040),(1697,136351656935452),(1698,136905372663992),(1699,792357796324418850233786949664),(1704,100616522317962),(1707,138553095626845),(1711,9187573054823682474163),(1713,1139547611097333965),(1715,98967926169768),(1721,9335178535360402038965),(1722,138555109589116),(1725,837756396002205711),(1728,136351925583930),(1729,869295894427861149),(1730,136355549462640),(1734,1116994968679555130),(1737,1139547609419407541),(1740,1139516820207952017),(1744,9298239962829606887517),(1747,1121502421430018193),(1754,1080949679992872993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546959 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfb42ca844714cd 0x1e8a271c5a70bce 0x20642a8453781e2 0x11c505842f07fe) (w 0x13dc17a8adf0116 0x5e424585e70bda 0x204c001894a8ad7 0x1764005890901ce)) (q (w 0x165c3fa8a0b0b56 0x5e40bd88d70ad6 0x3d407d846d090e 0x15ae32f881282f7) (w 0x21dc3c4865313a9 0x15ee04187048ae3 0x6cc0ba89090ae1 0x1fd42ce85d90ad6))) (q (q (w 0x2c30482bd0b2e 0x185c5698a0b0a0e 0x3ec236848b08fa 0x66c4cd817b01ea) (w 0xb842e187850646 0x1e0c241870482eb 0x14842ed85df0a4a 0x1cec2bd81c703b6)) (q (w 0x13d436088210c2a 0x97a241c47d0132 0x18242a8850b060a 0x120c0f285d103ae) (w 0x11bc2bf800b1416 0x18540bd80f501f6 0x179c19185ed09ee 0x122c0cd842f02ea)))) (q (q (q (w 0xb842e187851336 0x117e22f851a83cb 0x2cc13085650f05 0x192059c5250a66) (w 0x2cc3048ba517ea 0x13c420586bb10ea 0x1be4033887711aa 0x2c0f28a0b036e)) (q (w 0x1234245847d0afe 0x266c0bd80f501f6 0x179c17083230336 0x170c3c281750bda) (w 0x1dcc366871c8167 0x18ac43a8d030f1e 0x26427a86c10d76 0xaf4130827f19e2))) (q (q (w 0x14cc2ed829f0056 0x146c103845f0a4a 0x18542f385ed0166 0x11f40cd832302ea) (w 0x170c3c2899b0916 0x3d407d846f08da 0x2bd4005402b85c2 0x48415e85950c2a)) (q (w 0x6cc0c081850246 0x111c06a85988167 0x6040c2804f0292 0x61c03d840682eb) (w 0x16641d182bd01aa 0x170c3c282e108f6 0x210c005417b8646 0x7960bb8af514b2))))) (q (q (q (q (w 0x263c0a485d1040d 0x148c29981e5030e 0xaf42ca86150a36 0x2cc0ba844708d6) (w 0x1bcc0bd41e58856 0x11f40f284f50d6e 0x266c17083230056 0x6dc04c85c30f0a)) (q (w 0x122c19180b302ea 0xac0cd899b0856 0x2ce17085c30f0a 0x15441ff80ad085d) (w 0xe5c17a836b02aa 0x6cc0c081850726 0x16742d385d90ae2 0xc505848b0166))) (q (q (w 0xac0cd847d0856 0x2b62e187851336 0x2ce17a8a9307fd 0x1d40a4805707fd) (w 0xda202bc0b3030e 0x10bc02b85510bce 0x33c41598175036e 0xc05681d70b56)) (q (w 0x66c191842b1416 0x1e14015899b0916 0x162c30b40578b86 0x1d6284850708f6) (w 0x8a439d857b080d 0x27a2056c6f30646 0x264203807b0af6 0xc52059c1b715aa)))) (q (q (q (w 0x101c2058d17048a 0x1bcc059818500f6 0x11f443b84f10d6e 0x614091809c8167) (w 0x6cc41287b50302 0xeac28b83c30166 0x11ec2ef8ba50746 0x18542f3858b0afe)) (q (w 0x1d4215848b0336 0x1e144cd802b00ae 0x1cc46e40b38b86 0x28b442840738366) (w 0x1cc43b84f10d72 0x16140738ba5048e 0x144c23d8433088e 0x1d430480b30c2e))) (q (q (w 0x15c2158a0b0006 0x11f42e187850056 0xae4cd84870916 0x1b0434583030705) (w 0x21dc3b384f110ca 0x1ce35e878280af 0x1494039855f0f8d 0x1a3c156853d0b9e)) (q (w 0x15c2f385a712c6 0x11f40cd83230006 0x1e14015899b0916 0x3d45e740738b86) (w 0x110c215890901f6 0x299c16840758bda 0x20c59e40b3857a 0x13d4109805b0d6e)))))) (q (q (q (q (q (w 0x2641e483770476 0x11640b3873b02f2 0x16ac073882902c6 0x11f40cd87f50b2e) (w 0x2cc236802b0916 0x3ec005806b0246 0x1d4039800301ea 0x1e144cd84871416)) (q (w 0x2ce17083230b86 0x1cec1e9857b0809 0x8ec415805b02ab 0xc8c073816706ee) (w 0xffc12d815480b7 0x75c2a8829d060a 0x1adc379805b03aa 0x10bc04c817909ea))) (q (q (w 0x18542f386f9130a 0x2c03581230166 0x11f40cd80fb01ea 0xc039802b0916) (w 0x266c2438a0b00ea 0x1ada02dc5c30f0a 0xbd427a83ff015a 0x61c14c842f0132)) (q (w 0x1ac09188430df2 0xe8c1d585170016 0x66c30a858b08f6 0x1cc015848b08fa) (w 0x266c50580750006 0x2b602d85c30f0a 0x15ec0e382e5114d 0x13d4360868b1042)))) (q (q (q (w 0x2ce0cd80990792 0x1e0a0aac1b102fd 0x1aec29e88750ac6 0xf2405984f512c6) (w 0x210c39d81550132 0x122c23e819b0246 0x1d400180730056 0x170c3c2899b1416)) (q (w 0x34a427a415580b6 0xbc04780990792 0x14cc0f485df041e 0x14f40ec83430e76) (w 0x91c34783711052 0x122c23e819b12c6 0x1d400180730056 0x1614056899b1416))) (q (q (w 0x55400583ab08f6 0xbe2e1878500b6 0x1cec05981b11355 0x2b4005802f1052) (w 0x1cc015848b08fa 0x282c03a815500b6 0xbe2e187851336 0x122c23e83d10165)) (q (w 0x1d403981210056 0x16c017899b1416 0x349a056c5c30f0a 0x1aec34588750706) (w 0x2641e484f50d82 0x32c18081610362 0x1f3c29e83fd0686 0x179c4b1868f0fea))))) (q (q (q (q (w 0x122c23e819b015a 0x1cc09080030056 0x14244cd8a0b00ea 0x16c017844708f6) (w 0x25ba039c5c30f0a 0x225c03d80930132 0x145c28980730e76 0xbc223847b0746)) (q (w 0x170c3c2805b02aa 0x122c23e819b0646 0x9c4386402f9336 0x16e50983870f1e) (w 0x15a039c19b0606 0x11f40c388b70242 0xbc1f6802b0916 0x1e1422380f51336))) (q (q (w 0x1cc3b340ad8b86 0x26427a86c10d16 0xfb4056809300e7 0x66c2e18785088e) (w 0xac4cd848b08fa 0x66c03940ad805e 0x556271868e8167 0x55402b84310165)) (q (w 0xfc405688930006 0x11f419185c30f0a 0xac170899b0916 0x221c00540ad805e) (w 0x1be4450820708de 0x90c2cd40b38362 0x2c03784470242 0x185437c88a11416)))) (q (q (q (w 0xc02b81b10166 0x122c23e85c30f0a 0xbc01582e11336 0x244414057815a) (w 0x17b42218893026a 0xc0aa805680df 0xc8c4cd802f00de 0x1cc17085c30f0a)) (q (w 0xbc037800302aa 0xc8c2e187850056 0x266c245847d0336 0x266c245877905c2) (w 0x884288825e8057 0x16ac2e881d9029e 0x156c23b847305d6 0x1742017c095064a))) (q (q (w 0x15a43b3405799de 0x9845098bd704b6 0x14943608a370d16 0x17842ee8b910602) (w 0x2c04a802f0b02 0x241c3c187891aae 0x1bc2ad819b13fa 0x20a42e187850646)) (q (w 0x1ce4cd802b05c2 0x1d9c056c559135d 0x1de44aa85430816 0x1bc04a800300ae) (w 0x156c191831f064a 0x14942f0830100e6 0x170c3c285810bba 0xac4cd82e11052))))))) (q (q (q (q (q (q (w 0xac4fe89070016 0x273202bc5c30f0a 0x1c7402d8113096e 0x25ac0da81b90ed2) (w 0x1e3c3bd877311c2 0x16042f0830100ae 0x20a4037819b0866 0x2724191831f0742)) (q (w 0xb84015899b0ab6 0x15e03985c30f0a 0x241c02b802f0015 0xc8c4cd802b13fa) (w 0xbe17085c30f0a 0x162c2bf85fb08e5 0x842f140579052 0x1b6c02b802e8043))) (q (q (w 0x1e14015899b0ab6 0x6dc032402f8b86 0x1d434940578116 0x11ca032c4430bda) (w 0x13650583a1009a 0x33a2037c55b09f1 0x6cc5a740738372 0x4d634f8b108167)) (q (w 0x61a018c03100f9 0x6fc211407d81d6 0x27bc3068a7a82ab 0x58e2f5883682c3) (w 0x5d6135883d0831 0x25b20bcc9d90cf1 0x12ac25383d3095a 0x1adc69d84a282f7)))) (q (q (q (w 0x5bc42f879907a6 0x320bdc17b0216 0xb241a780bf0236 0xe140b8816f0152) (w 0x1efc31a882d10f6 0x13cc36086b90d16 0x3603f82670966 0x30a03fc2cd104d)) (q (w 0x7b4511417f863a 0x7962458bac8367 0x11da0f4c0190ecd 0x64402e42138bb6) (w 0x4d609a824e8443 0x30ac3ae82af1719 0x91668a83768487 0x212a12dc5150305))) (q (q (w 0xa7c615429d8aae 0x17bc2e18784853f 0x29ac04e42ad9052 0x86e10d810e855f) (w 0x762159ccb71191 0x5e418580410922 0xacc001404186b6 0x204052805c82f3)) (q (w 0x208c055842c80bb 0x12c441840a587e6 0x282c49740ab895e 0x1e12164c4cf0996) (w 0x20437d42d1924e 0xbae0bc85388103 0xcf217ac5ef0f09 0x1e12182c5eb06b6))))) (q (q (q (q (w 0x6441c043158db6 0x16bc6b9426b84d6 0x524670431d8bce 0xc4b1431f8fd6) (w 0x645fa8b7686b7 0xefc2fe81d886d3 0x90411f89b686d7 0x6a40c986f686e3)) (q (w 0x4741a4832686ef 0xe06142857a864f 0x18e38b8cf100c5 0x17b439780751235) (w 0x12f425980630886 0x1c8a031c4ad09da 0x18c39b81a119e2 0x29c436b87fb09de))) (q (q (w 0x149404484131a06 0x18e3048cef08fa 0xd543ad8db50055 0x1d2c67881b70726) (w 0x93414b80630e62 0x2241c082610032 0xc74677831903aa 0x6446986090a56)) (q (w 0x7540f2877880c7 0x1824295860919de 0x15ea031c0630ade 0x18e1c0806317e6) (w 0x102c3a381a114e1 0xf2c46a847d03ca 0x173c02485e10a4a 0xe4c067800b05ba)))) (q (q (q (w 0x1d2c0c188a1030a 0x308c14881b70e22 0x75418c86fb0e66 0x170c1b480830112) (w 0x6403187850e9a 0x2de2031c07b04c2 0x110c3c241d58632 0xa462ba82c083cb)) (q (w 0x1e12160c5ed0f09 0x164c3c242dd8b56 0xc762cb87848633 0x1e121b4c5750a09) (w 0x162c3c243818b22 0xf0e2bf8784872f 0x112a15fc575057d 0x179c3c243cb8aea))) (q (q (w 0xfc62d3878487a3 0x1e121ffc43d0f09 0x15d42f94419888e 0xade15b87848847) (w 0x1e12215c5a90f09 0xae43c242bb8576 0x10be45587848573 0x1e1221ec575118d)) (q (w 0x258c3c244439272 0x112e46f8784888f 0x1e121fcc3f90f09 0x15d44e143eb87d6) (w 0x11ae49d878488b3 0x2842241c99d0f09 0x1e5c3c244918aea 0x12ae2ba8a048947)))))) (q (q (q (q (q (w 0xf12257ca3d0f09 0x15d44f843c58aea 0x13be530878489c7 0x1e1227bca250f09) (w 0x224c3c2412b8256 0x14162ba8a0289f3 0x2b8a158c2b10f09 0x15d450745158aea)) (q (w 0x154655b87848a43 0x1e122acc8490f09 0x27dc3c2455f9892 0x15ae5b987848ad3) (w 0x1e122b8c5750e3d 0x321c3c2457b8f9e 0xf061e087848aff 0x2a522c0c8f50f09))) (q (q (w 0x1a3c3c245838aea 0x161e6af87848b0b 0x1da2c5c61d0f09 0x15d416540778aea) (w 0x16462ba885c8597 0x1e12233c4670f09 0x15d43a645938d22 0xe00187848b2b)) (q (w 0x1e121c6c38d0f09 0x287c3c244418882 0x16662fe87848b2f 0x1e122cdc92f0f09) (w 0xdec3c245a3920e 0x29e2ba80a686f7 0x1e122d2c57519f9 0x15d419a45a791c6)))) (q (q (q (w 0xfb61f68784866b 0x1e122d4c8570f09 0x15d462145ab99de 0x16be30487848b5b) (w 0x1e12155c2ab0f09 0x15d463c41bd837a 0x5962ba81648b73 0x1e120fcc1f90f09)) (q (w 0x15d427245bd9a16 0x80e101878489cb 0x11222e8c57513c9 0xd943c244498aea) (w 0x91e123878486cb 0x1e1209fc13f0f09 0x15d429c406580ca 0x117e22f87848a73))) (q (q (w 0x1e122f1c9d70f09 0x843c2404d809a 0x43e08787848043 0x1e12171c2e30f09) (w 0x7cc3c245e791ee 0x1d603a878483e7 0x4a2f6cc0f0f09 0x90c3c240138aea)) (q (w 0xace15987848487 0x1e1210dc21b0f09 0x15d4052417982f2 0xb261648784814b) (w 0x1e121adc35b0f09 0x3cc56d436b86d6 0x15d604b80950016 0x3cc17f80d5030d))))) (q (q (q (q (w 0xca418945ef83da 0x643ab8b41043e 0x93a194c0f3000e 0x21ac3bd805b1382) (w 0x282c1d188290e7a 0x11dc23d83130bb6 0x209c06a80d90196 0xc04381807b01e6)) (q (w 0xca400c87650c7a 0x15d418b831103b2 0x2782065c5ef0126 0x1c30b8337005a) (w 0x11541e5402d81f6 0x156c04b802c81b3 0x93e17a8828805b 0x1d22189cae50015))) (q (q (w 0xcde00c83298b86 0x220a22ac02d1081 0xb6c074457583ca 0x11dc06d846102b2) (w 0x2b9415d85510832 0x6cc3a440db81ea 0xb4156800b01ea 0x17fc1568748805b)) (q (w 0x210a016c02d08aa 0x5e429f40e98246 0x223405a82a5170e 0x42c44f82610072) (w 0x12402a845716d6 0x1c64049859f19d2 0x229418181ad0016 0x62401689d3033e)))) (q (q (q (w 0x2a0acc0fb01ea 0x3d407d81591836 0x2cb20acc1890ab6 0x24c4528189169e) (w 0x5660c48159030a 0x1dc213ac2750ac5 0x228421842a58bd2 0x11bc17e8328855b)) (q (w 0x185428e8523175e 0x165215dc3d106d2 0xfdc4c242db8916 0x13fc24282fd8742) (w 0x6d409384c70d8e 0x1c440d08746824f 0x10c222ac9bf102e 0x1bec38888a10166))) (q (q (w 0x6ac0d087250e86 0x2ce0c48195035a 0x1bec3928145015d 0x136c388819d0316) (w 0x2ce22a80b30e8e 0x15b422ac9111179 0x6843a187250e8e 0x2cc388819f0316)) (q (w 0x5a41fe855288af 0x2fd416c82d70c26 0x36644a38cbd138e 0xb6c1fc446186de) (w 0x1d1c2a2854319f2 0x6242308743035a 0xe5216dc4570166 0x261c1b784290ace)))))))) (q (q (q (q (q (q (q (w 0x6540c987470e86 0x62422b82db0e4a 0x2fec37d41958166 0x17640e942db832a) (w 0x1d1c1b784eb0ace 0x1bec05981890356 0xdbc5348947032a 0x6a43a140b385b6)) (q (w 0x2ce0ca86fb0166 0x1bec059819d0e21 0x35418e40b3832a 0x1e64379805c81ab) (w 0x14942958668832b 0xb6e263800283a7 0x37606e8bb30e59 0x2ce00c85c30165))) (q (q (w 0xab21b7c8a10015 0x1d940d782ad969e 0x6be26d81890712 0x18f42e183cf0e91) (w 0x136c0598389035e 0x6b419941af8312 0x6b46088764835b 0x1bfc45e80ae835b)) (q (w 0x44438a8817033a 0xcce0d781ad09ae 0xccc45288bd0ad9 0x6bc08881ad09ae) (w 0x213c00540b38166 0x164c0688580835f 0x34616084f905a2 0x8d40ff82c50cf9)))) (q (q (q (w 0x254c3e28cc50776 0x21d4360868b0826 0x1db20ffcbf90d76 0x872168c3cd115e) (w 0x172439d43338462 0xeee2568b90872b 0x1d4a066c0cd02cd 0x13ca168c2d1079a)) (q (w 0x5921e6c7031a62 0xf2c00141658602 0xf3e00c8b748797 0x20a21fcc1c111c1) (w 0x12b43f0442987a2 0xf445d0810e88af 0x46c0b7446187e2 0x3b4625411b810a))) (q (q (w 0x14761b482f489f3 0x118229fc3e10861 0x92429f44618006 0x14cc18b85b88a7f) (w 0x6c11f82948a87 0x8fe1c6880e8037 0x77214ac7a502dd 0xe8205ec193017a)) (q (w 0x23c0c341938876 0x1bfc0c88728871b 0x226c1c3419186ee 0x2494360868b145e) (w 0x1c1248b6686ef 0x48607981210012 0x355a124c7c90551 0x17b2154c4ad021e))))) (q (q (q (q (w 0x1ffc509454583da 0xc0420145518966 0x4cc2e180da8807 0x29ec26b84fe81b7) (w 0x5b408d84f889af 0x8fe11f85a68aa7 0x2c22b3c0fb1145 0x6428a40b182d6)) (q (w 0x164e00c88d68a2b 0x114a1b8c1d706e1 0x2412d44539a26 0x1c2418882a284b7) (w 0xb040f284a68547 0x17b60c48184894f 0x17be02a809510c5 0x1db43a88159005d))) (q (q (w 0x5662f781370ec2 0x1444285846d08bd 0x6242f6825f0b26 0x170c2ad85af0b56) (w 0x56439f8d75005e 0x15404a8009049a 0x17bc3a881370ec2 0x242ad89a882b3)) (q (w 0x5ea0acc15900aa 0x20043e5445f8826 0xee41f2450b8966 0xe141c38bf9058a) (w 0x2582162c6830d6e 0x2b6a1f2c2331416 0x1ec14a407f80fe 0x33946b3830110c6)))) (q (q (q (w 0xcd60f6833504c2 0x5fa147c28f0a5d 0x20c2297c0ef0962 0x10141d283d50cae) (w 0x13cc35b86f3080e 0x46c0b880ef0a5e 0x104c240847f0f7e 0x14a43e089408237)) (q (w 0xb12136c26f04da 0xe142b28563046a 0x5bc3cc868304da 0xe6425984970d8a) (w 0x1b64202827909e6 0x11fc08d86a50d82 0x158a08dc4130902 0xd4a11ac6d90f82))) (q (q (w 0xe1c18381050f46 0x8d434587bf070a 0x1594323816c846b 0x13e43118529022e) (w 0x19fc3628235039e 0x12d425880c30732 0x104c240847f0966 0x45e08d8087010a)) (q (w 0x5b627988090869 0x31607080c50c95 0x1f02070c0ed0c41 0x13cc4a9847f0902) (w 0x7f436086d917f2 0x3b6209808904d2 0x8d63b1811d0ea5 0x2a136c0190b29)))))) (q (q (q (q (q (w 0x1ed45ac426f80a6 0xb8e24382e284f3 0x360a13cc2790a9d 0x153c5d982791b4e) (w 0xd4e0c482ac84f3 0x6ac38281a10e36 0x13b40c4856f04f2 0xb64166831c8343)) (q (w 0x9e60d087788357 0x5162b6814508a9 0x236c06b89171335 0x6ba166c31f0292) (w 0x55416641af8312 0x9e400c8749035e 0xdba0d7c1891142 0x9e40d788a301ea))) (q (q (w 0x228418941af8312 0xa0d7c189035e 0x22f44b482cd8b86 0x1245b588d5083a) (w 0x1be42cf88f1028a 0x643a48189035e 0x122c4cd404984f2 0xc16cc969035f)) (q (w 0x643a481390b86 0x4fc16c413984f2 0x14c13c80190e92 0x170c0c481390306) (w 0x261209cc0190e92 0x1c7216cc4851876 0x16da189c707033a 0x25a42808179014a)))) (q (q (q (w 0x1c6c0ce81af0312 0x9e400c87490aba 0x1dc04e431d8092 0xdbe456831f0006) (w 0xc7c04e898f0acd 0x27bc1b7896b02c2 0x9e40c4831d0626 0xc4e09c8049049a)) (q (w 0xf2c1de8adf08e9 0x140426a8aa7098e 0xc4c5a781af09d6 0x643a481890272) (w 0x643db413984f2 0x4ec2b3800a8627 0x14c28a813e863b 0x60c3dd831d00a2))) (q (q (w 0x4fe572813b0be2 0xc76390819d0e15 0x1045be82eb0859 0x122c4b4896b0a02) (w 0x4e409f8049063a 0x106189818904f2 0x2740288b7104b5 0x4941ac84630726)) (q (w 0x9e40c480411562 0x10609c8049049a 0x25a4024c5c305b5 0xbac0524125835e) (w 0x16fc18e4139878a 0x5e40598139027f 0x140400c8749024a 0x6bc13c89690312))))) (q (q (q (q (w 0x2ce13c80190e92 0x514444823b163d 0x334413f809302aa 0x1cec01680b305e2) (w 0x1060c482790082 0x2ce0c487b50d19 0x68400c80c9108d 0x2ce0aa80b30082)) (q (w 0x5540ec83670d01 0x624059828b050a 0x62c6a140b38342 0x2cc020872f0032) (w 0x49622a84fc8193 0x122c28085c302f1 0x643a480c9024a 0x10405980dd0312))) (q (q (w 0x6402487488167 0x104059854f0206 0x17044d187348093 0x153c02484fd0916) (w 0x1d240c480410166 0x106406a40418032 0x11e4224847a8093 0x1d9c0d487048167)) (q (w 0x32602081891142 0x229437f819d0e29 0x4440aa819081ab 0x1041c480c90082) (w 0x1041bf40c98192 0x9741ae825e81bb 0x131c09384fc8207 0x2e1c052813e824b)))) (q (q (q (w 0x140426081610566 0x49e0c484fd11c2 0x49c45e8bd50015 0x624092884f0192) (w 0x186a092c0c90c36 0x32400541278192 0x4fe0c4884f0273 0x62409f859f1149)) (q (w 0x6742cf86fe828b 0x1040a287150016 0x5160c4884f0192 0x131c36382fd0675) (w 0x49421d8127028a 0x4fc06e41258312 0x6242cf82a0824f 0x3740928041024e))) (q (q (w 0x306428b858a824b 0x1040d641279672 0x82c01c413f86a6 0xa8201cc0b50172) (w 0x2a9a05ac041027e 0x22f427e800309c6 0x62402080d50173 0x35602080d4827f)) (q (w 0xb620a2c18914f5 0x140c005812300d6 0x3240c484d9169e 0x4e2035c0d5028a) (w 0x16d209cc189169e 0x136409f414593de 0x48c32f8047028a 0x35403581890272))))))) (q (q (q (q (q (q (w 0x1402035c0b5024a 0xc27f40d58312 0x62427f41398312 0xd040cf848e827f) (w 0x122c020813f1876 0x21ba020c0d50272 0x3245c3800b01ea 0x494020841d117a)) (q (w 0x13f2020c06b016a 0x1d240928189059a 0x22f40c480090ff2 0x2d40358041083a) (w 0x22f4033803881ab 0x22c06485010912 0x1ac02080d50312 0x216411b4039816a))) (q (q (w 0xe601c80dc8083 0x29ea033c41d1179 0x6c4156406b8172 0x2e6044817a816b) (w 0x32622280f508ed 0x643a485c30379 0x3c4209803e81ab 0xbc0cd872f0f06)) (q (w 0x110c18a87590f12 0x3543b885c30ab6 0x35600c87490072 0x282c026839d0b35) (w 0x1cbc09d890901bb 0x2fe436087bf03ba 0x170c47d81e50f06 0x1cec00c87490072)))) (q (q (q (w 0x239a092c5f101aa 0x2c0ec813b0afe 0x157c2d58a8d1706 0x643a485c303ca) (w 0x49423e85f10c2e 0x166a092c0d5027a 0x4e62e1802b00ea 0x104c09c80b90e5d)) (q (w 0xb040f2878305c6 0x4943ac85c30336 0x1cec00c87490072 0x11f415440b981aa) (w 0x1cec01c867b00be 0x1d2407880b901aa 0x14ec3ac405f8032 0x643a485c30336))) (q (q (w 0x161c4548254824b 0x170c17a830105ca 0xecc00789128273 0x41c08480e301be) (w 0x1cec21289290272 0x18ec410844301aa 0x13cc35b86f30d82 0xbd42e6871b096a)) (q (w 0x1d242e1805f0e5e 0x104c01c87710032 0x3e05c81250f06 0x20c0c181b70e09) (w 0x35439d800f00f6 0x4943c1805f0e5e 0x3e00c87490b86 0x1264005843309bd))))) (q (q (q (q (w 0x144c007810b026e 0x1adc40380db0886 0x173438d84b509e6 0x170c02f872f05ea) (w 0xe43b880190e92 0x2e409287830826 0x1c140128150801f 0x24fc085838d030e)) (q (w 0x3ec1d5847b0866 0xb9444840df8072 0x61c382807b02ea 0x1cbc06a873b02fa) (w 0x643a485c300be 0x12d427986c10c76 0x1e0c20980390ee2 0x282c1f1847d024a))) (q (q (w 0x762071c03d0172 0x248428f834311d2 0x16742ec85d513da 0x11bc1f683190f12) (w 0x2c09b80e308da 0x1cec00782b101be 0x20b406d844301aa 0x1c6c25a84f30d72)) (q (w 0x17c39782f50b9a 0x1dc400c87490b86 0x4943c184130072 0x5d2007c47d0172) (w 0x5f403e870500f6 0x35439d8039026e 0x42c36f407d81d6 0x11ec2198381127e)))) (q (q (q (w 0x1f400583ab01be 0x11f400780eb05da 0x36c06a873b0072 0xbd42e6871b096a) (w 0x4943c1805f0e5e 0x1dc400c87490b86 0x88c591400f8172 0x16ac0ec800b06ae)) (q (w 0xbd40078a8d13fa 0x1e0c02f872f01b6 0x643a485c3024a 0x44c1a585bc801f) (w 0xb8c07387a90e36 0x1f600c82bd0eb2 0x18c04180570e09 0x18541cb820680af))) (q (q (w 0x10cc296807c80c7 0x10941d1847300c6 0x1ae4379880700ae 0x76400587890d6e) (w 0x168c2d5810f09e6 0xac1548a8d13fa 0x17c397800f0eb2 0xc09287830826)) (q (w 0x643a480390b86 0x2e43b880d50e76 0x15e00c88d3001f 0x1cea02fc5310991) (w 0x17c2d44063843e 0x348c39d405f821e 0xd141c2407d8f7e 0x3e00787788173)))))) (q (q (q (q (q (w 0x20fa06ac7a70edd 0x5cc00e40db8b22 0x1c643bd834702ba 0x1fc0818ada81bf) (w 0x355c338407f83da 0x1d643bc87670f0e 0xe400f80e38f12 0x41e075801c803f)) (q (w 0x1e241808349074e 0x234c08e81e90486 0xc340ab41098022 0x1d9c3c380110f12) (w 0x1d64084873b0112 0x15cc5534109995a 0x109c27f850109b6 0x4240c4836d0222))) (q (q (w 0x7e3b8801f02d6 0xa7a04dc09b0a09 0x19dc1d383270602 0xd2408387a30c92) (w 0x42639d8107823a 0x49605882d11349 0x159200fc01f0f05 0x1fa09cc413058a)) (q (w 0x10a43c4407f8ab6 0x4f63ac8cad020e 0x4f439d83b70f89 0x7e00f87990d06) (w 0x4f603d80eb00fd 0x34243e587a30e76 0x7e3b88759003e 0x554163818d0e41)))) (q (q (q (w 0x234a09fc7990d06 0x7a4422401f803e 0x1fa00fc039003e 0x13ca04dc1ed0136) (w 0x10420a2c40d0976 0xc1c31281518186 0x1b4409c4157828a 0x36e06d873a8273)) (q (w 0x2e634180b90271 0xb2a09cc06f0e75 0x16444b416188e2 0x3ac49b405990c6) (w 0x43425e801d0142 0x12f42e540a18692 0x44389876105a2 0x4363ab8787195a))) (q (q (w 0x13c4431807d0d81 0x12b42bf80531b1a 0x1604253857501d6 0x7941ec8805085e) (w 0x32b408682c1092a 0x225a029c757003e 0x156c0f688630afe 0x5ec03d8d7b0e76)) (q (w 0x1f6160816b03ca 0x436044826903f9 0x14c3ad841300f9 0x14e00f8cad0eae) (w 0x12b42cb83ef1235 0x1adc1c185d309e2 0x1e6420582610d06 0x224691817b0fee))))) (q (q (q (q (w 0x441688be90e76 0xb040f285570f0e 0x165a03ec01f195a 0x1e641e986b71566) (w 0x1cec044816f11f2 0x14c00882d1003a 0xe8c2c0810b0b1a 0x79403e80eb08f6)) (q (w 0xc82029ccad003e 0xb041218b330356 0x2a03ec1e50aae 0xb04095c12b0fc2) (w 0x3ac23e84a082e7 0x132c26788ff0b36 0xf640b984ad13f2 0x14c03e873b03ca))) (q (q (w 0x14e3bc8cad003e 0x1f604483df02f5 0x79416084d10255 0xb040f2807c8257) (w 0x32b400f81bd0e76 0x6f439d405380a6 0xe24029877882eb 0x7a4029c8d302d6)) (q (w 0xf1a029c053108a 0x242c1ba80f706ca 0x4ac3de86110d26 0x246c1ec87e11476) (w 0x131416081e5094e 0x5ac00f8cad00a6 0x130c456859a8257 0x1f6417d41798982)))) (q (q (q (w 0x2b0415c804906ca 0x129c3f081730d26 0x7941ec81790882 0x32b4029812b0582) (w 0x1654024c16b003e 0x5ce00f85e30257 0x2644385813f1471 0x165c25383d30216)) (q (w 0x1edc6c2874902f2 0x4ac02480531b02 0x1244228173003e 0x3bc070401f8072) (w 0x1c340a5869c8093 0xeb41d040538f02 0x92412940e19416 0x1cec0e58b0f136e))) (q (q (w 0x2e8c0ec8d1504ee 0xfcc1fb82610402 0xe7c1198d630a8e 0x155c0b589c901c2) (w 0x7c33381db0a56 0x3be211861681c3 0x3861b4855701c2 0x7641418a191935)) (q (w 0x14ac1df838b051e 0x107c24383ac8257 0x23cc3bc412b8256 0x3ba09fc87705a2) (w 0x155c1b480e10256 0x10e41b540e1803e 0xb4437440ef8aae 0x8140b4868510ee))))))))) (q (q (q (q (q (q (q (q (w 0x173c2ef830105ae 0x26dc09f414b85ba 0x265c0e5814b048a 0x14f41c58261185a) (w 0x155c2aa839f00f2 0x3bc23e852b0022 0x5ac077847d00a6 0xf3203cc01f0022)) (q (w 0x1e6437987fb00ba 0x9841c386830d12 0x446a2830103e6 0x7c07080790816) (w 0x98450a87588297 0xe8436082330d16 0x11f42b980530f5a 0x102c0a087790296))) (q (q (w 0x7c070801100f2 0x35ec0cd8d1c80a7 0x4fc0b3810b052a 0xc0416b8465185a) (w 0x173c2ef88fb062a 0x11f439d82ab05ba 0x3bc130828303b2 0x5ac1df838b051e)) (q (w 0x7c070852b0aae 0x25243bc407980a6 0x11aa09fc87705a2 0x14c03c841f090e) (w 0x1b42029c01f01c2 0x74c37d8079832a 0x14442e18ce501c3 0x2a042d8801f08b2)))) (q (q (q (w 0x3820a5c01f0bc2 0xc0405640e18b86 0x2b63c185250296 0x76c075816108ed) (w 0xdf458787ed10ce 0xc040b585c90e76 0x1bec139897c8297 0x11641d1814b0b86)) (q (w 0x17942ee85b106d2 0x14c04c8783015a 0x1aac49940ad803e 0x1b645fe414b94e2) (w 0x52c381877b03fa 0x5ac39d837d161e 0xaec414414b8132 0x170c3a4816983da))) (q (q (w 0x11f402985250296 0x2c3c0fe4173815a 0x1cec1be86c102f3 0xda43bc85c90f5a) (w 0x11f40b985c30e92 0x14c04c816b015a 0xc044d786aa815b 0x98422d8ce5066a)) (q (w 0x5ac0f6809b1862 0x1dcc006878e8137 0x3403c8564801b 0x26439d837d065a) (w 0x26c070407980a6 0x14c04c801f00f2 0x65a070c525015a 0x1c0c3c0877b0692))))) (q (q (q (q (w 0x1e20b9c75701aa 0x5cc29280e10ab6 0x1d02070c053015a 0x1d4404087450a16) (w 0x21f408287f08103 0xf9c1dc844f17de 0x1b640d387ad09e6 0xcb40fe800d0d82)) (q (w 0x1cec1be8079161e 0x2640b985c702d6 0x1722006c01f00a6 0x204006807986d2) (w 0x2b40b980e10b86 0x26a006c0530132 0x170c3a4814b0ab6 0x34029809908fa))) (q (q (w 0x1cec1be81788103 0x1d24040852500f2 0x11f43d685c30d82 0x2640568173001a) (w 0x11da006c05302d6 0x2060b0808d1582 0x2ef2046c05307bd 0xcd467282290bae)) (q (w 0x14c42ad81ed01be 0x26e29981d90eae 0x2b631b86cb07ad 0xc2418386830ac2) (w 0x7f414a87990db2 0x1a40a382690c72 0x764115809b0e76 0x14cc292816b1b26)))) (q (q (q (w 0x2e543bd80d50eae 0x7c046877b081e 0x2b413a408d80a6 0x1a0c10c8309060e) (w 0x1e6431c829510ea 0x1f2c20782690c9a 0x1d5c3b780d50ef6 0x5a439d83df00d2)) (q (w 0x26e02985c702d6 0x236194808d003e 0x1cec03482690529 0xf7c06a877b00f2) (w 0x1794180805302d6 0x2fc2034c01f011a 0x14c0348b950b86 0x1a6194801f0136))) (q (q (w 0x339408180810a45 0x2062ad81ed06d2 0x2243ad811b03fd 0xc042c78782811b) (w 0xe8c22c85b10bc2 0x342432686a1080e 0x17d42e3818f011a 0x8ac076408d8112)) (q (w 0x17d404681d90ee6 0x1022046cd931456 0x1a9434587bf0f8a 0x11641d18089046e) (w 0x17942ee83010b62 0x1cec3bc808d0a4a 0x24ca040cd930102 0x4340b586ab0662)))))) (q (q (q (q (q (w 0x23623e87ad0d82 0x2040b4873b0ef2 0x10dc15380c48103 0x5fc30c855314ae) (w 0x45c25880ab0d2a 0x11fc042808702da 0xca2042c4810236 0x7c00680690102)) (q (w 0x7ec0ef400d80a6 0x1e3c3ad8349020e 0x572034c0610826 0x1dec1a481070c8a) (w 0x2063ab876f0f02 0x26e285810703f5 0x24ca055c7730f1e 0x171c0428931027a))) (q (q (w 0x1e6405c4085823a 0x21439d82691a12 0x21c0b840858b8e 0x21e08c8aa109f2) (w 0x30c0438ce70039 0x260c1d88ce2803b 0x1cec1348251046e 0x1eb42798145003a)) (q (w 0x1a243cc86f30ff6 0x1ddc1a4815d0d06 0x1a43ac80ab010a 0x7c00683290102) (w 0x234087400d80a6 0x1cec3bc83df0006 0x1e2200ec3d11052 0x10a034c7590136)))) (q (q (q (w 0x19543318399075e 0x1eb427981450972 0x1a0c34486f30ff6 0x1ddc3b9834902ba) (w 0x2041ef80690eaa 0x3400e85c705c2 0x24f2021c01f00a6 0x1e8c20082e70f3a)) (q (w 0x104c3c7827d0f9a 0x2fc4030845d023a 0x1544173803e80c3 0x1843ac87490f12) (w 0x14c0068771003a 0x1d1a01fc043003e 0x1dbc06a87810502 0x74021803f0eae))) (q (q (w 0x3600f8053001a 0x124200ec31103e9 0x11da01fc539091a 0x8cc1f28a0b0b5a) (w 0x10c13081fc8087 0xefc20582370d4a 0xa8c2dc81d905e6 0x1cec1c88667053a)) (q (w 0xda428d83a30b92 0x1cec04485570a56 0x3429583690b92 0x212c0064053803e) (w 0x175c48c81d880c3 0x141423681ef19ca 0x5ec22280610a1e 0x22429884c907be))))) (q (q (q (q (w 0x342f488290e76 0x7c02983690722 0xdcc0e4801a80c3 0x2274038854d0c22) (w 0x1a62468a1c8037 0x102c04c801b03b1 0x1c628c81608037 0x764426854d11d9)) (q (w 0x185c038851f03b6 0x6c0bd878304d2 0x286403484c9113a 0x2241b4839100c2) (w 0x5ac2f488290e76 0x6e029801f001a 0x27e45c882d105a9 0x7f436c4061895a))) (q (q (w 0x1c604482690aca 0x11f4352865108ed 0x20620984e1080e 0x1ec43180590949) (w 0x5843c180610102 0x156c0f6806f0746 0x1be00f853106d2 0x1e0a040c1610a45)) (q (w 0x104c038408580a6 0x1494037873b010a 0x6e00d8053001a 0x2fe41d1847d1435) (w 0x7f435286c1046e 0x2243c1841304d2 0x6c1b485c90e76 0x17a00dc053003e)))) (q (q (q (w 0x28439d4053895e 0x18438e807d0f1e 0x14c0f282c10592 0x12342cd4061803e) (w 0x162037c39b073a 0x22439d855b03da 0x165c3c1845f00f6 0x79416085e300c2)) (q (w 0x1d6400d801f00de 0x1234112401b801a 0xfc4257896080b3 0x1c61d184a280c3) (w 0x4aa00dc01b0ef1 0x6c194407d86d2 0x21e00d8748810b 0x33c4f384ad00c9))) (q (q (w 0x166c484810b100a 0x3ac28480210856 0x12542f3855f0946 0x19606881e50582) (w 0x282c48480f118b1 0xb0422e806508fa 0x2a032c74903ca 0x42c06789e708ae)) (q (w 0x84215859b1212 0x179c25180eb0a12 0x1e22010c1e50582 0x157c010408d80a6) (w 0x1a2c19589308043 0x2fe448486c10216 0x234010847d1416 0x79416087830826))))))) (q (q (q (q (q (q (w 0x1d2406885e300ca 0x7c042801b001a 0x7041fc806a801b 0x8624580f1006e) (w 0x204425b85790349 0x19600c8748806f 0x11e423984190201 0x2164be870480d7)) (q (w 0x18541cb8bc10a45 0xc3c38d408d88e6 0x2240e3878905d2 0x1ac04688290e76) (w 0x86c07880850746 0x2554205816b0032 0x13f40e184eb0162 0x1934335848b0006))) (q (q (w 0x66c2b783370042 0x8600c87490eb2 0xb040f283eb01b9 0x170c010856f010b) (w 0x15bc00780190e92 0x11e421d8ae8801f 0xe8c2d2402188ee 0x3e01c800e811b)) (q (w 0x1d6a02bc0570ef1 0x1d5437e876119d6 0x156467b83ec8137 0x122c00189688143) (w 0x30ec36a8aa68157 0x78c39d40ad93de 0x2e60f5873a8163 0x27204bc0970e75)))) (q (q (q (w 0x96439d409d849a 0x31612682268187 0x1cea068c24d0525 0x25439d40d583da) (w 0x24e049873a812b 0x1cea06ec2570e75 0x93414c40df84f6 0x3b6126829681c3)) (q (w 0x1cea080c7d30e75 0x93424e410598fe 0x43612684cc820f 0x1b7a08bc3250e75) (w 0x9341bd4119849a 0x476126833c8237 0x1cea095c24f0e75 0x24439d413d90d2))) (q (q (w 0x51e12683628123 0x1cea017c02f0e75 0x2d4c39d407380e6 0x5860d9873a8297) (w 0xaba0b4c24d0609 0x32c39d416d849a 0xb6016873a8197 0x1cea074c0e90e75)) (q (w 0x10a439d417395ae 0x486126812082f3 0x1cea0bdc5450e75 0x40c39d415982b2) (w 0x1a612680688207 0x1cea03cc0790e75 0x1fc39d417d9862 0x3e007872e80ff))))) (q (q (q (q (w 0x2120bfc5c302f1 0x15c4cd818b8b86 0x6342e180aa831b 0x1d2402b800f1336) (w 0x15dc01b400f8032 0x6fc1da40378e8a 0x2360ed808c831b 0x6e42b6806709ad)) (q (w 0x28416785b280cf 0x170c1e882e10ab2 0x63e245821a8143 0x14f43fd83bb088d) (w 0x64666286b10d12 0x15ac256853d1a59 0x6460c883430b0a 0x320cbc3770ea9))) (q (q (w 0x14c11a419d801e 0x67421f8b1b1266 0xc5428385a908fa 0x284007817f02d6) (w 0x2863bc85c31336 0x1ca439681910e61 0x43c02f800282d7 0x3c050816b0056)) (q (w 0x5fc4cd85c30eb2 0x3c3b3405f8072 0xbc397819d0143 0x1e22087c7790eb2) (w 0x1c434d416b80be 0x2a6c1dc84b91aae 0x2fe45c881450056 0x674681872f0826)))) (q (q (q (w 0x1a2437988750ff6 0x5ac50a86830d0e 0x17c3ac85c304d2 0x1de43c1810f0142) (w 0x63c422405f8072 0x14dc110870080e3 0x16c341879901e2 0x170c02f80850606)) (q (w 0x2843ac817f1336 0x5ae3ac802f0e5e 0x11a448b80c71705 0x5ac5c3842b07fe) (w 0x214245800309f6 0x170c170899b005e 0x16a017c05f0eb2 0x4943cc81bf0d06))) (q (q (w 0x86c00780f11a46 0x284181800309fa 0x170c3ac80850916 0x1cbc02f802f1336) (w 0x2214354877080b7 0x14942ee859d0f12 0xe143438875013e 0xb443b383030f06)) (q (w 0x102c0dc81b50792 0x214001895509fa 0x16c4cd802b0436 0x1d642e1800f005e) (w 0xc52015c03900be 0xbe0158ca30b86 0x327c2a38a0b01a5 0x184230405b828e)))))) (q (q (q (q (q (w 0xb84017805b06d2 0x114a017c99b0056 0x66c3a9405f836a 0x43a030c02b001e) (w 0x166414d409f8072 0x65a063c1f31a8a 0x31c23e8a0b00ea 0x7cc00682610e4e)) (q (w 0x3c0cd87610eae 0x27c086836900c2 0x266c170802f0056 0x265c4aa40618072) (w 0xbc2e184830842 0xae030802b1336 0xda406d402f8e92 0x282c10a83a080c3))) (q (q (w 0xf844c7405980b2 0x1d1a03ac0f9071a 0x3c3a18725001a 0x234203400d8056) (w 0x14c4034408d84a6 0x3c00d81e880d3 0x1382006c72f001a 0x11ec3c1847d0746)) (q (w 0x1fc165807b08ee 0x342ca80fd01aa 0xe5404082128037 0x3f445880d5020a) (w 0xda400d802f001a 0x3f406a85048037 0x27c065874e813f 0x3400d802b0e8e)))) (q (q (q (w 0x12a4222826e8037 0x31e2f484c9158a 0x113c1f385f7097d 0x13cc2b1823d029a) (w 0x1c140e6884d09ea 0x14145b081db0132 0x1b040c08495001e 0x1f5403d841b0db2)) (q (w 0x3425580fd0c36 0x6c01780a104d2 0x18544de884c8197 0x240908b5505a2) (w 0xda468185250196 0x1ec20d86d9018e 0x9a4007861b0faa 0x6c0508a070956))) (q (q (w 0xbc00680fd195a 0x2e4425a871a818f 0x1ec3fd87d50246 0xc043e287ed0d12) (w 0x185c14882a505f2 0x76c28885190546 0x3f4282800b0166 0x11f426940cb8956)) (q (w 0x27ac06b830108ee 0x137450440d381fa 0x106c35286c101b7 0x104c06987d500f6) (w 0x32e13480fd0196 0x2e42069c41b1495 0xb4466286890ff6 0x34a082c00f10ee))))) (q (q (q (q (w 0x48c1d187d500f6 0x14fc00580b30132 0x31c06581050242 0x32b405082690956) (w 0x34017801b01fa 0x26429380d28037 0x1de400d8782818f 0x25c04a800a8037)) (q (w 0x1fe07e817b00fe 0x3400d8095805e 0x16041ec861a8197 0xf743c3410f83ca) (w 0x32c05081258826 0x43e07e810e828f 0x1e2404d8a9b0ee1 0xcb4041841b0d82))) (q (q (w 0x104c0c881050a7e 0x9a401780fd021e 0x3400781470142 0x1de43c1801b0196) (w 0x6e0a5800a801b 0x7e007801f0e5d 0xbc03f88b100c1 0x49c23d4061803e)) (q (w 0x3fc15c84ef0832 0xbc04dc1b901fa 0x32e006801f195a 0x213433a81db19b5) (w 0x68c08980830d06 0x1c6c3828771068e 0x147a082c26901ff 0xf645d782ff0702)))) (q (q (q (w 0xa345358027004a 0x4840da877d020e 0x3408780fd020a 0x32b43ac80cb020b) (w 0x7c030802f0142 0x10744aa40618f06 0x32e50380211192 0x98443381350ded)) (q (w 0x3ac07b809102fa 0x20429283a3122e 0x1ec1b483950272 0x7bc67283010206) (w 0x22c400680610916 0x20601781e901aa 0x2e1c1ff842b08d1 0x13bc27b895501ca))) (q (q (w 0x5d40c6848b0006 0x34017808100c2 0x17408487008123 0x1e64379872f03d2) (w 0x1d641a4815d0d06 0x122c00185490f12 0x5e4030817503d2 0x244006802f0102)) (q (w 0x1a0c3cc849280bb 0x10ec2a082d1198a 0x3ac4aa8b87083a 0x122c00780cb1192) (w 0x1740068061031a 0x1e64116872e8103 0x1c6a048ccc50d06 0x2043ac8091068e)))))))) (q (q (q (q (q (q (w 0x634050836900d2 0x206006806100ba 0x195c08a83a512f9 0xd401985290d86) (w 0x1b4405480311622 0x1bfc20b81950c62 0xc600787530e52 0x122c14380a509f9)) (q (w 0x1f1446685648067 0x1c1201ac6830da2 0x152401a872f032a 0xc401981c50026) (w 0x122c04083c9161e 0x17403085c7001e 0x9443974013801a 0x2554134840b006a))) (q (q (w 0x2142e280030142 0x1842e3802b0916 0x1e0c009800d00ba 0x32404f87488027) (w 0x34030848b0056 0xdc3a040318026 0x3d40a481590e22 0x1cc0c6806701fa)) (q (w 0x53a01ac02b0202 0xda443a811703a6 0x1c4413881a30d0e 0x3c3a187410df6) (w 0xb2c48b40378056 0x6d401b80fd01aa 0x4c01880350066 0xc600680610916)))) (q (q (q (w 0x6e405788c909f9 0x21d40e9808c806b 0x1a0c34387ab0de6 0x1c4420b80830346) (w 0x3c3a187410df6 0x144454540378056 0x84282843b07f6 0x3f4005891708f2)) (q (w 0xf2401981b5006e 0x27f400780c9006a 0x4c00680610916 0x9a44ca40218062) (w 0x148407e85250e86 0xa1c27e83e90816 0xac00781b900ce 0x34030848b0026))) (q (q (w 0x2743ea40358062 0x245c06c800901ae 0xcc0da803701fa 0xc401080350792) (w 0x184007848b13fa 0x1d22010c013001a 0x33c0a480551366 0x40403980930582)) (q (w 0x56a018c02b0d32 0x1d9c215840b04d2 0x6e40078cf30a02 0x184009818d0062) (w 0x184245800d0042 0x4143ac400d801a 0x8404a802f0142 0xe43c18013001a))))) (q (q (q (q (w 0xa8429f81ac801b 0x4e0158749001e 0x14ac01580790e91 0x3c0434021801a) (w 0x54a015c0a10056 0x1040b840318a56 0x245c23980eb0746 0x2554053840b17c2)) (q (w 0xc4010803f0916 0x3400f802b005e 0x108424580ee806b 0x7c01580350906) (w 0xe22015c72f001a 0xac0c4811108a6 0x7e006800f003e 0x20c133841501a5))) (q (q (w 0x340da80ac8057 0x846564035803e 0x5046998a428043 0x11c0ec83bf1a2a) (w 0x281c0f381870e12 0x2c28281230a56 0x48400680b501fa 0xbc656800d00be)) (q (w 0xbc2558021003e 0x2404e4037803e 0x3c0e68107030a 0x122c053403f81fa) (w 0x762018c031122e 0x1f402185430512 0x3429580fd0e12 0x10600f8cad005e)))) (q (q (q (w 0x3f40208031007d 0x32b400f802f0956 0x860108037001a 0x6c04b80b902e5) (w 0x3465180e90016 0x14d200dc01f01fa 0xc600685570042 0x6e010817b0035)) (q (w 0x38a01bc02100fd 0x8400783150062 0xd401fc00d0aae 0x7c01b802e806b) (w 0x1d644e880fe806f 0xfc29a809b01fa 0x155c01080350142 0xdc00f802f001a))) (q (q (w 0x4400640358072 0x6c01740378042 0x1d4218401b803e 0xea01fc01f005e) (w 0x2c2dd83ab03e2 0xdc40b381770246 0x9041df814101ce 0xc0f982df01a2)) (q (w 0xdc007824501fa 0x3401a80210556 0x7c00d8121007e 0x1e2200dc031005e) (w 0xc400d8037027e 0x7c00780130142 0x1142007c00d006a 0x7e40ec8a6d0786)))))) (q (q (q (q (q (w 0xbc00782ab11f6 0x360068021006a 0x29fc006400f8646 0x6e1aa800c8027) (w 0x3200fc35f0019 0x4dc00640218276 0xc6099800c805f 0x3201ac1290019)) (q (w 0x17ac0064037867e 0xfe19c800c8077 0x47a020c00f0439 0x17c40064055801e) (w 0x17e17a800c80bb 0x32030c2b70019 0xd5c006406380c6 0x1ce15a800c80cf))) (q (q (w 0x3203ac32f0019 0xd8400640798446 0x1fe420800c80fb 0x32040c44b0019) (w 0x278400640838a76 0x246590800c810f 0x32049cbab0019 0x2b9400640959446)) (q (w 0x26e61f800c812f 0x3204fcc4f0019 0x15a400640a1989a 0x2a624d800c814b) (w 0x32051c0a30019 0x46400640ad87b6 0x2d608d800c815f 0x32064c49f0019)))) (q (q (q (w 0x311400640cb8b4e 0x346098800c819f 0x3206bc5890019 0x4b400640e3823a) (w 0x39e095800c81cb 0x32074c2f70019 0x80c006404b8096 0x3fe125800c81df)) (q (w 0x32080c5d10019 0xa40064105827a 0x4260b1800c8053 0x32087c2110019) (w 0x584006411388ce 0x45e0ea800c822b 0x3208cc1690019 0x3c199411b879e))) (q (q (w 0xb6016800c801f 0x3208ec4e70019 0x1474006411f9036 0x3611f800c8243) (w 0x2c618b80b101d1 0x3740ec831101d1 0x11da031c0b100c6 0x19c04840dd81b2)) (q (w 0x37c0cc809a8123 0x30c05c811e81bf 0x39a05cc0df020a 0xca407340df995a) (w 0x57c06e81ca81cf 0x43c05c80750482 0x176c00c811505fe 0xda41ca80cf0c2e))))) (q (w 0x40c03180cb0186 0x37c06a80e90622 0xfa03ac0e71162 0x2c403a804b0152) (w 0x3a4188810300c6 0x39c45880df01aa 0x97 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,14832844914),(6,100616723734642),(7,163834547757066),(8,16980516978),(9,2072814),(12,1581239),(13,12953559221),(14,136901480063123),(15,16980091061),(16,14698143899),(20,139103321907373),(21,453131392675668367217982177297),(22,1302574),(23,10671579275),(24,10671579283),(25,9187559536323722346611),(26,10537361555),(27,137451571331226),(28,33),(29,2072827),(31,103366039781530),(32,163830185680906),(33,76171514199736823418372211),(36,222653185187850),(37,1080950782524866606),(38,9224493548624403824754),(41,139104932814962),(42,10404368996933625331722),(43,1835201),(44,76171514199750018027642995),(45,9335174030110567612463),(46,2056411),(47,2056306),(48,12282388594),(49,1121496924005982254),(50,1581110),(51,12953559213),(52,136904365908015),(53,7969885252634908082290),(55,136903896146034),(56,9335065916778522492992),(57,12282388627),(59,119856365101171),(60,11611234443),(62,12684992669),(63,10671579270),(64,100616455241842),(65,1974386),(66,136904298946674),(67,138001998069906),(70,827035228701822136277371576334),(72,58337386221991740048621714),(73,120960977617053),(74,100616455241875),(75,10738720915),(76,131956428898385),(77,100617327837352),(78,648596970684858415),(79,824258249020907674),(80,9224196289056348545178),(81,12349530259),(82,101167352037490),(83,9298280541962477658227),(84,12684951709),(85,9187491978483235807346),(86,120960977576075),(87,1125997773713391663),(88,136901479964718),(89,981893580485443699),(90,693630217910894639),(92,8781474436235255750702),(94,292766964819288095),(96,132503030833198),(97,1071953479747289134),(98,94569476735023),(99,326708294340035285574784123483874549686304),(100,2072817),(101,100616723710066),(102,544757698139379671103834374284),(103,1949915),(104,986388935117963421),(105,3712052363661140530888086766485518),(106,12282290222),(107,1139511322314268811),(108,72543851193611646823170163),(109,7140235172492114225711350326886432),(111,2031662),(112,1080969475564634159),(113,1126003272882421807),(114,16711606441),(115,1490990),(116,136901547188390),(118,8855234387083904811055),(119,100615649935474),(127,8707709976289488240779),(128,9224191785455781560435),(129,8781483443983997845550),(131,6752228994339048570927),(132,139101174382746),(134,9298280541963148509231),(136,105563720744993),(137,100615985389682),(138,100615381475374),(139,136902151151776),(140,1139516820543602735),(141,7121289988149288845463),(142,123705729720470),(144,2056419),(146,9150094020648506875936),(151,1121527713351794855),(162,1585335794821341216),(168,15054128499941815451680),(170,15100780689),(171,871547570167731786305159626784),(178,9187460449434399039545),(182,972856693946925103),(197,136904298946615),(201,120410684883144),(232,1819489987075645487),(242,14698569842),(244,1499200),(249,136905372336242),(254,130868618266211813188427790),(279,747804641768571413518958575622),(283,1504246260704862239),(291,1139547609687761010),(309,4169175852932669816849),(310,16644579443),(314,911160140858078901958682738732),(330,19647110820264355939172366),(337,1121523863920238773),(351,819754100241612915),(389,1121515067424448672),(404,1491059),(408,1080950779504091151),(416,136352327688256),(429,1139547610761871474),(436,1859699),(444,14508844018487257410486286),(452,123158188507169),(455,123617277034374627714138143),(458,127558516924462),(468,4169256924873861890079),(479,136905372598445),(480,128107802738802),(484,1080969473349263407),(504,139104933027954),(513,55918980662457585532928014),(525,1072111387911702669827462397966),(530,1504334223447212046),(533,136905641074802),(535,120410080493682),(542,9298280537014675341427),(550,131945757810735),(552,132506319249577),(595,120960977158258),(622,1585386373430124576),(626,76473708689116182483255411),(628,1121496924475957398),(629,1013430876934512797),(656,9298280537015010918515),(676,1121528263375716433),(677,1085495067303846033),(695,2031809),(696,1135044008248418419),(701,1139547610493157490),(702,9335178535360402260172),(705,1135041810835865715),(711,34155991687204313848209440),(714,16644489331),(722,127556637737075),(725,1121515067424546930),(729,9335178538109181067445),(731,136349106462736),(732,9298280537012527595635),(733,828762947421618314),(771,2398324453953180532767),(783,981871590655615111),(784,222652312666118),(786,224853617901608),(790,1121502422705283248),(791,34154552733070276901994527),(799,3318043),(812,3186983),(814,164380478373928),(819,136905372745894),(821,3481903),(823,34155991687194967395319822),(837,3547457),(848,3481935),(852,138548934844507),(881,34156139261156903793066016),(889,3383631),(900,1121523862846480534),(935,136354475171936),(965,136355548913776),(970,103916131229846),(972,3383583),(981,3383599),(991,3547423),(994,11806425149669892284448),(1002,100615985512590),(1008,1126020867820241035),(1009,1364608281359892494),(1014,34154552733070276633559054),(1017,2398328957001978265617),(1019,19647258394216945615552526),(1021,3514721),(1040,3547439),(1059,136354475720800),(1075,19647110820264355939139598),(1086,19647110820272602746191886),(1105,1013416029702013078),(1112,1957934),(1121,136352328261805),(1124,123709890977992),(1129,2031798),(1133,10403111055),(1144,1013397337668722827),(1149,2048241),(1156,1126020317460406426),(1163,136904298872982),(1166,11806479192865420607517),(1178,1842040971433844776),(1194,136904298954960),(1229,2031671),(1239,34155991687204313848217632),(1253,1288112509710237727),(1270,14020088509750865256508),(1278,14496817287),(1286,14497013895),(1321,1121530463204868153),(1327,121510599155912),(1333,14496686215),(1348,1130540411842740422),(1350,136903694753961),(1361,1747432393037717551),(1362,1824007878944710662),(1379,1657454962584191024),(1381,9298023808193931870364),(1390,87421308977286),(1415,86871082655759),(1456,87420973490319),(1458,109412078534791),(1471,1121502421899878560),(1495,131957033476281),(1509,131955691233424),(1525,37783211921949165929889821),(1532,1585329197751664672),(1594,101167352037511),(1595,136350045986846),(1622,2031731),(1625,132506722255014),(1636,1771099121151472033814),(1648,1013416029702013070),(1674,136905372442797),(1681,1288055334098952214),(1692,34155733486830477442932768),(1697,136351656935452),(1699,792357796324418850233786949664),(1704,100616522317962),(1707,138553095626845),(1721,9335178535360402038965),(1722,138555109589116),(1744,9298239962829606887517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546959 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7144d780330131 0x219c07582ff0172 0x149402581110e5e 0x640658369072a) (w 0x98403d830103d2 0xc4408180630186 0x22c406a80df01d2 0x2a019c0e70f06)) (q (w 0x34068803500ee 0xcc02780630162 0x3a418888b10206 0x3607380d501be) (w 0x236c08a80cf0285 0x40c019804f001a 0x35406f80e90622 0x762006c8b101ce))) (q (q (w 0x18c061800d0182 0x2c407483110206 0x22c406f80e701aa 0x160c2ef400d805a) (w 0x8c432e800e805b 0x4641698d72801f 0x18b2019c1d70076 0x1bcc046401b8036)) (q (w 0x163c34185250f56 0x9d201ac2690f8a 0x73c020400f801e 0x1884330866503c2) (w 0x18bc3f68295008a 0x100c051404184d2 0x3a022c0f7012a 0x219c1a6834f03ee)))) (q (q (q (w 0x1b643fb8cc906f2 0x3e044826903fa 0x21f405f80150081 0x561348089052a) (w 0x11f4180812f01d1 0x1de42098bf9006a 0x3404480130d82 0x1efc4e5841a8027)) (q (w 0x3413480890026 0x1e0c656832903d2 0x1fec26e85e48027 0x94c337866d0a4a) (w 0xd418080e903b6 0x1de413480890826 0x32b4006832903d2 0x1060a8877a806b))) (q (q (w 0x2a4036843b0199 0x17e42568da10126 0x189416185a103b2 0x1e640b7810b0082) (w 0xf2407283830d06 0x643b4826504c6 0x1b040a286f1001a 0x102025c78f0ef6)) (q (w 0x1dca020c77b028a 0x189402585a113da 0x1b043788041126a 0x994131877b0f1e) (w 0x12e00680190ed2 0x15410b8001045d 0x6170849501a2 0x1dcc21280171549))))) (q (q (q (q (w 0x196435b86f30002 0x74455180410c7e 0x5bc1a68935017e 0x24741c18d4702e2) (w 0x12c34588210f7e 0x994072877b0f1e 0x600680190ed2 0x1b043df804902e1)) (q (w 0xf4183815703a2 0x3a405181f10016 0x98c13280010602 0x643b4878f001a) (w 0xe3c02040018ef6 0x3400081fd0d82 0x1e2c00c87690f1e 0xca400980350662))) (q (q (w 0x7c0ec4001801a 0xec014809b01c6 0x5e0f483288027 0x23243f080ad0325) (w 0x245a014c00b00ba 0x3c075801502ca 0xa42e3800b007a 0x114506800d0f12)) (q (w 0xda4170848b00d2 0x5c00682690112 0xca400080e50026 0x1cbc3c18cad001a) (w 0x3e00f85b28003 0xfc129810b0fc5 0x9841448239161e 0x345417982ef0086)))) (q (q (q (w 0x76c15181d90b72 0x14ac33380e51512 0xca41b488fb0192 0x4e656800d0002) (w 0x9841448b0f01a5 0xbcc1df80430816 0xe8c15185b903b2 0x3940908a891966)) (q (w 0x6439488fb0a56 0x4064800d0026 0x60098c770652 0x2009c2ef007d) (w 0xeac05940018072 0x2ca00bc00b002b 0xc403f83ab01f6 0x75c062401f8042))) (q (q (w 0xa60578101057e 0x3404e8add030d 0x113420d40358002 0x31a01ec07b01fa) (w 0x1f41d180ff158e 0x27c05081d9010e 0xf2404c86d9039a 0x144023803d01c2)) (q (w 0x7a4083800b0116 0x10607280fd0faa 0x1ec18087ed03d1 0x2543ea82f903b6) (w 0x104039878301e6 0x16945d789fc8083 0x7c42dd87d5004e 0x340208005000e)))))) (q (q (q (q (q (w 0x5a020c3290002 0x84018800101fa 0xca40208017805e 0x1654017c0390002) (w 0x10e01783408083 0x1b043bf841301b5 0x1f5401e85bf0d4a 0xbc000800d01fa)) (q (w 0xbc3c580410086 0x840188014805f 0xbc00b8040802b 0x23ea017c0390002) (w 0x16c086403d80ba 0xbc1b48041801a 0x2d9405940438b2a 0x17400380fb008b))) (q (q (w 0x40068029008f 0x12e00380050093 0x16e201ec03d005d 0x73438480a90026) (w 0x394333852b00a2 0x6043ea800b16c2 0x152c0ec401381fa 0x16404e84e90a56)) (q (w 0x4c0048073003a 0x1f5407e802f001a 0xac2db40138002 0x2cc5b083a30e9e) (w 0xfa00ec1e901fa 0x114406281d90f2a 0x2403980a31186 0x3f43ea8013003a)))) (q (q (q (w 0x3241b48001001a 0x4e0178043007a 0x4c00380f90089 0x4e0008043007a) (w 0x5200ec0c5006d 0x1042ca401581f6 0x400b80128057 0x14408040138086)) (q (w 0x4e01c8012802f 0x6401982bf0211 0x3b400d81d8805f 0x60a019c5710037) (w 0xca01bc1b716c2 0x19c0ec403380f2 0xf60c081170236 0x6c00c81d70121))) (q (q (w 0xd42ca85710066 0x3400c802f006e 0x6401580130002 0xb200dc01306d2) (w 0x2dfc185831b041a 0x60c08b8051007a 0x61c0db809c8057 0x6c00480f5012e)) (q (w 0x6e0098001001a 0x1400980190091 0x60a009c01b000e 0x1fc009401b811e) (w 0x54009402d8002 0xa2009c02d0002 0x2740c34015802e 0x10f45e58954802f))))) (q (q (q (q (w 0x5a014c48b0a42 0x2404b80f50372 0x35c0728cac8013 0x33a005c0090016) (w 0x29c01480d90a1a 0x3f4245891708f2 0x2c65687d516c2 0x400983290012)) (q (w 0x122c5354009801a 0x5e02580088017 0x61a00dc1b90035 0x72005c0f90016) (w 0xbfc27288c31596 0x11c0b680b318ea 0x47400d8007000a 0x3e40c38025004e))) (q (q (w 0x3400480170016 0x2b72002c0130002 0x228c670802311e2 0x9b2003c0130002) (w 0x8c0dd809d0056 0x228c07a80150076 0x4006801919c2 0x7c00280070026)) (q (w 0x42c07740018002 0x34691816f01d6 0x1600680890002 0x1d22003c00100a5) (w 0x2600687830752 0x7cc13086070e91 0x24469800d0002 0x2639787670712)))) (q (q (q (w 0x2e004800100e1 0x341d480110f05 0x2e00587490002 0x1c2c1a881551a85) (w 0x1e0c13081f31aea 0xea430380bd0fe6 0x3407883030b82 0x2c3b387490002)) (q (w 0x2639780390012 0x94c18081db0149 0x400682690f8a 0x4600080828017) (w 0x1e6433586830015 0x3400280890c9a 0x443c187670e5e 0x2d2002c0090072))) (q (q (w 0x2dc0bb808b011e 0x15ec10782090176 0xfd437185330a92 0x15f41a181d907fa) (w 0xc29e860f048e 0xfc4007800706b6 0x1e0c134803900be 0x34e2003c00d0002)) (q (w 0x12b452f842b14a6 0x129c1e089090742 0x840f2842f00de 0xe4000805f001a) (w 0xe46ab8d388013 0x2c18187488017 0x1c3c1800d0012 0x2600287670ef2))))))) (q (q (q (q (w 0x1d9c42380390249 0x443c18009001a 0x234c3a4818b0013 0x1dc43548bea8017) (w 0x1e242ee859d0e36 0x102c0da89af0a4a 0xc0c4aa84fd04d2 0x3424580030f06)) (q (w 0x1d9c00480070002 0x1d2401c800b000a 0x1e46980010106 0x2bc04080311aa1) (w 0x17c006811301fa 0x40038061000a 0x1c12003c057000b 0x187c08d821704d6))) (q (q (w 0x19c1d1847900d6 0x102c0ec81c3046e 0xc4aa84eb09fa 0x2143c185ab151a) (w 0x185c2ab80190916 0x34000805f000a 0x348c32686a1000e 0x1cbc3a480f1001a)) (q (w 0x12001c0050032 0x132001c0030ade 0x17c03781e51212 0x405580210002) (w 0xc003899b000a 0x403280048003 0x72 0x0)))) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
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
  intro h39 h53 h59 h76 h95 h97 h107 h111 h115 h117 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u103 := (R u39 Z1958 39)
  have u43 := (R u107 Z2170 107)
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
  have u12 := (R (R (R Z3935 u53 53) u76 76) u117 117)
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have good : Claims4 f s2546959 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u82 Z997 82),(R u39 Z1962 39),Z3211⟩,⟨(R u39 Z309 39),Z1217,(R u12 Z2241 12),Z3613⟩,⟨(R Z559 u76 76),Z1394,(R (R Z2486 u111 111) u128 128),Z3908⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1628 u31 31) u64 64),Z2944,Z4140⟩⟩,⟨⟨(R u65 Z118 65),Z1052,Z2054,Z3325⟩,⟨(R Z351 u103 103),Z1236,Z2319,Z3684⟩,⟨Z645,(R Z1446 u76 76),(R (R u115 Z2645 115) u123 123),Z3959⟩,⟨(R u12 Z790 12),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2972,(R u12 Z790 12)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1114 82),Z2096,Z3452⟩,⟨(R u1 Z421 1),(R Z1286 u81 81),Z2356,Z3764⟩,⟨Z665,(R Z1499 u95 95),Z2768,Z4034⟩,⟨Z819,(R u98 Z1828 98),(R u63 (R u59 Z3025 59) 63),Z819⟩⟩,⟨⟨(R Z272 u2 2),Z1182,(R u98 Z2158 98),Z3505⟩,⟨(R u12 Z462 12),Z1341,Z2376,Z3861⟩,⟨Z719,Z1534,(R (R Z2881 u55 55) u64 64),Z4064⟩,⟨(R (R Z941 u17 17) u51 51),(R (R (R Z1904 u97 97) u103 103) u117 117),(R (R Z3120 u123 123) u128 128),(R (R Z941 u17 17) u51 51)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1007 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3223⟩,⟨(R u39 Z320 39),Z1224,(R u107 Z2254 107),Z3618⟩,⟨(R u12 Z590 12),(R u12 Z1411 12),(R u115 Z2623 115),Z3915⟩,⟨Z777,Z1643,Z2948,(R (R Z4161 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1074 u81 81) u117 117),(R Z2058 u103 103),Z3337⟩,⟨Z378,(R Z1259 u17 17),(R Z2326 u111 111),Z3704⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),(R (R Z2671 u50 50) u51 51),Z3966⟩,⟨(R u12 Z794 12),(R u107 Z1781 107),Z2994,(R u12 Z794 12)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1121 82),Z2109,Z3462⟩,⟨(R u65 Z437 65),(R u18 Z1303 18),Z2361,Z3810⟩,⟨Z669,Z1504,Z2794,(R (R Z4045 u53 53) u117 117)⟩,⟨(R Z826 u76 76),(R u98 Z1838 98),(R u59 Z3073 59),(R Z826 u76 76)⟩⟩,⟨⟨Z281,Z1191,Z2166,Z3538⟩,⟨(R (R Z511 u66 66) u76 76),(R u59 Z1356 59),Z2380,Z3874⟩,⟨Z723,Z1539,Z2904,Z4075⟩,⟨(R u115 Z953 115),(R u34 Z1924 34),(R u127 Z3153 127),(R u115 Z953 115)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1011 82),(R u39 Z2016 39),(R Z3227 u128 128)⟩,⟨Z332,Z1228,Z2266,Z3633⟩,⟨Z625,Z1424,(R u115 Z2630 115),Z3944⟩,⟨(R u12 Z782 12),(R (R Z1654 u95 95) u128 128),Z2958,Z4165⟩⟩,⟨⟨(R u12 Z146 12),(R u18 Z1083 18),(R Z2062 u103 103),Z3392⟩,⟨Z399,Z1268,Z2331,Z3741⟩,⟨Z654,Z1482,(R u115 Z2681 115),Z3977⟩,⟨Z805,(R u34 Z1802 34),Z3003,Z805⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3467⟩,⟨(R u65 Z446 65),(R u82 Z1322 82),Z2365,Z3826⟩,⟨Z695,Z1516,(R (R Z2801 u114 114) u117 117),Z4049⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z1850,(R u59 Z3080 59),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z289,Z1202,(R u107 Z2211 107),Z3559⟩,⟨(R u12 Z518 12),Z1370,(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨(R (R Z749 u31 31) u47 47),Z1545,(R Z2910 u128 128),(R (R Z4128 u53 53) u117 117)⟩,⟨(R u115 Z963 115),(R u98 Z1938 98),(R u127 Z3166 127),(R u115 Z963 115)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1025,Z2031,Z3317⟩,⟨Z347,Z1232,(R (R Z2299 u47 47) u61 61),Z3651⟩,⟨Z632,Z1433,(R u115 Z2639 115),Z3952⟩,⟨Z786,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2962 u123 123),Z786⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R u82 Z1103 82),(R (R Z2088 u33 33) u43 43),Z3434⟩,⟨Z403,Z1277,Z2341,Z3759⟩,⟨Z659,(R Z1494 u95 95),Z2693,Z4019⟩,⟨Z812,(R u34 Z1813 34),(R Z3015 u114 114),Z812⟩⟩,⟨⟨(R u65 Z239 65),(R Z1177 u95 95),(R u98 Z2151 98),Z3495⟩,⟨(R u65 Z452 65),(R u82 Z1329 82),Z2370,Z3832⟩,⟨Z709,Z1529,(R u127 Z2841 127),(R (R Z4060 u53 53) u117 117)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z1877 u33 33) u53 53),Z3113,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R Z296 u66 66),Z1213,(R (R (R u107 Z2221 107) u111 111) u123 123),Z3595⟩,⟨Z555,(R (R Z1390 u95 95) u123 123),Z2476,Z3900⟩,⟨Z755,Z1551,(R u59 Z2916 59),(R (R Z4136 u53 53) u117 117)⟩,⟨(R u18 Z974 18),(R u98 Z1948 98),(R (R Z3200 u61 61) u64 64),(R u18 Z974 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z998 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3220⟩,⟨(R u39 Z310 39),Z1218,(R u12 Z2242 12),Z3614⟩,⟨(R u12 Z574 12),(R u12 Z1400 12),(R Z2487 u128 128),Z3909⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1629 u31 31) u64 64),Z2945,(R (R Z4158 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1057,Z2055,Z3327⟩,⟨(R Z352 u103 103),Z1247,(R Z2323 u111 111),Z3686⟩,⟨Z646,Z1447,(R (R u115 Z2646 115) u123 123),Z3960⟩,⟨Z791,Z1746,Z2977,Z791⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1115 82),(R u107 Z2102 107),Z3456⟩,⟨(R u1 Z426 1),Z1288,Z2357,Z3793⟩,⟨Z666,Z1500,(R (R Z2776 u50 50) u53 53),Z4035⟩,⟨Z823,(R u98 Z1829 98),(R u63 (R u59 Z3031 59) 63),Z823⟩⟩,⟨⟨Z275,Z1184,(R u98 Z2160 98),Z3517⟩,⟨(R u12 Z472 12),(R u59 Z1345 59),Z2377,Z3866⟩,⟨Z720,Z1535,(R (R Z2883 u55 55) u64 64),Z4069⟩,⟨Z948,Z1905,(R Z3121 u123 123),Z948⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1008 82),Z2011,(R Z3224 u128 128)⟩,⟨Z328,Z1225,(R u107 Z2255 107),Z3619⟩,⟨Z618,Z1412,(R u115 Z2624 115),Z3916⟩,⟨(R u12 Z778 12),Z1644,Z2955,Z4162⟩⟩,⟨⟨(R u65 Z129 65),Z1076,(R Z2059 u103 103),Z3339⟩,⟨Z388,Z1262,(R Z2328 u111 111),Z3733⟩,⟨Z651,Z1478,(R u115 Z2678 115),Z3971⟩,⟨(R u12 Z795 12),(R u115 (R u107 Z1792 107) 115),Z2995,(R u12 Z795 12)⟩⟩,⟨⟨(R u65 Z226 65),Z1126,(R Z2115 u97 97),Z3463⟩,⟨(R u65 Z440 65),(R u18 Z1308 18),Z2362,Z3813⟩,⟨Z670,Z1510,Z2795,Z4046⟩,⟨(R Z828 u76 76),(R u98 Z1839 98),(R u59 Z3074 59),(R Z828 u76 76)⟩⟩,⟨⟨Z282,Z1192,(R u107 Z2198 107),Z3540⟩,⟨Z512,(R u59 Z1357 59),Z2381,Z3875⟩,⟨Z724,Z1540,(R Z2906 u128 128),Z4077⟩,⟨Z960,(R u98 Z1932 98),(R u127 Z3154 127),Z960⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1012 82),(R u39 Z2019 39),(R Z3229 u128 128)⟩,⟨Z334,Z1229,(R Z2275 u76 76),Z3635⟩,⟨Z628,Z1425,(R u115 Z2632 115),Z3945⟩,⟨(R u12 Z783 12),(R (R Z1655 u95 95) u128 128),(R Z2959 u123 123),Z4166⟩⟩,⟨⟨(R u12 Z158 12),(R u18 Z1088 18),Z2064,Z3397⟩,⟨Z400,Z1271,Z2332,Z3745⟩,⟨Z656,Z1490,(R u115 Z2682 115),Z3978⟩,⟨Z806,(R u34 Z1803 34),Z3004,Z806⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3488⟩,⟨(R u65 Z447 65),(R u82 Z1323 82),Z2367,Z3829⟩,⟨Z701,Z1525,(R (R Z2802 u114 114) u117 117),Z4050⟩,⟨(R u82 Z906 82),Z1852,(R u59 Z3081 59),(R u82 Z906 82)⟩⟩,⟨⟨Z293,Z1210,(R (R (R u107 Z2217 107) u111 111) u123 123),Z3560⟩,⟨Z550,Z1375,(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨(R (R Z750 u31 31) u47 47),Z1546,(R Z2911 u128 128),Z4129⟩,⟨(R Z964 u81 81),(R u98 Z1942 98),(R Z3175 u117 117),(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1037,Z2051,Z3318⟩,⟨(R Z348 u103 103),Z1233,(R (R Z2300 u47 47) u61 61),Z3661⟩,⟨Z633,Z1438,(R (R u115 Z2641 115) u123 123),(R (R Z3956 u53 53) u117 117)⟩,⟨Z787,(R u98 Z1735 98),(R Z2964 u123 123),Z787⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),(R u82 Z1107 82),(R u107 Z2091 107),Z3439⟩,⟨Z405,Z1280,Z2343,Z3761⟩,⟨Z660,(R Z1495 u95 95),(R Z2699 u114 114),(R (R Z4029 u53 53) u117 117)⟩,⟨Z813,(R u34 Z1814 34),(R Z3016 u114 114),Z813⟩⟩,⟨⟨Z244,(R Z1179 u95 95),(R u98 Z2152 98),Z3496⟩,⟨Z455,(R u82 Z1331 82),Z2371,Z3852⟩,⟨Z713,Z1530,(R u127 (R u115 Z2850 115) 127),Z4061⟩,⟨Z917,Z1887,Z3117,Z917⟩⟩,⟨⟨Z300,Z1214,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3596⟩,⟨(R u107 Z556 107),(R Z1391 u123 123),(R (R Z2482 u111 111) u128 128),Z3901⟩,⟨Z761,Z1552,Z2922,Z4137⟩,⟨(R u18 Z981 18),(R u98 Z1949 98),(R (R Z3201 u61 61) u64 64),(R u18 Z981 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z999 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3221⟩,⟨(R u39 Z315 39),Z1222,(R u107 Z2250 107),Z3615⟩,⟨(R u12 Z575 12),(R u12 Z1404 12),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R (R Z3913 u53 53) u117 117)⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1630 u31 31) u64 64),Z2946,(R (R Z4159 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z126 65),Z1063,Z2056,Z3328⟩,⟨Z353,Z1248,(R Z2324 u111 111),Z3688⟩,⟨Z647,Z1455,Z2647,Z3964⟩,⟨Z792,(R (R (R Z1770 u33 33) u43 43) u51 51),Z2978,Z792⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1119 82),(R u107 Z2103 107),Z3458⟩,⟨Z429,(R u18 Z1299 18),Z2358,Z3794⟩,⟨Z667,Z1502,(R (R Z2778 u50 50) u53 53),Z4040⟩,⟨(R Z824 u76 76),(R u98 Z1836 98),(R u59 (R (R Z3042 u43 43) u51 51) 59),(R Z824 u76 76)⟩⟩,⟨⟨Z276,Z1187,(R u98 Z2161 98),Z3524⟩,⟨(R (R Z506 u66 66) u76 76),(R u59 Z1350 59),Z2378,Z3868⟩,⟨Z721,Z1536,(R (R Z2884 u55 55) u64 64),Z4070⟩,⟨(R u115 Z950 115),(R u34 Z1918 34),(R (R Z3122 u123 123) u128 128),(R u115 Z950 115)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1009 82),(R u39 Z2013 39),(R Z3225 u128 128)⟩,⟨Z329,Z1226,(R u107 Z2257 107),Z3620⟩,⟨Z621,(R u12 Z1413 12),(R u115 Z2626 115),Z3917⟩,⟨Z780,Z1649,Z2956,Z4163⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1077 18),(R Z2060 u103 103),Z3373⟩,⟨Z389,Z1264,Z2329,Z3735⟩,⟨Z652,Z1479,(R u115 Z2679 115),Z3972⟩,⟨(R u12 Z796 12),Z1799,Z2997,(R u12 Z796 12)⟩⟩,⟨⟨(R u65 Z227 65),Z1129,(R u34 Z2125 34),Z3464⟩,⟨(R u65 Z441 65),(R u82 Z1316 82),Z2363,Z3814⟩,⟨Z671,Z1513,Z2799,Z4047⟩,⟨(R Z829 u76 76),(R u98 Z1840 98),(R u59 Z3075 59),(R Z829 u76 76)⟩⟩,⟨⟨Z287,Z1197,(R u107 Z2200 107),Z3542⟩,⟨(R u12 Z513 12),(R u59 Z1361 59),Z2435,Z3877⟩,⟨(R (R Z747 u31 31) u47 47),Z1541,(R Z2907 u128 128),Z4078⟩,⟨(R u115 Z961 115),(R u98 Z1936 98),(R u127 Z3162 127),(R u115 Z961 115)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1021,(R u39 Z2020 39),(R u127 Z3254 127)⟩,⟨Z340,Z1230,Z2276,Z3641⟩,⟨Z630,Z1427,(R u115 Z2633 115),Z3946⟩,⟨(R u12 Z784 12),(R (R Z1656 u95 95) u128 128),(R Z2960 u123 123),Z4167⟩⟩,⟨⟨(R u12 Z159 12),(R u18 Z1094 18),Z2070,Z3399⟩,⟨Z401,Z1273,Z2333,Z3756⟩,⟨Z657,Z1492,Z2690,Z3979⟩,⟨Z807,(R u34 Z1810 34),Z3007,Z807⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3491⟩,⟨(R u65 Z449 65),(R u82 Z1325 82),Z2368,Z3830⟩,⟨Z705,Z1527,(R (R Z2804 u114 114) u117 117),Z4055⟩,⟨(R u82 Z907 82),(R u39 Z1854 39),Z3111,(R u82 Z907 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1211,(R (R u107 Z2218 107) u111 111),Z3589⟩,⟨(R u107 Z551 107),Z1381,(R (R Z2460 u47 47) u64 64),Z3896⟩,⟨Z751,Z1547,Z2912,Z4131⟩,⟨Z970,(R u98 Z1943 98),Z3177,Z970⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1048 u17 17) u53 53),Z2052,Z3319⟩,⟨(R Z349 u103 103),Z1234,Z2308,Z3663⟩,⟨Z634,(R Z1441 u76 76),(R (R u115 Z2642 115) u123 123),Z3957⟩,⟨(R u12 Z788 12),(R u98 Z1736 98),Z2965,(R u12 Z788 12)⟩⟩,⟨⟨Z194,(R u82 Z1109 82),(R u107 Z2093 107),Z3445⟩,⟨(R u1 Z408 1),(R Z1282 u81 81),Z2345,Z3762⟩,⟨Z663,(R Z1496 u95 95),Z2753,Z4030⟩,⟨Z817,(R u98 Z1826 98),(R Z3017 u114 114),Z817⟩⟩,⟨⟨Z247,(R Z1180 u95 95),(R u98 Z2154 98),Z3498⟩,⟨Z459,(R u82 Z1332 82),Z2374,Z3854⟩,⟨Z717,Z1532,Z2859,Z4062⟩,⟨Z922,(R (R (R Z1899 u97 97) u103 103) u117 117),(R (R Z3118 u123 123) u128 128),Z922⟩⟩,⟨⟨(R u39 Z307 39),Z1215,Z2223,Z3602⟩,⟨(R u107 Z557 107),(R (R Z1392 u95 95) u123 123),(R (R Z2484 u111 111) u128 128),Z3902⟩,⟨(R Z771 u95 95),Z1606,(R u59 Z2928 59),Z4138⟩,⟨(R u18 Z984 18),(R u98 Z1950 98),Z3209,(R u18 Z984 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1000 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3222⟩,⟨(R u39 Z318 39),Z1223,(R u107 Z2252 107),Z3617⟩,⟨(R u12 Z588 12),(R u12 Z1406 12),(R u115 Z2621 115),Z3914⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1631 u31 31) u64 64),Z2947,(R (R Z4160 u53 53) u117 117)⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1072 u81 81) u117 117),Z2057,Z3335⟩,⟨Z377,Z1254,(R Z2325 u111 111),Z3703⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),Z2665,Z3965⟩,⟨Z793,(R u115 (R u107 Z1780 107) 115),Z2992,Z793⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1120 82),(R u107 Z2106 107),Z3460⟩,⟨(R u65 Z434 65),(R u18 Z1302 18),Z2359,Z3800⟩,⟨Z668,Z1503,Z2793,Z4041⟩,⟨(R Z825 u76 76),(R u98 Z1837 98),Z3071,(R Z825 u76 76)⟩⟩,⟨⟨Z277,Z1190,(R u98 Z2163 98),Z3536⟩,⟨(R (R Z509 u66 66) u76 76),(R u59 Z1351 59),Z2379,Z3873⟩,⟨Z722,Z1538,Z2901,(R (R Z4074 u53 53) u117 117)⟩,⟨(R u115 Z952 115),(R u34 Z1922 34),(R u127 Z3151 127),(R u115 Z952 115)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u82 Z1010 82),(R u39 Z2014 39),(R Z3226 u128 128)⟩,⟨Z331,Z1227,Z2261,Z3632⟩,⟨Z622,Z1421,(R u115 Z2627 115),Z3940⟩,⟨Z781,(R Z1653 u95 95),Z2957,Z4164⟩⟩,⟨⟨Z139,(R u18 Z1081 18),(R Z2061 u103 103),Z3375⟩,⟨Z396,Z1265,Z2330,Z3739⟩,⟨Z653,Z1480,(R u115 Z2680 115),(R (R Z3976 u53 53) u117 117)⟩,⟨Z797,(R u34 Z1801 34),Z2998,Z797⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1151 u31 31) u55 55),(R u34 Z2128 34),Z3465⟩,⟨(R u65 Z443 65),(R u82 Z1319 82),Z2364,Z3823⟩,⟨Z694,Z1515,(R (R Z2800 u114 114) u117 117),Z4048⟩,⟨(R u18 Z890 18),(R u98 Z1841 98),(R u59 Z3079 59),(R u18 Z890 18)⟩⟩,⟨⟨Z288,Z1200,(R u107 Z2205 107),Z3543⟩,⟨(R u12 Z517 12),Z1369,(R (R Z2456 u47 47) u64 64),Z3878⟩,⟨(R (R Z748 u31 31) u47 47),Z1542,(R Z2909 u128 128),Z4124⟩,⟨(R u115 Z962 115),(R u98 Z1937 98),(R u127 Z3163 127),(R u115 Z962 115)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1023,(R u39 Z2021 39),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128)⟩,⟨Z343,Z1231,Z2285,Z3642⟩,⟨Z631,Z1429,(R u115 Z2636 115),Z3951⟩,⟨Z785,(R (R Z1657 u95 95) u128 128),(R Z2961 u123 123),Z785⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R u18 Z1095 18),Z2083,Z3405⟩,⟨Z402,Z1274,Z2339,Z3758⟩,⟨Z658,Z1493,Z2691,Z3980⟩,⟨Z811,(R u34 Z1811 34),(R Z3013 u114 114),Z811⟩⟩,⟨⟨(R u65 Z238 65),Z1167,(R u98 Z2148 98),Z3493⟩,⟨(R u65 Z450 65),(R u82 Z1328 82),Z2369,Z3831⟩,⟨Z707,Z1528,(R u127 (R u115 Z2837 115) 127),Z4056⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),Z3112,(R u82 Z910 82)⟩⟩,⟨⟨(R Z295 u66 66),Z1212,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3591⟩,⟨(R u107 Z554 107),(R (R Z1389 u95 95) u123 123),Z2474,Z3897⟩,⟨Z752,Z1548,(R u59 Z2915 59),Z4132⟩,⟨(R u18 Z972 18),(R u98 Z1944 98),Z3197,(R u18 Z972 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1051,Z2053,Z3321⟩,⟨(R Z350 u103 103),Z1235,Z2309,Z3680⟩,⟨Z643,(R Z1444 u76 76),(R (R u115 Z2644 115) u123 123),Z3958⟩,⟨(R u12 Z789 12),(R u98 Z1739 98),Z2966,(R u12 Z789 12)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1113 82),(R u107 Z2094 107),Z3447⟩,⟨(R u1 Z417 1),(R Z1285 u81 81),Z2354,Z3763⟩,⟨Z664,(R Z1497 u95 95),Z2767,Z4033⟩,⟨Z818,(R u98 Z1827 98),(R u63 (R u59 Z3019 59) 63),Z818⟩⟩,⟨⟨(R Z270 u2 2),(R Z1181 u95 95),(R u98 Z2157 98),Z3500⟩,⟨(R u12 Z460 12),Z1337,Z2375,Z3857⟩,⟨Z718,Z1533,(R (R Z2880 u55 55) u64 64),Z4063⟩,⟨Z934,(R (R (R Z1901 u97 97) u103 103) u117 117),(R (R Z3119 u123 123) u128 128),Z934⟩⟩,⟨⟨Z308,Z1216,(R u12 Z2236 12),Z3604⟩,⟨(R u107 Z558 107),(R (R Z1393 u95 95) u123 123),(R (R Z2485 u111 111) u128 128),Z3903⟩,⟨(R Z772 u111 111),(R Z1627 u31 31),Z2943,Z4139⟩,⟨(R u18 Z985 18),Z1955,Z3210,(R u18 Z985 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
