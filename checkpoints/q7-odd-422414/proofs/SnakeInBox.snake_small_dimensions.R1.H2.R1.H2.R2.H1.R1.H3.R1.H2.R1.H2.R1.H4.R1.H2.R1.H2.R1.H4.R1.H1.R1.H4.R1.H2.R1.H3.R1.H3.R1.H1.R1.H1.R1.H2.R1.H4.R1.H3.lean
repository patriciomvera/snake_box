import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1872410 : Store4 := (node (node (node (node (node (lf 548871) (lf 16443220149) (lf 66527500754985) (lf 15436333158)) (node (lf 1204243) (lf 56630151012359) (lf 68727329415221) (lf 16241868914)) (node (lf 8117288054694580748428) (lf 114363102445710) (lf 3522857) (lf 8117288054694580748428)) (node (lf 11879653513) (lf 1558296054712647706) (lf 3449251) (lf 11879653513))) (node (node (lf 11208351879) (lf 8120639529) (lf 129758144512202) (lf 14630469667)) (node (lf 954862087250813074) (lf 15638012103) (lf 1990871) (lf 138552290541646)) (node (lf 88521357631641) (lf 16174948497) (lf 3359055) (lf 88521357631641)) (node (lf 8633859947400709554314) (lf 68725718605853) (lf 12483428368) (lf 8633859947400709554314))) (node (node (lf 13624270987) (lf 846779546229620890) (lf 139104127393965) (lf 14362722390)) (node (lf 1253401) (lf 129207314800843) (lf 2072701) (lf 136354072559706)) (node (lf 1417379) (lf 14564368595) (lf 3490139) (lf 1417379)) (node (lf 96768768688294) (lf 14832771233) (lf 117657945423896) (lf 96768768688294))) (node (node (lf 96217938927759) (lf 466993) (lf 132506722107568) (lf 1876150)) (node (lf 102815008776339) (lf 15906480331) (lf 3350935) (lf 131957099724906)) (node (lf 127005338427527) (lf 972895731106496662) (lf 3539307) (lf 127005338427527)) (node (lf 102816485367955) (lf 1941733) (lf 10469810204) (lf 102816485367955)))) (node (node (node (lf 1204359) (lf 12416639155) (lf 132506789404873) (lf 16644292728)) (node (lf 10403094675) (lf 118211393151111) (lf 139104664576181) (lf 15435874371)) (node (lf 88521357615247) (lf 44535523123217) (lf 3350935) (lf 88521357615247)) (node (lf 8560118009301034123400) (lf 121510733373595) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 13356032135) (lf 101717107875993) (lf 1941613) (lf 15435874339)) (node (lf 47830433718291) (lf 15638143177) (lf 1761463) (lf 126458199326806)) (node (lf 10805829777) (lf 63227757764691) (lf 3490127) (lf 10805829777)) (node (lf 11879686315) (lf 14832853149) (lf 126453501706256) (lf 11879686315))) (node (node (lf 15944059559947) (lf 102816283967642) (lf 9298240007367613317292) (lf 15436464230)) (node (lf 119307817394327) (lf 981897982156300426) (lf 1711436585126035516) (lf 15704342629)) (node (lf 1482925) (lf 16443449557) (lf 3359079) (lf 1482925)) (node (lf 1450033) (lf 14765654176) (lf 131951596797976) (lf 1450033))) (node (node (lf 113811198697611) (lf 680003) (lf 1666395641519816786) (lf 16241836146)) (node (lf 120409073901723) (lf 15906611405) (lf 3547567) (lf 136355548954736)) (node (lf 1384489) (lf 66526426882073) (lf 3441009) (lf 1384489)) (node (lf 133603213598867) (lf 1612345848116297798) (lf 133051376877596) (lf 133603213598867)))) (node (node (node (lf 1335443) (lf 100617327796375) (lf 9150666052579048063144) (lf 1490979)) (node (lf 12013756563) (lf 1035941177416278150) (lf 9298276040563618513076) (lf 119860592590926)) (node (lf 87971601793166) (lf 14027448521) (lf 3522881) (lf 87971601793166)) (node (lf 102815948431499) (lf 120960977617050) (lf 3416479) (lf 102815948431499))) (node (node (lf 22541666230281) (lf 136901614182553) (lf 59930564993069) (lf 16107462768)) (node (lf 100615985504407) (lf 50033081294923) (lf 1693419988130267224) (lf 136353804124246)) (node (lf 352291) (lf 120410819158163) (lf 3424599) (lf 352291)) (node (lf 15906250925) (lf 14832803997) (lf 85772107743256) (lf 15906250925))) (node (node (lf 918828891648401546) (lf 8389107741) (lf 1657386792527724592) (lf 16644423800)) (node (lf 1269787) (lf 5436448843) (lf 139104597410012) (lf 16242221170)) (node (lf 1368103) (lf 1761367) (lf 3506535) (lf 1368103)) (node (lf 132503030849709) (lf 1053968771944571042) (lf 10940022812) (lf 132503030849709))) (node (node (lf 113811198828687) (lf 1745097) (lf 16443662547) (lf 13825949774)) (node (lf 8043618171440365453450) (lf 1504246261309063182) (lf 3522841) (lf 8043618171440365453450)) (node (lf 7046832169) (lf 16711885013) (lf 3391859) (lf 7046832169)) (node (lf 4094107701) (lf 15638257863) (lf 1491102) (lf 4094107701)))) (node (node (node (lf 4765048839) (lf 828762948696850582) (lf 1630362445917470762) (lf 1335363)) (node (lf 1220629) (lf 5973352521) (lf 2040039) (lf 128656685744206)) (node (lf 18143888220177) (lf 16174948557) (lf 3260741) (lf 18143888220177)) (node (lf 129204361715851) (lf 68725718605909) (lf 10604380176) (lf 129204361715851))) (node (node (lf 5033287691) (lf 103916399648939) (lf 139104127639757) (lf 1491118)) (node (lf 100615985488007) (lf 58829174300683) (lf 16712114409) (lf 126458467762266)) (node (lf 1400995) (lf 981902380739747986) (lf 3359067) (lf 1400995)) (node (lf 97318524510351) (lf 139103053717661) (lf 12215058456) (lf 97318524510351))) (node (node (lf 87420906365067) (lf 139100906021037) (lf 132506789224625) (lf 13825917006)) (node (lf 87421711769739) (lf 7315529805) (lf 3162371) (lf 131956831289446)) (node (lf 127005338443943) (lf 1540278906820018198) (lf 3391851) (lf 127005338443943)) (node (lf 1080961228892078224) (lf 860261) (lf 10469531676) (lf 1080961228892078224))) (node (node (lf 44533509398537) (lf 125358554317000) (lf 2007157) (lf 1876154)) (node (lf 85837127663781805736280084) (lf 114912858300559) (lf 3195173) (lf 85837127663781805736280084)) (node (lf 11879653543) (lf 16711884953) (lf 3539315) (lf 11879653543)) (node (lf 12685090997) (lf 1044962122311188646) (lf 14362591318) (lf 12685090997))))) (node (node (node (node (lf 548883) (lf 9002857885867424759956) (lf 108807456308923179341512744) (lf 15704768618)) (node (lf 3422740499) (lf 118211393167559) (lf 112434676543674628493180980) (lf 16644522104)) (node (lf 8117414157133615939732) (lf 113813011087502) (lf 3162419) (lf 8117414157133615939732)) (node (lf 15637815465) (lf 1558296054712582170) (lf 3473785) (lf 15637815465))) (node (node (lf 13355835527) (lf 8120639513) (lf 129758144512170) (lf 14631067738)) (node (lf 954862087519248530) (lf 14564335817) (lf 1990839) (lf 119861129461846)) (node (lf 10805829789) (lf 8855378520966094717072) (lf 3408207) (lf 10805829789)) (node (lf 8633913990596238000266) (lf 14832853205) (lf 113259361976336) (lf 8633913990596238000266))) (node (node (lf 11476885643) (lf 103366643826858) (lf 9298240007368016167084) (lf 14631157850)) (node (lf 84628054252200188107210772) (lf 120410416439435) (lf 1711436585663037532) (lf 138553095848026)) (node (lf 1417385) (lf 14832804051) (lf 3539291) (lf 1417385)) (node (lf 96768768688270) (lf 14564335777) (lf 119856968712216) (lf 96768768688270))) (node (node (lf 113811198713999) (lf 1441184869865881632) (lf 1085497268139327664) (lf 15436529766)) (node (lf 120407194820755) (lf 14832771277) (lf 3449251) (lf 133056611369066)) (node (lf 6715398561535624495238) (lf 1777753) (lf 3285391) (lf 6715398561535624495238)) (node (lf 133603213615283) (lf 2007269) (lf 126454307012636) (lf 133603213615283)))) (node (node (node (lf 1335431) (lf 101717107859607) (lf 136905372803273) (lf 16912728188)) (node (lf 10403111059) (lf 127007486173319) (lf 139104933028053) (lf 15704342595)) (node (lf 88521357582479) (lf 62127843434513) (lf 3375425) (lf 88521357582479)) (node (lf 1400875) (lf 120410684874907) (lf 3219847) (lf 1400875))) (node (node (lf 7305658333200028598407) (lf 136901614297257) (lf 68727060930667) (lf 15436374118)) (node (lf 87421443301523) (lf 14564270217) (lf 1117025763931635894) (lf 128657222615126)) (node (lf 725166411895472272) (lf 63228026216531) (lf 3539279) (lf 725166411895472272)) (node (lf 12684992683) (lf 139103053766869) (lf 128652524994576) (lf 12684992683))) (node (node (lf 24740957888523) (lf 1548349) (lf 1974385) (lf 15704899690)) (node (lf 7969714099905612644488) (lf 1053955576194228362) (lf 139104664527069) (lf 15705350250)) (node (lf 1876141) (lf 14564368533) (lf 3408231) (lf 1876141)) (node (lf 3288702993) (lf 14497218720) (lf 133051108442136) (lf 3288702993))) (node (node (lf 96217938911367) (lf 811075) (lf 1666395641519816754) (lf 16644489336)) (node (lf 120409073868947) (lf 8707854109071898132620) (lf 3383707) (lf 138554572243056)) (node (lf 3825541159) (lf 14564384981) (lf 3457393) (lf 3825541159)) (node (lf 8929043885775664726162) (lf 1612345848116297766) (lf 1294371) (lf 8929043885775664726162)))) (node (node (node (lf 89070240874630) (lf 12282388647) (lf 9150634525732254580904) (lf 1491107)) (node (lf 14161240211) (lf 1035945575462789254) (lf 9150688575524852891828) (lf 13825253454)) (node (lf 87971601760398) (lf 132505178595529) (lf 3547567) (lf 87971601760398)) (node (lf 129205167038635) (lf 120960977551514) (lf 3441021) (lf 129205167038635))) (node (node (lf 40133852274697) (lf 1116994424628740248) (lf 139104396091627) (lf 16241680498)) (node (lf 100615582834823) (lf 58829174317131) (lf 1693419988130267192) (lf 138552827412566)) (node (lf 417827) (lf 120410953375891) (lf 3473751) (lf 417827)) (node (lf 12684992653) (lf 16980353229) (lf 10604445720) (lf 12684992653))) (node (node (lf 1171471) (lf 103916399665309) (lf 1657386792259289136) (lf 16912859260)) (node (lf 50029725442067) (lf 6241755211) (lf 139104597409980) (lf 16644874360)) (node (lf 1324080283297005574) (lf 1540279456911474758) (lf 3211625) (lf 1324080283297005574)) (node (lf 97318524493969) (lf 1089997568963535010) (lf 11678220316) (lf 97318524493969))) (node (node (lf 7600842263877932630150) (lf 1745101) (lf 16309313715) (lf 14362820694)) (node (lf 1286173) (lf 1504246261309030414) (lf 3375389) (lf 1286173)) (node (lf 7046897705) (lf 14564368537) (lf 3424627) (lf 7046897705)) (node (lf 12416622771) (lf 15638257831) (lf 1523870) (lf 12416622771)))) (node (node (node (lf 9597689991) (lf 1515577) (lf 1630362445917274154) (lf 13825064995)) (node (lf 15944596496403) (lf 7047028745) (lf 2040023) (lf 131955220676686)) (node (lf 2214830105) (lf 14027432081) (lf 3293509) (lf 2214830105)) (node (lf 129205167022219) (lf 51133398294557) (lf 10939924496) (lf 129205167022219))) (node (node (lf 9597722763) (lf 103916399648923) (lf 139104127639725) (lf 1523886)) (node (lf 118208171532423) (lf 99740291233316286277107722) (lf 16712114393) (lf 128657491050586)) (node (lf 1466531) (lf 1089988771796639890) (lf 3391835) (lf 1466531)) (node (lf 97318524477583) (lf 139103053652125) (lf 12483493912) (lf 97318524477583))) (node (node (lf 96216999387275) (lf 139100906021021) (lf 132506990739664) (lf 14362787926)) (node (lf 102815008792731) (lf 100344827939109294114947084) (lf 3195139) (lf 133056342933606)) (node (lf 100616656707719) (lf 14564384979) (lf 3441003) (lf 100616656707719)) (node (lf 1466419) (lf 958565) (lf 113260167282716) (lf 1466419))) (node (node (lf 82208726765350394861289480) (lf 1630279) (lf 68727597867123) (lf 15436562534)) (node (lf 85837127663781805736280076) (lf 113813078204559) (lf 3309861) (lf 85837127663781805736280076)) (node (lf 12416524455) (lf 9150562459341049888920) (lf 3342709) (lf 12416524455)) (node (lf 12416622741) (lf 1908841) (lf 14631026778) (lf 12416622741))))) (node (node (node (node (lf 9518817198302440800262) (lf 101717107957927) (lf 108807751488355205353373736) (lf 16107421808)) (node (lf 5570453523) (lf 127007486189767) (lf 139104933028083) (lf 16912957564)) (node (lf 8117414157133615939724) (lf 1712209) (lf 3195187) (lf 8117414157133615939724)) (node (lf 12416524425) (lf 1558295504352788506) (lf 3506553) (lf 12416524425))) (node (node (lf 11208417415) (lf 101717107974297) (lf 129758144315562) (lf 1335397)) (node (lf 954862087519273109) (lf 15638077641) (lf 1892567) (lf 14362124374)) (node (lf 88521357598865) (lf 1728595) (lf 3440975) (lf 88521357598865)) (node (lf 7315234859) (lf 14832853197) (lf 117657408552976) (lf 7315234859))) (node (node (lf 13624369291) (lf 103366643826842) (lf 8855504637150434525356) (lf 1425509)) (node (lf 84628054252200188107210760) (lf 129206509461643) (lf 1711436585663037500) (lf 15435874405)) (node (lf 1482921) (lf 16443416787) (lf 3318163) (lf 1482921)) (node (lf 96768768655502) (lf 14765719760) (lf 126454038577176) (lf 96768768655502))) (node (node (lf 96217938911371) (lf 581699) (lf 1990771) (lf 15704965226)) (node (lf 102815008776331) (lf 15906513101) (lf 3482023) (lf 136355146301546)) (node (lf 8486285992611741450374) (lf 66526426882121) (lf 3375473) (lf 8486285992611741450374)) (node (lf 102816619585683) (lf 1892455) (lf 128653330300956) (lf 102816619585683)))) (node (node (node (lf 1204363) (lf 12416639143) (lf 136905372803241) (lf 1425443)) (node (lf 12013723795) (lf 1035945575865450695) (lf 139104933028021) (lf 16643981379)) (node (lf 87421577519247) (lf 14027448525) (lf 3408193) (lf 87421577519247)) (node (lf 102816082665643) (lf 120960977617098) (lf 3375485) (lf 102816082665643))) (node (node (lf 1122313) (lf 136901614297241) (lf 62129722712109) (lf 15704342563)) (node (lf 100615582834835) (lf 8560262142083443769480) (lf 2039929) (lf 131955757547606)) (node (lf 1335331) (lf 50033618214931) (lf 3359063) (lf 1335331)) (node (lf 15906218155) (lf 139103053766861) (lf 133050571571216) (lf 15906218155))) (node (node (lf 24740957921293) (lf 4094074909) (lf 1657386792527921232) (lf 16107552880)) (node (lf 7969822190145161576596) (lf 1053962173263995018) (lf 139104664395965) (lf 16108003440)) (node (lf 1876149) (lf 16443482325) (lf 3424615) (lf 1876149)) (node (lf 3288670225) (lf 1859683) (lf 10604478492) (lf 3288670225))) (node (node (lf 113810124955783) (lf 11953940565911115726914) (lf 1666395641519685682) (lf 16912924796)) (node (lf 120409073868939) (lf 1695823) (lf 3522833) (lf 136355683172466)) (node (lf 7046766631) (lf 14564384969) (lf 3482023) (lf 7046766631)) (node (lf 1482805) (lf 1612345848116068390) (lf 1335454) (lf 1482805)))) (node (node (node (lf 1105927) (lf 12282388631) (lf 1925227) (lf 1523747)) (node (lf 14161436819) (lf 1035945575865442438) (lf 9298276040562678857908) (lf 15369617486)) (node (lf 87421510402190) (lf 16174948559) (lf 3178821) (lf 87421510402190)) (node (lf 102816082649227) (lf 120410617757850) (lf 3383707) (lf 102816082649227))) (node (node (lf 900812294652559497) (lf 1116994424628641944) (lf 132507057873101) (lf 16644333688)) (node (lf 100615985488019) (lf 58829979639883) (lf 1693419988130136120) (lf 14630559834)) (node (lf 811043) (lf 133605361344659) (lf 3490135) (lf 811043)) (node (lf 15906349229) (lf 14832738461) (lf 10939990040) (lf 15906349229))) (node (node (lf 43431850270731) (lf 139100906021045) (lf 132507057856689) (lf 1523894)) (node (lf 50029725442059) (lf 7315497035) (lf 139104597278908) (lf 16913309820)) (node (lf 100617059377319) (lf 1540279456911474710) (lf 3309929) (lf 100617059377319)) (node (lf 132503030849705) (lf 1089999767986790562) (lf 12215091228) (lf 132503030849705))) (node (node (lf 44531361898505) (lf 1876173) (lf 16309182643) (lf 14631256154)) (node (lf 51129237069845) (lf 1504245711217672206) (lf 3522845) (lf 51129237069845)) (node (lf 7046766601) (lf 16711885001) (lf 3473779) (lf 7046766601)) (node (lf 12685058227) (lf 15504007335) (lf 1294403) (lf 12685058227)))) (node (node (node (lf 11208302727) (lf 8120639541) (lf 1630361895557480490) (lf 13825761358)) (node (lf 29139004497941) (lf 14027399367) (lf 2039991) (lf 133054732320846)) (node (lf 2214830097) (lf 16174948553) (lf 3342667) (lf 2214830097)) (node (lf 6862972516324592599178) (lf 68725718605901) (lf 11678122000) (lf 6862972516324592599178))) (node (node (lf 10403045515) (lf 103916399583387) (lf 139104396091597) (lf 1425475)) (node (lf 118209782210711) (lf 129206509478091) (lf 16712016089) (lf 131956025983066)) (node (lf 1859747) (lf 1744981) (lf 3440987) (lf 1859747)) (node (lf 96218744414351) (lf 9298154428528259072156) (lf 10201096216) (lf 96218744414351))) (node (node (lf 87420906365063) (lf 851282596235411612) (lf 132506990739632) (lf 14631223386)) (node (lf 102814874558611) (lf 14027432139) (lf 3260675) (lf 136354877866086)) (node (lf 100617059360903) (lf 14564384967) (lf 3457387) (lf 100617059360903)) (node (lf 1378130076700524562) (lf 1876195) (lf 117658213859356) (lf 1378130076700524562))) (node (node (lf 82209907356971112272592904) (lf 56630687899719) (lf 66528306159701) (lf 15704997994)) (node (lf 121506840682651) (lf 114363102478534) (lf 3326245) (lf 121506840682651)) (node (lf 15637749927) (lf 1794139) (lf 3375481) (lf 15637749927)) (node (lf 16443187381) (lf 66528037642343) (lf 1294437) (lf 16443187381))))) (node (node (node (node (lf 1138823) (lf 101717107957911) (lf 136905372803303) (lf 16241639538)) (node (lf 10134659219) (lf 113812943986823) (lf 139104664576213) (lf 14362001475)) (node (lf 88521357615255) (lf 44535523155985) (lf 3277107) (lf 88521357615255)) (node (lf 15637881001) (lf 121510733439179) (lf 3539321) (lf 15637881001))) (node (node (lf 13355901063) (lf 136901614297269) (lf 129207784521898) (lf 1876131)) (node (lf 1237015) (lf 14027399305) (lf 1892535) (lf 15369683030)) (node (lf 10805829785) (lf 50033618231379) (lf 3457359) (lf 10805829785)) (node (lf 4094042157) (lf 16980353243) (lf 119856431841296) (lf 4094042157))) (node (node (lf 13624500363) (lf 103366643761306) (lf 9298226494919463764140) (lf 1876142)) (node (lf 101715631349911) (lf 129207314768011) (lf 1711436585662906428) (lf 15436914790)) (node (lf 1876137) (lf 14832836821) (lf 3514795) (lf 1876137)) (node (lf 96218677297294) (lf 14765719712) (lf 128653061865496) (lf 96218677297294))) (node (node (lf 113810124955787) (lf 614467) (lf 64329148555347) (lf 16107618416)) (node (lf 120407194820747) (lf 14027432077) (lf 3514795) (lf 133057014022256)) (node (lf 8486322021408760414342) (lf 48934106505241) (lf 3408241) (lf 8486322021408760414342)) (node (lf 133603213631667) (lf 57731273482311) (lf 131951865233436) (lf 133603213631667)))) (node (node (node (lf 1335435) (lf 12416639127) (lf 132506789159081) (lf 1425571)) (node (lf 14161207443) (lf 963883583378350214) (lf 139104664330421) (lf 117661569302606)) (node (lf 87971601793174) (lf 132505178595533) (lf 3506497) (lf 87971601793174)) (node (lf 129204361732267) (lf 990912328639266970) (lf 3391869) (lf 129204361732267))) (node (node (lf 13745036271623) (lf 136901614280857) (lf 68726792478765) (lf 15704809578)) (node (lf 87421443301511) (lf 1663051) (lf 66528306077785) (lf 133055269191766)) (node (lf 319523) (lf 63227757748243) (lf 3408215) (lf 319523)) (node (lf 12685025453) (lf 16980353237) (lf 136349106503696) (lf 12685025453))) (node (node (lf 774704907479523466) (lf 4094009373) (lf 1657386792527921200) (lf 16241770610)) (node (lf 7969822190145161576584) (lf 1053962173398212746) (lf 139104127525053) (lf 16241279077)) (node (lf 1026919682631073954) (lf 9003002018649834406036) (lf 3457383) (lf 1026919682631073954)) (node (lf 7583703057) (lf 63229100089443) (lf 10469269532) (lf 7583703057))) (node (node (lf 113811198697607) (lf 1679561) (lf 1666395090623021106) (lf 1523779)) (node (lf 8043492070650799079562) (lf 1504246261309063238) (lf 3375385) (lf 138554706460786)) (node (lf 3825606697) (lf 14564384921) (lf 3359091) (lf 3825606697)) (node (lf 7852171315) (lf 1612345298024710182) (lf 1425566) (lf 7852171315)))) (node (node (node (lf 1543626759) (lf 12282290327) (lf 1630362445917470794) (lf 1523875)) (node (lf 7748434236364146507923) (lf 1646665) (lf 2040051) (lf 126457662455886)) (node (lf 1318945) (lf 14027448465) (lf 3195205) (lf 1318945)) (node (lf 129205167055019) (lf 1810525) (lf 83572547584016) (lf 129205167055019))) (node (node (lf 2885804043) (lf 1116994424494424216) (lf 132507057873069) (lf 16912769148)) (node (lf 118208171532435) (lf 50033081278475) (lf 1693419987324829752) (lf 15369715802)) (node (lf 1368227) (lf 1089990970954121427) (lf 3539287) (lf 1368227)) (node (lf 97318524510375) (lf 16980353181) (lf 11678187544) (lf 97318524510375))) (node (node (lf 43431850270727) (lf 103916399599773) (lf 132507057660081) (lf 1491011)) (node (lf 87421711769747) (lf 6241787981) (lf 139104060407996) (lf 128658296356966)) (node (lf 96218610196615) (lf 1540279456911376406) (lf 3359083) (lf 96218610196615)) (node (lf 132503030849681) (lf 827491) (lf 12483526684) (lf 132503030849681))) (node (node (lf 44533509398541) (lf 1876181) (lf 1099011914909499570) (lf 1523813)) (node (lf 51129237069837) (lf 114912858300615) (lf 3178789) (lf 51129237069837)) (node (lf 89464347826477860678582280) (lf 14564270233) (lf 3506547) (lf 89464347826477860678582280)) (node (lf 16443154611) (lf 15503777959) (lf 13825720398) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 3825541145) (lf 130307900137643) (lf 14362632278)) (node (lf 46731190542357) (lf 14564270279) (lf 1990887) (lf 136353267253326)) (node (lf 2214797329) (lf 14027399313) (lf 3440973) (lf 2214797329)) (node (lf 8633913991695816810658) (lf 51133398229021) (lf 12214992912) (lf 8633913991695816810658))) (node (node (lf 11476787339) (lf 102816351084699) (lf 139104396091565) (lf 13825851470)) (node (lf 7896026202252887867526) (lf 129207314784459) (lf 1121530463204868280) (lf 133055537627226)) (node (lf 10773348927599370633250) (lf 5973385299) (lf 3473755) (lf 10773348927599370633250)) (node (lf 792729753094504590) (lf 14832836769) (lf 113259898847256) (lf 792729753094504590))) (node (node (lf 96216999387271) (lf 1135011022027194524) (lf 132506990543024) (lf 1491045)) (node (lf 102814874558603) (lf 14832738507) (lf 3326211) (lf 138553901154406)) (node (lf 127005875364007) (lf 14564384919) (lf 3506539) (lf 127005875364007)) (node (lf 102816619602099) (lf 1908965) (lf 119857237147676) (lf 102816619602099))) (node (node (lf 114910844690577) (lf 56630687948871) (lf 66528306159669) (lf 16107651184)) (node (lf 121508719763613) (lf 114363102478478) (lf 3211559) (lf 121508719763613)) (node (lf 12416589993) (lf 1558296054712647754) (lf 3424633) (lf 12416589993)) (node (lf 12685058197) (lf 66527500755017) (lf 1876126) (lf 12685058197))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfa2378c1cf0b39 0x9e2379c26504d6 0xa7417f46f58546 0x1bc422946f78606) (w 0x15262ca85488df3 0x13a428846fb8a16 0x14462c0857e89d3 0x15a62bf85810ad1)) (q (w 0x12c237ec1cf08a5 0x15242be46ff87fa 0x146c2a284fa8e03 0x153a27dc26d027e) (w 0x1c0e1f7854f89ca 0x1bd2382c2c10719 0x1c26180870785ba 0x1612385c5950ac9))) (q (q (w 0x65c0e344e789ce 0x1c3e05781128e1b 0x1be2384c7090605 0x7a400946f987fa) (w 0x4a408947118276 0x140e2c485028e27 0x113a38ac0bd0229 0x10ac1fe84b70ad2)) (q (w 0xa4418782788e2f 0x6b42694719853a 0x10cc22d471b8356 0xf241a087068e3b) (w 0x1c1e1c98391078e 0x91238fc4330841 0x1c4088472184b6 0x1c9630f80128e47)))) (q (q (q (w 0x1c9e31c80710cb1 0x18e430980650025 0x149e2b685268e53 0x14a2395c31d0795) (w 0x165429c45298a8e 0x188e31180128e5b 0x4a397c72d0b19 0x185c00947318c6e)) (q (w 0xebc18882788c2f 0x1cce1e383cb0766 0x9e41d9830d0791 0x1cce399837706e6) (w 0x1cd61d983af04f1 0x4a39bc30d04f1 0x139c25a46278c4e 0xf841f184d089cf))) (q (q (w 0x14c62c085308e73 0x15f4296c5950a59 0x1cf630980128e77 0x1492273c4e70a69) (w 0xeb413c473f8a62 0x163e2c8858e875b 0x53a3a0c0710229 0x53a30fc6a70c3e)) (q (w 0x71a31bc6d50c6e 0x138427e46a7842e 0x23c1c844e1827e 0x1b56032811089fb) (w 0x3843a1c0ab021d 0x195430980130e8b 0x1d1e07481148c27 0x1d2603380650c7d))))) (q (q (q (q (w 0x3a407280e10c45 0x1d360cb81c08e97 0x1d3e07280650229 0x1d4607280e10e79) (w 0x14823a9c1970849 0xc7439a47558b2a 0x14ee2c8853a8eaf 0x1d6e1c087598a5e)) (q (w 0x17fc30587570c09 0x1d760af81c68eaf 0xc0417f8293008e 0xcac35c475f80d2) (w 0x6540e347618db6 0x174c12886528ec7 0x183e30780128ecb 0x180a30ec61d0025))) (q (q (w 0x70a3b3c607079e 0x11823b4c069032a 0x4dc0b247198e32 0x1174152841282cb) (w 0xaa4230476b88be 0x13942b5476d8546 0xf84172844889cb 0x155e2ca85568ad7)) (q (w 0x8ce11a81450465 0xb3211ac5810ae5 0xc042b9c30305ba 0x15be2ca856e8edf) (w 0x118422e82e5088d 0xb2a2cac147030e 0x1dc61c8839505be 0x794122477380e2)))) (q (q (q (w 0x1dde2b785648eeb 0x164a3bcc57d096d 0x138e2bf84c709c6 0x9122bfc3e1088d) (w 0x13623bdc1f303f2 0x1427b84d98b12 0x11f425a4589827e 0x1dfe23d86088efb)) (q (w 0x15f23c0c5910ae1 0x152a3c1c46b0ade 0x182a2b8c5710b22 0x128c357477f8efe) (w 0x128433447858cb6 0xa4a3c2c7850952 0x163c2b34787853a 0x1e2e01383008f13))) (q (q (w 0x13f607184fd0229 0x1e1e181878705fd 0x71c0e281a90345 0x4dc09c81c68f1b) (w 0xe423c6c78d0f1f 0xc4c13c479181d2 0x1e5623d84c68f27 0x4523cbc2c10841)) (q (w 0xf741e94799814e 0xb04181479b827a 0xfc02084268f3b 0x1e861fe84b68f3f) (w 0x14823d1c4330845 0x65c0e145218e16 0x1e9621984d08e17 0x1e9e24c849707a5)))))) (q (q (q (q (q (w 0x1ea625184a707a5 0x43a1d5c3ab0759 0x3ac1c843ad811e 0x1eb62b6855c8f57) (w 0x1ebe0d681b10385 0x1ec60d581af0385 0x70a3d7c7af09ae 0x940b347b382f2)) (q (w 0x1ed60e181c702f2 0x1ede3c68043038d 0x134a2acc5910ab1 0xcea2c8c42908f2) (w 0x115c22247b9868a 0x1eee155818888af 0x135a3dec429082d 0xc541e247bf869a))) (q (q (w 0x183a3e1c3a70f83 0x7123e2c06d00e2 0x1b438747c78392 0x1f2607186168e1f) (w 0x4523e5c42b0991 0x11423e6c06d004a 0x16042a647cf8856 0x160601e82fe8a9b)) (q (w 0xbfa3e8c3a504f1 0x38c08a47d380e2 0x117c0c184128fab 0xdb413c47d788b6) (w 0xdd413c47d986d6 0x1f7614f82788fb7 0x8da3efc7d906c1 0xe1c3ef47e18286)))) (q (q (q (w 0x4241e4438785be 0xe1c3ef839105ba 0x1f461d187d0870f 0x11ec3efc3690969) (w 0x1f961fd81888fc7 0xc0a39bc3110e6d 0xc5417e47e780e2 0x16d62da80128fd3)) (q (w 0x13ae275858d0991 0x9b400284d90a29 0xbe019802f09b3 0x30c062809f0136) (w 0x80424a40338232 0xc7413c4495899a 0x14560f38248863b 0x1fae1e482a3078d))) (q (q (w 0x4423f6c34909a1 0x97a02cc0590252 0xf42266c4cd0402 0xa7c14743d187ba) (w 0x1d160938744851f 0xe423f7c3a709a9 0xf4a3f8c39505be 0x13621e9c4a1094a)) (q (w 0xb2a3f9c2b1056e 0x1fd61c8838d008a 0x912223c2e9088d 0x13ac29c47f781d2) (w 0x10ac20b44eb86fe 0x1fe620384608a73 0xcb6196832709b1 0x1fee1bb837304f1))))) (q (q (q (q (w 0xc723edc3710fb5 0x6c4223431d8632 0x14fa3fec46108b6 0xdfc2aec55d0ada) (w 0x1ffe15a856d883a 0x7de0fb82010485 0x16023d9c7b3038d 0x151c2bb4581808a)) (q (w 0x194a400c54108d2 0x1c0425b48038866 0x452380c3fd07d2 0x8cc0c4480580ce) (w 0x14d62a38534900f 0x1132404c1270bdd 0x19341fe86ff0ad2 0x8c17e480b8c92))) (q (q (w 0x203618a802385fe 0x1c3a407c127021d 0x8c149470f824e 0xff41f4481185fa) (w 0x205615784269027 0x205e22687890985 0x9e439b82bd1021 0x17bc074863a9033)) (q (w 0x146e28d826c9037 0x101240ec2230b6d 0x10161f483ef02da 0xe522a0c5470a81) (w 0x11c164454781da 0x134240fc4230842 0xf2a243c487075e 0x43a410c3c9068e)))) (q (q (q (w 0xc5c37c4823811a 0x209613f82ee862f 0xc5a413c73b06a5 0x4f41e84317860a) (w 0x58e09b816287a3 0xf52249c3e30925 0x4ec0f543d5827a 0x67609c819c83d7)) (q (w 0x68a0cfc139033d 0x4e40d041a38272 0x59e09b81668343 0x1112248c3e30921) (w 0xf7c208444587c2 0x11261f084488823 0x104a221c3e10885 0x19c3e2441387be))) (q (q (w 0x1e9e09e87a68f8b 0x12523d4c13d0f51 0x4f41e94495869a 0x100e1ec840287a7) (w 0xaea241c3db0905 0x4cc0ee42bb84ce 0x54e09781528267 0x1ed20eec3e108ad)) (q (w 0x99c3f944578f1e 0xcb6134832c84cf 0x1226fc4df0009 0x137400244db89b6) (w 0x137627b813e800b 0x5da09fc4f9027d 0x145c13641778a02 0x9b628c826c89ef))))))) (q (q (q (q (q (q (w 0x13b216dc51f05b5 0x144c27844ed8a26 0x13d628984f489e3 0x14120bbc51302ed) (w 0x162c26d44f98b16 0x4fe2c5813e89b7 0x1227bc58b09ed 0x158c13640058ac6)) (q (w 0x14062a2851a84db 0x4a26fc50909bd 0x4f40094137826e 0x4b60968012827b) (w 0x4a09cc1390025 0x504009413b8276 0x141630c80128283 0x4a284c6250025))) (q (q (w 0x18ac00945138bda 0x146631980128a2f 0x4a28dc6310025 0x18d4009451f8ba2) (w 0x158e31780128a8b 0x53a009c59b0025 0x3c0a7400b8016 0x46008814e801f)) (q (w 0x12520a7c3dd07a9 0xb940ee43d587c6 0xf8e003875e83bb 0x209224ac8270dfd) (w 0x166e31f858b856a 0x166a2e8c53b0a45 0x11822cdc305062a 0x15fc0d881430826)))) (q (q (q (w 0x4ea30cc7d70bdb 0x117a312c00f0016 0xa6427d462b85d2 0xffc20084fa8533) (w 0x13ee02181a087ff 0xd52317c1ab04bd 0x144425b46318e76 0x18d639f82f48c67)) (q (w 0xe1237fc4a30c71 0x104166475f8eb2 0x17ba3c7c30105fa 0x6c42bf47b58252) (w 0x11123f9c45b08c2 0x4f2412c4d5036a 0xce2413c0b9016a 0x7fc0504829811e))) (q (q (w 0x43c0808105010e 0x41601f81a08143 0x7fe22887890989 0x1c42415c5d10709) (w 0x183a416c2470b02 0x20be00780110016 0x1ff2418c00901e1 0x163c2634407880e)) (q (w 0x207c18b87650ace 0x205c215864b0852 0xec41cb864d07fa 0x194c327847b0746) (w 0x19243238279075e 0x159e18286ff0f36 0x15e02b828105e5 0x1362140c5d106fd))))) (q (q (q (q (w 0xadc15880d306ca 0x9fc1bf838106a6 0x18e425486410656 0x1d54296872d00ae) (w 0x16743b284c70b1a 0x159c18a83210c7e 0x183431e8645060a 0xec42e98397067a)) (q (w 0x194423d83a30c86 0xebc32986ff0c9e 0x15e324864704f2 0x1444404881d0965) (w 0x11ec3b284c70b26 0x193441083fd0ca6 0x1bfc32783b1072e 0x19243238279075e))) (q (q (w 0xd963978380867b 0x16dc13f836906a5 0x17bc40881270c7e 0x1904195837f055e) (w 0x159e32486ff0c9e 0x159c2c9c4a90c71 0x130c2c6852d0e5a 0xe5c1e587d70852)) (q (w 0x11ec1d18643068e 0xebc32986ff0c9e 0x15c19e864704f2 0x129c31c40578ca2) (w 0x127431c405780ae 0x13aa02bc057067b 0x15422b3c42b056a 0x9fc1f4837f0a82)))) (q (q (q (w 0xa4c1804817856a 0x20ce0208007103b 0x20de4088835859a 0x183a41cc1230bdd) (w 0x112241dc0b9016a 0x20f62108427035a 0x4a425b85690df1 0xda41fe85ef0446)) (q (w 0x12a42db86490c82 0xc1431c8809094e 0x194402b83c5078e 0x10a422646f98c9a) (w 0x14cc32984e509a2 0x9fc24a835308f6 0x10ac405449587fa 0x8409b483f88f6))) (q (q (w 0x160c27283169083 0xff424a84b70c7e 0x88c31c84a70c92 0x2084182832b0c9a) (w 0xd241b1865100ae 0xdac32083730b6e 0x193c32382790df2 0x138c25a43178dfe)) (q (w 0x11ec1d08251092b 0x13a4125826289c7 0x194c2c384d51043 0xff427186f1096e) (w 0x17bc32482230252 0x174c08b8639094e 0xd242db83171072 0x193437c836306e6)))))) (q (q (q (q (q (w 0x194402b864704f2 0xf1a18bc6ff0c9e 0x200c40f458780ae 0x166c25a864b08f6) (w 0x14cc29685270afa 0x18fc324827f06a6 0xf2418a84a70f52 0xdf402b82230c72)) (q (w 0xcac1b985b706c6 0x191c13c836b0c82 0x19442c386ff0c9e 0x138c2e94587862e) (w 0xda42f782230246 0x207a2cdc8090b6e 0x162c32586f18866 0x9fc1a985330a4e))) (q (q (w 0xc1425387a90c92 0xda42cd8653078a 0x191c31c88090b6e 0xcac3e0863f06fa) (w 0x4fc2a984028df3 0x154e2c986408807 0x1bfc32780570df2 0x1be63d685328b27)) (q (w 0x9fc1e78353082e 0x2072401c32b056a 0x2044166800700ce 0x129c32488030c7e) (w 0x17bc21484330c96 0x18e42cd865309a2 0xdf437f864f00ae 0x19041e1834906c6)))) (q (q (q (w 0x191c13c859306d6 0xc5e32883170b0e 0xcc405c80410c1d 0xe4c1c8810f0222) (w 0xdae2f786391036 0x17ba2c3c83f0c99 0x1e5a2c9c39101d2 0x161c405864b0852)) (q (w 0x191c23d84a70f52 0x16dc1b483050c72 0xb041c945879012 0x17bc0da80e9088a) (w 0x161c32987ef09a2 0x12a43208593068a 0x18e43da83c50646 0x1bfc327836b0c76))) (q (q (w 0x161e02b864704f2 0xe422cdc05d0225 0x161c37fc3411036 0x194402b864704f2) (w 0xe4a2c3c3170c86 0xabc2f7879781d2 0xd4c299852705de 0xda413f8593064a)) (q (w 0xc142db84a90c82 0xf1431f863b1012 0x129c32487c106d6 0x9e42c386ff0c72) (w 0x190c32880570c8e 0x8c3074057862e 0xf22011c38b0b02 0x2e40894317860a))))) (q (q (q (q (w 0xe2e23d865286d7 0x134202bc33d00ad 0x122c268433d904a 0x164e160883c8b0f) (w 0x135a37fc27f07d1 0x804249480b8402 0x209611a853c903b 0x135a400c80106fd)) (q (w 0x108240ec4d1103a 0x191c417483d85be 0xee41dd8278905f 0xeee1a387ec8773) (w 0x10ac26147ed903a 0x210e25287d6907f 0x116a422c2b50c95 0xbba423c2a1053a))) (q (q (w 0xb2a169c2d705a6 0xafc210484985c2 0xe415d42bf886a 0x20fa01cc2f305de) (w 0x7d40f542bb88f6 0x212e1248247107f 0x213615182a90e39 0x213e0cd80df048d)) (q (w 0x21461c980930675 0x1fca429c27f06a5 0xe4a42ac26f0812 0x3404988578596) (w 0x1bf23fac7f50676 0x96441748598616 0x1386270857a90b7 0x15ee1a382e30de9)))) (q (q (q (w 0x135a37ac8510719 0x1352428c43b04b2 0x7aa42ec48d04aa 0x7ae12182470122) (w 0x217e138827300ad 0x214a430c30508c1 0x34408748638656 0x2156151885490cb)) (q (w 0x134a433c2e304f1 0x7e442d4869887e 0xbf414f881090b7 0x21b617084d090d7) (w 0x161e1d5858704f1 0x10e613c84391039 0x8a437c03f05fd 0xb0438283930126))) (q (q (w 0x1c1615782fe8047 0xe52438c2c505fd 0x116a439c33501d6 0xc3c3c9487585c2) (w 0xc4c20587f2861f 0xb842f6479384f2 0x21d643a87f28bdb 0x9222f6c5ed0fad)) (q (w 0x141c099487783d2 0x21ee198839090f3 0x207243ec5350aed 0x58a43fc273087a) (w 0x9cc222416382f2 0x220e14383009103 0xd4a442c32b06a9 0x2d408748878656)))))))) (q (q (q (q (q (q (q (w 0xdfc3ac83589113 0x10e639a84389117 0x1cd2446c4790fdd 0x223e1e583c906ea) (w 0x157a448c48909a5 0x2c408948938a52 0x225e23d8494912b 0x226608b81110be1)) (q (w 0x19aa44dc195048d 0x65c124489d8446 0x22860cd8248913f 0x17c2451c0e90729) (w 0x922452c6550e8e 0x2a453c24703ea 0x91c12487b103ea 0x22a60e181c702f2))) (q (q (w 0x1984008800f0e79 0x840dd81629157 0x6ee00588aa82c7 0x91a1f9c3f30381) (w 0x1e6c21348ad832e 0xce61a08338915f 0x22c63d98167038d 0x1d6e443832b0eb5)) (q (w 0x22ce1c980930719 0x36c45ac1230221 0xd1c1a08390916f 0x22ee03883009173) (w 0xa7c45ec0270525 0x196439388bb114a 0xe4a45fc5f10c72 0x14c17a82af077e)))) (q (q (q (w 0x21ca460c115021e 0x12ac17a873d055e 0x1f6c029806500d6 0x19841df83a50222) (w 0x88c019487381d2 0x125c18380550cd6 0xbd42dc859f0baa 0x4a4091833b05de)) (q (w 0x1c1c04782af0192 0x198443983910726 0xd8c32f86110cae 0x29c29b84f11172) (w 0x3a429985271182 0x1c1e31c85f10caa 0xc9408783bf0721 0x1c1c1ab8353014e))) (q (q (w 0x1954074836304fe 0x1c1e1a883e50be2 0x229438482a31179 0x1c1c32c8727117e) (w 0x3a445c866106a2 0x1c1e1f285f10caa 0xd741ca83870229 0xd6e074835b06be)) (q (w 0x9bc04a889f0595 0xefc1bd83910726 0x1940358729024e 0x22e408a810f00e2) (w 0x65c165438781d2 0x23c12487f1072a 0x1940358729011a 0xcea439c0e900e2))))) (q (q (q (q (w 0x4441df839109fa 0x127c24c838710e6 0xd6c32d87070cc6 0x195433080e91172) (w 0x20a21adc5f10c72 0x95445543878682 0x138c1fc866d02b2 0x56624f8669029e)) (q (w 0x11dc1ab847909cd 0x198c1e884ab04fe 0x22ec32c815909cf 0xf0c154829f0baa) (w 0x19ac1bd8223116e 0x19742f8865506c6 0xd6c1c380a70cb6 0x18e43d880c90b72))) (q (q (w 0x1c24151829289fb 0xabc15a86590fa6 0xd5429987ad083a 0x19a4331832b079e) (w 0x198427e84970932 0x19742f8863906c6 0x1994053865b06b6 0xf4423b84aa8547)) (q (w 0xcac31884b689fb 0x127c0ac866907f6 0x175417f828f09fa 0x19ac11188b70786) (w 0x9cc1a482cd06e2 0x1ec40c581970546 0x3404682450492 0x18e432a83630012)))) (q (q (q (w 0xe1c053865b0cba 0x44406485b906b6 0x14b43bc42a38be2 0xfe41aa83fb06e3) (w 0x127c334814f0656 0x78c0ea800a86ab 0x92c1fe82450cce 0x13a42be8263096e)) (q (w 0x195433085370a5a 0x22ea318c1c90c72 0x1be420e45738ae6 0x19a433183cf10c6) (w 0xad41b184970932 0x9fc31883568e0f 0x88c1aa86630956 0x15cc32c87070cd6))) (q (q (w 0x62c0c681970cca 0x9401388a9038a 0x16e415180bf000e 0x198408881170192) (w 0x17c431c865506c6 0x29c32d835b0cba 0x88c1aa84e68193 0x15cc32c87070cd6)) (q (w 0x62c11f81970cca 0x9401385b9038e 0x394045873d015e 0x18e432a83630192) (w 0x29c32d865d0be2 0xdea064c35b070e 0x13f41a483d50fd6 0x1c1c335822306aa)))))) (q (q (q (q (q (w 0x62c0de81970cca 0x2342dc82450492 0x1ca4086828f0c26 0x1c9c032806b0216) (w 0x29c1c380c900e2 0x17c431c865506c6 0x32632d835b0cba 0x10a41fd845d0ccd)) (q (w 0x106c25b81cf0547 0x1564288824b04c6 0x149408f824509d2 0x1c44070852b0a46) (w 0x1ca40dc82f50b3e 0xd8c029806100d6 0xd6c32e82b50be2 0x18e432a81950316))) (q (q (w 0x15419643558446 0x162c17a8353060e 0xa5c3aa852d0b3e 0x12d41bd857d0252) (w 0x13f400a84790692 0x38411f83390e7a 0x88c1aa81150226 0xd8c32f86110b72)) (q (w 0x65415a80c90be2 0x12ac33586390caa 0x1974332818b0e0e 0x196c331827f06b6) (w 0x44c0358612865b 0x3242f8832d024e 0xcb631c8655032a 0xd5603587450e51)))) (q (q (q (w 0xd541c3c1270225 0x106c2c884b486ab 0x138c3d685110cda 0xe142ea853f0a7a) (w 0xd8c06880db047a 0xd6c32e85f10caa 0x135433644e78316 0x175411c84e30b23)) (q (w 0xd241a08123012e 0xaa41bd83470696 0x1ca40de828f07f2 0x139c08a810f00d6) (w 0xcac1aa85b90446 0xcb424f8669029e 0xd8c0c587070cd6 0x196c2f886390caa))) (q (q (w 0x197432c82b50192 0xfca196c66506b6 0x96400881590306 0x12ac11184e30cda) (w 0x56633486610cd6 0xd0613f863510c5 0x12640ac81230ba9 0xd542dc83410cc6)) (q (w 0x924123866903c2 0xa3c0708877021e 0xd8c029806b0e52 0x196c2f886390caa) (w 0x197432c82b50192 0x566196866506b6 0xa3e195875f10c5 0xd2e1c2875906a5))))) (q (q (q (q (w 0x2c12a81e30485 0xe5c1d0866d0f5e 0x138424143558cc2 0x944126824f0802) (w 0x144413183ed096a 0x14fc29e84e90a9e 0xc9c1aa83830a86 0x125c33582230696)) (q (w 0x49c2dc828f0cd2 0x1cf40b0866304fe 0x7240a881790baa 0x39406d80e1022e) (w 0x44c0e181c701a2 0xad41968159022a 0xd8c32f86110cb2 0x19742f886390caa))) (q (q (w 0x1994064865b06b6 0xd24387837a82b3 0x1642193c49708ee 0x1d6c25d83970742) (w 0x8f419386690956 0xa41e881c7047e 0x1cf413d829f0516 0x3842b985d50672)) (q (w 0x45406880e501b6 0x19541b1815900e2 0xd6c32e85f10c72 0x22ea0acc0c90cb6) (w 0x1cf4193c0290786 0x44c0e380e501c2 0xcb60cb8071022a 0x198c3cd8815051d)))) (q (q (q (w 0x22a40e380d102c2 0x11940cb866100d6 0x1e6c40a83408673 0xd2623283630cc6) (w 0x109c21182e10591 0x88c3a285b88593 0x15e40e484e904c6 0xf341fa846f0382)) (q (w 0xd2424c866b0592 0x1ca408b81db0496 0x924123805300ca 0xce43a88115021e) (w 0xd8c195832d0cb2 0x196c1ad865d0be2 0x18e40ac81970192 0xabc3a943398caa))) (q (q (w 0x163c26483830852 0x15442a5866d0a82 0x2c1f7835504aa 0x71c3d8815102f2) (w 0x1d442ea806b0e16 0x92412580d101b6 0x19841e684730486 0xd2624f8663032e)) (q (w 0xb2403280450229 0x9fc1a48355884e 0x198c0cb865d0cb2 0xc9c0e34349893e) (w 0xd2403888b10226 0x65c19c8669093e 0x195432d80c902b2 0x3261ad85f10c72))))))) (q (q (q (q (q (q (w 0x5660cb832d06a9 0x199c1e1836d1085 0xfac20b83fd0852 0xe0c29f854f0f5a) (w 0xf3c24d866b0cc2 0x129433183510f0a 0x4a443f81d8864f 0xe8433687af0fb2)) (q (w 0x196415a8327072e 0x5e40a885730baa 0x71c06880e501b6 0x197408a81130386) (w 0x564332835d0936 0x128433083d306be 0x98c37d83ea82f3 0x199c11183fd039e))) (q (q (w 0xf0c1b784610b72 0x19941e7849b0cd6 0x1e1433083d302b2 0x1842cf866306a2) (w 0x92c1af810f022e 0x58c0a88751048e 0x5e4035816702fa 0x17c431c865506b6)) (q (w 0x1ef20b1c0c9094a 0x97c28587ed0aae 0x88c0e481af04c6 0x48c0b185b90382) (w 0x784125836f077e 0x43c1248247022e 0x1ac39482b50ea2 0x19ac32e81790e4e)))) (q (q (q (w 0x56433283cf0936 0x128433083d306be 0x195431c85f106b6 0x129433183510f0a) (w 0xff431941638192 0x10f420e86670ab6 0x138c17582b50cda 0x17540278659059e)) (q (w 0xefc09181291176 0xd7432e83630786 0xd7c0ac8665079e 0x1e142f8835b07a6) (w 0x62c252866306a2 0x18e40b1818d032a 0x88c33087d90caa 0x126c335836f0b72))) (q (q (w 0x384394404f8192 0x13c089810f00d6 0x18e42f880c906be 0x19840dd404f8caa) (w 0x5660f482448193 0xbfc18082df0fb9 0x18e03181c482c7 0xa84408849b0825)) (q (w 0xfdc0b3417987e2 0x91c04882428377 0xb3e0d7845e83d3 0x40408181b300a1) (w 0x2154203837a80a3 0xc2c2cf4103868e 0xf2408180610cce 0x9fc18286630796))))) (q (q (q (q (w 0x2ac17a82f10cb6 0x1c9c39482b5016e 0x18e43308053003e 0xd1424941038cca) (w 0x61401a41b388e2 0xc9e214841885d7 0xcb61f7857108d1 0xce6046801f0275)) (q (w 0xd160a181d10ed5 0x97a1a4c0b70fa9 0x4ea1aac1af03ea 0xd0c433408d811a) (w 0x212a1adc3950726 0x4dc0e3435f832a 0x2dc087436d8272 0xbfc14e835a86df))) (q (q (w 0x6d4224435b8606 0xfce22f867e87db 0x1006071808f0229 0x101e05c80b50e49) (w 0x11c619d83430725 0x3405f44838a8e 0xa8418040bf800e 0xa4a264c3130fe6)) (q (w 0x110426b43138626 0x1c162878689c3 0x151e150829289cf 0xa4a2b8c49d0d81) (w 0x3640884591853e 0x12402685888c63 0x34c04d80f88093 0x108c1708426809b)))) (q (q (q (w 0x162613f82f281a7 0x43a229c30b08a5 0x3f41de463381b6 0x91a07ec3c50796) (w 0xfb6069842307da 0x18e431ac4a30c9d 0x3c00585188e0f 0x2c30b47098da2)) (q (w 0x44a387c679001e 0x199a388c0af00d6 0xc14185875388be 0x17462e882f08ebf) (w 0xc2c1f947798706 0x4dc0e043f3860a 0x1ef6007800b0272 0x70c0e0803d1081))) (q (q (w 0x1f7615a867c8fab 0x19b240ac0110e1d 0x20a61cb83a109ae 0x1ef2420c1e90fa9) (w 0x210412347bd8022 0x1ef4421c18d1083 0x3c289484b8bfe 0xbc242ac5ff0016)) (q (w 0xc2c15a87cf0a42 0x17fc008885490cf 0x134c1a6849290ab 0x90a439c4d7069b) (w 0x6a40d7887f8412 0x702452c8550be6 0x21540c688a5041a 0x1e0c25948a58be6)))))) (q (q (q (q (q (w 0x89445285ee8f07 0x15fa452c5f10452 0xb9622e846105ca 0xcb613f832b0659) (w 0x90a454c7a90591 0x5ec0e048ab83f2 0xd3442848b182fe 0x166a1a6c2590876)) (q (w 0x1c0c29f4125824a 0x166e12c81ea8877 0x1e32381c7bf0925 0x22923dfc1c7031e) (w 0x73c433480f901e 0x22e621f834490cf 0x91a45ec06b0229 0x145a45fc18d0f62))) (q (q (w 0x1ca408848c1894e 0x2c405780ab018e 0x22aa063c8a5101e 0x49c388480f83e6) (w 0x229431c86550ea2 0x1c0c24848ab818e 0x1c0e0ae81c68923 0x229445580b1070d)) (q (w 0x23160a588a89187 0x9fc195882b05e9 0x129c33986810cf6 0x19f415a84a90946) (w 0x38c3388675118a 0x19402980d101c2 0x31c46188ab00e2 0x1ac0328141114a)))) (q (q (q (w 0x134a0a0c8a51186 0x138c329885b0882 0x124c06583630ff6 0x52c10d885f0146) (w 0x128c32785d30ca2 0x894220c1090036 0x22ac11680b10452 0x394307881b0c86)) (q (w 0x229431d80db01c2 0x2c41c38141018e 0x420a0c8a51156 0xe1a3fdc0e10cf2) (w 0x206e41780b100d6 0xad4285872d0709 0xb2408e856304c6 0x1c40e480130c3a))) (q (q (w 0x1ef4195824b00c2 0x128c28c8243038e 0x4f409b874b0a3e 0x187c40d86270276) (w 0x39407480db0952 0x50441787fb0e1e 0x89406380d10436 0x4e45288ab0452)) (q (w 0x10c3fd881b0271 0x190c22088c2827b 0x2c407480db031a 0x8b41148013027a) (w 0x229406388ab044a 0x1ac3db41418012 0x50431d818f02ba 0x22ac1128229027a))))) (q (q (q (q (w 0x50600988a5018e 0x4f431d820d0f7d 0x10c45582250452 0x110606388a50026) (w 0x1c6c3bc83a10d09 0xad4251849107e6 0x18403885a10ce2 0x175c33a844100a6)) (q (w 0x63c06b80e30cfa 0x10c068863b0c2e 0x4f40d681a90356 0x22ac112822d0452) (w 0x50400988a5018e 0x3840c6860e831f 0x229409e8141031e 0x10c4558229044a))) (q (q (w 0x1182009c0c70026 0x10cc22e40c7863a 0x50615a82ee827b 0x19520c7c2b505e1) (w 0x2ec3a842258952 0xdba114c1130222 0x126c119422d81c2 0x22f21b7c4a90026)) (q (w 0x1dcc1a443f38176 0x3a41f981390666 0xc9a199c197032a 0x219c33343278aae) (w 0xfce03587288693 0x91a114c22d0452 0xa0417a444181d2 0x44401f82468503)))) (q (q (q (w 0xce4122462781ca 0x121426943398222 0xce63138338890b 0x16e2313c2e90889) (w 0x1c3e2f886390e22 0x442309c0650c25 0x16e431c86130ea2 0x442309c5f10e1e)) (q (w 0xb22387c63907e6 0xda444242c9832e 0x127c33586690e37 0x14c42c586630932) (w 0x14fc29e83050a4e 0x196415a83830796 0x29c0728573009e 0x943868665004e))) (q (q (w 0x196c074865d0226 0x1d4430980d10452 0x13c1e342298c72 0x18e41f98229072e) (w 0x127c27e42298e1e 0x8a4070811087e7 0xaa415588068b17 0xed413c83cb06ea)) (q (w 0x51c06083c90762 0xc741a4865c8557 0x1421a4c1470762 0xaac1a4810105ce) (w 0x23c04387710b3e 0x6f40648665021e 0x95c12981970372 0x3430982450492))))))))) (q (q (q (q (q (q (q (q (w 0x1c4029822901c2 0x18e42c580610e4e 0x144390866c80a3 0xdea028c22901c2) (w 0x21e26883bb0976 0x40600683ad0ee1 0x21e1e387eb010d 0xfe433183cf0cd1)) (q (w 0x1cd423b829d054a 0x10a41e68087099a 0x148c2ac841b083a 0x197415a830505e2) (w 0x1cd415487ba810f 0x223c1e483cb0466 0x404087808f010e 0x6f40648665028e))) (q (q (w 0x9540c581970372 0x304122824904b2 0x8a411680e10c26 0x162c393807100a6) (w 0xef2043c0510c72 0x19a2060c26f04e2 0x131c1e6846708ee 0x15642c7837f083a)) (q (w 0x148c081422d8a76 0x23c15a83a1045a 0x97c087865d0402 0x65c0c686650202) (w 0x914124824b0316 0x1c9c038822901c2 0x1442ea86390b16 0x38441180870cda)))) (q (q (q (w 0x127c1e840518452 0x24c0f48477032e 0x189c26a408782b2 0x40e0fe810189a6) (w 0x6fa028c0510be1 0x5660e9815700be 0x9e2100c4250c05 0x712114c31b063e)) (q (w 0x2152116c01f004a 0x212a119c1d503a2 0x6d40d881430292 0x95e2ff87a884a7) (w 0x5bc0f882d70531 0x1314261844d034e 0x202c3d2416f889e 0x102c23141a78866))) (q (q (w 0xa6639a84d683e3 0xaa6246825509a5 0x17fc230840b0e69 0x112c3ab42ab90ba) (w 0xb9e40185f685af 0x4ac02181d70341 0x8bc3bd872b101e 0x1cd41ba83b7097e)) (q (w 0x10cc16b82ab08aa 0x17fc246885d0552 0x5fc25f422f8982 0x103422d84610996) (w 0x17fc39a875706ea 0x4aa155c44b0982 0x12fc26a823104b6 0xc7419083c70916))))) (q (q (q (q (w 0x8c620685ff08c2 0x122c16bc31d0789 0x17fc118817f097e 0x1f6a118c2ab081a) (w 0x8c425d84d1087a 0x8bc42a82ab0bfe 0x8c624e85f0845f 0x682117c22f0be5)) (q (w 0x91402180ef010e 0x1802043c1e30486 0x9ec253878f05ce 0x17ec04386070eb6) (w 0x3443f78757076e 0x180c2f881df048a 0xe5c2148433087a 0x17cc12a84d509a6))) (q (q (w 0x112c26085f906d2 0x21e2d9822f0c12 0x31c0eb812b0795 0x1f643ab83af076e) (w 0x135422584c10bfe 0x91402181a1087a 0x4ae26984330486 0x21a0f1c2b50705)) (q (w 0x1372043c2550256 0xb0417f412b8a06 0xb9e195888a8557 0x16ea066c0130199) (w 0x190218dc68306d2 0x1274254865106d2 0x16e218fc6390b6e 0xc8a190c66b06d2)))) (q (q (q (w 0x1512191c07100c2 0xaa1a4c5b506d2 0xdd603580b902ba 0x1fd21d6c42b03fd) (w 0x39c09b43b185ba 0xfc0e043b581c6 0xef60aa8854876f 0x11ba1dbc3b70389)) (q (w 0xf46195888510fa 0x5f60c1817d0389 0x1bda226c26f0991 0x922231c26f059a) (w 0x79408a8467837a 0x38409b448b816a 0x10ec1c2448d81ca 0x45221dc2b5079e))) (q (q (w 0x65404644bb891a 0x80a261c245048e 0x2bc39e44c588f2 0xf743d340ab8156) (w 0x13361ee87a88993 0x7721e9c3dd07a5 0x1c9c2f841dd8362 0x111e1f0844689bb)) (q (w 0x6ea203c0bd080d 0x2c405541bb8052 0x140e00886248157 0x22e2092c0af0249) (w 0x5241a6458b8296 0x58e1a38162869b 0x58a1a3c3d907fd 0x52c1a241638af6)))))) (q (q (q (q (q (w 0xd7e006835e868b 0x1e6a1ecc0710ae5 0xb321fac3f508e6 0x20521ffc0450712) (w 0xe9c45945738cf2 0x184e02987988af7 0x15fa312c0071061 0xc4c3f3462784de)) (q (w 0xf8422e43138fa6 0x129c0b2470f87be 0x5543b54165828a 0x189c209472182be) (w 0x1ca606b88888c4f 0x1d5e1ec84630525 0xd5a3b9c0470f0d 0xdc613f83fd06e2))) (q (q (w 0x43a18bc397062d 0x11c0ce47798162 0x54a0cec4230842 0x2e41b6479989fe) (w 0xb043c647a5816a 0x1ea6195834a8f4f 0x144a389c0610e25 0x1e2a3ddc06f00d2)) (q (w 0x129c300478b80de 0x11223ecc27f0f7b 0x862224c42301a6 0x4523edc15d0172) (w 0x11ec35947eb816a 0xad420e47fb8d5e 0x1a9e02386a6900f 0xc7a405c32b08d1)))) (q (q (q (w 0x124443448159012 0x14841794491887e 0x208e0ef85029037 0x20ae2d6830b0d39) (w 0xff42358777089d 0x1dfc303444f879e 0x65404480ee8eef 0x3be12182450406)) (q (w 0x1bfa101c3210cb5 0xc862fc86010ece 0x12237fc3fd0965 0x3ec07c809b013a) (w 0x3e612887ca8093 0x3ee289815d0bdd 0x1dde251849d0eed 0x1e263e587890f9d))) (q (q (w 0x208a3e5c1d70385 0x17c10c81c503a6 0x90a02fc0b302ba 0x95c211483183ce) (w 0x94e2f9819704a6 0x144a12bc2330bdd 0x7c045884b807a 0x135424e849290cf)) (q (w 0x514222827305d2 0x22ba434c4a30286 0x14c17882af094e 0x1d5443481970e1a) (w 0x72418584510aca 0x17cc2f881550946 0x10a42f781d50c0a 0x1c340f487ba90fb))))) (q (q (q (q (w 0x17dc43485f3032e 0x7542f8815510fa 0x133422448698bde 0x17cc4348443032e) (w 0x17bc0ea85f10286 0x11a419f816e8887 0x15942c684b10966 0x156c2ab8511046a)) (q (w 0x17d43b383fd0832 0x180c21585fd0bd6 0x12743bb86090c0e 0x1174302416f8c16) (w 0x106425b842907fa 0x14cc29687ad0afa 0x21c302433f8c12 0x12d425b877f07fa))) (q (q (w 0x1824009821b0be6 0x5bc302408783fa 0x106421484d308ba 0x180c043857d0aae) (w 0x18043b386070412 0x18241b484a3094e 0x17e400985b3093a 0x21a60fc81fd0952)) (q (w 0x12dc3b583270af9 0x17fc43483fb0822 0x18043b3821b0c06 0x18241b484a3094e) (w 0x17e400985b3093a 0x17da193c8550952 0x15f418085490642 0x104c25b82a50542)))) (q (q (q (w 0x9b2152c60907f6 0xd1c28383e904fa 0x11ac04283290266 0x182c3bf842f08d2) (w 0x106421482d509a6 0x15242ab856f083a 0x6e415280870afa 0x7b40fe81f9064e)) (q (w 0x17f42f585f510aa 0x86c301818d0316 0x18043b386070412 0x17bc2f98197094e) (w 0x127430483690946 0x12a42fc80130b66 0xc1437e40858be2 0x139403182fd0b32))) (q (q (w 0xc8413d85830bee 0x18141fe8701096e 0x1064157842908ba 0x180c2a48557083a) (w 0x18042f9874d0ece 0x1f643f485f680c7 0x21e25485f904f6 0x17dc1ca80eb0f75)) (q (w 0x221c17983250bf6 0x181c2f9808706a6 0x14c25485f90946 0x21e2308305038a) (w 0x14a404382f90595 0x10f421484190abe 0xff4302845d08c2 0x15f425a84b70eee))))))) (q (q (q (q (q (q (w 0x180c3b3833f00c6 0x17bc3a683b7038a 0x86c2f9818702fe 0x128c2538601041a) (w 0x16cc25485f906d2 0x62c04286090026 0x2160a4810280c7 0x203c11b88b10bdd)) (q (w 0x17cc2f8849d00c6 0x96442a40638026 0x21cc4408492810f 0x8cc0e041038202) (w 0xe841b28794841b 0x182c12a808684db 0x554303832b04da 0x17342fd84a30bf2))) (q (q (w 0x37407584a90432 0x92412580d10116 0x8c4304806303d2 0x21e2f985f103ca) (w 0x17ba0f4c32b04d9 0x37c07d4087810e 0x3ea06fc5f10be6 0x182c0f485fb01da)) (q (w 0x34412582310c12 0x12a42fc84a30c0e 0x92406f85cd0be2 0xef206fc0870be6) (w 0x37c2f7825504b2 0x212a06fc5f10be6 0x71c2f740fb803e 0x18c06f821901f6)))) (q (q (q (w 0x17cc12480870be2 0x6fc02d859881bf 0x206a136c1c9039e 0x1664229827f0616) (w 0x7240e983fd0bee 0x18042fc80530f76 0x129c25481c70382 0x208c0aa820d0c0a)) (q (w 0x8c430485ff04b2 0x37c2f881df010e 0x10ac100427d8be6 0x166418581ff0852) (w 0x17dc136804100b6 0x180a02dc0870f76 0xfb40e7830b075a 0x144c0ac84cd0b32))) (q (q (w 0x182c11d824b00b6 0x79c303827d0efe 0x77c10686050462 0x17dc2f985f101be) (w 0x70202dc0870f76 0x17fc02d8823035e 0x16e2f985f101be 0x724301842b089d)) (q (w 0x1d740df870d0c02 0x1824106860500b6 0x1dfc30581df03b6 0x37c0f3860704fa) (w 0x16e11885f30be2 0xfac1fe83450c09 0x1d9c23585750a9e 0x208c3008253036a))))) (q (q (q (q (w 0x16c0a8815502be 0x18242ff827d0efe 0x79c30381db0462 0x17bc2f985f101be) (w 0x17cc119884080b7 0x90a06fc5ef00b6 0x16c2f885f303be 0xff430280df81be)) (q (w 0x90a0acc2310c12 0x21ca0f3c5f300b6 0x108a0ffc1030362 0x1662100c4490362) (w 0x108c3ea81d30886 0x17c42ff82531046 0x16c2f98247010e 0x4fc3cc41d38bde))) (q (q (w 0xfac409842d0032 0x874110854f089e 0x11ac3c1857504c2 0x76c0e986030ece) (w 0x56406f860503ce 0x17f42f583e50f36 0x20c430382310c12 0x662f985f100b6)) (q (w 0x1ef206fc4a70be1 0x205a00cc5f10032 0x7fc3ea41598656 0x17bc06f879b03a6) (w 0x77c12380870896 0x181c00c877f0486 0x17c402d82311062 0x1f542f740198be6)))) (q (q (q (w 0x77c00c860504ae 0x21c02d8243048e 0x17ea00cc5f10be6 0x5ba02dc2af072a) (w 0x6340c586050206 0x127400c85f3032e 0x21e2f884a70c02 0x95c0e2801b0311)) (q (w 0x208c1098513010e 0x18c2ff81df03ca 0x640ca818d0be2 0x219c10c40df8be6) (w 0x95c0aa81c50207 0x6342f8806310aa 0x40a0c4c5f30032 0x642f88063037a))) (q (q (w 0xabc18185f68207 0x155c1ab841d04fe 0x74e00c818b0a5a 0x30c25a80990989) (w 0x47c0e984ef0afa 0x16cc2cc822306d2 0x29c01380b303ae 0x18c0ae8219038a)) (q (w 0x17bc0cb86030be2 0x17da04cc0190be6 0x1184196848f061e 0x5440db847905ca) (w 0x3ac10c85fb01de 0x264289808b01ba 0x17c403185ff0312 0x640cb8195031a)))))) (q (q (q (q (q (w 0x17bc2f982450206 0x1e0440585fa8313 0xfac289854b01d6 0x6542f8815102ba) (w 0x15f20ebc5f30032 0x88c1b484b503a6 0x144c02f80270b66 0x714053808b03b2)) (q (w 0x40423c81d70432 0x21c0b783fd028a 0x91408181890c0a 0x62c03185ff01be) (w 0x181c3018195031a 0x12a42fc849d0c12 0x17c425386010ece 0x642f985ef032e))) (q (q (w 0x3bc23c81d680bf 0x22c06e80eb0432 0x104442a80990a26 0x18c122810302fa) (w 0x17bc0ca818d0be2 0x182430085f30032 0x10a43eb409987f6 0x15641798419060a)) (q (w 0x9fc2a8854b0a52 0x1bc02985f70642 0x21c289817d081e 0x2640ef81e51046) (w 0x17e43b3805f07f6 0x129c24e84a90c02 0x6340c585f10bfe 0x17bc0cb8603032a)))) (q (q (q (w 0x17e30380190be6 0x46c3bf825b0b99 0x142c2be8263096a 0x1d9c111836903a6) (w 0x180430481c90b66 0x8b400f80270166 0x17e4253849d014e 0x18c0ae84a90432)) (q (w 0x17bc0cb86030be2 0x17c11c824b0c0e 0x74a043c5f30032 0x98c380850b04f6) (w 0x173412b811b0c0a 0x65c301825b04aa 0x92c00c85f30bde 0x18241b482230392))) (q (q (w 0x17ea04cc5f1093a 0x15f43d5852d0e36 0x1ddc24a84b5072e 0xda404c80b38c16) (w 0x2b40e285b30446 0x181c0538217011e 0x21c289805f0496 0x17bc0cb8767032a)) (q (w 0x127430480190be6 0x189c17240998be2 0x9540b786050e42 0x17fc0aa81b710aa) (w 0x17cc0cb818d0316 0x17c424e83e50032 0xda405985f281bb 0x2ce2f8849d0c12))))) (q (q (q (q (w 0x155c38d805b0839 0x16e00c818b0a5a 0x31425b802d0fc9 0x46c02d84ef0afa) (w 0x96c12a85cd10aa 0x6e411183690166 0x23c05680990b66 0x182406e8219014e)) (q (w 0x6342f88063093a 0x8e412586070c06 0x21c289805f047a 0x17bc0cb8767032a) (w 0x17e43de80190be6 0x17c425185f10952 0xb612a82448033 0x16e05a80b90b69))) (q (q (w 0x17e008800b0271 0x1962031c3cf02b1 0x106a043c665031e 0x2c28b40998ab2) (w 0x2b6363800f0022 0x1b5a059c0110e11 0xbcc178827f056a 0x37e03087ca81bb)) (q (w 0x712075c1490fc1 0x36439240ef82ae 0xce408741038e22 0xb1c213415981b6) (w 0x62603088b682df 0x4ca0e9c0d70e85 0xb0c17f412b8256 0x79e160880c83af)))) (q (q (q (w 0xf2a106c3a30f25 0x45210ec315024e 0x74c2ee422181a2 0x1c9408f811d0b82) (w 0x18403580650b4a 0x40c2ee41d3822e 0x22c08f811d0b82 0x74c08b81130222)) (q (w 0x74e20580c68207 0xf1a119c43308bd 0x7e426942538e6a 0xf3c237425783fa) (w 0x9b60e4886084c3 0x9f6122862f0491 0x71a0dac1b504bd 0x22742dc406f80de))) (q (q (w 0x17e007805e854b 0x2122059c6d10165 0xb1e02382c1883e 0x18fc32788630c91) (w 0x4428d42d58c86 0x136217cc00f0016 0x6a402f430f8652 0x1a0a193c1830643)) (q (w 0xca633d867f0dfe 0x131a17cc6cd05f1 0xcb635986b10ff6 0xffa0cec4330339) (w 0x43407d433985be 0x16e058805a81f7 0x1242042c1f90109 0x384245410d8292)))))))) (q (q (q (q (q (q (q (w 0x74e13881d2867f 0x1221a2c70f0e31 0x22c07d40498232 0x3ee02084828117) (w 0x46605c80b50271 0xcec1a1827310ad 0x4ec12443438ee2 0xaee2c782ba86cb)) (q (w 0x11a21d1c00d01f5 0x144411a84b107ce 0xcac1c0875b0a7a 0x1ec136807c875b) (w 0x9b61e783d080f7 0x175a18dc31b0ce5 0x8621dec6750742 0x1ae20b2c1f502ca))) (q (q (w 0xd5c44281f584fe 0x1aac1b485c6878f 0xf460aa874c8797 0x21e21f3c1e50275) (w 0xda42e24005800a 0x1a427343ff8d52 0x104e0dc82fe881f 0x17a1dac15d0769)) (q (w 0x5541db441f831a 0x2d419f8218876f 0x6c42b5433f83ca 0x1a40e1842505fe) (w 0x146a034c199058a 0x562162c33f0e9e 0x79409c415984b6 0x147a212c247048a)))) (q (q (q (w 0x5ba213c0e101b6 0x794124416f8332 0x19438a442d832e 0xa7614e8290885f) (w 0x110e07080e50a89 0x452224c1210ef1 0x1e7c227c249042a 0x10a420d446b8336)) (q (w 0x123e023886e8917 0x9820b2c77b02c9 0x65c1b242618656 0x7541db4365885a) (w 0x9d417087d6876f 0x1e3c17e826f0923 0x7540aa81c085fb 0x1e8c0d5819c892b))) (q (q (w 0x11c0068482833b 0x1092258c441084a 0x1f2400c44c59136 0x11401e878689b3) (w 0xc3e197830e807b 0x107a277c1230225 0x107e0e281c702fe 0x922283c0e71009)) (q (w 0x3b42414513832a 0x11c41ca4483801a 0x11c6071887a872b 0x152e13982e10de9) (w 0x15ae2f683df10e9 0x116a2b7c22309c5 0x9221efc3df07c2 0x19c4384575842a))))) (q (q (q (q (w 0x166616184828b07 0x45217ec35d05f9 0xb3417d8581017e 0x73c3c442fb8f1e) (w 0xe2e1c5864e86bb 0x16ce07080e50a35 0xd722e6c49703d5 0x39402c435d84a2)) (q (w 0x65c100870a80b3 0x33c0fd80a28403 0x177a051c01b0196 0x18aa065c5c30236) (w 0x14ec0f141fb85c6 0x14e615a853885c7 0xd7212ec14504b9 0x75407745eb8616))) (q (q (w 0x17b60ca813881df 0x174615a85d106fd 0x84409d801f038d 0x1d417a401f83ca) (w 0x17be192835880eb 0x37615a80dd0d55 0xb3a2f9c1cf0b59 0x39445042cf887e)) (q (w 0x1e943b981c68beb 0x1c425382170172 0x1d3c10a85f4842f 0x18ca10ac4cd0592) (w 0x20941c245f58246 0x1cec3ef45f788de 0xea61d4825e8bf7 0xe4c3bd84c5074e)))) (q (q (q (w 0x82610482488727 0x17ea0dfc355037d 0x3a2fec71b08f6 0x17fe0ca87b3117e) (w 0x1806297853b06fd 0x11bc23481ef0255 0x79407d813a8257 0x3a425881ab0492)) (q (w 0x1fbc3dc879081f7 0x1cfc431413b874e 0x58425d44b18b12 0xa2c38683d88c07) (w 0x180e3a780710c06 0x794212816504f9 0xcdc05280968c0f 0x2960ae84ba812f))) (q (q (w 0xc0219bc3c10601 0xfb2305c2890212 0xf121f6c423086e 0xa762528361053a) (w 0xab221bc32b0709 0x59e0b3801d0376 0x123c16684130341 0x102c41b41bb8352)) (q (w 0x117c3fc8461087a 0xa843c742338466 0x189e2a081e28827 0x11c241462b8abe) (w 0x13341f944838342 0xe9c3fa43f388ee 0xa3c029822088ef 0x8a41e442218682)))))) (q (q (q (q (q (w 0x1cac12942298252 0x5fc0f9805e84a7 0x74c1238245097e 0x10fc39a84cf0816) (w 0x1064449858883a7 0x67e241819e83e7 0xd0620c855d0701 0x9c3128741045d)) (q (w 0x6740dc83010a8e 0xb343d1805f0552 0x20cc16f83b9059e 0x115440884d109a6) (w 0xf7c205840d0972 0x67624d82330992 0xbfa117c49d0ca9 0xd62119c4dd05f6))) (q (q (w 0x8cc2f842a98656 0x116c21e849b093a 0x67624c819d0e3a 0x6760ce821d0461) (w 0x6720ebc06703ad 0x207a0cec3150f86 0x104210ec42105ba 0x37417842318306)) (q (w 0x49402c872481bb 0x170433985f90e8a 0x62432040598236 0x17e402c85dd0ce6) (w 0x17e4081864080b3 0x1cca02cc0590b4a 0x7dc2694103824e 0x1024063412584aa)))) (q (q (q (w 0x100a0c4c735075e 0x1db416b417182e2 0x13ec121423384f2 0xad41c24279848a) (w 0x197432c86650656 0x13c3e142cf8cd2 0xbee02787c085af 0xbec3e884dd0899)) (q (w 0xb5e176866105ae 0x6ec32a882d0485 0xa8426784ab068a 0x211c1418285050e) (w 0xebc1d987350f1e 0xb5c18a866105f6 0xa1e13784128507 0xa1c3c783f10c31))) (q (q (w 0x60c0bc87e8850f 0x1ff414381fb05be 0x49c2f84179862a 0x5e41e487c106f6) (w 0xc5433082d70506 0xbf20c1c27304de 0xa1c3f941fb894a 0x5e43e081fb0306)) (q (w 0x198418a82d70506 0x146028865482f3 0x60e40882df1069 0x1c24d84970685) (w 0xbb41a141fb8012 0x198a141c009000e 0x199a143c66b0f42 0x21d4297866d0576))))) (q (q (q (q (w 0xa141f883570756 0xe5c330827b05ee 0x1264335849f0cd2 0xcdc33284a50cb6) (w 0x44405380ab0406 0x12642528389022a 0xbb439382df0596 0x2fa142c2df0596)) (q (w 0x10408a8111024e 0x1062528389050a 0x1c3444f80250119 0xa1632a8639017f) (w 0x2ec05b835f0e79 0x127c22b42bb8942 0x1e4216bc19506be 0x125c1f9875707aa))) (q (q (w 0x83216fc071093e 0x6761768661033a 0x199c07c83a70cd9 0x155c2ea858d033a) (w 0x10741cb816301fe 0xf3c3f88791055e 0x198c25587570f0e 0x9240c581110cc2)) (q (w 0x1cf404782df0cd2 0x199415d84c3011a 0x1d0403882d7017e 0x1041ad40ff8ea2) (w 0x1cd433640418cc2 0x10432e84630bfa 0x10624c866b0cc2 0x58e27481c904c5)))) (q (q (q (w 0x22141fb8537038a 0x1043c8865d07b2 0x3fc24c8203054a 0x16e404782df0cd2) (w 0x2ac39e808d0496 0x130c08b865b017e 0x44405382bb05ae 0x10603887510e82)) (q (w 0x2ae22c817d03b1 0x3fe24f814f07f1 0x199a0a7c3110b0d 0x53c33687cf062a) (w 0xf3c20e85570aca 0xc1433086690956 0x125c0bc414f8cc6 0x19b4243873682f3))) (q (q (w 0xa940bc86670e2e 0x53c24b866b0406 0x77405580ff0cc6 0x198405f86650ede) (w 0xabc16e81c90e82 0x1c4088807f0606 0x1bc0d4818b0caa 0x2bc013822d0f16)) (q (w 0x1c3a087cd0176 0x2ae0838050804f 0x3a43d340af804e 0x48c078414f80e2) (w 0x1c4386865482f3 0x804239824282fb 0x52442887b103d6 0x1fc1e0831503b2))))))) (q (q (q (q (q (w 0x22ec0ab81970e16 0x2bc089817d0052 0xa43ce817900e2 0x9c004800702fa) (w 0x5e603880af0226 0xc1418a835d0ccd 0x167c14c88290cda 0x44c330807f03ba)) (q (w 0x36c2ea8463015e 0x199403881c50cba 0xf64014806f047a 0x19540bc800701d2) (w 0x125c2b540af804e 0xf3c21586690cce 0x14fc3d6841d0836 0x135c41483830cda))) (q (q (w 0xbfc0c182e1055e 0x62c11e80af0376 0xa4331806f038a 0x118c2ea82890516) (w 0x3a406d865d07b2 0x3440bc86650caa 0x9e0388007004e 0x9e01380410ca9)) (q (w 0x30c16780f506fd 0x14dc29784f10a76 0x80c152832b0e36 0x127c24c86690cd6) (w 0x196415a865b0b72 0x17ea020c65d0cca 0xa9427e835708f2 0x196c2dc866b0406)))) (q (q (q (w 0xd6437c8806815f 0x125c334832b079e 0x198c13f80af01eb 0x196c332818b0082) (w 0x2dc04780bf0492 0x45444c80a7011a 0x197432a87510e8a 0x23600680270cb2)) (q (w 0x100408a82850ee1 0x9c006808d01c6 0x1d4416b874e811b 0x236046873d0caa) (w 0x196424f82830081 0x208429b4041822e 0xa9423a8357048a 0xd0c0fd87710406))) (q (q (w 0x23e32d8009000e 0x149c06280750281 0xd5c29b853309e2 0x196c2dc8203054a) (w 0x23c32e80f5056a 0x1994020866304fe 0x45c0038659017e 0x8b40e4865b014e)) (q (w 0x167c0e3818b0caa 0x49c09480bb004a 0x2340138111022a 0x1062ea80ab004b) (w 0x87c01881cd02ed 0x13d4172804907f6 0x78c2f585430cce 0x197c33683a104a2))))) (q (q (q (w 0xc633286110cae 0x78c20d84291051 0x1d615a872d0aae 0x87c42e83970091) (w 0x195c32f8263054a 0x12ca047c5b90c22 0x19ac1528479068e 0xe6c1cf885d09aa)) (q (w 0x7b43088657072e 0x10a444886688157 0x2be20e841b079e 0x217426a84890955) (w 0x13c192839706c2 0x157c2a0838503c6 0xad40648031015e 0x19940c5818d047a))) (w 0x198c068870b0386 0x63 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,19949194714727321077628934),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1515673),(12,158),(15,56524034381555443589898378),(17,8670960626971994349742),(18,6715403060186576961565),(19,113811668721823),(22,1139513522210095258),(23,16617053857904989653505839888341221385),(24,94626456121561069140968107337378419223434274406657298122148028422),(25,3122240455364105195389349438561857214248787978),(28,827043686533867342118183862342),(30,8486466158036507517062),(32,6715403060186711253134),(36,3166841946425577600608726120151796729356886022),(38,703177750965524787600633831443),(39,1777846),(40,1491104),(43,13691846830),(44,14362001441),(45,824246153117777944),(47,1026919682631098536),(49,284758551638698843234070356047),(52,9298240006266692165771),(55,932341341542989959),(58,8377100686772983993641977763831834),(61,673512227711312025688995889160),(66,1139542662825058485),(67,100953939941889617062133774),(69,10403111055),(70,6715403060185771589661),(71,239478372735656586713478924369960151650133863443865606),(75,329429556983314167756427346892381201023123),(76,1878060425422651434),(80,544757696257681158551681302668),(81,4381525409328206670678544033636487),(82,56524034363536646295699598),(85,4192884494319732302540029647459459301290377245),(86,1035926881885814886),(87,7342858731008012047828768749338666),(89,1089970077414260850),(96,1135028616763613340),(99,1085495068847669424),(100,100067639132328),(101,981870490875019297),(102,972865490711134356),(105,129207784546474),(110,827014676889547573699134742542),(111,1085463728873529489),(117,136351858401432),(119,1085463728806281351),(124,14020088508102268911645),(125,4908885406505342495075719082795142),(126,76170370389031857075880091),(127,1053969871657287846),(128,9335151511563211866284),(129,1139536063943139481),(130,1053937981860438159),(134,9335169527061702738093),(140,824252750724522122),(146,1139540460647653546),(149,7504776309786915115847247598993426),(150,80273610948643),(153,168228769128466),(155,91819019944070),(156,94018043199622),(157,626470807971126882135711146130),(158,1139543212648366256),(159,14499591230488700059682),(160,12322906976431257542726),(167,542280306608327932596611932298),(169,161630893957126),(172,1139513520800653469),(177,1950155949457473568),(178,467997858884264306003884032134),(179,574473699432974587808892387495),(183,1058470171944280203),(184,2271889873848535090615370587144226),(196,9335137995816125046960),(199,12322906976431257542670),(207,73148646149317538956542123),(208,1053937981860438154),(209,1053944578930204810),(211,1139543212648267957),(217,136355885244596),(218,1135037410910306460),(223,623978908149531051570102501518),(233,42041886290876859443199449869384638618),(235,986402681496264843),(238,130307833077937),(241,12765628834750780792858),(243,1085496717511090311),(244,309521584070549423609386082330),(248,9187564045973885362352),(249,2190765187496243285937433220562958),(250,8486484108109022879815),(251,134702725243050),(255,626472622208523650349258932401),(257,1117010367547113561),(260,842274847426166938),(266,71032435610619941236367519),(267,7896138809287613079703),(270,8707921672962785812686),(272,3225274543752818964565806073634890),(274,1761466),(276,1026941675547910289),(278,96768768532615),(279,2039994),(280,1117024664621465777),(281,8892357585203552157872),(282,3449203),(297,1139543212178473120),(299,139104060121269),(302,851282595698516124),(304,111829881547431942942285874),(307,2028466290842674116885172300431366),(310,284758551601751309691830812694),(316,8633923006042299809964),(318,9298001285247925452954),(320,27808651527896491276943374),(323,113648177664763679797346360),(327,284757342233196325944452268058),(334,66498890040633829566365830),(337,819751896721760361),(338,136351656902713),(340,12618090910408099020822),(341,1058466322915647630),(351,1085496717980950733),(352,1067466375008968842),(354,4868241350068433632791428345151600),(355,130305953980587),(356,71032730812578761746538634),(361,1504253408134668358),(362,846824135369770964982606528599),(365,126941195970631135958482956),(369,15385066493217537122330),(371,34760011924705551143452694),(373,900821640501395593),(380,1080962878159519856),(391,19109680895795185690677187267669344262),(393,596756620066319953411897024646),(395,10738180177),(397,1117010367815549017),(398,132506453704913),(399,11678187609),(400,1026919682966642856),(401,72543260834744847966658703),(403,1049464069583937707),(404,113648177709826069249294392),(406,940910601334199779885021052988),(409,8080642281020750913695),(411,995409330391228558),(412,128657693171867),(414,9335151511563212128460),(415,6899911046515867771027),(416,267427390867293050354706759706),(417,599233709255209296722970951818),(418,72846340956976084891861126),(419,2454431560583041301546289728946210),(420,74959009283906837427200087),(421,27506309415048039130251290),(422,9335169527061300076717),(426,1135011021960126620),(430,37783101309053563100700689),(434,71031291808897980798419078),(437,824246703410495623),(438,788210208669253766),(439,1761465),(440,299615645461891783585207615510),(442,7305734908138730094727),(451,87421443293326),(453,1135040158682259573),(457,4442347887499695303021644349653126),(458,8929210537655118545042),(465,73148092724462484783751307),(468,9298154429076471185580),(470,2454458798891384087102366346305562),(472,4908922546521090517159659511070923),(474,8080498159235068321947),(475,1085468127255666827),(477,139104060383445),(478,981886983818158173),(483,846820508149126327687409426454),(485,8634040080387332194393),(488,8670811988390934077609),(489,1859799),(497,64685206127272410331078795),(499,842273747645841542),(502,76170997623352613229904026),(506,15235178663),(511,8486466127797655748697),(512,986404327542382734),(514,7302553858654636807934968194465862),(515,824246153117778006),(519,8671005660219421614219),(527,68915671633582329186009230),(530,6936818045460759527558),(531,6899798441129537486876),(534,8670811988390866796691),(535,7932924206644854997131),(539,12765664862997775466522),(540,76473708765686172980248776),(541,2332742054721546701969483549163546),(544,986391685037899935),(545,9150427321111833264248),(546,1080994218401956012),(547,1135037413930541228),(548,824246153520562329),(550,9298244509316563935374),(551,6899906535768341037198),(553,13577312602188029493265),(561,8634058125027780444298),(563,6899884020519520125071),(565,71032730672954527035113611),(568,990912328840241299),(571,626470808524551736640463814860),(578,1139547611231781052),(581,1630433364417265706),(582,842264950210781318),(583,114363102224523),(584,74962293182692814099144904),(585,1117027414004367540),(586,1085468127255675049),(600,284757342233196325944519417870),(605,6899834472126385078406),(610,6936818045462168944774),(612,2040035),(614,1859767),(620,986390583378526342),(621,14499438098204019736582),(623,15089733908562725388294),(624,1139531665762648237),(625,37783396492986990253768733),(626,3481969),(627,8671005660219421343883),(628,3547457),(629,37782916774058281973399612),(630,3547409),(631,87421711728782),(632,3547417),(634,3547421),(635,14499591248083033849922),(636,3219763),(640,14942313105852063088706),(641,1026919683100868776),(642,80273610948675),(643,986402128519151755),(644,80273610948709),(648,3449209),(649,842270998598467723),(650,1094477526070542490),(651,1035908187906162790),(652,1089951383434608754),(653,1080944184179867760),(655,702641815480746012),(656,3023183),(659,3481935),(660,3514703),(662,3383639),(664,3449175),(666,3514711),(668,109412398870107956041179215),(669,3416411),(672,3514715),(674,1116972981198831736),(676,3383655),(677,8929291605748087439565),(678,3449191),(679,3481959),(681,1425494),(683,3383659),(684,3416427),(689,1053922586415644778),(691,309519165923766794971811274812),(692,3088753),(693,623996742093032377856596467912),(694,32342381650910976496189482),(695,37783396492986990253547545),(696,119859049332826),(697,102266662387880),(698,842273747041992855),(701,139102919409811),(703,1135037413930401964),(704,114363102093451),(705,1058460275534192779),(708,12322888959833724805134),(709,9335169526511208620205),(711,3416445),(712,1035947225669755014),(713,76171182131347190535807180),(714,76171219020309195453202601),(716,8929210537655454359691),(717,76473487157030168680571050),(729,8855279415932480438384),(730,684627416971264024),(742,9187325328253854843050),(744,32342160285473544417697806),(757,37783101309053563033591825),(758,842269349062525062),(759,1540347076876484630),(761,1089950282312196145),(762,102815008792726),(763,34760233285631686878838810),(767,68915671611061580860604555),(768,1544785255830536266),(769,571994192244809000157428498567),(771,41874475130959381266519405330233901190),(773,64987437582154625537237127),(775,95667310641286),(777,87421509361679),(779,102264380407942),(782,927821796849270862),(783,963869287847886934),(785,981864992377716826),(786,981886983818403975),(787,15827788350986566361114),(789,13392818133256905547802),(792,720663362090942603),(794,12282347634),(795,1135006073687965820),(851,7490202348875288789131),(874,788217906391629963),(888,76473450479738995181469900),(889,196819561537603),(891,113813011112078),(893,2941249),(897,824254950485901447),(898,114363101986891),(899,1425522),(902,1058448728514674830),(904,788217906391621767),(905,96217938968721),(906,968374535870169230),(909,103367622207080622914215958),(911,1139543212648317130),(913,932341340871843994),(914,963850593868234838),(916,824246703410618515),(918,3383643),(919,3121499),(920,1134987379708313724),(922,139103523545288),(923,125358554357967),(924,16980418780),(926,100065357152390),(928,932341340804694166),(930,102815008759955),(931,986391133402873998),(932,87420772114510),(933,842260551895662682),(934,1058448728581857446),(935,842269348257251467),(937,1062963873483980912),(938,3383631),(939,38884584370724171464149310769110007942),(940,2842967),(941,34760011924706101771681818),(942,1040432130981970062),(943,8707682954685549502481),(944,8929260079443331440723),(945,842269348726947979),(946,138550143320125),(948,932347939015483531),(952,8634062630277010899082),(954,846779546565034131),(956,824246703410593945),(957,102816753819802),(958,13872496542212319518776),(960,3416435),(962,933974),(963,8486466158039661658246),(966,8633913992245169733770),(968,990912328639144095),(970,14020088512500852293692),(971,990912328102273183),(973,16242229475),(976,13872496541113814548536),(978,6752296548333794738314),(980,34759975017706604842237978),(982,3481963),(983,1139531663749259406),(984,103915594293390),(985,96218677321870),(986,11678261393),(987,8633913992245169840270),(988,1103514963975757970),(991,6862977020473640075402),(992,132505916866767),(994,113810124980367),(995,96218408665137),(999,13577366650333239574576),(1001,936862535503962271),(1003,74962293209726508034818248),(1005,6789226075725204021383),(1006,1053944573493633099),(1007,13872496542762007986201),(1009,113643639274792352479641625),(1011,932356186829086879),(1013,824246153319178382),(1014,9335169527061367455961),(1015,139104597270716),(1018,599233709292125307270466224332),(1019,986391685037965471),(1023,32342381650910976496230442),(1024,35063091961364546388115530),(1025,284758853980834210783664201807),(1026,932332544376094859),(1027,13355924648408021327914),(1028,11678261401),(1029,13651113095330339184727),(1030,132505044336775),(1033,13208413754460270772294),(1034,11678261337),(1036,71032878431571747421151432),(1038,9335169527061367455956),(1039,8707921672962785788108),(1041,8412557571359201657000),(1043,1022417731398590602),(1044,8707709979582654013469),(1045,8929151952371149840465),(1047,98967724851368),(1049,69521130771167260804972683),(1052,11678261405),(1053,824254399991963786),(1054,1062978719844114637),(1055,1089975025887764626),(1057,846779546095444141),(1058,1053937976423866443),(1059,132506990485703),(1062,1139543212648243401),(1063,1058449279075721355),(1064,1139539913106481325),(1065,12618036865563303231567),(1068,1657386792259280913),(1069,9334903784443359903912),(1071,1745070),(1073,103367400792108542938767439),(1074,87971601760283),(1077,8486479672687237652682),(1078,1139544860908953803),(1081,9335169527061367193780),(1083,1094477525197996179),(1087,846779546699489450),(1089,936862535436583047),(1090,12618090910408166268950),(1091,12618090910408166268998),(1092,824246703410593939),(1093,27808651550416138681237526),(1094,139102919295093),(1097,2974031),(1098,824246703410585742),(1099,37783396492987540009615416),(1103,1058448728716075162),(1105,986403780672577695),(1107,102816485294234),(1108,71032804599555056316268682),(1110,1058449279075868826),(1112,101716571013289),(1113,120960977551507),(1114,87421711761550),(1115,102815008792718),(1117,936862535235526815),(1118,788217356300238983),(1120,824239005419749478)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872410,get4 s1872410 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872410 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x115439a83bf02cd 0x95409284d503ba 0x198406481d903ee 0x1cd41df82ac816f) (w 0x173411880bb8782 0x5240e887b10f5e 0x2de0db8661016e 0x2fe131821f0091)) (q (w 0x78c2a184e909ea 0x2dc33683a104a2 0x184432b865f0cca 0x2de0e4859f022e) (w 0x92c1f786fb04c5 0xa9432d824304fe 0xf3426483d307ea 0x7240db80b70592))) (q (q (w 0x7401486630062 0x19640a8816102ae 0x45c0688015000e 0x7632e85b90b3e) (w 0x93c2af80ab0c4d 0x142c15a808f015e 0xa603a857d09e6 0xc61d08251017d)) (q (w 0x12dc13d83fb01fd 0xa94101865b0f52 0x126425286690cd6 0x20a4171408f893e) (w 0x9ec0a084290a46 0x199c015830b08a2 0xa419081d50302 0xc4336808f0cc6)))) (q (q (q (w 0x142c27985650afa 0x72433282b500ea 0x714386818b047a 0x3a432e801d038e) (w 0x45c2cf85b90caa 0x1040898713070e 0x23400a802501a2 0x184432b865f0cc2)) (q (w 0x762ea80270cb2 0x19439e80e10ca9 0xd12012c01d00d6 0xa44150866704e2) (w 0x98c1b081c9039e 0x91c124824b012a 0xc943ff4029894a 0x9ec1e28361072e))) (q (q (w 0x14a404382f5060a 0x196415a88070abe 0x12943318665079e 0x19740cb83510f0a) (w 0x42c029818b0666 0x740138655009e 0x211c333404180a2 0xbcc336830b099e)) (q (w 0xe5c13d82910f2a 0xa741b087550b1e 0x92c04a850b0a1a 0x10412382490052) (w 0x19439e8053009e 0x1954085811700d6 0x74030859f004a 0xa9433583510f0a))))) (q (q (q (q (w 0x129402881270936 0x1d4a014c0270cb2 0xe94336857f0bd6 0x19941cb83c1074e) (w 0x1e5c1d883c48083 0x9240c681b90082 0x19643b88331012a 0x195403580650e7a)) (q (w 0x1842cf802500a2 0xa401385d5003a 0x3dc017807c8083 0x13b429d838501aa) (w 0x14ac291839b073e 0xbe15a82f10ba2 0x132c0c481d30955 0x6340dc875f088e))) (q (q (w 0x199c18283c50cc2 0x72c0b840758616 0xa9423f84b704c6 0x198c24c866b0406) (w 0x92c0ed827f08da 0xa042748511046a 0x150c29e82470492 0xf141cb837f00ea)) (q (w 0xbc18283090616 0x10432e832b056a 0x184432b865f0cca 0x45c04080530cb2) (w 0xa432d81270b72 0x1842cf80510caa 0x1ac39e80250baa 0x1194013801d00ca)))) (q (q (q (w 0x1d340b18578805f 0x13241fa846f054a 0xdf419582c9079a 0xfd40e0404183b6) (w 0xe9c12f835507da 0x254020865d0722 0x22b444f824b03c2 0x49c08b802f032e)) (q (w 0x14432a80290cb6 0x194035873d004a 0x1dc2017c027003a 0xa1c1514041866a) (w 0x1564288841b096e 0xad417a85230a4a 0x9fc33280410cba 0xa940c581970372))) (q (q (w 0x21dc331866b0406 0x14c32c849f092e 0x13c01740418cb6 0x195401480410cd2) (w 0x1cf40128051024e 0x9c00e806500d6 0x740918050803b 0x962d98018803b)) (q (w 0xbe40fc82c50c09 0x92013c15d02aa 0x84c124402982ba 0x9e01381ab0052) (w 0x94013815d0989 0x1d3c302402582ba 0x22c40d782f8804f 0xa601281f90382)))))) (q (q (q (q (q (w 0xbe0fc849d046d 0xb2a020c2b50441 0xe4c1d381b310da 0x97c02086bd0ee2) (w 0x454087806b0246 0xa411e87410d36 0x1ba425383690db2 0x5fc1e8822b0dc2)) (q (w 0x12a4356802f0286 0x4c0fc85c90032 0xa601384a30dce 0x146c0e3806b0031) (w 0xa410c81e50472 0x17da014c027004a 0x34437082b5079e 0x454386869b0db2))) (q (q (w 0x146c035806f0eba 0xcac01381db03ca 0x1ab401484410d7a 0x9425186e70952) (w 0x13e43f8218805f 0xbe0148025005e 0x79411f88bd0a35 0x2143754027804e)) (q (w 0x179c35e841f09c6 0x36c074836900d6 0x172412286e90b66 0x86410d8013093a) (w 0x1ab40178197004e 0x1b9c36680190952 0x9601480250946 0x2e428d85b30a25)))) (q (q (q (w 0x9e3028025016a 0x71c00f80650c09 0x7e01280270422 0x940ca81190c09) (w 0xcac300401f803e 0xddc21c4025910e 0x744281402786e6 0x77c24a81c10053)) (q (w 0x14613f82a8805f 0x1d61d9825909c1 0x192c324826d0c85 0x1d8a03ec64f0c82) (w 0x65c211406780ce 0x23618582f2810f 0x23e0bd877b00bd 0x7143b4822d026d))) (q (q (w 0xabc3d4409580e2 0x61401582ff04f6 0x56c328821906d2 0x96411d882f093a) (w 0xae068863b04aa 0x2ae39b88831031 0x9e403a888300ad 0x191c42f87370c76)) (q (w 0xabc43583c4815f 0x15041c08385072e 0x2bc0ed846f0aee 0xac055864b079e) (w 0x44c30586410656 0x190c41d87c50c1e 0x34407480e501c2 0x1cdc08185b70c9e))))) (q (q (q (q (w 0x129c324864710be 0xda403e402b8c76 0x190409d865109ce 0x1c54053849d1076) (w 0x76c0f287c5022a 0x191c08185b7048a 0x1f6015863b094e 0x79411c87c5089d)) (q (w 0x123c41d40ab8c76 0xe9c01140af822a 0x1f14082883b012e 0x12a412480af0e92) (w 0x95412d82590156 0x217c39b802b00fa 0x18ec323863f0206 0xe2c1d640238946))) (q (q (w 0x127440a86410ca2 0x194c1d086490952 0x174c251864f0226 0x39441d87c501b6) (w 0x34407480e10c86 0x129c00c863b0c72 0x1c141bf402b8c72 0x29c442852f0a76)) (q (w 0x191c42f87370656 0x48c2e9831f0742 0x18ec23285990c86 0x20ec05e86410ca6) (w 0x18e405a87c50222 0x9f203ec6390c6a 0x10940f281651072 0x201408a806d0f8a)))) (q (q (q (w 0x18e431d807d021e 0x1b430387c480fb 0x11240588805022a 0x18fc011802b00fa) (w 0x8e00c863b0c72 0xae12087b103b1 0x8c036c01d0031 0x30414f83c480fb)) (q (w 0x2f43d283e30157 0x2be1be88bb00e2 0x1f040af84a90b21 0x1c4312867f0f1a) (w 0x116c25e837a816f 0x2dc254801f0f82 0x9cc170858d01f2 0xe0c23182cd0e5a))) (q (q (w 0xe1c06885810672 0x1c41be80af0e82 0xabc45d80f30982 0x76205bc4150fa6) (w 0x1f6c0bf849d0fae 0xb840e2818d047e 0xb340ae860300de 0x3a43a586b708c6)) (q (w 0x1d042c087d300e2 0x1e341da8674817f 0x1c43a08581017e 0xf8c0eb80aa817f) (w 0x2dc05f80bd0f4a 0x3cc2608071082a 0x75c3d240ab9176 0x2de03880bf0d76))))))) (q (q (q (q (q (q (w 0x1d04386815d0e95 0x160c15587a50cea 0x1c3205bc071016e 0x9c407e40c1814a) (w 0x12a425385910526 0x1e943a080c10c4a 0x13040388583057a 0xdf43e988bb01e6)) (q (w 0x1240e680308193 0x150c00a84e909ea 0x3842e3838306da 0x1d3c3a0838701a2) (w 0x1b24316868b015e 0x1c408e80c90cfa 0xabc12880f30982 0x2be05580b70fa6))) (q (q (w 0x16842c187a50181 0x1c405580af0b56 0x103c0cc875c8157 0x2be03880bd0f4a) (w 0xabc263872f0709 0x19cc3c384790656 0x24c04484a9069e 0x164c33a80f10c4a)) (q (w 0x1a0403484a70f36 0xf0433c84a30e6e 0x44c06080d10786 0x130403880af0e82) (w 0x1d5a034c315061a 0x1d041b680e30952 0x1f6a064c0710f4a 0x63411f81d902fe)))) (q (q (q (w 0x57403781c50f1a 0x1be03887a50e82 0x1be03784a70191 0x168433e835d0cfd) (w 0x1ecc108802a8193 0x254072819500ce 0x34064802b8e9e 0xc1418a806900de)) (q (w 0x64038807d0156 0x19e12880f30046 0xae00680710055 0x14b4339827b0bdd) (w 0x10bc3f3838f014e 0x39c16185070aca 0x19fc1de81cf0f9e 0xc5401585a10cfa))) (q (q (w 0x6403e8023060a 0x1f040154069872e 0x2f43ae86750b22 0x22ec05f848f03ae) (w 0x1c403e800700d2 0x1a61cb80230032 0x1e940378315017d 0x64038807d00d2)) (q (w 0x13342c940698046 0x3041868315077a 0x1a420a80af016e 0x1c403e80670742) (w 0x3cc26080230032 0x18c407285d680cf 0x20ca034c0710e46 0x1d7418a8313089a))))) (q (q (q (q (w 0x48c2eb81950056 0x2f43d280af00d2 0x130400c80710172 0xae011807d00ce) (w 0xc54406849d0ad5 0x147c03784630c06 0x1d3c06080e901c2 0x1d0408981230bae)) (q (w 0x1c426080670056 0xae011807d0032 0x9cc3e0849d06f5 0xdb440682cd0672) (w 0x3a4070806f08c6 0xe1c3a084a90182 0x9743f7406780e2 0xe340f387b903b2))) (q (q (w 0x1e343df814f074e 0x57431284a9038a 0x44c09187410012 0xd3a034c4a300e2) (w 0x1cdc1e1832908f2 0x22ec19b8511062a 0xd2c1c2827b0a7a 0xc6c19582af0446)) (q (w 0x127433987870d06 0x24c04486750952 0x129c034836d09b2 0x16ec34284a30d02) (w 0xe1c08980670cf2 0x19e3a080d100e2 0x1bdc3ae84a90525 0x1c02280430fce)))) (q (q (q (w 0x1e038874100ce 0x85a022c6a70f0d 0x15d2003c007017a 0x1a033c0e5032a) (w 0x8c00c807d0056 0x10c3ae803c800f 0x123c03f81c48057 0x1c8c022875d02be)) (q (w 0x2e405e87a50056 0x64003871300e2 0xd02003c07d0046 0x135412b83970852) (w 0x1a7c1b484e30d42 0x12742df81fd079e 0x86c009841f0d2e 0x1a743ed84a70656))) (q (q (w 0x128c0c5823f047a 0xdb42ed815d038e 0x3a407080db0d22 0x12a4347869501a2) (w 0x1f433880c10d32 0x45400380190046 0xc8c1e2402b8032 0x9cc13887ed08ba)) (q (w 0x98c0e5812a807b 0x15842ad84e9046a 0xcac01e84290832 0x186c3498691012e) (w 0xf3c125821b0d1e 0x227c34c84a30d3a 0x16fc08f81b90316 0x5a403085a30026)))))) (q (q (q (q (q (w 0x1274091827d0176 0x61403584a9052a 0x6ac3bd805f030e 0x222434a82090eea) (w 0x8c19f84a70d2e 0x19c407081e50102 0x11600c807d000e 0x1e5c23882c11039)) (q (w 0x48c13e80bb008a 0x222402f8187030a 0x1274104877b0356 0x129c14a84a30eea) (w 0x187407081e5067e 0x12a434a802b00d6 0x8c00c80070ce2 0x8c00c874f00fa))) (q (q (w 0x1872015c0070ce2 0xac05c80b500ce 0x8c03e80070ce2 0x5242cd40078032) (w 0xae05c81148047 0x19e074804580d6 0x18ea034c0e5084d 0xa04003406f90b6)) (q (w 0x1fe174854a80fb 0x1a040c48d0031 0xde4013409386e2 0x25621d8006804f) (w 0xc3a055c0e50bfd 0x46c01840af84d2 0xf601e881c8063 0x2aa05bc0ed0745)))) (q (q (q (w 0x3b428940ab80ca 0xbcc0fa86a2817b 0xc9c22d40bf81ba 0x34c21a821d08be) (w 0x16ec11186828193 0x32606486f081a7 0x356403889305e9 0x3762eb82510d09)) (q (w 0xbd2014c1d50051 0x6a401140ed80a6 0x19540d781b1090a 0xf3c4094023893a) (w 0x124c19e40f184fe 0x15a079c26f04e2 0x3cc0d880751086 0x96426b843f10a2))) (q (q (w 0x21ca02bc149093a 0x12741a64075893a 0x9640a4807481e7 0x19441fe806280eb) (w 0x192432586410c86 0x1c32684a90e0e 0xe5c24e82130382 0x1d40d881ad0486)) (q (w 0x3cc02b83a704b2 0xc740f84075894e 0x10fc01183af0e6a 0x52c02b8075021a) (w 0x16ba011c4a304b2 0x1cb42c68795093a 0x128c2d6832b06fe 0x167c25485a5056a))))) (q (q (q (q (w 0x105a02bc2510742 0xfaa03ac2d105b2 0x19ea079c17302d6 0x1bc207ac67d079e) (w 0x98a07bc433107a 0x16a4125811f039e 0x29c23c87130202 0x143c111871b0fbe)) (q (w 0x145a07cc44b0b0a 0x2c438887450e9e 0x1ac28b40fd824e 0x43c08980e101ff) (w 0x14a40c741018e9e 0x106c230855f060a 0xebc01e8429088a 0x62c0dc818704e6))) (q (q (w 0xb41248237012e 0xffc07584e30dbe 0x178c07e84a9095a 0x86c0f281010246) (w 0x1b6c08a8053067e 0x1c15a837d0946 0x64070842d0dae 0x25e33d86630c92)) (q (w 0x25c081c49d0db9 0x1fc40e40978cc6 0x2b41d384770456 0x1dc40fc825f0662) (w 0x25c35c80fb0fee 0x79408a84a3085a 0xbb428b833f01c2 0x1d3c33184a9000e)))) (q (q (q (w 0x19ec32481010246 0x122c22d407f8032 0x71c01a82a70316 0x9ec1fd837501de) (w 0x3e43d484b70db2 0x3f42e283ff0446 0x1eb42a086db0e26 0x14f429885110a7e)) (q (w 0x1d8408a80d1070a 0x12a4354815d0946 0x1c03386b9056a 0x1fc03580c10dae) (w 0x19ec01186490032 0xd633181030cc6 0x94401881cd0091 0xd436f40318742))) (q (q (w 0x150c27484f50062 0x1b5c06882b5070a 0x30408a86b90ec2 0x5403580670946) (w 0x16a409185e300fe 0x1a2436287130202 0x12a435480070c52 0x19ec32480fd0b8a)) (q (w 0x1a92018c6630032 0xf5c35a86cf1016 0x20c002403587b6 0x147a03fc1ef0093) (w 0x1942041c0b50172 0x25e2e985b70ade 0x18e2077c7950ca1 0x6425380f9803a)))))))) (q (q (q (q (q (q (q (w 0x3f62fa863a81f7 0x43c050803b1075 0x48c42f88b70892 0x185a01dc63b01b6) (w 0x28608886d500d6 0x13ba080c06b06d5 0x36430b80b900d6 0x185a06bc01901ae)) (q (w 0x35c00c87eb0056 0x185c091872881b3 0x195400c80d900d6 0x36403288b481b3) (w 0x35e00c865501ae 0x35a06cc065116d 0x22da081c0190bea 0xd64299852701da))) (q (q (w 0x158c28c82b50656 0x101c16484a304fe 0x29c05a80b9104e 0x36400382ed0206) (w 0x3b61be801901ae 0x48c45b872901fd 0x35c03680d901da 0x222a036c0fb0032)) (q (w 0x98a03ec07d0c26 0x13409580f3039a 0x13d42a7823500ae 0x14fc29e80df09d2) (w 0x7c0c581a50a86 0x159c2b6837f09d6 0x46c12883a10032 0x13600382b5079e)))) (q (q (q (w 0x101202bc1270ef1 0x15542ac854d0a72 0xbd428085230a4a 0x104029836706d2) (w 0xe641ce83cf022a 0xad413f832b00fa 0xb9a03ec019000e 0xcac02640d784fe)) (q (w 0xb2425185630a32 0x101c02d812d0a12 0xbb41be8517104e 0x2e405a80fb000e) (w 0x8440df404d8032 0x65407284c50492 0x16e00c80b900ca 0x6402d804d0105))) (q (q (w 0xdfa026c06d0982 0xcac15a85770a82 0x1c9428c856304c2 0x16e0ed81e50a2e) (w 0x1dec10c81bd0229 0xb2402d824904fa 0xbb41be84a30f36 0x16e00c84a9000e)) (q (w 0x14640f4849d0a89 0x34407087250946 0x12a403680fb00b6 0xe8402684c10032) (w 0xcac371405b84a2 0x163c0f18381065a 0x98c285850d0e5a 0x44c0e281170392))))) (q (q (q (q (w 0x1c10c849d0436 0x3040ae84a30952 0x20e068801900d6 0xe84041823f038d) (w 0x16c035815d04a2 0x4542608019009a 0x13400c805b00d6 0x1f402b85b080b7)) (q (w 0x17942ec85e10032 0x128c3cd85e90592 0x17743a782ed06fa 0x1c2f180190952) (w 0xdc240804880fb 0x201c1ac846908de 0x1eb4298823505ea 0xe1429f853d0a4e))) (q (q (w 0x179419582b5079e 0x1ac25180c10bd2 0x1f40688069002a 0x173c2ec85dd04fe) (w 0x1343a7805b0bc6 0x3ec00c80070952 0x12600c801d00da 0x1a0a026c4a30d01)) (q (w 0x1a0423d805b893a 0x1a602486550946 0x218c03ec1270635 0x12a425186730d02) (w 0x131c2c6852d093a 0x19ec00c800700d2 0xdf41de865501f6 0x1b4260804901ba)))) (q (q (q (w 0x20e251865480d3 0xc6c06988970099 0x3741be83bd0d06 0x12432a84a900da) (w 0x2224050404d8982 0x195424e804c8143 0x7a402d404d8092 0x219434084a90ce6)) (q (w 0x1a402680b10106 0x12432a85d701ba 0x126260801900da 0x7a4026c49d0ca1) (w 0x12a43bc864101a2 0x128c32787650ba6 0x12431c84c10032 0x25a034c019024e))) (q (q (w 0x1a431c849d063e 0x1a602487070092 0x18e400c83970075 0x3ba01dc0690092) (w 0x192c427824b093a 0x35c29782b50b1e 0x18e4053883b06b2 0xcac003864904fe)) (q (w 0x18ec03487070aa6 0xec00c80fb0092 0x64024806901fa 0x12629084528077) (w 0x4c409a88070c59 0x98c12584c480d3 0x172c295811f09d2 0x1abc10d80130b12)))))) (q (q (q (q (q (w 0x129c254833f0db6 0x16b441580e10cd2 0x194030869d0a32 0x1b6029807100d6) (w 0xae334802b0989 0x1c611183690125 0x1b603085f300d9 0x2f43348119022a)) (q (w 0x1afc34082490c9e 0x20e00c86ef0076 0x46410c806d083d 0x193c334819502aa) (w 0x20c016805f0032 0x1b4412282490356 0x19428c406d8d02 0x1c42e5408380d6))) (q (q (w 0x127405380b10dda 0x129c36d8083022a 0x19a425481e50d5e 0x1b434080190c9e) (w 0x1464041870280db 0x64072864f0cd2 0x1c63408091047e 0x21420f409180da)) (q (w 0x5743ed86ef0182 0x1464041803b0172 0x38432786690d7e 0x1b4400c80e901ca) (w 0x244036844b0d02 0x6e42ca80b280db 0xcfc20081ab0ef6 0x2f43b883430492)))) (q (q (q (w 0x1bbc01d86bf0fee 0x19a4254800705da 0x227c03686e70032 0x262042c6810c9e) (w 0x162435f8523056a 0x2ec182842908e2 0x614230845d018e 0x20c10c8295030e)) (q (w 0x7540aa805300d6 0x464059810f022a 0x92405582590316 0x1b6c042802d048a) (w 0x1b4444f86e3094e 0x12a4357800705da 0x1b437380190cd2 0x18aa016c64f0d02))) (q (q (w 0x10a420d8085872e 0x7f412b82b509aa 0x107c371818b047a 0x1f6c37780c1038e) (w 0x146401d87a502ba 0x39407086bf0106 0x19a401680d101d2 0x1a0400386d10c9e)) (q (w 0x1c6038802d8032 0xa401582390385 0x1b440f281df0106 0x1c401680190d02) (w 0x193c334806d0dce 0xae1d383908053 0xdea016c0490119 0x126219884d0776))))) (q (q (q (q (w 0x19aa036c1e50cd5 0x11430440718a2a 0x91c0048071107e 0x1c4036854480e3) (w 0x229c055801880db 0x1b612486d300da 0x1ac2214071832e 0x1c603880190107)) (q (w 0xbd2046c12304f9 0x157c3608529056a 0x10a416384190af6 0x61404680bb007a) (w 0x7e4087805f030e 0x9fc0c581b90eea 0x1b740368295079e 0x128c25380eb0052))) (q (q (w 0xcfc05a86b10026 0x151433581e50952 0x6403580650106 0x1b4c029800705da) (w 0xd0a01ec0710dca 0xec342405f816e 0xa6251802880db 0xcea038c4650925)) (q (w 0x11943cd408388ca 0x246232881c811b 0x10e204bc4650fe9 0x11940ff409988ca) (w 0x2ce23282d48157 0x67a05bc465016d 0x119401340bd88ca 0x35e2328394804f)))) (q (q (q (w 0x17a01ac4650069 0x6941a3405f88ca 0x194c01d864281b3 0x1b6036867481bf) (w 0x1c2bb853510c5 0xcac33d80f508d2 0x3b623c84b481d7 0x562002c1ef0009)) (q (w 0xad430e40ef8242 0x3843a584370ac6 0x129c00e40f381a2 0x38c0738616803b) (w 0x39e1d3873881c7 0x131207dc49d0cc1 0x21c03380970752 0x3a401484a9105e))) (q (q (w 0x198433c82ed0d6e 0x18dc003803b0032 0x52c0a383dd029a 0x19e1f0827704ea) (w 0xad401284af1001 0x9fc031832b079e 0x207c056861f0d96 0xbb401484a70952)) (q (w 0xf740a680070cc2 0xf8413a814b028e 0x1ce41cb80fb0da6 0x9603380e70d6e) (w 0x9400740118022 0x2e012800a801f 0x22a2031c0250131 0x940634067804a))))))) (q (q (q (q (q (q (w 0x25e0128822810f 0x8a204cc025083d 0x9412940ad804a 0x2ee01280ba818f) (w 0x23a017c025005d 0x94013408f804a 0x32601280c8804f 0x195a012c0250465)) (q (w 0x1d3c28240e78052 0x49c05887450e22 0x195c00c866f0c7a 0x13fc27c813281f7) (w 0x11bc0b6815308fe 0x1e041f786f308d2 0xd4c299852f0a9e 0x1a1c07d85bd06d2))) (q (q (w 0x9ac13286890952 0x195c13480030002 0x195c25380e70d1a 0x19fa000c657093a) (w 0x17408a4003803e 0xe001864c803f 0x64050810101c5 0xa3a02ec63b0caa)) (q (w 0x31c01480490fba 0x1d7433d80930cfe 0x2d405c86170086 0x44c069831b014e) (w 0x12a43398007112a 0x1a0c02e806d0cea 0x18ec32a80a101a2 0x33418d40438032)))) (q (q (q (w 0x22404584a906c6 0x10c03580650c2e 0x6431d86550142 0x1d6c18b84b08093) (w 0x19ec024802904fe 0x3440218053094e 0x19cc31d80070142 0x19d400c86550952)) (q (w 0x11f406c404380ba 0x3ac40183e9100e 0x9fc30a867d01ea 0x214c29987ad0a9e) (w 0x433d80070656 0x17607b81a68093 0x502044c22f0085 0x19f407a804900ea))) (q (q (w 0x162c2b981ed00ba 0x9fc046863b05da 0x1eb4293837d00da 0x19ec00388630a66) (w 0x4a42d04049895a 0x12400183fd10b2 0x139404486550032 0x19ec00388630a66)) (q (w 0x225a024c65500b6 0x1c7c02dc68501ba 0xbbc01c82af05a6 0x37201cc415000e) (w 0x98c25a824b111a 0x1494274851100bb 0xc2405740938a56 0x137c28e8039060e))))) (q (q (q (q (w 0x433b8615000e 0x2861cb88968073 0x1c7c1c6868501ba 0xe402a82f5055e) (w 0xe633a8007064a 0x14b4274857d00b9 0xcbc01c40558a6e 0x34c049805506a6)) (q (w 0x1edc24e81c90d06 0x38c00a815d038a 0x6433a8655022a 0x11c06b40398c76) (w 0x153c1f78151038e 0xd5c0b7853301ea 0x29c05a81070f4a 0x23408b86550072))) (q (q (w 0x1c33d827f06a2 0x4a42d081230c76 0xe600c8675024e 0xb2c13783190921) (w 0xe5c1d3805a808f 0xbb402388b280ab 0x1ac0328617000e 0x24a023c63b0032)) (q (w 0xabc01282f50392 0x11c15f88b308e2 0x8bc34180d300aa 0x14c03580650c2e) (w 0x18ec09181270072 0x19ec13f808d022e 0x9600c8675000e 0xff425b856910b1)))) (q (q (q (w 0xe6003868301a6 0x4a409385a1093a 0x94001867b0032 0x11e32a80890092) (w 0x1274024c07d0031 0x19541128673008e 0x129c32a80290112 0x129c32a40478caa)) (q (w 0x49c01c85a080ab 0x12a402180490252 0xc02a867b045e 0x1b201cc6550032) (w 0x124012837d0192 0x8bc02184cd0ce6 0xbb402a80290952 0x50c0d18145000e))) (q (q (w 0x18ec01c8495076e 0x1d1a012c655008e 0xe60128019016e 0x10e01287470031) (w 0x14cc32187ad100d 0x62c0c880bd008f 0x1c053857506ae 0x6401280e50c82)) (q (w 0x10432140498c96 0x192c1e780490072 0x1c320827f0032 0x39402b831f08d6) (w 0x192425480250032 0xe601484a7011a 0x1104211802b0369 0x6400382ed00ce)))))) (q (q (q (q (q (w 0x1d94050402b804a 0x643f787910ca6 0xc2c0014049804a 0x37c32180c90962) (w 0x20c01582390092 0x77c42f85f500e2 0x167402980210432 0x94176801f022a)) (q (w 0x1c32484a90c82 0x6441d84a7011a 0x88c18f80390c1e 0xa424e86510b6e) (w 0x15f407684d4803f 0x1d6c11e852d072e 0x37c32180670166 0x88c00f80d101d2))) (q (q (w 0x6417685b7063e 0x12a4320827f004a 0x194400384a70c92 0x7e01c8029093a) (w 0x202401380a3070d 0x3bc06f801910be 0x86012801901be 0x7c01080e900ad)) (q (w 0x6441d8029004a 0x1d1a00fc0390c1e 0x1c17680e900be 0xe1a010c0250032) (w 0xc7c40a80cf0036 0x84321804106c6 0x20ec307801f0c96 0x6400380290072)))) (q (q (q (w 0x129c32484a90c82 0x4543da80728037 0x3405a80e11112 0x1c176801b0012) (w 0x188a004c0250032 0xd242b180210082 0x1c084812706ca 0x145c25487250052)) (q (w 0xcfc3a784a7093a 0x2400c806b004a 0x70401780aa801b 0x1cc40ef823f0476) (w 0x20410a803b0432 0x3408780e90e96 0xcfc00382ed00d6 0x9400480190e9e))) (q (q (w 0x862006c49d0052 0x2401281c7047e 0x29400c800d022a 0x240128019001a) (w 0xcfc2f68574801b 0x6405c80250012 0xad42b1401b801a 0x145c1a48215051e)) (q (w 0x394074874b080e 0xa424e801b01a2 0xcfc00680b90162 0x1c17684a70012) (w 0x3ca004c0250032 0x1c3401480510eb2 0x2e4105808b0e96 0x2400382ed014e))))) (q (q (q (q (w 0x3600c802501ca 0x5c01b80a90009 0x201c1ac826108d2 0x1eb4298823505ea) (w 0xf3c29f853d0a4e 0x158c079832b056a 0xbb43a5812d0b6a 0x6401280e101ca)) (q (w 0x16000800704fe 0xbd4234803700fd 0xad41e7880704c2 0x4195800704fe) (w 0xf2c24e86e4802f 0x6e004801306de 0x149c3d68235002d 0x10dc097853f0a7a))) (q (q (w 0x1c13f82b5012a 0xbac1ba40178656 0x99c14b8713051a 0x2a43ad828f0736) (w 0x18b42e385e50036 0x3441b780170d92 0x54006827f01b6 0xf9404682c9000a)) (q (w 0x9400c80e901ca 0x24009800705da 0xcc38985aa802f 0xadc2e385e50036) (w 0xe1401a82b1056a 0x1eb429d878100d2 0x14dc299852f09e2 0x86c195801700a2)))) (q (q (q (w 0x3406d80d106de 0x3941f2808d0592 0xbb4012801901d2 0x40048013000e) (w 0x1d421882da802f 0x4fc02582b905a6 0x54c27f84db09ee 0x27404f809b0536)) (q (w 0x30c1f783e902ea 0x149c2a787ad018a 0x14dc299853109e2 0x1c13f83e5078e) (w 0x15c200dc001079e 0x2400985c306d2 0x7e012801901d2 0x57400c806b0f8d))) (q (q (w 0xbbc15983468043 0x144429484b70efa 0x10a420c855b0abe 0x127412b818b0d82) (w 0x1c04b800b009e 0xf3c31080090436 0x262005c001004a 0x1b0c011800b028a)) (q (w 0x92c1268251049e 0x2410d802104c6 0x64012815d00d6 0x1df41a3400b8d76) (w 0x10642ad8511096e 0x95c0c586c10852 0x1b0c04c81c7093a 0x98c1268251049e))))))))) (q (q (q (q (q (q (w 0x1c4c2d38021060e 0x2410d80070016 0x64012815d00d6 0x435d83cf0c42) (w 0xbd401b841c8017 0x54c27f84db0572 0x155c1f783e902da 0x2c28587550a92)) (q (w 0xf3c00f801b0152 0x177c2e180cb0d76 0x5400b86210d6a 0xbb404682c9000a) (w 0x39400480130436 0x6401280db01d2 0x34003827f07ca 0x18a002c0290002))) (q (q (w 0x2a41338297093a 0x13c4056859d0066 0xe6c15b853710be 0xa3c4318397073e) (w 0x9fc10d80190eb6 0x543068645000e 0x400480130b6e 0x16dc1b4804c8003)) (q (w 0x2112005c0090026 0xa4005828f0002 0x183c06f86430ba6 0x3940688007000a) (w 0x9406d80e101d2 0x129c01840018032 0x2302002c0190172 0x6401280e101ca)))) (q (q (q (w 0x201a000c001000a 0x7f40c584d5010a 0x1c04c81c704aa 0x1aac35483cf004a) (w 0x30425380290d66 0x1a8c035815d0076 0x43208725080e 0x34407280e901c2)) (q (w 0x2400c836f004a 0x402280188003 0x640008114800b 0x81c2f682488017) (w 0x4012800b016a 0x241b78641000a 0x1ec001400b8032 0x2fc0e7807900ee))) (q (q (w 0x13a4276852904c6 0x1a8c40385610abe 0x14c02c821b000e 0x92c35580610b4a) (w 0x61c104818b0eea 0x1c943bd849d046e 0x19040058065000a 0x4012801906de)) (q (w 0x242006c0090026 0x342bd8471058e 0x6142fa827d0176 0x8244448237030e) (w 0x1c94009849d0ef6 0xbb414a83e7080e 0xd9435583cf000e 0xf94000800b00ca))))) (q (q (q (q (w 0xdbc0128641000a 0x1aa401480190012 0x2e004836f094e 0x3600382b501a9) (w 0xc1418584610005 0x1c2d583cb0962 0x2c004801306de 0x541e7800c802b)) (q (w 0x56003800b04fe 0x1c0e783fd0059 0x10a418281f2802f 0x5c001845d08c2) (w 0x9fc35d85a7079e 0x5600a80070016 0xda42a8853510a5 0x5c2d5859701e2))) (q (q (w 0xc9419880870006 0xbb413f80150ee2 0x14c0058013000e 0x61c24e803d00c2) (w 0x9400c877b0022 0x2d401880090002 0x640dc801d0272 0x6540c680050316)) (q (w 0x460148025032e 0x4004877b0049 0x2401280110132 0x2cc1e780468023) (w 0x1c17680290086 0x129c10786490016 0x16dc0c5800b06d2 0x66c32580090026)))) (q (q (q (w 0x3a00ac011004a 0x54328822b044e 0x4400480250322 0x3c41d8114801f) (w 0x3e00880010032 0x14b4001857d0f41 0xbb406f80b3027a 0x2c004821b000e)) (q (w 0x4a42ce40158c92 0x228a00bc019002e 0xbd442982af064a 0x1f8c2be87550a5a) (w 0x5c001813d0ca6 0x61c3288015021e 0x64c417822b02fe 0x4c2db821b0032))) (q (q (w 0x401280290012 0x1c005864904fe 0x1dd402f86428007 0x6841e781ab001a) (w 0x241b782ed0c96 0xfc01480530316 0x40128011001e 0x1e003800b04fe)) (q (w 0x20bc1b4822b0ca1 0x192400381930006 0x4c2db800b004a 0xfc41d80530012) (w 0x1dec0088019001e 0x40048025094e 0x1e12480248007 0x2401280030411)))))) (q (q (w 0x119c25d40038002 0x82c1028019000a 0x401280090006 0x940378244800b) (w 0xc102817b0002 0x23a005c0050012 0x2c06f87f70356 0xc1028005000e)) (w 0x9400c80090002 0x1901f2 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h31 h32 h55 h59 h61 h95 h96 h97 h112 h123
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have good : Claims4 f s1872410 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u82 Z1332 82),Z2656,(R Z3975 u15 15)⟩,⟨Z406,Z1765,Z2972,(R Z4062 u29 29)⟩,⟨Z719,(R (R Z2009 u111 111) u119 119),Z3515,Z719⟩,⟨(R u82 Z1008 82),(R (R Z2299 u47 47) u61 61),Z3861,(R u82 Z1008 82)⟩⟩,⟨⟨(R u65 Z126 65),(R u32 Z1412 32),(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨(R Z509 u66 66),(R u98 Z1828 98),(R u127 (R u123 Z3056 123) 127),Z4113⟩,⟨Z804,(R u112 Z2057 112),Z3680,Z804⟩,⟨Z1072,Z2339,(R Z3902 u29 29),Z1072⟩⟩,⟨⟨(R u65 Z233 65),(R Z1494 u95 95),Z2799,(R Z4023 u23 23)⟩,⟨Z565,Z1892,Z3177,Z4131⟩,⟨(R u82 Z902 82),(R u98 Z2145 98),Z3739,(R u82 Z902 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u112 Z2476 112),Z3929,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z334,(R u32 (R u31 Z1611 31) 32),(R (R Z2910 u119 119) u128 128),(R Z4043 u27 27)⟩,⟨Z656,(R u98 Z1937 98),Z3328,Z4158⟩,⟨Z962,(R Z2218 u111 111),Z3809,Z962⟩,⟨Z1267,(R u98 (R u82 Z2586 82) 98),Z3953,Z1267⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u123 Z1371 123),Z2679,(R Z3979 u15 15)⟩,⟨(R u65 Z437 65),Z1790,Z2998,Z4091⟩,⟨Z752,Z2018,Z3613,Z752⟩,⟨Z1021,Z2311,Z3866,Z1021⟩⟩,⟨⟨(R u65 Z130 65),Z1428,Z2753,Z4005⟩,⟨Z516,(R u98 Z1839 98),(R u127 (R u123 Z3063 123) 127),Z4118⟩,⟨(R u112 Z812 112),Z2067,Z3686,(R u112 Z812 112)⟩,⟨(R u82 Z1103 82),(R u112 Z2359 112),Z3912,(R u82 Z1103 82)⟩⟩,⟨⟨Z249,(R (R Z1499 u95 95) u125 125),Z2805,(R Z4028 u23 23)⟩,⟨Z598,(R Z1900 u97 97),(R (R Z3201 u61 61) u64 64),Z4143⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3784,(R u82 Z910 82)⟩,⟨Z1182,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3936,Z1182⟩⟩,⟨⟨Z342,(R u34 (R u1 Z1668 1) 34),(R (R Z2933 u59 59) u61 61),(R Z4047 u27 27)⟩,⟨Z660,(R u98 Z1948 98),Z3339,Z4163⟩,⟨Z970,Z2233,Z3828,Z970⟩,⟨Z1280,(R (R Z2615 u55 55) u59 59),Z3958,Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1381,Z2695,(R Z3983 u27 27)⟩,⟨(R u65 Z449 65),(R Z1795 u97 97),Z3013,Z4104⟩,⟨(R (R Z774 u95 95) u111 111),(R u112 Z2042 112),Z3619,(R (R Z774 u95 95) u111 111)⟩,⟨Z1057,(R (R Z2325 u111 111) u125 125),Z3875,Z1057⟩⟩,⟨⟨Z158,Z1440,Z2763,Z4010⟩,⟨Z544,Z1854,(R (R Z3092 u59 59) u64 64),Z4122⟩,⟨(R u18 (R u1 Z836 1) 18),Z2097,Z3719,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1115 82),(R u112 Z2368 112),Z3918,(R u82 Z1115 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u32 Z1516 32),(R (R Z2883 u55 55) u64 64),(R Z4032 u23 23)⟩,⟨Z618,(R u34 Z1906 34),(R (R Z3224 u125 125) u128 128),Z4148⟩,⟨Z917,Z2170,Z3791,Z917⟩,⟨Z1212,(R Z2537 u97 97),Z3942,Z1212⟩⟩,⟨⟨Z346,(R u98 Z1736 98),(R u123 Z2941 123),(R Z4053 u29 29)⟩,⟨Z669,(R (R Z1982 u47 47) u55 55),Z3439,Z669⟩,⟨(R u18 Z983 18),(R u112 Z2261 112),Z3835,(R u18 Z983 18)⟩,⟨(R u18 Z1299 18),(R u123 Z2628 123),(R (R Z3964 u15 15) u27 27),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z1388 u95 95),(R (R Z2722 u55 55) u61 61),Z3991⟩,⟨Z459,(R u34 Z1810 34),(R u127 (R u123 Z3049 123) 127),Z4109⟩,⟨Z788,(R u112 Z2051 112),Z3637,Z788⟩,⟨Z1065,Z2335,(R Z3897 u15 15),Z1065⟩⟩,⟨⟨(R u1 Z207 1),Z1478,Z2787,(R (R Z4017 u23 23) u27 27)⟩,⟨Z555,Z1868,(R u123 Z3099 123),Z4127⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2112 u97 97),Z3733,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1158,Z2374,(R Z3923 u27 27),Z1158⟩⟩,⟨⟨Z328,Z1535,Z2904,(R Z4038 u27 27)⟩,⟨Z646,(R u34 Z1917 34),Z3317,Z4154⟩,⟨Z950,(R (R Z2196 u47 47) u59 59),Z3803,Z950⟩,⟨(R Z1234 u96 96),(R u34 (R u18 Z2557 18) 34),Z3947,(R Z1234 u96 96)⟩⟩,⟨⟨Z372,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2965,(R Z4058 u29 29)⟩,⟨Z694,Z1988,Z3489,Z694⟩,⟨(R u82 Z997 82),(R u112 Z2268 112),Z3841,(R u82 Z997 82)⟩,⟨(R u82 Z1325 82),(R Z2643 u119 119),(R Z3970 u15 15),(R u82 Z1325 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1337,Z2670,(R Z3976 u15 15)⟩,⟨(R u1 Z420 1),Z1777,Z2990,(R Z4063 u29 29)⟩,⟨Z720,(R (R Z2010 u111 111) u119 119),Z3553,Z720⟩,⟨(R u82 Z1009 82),(R (R Z2300 u47 47) u61 61),Z3862,(R u82 Z1009 82)⟩⟩,⟨⟨(R u65 Z127 65),(R u32 Z1413 32),(R (R Z2748 u119 119) u125 125),Z3998⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),(R u127 (R u123 Z3057 123) 127),Z4114⟩,⟨(R u112 Z807 112),Z2060,Z3682,(R u112 Z807 112)⟩,⟨Z1074,(R u112 Z2356 112),Z3906,Z1074⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1495 u95 95) u125 125),Z2801,(R Z4024 u23 23)⟩,⟨Z588,Z1893,(R (R Z3198 u61 61) u64 64),Z4132⟩,⟨(R u82 Z906 82),(R u98 Z2148 98),Z3741,(R u82 Z906 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u112 Z2479 112),Z3930,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z336,(R (R u32 Z1632 32) u64 64),(R Z2911 u128 128),(R Z4044 u27 27)⟩,⟨Z657,(R u98 Z1942 98),Z3333,Z4159⟩,⟨Z964,Z2223,Z3823,Z964⟩,⟨Z1268,(R u98 (R u82 Z2587 82) 98),Z3955,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1375,Z2690,(R Z3980 u15 15)⟩,⟨(R u65 Z443 65),Z1791,Z3003,Z4093⟩,⟨Z755,Z2021,Z3614,Z755⟩,⟨Z1023,Z2320,Z3868,Z1023⟩⟩,⟨⟨Z139,Z1429,Z2755,Z4006⟩,⟨Z539,(R u98 Z1840 98),(R u123 Z3068 123),Z4119⟩,⟨(R Z824 u96 96),Z2076,Z3688,(R Z824 u96 96)⟩,⟨(R u82 Z1107 82),Z2361,Z3913,(R u82 Z1107 82)⟩⟩,⟨⟨Z255,Z1500,Z2859,(R Z4029 u23 23)⟩,⟨Z613,(R Z1901 u97 97),Z3220,Z4144⟩,⟨(R u82 Z912 82),(R u98 Z2158 98),Z3786,(R u82 Z912 82)⟩,⟨(R u32 Z1196 32),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3937,(R u32 Z1196 32)⟩⟩,⟨⟨Z343,(R u34 (R u1 Z1669 1) 34),(R (R Z2934 u59 59) u61 61),(R Z4048 u27 27)⟩,⟨Z663,Z1955,Z3341,Z4164⟩,⟨(R u18 Z972 18),(R u112 Z2250 112),Z3829,(R u18 Z972 18)⟩,⟨Z1285,(R (R Z2616 u55 55) u59 59),(R Z3961 u15 15),Z1285⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u123 Z1382 123),Z2697,(R Z3984 u27 27)⟩,⟨(R u65 Z450 65),(R Z1796 u97 97),Z3015,Z4106⟩,⟨(R (R Z775 u95 95) u111 111),Z2043,Z3620,(R (R Z775 u95 95) u111 111)⟩,⟨Z1058,(R (R Z2326 u111 111) u125 125),Z3876,Z1058⟩⟩,⟨⟨Z159,(R Z1443 u96 96),Z2781,Z4012⟩,⟨Z546,Z1855,(R (R Z3093 u59 59) u64 64),Z4123⟩,⟨(R u18 (R u1 Z838 1) 18),Z2103,Z3721,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1119 82),(R u112 Z2369 112),(R Z3919 u15 15),(R u82 Z1119 82)⟩⟩,⟨⟨Z300,Z1532,(R (R Z2884 u55 55) u64 64),(R Z4033 u23 23)⟩,⟨Z625,(R u34 Z1910 34),(R (R Z3225 u125 125) u128 128),Z4150⟩,⟨(R (R Z938 u23 23) u27 27),(R (R Z2191 u47 47) u59 59),Z3794,(R (R Z938 u23 23) u27 27)⟩,⟨Z1214,(R Z2538 u97 97),(R Z3943 u23 23),Z1214⟩⟩,⟨⟨Z349,(R u98 Z1739 98),(R u123 Z2953 123),(R Z4054 u29 29)⟩,⟨Z671,(R (R Z1983 u47 47) u55 55),Z3451,Z671⟩,⟨(R u18 Z985 18),(R u112 Z2262 112),Z3837,(R u18 Z985 18)⟩,⟨(R u82 Z1316 82),(R u123 Z2629 123),(R (R Z3965 u15 15) u29 29),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1394,(R (R Z2724 u55 55) u61 61),Z3993⟩,⟨Z460,(R u34 Z1815 34),(R u127 (R u123 Z3050 123) 127),Z4110⟩,⟨(R u32 Z789 32),(R u112 Z2052 112),Z3639,(R u32 Z789 32)⟩,⟨Z1069,Z2336,Z3899,Z1069⟩⟩,⟨⟨(R u65 Z221 65),Z1479,Z2788,(R (R Z4018 u23 23) u29 29)⟩,⟨Z556,Z1877,(R u123 Z3100 123),Z4128⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z2114 u97 97),Z3735,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1161,Z2375,(R Z3924 u29 29),Z1161⟩⟩,⟨⟨Z329,Z1536,(R (R Z2906 u119 119) u128 128),(R Z4039 u27 27)⟩,⟨Z647,Z1929,Z3319,Z4155⟩,⟨Z951,(R u123 Z2199 123),Z3805,Z951⟩,⟨Z1235,(R u34 (R u18 Z2561 18) 34),Z3949,Z1235⟩⟩,⟨⟨Z374,Z1746,Z2966,(R Z4059 u29 29)⟩,⟨Z695,Z1997,Z3495,Z695⟩,⟨(R u82 Z998 82),Z2273,Z3849,(R u82 Z998 82)⟩,⟨(R u82 Z1328 82),Z2647,(R Z3971 u15 15),(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1369,Z2673,(R Z3977 u15 15)⟩,⟨(R u1 Z426 1),Z1778,Z2992,(R Z4064 u29 29)⟩,⟨Z721,Z2011,Z3555,Z721⟩,⟨(R u82 Z1010 82),(R (R Z2302 u47 47) u61 61),Z3863,(R u82 Z1010 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1423,(R (R Z2750 u119 119) u125 125),Z4003⟩,⟨(R Z511 u66 66),(R u98 Z1837 98),(R u127 (R u123 Z3061 123) 127),Z4116⟩,⟨Z808,Z2064,Z3683,Z808⟩,⟨(R u18 Z1083 18),(R u112 Z2357 112),Z3907,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1496 u95 95) u125 125),Z2802,(R Z4026 u23 23)⟩,⟨Z590,Z1894,(R (R Z3199 u61 61) u64 64),Z4141⟩,⟨(R u82 Z907 82),(R u98 Z2151 98),Z3756,(R u82 Z907 82)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3934,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z340,(R u34 (R u1 Z1663 1) 34),Z2912,(R Z4045 u27 27)⟩,⟨Z658,(R u98 Z1943 98),Z3335,Z4160⟩,⟨Z966,Z2231,Z3826,Z966⟩,⟨Z1273,Z2594,Z3956,Z1273⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u123 Z1376 123),Z2691,(R Z3981 u23 23)⟩,⟨(R u65 Z446 65),(R Z1793 u97 97),Z3004,Z4099⟩,⟨Z761,(R u112 Z2039 112),Z3615,Z761⟩,⟨Z1051,(R (R Z2323 u111 111) u125 125),Z3873,Z1051⟩⟩,⟨⟨Z141,Z1430,Z2757,Z4007⟩,⟨Z541,Z1850,Z3071,Z4120⟩,⟨Z830,Z2077,Z3716,Z830⟩,⟨(R u82 Z1109 82),Z2363,Z3915,(R u82 Z1109 82)⟩⟩,⟨⟨Z261,(R u32 Z1512 32),(R (R Z2880 u55 55) u64 64),(R Z4030 u23 23)⟩,⟨Z614,(R Z1903 u97 97),Z3222,Z4146⟩,⟨(R u82 Z914 82),(R u98 Z2160 98),Z3787,(R u82 Z914 82)⟩,⟨(R u32 Z1199 32),Z2488,(R Z3940 u15 15),(R u32 Z1199 32)⟩⟩,⟨⟨Z344,(R u34 (R Z1729 u2 2) 34),(R (R Z2935 u59 59) u61 61),(R Z4049 u27 27)⟩,⟨Z664,Z1958,Z3399,Z4165⟩,⟨(R u18 Z974 18),(R u112 Z2254 112),Z3830,(R u18 Z974 18)⟩,⟨Z1288,(R (R Z2619 u55 55) u59 59),(R Z3962 u15 15),Z1288⟩⟩⟩,⟨⟨⟨Z88,(R u123 Z1383 123),Z2700,(R Z3985 u29 29)⟩,⟨(R u65 Z452 65),(R Z1798 u97 97),Z3017,Z4107⟩,⟨(R (R Z776 u95 95) u111 111),(R u112 Z2045 112),Z3632,(R (R Z776 u95 95) u111 111)⟩,⟨Z1063,(R (R Z2328 u111 111) u125 125),Z3881,Z1063⟩⟩,⟨⟨(R Z193 u66 66),(R Z1445 u96 96),Z2782,Z4014⟩,⟨Z550,Z1866,(R (R Z3094 u59 59) u64 64),Z4125⟩,⟨(R u18 (R u1 Z840 1) 18),Z2109,Z3722,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1120 82),(R u112 Z2370 112),Z3921,(R u82 Z1120 82)⟩⟩,⟨⟨Z304,Z1533,Z2898,(R (R Z4034 u27 27) u29 29)⟩,⟨Z627,(R u34 Z1911 34),(R (R Z3226 u125 125) u128 128),Z4152⟩,⟨Z948,(R (R Z2193 u47 47) u59 59),Z3799,Z948⟩,⟨Z1215,(R Z2539 u97 97),(R Z3944 u27 27),Z1215⟩⟩,⟨⟨Z360,(R u98 Z1740 98),(R u123 Z2954 123),(R Z4055 u29 29)⟩,⟨Z678,(R (R Z1984 u47 47) u55 55),Z3458,Z678⟩,⟨(R u18 Z986 18),(R u112 Z2266 112),Z3839,(R u18 Z986 18)⟩,⟨(R u82 Z1319 82),(R u123 Z2635 123),(R Z3967 u15 15),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 Z1407 32),(R (R Z2726 u55 55) u61 61),Z3994⟩,⟨Z471,(R u98 Z1826 98),(R u127 (R u123 Z3051 123) 127),Z4111⟩,⟨(R u32 Z791 32),(R u112 Z2054 112),Z3670,(R u32 Z791 32)⟩,⟨Z1070,Z2337,(R Z3900 u23 23),Z1070⟩⟩,⟨⟨(R u65 Z231 65),Z1481,Z2793,(R Z4020 u23 23)⟩,⟨Z557,Z1881,(R u123 Z3105 123),Z4129⟩,⟨(R u82 (R u65 Z866 65) 82),Z2117,Z3737,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1167,Z2380,Z3926,Z1167⟩⟩,⟨⟨Z331,(R Z1547 u96 96),(R (R Z2907 u119 119) u128 128),(R Z4040 u27 27)⟩,⟨Z650,(R u98 Z1932 98),Z3323,Z4156⟩,⟨Z960,(R u123 Z2204 123),Z3806,Z960⟩,⟨(R (R Z1256 u27 27) u29 29),(R u98 (R u82 Z2577 82) 98),Z3950,(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨Z375,Z1754,Z2968,(R Z4060 u29 29)⟩,⟨Z701,(R (R Z2005 u111 111) u119 119),Z3496,Z701⟩,⟨(R u82 Z1000 82),Z2276,Z3858,(R u82 Z1000 82)⟩,⟨(R u82 Z1329 82),Z2652,(R Z3973 u15 15),(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1370,Z2678,(R Z3978 u15 15)⟩,⟨(R u65 Z434 65),Z1779,Z2997,Z4081⟩,⟨Z751,Z2015,Z3559,Z751⟩,⟨(R u82 Z1011 82),Z2307,Z3864,(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1424,(R (R Z2752 u119 119) u125 125),Z4004⟩,⟨Z512,(R u98 Z1838 98),(R u127 (R u123 Z3062 123) 127),Z4117⟩,⟨(R u112 Z810 112),Z2065,Z3684,(R u112 Z810 112)⟩,⟨(R u18 Z1087 18),(R u112 Z2358 112),Z3908,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1497 u95 95) u125 125),Z2804,(R Z4027 u23 23)⟩,⟨Z597,Z1898,(R (R Z3200 u61 61) u64 64),Z4142⟩,⟨(R u82 Z909 82),(R u98 Z2154 98),Z3763,(R u82 Z909 82)⟩,⟨(R (R Z1181 u95 95) u119 119),(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3935,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z341,(R u34 (R u1 Z1666 1) 34),Z2920,(R Z4046 u27 27)⟩,⟨Z659,(R u98 Z1944 98),Z3337,Z4162⟩,⟨Z967,Z2232,Z3827,Z967⟩,⟨Z1274,Z2597,Z3957,Z1274⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u123 Z1377 123),Z2692,(R Z3982 u23 23)⟩,⟨(R u65 Z447 65),(R Z1794 u97 97),Z3010,Z4103⟩,⟨(R (R Z773 u95 95) u111 111),Z2040,Z3618,(R (R Z773 u95 95) u111 111)⟩,⟨Z1053,(R Z2324 u111 111),Z3874,Z1053⟩⟩,⟨⟨Z146,Z1436,Z2762,Z4008⟩,⟨Z543,Z1852,Z3085,Z4121⟩,⟨(R u18 (R u1 Z833 1) 18),Z2080,Z3718,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1113 82),(R u112 Z2367 112),Z3916,(R u82 Z1113 82)⟩⟩,⟨⟨(R Z294 u66 66),(R u32 Z1514 32),(R (R Z2881 u55 55) u64 64),(R Z4031 u23 23)⟩,⟨Z616,(R Z1904 u97 97),Z3223,Z4147⟩,⟨(R u82 (R Z916 u66 66) 82),Z2166,Z3789,(R u82 (R Z916 u66 66) 82)⟩,⟨(R u32 Z1202 32),Z2499,Z3941,(R u32 Z1202 32)⟩⟩,⟨⟨Z345,(R u98 Z1735 98),(R (R Z2938 u59 59) u61 61),(R Z4051 u29 29)⟩,⟨Z666,(R (R Z1979 u47 47) u55 55),Z3432,Z4166⟩,⟨(R u18 Z981 18),(R u112 Z2256 112),Z3833,(R u18 Z981 18)⟩,⟨(R u18 Z1297 18),(R (R Z2620 u55 55) u59 59),(R (R Z3963 u15 15) u23 23),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u123 Z1387 123),(R (R Z2721 u55 55) u61 61),(R Z3986 u29 29)⟩,⟨Z455,Z1799,(R u127 (R u123 Z3045 123) 127),Z4108⟩,⟨Z777,(R u112 Z2046 112),Z3633,Z777⟩,⟨Z1064,Z2329,Z3895,Z1064⟩⟩,⟨⟨(R u1 Z206 1),(R Z1446 u96 96),Z2783,Z4016⟩,⟨Z551,Z1867,(R (R Z3096 u59 59) u64 64),Z4126⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z2111 u97 97),Z3724,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1156,(R u112 Z2371 112),(R Z3922 u23 23),Z1156⟩⟩,⟨⟨Z307,Z1534,Z2901,(R Z4036 u27 27)⟩,⟨Z645,(R u34 Z1916 34),(R (R Z3227 u125 125) u128 128),Z4153⟩,⟨Z949,(R (R Z2195 u47 47) u59 59),Z3801,Z949⟩,⟨Z1218,(R u34 (R u18 Z2551 18) 34),(R Z3945 u29 29),Z1218⟩⟩,⟨⟨Z369,(R u98 Z1742 98),(R Z2963 u125 125),(R Z4057 u29 29)⟩,⟨Z680,Z1985,Z3488,Z680⟩,⟨Z995,(R u112 Z2267 112),Z3840,Z995⟩,⟨(R u82 Z1323 82),(R u123 Z2640 123),(R Z3969 u15 15),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u32 Z1411 32),Z2736,Z3996⟩,⟨Z472,(R u98 Z1827 98),(R u127 (R u123 Z3055 123) 127),Z4112⟩,⟨(R u32 Z794 32),(R u112 Z2055 112),Z3674,(R u32 Z794 32)⟩,⟨Z1071,Z2338,(R Z3901 u27 27),Z1071⟩⟩,⟨⟨(R u65 Z232 65),Z1490,Z2794,(R Z4022 u23 23)⟩,⟨Z562,Z1886,(R Z3123 u128 128),Z4130⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2119 34),Z3738,(R u18 (R Z900 u2 2) 18)⟩,⟨(R Z1176 u95 95),(R u112 Z2474 112),Z3928,(R Z1176 u95 95)⟩⟩,⟨⟨Z332,(R Z1552 u96 96),(R (R Z2909 u119 119) u128 128),(R Z4042 u27 27)⟩,⟨Z652,(R u98 Z1936 98),Z3327,Z4157⟩,⟨Z961,(R u123 Z2206 123),Z3808,Z961⟩,⟨Z1262,(R u98 (R u82 Z2583 82) 98),Z3951,Z1262⟩⟩,⟨⟨Z399,Z1763,Z2969,(R Z4061 u29 29)⟩,⟨Z713,(R (R Z2008 u111 111) u119 119),Z3500,Z713⟩,⟨(R u82 Z1007 82),(R (R Z2297 u47 47) u61 61),Z3860,(R u82 Z1007 82)⟩,⟨(R u82 Z1331 82),Z2655,(R Z3974 u15 15),(R u82 Z1331 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
