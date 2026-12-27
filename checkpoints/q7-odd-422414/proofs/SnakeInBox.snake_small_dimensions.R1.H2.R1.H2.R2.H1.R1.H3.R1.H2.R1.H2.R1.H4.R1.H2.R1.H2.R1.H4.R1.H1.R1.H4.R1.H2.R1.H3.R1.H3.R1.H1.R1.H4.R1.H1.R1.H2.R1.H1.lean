import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s2563793 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 132503030849681) (lf 1827031) (lf 131951865233436)) (node (lf 12013707411) (lf 4094124075) (lf 1657386792259289136) (lf 12483117114)) (node (lf 1288047087694561294) (lf 14027432139) (lf 3293443) (lf 1288047087694561294)) (node (lf 127005875298439) (lf 14832836821) (lf 3424615) (lf 127005875298439))) (node (node (lf 13355835527) (lf 8929061900174174208146) (lf 1859683) (lf 136350046027806)) (node (lf 47830836371475) (lf 103915929829532) (lf 134156727894194) (lf 14362001475)) (node (lf 53330676293663) (lf 999913480378728590) (lf 3490079) (lf 53330676293663)) (node (lf 15637815465) (lf 53332287348809) (lf 3449251) (lf 15637815465))) (node (node (lf 95118293082253) (lf 1396146674501828630) (lf 128108608643271) (lf 16241279011)) (node (lf 7895918115861830975622) (lf 47834058006599) (lf 1693419988130136120) (lf 131955757547606)) (node (lf 319523) (lf 132505178595529) (lf 3506487) (lf 319523)) (node (lf 15906218155) (lf 119311441666201) (lf 113259361976336) (lf 15906218155))) (node (node (lf 113811198697611) (lf 66524816023605) (lf 136905372803273) (lf 117659958689846)) (node (lf 1286283) (lf 14564270279) (lf 876603) (lf 16644874360)) (node (lf 1876141) (lf 12470512450370236071954) (lf 3539279) (lf 1876141)) (node (lf 96218677297294) (lf 68725987057749) (lf 10201415704) (lf 96218677297294)))) (node (node (node (lf 1204363) (lf 1080961228892078224) (lf 14967038111) (lf 10940039198)) (node (lf 14161207443) (lf 103366643826858) (lf 1153054011597586640) (lf 12483264570)) (node (lf 14966595743) (lf 14832771277) (lf 3482023) (lf 14966595743)) (node (lf 3288670247) (lf 14832803989) (lf 3342697) (lf 3288670247))) (node (node (lf 84122371432583) (lf 3825639445) (lf 860261) (lf 12482723875)) (node (lf 100615582834835) (lf 1441187618644951072) (lf 68727597867123) (lf 1015875)) (node (lf 53330676293661) (lf 53331750412365) (lf 3260709) (lf 53330676293661)) (node (lf 102816082665643) (lf 66526426882073) (lf 3391869) (lf 102816082665643))) (node (node (lf 43432789811215) (lf 101717107859607) (lf 127558852821158) (lf 1015843)) (node (lf 101715631349911) (lf 127008023109831) (lf 141303956185305) (lf 15033213024)) (node (lf 1368227) (lf 132505178595473) (lf 3408193) (lf 1368227)) (node (lf 15906349229) (lf 136903762026649) (lf 9664544784) (lf 15906349229))) (node (node (lf 7600842271574514024582) (lf 101717107974297) (lf 7315742763) (lf 12214681654)) (node (lf 12550660235) (lf 14027399305) (lf 8389500989) (lf 136354877866086)) (node (lf 30239724216359) (lf 16309215443) (lf 3424599) (lf 30239724216359)) (node (lf 35737416622097) (lf 68725987057693) (lf 86871887822876) (lf 35737416622097)))) (node (node (node (lf 1105927) (lf 133602945179827) (lf 1585320401323032608) (lf 113260301500446)) (node (lf 117108525703317) (lf 68723839311931) (lf 9445818463007429755056) (lf 1876032)) (node (lf 18144022470681) (lf 8707854109071898132620) (lf 3457297) (lf 18144022470681)) (node (lf 7046832169) (lf 1540279456911376406) (lf 3482023) (lf 7046832169))) (node (node (lf 1006739467) (lf 16443154611) (lf 1908965) (lf 13825761358)) (node (lf 118207768879239) (lf 696393) (lf 136905641320661) (lf 13825294414)) (node (lf 53330676293649) (lf 62127843434513) (lf 3359023) (lf 53330676293649)) (node (lf 1417261) (lf 103972048106303450790821912) (lf 85771570872336) (lf 1417261))) (node (node (lf 25840603750407) (lf 101167352037526) (lf 66528037642343) (lf 123156980039726)) (node (lf 7969822190145161576596) (lf 963883583378350214) (lf 1153058410180837560) (lf 131956428636256)) (node (lf 10773348927599370633250) (lf 132506252353737) (lf 3522881) (lf 10773348927599370633250)) (node (lf 1360113478899417102) (lf 9150593986187708924056) (lf 85772107743256) (lf 1360113478899417102))) (node (node (lf 7674566190327676371080) (lf 136901614297241) (lf 132507057627309) (lf 12214829110)) (node (lf 1532043) (lf 13758980235) (lf 2105567) (lf 16643981418)) (node (lf 96218610196615) (lf 6241820755) (lf 3211609) (lf 96218610196615)) (node (lf 62126769446957) (lf 14832803997) (lf 102265050841116) (lf 62126769446957)))) (node (node (node (lf 11208302727) (lf 133602945163411) (lf 9445746397716005191840) (lf 126454441230366)) (node (lf 30238650343447) (lf 68723839311917) (lf 7718199347) (lf 16241279040)) (node (lf 35736342749209) (lf 1504246261309063182) (lf 3359007) (lf 35736342749209)) (node (lf 12416524455) (lf 999917878962077846) (lf 3309941) (lf 12416524455))) (node (node (lf 11476787339) (lf 16443220149) (lf 57731273252903) (lf 15033720928)) (node (lf 100615985488007) (lf 1876169) (lf 1117027413064843444) (lf 13825441870)) (node (lf 123705863938193) (lf 123709085573325) (lf 3522863) (lf 123705863938193)) (node (lf 7315267629) (lf 123709622509769) (lf 100065222246416) (lf 7315267629))) (node (node (lf 87420906365063) (lf 35737953558569) (lf 136905372803303) (lf 102266795671606)) (node (lf 1302685) (lf 7047094345) (lf 1024107) (lf 1876074)) (node (lf 1417385) (lf 8855446076609906966728) (lf 3293509) (lf 1417385)) (node (lf 792729753094504590) (lf 1827019) (lf 10201071640) (lf 792729753094504590))) (node (node (lf 3422724115) (lf 1116994424628740264) (lf 62129454063665) (lf 117660227125306)) (node (lf 10537312397) (lf 6241787981) (lf 17248952545) (lf 16107143280)) (node (lf 127004935774343) (lf 7852499029) (lf 3490145) (lf 127004935774343)) (node (lf 97318524526737) (lf 1008927826794610844) (lf 117658213859356) (lf 97318524526737))))) (node (node (node (node (lf 1138823) (lf 132503030833297) (lf 1827023) (lf 133051376877596)) (node (lf 14161191059) (lf 12685107379) (lf 141303419314385) (lf 131953878499386)) (node (lf 157232310509590) (lf 14832738507) (lf 3326211) (lf 157232310509590)) (node (lf 6715398561535624495238) (lf 16443449557) (lf 3457383) (lf 6715398561535624495238))) (node (node (lf 11208417415) (lf 1482805) (lf 106994141370980030466244642) (lf 10604216350)) (node (lf 30238650327047) (lf 35738222010417) (lf 134156727763122) (lf 868419)) (node (lf 35736342732825) (lf 999913480378695822) (lf 3522847) (lf 35736342732825)) (node (lf 15637881001) (lf 66526963769431) (lf 3539321) (lf 15637881001))) (node (node (lf 112710479126669) (lf 1396146674501730326) (lf 128108608643239) (lf 16241680498)) (node (lf 7896026205551422750854) (lf 56630687948871) (lf 1693419987324829752) (lf 133055269191766)) (node (lf 352291) (lf 114912858284177) (lf 3211577) (lf 352291)) (node (lf 12685025453) (lf 136903762043033) (lf 117657408552976) (lf 12685025453))) (node (node (lf 113811198697607) (lf 66524816023593) (lf 136905372803241) (lf 123157516910646)) (node (lf 1532061) (lf 15638012103) (lf 8389566557) (lf 1015909)) (node (lf 1876149) (lf 14430150867) (lf 3277139) (lf 1876149)) (node (lf 1450033) (lf 53332555767837) (lf 131951596797976) (lf 1450033)))) (node (node (node (lf 1335435) (lf 1466419) (lf 1843297) (lf 100066161770526)) (node (lf 1466515) (lf 1548349) (lf 1153054011597586608) (lf 13825065024)) (node (lf 10671546511) (lf 15906513101) (lf 3514795) (lf 10671546511)) (node (lf 3825541159) (lf 1761367) (lf 3309933) (lf 3825541159))) (node (node (lf 92919001391241) (lf 7852236853) (lf 893029) (lf 12483584058)) (node (lf 118207768879251) (lf 581699) (lf 68727597867061) (lf 117661569302606)) (node (lf 35736342700049) (lf 53331750412361) (lf 3309861) (lf 35736342700049)) (node (lf 102816082649227) (lf 66526963769429) (lf 3416479) (lf 102816082649227))) (node (node (lf 43433863553039) (lf 100617327796375) (lf 127558852591782) (lf 1335420)) (node (lf 119307280490633) (lf 118211393151111) (lf 141303956185273) (lf 15369764960)) (node (lf 1400995) (lf 132506252353741) (lf 3440961) (lf 1400995)) (node (lf 1433647) (lf 123709622395033) (lf 131951059927056) (lf 1433647))) (node (node (lf 82209907429036952849072140) (lf 136901614297269) (lf 68727060930667) (lf 131953610063926)) (node (lf 1302667) (lf 15638143177) (lf 8389369917) (lf 15436054630)) (node (lf 56628540203047) (lf 14430134419) (lf 3473751) (lf 56628540203047)) (node (lf 62126769446959) (lf 15101305045) (lf 10469269532) (lf 62126769446959)))) (node (node (node (lf 1543626759) (lf 133603213615283) (lf 1585320401054597152) (lf 117658348077086)) (node (lf 954862087250813074) (lf 35738221977629) (lf 1990771) (lf 15435874368)) (node (lf 35736342749213) (lf 1695823) (lf 3424537) (lf 35736342749213)) (node (lf 3825541129) (lf 1540278906820018198) (lf 3506545) (lf 3825541129))) (node (node (lf 5033287691) (lf 12685090997) (lf 1941733) (lf 14362001443)) (node (lf 118209782161559) (lf 11953940565911115726914) (lf 136905641320629) (lf 131955220676686)) (node (lf 88521357598865) (lf 53331750395921) (lf 3440943) (lf 88521357598865)) (node (lf 4094009387) (lf 123709622509781) (lf 86871082516496) (lf 4094009387))) (node (node (lf 43433863667727) (lf 100617260679318) (lf 108807456308923179341512744) (lf 11677810734)) (node (lf 7969822186296669536392) (lf 5436416071) (lf 1121530463204868280) (lf 133055940280416)) (node (lf 1384611) (lf 123709085524113) (lf 3547567) (lf 1384611)) (node (lf 1360113478899384334) (lf 1827037) (lf 86871619387416) (lf 1360113478899384334))) (node (node (lf 7674638247921714299016) (lf 136901614280857) (lf 130307430383788) (lf 12482773050)) (node (lf 51131384569877) (lf 13893197963) (lf 2097374) (lf 1015914)) (node (lf 127005338443943) (lf 7852433491) (lf 3318163) (lf 127005338443943)) (node (lf 35737416572945) (lf 14832738461) (lf 10469507100) (lf 35737416572945)))) (node (node (node (lf 13355786375) (lf 133603213598867) (lf 9445746397716005126304) (lf 10604068894)) (node (lf 47830836387863) (lf 68723839311901) (lf 134706483716275) (lf 16643981376)) (node (lf 53328528793625) (lf 1504246261309030414) (lf 3408159) (lf 53328528793625)) (node (lf 15637749927) (lf 999917328870719638) (lf 3342709) (lf 15637749927))) (node (node (lf 13624270987) (lf 1499191) (lf 1612345848116297798) (lf 15436374118)) (node (lf 118208171532423) (lf 1745101) (lf 2039929) (lf 123159664394326)) (node (lf 123705863905425) (lf 132505178595533) (lf 3277107) (lf 123705863905425)) (node (lf 4094009357) (lf 136904298930391) (lf 102264245534736) (lf 4094009357))) (node (node (lf 96216999387271) (lf 35737953558553) (lf 132506789404873) (lf 12214337590)) (node (lf 12550643859) (lf 7047159881) (lf 1024059) (lf 16108003440)) (node (lf 1482921) (lf 8855378520966094717072) (lf 3342661) (lf 1482921)) (node (lf 96768768688294) (lf 1728715) (lf 113259898847256) (lf 96768768688294))) (node (node (lf 5570224147) (lf 1116994424494424216) (lf 1657386792527921232) (lf 123157785346106)) (node (lf 14832345237) (lf 7315529805) (lf 141303889133792) (lf 136355683172466)) (node (lf 100617059360903) (lf 14564368595) (lf 3514795) (lf 100617059360903)) (node (lf 132503030849709) (lf 1843423) (lf 123155772080156) (lf 132503030849709))))) (node (node (node (node (lf 1204359) (lf 132503030800529) (lf 1826975) (lf 136349911810076)) (node (lf 1237139) (lf 12685107371) (lf 141303419314353) (lf 133053390143546)) (node (lf 157232310509582) (lf 15906480331) (lf 3350935) (lf 157232310509582)) (node (lf 8486285992611741450374) (lf 14564368533) (lf 3211625) (lf 8486285992611741450374))) (node (node (lf 13355901063) (lf 7852171315) (lf 126459139874978) (lf 12214255651)) (node (lf 47830836371463) (lf 1441187618913452064) (lf 133605831098546) (lf 16241279043)) (node (lf 35736342732817) (lf 999912930287337614) (lf 3178789) (lf 35736342732817)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 3187075) (lf 8560118009301034123400))) (node (node (lf 1171471) (lf 1396146124410372118) (lf 127008828350631) (lf 16643981347)) (node (lf 1253401) (lf 127008023060679) (lf 141303956283577) (lf 136353804124246)) (node (lf 417827) (lf 132506252353743) (lf 3350935) (lf 417827)) (node (lf 15906250925) (lf 136904298930389) (lf 123154966773776) (lf 15906250925))) (node (node (lf 6420178585566483398790) (lf 66524816023577) (lf 9150634525732254580904) (lf 12214640694)) (node (lf 12550660243) (lf 14564335817) (lf 8389566525) (lf 1876092)) (node (lf 1026919682631073954) (lf 118211795902611) (lf 3342675) (lf 1026919682631073954)) (node (lf 35737416622125) (lf 68725987057741) (lf 136349643374616) (lf 35737416622125)))) (node (node (node (lf 1335443) (lf 92487031319405306755432466) (lf 53332555800657) (lf 102265185058846)) (node (lf 1728659) (lf 35738222026805) (lf 1153054011597390000) (lf 14362001472)) (node (lf 999887088878010510) (lf 15906611405) (lf 3547567) (lf 999887088878010510)) (node (lf 7046766631) (lf 1540279456911474758) (lf 3285391) (lf 7046766631))) (node (node (lf 110511187435657) (lf 12416622771) (lf 958565) (lf 1335360)) (node (lf 87421443301511) (lf 680003) (lf 112434528969722038816768052) (lf 123159127523406)) (node (lf 53328528744465) (lf 62128917192783) (lf 3326245) (lf 53328528744465)) (node (lf 783720904639398026) (lf 66526963769417) (lf 3383707) (lf 783720904639398026))) (node (node (lf 25840603750411) (lf 101167352135846) (lf 127008761233574) (lf 100067235512366)) (node (lf 6789122479188201341064) (lf 127007486173319) (lf 1153058410180968664) (lf 126458870415456)) (node (lf 1466531) (lf 123709085556881) (lf 3473729) (lf 1466531)) (node (lf 26941189316623) (lf 136904298930329) (lf 136349106503696) (lf 26941189316623))) (node (node (lf 82209907429036952849072136) (lf 101717107875993) (lf 62129722712109) (lf 133053121708086)) (node (lf 1532063) (lf 1663051) (lf 68727329235005) (lf 16107044970)) (node (lf 88859811084653856798556166) (lf 133605092909203) (lf 3490135) (lf 88859811084653856798556166)) (node (lf 62125695688721) (lf 15101305037) (lf 10940022812) (lf 62125695688721)))) (node (node (node (lf 9597689991) (lf 102816619585683) (lf 9445746397716005191888) (lf 123155906297886)) (node (lf 954862087519248530) (lf 68723839311925) (lf 7852679251) (lf 868416)) (node (lf 53328528793629) (lf 44535523106831) (lf 3391773) (lf 53328528793629)) (node (lf 7046897705) (lf 999917878962176198) (lf 3539313) (lf 7046897705))) (node (node (lf 5033517067) (lf 12416622741) (lf 2007269) (lf 14362632278)) (node (lf 100615985488019) (lf 1679561) (lf 136905641074869) (lf 133054732320846)) (node (lf 88521223381137) (lf 53331750363153) (lf 3457327) (lf 88521223381137)) (node (lf 4094042157) (lf 136903762043093) (lf 9663963152) (lf 4094042157))) (node (node (lf 96216999387275) (lf 1515577) (lf 108807751456828358694338600) (lf 131953073193006)) (node (lf 7969822190145161576584) (lf 5973286983) (lf 1153058409375531192) (lf 136354475212896)) (node (lf 1417379) (lf 132505178546321) (lf 3178821) (lf 1417379)) (node (lf 1360112928808026126) (lf 1810643) (lf 100065759117336) (lf 1360112928808026126))) (node (node (lf 7674638256168252850316) (lf 136901614182553) (lf 1974385) (lf 12482797626)) (node (lf 10478164998020239958036) (lf 113263389532298) (lf 17249018097) (lf 133057014022256)) (node (lf 100616656707719) (lf 7852466261) (lf 3375457) (lf 100616656707719)) (node (lf 62126769446953) (lf 123709890928797) (lf 10469531676) (lf 62126769446953)))) (node (node (node (lf 10134610055) (lf 6863008549520194945170) (lf 9445746397715736690848) (lf 131951999451166)) (node (lf 47832447000599) (lf 103916399599773) (lf 134706483585203) (lf 1015872)) (node (lf 35736342749201) (lf 999913480378728646) (lf 3440927) (lf 35736342749201)) (node (lf 12416589993) (lf 1777753) (lf 3375481) (lf 12416589993))) (node (node (lf 1400971) (lf 31339772698647) (lf 1612345848116068390) (lf 1335402)) (node (lf 118209782145159) (lf 125358554317000) (lf 1693419988130267224) (lf 14362124374)) (node (lf 1008894837821505688) (lf 114912858316945) (lf 3359031) (lf 1008894837821505688)) (node (lf 11879686315) (lf 123709622509721) (lf 9664200720) (lf 11879686315))) (node (node (lf 113809185431687) (lf 66524816023607) (lf 136904835915977) (lf 12214362166)) (node (lf 1286291) (lf 5973286921) (lf 942187) (lf 16241279077)) (node (lf 1876137) (lf 8855446076609772716176) (lf 3359055) (lf 1876137)) (node (lf 96768768688270) (lf 122060556353738) (lf 117657945423896) (lf 96768768688270))) (node (node (lf 5570453523) (lf 1531963) (lf 1657386792527921200) (lf 12483076154)) (node (lf 8117414157133615890572) (lf 5436448781) (lf 3162371) (lf 16241361010)) (node (lf 127005875364007) (lf 14832804051) (lf 3539297) (lf 127005875364007)) (node (lf 97318524493969) (lf 15101321431) (lf 10469810204) (lf 97318524493969))))) (node (node (node (node (lf 1335431) (lf 1080961229026328744) (lf 14967038159) (lf 10469998620)) (node (lf 12013723795) (lf 12550824107) (lf 132506789224625) (lf 136351925076026)) (node (lf 1288047087694561294) (lf 13758980237) (lf 3449251) (lf 1288047087694561294)) (node (lf 8486322021408760414342) (lf 16443482325) (lf 3309929) (lf 8486322021408760414342))) (node (node (lf 13356032135) (lf 4094107701) (lf 827491) (lf 12215148598)) (node (lf 47832447049751) (lf 1441187618913386528) (lf 2007157) (lf 16643981379)) (node (lf 53328528777233) (lf 1712209) (lf 3195173) (lf 53328528777233)) (node (lf 1400875) (lf 66526426882121) (lf 3219847) (lf 1400875))) (node (node (lf 25840603766799) (lf 101717107957911) (lf 127558852821190) (lf 16644333688)) (node (lf 84628054252200188107210772) (lf 118210990497927) (lf 136905641238745) (lf 14362312790)) (node (lf 811043) (lf 123709085573265) (lf 3375425) (lf 811043)) (node (lf 12684992653) (lf 123709622493337) (lf 9664503824) (lf 12684992653))) (node (node (lf 7600770206283894702214) (lf 94300641405253634983526424) (lf 9150666052578913616040) (lf 15369420854)) (node (lf 1302675) (lf 15638077641) (lf 8389501021) (lf 15435907174)) (node (lf 1368103) (lf 16309199059) (lf 3359063) (lf 1368103)) (node (lf 35737416622121) (lf 53332555702301) (lf 10201563160) (lf 35737416622121)))) (node (node (node (lf 89070240874630) (lf 102816619602099) (lf 1585320401323098144) (lf 10603724830)) (node (lf 99516339658901) (lf 35738222026781) (lf 1153054011328954544) (lf 15033172032)) (node (lf 1318945) (lf 14832738445) (lf 3383707) (lf 1318945)) (node (lf 3825606697) (lf 1540279456911474710) (lf 3457393) (lf 3825606697))) (node (node (lf 900812294652502150) (lf 12148170901) (lf 1876195) (lf 13825064995)) (node (lf 100615582834823) (lf 811075) (lf 112434676543674628493180980) (lf 13825253454)) (node (lf 53330676293657) (lf 53331750412305) (lf 3211559) (lf 53330676293657)) (node (lf 837764100167843978) (lf 66526963769369) (lf 83572547584016) (lf 837764100167843978))) (node (node (lf 43432789794827) (lf 101167352135830) (lf 1908841) (lf 11677466670)) (node (lf 7969714099905612644488) (lf 127008023044231) (lf 1153058410180968632) (lf 15033253984)) (node (lf 1859747) (lf 132505178579089) (lf 3506497) (lf 1859747)) (node (lf 1360113478899417126) (lf 136903761928345) (lf 9664692240) (lf 1360113478899417126))) (node (node (lf 6493974569610265067656) (lf 136901614297257) (lf 110016382146554406048989228) (lf 136351656640566)) (node (lf 1532051) (lf 13893214411) (lf 14020088509751603462204) (lf 16241279082)) (node (lf 100617059377319) (lf 16309182611) (lf 3539287) (lf 100617059377319)) (node (lf 35737416605713) (lf 15101304989) (lf 100066027552796) (lf 35737416605713)))) (node (node (node (lf 10134560903) (lf 133603213631667) (lf 8302034753247350751392) (lf 15369224222)) (node (lf 1237015) (lf 35738221912093) (lf 7852679219) (lf 16107044928)) (node (lf 18144022437905) (lf 1504246261309063238) (lf 3522845) (lf 18144022437905)) (node (lf 11879653543) (lf 999917878962176150) (lf 3277173) (lf 11879653543))) (node (node (lf 1171595) (lf 16443187381) (lf 1892455) (lf 15033172003)) (node (lf 118209782145171) (lf 1745097) (lf 1103514964915290292) (lf 136353267253326)) (node (lf 123705863938201) (lf 62128917192721) (lf 3506479) (lf 123705863938201)) (node (lf 3288702989) (lf 119311441764505) (lf 95667175669776) (lf 3288702989))) (node (node (lf 113809185431691) (lf 35737953558581) (lf 108807751488355205353373736) (lf 11677958190)) (node (lf 7969822190145161560200) (lf 7047028807) (lf 1024115) (lf 15033401440)) (node (lf 1482915) (lf 132506252353681) (lf 3195205) (lf 1482915)) (node (lf 96218744414351) (lf 1827027) (lf 102264782405656) (lf 96218744414351))) (node (node (lf 7674638256168252833928) (lf 833265998702641304) (lf 62129722499121) (lf 113262180548666)) (node (lf 10478164998020239958028) (lf 6241755211) (lf 17249018081) (lf 136355548954736)) (node (lf 127005875314855) (lf 5973385237) (lf 3440993) (lf 127005875314855)) (node (lf 62126769446929) (lf 123709890863261) (lf 113260167282716) (lf 62126769446929)))) (node (node (node (lf 11208351879) (lf 8929043885775664726162) (lf 9445746396616225063072) (lf 133051511095326)) (node (lf 30238650327059) (lf 103916332548268) (lf 134156727894226) (lf 13825065027)) (node (lf 53328528793617) (lf 936862535504150670) (lf 3473695) (lf 53328528793617)) (node (lf 11879653513) (lf 53332287348821) (lf 3424633) (lf 11879653513))) (node (node (lf 1663115) (lf 1396146674501828646) (lf 1612345298024710182) (lf 16107462768)) (node (lf 6715326495144419672198) (lf 1630279) (lf 1693419988130267192) (lf 14362165334)) (node (lf 1008894837821505680) (lf 123709085573321) (lf 3424567) (lf 1008894837821505680)) (node (lf 11611234445) (lf 136903762043081) (lf 9664225296) (lf 11611234445))) (node (node (lf 96217938911371) (lf 66524279136281) (lf 136904835915945) (lf 113261912113206)) (node (lf 12550643851) (lf 14027399367) (lf 942139) (lf 16643981413)) (node (lf 1482925) (lf 1728595) (lf 3457359) (lf 1482925)) (node (lf 96768768655502) (lf 1810525) (lf 123155503644696) (lf 96768768655502))) (node (node (lf 1220755) (lf 4094124083) (lf 1657386792527724592) (lf 15369453626)) (node (lf 1302559) (lf 6241755149) (lf 3285391) (lf 16644014200)) (node (lf 127005338427527) (lf 16443416787) (lf 3162467) (lf 127005338427527)) (node (lf 132503030849705) (lf 15101321423) (lf 10469851164) (lf 132503030849705))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1942380c3690729 0x193a328c5c503da 0x16f2381c1ed03ee 0x16de38185b703d6) (w 0xaf2381c32d062d 0x16b428c470585ca 0x40c384c5470e0f 0x14ce2d085328e17)) (q (w 0x1542386c5ad0a8d 0x142c2a745518a1a 0x167a387c5210552 0x1c4e2a587118b42) (w 0x14c238ac3c10579 0x16842bb47178b5a 0x1304209859f8b3e 0x1c6e09084128e33))) (q (q (w 0x15d238ec4510979 0x1c86083871f8e0e 0x14aa391c5ad0b39 0xacc0a885590ae6) (w 0x160e28485828e4b 0x14f2298c70d0a61 0xda41ee470d8e46 0x1c9e18087048e47)) (q (w 0xd0c15e47298646 0x1434291433d867a 0x73a395c1050a47 0x1464082472d82d6) (w 0x5ec128450f8a1e 0x7ac1544519815e 0x14d42c8851e8e5f 0x1ca639483248e63)))) (q (q (q (w 0x5dc22581a30499 0x48408e85c482ef 0x1cd60bf844a8e67 0x1cde0a6821b001d) (w 0x41239cc2370971 0x147c082473b8e62 0x264083473d8a12 0x1c24083473f8236)) (q (w 0x18d40074741854e 0x1d0e2bd85788c6b 0x1d1e20887458a9e 0x10723a4c5910abd) (w 0x141c29f474b86a2 0x1d3638f84108a0f 0x18ac06e80e1001d 0x192c007474f81c6))) (q (q (w 0x18b6316800e8ea3 0x3a31cc639001d 0xb2418e462b8c56 0x1c561db87148ea7) (w 0x74c29ac5090a69 0xce415e47558a9a 0x14f62d6853c8673 0x151a389c7130981)) (q (w 0x1d6612187578a7a 0x90c3adc50b0a81 0x16842b4475d8a42 0xe443afc51d0ad3) (w 0x159e2d685668ec3 0x9123b1c5070a39 0x30a3b2c5210eb6 0x189c0074767810a))))) (q (q (q (q (w 0x143628685388c4f 0x1a34330825d0d89 0x1da60be82528a73 0x198c33083a30cdd) (w 0x1db62b385748ed7 0x14822d4c5ab0b51 0x97436a450b8a16 0x149a290c6630d1e)) (q (w 0x150e0a885430b4e 0x14a410684ff0a75 0x1b94325816489ff 0x544282852c8c97) (w 0x14b601e82888a0b 0xe5a3b7c745054d 0x16b42ae436b86d6 0xc6c2d6c5750abb))) (q (q (w 0x4063b181008ee3 0x1dce37584590df1 0x192299c5330a7d 0xee191831d0076) (w 0x112a032c2f307b9 0x5f40f042f382fa 0xa4414786068a7f 0x17fc14d86f2851f)) (q (w 0x1c3e38781068eeb 0x252133c54304cd 0x3ee03f838901f6 0x2521c4c631001d) (w 0x10d424f422f845e 0x6ac0ee4543885e 0x74c39881068c63 0xedc1b283968eef)))) (q (q (q (w 0x6160a4818486cb 0x123424582e708c9 0x10c421a84ce876f 0x2a410a824e8ef3) (w 0x1df6284858e8ef7 0xaa23bfc2cd0645 0xc9c191478183d2 0x10ce21984728f07)) (q (w 0xa92239c1a903b9 0x14cc0ea47858a8e 0x13f62d284fc8a67 0x1e1e0a880010a4a) (w 0x1e26378825d0d29 0xa9a3c5c25d0d39 0xc8a298c1d10a62 0x1c34261478d804a))) (q (q (w 0x6f40d7470d8486 0x96c12e85e4835f 0x1e461a082bc8f1f 0x14262c785090a99) (w 0xa942c7c7570481 0x40608082408f27 0x65c0ee47958132 0x1e6625384c08f2f)) (q (w 0x172a3cdc44f0985 0x72c0f5865503d2 0x1e7612f869a8cab 0xaf22c0c5a10b01) (w 0x9c1cd479f87da 0xe0415e47a18046 0x1e960af82088f47 0x122424681a108c9)))))) (q (q (q (q (q (w 0xecc1dc82bc8f4f 0x1eae165839a8f53 0x13023d6c3eb0f3d 0x113c26a47af8752) (w 0xce619f83388f63 0x155219fc53503a1 0x13f6159800109fa 0x3a2aac4a30d69)) (q (w 0xd4415e415382a6 0x1ad610b825286a3 0x103a212c42f0849 0x15ec2c9476f8ede) (w 0x1ece1b483968b27 0x13421c3c387093d 0xaa20d1c4cd0346 0x5423abc2410eae))) (q (q (w 0x896112849709fe 0x125e081875f071d 0x129227fc09b0205 0xb7c22547b5842e) (w 0xfc17a47b785ce 0xa6c15242f587ba 0x1c4e38982a48f73 0x105420c813906b5)) (q (w 0x123a1adc2bb056e 0x1ef627887bb88b2 0x1efe1c8876d0825 0x1f061e583c70579) (w 0x130c0f1844f091d 0xd423e1c2650552 0x1c7c209434b8696 0x124197810506a3)))) (q (q (q (w 0x1d400a802e8f8b 0xb241cd402f80ee 0x1e5c0f047c7880e 0xfc01b83208f2f) (w 0x15e62c985788f93 0xc5a2c9c2170941 0x15b22d6c4130b5a 0x1d6e1c882410eb6)) (q (w 0x40a3e5c7630481 0x1d8408147cd86a2 0x104a3e7c0a70ec3 0x9b412847d18656) (w 0x156c159417582ea 0x15b62bd856c8ab7 0x1ee22bdc71f0205 0xe5a3e9c57d0aa2))) (q (q (w 0x103a3eac395004a 0x1c7c08247d38fa6 0x13dc1dd84148e3f 0x93c01181848faf) (w 0x29c08147d9849a 0x11240cc84d48fb7 0x9c16847dd88be 0x13323efc4470892)) (q (w 0xaca3f0c45909ea 0x8c425c45598ab2 0x12f23f1c49f094a 0x63422b47e58b3e) (w 0x157a0c6c43b087e 0x12418d843b8e7a 0x26c08d87be88af 0x1cf605382408abf))))) (q (q (q (q (w 0x13ca3f3c2c90729 0x116424447e989ea 0x1fb602481048fd7 0x9323f7c25b0551) (w 0x8ba3f8c24f0046 0x53c21240818102 0x8860a68220845f 0x12da0c1c1490305)) (q (w 0x53410f4425886a 0x6b60a581ac843f 0x8720c3c149030d 0x10d439c421d829a) (w 0x12e621a84b8896f 0x1192233c43108cd 0x101c3a944658862 0x6be0a581ae8e73))) (q (q (w 0x114a3a9c3fd0fad 0x10b425744538852 0x11562148454895f 0x832256c42d0959) (w 0x10ac237420d828a 0xd86156836088df 0x108a0b6c14102d9 0x2ac1b24147828e)) (q (w 0x196201806486cb 0x5d2211c4070f55 0xfd41ad4175815e 0x896216822486b7) (w 0x2280c5010001 0x14940a840018a06 0x149629381508a07 0x542293c52902a1)))) (q (q (q (w 0x155c15941518a56 0x14562d585148567 0x1442289c5a10a25 0x154c28b45118b22) (w 0x14a62d2857e8a2f 0xaca292c5a70a49 0x163429342b38b4e 0x14062b985008a4f)) (q (w 0x2295c5730ab1 0x52400740018a8a 0x55e0ab800e8293 0x3a0a7c14f001d) (w 0x534007414b8296 0x5560aa800e829b 0x3a2a2c609001d 0x190c00745538c76))) (q (q (w 0x156631f800e8aaf 0x3a2b9c5ed001d 0x18f4007457f8c8e 0x1e0038164801f) (w 0x592005c00b02c9 0xabc0a3400d801a 0x5141124147884e 0x89608f87c482cb)) (q (w 0x7140ac8465091d 0x136432b42af8866 0x1c0a644278ca6 0x142423f44658016) (w 0x1c442614509854e 0xdf41c3458d8a3a 0x12841bf84a486fb 0x123c0e2843286ff))))))) (q (q (q (q (q (q (w 0x12c43f043878912 0x168609c841a8b23 0xc622d2c3f7069a 0xc041ee443b8876) (w 0xfb41fd875306d2 0x16ae04d84968b4f 0x5221e2c3c50b21 0x14ac2c545ed803e)) (q (w 0x1614229446f88de 0x16408644538a4a 0x1c442a387c28b17 0x1ee2304c51d0e0e) (w 0x1fc049463b84aa 0x841cd407f81fa 0xbe417b83168127 0xcc009800085ef))) (q (q (w 0xd82009c31b062e 0xce1c6839100f6 0x1ec1b080130ac9 0x1c2009c38d0722) (w 0x14142c4407b860e 0xa943a2840e85f3 0xd8627282a4862f 0x162622682e30891)) (q (w 0x1ed231ec0a70f25 0x25c1cd463f845e 0x191e3a681028c87 0x194e27c834b0835) (w 0x13ca3a2c2c30719 0x13e43a5475387f6 0x1eae10b824c8e97 0xfc61f983f10579)))) (q (q (q (w 0x112422380270305 0x118623082bc87e7 0xed61df83b50579 0xefe22382e10fbd) (w 0xf3e1e783c90579 0x1c161c083090e09 0x63629585870319 0x123a2c3c21504a5)) (q (w 0xdbc25247c5864e 0x11c410184908faf 0x1fce04c81028923 0xc36186830507b9) (w 0x128a3fac32d0f99 0x1d4a259c4b30426 0x25c081475389ee 0x1fe616484468fef))) (q (q (w 0x61623184590309 0x1e1a3fdc097020d 0x103a0dbc1b70062 0x7d4282459f8b3e) (w 0x29c08341f183e2 0x1e1e00f818283eb 0x166629585990959 0x1e8a3fec369093d)) (q (w 0xc1424443038606 0xcee19d87908913 0xe1a157c305055d 0xabc3d343058912) (w 0x12261d18412855f 0x1f1a3c1c2bf0f05 0x104a3c8c08d010a 0x9d426a47a38fca))))) (q (q (q (q (w 0xc9c3e647a788be 0xbac0d084668fcb 0x8c044814885d7 0x136c07686588fff) (w 0x13c41de83989003 0x200640086709007 0x1dba3e9c3e90fa5 0x19ba3b7c29b07d2)) (q (w 0x15f4208480584ca 0xe641bd8728900f 0x19a2394c4230596 0x99418b480989b2) (w 0x79c2814317875e 0xfd415e450383ca 0x79c0a843f587ee 0x2c313480b83ca))) (q (q (w 0x20360038667001a 0xdee1c1837b093d 0x7821c1c05b03bd 0x1e7a407c797030e) (w 0x6bc0f043818702 0x13d43f541af83be 0x1fae333880c8f3f 0x203631387370fad)) (q (w 0xa22408c17303b5 0x17419148138116 0x59c0e948158596 0x113c0b3870c902f) (w 0xeda386c447089a 0xaa21dbc15903f6 0xda425247598eb2 0x127c11884a49033)))) (q (q (q (w 0x874252423186d2 0x94240dc3690462 0x5240f0481d82fa 0x96c3ac481f8296) (w 0x11340cd81828eb3 0xd242e24183888e 0x20860f581e90da2 0xaf2411c2c90899)) (q (w 0xb240c142c5858a 0x1fbe0f587ee8307 0x8fe2a3853d047d 0x209600f80210899) (w 0x1b32413c39d0731 0xb8c191482982d6 0x1be2171c341070e 0x1ae21a0c68309b6))) (q (q (w 0xcc422b438789b6 0x20ae26d869c88af 0x16ca416c4db0b9d 0x1702417c04b00a6) (w 0x20be4178611008e 0x198a418c2c30635 0x29c1c748299052 0x183c08f85bc9067)) (q (w 0x136c36b48358d1e 0xfa420748378cf6 0x20ee1eb84f29073 0x1a2a41ec0a70201) (w 0x11ec23e832d03d6 0xb9417384d2907f 0x2c003862a9083 0xdc2f6462b8cfe)))))) (q (q (q (q (q (w 0x18aa2f6c1dd03b6 0x204c2f6462b801a 0x2c2a248438352 0x185c0068617000e) (w 0x2c006862c8c2f 0x94a348c691000e 0x12da422c17b015e 0x10ca25bc4a106fe)) (q (w 0xc2e245848f0616 0xb42219c59f0981 0x8cc144459f8b12 0x6740cc81da908f) (w 0x212e099858a9093 0x762116c22d108d 0x1aca423c19d0332 0x94a426c32f066e))) (q (q (w 0x1f5405f484f82f6 0x5c41c140bf872e 0xd341a982bc90a3 0x7401181de869b) (w 0x7fc0fd861690a7 0x215e196841090ab 0x122a42cc02d019d 0xd5415e448b88b2)) (q (w 0xe8c1d485de90b7 0x17941d286d490bb 0xebc2ee45e590ba 0x17962f286c50d76) (w 0x88201cc03903b5 0x21e128824d010e 0x1d2a01cc03903bd 0x77a110c2b50f82)))) (q (q (q (w 0xb8a3a5c1a10336 0x4443f942e3856a 0x16cc09886148f83 0x12d415e47338e66) (w 0x1fce3d4841c896b 0x197a42ec08f01ad 0xcb4209485f80a6 0xf3c139885c90c3)) (q (w 0xe061dc838090bb 0x20d21dcc4010e01 0x101c3f347018e66 0x12461a784908e67) (w 0x11923f3c4071029 0x2b44254465801a 0x205605e884e815b 0x16623f1c5430fc5))) (q (q (w 0xe942af442d885a 0x1666094876e8abf 0xeda3b7c16310b9 0x4bc18b43b782c2) (w 0x1ca62038728862f 0x1282315c67f0c55 0x24a250c37f0972 0xcbc2e74093803a)) (q (w 0xcbc2fb48358d72 0x59c0ef484b8b62 0xb0c375484f808a 0x1624233485d8d72) (w 0xafc17945898892 0x1bac22886fe90c7 0xbe617c845490cb 0xcc62e283310d59))))) (q (q (q (q (w 0x1132433c00d103d 0xdc033459f8b3e 0x21a6059824e80cf 0x1ea225bc217096d) (w 0x340a743f787ee 0x10be21780070016 0x522107c20f08c9 0xda43ea486b801a)) (q (w 0x1dec28c854490db 0x21c602d81e090df 0x93a439c2170511 0x21d610b87ab0046) (w 0x94243bc0370a89 0x135243cc01f003a 0x21da173c2e705ca 0x3bc2f64877803a))) (q (q (w 0x4e161801290f7 0xb4243ec4d90c35 0x1c92168c4010806 0x6ec0c982dd073e) (w 0xaa438d841105fe 0x15d4035806d054e 0x147c38385110a8e 0x2c003800e80d7)) (q (w 0x942036c6d9001a 0x204a0c9c26d02de 0x1c0a541bb8352 0x11641f942dd801a) (w 0x29c04c85dc85ff 0x175404d866087e7 0x5ac3bb43f387e6 0x19bc0b586e88a23)))) (q (q (q (w 0xb7c17283b88dd3 0x215c02987208e4b 0x1c040f482a69027 0x90a43fc68f0b8a) (w 0x29c3b24881814e 0x136436b48838fb6 0x13142c948858d9e 0x1c243ed44c5896e)) (q (w 0xa9a443c7b90e13 0x464152488983d6 0x13d4245488b84b6 0x7a4023870e8917) (w 0x185405386ba911b 0x1332447c4050802 0x1a5a448c4350862 0x81a2dbc6550b6e))) (q (q (w 0x1d603a8071033e 0x1fba0cfc2170945 0x77a2c7c25b0b1e 0x136c33c417182e2) (w 0x19e61f0852a8cab 0x1b1a3f7c0e30bf1 0xf842ad489389b2 0xeb43e843e187ca)) (q (w 0xf961f28678875b 0x162231ac0f10c69 0x53a33cc4490e96 0x2140a7474b81e2) (w 0x17602e877e8fa3 0x1b1a44ac0ef0e95 0x224c35f46558caa 0x18c602a86309127)))))))) (q (q (q (q (q (q (q (w 0xf822cfc8250b3d 0x14c08248978002 0x141425584ee9133 0xca41d5855b08de) (w 0x15242d48411081e 0xeae2a78743075a 0x134244dc459099d 0x1104191489d879a)) (q (w 0x91244fc345091e 0xf141a548a182ce 0xf1602281de8697 0xd541e785910579) (w 0x40a3dec7bd069e 0xbf427e48a38e0e 0x106c1e3834c914b 0x8f4083441b8832))) (q (q (w 0x229e0b58244847b 0x12ba0a3c147087d 0x134280443f86f2 0xfcc30948a980a2) (w 0x1cc639881d09157 0xace15985710761 0x1234247847108c1 0xec41a7885a8763)) (q (w 0x1c5c40b82508763 0xa9c3a08547012e 0x11c610887d888c3 0x10f22b8c39d0f61) (w 0xdd4257443d82ce 0x123a1bac4bf0986 0x16821aac45b06aa 0x4ec20d445b87de)))) (q (q (q (w 0x7a402581d08837 0x1bfa257c69d0d72 0xa9225fc6f109b2 0x168634e867104ba) (w 0x19c23d8c405027d 0x138c38948179012 0x1ec607187b089c7 0x54242dc4030d6d)) (q (w 0xa9c12b825903de 0x7cc03541ef854a 0x7bc14c82950a0a 0x151c20883e107ca) (w 0x7be0fa87070aea 0x103a0f9c4d70d31 0x15d426082a509da 0x147438387110a8e))) (q (q (w 0x7d44278880852b 0x13b63b188808533 0x1c005814904a5 0x151a3b1c20f001a) (w 0x213e154850f8a1e 0x10441d1832f0d6d 0x15431348ad881e 0x1f6c3e985e8915f)) (q (w 0xe8c404825d052a 0x150428587da9013 0x1c443cd81a49163 0xa64440851d02ce) (w 0x19c4311825d1162 0xe8c0fe802b1012 0x97414a87da8057 0xe8c30b87eb034b))))) (q (q (q (q (w 0x97407786268533 0x3bc08285448c2f 0x16c02a8617052a 0x7e40d481dd008a) (w 0x29405081b68c2f 0x145c082810301ee 0x1664207857d0a46 0x17bc30583e90536)) (q (w 0x98c33286250cba 0x6de11183a304ba 0x17ba28bc4d90bfd 0xa543e985e90fb6) (w 0xe8c30b8299036e 0x78c24786f8836f 0x130c154844f08f2 0x1c1c19387110a8e))) (q (q (w 0xa6608187cd0a3a 0x188c12e8479814e 0xac0db86178ce2 0x4d425f84f10746) (w 0xae08787b10266 0x103c2be85230fb5 0x196c1d181b787d2 0x183c34e869b0be6)) (q (w 0x100c44c865e8f37 0xfa4207857d0a46 0xe8c0d283a30bde 0x17a412e87d2834b) (w 0x185c1d181a50c16 0x216a0d2c4f10746 0x12b230bc1f500a6 0x166c17d84ef09ae)))) (q (q (q (w 0x95c40585050a56 0x1ee4256c1e504b2 0x151c2ba82a70822 0x185c28d87070b52) (w 0xa6c0db83a1073e 0x1814337862107d2 0x1a9c36f86450dfe 0x1e6c0158427034a)) (q (w 0x1ec40998135021e 0x166e07885728057 0x114127828703b9 0x185e0818105012e) (w 0x148c30b80f110dd 0x166420781e30afa 0x14643bd859b07d2 0x185e07887508b37))) (q (q (w 0x14643bd83a30b36 0x93c38387f68b37 0x7e4153820f0a8e 0x7840ee816f03c6) (w 0x15fc14d81ab00aa 0x1b8437f86050c42 0x166e3bd85190b36 0x21d4404c4d70c05)) (q (w 0x216e3bd80f10ae6 0x1b7435285011015 0x28412782170c82 0x40c0268051012e) (w 0x21d42a2404d820a 0x135c026861f01e2 0x103c130857d0a46 0x216c1f485990fa6)))))) (q (q (q (q (q (w 0xe8c2cd84270ef6 0x1461af819e809b 0xb041d6832b0ee1 0x1bf426e86f28a03) (w 0x3c43a888750b37 0x1bea026c77b009a 0x3c40a4461f89ae 0x1bfc30f87ab10ea)) (q (w 0x4cc09a810f009a 0x85c0f9404d8ef6 0x7cc3fb824e83e7 0xe8c207857d0a46) (w 0x1a6c34e85f307d2 0x43c015804d0c1e 0xae3d88133026a 0x1c4415284e50981))) (q (q (w 0x9542be85770aa2 0x13c1958896809b 0x103c20984030bee 0x41405280a1009a) (w 0x17f42f585e90206 0x9543e982950bea 0xf5c0cf404d8746 0x130425384a90d32)) (q (w 0xfa420785770e22 0x95402685f30f36 0x13c423c404d8746 0x7ce34e83a304aa) (w 0x54445484730cad 0xa4c0f18191008a 0xa9415481050986 0x15dc2a885230e22)))) (q (q (q (w 0x192437186a90afa 0x163408241b18362 0x80c247804f089e 0xcb42ad86f90002) (w 0xc9c20186b90656 0x103c20983e307ce 0xa6405280a10362 0x19c413682690ec6)) (q (w 0x1924303862303e6 0x1aa4371869d0dca 0x95427883a3009a 0xbf401884fc809b) (w 0x41407b80a50142 0x14543a184110206 0x153c1d0839f0e0e 0xa6c3e985470a92))) (q (q (w 0x181431087b907d2 0x1b7c322869b0dfe 0x954064804d0d4e 0x1ec409a81330056) (w 0x1484443402b821e 0x1a3c2fd86150cc6 0x3c431c40318dae 0xae01588848193)) (q (w 0x6c615582ad0725 0x59c0e681df084d 0x11ba0e6c1e3008a 0x10440dc847705f6) (w 0x100c35841b989de 0xa662f6842683e7 0xaae05387cb0fb5 0x202156c0470e81))))) (q (q (q (q (w 0x13c426880d30962 0x17fc0db866888df 0x1b9a0dbc39d09b2 0x141c26c8669114e) (w 0x9422681030a3a 0x1344237849b012e 0x13c44388427036e 0x11ba239c0290416)) (q (w 0xa1c2398023036e 0x1cdc014808b043e 0x1bba10fc08b043e 0x84c239c4d909ae) (w 0x43c078821f843e 0xac08480e3027e 0x17fc1f4864688ef 0x7403984d9064e))) (q (q (w 0x2540db80d3012e 0x128c0a784b10052 0xf5c0778473094a 0xa840e381c301e2) (w 0x29c40941b78512 0xec435886690dda 0x71e0d481bd084e 0xa6c274883f0c01)) (q (w 0x13bc21581b888f3 0x109c23c82a70857 0x113c0d0846310a6 0xe841cf84d501a6) (w 0x15d40d8840f073a 0x16a42b4877d0a8e 0x146c28e851f0e0e 0x136427880a70fb6)))) (q (q (q (w 0x1de40e380070cd2 0x71e26c802909e2 0x13640e383e90bfd 0x53c25384b1012a) (w 0x3bc23984a50946 0x6dc01e840307ae 0xf5c2598472836f 0xac0878477036e)) (q (w 0x71e08480e3027e 0x215c1ce877309a9 0x11ba23bc4f1081e 0x112422684c7004a) (w 0x1fd43b944498936 0x112426884cf073a 0x21c4213816b0dd6 0x82c143824502ce))) (q (q (w 0x632224c02909e2 0xcac194839f0586 0x191c207885708ee 0x63637186a90976) (w 0xec421381eb0df1 0xa8415381c30bda 0x113627882890516 0x11be0d481eb084d)) (q (w 0x1e9c3b9864b0902 0x113c206822f086e 0xcb4161877288ef 0x135423b87cd0722) (w 0x5e4325447789e2 0x217437c844b0922 0x1f341c8832d057e 0x11dc1ce84c7079e))))))) (q (q (q (q (q (q (w 0x1084258818d089a 0x12cc22484a50946 0x141c05384f10ef2 0x1df428e85810ad2) (w 0x1c1c2ba85470a3e 0x1d442cd86b90fb6 0x3c41eb80ef02f3 0x43c0e386710806)) (q (w 0x424071813f0056 0xa242378600831b 0x12c40f1828b0762 0x1ee415482a5085e) (w 0x82c2a384a50946 0x13c43ed82ab0e0e 0x13c45241c78a86 0x41407b84110142))) (q (q (w 0x1c1c28a87430206 0xe7c2a385490a9e 0x1f4c3dc80110742 0x189c32f83e90536) (w 0x1994312865d0bde 0xf5c07781c70843 0x20220e3c40301e2 0x1f6c38385470f72)) (q (w 0x100c07880ef0842 0x122c37541c7838e 0x109c0f5816b0df2 0xa2c14481a90382) (w 0x220415482a503c6 0x1c1c10585070a8e 0x192c3ed82ab0a3a 0x9cc13a81c70ce2)))) (q (q (q (w 0xac087818d04aa 0x63608480e3027e 0x634210c87d0c45 0xa8c19f418d8212) (w 0x10b40dc44498a3e 0xcac194839f0373 0x15d41538411081e 0x146c38385a90a8e)) (q (w 0xe7c216842a889b 0xa9c20782fd0742 0x151c2ba80f70362 0x1c1c28a85a90ad2) (w 0x1f6c323851b0a3a 0x10aa216c29b014e 0xe841cf84d1094e 0x6c4153840f073a))) (q (q (w 0x16a42b485470aea 0x13c428d851d0e0e 0x40422481f48857 0x1efa224c0a700a6) (w 0xb0616083a10656 0x11be30188750ae5 0x10aa23bc2170ddd 0x2bc2a2810307d2)) (q (w 0xa6c23b824f012e 0x43c08480f108de 0x135c26c82710ef6 0x93c057861688df) (w 0x11de23782710ef6 0x11bc23b82170b35 0xae01580e3031a 0x1a740c6c4d90d29))))) (q (q (q (q (w 0x782015c02b08df 0x141c450447780c6 0xab60f482ac88f3 0x5ac1618529028d) (w 0x1ef412b86cd0a06 0x16042a386d10f72 0x147438381e303d6 0x1b2402981f50e82)) (q (w 0x29c14d86cb0c6e 0xac44241478da6 0x11e623c851c8057 0x112a248c04503e9) (w 0xe8c2e644a98ee6 0x1222274c8ad081e 0x1222277c6051096 0x13bc1f486ff106a))) (q (q (w 0xcb42e544e989d2 0x155a277c84d0b82 0x131c1df44fd89ae 0x7360e681f4877f) (w 0x131e0d481f903b9 0x1752281c85f0c15 0x1762294c78f100a 0x174a2a1c78f0f3a)) (q (w 0x2761c583f3013a 0x26c1c5c053020d 0xb7600582dc8a93 0x11922abc4f11121) (w 0xaa22c0c203040a 0x7362a88523039a 0x14b6144852d0359 0x14c22c6c4dd0de9)))) (q (q (q (w 0x1552025c1e90096 0x13041af8499094e 0x82c2b785a31066 0x22c41218241039a) (w 0x1adc053825d0746 0x1f120e6c6110cbe 0x15c42094499889e 0x153c3be87430902)) (q (w 0x7ac19682a70a9a 0x15360a4824c8a63 0x8a417e832b0371 0xa94208840f06ee) (w 0x136407a80f7054e 0x16a42a3857509ae 0x41428d87070a2a 0x17e414d83e900a6))) (q (q (w 0x1a3435586c70c26 0x100435086bd0d76 0x43c08487b1026a 0x12ec213802b0806) (w 0x14c28787b881ef 0x1b1c30981098bf2 0x1be20dcc68d0d56 0x74a114c6010536)) (q (w 0x14342918781047a 0xaca11ec1e90aa2 0x1c7c20742b385aa 0x12c01a800085ab) (w 0xeb420884eb07c2 0x15f404f80a30632 0x8f4197888d0ac2 0x170c3628539105e)))))) (q (q (q (q (q (w 0x1aac33086c70c26 0x1af431986bb0d1a 0x43c20084050d42 0x184c29c8108806b) (w 0x12e34686ab0d8e 0xd409a81330802 0xac201810f01ee 0x8f44034035884e)) (q (w 0xf8c2ad409f865e 0xf7c20840a387ce 0xbf643a86348213 0x14c18cc50f054d) (w 0xbf21d6c29b084e 0xeac3dc82550ef6 0xeb40f581e503ce 0xfa426b84d90d86))) (q (q (w 0x1af435086c70536 0xbf621386c50c66 0x4d409985f90c26 0x1aec34686ab0f62) (w 0xac01a8403021e 0xab2015c40101ee 0x19ec01ac291014e 0x3de36b86630b8a)) (q (w 0x4ce28f8281067d 0x19dc2e080350d71 0xb040f740358cbe 0x16ec34480a7065e) (w 0x196431486750cfa 0x12bc14082ac83df 0x147c26d85350b9e 0x3fc41780a703ea)))) (q (q (q (w 0xeae26d8670867f 0x20bc01a81ef067e 0xd632a80ff01ee 0x1c1c21585470c75) (w 0xfa414d810709b2 0x1a242f880a700a6 0x3de32c86770c1a 0x136c0f7c4e10de5)) (q (w 0x112207bc0f7067f 0x59213fc28104fe 0x1304419816580fa 0x7940f387110ad2) (w 0x7d4387883d0a3a 0x1a1c02983a304ba 0x1e121d6c0a70cee 0x20ac33943e19146))) (q (q (w 0x1a2426c86808893 0x142c082402b8056 0xa5c0c58266895f 0xa9c15481d30526) (w 0xe1a29bc5370a9e 0xa3c230853980a6 0x118c238864a8aab 0xae19f802a88e3)) (q (w 0x28c04b8721081d 0x98c0b3850504a2 0x74c149829704aa 0x412131c2a70552) (w 0x136c37f41338266 0x59c12a82508ae3 0x151c2e6c1d30552 0x17ae28f87070a6a))))) (q (q (q (q (w 0x99a2f6c45909a9 0x48423042678cca 0x17d602381e908c3 0x28c295839f081d) (w 0x14140a88333066a 0xa4c14b825900d6 0x8f4156888d0afa 0x197c0fa81e9014e)) (q (w 0x1abc41785c10bee 0x3fc355869f0c5e 0x38c21384030242 0xab6257853682a3) (w 0x1c1c29a854704c5 0x1c6c19a81050a3e 0x12ec15642638746 0x1abc317823b018a))) (q (q (w 0xab6090842703d2 0x15f415682630d6d 0x17042fb81e90e56 0x1a7c31786af105e) (w 0x38c0a884030d56 0x546090842701fe 0x103426a844f0901 0x1c2131c4f1073a)) (q (w 0x13ac27142ad8086 0x48412b842c8667 0x136426b83e90976 0xcd438482a4866b) (w 0x197c09086b90536 0x100c35580e30bee 0x3fc20186ab039a 0x1cbc11441cd8242)))) (q (q (q (w 0xe140404335854a 0x1fc41c2c0d5019a 0x1ada206c029015e 0x2bc2068271009a) (w 0x3c40778388881b 0x1aac071840d0713 0x3fc0908151039a 0x1c6a0a8c4030056)) (q (w 0x3a0e6c31b0566 0xc62159c75109b2 0x1394219431b8242 0xb52206c2a309d6) (w 0x14c090880b07ca 0x984255871285ab 0x13641f2844c8957 0x191437f880b09ae))) (q (q (w 0xa9412e82570dbe 0x1c1c2b485470362 0x7d416087410a3a 0x6c60298121014e) (w 0x11821f2c4fd0ea1 0x135c37a444d80a6 0x99c04f85b088c3 0x6cc14d84eb0316)) (q (w 0xa9c0e982270286 0x14c090884f03a2 0xfa414d842a8317 0x4842dc85b1014e) (w 0x99c0f4818a84cf 0x147c29a84bb09b2 0xa9a0c5c7070a8e 0x7a43c0806b044e))))))))) (q (q (q (q (q (q (q (q (w 0x20d435486490dc6 0x14c18981210b9e 0x62c035c7070a8e 0x109c0908053020a) (w 0xa6c035418b818a 0x151c15287810b62 0x14c09081050e0e 0x62e213818b04aa)) (q (w 0x15f41f383e30399 0xcbc11e809f0ac2 0x1af42e186610bf2 0x484062818b0d42) (w 0x38c0a8842700a6 0xfa4216409f8976 0x135c26c86030cda 0x87c0db82230966))) (q (q (w 0x19c20c5c4bb0242 0x3c41eb831302f2 0x3c40c5812101de 0x27c071815107ae) (w 0x1bac0e0848a82f3 0x2204105816b0512 0x8a4338864b107a 0x1cbc14581e3038e)) (q (w 0x141c2a382a50552 0x484082851d0e0e 0x5e412a827304ea 0x38c0a8842700a6) (w 0xcac256409f813e 0xa9c207841106ee 0x16a42a3857501ea 0x41428d87070a2a)))) (q (q (q (w 0xfa414d80530242 0x19842fc86c70372 0x27c35086bd0c66 0xc4c09080ff0976) (w 0x27e071842702a2 0x6c4302829b0dfd 0x109c09080ff034a 0x3d40d2866e81eb)) (q (w 0x3fc0a884270242 0x27c025809f01c6 0x544189812101fe 0xe12025c0e3084e) (w 0x2bc3f882510032 0x3d614d85f4813f 0x3c40a787b507c9 0x166a0bcc77b07ae))) (q (q (w 0x27c0bc418b88e6 0x38c015827102f3 0x1ee437f41a58096 0x2bc3a841b18c0a) (w 0x6c41d1804d052a 0x3fc274817904aa 0x15d42a380ef01e2 0xac09081050e0e)) (q (w 0x69421380530626 0x1360a880e30096 0x9c43bd809f0c69 0x12c02685f905fa) (w 0x484015815101c6 0x1361c386768097 0x154a0a8c04b0806 0x34217800b05fe))))) (q (q (q (q (w 0xab43b74179800e 0x13420d2c1570052 0x1dbc1e7802d096a 0xc441e7402d89e2) (w 0x1dc00e81c501aa 0x1be20d8c02900e2 0xa9c13184eb090e 0x35400e806f03c6)) (q (w 0x104438d839d09aa 0x48427881b1064e 0x13ac37c41b18052 0xc9c04884110762) (w 0x78c145807701fa 0x95439782a9054a 0x13c40aa80290362 0x1a220d8c0410242))) (q (q (w 0xa9c207828109d6 0x3540f1839d03a2 0x1a4014801d00ee 0xc4c09080ff00ea) (w 0x1d9a03ac42700a6 0xf3c06880d7002e 0x8ba068c04301f2 0x1094252842f0f4e)) (q (w 0x3f206bc4f1043a 0x134406b808f0472 0xd6438d82bb073a 0x13c403a832705ce) (w 0xf4c06e80350056 0x151c28f853507ae 0x14c08287070aea 0x3840258121084e)))) (q (q (q (w 0x134203ac1510626 0x1a206bc4f101ae 0x1dc0388205000e 0x3f404880d70196) (w 0x740664069853e 0x23c0d281570052 0x118c26a406980d2 0x20c401683cf02f2)) (q (w 0x1d40348327069e 0x1d241eb84f101a2 0x1c1c2a385750362 0x14c082851f0efa) (w 0x38406e83d307b2 0x484189803501fe 0x109c025865502a2 0xa44315402d8056))) (q (q (w 0x9cc13a82a50c96 0xac0d8802d04aa 0x147c3be83d907a6 0x41438385750a8e) (w 0xd407080dd00a6 0x12c0a883130242 0xcfc33f402d884e 0x332016c04b005a)) (q (w 0x2bc2f54035811e 0x38406e810502aa 0x136c2dd40698242 0x1a408281e900d6) (w 0x1ae21380530242 0x78c014887900dd 0x38406e806902aa 0x109c02982710082)))))) (q (q (q (q (q (w 0x6401a404180d6 0x2bc0ba8251000e 0xd60a6854c8033 0x10400c80e101ba) (w 0x54427882710ef2 0x12c32a802b005a 0x3fc20180f68033 0x12c32a8121084e)) (q (w 0x3d42f8402d8032 0x20b2020c6890b76 0x109c020828f0bea 0x61425880868083) (w 0xec41e484d509a2 0x13c4138877902be 0x84426b868480d3 0x118c22c862b0fb2))) (q (q (w 0x1a0c0f180690616 0x17c414d8531089a 0x109c27881210d12 0x1ef4238406b84e2) (w 0x1be403486fd0616 0x14c40f184df09b6 0x134035828f0aaa 0x48421384030082)) (q (w 0x27c27882710ef2 0xac00c802d04e2 0xeb432c40198096 0x9fc2d0402d8242) (w 0x136c2a386ff0d72 0x48429c81f50e0e 0x109c201802d0756 0x1fec2e6402d8caa)))) (q (q (q (w 0x15f42a8850d0a46 0x48418d84eb081e 0x484206404180a6 0x12ac16a404d8746) (w 0x14041d18041009a 0x19f4344812100a6 0x12f2020c6290cea 0x123c295844f06f2)) (q (w 0x103c38d83270652 0x202c395857d0b46 0x14041d184f104c2 0x1360f1812100a6) (w 0x1d0c26184990e35 0xa942a5854f0e22 0x104343404d809a 0x48409940418cee))) (q (q (w 0x109c2b8804080d3 0x14c034831880d7 0x1a60908427070e 0x15d4260843f081d) (w 0x41428e87070e22 0x1b8c293859709be 0xa4415183a30c92 0x79c0f28121051a)) (q (w 0x13437c407580a6 0x13c432486e30d52 0x7ac0f183a30242 0x1a41c3807509b6) (w 0xb4201804100d6 0x109c02586550032 0x9a410888688033 0x662008018805b))))) (q (q (q (q (w 0x10606f80db0c71 0x136414d814710fd 0x151c01886d709ae 0x3fc33181f50e0e) (w 0x642fd842700a6 0x17ec14d86d68063 0x1dec04f80c88097 0x95428782a4809b)) (q (w 0xac018804b009a 0x38c21380530032 0x6435d84030d5a 0xc629982448057) (w 0xac08980e30bf5 0x100400c88370032 0x6420284208033 0x4a409885b08033))) (q (q (w 0x15742b380128057 0x1be426c86ec8027 0x9741d184c28097 0x1a609487d2809b) (w 0x1ae358846b0d65 0x2c003800d0ab1 0x6600c846e801b 0x17ca03ac20b0489)) (q (w 0x136c3394077822a 0x23e0de82dc810f 0x1a0204fc5710d0d 0x136434440c989b6) (w 0xeac32c40cb89c2 0x48408d85d8819b 0x48409785d281a3 0x3636d800c81af)))) (q (q (q (w 0x181207ac32d06a1 0x1ae207bc6ff07d2 0x32c064406b80d6 0x3e600e86b48193) (w 0x32606580c90de5 0x1be2065c37b0fc5 0xb241cc40fd88c2 0x2c003886a81ff)) (q (w 0x4ce11784b6822b 0x21b20a3c73b03a1 0x72c2db41518802 0x42e085887682eb) (w 0x226a0bcc3fb111d 0x8ec04e418589ea 0x69627b889c813b 0x22320d8c42905f1))) (q (q (w 0x5841d841b7823a 0x42e042810a8373 0x227a0e3c2b90441 0x80c0dc41cd89f2) (w 0x2e405a814a8373 0x79e0de81ac83a3 0x80e2f084e10bad 0x181a102c7491061)) (q (w 0x194a10ec6230222 0x178210fc419078e 0x1b1a110c6bf0752 0x52a111c6d70746) (w 0x2140604227810a 0x8ee0d482dc8183 0x8f606880d70c1d 0x13ca096c12d0b79))))))) (q (q (q (q (q (q (w 0x12dc01a425189f6 0x98e0788261829e 0x99e07880ef0ab1 0x183a096c12d0bb1) (w 0x7c4051407780ee 0x2dc2c3427390ae 0x4a409085e884ff 0x4842a2407780ee)) (q (w 0x37607080dd0c5a 0xc72070c0f10afd 0xfa42f942818676 0x22c3eb428d8d3a) (w 0xa3c13180c8851f 0x16ba131c18b045e 0x16f2097c131025e 0xae01585f3024e))) (q (q (w 0x21d203bc0dd00ed 0x67411d40dd896e 0xf72093c1df03c2 0x10c4182413185e2) (w 0x4c417a423b855e 0xa4617787a88263 0x162a04ec09d1155 0x14a43dc42958176)) (q (w 0x5240a985888547 0xabe16283b8855b 0x39607280e90ab1 0x196a074c1ab101d) (w 0x741cc42b98a86 0x48434a42c58042 0xb9e30d82d58d9e 0x17cc2ec81110c1d)))) (q (q (q (w 0xbe608c85d085e3 0x1c2a17ec25f0e19 0x171217fc88b0132 0x4be09785df0256) (w 0xc16197874d0fd9 0xc462668441093d 0x107217cc11305f1 0x77a09dc3530276)) (q (w 0x1d74081431b8402 0xca61008354863b 0x4b6097812d0d1d 0x17a2097c5290551) (w 0xbc417c85d30246 0x181c089869c85e3 0xd3e0bf838285f3 0xd4e0c080bd0d69))) (q (q (w 0x21cc01e80db0295 0xf601e887286ab 0x94c40a80b70295 0x53400e81e0816f) (w 0x182a0a5c2150496 0xe4a04ec3f3013a 0x7c0c342158ebe 0xdde0248106830f)) (q (w 0x17b21bcc2ef0e71 0x15c191438389ea 0xe16398810680af 0xc8a07ac0f50715) (w 0x13d43dd43878806 0x3fa0e2c79f038a 0x6540d840ff880e 0x106407d80ce832b))))) (q (q (q (q (w 0x6c614d888881f7 0x49a1ccc3af081d 0x21d41d5c19f046e 0x11dc030814c875b) (w 0x14625380508763 0x1e005800710cd 0x125a005c5290571 0x21431642b986be)) (q (w 0x25604a80ce878f 0xbfa1e9c1fb1085 0xb7c22342ff8232 0x26c1c742df8fbe) (w 0x46427f43d98752 0x12321f2c52307c7 0xfd410f43e78692 0xfbc20c41c7838e))) (q (q (w 0xadc1728094843f 0x56c0af8206812b 0x7740c381da85cb 0x77619b8410830f) (w 0x11da09dc3cb0275 0x1d0c0ee43cb82fe 0x6460c8845283bb 0xa220e3c137038d)) (q (w 0x156a1f7c72d034e 0x1f0a1cfc39f0742 0xca1f9c5470b3a 0x15941c68373092a) (w 0x101e1d28412871b 0xc8419182e10605 0xc0e078855885c3 0x32206c17b04cd)))) (q (q (q (w 0x8cc0ed88490386 0x103435a80fc8833 0x9a4136800c81fb 0x3f405c80e4881b) (w 0x6ac01b884681cb 0x214c05b80c0883b 0x10740ce80e51092 0x3407e8249048e)) (q (w 0x2d406040e5881a 0x2d607e801d04fe 0x7405a803702ad 0x8b205ac0fd0492) (w 0xd7c2d5427f8356 0x30437a83ad083b 0x18741d4811909ba 0x8b405b81d10d82))) (q (q (w 0x1a5c05a86ed04fe 0x92436d86f701ca 0x10342f180fd048e 0x9ac137800c816b) (w 0x1064144400d816a 0x924123800d0352 0x2d6126800d81fa 0x21405a817b0605)) (q (w 0x4743a040b581fa 0x17c2e586970c3a 0x52c022805503c6 0x2d412581e103b6) (w 0x17e07e80970516 0x92c0f080370295 0x17e07e805f0512 0x1eac0be87ff0c7d)))))) (q (q (q (q (q (w 0x342c680b58356 0x3602f86ed01fa 0x17e34d81130c09 0x73a060c0d10d1d) (w 0x7fc40840d183d6 0xafc10a810281cb 0x3f61ee832506be 0x216203dc30100f5)) (q (w 0xd6c1ac4135826a 0x6ae0f084268297 0x1e520e7c25d109d 0x163a116c25b0232) (w 0x96c12142478132 0x1d543c0424b8132 0x119213fc1e9008e 0x464060435983f6))) (q (q (w 0x30611e85df0c2a 0xa9a11ec2170315 0x11f4114c6970452 0x147c383877d0a8e) (w 0x1be40f5869c86b7 0x13bc19886d0875b 0x7ac23586948663 0x1036240847b075a)) (q (w 0x9da20cc1f9084d 0x12c42c881850792 0x5640af84f50372 0x5841a581c4830b) (w 0x9de16c81948373 0xb6619283010645 0x1b4432887770c29 0xd2e27c84f2864b)))) (q (q (q (w 0xf2635884d90d71 0x2bc12981810265 0x13d410b838910ea 0xa741aa413389e6) (w 0x9b4034842f0bee 0x17da14ec68b04aa 0xd56132806901c6 0x1aac1d181330bb6)) (q (w 0x1ae4345834b0d5a 0x4ce27984f50d6e 0x2f412983690f41 0xd521c4c133042e) (w 0x209a1aac68b075e 0x1284129829d088a 0x176c01688690166 0x4cc1c4826306aa))) (q (q (w 0x85c35686b90d6e 0xb627984f50696 0x13d407880ef04c1 0x236046819e8167) (w 0x112c00e84830efd 0x4ce0c082cd0d6a 0x98601380250d69 0x13d4099822f01b9)) (q (w 0xb6279802d0166 0x112c3db84cb08cd 0x8bc26240b382ee 0x2cc099c87501bb) (w 0x85c011801d0646 0x4ca059c26110ea 0x85c05982530302 0x7e00f80f88167))))) (q (q (q (q (w 0xea411b82b9033d 0x112c26586b704f6 0x85c262822f02ee 0x46435586b5012e) (w 0x2e430885db0d16 0x98435a80af017a 0x60406e40f990ea 0xb443a80b301f2)) (q (w 0x93c44a84c4805b 0x89c43940b3842e 0x13143ff87aa81bb 0x3c405987d10f6a) (w 0x2ce279802d805a 0x191a07cc3a30e39 0x8fc3974133865a 0x89e11e824c82ef))) (q (q (w 0x17fa11fc463091d 0x2d4127424d81c6 0x186c08c85aa816b 0x1da444982210172) (w 0x8bc0a7835f06a6 0x17842c9819f011a 0x9a411b86950de2 0x21cc29680b504d6)) (q (w 0x2360af818b007a 0x67c43a836f0e95 0x23411c82330b26 0x7cc059408d8316) (w 0x151c383810500a6 0x1a540c58113054a 0x3c30d887504aa 0x3c407780ed0bfe)))) (q (q (q (w 0x62c213828b01c6 0x214078800e833f 0x7ce0c58875049e 0x211c0ec81c300d9) (w 0x3bc007801f02f6 0x62c14281f301e2 0xeaa0bdc19f011a 0x186c00f8119083a)) (q (w 0x74406e86bf0442 0x1ad405b86f10bc2 0x5bc137826d0d2a 0x1b640d480b500da) (w 0x5ec439803d011a 0x1ee42ff408d8316 0x1c1c379854701c6 0x95434a83e30232))) (q (q (w 0x2f405786bf0bc2 0xf40e880dd0c36 0x1ac205ac18b10e6 0x754376805307ce) (w 0xf9c37640b781a2 0x151c029872f0d62 0x172405b87170e76 0x44c12640b784fe)) (q (w 0x1a5412a80b701a3 0x754068873a816f 0x2dc278802d00a6 0xf40f381a70d2a) (w 0x70405a86b502ce 0x234213852d10e6 0x186a016c18b02f6 0x93a016c02d01da)))))))) (q (q (q (q (q (q (q (w 0xf4016887501ba 0x372016c18b02f6 0x1f443da403d807a 0xf2046c18b0ffe) (w 0x3c4046403d850a 0x62c43a87ab049e 0x18b408983e0811b 0x1d3c07885450ae6)) (q (w 0x2d6145827d01da 0x1c1c2a382a50d39 0x1b1c2f3811109fe 0xb426c84210c0e) (w 0x38c145808d04aa 0x2d405e80af0172 0x9540c58873010a 0x192a05ac097011a))) (q (q (w 0x7c00181ad02e2 0x1cc1ab813c816f 0x6dc19a85cf00de 0x2dc0df81a9084e) (w 0x95434e82a903c6 0x874210818b003e 0x77c0d6406f8bce 0x1bc154815f03c6)) (q (w 0x13fc38385470d3a 0x1b1c2f380e3043a 0x95401684d90842 0x2d40468249012e) (w 0x2f40c5801f0006 0xf405c8017015e 0x20ea00bc18b016a 0x60411787b5098a)))) (q (q (q (w 0x23407880ef0292 0x5e0c580170d6a 0x32200fc0570075 0x3b43114017802e) (w 0x38c303402d8226 0xb6064869d005a 0x3a01dc0e30191 0xfec07380ad01d6)) (q (w 0x1b3c21085e10b92 0x4a40898123024a 0x136434a803b0bfe 0x48436b400f805a) (w 0xb5426c802d8d3a 0x15e2008722807b 0x4c2037c3ff0399 0x13e40e3406580ca))) (q (q (w 0x2b608f8304811b 0x64205ac3fd0fe5 0xba404a40b78852 0x7e001801e812b) (w 0x3f205cc2b70295 0xaec05c40d18806 0x3761de81508173 0x3ae02381e90631)) (q (w 0xe6c07ec2cf045d 0x25c20083691032 0x62c3ed81031126 0xf0c0a84111801e) (w 0xf3441c86ce823f 0xd3c2e44123873a 0x12c0f581f7084e 0x342098c1e30706))))) (q (q (q (q (w 0x7ac21380d180c6 0xb0c35882810096 0xf6c1ea8393057e 0x12941bf835f07ae) (w 0x48c098822f0dce 0x1bc408f8893014e 0xa9c152825504ba 0x1c1c2b485470aea)) (q (w 0xbfc2f081110a3a 0x1bcc2ff86690536 0x5c0c586d90d2a 0x3bc15980e3001e) (w 0x195a091c0c901e2 0x217414083ad01a2 0xf6c1ea8393057e 0x12941bf835f07ae))) (q (q (w 0x1b94007818b045e 0xacc088851d0ad2 0x29c06480f101de 0x5c09184d90ce2) (w 0x7dc01084a88263 0x5fc1a785cf03be 0xc2a0a5c43703c6 0x1dcc2e784f5030a)) (q (w 0x109c0f581e9075a 0x78c09884370296 0x3c407782b3002e 0x48c26c869d0192) (w 0x100c3bf41318316 0x11402986b90297 0xd6c1938469028e 0x147c3be84d90902)))) (q (q (q (w 0xb5c16d8032828f 0x1b5a019c4550562 0x1f4419839f0ea6 0xbec0b68245041a) (w 0xcc240835b028e 0x124c21b83830096 0xacc008827d0316 0x141c35480f101de)) (q (w 0x147c3be851d0ad2 0x141412a80a70976 0x14bc29385630a76 0xa5c14985250b0a) (w 0x3240718607054e 0xaa412c86490dc6 0x136434e87070a8e 0x3441f784268067))) (q (q (w 0xf6c1ea839310ba 0x8bc37584a506be 0x14742b4800f0316 0xacc088851f0a6a) (w 0x29c06480f101de 0x28a068c0170ce2 0x1b5c20787cd05a6 0xcc1ce83cd0ec2)) (q (w 0xa4c12c850501a2 0xa9c154828b052e 0x47c44980a70262 0x181c354869d001e) (w 0x151c371864901c6 0x19c408887070aea 0xacc00b812309b2 0x62c06480f101de)))))) (q (q (q (q (q (w 0xe7403c80c68067 0x224c29d8151041a 0xa4c0c481310a4e 0x26412082a9036a) (w 0x179c12d888b0496 0x3c0c584930066 0x38c303869d04fa 0x141c28986e30c92)) (q (w 0x44438385470a3a 0x5c09184d90ce2 0x32407880ef0566 0x128c1ce87988067) (w 0x5b203cc36902a2 0xe9c21c80b703d6 0xdd403e88330726 0x14ec2cb852f041a))) (q (q (w 0xaac0c485270a4a 0x1e444980a71102 0xaa415281b50526 0x151c01986ff04ba) (w 0x1c1c38885070ad2 0x192437181110a3a 0x136434e86070ce2 0x62c24980170246)) (q (w 0x44071827d001e 0x32407880ef0566 0xe3c0b284c0801f 0x5e17687028023) (w 0x32400780ed0841 0xce1d18432801f 0xc4203cc1e30789 0xe64310407d8962)))) (q (q (q (w 0x131c21340b78c2a 0xdb410d84a481a3 0x1a5c12e86f68223 0x139c0ee41238cd6) (w 0x7dc15385090a9e 0x51e1bb85c48263 0x7820afc1ff06b1 0xcb403541658762)) (q (w 0x107a035c48108fa 0xd9c0c5416d89e2 0x15d413982a682e3 0x4942e2417b8a8e) (w 0xae01585fb0d1e 0x10f2092c1ff047d 0x1db43a24181889e 0xd5c05c418590c2))) (q (q (w 0x2d43d48347069a 0x8d406740b58b4a 0x82c00740b981aa 0x6461d483f28313) (w 0x28a0cfc287001d 0x28e208871b0742 0x69e0c58213001d 0x17442ef81290bb1)) (q (w 0x124102851e8253 0x24a0d6c377065e 0x1eb2049c40106d2 0x1364373413b8276) (w 0xae06c802a836b 0x69c08a88510e6d 0x131c0ef800f0316 0x2cc0c541158c62))))) (q (q (q (q (w 0x6fe18984030167 0x89a0e0c0470e55 0xcdc09841c78996 0x7360df80c88263) (w 0x62a0e8c01d0f19 0x1e5c21341d586d2 0x3c10b80c883b3 0x18407441dd8316)) (q (w 0x145c30340618006 0x79e0ad87a481d3 0x19e2065c0cb0fa9 0x3a0f9c82502fe) (w 0x15441b041f78432 0x8c39442058afa 0x60e41181830f0e 0xed415e807d0729))) (q (q (w 0x4e405a407d8802 0xb0c1d18390816b 0x15d408483dc841b 0x41421d870705da) (w 0x104427580ea8213 0xb7a075c1c10afa 0x161a0e0c1c508b2 0x1e0c20941c582fa)) (q (w 0x1c1c2b485750722 0xdc1e342198a3a 0x1ad4224421d803a 0x193c0be818b043a) (w 0x6743d58448843b 0x14fc0de818b0412 0x193c0be821d03be 0x1a44108800e8413)))) (q (q (q (w 0x6f410481ff0423 0x5f410e81df0a7e 0x8420dec64f0316 0x62c32781f903fa) (w 0x7dc3164209837a 0x6f41048039069e 0x6f6327817d0316 0x1a3c06083a501e9)) (q (w 0x179a0fbc60f0bb2 0x1d2104c5e109b2 0x36406b40758a0e 0x62a06bc1290bbe) (w 0x12432f40d99032 0x11c19240498b72 0x198c41485c5014e 0x22040c781d28253))) (q (q (w 0x14d428e850702d2 0x7b428841698a3e 0x63e02386f90dd6 0x62a0e9c3450641) (w 0x1b8439441ed894a 0x67c23b802300c6 0xf2c070409f813e 0xc4c059806081c3)) (q (w 0x147403a800e80c3 0x188402f80a70fb6 0x6fc33780ed01c6 0x11dc04f86c502ce) (w 0x100c07080610afe 0x1cdc0c5405f81de 0x24002800f00c3 0x44c0c682f88013))))))) (q (q (q (q (q (q (w 0x127a03ac42101d2 0x7dc345409f87ae 0x64104811b048e 0x29c442820b084e) (w 0x38600788170842 0x1142cf847903e9 0x3c415940e9814e 0x59e0d481e102fe)) (q (w 0x3840b3803d01d1 0x1f7423281c10096 0x224c10d820b09e2 0x101421083fb0802) (w 0x85c0d38403102e 0x27c21a800f0192 0x1004201809f077e 0x11401e81f4813f))) (q (q (w 0x101421083fb02ce 0x82408d84fe81c3 0x66421780e10032 0x15b41c882bf0896) (w 0x29c39e85410a16 0x69c2108885102e 0x1014449800f0416 0x13c4267825507f6)) (q (w 0x32410b821b0802 0xe74007809f0936 0x78c3be806a81d3 0x6a407081db0a3e) (w 0x12c1fd88850806 0x46c07a83c880d7 0x1ac21380190412 0x221440b804b014e)))) (q (q (q (w 0x117c22c842f0842 0xe74074844f0886 0x85c449821b034e 0x3c04f84010192) (w 0x38620183fb080a 0x824285811b0205 0x1ac39e80190a82 0x10844428817014e)) (q (w 0x9542278443085e 0x13443f084cd0346 0x13c420283fb01c2 0x224c10d820b034e) (w 0x126c20080c9042e 0x1242035c00f013e 0x109c2be81df0a46 0x27e05380f510c2))) (q (q (w 0x82400c828703b5 0x12c01e809f074a 0x3c0d084630336 0x10841fd88850192) (w 0x27e20183c9080a 0xf2416181b510b9 0xe2c092842681c3 0x1efc193832d0096)) (q (w 0x3a61c8856f0a46 0x82413a809f09a9 0xf4074839d074a 0x29c1fd888509e2) (w 0xf242028421102e 0x224c035840301c2 0x100400780c9042e 0x95c14d817a813f))))) (q (q (q (q (w 0x16d42e385bf0b9e 0x115c23785b10e0e 0x12c07182ab0fb6 0x6a40c381f903f6) (w 0x155c10484650032 0x384105839d074a 0xfec44282c1013e 0x205c05384030792)) (q (w 0x108420082171126 0x101400780c9034e 0x108440b87cf00d6 0x1ac20180e1080a) (w 0x3c06482171126 0xfec210803d0802 0x7e4003406b880a 0x4642d7409f83fa))) (q (q (w 0x4742e940e98b66 0xc2074c0e90256 0xc60a181450282 0x168c1ec80510f5d) (w 0x1460c583e50ade 0x62a092c2130315 0x12740c5412b893e 0x50e258818a8283)) (q (w 0x62a0a2c21b0315 0x1f8c0c541678f6a 0x61e2d3818a82f7 0x62a0c6c37d0315) (w 0xdec0c541998772 0x68e40d818a833f 0x62a0dfc2310315 0x12840c541c1901a)))) (q (q (q (w 0x5460a8818a83ef 0x62a0fcc7fd0315 0xa3c0c541fd8e4a 0x15e02b818a8423) (w 0x62a109c2af0315 0x47c0c541b98372 0x446088818a823f 0x62a03ec07d0315)) (q (w 0x1ecc0c540dd81ba 0x32e065818a842f 0x62a049c0930315 0x4ec20d406b80d6) (w 0x5b60b684168277 0x62e23f827708f9 0x86e2a483a506a1 0x196c08988010c15))) (q (q (w 0x38c066421d8bde 0xdcc3a2421d843a 0x4e2b3832d0026 0x1ca0d1c2110345) (w 0xcbc33585b90b02 0x5ea039c667065a 0x8460cf81d50776 0x182c338857b1071)) (q (w 0x87407180ed0bde 0x754200839b012e 0x6641088663073a 0x4f403841998346) (w 0xe6c211801b0092 0x40c0828097008a 0x3b4383860b043a 0x47c1ce840f0aea)))))) (q (q (q (w 0x704184830f02a2 0x5ec07180f107f2 0x68c0ea8401043a 0x198c0c683df0816) (w 0x3c40e081510422 0x1cc2d640718346 0xaf432f8663060e 0xe740cf82110e4e)) (q (w 0x54416382cb0036 0x3c415f81c10126 0x1c402b819905da 0x87406c81bf0346) (w 0xfa409940718cce 0xf443cf86710cd6 0x1ce305821d0816 0x19c410e82a30cb5))) (q (q (w 0x87408187070a8e 0x2c403986630776 0x8bc167839b012e 0xc3417783010cbe) (w 0x15c03882b50576 0x100407185ef02a2 0x1ce0ea80ed0c16 0x8bc17a87e50efd)) (q (w 0x24c038821d012e 0x3b43058401073a 0x1cc3d4866303aa 0xbd2099c1510cce) (w 0x75403981330846 0x332039c0cd0802 0xfc039862701de 0x3f80ae))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,8412526041763293757582),(4,1532051),(5,136351656902713),(6,1080966727188471920),(7,178),(8,511841506800300719987525046715560516452374),(9,562165912425303196434723913719253702295586),(11,12323339334091253866566),(12,123160269013145),(15,67103057766500568564744331),(21,123155973799969),(22,123153624080415),(23,515043509127709532471063355532),(24,247723820377620494),(25,36574286124867380379582496),(26,828762946549137542),(28,96768768655499),(29,157),(30,15032655903),(31,120960708952118),(32,1008909131405377632),(36,7600878292668978028559),(37,1966192),(38,113643491624268673533354039),(40,463044887513483506840194244633),(43,14765711562),(46,8523395675534191108231),(47,9150517408498885935224),(48,102816350814342),(50,122060556353675),(51,927828394321764486),(52,4612122915974116999197),(53,2040031),(54,98967590600810),(55,72846304049984285953097870),(56,124259243835446),(58,10604478497),(59,86870411976737),(60,96218407903247),(61,7564079388915934544008),(62,633900564269808412394924900552),(63,544757697290793403921059741836),(64,116560246309013),(67,12483272768),(70,8892357587953001930905),(71,1026919682966642856),(73,14429577351),(74,517519691585273118271856623762),(78,963870386419859479),(79,8412526042863006523534),(81,555399310875267255700511885950643375169565),(86,436899746691670033),(89,122058341539918),(90,77379665184065855115468945),(91,871584749322576784880501506073),(92,7969808679346279465096),(95,549710667370013839713662861458),(96,123155906756641),(100,186),(101,9150602996135944142983),(102,12483739702),(104,842268247806033966),(107,1008889883777048600),(108,15168364722),(110,123709487784071),(112,126457662332999),(114,1085494515534741673),(116,711652313672458273),(117,309514329224242535092246011921),(122,279803768576604364068803043350),(123,1116978477548707933),(124,113643491678320666228826199),(125,5192853998655858842441866783408264),(126,124808999788679),(127,1040450275608486038),(128,16926990841650492131688462),(132,549708849627267291789582917646),(133,10134609950),(136,124259243876499),(138,8412557567510642303118),(143,136903627317383),(145,1117024661197946937),(146,12550840499),(147,68915671633582329186009230),(148,2676402520823317751747073096962196836840636447),(149,16376414418),(150,123155504037921),(151,96723215973969593341706272),(152,37783101264002722077868049),(154,65289410557456870878118033),(157,9445759910164288446609),(160,16443400371),(161,16712114389),(162,12550824083),(163,708169407630230618701518069782),(164,91819019944070),(165,1040445877024571527),(166,98416089710726),(167,124804368777350),(168,14497276039),(169,92918531571846),(170,95117554827398),(171,99515601338502),(175,8892357563211104788655),(178,7637758287067730985106),(179,124258908332215),(180,86743637538542289527496718),(182,1013430876934635680),(184,1745107),(186,131951059410991),(187,279794095989347741577211330592),(188,122601989398551),(189,136354610184402),(192,1612416770911297606),(193,571997215260460429914624344232),(194,279805582297415733729571758112),(195,136904298913997),(196,51),(197,61146921975065661993044060364001869858),(198,15168413909),(199,4868347794773201938262183125368849),(200,8356986654850057351666474860937241),(201,824254950418882710),(202,297137347494716231541116469282),(209,124259243868342),(210,1121530462734844057),(211,1532085),(213,93469629595694),(214,255044967754003262176997064721),(215,837765749099577482),(216,96718677764131256539545629),(218,15436062822),(219,2398328957001978265617),(220,1121528813870391469),(221,846779546028318867),(222,127005874454574),(223,15168364725),(226,8523238035801190350995),(227,9482747978299580276902),(230,1695927),(231,36572404367796484708753422),(232,999913480378310791),(233,8892344075503846113422),(234,1761491),(236,93469830922286),(238,183),(243,131953543487632),(246,15168323762),(247,1015867),(248,123616834470152191827386402),(249,9150666051479267565703),(250,10551929453568162258958),(251,136354609922226),(252,16376414423),(254,14430118089),(257,12483493912),(258,13023964330318157512736),(260,1245208),(262,103367622153040725921095702),(263,8412557571359201657000),(264,124259915210967),(265,8523422701530539262156),(266,1292580927314640918),(267,122060287959190),(268,5821601264192622597786457839239190),(269,240186664709775253519741476889),(270,12214255649),(271,9445746397715736297629),(273,1008923972597653593),(274,436897547668414481),(275,102816686727334),(276,11806997156854105505824),(278,2398324455051618361358),(279,1884387),(285,77380403125890795112587464),(286,12550856883),(296,136355549806814),(307,131953945788528),(326,85768417288256),(328,8412728726839155613899),(330,8191322730618527293575),(332,96768432947246),(341,3209985700644520198175),(342,74962256293718157952106630),(345,9799024774),(354,999917878961627271),(360,122608969900166),(364,999912930488664206),(366,1026919682631098536),(368,68916963067817418620002446),(369,9445818455309170581646),(370,131953543487662),(371,123155906379809),(373,1117024664621359281),(376,86871888822305),(377,1044962120432017583),(379,1504253408134668358),(380,85770228736031),(382,571996609764109550677863374870),(383,292766964819157017),(385,1080966724705108080),(395,4464548965583463874585),(397,1085463728604979342),(398,2066283055127843823638),(404,9445818460256570040465),(408,1080987069696835665),(409,37783396393906147640672288),(412,1026944424327389391),(413,1085492868750647503),(414,1026937277300465809),(415,59),(416,16107651184),(422,1026944424327389329),(423,1040428282691068039),(424,1292586425275514912),(434,999917329071677587),(437,999917878961684627),(443,10551893412126692392977),(444,1040449725382910157),(448,1026944424931434711),(450,14508844018487257410486286),(451,114363102445710),(453,10551893420373096783894),(454,15054083459546891345990),(474,1121521666105204940),(475,77380403125894095123636397),(484,1687630),(485,1040445325121503367),(487,1121521666105114777),(489,1085470876840091821),(504,125359158263965),(506,1026944424931295389),(507,8412728729038313152669),(515,12986944724889504055321),(518,13577884564290185855023),(524,97318390079534),(528,1294366),(529,968389382498336903),(531,1425454),(535,124806650757288),(557,9445746397715199402129),(562,1026919683100868776),(563,1117024664621220008),(567,64),(580,12987052816778589241376),(604,136355885252788),(607,2031736),(630,10588822942266880737311),(639,1288077324331507737),(641,7600878300365559554063),(642,15089887040847405711394),(643,3449143),(644,34156139261156903793066016),(649,3449113),(652,828762948495417479),(656,1117015865104793657),(657,3547423),(670,3383607),(674,711649014735487006),(680,3547457),(685,15052993570294320398402),(686,3383631),(687,3579060207452397232153),(691,3383639),(692,3449175),(700,3023201),(705,3481959),(711,279794095952431733781381193750),(716,4612122915974116933661),(754,1117015867252736089),(772,5821685454393598548673618205999129),(787,819735405792378934),(790,80273610948672),(792,842269899086766219),(798,215421214094086426220741001247),(801,999917328870719511),(803,3579082725447983947798),(805,98967590600828),(810,14362820694),(840,98967590600768),(884,9150620988537844391975),(896,123155906691105),(898,125359158403281),(899,3383583),(902,571996609764109550677930729494),(903,19647110820264355939139598),(904,3449209),(906,1026940026482163865),(908,36574286124865180886564896),(917,238046415151118),(919,11806425149669892284448),(921,1040450275608510671),(922,1044962120431952007),(926,11437373169657520209951),(927,10551974489564368805902),(928,19647258394216945615552526),(929,3514721),(930,12618036865563303231567),(931,1445708812874547232),(932,3481935),(935,10537189434),(936,80273610948732),(937,2040033),(939,19647110851799450076315670),(940,19647073926779507122053142),(941,26599578080273431238426646),(943,2810143),(946,1292563332980850710),(948,1040432131183337622),(949,9150593984536427307062),(954,85769021038653),(958,3481969),(964,136346555850807),(965,68177841561655),(967,1116976274834137143),(968,127008023109779),(969,19647258430258388293386262),(976,999917328870465671),(977,36574286156395326617550880),(979,9445854489054595588249),(980,1026944424662982860),(987,127007620407462),(988,11806479192865420607517),(991,29319698144468883111936022),(992,1288059732078338073),(995,1040449725517127830),(996,122059751022731),(998,3579064711049474465814),(1002,999917878962176135),(1005,1288077325875019807),(1011,968388282986668167),(1012,16712081630),(1013,819754099772031030),(1015,117660294234140),(1020,1044962122311327951),(1024,12215115830),(1025,9482639882013656686742),(1033,279803768724178316658479456278),(1035,1490998),(1038,1040432681274695830),(1039,788210208669253766),(1040,67707557569739948162424879),(1041,1040455773166624934),(1050,927820696397815889),(1051,15033909344),(1054,26296202859679909463449614),(1056,1121530461661241528),(1058,824256600088977543),(1063,2398328957551801262094),(1066,8892141388779454971934),(1070,1035941172315086919),(1072,12987016787981637378080),(1073,1044962119425318983),(1074,1117019159747502185),(1085,102816149790890),(1089,3209981194295308451871),(1090,1835104),(1097,1753174),(1111,55012581810496695578968118)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2563793,get4 s2563793 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2563793 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x182c32380fd0c85 0x3bc07880ed029e 0x1c40ea8401019a 0xe04331832d07be) (w 0x87432f8667007e 0xc6c32640738cd6 0x24c3d085b90a06 0x3c40a780ad020a)) (q (w 0x334400860b01de 0x754200865f00e6 0x103c2be852300e2 0x87433383810cc6) (w 0x1ce01f83df073a 0x4140a780e70c15 0xb8402280930f92 0x148c38280710802))) (q (q (w 0xe04331840f0afa 0xf7c1ce821d0cce 0x33201fc073007e 0x544042862701e2) (w 0xfe200803f042e 0x57432584d90db1 0x87a038c16102c6 0xfec22d40738272)) (q (w 0x1edc0b882bc810b 0x7420181d105b2 0x5c419c40ad80e2 0x224061840303a2) (w 0x173a066c071039a 0x39e40b84d9031e 0x1a5437980eb0b91 0x109c210812901ce)))) (q (q (q (w 0x49c42040e78e02 0x3c06481a70282 0xaf419e833b01ce 0x8c449809702e2) (w 0x74419382d9019a 0x224061801d004a 0x39e03881cd0806 0x942075c2230dfd)) (q (w 0x100c0e881710676 0x39c0e680890186 0x8c0568071019a 0x73404480c3004a) (w 0x22601e8420804b 0x322012c1d50049 0x9601280ad81da 0xaf2061c1a70191))) (q (q (w 0x1c438a40cd80e2 0x49e03887a881cf 0x1c12094c0710769 0x1c41f8413380e2) (w 0x57603883ce827b 0xd320b0c07108c9 0x1c4107416380e2 0x63e03882dc82e3)) (q (w 0x84a0ccc0710521 0x1c41fb419f80e2 0x73603883f48383 0x232003c071000d) (w 0x1c4047408d80e2 0x57e038815e811f 0x60a05ac0710169 0x1c403e418380e2))))) (q (q (q (q (w 0x456038811480fb 0x27a09dc0710275 0x1c41c0409f80e2 0x1ccc01280fe80e3) (w 0x3fe26c86a8804b 0x1a8a107c1290049 0x8f400740ff81fe 0xaa403c81068427)) (q (w 0x1e8a03cc5510a46 0xcb42288185092a 0xbc0e18206830b 0x564071829e840f) (w 0xad40e5820702b6 0x2d427c81390086 0xb94017415987fa 0x13e40ac807f02b6))) (q (q (w 0x72c1fe80b50272 0xbe02182bb056a 0x1a72006c00d0d05 0x58c0b640438242) (w 0x2d608c869c80ff 0x183a09cc3490fcd 0x3a42ec85bd022e 0x2d605a862281d3)) (q (w 0x902004c0090191 0x32208bc5070312 0xb3c0a6815981e2 0x3c0ea839b0116) (w 0x3bc1a0408b8802 0x607f800082b7 0x28a0b6c0ff0ab5 0x3fc00940a381fe)))) (q (q (q (w 0x31c079840e8027 0x147438385130aea 0x96c04c82ff0f82 0x2f412940c78242) (w 0x1a437c40f3847a 0x31c2f1811f0246 0x1b4434b80e30c02 0x3cc3358151073a)) (q (w 0x31e20081d50f42 0x99c06380ed0c39 0x19ac3c78116818f 0x37405e851d0776) (w 0x44c133810302a2 0x31c07186010d2e 0x2ec18140bd812e 0x2f60ad80bd0c3a))) (q (q (w 0x85c1cd80fd0421 0x75406380bd04ce 0x100410b40bd8802 0x3ce2048294818f) (w 0x86a07ec3fb0275 0x11d420640ff8236 0x29c10a87da8207 0x159c18a83908227)) (q (w 0x1bfc3048191020e 0x1be4083c3270136 0x179c04d80ff01ea 0x1b1c27884270032) (w 0x3fe36b812101d6 0x21742be817d00f1 0x1a74090855f080e 0x41c006409b8136)))))) (q (q (q (q (q (w 0xcfc132809b065a 0x1ae436384f10bce 0x3634e81210dfe 0x113c43288630719) (w 0xaa4261822b03e2 0x19243718719054a 0x1f3204dc69d0dfe 0x26c12a881d012e)) (q (w 0x15d42b385770e22 0xcb4430857d0aa2 0x1a7407f86c70242 0x1b5c03580eb0d72) (w 0x100c202862307f6 0x614009409b8802 0x1c4404d86eb01f2 0x192443085750aee))) (q (q (w 0x1bfc20186b90d8e 0x484200806b01d6 0x1b5c20286230d3a 0x8bc095401387f6) (w 0xf4a04dc35f094e 0x1a240b883b70392 0x13c412a81ef049e 0x340c980130df2)) (q (w 0x1a7407f86d701d6 0x188c20186b900d6 0x3e620083fb080a 0x5b4082804f0001) (w 0x1c6417b83710656 0x28404d80f90066 0x8343a28097014a 0x1b8c383855d0ace)))) (q (q (q (w 0x1a7409086ff0c92 0x1b5c03580eb0d72 0x1bac202862307f6 0x1004363840310ba) (w 0x2a431880348003 0x7bc07c85190d12 0x123c22784c304aa 0x104c19388350402)) (q (w 0x1bfc27885750b3a 0x1a7407f800d0242 0x1b5c03580eb0d72 0x1be4202862307f6) (w 0x420084030026 0x173c10080388003 0x2a405783770ea2 0x8f40644035812e))) (q (q (w 0x20d4209404f8ed2 0x1c1c01c85750402 0x2a405780350ea2 0x13c34e81210d72) (w 0x4c37c800102fa 0x188c34e80ff001a 0x1b5c20186b9080a 0xfec200806b01d6)) (q (w 0x110c03c85a28003 0xb44227870d009a 0x804194834f091e 0x100c2788327106a) (w 0x100436380a701d6 0x1b5c20286230242 0x4338825d07f6 0x15da006c06b0dfe))))) (q (q (q (q (w 0x34009c413022e 0x1bfc36b812104ba 0x29c1fd806b01d6 0x101431180010ce2) (w 0x4a006c4010d8e 0x4e3638671014e 0x1472006c00d0d39 0x179c39f825f022e)) (q (w 0x1b5c213801900a6 0x10c3114035814e 0x1e2c00940398dae 0xd400686f9065a) (w 0x100c35c86230d8e 0x1ac07586ff0dae 0xe400086710802 0x123a006c40507f6))) (q (q (w 0x114100831b0302 0x1be41c581f5084e 0xc9c19685230b06 0x1efc2b7856b0b9e) (w 0x1bac42e820d035a 0x19c40538039001a 0x1ac37f80eb0002 0x1b1c31186b90dae)) (q (w 0x1004202840307f6 0x4440d1400189e2 0x4e014807a801b 0x4740e6807f0b9d) (w 0x179c1de869d05f2 0xad4311810f016a 0xa6311802d0576 0x20c06682c70ea1)))) (q (q (q (w 0xd943a8402d8122 0x4d406780cd0036 0xe200dc397005a 0x6c401402d87fa) (w 0xbe409086d700e6 0x39c311810f0d3a 0xa401680b50bce 0x173c08e869c8037)) (q (w 0x1a2200dc6230036 0x38c03a40298426 0xa613e8028805b 0xd4201ac32d0211) (w 0x132417540398746 0x13617984268087 0x13e0a7814d03ed 0x1ce20083bd01f5))) (q (q (w 0x1cc03cc0590055 0x1ce08780bb002a 0x1cc05c83bd00f1 0x1ce00a80bb021e) (w 0x2ec03988030055 0x2ec086802100b2 0x22a015c10f0802 0x43c07940598176)) (q (w 0xecc117817a80e7 0x4b406381d50776 0x2ec015805900e6 0xbc0d784268057) (w 0xc1de812701d2 0x38c3d0809302a2 0x754200802b00ea 0x1c0400980e6805f))))))) (q (q (q (q (q (q (w 0x43c02b802f0182 0x4e04981510056 0x70409e83c10181 0xac03a81510026) (w 0xecc1b187d48027 0xac20080e902c6 0x67404740138026 0x4a017c1df03c2)) (q (w 0x1364173401381ba 0x30405880030036 0x109a001c02b0026 0x2ac1b540138402) (w 0xc20081570037 0x6a015c089077a 0x1b200dc3bd0802 0x6c0aa875109b2))) (q (q (w 0xae01580890006 0xc015801b02a5 0x464316401b8112 0xbc410480db0a8a) (w 0xe06480030036 0xc00dc0df0191 0xe06480ed00ea 0xae0cb81a10895)) (q (w 0x67a02cc0970115 0x1b6094807d056e 0x109a039c1fb084d 0x1ac2f240798352) (w 0x1014060407b8802 0x1ee1fd807a80fb 0x109a028c26500a1 0x136c000407f83e6)))) (q (q (q (w 0x38c07b40838d0e 0x13fc3838575081e 0x100436284050c42 0x1fba041c07b0106) (w 0x195403d800100d2 0x20c200868d04ca 0xc5c272803280d3 0x21c047c2650666)) (q (w 0x1a4041807b0002 0x11bc0478028810f 0x1a4041807b010e 0x185402888368053) (w 0x1b5420086bb080a 0xa603e80290d1e 0x224c03d808f0001 0xa432d866f0802))) (q (q (w 0x1a604f811480a3 0x82c03dc00b0555 0xa42008893001e 0x146202842100a2) (w 0x1852041c25f022d 0x20c28e84050fb6 0x27402886630daa 0x10040148893080a)) (q (w 0x1752014c3fb00fa 0x3c105823d00f6 0x10042ee85d30406 0xa42ec83fb01ae) (w 0x59a014c06b080a 0x2114077814f07ae 0xa400c823d01e2 0xcbc01c837680a3))))) (q (q (q (q (w 0x172426c80008073 0x100444984bf0072 0x1a402d88ae8003 0x16c02a80608073) (w 0x64000805580d2 0x32400781a70052 0x16e2000c4030792 0x197c3b58039044a)) (q (w 0x3c0a28001014e 0x100c0148019034e 0x32420080511126 0x51a000c4050842) (w 0x69c007851d00aa 0x198c2908179022e 0x6400086150d5a 0x14420284030052))) (q (q (w 0x324016806b0192 0x13b40fa4001880a 0x61fd80008033 0x1f6a014c1491045) (w 0x13ca016c1170a3a 0xc9c0e840398002 0xe743c887cd029e 0x1460008097004a)) (q (w 0xfac1f68071033d 0x1540cc805680ab 0x40464055804a 0x7b4032814c80d3) (w 0x401a406b8002 0x16e02d8426806b 0x427c823b03a5 0x427c834505c6)))) (q (q (q (w 0x1ee00087e880e3 0xf7c1ce815100d5 0x1ae0ea86470f9a 0x1b203ec45d0199) (w 0xa2036c1d5030e 0x5640284029829e 0x15a028c1d50f8e 0x20e1bc82ef0612)) (q (w 0x1052043c327080d 0x41ee408d8002 0x24600080be811f 0x19202ec00100b9) (w 0x416240658002 0x27e00080b28137 0xb6200fc001003d 0x406540a18002))) (q (q (w 0x60008218814b 0x109a054c14f0559 0x18c21340ab82de 0x2be0bf842680c7) (w 0x109a059c735084d 0x7fc21340b583b6 0x2ee0be84268173 0x109a05fc1d7084d)) (q (w 0x207c21340c182e6 0x32e42a8426818f 0x109a067c1bb084d 0x1c21340d790f6) (w 0x37e0728426800f 0x7a071c3cb084d 0x594213401f8396 0x39e0af842681cb)))))) (q (q (q (q (q (w 0x109a075c1cb0305 0x17c21340ed838a 0xbe017842680bf 0x322077c3c30049) (w 0x18406440f1824a 0x3ce14380c880c3 0x32207bc2830191 0xa2406440db81b6)) (q (w 0x1e603c80c881f3 0x1d3a07dc1450191 0x33c06440ff867e 0x35e06b80c8819f) (w 0x322068c0d10191 0xcfc00840418082 0x27e04f80c88023 0x322083c2270191))) (q (q (w 0x71c06441098222 0x3b607680c8821b 0x32202fc05f0191 0x76400340bd817a) (w 0x44626c878a8193 0x13a079c0f3001d 0x75400681bf014a 0x8241d28000809f)) (q (w 0x224c04a87db014e 0xd7401d81fd027e 0x324050838701a2 0x39403180270046) (w 0x2214210800f0566 0x56400480c3102e 0x634032400181e6 0x7e40ea804f0972)))) (q (q (q (w 0xcb40354023837e 0x22141e484210132 0x564030811f0412 0xfc00680d90046) (w 0x36000822f017a 0xf7c3a48017011d 0x44c323851f06be 0x38419680a70fb6)) (q (w 0x12c44283c90842 0x40068893102e 0x41a000c1dd0112 0xa62006c26f0156) (w 0x5e07880fb01ce 0x1a443f58045039d 0x2e40f180c90196 0x3cc00b800e804f))) (q (q (w 0x3dc00740018002 0x63c1358106802f 0x360068079017e 0x202000c0ad0001) (w 0x12201fc0d3026e 0x1e22024c1050fb6 0x205c155804f8222 0x5c07c820b097e)) (q (w 0x8bc01180f31126 0xec03a40638842 0x2031c06300cb 0x77405680630ea6) (w 0x18e12e80188003 0x56400480a90001 0x36c00d80a880d7 0x1214059401b8002))))) (q (q (q (q (w 0x55c0aa802680f3 0x38c004815901ae 0x1dc02040278002 0x108408088168083) (w 0x1de022800b013a 0x13ec03b803f01a9 0x26c15b80f90416 0x9e402184670386)) (q (w 0x79c015844b085e 0x16c00e8021002a 0x2bc03f82990356 0x3cc01c806b000a) (w 0x10c06a403f8002 0x79c015844b04f2 0x74010801501d2 0xa6405781ab00b6))) (q (q (w 0x43c03a80db0036 0x3cc0008039007e 0x54013805e802b 0x3cc06b401b81e6) (w 0x19c0618006803b 0x37c00e801300e6 0x6c0798001002a 0x6ac0108078800f)) (q (w 0x400280af0532 0x1c02080748027 0xe400a84f90026 0xa82003c1dd01e6) (w 0xdc03080f90076 0x4e00080e30192 0x5c067815902a9 0x3cc00080e30026)))) (q (q (q (w 0xdc06081aa8027 0xa8407c806102c2 0x56406340158002 0x10640e18067019e) (w 0x3cc07f801501ae 0x120411440158026 0x147c383877d0a8e 0x5c0248420802f)) (q (w 0x132404d88930076 0x16c0598331089e 0xa640d581e30042 0x4c00a8005015e) (w 0x1c3a9803901e6 0x1c3a980890002 0x16003807b0186 0xe4010810d0099))) (q (q (w 0x213c08580ed0a8a 0x6f401b803b05e2 0x78c022827104aa 0x9ac017800d016a) (w 0x1405d8007020e 0xe1a000c0ad0002 0xd241c34005864e 0x66c0754007808a)) (q (w 0x832006c8230ff2 0x173a009c38b0ebe 0x17a200ac5e701fa 0x13e41ab87b9010a) (w 0x14f430e85b30a8e 0x1d6412181eb03d2 0x163a00dc6230002 0x82c116401d8312)))))))) (q (q (q (q (q (q (w 0x14c40b800f0412 0x108423780010792 0x72010c0ad03ba 0xc2ef866300b2) (w 0x14434740038002 0x24c01440278c1e 0xc9c00f83870012 0xc2a787430826)) (q (w 0x3405e80270e5e 0x941ce82c90002 0x84189809f0016 0x27c013800c8007) (w 0x7e00080210626 0x171409c8061001d 0x27c00681b700a2 0x25c0ac80010626))) (q (q (w 0x83a006c1d50f8e 0x12a012c0210106 0x761048001003a 0x134426a814300f9) (w 0xa600e8816804f 0x2742378313013e 0x84189809f004a 0x4cc02b402580f6)) (q (w 0xb2c04982ef063e 0x36404880610252 0xc4c04f81d50212 0xa4237402b82b2) (w 0x27c117802b013a 0x1ec01280210626 0x8402a801e804b 0x27c016865a803f)))) (q (q (q (w 0x2c00f88930626 0x27c32d8099004a 0x183c2ec80210626 0x1a4c0b5831c803f) (w 0x176432d8099003e 0x9400580010c1e 0x7e0108313013e 0x2c02a800d0005)) (q (w 0x84189809f004a 0x12244104003803e 0x78c0a5806f064e 0xb34097804505fa) (w 0x1842a58577045a 0x3c1d481170416 0x400e84bf0412 0x27440b8313013e))) (q (q (w 0x2c0ac80031126 0x84189809f004a 0x8a001c421003e 0x27c0128003045e) (w 0x42006c0210626 0x79438885690752 0x1c3c28e81690dd2 0x460fa883d0032)) (q (w 0x22143a18087070d 0x1d6c0388541057e 0xea410580450e7a 0x12fc104800f0022) (w 0xc4c04f8001003a 0x34449809d102e 0x94001801f0016 0x360108313013e))))) (q (q (q (q (w 0xebc3a18333016d 0x6c12186150a82 0x1512008c6230c42 0x5640ea80090846) (w 0x5ac0088097013a 0x342e9860b0c32 0x94005801f0006 0x84189809f0002)) (q (w 0xd2001c0ad00ca 0x6d4375400b80a6 0x1a2c1468812801b 0x17dc2cc86b88023) (w 0x4600880f503d6 0xccc20782050065 0x6cc0ca40198746 0xfa43a381b08037))) (q (q (w 0x7e12e86e8803b 0x2f41e4800b0001 0x2e00180ef03aa 0xe1400b82570035) (w 0xe2c018883d0e82 0xf241d08053065a 0x3c10580a70022 0x1722008c04b03d6)) (q (w 0x74098832700ba 0x5e37985ff0eea 0x6cc23485950315 0x1d041c2872b04ae) (w 0x6e0f580a7107a 0x11b43a185050145 0x14242a7825904ae 0x7605382a70f26)))) (q (q (q (w 0x113c05185790205 0x95412c84d30a0a 0x7414982970eae 0xd0c0ae80cd0286) (w 0x52c05085cf064e 0x181c00d8045008e 0x5c26c86e30c92 0x440ac8061059a)) (q (w 0x3c025820b03d6 0x421b84bb0006 0x22140058893014e 0xaca005c03b00f6) (w 0xc08f801182b2 0x220c44940178012 0x34105816b002e 0x2c0008017801e))) (q (q (w 0x2e210881708de 0x97410581eb0ead 0x6e25f800f0096 0xc04580b10021) (w 0x13c25f401d8012 0xf2400284888043 0x1140298577057e 0x8441e81170eb6)) (q (w 0x7444980a70746 0x12fc00788850416 0x1640b800b0002 0x40200ec7650715) (w 0x76029801d003e 0x1ae42e782bf000d 0x640db875b107a 0x6c1d1820b0026)))))) (q (q (q (w 0x3c442800d0042 0x423780a7097e 0x8bc0118893102e 0x774210800b000a) (w 0x232002c421007a 0x5041f6808f0602 0x1d5c12a81a5004e 0x58405381b902ea)) (q (w 0x1b43d380fd1126 0xc00083cd09ee 0x37400840078416 0x1dd2004c0090006) (w 0x1a427c801509b2 0x29c31e801b036e 0x1c01080091126 0x1400180c50002))) (q (q (w 0x205c007820b0186 0x205c00b800388de 0x1c41e440078002 0x29c031801d008a) (w 0x8c0bb88930096 0x5ac00384bf0042 0x11bc001822f001a 0x82c0028001102e)) (q (w 0x7740328421001e 0x15a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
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
  intro h59 h61 h77 h95 h96 h97 h109 h117 h119 h123 h126
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2563793 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1218,(R u127 (R u109 Z2420 109) 127),Z3957⟩,⟨(R u65 Z440 65),(R u61 Z1456 61),(R (R Z2884 u55 55) u64 64),(R Z4060 u117 117)⟩,⟨(R (R Z745 u13 13) u31 31),(R u98 Z1932 98),Z3325,(R (R Z745 u13 13) u31 31)⟩,⟨Z963,(R u98 Z2154 98),Z3787,Z963⟩⟩,⟨⟨(R u65 Z127 65),Z1286,Z2488,Z3979⟩,⟨Z525,(R (R Z1552 u96 96) u126 126),(R (R Z2960 u123 123) u125 125),Z4081⟩,⟨Z787,(R Z2008 u119 119),Z3465,Z787⟩,⟨(R u82 Z1009 82),Z2228,Z3861,(R u82 Z1009 82)⟩⟩,⟨⟨Z287,(R (R Z1364 u31 31) u59 59),Z2623,Z4011⟩,⟨Z560,Z1751,(R (R Z3094 u59 59) u64 64),Z4120⟩,⟨(R u18 (R u1 Z833 1) 18),Z2043,Z3578,(R u18 (R u1 Z833 1) 18)⟩,⟨(R u82 Z1109 82),Z2258,Z3906,(R u82 Z1109 82)⟩⟩,⟨⟨Z342,Z1407,Z2690,Z4039⟩,⟨(R u109 (R u77 Z653 77) 109),(R u98 Z1827 98),(R u63 (R u61 Z3139 61) 63),Z4150⟩,⟨(R u82 Z912 82),(R Z2089 u45 45),Z3688,(R u82 Z912 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2341,(R Z3935 u117 117),(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1234 u96 96),(R u127 Z2427 127),Z3962⟩,⟨(R u65 Z447 65),(R (R Z1495 u95 95) u125 125),(R Z2906 u119 119),(R Z4064 u126 126)⟩,⟨(R u77 Z754 77),(R u98 Z1942 98),Z3335,(R u77 Z754 77)⟩,⟨(R u18 Z971 18),(R u98 Z2161 98),Z3800,(R u18 Z971 18)⟩⟩,⟨⟨Z172,(R u18 Z1302 18),(R u34 (R u18 Z2557 18) 34),Z3985⟩,⟨Z541,(R (R Z1631 u31 31) u64 64),Z2966,(R Z4101 u126 126)⟩,⟨Z793,Z2013,Z3493,Z793⟩,⟨Z1051,Z2233,Z3874,Z1051⟩⟩,⟨⟨Z309,Z1375,(R (R Z2642 u119 119) u123 123),(R Z4015 u126 126)⟩,⟨Z597,Z1789,Z3114,Z4133⟩,⟨(R u82 (R u65 Z859 65) 82),Z2047,Z3615,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u82 Z1120 82),Z2265,(R Z3913 u117 117),(R u82 Z1120 82)⟩⟩,⟨⟨Z352,Z1423,(R u61 Z2709 61),(R Z4045 u117 117)⟩,⟨(R u77 Z658 77),(R u98 Z1838 98),(R u61 Z3186 61),Z4156⟩,⟨Z922,(R u109 Z2102 109),Z3719,Z922⟩,⟨Z1190,Z2345,Z3940,Z1190⟩⟩⟩,⟨⟨⟨Z88,Z1265,(R (R Z2459 u47 47) u64 64),Z3969⟩,⟨Z498,Z1504,Z2911,(R Z4072 u96 96)⟩,⟨Z778,Z1955,Z3395,Z778⟩,⟨(R u18 Z983 18),(R (R Z2195 u47 47) u59 59),Z3830,(R u18 Z983 18)⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3994⟩,⟨Z547,(R u34 Z1720 34),Z2994,(R Z4109 u117 117)⟩,⟨Z797,Z2021,Z3536,Z797⟩,⟨Z1076,Z2247,Z3896,Z1076⟩⟩,⟨⟨Z317,(R (R Z1392 u95 95) u123 123),Z2652,Z4025⟩,⟨Z614,(R Z1794 u97 97),(R Z3120 u123 123),Z4137⟩,⟨(R u18 (R Z900 u2 2) 18),Z2054,Z3619,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2275,Z3918,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z401,Z1430,Z2795,(R Z4049 u126 126)⟩,⟨(R u109 (R u77 Z664 77) 109),(R u109 Z1887 109),(R u127 Z3251 127),(R Z4160 u117 117)⟩,⟨Z949,(R u34 Z2122 34),Z3726,Z949⟩,⟨Z1197,(R u109 Z2362 109),Z3945,Z1197⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1277,Z2484,Z3975⟩,⟨Z518,Z1515,(R u61 Z2931 61),(R Z4076 u96 96)⟩,⟨Z783,(R (R Z1982 u47 47) u55 55),Z3460,Z783⟩,⟨(R u82 Z998 82),(R Z2221 u123 123),Z3848,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z232 65),(R u82 Z1332 82),Z2604,Z4000⟩,⟨Z555,(R u98 Z1737 98),(R Z3017 u126 126),(R Z4113 u126 126)⟩,⟨Z818,Z2039,Z3543,Z818⟩,⟨(R u18 Z1089 18),Z2254,Z3901,(R u18 Z1089 18)⟩⟩,⟨⟨Z331,Z1399,Z2678,Z4034⟩,⟨(R u109 (R u77 Z648 77) 109),(R u34 Z1811 34),(R u63 (R u61 Z3126 61) 63),(R Z4144 u117 117)⟩,⟨(R u82 Z906 82),Z2058,Z3639,(R u82 Z906 82)⟩,⟨(R Z1176 u95 95),(R u109 (R u77 Z2317 77) 109),(R Z3925 u96 96),(R Z1176 u95 95)⟩⟩,⟨⟨(R u1 Z414 1),(R Z1442 u96 96),Z2878,Z4054⟩,⟨(R u77 Z702 77),(R u34 Z1916 34),(R u127 Z3298 127),(R Z4164 u126 126)⟩,⟨Z953,(R u34 Z2134 34),Z3762,Z953⟩,⟨Z1211,(R Z2381 u126 126),Z3950,Z1211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1224,(R u127 (R u109 Z2422 109) 127),Z3958⟩,⟨(R u65 Z441 65),(R u77 Z1479 77),Z2902,Z4061⟩,⟨(R (R (R Z747 u13 13) u31 31) u47 47),(R u98 Z1936 98),Z3327,(R (R (R Z747 u13 13) u31 31) u47 47)⟩,⟨Z964,(R u98 Z2157 98),Z3789,Z964⟩⟩,⟨⟨(R u65 Z128 65),Z1288,Z2513,(R Z3980 u126 126)⟩,⟨Z529,Z1617,(R (R Z2961 u123 123) u125 125),(R Z4093 u117 117)⟩,⟨Z789,(R Z2009 u119 119),Z3467,Z789⟩,⟨(R u82 Z1011 82),Z2229,Z3864,(R u82 Z1011 82)⟩⟩,⟨⟨Z288,(R (R Z1366 u31 31) u59 59),Z2624,Z4012⟩,⟨Z564,Z1763,(R (R Z3096 u59 59) u64 64),Z4121⟩,⟨(R u18 (R u1 Z836 1) 18),Z2044,Z3582,(R u18 (R u1 Z836 1) 18)⟩,⟨(R u82 Z1113 82),Z2259,Z3907,(R u82 Z1113 82)⟩⟩,⟨⟨Z345,Z1412,Z2691,Z4041⟩,⟨(R u109 (R u77 Z654 77) 109),(R u98 Z1828 98),(R u61 Z3183 61),(R Z4151 u126 126)⟩,⟨(R u82 Z914 82),(R u109 Z2091 109),Z3703,(R u82 Z914 82)⟩,⟨Z1182,Z2342,Z3936,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1235,Z2435,Z3964⟩,⟨(R u77 (R u65 Z449 65) 77),Z1500,(R Z2907 u119 119),(R Z4067 u96 96)⟩,⟨(R u77 Z761 77),(R u98 Z1943 98),Z3337,(R u77 Z761 77)⟩,⟨(R u18 Z972 18),Z2170,Z3816,(R u18 Z972 18)⟩⟩,⟨⟨Z184,(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3986⟩,⟨Z542,(R u34 (R u1 Z1663 1) 34),Z2978,Z4103⟩,⟨Z794,Z2016,Z3495,Z794⟩,⟨Z1063,Z2235,Z3875,Z1063⟩⟩,⟨⟨Z310,Z1381,(R (R Z2645 u119 119) u123 123),(R Z4016 u126 126)⟩,⟨Z606,Z1790,Z3115,Z4134⟩,⟨(R u82 (R u65 Z862 65) 82),Z2051,Z3616,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1129,Z2267,Z3914,Z1129⟩⟩,⟨⟨Z377,Z1424,Z2755,Z4046⟩,⟨(R u109 (R u77 Z659 77) 109),(R u98 Z1839 98),(R u61 Z3187 61),(R Z4157 u126 126)⟩,⟨Z935,(R u109 Z2103 109),Z3721,Z935⟩,⟨Z1191,(R u109 Z2356 109),Z3941,Z1191⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1268,(R (R Z2460 u47 47) u64 64),Z3970⟩,⟨(R Z509 u66 66),Z1512,Z2912,(R Z4073 u96 96)⟩,⟨Z780,Z1958,Z3434,Z780⟩,⟨(R u18 Z984 18),(R (R Z2196 u47 47) u59 59),Z3831,(R u18 Z984 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z3995⟩,⟨Z548,(R u34 (R Z1729 u2 2) 34),Z2995,Z4110⟩,⟨Z808,Z2026,Z3539,Z808⟩,⟨(R u18 Z1081 18),Z2250,Z3897,(R u18 Z1081 18)⟩⟩,⟨⟨Z320,(R (R Z1393 u95 95) u123 123),Z2670,(R Z4029 u117 117)⟩,⟨Z615,(R u34 Z1800 34),(R Z3121 u123 123),Z4138⟩,⟨(R u82 Z901 82),Z2055,Z3620,(R u82 Z901 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R u109 (R u77 Z2306 77) 109),Z3919,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z402,Z1436,(R (R Z2804 u117 117) u126 126),(R Z4050 u96 96)⟩,⟨Z690,(R u109 Z1893 109),(R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127),(R (R Z4161 u117 117) u126 126)⟩,⟨Z950,(R u34 Z2125 34),Z3756,Z950⟩,⟨Z1199,(R u109 Z2364 109),(R Z3946 u96 96),Z1199⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1280,Z2485,(R Z3976 u117 117)⟩,⟨Z519,Z1516,Z2947,(R Z4077 u96 96)⟩,⟨Z784,(R (R Z1983 u47 47) u55 55),Z3462,Z784⟩,⟨(R u82 Z1000 82),(R Z2222 u123 123),Z3849,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,(R (R Z2615 u55 55) u59 59),Z4006⟩,⟨Z556,(R u98 Z1739 98),Z3071,Z4115⟩,⟨Z821,Z2040,Z3559,Z821⟩,⟨(R u18 Z1093 18),Z2255,Z3902,(R u18 Z1093 18)⟩⟩,⟨⟨Z332,Z1400,Z2679,(R Z4035 u96 96)⟩,⟨(R u77 Z650 77),(R u34 Z1813 34),(R u63 (R u61 Z3128 61) 63),Z4146⟩,⟨(R u82 Z907 82),Z2060,Z3641,(R u82 Z907 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u109 (R u77 Z2320 77) 109),Z3928,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1446 u96 96),(R (R Z2880 u55 55) u64 64),Z4056⟩,⟨(R u77 Z704 77),(R u34 Z1917 34),(R (R Z3316 u96 96) u126 126),Z4165⟩,⟨Z960,(R u98 Z2145 98),Z3763,Z960⟩,⟨Z1212,(R u127 (R u109 Z2411 109) 127),Z3952,Z1212⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1227,(R u127 (R u109 Z2424 109) 127),Z3959⟩,⟨(R u77 (R u65 Z443 65) 77),(R u77 Z1481 77),Z2903,Z4062⟩,⟨(R (R (R Z748 u13 13) u31 31) u47 47),(R u98 Z1937 98),Z3328,(R (R (R Z748 u13 13) u31 31) u47 47)⟩,⟨Z966,(R u98 Z2158 98),Z3794,Z966⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1297 18),(R (R Z2537 u97 97) u117 117),Z3983⟩,⟨Z530,(R (R Z1629 u31 31) u64 64),(R (R Z2964 u123 123) u125 125),Z4097⟩,⟨Z791,(R Z2010 u119 119),Z3488,Z791⟩,⟨Z1021,Z2230,Z3866,Z1021⟩⟩,⟨⟨Z300,(R (R Z1367 u31 31) u59 59),Z2636,Z4013⟩,⟨Z565,Z1780,Z3110,Z4122⟩,⟨(R u18 (R u1 Z838 1) 18),Z2045,Z3613,(R u18 (R u1 Z838 1) 18)⟩,⟨(R u82 Z1115 82),Z2261,Z3909,(R u82 Z1115 82)⟩⟩,⟨⟨Z347,Z1413,Z2697,Z4042⟩,⟨(R u77 Z656 77),(R u98 Z1836 98),(R u61 Z3184 61),(R Z4152 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2094,Z3706,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1184,Z2343,Z3938,Z1184⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1260,Z2446,Z3965⟩,⟨(R u77 (R u65 Z450 65) 77),Z1501,(R Z2909 u119 119),(R Z4068 u96 96)⟩,⟨(R Z775 u95 95),(R u98 Z1948 98),Z3339,(R Z775 u95 95)⟩,⟨(R u18 Z974 18),(R (R Z2191 u47 47) u59 59),Z3823,(R u18 Z974 18)⟩⟩,⟨⟨Z185,(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),(R Z3988 u96 96)⟩,⟨Z543,(R u34 (R u1 Z1668 1) 34),Z2989,Z4105⟩,⟨Z795,Z2019,Z3496,Z795⟩,⟨(R Z1072 u117 117),Z2240,Z3881,(R Z1072 u117 117)⟩⟩,⟨⟨Z314,(R (R Z1389 u95 95) u123 123),(R (R Z2646 u119 119) u123 123),Z4017⟩,⟨Z612,Z1791,(R Z3118 u123 123),Z4135⟩,⟨(R u82 (R u65 Z864 65) 82),Z2052,Z3617,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1135,Z2268,Z3916,Z1135⟩⟩,⟨⟨Z378,Z1428,Z2757,Z4047⟩,⟨(R u109 (R u77 Z660 77) 109),Z1852,Z3196,(R Z4158 u117 117)⟩,⟨Z940,Z2106,Z3722,Z940⟩,⟨Z1192,(R u109 Z2357 109),Z3942,Z1192⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1273,Z2482,Z3972⟩,⟨(R Z510 u66 66),Z1513,(R u61 Z2918 61),(R (R Z4074 u96 96) u117 117)⟩,⟨Z781,Z1965,Z3452,Z781⟩,⟨(R u18 Z985 18),(R Z2217 u123 123),Z3832,(R u18 Z985 18)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),Z3996⟩,⟨Z550,(R u98 Z1735 98),Z3007,Z4111⟩,⟨Z814,Z2029,Z3540,Z814⟩,⟨(R u18 Z1087 18),Z2252,Z3898,(R u18 Z1087 18)⟩⟩,⟨⟨Z329,Z1394,Z2671,Z4030⟩,⟨Z616,(R u34 Z1801 34),(R Z3122 u123 123),Z4139⟩,⟨(R u82 Z902 82),Z2056,Z3632,(R u82 Z902 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u109 (R u77 Z2309 77) 109),Z3923,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z403,Z1440,Z2859,Z4051⟩,⟨(R Z694 u13 13),(R (R Z1901 u97 97) u117 117),(R u127 Z3295 127),Z4162⟩,⟨Z951,(R u34 Z2131 34),Z3758,Z951⟩,⟨Z1200,Z2368,Z3947,Z1200⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1282,Z2486,Z3977⟩,⟨Z522,Z1534,Z2948,(R (R Z4078 u96 96) u126 126)⟩,⟨Z785,(R Z2005 u119 119),Z3463,Z785⟩,⟨(R u82 Z1007 82),Z2223,Z3858,(R u82 Z1007 82)⟩⟩,⟨⟨(R u77 (R u65 Z237 65) 77),Z1349,(R (R Z2619 u55 55) u59 59),(R Z4008 u117 117)⟩,⟨Z558,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z3092 u59 59) u64 64),Z4116⟩,⟨(R Z826 u96 96),Z2041,Z3572,(R Z826 u96 96)⟩,⟨(R u82 Z1103 82),Z2256,(R Z3903 u96 96),(R u82 Z1103 82)⟩⟩,⟨⟨Z333,Z1401,Z2681,Z4036⟩,⟨(R u109 (R u77 Z651 77) 109),(R u34 Z1814 34),(R u63 (R u61 Z3135 61) 63),Z4147⟩,⟨(R u82 Z909 82),Z2063,Z3680,(R u82 Z909 82)⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R u109 Z2323 109) u125 125),Z3929,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u1 Z426 1),Z1447,(R (R Z2881 u55 55) u64 64),Z4057⟩,⟨Z723,(R u34 Z1918 34),Z3317,(R Z4166 u126 126)⟩,⟨Z961,(R u98 Z2148 98),Z3764,Z961⟩,⟨Z1214,(R u127 Z2414 127),Z3953,Z1214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1230 u96 96),(R u127 Z2425 127),(R Z3960 u126 126)⟩,⟨(R u65 Z446 65),(R u77 Z1490 77),Z2904,Z4063⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1938 98),Z3333,(R (R Z749 u31 31) u47 47)⟩,⟨Z967,(R u98 Z2160 98),Z3799,Z967⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1299 18),(R u34 (R u18 Z2551 18) 34),Z3984⟩,⟨Z531,(R (R Z1630 u31 31) u64 64),Z2965,Z4099⟩,⟨Z792,Z2011,Z3489,Z792⟩,⟨Z1023,Z2231,Z3868,Z1023⟩⟩,⟨⟨Z308,Z1370,(R (R Z2641 u119 119) u123 123),Z4014⟩,⟨Z588,Z1781,Z3111,(R Z4123 u126 126)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2046,Z3614,(R u18 (R u1 Z840 1) 18)⟩,⟨(R u82 Z1119 82),Z2262,Z3910,(R u82 Z1119 82)⟩⟩,⟨⟨Z348,Z1418,Z2699,Z4043⟩,⟨(R u109 (R u77 Z657 77) 109),(R u98 Z1837 98),(R u61 Z3185 61),(R Z4153 u117 117)⟩,⟨Z917,(R u109 Z2096 109),Z3716,Z917⟩,⟨Z1187,Z2344,(R Z3939 u126 126),Z1187⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1262,(R (R Z2458 u47 47) u64 64),(R Z3966 u96 96)⟩,⟨Z497,Z1503,(R Z2910 u119 119),(R Z4070 u96 96)⟩,⟨Z777,(R u98 Z1949 98),Z3341,Z777⟩,⟨(R u18 Z981 18),(R (R Z2193 u47 47) u59 59),Z3829,(R u18 Z981 18)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1322 82),(R u98 (R u82 Z2577 82) 98),Z3993⟩,⟨Z546,(R u34 (R u1 Z1669 1) 34),Z2990,Z4106⟩,⟨Z796,Z2020,Z3500,Z796⟩,⟨(R Z1074 u117 117),Z2242,Z3895,(R Z1074 u117 117)⟩⟩,⟨⟨Z315,(R (R Z1390 u95 95) u123 123),Z2647,(R Z4019 u96 96)⟩,⟨Z613,Z1792,(R Z3119 u123 123),(R Z4136 u117 117)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2053,Z3618,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2269,(R Z3917 u126 126),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z400,Z1429,Z2776,Z4048⟩,⟨(R u109 (R u77 Z663 77) 109),(R u109 Z1880 109),(R Z3203 u64 64),(R Z4159 u117 117)⟩,⟨Z948,(R u109 Z2109 109),Z3724,Z948⟩,⟨Z1196,(R u109 Z2359 109),Z3944,Z1196⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1274,Z2483,Z3974⟩,⟨Z512,Z1514,(R u61 Z2919 61),(R Z4075 u96 96)⟩,⟨Z782,(R (R Z1979 u47 47) u55 55),Z3458,Z782⟩,⟨(R u82 Z997 82),(R Z2219 u123 123),Z3847,(R u82 Z997 82)⟩⟩,⟨⟨(R u77 (R u65 Z231 65) 77),(R u82 Z1329 82),Z2594,Z3999⟩,⟨Z554,(R u98 Z1736 98),(R Z3016 u126 126),Z4112⟩,⟨Z816,Z2031,Z3542,Z816⟩,⟨(R u18 Z1088 18),Z2253,Z3900,(R u18 Z1088 18)⟩⟩,⟨⟨Z330,Z1395,Z2673,(R Z4033 u126 126)⟩,⟨Z617,(R u34 Z1802 34),(R u63 (R u61 Z3125 61) 63),(R Z4140 u126 126)⟩,⟨(R u82 Z903 82),Z2057,Z3633,(R u82 Z903 82)⟩,⟨Z1167,(R u109 (R u77 Z2315 77) 109),Z3924,Z1167⟩⟩,⟨⟨Z405,(R Z1441 u96 96),Z2875,Z4053⟩,⟨(R Z695 u13 13),(R u34 Z1910 34),(R u127 Z3296 127),Z4163⟩,⟨Z952,(R u34 Z2132 34),Z3760,Z952⟩,⟨Z1202,Z2370,Z3949,Z1202⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1285,Z2487,Z3978⟩,⟨Z524,(R (R Z1548 u96 96) u126 126),(R (R Z2959 u123 123) u125 125),Z4079⟩,⟨Z786,(R Z2007 u119 119),Z3464,Z786⟩,⟨(R u82 Z1008 82),Z2224,Z3860,(R u82 Z1008 82)⟩⟩,⟨⟨(R u77 (R u65 Z238 65) 77),(R (R Z1363 u31 31) u59 59),(R (R Z2620 u55 55) u59 59),Z4010⟩,⟨Z559,Z1746,(R (R Z3093 u59 59) u64 64),(R Z4119 u117 117)⟩,⟨(R Z827 u96 96),Z2042,Z3575,(R Z827 u96 96)⟩,⟨(R u82 Z1108 82),Z2257,Z3904,(R u82 Z1108 82)⟩⟩,⟨⟨Z340,Z1404,Z2682,Z4038⟩,⟨(R u77 Z652 77),(R u98 Z1826 98),(R u63 (R u61 Z3137 61) 63),Z4149⟩,⟨(R u82 Z910 82),Z2064,Z3684,(R u82 Z910 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2329,Z3931,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),(R u61 Z1454 61),(R (R Z2883 u55 55) u64 64),Z4058⟩,⟨Z724,(R u34 Z1923 34),Z3324,(R Z4167 u126 126)⟩,⟨Z962,(R u98 Z2151 98),Z3765,Z962⟩,⟨Z1215,(R u127 Z2416 127),(R Z3956 u117 117),Z1215⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
