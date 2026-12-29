import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2570397 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16174669993) (lf 16443416725) (lf 3522875)) (node (lf 3422740499) (lf 66524816023607) (lf 1810525) (lf 3219847)) (node (lf 85232590957988797898440714) (lf 4228341807) (lf 1126029664987136202) (lf 136352327729216)) (node (lf 127005875364007) (lf 6241787981) (lf 1153058410180968664) (lf 127005875364007))) (node (node (lf 13356032135) (lf 11289668611578937106450) (lf 122609976533143) (lf 3359055)) (node (lf 954862087250813074) (lf 136902151184565) (lf 5973352481) (lf 128653061865496)) (node (lf 103914386186389) (lf 1679561) (lf 13577380161132188991568) (lf 1884262)) (node (lf 15637881001) (lf 183623811153934) (lf 2056415) (lf 15637881001))) (node (node (lf 13624254603) (lf 1482805) (lf 5973286937) (lf 3244381)) (node (lf 100615582834823) (lf 11584834533905444192282) (lf 1612345298024710182) (lf 100067235512366)) (node (lf 1288063580436119574) (lf 126457260597382) (lf 138005018599603) (lf 1288063580436119574)) (node (lf 129205167022219) (lf 50033618214931) (lf 3227907) (lf 129205167022219))) (node (node (lf 1171471) (lf 31339772698647) (lf 51133398212635) (lf 3375473)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 132506789404873) (lf 136351656640566)) (node (lf 12953329817) (lf 6107537483) (lf 136355885498580) (lf 12953329817)) (node (lf 15906349229) (lf 1089990970954113170) (lf 3522847) (lf 15906349229)))) (node (node (node (lf 9799024774) (lf 1581229) (lf 1540279456911474758) (lf 3473729)) (node (lf 10403094675) (lf 66524816023593) (lf 6241820701) (lf 3408255)) (node (lf 120407060603019) (lf 516143) (lf 9224435015574619766954) (lf 131955757547606)) (node (lf 1035927981531660455) (lf 15906480331) (lf 1153058409375531192) (lf 1035927981531660455))) (node (node (lf 11342651529) (lf 133602945179827) (lf 999917878962077846) (lf 3162451)) (node (lf 1677910023) (lf 136902151184537) (lf 1585337443484827680) (lf 1245208)) (node (lf 121506572181645) (lf 1630279) (lf 1153054011597586640) (lf 1917034)) (node (lf 58827026571307) (lf 663629) (lf 1056889) (lf 58827026571307))) (node (node (lf 11476885643) (lf 12416622771) (lf 119311441764505) (lf 3514795)) (node (lf 118209782145159) (lf 103916399583387) (lf 127008828350631) (lf 119858445107246)) (node (lf 1318945) (lf 5973352521) (lf 1126034063570518194) (lf 1318945)) (node (lf 1053944578930204810) (lf 12470512451469814947858) (lf 3449251) (lf 1053944578930204810))) (node (node (lf 122887) (lf 101717107957927) (lf 1558295504352788506) (lf 3539313)) (node (lf 7969822190145161560200) (lf 106115557187741) (lf 136905372803273) (lf 119859250413626)) (node (lf 1482921) (lf 7181262859) (lf 66528306077785) (lf 1482921)) (node (lf 1360121175480811558) (lf 6241853525) (lf 3309867) (lf 1360121175480811558)))) (node (node (node (lf 10134560903) (lf 16174817449) (lf 122610110882003) (lf 3178821)) (node (lf 12013723795) (lf 136901614297269) (lf 121510733389981) (lf 3539327)) (node (lf 837755303000948874) (lf 11806492703664705601568) (lf 1639371844329504812) (lf 126458467762266)) (node (lf 7046897705) (lf 15906611405) (lf 16846250203) (lf 7046897705))) (node (node (lf 1138699) (lf 102816619585683) (lf 66526426882133) (lf 3490135)) (node (lf 3691175955) (lf 9150418326558640242840) (lf 194621209362531) (lf 117658213859356)) (node (lf 8117288054694580748428) (lf 5839052807) (lf 1666395641519685682) (lf 2031736)) (node (lf 96218878664843) (lf 925777) (lf 1056833) (lf 96218878664843))) (node (node (lf 10537246859) (lf 12685090997) (lf 136903762026649) (lf 3424615)) (node (lf 1253401) (lf 1126003273486450842) (lf 127558852591782) (lf 136351119769646)) (node (lf 4362346521) (lf 13490512009) (lf 2007157) (lf 4362346521)) (node (lf 1417387) (lf 133605361361107) (lf 3383707) (lf 1417387))) (node (node (lf 10805698697) (lf 101167352135830) (lf 122610245066907) (lf 3178869)) (node (lf 3959660571) (lf 106115557073053) (lf 1080992019110232232) (lf 136351925076026)) (node (lf 30239724199943) (lf 129206375243915) (lf 13872528070709319761976) (lf 30239724199943)) (node (lf 11745452199) (lf 14832804051) (lf 3309875) (lf 11745452199)))) (node (node (node (lf 11208351879) (lf 1466419) (lf 122610110881943) (lf 3342661)) (node (lf 14161436819) (lf 101717107875993) (lf 121510263619740) (lf 105563317338136)) (node (lf 981886983751221386) (lf 17248559289) (lf 131957302050988) (lf 128658296356966)) (node (lf 15637749927) (lf 5436432399) (lf 1056831) (lf 15637749927))) (node (node (lf 2885902347) (lf 837769598330101906) (lf 66526426882073) (lf 3440987)) (node (lf 5838921751) (lf 32439015923739) (lf 16242262243) (lf 131951865233436)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 138005152948403) (lf 8117414157133615890572)) (node (lf 129204227498123) (lf 1728595) (lf 141303889133760) (lf 129204227498123))) (node (node (lf 11611119757) (lf 16443220149) (lf 1117012018828214424) (lf 3391851)) (node (lf 119307280507017) (lf 1548349) (lf 66527500755017) (lf 119858981978166)) (node (lf 4362346521) (lf 14564270217) (lf 136905641320661) (lf 4362346521)) (node (lf 1548461) (lf 133605361344659) (lf 3408159) (lf 1548461))) (node (node (lf 1712289) (lf 1515577) (lf 9224371956933029675162) (lf 3375481)) (node (lf 6107127827) (lf 4362592315) (lf 1630362445917470794) (lf 126456722931776)) (node (lf 100616656707719) (lf 128656552321162) (lf 136905641238713) (lf 100616656707719)) (node (lf 1433773) (lf 16443449557) (lf 3506487) (lf 1433773))))) (node (node (node (node (lf 1138823) (lf 1581231) (lf 1761367) (lf 3350935)) (node (lf 5570224147) (lf 66524279136281) (lf 6241869909) (lf 3416479)) (node (lf 102814874558611) (lf 516155) (lf 1126029664987136170) (lf 1572928)) (node (lf 127005338427527) (lf 7315628109) (lf 1153058410180968632) (lf 127005338427527))) (node (node (lf 7305658333200028598407) (lf 11289920815357093109778) (lf 999917878962176198) (lf 3457359)) (node (lf 954862087519248530) (lf 136901614280857) (lf 1585337443753328720) (lf 131951596797976)) (node (lf 121506572230805) (lf 1745097) (lf 1657395039200706640) (lf 131957099724906)) (node (lf 15637749897) (lf 183623811121166) (lf 17181917406) (lf 15637749897))) (node (node (lf 10403045515) (lf 7852171315) (lf 8120901657) (lf 3318163)) (node (lf 118207768879239) (lf 103916399648939) (lf 128108608643271) (lf 102266258800686)) (node (lf 1288063580436119566) (lf 1646665) (lf 138005018468531) (lf 1288063580436119566)) (node (lf 837765199746654346) (lf 63227757748243) (lf 3293443) (lf 837765199746654346))) (node (node (lf 3154239499) (lf 11437260579666835947558) (lf 1558296054712647754) (lf 3457393)) (node (lf 7969822190145161576596) (lf 35738221912093) (lf 132506789404841) (lf 1490998)) (node (lf 105563922071704) (lf 7181279307) (lf 134706416484532) (lf 105563922071704)) (node (lf 15906218125) (lf 5973385299) (lf 3178789) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 16174817453) (lf 1540279456911474710) (lf 3506497)) (node (lf 12013707411) (lf 66524816023577) (lf 6241755165) (lf 3441023)) (node (lf 120409073885339) (lf 1581121) (lf 1126029114627145898) (lf 133055269191766)) (node (lf 1035923583082487942) (lf 13758980237) (lf 16846315755) (lf 1035923583082487942))) (node (node (lf 13490135177) (lf 102816485367955) (lf 999917328870719638) (lf 3342675)) (node (lf 3691192343) (lf 136901614182553) (lf 1859683) (lf 100066027552796)) (node (lf 121508719730837) (lf 5839069255) (lf 1990771) (lf 136355548954736)) (node (lf 58827831894059) (lf 7583965261) (lf 8658034753) (lf 58827831894059))) (node (node (lf 13624369291) (lf 12685058227) (lf 136903762043081) (lf 3539297)) (node (lf 819738705199775878) (lf 102816351084699) (lf 127558852821190) (lf 126455514972206)) (node (lf 2214830105) (lf 7047159881) (lf 1126034063570387122) (lf 2214830105)) (node (lf 4094009387) (lf 12470512453668838203410) (lf 3482023) (lf 4094009387))) (node (node (lf 385039) (lf 101717107957911) (lf 122610379350227) (lf 3391859)) (node (lf 1269787) (lf 103916399665309) (lf 136905372803241) (lf 126456320278586)) (node (lf 1482925) (lf 12175328519691929477130) (lf 66527500640313) (lf 1482925)) (node (lf 1360121175480811534) (lf 7852466261) (lf 3359023) (lf 1360121175480811534)))) (node (node (node (lf 11208302727) (lf 1974441) (lf 119311441748167) (lf 3195205)) (node (lf 14161207443) (lf 106115288719529) (lf 121510666338508) (lf 85772107743256)) (node (lf 981870491076804746) (lf 11806492703664705568800) (lf 132507057873101) (lf 131956025983066)) (node (lf 1384615) (lf 14832738445) (lf 16846250171) (lf 1384615))) (node (node (lf 1812062219) (lf 133603213631667) (lf 5973401673) (lf 3211609)) (node (lf 5838659603) (lf 9150449853405299277976) (lf 133606435250403) (lf 119857237147676)) (node (lf 8117414157133615939732) (lf 6912794631) (lf 1666395090623021106) (lf 8117414157133615939732)) (node (lf 129204361732267) (lf 7583965261) (lf 17249018097) (lf 129204361732267))) (node (node (lf 13758472331) (lf 12416622741) (lf 136903761928345) (lf 3457383)) (node (lf 84122774184073) (lf 1126003273486385306) (lf 127008761233574) (lf 1425454)) (node (lf 270361) (lf 14564335817) (lf 66528306159669) (lf 270361)) (node (lf 12684992683) (lf 133605361377491) (lf 3211543) (lf 12684992683))) (node (node (lf 1155209) (lf 828762948696850582) (lf 138003407855819) (lf 3309941)) (node (lf 6107144219) (lf 864795044787683500) (lf 1117020816129196200) (lf 1523770)) (node (lf 56628540203047) (lf 129207314768011) (lf 141303956283609) (lf 56628540203047)) (node (lf 96218744414351) (lf 16443416787) (lf 3326259) (lf 96218744414351)))) (node (node (node (lf 13355835527) (lf 32439284441139) (lf 119311441649815) (lf 3211591)) (node (lf 86321931657363) (lf 136901614297257) (lf 14967070935) (lf 117657945423896)) (node (lf 1286173) (lf 141300197695649) (lf 130307833036972) (lf 131956831289446)) (node (lf 1515689) (lf 5436399631) (lf 25636634686) (lf 1515689))) (node (node (lf 5033385995) (lf 1089971177462849682) (lf 8120901717) (lf 3473755)) (node (lf 84023517546404981246148614) (lf 11584834534455804051498) (lf 1892455) (lf 133051376877596)) (node (lf 2214813711) (lf 127007083520135) (lf 134706483716307) (lf 2214813711)) (node (lf 102816082649227) (lf 50033618231379) (lf 3162371) (lf 102816082649227))) (node (node (lf 13758603405) (lf 16443154581) (lf 1794139) (lf 3457387)) (node (lf 119307817394325) (lf 35738222026805) (lf 66527500754985) (lf 126456051843126)) (node (lf 10805813401) (lf 15638012041) (lf 136905641320629) (lf 10805813401)) (node (lf 1417357) (lf 981902380739747986) (lf 3440927) (lf 1417357))) (node (node (lf 936836692953890952) (lf 35737953558581) (lf 9224371956933029609626) (lf 3424633)) (node (lf 3959644171) (lf 4362592311) (lf 1630362445917470762) (lf 128655746220096)) (node (lf 127005875314855) (lf 128657491845258) (lf 141303956185305) (lf 127005875314855)) (node (lf 16174669997) (lf 14564368533) (lf 3522871) (lf 16174669997))))) (node (node (node (node (lf 1204359) (lf 16174817455) (lf 48934106587159) (lf 3375425)) (node (lf 3422773267) (lf 35737953542169) (lf 6241869901) (lf 3359103)) (node (lf 120407060603027) (lf 4228309039) (lf 1062978719843958954) (lf 119861129461846)) (node (lf 127005875298439) (lf 14027432139) (lf 1153058410180837560) (lf 127005875298439))) (node (node (lf 10268778631) (lf 102816619602099) (lf 999917878962176150) (lf 3490127)) (node (lf 1237015) (lf 106115288604825) (lf 1585337443753328672) (lf 133051108442136)) (node (lf 121508719730843) (lf 1745101) (lf 1657395039200673872) (lf 133056611369066)) (node (lf 1400875) (lf 183623408467982) (lf 2105473) (lf 1400875))) (node (node (lf 11476787339) (lf 4094107701) (lf 103972048106303450790821912) (lf 3375457)) (node (lf 118209782161559) (lf 103916399648923) (lf 128108608643239) (lf 105564793733166)) (node (lf 1288063580436086798) (lf 5436416071) (lf 133605898215603) (lf 1288063580436086798)) (node (lf 1053944579064430763) (lf 63228026183699) (lf 3326211) (lf 1053944579064430763))) (node (node (lf 122891) (lf 11437260579666835947542) (lf 1558296054712647706) (lf 3482023)) (node (lf 7969822186296669536392) (lf 106115557187765) (lf 136904835915977) (lf 105565599039546)) (node (lf 160532187676712) (lf 7181393995) (lf 136355885252788) (lf 160532187676712)) (node (lf 1433647) (lf 6241820755) (lf 3309861) (lf 1433647)))) (node (node (node (lf 4764852231) (lf 1974445) (lf 1540279456911376406) (lf 3522881)) (node (lf 14161191059) (lf 106115288719541) (lf 12839352759550854397980) (lf 3473791)) (node (lf 120409073868947) (lf 11806492703664705601592) (lf 1941613) (lf 136353804124246)) (node (lf 1035927981128999046) (lf 14832771277) (lf 16846315739) (lf 1035927981128999046))) (node (node (lf 13490266249) (lf 133603213615283) (lf 1777753) (lf 3359063)) (node (lf 5838675991) (lf 7084382990303170461848) (lf 63229100089443) (lf 102265050841116)) (node (lf 121508719730829) (lf 56630687899719) (lf 1666395641519816786) (lf 1966192)) (node (lf 10994520702001000833034) (lf 663625) (lf 1056881) (lf 10994520702001000833034))) (node (node (lf 13624500363) (lf 12148170901) (lf 119311441666201) (lf 3309923)) (node (lf 963853893275631750) (lf 846779546229620890) (lf 127558852821158) (lf 128654538260526)) (node (lf 4362346525) (lf 14564270279) (lf 1099011914909499570) (lf 4362346525)) (node (lf 7315234859) (lf 120410953392339) (lf 3514795) (lf 7315234859))) (node (node (lf 11745222795) (lf 100617327796375) (lf 138003542139091) (lf 3424627)) (node (lf 1946378259) (lf 103916399599773) (lf 132506789159081) (lf 128655343566906)) (node (lf 12081004712) (lf 129207314784459) (lf 13872528070710125199448) (lf 12081004712)) (node (lf 1360121175480778766) (lf 7852499029) (lf 3457327) (lf 1360121175480778766)))) (node (node (node (lf 13355786375) (lf 1974465) (lf 119311441748119) (lf 3227973)) (node (lf 12013756563) (lf 106115288719513) (lf 121510666338460) (lf 100065759117336)) (node (lf 981886983818403986) (lf 141300197728441) (lf 132507057873069) (lf 136354072559706)) (node (lf 12416524455) (lf 15906480269) (lf 16846119099) (lf 12416524455))) (node (node (lf 2885804043) (lf 133602945163411) (lf 8120901719) (lf 3359067)) (node (lf 3691175943) (lf 1531963) (lf 15705358563) (lf 126454307012636)) (node (lf 8117414157133615939724) (lf 12027736550504451858438) (lf 138005152948451) (lf 8117414157133615939724)) (node (lf 102815948431499) (lf 7583965257) (lf 17249018049) (lf 102815948431499))) (node (node (lf 95118293049483) (lf 16443187381) (lf 1117012018962530504) (lf 3342697)) (node (lf 119307280507029) (lf 9224218816401005428890) (lf 1908841) (lf 102266795671606)) (node (lf 532513) (lf 15638077641) (lf 1675403390463148084) (lf 532513)) (node (lf 11611234445) (lf 120410953375891) (lf 3244315) (lf 11611234445))) (node (node (lf 1319049) (lf 101167352037526) (lf 9224371956933029675210) (lf 3342709)) (node (lf 50031738724379) (lf 851282596235411612) (lf 1117024664621220008) (lf 117660629778496)) (node (lf 100617059377319) (lf 128657491853515) (lf 141303956283577) (lf 100617059377319)) (node (lf 96218677297294) (lf 14295916693) (lf 3359031) (lf 96218677297294)))) (node (node (node (lf 11208417415) (lf 32439284424723) (lf 122609976631495) (lf 3162443)) (node (lf 99516339658901) (lf 136901614297241) (lf 14967062742) (lf 119856968712216)) (node (lf 51131384569883) (lf 1153027620096901280) (lf 131957301805228) (lf 133056342933606)) (node (lf 1384585) (lf 5033746447) (lf 2105595) (lf 1384585))) (node (node (lf 10403029131) (lf 1089973376486105234) (lf 5973385241) (lf 3490139)) (node (lf 100615582834835) (lf 11584834534455804051482) (lf 1612345848116297798) (lf 136349911810076)) (node (lf 2214780943) (lf 127008023044231) (lf 134706483716275) (lf 2214780943)) (node (lf 129205167055019) (lf 63227757764691) (lf 3187075) (lf 129205167055019))) (node (node (lf 13758734477) (lf 9002857885867424759956) (lf 51133398278219) (lf 3244397)) (node (lf 101715094446217) (lf 35738222026797) (lf 13282196222757367775272) (lf 128655075131446)) (node (lf 106113677893785) (lf 8560262142083443769480) (lf 134706483601589) (lf 106113677893785)) (node (lf 1941677) (lf 1089988771796639890) (lf 3473695) (lf 1941677))) (node (node (lf 1204243) (lf 35737953558569) (lf 9224362949183415074970) (lf 3449251)) (node (lf 6107127819) (lf 4362592303) (lf 1630361895557480490) (lf 131954281152576)) (node (lf 127004935774343) (lf 5436448843) (lf 141303956185273) (lf 127004935774343)) (node (lf 12953444521) (lf 16443482325) (lf 3359035) (lf 12953444521))))) (node (node (node (node (lf 1204363) (lf 1974447) (lf 48934106488855) (lf 3408193)) (node (lf 5570256915) (lf 66524816023605) (lf 6241869853) (lf 3383707)) (node (lf 102814874558603) (lf 516151) (lf 1126029664986939562) (lf 126458199326806)) (node (lf 819750800968704134) (lf 14832738507) (lf 1121530463204868280) (lf 819750800968704134))) (node (node (lf 92919001325703) (lf 100617462112403) (lf 972895731106496662) (lf 3539279)) (node (lf 1677910035) (lf 136902151184553) (lf 1585337443753263136) (lf 136349643374616)) (node (lf 121508719763613) (lf 14228750536) (lf 17248952557) (lf 136355146301546)) (node (lf 32438747504683) (lf 1712209) (lf 8658034801) (lf 32438747504683))) (node (node (lf 13624270987) (lf 7852204085) (lf 136903762043093) (lf 3490145)) (node (lf 118209782145171) (lf 138001394393267) (lf 128108608413863) (lf 117659421818926)) (node (lf 1288063580033433614) (lf 5973286983) (lf 1126034063570518226) (lf 1288063580033433614)) (node (lf 1053937981860438154) (lf 12470404365078758055954) (lf 3350935) (lf 1053937981860438154))) (node (node (lf 3154239495) (lf 11437260579116744491030) (lf 1558296054712582170) (lf 3506545)) (node (lf 7969822190145161576584) (lf 106115557187757) (lf 136904835915945) (lf 117660227125306)) (node (lf 1417385) (lf 6107521035) (lf 2039929) (lf 1417385)) (node (lf 25841409253391) (lf 7852433491) (lf 3326245) (lf 25841409253391)))) (node (node (node (lf 2617434119) (lf 1581225) (lf 1540278906820018198) (lf 3547567)) (node (lf 10403111059) (lf 101717107974297) (lf 121510733455517) (lf 3506559)) (node (lf 120409073868939) (lf 96718788228421268288241696) (lf 62129722712109) (lf 1753174)) (node (lf 3825541159) (lf 15906513101) (lf 16846315707) (lf 3825541159))) (node (node (lf 900812294652502150) (lf 133602810945683) (lf 5973401685) (lf 3424599)) (node (lf 47832447000599) (lf 9150449853405433594024) (lf 194620672491619) (lf 105563585773596)) (node (lf 6936696433977169445004) (lf 6912925767) (lf 1666395641519816754) (lf 1982578)) (node (lf 102816082665643) (lf 7583965257) (lf 8657969217) (lf 102816082665643))) (node (node (lf 7453250302387237781643) (lf 16443154611) (lf 136903762043033) (lf 3342691)) (node (lf 963870385950048390) (lf 1126003273486450858) (lf 1044962122311188646) (lf 133052584837166)) (node (lf 270365) (lf 15638012103) (lf 1126033512673722546) (lf 270365)) (node (lf 7315365933) (lf 133605092925651) (lf 3547567) (lf 7315365933))) (node (node (lf 11745222791) (lf 101167352135846) (lf 122610245066955) (lf 3506547)) (node (lf 1946378251) (lf 106115557138589) (lf 136904835670185) (lf 131953878499386)) (node (lf 1368103) (lf 120410282221707) (lf 13872528070710125068344) (lf 1368103)) (node (lf 11142112669538808283150) (lf 14564368595) (lf 3522863) (lf 11142112669538808283150)))) (node (node (node (lf 10134610055) (lf 1080969475363537064) (lf 122610110881991) (lf 3293509)) (node (lf 14161240211) (lf 136902151184567) (lf 121510666272924) (lf 102264782405656)) (node (lf 981886983818403978) (lf 12953526433) (lf 130307900154029) (lf 1785946)) (node (lf 11342766217) (lf 8707854109071898132620) (lf 1130536563082215610) (lf 11342766217))) (node (node (lf 5033287691) (lf 133603213598867) (lf 5973401625) (lf 3391835)) (node (lf 5838659591) (lf 33539064422427) (lf 16242229475) (lf 128653330300956)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 138005152948435) (lf 8117414155484147122316)) (node (lf 129205167038635) (lf 16174948553) (lf 17248952513) (lf 129205167038635))) (node (node (lf 112710479093899) (lf 12685058197) (lf 977398781112287384) (lf 3359083)) (node (lf 119307817394327) (lf 1126002723126591642) (lf 66528037642343) (lf 105565330604086)) (node (lf 4362346525) (lf 15638143177) (lf 1675405039931916340) (lf 4362346525)) (node (lf 15906218155) (lf 133605092909203) (lf 3359007) (lf 15906218155))) (node (node (lf 1712265) (lf 100617260679318) (lf 8191345281055680184474) (lf 3252619)) (node (lf 3959644179) (lf 864795044384964764) (lf 1925227) (lf 119859653066816)) (node (lf 127005338443943) (lf 119860459298954) (lf 136905641238745) (lf 127005338443943)) (node (lf 12953444525) (lf 14832836821) (lf 3424567) (lf 12953444525)))) (node (node (node (lf 13355901063) (lf 63225878470707) (lf 122609976631447) (lf 3342667)) (node (lf 117108525703317) (lf 106115288703129) (lf 6241853521) (lf 126454038577176)) (node (lf 121506840682651) (lf 178126521466952) (lf 1974385) (lf 136354877866086)) (node (lf 1908905) (lf 183623811153990) (lf 2105567) (lf 1908905))) (node (node (lf 11476770955) (lf 1089973376620322962) (lf 8120901705) (lf 3539291)) (node (lf 118207768879251) (lf 11584834534455803985946) (lf 1612345848116068390) (lf 1277980)) (node (lf 1812127759) (lf 117661167575174) (lf 134706483585203) (lf 1812127759)) (node (lf 129204361715851) (lf 63228026216531) (lf 3195139) (lf 129204361715851))) (node (node (lf 112711552966797) (lf 1499191) (lf 51133398278171) (lf 3342701)) (node (lf 6789122479188201341064) (lf 35738222026781) (lf 136905372803303) (lf 131953610063926)) (node (lf 12953329821) (lf 1663051) (lf 136905641074869) (lf 12953329821)) (node (lf 12684992653) (lf 1089990970819895442) (lf 3490079) (lf 12684992653))) (node (node (lf 1812127763) (lf 35737953558553) (lf 9224371956382669815962) (lf 3187075)) (node (lf 6107389979) (lf 532543) (lf 129207851638955) (lf 133053792796736)) (node (lf 100617059360903) (lf 6241755211) (lf 136904835801273) (lf 100617059360903)) (node (lf 1433769) (lf 14832803989) (lf 3391803) (lf 1433769))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xc9a399c3b1073d 0x1a1c2eb473586a6 0x1a7a39cc6050e6f 0x1a1c302473b8886) (w 0x1cac22186a28e7b 0x18362e7860c8e7f 0x182a39dc73b0e3d 0x1d062ef83130b9a)) (q (w 0x19ea3a1c0eb05a1 0xd4c22c467b8cfa 0x1d1e25984ca8e8b 0x17aa226c44d064d) (w 0xbec36047498d0e 0x554254474b85fa 0x1d3e26b856c8e9b 0x1d4638880ff0dd5))) (q (q (w 0x5143a9c7370c89 0x1744342859a8eab 0x1d6634386448eaf 0x19143adc6870d09) (w 0x1d7e254875d8b36 0x194a2fec6870bf9 0x1d8626086538b96 0x166c3adc75b0cf1)) (q (w 0x1d9613c82708ec7 0x19823b3c19909e9 0x9c23b4c6850d0e 0x17823b5c0bd046a) (w 0x6f40fa476d8b9e 0x1dc60b981e88edf 0x3ac3b9c1a505a5 0x175c2f5814303d6)))) (q (q (q (w 0x8cc13845d78ba2 0x3040bf82748eeb 0x1de6347859a8eef 0x17842cd85cf0d21) (w 0x17b433285dc8bc3 0x1df616f86b88ef7 0x1b5a180c3010d89 0x3fc0a1477f860e)) (q (w 0x1e0e0d581ea8f03 0x1e1617e82f90d85 0x12a42b5c56b0a49 0x181432286610626) (w 0x1e260c184d08f0f 0x151a3c5c2370011 0x16741e7842507f2 0x9542b2478d8b3e))) (q (q (w 0x50c16c87428f1f 0x172c30285dd061e 0x17462f585ed0ba2 0xc1c0a980ab0289) (w 0x1d0e12482388bd7 0x13322fec5fd0c09 0x113c2c447918302 0x1c0c17486f28f27)) (q (w 0x1e5e14f816c8f2b 0x191a3ccc2f90621 0x1e76305879b8c92 0x18923cfc6650c45) (w 0x17242fb46258c92 0x1e8608380088b93 0x1a1c31a47a38206 0x17fa3d2c6450c6b))))) (q (q (q (q (w 0x18622ffc5d90d06 0x1e9e2f3831f0b8e 0x1e5a345c68b0b35 0x11242264797854a) (w 0x11361e984228893 0x7b43d4c5cb0bd9 0x452304c6090f57 0x17d208ac117000e)) (q (w 0x17342fc41178d0e 0x18be33e862e8beb 0x1eb620685db8bb6 0x19a2316c6870c59) (w 0x99a3d7c5250b9e 0x1a322fac5df0bea 0x1ec62cd85ed0cca 0x173c2f747b383da))) (q (q (w 0x1ede0c082768f6b 0x177a3dcc62d0c89 0x6640b647bb8b9a 0x173432384a68f7b) (w 0x1efe0fb816c8b9b 0x7f436947c18da6 0xc7a3e0c7c10f87 0xc1c36047c58c22)) (q (w 0x171c2f347c78612 0x10c0fa45c782ca 0x1f260fe87be8bcf 0x1f2e17381d1059d) (w 0x16142c4855b0f79 0xb4402482ce8f7b 0x1f3e3a486448f9b 0x10923e8c79d0621)))) (q (q (q (w 0xc1436247d387aa 0x164c0de85068fab 0x1f6604a80088faf 0xc423edc4b30a05) (w 0x1a1c31046098c12 0xe8c3eec6450c43 0x1f8634186368fbf 0x1f8e39084df0e59)) (q (w 0x1c1a3f2c79f0bb9 0x1c02383c70909be 0x28a3f3c5b10b52 0x1fa612b83ff0256) (w 0x17b42e585dd0289 0x1eb63d681448bdb 0x1b0e18483030d85 0x7d23f5c18109a1))) (q (q (w 0xefc38847ed8302 0xb7c35f47ef8e3a 0xc4439e86848fe3 0xc24362473d8b36) (w 0x135c25f46c585fe 0x6ec2f382d28fe7 0x93405145e78b42 0xc242f681ec8147)) (q (w 0x1bac07886b48feb 0x1a3e324868e8fef 0x17840a245df8bbe 0x16b42d4872a8ff3) (w 0xb9411282ce8ff7 0x2f411882708ffb 0x172e2e586628fff 0x198e36384350da1)))))) (q (q (q (q (q (w 0x20060e981e10a0d 0x195a1c7c38f0a39 0x5ac15846578d0e 0x19f4336468782ce) (w 0x1b640b987108cdb 0x201633c85709007 0x201e124825105a1 0xc3c2fec5fd0579)) (q (w 0x202e33f85ba9013 0x20360b280010bc6 0x19aa407c4430add 0x6ac0f7466b8d06) (w 0x204e0b784c09023 0x16ee2de85bb0001 0x1a9a0e4c1d10391 0x1b422dec27f0502))) (q (q (w 0x1dca368c6f10356 0x173c300477385b2 0x1806141880e8b9f 0x203e024804b0a15) (w 0x205602280470a15 0x7aa40bc1a503e9 0x13541ae481980c2 0x2076332865a9037)) (q (w 0x196240fc21f0579 0x12b427e46598d06 0x208e0b982629043 0x18a6308867f0c51) (w 0x1c0230ec67f0c39 0xf4c23f467f8506 0x19f432848258b1a 0x209e1fb83268ca3)))) (q (q (q (w 0x13ce294819f09e5 0xd661fc8359064d 0xc9a414c21904ed 0x9542b1482b87e2) (w 0xab2416c5810b12 0x684278482f8492 0x1622418c5810b0a 0x164c2804833833e)) (q (w 0x17be3d785ee906b 0x9c43d7c1950315 0x184241cc277106f 0x184618f80011016) (w 0x86e10d821d1019 0x4ba10ec2590ac9 0xac2405c05505e2 0x9da158c31d0336))) (q (q (w 0x8cc16b483b8466 0x20fe17382d2907b 0xc9a3d3c7a702c9 0x16c4381402d805a) (w 0x210e1a6833e9083 0x125a3e8c7d10949 0x199a24ac495064a 0xf4c21244978c92)) (q (w 0x21161fe85468ccf 0x1e62423c3d108f2 0x6842c245fd8bfa 0x16743e648498b02) (w 0x31c06480089097 0x5043a984a4909b 0x11fc1c38478909f 0x163c119854e90a3))))) (q (q (q (q (w 0x215626484b690a7 0x176242bc22704e1 0x1d6c2b746838d06 0x1d74252456f8b36) (w 0x21663f086888eb7 0x184242dc59b08c6 0xde242ec36106ce 0x217e23c84750096)) (q (w 0x12a228dc3910a35 0x5023dcc40d0f72 0xc72430c0ff0606 0x1a0c31b486382ba) (w 0xf041dd86108c6f 0x1a0e14583128777 0x21961b280f308cd 0x146e29481dd0a35))) (q (q (w 0x118c32d86650c75 0x5b232dc36509fa 0x60c0bb80090362 0x16442c583de90cf) (w 0x93c12c82ce90d3 0xc0c078814090d7 0x21be2c785a290db 0x21c623287a50949)) (q (w 0x177e2cd85df0285 0x125c323487380d6 0x191e1198548892f 0x159243ac3b1094d) (w 0x21de2a3854f049e 0x17de2fb867d0d15 0x17840a0467d84ca 0x21ee1d8852090f3)))) (q (q (q (w 0x20f243ec051009d 0x12a243fc58b0382 0x110c2524881875a 0x2216240875a9107) (w 0x18c2443c1930315 0x1a3e206859b0d1e 0x1a242cd4889865e 0x222e0eb81c28d13)) (q (w 0x9d2446c341084d 0x218a447c1790532 0x186418f489185d2 0x224e01280de8c33) (w 0x225605c83070d1d 0x168a44bc5b50b45 0x1d6425148998b66 0x192431846858d0a))) (q (q (w 0x1d660e0878a8c63 0x226e11c80070385 0xb0444ec5cf0d21 0xd04211489f8b36) (w 0x17ee30785fa9143 0x183e211801f0849 0x2282451c1590eb5 0x740c548a18c1e)) (q (w 0x229e1378271114b 0x1b0c18382330d81 0x9c40b488a48d83 0x1e9425346c384de) (w 0x22a605c8140914b 0x9d23b4c7690b35 0xa4c13748ab8336 0x22be0498270915b))))))) (q (q (q (q (q (q (w 0x139c26681950b11 0x22ce0bd84cc9163 0x8a42a448b589ce 0x185418f48b78ab6) (w 0x1334010833e8c2b 0x22ee27a88b98996 0x1d9e265876709a5 0x22f626f85b30b01)) (q (w 0x1ef2160c0ff0581 0x9403d47bd8832 0x23060cc84f0917f 0x230e2ad82290a95) (w 0xc7a462c0ff08cd 0xdb423a46178c2e 0x1a16342859a918f 0x18f2314c629063d))) (q (q (w 0xfdc23a463d8c92 0x2326087847e8c93 0x166a44ec89d0b35 0x188c332868d8d1a) (w 0x140402683768c47 0x227415e46658a06 0x232e1fc88a0913b 0x21662cd885908c9)) (q (w 0x1cca466c2e905a1 0x74c0e14733865e 0x24400448cf8586 0x14a2469c42511a3) (w 0xca41d148d589be 0x236613f831291af 0x236e138801d04dd 0x161246ec04b06ed)))) (q (q (q (w 0x22c05148df852e 0x209624d88248147 0x8723edc58b0fb5 0x169c3a748e187fa) (w 0x1d362d8874c8e9f 0x223a300c5a90c01 0x1634423488f8182 0x22a618388a8908f)) (q (w 0x1e1a3e8c5b10fa1 0xbfc2e847878b56 0x170e2e180008ba3 0x22e2c5c50001) (w 0x170400045bf8b7e 0x17062f181648003 0xc7a0b2c5e502c9 0x1a442cd431f8c26))) (q (q (w 0x16fe34085be8b37 0x218fc681063d 0x19dc30a40018cee 0x170e32185c28bc7) (w 0x17ca2f2c6430c2d 0x180c2e245f38c06 0x103c09f83a48b8b 0x1f84317879f08d2)) (q (w 0x180e344868b0d1a 0x136e26c84db0f4d 0x20e2309c049038d 0x71a30ac0050126) (w 0x185e16b82d103a6 0x1812321c007012e 0x170c2f846778eae 0x1a061f888448be3))))) (q (q (q (q (w 0x1a462a483f30a9d 0x17123d3c7e50285 0x21160a280b70166 0x184245ec5591179) (w 0x1a22471c3310656 0x2641ed48e58fc2 0x23a633b831291cf 0x146a475c5c50c55)) (q (w 0xcf4215451b89be 0x19de33b830e91db 0x142c477c1d70a39 0xcc4195885c91e3) (w 0x1cdc302868290bb 0x23d626f88b891e7 0x185247bc3b90849 0x6c21546158132))) (q (q (w 0xcd630d833491f3 0x216a1e4c6290791 0xec4342461b86ca 0x197e2e3865e8c53) (w 0x1d9a342c159061d 0x24c1ef485b883a 0x119247dc4290846 0xcdc26548fd8772)) (q (w 0x64009807a91ff 0x162c25988769203 0x241625985009207 0x15b42b882470aa9) (w 0x15b606284288aab 0xe7a483c17b04e9 0x17121c0c38106fe 0xe8c1cf80370016)))) (q (q (q (w 0x178c320848c9213 0x144c1b68500891b 0x242e177816c8c83 0xe8c1cf803706d5) (w 0x23b606488ec921b 0x10a2487c4d70a49 0xdfc27c49118652 0x171c32a49138706)) (q (w 0x134c1a784cc8b8f 0x15943c786c28cab 0x24141c386648d87 0xcf421449158966) (w 0xb4c125823a922f 0x41c169491985ae 0x102248ec1c11237 0xee4204491f865e))) (q (q (w 0x190e04c86429243 0x142c41a81b70a39 0xb9c0db82d29247 0x249e1af847a924b) (w 0x9ba494c37908f5 0x123c193492b8466 0xe4447744918922 0x1f12477c5010a16)) (q (w 0x1de230ec90d0c3a 0x840c345cd8b9a 0x8f2496c4cd0996 0x24be13b82750492) (w 0xc4a28dc5b30a35 0x2cc207493184f2 0x164432049338786 0x112c22383268c83)))))) (q (q (q (q (q (w 0x23fe27288fe926b 0x22e6265834d1171 0xc9a498c60d1261 0x1cd249bc45308a2) (w 0x20b239ac3f7071a 0x20b62d9832309d2 0x161249cc5911131 0xaa42c4493b8ac6)) (q (w 0x25411d493d8b6a 0x187a49fc2cf05a6 0x243403280690b8a 0x243619789330746) (w 0x2506345866d0a59 0x9da4a1c4d50995 0x131c21349458462 0x16242c2827507e6))) (q (q (w 0x16124a3c29d018a 0x89416849498522 0x9642b1494b85d6 0x253e0758878929b) (w 0x139c4a8c29b0b11 0x255601480e692a7 0x119a4abc5930b45 0x210a4acc4a50f4a)) (q (w 0x105c265495b803e 0x25262ad894892bb 0x9c24afc3d90a9d 0x8cc1684961882a) (w 0x156c116854a92c7 0x151c473854892cb 0x259e11988a691cf 0x155a4b4c13f08c9)))) (q (q (q (w 0x90e29685330486 0x21122abc09105a1 0xb42422c14301de 0x25b6127896b84b2) (w 0x5124b7c49108f5 0xca425e49718172 0x25ce14b831c897b 0x119a4bac387104d)) (q (w 0x25de07f87790c7a 0x25e61eb80c70849 0xf3c4bdc5590a8d 0xc84192845492fb) (w 0x25fe125823888ab 0x20aa4c0c22f0a95 0x125c254482b870e 0xfbc1ef45218a42))) (q (q (w 0x19be318866e9307 0x261627382ab0b11 0x14924c3c6050625 0xefc2054497892e) (w 0x262e1df84089313 0x18624c6c78b05a1 0xafa110c2210be6 0xa9c2c445f38b9e)) (q (w 0x25361fe894c931f 0x160c4c8c3f90ac5 0x26562c585a29327 0x1d9a07ac0f508c9) (w 0x24c00449978966 0x149c2834999803a 0x26760dd82d29337 0xb5a4cfc28b0dc1))))) (q (q (q (q (w 0x235c21449a1837a 0x12cc28548d78c42 0x1b8622186e09347 0x269607b80fb0b89) (w 0x269e07c80fd0b85 0xa1616d8285061d 0x26a6169824b05ad 0x151a4d5c48710e1)) (q (w 0xb4a4d6c3f907de 0x12cc4d649af837a 0x26ce1f783da9363 0x7d242ac52b10a9) (w 0x16cc46a41c98392 0x1eb605687ac91ab 0x118a4dac1770999 0xb3a231c4a50f4a))) (q (q (w 0xe241bb47a5845a 0xb424dbc50b0a06 0x16c43bc49b9846e 0xbc448549bb85fe) (w 0x4d40448138937b 0x241425988f08113 0x26fe1ab832691e3 0x2706116855b0a91)) (q (w 0x270e17382e502d9 0x7b24e2c0f30285 0x16342a749c782de 0x272e3da89c69393) (w 0x273621189990851 0x7aa464c5951191 0x17bc0f649cf8f6a 0x76412582f68bdf)))) (q (q (q (w 0x151c127823893a3 0xd341a049d38a9e 0xf544eac42b084a 0x27661e9854e93af) (w 0xf4c2a3824f0a9d 0x27760e5880c93b7 0xf4c4ed82390a9d 0x24660dd891893bf)) (q (w 0x61a4f0c18104e9 0x278e26584d30332 0xb4c16b82e50475 0x222c28049e58b2a) (w 0xcdc193488b8a16 0x277e2c689de93cf 0x5a40ca823d04e1 0x7a24f4c92f0316))) (q (q (w 0x78428e41e98f6a 0x2446216891093d7 0x27b600c801b09a5 0x134a4f7c3370851) (w 0xfc423d49f1803e 0xf724f9c8c907ba 0x5bc41449f587e2 0x1d0c4df85829053)) (q (w 0x27de23785a2937f 0x27e628183890a15 0x27ee2d1841111cd 0x14922f6c5ed03dd) (w 0xcbc1d149fd8762 0x1ec63d881ee93ff 0x1d2e3a587d50dad 0x1f561ab819f09e1)))))))) (q (q (q (q (q (q (q (w 0x14862d683b10a41 0xe82500c06b0ff1 0x2e42054a038762 0x145c0db8508940b) (w 0xdb422b82ab02da 0x248a284c2490642 0x26b41e9850913ee 0x2643ea85830e86)) (q (w 0x1aa2284c5490a8e 0x14244fd47d582a6 0x278a284c9ad0a8e 0x248e0e180031086) (w 0x27ee37780f10d71 0x176c4544a078a42 0x281c2908707140a 0x148436f45db89aa))) (q (q (w 0x5406f81490bb6 0x240c184d3003e 0x93409b8923037e 0x115c0b6824b045a) (w 0xc8426a857f09ce 0x22e428683950a2e 0x11ac48288f10a16 0x1044473846f08e2)) (q (w 0x2641dc84bb132a 0x26b421685490a8e 0x66c2c1446b8a12 0x6dc0b6832709de) (w 0x11bc4df850b1382 0x226420888e70c82 0x151c04c89ad08d6 0x1454281446b8a92)))) (q (q (q (w 0x11c646e82d288df 0xf4428181e10a16 0x5b40db89f9064e 0x16143a188490492) (w 0x151c23585490132 0x151c4fb88e689df 0x14362d7872c8a13 0xc8c28483d308e1)) (q (w 0x142c28181e109de 0x5b43a181b713f2 0x11ac42485850492 0x11ae2a485470132) (w 0x21ea238c3090d81 0x27ac16944ef8b5a 0x17a2284c9f90a06 0x19120d6c1ad0b86))) (q (q (w 0xc0c36a452191ae 0xa7c3df457f860e 0x163c11d42a5854a 0x1f1a2edc2d3059a) (w 0x1dfa152c295054a 0x6bc0b645e985fe 0x1524348878e8d83 0x1d0e17f87028e0f)) (q (w 0x74c16842a5854a 0x9a4157477f85ae 0x11fa3dfc1950492 0xc04372487b8132) (w 0x235e32a833e8603 0x1bd246ec4b309a5 0x1332473c6f9065e 0x94416748f18966))))) (q (q (q (q (w 0x6bc0ec82d29247 0x248e1248922937f 0x26aa4f5c4870d7d 0x110c34949ab8b32) (w 0x110c34e49f78d7a 0x1e1418047158e2a 0x1e1624386ac8603 0xe7a258c64f0961)) (q (w 0xf5c4ea4a0786ca 0x11fc42883789413 0x28360bf82769417 0x26e2507c593136d) (w 0x27ac38b49b98b1e 0x284e2c981c69423 0x285616680910bb5 0xc7236dc4ad0db5))) (q (q (w 0xd841dd4a1785ca 0xc1c371436186ce 0x283e0de8a0e9433 0x286e212860f0195) (w 0x141c282858b096d 0x16141ab88c08a0b 0x23042c44a1d8b06 0x28742b183f90646)) (q (w 0x140c0268500943f 0x1241684a218b3a 0x93c12c886b1447 0x106413a4a258b42) (w 0x28a61b28466944f 0x1d1a27dc1ab09f5 0x1332515c357069a 0x15f413a4a2d89ce)))) (q (q (q (w 0x144c2708326945f 0x28c62d4873089c3 0x1d8625687610d19 0x1a9a519c2970b11) (w 0x1a6a51ac435086e 0x1a6e51a870d0886 0x2282386c3650e51 0x8f251ac423069e)) (q (w 0x28de13a826f0122 0x9e01380c301cd 0x14ca235c58b08d5 0x19be1df89890cde) (w 0xaa417485b50639 0x1d3e3b1874e9473 0x8243b1c20f02d9 0x28f604e80e89477))) (q (q (w 0x28fe30c80630b89 0x2412520c3b10951 0x126c22649058b16 0x24962c98924889b) (w 0x28ca4d8c58b1361 0x16344ec4a338b6a 0x28e60ae8a3893b3 0x2472521c5b70b45)) (q (w 0x163c4e0491d8b26 0x28360648a0c9383 0x21d2142c2f90509 0x16c434242f98b5a) (w 0x21d617d88d88d0b 0x18a23a7c5a70e9d 0x111c4a346298b5a 0x24562c5891491b3)))))) (q (q (q (q (q (w 0x23ca451c5b11145 0x16ac34148f38b56 0x251e2c689da8d07 0x1e0246fc5b511bd) (w 0xc1c4b847818606 0x2466003891892e3 0x243a43ac5af10e9 0x53c35f45a78b4e)) (q (w 0x1a442b28548921f 0x23e600b88f893b7 0x442522c17f125d 0x26aa088c003000a) (w 0xa340b649ab877e 0x140c54a478526 0xcbc3904a49847a 0x29361a084289497))) (q (q (w 0x293e266865509e9 0x135e39084d70e61 0x12da528c58d0b45 0x1340e14a538a8a) (w 0x137252ac5030a02 0xcb41dd44dd8b8e 0x171e0bf80088777 0x9c24acc48712b1)) (q (w 0x147252bc583049e 0x134a52cc50313f2 0x151423f48d791ae 0x13f252dc4b90a82) (w 0x16644ac4a5d86ca 0x256604781128b33 0xba52fc3030de5 0x121c432402f86b6)))) (q (q (q (w 0xb3450982d094c3 0xb42509c007011e 0xb940b587fd0c26 0x2996062827094c7) (w 0xb3a533c21102d9 0x8cc3834a698b1e 0x276c0bd84b48e0f 0x29b6119892b14d7)) (q (w 0x22537c49b12ad 0x64c4954a71821e 0x8940b64a7392ce 0x29de1f9856294eb) (w 0x29e61fa83f304b9 0x21ee086887b05a1 0x183a53dc3d30a8d 0x2a42e24a7d87a6))) (q (q (w 0x2a060b0831c94ff 0x29d2541c3731191 0x2a1616b82d305da 0x2a1e104820f14e9) (w 0x9c2534c23314d1 0x2a26119892b003a 0x740bc8a7504e1 0x10ac1a688269517)) (q (w 0xcf42684827884a 0x3040724a8d896a 0xd541a98588951f 0x2a4603681f486a7) (w 0x2a4e11982250ac5 0xb3a54ac17f03e9 0x7742814a9783b2 0x31c1384a9994b2))))) (q (q (q (q (w 0x2a760c0826e9537 0x9c413a817b14e9 0x2a860bd88d6953f 0x168a551c9931465) (w 0x26442c44aa58936 0xa9c2738aa78b06 0x2aae14d816c9553 0x25ac3234aad8522)) (q (w 0x126c19f4aaf8b1e 0x1de431283a49563 0x12402688249567 0x2ade1568584956b) (w 0x2ae614c817504e9 0x1aca55dc22704dd 0x50c3c08abd81e2 0x2b0626f892c957f))) (q (q (w 0x1d7a55ec0ff1579 0x3cc3564ac38b52 0x5cc055869e958b 0x1f3e3e781ea958f) (w 0x11e20f4c1e90b35 0x126c1e98851104e 0xd3c1ab844c904f 0x11342618a349593)) (q (w 0x2b2419389750d02 0x163423c8851104a 0x1d52564c3d30936 0x2b3617c8acb80d6) (w 0x2272567c06b0749 0x294c16b489d8606 0x43c2ce81c10a16 0x191a529c59f1192)))) (q (q (q (w 0x15d62ce87070aea 0x1e3a568c1b714d1 0x149c54c4ad387f2 0x1472293c59d0a06) (w 0x91c0b24ad5872a 0xa5c1374247831e 0x16d4273898e95af 0xa8c14880ca931f)) (q (w 0x1fd256cc0070006 0xfe42b047f580d6 0x4bc02d849295b7 0x66c10b4add8266) (w 0x1ec0ce821695bf 0x2b8614088e8842f 0x2b8e17381b514d1 0x1092572c2330a95))) (q (q (w 0x167c04c8ae78122 0x2bae2cf866695d3 0x257a342c28b0d09 0x5b24afc59d046e) (w 0x2bbe0fc8aed83fe 0x21aa578c3730a15 0x24ac4ed89990382 0x191c11988530eea)) (q (w 0x10fc44047758e0e 0x1dd62ce87749103 0x2bce0c280c104e9 0x1674081822b05a1) (w 0x2bde0dd8a9695eb 0x4ba57cc1030011 0x40c1684afb80a2 0x21ae43589da95fb))))))) (q (q (q (q (q (q (w 0x50a529c37314a5 0x3ec2dd4aff80d6 0x2c0e18187569603 0x28b2582c4df0b05) (w 0x3c43584a2d82ee 0x17ce2f9859a960f 0x804584c1fb02d9 0x2c360aa86769617)) (q (w 0x632587c02b064d 0xbc40b6418d8326 0xbbc14f88629623 0x2c5632282f89627) (w 0x161258bc25905e9 0x16ea58cc55b0542 0x23f42a54b1b816a 0x2c7631b886491fb))) (q (q (w 0x207a58fc7370285 0xaac0b6481f8606 0x554181873c9643 0x268e2c589a29647) (w 0x1704580c0f71601 0x2c6e0588b1a964b 0x170a593c2a10639 0x8e2594c06700c6)) (q (w 0x1dec0f54b2b8132 0xc7c3198444965b 0x7440ee8506863f 0x18ce0d582ba888b) (w 0x84c597c20d02d9 0x28741278a1e9663 0x2cd625685329667 0x22ca59bc0bd0011)))) (q (q (q (w 0x197c28848b38342 0x139422985888cbf 0x196427e4b39853a 0x2cf62568b3b8d12) (w 0x2cfe125825104dd 0x5b25a0c06b0f01 0xa041874b438412 0x2d1638186e30bd2)) (q (w 0x88a5a3c2810d55 0x17dc13342238be2 0x17de176816c8be3 0x1dcc0f54b4985d6) (w 0x1d5425447738622 0x246e0dd891a8eab 0xc3a5a5c1d5026d 0x181445484a5023a))) (q (q (w 0x17e408b87bb0f36 0xb5c0e982f6822f 0x5022fcc5a105a2 0xe6c2544b4d8e82) (w 0x18b43cd8971081a 0x2d14302860b0e6e 0x2d3407582d105b2 0x2e408b82650432)) (q (w 0x10d437186bf0502 0x1cc42f488410b42 0x402305c15b0292 0x1c0a000c0010baa) (w 0x28443e841018c16 0xb5c167810f05b2 0x7d40ba81f914ea 0x10d400481bb00da))))) (q (q (q (q (w 0x1ddc17f87ff0b42 0x6942f645d58e62 0x9c416b816f014a 0x1d6a2f6c5a104de) (w 0x1f7a305c2ff1082 0x2d161958881075a 0x2d1430c85e11089 0x182c244848b00d6)) (q (w 0xbfc2ea86d31082 0x2bfa2eac6bf086a 0x182e252864b0eda 0x56c2eac5d50e61) (w 0x40608087030292 0x3ac10c88070bf1 0x2e408b8b4d04ca 0x1c0c21a82790b42))) (q (q (w 0x83439641178d7e 0x1d7425482658762 0x18341894b459082 0x5b25a7c64b169b) (w 0x1b8c14c828f168a 0xa944208435022e 0x56c08081178e62 0x21411141018292)) (q (w 0xa964e7859a8447 0x4da4e7cb4b05a5 0xefc42c4b45807e 0x2d4625989f89697) (w 0x21e228bc5170a0d 0x2e443c4b53814a 0xb3c16c831096ab 0x2d543714b578b42)))) (q (q (q (w 0xbfc420814901d6 0x2d6613d85c096ab 0x1ac5adc9bf0da5 0x1a413e880c96bb) (w 0x1fe433e80ef01da 0x86417082e310f2 0x2e42d082d905a2 0x1afc42081490e7a)) (q (w 0x3be08e887881db 0xcac21983ad0f71 0x17a407686e285c3 0xbda076c15b16aa) (w 0x9454742e3844a 0x161454984010012 0x1ee614e87ff0b3e 0x9c412c80d70b09))) (q (q (w 0x16842cf85f905a2 0x2ae453a40d7853a 0x1c5a406c5a1137e 0x8cc39780eb1696) (w 0x10b430586d2951f 0x43c00487b90eee 0x3ac14e87ff151e 0x30402480088c17)) (q (w 0x1ffc2d08271059e 0x61410688c0951f 0x114c4c882750b06 0x1ee4060888f02da) (w 0x182c508810f0012 0x1ffc2cf8233044a 0x18145ab460b853a 0x29416481410e6e)))))) (q (q (q (q (q (w 0x21040a48271151e 0x182c17f80eb053a 0xb26420814905fe 0x21142758b5d14e9) (w 0x10bc30c872d0b12 0xeb41d483b1085a 0x1de42e6875b0f76 0x182e35f859f0b42)) (q (w 0x294035880d0da5 0x1cf408e80ef0286 0xbfc30587790f76 0x1afc14e88410292) (w 0x56c07682c901ae 0x6dc28b40d78202 0x3be50086d281db 0x5b206bc0d70e05))) (q (q (w 0x74441f4101944a 0x101c1d1411d8b42 0x1de43af87f90c4a 0x145e079884e8593) (w 0x35a305c5a10f99 0x139c26840d782c2 0x49c08f82d08f73 0xff454947cd8b42)) (q (w 0xfdc1ab8456901b 0x1a52422c5850b06 0x1a62427c5bd133e 0x5122dec5bd0cfe) (w 0x2646056867f80d6 0x11924cfc1751155 0x5b2202c63d080a 0x1da42924a259092)))) (q (q (q (w 0x1ece0b987b28ed3 0xdf40318b1b0f89 0x119423389c507c6 0x1d6c3f083490eda) (w 0x21e434485cd0b36 0x28fa547c0f3090e 0xf141f1837d00ce 0x1db42328467138a)) (q (w 0x166c3ad87e10692 0x3cc24386890b9a 0x2ec2df85d2878b 0x174e109816c8177) (w 0x1c9639283c50d6d 0x1d6c3bc840510f1 0x145e2438516880b 0x21e4318845f0815))) (q (q (w 0x71a22fc7790eb6 0x28fe2d082cf0c16 0xe8a2f6c06b0bd9 0x125c17c4b4b80d6) (w 0x2d5639684978762 0x1e4c0a4820d09aa 0x1d40724b578b3e 0x12745088b5680eb)) (q (w 0x1c3a5abc15b1082 0x35c5ab8b5f8936 0x2d8620080a296af 0x2d8e0758b1f130d) (w 0x1bdc3578a8f0dad 0x2d8e0358b6316cb 0x1c4a5aec5a116b9 0xbe25b3c6b901e6))))) (q (q (q (q (w 0x2d9c0a14b4f969e 0x261c39b8b4f041a 0x1c3c24d8b6316ba 0x261e0a4874b0da6) (w 0x191410682f90df9 0x1ac35789c50e6e 0x126c50889870dee 0x1d2c36981490e1e)) (q (w 0x2d5c13c815b1082 0x25c446498781ae 0x2d5e0898005017e 0x4045ab896d02d9) (w 0x2d5427584e909be 0x167c3c9858509aa 0x2c82080c44f0b42 0x284408084e98546))) (q (q (w 0x56c5af8841093a 0x40606b8149130e 0x1afc14087411389 0x1ac39887170dc6) (w 0x2104387849b16ca 0x35c0a4810102b6 0x1812080c74b0da6 0x2c744e245d78bae)) (q (w 0x16842eb83128e83 0x122c24486188baf 0x122e1408b0c8913 0x109a06bc0d70e1d) (w 0x62c46c84c707be 0x6645b080e5004a 0x1e4c119858504ea 0x126c532844f018a)))) (q (q (q (w 0xa743ff815b01ae 0x9d23c9c1010b3e 0x5bc0f748d99396 0x29a441d85d1034a) (w 0x29922e8c5a10466 0x31411985d104f2 0x18140758b1e8ba3 0x9e4147830f0bf2)) (q (w 0x8cc2e88a6505b2 0x1afc1e2872e8ba3 0x1f9c03585d10e2e 0x1b1436981490936) (w 0x56c08080d70f26 0x20ec3d489c68ba3 0xf144e286ff0bba 0x1744357806b0dee))) (q (q (w 0x35c24d80c502b6 0x1b1436987930fce 0x101206bc1490202 0x3fc43c410181fe) (w 0x174605c8a00880b 0x1fe42cd80a511b1 0x1e4e06b86f28bf3 0x1eec0a180f10d7d)) (q (w 0x5240ad806b0ef2 0x1e4c06b83010da6 0x1e4e0bd8a3681af 0xa9246cc7bb1375) (w 0xa9646c8143056e 0x35a4b6c73d00d6 0x2e436c40d79082 0xdf423349878e0a))))))))) (q (q (q (q (q (q (q (q (w 0x1a242e687e1138f 0x16843b949cb890a 0x2c360da82d28ee7 0x252a58eca75114d) (w 0x14089494b8b42 0xf143854b1f8006 0x28a358c7050d62 0x236c07380df07f6)) (q (w 0x2a12382c0250182 0x1684447816d03a2 0x754097470b9296 0x223e2d082ed05a6) (w 0x2c362d082ed1619 0x1cdc3d486050ee5 0x16c417f89710bba 0x42c03586e302aa))) (q (q (w 0x1742590c6d30e1e 0x1b8c0aa85b105fe 0x2c8424e45d18da6 0x1c2c58680089643) (w 0x1c2e3ff894b02da 0x1ac0aa85b10bad 0x1b4c085870b04f2 0x42c4a585f705fe)) (q (w 0x1ac2d885f88baf 0x175c14c815505fe 0x175e24e8b210da6 0x5b22e8c5d10e1d) (w 0x23640a145f7849e 0x1c2e0aa82ff01d6 0x5b40cf899312a1 0x23662cf829d036a)))) (q (q (q (w 0x236416981d905ed 0x8cc3ff85a10012 0x1c1438585ed044a 0x55417f829d00d6) (w 0x17442eb86d301ae 0x35c0aa85d481af 0x55408b85d70ba2 0x35e38785d701ae)) (q (w 0x45e00180050231 0x37a2e8c0ff0da9 0x1b4439345d5813a 0x16c417f82a48baf) (w 0x25b436942a582aa 0x1bcc0aa85b105fe 0x3ac3b940d781ae 0x1eec30687b50286))) (q (q (w 0x16c417f89bb0b36 0x17b6369806b02aa 0x2552368c49b0e2d 0xbfc24547058532) (w 0x1ac152448b8b62 0x2c8c24d86e90da6 0xa9624d86e90b62 0x26ec3dd8b410de5)) (q (w 0x35c2f682a502aa 0xbfc39e40d78da6 0x8a453242a58b62 0x24c42fc45ed851e) (w 0x16c403582ff0b36 0xa6614c89068e17 0x2ca44d380b310f1 0x236c004477380ce))))) (q (q (q (q (w 0x12cc55048d98c16 0x24c65498584920f 0x22724a5c1950999 0x16844db489d843e) (w 0x25b61c9807a92ab 0x16124c9c16f03d1 0x26de15189a78ab6 0x1af24ddc22d05a1)) (q (w 0xbf43044aa1968e 0x144632e85108c13 0x77e17981df0261 0x16842a38b2b0a91) (w 0x7860f085028cbb 0x13be194894309dd 0x1c0a281c06b03dd 0xef430840d781ae))) (q (q (w 0x17144e58618877b 0x18c033813d027e 0x102c1dd840c9287 0x186426c85548777) (w 0x1dcc2e284830ce6 0xeec09e80b30eb6 0x19e421a806700c6 0x18e345862f0eae)) (q (w 0x1d6c251813b138d 0x19143f08063090a 0x18e21a87570d12 0xb02033c14f0d5d) (w 0x7440b642c18356 0x5b2251c19f0777 0x1ac0f544d985ce 0x19ce0cf816c8aab)))) (q (q (q (w 0x1acc035814f157d 0x53c54747738dd2 0x2e40a78878938f 0x2c860c984cc951f) (w 0x38a591c187149d 0x35a594c41f0822 0xee430d4b2b842a 0x2d564e28772968f)) (q (w 0x1bca5abc5ad0e59 0x243c3fa4b5d8f02 0x17743d4878296c3 0x1ac48782c896c7) (w 0x27ec54742c996ae 0xb241d886df0d72 0x1c3c2cf8b1316ae 0x167c18e81d90ec6))) (q (q (w 0x2cac06b87c70da6 0x1b8c44e872e8593 0x271c35649fb81fe 0x1eec3b989fb0daa) (w 0x95c594854b0ef2 0x168458982590496 0x2d5c2cf831d05b2 0x76416487630936)) (q (w 0x1f1c369859f063a 0x21b212bcb2b01ae 0x2d5435642c9829e 0x35c0b08256938f) (w 0x27ee14f8a3a84af 0x2a0212bc0d704ae 0x35c2cf8a8f9386 0x83c06b89fb04ae)))))) (q (q (q (q (q (w 0x2d84369425781ae 0x92c0b78271014a 0x167c0b68b13167e 0x76406b8257052a) (w 0x1b9e58386e693f7 0xa542cf89fb1501 0x2212bc0d704ae 0x83c12b49fb86e6)) (q (w 0x182c08940d781ae 0x54c34c425785a2 0x2574458460b82aa 0x2b422f48b18b3e) (w 0x53c349445f886e 0x1b9c57f495d82a6 0x2c1e197871a8dcf 0x1cc2595c4430de1))) (q (q (w 0x2d863548b558886 0x271a5b2c28d1685 0x28443ad49c780d6 0x2cae595869696d3) (w 0x2dae0f280d716c1 0x1c525b6c9910d51 0x1b9a5b7c69b0936 0x2842373c7730936)) (q (w 0x1db43734b5f96be 0x1b9e5af84a50c96 0x17840f280d716d9 0x1ac2fc46e78dce) (w 0x2d7e17c872c8bf3 0x2db6325876d1681 0x2d9418e81490bf1 0x1c3a2fcc20f0b3e)))) (q (q (q (w 0xde25b8c6a9086e 0x23c28e847d14aa 0x211419283ef000e 0x106422b849d019a) (w 0x160c2628b0509ca 0x9c445388db11be 0x5ac1258259167e 0x5b21bcc5a10b3e)) (q (w 0x35c1bc847d83b2 0x1b9a1bcc5f903ca 0x1b9e0f280d716de 0x1b9c4f58b6b0949) (w 0x17e417786e78eba 0x5b417886e6908b 0x17e41bc88450dcf 0x1b9a1bcc5f91386))) (q (q (w 0xde4146829709b2 0x26f44ae43798bf2 0x17e40f280d706f2 0x24ac5514379841e) (w 0xa4c0b48193033e 0x19145b084a489b3 0x1cfa373c7370bf3 0x1cfe25284a70762)) (q (w 0xc241bc48458eba 0x18dc51443798e06 0xffc05048db8286 0x25ca1ffc12f026a) (w 0x54c50049738b6a 0x28024e1c309015a 0x12cc3ba49eb8612 0xb9c5684775932a))))) (q (q (q (q (w 0x2dae54388a695a3 0x11ec23f854511dd 0x16345214b6f8b1a 0x1e3413689d896e7) (w 0xf4c2598a4f1206 0x10ac01089d48f1b 0x1d4c39f4b7584ea 0x11d407584810282)) (q (w 0x2dde2c68b6f0ea7 0x3245bb837311a1 0x1e344538b75014a 0x1d4e3a9847e96ef) (w 0x1ec0af83f70931 0xfe442f83590e8a 0x11341b780470082 0x29426480090ea6))) (q (q (w 0x2a6c137854f0a96 0x23b42c6830904e2 0x106185837907a6 0x217c2408acb0e7d) (w 0x1634184875306de 0x8d41e988ed0012 0xd664d68876808f 0x9d4575842b0992)) (q (w 0xde40208047014a 0x16342da83d30616 0x1e3c19188ca8083 0xfec02c8138808f) (w 0x44419c84590922 0x2bac413842b13aa 0x11c2a5816d04d6 0x217a023c58d07a6)))) (q (q (q (w 0x4463c7832507fa 0xce6185837914a1 0x1d4a1fcc3d316ed 0x32446888470096) (w 0x2dd43a2c877014a 0xfe402084b5114e 0xce438785b507a6 0xc2c1bc81e516e6)) (q (w 0x270c0a980d10612 0xde452143f98b1a 0x1d7a465c58d0616 0x1c2434d8aeb8762) (w 0xc543c680468e13 0xa5c1468a510636 0x12c3248458808f 0x10ac2128009066e))) (q (q (w 0x8d413588ed104e 0x4442a3854b096a 0x232c38483d3008e 0xc2c1bc83f9052e) (w 0x270c0a980d10612 0x270c38740478b1a 0x234455a8a588223 0x23b425988ad04ea)) (q (w 0xa4c0b3858d02f6 0x27ec3a9428d87a6 0x2dd405280c9018e 0x16344ca85b5051a) (w 0x153a146c3d30526 0x10425a8b750e8a 0xf4c14683390b6a 0x11c14982110222))))))) (q (q (q (q (q (q (w 0x344184830b06f2 0x290a020c58d02a6 0x57c09c40478b16 0x271c5b687728223) (w 0xc2c1bc85a2851b 0x19144418730862b 0x1c5a18dca110e6e 0x5bc3fa433996ba)) (q (w 0x9c413780a507f3 0x1c261148b428c93 0xc5418c81530c92 0x79438488a68e8b) (w 0x150c4b088de8e13 0x13142a645378a6e 0x15dc26547538b06 0x131c51947738846))) (q (q (w 0x1d4c29a87730836 0x14dc2ce827115ae 0x9b420d84d28a6b 0x9d4263842a8ee7) (w 0x14e446f85830ee6 0x167429b85350a82 0x14de0a986488a6b 0x14e61368215149d)) (q (w 0x44617880550221 0x284418d828d0e7d 0xfdc0b6820b0222 0x2419b845907f6) (w 0x23b429c842b084a 0x8a411a85410a86 0x34418485350a6e 0x54c4e180410e1e)))) (q (q (q (w 0x2d943a2830b06f2 0x1cb2020cb650e12 0x83c02041118762 0x1bcc07f87168083) (w 0x2cac16489f6851b 0xc6e1c684928593 0x14d60b48a6b1159 0x21bc2da877514e5)) (q (w 0x2229bcad1148e 0x13240c2842b07ae 0x5b4571884d1076 0x1c3c2da89db096a) (w 0x163c29b8a6310de 0x16d443744c98466 0x298c264829314da 0x1042c782330a6e))) (q (q (w 0x270c185837903ca 0x2940a989ea8083 0x14de184867e8993 0x10aa29cc1110951) (w 0x131c387844710d2 0x93c1138a5711be 0x168c14b827104ea 0x264215870e844f)) (q (w 0x89c551823d098e 0x9c413a82151666 0x295c5514227852e 0x1e41cb4541852e) (w 0x5ac125851912e6 0x24d411e800900a6 0x10a404c847308da 0x165c14b82710856))))) (q (q (q (q (w 0x61426385a30e1e 0x89c2a082151666 0xde414b827104ea 0x2d5429c40538616) (w 0x132402983090eba 0x85402081531386 0x19ec26b857080a7 0x6ac39440798d16)) (q (w 0x1e439642278de6 0x11b605289ea80f3 0x54c239c75d0a71 0x16d439884430993) (w 0x14e18480530b6e 0x11ca264c3090991 0x5a43c944d78612 0xa5c1058b1c8a73))) (q (q (w 0x150e0528a008a83 0x15c603583b10ea9 0x12922cbc22514c5 0x85426446499596) (w 0xb9451180088993 0x2233dc2250ffa 0xd5c49d467f9096 0x89455184f10646)) (q (w 0x1842384c297114e 0xe941d1837d0076 0x2a40a184290652 0x280403580a5014e) (w 0x110421e842d02a6 0x1eec31280d10d36 0xde444b40a98ef2 0x131c47d437d8616)))) (q (q (q (w 0x29d40b68ad70abe 0x16d414b85851466 0xdf42ca870f0412 0x2d84216830b06f2) (w 0x1324029804101a2 0x16d4384437d9386 0x8541be80a90abf 0xc24185837903ca)) (q (w 0x14e26480530082 0xdf6216898f16c1 0xfcc2168a350e1d 0x16d451985850ac6) (w 0x5a4216830b06f2 0x70428542938526 0xdf414980a88ac7 0xde402084c900a6))) (q (q (w 0x270c06883090616 0x14e3ab88048083 0x2daa054c7850dd1 0x16442d140d1841e) (w 0xdf610885408527 0x25ca264c0410d51 0x2c4c588454182c2 0x26ca384c5b50d37)) (q (w 0x9c43a980bd14a2 0x2524114855b167e 0x76417a47458bda 0x13242a087090e8a) (w 0x150618583790b6a 0x1d1600f841b1085 0x2b5c2c1853d099e 0x5ec4c784e704ea)))))) (q (q (q (q (q (w 0xbbc4ae47538b6a 0x1d4c2a0475582da 0xc244de8b688a83 0x11ca3a9c4c91502) (w 0xc243a9858d1486 0x1d4e107830b06f2 0xc740ec820f0ea9 0x1a6c18e47558292)) (q (w 0x6ac4c9475d8292 0xbd435b86ad167e 0x83c3ae47738612 0xc740ec87550ee6) (w 0x26543a98149029e 0x22ea3a9c30b06f2 0x14740b683210bda 0x2451082090966))) (q (q (w 0x2bcc3b585b70966 0x1d7623682708eab 0x6ac114899304dd 0x824379872902da) (w 0x1d4c26483090eaa 0x218a2a0c20f0a82 0x3cc3744753937a 0x2c4c0b6476b8d5a)) (q (w 0xbd4125875c8ee7 0x58418e81d90ee6 0x243a17ac0410d52 0xbd40a4831d0d36) (w 0x150429c80410d52 0x1a6e384886285eb 0x1cc0758b5301bd 0x1cc2384c1390266)))) (q (q (q (w 0x2cdc06f475d8b6a 0x215a3c2c05100e6 0x1204314478d817a 0x27439687850272) (w 0x1aa40ae89bd15e6 0xbd42db83090082 0x8240b685410a72 0x135a2a0c5410a72)) (q (w 0x150448782f50b6e 0x241c062827485eb 0x16d4579875502f6 0x16d434d44d7932a) (w 0x135c29c87310a83 0x8f23aac30b06f2 0x29940718ae9013a 0x10d43aa4785818a))) (q (q (w 0x14e43a987850e1e 0xc2c1bc815d09ae 0x76458b44d7885a 0x16143aac16112e6) (w 0x132426b842d0b6a 0xfd4051479385ea 0x314532842501c6 0x1c3c21a87308feb)) (q (w 0x584402c7f50ffb 0xde426484d70f26 0x135e17a842d0616 0x161435485410ea9) (w 0x10b402085b5131e 0x2c4c3b1454185ea 0x17b40b647558412 0x1cc421a870f0f27))))) (q (q (q (q (w 0x3143fe48438412 0x58421688430e0a 0x215e21a870e9087 0x150417a88430991) (w 0x5bc2eb81e89087 0x1e143878a4f086a 0x14e40f2842d0ea6 0x58440281610972)) (q (w 0x135c2a088430d52 0xde417a842d042a 0x7a602083090616 0x2a8c2da819f0d35) (w 0x27a217ac5b51626 0x109413a80210132 0x135e0628a650852 0x10a413a80210315))) (q (q (w 0x1cc421a870f018a 0x8a40b64541885a 0x794104820f114e 0x292451b469b83d2) (w 0x1ed42aa4753914e 0x149c3c2c59b034a 0x229c3a9824b063a 0x58434d84b7041e)) (q (w 0x7a418481e50992 0x10d426b870e900b 0x221438444d7885a 0x1e0c09d889e8e13) (w 0x89c379859b0f6a 0x1cc426b87090e52 0x1d4c10c82ef013a 0xc2c1bc81e5114e)))) (q (q (q (w 0x28da17ac2f502ba 0xc2417a81690326 0x1a6c26481e9100a 0x19142a08a4085eb) (w 0x854396890f0eae 0x229c3a9824b12e6 0x1a6c17a8161041e 0xc2c1bc81e50992)) (q (w 0x1aa20f4c1e90612 0x7a602081e9052a 0xbd643688610d65 0x2a3a26bcae302d9) (w 0x10b44c781e9052a 0x854398830908e6 0x21ba239c75d0992 0x15060f4830b06f2))) (q (q (w 0x7941be84d90abd 0x11cc2a0873103d2 0xba44b9437d8eba 0x11ce0a4895d0d4e) (w 0xb9417384d902d9 0x19fa26cc5b512e6 0xba44488af3150e 0xa543ff84d90d7a)) (q (w 0x53c239829501a2 0x1040f2837d0292 0x5843fa404183d2 0x1d6c21684350d62) (w 0xde4020886f0612 0x22442ca8a110616 0xc540f484c9052a 0x298c26b800881a3)))))))) (q (q (q (q (q (q (q (w 0xc5611987750a6a 0x13321bec91d0011 0x2d0a239c17b033e 0x12e423981e50b2e) (w 0xa543ff82e906fa 0x1ffc33d8b4286fb 0x3442ce829515e6 0x2a7a068c1e90992)) (q (w 0x7a4068816708da 0x22068c4c9052a 0xa545b544d78382 0x7940f484c9041e) (w 0xc5453940d181a2 0xa542c78a890ffe 0x1674579837c862b 0x53c35f82951122))) (q (q (w 0xde40208567062a 0x132406881e50616 0x2dac0f4404183d2 0xa54020820f03ca) (w 0x68c01740418992 0x3460f18ad4805f 0x29ea0f1c49b14f9 0x163c57241e98b1a)) (q (w 0xc561758af4852b 0x2c321bec5b31609 0xc0c15e44c9820e 0xafe18182be857b) (w 0x1e0a15dc3030575 0x163c32344d98606 0x15062c789648a6b 0x3b22afc58d1549)))) (q (q (q (w 0x139c45840ed8b26 0x191e1488a568b2f 0x21ea33dc0911425 0x5a4554467f8b2a) (w 0x1ace1128aae8d37 0x2afa35ec58f0e0d 0xc143d947078606 0x1d4e181889e8e13)) (q (w 0x2b82284c5930a11 0x16c45a742fb85f6 0x17ce18185f28ebb 0x1dd6259858b0a8d) (w 0x209a34dc5b50d35 0x16a444047838b1a 0x18ce18186328b53 0x264224bc5ad092d))) (q (q (w 0xc0c16047b38612 0xbee2d582fa8583 0x1d722d5c3091599 0x53c28b475d85fa) (w 0x1fd61818b628a2f 0x24a21e2c14f0789 0x282c1ee83f1064a 0x209e0eb816c900b)) (q (w 0xb4a337c4ad0cdd 0x22421c2e90216 0x80c36948638462 0x293a436c04110d3) (w 0x104369487b8302 0xf4c2c684749103 0x227e21688f69123 0xca429988290981))))) (q (q (q (q (w 0x20a621284290772 0x1fd603587f51681 0x22453c2311535 0x6ec00448ad811e) (w 0x22ee25688289163 0x1e2465c2351535 0x31c3e948df96c2 0x23b61d889fe8fa7)) (q (w 0x1aa247bc86d0d89 0x237e38188df0516 0x1ace25a86b313b5 0x21fe119858f10fe) (w 0x23ee11988371075 0x20e2483c86d0e85 0x237a494c231018e 0x1b9246fc90710da))) (q (q (w 0x251249dc30305fe 0x1ebe05e87ff0f5e 0x241c381815515d5 0x22ea4b0c72d10da) (w 0x215c39488bb818a 0x16e44ab87210e5e 0x1a24335842d10da 0x1c0a335c68b0ca2)) (q (w 0x19ac4b0496582aa 0x16e443788df120e 0xb7439e466b90da 0x1d3c1f685e502ca) (w 0xa1c1d983b50e42 0x1e4561875b0512 0x24ec38186f302aa 0x1e6396886d0cd6)))) (q (q (q (w 0x59613b8099125d 0x1a2c32887f30e41 0x5940b784290652 0x1c3c062842d084a) (w 0x1e446f893b086a 0x596396866b10da 0x1de431283b1140d 0xca44ca87290e2e)) (q (w 0x31421283d30852 0x10b421a870f1276 0x237c335816500f2 0x1e6396886d0b72) (w 0x1aba0b2c8371289 0x1a921d9c14f0f46 0xed6349869d078a 0x1ad438883c50e39))) (q (q (w 0xfb643182d0878b 0x26e04d815b01bd 0x10b421a84250e1d 0x29406282c88bcb) (w 0x2cac43087148593 0x2bc2335c0a5018a 0x8c416b4711837e 0x554033471d837a)) (q (w 0x1d3e0aa86f880cf 0x136a1d9c1550765 0x1a14142805305ba 0xa163ab86050516) (w 0x136e0ad802b00f5 0x20f203cc0790e61 0x93409b46858b1e 0x8d41ec89c8906f)))))) (q (q (q (q (q (w 0x1d6c44f8464907b 0x21e405287790c7a 0x1536569854c913f 0x293246fc401026d) (w 0xfbe1ef832307de 0xb5c169846f05c5 0x26aa171c5930382 0x1bd4357843501e6)) (q (w 0x1d6a237c2ff0dfe 0x18424a2ca1110ae 0x262c05b80b3065a 0x1cbc390870f1312) (w 0xc43ad8483090a 0x215c17f87790c62 0x1c5c43f886d0e06 0xed445d86ba865b))) (q (q (w 0x227c216844301e6 0x19443368a110eb6 0x1b4c34583c50e4a 0x1a621dac86d0d8a) (w 0x194c3368829018a 0x18ec31c842d0886 0x3cc1b284670b32 0x1abc37d84ad090e)) (q (w 0xb8c17f86f90dfe 0x22ec35b43c5896e 0x3cc34986b50d76 0x1d6c44f842d0886) (w 0x1a2c328866d1422 0x21b425b82e3078a 0x1442079c32d00f2 0x13e427e85e30352)))) (q (q (q (w 0x147c25683650b52 0x1a2432c87790f36 0x1214394872f0e42 0x1b14369875b0906) (w 0x11b441441a990da 0x1a2c3368651095a 0x4da171c729085a 0xf7c1fa82ed07e2)) (q (w 0x20e4212870514ea 0xf1602880c502b6 0x1cea243c0070d4a 0x110c24382e3078a) (w 0x1b1436981a9085a 0xcb4003807910da 0x81c03c40f381e6 0x255a079c0f30353))) (q (q (w 0x3cc25b81c10a4e 0x592079c71710fe 0x24a400441658462 0xd142a9822085c7) (w 0x102403e89410a66 0x1c8400484ad077e 0x1214394870f0e5e 0x18c43ad8ac30906)) (q (w 0x215c345866d0ef2 0xb8c110c2b504be 0x1cf2196c0f311ee 0x1c0c1f6834585b2) (w 0x3cc47b832d0b26 0x1c74004432d90da 0x241c11043c58b26 0x886079832d078a))))) (q (q (q (q (w 0x9e4196c8e90e05 0x241c1108009114e 0x1aca110c0f310da 0x8cc2c782d7037a) (w 0x1ebc22f86a8890f 0xb8c36280090e1e 0x3cc4368221090e 0x292c4c540f38e2e)) (q (w 0x11842f942218e5e 0x13ec27e865f039e 0x1c841438289095a 0x1cbc19687290e06) (w 0x1a2432c86f3044e 0x3ba0e7c75b090a 0x10d411040ef814a 0x2752110c7790c62))) (q (q (w 0x1c077828787de 0xa1e335828681df 0x1ca2031c0630671 0x2044a142898582) (w 0x1eec1448339080a 0xa262cd85cf0ef2 0xb063bc87bb1681 0x1bcc43683010da6)) (q (w 0x6fc29340f381e6 0x1e410380f2865b 0x18e031872081e7 0x8d430a854d12f1) (w 0x1c5a1f7c0091196 0x1c4f940f381e6 0x26741f6445f809a 0x294c1e282e289f7)))) (q (q (q (w 0x149e43687028a23 0x18c43878a4b0811 0x120423c83b90ef2 0x241c2ca854d8eb6) (w 0x117c169455381e6 0x1ca21f6c59507da 0x864390872f166a 0x11ec1dc804d05ae)) (q (w 0x1a2c240866d08f2 0x3cc2ca82e30eb6 0x13ea22fc9070aa6 0x1654483845f068a) (w 0x255a1a2c52701e6 0x3cc2a983450a22 0x1ca445d8b60868b 0x19b442b87210e5e))) (q (q (w 0x21b4362868b0ca2 0x1e41038345085a 0xb8c5298a6e88bf 0x3cc1a2845f10ae) (w 0xf140de8af0868b 0x165425b845f068a 0x150c4f4434581e6 0x89c59e8728878b)) (q (w 0x11ec1af87210e5e 0xc04369875b0902 0x117e079886d068a 0x27ea27dc3010a99) (w 0x221423c847b07aa 0xd14180845f09f6 0x12f21eac86d01e6 0x3144a084290ad2))))))) (q (q (q (q (q (q (w 0x1cbc39486a9095a 0x10b423f83b90e42 0x1ca222fc68b0ca2 0x1c8439782271042) (w 0x196422f84bd86be 0x10d438784430d12 0x1f4c4fd847e88bf 0x13ee21684350e1e)) (q (w 0x17341d384db0d51 0xfc2408499064e 0x222c285847b102a 0x241b986410886) (w 0x1f4c22f84fb079a 0xf5421684350e1e 0xd1418086d3096e 0xf36436807901e6))) (q (q (w 0x1b4c23b86150789 0x196425e875b0902 0x3cc1e685910d12 0x21b41a283010da6) (w 0x27a40628b60878b 0x10b421a870f0fa6 0xd161a280f3078a 0xd121e2c099115d)) (q (w 0x1c421a2c079040e 0xd4407243cd8b22 0x21fc004434d869a 0x110e525870e87ab) (w 0x10d43bc86310812 0xf540d483010e1e 0x11e41dc83d907a6 0x3cc1a2858d10da)))) (q (q (q (w 0xf6447082948353 0x163411983d505a2 0x12d424788768813 0xf4c21284fb0592) (w 0x10b421a87bb0e1e 0x10242c6875b0ef2 0x6a424080f3068a 0x3cc204893a8593)) (q (w 0xd140d482c910da 0x13b4016835c81e7 0x1ac45a98424805b 0x1b4c3ad842d086a) (w 0x21b408386c51422 0x1b145b441a981d6 0x2512164c0090206 0x198c3d186f505fa))) (q (q (w 0x21b417182c9086a 0xed438b42c981e6 0x1c08381a907c2 0x1c3a0d4c0f30592) (w 0xb2621a85e50cd6 0xa1a0e7c1cf0e2d 0x10d4164870f012e 0x1b4c3bc87bb039e)) (q (w 0x147c43681a90602 0x1bda0d4c0f300f2 0x6a20e7c2ff08de 0x73a0d4c079040e) (w 0x29c20e7c0090206 0x89c2f94287821a 0xb2637987030fe2 0xb241a2c2070da5))))) (q (q (q (q (w 0x1cf21aec0eb0212 0x41437987030fe2 0xd741dac93b0012 0x1e443681a9050e) (w 0x283c17141a981e6 0x2da2143c593101e 0x164c40780090206 0xa1c0e78857096e)) (q (w 0x6a42c9880f10da 0x220e7c0f3096e 0x164c40781cf021a 0x73e0d484b701e6) (w 0x297c38782210e2d 0x297c0774221839e 0x1e41038221039e 0x23c4ea822081df))) (q (q (w 0x3cc0778009012e 0x164440783b481df 0x6a40e780ef096e 0x21aa077c0f310da) (w 0x14d404b80090092 0x3cc119858f10a6 0x18a0d4c4b501de 0x1c5c2cd876d0a56)) (q (w 0x81c38783010da6 0x6a4077807910da 0x4e406e8272839f 0x8640ad888700f6) (w 0x1d4c3548b5305b2 0x12042418285057e 0x10c3798721044e 0x1c0c2e783a7007a)))) (q (q (q (w 0x272c004875b0592 0xc04075859b0ebe 0x1c5c43680f30da6 0xa2437940dd8352) (w 0x1b4c38b886d0602 0x37421f843b0352 0x37400383ee81bb 0x81c0e784b501de)) (q (w 0x29c407940dd80f2 0xd7400441a981ba 0x21b407980dd0352 0x25c2a741a980f2) (w 0x16340d481cf812a 0x3cc07784b501ba 0x5a4491896681bb 0x41c425880105ee))) (q (q (w 0x255c004804b0092 0x18a0d4c58b0466 0x1c3c38b859b0eda 0x21b40d483010da6) (w 0x3bc06e852b01e6 0x8863b2856e80c7 0x59443683010bca 0x25c2a58551011e)) (q (w 0x18c04a80dd0b16 0x6a2031c0ef01e6 0xb0437941659252 0x59418086d30e2e) (w 0x3cc07780dd00c6 0x1244cd406390da 0xddc28341658096 0xc940b685150366)))))) (q (q (q (q (q (w 0x152c12a878f02ea 0x23c04b827104ee 0x26540b28009012a 0x162c03c80f300c6) (w 0x2482031c0ef01ba 0x18bc24084750886 0x1c3c21a868b0eb6 0xa161fb88a084e7)) (q (w 0xf4c23a84990646 0x424283851304e6 0xc04004804b0092 0x1e4079886d0352) (w 0x18c07780dd0b16 0x17942a882208353 0x25c086893b0a96 0x21b40d48095011e))) (q (q (w 0x3bc06e858b01e6 0x5d4584406380c6 0x152c138827704aa 0x2404a808f012e) (w 0x162c031899502ca 0x1e407980ef01ba 0x18c436896480c7 0x376340849280c7)) (q (w 0x2a22077c3c30779 0x66c36040f38d7a 0x84214416583ea 0x8860dd82d68353) (w 0x8d4139c3d70a9d 0x1c08789f2846b 0xa261b78474850f 0x11ea160c0c713ad)))) (q (q (q (w 0x217a164c36f021e 0x22cc29c42898512 0x21dc41588ee8603 0x11321aec58b0d02) (w 0x20bc2a4436f93ce 0x22e21dac5851092 0x137c59043bd89be 0x16f436b43c39582)) (q (w 0x1ca4514871687c3 0xdd61c3837487df 0x10a2204c7e107dd 0x1192221c01b002e) (w 0x55437d445f81fe 0x11de0aa86f688df 0x1db4247cb410689 0xd940aa88c50c7e))) (q (q (w 0x85439487170e06 0x2c9a25ec58b0902 0xd944bb44db85de 0x1ca438b8b5709f7) (w 0x162c2408303097a 0x144607c83c8897b 0x12f62c784bd0de5 0x52e357814b0d31)) (q (w 0x1a8228fc1510d25 0x1aa20acc6fb02b2 0x5543ad4527889e 0xc8419184928a73) (w 0x15365a388a08a87 0x3722a9c1730f61 0x37648a84b30722 0x1b4a2b4c3991189))))) (q (q (q (q (w 0x239422f459980d6 0x146c45e831a88bf 0xe341c884f28637 0x178e1c384448b7b) (w 0x82c18b89a702d9 0x223218bc5b70422 0xce22f2c0050122 0x17343b687e10ad2)) (q (w 0xad4181859b0d12 0x13ac4a845698e2e 0x1c0c0aa85688be7 0x8542b4c4811082) (w 0x160426185468c2b 0x54c05585aa8c73 0x16d415388328c77 0x55445288c4854f))) (q (q (w 0xec40aa85cc8c7f 0x2d5c27d87288c83 0xc0c25e848101ba 0x117a27dc6150e2e) (w 0x150c4508b570772 0x1c5c181848109f6 0x1d54354445f8c2a 0x2d5c1d885cd02a6)) (q (w 0x15a422f859f092a 0xc0c24086150e5a 0x5360a6851e88bf 0x13ca27dc3b10e25) (w 0x54c35144f38b6e 0x85428fc75b0c52 0x12d45a388768ad3 0x120429c46158e52)))) (q (q (q (w 0x1c0c22f842d0606 0xc0c4bb465f9082 0x198e38b872906ca 0x37431484f30e59) (w 0x12f42408a310cc6 0x150c39a842d0606 0x117c1fb84930722 0x8545ab44f38cbe)) (q (w 0xc0c24085688cc7 0x13cc2278663085a 0x1a8222fc45f0cbe 0x186c3cd87271106) (w 0x1c543ad44f38ef2 0x197e31c84268ad3 0x1bf20abc1570d71 0x8cc361466b8efa))) (q (q (w 0x5340a546a58a6a 0x20ec0d488fa8297 0x6a617e8310829b 0x1ac635f88650e51) (w 0x154a2a6c54d0e51 0x154c36b46b380d6 0x1ad6184806b0df2 0x150c1fb851b08b1)) (q (w 0x1ade11686c08a37 0x263235ccae71435 0x117c37946bb9236 0xb4c35b82d08d7b) (w 0x186c21d85108d6f 0x1f84394873107de 0x173434483a9075a 0x21042f4852b0eb6)))))))))) (q (q (q (q (q (w 0x1e2c30b45118902 0x10fc1d483c88deb 0x17344f583e30106 0x1ca4398861b0eb6) (w 0x210429584810806 0xf2610386c50da6 0x10fe0c280c91075 0x29a44b1804915f1)) (q (w 0x124c1c6851a8dff 0xf2418d83f7089e 0x554372431b8e2e 0xc6e4b2831a8793) (w 0x1204376893b0c35 0x144620185108a37 0x121e24380f30f41 0xf5c24a851b0a22))) (q (q (w 0x117c3f388770772 0x12f418d84b50d02 0x286430d846e8a23 0x120428883c9090e) (w 0xee43f3849508be 0x12f4340887707ae 0x18521e4c31b096a 0x12041e486c50fce)) (q (w 0x12f418d84b50d02 0x1d6c216854c8793 0x1af44e08b3088df 0xc6e18d84b50792) (w 0x1c5a1e4c5b30be5 0x8b40b6431b8636 0x85418d4487947e 0x246c57c86ba8637)))) (q (q (q (w 0x2a340cf84f48a23 0x2bb228dc5110306 0x146c175854d85da 0x216c43b451b8de6) (w 0x16e42d1851b0d02 0x1bcc2dc886e8a37 0x1cb22f9c45f0636 0x1c0c305884f0eba)) (q (w 0x20ea35dc6d301ae 0xa540bd86c5883e 0xbac17688e102da 0x17cc35d843f0dfe) (w 0x1bcc2a1851b0902 0x12f422f84950636 0x17ce1d887228a37 0xaac382c02901d1))) (q (q (w 0x15362a685108e23 0x5b238ac5410c1e 0x6bc2be84e704ba 0xb3c19e87890246) (w 0x14ec2a2851105a2 0x139c54680088e3b 0xb5c0b681bb10ce 0x1c7409282eb05da)) (q (w 0x1c5438ec3d70a8a 0x1e2238ac6f30b46 0x15ec2a68725867a 0x168c38e85410e2a) (w 0x1b040fa454d8de6 0x109c268801709ce 0x1622360c33d0306 0x5b427387158336))))) (q (w 0x1504360851105da 0x56417c46c18b3e 0xa8c322865b0e46 0x6bc232816d0c6a) (w 0xb4416780eb034a 0x21242c28b490956 0x1b041dc85450a76 0xacc59f0902))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,27202970889757340920266758),(19,65289927187896921448718471),(22,596752388752168830615831494825),(23,128103306305670),(32,106115154051119),(35,1094507216374579393),(41,4722911475605067776056),(49,74961887318280646809354361),(51,12886179873),(58,7969822190694917390484),(60,9150666050929243381888),(68,8117414157133615882380),(77,6789108968389319221384),(81,116560246309013),(84,981886983817895994),(93,25993897478173524536410118),(104,16108069005),(107,14966702233),(110,9224466540772347060442),(118,1058458625931436205),(119,34759827421229969580310534),(121,9150679559526753427591),(122,12765561280206010277917),(128,38689020838453095155851296),(136,1966161),(138,119859250954395),(139,119859250946183),(142,1004408832326475930),(165,105563586494497),(166,4929195053208780138374133886337174),(171,1080949679992610849),(172,12555730018188176797197731631542841633180111121109049159163995),(178,6899915548466227757198),(198,126456052375686),(212,11806492703664571277344),(214,17531121683048928624328710),(228,8633913992245169733770),(231,1126033512673271955),(239,4462605538907061055616509398958228),(240,9224430507024706805930),(241,1094495120471548039),(244,1099011914909573335),(267,594274090083935937877033205900),(269,17833685210871661313736710),(270,136355885252797),(272,9224214307853374275723),(273,34456525915544701768908806),(275,128655343083563),(282,9224466535823470682259),(289,112443752355270242096283730),(291,1819518574713471015),(299,619037425300760848709645992082),(306,1417297),(313,9224466535823470641299),(322,69521425977623634031296712),(323,619043167846117597221368586379),(324,75566497802060897743159435),(326,14631256091),(329,140753260757211),(330,1099011913835569335),(332,1040432130579177622),(338,4362567712),(339,136903694753961),(344,633900260636220797006654996632),(349,1414163272303001642),(350,1414163272303001626),(351,1414163272302936090),(352,69521425968616432762773638),(356,75566055071195378763653259),(368,576508585958440982),(369,69521167570066619963097222),(378,10552519480646496944150),(380,193521630543904),(381,66524816007200),(384,8929264587446643253417),(394,1157527920719405203),(395,9187573055922455978145),(397,8966203115990731669719),(399,36271058496239748084465688),(406,1157554312018518155),(410,14462706768234112671750),(412,1288149352677900302),(418,1974318),(422,7416487435122425118868),(425,1153058407831904440),(428,9224489063168194846930),(430,74962367014719950027464904),(432,3357699280217485934598),(439,73450766923757856256327884),(442,128657693294795),(444,1004403330808021039),(446,1121530463808970936),(448,183624683593798),(455,131957301846188),(473,864793943195303969),(474,42540367084086113855779234119983480984),(477,12080996520),(478,9187564043226314383574),(481,9187564043226314096814),(482,116010826260627),(484,1121528812863414441),(486,1058470171944280203),(490,614091710215434752724690944134),(496,9150449851754151936057),(502,4908892835657731628581331590660230),(503,1558374128561127450),(508,91812375298070),(511,465519862336850895076083253388),(514,4722776344524556075030),(516,1878129702104432666),(543,8966158069546815512711),(545,999917878961627271),(546,137454725709997),(548,119311441690777),(550,1094495120471548102),(554,136354006221005),(559,1094496220117393467),(561,38689020838453646253965344),(565,77380440032896890051510454),(566,83021718216736),(567,38884584380627993751421133574113837088),(568,133602676686911),(569,127008761110697),(571,119859653066785),(574,12685050024),(579,601709589481236905828115906728),(580,224306613780509),(581,66524816048183),(582,3431499767861029175324),(583,1288161990686498848),(584,121510733349021),(586,14832844956),(587,62129387044896),(593,15637840043),(600,224308023312483),(606,138005018550490),(612,1004405532851937419),(619,1058448728246075526),(620,1360145915297783822),(621,9445854468161525776541),(622,36271648864101102147436584),(624,8892398125847945208020),(628,136901614207129),(631,13577844094016550699079),(633,5030616983587903749327548393701408),(637,131956025802833),(641,1360121175480811558),(642,1062978720112394410),(644,8855495625550381531290),(646,16107184193),(648,75566829690313692289409158),(651,4722776358818408538134),(653,614091710363206884592988119232),(655,8855121772898864005182),(656,106695894908255478787735566),(659,136903762042904),(666,1099011914909311159),(667,157233317150742),(668,576511335744413758),(672,1121529911972421813),(673,14832845001),(678,2787932111433828175212561316980990005197643834),(681,38689426536200734379425806),(682,166030416928810),(683,9224218816399394660499),(687,140753797603543),(689,9224430507025579335819),(692,614084151551104323383569399840),(693,111225898316026437010325561),(694,8191327264457341984921),(695,4722911482202137542712),(696,38689795588179647172706326),(698,9482720952853525373111),(703,12483739711),(715,9187519004481060266153),(716,1425423),(717,28992077886),(723,1657391190909968464),(724,193522167259168),(725,508957338582122518),(733,213856219643910),(734,77380403125890795985019080),(735,216055242899462),(736,213308745809960),(737,222652312666118),(738,224851335921670),(739,824254950284607626),(740,3449143),(741,3481969),(742,576511335207518240),(743,3547451),(744,837769592356388891),(745,16174710956),(746,55617266144289887205113992),(747,9150639005139001606187),(749,56826413423925238221193362),(751,576494839311581198),(752,19261292606),(753,1126029114291626157),(754,69521204589670402100715667),(755,8228094636420488282251),(756,12886392895),(757,157233853964302),(758,1094492919233421465),(759,316946806048744553038152515598),(760,4722645736286467702806),(761,131957099675729),(762,10588710351726105116694),(763,134702188298408),(764,15201234093015732813856),(765,3547447),(766,316932297389292601654840131610),(767,2580767),(768,1693419988129865753),(769,38688983926947801253593150),(772,38688024574639534548189198),(773,12886147105),(774,3547457),(775,999917878962176135),(776,3099395317538511470598),(777,1053937981860438171),(778,41543405507569916382108486362089611326),(779,75566497644411818020651146),(780,224306009833544),(781,4722848418613416312894),(782,826975986097646090927729082438),(784,3383631),(785,22482518078),(786,3514703),(788,62128581705790),(790,3383639),(791,3449175),(792,3514711),(793,11585037196439035723823),(794,3383643),(795,2842911),(796,5192915903819105695288299819253959),(797,508957339119116313),(798,3514715),(799,38689020838449247670509627),(800,576522880884940862),(801,9224425995178608017555),(803,9445854489602136907926),(804,38689020824928551371538454),(808,3449191),(809,3481959),(810,127008761258150),(811,3383659),(812,3416427),(813,3948044635120968810538),(814,73753441132048326315131060),(815,42540367084086113855801752119664066710),(817,1581185),(818,9224435015574619898060),(819,8966117539351138853014),(821,8855301932278463569979),(822,3449203),(823,284758551601751309691830812694),(825,15637840044),(827,4722659250934311747616),(829,6936818040514165268627),(830,4722645736836559159318),(831,8191340768108727459987),(832,1126033512673812693),(833,11806461178467313778713),(834,1094477526070542490),(835,1116994424628682904),(836,27918336062),(837,28186771518),(838,28455206974),(839,4722762847470307754006),(840,1126033512673747122),(845,1121529363625943209),(850,614091710215610409055291891886),(856,1558374124400377947),(857,4722830387719816208426),(858,69520318997290987234385962),(859,75566829690313692289499290),(860,67103352950441142543343768),(861,74962256257670671651684444),(862,1094496220117393594),(865,74962440756647601322213550),(866,73450471757835527735664806),(872,14967038042),(877,8486321992267675230262),(880,1116992769119141913),(883,10589548074588344909856),(890,619043470520150221466161463430),(895,75566829690313692826280070),(898,7969822195093433688212),(899,10552519480646496944142),(900,576517380843626510),(901,100609676402720),(902,15704219723),(904,9187451419146339950740),(906,1153058409375531177),(914,1044962121572802695),(921,1504264404861640778),(922,14832836817),(923,3383583),(924,2629919),(926,576496490592567328),(927,106394622792095409355063328),(928,32342160285462546079784974),(929,1572927),(930,14564253847),(931,1094503917638443206),(932,3383599),(933,105565331505215),(934,193519952724033),(935,126456722931745),(936,1035947773545725979),(937,576493191252230170),(938,140750441652377),(939,27717009470),(940,8966176068551625236614),(941,576511335744389152),(943,576509136184262688),(944,38689869460746876463071270),(945,12953485484),(947,9150666051479267770566),(948,576522881690370110),(949,981886983817609243),(950,3547423),(951,1058448728514674830),(952,11142297325370740170794),(953,9445602255036648497305),(954,1099011915513651410),(955,828762948495417479),(956,28723642430),(957,2482463),(959,1126002723126616218),(960,1288079525166710798),(961,1094495120403939478),(962,94016834617391),(963,124523824041323385426788384),(965,1094477525801844870),(966,828762948898070675),(967,136355885252793),(968,1044962122311065775),(969,8966085994359584784537),(970,103914385440826),(971,106115288629401),(972,11806492703664571375648),(973,3514721),(974,2892097),(975,3481935),(977,102814874558598),(978,9224466514930870689962),(979,1508739962177273870),(980,3481903),(981,1914063929647349774),(982,26599578080276728229601294),(985,1288077325338148889),(986,3547439),(987,1040432131183337622),(988,1121523314097201318),(989,3514655),(990,5192913426124863505728079415009431),(991,1116998273120755879),(992,12953485358),(993,12953395246),(994,213310893555784),(995,12215238719),(996,12953485487),(997,1126006022265520301),(998,8228243255208392794269),(999,1589804756476706830),(1000,3394597262068055244832),(1002,1245217),(1003,1062978718233223343),(1004,98416693690502),(1005,1094504467595583658),(1006,2892111),(1007,194069171585038),(1008,3416411),(1009,136904834941030),(1010,2744607),(1011,16644571265),(1012,121508719665298),(1013,1044962120432017583),(1014,1040432130981970062),(1015,8929260079443331440723),(1016,85766269542459),(1017,13208413754460270542886),(1018,481935191867514912),(1019,1035930179346415643),(1020,576494839311548430),(1021,16644964481),(1022,16644751449),(1023,842274297670213779),(1025,8486484158686758821927),(1026,5071201634622283518270374233129098),(1027,1126002723596443802),(1028,2596309380213084992759750101041178),(1029,58337054090517623562469515),(1030,1103503417291497651),(1031,1126029114626760843),(1032,91277847263391892178780174),(1033,1612380482732572742),(1034,1126029114626662539),(1035,96218408665131),(1036,1360165706708410410),(1037,7969930299079226622057),(1038,3481963),(1039,11585073225236054728730),(1041,93695551328666912121307183),(1042,1094495120404332698),(1043,130304208887976),(1046,1121529364297220297),(1048,77380440032895240448442568),(1049,1153058408301527209),(1050,1062978719843958971),(1051,66497856869826268782346380),(1053,1094477526070509718),(1054,1094498968963309715),(1055,9224241334398806737050),(1056,1572993),(1057,9224358431288592777373),(1058,74962255937879907695575072),(1059,8966135555399117086874),(1060,1153058410180837545),(1061,1157528470878044299),(1062,118209782145162),(1063,1116992773347090489),(1064,9224371956382669840538),(1065,1094498968359362743),(1066,124807925784691),(1068,4722780864068645797914),(1070,3357699280767241740306),(1071,75566497802060897743159500),(1072,1288079525166710806),(1073,842273747645841542),(1076,1581102),(1079,140753797628091),(1080,38689020838453646253621274),(1081,576494840318263322),(1082,11806425149669825052697),(1083,9224489063168194805970),(1084,576494839311581206),(1085,74962256293718160435437736),(1086,7453250304037310546059),(1088,106115154428032),(1092,4722830402015614976022),(1093,75566534713553545852207242),(1095,67404514305009850864844948),(1096,8966117539901095993546),(1097,6789122479188201341063),(1098,576509136654090295),(1099,137455665397953),(1100,137455665553630),(1101,56221766037669437796352171),(1102,4722884429816101527578),(1104,8486502191785355919560),(1105,414379548592291865),(1107,968376736571383955),(1108,1288077325875019802),(1109,100616656699542),(1110,85222285721734),(1112,842269349062525062),(1114,1121523315976364201),(1115,9224493566767821938869),(1119,7674566194725722882183),(1120,1080992019110232231),(1121,9224493566766748197045),(1122,1558296054712582203),(1123,75566534695549045162262733),(1124,8191340772507713495179),(1125,1094492919300546707),(1126,9224241334399142174874),(1127,851278747542053002),(1128,98416425255046),(1129,67103352950441142341681286),(1130,1121528814205984976),(1131,1040455773099180166),(1132,67404551261561588951695506),(1133,32342160285462546079760398),(1134,1094503917571063974),(1135,74054823978158554413744268),(1137,3210111812980367835146),(1139,1035945574924869696),(1140,576496490592534560),(1141,186368428949510),(1142,1504264404861640718),(1143,9224453029973129404618),(1144,1094503917638443174),(1145,10588976069602483372057),(1146,9187564043226314358984),(1148,999917328870269063),(1149,73450729886136376067539078),(1150,856730074052314645096034951194),(1151,1121523315976626377),(1152,936840542452547719),(1153,9150679564477508780242),(1154,1094504467595583690),(1156,15090940898555117887506),(1157,869298643475431581),(1158,6937411063155642406598053234081868),(1159,1277985),(1160,999917324843294791),(1161,1630361895557636173),(1163,8523395679932774531207),(1164,75566792792319196463841419),(1166,1058449279075721355),(1167,1540287703315832914),(1169,1126002723596443818),(1170,1058452027854921882),(1171,9224371956933029216331),(1173,1094477526137757862),(1174,8560329705972183711912),(1175,8929061901822569136274),(1176,633900563716334017194692632755),(1177,1540294300318351379),(1178,136903762043084),(1179,136903761952921),(1180,1121528814138802395),(1181,12886425663),(1182,1121523865061171353),(1183,75566792796825545340256426),(1187,1094498968963571893),(1188,9445854495651665469621),(1189,1044962122311082153),(1190,134706416558269),(1191,698128315147616278),(1193,9445854489054595702953),(1194,8670987650769452613770),(1195,140753260757179),(1196,981870491076845706),(1197,119311374540951),(1198,10470228001),(1199,9482720952855672873107),(1201,9224466514930870706330),(1202,1572897),(1204,12765561280206009982991),(1205,9224475521579966939290),(1206,8154397742012795306120),(1207,75566055066682432951656602),(1208,1288077325875019790),(1210,121510599155912),(1213,9224493566767822184658),(1214,9224493566767822201045),(1215,851282596369686674),(1216,9224471048768611328147),(1217,1089990971155439762),(1218,9445854489054595588249),(1219,981902378725490711),(1220,12618090910408166268950),(1221,12618090910408166268998),(1223,1121523315305357481),(1226,140753797734622),(1227,74962367014719950362837190),(1228,116009685147786),(1231,100617059377302),(1232,9224430485583491883162),(1233,1094503917571096746),(1234,224854087524358),(1236,1126002723327918234),(1238,1126033512673779925),(1239,9224430486133851676826),(1240,1094503917571219669),(1242,1044962122311000233),(1243,9445854495651665453209),(1244,1094478076094660755),(1245,9224466514930870689946),(1246,106115557032093),(1247,1126002722925289626),(1248,1121529913046163637),(1250,10551947471814962421774),(1253,4722776352771094609946),(1254,8191327264457341853834),(1255,619036517499586982017573798036),(1256,105565801308316),(1257,75566829861463123251609746),(1260,1094498968963571890),(1261,9224489063168194543794),(1262,18438037404183536125165574),(1263,73450582456316567458594962),(1264,1040432681274695830),(1265,8523413684433464967302),(1266,599229174824033439647664390290),(1269,70371898556438),(1270,127008760782983),(1271,8523395679932774949014),(1272,1040455769877831815),(1274,1089992620221554834),(1276,1126029114627170474),(1278,202318730371176),(1279,1504258906229702670),(1281,183626025746446),(1282,1540279456911474743),(1283,1504261105521393734),(1284,73450730043779953600913542),(1285,75566497802060347382907018),(1286,968374537145409671),(1287,8670987648018593210506),(1288,14631010397),(1290,56826413423925238221193367),(1291,9445602263284059644064),(1292,1491007),(1293,67103352950441142543122578),(1294,77380440032895240448180391),(1295,633900564675690833456655663271),(1298,9445854496201421258924),(1299,8228225256203448934566),(1300,1558304301117038618),(1301,1094503917571219657),(1302,1121523315976298665),(1303,9482747978299311702166),(1304,2031745),(1308,1121502422637977753),(1309,1581236),(1310,65288783476248604570755208),(1311,70730388542092227409985708),(1312,1585337445162614816),(1313,137455128527041),(1314,73146875099735434166681735),(1317,15435751495),(1319,9150666051479267508390),(1321,9482684926257677164683),(1322,75566571647587284057178284),(1324,9224453029973129003178),(1325,70730536269184798213693594),(1326,1630361895557619754),(1327,1523775),(1328,190222692999197),(1330,968375087236792473),(1331,132504104632492),(1332,1094478076094898346),(1337,8966153550553824026798),(1338,842273747646120104),(1339,134706416476340),(1340,7859263338288086687922),(1343,1841985993033531402),(1345,8670969634171383144587),(1346,75564763632450092364177562),(1347,106115422937267),(1348,1094477526137757831),(1349,6899911046515666509959),(1350,8634121186418619629703),(1352,96218677297291),(1353,1103498469489172659),(1354,824254950485901447),(1355,1126002723126616234),(1356,1126031864010391722),(1358,1040432681274720431),(1359,8523238036351483216022),(1360,9150404801458388541468),(1363,9445854495102983405748),(1365,1121498024323219628),(1366,136901614297260),(1368,1004423126850265222),(1369,576501438931779598),(1370,1094495120404078731),(1371,5192913426426836602630814370693272),(1372,824254950418882710),(1373,828762948898177171),(1374,119857236893723),(1377,544983938792669216),(1378,837755298705260571),(1379,8486186851289478258711),(1380,1094502817254269082),(1383,183623408468015),(1387,1121502422369714342),(1388,1121498024188764299),(1389,136355885498585),(1390,65894279435249244284600468),(1391,1080969476101750956),(1397,576522880616480800),(1399,1474735),(1401,1040432681274515591),(1403,9224214307853374431371),(1405,6936696433977169445003),(1406,9224218816401005322387),(1407,1288063581442801690),(1408,213858971246598),(1409,27717009467),(1411,1080990361923018823),(1412,132503232176296),(1413,16174710959),(1415,116561924006025),(1417,1153027619626918041),(1418,226506979377184),(1420,9445854495651665551541),(1421,213858702778378),(1423,119857237680263),(1424,127558852821161),(1425,614090803558139169737283010694),(1426,2176950012070290743302),(1427,9445854468161995710624),(1428,67405547493827958780666004),(1430,1292567181070254094),(1431,16174710952),(1433,633900564675690833456655655079),(1436,9445854489053589069977),(1437,4722848421910810181674),(1441,12953485480),(1442,66497856824778177679360139),(1444,103916399558813),(1445,183623811121199),(1446,15975456864323064234016),(1448,9224466540772346929322),(1451,1966209),(1452,14314966166514163875880),(1453,1126002722790916142),(1455,193530153369632),(1456,16644243545),(1459,1080983767806246939),(1463,601711403312841325522302951578),(1464,14362542169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2570397,get4 s2570397 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2570397 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x139c360c1f902d9 0x1c762888183151a 0x1c72393c1770f71 0x1504393816d05da) (w 0x15340ac8411082e 0x60c26941598de6 0x28b40b6454d867a 0x27042a6851105da)) (q (w 0xc6c22f86f302b2 0x56625e84950a36 0xb3c50a81070f15 0xaac50d471d8dfe) (w 0x71c425853d0b0e 0x10942a0816d0cf6 0x1e2c57e80088e77 0x168c38e873b036a))) (q (q (w 0x183c37f84250a82 0x56437984230986 0x146c22f84bd092a 0x1c8c43a86a08847) (w 0x1c7652e86fb0dba 0x192c322860d0cae 0xffc0d28149094a 0x2104004810705a6)) (q (w 0x17ca39dc42d0956 0x17ce1d283a306ca 0x1294322862100d6 0xffc21581490652) (w 0x1d76420842d0196 0x8dc16a81d1038d 0x1b4c3d1875d000e 0x113c2a084810dfe)))) (q (q (q (w 0x1ea3aec9350726 0x5243244765823e 0x44369876507fe 0x23e4215874b014a) (w 0x1d74002833d087e 0x113c49a87350726 0x21042a08423085a 0x125428d81590de6)) (q (w 0x120422f831b097a 0x5b456c842887ff 0x160442485850986 0x1c8c31d86a08847) (w 0x18ee32d84c38dba 0x6940da8423089e 0x2416a884b0da6 0x108e25586ff0f46))) (q (q (w 0x21242c2816b0559 0x443b282d08c93 0x1292221c9170886 0x119431a86450c16) (w 0x18ea32dc84101d6 0x113c32d82d5034a 0x10fc3698443085a 0x124c1c683930846)) (q (w 0xf5c1f885450a76 0x12ac37983ff0772 0x12f424a851b02b2 0xb56240845f0636) (w 0x14f401f873b0cbd 0x24065822d0a8a 0x1e8c4dc82d105a6 0xe344b643ff8dfe))))) (q (q (q (q (w 0x14f424987cd0847 0x139c156858507fa 0x4400b801d09a2 0x10fc19e8541084e) (w 0x167c06b845f0de6 0x14ec3248a3e8023 0x35c2cf80110a8a 0x4622f86f3087e)) (q (w 0x1c72221ca290985 0x110c07582d3034a 0x191430686350cae 0x10b430584a50c96) (w 0x1b4c1ff843f0022 0x210416a859f01ae 0x146c0ac84ab0de6 0x117c18d84bd092a))) (q (q (w 0x1c30b40118902 0x85a16aca1b0d72 0xb5c1c68045808a 0xfc42a280090926) (w 0x1bcc25e82d507ae 0x9ba16ac71108be 0xffe1198aad02f6 0xb542cf8adf0b11)) (q (w 0x117c37983ff09ce 0x69452e872885ab 0x1294322865705ae 0x18419485f28887) (w 0xb0c065804f0856 0x188422182370f16 0x1bea027c4a50c8a 0xee423183650352)))) (q (q (q (w 0x1294325860d009e 0x13e16c84ab0c16 0x160a0d4c1a90e05 0x110c268853d032a) (w 0x13c2cf84170c16 0xdd416a842d089e 0x4ac09681251082 0xffc36984e7024e)) (q (w 0x4417682eb02da 0x12f424a84ab0de6 0x146c240845f0636 0x5f4268404f82b2) (w 0x5b4273804f067a 0x1bcc00882eb05da 0x4624a851b08be 0x286c29f894b0b0d))) (q (q (w 0x139c590404f89ce 0xb4c3c581b502da 0x1bcc4e087a305a2 0xcf44e684d2825b) (w 0x13a096c12d0006 0x11400382d70e22 0xbb44e086f502da 0x11445a816c808b)) (q (w 0x133a022c2ed1382 0xcf40b689cd09ce 0xbb409380450006 0xe3409681250256) (w 0x11637989c10726 0x1bd2027c4c902d9 0x1d9430b412b8f46 0x7400984270a7e)))))) (q (q (q (q (q (w 0x10fc4f684d3076a 0x13c09586f3067a 0x1142cf80d70b2e 0x1bcc4e08393071a) (w 0x1163a5851e8027 0x210422786ff085a 0x4b421f8044825b 0x113c21688410902)) (q (w 0x192c30681a8808b 0x2104369860b094a 0x11416c844f085a 0x1a0424986f30026) (w 0x120428d81590022 0xc6c24a845f097a 0x7f427a40118e2e 0x144419e818309a2))) (q (q (w 0x1d8a009c6f305d2 0x8b409582d3036a 0x1bcc17487a305a2 0x117c18d85430026) (w 0x11624a8011097a 0x10ac1fb80c308b1 0x3ac42c412b8c1e 0x4ac1dc84810ff6)) (q (w 0x1d9a096c543067a 0xba409682d10a8a 0x117c379843f0f8e 0x150c19e812b097a) (w 0x4424a85430026 0x11425e845f0636 0x66c3438486825b 0x71a0acc59f063a)))) (q (q (q (w 0x56408f82d3023a 0xc21f812d01ae 0x4c37982e9008a 0x125422f84bd0a86) (w 0x4e38b80110636 0x57c18e82a11475 0x1bcc022c5b505d2 0x125422f80110026)) (q (w 0x56c03788be8023 0x17a430584f28027 0x4e25a80f30026 0x4941ea8a190c29) (w 0x1fec24080130a22 0x21dc1dc86f307ae 0xe3422f84950636 0x12d434084930726))) (q (q (w 0x11ba009c4bd0022 0x1d2c35d870302aa 0x1fec24080130d4a 0x12d425e86810de6) (w 0x150c22f831b0022 0xb4411687c88027 0x1a243f0846501d6 0x12d428880f31432)) (q (w 0x1b72079c2e90ff6 0x186c03587190aa6 0x119407582d3034a 0x286436986890fc2) (w 0x4c17480f30d4a 0x125422f84810de6 0x21dc1dc831b0ff6 0x4425a84bd0d02))))) (q (q (q (q (w 0x143438140138e2e 0x1c0c320872c81e7 0xc6c079c5e901e6 0x1204079412d8902) (w 0x49445882d681e7 0x4961198a0d0dfe 0x494437857514e5 0x20ea0acc4b5046a)) (q (w 0x1f3420f88fb1202 0x8d4429812502b2 0x1254379812d0466 0x124c1c9838d08be) (w 0x12f400884b50d02 0x125422f86f3008a 0xe1c3eb40118026 0x55417d40138722))) (q (q (w 0x1cac37e86df008b 0x1c0c0aa82f8824b 0x1f9c2f487790f36 0x8b458587c9024a) (w 0xfc41fe82950a96 0x12f424080130926 0xa12092c6bd0022 0x9c427412d87e2)) (q (w 0x1ad40b6830d04f2 0xb4416c82eb024e 0x1514232800901d6 0x120445083b907ae) (w 0x1d5c30286890fc2 0x10b429c86b4804f 0x7045188481004e 0x3b42838835034a)))) (q (q (q (w 0x4b42498391070e 0x1b4c2a186bd092a 0x4406e81250e96 0x2b1c1314027897a) (w 0x56634585c90cfa 0x56434a86e11145 0xf844114159909e 0x17240ac86f90dae)) (q (w 0xff42a582190d16 0x35c2de849307e2 0x1d2c36980270b3e 0x28c42a181250902) (w 0x9e25e801101ba 0x566116815f0561 0x124c1f883fd0a96 0x16dc02385bd01ae))) (q (q (w 0x1af424a802705d2 0x4406e8543024a 0x6a60798027897a 0x1e3c00a841b01bd) (w 0x22842a5812b08b2 0x48c3d184650772 0x120416880eb023e 0x1ea08fc12d05d2)) (q (w 0x4ac22c801502ba 0xd742a288a111f2 0x1e2c1c9838d025a 0x1f8408f82e9123a) (w 0x124c3e38a310d12 0x3740138543025a 0x125435e81a90022 0x23f2013c125097a))))))) (q (q (q (q (q (q (w 0xac418e80eb04aa 0xba424087cd05a2 0x1a243f081590b3e 0x35c2cf87c705d2) (w 0x1af424a81a9004e 0x9e51884bd024a 0x20ec22c81790f25 0x704171884d029a)) (q (w 0xe441c380ed0a0e 0x3742a1812d0926 0xa5208fc4bd0022 0x85a091c3f107fa) (w 0x107c47d883b0032 0x167c3e685bd01da 0xe342a18495023e 0xa5424983870726))) (q (q (w 0x4406e81230d86 0x9c4408233097a 0x6635e81251462 0x1f3a013c4bd1131) (w 0x9c079411f80d6 0x1acc36f40278032 0x47c17c40f38e36 0x3ce07986b502aa)) (q (w 0x9a08fc7c70a3d 0x9e25e8019112e 0xff42a088491611 0x4c249893507e2) (w 0x212455b41258b3e 0x4ae1f883fd0a82 0xe441c387850a0d 0x210450c812b0926)))) (q (q (q (w 0x3b42a085d28257 0x4ac4ba89350822 0x150c09280d70da6 0x12f4013859f0de6) (w 0x49622f80110032 0x124c49a83fd1061 0x694079412b8a86 0xe1c00985050da6)) (q (w 0x1bcc092812b0722 0x6422f84811082 0x167c25e801101ba 0x5b2079c0271432) (w 0x3b418b8211164e 0x15045124125870e 0x49424983f107fa 0x10442a08a66824b))) (q (q (w 0xba42cf820b024a 0x156c153816c824b 0x3b408f842d1062 0x2d5c09583870026) (w 0x3cc35e8a39024a 0x125424080270b3e 0x4406e85430032 0x226400c4013897a)) (q (w 0xddc2224027897a 0x9ac21383410006 0xfc41fe85850a96 0xf240b685e30926) (w 0x3ce2a184bd1292 0x14a446184eb02d9 0x1cd420883910bc6 0x6401380f3126a))))) (q (q (q (q (w 0x4c25e801101ba 0x232c2e38274804f 0x6cc0df8aad109a 0x192c3da85550da6) (w 0x24ec0d2815505f2 0x4ac1c883870a0a 0x120437280270dde 0x4406e801908be)) (q (w 0x42013c013097a 0x229c26b40f392ae 0x3b60768aad1512 0x124c1c883870a0a) (w 0x37400c80270246 0x9e00984bd0022 0xe1c28280ed0d79 0x167c09684930722))) (q (q (w 0x3742a18019004e 0x4600984bd0022 0x8cc17488d901e5 0x16d414b88cb0de6) (w 0x117c00c80130022 0x1482008c717092a 0xec42d582f9014a 0x1abc3a086fa8027)) (q (w 0x12453440198dee 0x248c138402792c6 0x267c2d0816d14ea 0x5e00b8a9481bb) (w 0x1eb2076c1d90bcd 0x1a411140f380d6 0x1bb43a086ac823f 0x218456241238dd2)))) (q (q (q (w 0x81433d41258282 0x2a2c066816d05ca 0x84453a827115ae 0x4c2095c2970416) (w 0x110430c412d80a2 0x954156414d887a 0xea424284a682b3 0x10941278a768353)) (q (w 0x1f9450141fd84e2 0x98e20d85888447 0xb02142c0a70b89 0x2cb40a242958936) (w 0xc00380cc854f 0xf9404386108583 0x3c0c789dc85ab 0x7b40f5807f0072))) (q (q (w 0x1db43da81450286 0x16542d1400f848a 0x63e3ee84a680ff 0x1372171c1dd11a9) (w 0x3c18841918322 0x161a007c60d0626 0x1ac0a341fd83fa 0xc5e2f08146861b)) (q (w 0x2bda18dc16909e9 0xd762d080ed04d2 0x2682031c0630e01 0x165414343758b26) (w 0xdde14d8270850f 0x158a1c3c28f04e1 0x13414343918b26 0x5443d94287838e)))))) (q (q (q (q (q (w 0xe4e3d383a082a3 0x50a0e2c2870389 0xefc232428781d6 0xafe2ff82be876b) (w 0x49617a81250dd1 0xbd628083850cc9 0x15aa1c2c481094d 0xf2634688e90b96)) (q (w 0x103a1eac5a116a1 0x16843bf43e18c62 0x964125854a87cb 0x6cc0f042598b42) (w 0xe7420741e18b42 0x16220a3c469028e 0x258a1cec27512b6 0x3c2cd43f18b1e))) (q (q (w 0x106e216875a87ff 0x22054c0a90245 0x115a221c541012e 0x5642c4445781ae) (w 0x26411d41598b02 0xb4430982ce88b3 0xf8c01b861088bf 0x272c07a88c50106)) (q (w 0x1eec0a1800b0c7a 0xd2407888790ef2 0x186207ac5cd0eb6 0x1a0a1a4c42f0866) (w 0xeac30c44638c0a 0x66c1dd43af875e 0x2552243c31d08df 0xa5c3fd44938966)))) (q (q (q (w 0x6ec54844959082 0x266425a8852897b 0x6ec0de892b0302 0x21043a186888987) (w 0x1c4c07f86ee899f 0x137610f875289af 0x103420783e30795 0xb74592814289e7)) (q (w 0x1db405a827b04fa 0x166c3fc88e90e7a 0x170213dc30b1082 0x4fc58d82bd05b6) (w 0x19f45808b5885b7 0x173c10d82db10f2 0x1a418588410b36 0x9ec16e827d00ca))) (q (q (w 0x1d5c30283110626 0x282a10dc30b1082 0x9ee003810d0c86 0x101213ec08f0aad) (w 0x1dba16dc3030156 0x1c407145058326 0xd5c498407181ca 0x8cc55384f10646)) (q (w 0x106422b4507844a 0x14360ff83ba88af 0x5e4318225002e 0xe3e2d0838f05e9) (w 0x1a7a28dc84113d5 0x2a1c305451f82a6 0x21040958b568a43 0x30429080a513d6))))) (q (q (q (q (w 0x218c00b86d30192 0x1aa452580f2802f 0x3061848b710e1e 0x102079c60b13d5) (w 0x4ae369804196ae 0x14e649a89370199 0x16cc55384eb165d 0x150e112826b0466)) (q (w 0x155640688df1525 0x1b34365866f0d91 0x1c0a2abc6cf0d8e 0x1fbc20542fd85fa) (w 0xbf43bc440b9112 0x102c38745639082 0x155c17e85630c62 0x7fc283440b9082))) (q (q (w 0x5c0dd826b0fda 0x155e00b806d0a86 0x1b4a1f9c3f307bd 0x35449845578aae) (w 0x41c028812f013e 0x52418e852100ce 0x1c4a04fc26b002e 0x23222b5c72311b6)) (q (w 0xc08783ed082a 0x105620d858487db 0x12044068b570612 0x150c135809f0aae) (w 0x36c1fd80a08837 0x155409b81350b0a 0x2a9a06dc2250462 0x8cc112826b033e)))) (q (q (q (w 0x235c21084d287f7 0x4e0098b668aab 0x1ac00985ab0ad5 0x1d1403f8a110612) (w 0xc2aa84d3014a 0x4e00184b911ae 0x4c083805501b5 0x106c1fd816d0a0e)) (q (w 0x5c13682250466 0x27c2ab826b0a86 0x139c222816c8027 0x67c283407f8b26) (w 0x704169804b00fe 0x8cc55380130b26 0x150c1358017044a 0xd5c22b85a28027))) (q (q (w 0x25342c2858307ee 0x35c24d80cc80ff 0x14e453b8584813f 0xc04f82c908f2) (w 0x260c1f98584813f 0x4c16385a281b7 0x59c02082f68593 0x9b425c85550a0e)) (q (w 0x4c11282c90006 0x8cc00b826b0aae 0x254c23e42c98a86 0xb0c1648509096e) (w 0x8942a18013058a 0x1ac00c42c98466 0xc2403389570fa2 0xc8422b842d05b2)))))))) (q (q (q (q (q (q (q (w 0xc1648539064a 0xb1c03f809f1422 0x155c0f28013058a 0x9ac1198231002e) (w 0x150c2ab8041044a 0x148406b85a28033 0x29400c82e90a36 0x155c0f28013058e)) (q (w 0x4c2d2846c8027 0x19c083812c8033 0x9b425e40418292 0x67c542407f802e) (w 0x29406280f2813f 0x102a079c5b50b4a 0x4b625b810f101e 0x102c23c89751191))) (q (q (w 0x114c1ee812d0a12 0x12dc07980cd08a2 0x294216874509a2 0x1b4c2ce859f0006) (w 0x100402040cd8b6a 0x5c4068a930032 0x4c2da807f0da6 0x19c083809e8033)) (q (w 0x10428d86d28083 0x1fc052859d0b6a 0x161a020c0170026 0x8cc10c8041019a) (w 0x5c136826b0462 0x64009807f0a86 0x52456e80668083 0x31422380a113d6)))) (q (q (q (w 0x133421683ed0816 0x12e436980a50b0e 0x6d40e0804d0ce6 0x6402082c30596) (w 0x167c2d285b500fe 0x8c411982190026 0x5c136826b044a 0x43c0838a108027)) (q (w 0x7044078508802f 0x13ac55340198b42 0x8941198b2f0536 0xd740c08a1e8083) (w 0x8cc0dd80dd01da 0x9d203fc013044a 0x27e00982251556 0x27c1348a9f1665))) (q (q (w 0xde204fc0130466 0xec42f740cd9082 0x15aa06ec06b1082 0x284406e8b6700d6) (w 0x1aa206ec7430936 0x374387815101ae 0x166c1bc876d0da6 0x1d0c369884109aa)) (q (w 0x8941198aa700ce 0x2a9c2628019150e 0x8cc0b782690316 0x13240b38003044a) (w 0x376020807f013e 0x1d5c30283130199 0x13240a5849504f2 0xa7414b86d30e86))))) (q (q (q (q (w 0x1fc04f80dd04ea 0x42020c0130082 0x1e0203fc59f0abe 0x129a04fc7790f76) (w 0x210429240dd8222 0x1edc57b895881db 0x4b60fc86d281e7 0x201c0b6415180d6)) (q (w 0xc1c18b4195832a 0x2be057840c8463 0x131c4604297886e 0xb1e0098274858b) (w 0x163c34281d30329 0x163c13e8008832b 0x9dc0ca83f083a7 0x9ba0cac23304e2))) (q (q (w 0x5e414d827d858e 0xb1e54e80d682f3 0x2242164c6631081 0x163c01343078936) (w 0xc5e2c989ae804f 0x1e321abc5b51631 0x1414a435d851e 0xde61828770852b)) (q (w 0x2902013c02703a5 0x163c28841d38b5a 0xfb62c786b687bb 0x18fa1f8c3030809) (w 0xc2415343f38b62 0x18e4208062854f 0x9ea04cc0990bc9 0xc0c080427b8b2a)))) (q (q (q (w 0xfde17e85028203 0x15c2016c3230059 0x16bc18843fb8b5a 0x102e2d888e8880b) (w 0x3d2007c2ff001d 0x210418840f58606 0x1cdc30283038616 0x154a17fc2ff028a)) (q (w 0x16b45754311860a 0xb61db802c8837 0x882184c30907f5 0x88c0a24221821e) (w 0x16c22480e08447 0x2c4c0ae848681c3 0xb161a782c4876f 0x4ae10a82030255))) (q (q (w 0x2d7a1a7c5590c71 0x1c1c39b86451422 0x158a054c7430152 0x284409187070f76) (w 0x1d0c369849b00ce 0x28441f743fb8256 0x114620485d8888f 0x25740918abd0e0e)) (q (w 0x1d0c0958a188247 0x115e40a850488a7 0x6fc3ed84e11531 0xf3c2a687470012) (w 0x1dd425983d7083a 0x115c50744958b42 0x119431b814288af 0x12f600c8a0e88cb)))))) (q (q (q (q (q (w 0x14a2270c51d0cc9 0x27e428982f50946 0x138c0c988f085eb 0x1684332851502da) (w 0x1472251c3250936 0x199425184e383ba 0x128e192849b0b42 0xc9424d84e30cc9)) (q (w 0x11b421344e38b42 0x2554236c0030682 0x70a275c49b1462 0x79451884eb08da) (w 0x11b609580cd02aa 0x8cc23682010da5 0x1a4425183cf12fa 0x14540b689ad0646))) (q (q (w 0xc942d0866509c6 0x4cc0a542018936 0x2ac36c414b8292 0x2ac371446d8d3a) (w 0x52c4f584eb8d52 0x176a281ca310596 0x141e2d08955101e 0x35c28382110a05)) (q (w 0x14540b684570da6 0x109a281c5a10cca 0x255400183410196 0x115c06b85030586) (w 0x14540b6820113a6 0x1994251809909c6 0xc94191807f0936 0x10044be8691135a)))) (q (q (q (w 0x8062d083cf0a8e 0x1cc435486010dc5 0x286451887570cf2 0x840b280e488af) (w 0x30c21380150036 0x3960c685e6802b 0x1b8c3ca82810cf9 0x286451882b50e62)) (q (w 0x2844358871682cb 0x109c07280a502ca 0x35c00a83410012 0x1de431e80990432) (w 0x115c518849b1432 0x10042a8897d13a6 0x26410083cf0a8e 0x16844d683230d22))) (q (q (w 0x1c0c145856e802b 0x28c439886a916c2 0xc0e440998e86 0x109c1a0801b0042) (w 0x8cc04c80d7018a 0x26b419180150256 0x151c2a8869112fa 0x5610085a1079e)) (q (w 0x60414c8b09149d 0x35c2d0897d018a 0x6841574021802a 0x1c626681c900e2) (w 0x1c5c37980f50d7d 0x38c0a4815b1422 0x1c04880710f7e 0x26b406b802113a6))))) (q (q (q (q (w 0x10044be8a310d22 0x8042d083cf0a8e 0x115a010c0150936 0x1c62a3855112fa) (w 0x26601085a1079e 0x4e2072c28d07dd 0x3d608c8115007a 0x456369806b07f5)) (q (w 0x1bca0b2c1df0265 0x63639487170fea 0x67c15941a18c16 0x1e440c0855513c2) (w 0x2640d086d30a9a 0x16844be849b0042 0x48a010c0150402 0x2660958a190936))) (q (q (w 0xf3c010812b00e1 0x58407140718b42 0x68610180d68247 0x1e52010c02100e2) (w 0x1afc1ee82d90916 0x1ca439886e314c2 0xad451887790c7a 0x153438b82331432)) (q (w 0x5424d820112fa 0x562d086910042 0x1c634e81530ad1 0x182c4ae82e90561) (w 0x8cc22b41df8292 0x1544010801501ae 0xf3c348897d0a8e 0x18d435840158b42)))) (q (q (q (w 0x1c4103873f0c8a 0x5dc24a804f1422 0x1e2c20e84d313c6 0x21dc2b28a191462) (w 0x77c00a849b0b42 0x26d2010c59f0466 0x15dc2134071833e 0x14fc2c242018a8e)) (q (w 0x7dc15682010822 0x16842cf84cb13c6 0x8cc065859702da 0x284424b428b846e) (w 0x135426f895d0e5a 0x24b40fb81588533 0x13c14584170532 0x842cb816d0f16))) (q (q (w 0x86119849b0b3e 0x5b4145c1f901ad 0x35c03880210533 0x17d429b40218042) (w 0xabe05581530432 0xac602c82ed026d 0xabe269816f055d 0x273a159c7ab0bb9)) (q (w 0x50c35580eb05da 0x1b640a882b3138a 0x126c2d08153055e 0x134c0b7823300fe) (w 0x3ac0a48142855f 0xbb402c81370272 0x25744e2869287df 0x1a7403582b307de))))))) (q (q (q (q (q (q (w 0x54050807f055e 0x5bc0be816d046e 0x35c369833d09a6 0x126c010854d08e2) (w 0x1f8c1d880ec8043 0x12ec3ab866109aa 0x132c26f8b570f96 0x28642d0854f083a)) (q (w 0x5b42b2857904e2 0x107426584d30332 0x842a78549083e 0x278a010c0150b42) (w 0xace08b82af83f2 0x6640b68003055d 0x1f8a157c4d30996 0x1ca43cf83651406))) (q (q (w 0x25721f7c1430bba 0x1c5a098c1490262 0x1ac02e813107de 0x176146857f0976) (w 0x9c42a682af0011 0x132c20f85490af2 0x16842a783d7083a 0x1b4c050805c855f)) (q (w 0x9c415982af01ae 0xc9c20f85490af2 0x6640b6801511fe 0xf5c20e84d30996) (w 0x1fc01085a10a9e 0x7441ea405d8936 0x5447f832700ba 0x134c265819902da)))) (q (q (q (w 0x276c2d0854f083a 0x7743ed405d8b42 0x5240c641998372 0x1b4c03f849b0272) (w 0x6640ec811500aa 0x61400480150142 0x60406b817b02da 0x10741eb823909a6)) (q (w 0x9d202ac02100ba 0x133426985790842 0x105c2638588822b 0x80426541998b3e) (w 0x9b413481990403 0x15942d08547022a 0x1542a3805d002a 0xafc38341158b42))) (q (q (w 0x16841004269957a 0x61c0fb82ac8403 0x1c0c3f88808855f 0x2d5c03386f3157a) (w 0xacc0ad81648567 0x1fc24d82af127a 0x6640fd82790afe 0x61e20b8187098e)) (q (w 0x2a64ae806b0151 0x2844054806b0131 0x76409b40a98936 0x35c36980a900be) (w 0x124a02fc07f03f2 0x133426f805f03a2 0x5b41938201030e 0x24443b859711fe))))) (q (q (q (q (w 0x1400381cf0116 0x86402a811513a6 0x126c2d0802100ba 0x7743324021802a) (w 0x16840b384f10642 0x16c068866480ab 0x126c02a867280bb 0x143454c40558042)) (q (w 0xe541c5850080bf 0x11bc54c40a98b42 0x168402f40d18b42 0x8c3da881880bf) (w 0x12940c9819d0c96 0x28409b8a110262 0x8dc16187590596 0x106420b854f1136))) (q (q (w 0x3442c4842d0822 0x296427081a50152 0x126c2d0859f02ce 0x35c5ab801500fe) (w 0x8e50c805f0da6 0x15401183bb1531 0x284442240238b42 0x13840ef80a9026e)) (q (w 0x35c0db82cb0142 0x6425e8955119e 0x159443b865d07ae 0x167c50c802313b6) (w 0x5403f849b0b42 0x5e40b6402396ae 0x2436181b700ab 0x64119853512aa)))) (q (q (q (w 0x4dc0b182168033 0xbcc054880f102a 0x1fc1c784e10386 0x6406b80a10256) (w 0x8401185a1046a 0x2a640e8849b002a 0x191406e40198b42 0x50a02fcb570e6e)) (q (w 0x1782054c7070ed6 0x346095874316ae 0x3760b681b31531 0x34409280a5133e) (w 0x8c09587430b42 0x34624d8019097a 0xbca08ac80f0231 0x17409b413183c2))) (q (q (w 0x1740a580d080bb 0x45400a807f0142 0x12f409885a1046a 0x8c09580190936) (w 0x31455c80dc80bb 0x1684011801900ba 0xf5c11b854e8033 0x104420e802c8047)) (q (w 0x14540b68015064e 0x126c2cf82f50cca 0x1c52016c5a10032 0x13b40168877126a) (w 0x14540b68015064e 0x16842cf82f50cca 0x22aa00cc49b0032 0x3d40a5402d8326)))))) (q (q (q (q (q (w 0x1b14429405d8292 0x21dc135883281a3 0x167c20c841f0a9e 0x37601680150b42) (w 0xfec39b8287026d 0x334189806b0c0a 0x1d0c164807f0da6 0x28402e81f90256)) (q (w 0x76c095807f0936 0x10c08c411583b2 0x5b414581148263 0x6400a827504f2) (w 0x34406e85a1046a 0x1ac11382a6822b 0x12409881f50da6 0x4ac02e81370232))) (q (q (w 0x6403f805903b2 0x28405280d10936 0x5406e816d046a 0x17608a80c50b42) (w 0x4660e481b103e9 0x4942ec87e101c9 0x29402e8a1100ce 0x126c00c80d1022a)) (q (w 0x153a02ec12b0e86 0x3462d0826d083e 0x2af418984090c0d 0x9e409586f30e06) (w 0x3443a182c904e2 0x19c24d8a1100ba 0x17f2072c0190256 0x1bcc3818abd0fe2)))) (q (q (q (w 0xb2407282190256 0x4ac033849b0e86 0x35c06e86c081cb 0x5240358608822b) (w 0x45c09b816505b2 0x7e4369818b019a 0x1fc24d816d00b2 0x37409582c90042)) (q (w 0x284072805d02de 0x168411a8015022a 0xbb40e88a68819b 0x2bdc0c540e582da) (w 0x5b40728113163e 0x3440668233032a 0x168411a80dd00ba 0x62202ec0210936))) (q (q (w 0x59c010805d03f2 0x34614586a8819b 0x1b8a06ec1190da5 0x34438b86f305b6) (w 0x4c2068c05d0936 0x1ac06e40e5839e 0x284402f80a900c2 0x6424d820d00ce)) (q (w 0x33602e80cd1432 0x166206ec1f701ad 0x33406e80990f92 0x6600c849b1422) (w 0x266050808b04e5 0x1ec050c14901a1 0x56401784f106aa 0x73c07289d30822))))) (q (q (q (q (w 0x126c010859f022e 0x35c104884102ce 0x19742b2820d03f2 0x1642d0805d002a) (w 0x2840b240218032 0x7e406b80990042 0x168400c82091082 0x58a00cc01500fe)) (q (w 0xec42e640218562 0x474010402f8e5a 0x5404c801900fe 0xb9c24340218b42) (w 0x1662d0859f107e 0x1644e881d10bb5 0x1741f28021111e 0x5404c80190046))) (q (q (w 0x28642ef40158b42 0x174104860b02a2 0x2d5a00ac01501d6 0x5600a88410416) (w 0x5200cc70d0e2d 0x6450140158516 0x7fc06b40218e5a 0x2d5a02cc01502da)) (q (w 0x2ac4f588410422 0x1b4c37186a902a6 0x5402c816d03fe 0x64c0b6401580ba) (w 0x35c0628ab880b3 0x52409a806680bb 0x2862d082568133 0x35c36981df10e5)))) (q (q (q (w 0xb4c07582330b3e 0x5b40fc8a310b42 0x83427840cd88a6 0xab42c285830896) (w 0x5b425982090b3e 0x1b0406b80cd0466 0xe4a068c0150a7a 0x114c03581110032)) (q (w 0x82430540dd8936 0x82c15640dd81ba 0x34425a80dd06fa 0x33436080d70da6) (w 0x8cc0b682d301d6 0x3362d080150a7a 0x1a343cf806b0041 0x332068c45316ae))) (q (q (w 0xbb44e840cd8776 0x3360b680cd05ce 0x3342d081b7152d 0x17c57f40dd82da) (w 0x126c50880eb0da6 0x17e0b680cd07ca 0x17c072c1af152d 0x17e0b680cd0b42)) (q (w 0x172c52e80ed0e25 0x17642ee87290cb2 0xe5c05283a70282 0x14ec2ac8327084e) (w 0x5642c284d509ca 0x12d4255807f0b3e 0x1ed41fb40ed8936 0x12a4268864b02de))))))))) (q (q (q (q (q (q (q (q (w 0xe5c2a583a70aee 0x3b421689350822 0x75406b86d3055a 0xcf40d281af03ae) (w 0xbb43d1837b059e 0x2104106805f0992 0x126c1f280eb0b42 0x12d403f816d019a)) (q (w 0x16843e5801501ba 0xb3a02fc16d019a 0x16842cf82e7090e 0x3b4145860a81db) (w 0x168407240ed8292 0x39443986d281cb 0x3ac076805f1462 0x17e0b680cd07ca))) (q (q (w 0x284403584510285 0x1e8c03380f30da6 0x168402f812b087e 0x33424d83e501d6) (w 0x5406e84b502da 0x9941c9405f88a6 0x11141af80ff02a2 0x1c5c3798a5f0b42)) (q (w 0x33625a849b0c16 0x12cc24d818d0259 0x2d0c14580cd0c16 0x17e00a816d00be) (w 0x17a04dc0bf0135 0x2d843af40cd83fe 0x396109805e81bb 0x1b4c275860b0a35)))) (q (q (q (w 0x289a076c0cd01ae 0x3ce2cf8849143a 0x14f41bb87bd04dd 0x542cf8aad01e6) (w 0x372079c05f02ce 0x3b4079872d0762 0x33406b860b01ca 0x1d0c42080150966)) (q (w 0xb6016805e81bb 0xb4210819f09a1 0x37425a805f02f6 0xd941114015802a) (w 0xb637e86990156 0x1cb2072c1ff0da5 0xb437d40ed962a 0xb63a186d70dee))) (q (q (w 0xb43a1884107fd 0x1b4c06e849b0c16 0x1ac00a80cd01ae 0x17c10980cd0da6) (w 0xb63ab85f8802b 0x5600a820f00bd 0xf7409c802501c1 0x27406b807f05d6)) (q (w 0x47a02fc15b002a 0x21e433e87f901fa 0x1afa066c0ab05b6 0xc74055851702be) (w 0x104422782590d52 0xa8438b86e3085a 0x5424d859f06ae 0xa0c06640dd8cc6))))) (q (q (q (q (w 0x1c5c120852b02a6 0x3340d086a8819b 0x114c06e87310dc6 0x33633180150936) (w 0x126c1038a11005d 0x33403387431082 0x1064074402f81ae 0x107c07340dd81be)) (q (w 0x96c126854b0822 0x37600a85a101ba 0x542d083d71301 0x1d0c420802c81bf) (w 0x284401780cd00ce 0x25a4236402d8936 0x1cdc31a81250152 0x94418780a10c0a))) (q (q (w 0xee4208858504f2 0x21042d0859f0a96 0xbc06680670e86 0x284400a855b01be) (w 0x1052017c49b005a 0x21042cf802f0492 0x156c06680670e86 0x126c0168a11002a)) (q (w 0x3863f886f2805f 0xb64070822d0141 0x156c06f849b005e 0x3343818015005a) (w 0xbe0ad8132805b 0xbe017815b01e9 0x286381821b0de5 0x3343a18015045a)))) (q (q (q (w 0x3d409940df8dc6 0x3cc0a480de81e7 0x8b4126824b045e 0x126c03f802d002a) (w 0x3d623186a881bf 0x21e4052875700be 0xbac16880eb0e62 0x334420874301be)) (q (w 0x1c0c2d08015005a 0x13ac43c4115819a 0x150420885850546 0xb4407581150ab6) (w 0x37c3a1884105d6 0x334016859f0b42 0x2843714115802a 0x2860668743022a))) (q (q (w 0x95402d8b0f01b9 0x9642a581390aba 0x182c04e814901be 0x5401680cd0142) (w 0x3ca06ec5a100fe 0xf5c594805f04a2 0x182c04e80dd083e 0x33401680a10292)) (q (w 0xb600a807f0936 0x182c398875701e9 0x167c20889490bda 0xb240958743002a) (w 0xb40958703005a 0x2844373812480bf 0x1444a781368143 0x2364052884d0142)))))) (q (q (q (q (q (w 0x95412d88cb04e2 0x17c12c854b1186 0x8a42f687430c16 0x54016812b0592) (w 0x562d0849b00fe 0xb623d89f508fd 0x17e28088270a15 0x1bba03fc3b10df9)) (q (w 0x22b423c40a18762 0xf4c3078373084a 0x1872066c015060e 0x2af43b540dd86fe) (w 0x3d62e886d881bf 0x122208ac29d15e5 0x45e253874d0866 0x282208cc8250021))) (q (q (w 0x20b208ec005002a 0x162c0e7411f8a56 0x273432a41258966 0x12cc00a83371456) (w 0x1a444d688d28263 0x290a09ac3cf002a 0x12b4375414b8b1e 0x1b6c36e41518dda)) (q (w 0x56e0d5837882b3 0x57e24d83d311f1 0x26ea0b1c78b06e9 0xb943d2416585ca) (w 0x26c4515832682cf 0xefc07f846882f3 0x160028a44830f 0x2b0a0c4c28f0ba9)))) (q (q (q (w 0x62e18582fd0792 0x27c20c6c3590c1d 0x68c27a4199803a 0x16945a6419d86b6) (w 0x26542b98774833f 0x8e44bf88368343 0x164c0de8a988347 0xba41db82cc8363)) (q (w 0x165408588cc8367 0x120c1d686188387 0x6a40a6875b0ebe 0x280a0eac7790f36) (w 0x11a20ebc481124e 0x18f407c88790106 0x63c1d041d98ef2 0x11fc23c835f0902))) (q (q (w 0x19141c28474831f 0x50c1c9873706be 0x24fa0c7c18f01d6 0x10e405741db8b26) (w 0x274151825c815f 0xf04059814683bb 0x77e12487b6828f 0x1c0a0f0c2850299)) (q (w 0x188c50341fb8256 0x80646e872e83ff 0x10cc2508361073d 0x18941978889081e) (w 0x14ca108c7790c62 0x12143e24085810a 0x276439742138906 0x82426d816c842f))))) (q (q (q (q (w 0x1cba111c5b5041e 0x52c39742278b1e 0x8d609586e2845f 0x2952120c00313c5) (w 0x52e2c5814b0966 0x26a428289bf02d9 0x9560de859304a3 0x26e208ec11d0e5d)) (q (w 0x73c2a48691043a 0x1cf211bc2370b1e 0x1bbc37e866b02ae 0xb2443941578592) (w 0x966101896484af 0x182c0a4822312b9 0x9960aa81fa8447 0x11a2135c2c90ed1))) (q (q (w 0x51a137c0fd06ce 0x21741d0414781f2 0xa0e036887c84e7 0x137410f81e70be1) (w 0x285a0f3c2c9060a 0x1cba142c2a10b6a 0x14ac11e428787a6 0xa2e2c6872e847b)) (q (w 0x1cba114c2290e5d 0x156c397422d845a 0xa8e2a4872e8543 0x1cba153c58b0e5d) (w 0x14ac2b042ad8966 0xac63c5872e855f 0x1cba159c52b0971 0xb2418942bf8a8a)))) (q (q (q (w 0x8ee295823a8587 0x12a216dc52b07bd 0xb2425242e78592 0xbce1e7872e85d3) (w 0x1cba17ac3d10e5d 0xf5c39742fd87b2 0xc3e1648522860b 0x1cba11fc52b047d)) (q (w 0xb2429242338466 0xcde16487988627 0x12da1aac2c90ff1 0xb243ad43598a56) (w 0xd86423872e86b7 0x19f21b3c86f0e5d 0xb2443843778592 0xe16164889486fb))) (q (q (w 0x1cba1c5c9030e5d 0xb24301438f8e8e 0xede1648756872b 0x1a2a1e0c2c90b35) (w 0xb2434443c98592 0xf461648778879f 0x1cba1e9c2c90d19 0xb2443c43d58d02)) (q (w 0xf66482872e87af 0x2c0a1eec44d0e5d 0x265c39743df8592 0xfbe4ca872e87cb) (w 0x1cba1fbc9df0e5d 0x14ac49743fb928e 0x1006235872e87ff 0x1cba204c2c90ebd))))))) (q (q (q (q (q (q (w 0x14ac4f2440f9382 0x105629589188823 0x1cba20bc2c90ec1 0x78c397441993b6) (w 0x7a60f4872e83c7 0x1cba20ec2c90b99 0x14ac34d441f9512 0x10e62a0872e8843)) (q (w 0x1cba21fc9d30e5d 0x2b243974445956a 0x11463c1872e889b 0x1cba22bc2c91565) (w 0xb2439e446992be 0x11b645b872e88d7 0x402238c9a30e5d 0xb2438441018592))) (q (q (w 0x122616489ea890f 0xb82245c2c91395 0xb2444e42e18592 0x11e023872e8927) (w 0x14a24acb6f0e5d 0xb2403c40538592 0x125e41e872e80f3 0xc021f8c2c907e1)) (q (w 0x73c39743018a56 0x46008872e839f 0x1cba188c2c90621 0xfb43974307860e) (w 0xdbe1b7872e87db 0x3a0d4c2c90351 0x1a14397400f8592 0x71629581c48943)))) (q (q (q (w 0x7f2251c52b1009 0xd5c39741fd8a56 0x110e221872e86af 0x1cba252c4c30e5d) (w 0xb2444444a791e2 0x12ce1648b3a8953 0x1a3a118c2c90461 0x14ac56d44b78592)) (q (w 0x36e29580da8973 0x1cba0cac1950e5d 0x14ac4c14027804e 0xd3e1a7872e897b) (w 0xb2261c97b0e5d 0x334397402d8a56 0x46608c872e819b 0x27a263c2c90ced))) (q (q (w 0x54397409f8592 0x45e1648116802b 0x27f2011c0230e5d 0x4c439744c98592) (w 0x5960b2872e8263 0x1cba0b3c1670e5d 0x5e43974125824a 0x76e29581da82f3)) (q (w 0x7520c5c2c90315 0x14ac00241d58592 0x58e0b1872e800b 0x1cba09ac1350e5d) (w 0x14ac22c44d38cce 0x6360c6872e88b3 0x1cba0d0c1a10e5d 0xb240c7415f82be))))) (q (q (q (q (w 0x76616481d8831f 0x8420ffc2c903fd 0x52c39742118592 0x8de11b872e8297) (w 0x282a164c9b70e5d 0x1245a244db850e 0x262431783c889bb 0x1cdc32282e689c7)) (q (w 0xf0221bc7b3086e 0xab40d844ed8eda 0x66c129816c89e3 0x79c118419b863a) (w 0x12bc123852e83cf 0x73c0488450848f 0x24614583f7042e 0x4cc126808b0475))) (q (q (w 0x81c39641cf85a2 0x235c0df82b28477 0xef408f42538012 0x384381411f91ea) (w 0xb4624486d281c3 0xf42002c0c90009 0x55437e431d87c2 0xf8640b84fc877b)) (q (w 0x3ca1fbc2090ee5 0x1ec1c6820f1216 0x42402180570412 0xe36224815d020e) (w 0x13d617782f10ec5 0x112402b838d025e 0x57406780d501b2 0x35609580030196)))) (q (q (q (w 0x4ac00180290195 0xa44de8afa8053 0x4ac00180cb02ba 0x3a440587968053) (w 0xc065815d0052 0x28ea014c0d50256 0xc0658029013a 0x1e5c38240298256)) (q (w 0x57417889bd0242 0x9741fe82ae81b3 0x5b40798011047e 0x1ec104831901a6) (w 0x83c01e804302ba 0xa4084810701b2 0xc06780cb01aa 0x5b2014c5b50256))) (q (q (w 0x5741048077147a 0x35410780290632 0xfdc09580030196 0x4ac00180cb041e) (w 0x21c47583ca8053 0xcbc254831d07c6 0xd541eb803300d2 0xf613983a28067)) (q (w 0x5ac1488a8b04f9 0x21e130840a80ef 0x34e24881050265 0x15206ac655064d) (w 0xf6c1c5405580ee 0x5a4114892c80ef 0x5ec11c40d9855a 0xa9c25380d900be)))))) (q (q (q (q (q (w 0x126442f40d9855a 0x41622983c081e7 0x48603280fd0285 0xaca053c0a714fd) (w 0x1272099c2270b26 0x1ce4161415d802a 0x6f412842738286 0xabe182800884a3)) (q (w 0x1342178c4e7094d 0x167c14d817b073a 0x5e44f7417b89ce 0xaba1c6c015064e) (w 0xabe00a8425122e 0x1b8c381828100a5 0x52a029c4530e62 0xf9402985130416))) (q (q (w 0x1002029c38f09aa 0x61402985770af6 0x10b40bc838f0402 0x245c19e854d0262) (w 0x14e15680150006 0x1c18281350715 0x362098c2ad054e 0x2c8a06cc2390636)) (q (w 0x6fc06c841902d2 0xe3419089f90712 0x24156843f05e6 0x36615380530262) (w 0x5e41c682f30849 0xe4406c4135802a 0xab428980090712 0x3660298131026a)))) (q (q (q (w 0x52e156847302d9 0x1ac0f7877b0151 0x87412d809909ba 0x8a452782a302de) (w 0x364095814b02d2 0x46436984530a26 0x6e40e083d9007e 0x24024804d037e)) (q (w 0x69419280530262 0xa9c156813513f2 0x22d4236816c8093 0xbc204cc2ad054e) (w 0x1ba2054c16d0326 0x37c035826908ca 0x68c508806701c2 0x2a41ab82a10546))) (q (q (w 0x278c21f84130772 0x46436984530132 0xdc40df81b90382 0x14c003880f007e) (w 0xab409a89f9034a 0x68201fc049054e 0xfc00482af060a 0x5602980150092)) (q (w 0x111422887d9042d 0x14c09a89f9002a 0x3a00ac2a7055a 0x35a01fc3c100d6) (w 0x167c21682c915de 0x26622984ec8093 0x11aa054c4530811 0x84a06cc45305be))))) (q (q (q (q (w 0xeb409080df9636 0xf44204835b0f76 0xd1c0ff411988a6 0x4c6229849f0426) (w 0x4d62df83ad0669 0x189405a83a1074a 0x52e22983d106aa 0x22a403080eb04a1)) (q (w 0xcf4100419392e2 0x158a00ec053003a 0x76a029cb4b0c4a 0x1bf20d0c2ed036e) (w 0x12c28441a38406 0x12e0e08471055a 0x136a0abc45302ad 0x114c1bb41b78936))) (q (q (w 0x12dc1cd84088373 0x16d414941c188a6 0x82e052848883b7 0x114c1e886250079) (w 0x64e2c98192807b 0xd6a10ec06b0461 0x114c0f6423988a6 0x7ae22981ea83db)) (q (w 0xb0a0f7c45303dd 0x114c181425188a6 0x506229814084b7 0x50a0a2c4530289) (w 0x114c3c3414388a6 0x99e229826684d3 0xe52140c45306a9 0x114c1db42a388a6)))) (q (q (q (w 0xb0e2298628855f 0xf3a164c4530791 0x114c1e842df88a6 0xc0e22983d285e3) (w 0x23ca182c45307ad 0x114c3d6431b88a6 0xcf62298416866b 0x115a1aac4530839)) (q (w 0x114c245435b88a6 0xdde229841a86e3 0x10121c4c4530815 0x114c254438b88a6) (w 0x86e229821a871b 0xe4a1c7c4530965 0x114c263439188a6 0x27e229809e8727))) (q (q (w 0x9aa0eac45303a9 0x114c0cf426b88a6 0x63e229818e833f 0x95a0ecc45303b1) (w 0x114c108425788a6 0x7fe22981fe8423 0x118a0a3c453028d 0x114c18e439588a6)) (q (w 0xc36229830c863b 0xca1cec4531021 0x114c043403388a6 0x4862298120810f) (w 0x138a139c45304e5 0x114c01f43a588a6 0x8e1138022807f 0x59a0b2c22702c9)))))))) (q (q (q (q (q (q (q (w 0x126c2694167844e 0x1e0038028876f 0x102014c12b0821 0x54c21b40418b3e) (w 0x6860b581a08783 0x7aa066c2a70199 0xf2612d82b7856e 0x1eec30687b50286)) (q (w 0x98a1e5c563020a 0x8ea131c6470522 0x12321e7c0d70762 0x1d341c08433085e) (w 0x1914181879f06aa 0x2b41c643d1855e 0xf441e786a916e2 0x4ac381845b01b2))) (q (q (w 0x103206cc49b0e1e 0xe540a2862d0736 0xc6e05687310636 0x5541d8823b05a1) (w 0x1aa4056812b0e06 0x7040a242d18e1e 0xb443a6864b0eda 0x1c3c3548b71015a)) (q (w 0x2b6095870302aa 0x2f41dd82530451 0x5ec08a89e1058e 0x126c14e87ed0302) (w 0x2940a240bd81ae 0x35c05e89e100c2 0x292c06c40bd853a 0x10411040d98e42)))) (q (q (q (w 0x1ddc2d087ff0012 0x1c3a020c0d7053a 0x1c0c0aa849b01b2 0x13243f140d98256) (w 0x17743f585cb09aa 0x12ec59c80bd1562 0x55402086f301b2 0x4ac14e87030eee)) (q (w 0x1c0a020c0d70b3e 0x1b8c37982030436 0x88c24440bd84b2 0x2e405e86d301ae) (w 0x2f624d870f0dc6 0xcbc3f183f909a1 0xcd418480c10652 0x1ac3548b7102a6))) (q (q (w 0x1b8c05c86d301ae 0xddc11d40c18e1e 0x4565b8825901b3 0x6c20bdc0b90719) (w 0xd8c1f04223840e 0x19403480ef02de 0x12b419e865900c2 0x1ca416f8281063a)) (q (w 0x5ec02483590446 0x96417087211496 0x25aa024c6e30172 0x5b427485850bee) (w 0x167c18280eb03f2 0x2e42cf89850b42 0x30408a82590e1e 0x10b406c417b8dc6))))) (q (q (q (q (w 0x96408a804902f6 0x126c38780bd0182 0x12402080ac8093 0xc6c1e040418936) (w 0x1c3c36980d70d52 0xdda024c1550ffa 0x55424d80410ffa 0x122056c12b0e06)) (q (w 0x1040958703040e 0x12624d80ad0e5a 0x10439880450dc5 0x81438140458092) (w 0x2642f54045808a 0x1b4c06b806b0d52 0x1aa43aa8702815b 0x167c0a98155121e))) (q (q (w 0x1141bb872c817b 0x126c02087fd015a 0x10605e80490dc6 0x116145828708f1) (w 0xbc2024c0230121 0xe8a010c0210c4a 0x7340d640919222 0x2b61b28a5d09f2)) (q (w 0x82c0ca80eb04ad 0x1c0a060c6d30de6 0x36613c812b0712 0x30208ac04102b9) (w 0x4541b340c1856a 0x107c0138270822b 0x181412d40278466 0x128407581410e6e)))) (q (q (q (w 0x9c05284a505b2 0x4ac381823304e2 0x9e13280d90182 0xcb4255881303e9) (w 0xe415e40c1837e 0x81c0d140398576 0x5ee156843e82a7 0x656155893701d1)) (q (w 0xd6a0c7c3b1031d 0x2c1c05741a3865e 0xd2c0c840af8d46 0x96c12881d3048a) (w 0x27820c8c6050c8a 0x16a406f41bf83be 0x37e3dd879b0242 0xea41d0837f06a9))) (q (q (w 0x16ea0e6c2f10c4a 0xa04182806901f2 0xbc43dd8121014e 0x6a40eac1d50f8a) (w 0x110421e82af0c8a 0x120c1d681d483bf 0x6a40ef823905ce 0x75615786450da2)) (q (w 0xb6c1fa807501c5 0x13c11e4075878a 0x22c051824d0012 0x109c1a08323069a) (w 0x574532877700ea 0x17406280d70936 0x13c14786c0809f 0x2782027c05d01ae)))))) (q (q (q (q (q (w 0x13c06b80c501b2 0x9340178a10809f 0xd741c382250496 0x10b411c84810532) (w 0x126c062805d009e 0xbc0ea86a8805f 0xd1c2dd8212805f 0x11841cf83a1001a)) (q (w 0x1b44006c12101f2 0x2a417887bb0c4a 0x21c0a9404f86aa 0x90c25784bf04d6) (w 0xd1c1a5839f08ba 0x1b4410981310b52 0x17142dd864f0cea 0x50c05a80b100ca))) (q (q (w 0x1aa406b804f060a 0x191424d815d03aa 0xbc431287bb055e 0xfa4164866d0ca2) (w 0xbc37180a906aa 0x218403480ba805f 0x8e2027c1210f02 0x35a02ec7c50876)) (q (w 0x1d60ea86a9040e 0xbe03a8111005d 0x2c6c08c843b0f89 0x1d617887bb0242) (w 0x212a017c0bd005d 0x144097819b049a 0x30c449408b85de 0x24083808a8147)))) (q (q (q (w 0x28ec14f809d0146 0x22e3ea82090292 0x5b411583150365 0x83c3ea808b0206) (w 0x12e4008408b8412 0x224097809504ba 0xac039844f01a6 0x27405f809b01c6)) (q (w 0x8fc25c825c80e7 0x4e422781090022 0x1c02880e3025e 0x27405180730012) (w 0x22c0b6812b053e 0x82410781490faa 0x53c35f820f137a 0x14623781f4800f))) (q (q (w 0xe8c18983291035 0x2592039c07b00c2 0xa9c0bd4007800e 0x226017842a80f7) (w 0x472045c02f0ad9 0xb141ff4095817e 0x314045829d03fa 0x10b41bb408b805e)) (q (w 0x27603489a48137 0xc12051c28b0b45 0x2e413340bb81f2 0x2fe10f8266817b) (w 0x30e05984071211 0x1b4a017c02f0939 0x6bc36940c583ee 0x35e39386d281a7))))) (q (q (q (q (w 0xcda06cc1c10501 0x1e741c5410385ba 0x4460c986d2820f 0x1b4a097c2550da5) (w 0xbd4261413989e2 0x54e1468304829f 0x68a017c041005d 0x3bc03281430076)) (q (w 0x1e7c1c083ad123e 0x2a405b876d0c5e 0x41416483030472 0x1b8a020c32f071a) (w 0xc0443d40ef8172 0x2fe05c80be82bb 0xec419783811219 0x10cc06e417b85f2))) (q (q (w 0xcbc17c83b1085e 0x1a430840dd8e66 0xe04499836913fe 0xcbc39983b102f6) (w 0x1444f0417b85f2 0x36621a80d88327 0x30e31280c30691 0x64e0c081bf0325)) (q (w 0x66e1aa839908cd 0x50c05280610325 0x64e17887bb060a 0x1c5c0c980ff0de5) (w 0x1b542d480748347 0xbc43cd81a90de2 0x1cc406f86e280eb 0x1eec0a183050336)))) (q (q (q (w 0x1f8414680df85e2 0xce20cdc1a3099e 0x1eec0cd86d300d6 0x66e38b896505e2) (w 0x38c0128093019d 0x64c369409381d2 0x3fc12b40cf84ae 0xbc431e80de81c7)) (q (w 0x64418940df81fe 0x18341e440e98762 0x95c03581050f6a 0x3a20c8c6f3068a) (w 0xec40c540e98cc2 0xbc2dc85a28317 0x6440cd85910327 0x6be03583ca8347))) (q (q (w 0x36439841b38da6 0x40c07440d981de 0x1132077c60501d3 0x9b446884a7101e) (w 0x164400a801d042e 0x68c3814015855a 0xbd4092807a8207 0x1ee01782ad06c2)) (q (w 0x40e38181550205 0x2a84078881f0dc5 0x38408283930b9e 0xabc07640f18de6) (w 0x1fb402681c881db 0x3bc3a481ea809b 0x1bc439585d700d6 0x62c37741258da6))))))) (q (q (q (q (w 0x5743698125035e 0x64408182b30976 0x57617d86de824b 0x62e1c184ef0701) (w 0x62c078811b0919 0x16a417c837707d2 0x1914159819b08b6 0xbc431282af0cc2)) (q (w 0x494398810302ba 0x3c638181550322 0x6ca081c2890011 0x28a092c6f3040e) (w 0x66c2dc80a3805e 0x3c60aa812501e2 0x1c3a0aec0b50289 0x274182418b88a2))) (q (q (w 0xae4133409d8502 0x3c607887028337 0x123a0d1c3b10b4d 0x1bcc38b82f10f76) (w 0x37e06f8716835f 0x1cb415786610345 0x3c40d1c7210e62 0xbe20c8c7030322)) (q (w 0x62a006c3b1001a 0x1420c5c0a50172 0x5fc50682750452 0x22a437140c98192) (w 0x8340c485d282ff 0xa2c0814189804a 0xbc0c74103805e 0x10b424080cc831f)))) (q (q (w 0x1b4a0dfc1d305f2 0x5540c8406f80de 0x18c0c4807e8383 0x29409e86e313fe) (w 0xbc41c683850c4a 0x10d430586f90292 0x1c473870f0e02 0x7040788067005e)) (w 0x638322 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,27202970889757340920266758),(2,7932937721842857205875),(3,1761313),(6,871610743514892102018579824667),(7,1950094375933706254),(8,121510666362994),(9,1121499123834839191),(10,8671010166568364990578),(11,102814740209757),(12,15705260107),(14,1058472920454586482),(16,131957100593166),(17,1017931725836279922),(19,12550856818),(20,66195809909379998344691827),(22,619037123106316535034809565299),(23,223),(25,4206321569051258912790),(28,1414163272303001611),(30,3357699280767576850446),(31,4362461216),(32,517970587902730272),(34,8191345281056015335538),(35,1085496717712302194),(36,8338914727844826472562),(37,8855495628299160346738),(38,579425761341856577561457639566),(39,708129208706739472801042989074),(40,833264898855452814),(41,105558485549103),(42,1121499123834781831),(44,12081004711),(46,14315218387336159625248),(47,9224430507025579278504),(49,16644571322),(51,12886179873),(55,9597673518),(56,127008761045161),(57,61151262665766718341712733174892470352),(58,74960263824607592638054423),(59,614089292400828640248531665010),(60,1117024664420073655),(61,71032915284526946693070962),(63,131954280898624),(66,13651108582383788711955),(67,292764214966353943),(68,118211594469526),(69,5050914267818050115006633964879987),(72,100953497260546652358967310),(73,534854782287988422920432197780),(74,1035946122064060530),(76,287),(77,14563549216),(78,224854087565334),(79,50031738748942),(80,131953878245434),(81,17181663346),(83,224851805790218),(84,5906235424),(86,7342497225312351914061631659786246),(87,846823530906563873359207784503),(93,50029926727699),(94,1396163716932059174),(95,11437499287489785290790),(96,886442750283000439405181460550),(97,15827707283443756400663),(98,12953428014),(100,7932924206643713990770),(102,8670960626972531286130),(103,127005874192410),(104,131957100593199),(105,102815948431406),(106,1040455772965273766),(107,1121523314097201198),(108,136351656370208),(109,77380439915785704130625651),(110,7140235158587696201030211293863968),(111,1117012566569607200),(112,105565599793213),(113,50031738871840),(114,1384494),(116,1020159310864450057378495684640),(118,16106881056),(119,124523787147847332635566112),(121,619040749994478366864044556444),(122,981886985562406939),(128,414381199336103968),(129,70730278001252015837069426),(130,432),(131,1589832795231322144),(136,86446866914381592246206496),(138,17181401202),(139,123323420500377219753050141),(140,409875948293586967),(142,1035946121862733938),(143,9187564043226314358899),(144,157236269940747),(145,7969862735735947444372),(146,1085473075795337248),(149,1581239),(150,1417262),(151,1058448727105191982),(152,1747455485533708377),(153,16846184635),(154,30830781604984325685723142),(156,8855495628299160141870),(160,157232310468630),(161,157232310468622),(162,157232310435854),(163,12766687287315840819219),(165,252565762649705129088590659594),(166,224306345377817),(167,9224493557421503586418),(168,8634112156672665083962),(169,119859249938454),(171,1080969476168712304),(172,8634112154473641828406),(173,11142315362309506523183),(174,1288059732145324039),(175,986406525491798130),(177,71031291772857637833588850),(178,869297544567668850),(179,869297544567799922),(188,1058472920589369458),(189,479174403896110729694646482841624564531232),(191,1288129554824822810),(195,12765664862997775466555),(197,986372988440338455),(198,619044981382434483103981428850),(199,9224358440629474426894),(201,137455598436544),(202,75263159303789047847223432),(204,127008760848519),(205,93693927983656080322551830),(206,136355549880457),(207,1950199930258128928),(208,8670811987840976789619),(209,16644964582),(212,193520154026016),(214,17531121683048928624328710),(215,132505782403104),(216,1080993118353318063),(217,864786790329311264),(219,75566497788547345719312498),(220,30790016974870),(223,106394143082208534408863776),(225,986394433817034909),(226,579423041849184350846082965619),(228,8633913992245169733770),(230,5167644686),(231,5071147151356616597222010668662899),(235,827019512297700679671448576014),(236,50032745381907),(237,1121525514731479233),(238,75264635128894884081279129),(240,3283862732437419278342),(241,986407080079450226),(243,4243016879570935824406),(244,1099002568590942322),(245,166029410254862),(246,166029410222094),(247,1360112928808026126),(253,1499200),(255,58829979648070),(256,1058472919313989746),(264,3800439154581228929030),(265,213311497658440),(267,1017933926738837618),(269,35738087776288),(270,30239724093462),(272,9224358427989453955211),(275,16845856882),(276,100617462112370),(278,102816485367922),(279,1085489568940515442),(280,30238314774542),(282,1581110),(283,1117016964952383602),(284,6174736416),(288,8523413684433464967307),(289,112443752355270242096283730),(291,67133519155187911042231414372339908647),(296,175926222979104),(299,3154378778),(301,175926223011872),(305,77380439978838298944004277),(306,1499169),(307,1396146124410372118),(308,15200662114419358572576),(311,190221619183627),(313,292764764252356622),(317,8634076146022420430995),(318,1121499123901980838),(320,2147663886),(321,7453272829182474403979),(322,1121502422638174368),(323,120410953375858),(324,75566497802060897743159435),(325,16846119026),(326,14631256091),(329,140753260757211),(330,1035948325248360595),(331,1540278906014588953),(336,136905640812658),(337,409875400350056518),(338,4362567712),(339,16846250098),(342,129208120270962),(343,413),(344,842271545871089778),(345,15705333875),(347,11142108172536586133518),(349,1414163272303001642),(351,124808731189362),(352,117657945956491),(353,7584055384),(356,420),(362,28110587807869520008265734),(369,1121528813870252205),(372,193520221224992),(376,428),(377,118211795902578),(378,120410819158130),(380,193521630543904),(381,66524816007200),(382,120410684416114),(383,292766963275579406),(385,424),(386,2147696662),(387,990912328974811250),(390,157233317101590),(391,202317723697232),(392,463901001343385614),(393,202317723664464),(395,1058449279075868826),(398,47834259308566),(399,36271058496239748084465688),(418,1974318),(420,224306345467980),(423,5192915903818625958335297424515186),(425,1153058407831904440),(426,6174670880),(427,1121515067424546930),(428,15436898419),(432,8338928240844812271730),(439,69823546729544850863652978),(440,50032946708506),(442,1058448728716075162),(443,7584022560),(444,1360143716006092842),(446,3394610785512663023642),(448,183624683593798),(450,48384350666807),(455,58830449360938),(456,360328654267564046),(462,11142315338119445266446),(466,517963990832963606),(471,224307956056145),(473,864793943195303969),(474,12765664863547799822362),(475,986407080079573106),(478,131954281152545),(481,9187564043226314096814),(486,1058470171944280203),(488,27204041035124439351820316),(490,1126024166489366642),(494,986407080079966322),(495,3383355),(502,6936818041063652671602),(503,140753260757106),(504,50031738748950),(505,3394610781114079911995),(509,1017933926738862194),(519,1121520564580032626),(522,75564763627949240576204915),(528,1121523313761656947),(529,995408228329308296),(540,1121511768487010418),(545,75262532168530987465097330),(547,1558374128561651738),(548,119311441690777),(552,986406526230118514),(554,136354006221005),(556,950359589014364275),(559,75566497648920365718945964),(564,9482644387811569066098),(566,9224493557419087405170),(571,119859653066785),(574,12685050024),(579,56628540203022),(580,3154378774),(584,121510733349021),(585,517946946456313882),(586,594282251440225659523716825202),(587,1017933924591100018),(593,5071181823954766790326662043091059),(595,1058473471284396146),(600,224308023312483),(606,981904029939548275),(612,24696987752),(615,3408064),(619,1080983769819512859),(620,1360145915297783822),(624,75566719221539875881320620),(629,12215058455),(633,846853145309220564801958363154),(634,12953559197),(637,131956025802833),(655,126454038577185),(659,136903762042904),(667,157233317150742),(724,193522167259168),(725,508957338582122518),(733,213856219643910),(737,222652312666118),(738,224851335921670),(740,3449143),(743,3547451),(765,3547447),(773,12886147105),(774,3547457),(786,3514703),(791,3449175),(792,3514711),(793,11585037196439035723823),(798,3514715),(808,3449191),(809,3481959),(810,127008761258150),(812,3416427),(822,3449203),(831,8191340768108727459987),(864,12081029288),(901,100609676402720),(914,1044962121572802695),(935,126456722931745),(936,1035947773545725979),(945,12953485484),(950,3547423),(951,1058448728514674830),(968,1044962122311065775),(970,103914385440826),(973,3514721),(975,3481935),(977,102814874558598),(980,3481903),(986,3547439),(987,1040432131183337622),(989,3514655),(992,12953485358),(993,12953395246),(994,213310893555784),(1007,194069171585038),(1008,3416411),(1012,121508719665298),(1013,1044962120432017583),(1014,1040432130981970062),(1017,13208413754460270542886),(1019,1035930179346415643),(1022,16644751449),(1025,8486484158686758821927),(1038,3481963),(1057,9224358431288592777373),(1064,9224371956382669840538),(1066,124807925784691),(1071,75566497802060897743159500),(1076,1581102),(1093,75566534713553545852207242),(1099,137455665397953),(1100,137455665553630),(1108,1288077325875019802),(1112,842269349062525062),(1114,1121523315976364201),(1123,75566534695549045162262733),(1131,1040455773099180166),(1137,3210111812980367835146),(1142,1504264404861640718),(1143,9224453029973129404618),(1156,15090940898555117887506),(1159,1277985),(1161,1630361895557636173),(1163,8523395679932774531207),(1166,1058449279075721355),(1169,1126002723596443818),(1170,1058452027854921882),(1174,8560329705972183711912),(1177,1540294300318351379),(1178,136903762043084),(1180,1121528814138802395),(1198,10470228001),(1202,1572897),(1207,75566055066682432951656602),(1208,1288077325875019790),(1210,121510599155912),(1219,981902378725490711),(1220,12618090910408166268950),(1221,12618090910408166268998),(1223,1121523315305357481),(1234,224854087524358),(1236,1126002723327918234),(1256,105565801308316),(1281,183626025746446),(1282,1540279456911474743),(1285,75566497802060347382907018),(1288,14631010397),(1290,56826413423925238221193367),(1303,9482747978299311702166),(1313,137455128527041),(1317,15435751495),(1321,9482684926257677164683),(1325,70730536269184798213693594),(1338,842273747646120104),(1340,7859263338288086687922),(1345,8670969634171383144587),(1358,1040432681274720431),(1366,136901614297260),(1373,828762948898177171),(1383,183623408468015),(1408,213858971246598),(1421,213858702778378),(1441,12953485480),(1444,103916399558813),(1445,183623811121199),(1453,1126002722790916142)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2570397 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b8a067c28d019d 0x33c078c6f30436 0x4f6034815c819f 0xd02063c0c70239) (w 0x784214831f0686 0x10b424180a50016 0xfc404f83710242 0xec43dd80a906aa)) (q (w 0x159c002872d05e2 0x1b4c01780ff0806 0x18c06786f301c6 0xd244c5411d835e) (w 0x2c05988e30b8a 0x27c1b88483006e 0x3fc080818707e2 0xbc431e86310de6))) (q (q (w 0x5ea01bc11d0e1e 0x1c5a08ec70f0866 0x3040044037806e 0x10b421480c90652) (w 0xddc32880a500c2 0x1c8416483f1013e 0x31c01783ef0e5a 0x27c07186d2813f)) (q (w 0xfc40618376813f 0x121439683b105e2 0x27c060c70f0202 0xdc0d780cf0de6) (w 0x1eec0f0804e806f 0xbc41f8837703b2 0xe44242806500d2 0x6439683b107e6)))) (q (q (q (w 0x1bcc12f840301fe 0x6bc01b86f30182 0x189a01bc0f10e2e 0xb8c1d38b4b001e) (w 0x22d42d9826302da 0x132c19487910da6 0x24e2007c4df0566 0x1ac007404f805e)) (q (w 0x13c15987910da6 0xa4c159400f89be 0x16cc01b800f023e 0x11ea007c02f00c6) (w 0x384083404f91de 0x27e240849105f2 0x12ec2b380e90e59 0xabc302800f0de6))) (q (q (w 0xa2c44c400f80c6 0x27c39640c1805e 0xc8c225836e813f 0x60402640c38642) (w 0x63c030806b0da6 0x30404f83070e5a 0x30c00a82870516 0xbd41a7401580c6)) (q (w 0x195400f8327145e 0x240c284a70402 0x17c1b6837302f2 0xab445a849708da) (w 0x8a4360401f8516 0x28c273857d153a 0xc00d81c880bf 0x60402f87eb067e))))) (q (q (q (q (w 0xfc369405f803e 0x54031805f013f 0xbe202fc037001e 0x28e39683b10fbe) (w 0x4245568a5b1539 0x1343f681c903a2 0x120424c80a300c2 0xb02026c02f0302)) (q (w 0x2454e87b7053a 0x13442f82fd057e 0x1e443f583290676 0x139419183210516) (w 0x30402f809f005e 0x3c00a8063003e 0xd24020400f806e 0xb5404285c4802b))) (q (q (w 0x29c0a2830500d2 0x1bb40a88913029a 0x1a5c01883cd0882 0xa54002808b0012) (w 0x2a4216835506b2 0x19b417887bb0142 0x18c432c811d0592 0x1b4c1f486450c4a)) (q (w 0x2a415782f1099e 0x1bbc050803f06aa 0x7e22d80630dd6 0xabc2b380ef0e35) (w 0xec404883768063 0x189414080a50e5a 0x532020c02f05e2 0x244c35481e1013a)))) (q (q (q (w 0x10b40458729095a 0x136076872d06ee 0x19402683cd0011 0xd64002804100d2) (w 0xc42678659052a 0xdc0078125003e 0x49400f81b300c6 0x52002c037001e)) (q (w 0xa040a180b7134a 0xc617887bb039a 0x5408d83a907a1 0xf4200ac32f02ae) (w 0x191400a83b1022e 0x1942e2832f055e 0xcbc499803100d2 0x1c3c39082f10c62))) (q (q (w 0x116c092801f000a 0x2262002c00f006e 0x78c0814015805e 0xbe40df842d0902) (w 0x31c396828706ee 0x141458015001e 0x18c1578645006e 0x2cc4848348803f)) (q (w 0x1c8419780330702 0x1cb41d8837705f2 0x1914312801f0e1e 0x3c22d82af05e2) (w 0xdc002828b002a 0x1bca002c6e300c6 0x21a2002c0050436 0x3e17887bb0a6e)))))) (q (q (q (q (q (w 0x149c1ab898f1685 0x3a00fc00f0156 0x7e00f870f0172 0x7c018c12b01bd) (w 0xcc03a86e88067 0x7e00f812b02a6 0x7c07a825710d1 0xaa4354401f8256)) (q (w 0xee429885510b0a 0xb243368527084a 0x1c3c01780a50b6a 0x87c00780b90156) (w 0x23406d4033803e 0x10b415484250246 0x2ac08c870f0d2e 0x1ba400780a50172))) (q (q (w 0xbc00f85b50066 0x172018c031003f 0x1d405d85bb0426 0x16a40d4813d0242) (w 0x7c01886f10dd2 0xabc17886450f76 0x7e09586e30256 0xc60178591118d)) (q (w 0x187c0a584d906d5 0x95c0e689a501f6 0x4143da886900d6 0x2c405c845b0976) (w 0x3c00f86f3016a 0x1714258400f846a 0x5e200fc1ab071e 0xdfc16a403388aa)))) (q (q (q (w 0xb0c1958331140a 0xec1788631070a 0x170c3278246806f 0xaec07b89a5034e) (w 0x87c24986330072 0x4142e782c90cda 0x4ec15b403982e2 0x80c369803903ce)) (q (w 0x6e42e487b5017e 0x1c3c05c82c9020a 0x4ac371821f000e 0xe637984bb001e) (w 0x28141b1842f0f89 0x11fc27983b90656 0x2c044d2835f0c56 0x3dc1ce8171003e))) (q (q (w 0x2e4075813b01f6 0x1ed417886310e52 0x116c003870f020a 0x2e410e802f0516) (w 0xe425d80070e1e 0x4ac00786e30da6 0x2e4146821c803f 0x1b8c00f80070e1e)) (q (w 0x7e369800f0256 0x7ba026c02f009d 0x19540b782670572 0x4ec026836d064e) (w 0xb242e480b901d6 0x1c38781050f6a 0xab436980b9061a 0x1c3c17887bb054e))))) (q (q (q (q (w 0x3c03d86e3000e 0x1360958039003e 0xd7c19482411115 0x135c27d8a031696) (w 0xc34369813b01fe 0x2e417887bb0c4a 0x1c387812b0dc6 0xa9c15686d3001e)) (q (w 0x80c0268039003e 0xe4023801e801f 0x1bcc101802f001e 0x1ca40ad8720801f) (w 0x8d436981050f6a 0xf9c1e3401f801e 0x7a01cc5330a5e 0x121c257401f8406))) (q (q (w 0x2694327862b0072 0x19b427b80f7027e 0x122405c80b508b6 0x1b4c164821f003e) (w 0x80c36982570406 0x13609f84868073 0x3fc3a8880304ce 0xb242e486d30256)) (q (w 0xe412b821f001e 0xde201cc2030da6 0x62c244404f8572 0x1d4202ec25701d6) (w 0x99a02fc00f009a 0x1d44401805f009e 0xb242e4812b01fe 0x95c00781050f6a)))) (q (q (q (w 0x80c369803900ba 0x1ac0eb82f88073 0x1b4c07580f50b22 0x19143128257005e) (w 0x1b7c36983df05e2 0xe400f82030256 0x10d401b8a028073 0x1ca027c71b0e3e)) (q (w 0x24c01583530252 0x11fc23d896f085a 0xec4501835f006e 0x1c6c28f87f70552) (w 0x1984371870f0292 0x1c1788625055e 0x4ec075800f0256 0xc42015c02f0b6a))) (q (q (w 0x13a01bc1730336 0x1894371870f0056 0x3c095800705e2 0x2e409d80370276) (w 0x7c2c886e30e1e 0x80c16485c90da6 0x3e0958039000e 0x2e417887bb0619)) (q (w 0x80c369800f003f 0xe437180070e1e 0x1b4a007c28d0256 0x1c3c0078203003e) (w 0xe409586e3000e 0xbc023400f842a 0x3e00786f2803f 0x1940a1803b1405))))))) (q (q (q (q (q (q (w 0xde01784288057 0x11ea01cc02f0b45 0xbc23a4047805e 0x1760178424809f) (w 0xd8202fc02f10a1 0xbc48b4063805e 0x1ce01783ee80cb 0x2a0a03ac02f1415)) (q (w 0xbc33f407b805e 0x22e0178494810b 0xa2203cc02f00f1 0xbc521408d805e) (w 0x24e01781c48123 0x9ea04ec02f0945 0xbc44b409f805e 0xb6017802c8143))) (q (q (w 0x632051c02f045d 0xbc07940a7805e 0x2ae01781da8153 0x282017c02f0089) (w 0x1fcc0574045854e 0x2ce0ba86d2815f 0x1b4a05bc1bd0da5 0x7940e340bb8306)) (q (w 0x3060fa86d2817f 0x1b4a061c1bb0da5 0x7cc36940c78302 0x1b603686d28193) (w 0x1b4a067c1770da5 0x79449640db83e2 0x38620a86d281bf 0xf0a071c76f0da5)))) (q (q (q (w 0xfb436940e983ca 0x3be39286d281db 0x1b4a049c1e50125 0xdd436940f1862e) (w 0x27e0f2809e81e7 0x1b4a07ac2210da5 0x58c369407180e2 0x3ee0d886d281ef)) (q (w 0x117a07fc2830da5 0x22c4369410183ca 0x14602886d28207 0x1a9a083c0070e1d) (w 0x19441978297015e 0x2be08382c90c5e 0x1c3a084c3b50e1d 0x1c0a06ec1bf01ba))) (q (q (w 0x160078005001e 0x16002800f12c9 0x1c8439680dd06ed 0x1894157864509ee) (w 0x842007c45b05e2 0x1bf447680b900d2 0x1a61788625020e 0x674253819701bd)) (q (w 0xa2c0a740dd855a 0x45e152870281bf 0x1201cc5910071 0xd6407d4119856a) (w 0x1f0c0b6411d800a 0x1405b80c502ce 0x64a062c11d0e06 0x14062830b0b2a))))) (q (q (q (q (w 0x4bc03780f6818b 0x3e08e800e81ef 0x3c033810b01ed 0x474022803914a6) (w 0x210a007c005018a 0x19c201cc0050b2a 0xee418282431636 0xd7c023804f01d6)) (q (w 0x12b424083e9071e 0x1c841bb82f90056 0xabc32285950dc6 0xc0c3cf81050eda) (w 0x11e00282c90cda 0xb5c070845900e9 0x13e00285951352 0x12062c22b0009))) (q (q (w 0xb9400240e1845a 0x476175800481ef 0x1208fc5930009 0xac400240b7816e) (w 0x43e08780048247 0x12086c10d0009 0xb2c002410b8216 0x4a61678004824b)) (q (w 0x12097c2d30009 0xb34002413b85ae 0x5162ca8004827f 0x120a5c2270009) (w 0x30c00240d381a6 0x5360da80048187 0x1e520a7c2ed0009 0x45400241518232)))) (q (q (q (w 0x54e48e8004822b 0x120abc9250009 0xa4002415b881e 0x57608c81ac8053) (w 0x120b1ca150009 0x2d6c00240e381c6 0x5d6491800482e3 0x120bbca750009)) (q (w 0x214002407b80f6 0x5e621c8004810b 0x20bdc4690009 0xecc00240018232) (w 0x60e3d180048303 0x12076c0ed0009 0x3cc00240f181e2 0x616221800481e7))) (q (q (w 0x120c3cb490009 0x3d4002409f813e 0x62613e800481eb 0x12009c0130009) (w 0x8c0024017802e 0x28e05180048047 0x120b2c1650009 0x3ec002416782ce)) (q (w 0x62e0e1800481f7 0x120c6c2850009 0x26a4002418f846e 0x40608080048323) (w 0x12081c1030009 0x4e40024193839e 0x15602a80048273 0x12099c1330009)))))) (q (q (q (q (q (w 0x68400241118222 0x12e0258004832f 0x2b2002c0270009 0x3c39440278232) (w 0x2b4023872c815b 0x25940d281a30ace 0xa9403f40ad90d2 0x198428781cb061e)) (q (w 0x564299407f855e 0x20605880810106 0x11c01a807f02b9 0x50c00585670e52) (w 0xc1404081050eda 0xb24336804f01d6 0x68c43480ad0e5a 0x2e4348965001e))) (q (q (w 0x51410b8125036d 0xee4525831c806b 0x2e445480eb00ea 0x1b8c082876d028a) (w 0x12d406180350e1e 0x2201ac00b001e 0x5141438049014e 0x15941ea808c808f)) (q (w 0x7a41438145008e 0xd440ca404787f6 0x53c09383dd02da 0x1fa40548935064e) (w 0xbc02f80030196 0x51409781b708a2 0x26c0f1402f850e 0x37c017810f0246)))) (q (q (q (w 0x12410b83fb008e 0x2c00784b50e5a 0x364387402f806a 0x274412d8150808f) (w 0x4bc09d87c105b2 0x3ac0bf4049828a 0xabc302870f0092 0x11c0ad81050eda)) (q (w 0x3c25a8035005e 0x21a44b2400b8016 0x3e03c800b8016 0xbe14d80b30311) (w 0x5b414880db1575 0xbc06980550206 0x15201ac00b001e 0x3d40868009025a))) (q (q (w 0x3c01a81450276 0x4b40bb40358016 0x3c0178035008f 0x3940b6400b8016) (w 0x4143b6817e801f 0x2e1a2800a806b 0xabc39683b104d1 0x1c0c0aa87030e62)) (q (w 0x764013404990d2 0x12b4015813d004f 0x1c5c39087290032 0x1db41ac80fb0e5a) (w 0x20741788625020a 0x1302015c6e30606 0xc1418f8261068e 0xbe40d4800d0906))))) (q (q (q (q (w 0x1db438b872106ee 0xbc43128645020a 0x9fc15783030ca6 0x12ac082860d04a2) (w 0x159c396840301f6 0xac02287030dc6 0x442006c0490016 0x1b8c006870f0132)) (q (w 0x7642dd8130801b 0xddc090813d05f2 0x4143b687290032 0x1cb438b82af0c8a) (w 0x36005800d0dc6 0x5543a7806908ed 0x34371800b10d2 0x12b4013400d868a))) (q (q (w 0x207439087290032 0x4143b681210606 0xdc25e8088804f 0x341a280788057) (w 0x47c00a80fa806f 0x5b41488188802b 0xbe01780d30192 0xec40ff8333004d)) (q (w 0x1cb439087290e2e 0xdc1ac80150016 0xd941514027868a 0x1d3c23b832f077e) (w 0x5401381070e52 0x34095800b06b2 0x160068005006e 0x6440b880590181)))) (q (q (q (w 0x36069800e8017 0x45a00ac0e5008d 0xd4387402785b2 0xde085890e806b) (w 0x116087810d0011 0x11e04780970111 0x13e05d806f0181 0x1cb2024c3450091)) (q (w 0x135415786610992 0x2dc15980db099a 0x4b40b64055800a 0x5140c880e500b3) (w 0x65c007405f80aa 0x1a605e86e2801f 0x3c159807100b1 0x27440784059800a))) (q (q (w 0x12408f80a101e6 0x10b4174406f80b2 0x4fc0b1845900ba 0x1c402c8a1108fa) (w 0x1e6c02a80050566 0x16602f806f05e2 0xacc038847d027d 0x17602a800500de)) (q (w 0x17403ac21900d1 0x17ec38788d702de 0x1bc159810500b2 0x25d407f4059800a) (w 0x2449a8057026e 0x16742c2858309ca 0x1a202bc0050092 0x15c38788d702de)))))))) (q (q (q (q (q (q (w 0x93c12481050bf6 0x4fc10c80c5049a 0x6440998005023a 0x45a02bc05500b2) (w 0x8e202ec2d901ee 0x9242c2842d1422 0x167402e813f049e 0x17c02c80570322)) (q (w 0xaa02bc0550092 0x1840718855008e 0xc143dd80a50286 0x261a015c0eb05e2) (w 0xc1401587e10212 0x284407d80eb099e 0x111a015c11f0142 0xac07582f10c7a))) (q (q (w 0x12402b80450306 0x28400780668057 0x1d409f400f823e 0x17ec0b78187008f) (w 0x19a02bc107020a 0x235c02b805990d2 0x1c00782b300e2 0x12402a804f0056)) (q (w 0x2840c0400f800a 0x154027802b023e 0x16202bc0050092 0xac007805d8306) (w 0x3e0028055009e 0x15408f80570321 0x4740234057801e 0x1c46b816f020e)))) (q (q (q (w 0x17ec02c80050566 0x13c015800f020a 0x17402b800500aa 0x1402a804f0056) (w 0x4ec0368122801f 0x3c0a5800d0016 0x6c06b847c8057 0x34097800b0056)) (q (w 0x3c0a580050092 0x10c06780c08017 0xbdc094812302da 0x60c096814b000a) (w 0x2c024814b0142 0x34027800f001a 0x9c076400b800a 0x2c0b4814b0142))) (q (q (w 0x1c5a006c00f0092 0x13142c3842d06fa 0x10c00b81750182 0x140c28103008a) (w 0xee4150815b0296 0x5e0bc809701d6 0xc4c334876d0281 0x16c1cb80a5074e)) (q (w 0x13942bd832700ca 0x3bc179801109aa 0xdec08a80490e5a 0x67a008c0050006) (w 0x29e4381810504f2 0x474085801107b6 0x5ac28c80e1022a 0x3400b809701d6))))) (q (q (q (q (w 0x28400581790272 0x3c00280490296 0x44c14380348023 0x25c00b80030022) (w 0x2c0bc800d01d6 0x772001c00f0092 0xc487860b023a 0x28400580e10542)) (q (w 0xd14024800f0296 0x31c00a82768007 0xbfa005c003000a 0x4c09f82d90c16) (w 0x7ec095800b014a 0x1440178061053a 0x12406381890522 0x9ca005c003000a))) (q (q (w 0x7ec095860b00c2 0x2c075829d04f2 0x1240c4829100a2 0xe0028003018e) (w 0x16140804d0285 0x12005c06b090d 0xc03582f10f76 0xa002c6e30e42)) (q (w 0x2e37187210016 0x7aa006c03f0e05 0x7b2007c3030f52 0x1043874011810e) (w 0x282009c2810172 0x1ed40084015823e 0x4600181050502 0x47c00bc0910e05)))) (q (q (q (w 0xc03580110026 0xa40d2800e8023 0x1c0c0108003013e 0x1eec0a180eb007e) (w 0x44035800305e2 0x48409a400f8006 0x6438b8acf0742 0x51417d80168027)) (q (w 0x189425d87310026 0x2d4058800312e2 0x3a417887bb0502 0x3c03582b30006) (w 0x3e00880030016 0x4638b87fd1311 0x7ea007c00f0dc5 0x3c009c0030e16))) (q (q (w 0xb403e8000801f 0x14c1af803b0662 0x19c08d83b11406 0x3ac22d8107000e) (w 0x8c417886250003 0x3c08380b90006 0xebc01e4017823e 0x1934257852d07d6)) (q (w 0xc7419885c30b8a 0xe9407c80fd0cda 0x1bdc11882c9077e 0x2e4001806b002e) (w 0x55427b800f020e 0x3c3718015077a 0x418640178976 0x18943dd806b0dfa)))))) (q (q (q (q (q (w 0x214016400185e2 0x12440b7865509fe 0x13d410c819304ce 0x524085818b0072) (w 0x243c08f86e3000e 0x47c37180b90002 0x3c08381050bf6 0x2e400840018006)) (q (w 0x41c17886310dc6 0xeac01e4011800e 0xc74137843111c6 0xefc1d2814700d6) (w 0x1eec38b872d0e62 0x66178863d0c62 0x5c00780010021 0x62000c00f02aa))) (q (q (w 0x4608386e30172 0xe404e814d0125 0x243c04f81450216 0x3c00080070e06) (w 0x6345a140018006 0x1c0c21080178292 0x3c0008011001e 0x600781550006)) (q (w 0x55400082150e05 0x3a000c00b001e 0x5a000c00104ca 0x1224001400b841e) (w 0xc2758488801f 0x182c009860b0023 0x4c09580108027 0x5e0b3816c8023)))) (q (q (q (w 0x18c1b6817d01a9 0x42c070808b02da 0x415680130316 0x138419280768033) (w 0xab40c780090032 0x4400380010296 0x6600984f502a6 0x6428f8173015d)) (q (w 0x85409586e30006 0x444ae800b0412 0x3843b1400b8026 0x52c001800b0202) (w 0x257410484f50002 0x402005c0130022 0x48a008c0e101ee 0xa1c10b801d00f6))) (q (q (w 0x16aa009c001055a 0x6606680a50902 0x3e38780b9001d 0xeda00dc0010229) (w 0x6600080030032 0x22007c00f0dc5 0x4156801d0046 0x25940068002803b)) (q (w 0x58418c80e6801b 0x28c06e80730016 0x3409580030002 0x8600480330332) (w 0x12c00980ab02f6 0x340518073055a 0x440b640138002 0x52c001820f0412))))) (q (q (q (w 0x5b2008c00d0002 0x4087802382ca 0x2fc00b4027801a 0xc1078209004e) (w 0x4c00840178002 0x112421180308023 0x2400c815f004a 0x25400f807b0e5a)) (q (w 0x440008007050e 0x1e005800d02c2 0x55c0b287630019 0x3a004c00d0002) (w 0x1e006812b000e 0x5c00380370011 0x740104007801a 0xab40258015031e))) (q (q (w 0x1400680010146 0x8a002c00d0256 0x411880eb02ae 0xc03580b9001a) (w 0x3409586e3020e 0x60068005041e 0xa002c5b70035 0x6003800101a2)) (w 0x80050019 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h61 h62 h72 h79 h88 h95 h97 h103 h112 h119 h123 h126
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u24 := (R u88 Z1182 88)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3980 u62 62) u79 79) u126 126)
  have u17 := (R (R Z4015 u62 62) u126 126)
  have u81 := (R (R Z4016 u62 62) u126 126)
  have u33 := (R (R Z4101 u62 62) u126 126)
  have u39 := (R (R (R Z4113 u62 62) u103 103) u126 126)
  have u48 := (R (R (R Z4140 u62 62) u112 112) u126 126)
  have u50 := (R (R Z4151 u62 62) u126 126)
  have u114 := (R (R Z4152 u62 62) u126 126)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2570397 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u88 Z1215 88),(R u98 Z2163 98),Z3596⟩,⟨(R u1 Z420 1),Z1401,Z2329,Z3868⟩,⟨Z643,(R u63 Z1568 63),(R Z2747 u119 119),Z4077⟩,⟨Z961,(R u34 Z1916 34),(R Z3118 u123 123),Z961⟩⟩,⟨⟨(R u65 Z130 65),(R Z1256 u17 17),Z2214,Z3680⟩,⟨(R Z509 u66 66),Z1433,(R u48 Z2453 48),Z3935⟩,⟨Z703,(R u98 Z1735 98),(R Z2880 u55 55),(R (R Z4157 u62 62) u126 126)⟩,⟨(R u82 Z1011 82),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u127 Z3255 127),(R u82 Z1011 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1288,(R u48 Z2241 48),Z3745⟩,⟨Z546,(R Z1473 u61 61),(R (R Z2620 u55 55) u59 59),Z4017⟩,⟨(R (R u15 Z747 15) u47 47),(R (R Z1795 u97 97) u103 103),Z2956,(R (R u15 Z747 15) u47 47)⟩,⟨Z1069,Z2077,Z3321,Z1069⟩⟩,⟨⟨Z300,Z1349,Z2285,Z3826⟩,⟨Z613,Z1512,Z2679,Z4048⟩,⟨(R u72 Z820 72),(R u39 Z1854 39),(R (R Z3012 u114 114) u126 126),(R u72 Z820 72)⟩,⟨(R u82 Z1120 82),(R Z2116 u97 97),Z3467,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u88 (R u72 Z1222 72) 88),(R (R Z2191 u47 47) u59 59),Z3617⟩,⟨(R u65 Z437 65),Z1412,(R u48 Z2342 48),Z3882⟩,⟨Z653,(R u63 (R u15 Z1573 15) 63),Z2751,Z4120⟩,⟨(R Z965 u81 81),(R u98 Z1937 98),(R Z3122 u123 123),(R Z965 u81 81)⟩⟩,⟨⟨(R u72 Z184 72),Z1265,(R Z2221 u123 123),Z3697⟩,⟨(R u15 Z517 15),Z1439,(R u48 (R Z2460 u47 47) 48),(R (R Z3939 u62 62) u126 126)⟩,⟨Z715,Z1746,(R Z2906 u119 119),(R (R Z4161 u62 62) u126 126)⟩,⟨Z1027,(R u48 (R u39 Z2013 39) 48),(R u63 (R u48 Z3270 48) 63),Z1027⟩⟩,⟨⟨(R u65 Z237 65),(R u82 Z1316 82),Z2253,Z3763⟩,⟨Z558,Z1481,Z2636,Z4024⟩,⟨Z777,(R u34 Z1810 34),(R Z2960 u123 123),Z777⟩,⟨(R Z1074 u81 81),(R Z2088 u33 33),Z3333,(R Z1074 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1369,(R (R Z2302 u47 47) u61 61),Z3832⟩,⟨Z617,Z1529,Z2690,Z4055⟩,⟨(R u82 Z907 82),(R u39 Z1868 39),Z3085,(R u82 Z907 82)⟩,⟨(R (R Z1151 u24 24) u55 55),(R u34 Z2128 34),Z3524,(R (R Z1151 u24 24) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u88 Z1226 88),Z2197,Z3632⟩,⟨(R u65 Z446 65),Z1424,Z2364,Z3886⟩,⟨(R Z665 u79 79),(R Z1630 u24 24),(R (R Z2779 u50 50) u62 62),Z4127⟩,⟨(R u18 Z985 18),(R u98 Z1948 98),(R u127 Z3164 127),(R u18 Z985 18)⟩⟩,⟨⟨Z194,Z1273,Z2226,Z3722⟩,⟨(R u15 Z524 15),Z1444,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3950⟩,⟨Z719,(R u39 Z1764 39),(R (R Z2935 u59 59) u61 61),(R (R Z4167 u62 62) u126 126)⟩,⟨Z1052,(R u48 (R u39 Z2019 39) 48),(R u63 (R u48 Z3274 48) 63),Z1052⟩⟩,⟨⟨(R u72 Z275 72),(R u82 Z1325 82),Z2265,Z3787⟩,⟨Z565,(R Z1496 u95 95),(R (R Z2645 u119 119) u123 123),Z4032⟩,⟨(R u15 Z783 15),(R u98 Z1829 98),Z2965,(R u15 Z783 15)⟩,⟨(R u88 (R u82 Z1103 82) 88),Z2096,Z3341,(R u88 (R u82 Z1103 82) 88)⟩⟩,⟨⟨(R u72 Z384 72),(R (R Z1390 u95 95) u123 123),Z2315,Z3842⟩,⟨(R u15 Z621 15),Z1540,(R Z2696 u114 114),Z4063⟩,⟨Z934,Z1888,(R Z3096 u59 59),Z934⟩,⟨(R u88 Z1156 88),(R u98 Z2148 98),Z3560,(R u88 Z1156 88)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1235,Z2203,Z3641⟩,⟨(R u65 Z452 65),Z1428,(R (R Z2381 u112 112) u126 126),Z3925⟩,⟨(R Z670 u79 79),(R u88 Z1650 88),(R (R Z2801 u114 114) u126 126),Z4153⟩,⟨(R u82 Z1000 82),(R u39 Z1962 39),(R u63 Z3236 63),(R u82 Z1000 82)⟩⟩,⟨⟨(R u1 Z211 1),(R Z1282 u81 81),Z2233,Z3737⟩,⟨(R u15 Z531 15),Z1464,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3957⟩,⟨Z723,Z1781,Z2945,Z723⟩,⟨Z1059,Z2064,(R (R Z3316 u112 112) u126 126),Z1059⟩⟩,⟨⟨(R u72 Z287 72),(R u82 Z1332 82),(R Z2275 u112 112),Z3803⟩,⟨Z600,Z1500,Z2655,Z4040⟩,⟨(R u48 Z796 48),(R u98 Z1840 98),Z2994,(R u48 Z796 48)⟩,⟨(R u88 (R u82 Z1113 82) 88),Z2109,Z3462,(R u88 (R u82 Z1113 82) 88)⟩⟩,⟨⟨(R u88 (R u72 Z399 72) 88),Z1394,Z2325,Z3858⟩,⟨(R u15 Z631 15),(R u63 Z1557 63),(R (R Z2721 u55 55) u61 61),Z4073⟩,⟨Z951,(R (R Z1901 u97 97) u103 103),Z3112,Z951⟩,⟨(R u88 (R u72 Z1211 72) 88),(R u98 Z2157 98),Z3578,(R u88 (R u72 Z1211 72) 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u88 (R u72 Z1216 72) 88),Z2170,Z3613⟩,⟨(R u1 Z421 1),Z1404,(R u48 Z2330 48),Z3875⟩,⟨Z650,(R u63 (R u15 Z1569 15) 63),(R Z2748 u119 119),(R (R Z4078 u62 62) u126 126)⟩,⟨Z962,(R u34 Z1922 34),(R Z3119 u123 123),Z962⟩⟩,⟨⟨Z139,(R Z1260 u17 17),(R Z2217 u123 123),Z3684⟩,⟨(R Z510 u66 66),Z1436,(R u48 (R Z2456 u47 47) 48),Z3936⟩,⟨Z704,(R u98 Z1736 98),(R (R Z2883 u24 24) u55 55),Z4158⟩,⟨(R u82 Z1012 82),(R (R (R u39 Z1983 39) u47 47) u55 55),(R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127),(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1297 18),(R u48 Z2242 48),Z3756⟩,⟨Z547,Z1478,Z2623,Z4018⟩,⟨(R (R u15 Z748 15) u47 47),Z1799,Z2957,(R (R u15 Z748 15) u47 47)⟩,⟨(R Z1070 u81 81),Z2080,Z3325,(R Z1070 u81 81)⟩⟩,⟨⟨(R u15 Z314 15),(R Z1363 u59 59),(R (R Z2297 u47 47) u61 61),Z3829⟩,⟨Z614,Z1514,Z2680,(R (R Z4049 u62 62) u126 126)⟩,⟨(R (R Z826 u79 79) u112 112),(R u39 Z1855 39),(R (R Z3016 u114 114) u126 126),(R (R Z826 u79 79) u112 112)⟩,⟨(R u82 Z1121 82),(R u34 Z2119 34),Z3488,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u88 Z1223 88),(R (R Z2193 u47 47) u59 59),Z3618⟩,⟨(R u65 Z440 65),Z1413,(R u48 Z2344 48),Z3883⟩,⟨Z654,Z1606,(R Z2752 u119 119),Z4121⟩,⟨(R Z966 u81 81),(R u98 Z1938 98),(R u127 Z3161 127),(R Z966 u81 81)⟩⟩,⟨⟨(R u72 Z185 72),Z1267,(R Z2222 u123 123),Z3706⟩,⟨(R u15 Z518 15),Z1440,Z2488,Z3944⟩,⟨Z716,(R u39 Z1751 39),Z2912,Z4163⟩,⟨Z1038,(R u39 Z2014 39),(R u63 Z3271 63),Z1038⟩⟩,⟨⟨(R u65 Z238 65),(R u82 Z1319 82),Z2257,Z3764⟩,⟨(R Z559 u79 79),Z1490,(R (R Z2641 u119 119) u123 123),Z4028⟩,⟨(R u15 Z778 15),(R u34 Z1813 34),(R Z2961 u123 123),(R u15 Z778 15)⟩,⟨(R u18 Z1081 18),(R Z2089 u33 33),Z3335,(R u18 Z1081 18)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),Z1370,Z2303,Z3835⟩,⟨Z618,Z1532,Z2691,Z4059⟩,⟨(R u82 Z910 82),(R Z1877 u33 33),Z3091,(R u82 Z910 82)⟩,⟨(R (R Z1153 u24 24) u55 55),(R u34 Z2131 34),Z3536,(R (R Z1153 u24 24) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u88 (R u72 Z1227 72) 88),Z2198,Z3633⟩,⟨(R u65 Z447 65),Z1425,(R (R Z2376 u112 112) u126 126),Z3918⟩,⟨(R Z666 u79 79),(R Z1631 u24 24),Z2782,Z4129⟩,⟨(R u88 (R u82 Z997 82) 88),(R u98 Z1949 98),(R u127 Z3165 127),(R u88 (R u82 Z997 82) 88)⟩⟩,⟨⟨(R u1 Z205 1),Z1274,(R u48 Z2228 48),Z3726⟩,⟨(R u15 Z525 15),Z1446,Z2525,Z3951⟩,⟨Z720,(R u39 Z1765 39),(R (R Z2938 u59 59) u61 61),Z720⟩,⟨Z1053,(R u48 Z2025 48),(R u127 Z3295 127),Z1053⟩⟩,⟨⟨(R u72 Z277 72),(R u82 Z1328 82),Z2269,Z3789⟩,⟨Z593,(R Z1497 u95 95),(R (R Z2646 u119 119) u123 123),(R (R Z4033 u62 62) u126 126)⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1836 98),Z2969,(R u48 (R u15 Z784 15) 48)⟩,⟨(R u82 Z1107 82),Z2102,Z3424,(R u82 Z1107 82)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),(R Z1391 u123 123),Z2319,Z3848⟩,⟨(R u15 Z622 15),(R Z1548 u126 126),(R Z2697 u114 114),(R (R Z4064 u62 62) u126 126)⟩,⟨Z935,Z1898,Z3109,Z935⟩,⟨Z1167,(R u98 Z2151 98),Z3561,Z1167⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1236,Z2205,Z3644⟩,⟨Z486,Z1429,(R u127 Z2420 127),Z3929⟩,⟨Z671,Z1651,(R (R Z2804 u114 114) u126 126),Z4154⟩,⟨(R u88 (R u82 Z1007 82) 88),(R u39 Z1965 39),(R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63),(R u88 (R u82 Z1007 82) 88)⟩⟩,⟨⟨(R u1 Z212 1),(R Z1285 u81 81),(R u48 Z2235 48),Z3738⟩,⟨Z536,(R Z1469 u61 61),Z2594,Z3958⟩,⟨(R u15 Z726 15),Z1782,Z2946,(R u15 Z726 15)⟩,⟨Z1063,Z2065,Z3317,Z1063⟩⟩,⟨⟨(R u72 Z288 72),(R u82 Z1334 82),Z2276,Z3806⟩,⟨Z604,Z1501,Z2656,Z4044⟩,⟨(R u72 Z814 72),(R u98 Z1841 98),Z2995,(R u72 Z814 72)⟩,⟨(R u88 (R u82 Z1114 82) 88),(R Z2112 u97 97),Z3463,(R u88 (R u82 Z1114 82) 88)⟩⟩,⟨⟨(R u72 Z401 72),Z1395,Z2326,Z3860⟩,⟨(R u15 Z632 15),(R u63 Z1560 63),(R (R Z2722 u55 55) u61 61),Z4074⟩,⟨Z952,(R (R Z1904 u97 97) u103 103),Z3114,Z952⟩,⟨(R u88 Z1212 88),(R u98 Z2158 98),Z3579,(R u88 Z1212 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u88 Z1217 88),Z2174,Z3614⟩,⟨(R u1 Z423 1),Z1406,(R u48 Z2331 48),Z3880⟩,⟨Z651,(R u63 Z1571 63),(R Z2749 u119 119),Z4114⟩,⟨Z963,(R u98 Z1932 98),(R Z3120 u123 123),Z963⟩⟩,⟨⟨(R u72 Z172 72),Z1262,(R Z2219 u123 123),Z3686⟩,⟨Z512,Z1437,(R u48 (R Z2458 u47 47) 48),Z3937⟩,⟨Z707,(R u98 Z1739 98),(R (R Z2884 u24 24) u55 55),Z4159⟩,⟨Z1023,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3264,Z1023⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1299 18),Z2247,Z3758⟩,⟨Z548,Z1479,Z2624,Z4019⟩,⟨(R (R u15 Z749 15) u47 47),(R u34 Z1800 34),Z2958,(R (R u15 Z749 15) u47 47)⟩,⟨(R Z1071 u81 81),Z2083,Z3327,(R Z1071 u81 81)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),(R Z1364 u59 59),(R (R Z2299 u47 47) u61 61),Z3830⟩,⟨Z615,Z1527,Z2681,Z4050⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u39 Z1866 39),(R (R Z3017 u114 114) u126 126),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1129,(R u34 Z2122 34),Z3495,Z1129⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u88 (R u72 Z1224 72) 88),(R (R Z2195 u47 47) u59 59),Z3619⟩,⟨(R u65 Z441 65),Z1421,(R Z2354 u62 62),Z3884⟩,⟨Z663,(R Z1628 u24 24),Z2753,Z4122⟩,⟨(R Z967 u81 81),(R u98 Z1942 98),(R u127 Z3162 127),(R Z967 u81 81)⟩⟩,⟨⟨(R u72 Z186 72),Z1268,Z2223,Z3716⟩,⟨(R u15 Z519 15),Z1441,Z2499,Z3945⟩,⟨Z717,Z1754,(R (R Z2933 u59 59) u61 61),(R (R Z4164 u62 62) u126 126)⟩,⟨(R Z1044 u17 17),(R u48 (R u39 Z2016 39) 48),(R u63 (R u48 Z3272 48) 63),(R Z1044 u17 17)⟩⟩,⟨⟨(R u65 Z239 65),(R u82 Z1322 82),Z2258,Z3773⟩,⟨(R Z560 u79 79),(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),Z4029⟩,⟨(R u15 Z780 15),(R u98 Z1827 98),(R Z2962 u123 123),(R u15 Z780 15)⟩,⟨(R u18 Z1083 18),Z2091,Z3337,(R u18 Z1083 18)⟩⟩,⟨⟨(R u72 Z329 72),Z1381,Z2308,Z3837⟩,⟨(R u15 Z619 15),Z1534,Z2692,Z4060⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1886,(R Z3092 u59 59),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1154 u24 24) u55 55),(R u34 Z2134 34),Z3540,(R (R Z1154 u24 24) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u88 (R u72 Z1228 72) 88),Z2200,Z3635⟩,⟨(R u65 Z449 65),Z1426,(R (R Z2378 u112 112) u126 126),Z3923⟩,⟨(R Z667 u79 79),Z1645,Z2783,Z4131⟩,⟨(R u82 Z998 82),(R u98 Z1950 98),(R u127 Z3166 127),(R u82 Z998 82)⟩⟩,⟨⟨(R u1 Z206 1),Z1277,(R u48 Z2229 48),Z3733⟩,⟨(R u15 Z529 15),Z1447,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3955⟩,⟨Z721,(R Z1770 u33 33),Z2943,Z721⟩,⟨Z1057,(R u48 Z2028 48),(R u127 Z3297 127),Z1057⟩⟩,⟨⟨Z281,(R u82 Z1329 82),(R Z2270 u112 112),Z3800⟩,⟨Z595,Z1498,Z2647,Z4034⟩,⟨(R u48 (R u15 Z787 15) 48),(R u98 Z1837 98),(R (R Z2990 u50 50) u62 62),(R u48 (R u15 Z787 15) 48)⟩,⟨(R u82 Z1108 82),Z2103,Z3445,(R u82 Z1108 82)⟩⟩,⟨⟨(R u88 (R u72 Z396 72) 88),(R (R Z1392 u95 95) u123 123),Z2323,Z3849⟩,⟨Z628,(R Z1551 u126 126),(R Z2699 u114 114),Z4068⟩,⟨Z948,(R (R Z1899 u97 97) u103 103),Z3110,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),(R u98 Z2152 98),Z3572,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1247,Z2207,Z3661⟩,⟨Z497,Z1430,(R (R (R Z2430 u79 79) u103 103) u112 112),Z3930⟩,⟨Z681,(R Z1655 u95 95),(R (R Z2805 u114 114) u126 126),Z4155⟩,⟨(R u88 (R u82 Z1008 82) 88),(R u39 Z1971 39),(R u127 Z3248 127),(R u88 (R u82 Z1008 82) 88)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1286 u81 81),(R u48 Z2236 48),Z3739⟩,⟨Z541,(R Z1470 u61 61),(R (R Z2615 u55 55) u59 59),Z3959⟩,⟨(R u15 Z729 15),Z1792,Z2947,(R u15 Z729 15)⟩,⟨Z1064,Z2067,Z3318,Z1064⟩⟩,⟨⟨(R u72 Z289 72),Z1337,Z2281,Z3813⟩,⟨Z605,Z1502,(R Z2671 u50 50),Z4045⟩,⟨Z815,Z1850,Z3001,Z815⟩,⟨(R u88 (R u82 Z1115 82) 88),(R Z2114 u97 97),Z3464,(R u88 (R u82 Z1115 82) 88)⟩⟩,⟨⟨Z406,Z1399,Z2327,Z3861⟩,⟨(R u15 Z633 15),(R u63 Z1562 63),(R (R Z2726 u55 55) u61 61),Z4075⟩,⟨Z953,(R u34 Z1906 34),Z3115,Z953⟩,⟨(R u88 Z1213 88),(R u98 Z2160 98),Z3589,(R u88 Z1213 88)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u88 (R u72 Z1218 72) 88),Z2179,Z3615⟩,⟨(R u1 Z424 1),Z1407,(R u48 Z2333 48),Z3881⟩,⟨Z652,(R u63 (R u15 Z1572 15) 63),(R Z2750 u119 119),Z4118⟩,⟨(R Z964 u81 81),(R u98 Z1936 98),(R Z3121 u123 123),(R Z964 u81 81)⟩⟩,⟨⟨Z175,Z1264,(R Z2220 u123 123),Z3688⟩,⟨(R u15 Z513 15),Z1438,(R u48 (R Z2459 u47 47) 48),Z3938⟩,⟨Z713,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u88 Z2900 88),Z4160⟩,⟨Z1025,Z2011,(R u63 Z3269 63),Z1025⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1303 18),Z2252,Z3762⟩,⟨Z554,Z1480,Z2630,Z4023⟩,⟨(R (R u15 Z750 15) u47 47),(R u34 Z1801 34),(R Z2959 u123 123),(R (R u15 Z750 15) u47 47)⟩,⟨(R Z1072 u81 81),(R Z2086 u33 33),Z3328,(R Z1072 u81 81)⟩⟩,⟨⟨(R u15 Z317 15),(R Z1367 u59 59),(R (R Z2300 u47 47) u61 61),Z3831⟩,⟨Z616,Z1528,Z2682,Z4054⟩,⟨(R u82 Z906 82),(R u39 Z1867 39),Z3071,(R u82 Z906 82)⟩,⟨Z1141,(R u34 Z2125 34),Z3496,Z1141⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u88 (R u72 Z1225 72) 88),(R (R Z2196 u47 47) u59 59),Z3620⟩,⟨(R u65 Z443 65),Z1423,Z2362,Z3885⟩,⟨Z664,Z1629,Z2757,(R (R Z4123 u62 62) u126 126)⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),(R u127 Z3163 127),(R u18 Z972 18)⟩⟩,⟨⟨(R Z191 u66 66),Z1271,(R u48 Z2224 48),Z3719⟩,⟨Z522,Z1442,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3946⟩,⟨Z718,(R u39 Z1763 39),(R (R Z2934 u59 59) u61 61),(R (R Z4166 u62 62) u126 126)⟩,⟨Z1051,(R u39 Z2017 39),(R u63 Z3273 63),Z1051⟩⟩,⟨⟨Z244,(R u82 Z1323 82),Z2259,Z3774⟩,⟨(R Z564 u79 79),(R Z1495 u95 95),(R Z2644 u123 123),Z4031⟩,⟨(R u48 (R u15 Z781 15) 48),(R u98 Z1828 98),(R Z2964 u123 123),(R u48 (R u15 Z781 15) 48)⟩,⟨(R u18 Z1094 18),Z2093,Z3339,(R u18 Z1094 18)⟩⟩,⟨⟨(R u72 Z332 72),(R (R Z1389 u95 95) u123 123),Z2313,Z3840⟩,⟨(R u15 Z620 15),Z1538,Z2693,Z4061⟩,⟨Z917,Z1887,(R Z3094 u59 59),Z917⟩,⟨(R Z1155 u55 55),(R u98 Z2145 98),Z3543,(R Z1155 u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u88 Z1230 88),Z2201,Z3639⟩,⟨(R u65 Z450 65),Z1427,(R (R Z2379 u112 112) u126 126),Z3924⟩,⟨(R Z668 u79 79),(R u88 Z1649 88),Z2789,(R (R Z4132 u62 62) u126 126)⟩,⟨(R u82 Z999 82),Z1955,(R Z3175 u126 126),(R u82 Z999 82)⟩⟩,⟨⟨(R u1 Z207 1),Z1280,(R u48 Z2230 48),Z3735⟩,⟨(R u15 Z530 15),Z1455,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3956⟩,⟨Z722,Z1780,Z2944,Z722⟩,⟨Z1058,(R u72 Z2056 72),(R u127 Z3299 127),Z1058⟩⟩,⟨⟨Z282,(R u82 Z1331 82),(R Z2271 u112 112),Z3801⟩,⟨Z598,(R Z1499 u95 95),Z2652,Z4035⟩,⟨(R u48 Z793 48),(R u98 Z1839 98),(R (R Z2991 u50 50) u62 62),(R u48 Z793 48)⟩,⟨(R u82 Z1109 82),Z2106,Z3460,(R u82 Z1109 82)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),(R (R Z1393 u95 95) u123 123),Z2324,Z3854⟩,⟨(R u15 Z630 15),(R Z1552 u126 126),Z2700,Z4069⟩,⟨Z950,(R (R Z1900 u97 97) u103 103),Z3111,Z950⟩,⟨(R u88 Z1210 88),(R u98 Z2154 98),Z3575,(R u88 Z1210 88)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1248,Z2209,Z3670⟩,⟨Z498,Z1432,(R u48 Z2446 48),Z3934⟩,⟨Z701,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2859,Z4156⟩,⟨(R u88 (R u82 Z1009 82) 88),(R (R (R u39 Z1979 39) u47 47) u55 55),(R u127 Z3251 127),(R u88 (R u82 Z1009 82) 88)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1287 u81 81),(R u48 Z2240 48),Z3741⟩,⟨Z542,(R Z1471 u61 61),(R (R Z2619 u55 55) u59 59),(R (R Z3960 u62 62) u126 126)⟩,⟨(R u15 Z735 15),(R (R Z1794 u97 97) u103 103),Z2948,(R u15 Z735 15)⟩,⟨Z1065,Z2076,Z3319,Z1065⟩⟩,⟨⟨Z293,Z1341,Z2283,Z3817⟩,⟨Z612,Z1503,Z2678,Z4046⟩,⟨(R u72 Z817 72),Z1852,Z3007,(R u72 Z817 72)⟩,⟨(R u82 Z1119 82),(R Z2115 u97 97),Z3465,(R u82 Z1119 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1400,Z2328,Z3866⟩,⟨(R u15 Z634 15),(R u63 (R u15 Z1563 15) 63),Z2745,Z4076⟩,⟨Z960,(R u34 Z1910 34),Z3117,Z960⟩,⟨(R u88 (R u72 Z1214 72) 88),(R u98 Z2161 98),Z3591,(R u88 (R u72 Z1214 72) 88)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
