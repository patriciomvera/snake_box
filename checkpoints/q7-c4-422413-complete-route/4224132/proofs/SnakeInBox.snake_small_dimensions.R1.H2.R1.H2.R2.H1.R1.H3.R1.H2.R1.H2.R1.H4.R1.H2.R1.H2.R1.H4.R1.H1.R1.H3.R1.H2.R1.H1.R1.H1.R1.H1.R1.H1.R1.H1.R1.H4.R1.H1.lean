import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2550711 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 16443154611) (lf 7852679221) (lf 141838208024582)) (node (lf 3422740499) (lf 851282596235411612) (lf 3359035) (lf 3422740499)) (node (lf 10478164998020038606868) (lf 63227757748243) (lf 3506559) (lf 10478164998020038606868)) (node (lf 12550774955) (lf 120960977551514) (lf 12550774955) (lf 12550774955))) (node (node (lf 13356032135) (lf 100617260679318) (lf 1810621) (lf 13356032135)) (node (lf 1677910035) (lf 1646665) (lf 3359055) (lf 1677910035)) (node (lf 10805805200) (lf 5973385237) (lf 1490998) (lf 10805805200)) (node (lf 26941189316623) (lf 995415378645057692) (lf 26941189316623) (lf 26941189316623))) (node (node (lf 13624270987) (lf 33539064487963) (lf 3211543) (lf 13624270987)) (node (lf 118209782145159) (lf 6107521035) (lf 3440993) (lf 118209782145159)) (node (lf 127005875314855) (lf 118761685926038) (lf 127005875314855) (lf 127005875314855)) (node (lf 97318457409704) (lf 127558852591782) (lf 97318457409704) (lf 97318457409704))) (node (node (lf 3154239495) (lf 846779546229620890) (lf 3309863) (lf 3154239495)) (node (lf 6107127819) (lf 15906611405) (lf 3424627) (lf 6107127819)) (node (lf 7046832169) (lf 119311441764505) (lf 7046832169) (lf 7046832169)) (node (lf 133603213598867) (lf 1941709) (lf 133603213598867) (lf 133603213598867)))) (node (node (node (lf 9799024774) (lf 1499191) (lf 134706416484532) (lf 9799024774)) (node (lf 12013707411) (lf 21475295280) (lf 3350935) (lf 12013707411)) (node (lf 8117288054694580748428) (lf 120410953392339) (lf 100065759117336) (lf 8117288054694580748428)) (node (lf 12550758539) (lf 6241869901) (lf 12550758539) (lf 12550758539))) (node (node (lf 92919001391241) (lf 3825655833) (lf 3162371) (lf 92919001391241)) (node (lf 3691175955) (lf 7047094345) (lf 3342675) (lf 3691175955)) (node (lf 1482925) (lf 16443416787) (lf 1753174) (lf 1482925)) (node (lf 792729753094504590) (lf 23623041104) (lf 792729753094504590) (lf 792729753094504590))) (node (node (lf 86321394720907) (lf 67624059232283) (lf 3359007) (lf 86321394720907)) (node (lf 7969714099905612644488) (lf 14698504331) (lf 3162467) (lf 7969714099905612644488)) (node (lf 127005338427527) (lf 1777753) (lf 127005338427527) (lf 127005338427527)) (node (lf 63225610018867) (lf 7047274537) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 95667109314694) (lf 4094124077) (lf 3440943) (lf 95667109314694)) (node (lf 102814874558603) (lf 183623811153990) (lf 3424633) (lf 102814874558603)) (node (lf 11342766217) (lf 1794139) (lf 11342766217) (lf 11342766217)) (node (lf 1482805) (lf 67627817787443) (lf 1482805) (lf 1482805)))) (node (node (node (lf 2617434119) (lf 1396146124410372118) (lf 206715166064696) (lf 2617434119)) (node (lf 12013756563) (lf 1745101) (lf 3506497) (lf 12013756563)) (node (lf 8117414157133615890572) (lf 133605361377491) (lf 1245208) (lf 8117414157133615890572)) (node (lf 4094042157) (lf 12839352759550854397980) (lf 4094042157) (lf 4094042157))) (node (node (lf 2885804043) (lf 3825639449) (lf 3293443) (lf 2885804043)) (node (lf 5838921751) (lf 15638012103) (lf 3490135) (lf 5838921751)) (node (lf 56628540153895) (lf 1761367) (lf 1982578) (lf 56628540153895)) (node (lf 96218677297294) (lf 16309346531) (lf 96218677297294) (lf 96218677297294))) (node (node (lf 1171471) (lf 11585104750433446215706) (lf 3490079) (lf 1171471)) (node (lf 1946378259) (lf 6241755211) (lf 3424615) (lf 1946378259)) (node (lf 1035923583082487942) (lf 5973401625) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11289920815357093109778) (lf 15906660555) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 7674566190327676371080) (lf 4094074909) (lf 3211569) (lf 7674566190327676371080)) (node (lf 120409073868939) (lf 663629) (lf 3187075) (lf 120409073868939)) (node (lf 15637881001) (lf 67626072694811) (lf 15637881001) (lf 15637881001)) (node (lf 4094107701) (lf 134706483585203) (lf 4094107701) (lf 4094107701)))) (node (node (node (lf 11208351879) (lf 101167352135846) (lf 2007261) (lf 11208351879)) (node (lf 86321931657363) (lf 127008023060679) (lf 3195205) (lf 86321931657363)) (node (lf 19193315342) (lf 981902380739747986) (lf 1425454) (lf 19193315342)) (node (lf 12685025453) (lf 121510733389981) (lf 12685025453) (lf 12685025453))) (node (node (lf 10403029131) (lf 101717107974297) (lf 3482023) (lf 10403029131)) (node (lf 100615582834823) (lf 15638012041) (lf 3490139) (lf 100615582834823)) (node (lf 100617059377319) (lf 1540279456911376406) (lf 100617059377319) (lf 100617059377319)) (node (lf 3288719377) (lf 1612345298024710182) (lf 3288719377) (lf 3288719377))) (node (node (lf 122891) (lf 102816351084699) (lf 3227941) (lf 122891)) (node (lf 50031738724379) (lf 15906480331) (lf 3211625) (lf 50031738724379)) (node (lf 3288670247) (lf 5973385241) (lf 3288670247) (lf 3288670247)) (node (lf 133602810945683) (lf 15839543498) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 7674638256168252833928) (lf 12685107373) (lf 3424567) (lf 7674638256168252833928)) (node (lf 981886983818403978) (lf 14027423944) (lf 3383707) (lf 981886983818403978)) (node (lf 1342104577746755594) (lf 121510733439179) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 7852171285) (lf 134156727763122) (lf 7852171285) (lf 7852171285))))) (node (node (node (node (lf 1138823) (lf 12685090997) (lf 1675403390463148084) (lf 1138823)) (node (lf 5570224147) (lf 4094107697) (lf 3391803) (lf 5570224147)) (node (lf 10478164998020038606860) (lf 63228026183699) (lf 3539327) (lf 10478164998020038606860)) (node (lf 102816082649227) (lf 120410617757850) (lf 102816082649227) (lf 102816082649227))) (node (node (lf 7305658333200028598407) (lf 1515577) (lf 15906611389) (lf 7305658333200028598407)) (node (lf 1677910023) (lf 5436416071) (lf 3457359) (lf 1677910023)) (node (lf 160532187676712) (lf 7852499029) (lf 133053121708086) (lf 160532187676712)) (node (lf 1360113478899417102) (lf 193520221225040) (lf 1360113478899417102) (lf 1360113478899417102))) (node (node (lf 11476885643) (lf 67624059232307) (lf 3424537) (lf 11476885643)) (node (lf 10330573028832560988180) (lf 14698520779) (lf 3490145) (lf 10330573028832560988180)) (node (lf 127004935774343) (lf 972895731106496662) (lf 127004935774343) (lf 127004935774343)) (node (lf 97318323159184) (lf 127008761233574) (lf 97318323159184) (lf 97318323159184))) (node (node (lf 385039) (lf 102816283967642) (lf 3244331) (lf 385039)) (node (lf 6107389979) (lf 14832738445) (lf 3309941) (lf 6107389979)) (node (lf 7046897705) (lf 119311441666201) (lf 7046897705) (lf 7046897705)) (node (lf 837769598330101906) (lf 1941677) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 1105927) (lf 1396146674501828646) (lf 206715971502168) (lf 1105927)) (node (lf 10403111059) (lf 178126521466952) (lf 3375425) (lf 10403111059)) (node (lf 8117414157133615939732) (lf 133605092925651) (lf 102264782405656) (lf 8117414157133615939732)) (node (lf 837765199746654346) (lf 6241869853) (lf 837765199746654346) (lf 837765199746654346))) (node (node (lf 110511187435657) (lf 466999) (lf 3187075) (lf 110511187435657)) (node (lf 5838659603) (lf 7047159881) (lf 3359063) (lf 5838659603)) (node (lf 12081004712) (lf 14832836821) (lf 126458467762266) (lf 12081004712)) (node (lf 96768768688294) (lf 1859683) (lf 96768768688294) (lf 96768768688294))) (node (node (lf 95118293082253) (lf 67623924949019) (lf 3408159) (lf 95118293082253)) (node (lf 7969822186296669536392) (lf 119860459298954) (lf 3309923) (lf 7969822186296669536392)) (node (lf 127005875298439) (lf 5973401685) (lf 127005875298439) (lf 127005875298439)) (node (lf 63225878454323) (lf 1621353597059530792) (lf 63225878454323) (lf 63225878454323))) (node (node (lf 44533509398543) (lf 4094124061) (lf 3457327) (lf 44533509398543)) (node (lf 120407060603019) (lf 183623811153934) (lf 3449251) (lf 120407060603019)) (node (lf 15637749927) (lf 67626206978131) (lf 15637749927) (lf 15637749927)) (node (lf 3825639475) (lf 67627683307571) (lf 3825639475) (lf 3825639475)))) (node (node (node (lf 11208302727) (lf 101717107957927) (lf 8255332443) (lf 11208302727)) (node (lf 14161240211) (lf 14228750536) (lf 3522881) (lf 14161240211)) (node (lf 1812127759) (lf 120410953375891) (lf 133051108442136) (lf 1812127759)) (node (lf 3288702989) (lf 14832853205) (lf 3288702989) (lf 3288702989))) (node (node (lf 5033287691) (lf 466997) (lf 3326211) (lf 5033287691)) (node (lf 84023517546404981246148614) (lf 14564335817) (lf 3539287) (lf 84023517546404981246148614)) (node (lf 56628540203047) (lf 48934106587159) (lf 56628540203047) (lf 56628540203047)) (node (lf 1450033) (lf 16242229475) (lf 1450033) (lf 1450033))) (node (node (lf 3154255887) (lf 11585104749883086422042) (lf 3522847) (lf 3154255887)) (node (lf 1946378251) (lf 6241787981) (lf 3457383) (lf 1946378251)) (node (lf 1035927981128999046) (lf 5973401673) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 102816619602099) (lf 15906660523) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 7674638247921714299016) (lf 4094009373) (lf 3277107) (lf 7674638247921714299016)) (node (lf 837755303000948874) (lf 663625) (lf 3219847) (lf 837755303000948874)) (node (lf 15637749897) (lf 12765696388745191374874) (lf 15637749897) (lf 15637749897)) (node (lf 3825639445) (lf 133605898215603) (lf 3825639445) (lf 3825639445)))) (node (node (node (lf 13355835527) (lf 101167352135830) (lf 2007229) (lf 13355835527)) (node (lf 99516339658901) (lf 118210990497927) (lf 3227973) (lf 99516339658901)) (node (lf 157231907782670) (lf 1089988771796639890) (lf 102266795671606) (lf 157231907782670)) (node (lf 11879686285) (lf 14832853149) (lf 11879686285) (lf 11879686285))) (node (node (lf 13624254603) (lf 101717107875993) (lf 3514795) (lf 13624254603)) (node (lf 118207768879239) (lf 8560262142083443769480) (lf 3244381) (lf 118207768879239)) (node (lf 96218610196615) (lf 1540278906820018198) (lf 96218610196615) (lf 96218610196615)) (node (lf 11215841098488869093392) (lf 127008828350631) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 3154239499) (lf 103366643826858) (lf 3260709) (lf 3154239499)) (node (lf 3959644179) (lf 13758980237) (lf 3285391) (lf 3959644179)) (node (lf 3825541159) (lf 729161) (lf 3825541159) (lf 3825541159)) (node (lf 102816619585683) (lf 15839543466) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 1204243) (lf 12685107357) (lf 3473719) (lf 1204243)) (node (lf 981886983751221386) (lf 1728595) (lf 3408255) (lf 981886983751221386)) (node (lf 102816082665643) (lf 120410684874907) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416622771) (lf 133605831098546) (lf 12416622771) (lf 12416622771))))) (node (node (node (node (lf 1204359) (lf 12416622741) (lf 16443662549) (lf 1204359)) (node (lf 3422773267) (lf 21475328056) (lf 3522875) (lf 3422773267)) (node (lf 121506840682651) (lf 12470512451469814947858) (lf 1179664) (lf 121506840682651)) (node (lf 12550791339) (lf 1810525) (lf 12550791339) (lf 12550791339))) (node (node (lf 84122371432583) (lf 3825655861) (lf 134156258083004) (lf 84122371432583)) (node (lf 3691192343) (lf 7047028807) (lf 3490127) (lf 3691192343)) (node (lf 1417385) (lf 14564368595) (lf 1523770) (lf 1417385)) (node (lf 1360113478899384334) (lf 23623073880) (lf 1360113478899384334) (lf 1360113478899384334))) (node (node (lf 13624369291) (lf 33539064422427) (lf 3522841) (lf 13624369291)) (node (lf 10330573028832560988168) (lf 120410282221707) (lf 3514795) (lf 10330573028832560988168)) (node (lf 100617059360903) (lf 118761685827734) (lf 100617059360903) (lf 100617059360903)) (node (lf 1466419) (lf 1908841) (lf 1466419) (lf 1466419))) (node (node (lf 96216999387271) (lf 1548349) (lf 3309867) (lf 96216999387271)) (node (lf 102814874558611) (lf 5436432399) (lf 3252619) (lf 102814874558611)) (node (lf 11879653543) (lf 119311374647496) (lf 11879653543) (lf 11879653543)) (node (lf 1089971177462849682) (lf 1990771) (lf 1089971177462849682) (lf 1089971177462849682)))) (node (node (node (lf 1006706695) (lf 1396146674501828630) (lf 206715971502136) (lf 1006706695)) (node (lf 12013723795) (lf 1679561) (lf 3440961) (lf 12013723795)) (node (lf 8117414157133615939724) (lf 133605361361107) (lf 117657945423896) (lf 8117414157133615939724)) (node (lf 3288703019) (lf 6241820701) (lf 3288703019) (lf 3288703019))) (node (node (lf 1138699) (lf 3825655849) (lf 3195139) (lf 1138699)) (node (lf 3691175943) (lf 14027399367) (lf 3424599) (lf 3691175943)) (node (lf 1368103) (lf 16443449557) (lf 1785946) (lf 1368103)) (node (lf 96768768688270) (lf 23757373539) (lf 96768768688270) (lf 96768768688270))) (node (node (lf 112710479126669) (lf 67623924883483) (lf 3440927) (lf 112710479126669)) (node (lf 7969822190145161576584) (lf 1679437) (lf 3342691) (lf 7969822190145161576584)) (node (lf 819750800968704134) (lf 5973401673) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 32439284424723) (lf 15638249640) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 114909770817679) (lf 33539064504349) (lf 3506479) (lf 114909770817679)) (node (lf 120409073885339) (lf 183623408467982) (lf 3506553) (lf 120409073885339)) (node (lf 12416589993) (lf 51133398278171) (lf 12416589993) (lf 12416589993)) (node (lf 4094074931) (lf 13651140117479000129618) (lf 4094074931) (lf 4094074931)))) (node (node (node (lf 13355786375) (lf 100617327796375) (lf 8255332411) (lf 13355786375)) (node (lf 14161436819) (lf 1630279) (lf 3547567) (lf 14161436819)) (node (lf 19193348118) (lf 133605092909203) (lf 100066027552796) (lf 19193348118)) (node (lf 11879686315) (lf 121510733455517) (lf 11879686315) (lf 11879686315))) (node (node (lf 2885902347) (lf 466985) (lf 3350935) (lf 2885902347)) (node (lf 100615582834835) (lf 15638143177) (lf 3359067) (lf 100615582834835)) (node (lf 10846928735012546469894) (lf 1540279456911474758) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 3288719405) (lf 1892455) (lf 3288719405) (lf 3288719405))) (node (node (lf 139279) (lf 103916399648939) (lf 3178789) (lf 139279)) (node (lf 3959660571) (lf 5436448781) (lf 3506535) (lf 3959660571)) (node (lf 1035927981531652230) (lf 5973401625) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 133602945179827) (lf 15906463915) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 7674638256168252850316) (lf 11658617006051033448476) (lf 3309875) (lf 7674638256168252850316)) (node (lf 981870491076804746) (lf 663569) (lf 3416479) (lf 981870491076804746)) (node (lf 1400875) (lf 12765696388745191309338) (lf 1400875) (lf 1400875)) (node (lf 4094074901) (lf 134156727894226) (lf 4094074901) (lf 4094074901)))) (node (node (node (lf 11208417415) (lf 828762948696850582) (lf 1941725) (lf 11208417415)) (node (lf 954862087519248530) (lf 127008023044231) (lf 3293509) (lf 954862087519248530)) (node (lf 88521223381137) (lf 1744981) (lf 117659958689846) (lf 88521223381137)) (node (lf 1433647) (lf 14832803997) (lf 1433647) (lf 1433647))) (node (node (lf 10403045515) (lf 101716906541208) (lf 3547567) (lf 10403045515)) (node (lf 118209782161559) (lf 1663051) (lf 3318163) (lf 118209782161559)) (node (lf 127005338443943) (lf 118211661586583) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524526737) (lf 127558852821190) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 3154239495) (lf 103366643826842) (lf 3309861) (lf 3154239495)) (node (lf 6107127827) (lf 14832771277) (lf 3482023) (lf 6107127827)) (node (lf 3825606697) (lf 5973286937) (lf 3825606697) (lf 3825606697)) (node (lf 133603213631667) (lf 15839346858) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 1812111379) (lf 12685058205) (lf 3506487) (lf 1812111379)) (node (lf 1286173) (lf 63227757764691) (lf 3441023) (lf 1286173)) (node (lf 11745468587) (lf 120960977617098) (lf 11745468587) (lf 11745468587)) (node (lf 12685058227) (lf 2007157) (lf 12685058227) (lf 12685058227))))) (node (node (node (node (lf 1204363) (lf 16443187381) (lf 16443662517) (lf 1204363)) (node (lf 10403094675) (lf 21475328048) (lf 3277117) (lf 10403094675)) (node (lf 121506572230797) (lf 12470512453668838203410) (lf 85772107743256) (lf 121506572230797)) (node (lf 11745452171) (lf 6241869909) (lf 11745452171) (lf 11745452171))) (node (node (lf 110510650499207) (lf 3825655849) (lf 3129466) (lf 110510650499207)) (node (lf 5838675991) (lf 5973352521) (lf 3539279) (lf 5838675991)) (node (lf 1482921) (lf 14832804051) (lf 126458199326806) (lf 1482921)) (node (lf 1360112928808026126) (lf 23623073872) (lf 1360112928808026126) (lf 1360112928808026126))) (node (node (lf 13624500363) (lf 67624059232299) (lf 3391773) (lf 13624500363)) (node (lf 6789122479188201341064) (lf 13758980235) (lf 3539297) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 118211594469526) (lf 127005875364007) (lf 127005875364007)) (node (lf 32439284441139) (lf 7047274569) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 79174434898054) (lf 4094124085) (lf 3359023) (lf 79174434898054)) (node (lf 120407060603027) (lf 5436399631) (lf 3375481) (lf 120407060603027)) (node (lf 12416524455) (lf 119311240331416) (lf 12416524455) (lf 12416524455)) (node (lf 1089973376486105234) (lf 67627817787475) (lf 1089973376486105234) (lf 1089973376486105234)))) (node (node (node (lf 1543626759) (lf 1396146674501730326) (lf 206715971371064) (lf 1543626759)) (node (lf 14161207443) (lf 1745097) (lf 3473729) (lf 14161207443)) (node (lf 8117414155484147122316) (lf 120410819158163) (lf 126454038577176) (lf 8117414155484147122316)) (node (lf 4094009387) (lf 6241755165) (lf 4094009387) (lf 4094009387))) (node (node (lf 1812062219) (lf 3825655833) (lf 3285391) (lf 1812062219)) (node (lf 5838659591) (lf 14564270279) (lf 3473751) (lf 5838659591)) (node (lf 30239724216359) (lf 16443482325) (lf 1884262) (lf 30239724216359)) (node (lf 96768768655502) (lf 23757471843) (lf 96768768655502) (lf 96768768655502))) (node (node (lf 918828892453707914) (lf 11585104750433446281242) (lf 3473695) (lf 918828892453707914)) (node (lf 1269787) (lf 5436448843) (lf 3359079) (lf 1269787)) (node (lf 1035927981531660455) (lf 729175) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 63225878470707) (lf 15638003880) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 6493974569610265067656) (lf 33539064438813) (lf 3522863) (lf 6493974569610265067656)) (node (lf 120409073868947) (lf 1712209) (lf 3539321) (lf 120409073868947)) (node (lf 15637815465) (lf 67626206978075) (lf 15637815465) (lf 15637815465)) (node (lf 7852171315) (lf 13651140116928103333938) (lf 7852171315) (lf 7852171315)))) (node (node (node (lf 10134610055) (lf 828762948696850582) (lf 8255135803) (lf 10134610055)) (node (lf 7748434236364146507923) (lf 6912925767) (lf 3178821) (lf 7748434236364146507923)) (node (lf 19193348110) (lf 133605361344659) (lf 1277980) (lf 19193348110)) (node (lf 12684992683) (lf 14832853197) (lf 12684992683) (lf 12684992683))) (node (node (lf 5033385995) (lf 466969) (lf 3449251) (lf 5033385995)) (node (lf 118207768879251) (lf 14564270217) (lf 3391835) (lf 118207768879251)) (node (lf 10847144907794660253702) (lf 1540279456911474710) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3288719401) (lf 1612345848116297766) (lf 3288719401) (lf 3288719401))) (node (node (lf 3154239499) (lf 103916399583387) (lf 3195173) (lf 3154239499)) (node (lf 6107144219) (lf 14832738507) (lf 3539303) (lf 6107144219)) (node (lf 1384489) (lf 729173) (lf 1384489) (lf 1384489)) (node (lf 133603213615283) (lf 15235375275) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 7674638256168252850312) (lf 12685107381) (lf 3359031) (lf 7674638256168252850312)) (node (lf 981886983818403986) (lf 5436416017) (lf 3359103) (lf 981886983818403986)) (node (lf 1342097980676988938) (lf 12765696388194831515674) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 7852236853) (lf 134156727894194) (lf 7852236853) (lf 7852236853)))) (node (node (node (lf 13355901063) (lf 101167352037526) (lf 1941693) (lf 13355901063)) (node (lf 1237015) (lf 126457260597382) (lf 3342661) (lf 1237015)) (node (lf 10805805208) (lf 5973385299) (lf 126456051843126) (lf 10805805208)) (node (lf 26941189349391) (lf 14832738461) (lf 26941189349391) (lf 26941189349391))) (node (node (lf 11476787339) (lf 1531963) (lf 3383707) (lf 11476787339)) (node (lf 118209782145171) (lf 6107537483) (lf 3375457) (lf 118209782145171)) (node (lf 100616656707719) (lf 118761685926086) (lf 100616656707719) (lf 100616656707719)) (node (lf 97318524493969) (lf 127558852821158) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 122887) (lf 103366643761306) (lf 3326245) (lf 122887)) (node (lf 3959644171) (lf 14027432077) (lf 3391859) (lf 3959644171)) (node (lf 3288670217) (lf 729113) (lf 3288670217) (lf 3288670217)) (node (lf 133602945163411) (lf 15168258218) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 1812127763) (lf 12684992669) (lf 3522871) (lf 1812127763)) (node (lf 51131384569877) (lf 63228026216531) (lf 3473791) (lf 51131384569877)) (node (lf 102815948431499) (lf 120960977617050) (lf 102815948431499) (lf 102815948431499)) (node (lf 12148170901) (lf 7852679253) (lf 12148170901) (lf 12148170901))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee424584f9099d 0x112627c8448899f 0x14d608a85338916 0x122a29bc4eb08d1) (w 0xd7c288453989f2 0x14f607181148a77 0x1132249c43d0925 0x124229fc4d109d6)) (q (w 0x150622882890876 0x13a22a1c0cf04b9 0x151e246854589d6 0xef22a4c2b306cd) (w 0xd8c149454b8762 0x153e27c84668a9b 0x13a627484eb0981 0x109a2a8c449097d))) (q (q (w 0x12fa2a9c43f09ee 0x13e427b455589f2 0x156621384bf0aaf 0x13e4240455b8752) (w 0x157621c84d28903 0x119a2abc55709cd 0x88c10d455f8a72 0x158e0b583ce8ac3)) (q (w 0x159605a81df0435 0x6c22b3c43d08a5 0x33c12f4569830a 0x14b41c585168ad7) (w 0x140628084268adb 0x114c213843d0a05 0x11ac26e844e88a7 0x15c613585168adf)))) (q (q (q (w 0x45a2b9c0bb0689 0x784004457581c6 0x15e6115820a8aef 0xab615682b30689) (w 0x150a2bdc56f022d 0x113c142811704ca 0x11ac21f84390916 0x29408c443f88ce)) (q (w 0x150e240848a88cf 0x4622bec147077d 0x9722bfc2870a66 0x1314261458184f6) (w 0x128a2c1c4910987 0x1314252458589ba 0x10de21b8478894b 0x12d22c3c551074d))) (q (q (w 0x162625f84b589f2 0x22241c4f50905 0x127a2c5c0e501d2 0x163622f828b086a) (w 0x153227ec4fd084d 0xc4419f436186c2 0x11ae21c846a8a9b 0x3da247c48f034a)) (q (w 0x11da07bc0f9000e 0x151c20740f989f2 0x163e07c848a8a8f 0x83c2c8c43b08f9) (w 0x13ac256459388a2 0xce42cac44d095b 0x12ae27c84aa8b2f 0x8422ccc4370899))))) (q (q (q (q (w 0x11ba2c8c4510b22 0x51c110446f887a 0x16761cb82928b37 0x11ca21dc43b08a1) (w 0x10be22d81d1085e 0x117a228c4970515 0x7cc24f8123086a 0x6140d541f38516)) (q (w 0x117e0c283dc886b 0x1282239c3b107b5 0x13e625f84a189f2 0x11e225bc4f5096d) (w 0x165c08c44798a6e 0x167e0a381b08a6f 0x109c143853909ed 0x14e62a0811889ef))) (q (q (w 0x42204ec1ff0139 0x15bc08c41ff8732 0x114c08c45a1834a 0x2d40ed821a8b47) (w 0x169e0dc82888b4b 0x1042270c4eb09c1 0x80c12e44e789ce 0x13c421445a983f6)) (q (w 0x48c00084550b57 0x137e27a84de8b5b 0x16be0d1855f050d 0x10a621584290001) (w 0xee2215c43d0909 0x10e423d443d8266 0x121602283de8873 0x1041ef45b18086)))) (q (q (q (w 0xe4c2ce45b3807e 0xe0a2cec37d0727 0x10222dac0ef0626 0x163c10645b7865a) (w 0x3bc1bf45b9850a 0x65c0cc81ac8b77 0x10e621c84d28b7b 0x1412269c1cf049d)) (q (w 0x170628c85bf8372 0x13422e1c3110705 0x841a344d189d6 0xcac14945c5803a) (w 0x70e09481c28b8f 0x103a11ec1250479 0x59c0a8435586aa 0x8842e5c21b0b93))) (q (q (w 0x42d584968b9b 0x7342d644978516 0xeac1fb41c7838e 0x16ae0ee8220839b) (w 0x48a2e7c1dd04c5 0xc441a0458d8b1a 0xe5c16183808ba3 0x17561b085728ba7)) (q (w 0x175e1a382af0681 0x7bc1f4842f0245 0x14c4188852c885f 0x1ca2ecc415082e) (w 0xcda16ec2dd05c6 0x165608a82e38b2a 0x176e08a85510749 0x17761c182d706fd)))))) (q (q (q (q (q (w 0xfea2efc0a70229 0xeec1d945e183ba 0x109c2ab840e8777 0x178e2ac83a48aaf) (w 0xafe15f82c1092d 0x462160c3b107e9 0x10222f2c20d0b32 0xa121f8c20107e2)) (q (w 0x15441d445478a8e 0xbd42f4c1170bcf 0x35408a45eb80aa 0x29c1a885968bdb) (w 0x16241d245ef8bbe 0xf841ec458986e6 0xea427c82e88be3 0x17d62cc820c8be7))) (q (q (w 0x4522f3c5e70229 0x17de05885978b2e 0xea22fcc1890b9d 0x13ec21345fb85e6) (w 0x105c229853c89f7 0x4fc11d821e88a7 0x127e24f828a8bfb 0x12c223bc55508ed)) (q (w 0x10ac28144b1898a 0x17fe21382530aab 0x11fa300c29f067d 0x834281847f892a) (w 0x7c1a04603884e 0x18063008605867e 0x181e010801f043d 0x45227fc4ff084d)))) (q (q (q (w 0x12f427146098162 0x100e1458403093a 0xa2a271c141077d 0x158c1e1449b8936) (w 0x12741454563877a 0x182e161859c893b 0x15417584f9074d 0x15662ac83a689f3)) (q (w 0x128c26e844f022d 0x12e626284b88947 0x109a262c0f10705 0x11c16544dd8aaa) (w 0x93a2aac3db07b2 0x65c0c544dd89ba 0x15408b460d84aa 0x276044809c80ab))) (q (q (w 0x22fec0b90bf9 0x10cc00044318862 0x621680008867 0x48a216c4550245) (w 0x1164091445588ae 0x116622d812288af 0xa2a091c45d0245 0x140c213428b8932)) (q (w 0x111e27a8446884f 0x1112221c4eb0885 0x13c42644445892a 0x6279800088b7) (w 0xa2a22ac4f308a9 0x139422b428b89e6 0x1176272849a88af 0x10c222cc4db08b1))))) (q (q (q (q (w 0x12f424e4431897a 0x10ce2448432892b 0xa121f8c32907e1 0xf242c6448984d6) (w 0x23c2e643c9878e 0x154c2454499800a 0x11d621884748937 0x12761fb832907f5)) (q (w 0x10ca251c4a305d9 0x12f608c80af0156 0xa22264c14b0011 0x7140e644db8936) (w 0x139614e8346839b 0x13ae280843b0229 0x2224dc49b0509 0x13641e544f18032))) (q (q (w 0xaf41be44f388aa 0xbec1a044f585f6 0x126604a84988a07 0xf2a307c01b068d) (w 0xe7c149416382c6 0xa742b943cb873a 0x18461d883d88ae7 0x184e202830b07e9)) (q (w 0xba616982d105d1 0x58e2058163081d 0x185622e84bb0721 0x185e14d80270045) (w 0xe92272c0c109c9 0x88230cc2850b06 0xb241c0461b8296 0xf7230fc0f10c3b)))) (q (q (q (w 0x188e30f8621883a 0x32a312c2010811 0xac41df409d813a 0x3b412e40cb8786) (w 0x184416b85548563 0xa741a245558762 0x97c0fe81e48c4f 0xa6c1a2462984c6)) (q (w 0x18b61f4820c8c57 0x170a20cc41907f1 0x75c1fb462f8592 0x3a412f4631880e) (w 0x9ec31ac1890c67 0x18e620a85528c6f 0xa4a31dc1dd0431 0x5321cac399072a))) (q (q (w 0xe661df83bd0042 0x88410f81fb03cd 0x18fe16182928c7b 0x17c2320c0c10c4d) (w 0x2440f245f18586 0xfb2321c25b04be 0x8821f6c4fd09c2 0x60412d44e183b6)) (q (w 0xc5c1fd464583ba 0x192605281148c8f 0x1ba325c1dd04b9 0x116c216464d8096) (w 0x6ec22a847088b7 0x45c06984bc8377 0xe561ca838088e3 0xe921f8c3f10849))))))) (q (q (q (q (q (q (w 0xa3c1d044bd89d2 0x193e058811889d3 0xdc619b83710229 0x194618a80bf0681) (w 0xa46146829106c9 0xcd21b2c2ff066d 0x15dc12e465385fe 0x195e05285e48cab)) (q (w 0xdca128c42b04a1 0xec42b140d981b2 0x7404780088ac7 0x196e0c4825e8cb3) (w 0x7ca32ec18304bd 0x5740c982d50642 0x98a080c1030202 0xec41ef4103830a))) (q (q (w 0xd7c11b86188327 0xb562af81a283e7 0xc8606d80df0865 0x157e0da81b70859) (w 0xa1230cc3d70361 0x48a118c2670462 0x98a32fc1b5036e 0x97a0fec25f03fa)) (q (w 0xc941fa466181da 0x1940d74325865a 0x19961d883248cc7 0x14da1ddc3e50775) (w 0x4f41df4537814e 0xf6c16c82ca8ccf 0x78412e466987be 0x43404381108cd7)))) (q (q (q (w 0x19b609e81aa810f 0x19be12f809104b5 0xdfa338c0d7022d 0x19641a246738726) (w 0x10e41dc433f867e 0xa4c195837e8873 0x19d604680088cb3 0xfec1fa820103c5)) (q (w 0xd04157829e8cef 0xc441fd4679868e 0xfd410083fa8cf7 0x63c2d642018622) (w 0x8040f183fa831f 0x60c31441e38622 0xfd62ee86588403 0x53232cc147043d))) (q (q (w 0x5361de83c302d6 0xa4a1dec2b50781 0xbec1f7467d8532 0x1a060e7820a8cff) (w 0xf0a341c37b068d 0xfd2342c0190036 0xfd61a383410532 0xfba343c2990689)) (q (w 0x7c1e143ef89be 0xc6c19383808d13 0xc9c18d468b898a 0xa4c18686728637) (w 0xf6c16c83de861b 0x1a3603185a285b3 0x145a347c0b1066d 0x1792348c52501aa))))) (q (q (q (q (w 0xa5c17646938162 0xf403346958a5e 0x6ac01e84f08d2f 0x97c33784f1835a) (w 0x12f625e840e8d33 0xefa34dc3b10785 0x59c0d5469d8762 0x9e4321469f82da)) (q (w 0x1a8e1f183da8d43 0x16f60bd85bd04bd 0x1a960b681670351 0x19e2283c35f0a0d) (w 0xb7c02746a7862a 0x96a16fc06f00ee 0x61433446a984ee 0x1aae0c283de8cd3))) (q (q (w 0x6ba09dc13b0cc5 0xe02331c017003a 0x1982356c2c901d6 0x114079466184f6) (w 0x36620b80d881e7 0x5c4357c2b5079d 0xad4157854a8d63 0x5f41e783988a97)) (q (w 0xd7c28646b3824a 0xfc0d546b5869e 0x86404681e6807f 0xfc0d746b7843e) (w 0x5bc0b581ae807f 0x127c02b843282d7 0x806003820080af 0x183a35cc26b09ed)))) (q (q (q (w 0x51431e460f802e 0x1af61c2837e8d77 0x1afe1df80cb079d 0xf6c1ec80470315) (w 0x44604d81108317 0x972194c3290681 0x2f410d43d98116 0x1b060e9812a87b7)) (q (w 0x181222cc459090d 0x34421944878622 0x28c21940d181a6 0x1b0e07683808c0b) (w 0x6c2262c2c90989 0x77412d46c580ca 0x1b2604582628d8f 0x77431d801d0435))) (q (q (w 0x4fc360821a8d97 0xabc2e346cd803a 0xd9a2e3c341068e 0x16cc2b446cf855e) (w 0x1b4e05f821a8da3 0x1b0235ec2fb0d79 0x1b5610d821f0282 0x97236bc0ef09e1)) (q (w 0x11c2e146d984ee 0x5ec33740478086 0x2c4052850c8db7 0x1424053851c8a1b) (w 0x171c1bf450d8a1a 0xbb228ec3110bba 0x1b7614b85dd80c6 0xdf236fc0b1041d)))))) (q (q (q (q (q (w 0x11c16483dd083a 0x10c1ee40478622 0xb241be8383083a 0xedc1fe81cc8dc3) (w 0x10dc268840d0af2 0x60435141cd8a8a 0x134613c8644876f 0xa12351c2c307b9)) (q (w 0x1b3410f46e38452 0x2dc05d80088dcb 0x168603185a08dcf 0x136a0e0c16d0381) (w 0x7741fc46e98456 0x8f6094823c8dd7 0x191a376c2370509 0xb241ef46ef83c2))) (q (q (w 0x17ee1ad85fa8de3 0x1bce0a580b9043d 0x196410c801b0ce9 0x5bc0b8816b007e) (w 0x15f40a383c30d7e 0x86606f842882d7 0x109a1e1c09f0b45 0x127418c425184a2)) (q (w 0x1440d7431987f6 0x15f60568428893b 0x1bd6224848b0dc5 0x134a06cc38b01b1) (w 0x36c10c44d3882a 0x15f237bc42d0433 0xd6c1d1457d8152 0x1be605a80088747)))) (q (q (q (w 0x15d2271c17109c5 0x8ac28a46fb80c6 0x74623a81d08dfb 0x69a23ac1830c65) (w 0x14622b7c1190ade 0x14409681a1035e 0x2140e846338366 0x2c42fa8608810b)) (q (w 0x9d622c827483a3 0x10b21b5c36b0b29 0x6143624459844a 0x17d617a85048b2b) (w 0x8322edc0d70bb5 0x6f40d6447788ee 0x8ac11b85088d8b 0x1bfe03181188a13))) (q (q (w 0xccc1b94701814e 0x17402b43338972 0x19c4181831f059e 0xa9c2b3837306ea) (w 0x156421385e3096e 0x104c06b838b09f6 0x140419984ea80af 0xe2c2ed43038bc6)) (q (w 0x12c41b683368667 0xdb628085e309d6 0x14b22edc03d01e9 0x197a381c51701ae) (w 0x15c2984705892a 0x127a02bc5170a5a 0x15e2383c38f071a 0xc0a23cc1a708f2))))) (q (q (q (q (w 0x1ada181c0e3082e 0x9a409146b78282 0x1c2624a8233046a 0x4b4385c223043d) (w 0x91612281a28e1b 0x1c360d2870d0511 0xdaa2c7c58f0dbd 0x12ac1b8436b86de)) (q (w 0xdc626384bf0ace 0xdae1b8836b0749 0x156425b82cf06e9 0x432167c38909f6) (w 0x1407a43718096 0x1b0436c44b78006 0x9fc1b8470f8256 0xdc61b5836c84ff))) (q (q (w 0x2ca388c29d0781 0x7541ed40b38882 0xbcc1d144418472 0x1c4e01884308747) (w 0x1c561a682f30ab5 0x4aa17ec2fd092d 0x161c3384195832a 0x2741ed45878716)) (q (w 0xb24004409d817a 0x14a41b8852c8e2f 0xdb41a8836a86e3 0x14ba1b5c351014e) (w 0x1bec296436d852e 0xd7c28546fb8a4a 0x1c6e29d83a48e33 0x33c1c281150aa2)))) (q (q (q (w 0x141a2a8c38306fa 0x1ada283c7190bda 0x6241ef46b7824e 0x139e2a984e68e33) (w 0xd1a2ecc5d90a49 0x1022367c3410d9e 0x68a194c5b70652 0x2341ec44098af6)) (q (w 0x142e20a850a87b3 0x4e421a45138a26 0x15ee0ed8008886b 0x93a2dbc1470d7d) (w 0xd24281471d81aa 0x1c7e20a85248a07 0x1b4a390c34f0a51 0x5ec09546d383b6))) (q (q (w 0xc44164855082f7 0x18be075862e8aa3 0x1a2a0a8c16902a1 0x172c2d5468b8592) (w 0x2fc2e645cb83ba 0x1724270472383b6 0x14a2270c0b50b4a 0x172604f80bd0672)) (q (w 0x1c9612f82790e1d 0x4ac09c86a50c75 0x98c13b8279007a 0x1a960ee81830d8e) (w 0x1c3a393c3850c3d 0x16ba0bfc72502fe 0x98c12e817504ca 0x1c96003868a8e1f)))))))) (q (q (q (q (q (q (q (w 0x1212394c57b04b9 0x18dc28b44858766 0x9d231bc52d0666 0x1bb41d281f901fe) (w 0x122c25f840f0186 0x11240da85450886 0x18c08c8539089a 0x55c11f8519013e)) (q (w 0x127a0fcc23702fe 0x10cc1c48387078e 0x28405185e309ce 0xb429686370826) (w 0x1c9c0f940a3846e 0x28c0c4825f04ca 0x14440fc85cb0a62 0xdc2051c52f0a76))) (q (q (w 0x2f439085f90d16 0x196a0fcc007013e 0xd8213ac05704f6 0x19e4184809d0ba6) (w 0x87c0a881890cc2 0x5fc11d85cb0e4a 0x28c0fc85cb04ea 0x12641bf409d8a32)) (q (w 0x28e0f983850ada 0x9ec05184e10a21 0x274004872904ca 0x14ec05e8720813b) (w 0x15c2e5809f0666 0x3a407885170a5a 0x172c02b40a38a32 0x2404580ef01ca)))) (q (q (q (w 0x15e28c809d0146 0x31a04ec39b0c39 0x14a2051c099023a 0x31e1a4834f0682) (w 0x27c05e85510a25 0x10ec37d851882a3 0x67c12841f98a02 0x145c08b826b0d72)) (q (w 0xe041cd8691033f 0x140421d81f90592 0xcd213ac5250a32 0x12fc2558371852e) (w 0x1c8417d8385074a 0x170c1c183810a52 0x105429685310592 0x15c2928275082e))) (q (q (w 0x3ac0cf42758a5e 0x1464280843b03f2 0x45a0cfc0cf0a4a 0x122c22481f980c6) (w 0xe3438244ab850e 0x12ac1d483a505e2 0x45c22484bf04d6 0x176433c44ab80c6)) (q (w 0x8cc255872102a2 0x12fc14286ed0bf6 0x18c08b84490916 0x14b4075851704d6) (w 0x9d4067819f082e 0x54602b85250a32 0x3642f182fb018d 0x1bea06cc5170ada))))) (q (q (q (q (w 0x14a20cfc5010876 0xdfc15e83130dba 0x12942f183850702 0xc4c06342758a02) (w 0x9d429d87210df2 0x14a20cfc009033e 0x128c05a82970a3a 0x1a440f980630a22)) (q (w 0xe141cd851704d6 0xc5c1c1837f057a 0x105c20a852d0a62 0x67e0048525033e) (w 0x7e6280843b03f1 0x15842a34275819e 0xfe428b83fd04d6 0x1054296853101ce))) (q (q (w 0x24c0638275082e 0x240cf80910116 0x15c292851902a2 0x4e40bf40578a5e) (w 0x98c0ee83b30da2 0x2f428341518306 0x140421d809d013e 0xe040c38620813b)) (q (w 0x61c378419f8592 0xc2c1fc41878766 0x1a941d983de84eb 0x12ae02180450617) (w 0x98a270c2370aad 0xdfa283c18503b6 0x10660ef83170832 0x4ac09c869f042d)))) (q (q (q (w 0x614337827704f2 0xdfa10bc08b0122 0x9ec39445138736 0x149420b852c8aa3) (w 0x87c02883c28ac3 0x13dc11181b30352 0x5fc13281390936 0x14420bfc18304be)) (q (w 0x18542e4832309c2 0x178c2ad82d305ce 0x12fc2fd85010962 0x27439041a98aa6) (w 0x46429e852d0352 0x140421d809f0bda 0x12e406c409d8a4a 0x36629685250a02))) (q (q (w 0x2ac2198715093d 0x9a41e441a9801e 0x8dc376823109ce 0xa221e1c5530916) (w 0x1ac17b84f70e12 0x4aa035c5530916 0x9fc03a809b037e 0x1414024811d0212)) (q (w 0xbbc1e1851100d6 0x178c2ad8385070e 0x9a40bb404980a2 0x10cc04084dd04a6) (w 0xd6c24a849f08ca 0x364024809b86ae 0x38c2ba82cf001e 0xb40ce852d08a6)))))) (q (q (q (q (q (w 0x109c21585010876 0x10a2024c17f0a4a 0x1374228800f0102 0x9ac2f6838d022e) (w 0x140421d85170d22 0xac03840d98a4a 0x155c11b8511023a 0x185418e83230526)) (q (w 0x17d42fd80d901fa 0xe04020803b058a 0x156c1c282ef05a6 0x154c25f802d0bc6) (w 0x14740c340d986d2 0x27402480d90e42 0x15a024c52f02fe 0x28a04ec0090a0e))) (q (q (w 0x126c09582230052 0x9fc085826504fa 0x14442828099023a 0xe1c04f83c300d6) (w 0x14b42b684530aea 0xb4c1c285010876 0x14a206cc5e30ab6 0xdfc17d831306e2)) (q (w 0x12c42f1838501b2 0x3c15f40d98a02 0x114c071857506ee 0x31c17d83130a5a) (w 0xd6c29d87210df2 0x10ec25c80d906ae 0x1494004807b0a02 0x14bc02b8049013a)))) (q (q (q (w 0x105c0cf852c8093 0x2204ec1510a4a 0x106429840d98a0e 0x149420b84150a5a) (w 0x12404e800901b2 0xc2c02b404980ae 0x2760248043008a 0x13dc09582650221)) (q (w 0x1d401481b3037a 0x1444282811d00e2 0xe1c17783c300d6 0x26c2f1855b070a) (w 0x10ec2158575001e 0x140421384eb059e 0x3dc292802d033a 0xf401c80cf0a5a))) (q (q (w 0x2040c685ac8073 0x13741288233046a 0x145c13586b90936 0x45c007803901d6) (w 0x149428084eb0876 0x14bc02b802d013a 0x178a01cc049019e 0x1ae07280ef0ada)) (q (w 0x13ac29480590351 0x10ec08b852d059e 0x178c1c386790a02 0x24c06380cf0a5a) (w 0x12401c80090116 0x48c00787128137 0x8d40c68117001f 0x126c128843b0466))))) (q (q (q (q (w 0x9ac28084eb0d72 0x149404d80e70a2e 0x22c04980c700d6 0x33c01c800900f6) (w 0x85c00440398092 0xa5c267406b8956 0x4b41d5826b050e 0xf7c28b85290366)) (q (w 0x3ac02384f10362 0x1c022803d0086 0x14c420b852d0a5e 0x151a023c525082a) (w 0x145c1fe822304d6 0x39c1fc821b018e 0x24048808b0126 0x10542968531008e))) (q (q (w 0xe40358525082e 0x191a01cc0570092 0x140c1b9404783be 0x27c28084b90bc6) (w 0xa4039404989d6 0x1ae32e872880af 0xfea04dc0fd0501 0x180204ec0910126)) (q (w 0xc0417e40d98656 0x6c40b6817a81d7 0x841a240f7835e 0x87436a81e681fb) (w 0xf3c3588127024a 0x42e20282748213 0x4460ef831507f5 0x48e16280f10701)))) (q (q (q (w 0x1ada092c3130b75 0x4cc2bc415189c6 0x13a0bbc5210a5e 0x1c603880770336) (w 0x153203bc1770a31 0x5c1a2417b8cfa 0x38c024417f8036 0x1b8c05285348093)) (q (w 0x66e14d85d4830f 0x3220cfc5930229 0xe820d4c099016e 0x15541d882e10c26) (w 0x79e14684e8837b 0x12210bc41d0aa9 0x8cc2164049882e 0xe14024852c843b))) (q (q (w 0x94e060862a8093 0x3f62d580fd0b95 0x195213ac2f509f1 0x394004427d88ea) (w 0x1b1c325804304ff 0x11d413f827c8087 0x36619380d884fb 0xa140d982650d31)) (q (w 0xb8416b845e84ff 0x73611581cc8503 0xafe193832f0dd5 0xb1629781330a41) (w 0x1bfa167c0490a49 0xd5c24b42e18b26 0xe94030805b0102 0x6942bc820f078e))))))) (q (q (q (q (q (q (w 0x153c07c81cd0986 0xa24245848d0922 0xb820e6c22b0266 0xd5c2c642f5814a) (w 0xa141d283a304e2 0xb7217bc48d0982 0xd1414f801502fe 0x178c217840e802b)) (q (w 0x27c04080150692 0x151421b8177041e 0x16fc0db81b505ee 0x8ac09981cd0366) (w 0xb341c285170a5e 0x5629081e70092 0x1462024c27f0511 0x3641d08281002a))) (q (q (w 0x5616781bd03ce 0x7141d7843902ed 0x3a421882610996 0x2414a802d0312) (w 0xc541b1819b068a 0x2b405485c70a22 0x4cc170809f014a 0x14841f2822b0a5e)) (q (w 0xb2c1e5845f0a32 0x9ec1cf82170c6a 0x5620e8015059e 0x11d420e82cb08bd) (w 0xe2054c27b073e 0xd9c07e80d98182 0x5de11d812a81fb 0xa0407e844107b6)))) (q (q (q (w 0x7740f381bd0742 0x5416784d1057e 0x18c2df840881fb 0x704009801900de) (w 0x1b2c0ba85190b56 0x33c08281070182 0x2a432580430d8e 0xb3c26880fd04f6)) (q (w 0x5c0d84015802a 0x2a60ed82150012 0x127a07ec4b10671 0x45a082c35906ba) (w 0xe241d341078a66 0x35408b417f85e2 0x73625f83a8837b 0xd4008815b031d))) (q (q (w 0x45c0d281a300fe 0x7c42b3846f0232 0x1424c86788023 0xa240088286831f) (w 0x1f408a40118926 0x1c3203ec0a10186 0x10920d1c49308de 0x10dc36f41e78c4a)) (q (w 0x76c36441f1889a 0x5e00b8568842f 0x87c10d81450af5 0x9fe25886528477) (w 0x45a140c2ff06ed 0x73c29242bf8ace 0xb3e2b485188597 0x1b1216ec0cf022d))))) (q (q (q (q (w 0x150408b417d82fa 0xbf604a81e485ef 0x13ca024c1850091 0xd3424f416182c2) (w 0x3f428042ff8696 0x16b2180c29701fb 0x57c006819103ea 0x314144807d0186)) (q (w 0x3cc1bf400d8232 0x51401c407d86fa 0x22062c659043e 0x51c33786c7090a) (w 0x3ce0c2814500d6 0x57e13b82790255 0x1b42079c13901e6 0x3cc2d586590766))) (q (q (w 0x1a7c0cc812a83eb 0x3cc0ccc2030356 0x1aa0fac1f50306 0x7d400181b1007a) (w 0x8ec035c0f30306 0x11242b580548307 0x6640d982890916 0x19428282230356)) (q (w 0x60c0e980f301ee 0x61403581db0012 0x5da035c0f30442 0x3414240f38472) (w 0x6cc29a8286801b 0x98c067826509e2 0x3de0358217013e 0x6ac02881b30afd)))) (q (q (q (w 0x99407b82150362 0x2a207bc06b013e 0x97c10a81b1007a 0x61403580f704b6) (w 0x2fc060800880d7 0x14b407185248153 0x5de0e785fe81ef 0xce419d831f060d)) (q (w 0x9a437b81168307 0x159c0568225044e 0x109c2d184db09ee 0x93c133842c8333) (w 0x11620d5c1130afa 0x6ac27586030432 0x17c213842b038e 0x664134822700b2))) (q (q (w 0x154c24582870512 0x102412485ae8333 0x93408382868357 0x41e03181ab048e) (w 0x15a20cdc28d0335 0x5960c281ad02ca 0x176a0d5c4130a59 0x8a432b41ad8122)) (q (w 0x14c24785a6838f 0x95421241b98372 0x149c1b5850e83eb 0x1af419b42038a56) (w 0x85627e84ad0bc6 0x4aa10bc3b10139 0xcd2113c1670b52 0x7c2d5423b85f6)))))) (q (q (q (q (q (w 0x65c113401f8042 0x86c110864b0b9e 0x4a4350419783ba 0x1e608f80788253) (w 0xea2113c34f0749 0x18c0084247869e 0xa3c1848672849b 0x8ee14b823a84ab)) (q (w 0x1d40398025023d 0x1ce13d82b0804b 0x63a03ac0050e45 0xad4084418f817e) (w 0x9de03185188213 0x89a147c1b502c1 0x18cc36f42b18b06 0xc1e0d9849c856b))) (q (q (w 0x19b213ec27b04f9 0x97a185c66702de 0x7841fd42dd85ba 0x1c033431f862a) (w 0x7ac0424067800a 0x7ae1158520810b 0x18ea0d4c11d0351 0x4e609c843502da)) (q (w 0xc6e1c0831b0705 0x148a193c0b10a3d 0xb7a195c51b082a 0xa5c19342df823e) (w 0x402193c337066a 0x1b2c0214101854e 0x121c29442a784f6 0xbb2197c349069e)))) (q (q (q (w 0x322176c4ff0b0a 0x96a064c0cd040a 0x420d6c25f035a 0x59428c42058b7e) (w 0x40608083a4866f 0x1afa1a5c0050d4d 0xcfc065434d89c6 0xcfe1d882990a96)) (q (w 0x183a1acc34f0ab5 0x152c149435d8622 0x14c28243678cca 0xdae00286ba80a7) (w 0xc64049808f032d 0x70a18cc1dd0bc2 0x11412f41c3824e 0xdce2398193083e))) (q (q (w 0x1a221cfc41b0cd5 0xd3410f43a1803a 0x5c435f434d8296 0x5cc1e74171877e) (w 0xad432741738572 0x124c2b3847f0512 0xad4259868e856b 0x2e605c836a8573)) (q (w 0x1bfa1d1c22f05e9 0xe6c36143a7814a 0xe1c179849e877f 0x5fc08285e30ab6) (w 0xdda082c5010986 0x12e406e84eb0106 0xd3c19c40838a02 0x7400b4377852e))))) (q (q (q (q (w 0x7ee0fd859a802f 0xf0e0a281470071 0x180a1e3c1490b29 0x906275849b0482) (w 0x14c20c1c4a90305 0xe2422843c98d36 0x19ec29843cb870e 0x1b7c0ae81a4879f)) (q (w 0x11ac2268437025e 0xfec298412f889e 0xfee2e281b087b7 0xfda1a5c34b0a61) (w 0xe7e0f0809d073e 0x13da063c0c70749 0x14c2209c5250ae2 0xc44298441988e6))) (q (q (w 0x7560ea85308623 0x14c20ebc1d70a61 0x101c29841d983b2 0xfde1fb8530880f) (w 0x14c21fcc3f90a61 0x15dc29843b18762 0xfce1f985308857 0x14c20f2c3e503c9)) (q (w 0xc5c2984405880a 0xc5618a8530862f 0x14c20eec1dd0a61 0x77c29841e183c2) (w 0x10be2e1853083bf 0x14c21d9c3e50765 0x184c29844358b56 0x110630885308873)))) (q (q (q (w 0x14c222cc6510a61 0xc94298445f8ac6 0x11963328530864b 0x18f20f1c1e30a61) (w 0xc34298447387ca 0x8061f28200861b 0x14c223ac4870a61 0x1b1c29844858d96)) (q (w 0x12363228530890f 0x14c2247c6770a61 0x147429844918ba2 0x12663188530892f) (w 0x14c224ec6ef0a61 0x159429841938326 0x12ae1f28642893f 0x14c2194c3e50651))) (q (q (w 0x44429842c18582 0x11e02385308223 0x422085c10b0a61 0xf940a8410987ca) (w 0x27604e853082a3 0x14c200ac0150a61 0x134429840438086 0x5ee0bd85308997)) (q (w 0x14c20f3c3e503cd 0x65c29844cf8d3a 0x13461f28628832f 0x4a200fc01f0a61) (w 0xf9418d412987ca 0x9f613e85308637 0x14c2195c3e50655 0x18bc298432f865e))))))))) (q (q (q (q (q (q (q (q (w 0xc7e18f853089c3 0x14c2153c2a70a61 0xdcc29841398272 0xcfe19f853086e7) (w 0x14c210bc2170a61 0xf941b5436786ce 0x2e61f280b886d7 0x14c217ec3e505f9)) (q (w 0xd7429843198632 0xe7e1cf853086bb 0x7fa1f2c5710a49 0x3ec08641ff823a) (w 0x164408d4087810e 0x436024851881f7 0x13f208dc3e10d45 0xa021b2c365095a))) (q (q (w 0x10a407081170066 0x156c2f182a30796 0x10ec1b280ab015e 0x1032140c5010972) (w 0x35c0fc436587fa 0xc33e814c81af 0xabe15783bc8973 0xfda171c2e30231)) (q (w 0x125a1dec25907a6 0x78c1e7809d011a 0x138e262800883c7 0xa12274c09f0229) (w 0xac615884f38456 0xdae01c80c106d5 0x4aa1b2c3c506c9 0x61424c83b70616)))) (q (q (q (w 0xfbc27d430b8762 0x9ae135871c87df 0x159c14483070231 0x10cc0c143078926) (w 0x16407081168307 0x286050860489ef 0xe76196839d0849 0x7c35a80c10689)) (q (w 0xfe227cc3490012 0x135410384b10476 0x4b409f83b90256 0xa5c2cb809f0442) (w 0xeac1d882030a52 0x60424281dd0632 0xef421242038356 0x88409f812b040e))) (q (q (w 0x13e410180150182 0x121412b81dd019e 0x80e0c081ab0012 0x8e62fe82390255) (w 0x240c084850406 0x14cc14242038356 0x18b4206423b822a 0xb8218cc545086e)) (q (w 0x1b3400443bd8452 0xfd226ac1890302 0x63e0c78313017e 0xabc184863f0729) (w 0xe5632084e50296 0x23417e85c70249 0x1bd41d342fd89a2 0xe941f48476874f))))) (q (q (q (q (w 0xfd611780a5097a 0xfa423bc545081d 0x8ac0d3847908d2 0xbac25081cc88d3) (w 0xde61bc85c6839b 0x54a23cc37b09a1 0x17120a9c56902ca 0x6142b4814508f2)) (q (w 0x49400480630a32 0x1440d582c306f2 0x5241d941458e3e 0x11e62b480090d56) (w 0x5140d585b504ee 0x1c20a2c0510e3e 0x1c62ea8549023e 0x24092842107b1))) (q (q (w 0xfd208fc1450356 0xcac285838506be 0x22c05f80b706fe 0x47c0d580090626) (w 0x5c13b411f828a 0x6aa00bc11f028a 0x5c38f411b8236 0x1c7c0c48622802f)) (q (w 0x6ac00b811f8592 0x16f40fe812a802f 0xbf20a2c18502ca 0x7f413181ab0ba6) (w 0x1c5c2fe851082cb 0x1b4c20f83dd046e 0x4ac11181ab02ca 0x59612f827903fa)))) (q (q (q (w 0x2417ec0c10dc9 0x6240c081eb0da6 0x87a0b2c22302ca 0x1b4c0c484d50152) (w 0x181c34183dc8657 0x3c409483e30152 0x7aa094c1810356 0x24111812905fa)) (q (w 0x6ac0b280ef01e2 0xb5616a828882cb 0x79c08c809f06f1 0x11b421f843b0c1a) (w 0x9540c28189002e 0x185a0f3c1ab0ba6 0x32c16280390182 0xf5c0f381a7025a))) (q (q (w 0x9542e982930b7e 0x146400b81750356 0x146416a8165030a 0x5c0b28175030a) (w 0x66c01382de83cf 0x9e2da83bf0012 0xa4c0c0818903ce 0x79e0d585d304aa)) (q (w 0xa4c0f383d5004d 0x6240d582550ba6 0x10e414940278302 0x65a0f3c3e107a6) (w 0x6ac03a80a90406 0x65e18a800880eb 0xd84373819b0682 0xef42884203851a)))))) (q (q (q (q (q (w 0x80c16fc511014a 0x61428c82c50a42 0x1d40c481ab067e 0x6ac0c28189067e) (w 0x1484111832a80eb 0x112424584f3050a 0x61428c80630ce2 0x99413d82038a2e)) (q (w 0xa0c1ab84bc85fb 0x9cc20482f30b1a 0x80c381858704e2 0xff40ba85170ada) (w 0x55c2028293059a 0x60421284070256 0xbf40c2851900c6 0x6ac0f380150a5a))) (q (q (w 0x6c037420380ea 0x6a408e83450012 0xd2429d86e70052 0xdbc15f84ee8037) (w 0x13400d84bd081e 0x5d416a81b30b7e 0x88c15381ea8037 0x4ac03182030036)) (q (w 0xff420284070526 0x62400a82fd084a 0x14b40c285190302 0x5603a81ab03ce) (w 0x84436f802f0109 0x159c23f86090c9e 0xe241c384028037 0x133c1b283f68053)))) (q (q (q (w 0x83c0e2812d0762 0x1be21b8545041a 0xec424885f106cd 0xa4c1b3868680eb) (w 0xd0431381968353 0xa7419f845e832f 0x4f409541e78006 0x14b209ec6b30316)) (q (w 0x31a0c5c5e30716 0x13b429684c30716 0x106c08785170816 0xff409e84cf078a) (w 0xf6c16081d90112 0x27418a831f0222 0xb5c0cb80090692 0xf8422082db058e))) (q (q (w 0x1d40d4828d05b2 0x1d60f383b10872 0x10a2044c1eb0935 0x15f202dc06100b6) (w 0x16c0d381f9006a 0x1ba404081ed0abe 0xb140f5820f0416 0x11ac27e84370a42)) (q (w 0x6a01ac08909fe 0x109c26d805d0342 0x163200dc0b10b46 0x97a030c3ff0802) (w 0x15f41e5408184f2 0x10ec179809d89ee 0x31e280855b0bc6 0x182402880cf0289))))) (q (q (q (q (w 0x166408a410f8c9e 0x1b043544111841a 0xe14113413d8256 0x6861ea81f4832f) (w 0x52c31381090781 0x49430f8009053a 0x1d40d5871f0726 0xf94348823a8353)) (q (w 0x7662b084e1046e 0x36208fc11f0355 0x47c0ec818906e6 0x2f428880a9013e) (w 0x54265813c817b 0x173409f85c50622 0x1d40ee806b086a 0x26c1c8413d817a))) (q (q (w 0x87c0f984bb047a 0xbcc178826508ba 0xf440ea85f3084a 0xc94196810b0a22) (w 0xb0c1498361063a 0x167414a8021057a 0xd1c33c83490726 0x176420b84910bae)) (q (w 0x1d409e85250ac2 0xaf4251409b817a 0x19cc2ce8295019e 0x1e2085c5d7068e) (w 0x73433085f5009e 0xd2415b81a10382 0x94c0cd8329047a 0xaf41618293055a)))) (q (q (q (w 0x1ac00b81ab017a 0x1c7c0e9811f0af6 0x9641ef413d8136 0xc241d9813d0702) (w 0x2f438f80170216 0x1702085c09b0356 0x70402781a300f2 0x1c6c15b823d098e)) (q (w 0xe5c15682530336 0x14641c2839b0726 0xabc313413d80d6 0x87c09e810b0352) (w 0x15ec00b81ab017a 0x42e04d871f023e 0x4ac26a81290101 0x74c085813f0426))) (q (q (w 0x1c7c08f81db0af6 0x46c038410b8136 0x6e40d3850502ea 0x641848345087e) (w 0x5c00985c50042 0x1cc0358519023e 0x88c110812d0356 0x26c38f810b0436)) (q (w 0x3bc0c74013817a 0x47c03580130012 0x4e04d81ab0e3e 0x494038c42104b9) (w 0x96a04dc1ab01de 0xfe40aa81850836 0x26c18f83150762 0x55204dc0130012))))))) (q (q (q (q (q (q (w 0x1140d5819302a6 0x624131803d01e2 0x3d204dc0130136 0x98c05ec25b04f6) (w 0x140018311002a 0x46a07ac09b0b8a 0x14440d385d502ea 0x59422782f508d6)) (q (w 0xdec23c8519022e 0xc0098521019e 0x42e0d58017000a 0x134428c817508d1) (w 0x3d400b810b0206 0x8400c83450692 0x26c002801d0b8a 0x6609680130a42))) (q (q (w 0x6cc132802704c1 0x59429c83a70a0a 0x2dc034851104ea 0xe141bc8519013e) (w 0x4942e98103057a 0x131400480ef0b6a 0x5c0d580130a42 0x98421183dc803b)) (q (w 0x624078861f0592 0x6ac00e83130012 0xa1c0808284803b 0x1124223848b097e) (w 0x18c33885870896 0x9ec28b87030ada 0x40c130851904ca 0x9c427940278a5a)))) (q (q (q (w 0x6d40bc846308ae 0x122c0d281a7036e 0x19c4227844908d6 0x26e28c82c500c6) (w 0x11428b85690326 0xb4013858b007a 0xc44004852d002a 0x8fc0098521062a)) (q (w 0x145c2b4809a808b 0x14b4013858b007a 0x14840168189098a 0x9e022823f0026) (w 0x144428c82c50779 0x27c04580b70206 0xec401380090696 0x148400e804507b6))) (q (q (w 0x10ba00ec0190026 0x98c00a83cf07ae 0xf614e83c8804f 0x7400280030179) (w 0xafc26b4045804e 0x26e29782950772 0x26c1a380bb05bd 0x15a428c82c500c6)) (q (w 0xc441e7835d0756 0x7401e80130a42 0x6601380cf0032 0x6600c80150089) (w 0xec41f084390971 0x15a00ec30b0832 0x14140d9851105de 0x6e40d281c705d6))))) (q (q (q (q (w 0x11ec235858500c6 0x7ac15e803b00ee 0xedc2d987190256 0x7428c82c50a42) (w 0x18c2f240278026 0x19e40f58521013e 0x71428c802707e6 0x784004801d03ae)) (q (w 0xf72013c0130032 0x9f402081ad083e 0x2400e802702a6 0x6ac00a801903c2) (w 0x10ec16e401d8026 0x146403b806308fa 0x9e00c81c50026 0x19a41f9860f07f5))) (q (q (w 0x74013803b8006 0x9e0d580150032 0x113421b81eb0415 0x9c13d85170ce2) (w 0x148429682c500c6 0xec28c81c50026 0x6ac00a8019003a 0x560d5801d03ce)) (q (w 0xd2403180c70b45 0x146400a852d0a42 0x761f2849a8033 0x120424581eb0911) (w 0x1c7c073851704d6 0x14840778525039e 0x140ce85cc804f 0x141201dc0910116)))) (q (q (q (w 0x6f4028817d00aa 0x4ac244848b0892 0x884111820702ce 0xec28c403d8436) (w 0x22c06783f9007a 0x3bc29280930122 0x6f201dc0e70a2e 0x72c0c6815d001e)) (q (w 0x94400e84130876 0x149428084eb09ba 0x3e38f83e50a2e 0x3bc067807b0076) (w 0x8b4340401d81ce 0xc4214842d0262 0x9b427581bd015a 0x5dc21d843704de))) (q (q (w 0x73c28084fd09ba 0x1494067807b0e3e 0x14bc073851701de 0xd2a018c01d0a42) (w 0x17c0c1403b8116 0x1134256836d00b2 0xec29480b10c12 0x1484067836900f6)) (q (w 0xdda01ec031003a 0xd2c29440418162 0x45c22684ad0082 0x14bc04580cf007a) (w 0x76018801d0a42 0x244045859b004d 0x85c00e4027803a 0xc60fc8518803b)))))) (q (q (q (q (q (w 0x33c00e871f004e 0x14ec25e401d81de 0xff4288822f070a 0x125c05b808d07f2) (w 0x9e18b801d06fe 0xe14158851307c9 0x14a418b801d06fe 0xe2013c521004e)) (q (w 0x9c02380050762 0xf6c1eb8262804f 0xe0c01380050856 0x9e003801d062e) (w 0xf607e82e70ab5 0x144405385a30d6a 0x1a4426e40418a52 0x144a022c52507ca))) (q (q (w 0x7140228095003a 0x131a022c0270e3e 0x7ac2948197056a 0x15e29086730bae) (w 0x154c01a848b0219 0x16ec0ed805680ef 0x1433a8095008a 0x16ea022c01d000e)) (q (w 0x15e022801d00e2 0x148401c81410441 0x23c02280050562 0x1c613283130a52) (w 0x1c8403082330a8d 0x16c38781b50cbe 0xe341c7849508a2 0x145c095815700e2)))) (q (q (q (w 0x1cc36c818104ca 0x146403d826304ba 0xa8418980450206 0x174c02b830f0526) (w 0x3a02bc027003a 0xba42ac400f8d22 0xbfc09b82f1052e 0xf4218843308c2)) (q (w 0x13ac2d180df00be 0x56c28084a50d1a 0x13f430184370422 0x14940e7871f00f6) (w 0x14a4058802700ae 0x6cc32680f280b7 0x4408e802b0146 0x14640348063040a))) (q (q (w 0x17e05a8007000a 0x7fa030c59b0071 0xa4c0318205009a 0x184187851900be) (w 0x109c0078099012e 0x10402d8521016a 0x1c7c00e807b000a 0x116022802700ae)) (q (w 0x7403d8513001d 0x15c01380450626 0x762b683a4801f 0x1c00280e50aa1) (w 0x170402982f6804f 0x73c08840458a32 0x9da026c52501ee 0x112408b80390b36))))) (q (q (q (q (w 0x86c11182850916 0x14e05a81df000a 0x12c04383850605 0x14b40038045023a) (w 0x140218525001e 0x3cc111805304ca 0x77c2948061093e 0xe2021c005016a)) (q (w 0x2d4002804300ea 0x169424680f28087 0x14c132804307ca 0x1ad405383328087) (w 0x1b3a022c5110a52 0x2842548305063a 0x12d408b83750066 0x162426384bf0ace))) (q (q (w 0x4c1a4801d0666 0xcc418a80bf08b2 0x1ec28b856d008a 0x10c288800f0a5a) (w 0x1b3c2328038803b 0x1418a80bf08b2 0xa9401440338086 0x8dc1aa85ef0822)) (q (w 0x12fc1d2844d0a8a 0x8c429485df0892 0x112424580270a4a 0xcc29486b50bbe) (w 0x14b40218511003a 0x7bc014401d801e 0x151425f840f074a 0x74422684490546)))) (q (q (q (w 0x2c430485f70bce 0x1c84013c52103d6 0x74007852d0a52 0x7bc15480288067) (w 0x12fc2078411074a 0x44422684490a8a 0x93a021c1150bce 0x10ac0fb85250ac2)) (q (w 0xaa41fc8029038a 0x103c20883a907fa 0x11242418545097e 0x1c002844b089a) (w 0x3c2968033062a 0x14b42fd809c8053 0x10ac2b08500808b 0x151420783fd07f2))) (q (q (w 0xa402284c10986 0x10c18a8007000a 0x74290800f0a5a 0x542b040078066) (w 0xa600785e3002b 0xcc01481eb000d 0x2dc1a04007803a 0xc5400383490a76)) (q (w 0xbc08a40078066 0x159c222800d08ce 0xe9411584c70926 0x2ec1c285210a22) (w 0x125c1bf809f0182 0x3623a83490622 0x12fc06180ff0749 0x192422684490886)))))))) (q (q (q (q (q (q (q (w 0x7611480a5030e 0xa60ee80c10441 0x14440cd860b06c1 0x33c0768517003a) (w 0x148423a8349001a 0x138c18885c50052 0xa7a006c00f0622 0x1da00ec34500ea)) (q (w 0xa6401c802983d6 0x341a28015003a 0x79c00f8028803b 0x3400a8345003a) (w 0x20c1728116803b 0xf2c27b842901ba 0x14042f182f30876 0xd2400a800b0ab6))) (q (q (w 0x7e006852d003a 0x62c00c827d0a2d 0x741a480150072 0x6603a801f001a) (w 0x4b400c809f060d 0x13f42138437041e 0x27c006801503d6 0x1a3200ec5210032)) (q (w 0x6404f800d002a 0x146200ec01d0a32 0x27c00e806b0d1a 0x3600680150032) (w 0xa1a00ac18906e5 0x11bc08b8019848a 0x1404213843b0926 0x7dc0c88160803b)))) (q (q (q (w 0x139c24d84db05e6 0xdfa00fc3590aae 0x15f421640298622 0x123a019c52504ce) (w 0xd4429b40458762 0xa5c176404b852e 0x16e165852080a7 0x196202fc1850a31)) (q (w 0x150c279406183f6 0xb442ac406989a6 0x140425282f105d6 0x600080b280e3) (w 0x15f4063835708a1 0x1de280843b09ee 0x99c13481590375 0x1ee27986e90af2))) (q (q (w 0xf22008c011084d 0x652041c075067a 0x21e0d781b102da 0x1da045c5d70525) (w 0x154c25f845302fe 0xf601e85a2811b 0x1462021c0e30085 0x14cc087408f821e)) (q (w 0x51428c40498092 0x24e18585188123 0x256280828104fd 0x16408b803700a5) (w 0xba4179837101d6 0x2bc2b384ad0b0a 0x13f427f85e30ab6 0xde14b8301084e))))) (q (q (q (q (w 0x22029c1510b6d 0xdc2974059801e 0x2542964037869e 0x109c1028518812b) (w 0x2660438658812f 0x193a04dc0b10a41 0x18404c409d83e2 0x45c04f8051028e)) (q (w 0x186280843b09d6 0x27c05880750a51 0xc4071806080eb 0x18428c403181c6) (w 0xc4296406183f2 0x31a018c1ab0a4a 0x134046c08d06b6 0x14940d5852103d6))) (q (q (w 0x167a018c52d0062 0x4b4041404d87ae 0x114021819f0e42 0x18429081eb00ea) (w 0x1c29685610a4a 0x5aa003c03101ee 0x13402940318762 0x10e02880630a32)) (q (w 0x10405c801d0a31 0xe040048043072a 0x33c348839b0d5a 0x1c0078525082a) (w 0x2437985108087 0x88c11b839b0d5a 0x122c14382890ae2 0x11cc04f81150892)))) (q (q (q (w 0x10c0fc8519028e 0x1c0078525082a 0x197c20083ec8087 0x133405c83ad0a32) (w 0xe5419084310082 0x1ab417d80090016 0x36c34885130736 0x10541da80cf01be)) (q (w 0x198c0044041801e 0x14640a38473007e 0x10c0d9804103f2 0x149420a8007001e) (w 0x10620a8198807f 0xc8426683ad07dd 0x1ab417d80090016 0x33c34885130736))) (q (q (w 0x1412021c00f082a 0xd2435785eb0276 0x52414e86270782 0x27c1cd86ad0012) (w 0x44428c85710a52 0x10c0fc806903a2 0x14840f580410366 0x1054003800f00b6)) (q (w 0xfe292803f076a 0x6d400f82190439 0x7e400e80af036e 0x761a78063007a) (w 0x7e0b18323044d 0x2201ec43902f5 0x8641cd800b0d5a 0x7c2c640418d22)))))) (q (q (q (q (q (w 0xbcc1788545097e 0x45c2f4844d0892 0x157c22a84d90082 0xd3c03183b50466) (w 0x17c41b3803d0a52 0x7e0da81b70762 0xe6c06586ad0991 0x11c0678691061a)) (q (w 0x582020c3b10be2 0x122c208828504ce 0x113422482f30a8a 0x7c02081170bd2) (w 0xd3c00e8107036a 0x17c41b3803d0a52 0x1c1d88047076a 0xfc018851900c6))) (q (q (w 0xbec15c401d8a4a 0x3c29081eb008a 0xec40f18529069e 0x1e01f801d000e) (w 0x157a00ec4970a51 0x6608b80190432 0x7e294834f0129 0x2018c0370a51)) (q (w 0x6406f80db0462 0x1464346806303f2 0x82401c800b06d6 0x140421d86390916) (w 0xcc420a842708de 0x15406f8032806f 0x1a0403d82690262 0x7ac02d84f30482)))) (q (q (q (w 0xc401b80350a42 0x10ec31c848b0a5e 0x105427e84370a02 0x145a019c525000e) (w 0x7aa01bc3110a26 0x8cc00c8519018a 0x185419185570446 0xdfc17d83350546)) (q (w 0xb4c04f8113015e 0xd641138215070a 0xda401b8529069e 0x154c25f848b01aa) (w 0x11bc28084b10876 0x3dc0678525084e 0x12fc11340198066 0xf606c8496806f))) (q (q (w 0x1b741dc82350269 0x124c2c2855d050a 0x118425984af075e 0xc842188371099a) (w 0x36c06f852f06da 0x144c1c082fb057a 0x2c29485170736 0x33c01c803d065e)) (q (w 0x1c124820901aa 0x149407b80190066 0x27c058801c807b 0x7637e85150b72) (w 0x124c01fc4f30a41 0x14a41a783270966 0xe6c289802905f6 0x92c124803d003a))))) (q (q (q (q (w 0x6407b852501aa 0x660198007019e 0x7606283c3010d 0xf0c00e81d50441) (w 0x27c0318519003b 0x10ec08b805109d6 0xa600c80330a02 0x13ac296808d0a41)) (q (w 0x158400c85250052 0x8ec1218110807b 0xf441ce808a8083 0x1674132807d0586) (w 0x175c01d84f30726 0x14840f184970922 0x1824290403b8622 0xcc01e803b0a52))) (q (q (w 0x10ec04f85530916 0x1c01484eb0a02 0x27c00e40298032 0x17d4297806506ee) (w 0x11342568039048e 0xcd2021c449097e 0xaf41be82fb0e42 0x14a40cb836d0d2a)) (q (w 0x161422684ad0026 0x45c22484bf089e 0x10c274801c808b 0x11402880630a32) (w 0x6400380130a52 0x7601e80330052 0xec04f80410a49 0x112401dc48b0456)))) (q (q (q (w 0x1482020c521022e 0x8430c403b8076 0x175c1a386790b3a 0xec2248115013e) (w 0x10402880630a32 0x14ba010c31103c6 0x45422684ad06ee 0x1c01085290136)) (q (w 0xf400e80290032 0x52c38840078066 0xd14184867c8033 0xd9a00ec3610682) (w 0x21410740218522 0xbc099805d0422 0xbe0ce814e8053 0xe62019c1bf0a31))) (q (q (w 0x80428c403b833a 0x1060ce814c807b 0x1462021c66d0a31 0x19a428c404589e2) (w 0x13636d8518808f 0x1462028c6d70a31 0x4e428c405380d6 0x16e1e3851880ab)) (q (w 0x146202ec19d012d 0x5a401d40498092 0xee1d88173099e 0x432032c23f000d) (w 0x1c2a9848b03d6 0x6cc00b82f680d3 0x12406780510a52 0x148402b81eb09a2))))))) (q (q (q (q (q (q (w 0x146034800700be 0x340f580490a51 0x144024c0070a42 0xfc202bc00700a6) (w 0x1cc1cd851307aa 0x1c076827b077e 0x1ae0c0800680d3 0x1a039c189000d)) (q (w 0x10ac003405f80be 0x1ee074800680eb 0x1a03ec0e5000d 0x974003408384b6) (w 0x21e13d8006810b 0x1a045c1db000d 0x95c003408d84f2 0x25e30f8006812b))) (q (q (w 0x1a04cc635000d 0x11c003403d807a 0x26e1678006808f 0x1a050c661000d) (w 0x13400340a3890e 0x29e24c8006809b 0x1a056c49d000d 0x12ac00340af8246)) (q (w 0x14e02980068167 0x1a05ac337000d 0xedc00340b782be 0x2ee26880068173) (w 0x1a05ec1ad000d 0x15400340bf863e 0x5600a800680ab 0x1a02dc05b000d)))) (q (q (q (w 0x7f400340c3873e 0x31e2658006818b 0x1a06ac485000d 0x15ec00340938126) (w 0x246048800681b3 0x1a00dc0650035 0x23c00340818102 0x360068006811f)) (q (w 0xa2003c581000d 0xf4023402980ca 0xf602483b300ae 0xecc032c5b1008d) (w 0xf6024803d00ae 0x11c03285b30121 0x28a023c0570766 0x17c0238055016e))) (q (q (w 0x234026403d807a 0xcc03340478256 0x24401e80470086 0x24c02f80bb018a) (w 0x163c1424047807a 0x136115809c8093 0x15603e807b0011 0x10c01986970169)) (q (w 0x137c33f83468067 0x10e27584fb013e 0x10c294808f0a41 0x26c1dd85010876) (w 0x2dc04180bd038a 0x1941d581ab019e 0x17c019805500a2 0x2ca019c03d008e))))) (q (q (q (q (w 0x12dc02280870386 0x144019800500b6 0x1602f8047007a 0x14c00280930079) (w 0x14a400b81a6800b 0x7ac24580490a9e 0x22429082c5007e 0xce0ba800504ca)) (q (w 0x21201ac0350009 0xce019800f03ca 0xce01981ab0069 0xd40d5800f0175) (w 0x8ac14440338066 0x4cc0d2854f0916 0x14bc0028063000a 0x8c03682ba807b))) (q (q (w 0x32401680090536 0x27c2be83630056 0xa4c1d182e10a22 0x7ac026852904aa) (w 0x6d4007842d079a 0x49c01781e9036e 0x16fc2e9852f0266 0xd40d58063000a)) (q (w 0x148401e80050066 0x33c0fc80048047 0xdb419d402b8046 0x14bc09980fb07d6) (w 0x12b4058802b000a 0x33c2948609089a 0xb600280630046 0x144404f83610685)))) (q (q (q (w 0x140f583a3033e 0xaf41bd85dd052a 0x4cc0d3817507be 0x113c23585850a5e) (w 0x17c40168017022e 0xac0d580cf000a 0x5e29083b30046 0x8e164807307b9)) (q (w 0x1dc29685d30039 0x33c28880710bf6 0x29405881f90a52 0x154c2d184bf013e) (w 0xff423b402b800a 0x45c2128349089a 0x2406780950ae6 0xe5c05785d30236))) (q (q (w 0x1444007801d07c2 0x7604f80a50356 0xc6420782ab051d 0x11341f481c90a8a) (w 0x7408c85390bca 0xac0f58005076a 0xd4c147401d802e 0xfa40e4840f081a)) (q (w 0x151405886930a72 0x14a40f5864f089a 0x5c1da802b003a 0x14840028063000a) (w 0x25c20e8022802f 0x19040848018803b 0x22c06c814b0182 0x8e00985288033)))))) (q (q (q (q (w 0xbda015c0690141 0xb8c32f809f0e16 0x15140b183e70802 0x11c406884d9089a) (w 0xe34383828b092a 0xed411385fb071e 0x3cc1eb8080805b 0x14441a6821f0636)) (q (w 0x45c380809f019e 0xb426385670dfe 0x18c390800b0296 0x8c198800f00b2) (w 0xac28b801d000a 0x186c02c400f802e 0x7429480190152 0x89c2fd87068047))) (q (q (w 0x130c011806308e2 0x1400785010876 0x3e00b802b0a2e 0x21c00380990031) (w 0x35c0308517019e 0x6ac00b80050a5a 0x3c0d5801f001e 0xadc0cd8078800f)) (q (w 0xa4c02782530566 0xc01582550ba6 0x10cc08280008007 0x202000c07f01c2) (w 0x4296800300d6 0xe40d980cf0016 0x168c00881f900ba 0x5c10480630026)))) (w 0x60038331000a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1761395),(2,46),(3,1892467),(6,1761394),(10,15503286386),(13,4501519012175165186095),(14,1794187),(16,127008157384818),(18,62870636576515928840306823),(19,6715128303221482381338),(20,767557282543071790372944527375),(21,1794205),(24,126458199490675),(27,27649605719),(28,15436537990),(29,1040431578675560495),(32,8523413684433464639535),(37,56630687506446),(44,14697971846),(55,15533198904253286375446),(57,1400971),(58,98415552807026),(78,391843957598109710),(83,15168086130),(86,124259511984242),(92,1851565),(95,124259243548786),(97,15167807602),(99,12282339442),(101,127008761258150),(106,101167351783538),(124,3383607),(151,10588822941716588077070),(184,127008761127078),(203,23624130647),(213,14630740083),(243,127008022519922),(245,1491001),(284,833266547921461383),(294,29058531375),(354,126456051392551),(364,15168282794),(368,252231818856939542),(392,120410953375858),(422,1040455771018674311),(438,15435751495),(440,1540287703315832914),(464,127008760848519),(472,15504007282),(484,127006881923186),(487,1017933926738837618),(536,222652312666118),(540,124259244089458),(542,13208332681418425950255),(548,3383583),(557,195166803951656),(585,3547457),(615,127558852329586),(634,120960976576587),(644,12215058489),(646,117659959230487),(671,2941215),(691,3547423),(695,211692274780913678),(720,26391433494550),(760,15168397517),(772,157236001693722),(807,157236001693710),(815,222104838873135),(834,127008760782983),(858,14362542169),(878,1504258906229653551),(880,14698561675),(895,19193520150),(912,1753177)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2550711,get4 s2550711 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2550711 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x1b741b8819709e9 0xe25384b3098e 0x3e11982710509 0x10c4007865f0499) (w 0x1bfc08b80ab01a6 0x2c00184930ace 0x1c84297851700b2 0xac00e80630a52)) (q (w 0x400380050356 0x600380010062 0x141d882990081 0x400640038002) (w 0x12cc2b386fe800f 0x104005c2950672 0x14a400080050762 0x1484162809c801f))) (q (q (w 0xf22008c50900c6 0x2e409581430016 0x441d8800f014e 0x1c294850d0d6a) (w 0xd32005c001000a 0x5406180090742 0x14ba007c0010762 0x18c28885290096)) (q (w 0x3c0008005001a 0x1bc290400b8016 0x400286ff089a 0x79c37080748023) (w 0x41d88311079e 0x193c29f843c8027 0x5e031836d0a5e 0xebc0c6822508b5)))) (q (q (q (w 0x4bc2b785a105c2 0xb1400b80b10c9e 0x5e002800100c6 0x112407c80290c11) (w 0x660588001000a 0xbe406680250241 0x133c065817102de 0x4ac1d086850286)) (q (w 0x17c40538009009e 0x8400a80ad0172 0x141d880130076 0x4e015800b0002) (w 0x1c29080170a51 0x8e406a40078026 0x31c00780138072 0x1e003800b0002))) (q (q (w 0x24149807305b1 0x79c05f84390006 0x42001c0010762 0x14a429081eb0162) (w 0x6401b40038006 0x9c00d809d06de 0x7ac29782c50a52 0x3429087210a5a)) (w 0x1c00180050002 0x2c00080128007 0x400180c7001e 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h31 h55 h56 h59 h79 h95 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3977 u56 56) u79 79) u120 120)
  have u17 := (R (R Z4009 u56 56) u120 120)
  have u81 := (R (R Z4010 u56 56) u120 120)
  have u32 := (R (R (R Z4075 u56 56) u96 96) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u39 := (R (R (R Z4110 u56 56) u103 103) u120 120)
  have u48 := (R (R (R Z4137 u56 56) u112 112) u120 120)
  have u50 := (R (R Z4145 u56 56) u120 120)
  have u114 := (R (R Z4146 u56 56) u120 120)
  have u60 := (R (R (R Z4163 u56 56) u120 120) u124 124)
  have u16 := (R u48 (R u32 (R u15 Z787 15) 32) 48)
  have u47 := (R u63 (R u48 (R u39 Z2390 39) 48) 63)
  have good : Claims4 f s2550711 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1323 82),(R u60 Z2969 60),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u1 Z420 1),(R Z1547 u96 96),Z3589,(R u1 Z420 1)⟩,⟨(R Z694 u16 16),Z2080,Z3885,(R Z694 u16 16)⟩,⟨(R u117 Z1058 117),(R (R Z2326 u111 111) u125 125),(R u117 Z1058 117),(R u117 Z1058 117)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1393 u95 95) u123 123),(R u128 (R u126 Z3219 126) 128),(R u65 Z130 65)⟩,⟨(R u15 Z513 15),Z1799,Z3680,(R u15 Z513 15)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u34 Z2132 34),(R (R Z4046 u56 56) u120 120),(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨Z1135,(R Z2377 u112 112),Z1135,Z1135⟩⟩,⟨⟨(R u65 Z233 65),Z1453,Z3424,(R u65 Z233 65)⟩,⟨Z558,(R u39 Z1867 39),Z3760,Z558⟩,⟨Z952,(R (R Z2219 u111 111) u123 123),Z952,Z952⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R Z2645 u119 119) u123 123),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨(R u39 Z319 39),(R Z1498 u125 125),Z3505,(R u39 Z319 39)⟩,⟨(R u15 Z633 15),(R u98 Z1948 98),Z3837,(R u15 Z633 15)⟩,⟨(R u18 Z983 18),Z2253,(R u18 Z983 18),(R u18 Z983 18)⟩,⟨Z1280,(R u126 (R u117 Z2787 117) 126),Z1280,Z1280⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1341,(R (R Z3015 u114 114) u124 124),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z440 65),(R (R u32 (R (R Z1631 u16 16) u31 31) 32) u64 64),Z3613,(R u65 Z440 65)⟩,⟨Z719,Z2091,Z3923,Z719⟩,⟨(R u117 Z1069 117),(R u48 Z2331 48),(R u117 Z1069 117),(R u117 Z1069 117)⟩⟩,⟨⟨Z184,(R u32 Z1400 32),Z3317,Z184⟩,⟨(R u15 Z524 15),(R u34 Z1811 34),Z3706,(R u15 Z524 15)⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),(R (R Z4120 u56 56) u120 120),(R u82 Z910 82)⟩,⟨(R Z1176 u95 95),(R (R u48 (R (R Z2460 u16 16) u47 47) 48) u64 64),(R Z1176 u95 95),(R Z1176 u95 95)⟩⟩,⟨⟨Z275,Z1457,Z3460,Z275⟩,⟨Z613,(R u117 Z1898 117),Z3765,Z613⟩,⟨Z962,Z2223,Z962,Z962⟩,⟨Z1239,(R u60 Z2656 60),Z1239,Z1239⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R u32 Z1502 32),Z3539,(R (R Z352 u79 79) u103 103)⟩,⟨Z652,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3860,Z652⟩,⟨(R u82 Z999 82),Z2276,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1288,Z2919,Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1367 u31 31) u59 59),(R (R u60 (R Z3096 u59 59) 60) u64 64),(R u1 Z102 1)⟩,⟨(R u65 Z449 65),(R u98 Z1739 98),Z3618,(R u65 Z449 65)⟩,⟨Z723,Z2102,(R (R Z3936 u56 56) u120 120),Z723⟩,⟨(R u18 Z1087 18),(R Z2354 u62 62),(R u18 Z1087 18),(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u32 Z1406 32),Z3325,(R u1 Z206 1)⟩,⟨(R u15 Z531 15),(R u98 Z1828 98),Z3722,(R u15 Z531 15)⟩,⟨Z926,Z2170,(R (R Z4162 u56 56) u120 120),Z926⟩,⟨(R (R Z1181 u95 95) u119 119),(R u117 Z2525 117),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z300,(R Z1471 u31 31),Z3465,Z300⟩,⟨(R u15 Z619 15),(R u34 Z1910 34),Z3787,(R u15 Z619 15)⟩,⟨(R Z966 u81 81),(R u48 Z2230 48),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R Z1260 u17 17),(R u117 Z2732 117),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z401,(R u32 Z1512 32),Z3546,Z401⟩,⟨Z664,(R u48 (R u39 Z2013 39) 48),Z3866,Z664⟩,⟨(R u82 Z1011 82),Z2295,(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨(R u18 Z1299 18),Z2948,(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1389 u95 95) u123 123),(R u128 (R u126 Z3215 126) 128),(R u65 Z126 65)⟩,⟨Z486,Z1780,Z3633,Z486⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R Z2112 u97 97),(R (R Z4030 u56 56) u120 120),(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1113 82),Z2364,(R u82 Z1113 82),(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z225 65),Z1423,Z3335,(R u65 Z225 65)⟩,⟨Z546,(R u98 Z1841 98),Z3739,Z546⟩,⟨Z948,(R (R Z2195 u47 47) u59 59),Z948,Z948⟩,⟨(R u32 Z1190 32),(R (R Z2620 u55 55) u59 59),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1490,Z3491,(R u39 (R u15 Z315 15) 39)⟩,⟨Z628,(R u98 Z1937 98),Z3794,Z628⟩,⟨(R u18 Z971 18),(R u48 Z2236 48),(R u18 Z971 18),(R u18 Z971 18)⟩,⟨Z1271,(R (R (R u117 Z2747 117) u119 119) u125 125),Z1271,Z1271⟩⟩,⟨⟨Z405,(R u126 Z1535 126),Z3575,Z405⟩,⟨(R Z668 u79 79),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3881,(R Z668 u79 79)⟩,⟨(R (R Z1048 u17 17) u53 53),Z2307,(R (R Z1048 u17 17) u53 53),(R (R Z1048 u17 17) u53 53)⟩,⟨(R u18 Z1308 18),(R (R Z2961 u123 123) u125 125),(R u18 Z1308 18),(R u18 Z1308 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1325 82),(R (R Z2990 u50 50) u62 62),(R u65 Z24 65)⟩,⟨(R u1 Z421 1),(R u32 Z1617 32),Z3591,(R u1 Z421 1)⟩,⟨(R Z695 u16 16),Z2083,Z3886,(R Z695 u16 16)⟩,⟨Z1063,(R (R Z2328 u111 111) u125 125),Z1063,Z1063⟩⟩,⟨⟨Z139,Z1394,(R u126 Z3223 126),Z139⟩,⟨(R u15 Z517 15),(R u34 Z1800 34),Z3684,(R u15 Z517 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z2134 34),Z4047,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R u48 (R Z2456 u47 47) 48) u64 64),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z237 65),Z1454,Z3434,(R u65 Z237 65)⟩,⟨(R Z588 u16 16),(R u117 Z1886 117),Z3762,(R Z588 u16 16)⟩,⟨Z953,(R Z2220 u123 123),Z953,Z953⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z2646 u119 119) u123 123),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1499 u95 95) u125 125),Z3521,(R u39 (R u15 Z320 15) 39)⟩,⟨(R u15 Z634 15),(R u98 Z1949 98),Z3848,(R u15 Z634 15)⟩,⟨(R u18 Z985 18),Z2258,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1282 u81 81),(R u126 (R u117 Z2788 117) 126),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z1363 u31 31) u59 59),(R (R u60 (R Z3092 u59 59) 60) u64 64),Z88⟩,⟨(R u65 Z443 65),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3614,(R u65 Z443 65)⟩,⟨Z720,Z2093,Z3924,Z720⟩,⟨(R Z1070 u81 81),(R u48 Z2333 48),(R Z1070 u81 81),(R Z1070 u81 81)⟩⟩,⟨⟨Z185,(R u60 (R u32 Z1401 32) 60),Z3318,Z185⟩,⟨(R u15 Z525 15),(R u34 Z1813 34),Z3716,(R u15 Z525 15)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z2154 98),Z4127,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2488,(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z287,Z1466,Z3462,Z287⟩,⟨Z615,(R (R Z1900 u97 97) u103 103),Z3773,Z615⟩,⟨Z963,(R u48 Z2224 48),Z963,Z963⟩,⟨Z1242,(R (R Z2670 u50 50) u56 56),Z1242,Z1242⟩⟩,⟨⟨Z363,(R u32 Z1503 32),Z3540,Z363⟩,⟨Z653,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3861,Z653⟩,⟨(R u82 Z1000 82),Z2282,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u18 Z1290 18),Z2931,(R u18 Z1290 18),(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1369,(R u63 Z3136 63),(R u65 Z117 65)⟩,⟨(R u65 Z450 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3619,(R u65 Z450 65)⟩,⟨(R u15 Z735 15),Z2103,Z3937,(R u15 Z735 15)⟩,⟨(R u18 Z1088 18),(R u126 Z2361 126),(R u18 Z1088 18),(R u18 Z1088 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u60 (R u32 Z1407 32) 60),Z3327,(R u1 Z207 1)⟩,⟨Z536,(R u98 Z1836 98),Z3724,Z536⟩,⟨Z935,Z2174,Z935,Z935⟩,⟨Z1182,(R (R (R Z2538 u81 81) u97 97) u114 114),Z1182,Z1182⟩⟩,⟨⟨(R u15 Z308 15),(R Z1473 u31 31),Z3467,(R u15 Z308 15)⟩,⟨(R u15 Z620 15),(R u34 Z1916 34),Z3789,(R u15 Z620 15)⟩,⟨(R Z967 u81 81),(R u60 Z2231 60),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z1262,(R u117 Z2733 117),Z1262,Z1262⟩⟩,⟨⟨Z402,(R u32 Z1514 32),Z3559,Z402⟩,⟨(R Z665 u79 79),(R u48 (R u39 Z2016 39) 48),Z3868,(R Z665 u79 79)⟩,⟨(R u82 Z1012 82),(R Z2299 u47 47),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1302 18),Z2958,(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1390 u95 95) u123 123),(R u128 (R u126 Z3216 126) 128),(R u65 Z127 65)⟩,⟨Z497,Z1781,Z3635,Z497⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R Z2114 u97 97),Z4034,(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨(R u82 Z1114 82),(R u126 Z2365 126),(R u82 Z1114 82),(R u82 Z1114 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1428,Z3337,(R u65 Z227 65)⟩,⟨Z547,Z1850,Z3745,Z547⟩,⟨Z949,(R (R Z2196 u47 47) u59 59),Z949,Z949⟩,⟨(R Z1205 u56 56),Z2636,(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨(R u39 Z316 39),(R (R Z1495 u95 95) u125 125),Z3493,(R u39 Z316 39)⟩,⟨(R u15 Z630 15),(R u98 Z1938 98),Z3823,(R u15 Z630 15)⟩,⟨(R u18 Z972 18),(R u60 (R u48 Z2240 48) 60),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1273,(R (R (R u117 Z2748 117) u119 119) u125 125),Z1273,Z1273⟩⟩,⟨⟨Z406,(R u126 Z1536 126),Z3577,Z406⟩,⟨(R Z670 u79 79),Z2064,Z3882,(R Z670 u79 79)⟩,⟨Z1051,Z2320,Z1051,Z1051⟩,⟨(R u82 Z1316 82),(R (R Z2964 u123 123) u125 125),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1328 82),(R u126 Z2997 126),(R u65 Z25 65)⟩,⟨(R u1 Z423 1),(R (R u32 (R (R Z1629 u16 16) u31 31) 32) u64 64),Z3596,(R u1 Z423 1)⟩,⟨Z701,(R Z2088 u33 33),(R (R Z3914 u56 56) u120 120),Z701⟩,⟨(R u117 Z1064 117),Z2329,(R u117 Z1064 117),(R u117 Z1064 117)⟩⟩,⟨⟨Z172,(R u32 Z1395 32),(R u126 (R Z3228 u125 125) 126),Z172⟩,⟨(R u15 Z518 15),(R u34 Z1802 34),Z3686,(R u15 Z518 15)⟩,⟨(R u82 Z906 82),(R u98 Z2145 98),(R (R Z4061 u56 56) u120 120),(R u82 Z906 82)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R u48 (R (R Z2458 u16 16) u47 47) 48) u64 64),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z238 65),Z1455,Z3439,(R u65 Z238 65)⟩,⟨(R Z590 u16 16),Z1887,Z3763,(R Z590 u16 16)⟩,⟨Z960,(R (R Z2221 u111 111) u123 123),Z960,Z960⟩,⟨Z1235,Z2647,Z1235,Z1235⟩⟩,⟨⟨Z332,Z1500,Z3524,Z332⟩,⟨Z650,(R u39 Z1962 39),Z3854,Z650⟩,⟨(R u82 Z997 82),(R (R Z2270 u112 112) u124 124),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1285 u81 81),Z2912,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1364 u31 31) u59 59),(R (R u60 (R Z3093 u59 59) 60) u64 64),(R u1 Z89 1)⟩,⟨(R u65 Z446 65),(R u98 Z1735 98),Z3616,(R u65 Z446 65)⟩,⟨Z721,Z2096,Z3929,Z721⟩,⟨(R u18 Z1077 18),(R u48 Z2342 48),(R u18 Z1077 18),(R u18 Z1077 18)⟩⟩,⟨⟨Z194,(R u60 Z1403 60),Z3319,Z194⟩,⟨(R u15 Z529 15),(R u98 Z1826 98),Z3719,(R u15 Z529 15)⟩,⟨Z917,(R u98 Z2157 98),(R (R Z4129 u56 56) u120 120),Z917⟩,⟨(R (R Z1179 u95 95) u119 119),(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z288,Z1467,Z3463,Z288⟩,⟨Z616,Z1905,Z3774,Z616⟩,⟨(R Z964 u81 81),(R u48 Z2228 48),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1247,(R (R (R Z2695 u114 114) u120 120) u124 124),Z1247,Z1247⟩⟩,⟨⟨Z388,Z1506,Z3542,Z388⟩,⟨Z654,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3863,Z654⟩,⟨(R u82 Z1007 82),Z2283,(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1293 18),(R Z2933 u59 59),(R u18 Z1293 18),(R u18 Z1293 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1381,(R u63 Z3137 63),(R u65 Z118 65)⟩,⟨(R u65 Z452 65),Z1746,Z3620,(R u65 Z452 65)⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z2106,Z3944,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1103 82),Z2362,(R u82 Z1103 82),(R u82 Z1103 82)⟩⟩,⟨⟨(R u1 Z211 1),(R u60 (R u32 Z1412 32) 60),Z3328,(R u1 Z211 1)⟩,⟨Z541,(R u98 Z1839 98),Z3733,Z541⟩,⟨(R Z938 u17 17),(R (R Z2191 u47 47) u59 59),(R Z938 u17 17),(R Z938 u17 17)⟩,⟨(R u32 Z1184 32),Z2594,(R u32 Z1184 32),(R u32 Z1184 32)⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1478,Z3488,(R u39 (R u15 Z309 15) 39)⟩,⟨(R u15 Z621 15),(R u34 Z1918 34),Z3791,(R u15 Z621 15)⟩,⟨(R Z969 u81 81),(R u60 Z2233 60),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z1265,(R u117 Z2736 117),Z1265,Z1265⟩⟩,⟨⟨Z403,(R Z1525 u62 62),Z3560,Z403⟩,⟨(R Z666 u79 79),(R u48 (R u39 Z2020 39) 48),Z3875,(R Z666 u79 79)⟩,⟨Z1023,(R Z2300 u47 47),Z1023,Z1023⟩,⟨(R u18 Z1305 18),(R (R Z2959 u123 123) u125 125),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1391 u123 123),(R u128 (R u126 Z3217 126) 128),(R u65 Z128 65)⟩,⟨(R Z510 u66 66),Z1792,Z3639,(R Z510 u66 66)⟩,⟨Z814,Z2117,Z4039,Z814⟩,⟨Z1129,(R u126 Z2374 126),Z1129,Z1129⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1446 u96 96) u124 124),Z3339,(R u65 Z231 65)⟩,⟨Z548,Z1852,Z3756,Z548⟩,⟨Z950,Z2211,Z950,Z950⟩,⟨Z1211,(R (R Z2641 u119 119) u123 123),Z1211,Z1211⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1496 u95 95) u125 125),Z3495,(R u15 Z317 15)⟩,⟨(R u15 Z631 15),(R u98 Z1942 98),Z3830,(R u15 Z631 15)⟩,⟨(R u18 Z981 18),(R u48 Z2241 48),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1274,(R (R (R u117 Z2750 117) u119 119) u125 125),Z1274,Z1274⟩⟩,⟨⟨(R u1 Z411 1),(R u126 Z1545 126),Z3578,(R u1 Z411 1)⟩,⟨Z671,Z2067,Z3883,Z671⟩,⟨(R u117 Z1053 117),(R (R Z2323 u111 111) u125 125),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u82 Z1319 82),Z2965,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1329 82),(R u126 Z2998 126),(R u65 Z28 65)⟩,⟨(R u65 Z437 65),(R (R u32 (R (R Z1630 u16 16) u31 31) 32) u64 64),Z3602,(R u65 Z437 65)⟩,⟨Z706,(R Z2089 u33 33),Z3918,Z706⟩,⟨(R u117 Z1065 117),(R u48 Z2330 48),(R u117 Z1065 117),(R u117 Z1065 117)⟩⟩,⟨⟨Z174,(R u32 Z1399 32),(R (R u63 (R (R (R (R Z3247 u31 31) u47 47) u55 55) u59 59) 63) u64 64),Z174⟩,⟨(R u15 Z519 15),(R u34 Z1810 34),Z3688,(R u15 Z519 15)⟩,⟨(R u82 Z907 82),(R u98 Z2148 98),Z4118,(R u82 Z907 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R (R u48 (R (R Z2459 u16 16) u47 47) 48) u64 64),(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨(R u65 Z239 65),Z1456,Z3452,(R u65 Z239 65)⟩,⟨Z612,(R u117 Z1888 117),Z3764,Z612⟩,⟨Z961,(R (R Z2222 u111 111) u123 123),Z961,Z961⟩,⟨Z1236,(R u60 Z2655 60),Z1236,Z1236⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),(R u32 Z1501 32),Z3536,(R (R Z348 u79 79) u103 103)⟩,⟨Z651,(R u39 Z1965 39),Z3858,Z651⟩,⟨(R u82 Z998 82),(R (R Z2275 u112 112) u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R Z1286 u81 81),Z2918,(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1366 u31 31) u59 59),(R (R u60 (R Z3094 u59 59) 60) u64 64),(R u1 Z99 1)⟩,⟨(R u65 Z447 65),(R u98 Z1736 98),Z3617,(R u65 Z447 65)⟩,⟨Z722,Z2097,Z3934,Z722⟩,⟨(R u18 Z1081 18),(R u48 Z2344 48),(R u18 Z1081 18),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),(R u60 Z1404 60),Z3324,(R u1 Z205 1)⟩,⟨(R u15 Z530 15),(R u98 Z1827 98),Z3721,(R u15 Z530 15)⟩,⟨Z922,(R u98 Z2160 98),(R (R Z4154 u56 56) u120 120),Z922⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R Z298 u66 66),(R Z1470 u31 31),Z3464,(R Z298 u66 66)⟩,⟨Z618,(R u34 Z1906 34),Z3784,Z618⟩,⟨(R Z965 u81 81),(R u60 (R u48 Z2229 48) 60),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1248,(R (R (R Z2699 u114 114) u120 120) u124 124),Z1248,Z1248⟩⟩,⟨⟨Z400,Z1508,Z3543,Z400⟩,⟨Z663,Z2011,Z3864,Z663⟩,⟨(R u82 Z1009 82),Z2286,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),(R Z2938 u59 59),(R u18 Z1297 18),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1388 u95 95),(R u63 Z3140 63),(R u65 Z125 65)⟩,⟨Z455,(R u39 Z1763 39),Z3632,Z455⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),Z2109,(R (R Z3957 u56 56) u120 120),(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1107 82),(R u126 Z2363 126),(R u82 Z1107 82),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z212 1),(R u60 (R u32 Z1413 32) 60),Z3333,(R u1 Z212 1)⟩,⟨Z542,(R u98 Z1840 98),Z3735,Z542⟩,⟨(R Z940 u17 17),(R (R Z2193 u47 47) u59 59),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨(R u32 Z1187 32),(R (R Z2616 u55 55) u59 59),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨(R u15 Z314 15),Z1481,Z3489,(R u15 Z314 15)⟩,⟨(R u15 Z622 15),(R u98 Z1936 98),Z3792,(R u15 Z622 15)⟩,⟨Z970,(R u60 (R u48 Z2235 48) 60),Z970,Z970⟩,⟨Z1268,(R u117 Z2745 117),Z1268,Z1268⟩⟩,⟨⟨Z404,(R u126 Z1533 126),Z3572,Z404⟩,⟨(R Z667 u79 79),(R u48 Z2029 48),Z3880,(R Z667 u79 79)⟩,⟨(R (R Z1046 u17 17) u53 53),(R Z2302 u47 47),(R (R Z1046 u17 17) u53 53),(R (R Z1046 u17 17) u53 53)⟩,⟨(R u18 Z1306 18),(R (R Z2960 u123 123) u125 125),(R u18 Z1306 18),(R u18 Z1306 18)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z1392 u95 95) u123 123),(R u128 (R u126 Z3218 126) 128),(R u65 Z129 65)⟩,⟨Z512,(R (R Z1795 u97 97) u103 103),Z3641,Z512⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u34 Z2119 34),Z4044,(R (R (R Z826 u79 79) u96 96) u112 112)⟩,⟨Z1132,(R u126 Z2375 126),Z1132,Z1132⟩⟩,⟨⟨(R u65 Z232 65),Z1447,Z3341,(R u65 Z232 65)⟩,⟨Z554,(R u39 Z1854 39),Z3758,Z554⟩,⟨Z951,(R (R Z2217 u111 111) u123 123),Z951,Z951⟩,⟨Z1214,(R (R Z2642 u119 119) u123 123),Z1214,Z1214⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),(R (R Z1497 u95 95) u125 125),Z3496,(R u39 (R u15 Z318 15) 39)⟩,⟨(R u15 Z632 15),(R u98 Z1944 98),Z3835,(R u15 Z632 15)⟩,⟨(R u18 Z982 18),(R u60 (R u48 Z2242 48) 60),(R u18 Z982 18),(R u18 Z982 18)⟩,⟨Z1277,(R (R (R u117 Z2752 117) u119 119) u125 125),Z1277,Z1277⟩⟩,⟨⟨(R u1 Z417 1),(R u126 Z1546 126),Z3579,(R u1 Z417 1)⟩,⟨Z690,Z2076,Z3884,Z690⟩,⟨Z1057,(R (R Z2325 u111 111) u125 125),Z1057,Z1057⟩,⟨(R u82 Z1322 82),(R u60 Z2968 60),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
