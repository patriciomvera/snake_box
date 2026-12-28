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
private def s2554808 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 10201071640) (lf 90119) (lf 90119)) (lf 1876137) (lf 126457260597382) (lf 1941677)) (node (node (lf 43432789811215) (lf 102266258800686) (lf 43432789811215) (lf 43432789811215)) (lf 7315267629) (lf 53331750412305) (lf 3260675)) (node (node (lf 47830433718291) (lf 133055537627226) (lf 47830433718291) (lf 47830433718291)) (lf 1482805) (lf 118761685926038) (lf 3359035)) (node (lf 51129237069837) (lf 11585104749883086422042) (lf 6510338139) (lf 3457383))) (node (node (node (lf 2617434119) (lf 10469531676) (lf 2617434119) (lf 2617434119)) (lf 127005338443943) (lf 15638143177) (lf 67627683307571)) (node (node (lf 95667109314694) (lf 119858981978166) (lf 95667109314694) (lf 95667109314694)) (lf 1360113478899384334) (lf 102157552558725185994768402) (lf 3277077)) (node (lf 118209782161559) (lf 16443154581) (lf 6510288921) (lf 3227973)) (node (lf 8117414157133615890572) (lf 35738221977629) (lf 12986944728738600452128) (lf 3506547))) (node (node (node (lf 110510650499207) (lf 639006) (lf 110510650499207) (lf 110510650499207)) (lf 7046897705) (lf 5436448843) (lf 13724904574675183108148)) (node (node (lf 7674638256168252833928) (lf 548928) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719377) (lf 1744981) (lf 3490079)) (node (lf 7969714099905612644488) (lf 101167352037526) (lf 50033349713947) (lf 3539279)) (node (lf 35736342749201) (lf 1441187618913452064) (lf 57731273482279) (lf 3244411))) (node (node (node (lf 13624254603) (lf 1335363) (lf 13624254603) (lf 13624254603)) (lf 102816082665643) (lf 14832738445) (lf 2007277)) (node (node (lf 14161207443) (lf 14630469710) (lf 14161207443) (lf 14161207443)) (lf 63225878437907) (lf 16443482325) (lf 3326251)) (node (lf 85232590957988797898440714) (lf 101717107875993) (lf 1810525) (lf 3277149)) (node (lf 1335331) (lf 125358554317000) (lf 860233) (lf 100065222246416)))) (node (node (node (node (lf 1204359) (lf 119856968712216) (lf 1204359) (lf 1204359)) (lf 1026919682631073954) (lf 5973286983) (lf 202317388120112)) (node (node (lf 43433863536651) (lf 117659421818926) (lf 43433863536651) (lf 43433863536651)) (lf 12684992683) (lf 6510223377) (lf 3350935)) (node (node (lf 30238650327059) (lf 16241279072) (lf 30238650327059) (lf 30238650327059)) (lf 4094107701) (lf 53332287348821) (lf 3522875)) (node (lf 121506840682651) (lf 102816351084699) (lf 6376087639) (lf 3244397))) (node (node (node (lf 10134560903) (lf 10469769244) (lf 10134560903) (lf 10134560903)) (lf 100617059360903) (lf 1663051) (lf 13651140116928103333938)) (node (node (lf 88520417992845) (lf 126456051843126) (lf 88520417992845) (lf 88520417992845)) (lf 792729753094504590) (lf 118211795902611) (lf 3211543)) (node (lf 963853893275631750) (lf 30239992635415) (lf 119311374647496) (lf 3162439)) (node (lf 17044242358287) (lf 12685107381) (lf 13060808269526108487714) (lf 3309941))) (node (node (node (lf 110511187435657) (lf 827422) (lf 110511187435657) (lf 110511187435657)) (lf 15637749927) (lf 7315529805) (lf 1103514964915290292)) (node (node (lf 1812127763) (lf 786496) (lf 1812127763) (lf 1812127763)) (lf 4362477585) (lf 6241853525) (lf 3195173)) (node (lf 7969822190145161560200) (lf 3825655861) (lf 104576584825608357357961242) (lf 3359063)) (node (lf 53328528777241) (lf 614467) (lf 1612345848116068390) (lf 3416479))) (node (node (node (lf 11476885643) (lf 14362632278) (lf 11476885643) (lf 11476885643)) (lf 12550774955) (lf 44535523106831) (lf 1941693)) (node (node (lf 7748434236364146507923) (lf 15435874382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 100617462112403) (lf 48934106587159) (lf 3506479)) (node (lf 120407060603019) (lf 33539064487979) (lf 53332555767837) (lf 3440993)) (node (lf 811043) (lf 56630687899719) (lf 15906660555) (lf 117657408552976)))) (node (node (node (node (lf 1335443) (lf 133051108442136) (lf 1335443) (lf 1335443)) (lf 56628540153895) (lf 5436416009) (lf 67627817787491)) (node (node (lf 43433863667727) (lf 15369355310) (lf 43433863667727) (lf 43433863667727)) (lf 11879686285) (lf 50033618231379) (lf 3547567)) (node (node (lf 47830836371463) (lf 16242221170) (lf 47830836371463) (lf 47830836371463)) (lf 12416622771) (lf 53332287348761) (lf 3408193)) (node (lf 121506572230797) (lf 846779546229620890) (lf 6376054815) (lf 3375473))) (node (node (node (lf 11208351879) (lf 133051376877596) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 12175202411205714526218) (lf 133605898215603)) (node (node (lf 97316510998665) (lf 12482887738) (lf 97316510998665) (lf 97316510998665)) (lf 96768768655502) (lf 120410953375891) (lf 3490073)) (node (lf 84628054252200188107210760) (lf 1396146124410372118) (lf 1794139) (lf 3244363)) (node (lf 10551960965571011592206) (lf 12685058205) (lf 860261) (lf 3424633))) (node (node (node (lf 2885804043) (lf 11677319203) (lf 2885804043) (lf 2885804043)) (lf 12416524425) (lf 14027432139) (lf 206715971502168)) (node (node (lf 5570256915) (lf 16241279040) (lf 5570256915) (lf 5570256915)) (lf 97318323159184) (lf 7852433429) (lf 3326245)) (node (lf 32437673631771) (lf 3825655849) (lf 121510733439131) (lf 3490135)) (node (lf 35736342700049) (lf 696397) (lf 127558852821190) (lf 3441023))) (node (node (node (lf 86321394720907) (lf 1335392) (lf 86321394720907) (lf 86321394720907)) (lf 11745452171) (lf 12322848423588720590862) (lf 15906611389)) (node (node (lf 117108257235091) (lf 14362124374) (lf 117108257235091) (lf 117108257235091)) (lf 133602810945683) (lf 12617996333166656897046) (lf 3309875)) (node (lf 837755303000948874) (lf 67624059232299) (lf 14832853205) (lf 3539297)) (node (lf 1859747) (lf 98530627489893313900199942) (lf 15839543498) (lf 133050571571216)))) (node (node (node (node (lf 2617319431) (lf 95667980976156) (lf 2617319431) (lf 2617319431)) (lf 88859811084653856798556166) (lf 15638012103) (lf 64329148555315)) (node (node (lf 96216999387271) (lf 12214337590) (lf 96216999387271) (lf 96216999387271)) (lf 26941189316623) (lf 63228026216531) (lf 3457297)) (node (lf 100615582834835) (lf 12685090997) (lf 53332287332377) (lf 3522881)) (node (lf 8117288054694580748428) (lf 35738222026797) (lf 53332555735073) (lf 3506545))) (node (node (node (lf 13356032135) (lf 12214255646) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 13758980235) (lf 133605831098546)) (node (node (lf 7674566190327676371080) (lf 12483076154) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 3288719405) (lf 981902380739747986) (lf 3391773)) (node (lf 119307817394325) (lf 828762948696850582) (lf 67626206978123) (lf 3359055)) (node (lf 35736342749213) (lf 35738222010401) (lf 1908965) (lf 3539321))) (node (node (node (lf 5033517067) (lf 12482723875) (lf 5033517067) (lf 5033517067)) (lf 32438747504683) (lf 14832771277) (lf 8255332443)) (node (node (lf 12013707411) (lf 786499) (lf 12013707411) (lf 12013707411)) (lf 63225878454323) (lf 14295916693) (lf 3326247)) (node (lf 50029859659795) (lf 4362543129) (lf 120960977617050) (lf 3391835)) (node (lf 87046201075363972785569808) (lf 1876169) (lf 1908841) (lf 83572547584016))) (node (node (node (lf 918828892453707914) (lf 15436374118) (lf 918828892453707914) (lf 918828892453707914)) (lf 3288703019) (lf 5436465229) (lf 3162371)) (node (node (lf 117110136348821) (lf 14630518874) (lf 117110136348821) (lf 117110136348821)) (lf 133603213598867) (lf 119311441748119) (lf 3473719)) (node (lf 981886983751221386) (lf 11584825526706189451290) (lf 14832853149) (lf 3309923)) (node (lf 1417379) (lf 118210990497927) (lf 15168258218) (lf 10939990040))))) (node (node (node (node (node (lf 155659) (lf 10201096216) (lf 155659) (lf 155659)) (lf 1482925) (lf 126458200121478) (lf 7315726385)) (node (node (lf 43433863553039) (lf 11677466670) (lf 43433863553039) (lf 43433863553039)) (lf 7315365933) (lf 5436465169) (lf 3285391)) (node (node (lf 30238650343447) (lf 827488) (lf 30238650343447) (lf 30238650343447)) (lf 3825639475) (lf 118761685827734) (lf 3391803)) (node (lf 51131384569883) (lf 103916399648939) (lf 6510338135) (lf 3506535))) (node (node (node (lf 4764917767) (lf 10469621788) (lf 4764917767) (lf 4764917767)) (lf 100616656707719) (lf 14564270217) (lf 13651140117479000129618)) (node (node (lf 1187857) (lf 12214599734) (lf 1187857) (lf 1187857)) (lf 1360112928808026126) (lf 102158438020455122562727954) (lf 3293461)) (node (lf 118209782145171) (lf 1499191) (lf 103971162662587912732344344) (lf 3260741)) (node (lf 18144022454295) (lf 35738221912093) (lf 12986944728738332016672) (lf 3539315))) (node (node (node (lf 92919001325703) (lf 14362001438) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 6241755211) (lf 16443662549)) (node (node (lf 1204243) (lf 639040) (lf 1204243) (lf 1204243)) (lf 4362477613) (lf 5973385299) (lf 3522847)) (node (lf 7969822190145161576596) (lf 100617260679318) (lf 67626072694811) (lf 3244369)) (node (lf 53328528793617) (lf 1441187618913386528) (lf 57731273252903) (lf 3277179))) (node (node (node (lf 10403045515) (lf 639011) (lf 10403045515) (lf 10403045515)) (lf 96218878664843) (lf 15906480269) (lf 2007261)) (node (node (lf 12013756563) (lf 786510) (lf 12013756563) (lf 12013756563)) (lf 92487031301390908245950482) (lf 16443416725) (lf 3359023)) (node (lf 102814874558611) (lf 101717040857256) (lf 53332555817045) (lf 3318163)) (node (lf 319523) (lf 1630279) (lf 860201) (lf 102264245534736)))) (node (node (node (node (lf 1335431) (lf 10201333784) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 7047028807) (lf 202317387923504)) (node (node (lf 25840603750407) (lf 119858445107246) (lf 25840603750407) (lf 25840603750407)) (lf 11611234445) (lf 101553310987325458780586000) (lf 3449251)) (node (node (lf 47830836371475) (lf 15435874405) (lf 47830836371475) (lf 47830836371475)) (lf 7852204085) (lf 5973401685) (lf 3277117)) (node (lf 86322065875085) (lf 103366643826858) (lf 6376087631) (lf 3309933))) (node (node (node (lf 11208302727) (lf 10469810204) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 50033081294923) (lf 134706483716307)) (node (node (lf 97316511015053) (lf 133053121708086) (lf 97316511015053) (lf 97316511015053)) (lf 96768768688294) (lf 133605361361107) (lf 3277079)) (node (lf 963870385950048390) (lf 1396146674501828646) (lf 119311374647448) (lf 3211591)) (node (lf 10551960966121102983190) (lf 103916399599773) (lf 16309346531) (lf 3342709))) (node (node (node (lf 110512261177481) (lf 1875998) (lf 110512261177481) (lf 110512261177481)) (lf 12416589993) (lf 7315628109) (lf 7852597337)) (node (node (lf 3422740499) (lf 827456) (lf 3422740499) (lf 3422740499)) (lf 97318524526737) (lf 7852466261) (lf 3227941)) (node (lf 1269787) (lf 35737953558569) (lf 104576584825608357357895706) (lf 3408215)) (node (lf 35736342732817) (lf 680003) (lf 1612345298024710182) (lf 3359103))) (node (node (node (lf 13624369291) (lf 14630469667) (lf 13624369291) (lf 13624369291)) (lf 11611234443) (lf 43435743043599) (lf 1810621)) (node (node (lf 10182981059645284720658) (lf 16241279054) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 133602945179827) (lf 48934106488855) (lf 3522863)) (node (lf 120409073885339) (lf 33539064487963) (lf 53332555702301) (lf 3473761)) (node (lf 1368227) (lf 56630687948871) (lf 15906660523) (lf 119856431841296)))) (node (node (node (node (lf 89070240874630) (lf 10469228572) (lf 89070240874630) (lf 89070240874630)) (lf 30239724199943) (lf 7047028745) (lf 67627817787475)) (node (node (lf 81605370651179753903570950) (lf 126455514972206) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 15906250925) (lf 63227757764691) (lf 3383707)) (node (node (lf 47832447049751) (lf 133056342933606) (lf 47832447049751) (lf 47832447049751)) (lf 12685058227) (lf 5973401673) (lf 3440961)) (node (lf 103914654638221) (lf 102816283967642) (lf 6375989279) (lf 3441009))) (node (node (node (lf 13355835527) (lf 286750) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 12175256454401242972170) (lf 134156727894226)) (node (node (lf 114908697043081) (lf 117660227125306) (lf 114908697043081) (lf 114908697043081)) (lf 96218677297294) (lf 133605092909203) (lf 3522841)) (node (lf 84122774184073) (lf 101717107957927) (lf 51133398278219) (lf 3293515)) (node (lf 1318945) (lf 12684992669) (lf 893029) (lf 3449251))) (node (node (node (lf 5033287691) (lf 11678277678) (lf 5033287691) (lf 5033287691)) (lf 15637881001) (lf 14832738507) (lf 206715971502136)) (node (node (lf 5570453523) (lf 639043) (lf 5570453523) (lf 5570453523)) (lf 1466419) (lf 14564368595) (lf 3162407)) (node (lf 50029859676187) (lf 3825655833) (lf 121510733373595) (lf 3539287)) (node (lf 53328528744465) (lf 11953940565911115726914) (lf 127558852821158) (lf 3473791))) (node (node (node (lf 95118293082253) (lf 1335397) (lf 95118293082253) (lf 95118293082253)) (lf 12550758539) (lf 12322848423038629232654) (lf 134156258083004)) (node (node (lf 117108525670547) (lf 15369683030) (lf 117108525670547) (lf 117108525670547)) (lf 102816619585683) (lf 12617996333166656798742) (lf 3359031)) (node (lf 981870491076804746) (lf 67624059232283) (lf 121510733455517) (lf 3162467)) (node (lf 368681) (lf 98531217785703672605851654) (lf 15839543466) (lf 85772107743256)))) (node (node (node (node (lf 1543626759) (lf 100066027552796) (lf 1543626759) (lf 1543626759)) (lf 88859811120682653817520134) (lf 13490512009) (lf 64329148424243)) (node (node (lf 79174434898054) (lf 12214362166) (lf 79174434898054) (lf 79174434898054)) (lf 25841409253391) (lf 50033618214931) (lf 3490065)) (node (lf 118207768879251) (lf 12416622741) (lf 5973385241) (lf 3547567)) (node (lf 8117414157133615939732) (lf 35738222026781) (lf 53332287299617) (lf 3539313))) (node (node (node (lf 7305658333200028598407) (lf 12482723870) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825541159) (lf 14698504331) (lf 2007157)) (node (node (lf 7674638247921714299016) (lf 15369453626) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 35737416622121) (lf 1089988771796639890) (lf 3359007)) (node (lf 119307280490633) (lf 101167352135846) (lf 51133398212635) (lf 3440975)) (node (lf 53328528793629) (lf 35738221944865) (lf 1941733) (lf 3162491))) (node (node (node (lf 9597722763) (lf 12483584058) (lf 9597722763) (lf 9597722763)) (lf 32438747488267) (lf 15906513101) (lf 8255332411)) (node (node (lf 14161191059) (lf 15435874371) (lf 14161191059) (lf 14161191059)) (lf 32439284424723) (lf 14832836821) (lf 3162411)) (node (lf 32437673615371) (lf 3825541145) (lf 120960977551514) (lf 3473755)) (node (lf 88521223381137) (lf 1745101) (lf 860263) (lf 85771570872336))) (node (node (node (lf 1171471) (lf 16241279011) (lf 1171471) (lf 1171471)) (lf 4094009387) (lf 53331750412361) (lf 3187075)) (node (node (lf 954862087519248530) (lf 14630559834) (lf 954862087519248530) (lf 954862087519248530)) (lf 6863008549520194945170) (lf 118211661586583) (lf 3506487)) (node (lf 1286173) (lf 11585104750433446281258) (lf 14832803997) (lf 3342691)) (node (lf 1482915) (lf 127007083520135) (lf 1941613) (lf 95667712540696))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10201186328) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876141) (lf 1646665) (lf 7047094321)) (node (node (lf 25840603750411) (lf 11677491246) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 6510223437) (lf 3293443)) (node (node (lf 47830836387863) (lf 1876064) (lf 47830836387863) (lf 47830836387863)) (lf 4094074931) (lf 118211594469526) (lf 3440955)) (node (lf 85835946946058649289785356) (lf 103916399648923) (lf 6510338127) (lf 3539303))) (node (node (node (lf 4765048839) (lf 117658213859356) (lf 4765048839) (lf 4765048839)) (lf 127005875314855) (lf 15638012041) (lf 13651140117479000129586)) (node (node (lf 26940249612303) (lf 12214640694) (lf 26940249612303) (lf 26940249612303)) (lf 97318524477583) (lf 120410953392339) (lf 3326229)) (node (lf 118209782145159) (lf 31339772796951) (lf 119311441764505) (lf 3293509)) (node (lf 18144022454287) (lf 11658617006051033448476) (lf 1859683) (lf 3178869))) (node (node (node (lf 110512261111943) (lf 14630469662) (lf 110512261111943) (lf 110512261111943)) (lf 12416524455) (lf 7315497035) (lf 16443662517)) (node (node (lf 1812111379) (lf 14362001472) (lf 1812111379) (lf 1812111379)) (lf 35737416572945) (lf 6241820755) (lf 3277089)) (node (lf 7969822186296669536392) (lf 1515577) (lf 67626072629275) (lf 3293523)) (node (lf 53330676293663) (lf 1441187618644951072) (lf 1612345848116297798) (lf 3309947))) (node (node (node (lf 11476787339) (lf 1335374) (lf 11476787339) (lf 11476787339)) (lf 11745468587) (lf 8707854109071898132620) (lf 2007229)) (node (node (lf 14161240211) (lf 827470) (lf 14161240211) (lf 14161240211)) (lf 92487031319405306755432466) (lf 9003002018649834406036) (lf 3440943)) (node (lf 120407060603027) (lf 101716906541208) (lf 53332555817037) (lf 3375457)) (node (lf 352291) (lf 47834058006599) (lf 128108608430249) (lf 9664200720)))) (node (node (node (node (lf 1204363) (lf 10201374744) (lf 1204363) (lf 1204363)) (lf 30239724216359) (lf 5973352521) (lf 202317119488048)) (node (node (lf 43432789794823) (lf 11677728814) (lf 43432789794823) (lf 43432789794823)) (lf 15906218155) (lf 14027423944) (lf 3482023)) (node (node (lf 47832446984211) (lf 15436914790) (lf 47832446984211) (lf 47832446984211)) (lf 7852236853) (lf 53332287348809) (lf 3350935)) (node (lf 103914386186389) (lf 103366643826842) (lf 6376087583) (lf 3342701))) (node (node (node (lf 13355786375) (lf 15369207836) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 43435877294091) (lf 134706483716275)) (node (node (lf 97317584773263) (lf 12482773050) (lf 97317584773263) (lf 97317584773263)) (lf 792729753094504590) (lf 120410819158163) (lf 3375385)) (node (lf 1253401) (lf 1396146674501828630) (lf 119311374549144) (lf 3342663)) (node (lf 10551960966121102983182) (lf 12685107373) (lf 1089997568963535010) (lf 3252619))) (node (node (node (lf 1138699) (lf 15435874334) (lf 1138699) (lf 1138699)) (lf 11879653513) (lf 6241755149) (lf 7852597305)) (node (node (lf 5570224147) (lf 1876032) (lf 5570224147) (lf 5570224147)) (lf 97318524493969) (lf 7852499029) (lf 3260709)) (node (lf 17044376608787) (lf 35737953558553) (lf 104576584825607806998102042) (lf 3424599)) (node (lf 53328528777233) (lf 811075) (lf 128108608643271) (lf 3383707))) (node (node (node (lf 13624500363) (lf 14631067738) (lf 13624500363) (lf 13624500363)) (lf 102816082649227) (lf 12322848423588720623686) (lf 16443613405)) (node (node (lf 10182981059645553156114) (lf 119861129461846) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816485367955) (lf 47834326425623) (lf 3162419)) (node (lf 120409073868947) (lf 67624059232307) (lf 12839352759550854397980) (lf 3490145)) (node (lf 1400995) (lf 47834057990151) (lf 15906463915) (lf 9664462864)))) (node (node (node (node (lf 1105927) (lf 10469269532) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 14027399367) (lf 67627817787443)) (node (node (lf 81605370723237347941498886) (lf 133052584837166) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 15906349229) (lf 47834460741651) (lf 3162383)) (node (lf 47832446984199) (lf 12148170901) (lf 5973401625) (lf 3473729)) (node (lf 103914386137229) (lf 1548349) (lf 53332555800657) (lf 3457393))) (node (node (node (lf 11208417415) (lf 1335326) (lf 11208417415) (lf 11208417415)) (lf 8486322021408760414342) (lf 14698520779) (lf 134156727894194)) (node (node (lf 97317584773261) (lf 119859250413626) (lf 97317584773261) (lf 97317584773261)) (lf 1450033) (lf 133605361344659) (lf 3244315)) (node (lf 119307280507029) (lf 101717107957911) (lf 67626206978131) (lf 3342667)) (node (lf 18144022470681) (lf 851282596235411612) (lf 958565) (lf 3473785))) (node (node (node (lf 2885902347) (lf 12214255651) (lf 2885902347) (lf 2885902347)) (lf 15637749897) (lf 15906480331) (lf 206715971371064)) (node (node (lf 10134659219) (lf 14362001475) (lf 10134659219) (lf 10134659219)) (lf 32439284441139) (lf 14832804051) (lf 3211559)) (node (lf 50031738724379) (lf 4362543157) (lf 120410684874907) (lf 3211609)) (node (lf 53330676293657) (lf 1679561) (lf 127558852591782) (lf 3506559))) (node (node (node (lf 112710479126669) (lf 1876131) (lf 112710479126669) (lf 112710479126669)) (lf 6862972516324592599178) (lf 1712209) (lf 1007711)) (node (node (lf 99516339658901) (lf 126458199326806) (lf 99516339658901) (lf 99516339658901)) (lf 133603213631667) (lf 12617996332616565440534) (lf 3408183)) (node (lf 981886983818403986) (lf 67623924949019) (lf 14832853197) (lf 3228003)) (node (lf 10773348927599370633250) (lf 98531217821732469624815622) (lf 15839346858) (lf 10200793112)))) (node (node (node (node (lf 2617368583) (lf 102265050841116) (lf 2617368583) (lf 2617368583)) (lf 100617059377319) (lf 14564335817) (lf 67627683438675)) (node (node (lf 95667176464522) (lf 12214452278) (lf 95667176464522) (lf 95667176464522)) (lf 1360113478899417126) (lf 63227757748243) (lf 3522833)) (node (lf 100615582834823) (lf 16443187381) (lf 6510288969) (lf 3178821)) (node (lf 8117414157133615939724) (lf 33539064504349) (lf 12986944728738600517712) (lf 3391859))) (node (node (node (lf 84122371432583) (lf 524318) (lf 84122371432583) (lf 84122371432583)) (lf 3825606697) (lf 119860459298954) (lf 7852679253)) (node (node (lf 7674638256168252850316) (lf 126456320278586) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3288719401) (lf 1089990970819895442) (lf 3440927)) (node (lf 119309428007061) (lf 101167352135830) (lf 67626206978075) (lf 3457359)) (node (lf 35736342749209) (lf 35737953509409) (lf 2007269) (lf 3187075))) (node (node (node (lf 10403029131) (lf 524323) (lf 10403029131) (lf 10403029131)) (lf 10994466657705893576714) (lf 14027432077) (lf 8255135803)) (node (node (lf 10403111059) (lf 16241279043) (lf 10403111059) (lf 10403111059)) (lf 63225878470707) (lf 16443449557) (lf 3244331)) (node (lf 50029859659787) (lf 94298575369917379513745432) (lf 990912328639266970) (lf 3490139)) (node (lf 10805805208) (lf 1876173) (lf 7047274569) (lf 9663922192))) (node (node (node (lf 17043571204107) (lf 16241680498) (lf 17043571204107) (lf 17043571204107)) (lf 7315234859) (lf 5436465225) (lf 3195139)) (node (node (lf 1237015) (lf 15369715802) (lf 1237015) (lf 1237015)) (lf 8929043885775664726162) (lf 118761685926086) (lf 3522871)) (node (lf 33537051025429) (lf 11585104750433446281242) (lf 14832738461) (lf 3359079)) (node (lf 1417385) (lf 127008023044231) (lf 1639370194458083372) (lf 100065759117336))))) (node (node (node (node (node (lf 1138823) (lf 117657945423896) (lf 1138823) (lf 1138823)) (lf 1876149) (lf 5436416071) (lf 202317388120144)) (node (node (lf 43432789794827) (lf 11677581358) (lf 43432789794827) (lf 43432789794827)) (lf 11879686315) (lf 6510223433) (lf 3326211)) (node (node (lf 47832447000599) (lf 15435874400) (lf 47832447000599) (lf 47832447000599)) (lf 7852171315) (lf 1777753) (lf 3473723)) (node (lf 103914654638235) (lf 103916399583387) (lf 6510338079) (lf 3178861))) (node (node (node (lf 9597689991) (lf 119857237147676) (lf 9597689991) (lf 9597689991)) (lf 127004935774343) (lf 8560262142083443769480) (lf 13651140117478999998514)) (node (node (lf 82209907429036952849072140) (lf 15369420854) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 96218744414351) (lf 133605092925651) (lf 3162391)) (node (lf 819738705199775878) (lf 31339772698647) (lf 119311441666201) (lf 3342661)) (node (lf 18144022421519) (lf 103916399665309) (lf 13060754226330580041762) (lf 3277173))) (node (node (node (lf 92919001391241) (lf 786462) (lf 92919001391241) (lf 92919001391241)) (lf 11342766217) (lf 6241787981) (lf 16443416757)) (node (node (lf 3422724115) (lf 14630469696) (lf 3422724115) (lf 3422724115)) (lf 4362477609) (lf 7852433491) (lf 3178789)) (node (lf 7969822190145161576584) (lf 35737953558581) (lf 104576584825608357357961290) (lf 3342675)) (node (lf 35736342732825) (lf 581699) (lf 1612345848116297766) (lf 3342715))) (node (node (node (lf 13624270987) (lf 14362001443) (lf 13624270987) (lf 13624270987)) (lf 102815948431499) (lf 44535523139599) (lf 1941725)) (node (node (lf 14161436819) (lf 1876046) (lf 14161436819) (lf 14161436819)) (lf 102816619602099) (lf 1761367) (lf 3457327)) (node (lf 102814874558603) (lf 1531963) (lf 53332555816989) (lf 3408225)) (node (lf 417827) (lf 56630151028807) (lf 128108407095464) (lf 9664315408)))) (node (node (node (node (lf 1335435) (lf 126454038577176) (lf 1335435) (lf 1335435)) (lf 56628003282983) (lf 7047094345) (lf 1990771)) (node (node (lf 43433863536647) (lf 11677769774) (lf 43433863536647) (lf 43433863536647)) (lf 12685025453) (lf 1728595) (lf 3514795)) (node (node (lf 30238650327047) (lf 16241279077) (lf 30238650327047) (lf 30238650327047)) (lf 7852171285) (lf 6510288983) (lf 3375425)) (node (lf 103914386186381) (lf 103366643761306) (lf 6376054863) (lf 3285391))) (node (node (node (lf 10134610055) (lf 126454307012636) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 50033081278475) (lf 134706483585203)) (node (node (lf 114910844559503) (lf 12482797626) (lf 114910844559503) (lf 114910844559503)) (lf 96768768688270) (lf 133605361377491) (lf 3424537)) (node (lf 84628054252200188107210772) (lf 1396146674501730326) (lf 119311240331416) (lf 3162443)) (node (lf 10551960966121102950414) (lf 12685107357) (lf 827491) (lf 3375481))) (node (node (node (lf 1812062219) (lf 16241279006) (lf 1812062219) (lf 1812062219)) (lf 15637815465) (lf 100344827939109294114947084) (lf 7047159865)) (node (node (lf 3422773267) (lf 15435874368) (lf 3422773267) (lf 3422773267)) (lf 97318457409704) (lf 6241820693) (lf 3309861)) (node (lf 17044376608779) (lf 4362543159) (lf 121510733439179) (lf 3473751)) (node (lf 53330676293661) (lf 630857) (lf 127008828350631) (lf 3408255))) (node (node (node (lf 42333143932939) (lf 786467) (lf 42333143932939) (lf 42333143932939)) (lf 12550791339) (lf 12322848423588720623630) (lf 16443482301)) (node (node (lf 86321931657363) (lf 14362083414) (lf 86321931657363) (lf 86321931657363)) (lf 133603213615283) (lf 12617996333166656897094) (lf 3277107)) (node (lf 120409073868939) (lf 33539064422427) (lf 12839366271999003951132) (lf 3514795)) (node (lf 1466531) (lf 56630151012359) (lf 15235375275) (lf 126453501706256)))) (node (node (node (node (lf 1006706695) (lf 10940022812) (lf 1006706695) (lf 1006706695)) (lf 88858040197222780681601030) (lf 14564270279) (lf 64329148555347)) (node (node (lf 96216999387275) (lf 102266795671606) (lf 96216999387275) (lf 96216999387275)) (lf 1433647) (lf 63228026200147) (lf 3211535)) (node (lf 84023517546404981246148614) (lf 16443154611) (lf 6510288981) (lf 3506497)) (node (lf 6936696433977169445004) (lf 35738222026805) (lf 53332555800609) (lf 3482023))) (node (node (node (lf 13355901063) (lf 11677319198) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 120410282221707) (lf 134156727763122)) (node (node (lf 6493974569610265067656) (lf 12483035194) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 35737416622125) (lf 1089990970954121427) (lf 3326235)) (node (lf 119307280507017) (lf 100617327796375) (lf 51133398278171) (lf 3391821)) (node (lf 18144022470673) (lf 35738222010417) (lf 1876195) (lf 3506553))) (node (node (node (lf 5033385995) (lf 12215148598) (lf 5033385995) (lf 5033385995)) (lf 1400875) (lf 13758980237) (lf 206715166064696)) (node (node (lf 10403094675) (lf 14630469699) (lf 10403094675) (lf 10403094675)) (lf 63225610018867) (lf 16443416787) (lf 3309863)) (node (lf 32437673615379) (lf 4362543145) (lf 120960977617098) (lf 3359067)) (node (lf 53330676293649) (lf 1745097) (lf 127008761233574) (lf 3539327))) (node (node (node (lf 918828891648401546) (lf 15435874339) (lf 918828891648401546) (lf 918828891648401546)) (lf 1417261) (lf 53331750412365) (lf 25636585566)) (node (node (lf 117108525703317) (lf 133055269191766) (lf 117108525703317) (lf 117108525703317)) (lf 133602945163411) (lf 119311441748167) (lf 3424567)) (node (lf 981886983818403978) (lf 67623924883483) (lf 121510733389981) (lf 3260771)) (node (lf 1384611) (lf 127008023060679) (lf 129757540335786) (lf 10200834072)))) (node (node (node (node (lf 4764852231) (lf 10469507100) (lf 4764852231) (lf 4764852231)) (lf 96218610196615) (lf 15638077641) (lf 67627683438643)) (node (node (lf 95667176464518) (lf 117659958689846) (lf 95667176464518) (lf 95667176464518)) (lf 1360113478899417102) (lf 63228026183699) (lf 3178773)) (node (lf 118207768879239) (lf 16443220149) (lf 53332287234073) (lf 3195205)) (node (lf 8117414155484147122316) (lf 33539064438813) (lf 12986944728738600517664) (lf 3424627))) (node (node (node (lf 92918464454791) (lf 548894) (lf 92918464454791) (lf 92918464454791)) (lf 7046832169) (lf 1679437) (lf 7852679221)) (node (node (lf 7674638256168252850312) (lf 133053390143546) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4362477615) (lf 1089990970954113170) (lf 3473695)) (node (lf 6789122479188201341064) (lf 828762948696850582) (lf 67626072694859) (lf 3490127)) (node (lf 53328528793625) (lf 1441187618913452080) (lf 1892455) (lf 3219847))) (node (node (node (lf 11476770955) (lf 1335360) (lf 11476770955) (lf 11476770955)) (lf 10994520700901422022666) (lf 15906611405) (lf 1702428286762303546)) (node (node (lf 12013723795) (lf 14362001486) (lf 12013723795) (lf 12013723795)) (lf 63225610002451) (lf 14564368533) (lf 3309867)) (node (lf 50031738740763) (lf 101717107974297) (lf 120410617757850) (lf 3244381)) (node (lf 10805805200) (lf 1876181) (lf 7047274537) (lf 95667175669776))) (node (node (node (lf 25840603766799) (lf 100067235512366) (lf 25840603766799) (lf 25840603766799)) (lf 4094042157) (lf 6510223439) (lf 3227907)) (node (node (lf 17044108140563) (lf 126458467762266) (lf 17044108140563) (lf 17044108140563)) (lf 8929061900174174208146) (lf 972895731106496662) (lf 3211577)) (node (lf 33537051025421) (lf 11585104750433446215706) (lf 995415378645057692) (lf 3424615)) (node (lf 1482921) (lf 117661167575174) (lf 1941709) (lf 102264782405656))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220a48ac5b30bf9 0x1f9248bc2c10592 0x245e48b87df057e 0x181c30682810bf9) (w 0x11fc2c2846c9233 0x24662d989189237 0x24761e383cd0b89 0x247e0f181e90b8d)) (q (w 0x1df2490c41d07c1 0x249638789238f9a 0x1c3c35dc7cd0d75 0x1b92494c1ab124f) (w 0x24b63bf892b8f66 0x176c483492f853a 0x24ce290880e9263 0x6aa49ac7cd0e1d))) (q (q (w 0x1a343da493782be 0x1c6249cc7810ca6 0x24ee1e287198d22 0x1c5a499c933120d) (w 0x24f636083c50d1e 0x1c4c49fc7b30f61 0x1e4a4a1c6531283 0x22da4a2c7b10f66)) (q (w 0x1074297494782be 0x252e2d585d09293 0x1b8a4a6c52707c1 0x1ecc3b4494f8f9a) (w 0x168c4a9c7b112a3 0x168a4abc65512ab 0x19424acc1c50b0e 0x1aec3b2495b8bb6)))) (q (q (q (w 0x19da4afc1af12bb 0x1eba349c6930f96 0x1f343b249618f9a 0x25963e687ca92c7) (w 0x168c4b3c6770eca 0x25ae49187ae92d3 0x25b62ed895b0b8a 0x1fba380c7cd0e01)) (q (w 0x1a343c0496f8912 0x25964b287ae92e3 0x24d437149738cee 0x25d64b086f28dc7) (w 0xcf249cc9390b8d 0x9242f34977868a 0x25ee228892092f3 0xcf24bec7cd0f21))) (q (q (w 0x1b0a4bfc11905ee 0x1eb43c449818d22 0x26162fe86cb1307 0xf4c2fe89830e41) (w 0x1a6e3b7869a9307 0xa724c3c26f0565 0xbd419e4989842a 0x155c31585f09317)) (q (w 0x263e4a78790931b 0x19da4c8c2bf0789 0x1a443eb49938faa 0x1afa361c6c30cee) (w 0x209a4cac6e70f2e 0x20ea4cbc3c10736 0x140a4ccc83704de 0x57c0d6499b823e))))) (q (q (q (q (w 0x1754129833a933b 0x7043f6499f844a 0x193c30649a1838a 0x1e441e285a31347) (w 0x17524d2c70f0eca 0xbe400949a7845a 0x1ef437649a983de 0x7d417186c70ddb)) (q (w 0x26b61a7832a9357 0x26be15e85e30c11 0x26c620a841d0a05 0x18224d9c97d0ef9) (w 0x17d24dac657128a 0x6b24dbc2af00ce 0x40c0d749b9932a 0xc4417d49bb837e))) (q (q (w 0x26fe380870e937b 0x174a4e0c7ad0e41 0x249c0d749c38456 0xebc45649c58786) (w 0x27264348012938f 0x1c5c4e5c76f0ed9 0x1cf24e7c5a1139b 0x1dbc39f49d18f2e)) (q (w 0x1bda4e9c6e90e7f 0x25742d0468b8d16 0x5940b4801293ab 0x1d943e6875693af) (w 0x1c0e3e487028eaf 0x275e42d89d71169 0x59c436c86d0025 0x275e4eb816b02c6)))) (q (q (q (w 0x4a4e7c9cf0785 0x21c4009485f90be 0x216e42d801290e3 0x1b441e986890e4d) (w 0x276e3e8867693b3 0x13f24a6c5251299 0x27341e149dd895e 0x278634686e693bf)) (q (w 0x23ba4f1c7150542 0x5d24f2c5850b1e 0x237a0bac177001a 0x5de4f288410b22) (w 0x1bca43ac8750025 0x250432a49e58f9a 0x27a64f2870e93cf 0xcbc4f5c68f0df5))) (q (q (w 0x1ecc3a649ed8d82 0x13cc4f8c6bd13df 0x27d63e6874893e7 0x1a2c35e49f78f5e) (w 0x1834348879a93f3 0x1b044f5833093f7 0x27fe37282a093fb 0x1f4a42bc8570025)) (q (w 0x1b9e33b86e70f2e 0x1a443754a018542 0x28164f7873a9407 0x227a503c47109e6) (w 0xd0a504c8c5069e 0x15d41f04a0b8456 0x228c287889e941b 0x28464fa8764941f)))))) (q (q (q (q (q (w 0x2322347c68f0d81 0x1bba360c8a3069e 0x1a0e36682e50d06 0x1bbe47988690411) (w 0x1b42434c71d07a5 0xaca344c1f50d12 0x38c199801300c6 0x1b46130838f0716)) (q (w 0x18d2509c16f071d 0x285e2db8a158b7a 0x28661c680690715 0xd0a50dc4b10a01) (w 0xaaa50ec1eb03de 0x9bc2fa4a1f84de 0x26164c281f49443 0x1ce2511c5ab0be5))) (q (q (w 0x289e3b28a258f9a 0x1f243ac4a2988e2 0x18e23a5c74b0eb3 0x274435f4a2b8b56) (w 0x28be4b8874e945b 0x6ba37bc92b0ded 0x1ecc39d492b93e6 0x221c2c988369463)) (q (w 0x28d611585d49467 0x1f2a51bc22b0565 0x24d633b83c3126a 0x28e645e839b105d) (w 0x28ee418839b117d 0x28f6463849911a1 0x6ba51fc5db0b91 0x214c0094a41927a)))) (q (q (q (w 0x287650e80129487 0x281e4628a071185 0x3ea432c8650025 0x16f43194a45862a) (w 0x9b41574a478b6e 0xa844ca81ae9493 0x149425485009497 0x8ce0f58232949b)) (q (w 0x22f44268151105d 0x1f563b787d4949f 0x14a2528c6c3035d 0xcf2529c3d907be) (w 0x1e5252ac11905e6 0x1ac2fa4a578d1a 0x296e287888894b3 0x297630389450cad))) (q (q (w 0x2da3cfc7b30f3d 0xd8a52fc05f00ca 0x1bd2530c1fd0406 0x109a531c79d0f92) (w 0x1ebc32b4a6584a6 0xc4418c838c94cf 0x1bde37b82a294d3 0x1b1c535c7bd0cf1)) (q (w 0x194a536c1f5000a 0x18f432a4a6f8bb2 0x29ce290865494e3 0xf0a3cec7c90f39) (w 0x1b8c1e14a758e1e 0xb4c19c4a77853e 0x19ec33c800494f3 0xcbc4ba86568cf3))))) (q (q (q (q (w 0x29ee4df837e8cf7 0x29f643f834f1105 0x2102348c6910e11 0x29ca384c5870b0a) (w 0x8542e54a7386a6 0x7c42db85ac8b97 0x29fe34686f88b5b 0x1a4540c06b0bf1)) (q (w 0x95c2fd85f29507 0x211c2c988e2950b 0x19c2fc47098e12 0x176c32b4a8780ca) (w 0x25f64be87389513 0x1a3438a4a8b8c1a 0x2a3601c82b08d1b 0xf14346c68d0f29))) (q (q (w 0x2a461a7883c951f 0x155c506c5711419 0x5b4258855e9527 0x2a5e26e8648952b) (w 0x2a661e089e90659 0x2a6e4a6811b09fd 0xaba54ec16d0ab1 0xaba54fc289051e)) (q (w 0x29fc3c04aa18486 0x29fe16e837c8f03 0x2232551c4d70975 0x263c14f4aa5855e) (w 0x1cbe3de872e931f 0x1e42553c5d90cad 0x16144614aa993ea 0x12bc2af4aab9192)))) (q (q (q (w 0x2abe3d9877e955b 0x2ac601a80390a09 0x1404559c4db07c1 0x1ce255ac4591362) (w 0x80c168496192c2 0xd4c1a08898956f 0x17ec2fa4ab9868a 0x17243c0832e9577)) (q (w 0x2af621d855e8f03 0xa7a4c7c98f0c15 0x27ec3754abf93c2 0x27ee12282328dd7) (w 0x2b0e1a18ac1867a 0x18323fcc7f90025 0x29ac38e4ac58f26 0x29b2535c3d3000a))) (q (q (w 0x4a16dc2d505b6 0x169431a41f783ee 0x2b2617a8342958f 0x7d2565c2f50725) (w 0x12c1f049d993b2 0x277c2cf404b8402 0x2b3624485a293bf 0x1402567c76f0f31)) (q (w 0x10d42ad4ad1895e 0x25344cd4ad38aea 0x2b5e270863295ab 0x222a56cc4ab0ab2) (w 0x140255ec659157a 0xf1256dc505082e 0x1a0c0fa4add93d2 0x116423080ba8d07))))))) (q (q (q (q (q (q (w 0x6ac4f884f088c3 0x25742cf4adf8cea 0x114c2ac4ae18356 0x4140d54ae38abe) (w 0xbd431c4ae58b22 0x2ba62e785ac95cf 0x1952575c2e90679 0x167a4b2c67712ca)) (q (w 0x1d643e74aed92ce 0x10ac2178a6a95df 0x107c20a85d495e3 0x2bd62d5863295e7) (w 0x2bde19689f9035d 0x2be618b862f0c91 0x19424f3c9e70781 0x174431985d90c76))) (q (q (w 0x11bc513859c95f7 0x28442d14afd88fe 0x27043a14aff89e6 0x29aa245c48b07a6) (w 0xe2a3a1c49b0922 0x168a4e0c317063e 0x12040d68b0192ba 0x5440d54b038102)) (q (w 0x14844aa8656960b 0x129421e49558bb6 0x2a841594b0787c2 0x15243ab859e9543) (w 0x2c262ff85f08eaf 0x18d2567cacf0ed9 0xb4c31b4b0b85ea 0x168c513846c961b)))) (q (q (q (w 0x27ae4f58750961f 0x2c32588c5671031 0xe541c74b0d8c76 0x2c564fc832c9627) (w 0x25463a689510b3d 0x181a58bcb010355 0x27cc0d54b1988fe 0x171258dc11313e7)) (q (w 0x9cc5654b1d8bb6 0x2c8623d85a2963f 0x2062591c2430465 0x16a42e24b258376) (w 0x1f3c33b4b278ef2 0x2ca60df87fa8f9f 0x1f5633b87d50ea1 0x1b0c49b4b2b89e6))) (q (q (w 0x20dc4408b2d8cba 0x159c1d78818965f 0x2cce1a289e69663 0x2cd611183610681) (w 0x6aa393c72707a5 0x2c960a5816b164a 0x18ca59bc3db0879 0x2cee2d58b398c86)) (q (w 0x20dc2c681bf165d 0x2cf62d285f8965f 0x195a59fc1210ff5 0x2d062ed85c512d6) (w 0x2972379c9630de5 0x2cba4b1c5db08fe 0x1fec06f812705ea 0x1374292888d0c6e))))) (q (q (q (q (w 0x297628284fd01fa 0x11fc30389b30b89 0x1dbc3a84b2f8bb6 0x18cc2d28b2e8ea3) (w 0x2d0e2fd83eb0c86 0x26a2595c1131655 0x2d0c4444b4584e6 0x2d2634887d6968f)) (q (w 0x22325a5c6770702 0x221c2008a5d168e 0x13f252ec8931116 0x15c42ab4b478802) (w 0x2d0c4434a5d94ba 0x22244498b43911a 0x17a431984dd168e 0x25143034a5d94ba))) (q (q (w 0x251644985db12b6 0x1bf25a6c1bb106d 0xcb43eb86fd8e36 0xdc2804b4f8cee) (w 0x7545764b5189fa 0x21fc092850496a7 0x258c597835307c6 0x1494443888d0ff6)) (q (w 0x22224b1cb510a0e 0x18cc2d289631686 0x17ec4498a5d0c86 0x251623f894492c7) (w 0x29763038acf0b39 0x11fc48d897d0c0d 0x2d5637e83309687 0x2d1a4b1cb3b12c5)))) (q (q (q (w 0x2f43ef4b3b96a2 0x1ec05281b3056a 0xe401b8340814b 0x2d5e23f860a968f) (w 0x1e5c3e9c7d30ced 0x25cc4ad4b598f2a 0xcf401a823292e7 0x17fc1f04b5b8676)) (q (w 0x258e448896316bb 0x20da5afc5070b39 0x2d8e2d08b61838a 0xfac3038aa909dd) (w 0x2d964438aa988fe 0xf84253888914b6 0x17ec44885db0bfe 0x16044498963091e))) (q (q (w 0x176c5b24b67911a 0x2942384b6594b6 0x1e4439d85a30c16 0x1d343e687b30eca) (w 0x11fc2c184ef0e92 0x1d3608981aa814b 0x12bc444858316c9 0x17ec4468b671116)) (q (w 0x2d964498963091e 0xf4c3b987bd0e39 0x1c943b187a88e3b 0xd025b3c3d30c82) (w 0x27bc2784b698496 0x38419e4b6b8ed2 0x2dbe11285d296db 0x1672390c72107a5)))))) (q (q (q (q (q (w 0x2d725b8c47f12ce 0xe41ff4b739122 0x2dde2e88b758ba6 0xf8c3cb874f09dd) (w 0x92430385d70f2a 0x11fc5bb85d90bce 0x129c4448a5b110e 0x123c2fd889116e6)) (q (w 0x16045b285ab12c6 0x17444bc85d68f2b 0x118c052888692f3 0x222452d83e108b6) (w 0x1e5444584af0956 0xf8c4b1848f0bf6 0x22445b285ab12f2 0x2ca441b40a5911a))) (q (q (w 0x214c009811b08c7 0x17743b18b268f2b 0x6c00287430d0a 0x13bc279842f0936) (w 0x1ce43a4891b08e2 0x1d943b787cd0f06 0xfac2c1859d0eda 0x16942e245dd88fe)) (q (w 0x1db60af854a8e93 0x258e2798a110b39 0x13f428281210a5d 0x1c9639283d2964f) (w 0x18ca594c4350aad 0x17145b2c63b0b4a 0x1ecc3d7877f12b6 0x176c3e587d10f9a)))) (q (q (q (w 0x167429c891a8fa3 0x1ecc3b2873b16e7 0x16043be877f0f9a 0xa04562477d88fe) (w 0x1ec42fe87b3158b 0x1ef432889450f0e 0x16a431987730c76 0x223c42888850b4a)) (q (w 0x11fc44985db0c1e 0x17143be86768bfb 0x160444985db0fa2 0x1d944ac88828f63) (w 0x251613985f48fa3 0x1f2c33b865d1102 0x20dc21c87d10f9a 0x141408f811b0026))) (q (q (w 0x14bc2fe87b107c6 0x221c59d847f0a0e 0x294429888d0b02 0x1f2e44883e1087e) (w 0x1ec25bcc4351525 0x296c44383eb0bfa 0x2224445843f1126 0x1f2c446889116f2)) (q (w 0x22441f08b791116 0x1f2e14089828bfb 0x181c306851d0a2e 0x223c44287910fa2) (w 0x254c32847d18bb6 0x140408d87fa96f3 0x16825bdc5070a42 0x2df6040846f144e))))) (q (q (q (q (w 0x6b25bfc9670b41 0x1cf639e87970d7e 0x168a5c0c08108e2 0x1dbc3ae4a299452) (w 0x2e0e0b7855e8ebb 0x10f25a4cb490ced 0x25844ad4b85800e 0x3dc27249619236)) (q (w 0x224c1f587b0970f 0x16944468a5b110e 0x10f23d8c8890c66 0x2e262f985f100da) (w 0x1ec62fe86430f61 0x224a5a4cb4906f9 0xd6459f4b8b963a 0x2cea59fc88314fa))) (q (q (w 0x2cec3d84b8d89ba 0x195c4a083c0971f 0xe541ac81d51723 0x136c4a686730ff6) (w 0x220c2ed8b8f0a0e 0x22443d88643111a 0x224c2fe83db014a 0x20640e78b0e8f63)) (q (w 0x221c0c683eb08fe 0x156433988830852 0x2942b884e50aae 0x22244468a5b1126) (w 0x190c2fe87b11116 0x28c43bf4b8f8bfa 0x28c65c5891b0eff 0x2234214888707d6)))) (q (q (q (w 0x136c31985570b4a 0x224c4448b8f09ba 0x2e3e3d8888b0bfa 0x3f441b81bf162d) (w 0x52c51883e30a0a 0x155c2ac87fb0852 0x11fc28384db129a 0xf6c44888871676)) (q (w 0x1ec44458b8f111a 0x2e3431985a50bfa 0x17f651985fd171e 0x1ec633b8aef0a91) (w 0x9d2577c3eb1235 0x19425c6c3830512 0x2e3e5bb8a5b0bb2 0x14045a880df0025))) (q (q (w 0x1ce43e687af171e 0x10a442988871236 0x1b4448897907c6 0x18cc31d888d09ba) (w 0x16ac2f88a230c72 0x2c425c9c5fd014a 0x38c06c859d033e 0x2e3c1fe801316f6)) (q (w 0x1ce43e687650f5e 0x214c4bc83e31236 0x18ec443847f1122 0x214c31c8b8d0c66) (w 0x114c22b888b1466 0x22345c983e1086a 0x17c403684291122 0x2942fe8a230b56)))))))) (q (q (q (q (q (q (q (w 0x1ce64fb84ee8bfb 0x6b23e6c35913cd 0x1ac21e48538102 0x2912588c5f50726) (w 0x7bc17f4a4581b2 0x8c60f5823085ff 0xbf2324c5bd0c91 0x7b413a42fd83de)) (q (w 0x8d60f5823484eb 0x179a17dc1ef05f5 0x7bc4de45e78b72 0x2a5e2de8a96937b) (w 0x97257cc5bd15f1 0x16d4320425d83ca 0xfd61e383f48c83 0x10c2219c3c90865))) (q (q (w 0x79412f44318792 0xb960f382e484bf 0x85a171c1e705c5 0xf2c251421783c6) (w 0x12861e584a08947 0x86210dc1e30435 0xf1c1f9421983c6 0xfc61e383f087e7)) (q (w 0x16a22d3c1e90b4d 0x161c4dd45a983d2 0x293608d8a4c9377 0x2cd249bc58d126d) (w 0x79c4d54b35823a 0x2ae61ac8ab89357 0x2bc257fc58315fd 0x16145874af18792)))) (q (q (q (w 0x2c0e2c98b02961f 0x258a3a1c3cb0e85 0x161c58b45838b06 0x1d5e2c0875692c7) (w 0x1b4258bc5931701 0x161c59246d183f2 0x281e5558a06964b 0x12342c6850009)) (q (w 0x19f400246878d0e 0x19fe33f80048cfb 0x7d2002c6810009 0x1b240fa46818d8e) (w 0x1b2636581f48d8f 0x7d2365c6cd03e9 0x1c7c1e941f58d9e 0xf4e39183d28d9b))) (q (q (w 0x197a227c737089d 0x1f0c32f46cf8f82 0x1c8e3e2865e8e3f 0x197a39bc7c70cbd) (w 0x1f5c33b465f8f76 0x1ae63e486b88cef 0x1aba227c7c9089d 0x1e5c34c46af8f66)) (q (w 0x1ac63b786b08d33 0x1aca34ec71b0d39 0x1ef43b946b38e36 0x1ca63de87288e37) (w 0x1a9a34ac7bd0d29 0x1ef436946a78f7a 0x1b6e3de86da8da7 0x19f232fc7bd0cbd))))) (q (q (q (q (w 0x1efc363467d8f7e 0x1b363df86cc8d8f 0x19fa3b7c7ad0ee9 0x1eb4364467f8f5a) (w 0x1c863d687208d93 0x123b9c78f0eed 0x1e3c36540058f1e 0xf4e3c783d28d97)) (q (w 0x1cca351c7630d45 0x1d8c3a247338ec6 0x1a163b186848e8b 0x1a92392c7630e49) (w 0x1c3435b46a58e1a 0x1b6638686d88d6f 0x1a1a370c70d0dc1 0x7ac00946878e1a))) (q (q (w 0x7ee0fd801283d7 0x4a0f8c1f10025 0x7b400941e183c2 0x7be0f7801283db) (w 0x4a0fcc1f90025 0x21cc009470d90c2 0x1dd641a80128ec7 0x4a3bbc8790025)) (q (w 0x205c009478f90fa 0x2e00582088027 0x822007c00f0411 0xf342d340118022) (w 0x169e1e685a88413 0x169a104c5af0411 0x135c57c45a78b5e 0x1d362c8874c8b53)))) (q (q (q (w 0x29623cbc58515f9 0x70c58147ad80d2 0x1eee2c88b2a8f67 0x1c923dec58f1551) (w 0x256a3dfc5130a16 0x8bc17d47398e72 0xcd619a89bc8f83 0x7ba3e1c02b0465)) (q (w 0xf023e2c00f0016 0x38456147c78736 0x1a4c38747c98012 0x205e346860a8faf) (w 0x1a1437848358786 0x19544fb84f090c3 0x21e626a8ad690e7 0x21f631a84d70c71))) (q (q (w 0x1a1a4fbc73d08e5 0xf8c4bc4a598216 0xfb41f28a6a9553 0x2b5e3ac87ce9557) (w 0x12e257cca570c15 0x8bc1a04afd81ce 0x2cae11f86889607 0x195a5c0c7d70789)) (q (w 0x290a5c6c3c51282 0x2e3e00780110016 0x11ba5c9c20b0ba9 0x1cf604084830e7a) (w 0x290a563c2d3158d 0xff45214b95845e 0x2e660908500972f 0x2e6e0a5848f0ab1)))))) (q (q (q (q (q (w 0x4145728adf0d85 0x2e7e1fe8504973b 0x2e864c9868f0355 0xf025d1c3e308d9) (w 0x1d2c2784ba58e32 0x126428a81050a92 0x41c439474b8cb2 0x1f5e3eb83c090e7)) (q (w 0x2e9e303897d08d9 0x20da5d4c5fb0be1 0x2e8c27e4bab8356 0x224a5d1c48f0a66) (w 0x3f42814bad92f2 0x2ec62fd8606975f 0x21ca5d9c03103d5 0xf94578487386a6))) (q (q (w 0x3745214bb587da 0x2eb25dbc50116a2 0x2eb644883e307d6 0x156406e806b1485) (w 0x2ee62808b510aae 0x1efc3bc4bbb894a 0x2a6c08f8a42977b 0x1a1c39683f29537)) (q (w 0x2f060a58558977f 0x10a45e1c14b0ab5 0x2f1e2478500978b 0x2f261e2868d0c19) (w 0x14123e4c0e70f91 0xcc2824bcb87c6 0x2e3e4488b8e979b 0x25e25e7c1cf13bd)))) (q (q (q (w 0x288c2d58273172e 0x17f425980a51122 0x2f4600f83f4972f 0x2f4e23f846f1236) (w 0x2f562ec820b0ba5 0x2f5e2bd857d07c1 0x1d025ecc5a50c51 0x129c5c34bdb8e32)) (q (w 0x19644c94b878c86 0x11b43958bd097bb 0x14742ca86cd08de 0x2f860ea83c097bf) (w 0x20da5b1c47f16c5 0xc141e04be392b2 0x7d431f83550c4e 0x1c944d282c3058e))) (q (q (w 0x296c28e85971746 0x15942b18be30a0e 0x1a4c23f888316c6 0x1c645ee89cb0e7e) (w 0x21444ed879f0cee 0x12f25b1c88f110a 0x2e8e28184fd01c2 0x17425f2cb611105)) (q (w 0x176c44985ab07ee 0x1f4c52b86070bb2 0x2fa61ea8b8897cf 0x259e4b38be50b41) (w 0x8bc2eb4beb88fe 0x11bc5e8846c97db 0x266e1fe899a97a3 0x2925f7c5d91295))))) (q (q (q (q (w 0x2f9e2fd859517ce 0x10a45f8c5ab0be1 0x2214447889317be 0x2fce28785630aca) (w 0x2fcc2ed89190c0d 0x264c3e9873f14ae 0x147439087890b2a 0x158c2b28885111e)) (q (w 0x2d8c52d889517ce 0x2aa448d491997d6 0x17c45c4842907aa 0xc2c3204aa98b56) (w 0x2f942d14b638cae 0x2f9e23f89931396 0x129c31949199232 0x2d8c3284beb8c86))) (q (q (w 0x2fce090850296c7 0x18d25fac3f70ba9 0x2fe61758bf78c8a 0x2fee223844308d9) (w 0x11b4029801b0d0d 0x128c3a38bfd88e2 0x2ffe27784f3019a 0x2f8a600c3fb1485)) (q (w 0x30163db8c039396 0x15b6390875f0ad9 0x12823afca5b17cd 0x34e312862301a6) (w 0x10ec21a894d176d 0x2ede44885570ab2 0x156c25881691485 0x14c2194c078aae)))) (q (q (q (w 0x2e2604c47108da 0x47c2314c0b88ae 0x4945cf44638f2a 0x290c1fb8ad48f2b) (w 0x224421a843b07c2 0x302400083f4973f 0x2f7c39587310866 0x145c28e86cd0e42)) (q (w 0x2b5460347218b2a 0x15ac5fd881907c6 0x12c45cf8721087e 0x22144478891176e) (w 0x2eec29087fb09ce 0x158444585071126 0x1cc607e8baa8e43 0x2f9c4c9873f0e41))) (q (q (w 0x1f2a390c9190ebe 0x176c303860d0896 0x1f2e442888f0ebf 0x1c8248cc3e30a05) (w 0x14743e98a570f96 0x1c865f385950a2e 0x1f7a5cfc4af1771 0x6cc02f80650172)) (q (w 0x16742cf8a430902 0x1da420d841507f6 0x2fc42fc89ef014a 0x123c25a854f09de) (w 0x167a5d5c3e30b56 0x13f25dcc3c1139a 0x17f41fb894b0842 0x2a6e54d84fe9777))))))) (q (q (q (q (q (q (w 0x13f45db83f71419 0x1c844b34bb79122 0x484568472188fe 0x6b4043868692cf) (w 0x42c1f289810e4e 0x168c4b18b0f0ee2 0x15a42b581bb002a 0x5b440c88371486)) (q (w 0x10a421d814b02d6 0x223c2b085570ab2 0xea5efc851110a 0x3f443f803d045e) (w 0x204592874d0fbe 0x1e5c41b8a4300f6 0x10a421d814b02da 0x2e52592c5570ab2))) (q (q (w 0x5bc55e4b9594aa 0x175255ec65b1102 0x19441a285d9172a 0x2fb45214b958caa) (w 0xe3c17985ef17cf 0xd0a5f6c553071a 0x5b41c48a43045e 0x19ac5f6855f0bea)) (q (w 0x73c40c4bed8cce 0x2c962ac8b2502d6 0x2fb430980fd09e1 0x2af432d8881172a) (w 0x17645c989ac972b 0x29f432a86570c2a 0x2c945ca8b9390fe 0x1dc437e89811106)))) (q (q (q (w 0x1da449f876513ea 0x196c4408bdf0b3a 0x5b46004b2588fe 0x10a42ab855f141a) (w 0x2af459283e31236 0x2f7c2ce8765144a 0x11fc32d88811122 0x2cd42f385d4964b)) (q (w 0x12ec52183d7045e 0xc641448b8e972b 0x29541c68393133e 0x2e565ca80e501ce) (w 0x5bc5f6c43b0ab5 0x2e4e5c988829803 0x3004603c6670be9 0x9cc607c43b181b))) (q (q (w 0x196c4408b93172a 0x1da45f14b95912a 0x2e541f184ef13de 0x123c6028c030df6) (w 0x222452d847f164a 0x2c9639088951106 0x15ac216806f089d 0xfb408083a50cf2)) (q (w 0x13bc278870b0e4a 0x178434086cb03ea 0x9fc16386030c26 0x195432b8a71061a) (w 0x27d449f83c1078a 0x1d943b387690e32 0x7541ac85a30ee2 0x11fc4418b250ff6))))) (q (q (q (q (w 0x22244288885111e 0x1c8444a865b14b6 0x13bc309895a80df 0x1d943b489f5127e) (w 0x18444b88b8a8203 0x123c27787390e9e 0x11fc080859d17be 0x2224037889307d6)) (q (w 0x225432d888114b6 0x10ec2ae406f8e42 0xc5c324410182de 0x180e5228144889f) (w 0x290c11783fb0bad 0x2fba3b3c5ab05ee 0x295c277860707c6 0x2c963b2876b13ea))) (q (q (w 0x175c3dc820b16a9 0x21fc1fd811315f6 0x2b9c08082d31352 0x4062d585fd0c72) (w 0x38c21d876705f5 0x15642ab8633062e 0x1d9e2d585fd0c72 0x2fc41f1843b17cd)) (q (w 0x2c944fa85fb09de 0x222441b89590eca 0x12d424785ab14b6 0x25640898b6a95f7) (w 0x123c57d887f106e 0x220c52d88890ece 0x40608088368ecf 0x17644a583fb16ed)))) (q (q (q (w 0x30145218a7d0cae 0x300408084b515f6 0x222423f88830ece 0x40603785ab14b6) (w 0x1d9e2eb84190ba5 0x29f62d586630c65 0x17ec2ec847f14b9 0x153c5d58bf11296)) (q (w 0x2224080856114fa 0x1752080c06f14b6 0x167a553c345154e 0x2d944b04afb96d6) (w 0x224c2ab84291462 0x1bc080889307d6 0x256a4b0c88914b6 0x24fc5ff84ef098e))) (q (q (w 0x1d943b48a2513ea 0x2dae1f5847f0b3a 0x2f3a5cac16b0719 0x21445b54bab8736) (w 0x224c4b08561110a 0x14c4037860f0202 0x30224b0c88914b6 0x169c5fd87790e66)) (q (w 0x22145c5847f16d6 0x2744307853110a2 0x123c277874f12e2 0x2584037889307d6) (w 0x1be444810114b6 0x16ac31986611711 0x2d8a080c5fd07aa 0x14d4248859d12a6)))))) (q (q (q (q (q (w 0x2cc42ce49618cb2 0x18ec2fd87690ce6 0x13bc39c87bd13de 0x169c38d87a512c2) (w 0xfac2ed877d0b8a 0x220423f81011126 0x222c32c88950cba 0x27443b48b728203)) (q (w 0x1df6277874f13de 0x12e433080e70c69 0x2eb41ea83d71712 0x1df432c88950b56) (w 0x222c080848f08fe 0x1c844448a5b00de 0x1ef41f588928f7b 0x404247847f0efa))) (q (q (w 0x222c52d88890e42 0x19b4319410180de 0x2bba3dec5ab1552 0x1ef444985dd0856) (w 0x11fc2ce8765144a 0x2144442888f1122 0x196444a8a5b1112 0x1584390806f1116)) (q (w 0x114c5c445dd8202 0x2c923dec5ab17e2 0xfac44987bd0bf6 0x123c23f859d0efa) (w 0x225452d88890bba 0x1c84037888b0cb2 0x1412037c1010ac2 0x2c3c4b183e301fa)))) (q (q (q (w 0x10a440c88370376 0x15642ab814b02d6 0x8bc55383408203 0x1bf449f8b93024a) (w 0x2d842d187710ed2 0x85a2eec3fd1106 0xd3c34085c70da6 0xb1c14086110c7e)) (q (w 0x1834303895b0cae 0x1da44918a57127e 0x220c2d187650ed6 0x177444985db17ca) (w 0x4042588a43002a 0x300423f8851111e 0x1bc44a865b1102 0x1f2c2d041018e42))) (q (q (w 0x2744512876b0f22 0x47c27f83e308da 0x206441b8a430376 0x5ac0b684291126) (w 0x11fc2ac8557176e 0xff4281477d9802 0xe3c18982fc8f97 0xfe428149618726)) (q (w 0x22442ff83e114b7 0x22046008a430a0e 0xf82553c8950cb6 0x17c421a8ad507f2) (w 0x47c3e585ad154e 0x1df425884a51486 0x147428b85210ff6 0x220460081010a0e))))) (q (q (q (q (w 0x1c8444888950cb6 0x258c41b410180de 0x3f4231847f0efb 0x141c2fe84170a0a) (w 0x15642ab806b0296 0x1bc08084af173e 0x24541e88b628203 0xc2c344878d0f56)) (q (w 0x256c32b8281047a 0x1da452b893f0c1a 0x176c2ce8a5d0ed6 0x1e364ea81aa88c7) (w 0x3f441b81510376 0x11fc23185070a02 0x29f42bc88931032 0x223c32d8895095e))) (q (q (w 0xcb252ec56110a2 0x5f43be4a7d8c2a 0x2cfc3fd83c1025e 0x1414441852701fa) (w 0x1df623f8be509fa 0x2e2c449861112b5 0x24fc3be83e307ee 0x1da438c86b31246)) (q (w 0x11fc2ce87710eca 0x2a6e4488a9a8efb 0x2a6c1fc8b7b1485 0x1df428385210ff6) (w 0x1774521477d957a 0x17c42fa85ad04e6 0x177623f88950cce 0xe4437e82d30659)))) (q (q (q (w 0x17d42d086710ee2 0x220c139887f039e 0x290c07e8121167e 0x15844488ad50a06) (w 0x176c5d885f69537 0x290c44985ad04e6 0x295c54d83f907ee 0x1fec5a685a10ed6)) (q (w 0x15442ee85070a42 0x11fc3be84b10a9e 0x28342ba85791032 0x22042b08891112a) (w 0x1c84037810114ba 0x21fc1a9832c8bbb 0x18da2fbc2d305ea 0x1bf42fb877d8cc6))) (q (q (w 0x3f42ce87fb0ee2 0x13f428285070a4e 0x118a2fbc47f0ac2 0x224c23f8851111e) (w 0x2a9e21d8aac9537 0x2a6c5bd8a4302de 0x28342fb83f907ee 0x22042ee860f095e)) (q (w 0x2244080856114ba 0x2d8a080c06f0e42 0x1c943c987a9127e 0x118c2b285630ebe) (w 0x10ac38e45dd8bb6 0x176c5978ba70b4e 0x10a451845f788fe 0x17ec5c485f50b4a))))))))) (q (q (q (q (q (q (q (q (w 0x290c1f182730bee 0x145c5bd84fd16a2 0x224c23f85dd0a0e 0x17f45dd83d5080a) (w 0x222c4288885111e 0x2f945874a31912a 0x118c2ee853907ce 0x19644288885111e)) (q (w 0x10e44a24a5d88fe 0x2b124a2c11f1486 0x2aa65c58915155e 0x251428183e30bee) (w 0x1fec3bc878b0b4e 0x147428b85210e4a 0x10fc2ed8a5d0a0e 0x2e5c05283e11126))) (q (q (w 0x129c442888f1122 0x1bc518847f0966 0x19744408659112a 0x29639081011116) (w 0x251632282ef0c69 0x2e242f28601171e 0xf542d583f71296 0x14f42cb873094bb)) (q (w 0x1c41d7819c957b 0x70c40c87df02ce 0x2af42d081b3169a 0x1e6c3cc89811396) (w 0x197444085fb0c0e 0x18c45c447df906e 0x9cc3ef8abd9622 0x22442818ad51486)))) (q (q (q (w 0x2254259865d1102 0x1fec283888b0cb2 0x9cc55e47df8a42 0xfe42fb8a430bf6) (w 0x177428b87df07c6 0x101452e88930bb6 0x12cc23f80a507aa 0x2144442888f1462)) (q (w 0x225432e888100de 0x1c84080888b0cb2 0x6ec35d8730814b 0x140c41b87d102a6) (w 0x10fc2be85071032 0x129c44983e108c6 0x223c44885fd172e 0x17762b0889510a2))) (q (q (w 0x9cc398c167071d 0x12cc56a8a430fa3 0x141c29084fd0ff6 0x15fc44983af08c6) (w 0x17741ea83d714ba 0x222c428888f1122 0x2aa2231c8950ac2 0x1c943bc878b0b4e)) (q (w 0x147428b843f0bee 0x224c54d83e10bb6 0x22442fe8b97094e 0x19744408885111e) (w 0x177623f8659112a 0x2dea2fbc3af0fa1 0x2a6c2fb8a430966 0xf5c52e83f90afe))))) (q (q (q (q (w 0x118c1f185dd07aa 0x225432e888108fe 0x1c84080888b0cb2 0x1be052856100de) (w 0x12ea052c70f0789 0x1742080c55b01ca 0x12e2231c5d907c6 0x13ba2eec43d001a)) (q (w 0xfdc5d145fd87d6 0x10a42ad472187ae 0x1fee32d86928fbf 0x3ea428c2f50675) (w 0x22060a3814901aa 0xf82037c06f1119 0x9722b9c5770ae6 0x21a2445c6c90dba))) (q (q (w 0x189a447cc090e5e 0x25f430542e185c2 0x174401c82309123 0xc4417f48938ba6) (w 0xe3a518c3430682 0x10d41f04a438ce2 0x127408584f494bb 0x2aa609287ca9537)) (q (w 0x2af62478bc10e99 0x248626d84591241 0x1562080c1010aad 0xd1453c4ac582ca) (w 0x2c2621a8b0894f3 0xe2c1c780e305f9 0x6fc0828afe9623 0x2cc63438734964b)))) (q (q (q (w 0x2cfe4ed879f0c45 0xd0a5a6c4291751 0x11c0a34b6185e6 0x2dce2d285f296d7) (w 0x19643ea84990bf9 0xbd4134838a8bfb 0x2dee25a86388fab 0x2f0a5c5c1030355)) (q (w 0xbd41c64b8f8ac2 0x1c7638e85a69727 0xf4424a8b310865 0x2ffc27780530036) (w 0x28944fa891b08e2 0x11fc2ce85830eca 0x2e5e03980b69663 0x2bf63198afd0c69))) (q (q (w 0x1a025cfc2f516b5 0x9d25d4c5a70e36 0x1cc0cb4bad851a 0x2b3c3054bb183b6) (w 0x2eee2b9855a976f 0x13c4277802307e5 0x2f062d4867287e7 0x167a078c0f101d1)) (q (w 0x1b34395495392a6 0x2f3e1eb857e9787 0x2f7e16182c70d11 0x6ba5f1c61b0659) (w 0x150c0d54be58226 0x114c5594be789e2 0x300e0b78b1e97df 0x301625981230a01)))))) (q (q (q (q (q (w 0x304625a816d0abd 0x1dc2609c4b30a01 0xf6c294493b9276 0xc4c17d452987aa) (w 0x305e17c8392982b 0x168a60cc7250f51 0x2b1260dc607159e 0x134c25e4ac5896a)) (q (w 0x17442108978983b 0x2de65bc85a2983f 0xf12610c3550d11 0x1c3c2d186570c0a) (w 0x276c34989cb127e 0x2b3c3064c239326 0x309e2448acd184b 0x13ba614c49909e1))) (q (q (w 0x176c3064c2b8932 0x30be4d4838c985b 0x221a618c2d30675 0x40c57b406f80de) (w 0x2bde348837e910f 0x2ede2448bb71599 0x171a619cc250b45 0x179a61ac20b0b4a)) (q (w 0x152261bc421049e 0x16ac4bc4c3982aa 0x30f636086529877 0x30fe01a80e103d5) (w 0x168a620c273071d 0xe3a621c3591276 0x71441c4c4584da 0x141c1f18a28988f)))) (q (q (q (w 0x28a62c285010a0a 0x17e2624c26f0725 0x9c41574c4b8b56 0x2ee2627c097189b) (w 0xa7a5dcc52106b2 0x56c3434c518dc6 0xaec3404c5382ae 0x19743b642bb856e)) (q (w 0x31562f782b28edb 0x1a1262bc22d0bae 0xe4a62cc15902ba 0x215a62dc38f0626) (w 0x31764538011001e 0xe3a62fc3570d11 0x2c62e4c6182d6 0x1374269863298bb))) (q (q (w 0x319604c82b098c7 0xe3a633c1a915fd 0x16ac6314c6984de 0x31b626984b898d7) (w 0x2ba2637ca1112b1 0x3942ab4ae98c1e 0x4144954c718ab6 0x31ce11085d29257)) (q (w 0x10f263ac5610b3d 0x31de2fc85f308aa 0x11ba492c9250b8d 0xf5c2964c79944e) (w 0x30645b1452b8a56 0x30664538c5c8a5b 0x2e3262ec2f90719 0x17225c6c2bf0bb6))))) (q (q (q (q (w 0x6824b5c65712d6 0x256a06bc19d01ae 0x11fc44e4c7b927e 0x215c4d48b7a98fb) (w 0x320611082aa98ff 0x320e1c780e30715 0x32160a9858d0359 0x321e18387a90c81)) (q (w 0x11e423684450c0d 0x248c3c887830e7e 0x322e50685589913 0x140a646c9b30b8d) (w 0xa82647c4fd187e 0x136c2ac46eb8dd6 0x29ec1e14c9187c2 0x324e60e850294f7))) (q (q (w 0xbea64ac0df03dd 0x325e31c8633062e 0x140464cc4170801 0x32762588c9b8a0a) (w 0x18e264fc4af0c71 0x32862578633062e 0x18e2536c27b14d9 0x32862578ca105f6)) (q (w 0x3242651c26d12c1 0x8ac1a04c9195c6 0x7b40f582b2994b 0x175c1248230994f) (w 0x75440442318ba2 0x17e45d685f09953 0x25d64ba832c975b 0x18a2655c3f707c1)))) (q (q (q (w 0xbfc19e4cad891e 0x28c411981ff048a 0x2aee2148aba995f 0xfc2658c6db0d01) (w 0x189a5e1c3c71786 0x280c14e4cb38f3a 0x32de16e832a996b 0x140a65cc6e30539)) (q (w 0xcaa65dc4210832 0x326265ec70f13ca 0x326628285010066 0x175a65fc5071231) (w 0x3242660c0310066 0x3246282850107ee 0x140a661c3f70a05 0xdc2eb4cc58a0e))) (q (q (w 0x12ec26a855a998f 0x82c6184cc99706 0x280c348829d06f6 0x332e26a84ba9863) (w 0x18da666c215120d 0x12ac6454ccf81c2 0x82c14e4cd187c2 0x19f436a821a99a7)) (q (w 0x17cc22a85f899ab 0x20ec2418b1699af 0x1f7266cc8b10fc6 0x1f9a041c0830122) (w 0x336e041884100fe 0x11c2519ca3300dd 0x120c3064cdd87d6 0x306e23f8c1a99bf))))))) (q (q (q (q (q (q (w 0x228a670c09114a1 0x31e42d14ccd999a 0x44c2784c7988fe 0x20f40e187e499c7) (w 0x2444214ce59192 0x21040a8882299cf 0x26846724ce99162 0x11ba675c1b30182)) (q (w 0xafc4614ced88fe 0x230c048883c99df 0x17ec448891a99e3 0x11fc2fc85f30852) (w 0x171430e86929123 0xfac4fa892309de 0x3c005878e99e7 0x2c42d4cf59222))) (q (q (w 0x3a67bc8bb001e 0x212c0054cf99096 0x33ec67c877499f7 0x33ee031809a99f3) (w 0xabc15580631765 0x33de0088cf69767 0x33f61c78c831765 0x15462a884d50979)) (q (w 0x33e6425801119f1 0x2c67fc01110bd 0x3406466826104da 0x2334005800f19fd) (w 0x340e4a9865499ff 0x914188833306c5 0x3416073855e8667 0x175a683c76707fd)))) (q (q (q (w 0xfac4624d098b56 0x16ac2e94d0b919e 0x343e18c838a9a1b 0x344612582450555) (w 0x2c42689c9230b8d 0x135425c4d15875a 0x346630085f29a2f 0x2a7c1c74d1b84ca)) (q (w 0xc446874a9f84c2 0x92c12282a89a1f 0x347e29087f29a3b 0x1722690c5211011) (w 0x12244aa4d2392e2 0x349e1fc852e9a4b 0x2072692c1d31a49 0x326a694c8b70ace))) (q (q (w 0x8a41a14d2b8966 0x34be1f5889c9a5b 0x1e24a8c9511851 0x34c605b80bf08ba) (w 0x31da699c3a90715 0x9bc2fc4c7784de 0x330411682b09a6b 0x34e610f8c649a6f)) (q (w 0x98413681ed19f2 0x26404b81ea9a77 0x34ee69d82af0556 0x34f604c80970ee9) (w 0xb3410f80990551 0x350665e83be9a7f 0xac26a1c1d7108d 0x156a6a2c02f006a))))) (q (q (q (q (w 0x17c26a3c43b02d2 0x16826a4c5f300da 0x176c3044d4b88fe 0x5026a7c2bf1a9b) (w 0x28142364d518092 0xebc6304d5389de 0x213c32c884498c3 0x355e03581709aab)) (q (w 0x156261cc65d1871 0x10842f34d5982d6 0x350c3ee4d5b84a6 0x108420b894a9a87) (w 0x274448d88469abb 0x10a432e858b0fa6 0x17fc5848bf1108a 0x335c31c8b451076))) (q (q (w 0x179c4494b458b56 0x10f26afc1fd04ca 0x21041f18531168a 0x2d146488844968b) (w 0x9d4110876707fe 0x1b42d5884b19f2 0x224c20c8d5e968b 0x37c5a281fd04ca)) (q (w 0x39c17882f701c6 0xd025a2c5ab0012 0x191417d85e704a6 0xe421e83db15fa) (w 0xfec1fe8b77006e 0x16ac0368b450eea 0x2ce62558b389ac3 0x358421a8d6387c2)))) (q (q (q (w 0x212c5a2877507f6 0xf825a2c06d0b56 0x16ac425843515b2 0x12242878b0e95b3) (w 0x1f7441e884703ae 0x10f422884570176 0x210c5bb824f15b2 0xfec660802d19f2)) (q (w 0x26a41c4826907fa 0xf8c2d58b4505de 0x2b6603684291082 0x2d161ff80090971) (w 0x35861fe84b30ee9 0x2d161f084351689 0xfec5c484b50ee9 0x21f46b08b4507aa))) (q (q (w 0x17b40368ad90c72 0x1dd256cc5ab1096 0x17745a2c4b50876 0x177433086328bbb) (w 0x17cc1eb83f707f6 0x17762d58ad919ae 0x212c56c8cd71ac6 0x2fac1ff4d618b56)) (q (w 0xf846b0843d000e 0x212c56c8cd70bba 0x16ac5f545dd8b56 0x17745f8884b16ba) (w 0x11f423c852c95b3 0x27d452b87af0c0e 0x1fd428a84ef0e9e 0x94c24784d9028a)))))) (q (q (q (q (q (w 0x31ac32185e70c66 0xb401b8b5d0982 0x210c5bb83ff0bb2 0x212c422858b15b2) (w 0x16ac3078849107e 0x2fc42fd884107c6 0x2ce45ae4ad98bba 0x16ac2ee8bf11096)) (q (w 0xad405d4ad995b2 0x2ce6151829d19b6 0x20c2388481108d 0x224a041c0bb0fba) (w 0x20c1218cf917f2 0x20dc59c86e90e7e 0xf8c543827100be 0x95c5f8828d1082))) (q (q (w 0x106420a85dd0bf2 0x82c1fb81770836 0x17e2d58ad90ece 0x18e4071866d0ab9) (w 0x21ca041c4b50c66 0x36c0a287f50a2a 0xbe431c848f187e 0x8941108839175a)) (q (w 0xa343228cf9048a 0x18ec2d585f917e2 0x17c3ba808315fa 0x106c3b3884302ee) (w 0xf5c20b83f707f6 0x16ac2ee8bf115b2 0x8c45fc8cf880bf 0x924003827104d6)))) (q (q (q (w 0x17c4a585ab0bae 0x1dd411682748107 0x18cc31a80e705de 0xa3467c81778c8a) (w 0x252c2d585d70492 0x5da135c08300be 0x17c2d585d70406 0x1f043ba41778106)) (q (w 0x2417b8230851b 0x179a146c5d7051a 0x18e425a826b17d2 0x9a40418265051a) (w 0x175c124817719f2 0x9ae02f894b0b56 0x253c3c88cdf1081 0x2ec3ee82c1053a))) (q (q (w 0x107c21287751982 0x99441b85e704d6 0x5dc67c82870516 0x82c2ec82570106) (w 0x252c2d585d70492 0x1eac320408380be 0x194c15c86890a36 0x1ebc30489af0cae)) (q (w 0xcac37c89e514ae 0xd40a287f506a6 0x212441982970462 0x5de41c85d70416) (w 0xad424180bb0fb9 0x1a4c3c886090c0e 0x2114420865d0b16 0x1dd45a28a8700c2))))) (q (q (q (q (w 0x20ec0bb8837045a 0xbac1778311062a 0x1914319863505a6 0x33e420f84250602) (w 0x212c30085e7183e 0x175c12485d90c1e 0x17ec2fc805f1296 0x5de2d580830be6)) (q (w 0xbc4135c60119f1 0x17c4a585d70492 0x5dc2d580830be6 0x18d4322826a82ef) (w 0x92404185f302ee 0x16ac02f894b0bae 0x20e035817880bf 0x5de28785151015))) (q (q (w 0x9ae4778521100d 0x9aa145c5210fe9 0x394280417782ee 0x13f420c8b3a84d7) (w 0x20442888908851b 0x146e03282aa87f7 0xd0419d80df05fd 0x1f0609088428bbb)) (q (w 0xac241bc271136d 0x17c427451b8a36 0x93c12482b090e7 0x26de0da8b8a935f) (w 0x350a56cc6e10e69 0x120444e49a19342 0x2d16048889c9673 0x5225aec06100f1)))) (q (q (q (w 0x2143434b7781ea 0x3d42974b8b8e4e 0x73c4e74be989be 0x3942a849cf8736) (w 0x26864d08ce48aa3 0x1f123b6c58d0ed9 0x185464347c58022 0x338e2c88ce2990f)) (q (w 0x34b2614c5891851 0x14945c34ce5824a 0x214e2c98852970f 0x2a6a2c6c58d1339) (w 0x16445f2499d8b22 0x2f962c389929537 0x1d2a60dc5851835 0x1444592474b8b12))) (q (q (w 0x17f62c585fc964b 0x1cf25e9c58517a5 0x1644495473d8b26 0x34b62c78d529257) (w 0x27a5cec5911739 0x2e1a04ec09d000e 0x1624615409f8af6 0x30ae2c28cec970f)) (q (w 0x31e2676c5851a95 0x346514c798b0a 0x2dc62c28b709947 0x33ca5dcc1d51771) (w 0xe6c49a4cf38b1e 0x33de45d8cf69a87 0x28c25e6c02f1799 0x240b84d4b8452)))))))) (q (q (q (q (q (q (q (w 0x15842ac4d53800e 0x252c2d58b749ac3 0x358e14189d896eb 0x10f26b2c025042d) (w 0x16ec5c44d6788a2 0x35ae2db83dd1ad3 0xd026b6c4010a05 0xfac4204d6f805e)) (q (w 0x33fc13181f89ae3 0x2eca131c2eb05ee 0x1d9c2f34d7380d2 0x9941554d758ba6) (w 0x35e623f84709aef 0x35ee36386ff06b9 0x16b26bec47f1081 0x1b413a4d7f8c62))) (q (q (w 0x85a6c0c5f30be2 0xfa43a14d838daa 0x1fb424188e29b0b 0x362601b8c949b0f) (w 0x329a6c5c5db1225 0x341c2eb4d8d8022 0x363e1378cfc9a0f 0x14024a9c9530cad)) (q (w 0x3740b94d9189ae 0x365610e83389b27 0xce26cbc0dd0719 0x366600480dd0466) (w 0x1fd26cdc1210679 0x126431147c18f82 0x3c00881f08c47 0x1f126cec5b70016)))) (q (q (q (w 0x440f54d9f85ce 0x22726d1c00f1b43 0x1b2c3854da58102 0x1c2e2ed86528d97) (w 0x34160b68d050719 0x2d426d3c4af0c65 0x5343434da9895e 0x5ac2ad4dab829e)) (q (w 0x2e662478b989b5b 0x1f426d7c43b1705 0x28dc2d64db18756 0x36d604c82b29b67) (w 0xe2a6dbc2cd1b3d 0x3741c94db985ea 0x2d6c117833a9b77 0xd419e4b5b9b3e))) (q (q (w 0xcf26dec2f510a2 0x36fe01a82231b3e 0x2aca6e0cbdf0e4d 0x2ace2808505082e) (w 0x28da6e1c4170a5d 0xc46b74dc580c6 0x371e11482b29adf 0x261a6e4c5fb0c11)) (q (w 0x1b1c6c14dcb950e 0x37361278d749b07 0xcf26e7c0dd0ee9 0x8ac19d4dd18246) (w 0x35862478d609ba7 0xcf41a082251b3d 0x375e09283409bab 0x2ffa6ecc16d1765))))) (q (q (q (q (w 0x41c33d4bff87d6 0xcb26edc3530a2a 0x34446ce4ddd85ba 0x362419d4ddf9a1e) (w 0x174c2eb82531baa 0xea41c64d89844a 0x2f7439f84729bc3 0x1a40368aac9bc7)) (q (w 0x163432e86c29bcb 0x9846414de78102 0x4400581ec84c3 0x3c00588649bd3) (w 0x22726f5c8e70022 0x171a6f6c8e9042a 0xba419d492d925a 0x24be49785c69bdf))) (q (q (w 0x16346f8c151104d 0x57c6f84df3835a 0x44c08188069be3 0x1e0610a87809beb) (w 0x3c008800b10e1 0x5540af88129bef 0x20ec08288b29bf3 0x41444f4dfb8ffe)) (q (w 0x37da6facdf50ffa 0x2c3bb4df7920a 0x37f6486800f0022 0x11ba67ac01119e9) (w 0x19da4e9c29f13a6 0x2acc2ac4cb5996a 0x29aa6ffc4af15c6 0x101c06884c5088e)))) (q (q (q (w 0x13c42cf85a3004a 0x1c24459850f09e6 0x380645788b910b2 0x106620c842113b9) (w 0x380e20a841d13b9 0x21e44ee85cd0519 0x2ab420c83e117de 0xa36257855915c6)) (q (w 0x1066676809112bd 0x11ca2e6c59313ed 0xcba43cc3eb0122 0x14453649f78226) (w 0x32825f7c2a1053a 0x1412702cc9f01c6 0x4944a68c631a4e 0xe244388e051b52))) (q (q (w 0x327c071890500d2 0x18cc331855698c7 0x11e45de85a69a4f 0x24fc2368b1d12b6) (w 0x1c141f589d112e2 0x318c1bc88ef0e0e 0x17cc471842904ae 0x197447c8d271612)) (q (w 0x240c46c87091692 0x18ec31c82d30c1e 0x1c1631986610296 0xcec383c11d1929) (w 0xd14360820b0682 0x256c32985c902ee 0x16fc498893f155e 0x5240778880977b)))))) (q (q (q (q (q (w 0xf0c59a81b310e2 0x7d413b83991bee 0x1b041aa835717be 0x248c3d78653068a) (w 0x1c9c3bc85a7163a 0x5dc28587bf0092 0x21bc48188d90a0e 0x19142df89311192)) (q (w 0x190c21a83e1080a 0x361c23c8713120a 0x10ec5de873b08da 0xfac31d865d11f2) (w 0x1c2421488e311de 0x1822321c65b1212 0xe5c1cc8bdf122a 0x1dec3b787050f12))) (q (q (w 0x123c2d285a70ab2 0x11e4321873912da 0x2ef439d879308da 0x240c38484290876) (w 0x232432e88f910de 0x198c31d85bf1262 0x242447188ef07d6 0x85403746438cb6)) (q (w 0x2f3409282b31146 0x171c06e820b10e2 0x1ebc1f189230a0a 0x24c4384865112da) (w 0x156421d863b0b7e 0x17bc2d28643095e 0x23e43308663131a 0x1c1632d89090cba)))) (q (q (q (w 0x2d4428080dd10e1 0x1c1463185f28e73 0x12bc2ac87390a0e 0x263421d84350c86) (w 0x196c48486610cc6 0x2d02321c65d11f2 0xbec1ac81251796 0x19cc4a683131016)) (q (w 0x24142a985e9086a 0x154e07185a51192 0x155c382c5791aa5 0x1ce407188710aa6) (w 0x1b044ba86568aa7 0x3f464a81251146 0xd9c48285531bfe 0xb4c6d385bf1262))) (q (q (w 0x197447c84af0c6e 0x154e321865b1212 0x10ec2fa86670aad 0x140239cc4af1bca) (w 0x154c2838b51192a 0x242425786370e72 0x190c32e88f90cb6 0x82c155888c8aa7)) (q (w 0xefc4d682b5057e 0x2c743c287190dfa 0x238c41483eb0736 0x228c36085ef0af2) (w 0x38c17b855f0ab2 0x23bc464865d11f2 0xb4c31985a50aa6 0x190c32d89090c6e))))) (q (q (q (q (w 0x8a419888a28f13 0x1a1c159810b0416 0x211c43c8087111a 0x1cfc393847300f6) (w 0x1e143c18c890dfa 0x17bc47183eb163a 0x240c46c87090852 0x16942df893110de)) (q (w 0x242431b82d30c66 0x144c28586430cb6 0x21e600a855311de 0x1c162ab87050abd) (w 0x197447c836710f2 0x199c03485f490f3 0x220621d85570abe 0x220443883670e09))) (q (q (w 0x1c163c4865d11f2 0x13bc23e84c70a59 0x1cfc3a887af08da 0x25b43c189231912) (w 0x10a447183eb163a 0x220443888790e0a 0x1c2431985a50f12 0x196c484890311b2)) (q (w 0x16fc498865d11f2 0x1c162a988ef0c86 0xd641a0811d1015 0x82c1a286c10f13) (w 0x25c43d785c90cae 0x1c24277874f13ea 0x23bc2df89311192 0x21e6382848f0aa6)))) (q (q (q (w 0xa2417d8b351bed 0x17ec33985f30626 0x1de43df8479174e 0x1c242d285a70c6a) (w 0x25b6484890311b2 0x13d4423808714b1 0x1cfc3a8872708e6 0x25b458e87831912)) (q (w 0xfac43c81770a16 0x153c1f088e3080a 0x24143848429086a 0xd9c437890311b2) (w 0x23bc32185bf1262 0x12d4255848f0aa6 0x23e432d89090e0a 0xde2255c0150cba))) (q (q (w 0x321c4b6c641072e 0x1640a383450ca6 0x21c0d684730366 0x211c629810b0d0e) (w 0x223c3d48d87007a 0x1c2464487bf0e4e 0x196c437890311b2 0x141c00a88c90cba)) (q (w 0x1a444c085130a16 0x1ebc3c1873f0f0a 0xfac27a80fd1246 0x1c243c1875111c6) (w 0x123c47785bf1262 0x1ea62a981770e0a 0x1e4c348896d1779 0x11e40a586070f36))))))) (q (q (q (q (q (q (w 0x95c3df87a70ab6 0x1dcc16985fb0cce 0x18d42f885f90ef2 0xfac2e285a50b4e) (w 0x24c4464890311b2 0x142c25586430b7e 0x21c43d4855311de 0x196c4848705096a)) (q (w 0x12ae471865d11f2 0x12ac43c83eb11c5 0x12d42a988ef10e2 0x23e432d89090e0a) (w 0x199c2ad44ab8cba 0x10ec03280630bea 0x1c160dc88468c87 0xafc3c287190786))) (q (q (w 0x16941cd806f0b8a 0x17d42f8882904e2 0x232438486670af2 0x238c1f5843b1262) (w 0x12ac2df865d11f2 0x2a923d4c55311de 0x1e441e18d4f056a 0x17143c289230e32)) (q (w 0x16942fd81b90736 0x17e42fa88471052 0x1ea42ad806902d2 0x10ec32188e307d6) (w 0x24c42a988ef0956 0x16fc32e88f91192 0x17e46bf83928957 0x154e5c1816f04e6)))) (q (q (q (w 0x171625588b70b7e 0x1ea615f8a8f1a9d 0x6e43d48aa11119 0x20a43608df7108e) (w 0x1f446dc82ef00c6 0x19a4300838b071e 0x9cc46485f50bf6 0x171447c86591212)) (q (w 0x37da2e2c4ab116e 0xabc1598a9f0486 0x21e61c9838f0626 0x228c36082151a81) (w 0x16b46a4496d9192 0x25b615f896c92eb 0x19a4464897505ea 0xe541698879111a))) (q (q (w 0x19c036838f0726 0x22dc2df85c500d6 0x25b446445c58956 0xf043468cde90f3) (w 0x1fb40e582c911c6 0x26a443c888d1a7e 0x23242e282d30706 0x37dc1ca86c10bb6)) (q (w 0xebc41483a9075a 0x5ca43cc4ab116e 0x312451080e50aaa 0x85449283be92db) (w 0x16944b6888d057e 0x171443c86350c6e 0x1b0445185db1192 0x19a41d78665072a))))) (q (q (q (q (w 0xefa43cc4ab116e 0x223415f82151972 0x16b42f9825704de 0x16fc1ca866910f2) (w 0x228c46484ab116e 0x18442e348798d82 0x24fc55789258ca6 0xa74542860892db)) (q (w 0x16b44b686e50f26 0xafc2ed85bf1212 0x17ec5b949759192 0x295c4b886090b8e) (w 0xe2c169832b0df2 0x176c25588b704ae 0x232415f88790d82 0x2b1a4c6c8a3042a))) (q (q (w 0x26b42e38a598c76 0x24fc3458aaf0ca6 0x263414e86e5150b 0x232415f821512ea) (w 0x263636088a30bb6 0x26b42e38a591211 0x1a2c557896d0ca6 0x228c2ed88c9127e)) (q (w 0xad46e4496d8d82 0x29661378cfd0be6 0x21e42ed84ab116e 0x25b43c9898d111a) (w 0x1bf416989ac92db 0x171c13787850716 0x12ac45b896d0b4a 0x21e445185db1192)))) (q (q (q (w 0x337a4b6c98d111a 0x238c3f689a1151e 0x33f443882b50132 0x232413789871906) (w 0x22344b6820b151f 0x22dc3608879131a 0x21e62ed85c50956 0xd0c19e82451bed)) (q (w 0x320c06e83a9075a 0x25b6179826f1892 0xeb46b78d111bed 0x9bc54789870752) (w 0x26364b688710452 0x8a44c683450f11 0x1e26464896d10e2 0xd644b6c1bd1719))) (q (q (w 0x474423880b02ee 0x22344648341024a 0x17142ed88790f12 0x25b24c6c4ab116e) (w 0x25b6423880b02ee 0x2c1a547c125023a 0x17c45a8850307f2 0x2e342fd850702ee)) (q (w 0x6f44234aa18f52 0x24144058aa1154b 0x16b432c88f91612 0xd145478ac91212) (w 0x176c3c4888d131a 0x21e446485bf0b8a 0x3462550c4ab116e 0x2cd46fb8ac784d2)))))) (q (q (q (q (q (w 0x2b2417385ad1542 0x26341a28a8f0686 0x21e43c4888d1192 0x12ac45b85c50bb6) (w 0xeb43ea498d8b7e 0x95c2d2892e951f 0x2a3c6fb8d0f17ee 0xafc4ba82f5173e)) (q (w 0x17142ed8789111a 0x23242df84ab116e 0x21e44c682230416 0x25d62d68ac6925f) (w 0x24bc1a28dbd1b7e 0x22dc2df8905131a 0x202a497c8790956 0x26361a2835914aa))) (q (q (w 0x2a860bb8aa51719 0x223452a8dd112d9 0x263417985db0f12 0x21e42e2892f10e2) (w 0x25b625588b71192 0x46440581231541 0x26344b689fb16c2 0x1e24446892f10e2)) (q (w 0x16fc46485db10f2 0x12ae2e284ab116e 0x12d41c985ef15cd 0x238a2e2c16d1822) (w 0x261a3c4c8470122 0x21e62578bcd1562 0x17d2446c2bf0785 0x6f41e0492f886a)))) (q (q (q (w 0x36fc1a0496d869a 0xbdc667833c931b 0x2a9664a8cce9543 0x2d0608d811f03d9) (w 0xb3a5b9c0911495 0x9341674b838496 0x2e02126c0bd0172 0xbd431b4b81869e)) (q (w 0x39c06f8500973f 0x2ef65e988de974f 0x23bc38481771885 0x353c4624bcb900e) (w 0x304623f88de97a7 0x246c46f4c438c16 0x32260e2884298c7 0xf0a5f0c35917c1))) (q (q (w 0x25041df4ccf9912 0x304430649418cae 0x349e3e98d1994ae 0x183430884850e39) (w 0x1c5449f8a570ca6 0x147428b83bf0e26 0x169c3fd88b28e3b 0x1c942f9877904de)) (q (w 0x183430484850bf6 0x2354387871514ae 0x1c526a0c5a511e2 0x346647785db1a32) (w 0x349a6bfc8ef199e 0x31826e4c8ef0e12 0xe645d44e0584de 0x2cd44e44ba98cb6))))) (q (q (w 0xe3c300806b1b3e 0x29542fc85f30716 0xd545d488b304de 0xf141a283571412) (w 0x14740bb8d411912 0x219c47988f10a2e 0xe5447787090b4a 0x35062ed8d7f1b92)) (q (w 0x33f41c586011b6d 0x2ea4459826f0be6 0x1fa41ab8a0906aa 0x34646448c27078a) (w 0x35fc1ca8dc91a82 0x23cc478870911de 0x1fa62ed85a510ce 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,702641815480746012),(37,954875282531164297),(47,16309346334),(55,11677712430),(65,981896331680506002),(78,11678122127),(79,1094492921246490777),(82,1855518784363036704),(105,7505328437694192634765444486185044),(107,8117414157133615882380),(120,64383048328715367900954771),(128,8929215044004330766538),(186,119859250954395),(187,14362542169),(240,80273610948643),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,92918531571846),(252,95117554827398),(253,99515601338502),(260,23757373539),(267,10846928735012546469894),(268,10847144907794660253702),(269,10847144912192706764806),(280,8523413684433464967302),(281,1035923583082487942),(282,1035927981128999046),(294,62870562861605474578579596),(302,1342097980676988938),(303,1342104577746755594),(304,846779546028318867),(305,601694174053664785228046057536),(309,972895727415115923),(314,837765199746654346),(325,83569393999902),(326,8966167083895043580058),(349,117269494144196338226946082),(365,16616688732438838669006218255830958086),(368,111830139842387967987900435),(369,11289920813158069854226),(370,11289920815357093109778),(381,837769598330101906),(382,1089971177462849682),(383,1089973376486105234),(409,12416606375),(410,837771247530205330),(489,14794739153262386675778),(504,12027664488512367419398),(505,6937391252185562137352696987500616),(506,12027736550504451858438),(509,1089954680358510679),(524,240188780772681436889826451478),(536,1486230763086635018),(537,1486237360156401674),(551,134706416484531),(560,8154384215269987958920),(561,127008760471623),(581,2028478670243140771177216585777168),(592,12470404365078758055954),(593,12470512453668838203410),(597,8255234144),(653,96768768655499),(660,14564376781),(661,14564376728),(662,7626468292737746201264895734382658),(680,133055739748507),(681,1035948324375978123),(694,247616118703174372530829410332),(697,1026942225773822109),(705,29319845722928921377816598),(710,10551947470165694996494),(723,23757471843),(724,16443400371),(726,16242229475),(738,8966104010957855801491),(741,13208332681418425950255),(742,23879015370781403396653070),(750,8929061902373466046630),(755,15638003880),(763,12550643851),(766,4243215057748501389391),(769,534854176828931903333271257224),(785,111830139842387969061904471),(800,1675403390463148084),(801,14698012811),(804,134706416484532),(815,1751967882663379002),(827,28992028766),(828,14351864145614343323654),(829,3837319114888812216342),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,2312442300355490579888528234397714),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,3449143),(838,3023169),(839,3514655),(840,3547451),(841,27716960350),(842,3186959),(844,3481873),(845,3514641),(846,3547409),(849,3318037),(850,3350805),(851,3186967),(855,3449113),(856,3514649),(857,3547417),(859,3350811),(860,3416349),(861,3383583),(864,12214599737),(865,19261243486),(867,14499591230488700059682),(868,14647165183078376472610),(869,11695686131284848214050),(870,14499591248083033849922),(871,1783493080054972474),(872,56826413437437686706446470),(873,3186983),(876,3350823),(877,3186987),(880,3350827),(881,2629935),(883,20334985310),(885,3837283081693209870350),(886,3186995),(887,963869287847886934),(889,2892087),(891,1400645325454360590),(894,3547447),(896,3383611),(897,3416379),(898,52780920479773),(899,824257148368380042),(900,95),(901,206715971493944),(902,80273610948675),(908,3547457),(909,3187043),(910,167436206517533029743008547410560107872304),(911,1801507478564454458),(912,8929264583050610270409),(913,1819521877073936442),(914,14942313105852063088706),(915,15052993570294320398402),(916,3187015),(919,3187019),(920,846779545692643467),(921,3318091),(923,1837536275583418426),(924,133605361377419),(926,2914918847612801204241),(927,3514703),(929,2028466291749516060052333485178886),(930,3318099),(932,1612413468148555846),(933,34760011924705548257411097),(934,10551929453568162258970),(936,3514711),(939,302086689431369227345535959066),(940,3416411),(942,3514715),(943,911155002443662654719117557826),(945,80273610948709),(947,127008761258150),(950,12765561280205473407007),(951,3252579),(953,3285347),(954,80273610948638),(955,1035908187906162790),(958,133605495554226),(959,2941263),(960,31435871654542306642878486),(964,6442835983),(966,240188780772685932243049463830),(967,1089951383434608754),(970,1040449725516931207),(971,3579082729849184927758),(974,3416435),(975,3449203),(980,3984960626420768694304),(982,15838961803),(984,4501428942933745877018),(985,3579064710499651502097),(989,4501401918585793077279),(990,1094504467327066330),(991,14942313108601580388418),(992,824241750708305944),(993,1035923583082487945),(994,1026919683100868776),(995,11806208973589243494429),(996,1035943925054292115),(997,1040450275608019079),(998,4280040977605979275289),(999,27918286942),(1000,103366643654795),(1001,28455157854),(1002,1094478076094898349),(1003,4501428928088258314272),(1007,120960977158219),(1012,64683988173733652406476848),(1020,684627416971264024),(1021,227056869425211),(1035,176478864670768),(1050,3984857043629607616544),(1051,129754184671371),(1064,1094477526137757862),(1065,10551893412126692425745),(1067,819735405792378934),(1069,837749804301860922),(1071,80273610948672),(1072,11326598117525976858630),(1074,80273610948686),(1076,14315123807345938333762),(1078,981864992377716826),(1080,80273610948704),(1081,15503081502),(1082,125903880405126),(1084,8966104026351287001223),(1086,133605831123122),(1088,14698561675),(1091,232749654376493142173167067150),(1093,247603725590029681966163705866),(1094,1441187618913378336),(1095,454633859463090455976202208202782331682882),(1096,8338693986584986435632),(1097,8560329705972183711912),(1162,200118431744044),(1163,11678122033),(1164,118761685434439),(1165,1504255607157899334),(1166,196819561537603),(1167,196819561537571),(1168,125359158403281),(1169,3383655),(1170,931039112941878489306492239910),(1171,2629919),(1172,11843233051280771596310),(1173,26599578080260235488075790),(1174,1364647868610920486),(1175,129757070598314),(1176,15435898976),(1177,126454038577241),(1178,4501428928088258248736),(1179,10551947470165694996502),(1180,4280113056093288464422),(1181,1589806406348177440),(1182,1292568830941724704),(1183,3449209),(1184,3837319119836950233136),(1185,176479401738296),(1186,133605830910133),(1187,837722313356206107),(1188,119311240405144),(1189,133606233923782),(1190,1026940026482163865),(1191,3383599),(1192,2332717293200714834256562932154390),(1193,31435650401719606609117216),(1194,31133418946809350097993753),(1195,35062427860561294573109280),(1196,12986944725439260139551),(1197,206715971493976),(1198,2892063),(1199,13023824671998182866958),(1200,8929066404872709161106),(1201,29319698112917294823981078),(1202,549502932522565688),(1203,8966104026902921928857),(1204,4501442454831938273312),(1205,3837386686476415598630),(1206,11806208974138932191257),(1207,1035907085978312785),(1208,3481959),(1209,549502933126594648),(1210,133056343531693),(1211,100617260548153),(1212,1040456873416392902),(1213,1026940026280878283),(1214,3023183),(1215,1094475876802961555),(1216,3547423),(1217,32946918311657541894422572),(1218,32946918275615548856664098),(1219,102816082608270),(1220,11142297321521979711530),(1221,1094477526137757846),(1222,68915671629080378624622727),(1223,3984857034282886316046),(1224,1441187618644942880),(1225,28723593310),(1226,2482463),(1227,792347517355601883927392223264),(1228,94012136865822),(1229,1040450275608043655),(1230,12618090908207934595091),(1231,1040440377856114857),(1232,1179681),(1233,1657373596508954672),(1234,124522938512039454448156704),(1235,1044962120431952007),(1236,1094477525801844870),(1237,282280554095039643588122443794),(1238,1396151622304153638),(1239,128104850071694),(1240,118211527385238),(1241,3023207),(1242,486445940266696752),(1243,86441664338046867269173273),(1244,11179150264627227738126),(1245,10551974489564368805902),(1246,837771247731761298),(1247,2629947),(1248,134702725243050),(1249,1044962122311065775),(1250,232752374644045708626650906638),(1251,103914385440826),(1252,963850593868234838),(1253,3514721),(1254,2892097),(1255,240188780772685950386870550557),(1256,3481935),(1257,232756908816962640674497576974),(1258,10588867999156358742048),(1259,707150362641645626),(1260,2028448957264014187371642338213922),(1261,28186722398),(1262,1094495120471548102),(1263,240188780772721979183956623392),(1264,3481903),(1265,1445681871819423758),(1266,3383607),(1267,4280040977605979471904),(1268,2629943),(1269,2810167),(1270,1292563883072208918),(1271,3449175),(1272,2810143),(1273,232759326963731751916523438102),(1274,3383639),(1275,11437373169657520111647),(1276,2547999),(1277,1035929630799093894),(1278,1292563332980850710),(1279,1891538234929102862),(1280,4501428918741536915470),(1281,3547439),(1282,2810191),(1283,64680778336666091119624206),(1284,117659958689849),(1285,1040432131183337622),(1286,125359158419656),(1287,117659958714422),(1288,2892119),(1289,986391685037899915),(1290,133606032556210),(1291,16309330098),(1292,103366643826827),(1293,986407080079573139),(1294,824241204979908742),(1295,102816149790886),(1296,129755929600175),(1297,133606502359210),(1298,3383631),(1299,2892111),(1300,532377691032703401500782886926),(1301,133606166642866),(1302,2744607),(1303,2941271),(1304,8929061901822569136274),(1305,1425454),(1306,1044962120432017583),(1307,1040432130981970062),(1308,8486340029205837258813),(1309,8929061886975671803965),(1310,1089990962430238784),(1311,196819494158374),(1312,232752374496471756036974493710),(1313,1067474620272427162),(1314,116560246309013),(1315,16309330130),(1316,842269899086741643),(1317,232747236229651964539936358414),(1318,118211795427475),(1319,1035930179346415643),(1320,4501428909944370020366),(1321,15369707734),(1322,842274297670213779),(1323,3481969),(1324,13577821555132659523688),(1325,972895730502123655),(1326,1026941125792456904),(1327,6494024117452704669832),(1328,12416630957),(1329,3039543),(1330,65289669010057027776749704),(1331,226506375364664),(1332,102816753819802),(1333,2028448957264014187361744988487686),(1334,16616688737389691836617105506075492358),(1335,206723823337528),(1336,1693416687716180024),(1337,1693417238075727897),(1338,1855518784631472160),(1339,19647258394225192691040270),(1340,824250001340702771),(1341,302077016844076552413734240282),(1342,93696289446160275668918294),(1343,94905178363249321801343002),(1344,124256223715467),(1345,15167873163),(1346,1042418959159218454018518343718),(1347,15167774859),(1348,206715098955832),(1349,184175177629744),(1350,896313094615187591),(1351,133603213631661),(1352,3825655838),(1353,1026941125658230984),(1354,986406529451647123),(1355,134706416525492),(1356,19647258430258388293386262),(1357,10551929453568162258958),(1358,990912328639144083),(1359,842269349196808334),(1360,1099011912090706067),(1361,1103514963975757970),(1362,9003105565702706249862),(1363,1094495120403939467),(1364,1040450275608289415),(1365,16617114724944771795730637837180223498),(1366,1094495120404332698),(1367,3449191),(1368,118211594215559),(1369,8412710711340798935190),(1370,8412710711340798976150),(1371,99517681959056),(1372,91269531901977),(1373,11409399883),(1374,708168201471382084932696539167),(1375,1914056233065988110),(1376,69519986937908557633470598),(1377,8486326530506415587462),(1378,1094495670428213395),(1379,15168135341),(1380,1094477526070509718),(1381,1094477526070542490),(1382,12986944728738331623441),(1383,3023201),(1384,1094495120471548054),(1385,14698520730),(1386,8412683683694915035271),(1387,23287775326),(1388,2711851),(1389,118211594494102),(1390,1400655221998616608),(1391,304559849242337851056201089046),(1392,240188780772721961040068427798),(1393,120410617782426),(1394,10551929440923711389721),(1395,1094498968359362743),(1396,124807925784691),(1397,828762948898046099),(1398,4501442454832206774304),(1399,12322888965331752706122),(1400,2028466290842674116885172300431366),(1401,127007620407462),(1402,134156727935186),(1403,15975429839976319500314),(1404,233653469315120),(1405,240188780772721991280060792854),(1406,9003105606939157643476),(1407,29319698144468883111936022),(1408,10588867999156090306592),(1409,1040432681274491015),(1410,86441664356061815668711446),(1411,68916704768357243251392650),(1412,15168397517),(1413,1099011914909311159),(1414,133604756594739),(1415,29319698112943136233275424),(1416,8929070911221921120426),(1417,102815746965565),(1418,1292563883072307222),(1419,24181431293125797785845777),(1420,1657384043480358991),(1421,232759326963731764560974307354),(1422,196819494387782),(1423,1094477526070411403),(1424,106389051217824415813804064),(1425,1035925232752582790),(1426,3579060207452397232153),(1427,7933054830278254051511),(1428,120960977617101),(1429,123616539322239865447612450),(1430,3468397745861227175958),(1431,3984960644565462278214),(1432,155184878112171142358821269613847564009506),(1433,6825817773212183265312),(1434,100616656593031),(1435,119861063278730),(1436,819708463931637777),(1437,1035946675981140168),(1438,13557383267),(1439,4501528034770401607762),(1440,968367938397724810),(1441,3984965147614125834310),(1442,819684822149750799),(1443,109413756493959),(1444,4501428925339412086810),(1445,4501428924789052227610),(1446,15167496267),(1447,4501428923140120395798),(1448,118761685926023),(1449,36875816589985437895368729),(1450,1950088878576943126),(1451,1657384043010449456),(1452,24764170334),(1453,564557181985426462793897672839),(1454,918845935957803149),(1455,12987485162343286669392),(1456,842273746773524627),(1457,13873626945170107465812),(1458,133604756594787),(1459,289712427268365160154757873716),(1460,824256049930616982),(1461,65288783422205408773849233),(1462,950360688727310483),(1463,1044962122311065769),(1464,549492487027884111),(1465,232756605441688001758707834902),(1466,1094502268303753416),(1467,65288783476248604570755208),(1468,35062686128492424460894240),(1469,1094498968963268755),(1470,1967626492089843368627883596832785),(1471,4501442454832206708768),(1472,4501428928087922704416),(1473,101716705263788),(1474,119860459298951),(1475,12618090910408166268998),(1476,129757540466892),(1477,136126905203972540194209550650157849239558),(1478,3800425631689262620704),(1479,120410079993883),(1480,3837319119836950233120),(1481,1094478076094898330),(1482,986391685037965469),(1483,53199119357155448965939336),(1484,972895729294188627),(1485,120960976576539),(1486,26599578134303431016529945),(1487,1099011913835569335),(1488,4501428909944370053142),(1489,8929206035155875692742),(1490,1950094376806318112),(1491,118761685672083),(1492,2494983999180324925144162401320994),(1493,240188780772721979183889514525),(1494,1017924578943811722),(1495,118761685827607),(1496,56825896802486888877424785),(1497,792729753094414482),(1498,2028466291749552967052931537059858),(1499,32644576221332034076016657),(1500,3579091739246523285529),(1501,8412701696994047139994),(1502,827042481592598499952119332936),(1503,2068998919981883390543564107759622),(1504,1062970472500002995),(1505,247614002861602096447494873094),(1506,120960976511003),(1507,118761685434451),(1508,3837283091039662768160),(1509,64683139546934621331914784),(1510,118211594018951),(1511,995415378108162204),(1512,6775131975356348764950071230414920),(1513,13577767467951028092975),(1514,127008760471591),(1515,125359158263965),(1516,13651612998738408783922),(1517,2744641),(1518,235303206633563),(1519,15089887047994768236578),(1520,1441205211435073561),(1521,93696068076206599713513494),(1522,235303676420127),(1523,56830297893513460723047278164893229078),(1524,977391082450165909),(1525,133605831139541),(1526,120960977158283),(1527,3367548648892260790728930442054176270729756678),(1528,133606502359242),(1529,972895730301067417),(1530,1044962121573015718),(1531,133605830860978),(1532,133605830877365),(1533,12322848430735546228806),(1534,67963555842068352477073370509482319890),(1535,31243321877582079523831428445331070963849705832482),(1536,120960977428619),(1537,1094495118525128843),(1538,1094493471136735379),(1539,14832713898),(1540,827043686091145484349154623558),(1541,62871706699349633019265160),(1542,986399381619294347),(1543,120409073991819),(1544,117654254436433),(1545,1094493471136465043),(1546,851282596369686674),(1547,1094477525197996179),(1548,819754099772031030),(1549,3984965147614729855008),(1550,1089990971155439762),(1551,1040456873416532166),(1552,123616354697175889837621282),(1553,36875816589983237328535584),(1554,194070782279728),(1555,31435650401717404901310481),(1556,12618090910408166268950),(1557,1504255607157899278),(1558,202317052379184),(1559,8965964399367460831366),(1560,8782738975628487836682009014820906),(1561,31435650401717407048925216),(1562,1612413472376422503),(1563,15638143153),(1564,104575551798932480008347677),(1565,1094501718346498246),(1566,1693453523234914400),(1567,116009685147786),(1568,103366643630219),(1569,13577767467950625439792),(1570,846779546028163211),(1571,819708462857895969),(1572,102816284008602),(1573,133606166577322),(1574,96768768458891),(1575,96768768483467),(1576,1445681871819456526),(1577,123615100291544634567647238),(1578,1022428727588733070),(1579,8523310101641565421703),(1580,122407096840658888262115334),(1581,102816485294234),(1582,1094478076094660755),(1583,123616354697175890374524962),(1584,120409073991837),(1585,12323388864890323681350),(1586,792729752825897095),(1587,1967611635298214628990811881299983),(1588,103366643802266),(1589,133606166700245),(1590,981904030141407378),(1591,12654903332112488210463),(1592,120960977551507),(1593,1044962122311000233),(1594,12987503176741796118560),(1595,1017933375103950986),(1596,3579064710502537232398),(1597,231454983118936),(1598,100062068351030),(1599,601707171482019217629267410998),(1600,1040428282691272873),(1601,103366643761299),(1602,10551947455322220896270),(1603,1819521877275213875),(1604,963823652343128097),(1605,1026941125658214554),(1606,1661885444017373222),(1607,972895730300936330),(1608,69823878784448976383066262),(1609,73148055835491134084399250),(1610,98416425255046),(1611,8966135548799832473746),(1612,1035946125889290383),(1613,1035946125889290374),(1614,8486488680432355401862),(1615,1094498968963571890),(1616,73450582456316567458594962),(1617,8929066404873044705419),(1618,1040432681274695830),(1619,788210208669253766),(1620,8043465016613079097377),(1621,8523422700980582056135),(1622,13651540941144370987058),(1623,599232499111764944048062873734),(1624,11031603344631304355874),(1625,15385134060407697850418),(1626,4501428918741536948262),(1627,11437499272096421175334),(1628,1445681871819456550),(1629,128107534688406),(1630,1445686270402904102),(1631,118207567044679),(1632,127008760782983),(1633,1040450275608436886),(1634,118210788769881),(1635,1040455769877831815),(1636,599229175598864247485581377675),(1637,1089992620221554834),(1638,1035927976296177703),(1639,96721961212530328882085936),(1640,8966144560948097646746),(1641,1360178899908419626),(1642,2068969203979630533421375311396870),(1643,15168282794),(1644,6862837352253094101018),(1645,9664061455),(1646,100949106390486919353589774),(1647,1657381842778980369),(1648,36875705841942258457501718),(1649,12617969311018801094687),(1650,968374537145409671),(1651,963817604559265807),(1652,102265051004955),(1653,7674638245172531699743),(1654,1585320401323024416),(1655,5234892847),(1656,4295352335),(1657,124825834094778407486939215),(1658,8929251051358054056050),(1659,837768498281513018),(1660,98967590600734),(1661,85221816000646),(1662,846779546095444138),(1663,98967590600768),(1664,6899893027719043416128),(1665,35062427860563494133235744),(1666,986399381686542483),(1667,1040455773099180166),(1668,133606166544550),(1669,1035945567341568064),(1670,133606233923750),(1671,102816753819818),(1672,101716571013289),(1673,1860043827621675046),(1674,8929066404873380405418),(1675,995415378779332754),(1676,1445773135043018800),(1677,15168037037),(1678,833262149740863630),(1679,702645111263797276),(1680,981868288160776281),(1681,1914087023149891622),(1682,3800466180028827377681),(1683,64682032823364339846791216),(1684,837755298839748666),(1685,8966153565944704819334),(1686,26599578134329822517215302),(1687,819711762869313590),(1688,435806883542358030672054009992),(1689,102816485359786),(1690,124258371461295),(1691,1040455770549117063),(1692,792729753027223687),(1693,56523923687580200839815198),(1694,788210208870621214),(1695,788223404620783751),(1697,36875705778898461817831453),(1698,96768768532615),(1699,120960977182859),(1700,15839543435),(1701,73146875099735434166681735),(1702,202317388111920),(1703,1657384043412987951),(1704,65289410570967669760229521),(1705,102265051635847),(1706,133055537700894),(1707,914332989407846546),(1708,990912328639144093),(1709,15638143161),(1710,133606166700233),(1711,8523413685532976586923),(1712,120406858768467),(1713,18112759891526742782501747786997104674),(1714,10847005300604660940839),(1715,119860794843274),(1716,125909249769676),(1717,1876186),(1718,8486475169636828758150),(1719,101167351849095),(1720,56630687883294),(1721,792729752087707787),(1722,127008760987814),(1723,96768768712870),(1724,12322861942084184096782),(1725,2028399433919380983149711151349784),(1726,6510223390),(1727,7895670381592669814832),(1728,1062973769357050028),(1729,2028374673607142817089751238328326),(1730,17115838912022541379696567684838801414),(1731,9664462929),(1732,571997215260334315930247307402),(1733,133056342933609),(1734,564555066033151200969620537478),(1735,103366643810479),(1736,1103500670391722134),(1737,981870491076845706),(1738,6789226075725204103318),(1739,846779546229465235),(1740,569508035411287266775788642451),(1741,968375087236792473),(1742,124806650757288),(1743,8412557571359201657000),(1744,68915413320611904489603206),(1745,8412526040113757872262),(1746,819684821075894287),(1747,1099011914909573335),(1748,1094495120471548039),(1749,123615100178952994481725446),(1750,990912328102273181),(1751,120410617634955),(1752,102815948316811),(1753,8929246549407895470222),(1754,788223404419457159),(1756,1094478076094898346),(1757,842270998262898835),(1758,1094477526137757831),(1759,68915671629080378624761991),(1760,2028448957264014187378789700739106),(1761,119311240323224),(1762,8523220017004298854539),(1763,824254950485901447),(1764,963837397446606896),(1765,1017916331868340363),(1766,1049465721938387110),(1767,698140964632444958),(1768,968375087236792467),(1769,1040432681274720431),(1770,69823878640316744065187990),(1771,968375087236694151),(1772,8080516174183870578843),(1773,468422193693638681),(1774,11437499272096421175318),(1775,8375664084311025746090),(1776,102816485359770),(1777,34760085711677447935148046),(1778,1094495120404078731),(1779,28413114424182009047015441),(1780,8412526040113959207050),(1781,98967590600782),(1782,1035927975088218151),(1783,828762948898177171),(1784,981870484633411611),(1785,708167594684214036332414230542),(1786,963870386016215063),(1787,98967590600800),(1788,85768014356507),(1789,963872585039691799),(1790,1035926881885814886),(1791,8966144560948835467414),(1792,479174401462397359904660840828018136104970),(1793,1094495120404390089),(1794,120409074032797)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2554808,get4 s2554808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2554808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x37226a0c7090d25 0x1c744a04db78bb6 0x250664483c48e3b 0x2d6a68cc8ef1a32) (w 0x9a45adc9c9166a 0x295447985f31a92 0x272408e898c9c0f 0x23dc32c88ed1802)) (q (w 0x199c30086611616 0x2ea44598a551c0e 0x28241ac8355100e 0x35fc68c834506ae) (w 0x23cc47887e91b6e 0x2e923f4c5a510ce 0x1c2447786771912 0x12143af85a09753))) (q (q (w 0x145c28e87271a33 0x121c24287269aff 0x35fc4ad89690c7a 0x276c52b89cb127e) (w 0x1c2447787d31326 0xef45ef877b0b4e 0x23c446a8ba906aa 0x1a225d4c7e910ce)) (q (w 0x195c3298d7f061a 0x276c52b89cb127e 0x1c2447787d31326 0x23545d483bb076e) (w 0xb0c2ed886711e2 0x1c925d4c7e9058e 0x18442d387791a32 0x195c32985170a3a)))) (q (q (q (w 0x1c5c49f8a571396 0x176c1e087130e2a 0x19a467e46118cea 0x184233ac26f0be6) (w 0x1dec3448355072e 0x19d4459865b0b4e 0x22245d488ef1912 0xad415f82c3058e)) (q (w 0x219c47888d50fd2 0x349a308c8c50b4a 0x166c32b47e98bb6 0x2f7c3d54ba9878a) (w 0xc3468cc6410f57 0xf0432b86530a2e 0x199450c8c3e9a4f 0x2c2c17a898b15ce))) (q (q (w 0x262e1a28a0910a2 0x1a36304868d1281 0xf026dbc2f916f5 0x14412f4e099912) (w 0x95c44888de9c17 0x10ec2fc4891853a 0xa7470582a09c1b 0x2c8628e8b209c17)) (q (w 0xd02707c5fb1a91 0x1772708c22f023a 0x7f46c44e138c1e 0x36261158d750a36) (w 0x8ac6a2851b1391 0x8ac6e64e15994a 0x86a6c4cd891386 0x373614e829f003a))))) (q (q (q (q (w 0xcea70bcd371391 0x94c70a8ca501be 0x270c1158d75049e 0x386630888f50b4a) (w 0x2fdc34482770ddd 0x8844d682d305aa 0x17642f185d30416 0x350432d871d11ee)) (q (w 0x169443388f111aa 0x8243bd889f11ea 0xf1438789e50c22 0x23bc6448e191412) (w 0x145c65b86409c37 0x35d432b86530416 0xe5c34482370bc6 0x279449f8e1b0732))) (q (q (w 0x23c41e2870f0e26 0x322447a85a510ce 0x3864504889f11de 0x8243b987a70ef6) (w 0x8410c4e1b8c22 0x27944d6832d1c3b 0xe5c16a83c10e1e 0x1b6470d82c717be)) (q (w 0x219c47882090ef6 0x23bc64482970c22 0x22cc70c8a09113e 0x82c1f1889085ab) (w 0x23d42d285d30ba2 0x2452448c8ef0c22 0x9643444e1984fa 0xd541a783571b9a)))) (q (q (q (w 0x1a4c44885d90e3a 0x219c47888d5129e 0xafc45988ef0e12 0x1dec36c82d51112) (w 0x333a70dc6110412 0xafc4778e1b0e1e 0x1832667c2d51112 0x24fc38787911752)) (q (w 0xdc414e86e5129e 0x178c6ba8dc90416 0xe5c344823706ae 0x8243bd8ccf0732) (w 0x23d42d2886711e2 0xafc45988ef0c22 0x261a16ac2d51112 0x26b44e4820b1982))) (q (q (w 0xe3c4f282d300d6 0x19a43878c830716 0x28242fc85f3078a 0x23cc6c4826f113e) (w 0x322430888f50b4a 0x17644484ba991de 0x23bc47888d50e3a 0x2ea44448693129e)) (q (w 0x35d238ec70905aa 0x382c344820b046e 0x29bc2e948918dc2 0x382c448820b061a) (w 0x2f5414e46e18dc2 0x1b84141827b0d1a 0xf14389893f0e3a 0x23d42d2886711e2)))))) (q (q (q (q (q (w 0x1dec4778c8906ce 0x2ea444486110412 0x1c1a346c94f05aa 0x37542fc838b0876) (w 0x9dc12b88ed0cd2 0x22446e686591c0e 0xd3c1ab88f7100e 0x262c504835906aa)) (q (w 0x253c349868d068a 0x169443388f311e2 0x1b641b3870911ea 0x222430882090ef6) (w 0x2692308c2d51752 0x1c24308868d9822 0x2222308c8ef1912 0x184415a82bf0cea))) (q (q (w 0x317a16ac2d50b4a 0xf0c4c88399072e 0x26bc6ba4611857e 0xd2434446758ba6) (w 0x383c30446e186a2 0xcec01b85d9192a 0x1c1e2eb85d30682 0x1c1a16ac2d51189)) (q (w 0x1c1e2e98d7504a6 0x329419d80331929 0x93c12989af0a36 0x270c11585d71aea) (w 0x112c28b856c8e3b 0xf0c67685a30736 0x246c38c89cb07ce 0x1834512879b0f32)))) (q (q (q (w 0x197446f847f134a 0x17c413784291166 0x23c446a85fb0be6 0x23bc64487090bb6) (w 0x372c1cc8e009123 0x272436381ab009a 0x3f408e86d51086 0xd04403821701be)) (q (w 0xd5c012820b0676 0x171c184834506b2 0x272c1e183c5163a 0x1c644c089f51246) (w 0x18243cd87910f32 0xb5443388f11122 0x32242ed8323052e 0x23d438488ef0fd2))) (q (q (w 0x183210bc8c50e3a 0x237c23f891b08c6 0x10a45c0889111ea 0x289438485fb0be2) (w 0xf1438a8a570e1e 0x295c62188ef1912 0x23bc64483c50e2a 0x231410b889f1412)) (q (w 0xd647038806842f 0x1c40cb4463868a 0x22460b1838c8fd3 0x1c1c30685c311e9) (w 0x237c105847f1236 0x17c412b8429053a 0x170e512894f0be6 0xbac38382250ddd))))) (q (q (q (q (w 0x19845e9863511ea 0x23dc2e185fb0c02 0x23ba383c8ef0cb6 0x310a2e1c8890b86) (w 0x295c2e1898b8bf6 0x23bc64483c30e2a 0x175c1f18c62935f 0xa74105821511ea)) (q (w 0x17cc2f882570852 0x262c512894f11de 0xefc4c5c71514ae 0x23144d7889f1412) (w 0x26be10b888911de 0xd0407e81ab1085 0x82c38c8991068a 0xdc4383829d0f36))) (q (q (w 0x253c35d870906e6 0x2502383c8ef1912 0x170c3cd871908c6 0x310c477446391de) (w 0x201c52a8b5a8b87 0x1c644a0834506b2 0x23b460085c30f36 0x198458588f70cb2)) (q (w 0x118c2fd86670c02 0x222447987071166 0x262c4a0446391de 0x26bc231889f1412) (w 0x85c44488c50d26 0x1a3210bc8ef0e12 0x118e47787091912 0x373210bc8c5042e)))) (q (q (q (w 0x171a2e1c6810da6 0x1a3647a85db042a 0xd541ab83991b05 0x1e6c38c83c50786) (w 0x171c0128c110c1a 0x16ac47a85db163a 0x219c478865b11ee 0xe2a383cc8905aa)) (q (w 0x19a4300824f1b3e 0x10a41f18a21146a 0x237c23f8c2b08e2 0x8ac51b82ab00f6) (w 0x9bc477870911e6 0x82c6ef88509317 0x176c6dc85c7075a 0x9bc4c588f50b5a))) (q (q (w 0x23bc34987071166 0x289416a83230e12 0x23d2383c8891246 0x30442d5860d0bb6) (w 0x2ef24c5c65b11ee 0x21a451087290852 0x15ac2b485e10bf6 0x2094306860b0b42)) (q (w 0x16fc4768e051822 0x235447b85ad0cb2 0x262c459870911e2 0x11fc5e1498b91de) (w 0x94265851d090a 0x171c32986570c1a 0x16ac47a85db163a 0x24fc52b89cb1316))))))) (q (q (q (q (q (q (w 0xf1438987150e2e 0x23bc50486931912 0x23c444487070e12 0x289410b88c505aa) (w 0x16ac34647079246 0x1e2c70c8dcc8d1b 0x112c39387250db2 0x16842f185e10a2e)) (q (w 0x272c306860b0b46 0x262e38a871714ae 0x38440f882731425 0xf141ca834514aa) (w 0x30445e5898b0786 0x19642df88b311da 0x235447b85ad0cb6 0xc8c644870911e2))) (q (q (w 0x339c1f8498b91de 0xdc4396851d053e 0x272c1e186110b46 0x18343cd87990e32) (w 0x1c2443388f11822 0x2862308c8ef1912 0xd840f8800f075a 0x5dc08e811906be)) (q (w 0x2b244288345171a 0x82c30888b305ea 0x176c58e85c7004a 0x32244c585ab11ea) (w 0x248c4a782d511e6 0x1846384869311de 0x741fa888f11bd 0xa0c13e8a77053a)))) (q (q (q (w 0x21a43c58729122a 0x178428b844b0e4a 0x183430585a30b42 0x28944a788f111aa) (w 0x272c6088c890b7e 0x250438a871714ae 0x1c2447b85ad0cb2 0x227c504868d11de)) (q (w 0x1c1c38486930c22 0x248c10b88c505aa 0x184625a8a9c842f 0x85e10b84631189) (w 0x176c58e8d650b8d 0x2c741f388de88c7 0x1b4c10c468d85aa 0xe5c01087078d02))) (q (q (w 0x1c6437e83c1196e 0x196c16e8677169e 0x1c9c5fd88de8f17 0x25a45bf83e30a2e) (w 0x18142f08bdf0ba2 0xf0469383970bb2 0x276c38c89d1127e 0x1e2c46a86770fa6)) (q (w 0x16fc38e889f1412 0x1c2444488ef1912 0x85c16182bf058e 0x25064788867118a) (w 0x288a4c5c44b1305 0x18d4377866104ca 0x8844d682d317ee 0x181c2ec85d30416))))) (q (q (q (q (w 0x168c28b851d1316 0x279452b89cb0b42 0x235438787150e2e 0x23bc644870911e2) (w 0x284e5438c4c935f 0x20942bc8ac51c2d 0x30444d783c10736 0x197432d88ed11ee)) (q (w 0x1c744a0889f1412 0x284c4778c890586 0xad446282bf1112 0x145c4c54941842e) (w 0x2c646768969135f 0x25c434688df08fe 0x1fec3e987650f22 0xb0c47888d50cb6))) (q (q (w 0x85c4778c890e12 0x35fa509c5db118a 0x272c23186570db2 0x1c5c491893f14ae) (w 0x176c38787130e2a 0x248c36984628db3 0x349c1cb87af0d02 0xafc16186d90782)) (q (w 0x168a36cc5db058e 0x272c3c88a6f9afe 0x1b4c23187831246 0x1b641aa8bdf0d02) (w 0x118e16382bf0586 0x195c30389af0b41 0x24fc52b89cb0d1a 0x1c4c38a87171246)))) (q (q (q (w 0x176c47888d50e1e 0x295c4e58a6e8db3 0xe5c3da87b717be 0xd3c36c83c11a4e) (w 0x176c5098c1108c6 0x23c446a894111ea 0x1c2416182d510ce 0x231410b88ef1912)) (q (w 0x1c9c2218c2a9283 0x1ec28b851d11be 0x2f7c158896916fe 0x227c1cb822b1822) (w 0x23c446a878b0782 0xb1c16182b510ce 0x85c15f88891912 0x19dc38c85bf118a))) (q (q (w 0x23dc32d87d313a2 0x464403478b8b56 0x28241ac8e15194a 0x222415a878b068a) (w 0x1e2e4628217057e 0x32241618c110db1 0x1e2c47a88c5042e 0x227e38488ef1282)) (q (w 0x168c012847f07e1 0x35fc58e85c70d1a 0x248c52b89cb0e5a 0x1ebc3da87b717be) (w 0x227c1e08d27072e 0xb5443388f111aa 0x176c46282171912 0x25043c588f51426)))))) (q (q (q (q (q (w 0x118a012c70911de 0x284c012834f1822 0x23544a0878b11ea 0x1c2416a886711e2) (w 0x231410b88ef1912 0x282436c8e08804b 0x88410e847f11ea 0xeb41d486ef11be)) (q (w 0x9bc67e82ab072a 0x23bc64480251166 0x222416182b50e12 0x964628217057e) (w 0x1d9c2eb8cc107fd 0xb5604b8a48842f 0x30aa1f8c72d07e9 0x1c2433b43ff8852))) (q (q (w 0x154e21d855288c7 0x19e2346c6fd0655 0x2bdc33b46d982b6 0x161c0e287d68e5b) (w 0x22261648cde8f17 0x12e631c887d0971 0xac243ec20b0661 0x1d94676489f80f6)) (q (w 0x82c15448ef8d76 0x250608786788553 0x37024d7c2570559 0x1ec4d74a09890a) (w 0x284e2b38c38935f 0x822524c6d30d01 0x196c53f4a6f8ef6 0x2bde23f895494ff)))) (q (q (q (w 0x214a5adc65b11ed 0x83419546c38d86 0x55c36c4ba986a2 0x25025dec6810db3) (w 0x169c2e349418212 0x12863a284a09797 0x7d4104863f0c49 0x21434246258ef2)) (q (w 0x39c17d4bd38116 0x30466fa884297ab 0x341a621c995053d 0xa4c2fa4c4d8b56) (w 0x351464a4c5f850e 0x8ac652833b0a36 0x322608c89c898c7 0xcfa5b7c25316dd))) (q (q (w 0x333e07e82a10416 0x1902673c5ab17f1 0x190632986570996 0x349e18983190675) (w 0x17726b2c0910b19 0x15843ef4d7f843a 0x36260338c5e9b07 0xb926e4c34f1035)) (q (w 0x257c2d1486190c2 0x1cc6136873092bf 0x261a6e6c3e30ba9 0x1ad40b04e018416) (w 0x265415146b58cfe 0x2444114995835e 0x58435b87469c0f 0x1f820b0c0d10946))))) (q (q (q (q (w 0xf2c27a46b79672 0xac40374b39878e 0xad403d820b0532 0x79c06788609c13) (w 0xb1616283c4819f 0x21860898b150e99 0x2b7a1d2c6cb0749 0x16ac41746cb8a6a)) (q (w 0x385e02381449c2b 0x1a02391c7250e45 0x23435a4e19868e 0x9bc6da4e1b810e) (w 0x1bc6788a509b6b 0x1a2c43e4e1f907a 0x388e36f825e9c43 0x2bb2710ce210d79))) (q (q (w 0x11fc3f34e258a1e 0x54c5704e278912 0x1bce379832c95c3 0x20e2714c2cb055d) (w 0xd643fe4b45968a 0xd4c4004e2b869e 0x41c3fa4e2d869e 0x6ba083c4e71bea)) (q (w 0x38c60828e2f8122 0x38ce166821d0561 0x37a271ac2bf1269 0x13a42a44de9801e) (w 0x3c0b94e378eba 0x2d643064e398022 0x19643e8878e96b3 0x280610a8a009c77)))) (q (q (q (w 0x38f6042894110d1 0x130c220808b1715 0x15242a58c85093e 0x2bb43ac840d1302) (w 0x159c3e78b7f0cee 0x1aa2206c65902a6 0x1d9224fc1170cfa 0xe8c0fa44c39a26)) (q (w 0x26441e1835706aa 0x38dc5d04b8b857e 0x2b82689caed1326 0x14dc2784ae18ace) (w 0x264c5768ba10ea2 0x291e52389108a6f 0x33d271bc6590ced 0xd3c3f04cf59222))) (q (q (w 0x2be657c86be9c7f 0x17d25abc2bf16ad 0x7ac19d4e418876 0x33b45678b189c87) (w 0x391615f8cf0959f 0x309623f8c2519d9 0x2642723c06302e5 0x1e1a724cced139a)) (q (w 0x8ec1d24e4b8cf2 0xe92726c30904f6 0x23ec2b64e4f84f6 0x37a471c83929ca3) (w 0x15ac2b487269ca7 0x1c9c1d086889cab 0x19746894e578782 0x8942ee4d1382be)))))))) (q (q (q (q (q (q (q (w 0x16d42d886509cb3 0x395461083c09cb7 0x397e1a283409cbb 0xdbc14f4e618416) (w 0xa8473083c486df 0x20e41a787d69cc3 0x23b408988a08faf 0x39960ac8a6a9cc7)) (q (w 0x1b2a4f4c9e913ed 0x27a41e246cb8a7a 0x27d45f349e9838a 0x2f9e3b887651302) (w 0x1b2e5f386cb0b3d 0x2dfc3ac84410a95 0x6725f3c5650f9e 0x240b94e6780e6))) (q (q (w 0x103447b4e69800e 0x23c443388ed104a 0x367c6f0486791aa 0x1f147294e6b801e) (w 0x5bc0b688649ca7 0x1c00481789cdb 0x39c60af88969cdf 0x23aa739c0750331)) (q (w 0xecc7334e758cb6 0x119406b80829ccf 0x35e07a813e8107 0x39de07a83b10335) (w 0x39e60b4816510c9 0xd02721c1ef1c85 0x1c6c5e54e7b848e 0x2dae1b08b6a9797)))) (q (q (q (w 0x45a73ec3fd0ba9 0x1b9c15146a98d52 0x7940f182a28dcf 0xd7c1758d9a9cff) (w 0x3a0e4e58c749d03 0x2242742c2bf1701 0x141c272489185e6 0x59c0b188709d0f)) (q (w 0x3a2e1b08df69d13 0x2f5a37bc6f70661 0x3a360a1813f0846 0x672747c0710171) (w 0xb745a440838106 0x47408c87749d23 0x28944fa8bfe9d27 0xd3c28786569d2b))) (q (q (w 0x3a6602886849d2f 0x3a6e1d583a719f1 0x306274ec34f1139 0x440094e9f869e) (w 0x33da750c00f0016 0x50a751c3b30762 0x73c4114ea581ee 0x350e0e78d429d4f)) (q (w 0x23ec43588d713b1 0x3aa62b1872693b3 0x27d474a84c509dd 0x176c598860d0f22) (w 0x2cc61f5850f08fe 0x51a3e1c2470f85 0x39ec0a34eab86c6 0x3ab64e3881e9cf7))))) (q (q (q (q (w 0x1c9a757c49314d5 0x69c0d4868717ce 0x13ca758c0850116 0x207a6c2c4f11b0a) (w 0x159c40f4eb38376 0x30a40d185489d6b 0x196c4564eb78932 0x3aee0b3885e9d73)) (q (w 0x213275ec2871bd1 0x18a275fc84119ba 0x1c2c45e45418a82 0x159c4ea8c849d83) (w 0x6b475f88429d87 0x1dc43b28981144a 0x4843018d9a9d8b 0x22c4048883a8c07))) (q (q (w 0x3a4632d8e909d8f 0x2c12764c65b109d 0x19744224ecb8376 0x16ec6c04ecd9076) (w 0x95c2fd898e9d9f 0x210c598884c931f 0x2cc64208833107e 0x3b4632c865d117d)) (q (w 0x3b4e0e281bf1001 0x3b4445a865b1201 0x7140ea87f49dab 0x202432e87fe9daf) (w 0x202432c88109db3 0x228432e88969db7 0x14dc28886ca9dbb 0x33fa29bc511020a)))) (q (q (q (w 0x2c43646cb8762 0x1fca76fc011001e 0x204a770c1bf0376 0x72677087f50392) (w 0x31d2770c10511e9 0x11fc5804c758eca 0x14844024b019c62 0x176c14c85c89c63)) (q (w 0x213475f8b3107d6 0x2894491884f00be 0x168c4b487650cb6 0x210c41d884108fe) (w 0x178c0f18cd480bf 0x2cc6160860d0542 0x22b266ac8fd1dbd 0x176c4674ebf9592))) (q (q (w 0x3b8e29087fe9dbf 0x167c2d0847f1c61 0x14440df8b009dcb 0x3b9e266852c9603) (w 0x3ba661489f1126d 0x326a775c02f1591 0x3bb61a085050072 0x15840d5895d1dc9)) (q (w 0x3bbe2af85570296 0x347a778c47f12d1 0x14ba779cee31d96 0x4940f84ef587b6) (w 0x24463c4ef78246 0x28c401c8cae9df3 0x7fc72c4efb8f92 0x257e23f895e9cb3)))))) (q (q (q (q (q (w 0x368277ec5b90ba1 0x299a6d0c00f0016 0x2b844114eff8d26 0x23fa780c47f11c2) (w 0x2382781c82f15c2 0x11fc782c8b10cba 0x14046e185049e0f 0x3c262ed8efe9b87)) (q (w 0x3c2e4808ae11061 0x1922694cd291169 0x3b9a54bca971b22 0x25cc3d78485090e) (w 0x176c349896915da 0x168c67987649b23 0x1d446144cf388fe 0x3c360a988b49dcf))) (q (q (w 0x4645754f0f903a 0x2cc60108b3095d7 0x176c24482c10c19 0x2d662ed8b589e23) (w 0xa840ad81571661 0xb042448a51035a 0x264c34781c300fe 0x19dc3c88a031e22)) (q (w 0xb046134b318d26 0x3c4e5ad88b28583 0x3c56112824f0ba5 0x3a824dcc9b9053d) (w 0x12243ed4ea1905a 0x26ae18289aa9e2f 0xa3278cc297122d 0xc8c083428d8b72)))) (q (q (q (w 0x3a8e1d78ea2820f 0x284a66ec58f19b9 0x161c7654a138b02 0x365e06f8d969d97) (w 0x2c825b9c59316e5 0xbe42e24b218b0a 0x2a960048aa48b8b 0x262a6ccc0e31b31)) (q (w 0x164458d498b8b66 0x2c6e71d8ed08b23 0x1e3271dc8d71ca1 0x161420c45878b0e) (w 0xb6e0f382da8833 0x33822c2c58115c1 0x16044a8478d8b26 0x2b862c08ec292a3))) (q (q (w 0x1b0a670c58b1bc5 0x162475b45938b26 0x16262c48d848d87 0x3a52296ce5b0a59) (w 0x16042064d858b1e 0x16060dd8584881b 0x1b0a2c2c1bb15c1 0x162c6f346c38cb2)) (q (w 0x163e2c78bfe8b17 0x11ba206c1bb0819 0x19c6644ae18902 0x2f340198c9297ff) (w 0x378e2ed8c269927 0x33725ffc00d17fd 0x241a6f3c60d12fa 0x35c44264e518956))))) (q (q (q (q (w 0x3a5632d87e29ae3 0x196c3ff4eb78fe2 0x1faa78dc8111d87 0x337278ec7e30cba) (w 0x3b9c5ee4f1f93a2 0x3c861218da09dcf 0x287a791cb3911a9 0xbcc0f74a1f843a)) (q (w 0x3c9e08e83389e4b 0x22da794c22b1ae9 0x31ea459c8b30a1e 0x254c45b4c7b8a1e) (w 0x2ebe1f18bae92a7 0x155a6bfc1ff1afd 0x5441be4f2b895e 0x2f1e2838bc69e5b))) (q (q (w 0x3cbe45e865d11fd 0x3cc645887fb11d5 0x3cce377850f1bed 0x33d2764cec91075) (w 0x22f279accf70cb6 0x196c4844f378cb6 0x378c3ee4f39916e 0x2d6c4594de3908e)) (q (w 0x28fa5adcf390a1e 0x14b279dc3e30416 0xbcc6e84f3d927e 0x286406e81ec9e7f) (w 0xf8c58e4f41871a 0x12bc21d8eee9e87 0x2a9e0b48aa69ddf 0x22c241bc5fb106d)))) (q (q (q (w 0x13746e14f4588fe 0x301417b81230c6e 0x48c50d4f478966 0x3d2e1ac8b8c9e93) (w 0x3d363bb885f0ff2 0x3b4e7698ed71079 0x1f9276bc2470465 0x64c05d41d383a6)) (q (w 0x39141514193817e 0x3b7c32b4e45853a 0x1da438c893f1322 0x33227a7c5a30ee2) (w 0x7543ff4cc98876 0x2b045644f51915a 0x48c5614ac185ea 0x342c4614f5385e6))) (q (q (w 0x29544fd8b609eab 0x48450e49fb8232 0x48427980249eaf 0x39c5184f5981fa) (w 0x2d644264f5b8686 0xe3c1d68e6a9ebb 0x3d8623f88c29ebf 0x34024a8c56712a1)) (q (w 0x217a680c3931bc2 0x22461d787311122 0x38e410e8d1d10a1 0xea41d6816f00c6) (w 0xbd41368db90726 0x254466488c69a3b 0x30024a8c8c511a2 0x230c20c8e398ac2))))))) (q (q (q (q (q (q (w 0x3d8e07e883d00de 0x1594243808b1cc9 0x25a45288ba10c7a 0x231c32c897315da) (w 0x217446588c11ec6 0x13441e80fd00de 0x399458f88d09ccb 0x207c2c088c69ccb)) (q (w 0x39947b1c16702de 0x3f4400852110be 0x2c044614e65907a 0x20f47328123118a) (w 0x2c060378801119e 0x1484732cef11185 0x290c2fa4f659002 0x231c1398c010876))) (q (q (w 0x2b044688f650cb2 0x231a521cb0110be 0x59c0b7881f081a 0x217c41e8a431ecb) (w 0x1bc42e88cb1182 0x290e5808ac111a2 0x2314679ccf31185 0x23445218f679ea6)) (q (w 0x233c2ed8b011582 0x290e76988010a42 0x2c7c4a885f7103d 0x48408c885f1ec6) (w 0x2aec60d495181fa 0x217c13988c31df2 0x23447b388cf0bb6 0x20f42ed89511582)))) (q (q (q (w 0x3d924a8c8cf00de 0x2aee42e88cb1182 0x168422681810ad9 0x272c0d680a70cb2) (w 0x1e644c0869d0d26 0x1224788879b0f22 0x1bc48b87e500fe 0x1fa203fc8cb1182)) (q (w 0x136440f83af03b6 0x230446384bd081a 0x234455d885d1196 0x1a761b08e16889b) (w 0x245e7af82671cd5 0x11c5b581db0c05 0x1134252891706c2 0x2b044688abb00fe))) (q (q (w 0x27ec090850110be 0x143c28b851d118a 0x1bc41e89510a0e 0x7ba03fc8cf119a) (w 0x11361c682f30fa2 0x6ec40f8951875e 0x58c75d4abb907a 0x2c0641e81bb103e)) (q (w 0x1fe521807f1576 0x2e3416083590fb1 0xd647a74a438bb6 0x290e521880f12de) (w 0x2444d286bb035d 0x201455dc2bf08fe 0x3f45c683590fea 0x213455d88e89c2f))))) (q (q (q (q (w 0x39ae07e8e179c2e 0x353c75dc5fb0ce5 0x24d47278cb49ebf 0x20344048edb081a) (w 0x393e40888030fee 0xafc71cce3913bd 0x3d961ca8c409ec7 0xd041058e4f1ec6)) (q (w 0xd641ab83550fea 0xafc1b38b8d068a 0x3d8e23f88e89c9f 0x393c40783591e9e) (w 0x1fc0378e6b1582 0x2a7478088409c9f 0x39ae2b080fd01c2 0x2e0c1b28251017d))) (q (q (w 0x11fc735833903ba 0xa742d1820b08ea 0x1c5c03d894f1396 0xf0c4ef8a770e1e) (w 0x95c1ca83af1486 0xe4c6f0838d04d2 0xafc7278f4d05e6 0x2022521c06f00fe)) (q (w 0x16063fa87f30b02 0xd645c68f031099 0x103440845818b02 0x200c3fa87f31012) (w 0x244a727c80d0fee 0x213441788ff081a 0x39ae43b88db1216 0x2b047278359171a)))) (q (q (q (w 0x59c0b7858101fa 0x3b844264f0180de 0x16047278359171a 0x3740b681631582) (w 0x290c7808f4d1ea6 0x38c22c0c07f00de 0x3f429087f51576 0x29d61ca8a749487)) (q (w 0x2442388a251349 0x1fd47188e4f88fe 0x140c1f18521057e 0x1604521850702ee) (w 0x1606769807f00de 0xe3412b839514ed 0x3b9c4224ee18726 0x2382773c84f1086))) (q (q (w 0xe5471a8f018cb2 0x3b9c55d8f0b1882 0x3f42c08121163e 0x33242fb806f00fe) (w 0x16040908b1f001a 0x295c7078d4e9e07 0x31041ca83c30e2a 0x3d9449a4e0f857e)) (q (w 0x383c48988ff0cb2 0x383e2d6806f057e 0x1ba2664c00d1991 0x1b414e855b1d06) (w 0x10dc4a64e8384ae 0x1584252855b0c06 0x31841ca89df1dda 0x3b5c1008e83071e)))))) (q (q (q (q (q (w 0x33241a0820b0466 0x1bc15f8b8d068a 0x16047818ac11c1e 0x82c1a0443780fe) (w 0xe5471c46039d06 0x245c1b08603071e 0x2b047078437121a 0x1bc03f82bf1e06)) (q (w 0xbcc0f644378b02 0x390a301c38f071a 0x27ee5c6834513f6 0x272c4fd8f630b45) (w 0x180c1ca83c30e2e 0x1bc03f82bf086e 0x3c045d044378b02 0x383e7738abb1e16))) (q (q (w 0x272c0d58d7d0b45 0xf0c38787170d76 0x4847078db9072a 0x3d7a707c2bf01fa) (w 0x2bb43c8863b0ac2 0x2a0271cc69312e6 0x383c56080690b5a 0x1bc0b3816f00d2)) (q (w 0x10dc0a5858100fe 0x2c6c17a84b89503 0x1dd443683af1742 0x48408c81f102e6) (w 0x39aa0b9c14b01fa 0x2b044fd877702c6 0x1c920b9c06f02e6 0x256c5c5859f099a)))) (q (q (q (w 0x121c49f870f0eca 0x258c35e86bb090a 0xe5471c49fb8356 0x27ec07e8a1c9637) (w 0x78438687750026 0x5b40b587770ec6 0x10dc0a58a8102e6 0x5ce2c0806f00fe)) (q (w 0x2c7c42185f710cd 0x23aa0f0c06f0242 0x1d8e23f84379e02 0x1c542ed8a570c1a) (w 0xebc71a83c31cd6 0x7845608c41072a 0x1604037807f057e 0x237a0f0c1730a1e))) (q (q (w 0x3f409088431576 0x39ec34e81de9503 0x16ec720469d86c2 0x1294522869d122e) (w 0xe4c6308cc90a02 0x7845408ac104e6 0x141c2c0807f00de 0x32220f0c1730a1e)) (q (w 0x253c6694b1f8242 0xf0c1b0870f0672 0xe541d682571bd2 0x180c1c98de111e6) (w 0x2c7c50e82f31ea6 0x1bc03f82bf03c2 0x7860b9850f0b02 0x1ea2433c8671085))))) (q (q (q (q (w 0x1a742fd82331cbe 0x15442d484d90ce6 0x2b0c2808385097a 0x2a045608e6b10ce) (w 0x1bc006816702de 0x5b40b18866870b 0x2c7c5608a1d1ea6 0x141c28781e1070a)) (q (w 0x160403f806f02e6 0x73c4a8881282e7 0x78603f8173038a 0x1dd21c2c1671025) (w 0x7841c2881302c6 0x1fc0b981cf038a 0x5ce65c83c280ff 0x14844618cf112bd))) (q (q (w 0x78607e8801107a 0x22f44268b2d11fd 0x7845218e16870b 0x207a0f0c0fd00de) (w 0x123c2bc8adf02a2 0x364421d855f0ab6 0x176c59688c719e6 0x232c46788ad107a)) (q (w 0x36422a8c50f1182 0x20fc7668ee70c1e 0x2c6c71a45819092 0x22c459688e08b53) (w 0x143c1c285811576 0x123c2b08afa8b03 0x160421d855f0ab6 0x484012850f0aa2)))) (q (q (q (w 0x1fc03780fd03c2 0x15462438ea883c3 0x3fc2d1859f0d0e 0x399c12645818a42) (w 0x159c40f81db00e2 0x168c2cf84750ac2 0x32c14d8b4a8d3b 0x14745e18eb1147e)) (q (w 0x200434e850f0a2e 0x359403d808b0b02 0x1a3c55787e50b1a 0x276c5988be70eca) (w 0x57c59686931326 0x22b441e88c70cba 0x2304465885d119e 0x30ca34ec04d00de))) (q (q (w 0x176c15f85a91e0e 0xd542d98d628b53 0x121448e891f06ae 0x269455789911a9e) (w 0x276c71a870f0f22 0x219e2ed82bf0d26 0x219c7668e4f1e09 0x1474012850307c6)) (q (w 0x16a4283850f0a2e 0x3bc44744951857e 0x290e5eb8e6692bf 0x2a0615f86931349) (w 0x23fc32e8abb9ec6 0xc8c34e8951117a 0x1a7603f81e100de 0x207c23f81511d89))))))))) (q (q (q (q (q (q (q (q (w 0x15e467888c30b3e 0x10ec6ff855b0ac2 0x2334732865b11a2 0x1cfc6bc4ac3907a) (w 0x196c4c98cf11186 0x37fc28188d107c6 0x2b0c283850f004a 0x208a561c8cd115a)) (q (w 0x156c2b085791756 0x30cc23f88b10876 0x22c257dc5db057e 0x15846128b1b9cea) (w 0x1404257843b0ab6 0x145c28e802510ce 0x176c57d85070a1e 0x277a57dc06f057e))) (q (q (w 0x2cc62b085791472 0x2f0e2148ef911d1 0x310615f8b310ab6 0x23a432d847f1501) (w 0x9428084af1226 0x213462085070a1e 0x1a745618afb117a 0x78603f806f03c2)) (q (w 0x140a34ec5630ebd 0xf9c34e80fd16be 0x11fc23883e31a16 0x57c67888c30362) (w 0x1e44347873f107a 0x197434989930eca 0x232c46788ad118e 0x3d7234ec06f1182)))) (q (q (q (w 0x3b34540c84108fe 0x1bc34e82bf038a 0x74e0e988008d3b 0x207c561c57917d9) (w 0x2bee34e883d0376 0x73c0e28ac31025 0x1fc0f0869d15f6 0x344c2a885a283c3)) (q (w 0x1435581170a1e 0x22c04285810d0e 0x2f9c3b2868f0b1a 0x57c59686931326) (w 0x48450d45518cba 0x148401288010b03 0x234234ec5070a1e 0x10a432d855f096a))) (q (q (w 0x33c44618c791de2 0x20f42a888c70d3a 0x232c460806f0646 0x217c06188ad10ba) (w 0x399c365819a8d3b 0x2334023804917ae 0x1cc1d981968d57 0x4fc1af83610022)) (q (w 0x6ec40f80ef0d56 0x3b4c4d0883d0232 0x233442f869d0366 0x25ca34ec1e100fe) (w 0x16cc28b8d910c7a 0x121c6a7891d10ce 0x276c5ac8791155e 0x1aae2ed82bf0d26))))) (q (q (q (q (w 0x1b2e42d865d10d9 0x7d45018bd30541 0x167c4ef83a30ee2 0x22bc45c8d29103a) (w 0x76c09f486790b2 0x9644ec4a1b81de 0xe6c5d581730ad2 0x286c433865d104e)) (q (w 0x46419f820b1dae 0x3b6436580c305ee 0x1bc7668ed51e3a 0x276608c886490cf) (w 0x2bee0f781eb067d 0x2c8c2138139017d 0x3a402482330492 0x12d4668833f0806))) (q (q (w 0x23ac5698dff05ee 0x22c447387e70cb6 0x20144ec8afb0142 0x11fc242848710ce) (w 0xd641ab835508ea 0x2e341608c33068a 0x1bc35585db057e 0x3b5460286ca8273)) (q (w 0x2c7c6ff8f348467 0x21d40fb81f903f6 0x941198f490ff2 0x4e4283850f0a42) (w 0x213209cc06f0d56 0x236c43b83230aa2 0x23fc06188bd1216 0xd640ed880e83f3)))) (q (q (q (w 0x28e44b789910336 0x38d44b4870f072a 0x2cc42ac80db0d26 0x16040124233857e) (w 0x8cc283850f1266 0x301401241f983f2 0x156459885070a1e 0x196c47f8913096a)) (q (w 0x22f43bb81f90cba 0xafc0f0807f0272 0x4209cc06f0d3a 0x2f5c733819b0762) (w 0x3bc023804903f3 0x204c08c8a1b0467 0x1dd476989a11096 0x176c0d98eff068a))) (q (q (w 0x2b12201cb590b36 0x109e7668ec90af2 0x204c21384031099 0x4e40e781c50eea) (w 0x1bc0f0869d057e 0x16543af413980fe 0x78628e85170a92 0x78446384af195d)) (q (w 0x20040908501091e 0x141c2878521004a 0x264c3c8875d1cca 0x233c46588c10d26) (w 0x3fc1ae4403801a 0x1b1c0d68bd30dfe 0xaf415c898103ea 0x30cc4b187710616)))))) (q (q (q (q (q (w 0x3d842d18b791e9e 0x176c42e88cb1182 0x259c400435d919e 0x141c2878521004a) (w 0x231c468883d06ba 0xc8c201865d0cb6 0xd76456814b00de 0x141c28785010049)) (q (w 0x18ec7b08b788807 0x399432d88d10c6e 0x38c06e80e50806 0x176c456835d10be) (w 0x2f5c339435d919e 0x2e4126828f0092 0x353423a85fb017a 0x1546349879116b2))) (q (q (w 0x154415e82b91af5 0x3bfc4b9830b0c76 0x217446588cd0646 0x3c443f2812d0bb6) (w 0x233c03786930f22 0x945cc85488617 0xc2c283850f0b2e 0x207c0d989930eba)) (q (w 0x5a4463865d0376 0x3b4c41e81bb103e 0x22b40a5805d00c6 0x11c6cc430b86ba) (w 0x37476981751436 0x1606759883c8aa3 0x15443f2469d82ca 0x3bfc3c883451e22)))) (q (q (q (w 0x1a74463865d0d26 0x217c06e80e50806 0x22b42ed835d0616 0x2aea185c06f119e) (w 0x4e4185806f0d56 0x4844a8435d80fe 0x143c29080251db2 0x1fca2a8cf2f0b52)) (q (w 0x1fdc40187f513f6 0x16a65c68359101a 0x123c35d8c750aad 0x9402f8adf0356) (w 0x14c407e85a90242 0x2c8c76b80ba80bf 0x11fc02f87e70682 0xb04619834508ea))) (q (q (w 0xafc0a585db171a 0x15440b4805d00d6 0x1fc185806306ba 0x23a202fc13900de) (w 0x1aec0d685a98122 0x213451c83c30e1e 0x5a415f814b00be 0x1fc185835d0aa2)) (q (w 0x3c6a02fc13900de 0x3f409087f51dde 0x140c2578efa8d3b 0x1484012869d0a02) (w 0x154402f85070a1e 0x4e4185806f06ba 0xd54433405f80fe 0x121c1a2835906ae))))) (q (q (q (q (w 0xb046198b8d090a 0x37407285db0806 0x1bc15f86cb1e5e 0x154606e88648583) (w 0xf0c2b48f3d0e25 0x208c32d839b1756 0x1a762ed88b111a6 0x154434e816515f5)) (q (w 0xd1423f8485090e 0xafc2ed8b8d1866 0x31c45e1884c8aa3 0xafc2a887771662) (w 0x2c7c3fc455180de 0x196c3c7469d81ba 0x100c07284af10b6 0x143c29080250d3a))) (q (q (w 0x17c1ae82c10aa2 0x17e03f81390616 0x71403782bf1501 0x4e403f830b00be) (w 0x3b340b488128583 0x1dd40b2881286bb 0x714160835d1d9a 0x4e4185805f039e)) (q (w 0x2bdc782405f80fe 0x159c676407f86b2 0x4e646f88ed104a 0x17cc10e85bb122d) (w 0xbd42d6826d1b96 0x21a2160c26d0726 0x25424385630d2a 0x3bc44b48aed159a)))) (q (q (q (w 0x78204ac6930eca 0x2f9c04a8403091e 0x16340af80fd0036 0x22b446588c1165a) (w 0x1d7434786930f22 0x3cec51841e19326 0x4846ff830b8a06 0x143c29080251002)) (q (w 0x7844638e650a0e 0x233c41e89db155e 0x1546026800d119a 0x1a2449a82831a99) (w 0xd54266872717be 0x247c784897306ae 0x2abc3c885db123a 0x1a4c3d78e5b13b6))) (q (q (w 0x25400d83848d2b 0x22f442688ff0b1a 0x1214243869511b6 0x1ebc4b48aed1cb6) (w 0x2564c9868f0d26 0x3f40908ef30fe9 0x3b8c49b8d208d57 0x1bfe07e81210fea)) (q (w 0xc343d5c7ab0c81 0xd1432983c1078a 0x16bc51883410c1e 0x247c51f8b1d0416) (w 0xe5c1be47f78bb6 0x19e44d280cb17be 0x152443487270b2a 0x16340af801b17ce))))))) (q (q (q (q (q (q (w 0x22f442688ff070a 0x1fdc43b88db1216 0x100c281848f07c6 0x145c28e80250dfe) (w 0x254283850f0a42 0x1ebc387804d001a 0x264c3ae868f0d26 0x276c55786770d22)) (q (w 0x121c34a88e8812b 0x3bc44b48aed090a 0x1a3c56186aa870b 0xf8c3fb45959326) (w 0x1c3c00685950a06 0x276c55786930f5e 0x143c01285210a0e 0x33b46c1891a8b2b))) (q (q (w 0x48428183e311d2 0x143c01285951266 0x1cfc04a83850a0e 0x154434989930eca) (w 0x301a1c2c2c1052e 0x154621d855b04e2 0x1656456865d118e 0x20da355c3eb1e09)) (q (w 0x1bfe3068607056a 0x3c1c2d1876b14ae 0x3c6a401cf2f0bb6 0x1544401480d8e72) (w 0x248c49f87f69007 0x1e6c3c887930e32 0x48428183e30dfe 0x3cbc7838ed90bb6)))) (q (q (q (w 0x9c470646ff801a 0x100c25785ad101f 0x9437f880d0242 0x200c283850f0a42) (w 0x17c16083850b2a 0x1ebc55787f68583 0xe1634989db0e1e 0x231c2b38f6116fd)) (q (w 0x1bfe0b78167103e 0x2bb424284870d29 0x2e843e0469592d2 0x16946e547c181fa) (w 0xf8c51f8b1d0416 0x14843e081390a06 0x2abc34a85070a1e 0x4e634989db0eca))) (q (q (w 0x23fc2b38f6316fd 0x5bc37f8139105e 0xc2a09cc14b02ce 0x143c2018025095e) (w 0x2abc07e8e650a0e 0x7844ed8ba1118e 0x13400688cf107a 0x140c1f1838483c3)) (q (w 0x143c29080250f82 0x1e2a185c6950a0e 0x20bc51c8e551842 0x26940b482c70586) (w 0x21dc349809516fe 0xc2c426890b11b6 0x256006814b03c2 0xe1620089b10179))))) (q (q (q (q (w 0x3d8c4b4851d0129 0xa5c09c81e10616 0xb040a5800d00be 0x34742d685f8812b) (w 0x4e6034806b02ce 0x1ac09c85b70bf1 0x3234304413980d2 0x17d42fc85fb0b4a)) (q (w 0x2ecc15982b50416 0x18c035800d0bb6 0x78602f82c100d2 0x17ec51c82b51069) (w 0x3d8c2fa81691766 0x4e40f088cf1e5e 0xb040358069012a 0x2d8204ac05f001a))) (q (q (w 0x399428788c50246 0x217c1798d01043a 0x441a28d948273 0x37841ca83ad0782) (w 0x23cc1798603163e 0x390a0f0c9c9100e 0xe541e083451e7e 0x143c29081e10c06)) (q (w 0x1a4c38781390d2a 0xb0c2438e5c8273 0x24d44b48aed0e1e 0xd846cd41e18d26) (w 0x784287893311ea 0xeb46f4882f046e 0xe4c6f08395075e 0x24343bb82f30c06)))) (q (q (q (w 0x21dc46d890b119e 0x3cec7ad41398272 0x48c60284030a06 0x141c287802503c3) (w 0x276c557885f1cca 0xc2e7ab87f88583 0x143c290802503c2 0x2abc16086950a0e)) (q (w 0x2ec43f741e193b6 0x37f441782c9072a 0xd7c50983c50782 0x23fc387875d068a) (w 0x1a4c4c9821d1ba2 0x123c06d80e70962 0x48460284031eb6 0x141c2878933004a))) (q (q (w 0x233c3bb88bd12be 0x25402f813903c2 0x9bc17983928273 0x7bc0f683928583) (w 0x18d433085f28dff 0x196c3c781ef03da 0xd92330c1f110b6 0x390c0fb81fb025a)) (q (w 0x1bfc330430b8616 0x22b432e88c68cc3 0x46403f8ed88dff 0xd14355896a80ff) (w 0x1fc1a1833d0416 0x176c76a82f70dfe 0x1df42ac407f8a1e 0x1df617b86ab896a)))))) (q (q (q (q (q (w 0x1fbe456865b11a2 0x1d945128aef1e61 0x156421485610b3e 0x1fde07382f70abe) (w 0xfac60d8b4d161d 0x196c45847f988fe 0x16b43fc8b1a9007 0x1fc3fb86ab100f)) (q (w 0x176c16080250a1e 0x48c6958ed480ff 0x1aae09182c1193a 0x3cbc32d877d1225) (w 0x1aac03f82c1117a 0x25402f81390cc2 0x148434e8a1c80ff 0x217c3bb86950a1e))) (q (q (w 0x1a7675a88c68273 0x45a34ac69515da 0x2e84434801b0d4e 0x20944218be7190a) (w 0x264c34788ed11e2 0x148428b851d0a02 0x247434a85070a1e 0xc8c2ed89db155e)) (q (w 0x326c71288f4822f 0x45c47f882f0ace 0x30c0a5816d02c6 0x25409c80e501ba) (w 0x100c4af411780fe 0x1fc09c80e501ba 0x45e04a811703c2 0x272428787f910c9)))) (q (q (q (w 0x7c43bb85db0616 0x87468883388273 0xea41d685bb0022 0x16b41378c830be6) (w 0x9bc3328c8283c3 0x37407181e1173e 0x169449c41e181ca 0x18e431d820b068a)) (q (w 0x1a5631b8343067a 0x1a5464d88070049 0x2cca353c4030bb6 0x28e431b833d0c76) (w 0x3cbc32d81651226 0x100c35388cf117a 0x38c06e80e503c2 0x25403f81170272))) (q (q (w 0x714409407f80be 0x1dd204ac581039e 0x22443988117838a 0x25209cc095075e) (w 0xc4c18a81b30fd2 0x71451e41e185fe 0x160628784f11dce 0x1a9e46181c51081)) (q (w 0xce410585c907d6 0x1aae2bc85588673 0x3f42788581091e 0x2544d081e10672) (w 0x16723bbc0250a1e 0x131c29684850ebe 0x3f47ac84f107d2 0x183c2878e5b0bb6))))) (q (q (q (q (w 0x2bf46368ea48efb 0x399c6f547e98c66 0x16943f48bf90af2 0x8742e485c707d6) (w 0x1ddc3be83410416 0x6cc04a89a11da6 0x1a4c3d787910eca 0x2abc48e89930ea2)) (q (w 0x3c241a285db13b6 0x9428789730c76 0x172465f8f088eef 0x28c419e820b068a) (w 0x276c55785db03c2 0x23345218cfe83c3 0x212c5218cf88fef 0x140c29387f7038a))) (q (q (w 0x82c10e85c907c6 0x48404a89a10366 0xad41c247f79da6 0x141c2cd85030c1a) (w 0x1fdc1a083451e12 0x1ddc09081e11d02 0x1a4c4ed8791155e 0x25c76981390bb6)) (q (w 0x6cc4d0809500e2 0x233c0e2884c83c3 0x217a0f0c1e1070b 0x7860f08777822e) (w 0x7e23fcc3af0c05 0x50c023804914a6 0x143c78483451436 0xd020fcc0ef004a)))) (q (q (q (w 0x3b4c08c8aeb0fee 0x100c6028f5a900f 0xd7c78487f70a0e 0x2abc0fc8807068a) (w 0x2544d085db13b6 0xe140d98ed30232 0x78400680950ff2 0x2520f0c07f00be)) (q (w 0x1df42c041f982ce 0x1e443b28ed301fa 0x264c3a886930f5e 0x176c4ed8aaf123a) (w 0x1606012850f12e6 0xc4c18a8e8d0341 0x6cc19c82ff040e 0x9404a8ed3001a))) (q (q (w 0xd0461a87e88673 0xd1431d85810672 0x942878f0912e6 0x254769800d0366) (w 0xce64ed8aaf0bb6 0xd041058b3d0b8d 0x16067698121068a 0xf8c15a82a90b91)) (q (w 0x141c2cd85030c1a 0xce409085811e12 0x1a4c4ed8791155e 0x5a41c28ed30bb6) (w 0x18c03481f9012a 0x45a154c06b00ba 0x45e04a8b0102c6 0x100c1c289771e11)))))))) (q (q (q (q (q (q (w 0x1ddc07180dd01ca 0x1fc02f81e10552 0x3cbc2ed869483c3 0x154476642a99daa) (w 0x3409c8595038a 0x7143f786fe8273 0x4e433087f9084e 0x71437f4139812a)) (q (w 0x7e40b4835d0673 0x59415441f982f6 0x1ddc07180dd01ca 0x25409c81f9022e) (w 0x17e02f807f03c2 0x6b40fa801b1d31 0x1a3c1aa835704f2 0x2e846a1878b0e5a))) (q (q (w 0x67a09cc39b1326 0xbdc5bd41e1862a 0x2bb45e3854883f3 0x2e8407e89930eba) (w 0xf5c2698d6c8553 0x7a4314435d897a 0x7bc1c941e783ce 0x20f20f4c2c104de)) (q (w 0x326a213c8ad165a 0xd5c162435d86ba 0x154603d80b8858b 0x180a2c0c4530879) (w 0x39c5b64595988a 0x198615a8bb28b93 0x1a5607180e50c71 0x1f623bec4db1675)))) (q (q (q (w 0x45a0eac1d703aa 0x3b3208bc09502ce 0x71446643398672 0x1274757478b9096) (w 0x1fa60918dfe8fb3 0x20123f7cf4b0fe9 0xe428147f7837a 0xcfc6ea82fe8ff3)) (q (w 0x179c6ad81ff03fa 0x24649433f8b72 0x16dc1028ece900f 0xbdc2598638901b) (w 0x219e0918c9c906f 0x21d64c882bf13c5 0x2a72448cefd183d 0x10ec2ab48f58962))) (q (q (w 0x245e5b78e58921b 0x35d2083c1071821 0x1e20fbc1eb03ee 0xa4605c80bf0522) (w 0x277248eca571111 0x222445849339956 0xb243f149398fc6 0x257e716889892a3)) (q (w 0x140a4b3c7090fad 0x1f6a4b7c033005e 0x15224bbc1c10372 0xaa24e4c70902be) (w 0x1a9c47142a982be 0x27660e288c68d4f 0x238c46181d70fcd 0x27664ec884493c7))))) (q (q (q (q (w 0x27ee42281b9104d 0x207c40081b51079 0x284e0de87f2836b 0x24a250ecca9118d) (w 0x24a6384896d0206 0x1fb24b6c5b71ad1 0x7460ea880b03a2 0x75638482150dcd)) (q (w 0x214a373c9d911f1 0x2756384848113aa 0x3b9251ccad71391 0x238c4208805037e) (w 0x37c19a4a3d8e12 0x290e3848b7e866b 0x17d2509c1b91425 0x11fc4704a5384ea))) (q (q (w 0x23e46b288469503 0x2b0e1fc8ad49577 0x20a2566cb531009 0x1c1604a88c90e0a) (w 0x140464b80df0c71 0x1c244f681aa95ef 0x3bc08d814095f7 0x2e840658b4895fb)) (q (w 0x4e6384839b0272 0x1f5c1e083590f81 0x109c59688130736 0x1524247850101fa) (w 0x1f3c33b87590e32 0x37e432e836709ce 0x24c43d544278e12 0x240c1e083c5072e)))) (q (q (q (w 0x2fac2bf454990de 0x1f063de85ab08be 0x19b457a848f1471 0x1c2432e85610f7a) (w 0xd3c1ac849e8faf 0x1524066842f011a 0x1ebc4e4876d0b1a 0x2e843ac868f0e32)) (q (w 0x1f3c4c986770d26 0x2324423815f0fae 0x197446c886f11c6 0x1c24307856109ce) (w 0xf545e7449f91f2 0x1ec01e84608a93 0x26042818df30802 0x161c3b882b501fa))) (q (q (w 0x11fc67685db184a 0x2ee409c8f1d1012 0x21141cd8df113aa 0x2384463882711fe) (w 0x109c46b88fb10d6 0x152459d84d50afe 0x127c1b385610f82 0x199c3de41398e12)) (q (w 0x1c2432e82a8884f 0x1c2432e8b7f1afa 0x158423f8b7e8553 0xd5434044618e12) (w 0x161c1b986d90782 0xf8c1f7850301fa 0x17ec5c485a5163a 0x295c16382c30c0e)))))) (q (q (q (q (q (w 0x1dac61287191246 0x33b42ed87710eca 0x23fc422846108fe 0x23ec43588e1118e) (w 0x15f42b082a911ae 0x4e624f8139084e 0x2722154c12514b5 0x2b5c61c43ef8cba)) (q (w 0x1186384865d1052 0x2bda24fc7d7108d 0x13f409083e30e92 0x6f4247880b0a02) (w 0x2abc498884707de 0x241c4c989db0eba 0xd9c2b088c9093e 0x23e4384865d0272))) (q (q (w 0xfbc04a813887df 0x19de3c58bd6893f 0xccc3e2804916ed 0x2684769894b0492) (w 0x175c300866d0c6a 0x6cc3de85ab07ee 0xafc1df424987b2 0xa0421589828cdb)) (q (w 0x145c58c860d0eda 0x2dc42ed87910eba 0x20f4349899308fe 0x1c2432e88cb1182) (w 0x313c56a87768e93 0xafc58e806f07c6 0x2abc30685a5056a 0x276c2ed8b890f22)))) (q (q (q (w 0x7146be86670d26 0xe140248afd0e92 0x197435389a11da6 0xf642be81b30ac2) (w 0x127c33b8249080a 0x2764384813907de 0x232209cc13907de 0x8c20e8c1d103a6)) (q (w 0xfdc3b38503006a 0x2c7442641d38b56 0xbec4de8b7687df 0x2dc475388c2893f) (w 0x2d2233bc70915da 0xe6c2478973161a 0x20a4230890702aa 0x19dc384865d1192))) (q (q (w 0x141c2b0865d0f82 0x8a403f44618272 0x22840908ca50682 0x1c641e08345069e) (w 0x167c15f877100de 0x209c0e7839b1756 0x14bc23088c711f2 0x136c28385610a92)) (q (w 0x241a03fc7090272 0x202c1ac8d5d1e12 0x24144648bd7129a 0x1fc2be81390a0e) (w 0x230a230c7090cba 0x1c242838b71159a 0x25345b888e689b7 0x1974230850709b6))))) (w 0x1fc2be81390ac2 0x8c3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,702641815480746012),(18,1753174),(37,954875282531164297),(47,1035928528602538078),(55,11677712430),(63,8966113035201688076347),(65,39216688545572550453213186462837874828),(74,10469777441),(78,11678122127),(79,1094492921246490777),(82,1855518784363036704),(103,282270278373146871828672757766),(105,7505328437694192634765444486185044),(107,55617266144289887205113992),(120,64383048328715367900954771),(128,8929215044004330766538),(131,963870386016411671),(139,842258351462817825),(156,8966113035201755668539),(176,282277532887434866873424109578),(185,19647258394225192691089440),(186,119859250954395),(187,14362542169),(201,62871116281940435107168392),(218,85772108038177),(228,85772108308513),(232,10201727009),(233,73450766910246506678632622),(234,4501469454986473979918),(240,66497856869826268782346380),(243,1666398940054568995),(244,6899906538516784431238),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,1040455768535548038),(252,1094498968963309715),(253,99515601338502),(260,23757373539),(267,1040455773099180175),(268,10847144907794660253702),(269,10847144912192706764806),(280,8523413684433464967302),(281,564549020739889268130908872841),(282,1035927981128999046),(292,40379986155820654966589974340363362337),(294,62870562861605474578579596),(302,1342097980676988938),(303,1342104577746755594),(304,846779546028318867),(305,601694174053664785228046057536),(309,972895727415115923),(314,837765199746654346),(325,83569393999902),(326,1094502817254269082),(328,515044717463179285298995609736),(340,972895730502393991),(349,117269494144196338226946082),(352,842273747377537171),(354,1441187617638187025),(362,842269899086766219),(365,2028404386284037923462673126735878),(368,111830139842387967987900435),(369,11289920813158069854226),(370,11289920815357093109778),(381,837769598330101906),(382,1089971177462849682),(383,1089973376486105234),(389,968374534997622918),(409,12416606375),(410,102266997989527),(412,981886981603336225),(415,4908920073965484100296704517128338),(430,73148498570861897797746822),(439,91276150149420264703877134),(450,126450683093025),(466,247606446115881701997610811420),(489,14794739153262386675778),(503,1612415117013073950),(504,15053002578592818323462),(505,6937391252185562137352696987500616),(506,12027736550504451858438),(509,1089954680358510679),(511,1504313882482171918),(513,115458788040793),(518,2332724721747607905148502559416349),(524,29319845682374531277381654),(531,133606166733018),(536,1486230763086635018),(537,1486237360156401674),(539,133055537700942),(550,6936818045460960985222),(551,134706416484531),(560,8966113035201687543867),(561,3539066),(581,2028478670243140771177216585777168),(591,4381461043096104420541146531512456),(592,14942268070955837972498),(593,12470512453668838203410),(597,8255234144),(604,8966135553199758000274),(609,1589827849979445286),(653,96768768655499),(660,14564376781),(661,14564376728),(662,930965367765784113939005112386),(667,29319919523416011876589593),(672,916112505551872189364672282651),(676,121510666248348),(680,7674566190327542120463),(681,126458535567499),(694,247616118703174372530829410332),(697,1026942225773822109),(704,121510666264714),(705,29319845722928921377816598),(706,3579078221848289452046),(707,29319845686869884500394006),(708,465523393786755840861655188370248951742470),(709,3357663238223441420305),(710,10551947470165694996494),(711,3813882065134531181969828853543102339344777250),(712,26599578080272879938953242),(713,4501361355949959495697),(714,6936818045462168944774),(723,23757471843),(724,1035883992542601231),(726,16242229475),(737,411078048925814595148352666896638757109794),(738,1094495118525128851),(740,116010826260627),(741,13208332681418425950255),(742,23879015370781403396653070),(750,8929061902373466046630),(755,15638003880),(763,12550643851),(766,4243215057748501389391),(769,6936818045460759527558),(776,1094495670428459155),(785,111830139842387969061904471),(786,67133518580783732666232003181521731618),(800,13873626945170107203636),(801,14698012811),(804,134706416484532),(815,1751967882663379002),(816,788223403681267761),(822,1441187618913452079),(826,1040455770481934478),(828,14351864145614343323654),(829,3837319114888812216342),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,2312442300355490579888528234397714),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,3449143),(838,1950089428668399654),(839,3514655),(840,3547451),(842,133605830647955),(844,3481873),(845,3514641),(846,981870487184056384),(849,3318037),(850,3350805),(851,639009),(852,118477903405421912725274630),(853,120410617389210),(855,3449113),(856,3514649),(857,3547417),(858,1825580289944514897476308764278790),(859,819734303528853558),(860,3416349),(861,3383583),(864,12214599737),(865,7018560508610361091499881717309471),(867,14499591230488700059682),(868,14647165183078376472610),(869,8043618165941666365563),(870,14499591248083033849922),(871,1783493080054972474),(872,56826413437437686706446470),(873,3186983),(876,117570471193471488694116358),(877,3186987),(880,15089887043596923011106),(881,2629935),(883,14630469665),(885,3837283081693209870350),(886,3186995),(887,963869287847886934),(889,1589801458478759958),(891,16624574905800796888285198),(894,3547447),(895,119859250683968),(896,3383611),(897,3416379),(898,1277985),(899,2069053383298060412922936460328966),(900,95),(901,206715971493944),(902,80273610948675),(908,3547457),(909,3187043),(910,127008761110703),(911,1801507478564454458),(912,8929264583050610270409),(913,2495018661804578811491340968804410),(914,14942313105852063088706),(915,15052993570294320398402),(916,3187015),(918,4501428925339412021274),(919,3187019),(920,846779546028187787),(921,3318091),(923,1837536275583418426),(924,133605361377419),(926,2914918847612801204241),(927,3514703),(929,2028466291749516060052333485178886),(930,3318099),(933,34760011924705548257411097),(934,10551929453568162258970),(936,3514711),(939,302086689431369227345535959066),(940,3416411),(942,3514715),(943,911155002443662654719117557826),(945,1089990964846272593),(947,127008761258150),(951,3252579),(953,3285347),(954,80273610948638),(955,657601420891791393),(958,8486497687635838517448),(959,2941263),(960,31435871654542306642878486),(964,6442835983),(965,15368724513),(966,4501361364196363853846),(967,1089951383434608754),(970,1040449725516931207),(971,3579082729849184927758),(974,3416435),(975,3449203),(980,3984960626420768694304),(981,7626468292737746097666709531271202),(982,15838961803),(984,4501428942933745877018),(985,3579064710499651502097),(989,4501401918585793077279),(990,1094504467327066330),(991,14942313108601580388418),(992,8966158072847431032988),(993,126455515504777),(994,1026919683100868776),(995,11806208973589243494429),(996,1035943925054292115),(997,1040450275608019079),(998,4280040977605979275289),(999,27918286942),(1000,103366643654795),(1001,28455157854),(1002,1094478076094898349),(1004,19109680895795185690677187267669344262),(1007,120960977158219),(1012,73450656243292862095245459),(1015,45942981570987597297352734),(1019,684590028676145183),(1020,972895728220422279),(1021,227056869425211),(1025,102262836715598),(1027,8929206034601757237383),(1030,15369453742),(1031,124259512213643),(1035,176478864670768),(1050,3984857043629607616544),(1051,1094498968694874259),(1064,1094477526137757862),(1065,10551893412126692425745),(1067,819735405792378934),(1069,837749804301860922),(1071,80273610948672),(1072,26296202859679909463449626),(1074,80273610948686),(1075,8486488680434569994374),(1076,14315123807345938333762),(1078,981864992377716826),(1080,80273610948704),(1081,15503081502),(1082,2398328957002448109582),(1084,8966104026351287001223),(1086,1396207697397170198),(1088,14698561675),(1091,232749654376493142173167067150),(1092,1657381842779119633),(1093,247603725590029681966163705866),(1094,1441187618913378336),(1095,454633859463090455976202208202782331682882),(1096,127008761389254),(1097,8560329705972183711912),(1103,96768768655375),(1113,117660227149882),(1143,1292586425543942176),(1146,990912328974688403),(1158,120960977617035),(1162,200118431744044),(1163,8929264587446643253417),(1164,118761685434439),(1165,1504255607157899334),(1166,1914087021539237905),(1167,196819561537571),(1168,125359158403281),(1169,3383655),(1170,931039112941878489306492239910),(1171,2629919),(1172,19647258425742143007178777),(1173,26599578080260235488075790),(1174,1364647868610920486),(1175,129757070598314),(1176,15435898976),(1177,601708682971479263127449272524),(1178,4501428928088258248736),(1179,10551947470165694996502),(1180,13577641386952737955898),(1181,1589806406348177440),(1182,1292568830941724704),(1183,3449209),(1184,117570471175457090184601610),(1185,176479401738296),(1186,133605830910133),(1187,837722313356206107),(1188,119311240405144),(1189,133606233923782),(1190,1026940026482163865),(1191,3383599),(1192,837748699890663473),(1193,460545130153873708026534756384),(1194,31133418946809350097993753),(1195,35062427860561294573109280),(1196,12986944725439260139551),(1197,206715971493976),(1198,2892063),(1199,100065759199289),(1200,8929066404872709161106),(1201,29319698112917294823981078),(1202,549502932522565688),(1203,6715164317722970685470),(1204,4501442454831938273312),(1205,3837386686476415598630),(1206,15369715916),(1207,118761685377159),(1208,3481959),(1210,133056343531693),(1211,702640711069343775),(1212,1040456873416392902),(1213,1026940026280878283),(1214,3023183),(1215,1094475876802961555),(1216,3547423),(1218,32946918275615548856664098),(1219,102816082608270),(1220,11142297321521979711530),(1221,4021809089018348453932),(1222,68915671629080378624622727),(1223,8744526850458294542350),(1224,1441187618644942880),(1225,28723593310),(1226,232746933813729620145547165710),(1227,792347517355601883927392223264),(1228,94012136865822),(1229,1040450275608043655),(1230,12618090908207934595091),(1231,1040440377856114857),(1232,1179681),(1233,1657373596508954672),(1234,124522938512039454448156704),(1235,1044962120431952007),(1236,1094477525801844870),(1237,282280554353303067819310907410),(1238,1396151622304153638),(1239,792729752825061391),(1240,118211527385238),(1241,3023207),(1242,486445940266696752),(1243,86441664338046867269173273),(1244,232747236229669978938445873166),(1245,10551974489564368805902),(1247,2629947),(1248,134702725243050),(1249,1044962122311065775),(1250,232752374644045708626650906638),(1251,103914385440826),(1252,104576584816600607743238175),(1253,3514721),(1254,2892097),(1255,240188780772685950386870550557),(1256,3481935),(1257,232756908816962640674497576974),(1258,29319845682366284873023505),(1259,707150362641645626),(1260,119853277724705),(1261,28186722398),(1262,1094495120471548102),(1263,240188780772721979183956623392),(1264,3481903),(1265,9664315425),(1266,3383607),(1267,4280040977605979471904),(1268,240186664156269352916145717279),(1269,2810167),(1270,1292563883072208918),(1271,3449175),(1272,2810143),(1273,232759326963731751916523438102),(1274,3383639),(1275,11437373169657520111647),(1276,2547999),(1277,981870486714064929),(1278,1292563332980850710),(1279,1891538234929102862),(1280,36876037950893978760372238),(1281,3547439),(1282,2810191),(1283,64680778336666091119624206),(1284,16617317549041412627748213487919570978),(1285,1040432131183337622),(1286,125359158419656),(1287,117659958714422),(1288,2892119),(1289,702645109115854879),(1290,133606032556210),(1291,16309330098),(1292,103366643826827),(1293,55616380669045303061651592),(1294,981868288160776225),(1295,842273747444818089),(1296,129755929600175),(1297,133606502359210),(1298,3383631),(1299,2892111),(1300,532377691032703401500782886926),(1301,133606166642866),(1302,2744607),(1303,2941271),(1304,8929061901822569136274),(1305,1425454),(1306,1044962120432017583),(1307,1040432130981970062),(1309,8929061886975671803965),(1310,193524247789646),(1311,196819494158374),(1312,232752374496471756036974493710),(1313,549492487027818528),(1314,116560246309013),(1315,15369650290),(1316,10884029392041627942946),(1317,232747236229651964539936358414),(1318,118211795427475),(1319,1035930179346415643),(1320,4501428909944370020366),(1321,8707773032181896937610),(1322,842274297670213779),(1323,3481969),(1324,13577821555132659523688),(1326,1026941125792456904),(1327,6494024117452704669832),(1328,12416630957),(1329,3039543),(1330,65289669010057027776749704),(1331,226506375364664),(1332,102816753819802),(1333,2028448957264014187361744988487686),(1334,16616688737389691836617105506075492358),(1335,27381252195),(1336,1693416687716180024),(1337,1693417238075727897),(1338,1855586954687938592),(1339,19647258394225192691040270),(1340,824250001340702771),(1341,302077016844076552413734240282),(1342,93696289446160275668918294),(1343,11585073225236054728730),(1344,119853277724753),(1345,15167873163),(1346,1042418959159218454018518343718),(1347,15167774859),(1348,206715098955832),(1349,184175177629744),(1350,896313094615187591),(1351,133603213631661),(1352,3825655838),(1353,1026941125658230984),(1354,986406529451647123),(1355,1103514964042612886),(1356,19647258430258388293386262),(1357,10551929453568162258958),(1358,990912328639144083),(1359,842269349196808334),(1360,1099011912090706067),(1361,1103514963975757970),(1362,1099011909875818634),(1363,1094495120403964043),(1364,1040450275608289415),(1365,16617114724944771795730637837180223498),(1366,1094495120404332698),(1367,3449191),(1368,118211594215559),(1369,8412710711340798935190),(1370,8412710711340798976150),(1371,99517681959056),(1372,91269531901977),(1373,86446239315251122252668960),(1374,708168201471382084932696539167),(1375,1914056233065988110),(1376,73450729886136376067539078),(1377,8412683683695116361863),(1378,1094495670428213395),(1379,15168135341),(1380,1094477526070509718),(1381,1094477526070542490),(1383,3984965147614998290464),(1384,1094495120471548054),(1385,14698520730),(1386,8412683683694915035271),(1388,2711851),(1389,118211594494102),(1390,1400655221998616608),(1391,304559849242337851056201089046),(1392,100948885029553636389298190),(1393,120410617782426),(1394,10551929440923711389721),(1395,1094498968359362743),(1396,124807925784691),(1397,828762948898070675),(1398,4501442454832206774304),(1399,12322888965331752706122),(1400,2028466290842674116885172300431366),(1401,127007620407462),(1402,134156727935186),(1404,157787166998576),(1405,16926990787607296603275286),(1406,65289927079803932852248712),(1407,29319698144468883111936022),(1409,1040432681274491015),(1410,86441664356061815668711446),(1411,68916704768357243251392650),(1412,15168397517),(1413,1099011914909311159),(1415,29319698112943136233275424),(1416,8929070911221921120426),(1417,102815746965565),(1418,1292563883072307222),(1419,24181431293125797785845777),(1420,1657384043480358991),(1422,196819494387782),(1423,6752197464743073595478),(1424,1585320400450560032),(1425,1035925232752582790),(1426,3579060207452397232153),(1427,7933054830278254051511),(1428,120960977617101),(1429,123616539322239865447612450),(1430,3468397745861227175958),(1431,3984960644565462278214),(1434,100616656593031),(1435,119861063278730),(1436,1540282755446235158),(1439,4501528034770401607762),(1440,968367938397724810),(1441,3984965147614125834310),(1442,100059182391311),(1443,109413756493959),(1444,4501428925339412086810),(1445,4501428924789052227610),(1447,4501428923140120395798),(1448,118761685926023),(1450,1950088878576943126),(1451,13577290080341602082863),(1452,549495785696919600),(1453,1089988770051088473),(1454,918845935957803149),(1457,13873626945170107465812),(1458,133604756594787),(1459,289712427268365160154757873716),(1460,824256049930616982),(1461,65288746528717261354746001),(1463,1040455771153162409),(1464,549492487027884111),(1465,23878056036510077672480790),(1466,1094502268303753416),(1468,35062686128492424460894240),(1470,1967626492089843368627883596832785),(1472,4501428928087922704416),(1473,101716705263788),(1474,119860459298951),(1475,12618090910408166268998),(1476,129757540466892),(1477,1000352269497798007010963488797),(1478,3800425631689262620704),(1479,120410079993883),(1480,3837319119836950233120),(1481,1094478076094898330),(1482,986391685037965469),(1483,53199119357155448965939336),(1485,120960976576539),(1486,26599578134303431016529945),(1487,1099011913835569335),(1488,4501428909944370053142),(1489,8929206035155875692742),(1490,1950094376806318112),(1491,118761685672083),(1492,1396146124410445865),(1494,1017924578943811722),(1495,118761684787223),(1497,792729753094414482),(1498,2028466291749552967052931537059858),(1499,32644576221332034076016657),(1500,3579091739246523285529),(1501,8412701696994047139994),(1502,16616688732437931716369072554770653190),(1503,2068998919981883390543564107759622),(1504,1062970472500002995),(1506,120960976511003),(1508,3837283091039662768160),(1509,14353179240691772743718),(1510,118211594018951),(1512,6775131975356348764950071230414920),(1513,122406174417886809864421391),(1514,950361788171845811),(1515,125359158263965),(1516,13651612998738408783922),(1517,2744641),(1518,235303206633563),(1519,15089887047994768236578),(1520,1441205211435073561),(1521,93696068076206599713513494),(1522,235303676420127),(1523,36875816589984887401087002),(1524,977391082450165909),(1525,133605831139541),(1527,3367548648892260790728930442054176270729756678),(1528,133606502359242),(1529,972895730301067417),(1530,1044962121573015718),(1531,133605830860978),(1532,133605830877365),(1533,12322848430735546228806),(1534,67963555842068352477073370509482319890),(1535,73148092724462484783751307),(1536,120960977428619),(1537,1094495118525128843),(1538,1094493471136735379),(1540,827043686091145484349154623558),(1541,62871706699349633019265160),(1542,986399381619294347),(1543,120409073991819),(1545,1094493471136465043),(1546,851282596369686674),(1547,1094477525197996179),(1548,819754099772031030),(1549,3984965147614729855008),(1550,1089990971155439762),(1553,36875816589983237328535584),(1554,3837359667078278545440),(1555,31435650401717404901310481),(1556,12618090910408166268950),(1557,1504255607157899278),(1558,202317052379184),(1559,8965964399367460831366),(1560,8782738975628487836682009014820906),(1561,31435650401717407048925216),(1563,15638143153),(1565,1094501718346498246),(1566,1693453523234914400),(1567,116009685147786),(1569,1292559484488859662),(1571,819708462857895969),(1572,102816284008602),(1573,133606166577322),(1574,1094501717406695558),(1575,96768768483467),(1576,1445681871819456526),(1577,123615100291544634567647238),(1578,1022428727588733070),(1579,8523310101641565421703),(1580,122407096840658888262115334),(1581,102816485294234),(1582,1094478076094660755),(1583,13557440685),(1584,120409073991837),(1585,1040432681274704047),(1586,792729752825897095),(1587,1967611635298214628990811881299983),(1588,103366643802266),(1589,133606166700245),(1591,12654903332112488210463),(1592,120960977551507),(1593,1044962122311000233),(1595,1017933375103950986),(1596,3579064710502537232398),(1597,1896079221710397527),(1598,100062068351030),(1599,601707171482019217629267410998),(1600,1040428282691272873),(1601,103366643761299),(1603,1819521877275213875),(1605,1026941125658214554),(1607,972895730300936330),(1608,69823878784448976383066262),(1610,98416425255046),(1611,8966135548799832473746),(1612,1035946125889290383),(1613,1035946125889290374),(1615,1094498968963571890),(1616,73450582456316567458594962),(1617,8929066404873044705419),(1618,1040432681274695830),(1619,788210208669253766),(1622,13651540941144370987058),(1624,11031603344631304355874),(1625,15385134060407697850418),(1626,4501428918741536948262),(1627,11437499272096421175334),(1629,128107534688406),(1630,1445686270402904102),(1631,118207567044679),(1632,127008760782983),(1633,1040450275608436886),(1634,118210788769881),(1635,1040455769877831815),(1637,1089992620221554834),(1638,1035927976296177703),(1639,747771401068381957083908726798),(1640,8966144560948097646746),(1642,981883686357368922),(1643,15168282794),(1644,6862837352253094101018),(1645,9664061455),(1646,12322888959833724805134),(1647,1657381842778980369),(1648,4243161007954963513358),(1649,12617969311018801094687),(1650,968374537145409671),(1651,133606166421685),(1652,102265051004955),(1653,7674638245172531699743),(1654,1585320401323024416),(1655,5234892847),(1656,4295352335),(1658,1089970077414260850),(1659,837768498281513018),(1660,98967590600734),(1661,85221816000646),(1662,846779546095444138),(1663,98967590600768),(1665,35062427860563494133235744),(1666,986399381686542483),(1667,1040455773099180166),(1668,133606166544550),(1669,1035945567341568064),(1670,133606233923750),(1671,102816753819818),(1672,101716571013289),(1674,8929066404873380405418),(1675,995415378779332754),(1676,289712427268365154106101604386),(1677,15168037037),(1678,73450656099160081296490635),(1679,702645111263797276),(1680,981868288160776281),(1681,1914087023149891622),(1682,3800466180028827377681),(1683,103916131229862),(1685,8966153565944704819334),(1686,26599578134329822517215302),(1687,819711762869313590),(1688,435806883542358030672054009992),(1689,102816485359786),(1690,124258371461295),(1691,1040455770549117063),(1692,792729753027223687),(1693,56523923687580200839815198),(1694,788210208870621214),(1695,788223404620783751),(1696,3383418),(1697,36875816589970592542097437),(1698,96768768532615),(1699,120960977182859),(1700,15839543435),(1701,73146875099735434166681735),(1702,202317388111920),(1703,1657384043412987951),(1704,65289410570967669760229521),(1705,102265051635847),(1706,133055537700894),(1707,914332989407846546),(1708,990912328639144093),(1709,15638143161),(1710,133606166700233),(1711,8523413685532976586923),(1712,120406858768467),(1715,119860794843274),(1717,1876186),(1719,101167351849095),(1720,126449676247070),(1721,792729752087707787),(1722,127008760987814),(1723,96768768712870),(1726,6510223390),(1727,8929061902373466005673),(1728,1062973769357050028),(1730,562165413741641321675455296180960576946210),(1731,9664462929),(1732,97318390063243),(1733,133056342933609),(1734,564555066033151200969620537478),(1735,103366643810479),(1736,2474736253107990499216531623788576),(1737,981870491076845706),(1739,103366643605651),(1741,968375087236792473),(1742,124806650757288),(1743,8412557571359201657000),(1744,1026919682631073959),(1745,8412526040113757872262),(1746,819684821075894287),(1747,1099011914909573335),(1748,1094495120471548039),(1749,123615100178952994481725446),(1750,990912328102273181),(1751,120410617634955),(1752,102815948316811),(1753,8929246549407895470222),(1754,842269348726972551),(1755,1094498968963342483),(1756,1094478076094898346),(1757,842270998262898835),(1758,1094477526137757831),(1759,68915671629080378624761991),(1760,2028448957264014187378789700739106),(1761,968390482211307670),(1762,8523220017004298854539),(1763,824254950485901447),(1764,819740898450939932),(1766,127558852329543),(1767,698140964632444958),(1769,1040432681274720431),(1771,968375087236694151),(1772,8080516174183870578843),(1773,468422193693638681),(1774,11437499272096421175318),(1775,8375664084311025746090),(1777,43525129958792581162991646),(1778,1094495120404078731),(1779,31435871731116696058331150),(1780,1026919682631098536),(1781,98967590600782),(1782,1035927975088218151),(1783,828762948898177171),(1784,981870484633411611),(1786,963870386016215063),(1787,98967590600800),(1788,85768014356507),(1789,963872585039691799),(1790,1035926881885814886),(1791,8966144560948835467414),(1792,102816082411559),(1793,1094495120404390089),(1794,120409074032797),(1795,702587382473654287),(1796,51680335159311),(1797,91284893901607603404111910),(1800,1040432681274515591),(1801,6863017558368784269427),(1802,1094499514490601500),(1804,960671696029278924051612762146),(1805,14955417426364607916704153666395979791),(1806,10847144907794660253719),(1807,6420016428486804897814),(1808,1292624905967648790),(1809,1819486138248028170),(1811,9664471121),(1812,788225053955334286),(1813,100065759207481),(1814,10201014327),(1815,86441664446142054620454934),(1816,83569393999950),(1817,824254950418817166),(1818,4501428928088258240544),(1819,237502229889115),(1821,65889888668765151050661916),(1822,136126905203972540194504757103782497804303),(1823,819734301381173264),(1824,129757070311563),(1825,828762946549137542),(1826,166029410254886),(1827,981870491076804751),(1828,29319845682384428492775456),(1829,13466420430076284846086),(1830,247606446115904219445924741148),(1832,15436046432),(1833,68916815340722098231640220),(1834,123314123386407213708361757),(1835,29231147898225489307122973059942490050185186770973),(1836,8929264565456276480169),(1837,25233760344),(1840,6491118844266153468700924303376398),(1841,8043744286519219970071),(1843,8117346603139205382289),(1844,119857237680263),(1846,986391133134307406),(1847,119859250946183),(1848,6863008500583537827867),(1849,66498483964537087903039633),(1851,8117382631936224346265),(1852,986374640459890766),(1854,1044962121572728967),(1855,166029410197518),(1856,1094492919233421465),(1858,4501428928087922696224),(1859,9003002017000365129817),(1860,842259452384034912),(1861,6826119564971933376608),(1863,62870046285209169762017416),(1864,4243174508307478405146),(1865,824242854582894622),(1866,837748703783444496),(1867,13872419971122982297655),(1869,851283145185796126),(1870,100060793151545),(1871,6715425585332478287929),(1872,810742502202245148),(1873,103915124400186),(1877,534845109737661303627906728072),(1878,103908144267292),(1883,1089973374069727248),(1884,102262836715584),(1885,134155184078957),(1886,1026919682966642856),(1887,8965941869824182845498),(1888,13872987473606244515896),(1889,837753101829955608),(1891,102258474082319),(1892,133053390217246),(1893,10551974491763392094230),(1894,119859250683934),(1896,133053390217307),(1897,10201341985),(1898,133055538217083),(1900,981886983549706264),(1901,1089990966792642584),(1902,981886985562972214),(1903,15435898944),(1904,463043377573595008880301309966),(1905,837753100084912186),(1908,284753715345052498618726211606),(1909,8965959893569615552647),(1912,4501442454831938265120),(1914,119310770569368),(1915,1022435325195247754),(1916,29319698108436786014584863),(1919,549496335452799032),(1922,119859250683982),(1924,549495785696985144),(1926,8043618117555973234715),(1927,8043618171433854951451),(1929,1089988770051088470),(1930,1040455771018895529),(1931,702640713217220636),(1932,9664077871),(1933,1089973374606598168),(1934,981886983012835344),(1935,15680196381248863199246),(1936,1026919682966651047),(1937,1540348726613663766),(1938,842273747645841542),(1939,6789226075724599992455),(1940,1040455771018879144),(1941,1094495670428688586),(1942,94905178115550791935975453),(1943,1035947773545898086),(1945,963869287847886937),(1946,8929061900173704495227),(1947,1035930177131929702),(1948,133053390217312),(1952,6936818042713121415302),(1953,196825936879714),(1954,102261091606586),(1955,1094492919233183891),(1956,986407080079843475),(1957,3800425631688658518041),(1960,837753100084658209),(1962,126458199072832),(1965,8929174493463661822102),(1968,6510223424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2554808 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd644aa8d5d11fd 0x253423f8a1d1012 0x238446388f917ae 0x1fc2be846111fa) (w 0xf1203fc7090272 0x71c40941399c56 0x6d60da8a130fea 0x71e56487f91581)) (q (w 0x33c446781d51131 0x136e2408b7c88c3 0x30ba33bcd450f95 0x1c2426d46938e62) (w 0x1d261168c6489b7 0x1db611781251591 0x2e4c034816303d9 0x71441d47d79b72))) (q (q (w 0x7c23fcc8ad116e 0xff44d3480982c6 0x58c0f6838a92e7 0x1a4e39886931352) (w 0x2192404c1671011 0x1f5a4c1c16702c6 0xafc612476d8eda 0x136e0e184da937b)) (q (w 0x33f23bec4d50ef9 0x284e1e082b5072a 0xe2c5a8863118ed 0x1a4e13786930e62) (w 0x287622f84531441 0x24b251cc34f1509 0x13845cf492d8b4a 0x70442944e189aa)))) (q (q (q (w 0x2a165b888c894b7 0x395a566c2711ded 0xb1c28b851d0e32 0x30944a987710586) (w 0x158421f85db19da 0x22bc45c88b110b2 0x22f445b881d039e 0x2b5e384807f0f82)) (q (w 0x1f0456b877d0afd 0x225c456834f0a92 0x17645674ad780fe 0xfdc2fd82491296) (w 0x22c42b087bd1aba 0x92603f88bb17ae 0x3b043dec30d0749 0x1c6449f83c115ef))) (q (q (w 0x1dc43b482c3058e 0x7142ed8ced184a 0x22e445888591076 0x5ec44b88ad069e) (w 0x2b5c1248561117a 0x74a56bc07f116e 0x27b471741d39aba 0x1abc38949ed8e12)) (q (w 0x264451c87128d5f 0x23a42ed889d1bda 0x2c362ed8a389603 0x1f7258dc10313d9) (w 0x2c020e5c8130396 0x85451c4b019d3a 0x264448389310e26 0x2c042b0834f1c92))))) (q (q (q (q (w 0x22a42ed89bc9663 0x26f65808b311146 0x26f2509ca130789 0x287403787050ac2) (w 0x1f042a4877d0afe 0x3912580c70915ae 0x176c2e387851406 0x2c044678899042a)) (q (w 0x17c403782570b4a 0x15fc2298a1d0bea 0x1f0456b86670efa 0x228a3bec7090a92) (w 0x2c344ff4b01988e 0x211c10a82bf0122 0x26f403749ff920e 0x109c3e8843d1442))) (q (q (w 0x2b5c1d7857d0ac2 0x26f638486670efa 0x2b0c0248afd0eed 0x1bc4ff8ed30a4e) (w 0x25b421e8bd71442 0x268458084270fa2 0x199c4de81b30d4e 0x1df456b83af0afa)) (q (w 0x1a4c0e944278e12 0x10f451041d39aba 0xebc2be87310cce 0x176c2d284c28d27) (w 0x8543338b8919da 0x74c467869300de 0x2b5c1d7857d0ac2 0x2f5c46488991186)))) (q (q (q (w 0x1c243be8427119a 0x2bf43e8885e83a7 0x3b4c2938ac30092 0x2f5c0e981b31342) (w 0x15f421388cd1192 0x74e3be8ad7075e 0x17c2213c7090f61 0x2fac2bf845308be)) (q (w 0x230c520884088bf 0xd6449d44c38e12 0x230c4028a3d057e 0x2e4c0348db88efb) (w 0x1bc1058c648f63 0xad415f85c71272 0x1dac612892314ae 0x22f467685db0eca))) (q (q (w 0x1f0402f85a5039e 0x158440e845f116e 0x1fc45688b103a6 0x176c4a9406f8e12) (w 0x141c3ff8f5106b2 0x17c45e82a91586 0x15f45eb88b70492 0x22ec0e9856100de)) (q (w 0x1be384807f115a 0x271203fc9271119 0x1ec415f8091072a 0x17c18588c9108e) (w 0x1df40e380fd024a 0x1c245198f470a5e 0xd840058ac08493 0x9240908e811b36)))))) (q (q (q (q (q (w 0x15fc1ee8a1d0e0a 0xbd42b085490f82 0x74c0378a8f09c2 0x26e46f1884c8493) (w 0x2dc4d08cdb1e32 0x2e0c01580310a0e 0x95c5198ac9038e 0x6240c881251b7a)) (q (w 0x2e4c3eb8db90296 0x9241d786930eda 0x1c240e9806f151e 0x6264bb81ca80df) (w 0x7b20c8c7091a05 0x71e1a18ce50246 0x6ba0d5c7090355 0x1c2427741af8e12))) (q (q (w 0x74e38485a28397 0x6b2124c7090b3d 0x1c240d841ad8e12 0xc2e384854a8363) (w 0x16821eec7090a8d 0x1c242ce445f8e12 0x13be38484f289c3 0x13c2279c70909e9)) (q (w 0x1c242a644f18e12 0x151e38489a489eb 0x11c2237c70908dd 0x1c2423644718e12) (w 0x11ce384847288db 0x29422a4c7091389 0x1c24525454b8e12 0x15f63848a408a9b)))) (q (q (q (w 0x277a2bfc70915d9 0x1c24582459d8e12 0x168638489548b3f 0x25922d1c709169d) (w 0x1c244ed46938e12 0x1df638487ce8edb 0x1f4a3e0c7091325 0x1c2460447cf8e12)) (q (w 0x1f4e3848bd08fa3 0x2d2a3ebc70917f9 0x1c245d049398e12 0x25563848bdc92a7) (w 0x223a4b2c70917f5 0x1c243fd488f8e12 0x25b63848bb88ff7 0xfca4bbc709176d))) (q (q (w 0x1c244b443f38e12 0x264e3848b3e92d3 0x255a4d2c70916f1 0x1c2469249578e12) (w 0x271638489ce937b 0x274a4dbc709136d 0x1c2461349cf8e12 0x276e3848b4893a7)) (q (w 0x24d24efc7091701 0x1c2465a49358e12 0x28f63848e3693ff 0x3822500c7091401) (w 0x1c2470f4a418e12 0x29463848be69497 0x2ce2396c7090e59 0x1c246a14ad78e12))))) (q (q (q (q (w 0x14de384853695db 0x221a582c7091d09 0x1c2471a48878e12 0x2cc63848e90961b) (w 0x26e2599c7091b21 0x1c2478449b98e12 0x265638489949673 0x3bfa570c70915c1)) (q (w 0x1c247914b3b8e12 0x2cfe3848c32967b 0x3bc202fc70900bd 0x1c246114b498e12) (w 0x2d363848b589697 0x2cb24f9c70913e5 0x1c247174b2d8e12 0x7bc01782b28e13))) (q (q (w 0x371a5a7c2f3066e 0xabc5194b53805e 0x2d7e5aa878496b3 0x20e25b0c75109dd) (w 0x1bda083cdf5020e 0xac451946f7842a 0x2dde08d8c1296db 0x8d24f8c9f109e5)) (q (w 0x2040d74b798062 0x201e017880696f7 0x11c25bec47f1211 0x147c3934b7f975e) (w 0x27340e945198a32 0x11c41058dcc8a3f 0x2e0e6318a329703 0x22341e08345056a)))) (q (q (q (w 0xb2c6bb4b998786 0x2eae6e684709743 0x7c25d7c9270359 0x35d40738d9f1b62) (w 0x23aa5d8c3431eb6 0x2442384bb788fe 0x11dc2b2845e9773 0x2f1e228848c9787)) (q (w 0x6825e7ca2d1855 0x36c0cf4bd197ae 0x2f9e0a881ac97bb 0x74a5f6c24b1afd) (w 0x7144274bfb9396 0x301e62181ae97fb 0x4a6003800d0251 0x302635d876503a5))) (q (q (w 0x29aa608c70908fe 0xa72068c4c501a2 0x3145354c138476 0x1abc09744cf899e) (w 0x8ec53646af9322 0xa7c06480550042 0x280c0d781ad0542 0x1a1a536c3091302)) (q (w 0xa7c064802100aa 0x253c38481ad0542 0x117a60fc0910d76 0x1f2464d4c21944e) (w 0x304c2e147c98012 0xf1453683c29827 0x3140d54a6d8e32 0x3982062c0ff025e))))))) (q (q (q (q (q (q (w 0xefa07fc7191406 0x1a140fa8347072e 0x834109825904b6 0x1c6450182a1053e) (w 0x1f044e584e0841b 0x1a3c3e04c238a1e 0x2342617c1b1184f 0x24840604bfd97fa)) (q (w 0x5740674c338282 0x30e622d85f4986b 0x35ca620c34f1155 0x2ff44844c43801a) (w 0x2b9428288f697fb 0x244a622c0fd17fa 0x23dc01d8aef045a 0x3114408894d007a))) (q (q (w 0x3f41f18981144a 0x258c58787710eca 0x11fc03d8a3303a6 0x1fc44848c791df2) (w 0x1e3c42788eb0e7a 0x1aac0b284290296 0x141c5fe89111526 0x311626983db07ae)) (q (w 0x2cd44c6835f19e9 0x6ac3a680fd1156 0x2edc0e94c479222 0x2ff435d876518cb) (w 0x139c623852a98db 0xff46c58c1a988f 0x311c47b850511d6 0x1e3c63681ab01fa)))) (q (q (q (w 0x141c5fe814b02c6 0x3f45144c479212 0x23ac23f8c110122 0x9bc0ed88950a56) (w 0x67c0cd838f00ee 0xf6c2838bfd188e 0x19cc30085fb09be 0x311476a83af1212)) (q (w 0x137e42784d309ba 0x19ca227c44f0ce5 0x311610186010c92 0x2f84623c47f0a3d) (w 0x24444a688111212 0x2af46714c6d8a0e 0x27d44898a351156 0x1dc43b283eb1302))) (q (q (w 0x11fc51981d3161e 0xf8420b84211df2 0x244476a843511d6 0x2af6214850717fa) (w 0x12ec63ac0e70719 0x32161d78d5902d6 0x2af464285290879 0x242447b884f09be)) (q (w 0x32164c081ae957b 0x3b5421a8c6d11d5 0x2242636c395075e 0x18ec48986730bd2) (w 0x23ac23f89570b42 0x105c40883590a0e 0x137c48883e1129a 0x2af44688c6d1212))))) (q (q (q (q (w 0x12244ab4c8997fa 0x76c45587f1069e 0x2fa418e81a11b36 0x19cc227863b0c92) (w 0xf5422a84570a5e 0x24244688c6d1912 0x2af426f850717fa 0x1c5c4e58c6488ab)) (q (w 0x253440883591322 0xe3255ec5071222 0x24225f4c5ff089e 0x244536879b16ae) (w 0xe3422785fb11d6 0x2ff443d88dd121e 0x31a444a88d1057e 0xf1472683c298db))) (q (q (w 0x1aec4f0870f0542 0x2440d689b90d7e 0x269c2d64c89857e 0x23ac6448a3318ee) (w 0x24441f084170842 0xd9c5fe887b121e 0x1412646cc6d0296 0x14a429783fd1682)) (q (w 0x17fc2fa85f10b5a 0x12f43c78c8d07aa 0x213c1d78c6d02c6 0x137c22a8dad02f6) (w 0x2af44844c6d91a2 0x31161d98c44957b 0x9d455e85ff0be9 0x25cc4894abd912a)))) (q (q (q (w 0xd64475847f0b42 0x253421088111212 0x179a646c91107c2 0xf54339864903fe) (w 0x4fc4a44c938bfe 0x33d4232825304aa 0xec40c3818d031e 0x16b411685d51926)) (q (w 0x2af464685ff1612 0x13dc3c788d1188a 0x31c4080855b09f2 0x11546368ed50aae) (w 0x3b5222acbfd09be 0x115426fcd470bee 0xc3c2428b6688ab 0x74c12485e1099a))) (q (q (w 0x24fc4e586570caa 0x264435787130e2e 0x2c241f0430f86b2 0x24445068557094a) (w 0x19cc60f8a748d5f 0x102c2fd84450e4e 0x2ee4237860d0c16 0x1d0426084d716fa)) (q (w 0x2ff40488a6d0f36 0x243c46e887b057e 0x15142ad89008817 0x17d412b89b90296) (w 0x13062fd842917fa 0x9f40648e4b1229 0x1a3c14f81ad00b2 0x1f3c3e0802313c2)))))) (q (q (q (q (q (w 0x237422284c10f1a 0x1cda222cbfd10f6 0xa7c0d6854506ee 0x280c4c08d41183e) (w 0x1114305879b0f22 0x11c45fe887b11ba 0x289c238444588de 0x3aea260c47f03a6)) (q (w 0x295c1e18b57072a 0x74c3b8876b0e32 0xd02513c47f057e 0x9bc10e833b169e) (w 0x33d46cf8d3294eb 0x2fec3cc4abd9222 0x31b661488c697f7 0x11ca646c2f31b75))) (q (q (w 0x36241594a05940a 0x9b419b8d9f0556 0x327623f88c89927 0x217a654c5ad18ed) (w 0xbc4c34cab824a 0x8a417981ea995f 0x232265ac341067a 0x25c458e45118a22)) (q (w 0x32e64be846e92e3 0x332632c8499084d 0x6c2669c35f0679 0x1d445c34cf393e2) (w 0x57c0a98eac99fb 0x340e24c84f49a03 0x344e3a089810359 0x3496007800b1b19)))) (q (q (q (w 0x2f760b28bdd0ab1 0x217a4afce2b12bd 0x3d545034d2981ba 0x34ce4c38a32940f) (w 0x6b2689cd1308dd 0x6f44644d438296 0x35040524d639da6 0x359624c84f2814b)) (q (w 0x232445b87c71051 0x17c42288b889ad3 0x35ce2b0845e9adb 0x2f22494c1bd1251) (w 0x295c3e74d77857e 0x35ee1328de89af3 0x13c26c1ce9d1185 0x268a6c4c515020a))) (q (q (w 0x268e3e780a514ae 0x110c2188ad904b9 0x272427a827b00b2 0x1a443ae838106fa) (w 0x57c31487a30f42 0x1e8e1328e288f43 0x13ca4e4c1bd15c9 0x13b42394ad98ea2)) (q (w 0x1df2276c73f0362 0x2440d84cb39966 0x6c423584f29b1b 0x2e942314d9189ea) (w 0x62c0178140974b 0x62e01e80c1017e 0x74a49ec93d0359 0x1d9432b83c50c0a))))) (q (q (q (q (w 0x1af435d893f0e1e 0x366607781989b2b 0xb3a6d8c0351b69 0x182a6ddc1ff0406) (w 0x288a5fdc47f17f6 0xa4c5114dc7852a 0x26440488c509b97 0x1ec5d54c51857e)) (q (w 0x88464082b3049e 0xabc5bc82aa9b9b 0x374607382fc96f3 0x284a6eac48908bd) (w 0x11fc0e94a1384de 0x17fc21a8a209bc3 0x37ce6da82d09bc7 0x36aa6fac73f0f81))) (q (q (w 0x38260d681af021e 0x233a4cbc997118d 0x19644634e0d963a 0x14343934e0f91a2) (w 0x2a244544e178a12 0x11f423c87269513 0x2d865b087c09c3f 0x1f5c39a4e2587d6)) (q (w 0x72c1e884950fa2 0x197451289f51b0a 0xfac0e989690eca 0x1240588bd0892b) (w 0x74c34c876a8163 0x1d0c0e54699814e 0x155c6ab85588fa3 0x355e0dc87c697a3)))) (q (q (q (w 0x38a61a0822900bd 0x10a42fc4e2f994a 0xacc04b82d09c6b 0x18c5a74e378a36) (w 0x15225a7c3370566 0x27ec4634e39872a 0x13bc731884493f7 0xd3c4564e4b970e)) (q (w 0x22d44fd89969c9b 0x27ee0898898932f 0x24e25aacb5508c5 0xafc14e4e4f85ba) (w 0x395e1cb8bde853b 0x6b272ec4351775 0xd1c1a58399177a 0x29449a8981021e))) (q (q (w 0x1a025dec4630a96 0x6a44a0837d072e 0x168c36c8e189cbf 0x1a4416d8e5f12a6) (w 0x21c0468e1988c6 0xf145de83990696 0x2ef66a0870f0786 0x8f419583690781)) (q (w 0xdcc53b4e5f8472 0x2ebc1e14e619372 0x244730837106ee 0xdc403f4baf857e) (w 0x398615f8e61035a 0x302a65cccb90c15 0x2b4c1f04c0b88a2 0x244a25bc4b71222)))))))) (q (q (q (q (q (q (q (w 0xfac03d8c5798ae 0x34b463c8e6387c6 0x2344205850f112a 0x123c5fe88eb08fe) (w 0x2eec256878f0852 0x102e4888bd71212 0x3b5425f83af18e9 0x2eec21d840a897f)) (q (w 0x244447b84b7097e 0x244c5b78b028817 0x2e342f582fd01fa 0xe344848359061e) (w 0xfec67a878f071e 0x3cc46886011022 0x139433980f701f2 0x31a444a890f11ba))) (q (q (w 0x14dc40840f3875e 0x9a403b884f03b6 0x66c0cf838f1212 0xf6c07984e3075e) (w 0x3cc5f483e081e7 0x240476a83af09be 0x2f5c22a8bfd0ab2 0x398c44a40f39222)) (q (w 0x3cc205884e861f 0x15e46a340f391ee 0x2b7a1fdc5f71daa 0x23dc5ad8a3101fa) (w 0x102e5fe8aa9045e 0x23dc5ad811315bd 0xacc5d78894896f 0x25bc1fe8c8f11d6)))) (q (q (q (w 0x16b420588ab096e 0x22fc5fe85f911a2 0x31c43c7855b0296 0x12fe76a8557091e) (w 0x12fa271c4b71155 0x3b542bc884f08aa 0x2ff420584e2897f 0x52c76a857908aa)) (q (w 0x22ac07e8d4a8817 0x2eb45ad84b715be 0x2ff447b840b0b5a 0x1e3c2ad814b109e) (w 0x15e42ab848f18e2 0x14844da440b9daa 0xac4408895f056a 0xaa45618c8f1b16))) (q (q (w 0x244c48884ab12de 0x1abc2f885fb07f2 0x1e3c22a85ad1612 0x1294622827518e2) (w 0x3b542bc85570816 0x2df45e444ab897e 0x257c2ec82b511d6 0x25cc33b811f11a2)) (q (w 0x9d425587cb1552 0x12fc20584a5188a 0x2ff463885570f1e 0x102e76a857908aa) (w 0x15e422a855516a1 0x168462b88948957 0x23444af8909175e 0x2b544088b7d109e))))) (q (q (q (q (w 0x2c1c1fc896f0552 0x2ff448884ab0d56 0x10d42bc8455117e 0xaa676a840b11d6) (w 0x1e3c0b284b10d55 0x2ec2154ced50552 0x22ac44a822b133e 0x13c44278113175e)) (q (w 0xf8c1f589f51226 0x2d6c0e98d2d0eca 0x22fc48888d11212 0x384004848f11ee) (w 0x10a45fe8b7d01ce 0xf5c25d840b11d6 0x3b5435582a901e6 0x11560ed8d5081e7))) (q (q (w 0x344c5d7830f161d 0x2df4468890916b6 0x23ac21488bf17fa 0x594427878f11ee) (w 0x102c15480f30296 0xb3405b40f39daa 0x3b8c1ac89568553 0x3224519430f9e36)) (q (w 0x191c07c8e868817 0xb344568f3512b2 0x2444e58eb71466 0x182c65c87990102) (w 0x2a4c21488b108fe 0xad445d8ed50af2 0x50207cc6010bf6 0x3f46fd81db007a)))) (q (q (q (w 0x7144bb8adf1d6e 0x13647898b5b115a 0x3e424784d3094a 0x3b440a589d71d92) (w 0x3e62fd82b51daa 0x67c0cd80b500ed 0x180407c86ab09b2 0x3cc32d8ed50af2)) (q (w 0x269c45e40b587b6 0x17642ed8a3307c6 0x269477c80f9961e 0x2d447648b5b038a) (w 0x22c44eb842908fe 0x137445685591526 0x2d4339863b09ae 0x22ec76a85791da2))) (q (q (w 0x2d679c80f30cb6 0x7fc2d685e712e5 0x17d432482751612 0x10d433989d70202) (w 0x31141f085ff15a6 0x3e2255c8bb0af2 0x2d6c0e289a51912 0x10a423f8b511d92)) (q (w 0x2a4c458814b13ae 0x135c26e88ad0ab2 0x5ec3398f390c76 0x22ec76a85791da2) (w 0x102a07cc8591172 0x22e42f688b11766 0x2eb2205c14b10b2 0x28c4114822f0b5a)))))) (q (q (q (q (q (w 0x2b7c07e8113112e 0x123c2528f1316b6 0x3b240e2840b0aae 0x5ec0a589d702ca) (w 0x12de79c8ed51da2 0x2a47648ef916b1 0x66c45880770366 0x10a42f68b5b033e)) (q (w 0x1aac2ad84a509b2 0x180479c88ad096e 0x12ac1ed80b501f2 0x196c76a85791da2) (w 0x10c0a040a981e6 0x2e7456f8f1b01fa 0x3c4c5ad8f39038a 0x3b5424784d3094a))) (q (q (w 0x12342a88c788087 0xf6c3d98eb7007e 0x2d6a01fc1c51162 0x10a401f850716a2) (w 0x3ce476a88bb1526 0x61c0c78ec90086 0x3b440a589d7031a 0x183201fcea3138e)) (q (w 0x1ed45198a57057e 0x17641278e970556 0x267c2ea85ef112e 0xfac45e822712f2) (w 0x22c423f8d2d07c6 0x2d6c42d82ff1e72 0x129425684291e26 0xfc355855b091e)))) (q (q (q (w 0xec445d8ed50af2 0x196c0548ea3138e 0x47c09f403f81e6 0x175478d825504a6) (w 0x225c2d6892907fa 0x9d4672821f1612 0x4042fa8ec905fe 0x275c0b2818d030e)) (q (w 0x17fc56984350296 0x271c751803f07c2 0x2a41ca83b10766 0x22ec76a85791da2) (w 0x17d201fc0f30cb6 0x339428282750aaa 0x3c6c4948897024a 0x22ec76a8ac307f2))) (q (q (w 0xaa2021c14b07aa 0x31e45198eb700f6 0x22e45ad8c890e7a 0x2a679c81c510b2) (w 0x22c205ac1411e35 0x10c08084290152 0x1140a583d71daa 0x61c0c782ff1d92)) (q (w 0x3b440bd89d702ca 0x15e401f83d7188a 0x271c1d883951daa 0x10e079865b1d46) (w 0x2d2022c929112d 0x65420e8c3f1252 0x2dc0c982b1112e 0x12c166807b1c66))))) (q (q (q (q (w 0x11fc5198eb71a26 0x3ce40e28c890e7a 0xf5442c88b902f6 0x271c1ca803f07ae) (w 0x22c421486ab1d46 0x3b542bc80430ab6 0x112025c0f30cb6 0x76c03d8f1b1c66)) (q (w 0x11fc5198eb71a26 0x5ec79c8c890e7a 0x12c0d988591172 0x10a475189c7072a) (w 0x15e4021855b1162 0x116079865b1daa 0x3b8c5f089cd12b1 0x2b0c25d404b9e36))) (q (q (w 0xf5c1ea88bb10b6 0x386c5ad8c788153 0x12c05480c30962 0x11479c847f038a) (w 0x21644578ed102f6 0x1aac4e38395007e 0x10c2ad88b10852 0x3cc32d8ed50af2)) (q (w 0x11fc18740439d92 0x66c03b88b103b6 0x11676481c5033e 0x3b8c1ac8f4512ad) (w 0x3b540b280a91e36 0x2d6c07e8962816b 0xc3c0ed8ac3027e 0x11fc39e8eb70082)))) (q (q (q (w 0x2d42ab88b10852 0x714022814b13ae 0x192418e83211d92 0x19cc79c863b115a) (w 0x196c45d8ed10086 0xf5c62283d501e6 0x10e76a8579007e 0x2f740cd81db00ed)) (q (w 0x15e435580a901b6 0xad45fd404587aa 0x4045ad840b1162 0x1144eb81651586) (w 0x5ec79c88ad038a 0x31141ea88bb1da2 0x3b542bc803f07ae 0x3cc32d80430bf6))) (q (q (w 0x1de1ea8ac2808b 0x11602186690089 0x12c53884470ad9 0x22e47688ee312da) (w 0x1c4c49f865b115e 0x3c6c0de83590782 0x1c6416183c48097 0x178c31f8771074a)) (q (w 0x11fc60d830f03a6 0x3c6c1ac88591172 0x12c458865b1dc6 0x11479c88ad038a) (w 0x17ec01f840502f6 0x3b24079865b0086 0x33d432c8cd4807f 0x117c29c846e8087))))))) (q (q (q (q (q (q (w 0x12e12b89ce808b 0xafc6768a6d0ee1 0x151461540a98122 0x1d944c08a25035a) (w 0x10dc0488ced0ee2 0xd34081857c816b 0x3e628a8f4a81e7 0x24453687410889)) (q (w 0x2ff448788dd10f6 0xabc1218986830f 0x2edc2c2418f84de 0x24046c783af1062) (w 0x2c420c9ced51212 0x20c41d783fb14ea 0xb343f884890b0a 0x24244808cf51a22))) (q (q (w 0x2cda0caced504de 0xe3c1c5844f0f5a 0x6541d6829318be 0x64e76a826f0326) (w 0x52c15a834f1279 0x2af41c78d8f1156 0x64c0ff82030752 0x24240e28ed504de)) (q (w 0xd3c56e89ac8327 0xe2c45582d3032b 0x71410183a9157a 0xabc15a818f1212) (w 0x1ec4c3820b04de 0x345210fced50326 0x87c6928d1b1b66 0x24440c9807b031e)))) (q (q (q (w 0x64e4278ed504de 0x10da10fcb7d086d 0x64c51982bf030e 0x2c7a0c9c21f109e) (w 0x24421b421f823a 0x64e0c98e0e84eb 0x160205ac0b51aa9 0xaa66348a210f5a)) (q (w 0x199c15480b51465 0x24244808ed50cd6 0x2d65fe81930ac2 0x64e05a86590dcd) (w 0xb3404b8c811951 0x21b2154c18f04de 0x373415280631be6 0x16b46c78c691906))) (q (q (w 0x28842fc86010cd2 0x151c5128c2b0852 0x64c707826f08fe 0x2d432c88f91daa) (w 0x10a187c43700f6 0x10e76a83a9075a 0x6544508b4f1c5d 0x31a41c582d30666)) (q (w 0x63c4c3820b0086 0x64c707826f061e 0x2d432c88f91daa 0x1fac1548042861f) (w 0xc3c15a82c91b1e 0x2d432c8ed51c1e 0xaa60718e468087 0xe2c0a582571371))))) (q (q (q (q (w 0x11e4219430f9dc2 0x102e0338d6687f7 0x6b220ec163032d 0xc3c0a5839500fe) (w 0x182a03fc2bf1dc2 0x11bc21485f50bf6 0xd841af8cd4861f 0x12ae23f85a0888b)) (q (w 0x29b43a0879b061d 0x235c47d809108fe 0x28cc05a865910d6 0xc3e7078d550086) (w 0xfec256c09108e5 0xd361a6832e87f7 0x10c5198709086d 0x1bec34786e71aaa))) (q (q (w 0x10c5198215065e 0x19644508e0f069e 0x112471e44b7816a 0x21d45e4851d0a2e) (w 0x23e415f8b8d0f52 0xd3c43588d711f6 0x12dc37385db042a 0x383c6aa80431466)) (q (w 0x12de05a86591142 0x2d432c876311f1 0x1754105829c897f 0x14744c585d904fa) (w 0x2564305860d0992 0x295c4e584bf08be 0x1c3c38a8717129e 0x23e44ec834f1322)))) (q (q (q (w 0x355405a865911ae 0x10c5198e0f057e 0x196445084b711fe 0x11fc47c44b7816a) (w 0x24453687411772 0x355443588d711f6 0x28cc15f84b707c6 0x196470781930086)) (q (w 0x28ca0c9c437016a 0x12de6aa804304ea 0x1dc425fc4bf12b1 0x21ac46b88fb14da) (w 0x28cc70782bf1aaa 0x23e428789d90086 0x28cc13a80b50cb2 0x12fa13acd550086))) (q (q (w 0x14841e287171396 0x383c15f8d5506b2 0x23e44ec80431466 0x19ca25fc0b50cb2) (w 0xc3c2fd85610706 0x2a5c21b8b570152 0x1fc53682e70f36 0x12fc76d8121096e)) (q (w 0xafc4ec827511da 0x3554707819311f2 0x235c43580431466 0x3b5405a865911f6) (w 0x2d62148b8e8087 0x64e15a82bf16d9 0x9d63c287b91249 0xc3e08989f11535)))))) (q (q (q (q (q (w 0x3b4c4058d63108d 0x15fc6b084f0886f 0x359225bc76d13de 0x115c5ae44bf87d6) (w 0x234463688c489c7 0x14de2288c3889cb 0x12b22a8c2bf1079 0x21322c0c709145a)) (q (w 0x1e2c48245eb8122 0x191e7138d868bef 0x268220fc41f178d 0x2c4a33bc1b3016e) (w 0xafc05246af8296 0x1e2e13785f28ec7 0x334a3d4c95d035d 0x33b445847ad85d6))) (q (q (w 0x1636613858c91db 0x1a52480c65d11f1 0xb2c51949258b56 0x255e24184709253) (w 0x25661228a691bd1 0xd0a4aec14b0331 0xbd45528aa112b2 0x3945c98acb0512)) (q (w 0xdc564496d973e 0xc477549738072 0x267c07c88e892ef 0x2e4c53482891bd6) (w 0x1aec4e4814b1596 0x261c51989910e1e 0x201446f8841037a 0xbd4564811d024a)))) (q (q (q (w 0x25dc6de834512e6 0x24b414e40f99186 0x343c18e82571616 0x24b45478dea925b) (w 0x36f446188e90bb6 0x8a451982230416 0x238a07cc0f9045e 0x2c2a496c0f900be)) (q (w 0x99c6e349738b56 0x371c3ea49b58f62 0x25cc18e8da304d2 0x239c07c8245125a) (w 0x32341448d968fab 0x24b44da8864925b 0xbd43ea833d01f2 0xc7c7a089c0925b))) (q (q (w 0xcf407c892d1bd6 0x25cc11282f50faa 0xf0c3308a32863f 0x6ac35d870f111a) (w 0x260c41188410372 0xbd464683930296 0x278a330c0fd1186 0x2102496c1b314be)) (q (w 0x24b4432897f0fee 0x1f0c59182bf02e6 0x198412b826f1466 0x82c46180f9072a) (w 0xc7c17a87d5067a 0x28646cb886482e7 0x1f5419e8173063f 0x279a0b9c0f905ea))))) (q (q (q (q (w 0x18ec46f81bd0a2a 0x21944b681231082 0xc7c1ca88c311ce 0xd84402827305ea) (w 0xc6433082891bd6 0x21441a2831f072a 0x3e417a81731592 0x25646ce8a1481f3)) (q (w 0x91417a8acb0512 0x365c0f641738632 0x5cc5c942899b72 0x5ce17a833d0686) (w 0x376218fc9431321 0x80c68a4387870e 0x1f0e0b7878e8cc3 0x1fa3eac50f12b5))) (q (q (w 0x5b43e147f78122 0x24b665e89908f87 0x74a4a1c50f0491 0x24453649598a1e) (w 0xf5c2528c8a92db 0x2ec01e81dc92e7 0x2be442940bb817a 0x22bc35a48538592)) (q (w 0x13c00b817d10b2 0x314098812f06e6 0x260435983c1035e 0x2b7c27887530e32) (w 0x1c120bec105037a 0x2f1423949b58d56 0x1d4c4c081b09383 0x27261d78b94938f)))) (q (q (q (w 0x207c41e81b70fc9 0x4b46b141898312 0x27361af8aea836f 0xa22433c00910cd) (w 0x6f407942898f62 0x6f61ef897281e7 0x222a1efc1c313a9 0x76c0c5488b83ca)) (q (w 0x25ce1c48b4e8317 0x392a068c3cb01a1 0xf2c3ec49cf89ce 0x214e24188528fb3) (w 0xaba054c1c50151 0xf6403b49d584de 0x275e0b78bfe80ef 0x214a3e4c1230f91))) (q (q (w 0x108419f41c18382 0x10862838de0867f 0x28ca095c0d50255 0x13345b348538122) (w 0x9240e98407088e 0x24fc4e581cb0caa 0x1c3c389871713ea 0x14540be49d98a1e)) (q (w 0xeb41d48d9c82fb 0x27c65e781ae93c7 0x211a50aca911071 0x1f7c2374a699bc2) (w 0x227e15a889e8fbf 0x3c3253acd950355 0x35043b24a919be2 0x31dc543818e952f))))))))) (q (q (q (q (q (q (q (q (w 0x6cc0cd81b49543 0x5d402e81a0954b 0xd643ff405d82f2 0x31cc1278c8082eb) (w 0x23840af88b0957b 0x9945bc4ac39082 0x12cc17c863895bb 0x2be61218b6895d7)) (q (w 0x26a581c06302f1 0x290a58fc009001a 0x33a591c1c30902 0x6743824b378606) (w 0xb244d14b4f8366 0x2da64988c3c96bb 0x16325b6ce4d112d 0xd642d0458d8cba))) (q (q (w 0x233c25588008b43 0x6b25bcc8c91186 0x1fbc4264b8f8d1e 0x336c78c89b88fdf) (w 0x20f416487dc9373 0x2e5660481ac9727 0x208a50dc11b1435 0x1d44a64b9d88fe)) (q (w 0x2ec64a68afc973f 0x14f45e2c5391a25 0x1f942c588ac979f 0x21422c5c8c71186) (w 0x87610e8a1f0496 0x23a44028e311e95 0x12ae1a984aa943f 0x66a074c11b01d1)))) (q (q (q (w 0xfac0e5405d80ba 0x2fa61a78a9897bb 0x2fee2ad8ccb0abd 0x28fa5ffc05f1191) (w 0x13ca3bfc4710efe 0x282a4f5c33113d6 0x16b43148c0985a6 0x213261cc60f0b4a)) (q (w 0x22aa61ec8a90226 0x3cd2622c8970cb6 0x315e1038201040a 0x10c2bc84df007d) (w 0x22b432d88d0807f 0x23f432e88ba89bf 0x3740f8863891fb 0x10ec2808559192a))) (q (q (w 0x31b679584af16a2 0x11b422183c9111d 0x2d7e5af85c698eb 0xf024b8c9710e9d) (w 0x34bc61e49d993b2 0x35c427881cb19c6 0x35344744c898396 0x2f72646c60b08fe)) (q (w 0x38da508cde11422 0x28e43c94ca984e2 0x2c00886ca997b 0x17a42ab46cb801e) (w 0x18e2665c6450c66 0x16ec66587c51b3a 0x26cc58e4ccb8c02 0xd643fa49b39a9a))))) (q (q (q (q (w 0x334e1a28d9b0feb 0x33565a88dcf0a01 0xadc12c83991861 0x2b066de8ac0856f) (w 0x141c2878da90049 0xb2c1668cf89863 0x34be1d781b49a2b 0x3641c18d11027d)) (q (w 0x34ec08b8c4901be 0x345402389d50132 0x34546c788470366 0x107208bc43703fe) (w 0x36c409f438381de 0x26646418d0f0eea 0x212c0588367052e 0x363c07a8e9b0e62))) (q (q (w 0xf45cb40b19d36 0x33e413087750132 0x3a6c39880b11a2a 0x6cc21b81170e0a) (w 0x45e2ed8de68163 0x10761f581130f01 0x11ca398cc2d119d 0x5024ccc7cf13a2)) (q (w 0xe2a18dc1470636 0x2072154c38f0552 0x3c3a5cbc1531bf2 0xe6c4614c2d9be2) (w 0x1a3c2764cf99046 0x17541f18bb889db 0x38c06c81989a1f 0x39c44504d1585fe)))) (q (q (q (w 0xf8c61d8f549a77 0x35560c78a329aa3 0x6c21f7cd7107dd 0x27bc3e784f30a86) (w 0x1d0439d89d11302 0x35961ac881e9ac7 0x5560aa839b0e59 0x1fca695c0091a55)) (q (w 0x6040534d659aca 0x122434d89cb1baa 0x6065b78d74814f 0x1a6e25385250a01) (w 0xfdc6ae8c8f0ecd 0x143c4b44c8f8b56 0x20478f86be9acf 0x22b2240cb7b0902))) (q (q (w 0xcbc6ee807b1c02 0x40c4c086fd1376 0x368e7b081d29b0f 0x22642908d870ee2) (w 0x361e40081b712be 0x368a6d8c411099d 0x2a5a6d1c1b70a42 0x29cc5388bd3190e)) (q (w 0x24fc4dd80c5065a 0x1da44c086b30dfa 0x361c5198da30ee2 0x217446081b70206) (w 0x257c44c88010a42 0x46c08f885e818b 0x361e7b0845e952f 0x368e6158a250eca)))))) (q (q (q (q (q (w 0x388a685cd0b1331 0x9e40ae8c5902be 0x36ce0ea8a01185e 0xe441698f5513d5) (w 0x44c0a585431a02 0x27ae46289771132 0x1a0c36d800304bd 0xc0c11e82790d02)) (q (w 0x2784198832f0542 0x6c435e86bf0d16 0x183c03d825713d6 0x44c32e885d1196) (w 0x226410a88c5107a 0xcc68488cf12ee 0xc0c61a40038062 0x1a2c347832f0362))) (q (q (w 0xa8c37b86e50dd2 0x22640898003042a 0x1ec37f865d12ee 0x20f400a88c10c1e) (w 0x342446788c5118e 0x3afa001c0310066 0x36cc0d8889902be 0x118c4c0885d1182)) (q (w 0x83c13f89aa8def 0xdfc151829f0702 0x11ec2cd87d0841f 0x3d546858cdd0856) (w 0x83c12d88c91186 0x2b24456815f0b1a 0x1bdc089810b1132 0x280c348873f0ea2)))) (q (q (q (w 0x28cc00184630f82 0x2174465860f00f6 0x231c41e802f002a 0xcc68488cf118a) (w 0x25dc4fd40038062 0x1f940e1858b0902 0xc04c88c91186 0xcc68488cf118a)) (q (w 0x3122001c83d0062 0x57c4568c770c62 0x1f9446187b30296 0x231c41e80070132) (w 0xbc2818507179a 0x70e01988c90006 0x231c0a983af103d 0x10dc5cf8b4e841f))) (q (q (w 0x257c5bc437f919a 0x233403a8ad50703 0x342400181c3013a 0xe02240c0310066) (w 0xdfc240819d03b6 0x52c0a9881f041e 0xbc28188c7107a 0xc03781c3013a)) (q (w 0xc40198d0912ee 0x83e7b08b9482a7 0x140c283883d00f6 0xcc00188c9005e) (w 0xad4675415382a6 0x176c6b686eb0703 0x17fc3398f610c56 0x1d446488cf075e))))) (q (q (q (q (w 0x54c3828437129a 0x1ec4bb8899042a 0x20f44678027119a 0x34245e6802f0a06) (w 0x27451980310066 0x54e001806f0386 0x13d423883e715e1 0x1d6439f85990ac6)) (q (w 0x1f0437b84270196 0xdfc1ca89db0efa 0x233c42e88cb0e0a 0x83c41e815f1192) (w 0x22b437f8e6f02be 0x230c04e806f02a6 0x231c41e801500f6 0x123c01785030a0e))) (q (q (w 0x34244648003179a 0x70c51980310066 0x141c4ee88c48007 0x1afc4e88b9519ba) (w 0x12bc5e64153835a 0x1ec7b081528387 0xc46188cf107a 0x54e01880331a12)) (q (w 0x385c2198a0517b9 0x143c5ee420f8e6a 0x11dc66e873b13de 0x22b4629815b041e) (w 0x232c18788991592 0x922107c85d1182 0x26043b281af09d2 0x15842398741144a)))) (q (q (q (w 0x123c2af85590852 0x1ec0a9814b041e 0x14c441e802f002a 0x3d5446188cf118a) (w 0xcc68480030386 0x6c20a9c8c90062 0x1d3c4c089d11382 0x3372107c4ef0ea6)) (q (w 0x1d3c4e8837f9ec2 0x230c46488c507cf 0x1f545b28b1c8903 0x10a427687b70f06) (w 0x12045ee848f0aae 0x2314283820f0346 0x3d5446188c9119e 0x1edc31d870a8903))) (q (q (w 0x10a466584ed0ce6 0x15642ab8b6b031a 0x44c0d1848f1132 0x6cc287820f17ba) (w 0x1c1446488cf118a 0xd140a08f551186 0x20f44d08481028e 0xc0e184370366)) (q (w 0xc401380331a12 0xf9c0a9807b005e 0x230c46488cf118a 0xcc68480030386) (w 0x1c142bc807b0062 0x217a017c00302a6 0x31220a9c06302ca 0x54c355420f9352))))))) (q (q (q (q (q (q (w 0xe0415043e7805e 0x28cc66e821508ea 0x25c0248a0313a2 0x268421b87530e9e) (w 0x1ec089830f09e6 0x17c44c405b80b6 0xbc4618f5500b6 0x23242df84e7107a)) (q (w 0x12d442f80671776 0x23340a983e7091e 0x110466e405b805e 0x173435f843313a2) (w 0x1cd4382815117ce 0x33cc08581110d0e 0x14c442e88c102a2 0xc3a0a9c81f107a))) (q (q (w 0x22b456588990e0a 0x123c4618f5502a6 0x13403280670abe 0x16fc273883d00f6) (w 0x2546d1415380b6 0x230c2b084291192 0x217c25a85590abe 0x16c017807b02a6)) (q (w 0x15844a188c8812b 0x1aec214876518e2 0x1c144568be70b9a 0x20f403d88c31eaa) (w 0x217c40f85bf09ce 0x52c031885f02da 0x16e017805b012a 0x884511860119fd)))) (q (q (q (w 0x341c0508317054e 0x217c25a8af50c72 0x16c46785ab150e 0x37fa02dc02f09ce) (w 0x327c42f80df124a 0xbc46685ab150e 0x326204ac05b118a 0xbc031885f01ba)) (q (w 0x25402d88c5095e 0x14847698190812b 0x18dc31d895f1192 0x2a5c64a87e91002) (w 0x1564033856110be 0x12bc04a8dff155a 0xbc466805b118a 0x2567b088c880b7))) (q (q (w 0x54e2f8898f0bf1 0xa9e6358d5d07c1 0xc5e04c8a8d15a9 0x18321c0c15f09e9) (w 0x134c0a043e79af2 0x243c31188f08883 0x10c2da85af11f6 0x13b67a5880a8903)) (q (w 0x24c22c5c3591695 0xafc1f38b4d070a 0x16be0048d4a8b37 0x110206bc35f01ad) (w 0xafc59f444189b2 0x188e48088b68b6b 0x1bde0218b0b11f9 0x12e407280e102e5))))) (q (q (q (q (w 0x1f323acc2f515ce 0x27d40e547cd82ee 0x1fa667688228fa3 0x2d62478cde11045) (w 0x6b2480c2b5057e 0x43c16d498f9c0e 0x204c10589ad065e 0x1f6c16a851b103a)) (q (w 0xb2416382c31466 0x1bf41df82b5057e 0x206c6e484630e32 0xb5602688211056) (w 0xb524d5c1ff156d 0x5bc17382ef0086 0x27061d4838f1432 0xacc1218c5f1d41))) (q (q (w 0x9b403580631886 0x17d4033818e93d7 0x82c0ca49fb84da 0x3a82546c2b3140b) (w 0xe3c1d6866913f6 0x270613689c113d6 0x27ae15a87051269 0xb5402f822b0a36)) (q (w 0x3c8216ac829000e 0x17d415982af0c02 0x1974413843b0c86 0x270440e882d05aa) (w 0x17c11a464384e2 0x209c654843b1896 0xb5432d865d1062 0x190c0ff820304e2)))) (q (q (q (w 0x20a400389c1103a 0x20bc1f589b285ab 0x17e462585fb0b4a 0x1ce421d88250bea) (w 0x196c32e8831104e 0x85465e4643903a 0x176c40d80430c1a 0x1c417805f0aa6)) (q (w 0x1ac1c74739857e 0x26ce5118c4b0cd2 0x1ce44d98c0f0085 0x20a423f86431052) (w 0x1ce616a8a33057e 0x204a4e0c7051619 0xafc3828a770122 0x28cc4e0873904ae))) (q (q (w 0x145c4c542d585aa 0x272c5ab81d30506 0x178438a871714ae 0xafc7248d77078a) (w 0x372416a88210e0a 0x268c4b447399052 0x2ee440949c1857e 0x94090850307c6)) (q (w 0x27ee283850f1a3e 0xa0c1d283710b85 0x295c1e28b5706aa 0x178c3b8876b0e32) (w 0x28944fd85b51bc2 0x1c142a389c1129e 0xc8c414805f0b7e 0x1c40a882b0e72)))))) (q (q (q (q (q (w 0x20a22e1c2bf05aa 0x2a322e1c5c308fe 0xe3c38282d300c6 0x190a39cc26d1432) (w 0x1c144ef464384e2 0x206c1ca87390c86 0x1ce616a85c31032 0xad41648c4f0fb5)) (q (w 0x1ce62e188190e72 0x190c1368dc50b29 0x146c15a85471a82 0x1c1423f805f0456) (w 0xb541ca80071052 0x207c39c85c31032 0x2d44012426d9046 0x18cc331855885ab))) (q (q (w 0x922cac695096a 0x1a4c283850f174e 0x170e31986390c76 0x18ec321c50f0d25) (w 0x39c2598635104a 0x20a440f8dc90b86 0x190e32188288b87 0x198e1a285c91b91)) (q (w 0x18ec25986431049 0x207c33180e70c6a 0x1ce63328c5c8c87 0x18d4321865d103a) (w 0x1654413869501ce 0x197417b85c28c87 0x190c31c82f9103a 0x331a17bc595104e)))) (q (q (q (w 0x26f43f94595806a 0xb3459a87db1aca 0x20b415882b31d7a 0xb245e445c38452) (w 0xd143ed8f170c87 0x1c142e18d6f0132 0x20bc2ed8bf91052 0x9b417b80130e3a)) (q (w 0x3c5c2ed86428b87 0x330404c882f0fb6 0x2f224dec8290e0a 0x20a43828dc9173a) (w 0x30c447849fb8bb6 0x275440e865d104e 0x82c51c87690eda 0x176c4fd82b50326))) (q (q (w 0x26f441487051036 0xbdc00985c31b92 0x8b433a4a1984da 0x4c4de8a19105e) (w 0x170c6e4826d05ee 0x18ec1a2831e8b87 0x16d218fcb0b1b7a 0x208c413847f1862)) (q (w 0x270233ac81d0cba 0x1c1418f8675173a 0x4c2ed882913f6 0x28cc15f826d05ee) (w 0x6041a0431f8b86 0x94c6ba4181845e 0x2fdc1b149bd8ba6 0xcce4de82270666))))) (q (q (q (q (w 0x3ec52283210c69 0x20946ed87f3028a 0x17441eb87cb0bb2 0xac01c89791122) (w 0xccc40d882d0416 0xc7c41785950302 0x3ee13682f70026 0x22240d98d310fb5)) (q (w 0x1ed438c8a571322 0x3a5c41441458f72 0x93c4118825028a 0xb41fe85d903fa) (w 0x3ec2eb85d31aea 0x16540c0881b1b92 0x28cc18f882f1982 0x9b417b80130b86))) (q (q (w 0x9542f3402d903e 0x16ac01640fb884a 0x1c1425587f2828b 0x20bc4118d2b0236) (w 0xbde004805f1036 0xc7e1a283411b91 0x3724708897f0025 0xc8613683451aca)) (q (w 0x3722199c11d0025 0x4a212c3451b7a 0x143c01282f712de 0xbde414826d0a0e) (w 0x1edc4e5870511e1 0x16fc2ed82f70cae 0xbde0168e151052 0x143c68f8b770049)))) (q (q (q (w 0xe40c945c38a0e 0x1c1408f8bc90a06 0x170c0128013173a 0x9b4283850f1a3e) (w 0x18322e1c81f1052 0x171c1058b9d0326 0x1ebc3da892314ae 0x16942ed85c30cae)) (q (w 0xbdc40f8829005a 0x2d32016c145105e 0x8a440c8675057e 0x10945ce831f0bb6) (w 0x17c08e882f0e0a 0xb46b28dc90642 0xb52016c829103e 0x4a0a2c5070a1e))) (q (q (w 0x370216ac11b023e 0x20745cb839714a2 0x2e940528395071a 0x205441586631026) (w 0x10c41380e51042 0x4c5d3802d0962 0x2f2217bc81f04da 0x35dc40c82b1056a)) (q (w 0x176c23f881f063e 0x20bc411826d05aa 0xbdc4b787cb0072 0x9416a84030a06) (w 0x143c68f85170a3a 0x1c14414850704da 0xbde623899085ab 0x92420784850ad9)))))))) (q (q (q (q (q (q (w 0x272c538865703a6 0x19643898717127e 0xc7e15f8763078a 0x207432d8b4b1051) (w 0xc8616a802d1062 0x1c5c41489cb11e1 0x207c16a83211426 0x29541998cb48643)) (q (w 0x4742d7433384da 0x329402f8828884b 0xccc21280130232 0xc841a28d651b92) (w 0xc8640f802d04da 0x2f4c15f80ff08c5 0x3964750827703ea 0x30c4e6811900be))) (q (q (w 0x208440a882b0026 0x35941a2881304da 0x196c6e4835706aa 0x2074414802d1062) (w 0x1b644c74277903e 0x118c34782b70d02 0x196c13b80150f82 0x208440a882b103a)) (q (w 0x2064409802d1062 0x37241ab8355068a 0x25d44c64277903e 0x29540098e11023a) (w 0xd146b28dc904ee 0x207c016826d105a 0x20ac18f40138642 0xb5401688311042)))) (q (q (q (w 0xc8440c80131052 0x782009c705103e 0x2eaa016c2fb182a 0x337a0f0c07b054a) (w 0x376c405426d92fa 0xebc6dc42779146 0x26dc1a98b14854b 0x40c3c642b78206)) (q (w 0xbee2bc8dac85ab 0x11fc0548561030d 0x242448788dd10f6 0x23ac44a88d1057e) (w 0x254c06684f4830f 0xc7e3e0875d02b2 0x66c1a283951749 0x143c27741438286))) (q (q (w 0x3084237432187d6 0x157c2ac84290ac2 0x1d946b985568667 0x6b468986bb0852) (w 0x1c8a2e1c3330296 0x14c448788dd0ad2 0xfc51d45d78086 0x61e0c3884e8cc7)) (q (w 0x19d62448b5d12d1 0x162e290858b11a1 0xdcc0a58c69117d 0x143c23f8b4912c6) (w 0x2424391c395030e 0x1f6e5fe811311d6 0x1c641a28a130cc5 0x378407e8771194a))))) (q (q (q (q (w 0x2ff40c387231692 0x2424475850f11a2 0x1c8e42787db1156 0x1f0c6f183fd15a9) (w 0x2444021866318d2 0x1f6e0c388d1072a 0x3bc08d826b0285 0x1d2451d878f03b6)) (q (w 0x158415a8d8f189e 0x290c3f885071346 0x11fc3ed86751692 0x23dc468890911d6) (w 0x61c5fe83950e46 0x2ff42c589088287 0x19042f186808b17 0x1e941d083a3127e))) (q (q (w 0x284c32f88310e26 0x198c1b3826f18c2 0x10c29888d106b2 0x21ec0a188110b16) (w 0x50e5fe8187121e 0x1e6c105834b0d19 0x367c3048db51156 0x70411b85df0fe2)) (q (w 0xe841d188eb0d02 0x1f0c41882d30bf6 0x1e2c32f82b50296 0x363c6348c610716) (w 0x21ec331836704de 0x346c1ca8911121e 0x23440218531030e 0x50c2d68913109e)))) (q (q (q (w 0x21ec1db87aa8383 0x11244c2458b921e 0x182430683570bbf 0xe641cb858b078a) (w 0x22fa2c5c90f10f6 0x61c2ed858b14b2 0x1c3c3c887af072a 0x7045fe88d11a82)) (q (w 0x7060a185ad1226 0x27122c5c035195d 0x15e44848831176e 0x190602188d10ac2) (w 0x1a940c280c701d5 0x262c72a8521050a 0x1ae44e58b211bc2 0xde42b487110e2e))) (q (q (w 0x28ec4e283c3106a 0x151c380803f1062 0xc04468890f11ba 0x23ac5be890906ce) (w 0x3ac0e08a7a81d7 0x3ae15a8cf511a2 0x10a4475873d109d 0xb2c14987f10bea)) (q (w 0x3ae0c380eb050e 0x23ac4868b411b99 0x362c5ad84031022 0x2f244f38a7309ae) (w 0xd3c49f863b0c92 0x22ac38985fb0ce6 0x35fc1e18835076a 0x7fc0c381c1007e)))))) (q (q (q (q (q (w 0x151c512804303fa 0x242424488d11212 0xb343f8824b056a 0xad43208367030e) (w 0x19d4484418581d6 0xb343f888d1030a 0x3642075c18701d6 0x6ba0c2c49b0216)) (q (w 0x1ec15582d31c42 0x44c4ea826f1892 0xa1627584708383 0xa120b0c04f02c1) (w 0x33d2142cb4908fe 0xa1e0c382cb059a 0x31021dac3111415 0x50c4688ba51732))) (q (q (w 0x243c46e875f1226 0x35043c8870f17fa 0x25a452184c90a3a 0x37c6e9414397fa) (w 0x61c02f878f194a 0x135e6318e288993 0x1906114822b00bd 0x10ca0a1cbb70285)) (q (w 0x1cbc1fa87d30002 0x1d7c434888f0e52 0x117c59085170ad6 0x289452b89cb03a6) (w 0x11fc38787150e2e 0x22ac09084d688bf 0x2f841a2834f1022 0x135e5fe81870f8e)))) (q (q (q (w 0x20c426b845f11d5 0x237445f8663007e 0x10c2988bfd121e 0x135e27388d10286) (w 0x37443c7822b0aa5 0x23ac23f833301ce 0xaac62480310626 0x27541378dd900f6)) (q (w 0x10c5fe84d71b1e 0x244a073c1870286 0x22ac63188eb1422 0x243c46e89d9069e) (w 0x3102189cbfd030e 0x244c15887c70456 0x1dc41f5807b0e32 0x11fc6f08b0f0f2e))) (q (q (w 0x157c47585610852 0xc4e189848f0ab2 0x22ac3208f270991 0x1f1c5f0834f1022) (w 0x3192199cbfd030e 0x95c5d944c997fa 0xccc16980e306f2 0x13243b887190d22)) (q (w 0x198c0c3814b1886 0xcce01f8831117e 0x61c0218bfd0625 0x20c433188bf0666) (w 0x272c2644313807e 0xd14199c3c10e2e 0xc4e3318bfd0626 0x2d6c18983550665))))) (w 0x23440a18bfd0cc6 0x189c0e711ee 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1094494565816131648),(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,1277980),(18,1753174),(22,544749839051600474697813344396),(23,133600260448320),(31,133053390495867),(33,16242131067),(34,7140235161609678654624763700576270),(37,51684530623402246461054990),(45,133605360787520),(46,544759510679549847462585991314),(47,126456119214177),(55,133605495619799),(59,118210990121095),(63,56523849400633970967961614),(65,39216688545572550453213186462837874828),(74,663616),(78,11678122127),(79,1094492921246490777),(82,549474892425592864),(83,1062181871929013492829858701326),(84,2028481148540997140141485374849055),(88,842269347316768798),(90,120402764980251),(93,62870636576515928840306823),(98,6715299453202065784863),(103,282270278373146871828672757766),(104,2028471242300489109506482273075206),(105,7505328437694192634765444486185044),(107,55315034689386229911437448),(115,1089989319135740001),(116,64987511238522682488291475),(117,73146542747529954183086106),(120,64383048328715367900954771),(121,2398324453952106733582),(124,133603213631566),(125,1908873),(127,1072111387911702669827462397966),(128,8929215044004330766538),(131,117659959230487),(139,3800421136337515970574),(148,117657945956491),(149,963870385950072966),(156,11806735945873540644896),(161,133049095176289),(162,115457781407833),(169,8338838092425132892174),(170,4501415417289308979229),(176,282277532887434866873424109583),(185,1094477526070411414),(186,837753097937174585),(187,14362542169),(190,3772832746732915946530703147261977),(192,1040455771018674311),(194,57496048109920638440809686764701827091),(195,16241770610),(196,10470162465),(197,534852967607865303783185719431),(199,102816082632846),(200,4280081524847911829536),(201,91268995096625),(202,2398324455052759318560),(213,1288047087694594070),(214,1288047087694594062),(215,1288047087694561294),(216,1288046537603203086),(218,10470228001),(219,2214846489),(222,120410953392282),(224,463042773885849294469364711455),(225,1094495120403849351),(227,64986515114354248252702858),(228,85772108308513),(229,1540279456911474758),(232,10201727009),(233,1585320401054597152),(234,4501469454986473979918),(240,827014072463364667529470017615),(243,1666398940054568995),(244,6899906538516784431238),(245,91819019944070),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,1040455768535548038),(252,1094498968963309715),(253,99515601338502),(260,23757373539),(262,589385676195812714046778662438842814054414),(263,8965959889170763694214),(267,1040455773099180175),(268,10847144907794660253702),(269,10847144912192706764806),(270,1094477526070583465),(271,824242854582894678),(280,8523413684433464967302),(281,564549020739889268130908872841),(282,1035927981128999046),(292,1585320401323098144),(294,62870562861605474578579596),(302,1342097980676988938),(303,1342104577746755594),(304,846779546028318867),(305,601694174053664785228046057536),(309,972895727415115923),(310,1508763055075754001),(314,130568526935393222082887718),(315,6715299447154684911654),(322,826980822059192476722534735886),(323,1089970077749616754),(324,8965964399369407094918),(325,83569393999902),(326,1094502817254269082),(328,515044717463179285298995609736),(334,1360122824748253222),(338,1094477526070542493),(339,1094501718346637516),(340,8043627195683057139855),(347,2029367045133795803161),(349,117269494144196338226946082),(352,842273747377537171),(354,1441187617638187025),(362,36875152331533656114061337),(365,2028404386284037923462673126735878),(368,111830139842387967987900435),(369,11289920813158069854226),(370,11289920815357093109778),(379,29319698108431838816362528),(381,120410080764061),(382,1089971177462849682),(383,1089973376486105234),(389,12765696388745191309338),(391,26297162157928485549760526),(393,1089973376217137249),(395,564565645204002003497591644295),(397,7969808679346279465096),(399,4501415422235299274771),(400,12618036870511105531926),(410,102266997989527),(412,981886981603336225),(415,599233407466489748990010245266),(422,11437274089914821189654),(430,73148498570861897797746822),(439,91276150149420264703877134),(447,100949106403997718168469518),(448,104576584812092059776671775),(449,56826413324833400894414988),(450,126450683093025),(451,8080525187430506422427),(466,247606446115881701997610811420),(474,8523229028602338467990),(489,14794739153262386675778),(494,12765696388745191374922),(495,3579082724898160984081),(499,67077189271600),(503,1612415117013213214),(504,15053002578592818323462),(505,846849518089030855946956030024),(506,12027736550504451858438),(509,6775141875249405942271769353379850),(511,1504313882482171918),(513,115458788040793),(517,119860794843279),(518,2332724721747607905148502559416349),(524,29319845682374531277381654),(526,257522661221303457866307723295),(527,15638077643),(528,1585386372356235296),(530,8929061901823173140615),(531,549489738181656602),(536,1486230763086635018),(537,1486237360156401674),(539,1245217),(544,7859263322892843270280),(546,8043613682685285965914),(550,6936818045460960985222),(551,8929287102147990094003),(554,65289410557456870878118033),(559,6510901100099815209083075786178589),(560,8486321996113079820330),(561,3539066),(566,1504246261309063238),(567,1504246261309063182),(568,1504246261309030414),(569,1504245711217672206),(576,1666464917665529957),(581,2028478670243140771177216585777168),(586,1271282688770091462077457424766480533688680471),(591,4381461043096104420541146531512456),(592,14942268070955837972498),(593,12470512453668838203410),(597,3800466171782423117849),(598,12322780866295170981919),(603,542264285352494175162378485782),(604,8966135553199758000274),(607,103367400792108542871592982),(608,3579064710502268796942),(609,2877944303468249530382),(615,16617236399593237087901235419493253126),(621,3579082724901046706193),(623,133053390217280),(624,1585320401323098192),(625,111611974221965),(626,103372086783084842277404694),(630,45942981607029039908118560),(631,1540279456911376406),(632,1540279456911474710),(633,1540278906820018198),(634,12765696388194831515674),(648,48934106431513),(652,123314123386405014953541657),(653,96768768655499),(655,1445708812606111776),(660,14564376781),(661,14564376728),(662,930965367765784113939005112386),(667,14027432106),(672,916112505551872189364672282651),(675,15200554009885353050144),(676,19647258394216945615552526),(677,549456748805799950),(678,14508844000472858901004302),(680,3288719390),(694,247616118703174372530829410332),(697,1026942225773822109),(702,19647110820264355939139598),(703,549492487027884064),(704,23879015370789649801011222),(705,29319845722928921377816598),(706,3579078221848289452046),(707,29319845686869884500394006),(708,465523393786755840861655188370248951742470),(709,102816082485383),(710,409860003831472142),(711,3813882065134531181969828853543102339344777250),(712,26599578080272879938953242),(713,4501361355949959495697),(714,127008760848519),(717,8486051757045760516129),(718,29319845722916825407553568),(719,10551803340134145040406),(720,3800466172332850020377),(721,549469944556175382),(723,23757471843),(724,1035883992542601231),(726,16242229475),(727,8929061901823173116039),(730,31435650374691410231549984),(737,542281209391555010140188172302),(738,1094495118525128851),(740,116010826260627),(741,13208332681418425950255),(742,23879015370781403396653070),(747,4908647691791333392386642747539485),(750,8929061902373466046630),(751,32946918298133546993516578),(755,15638003880),(757,1035883994690215951),(763,1876001),(766,4243215057748501389391),(769,6936818045460759527558),(776,1094495670428459155),(785,119859250684000),(786,67133518580783732666232003181521731618),(800,100617059360865),(801,3837283091039662637073),(803,1179729),(804,134706416484532),(816,1089973926376087722),(822,1441187618913452079),(827,792711609139134497),(828,14351864145614343323654),(829,3837319114888812216342),(830,14499438098204019736582),(831,14647012050793696149510),(832,14315123789751604543522),(833,2312442300355490579888528234397714),(834,14942159955973048975366),(835,15089733908562725388294),(836,15089887040847405711394),(837,3449143),(839,3514655),(840,3547451),(841,67077994643512),(842,133605830647955),(844,240186966941090537341242687500),(845,1094492921246458006),(846,981870487184056384),(849,3318037),(851,639009),(852,118477903405421912725274630),(853,120410617389210),(855,102815746203675),(856,3514649),(857,3547417),(858,1825580289944514897476308764278790),(859,819734303528853558),(861,3383583),(864,12214599737),(865,7018560508610361091499881717309471),(867,14499591230488700059682),(868,14647165183078376472610),(869,68916815336218498604269691),(870,14499591248083033849922),(871,1783493080054972474),(872,56826413437437686706446470),(873,3186983),(876,117570471193471488694116358),(877,3186987),(880,15089887043596923011106),(881,2629935),(883,14630469665),(885,3837283081693209870350),(886,3186995),(887,963869287847886934),(889,1589801458478759958),(891,9003042556544374202491),(894,3547447),(895,119859250683968),(896,3383611),(897,3416379),(898,1277985),(899,2069053383298060412922936460328966),(900,10551893420373096783894),(901,206715971493944),(902,80273610948675),(908,3547457),(909,3187043),(910,127008761110703),(911,1801507478564454458),(912,8929264583050610270409),(914,14942313105852063088706),(915,15052993570294320398402),(916,3187015),(918,549472143847800858),(919,3187019),(920,1657451112078770224),(921,3318091),(923,1837536275583418426),(924,1103515511919165587),(927,3514703),(929,2028466291749516060052333485178886),(930,3318099),(933,34760011924705548257411097),(934,10551929453568162258970),(936,3514711),(939,302086689431369227345535959066),(940,8966135553199758074039),(942,3514715),(943,911155002443662654719117557826),(945,549474892425584672),(947,127008761258150),(950,3440762),(951,3252579),(953,3285347),(954,80273610948638),(955,657601420891791393),(958,3407994),(959,3800389610589764501518),(960,31435871654542306642878486),(964,6442835983),(965,129757540212911),(966,4501361364196363853846),(967,1089951383434608754),(970,1040449725516931207),(971,3579082729849184927758),(974,3416435),(975,3449203),(976,20273059655488140791829919595376263199),(977,96218878451854),(980,1589788262728384526),(982,1094475326912929942),(984,1094478076094898315),(985,3579064710499651502097),(989,4501401918585793077279),(990,289708194589033360018655952924),(991,14942313108601580388418),(992,3506298),(993,8929210522808557289586),(994,1026919683100868776),(996,1035946124077547667),(997,1040450275608019079),(998,64683139682034363480145945),(999,3473530),(1000,1860035030454779974),(1002,1693417238478725207),(1003,8296332496021207130562548075782162),(1004,2332724718724998253256490438705158),(1007,100953423491586954449510414),(1012,12987210442765882359836),(1015,69518842834392089740181534),(1018,83567246254110),(1019,56523849463694262362439711),(1020,12482723873),(1021,27716902971),(1025,102262836715598),(1027,1089990971020664967),(1028,1022419930287661190),(1030,15369453742),(1031,124259512213643),(1035,176478864670768),(1050,3984857043629607616544),(1051,1094498968694874259),(1064,1094477526137757862),(1065,95662813470735),(1067,819735405792378934),(1069,837749804301860922),(1071,80273610948672),(1072,26296202859679909463449626),(1074,80273610948686),(1075,1035948325248360595),(1076,14315123807345938333762),(1078,981864992377716826),(1080,80273610948704),(1081,15503081502),(1082,2398328957002448109582),(1084,8966104026351287001223),(1086,1396207697397170198),(1088,14698561675),(1091,16926990841650492131713038),(1093,30225064158939170161885194),(1094,1441187618913378336),(1096,127008761389254),(1097,8560329705972183711912),(1103,96218407903247),(1113,117660227149882),(1142,12987345550754703687712),(1143,1292586425543942176),(1146,990912328974688403),(1150,125908712636539),(1152,93468018352177),(1158,120960977617035),(1162,200118431744044),(1163,8929264587446643253417),(1164,118761685434439),(1165,1504255607157899334),(1166,1914087021539237905),(1167,196819561537571),(1168,125359158403281),(1169,3383655),(1170,133606166192275),(1171,2629919),(1172,97318390079534),(1173,26599578080260235488075790),(1174,19647110851799450009255968),(1175,129757070598314),(1176,15435898976),(1177,601708682971479263127449272524),(1178,549474892694028320),(1179,10551947470165694996502),(1180,549471593488007194),(1181,1589806406348177440),(1182,19647110820264355939172366),(1183,3449209),(1184,117570471175457090184601610),(1185,1585320401323089952),(1186,133605830910133),(1187,837722313356206107),(1188,119311240405144),(1189,133606233923782),(1190,1026940026482163865),(1191,3383599),(1192,837748699890663473),(1193,549456748805832726),(1194,28723535963),(1195,1504245710948802574),(1196,1585320400987488288),(1197,206715971493976),(1198,8117288054694178029595),(1199,12215058489),(1200,8929066404872709161106),(1201,29319698112917294823981078),(1202,1504253408134668358),(1203,6715164317722970685470),(1204,549492486759383072),(1205,3837386686476415598630),(1206,71946493708433412669367604883407241247),(1207,118761685377159),(1208,188573157179462),(1209,6899906540717217112215),(1211,1094477526070321287),(1213,1026940026280878283),(1216,3547423),(1217,842259452384034894),(1219,102816082608270),(1220,11142297321521979711530),(1221,4021809089018348453932),(1222,68915671629080378624622727),(1224,1441187618644942880),(1225,549502933931933778),(1226,14206428078128464511811598),(1227,11806898094157930905656),(1228,549482590215127054),(1229,1040450275608043655),(1230,12618090908207934595091),(1231,1040440377856114857),(1232,1179681),(1233,4501406418336794148896),(1234,4280113052794082689056),(1235,1044962120431952007),(1236,1094477525801844870),(1237,12148154512),(1238,1396151622304153638),(1239,792729752825061391),(1240,118211527385238),(1241,1094501715594789003),(1242,120410617364513),(1244,5312873985502729199642),(1245,10551974489564368805902),(1246,127008761127078),(1247,2629947),(1248,4501442447133813104672),(1249,1044962122311065775),(1251,1544751716363321358),(1252,120409074057373),(1253,3514721),(1254,100617461899411),(1255,103371201177185291808202822),(1256,3481935),(1257,3837359664877174784017),(1258,102816149790862),(1259,8929210537654111821963),(1261,549472143847866394),(1262,1094495120471548102),(1263,549474892358484000),(1264,3481903),(1265,124807254859944),(1266,3383607),(1268,240186664156269352916145717279),(1269,797222904139358268),(1270,195611453197918226425913270294),(1271,3449175),(1272,29319366044502370287796238),(1273,26599578080260235488083990),(1274,3383639),(1275,11437373169657520111647),(1276,2547999),(1278,1292563332980850710),(1279,549465545972727846),(1280,4501469454986541129742),(1281,3547439),(1282,6161505284834694922272),(1283,69521130230665477202558990),(1284,16617317549041412627748213487919570978),(1285,1040432131183337622),(1286,125359158419656),(1287,117659958714422),(1288,31133418919791602369683488),(1289,11806758476516061282336),(1290,12214280222),(1291,16309330098),(1293,64986551913254707258335368),(1294,121509793718447),(1295,69518842874931634420178976),(1296,129755929600175),(1297,133606502359210),(1298,3383631),(1299,604181233670409089257314836512),(1300,532377691032703401500782886926),(1301,133606166642866),(1302,2744607),(1303,2941271),(1304,8929061901822569136274),(1305,1425454),(1306,1044962120432017583),(1307,1040432130981970062),(1308,127248408100490533937799206),(1310,28991971419),(1311,196819494158374),(1312,3288653839),(1313,549492487027818528),(1315,15369650290),(1316,10884029392041627942946),(1317,783693409666990102),(1318,118211795427475),(1319,1035930179346415643),(1320,4501442453181932240922),(1321,8707773032181896937610),(1322,842274297670213779),(1323,3481969),(1325,10551893430268634284049),(1326,1026941125792456904),(1327,6494024117452704669832),(1328,12416630957),(1329,3039543),(1330,65289669010057027776749704),(1331,226506375364664),(1332,1585315452647899166),(1333,2028448957264014187361744988487686),(1334,71946493676246668789299004826024402958),(1335,27381252195),(1336,1693416687716180024),(1337,1693417238075727897),(1338,240186966387724243927914725398),(1339,19647258394225192691040270),(1340,824250001340702771),(1342,93696289446160275668918294),(1343,11585073225236054728730),(1344,119853277724753),(1345,15167873163),(1346,549489737980305472),(1347,15167774859),(1348,13872987471405342195766),(1349,184175177629744),(1351,133603213631661),(1352,8043618171432042995739),(1353,1026941125658230984),(1354,986406529451647123),(1355,968358042658750528),(1356,19647258430258388293386262),(1357,10551929453568162258958),(1358,990912328639144083),(1359,842269349196808334),(1360,1017933375103951017),(1361,1103514963975757970),(1362,8117414153834745462817),(1363,1094495120403964043),(1364,1040450275608289415),(1365,16617114724944771795730637837180223498),(1366,1094495120404332698),(1367,3449191),(1368,118211594215559),(1369,8412710711340798935190),(1370,8412710711340798976150),(1372,91269531901977),(1373,86446239315251122252668960),(1374,1040455770481967273),(1375,1914056233065988110),(1376,73450729886136926427529366),(1377,119859250315291),(1378,1094495670428213395),(1379,15168135341),(1380,1094477526070509718),(1381,1094477526070542490),(1382,8375790184001080483991),(1383,3984965147614998290464),(1384,1094495120471548054),(1385,14698520730),(1386,8412683683694915035271),(1387,188022327369750),(1388,1932092074401251350),(1389,118211594494102),(1390,8486322025807343886504),(1391,304559849242337851056201089046),(1392,12322861933837510909966),(1393,120410617782426),(1394,10551929440923711389721),(1396,124807925784691),(1397,1094498968694907027),(1398,4501442438887073251357),(1399,12322888965331752706122),(1400,2028466290842674116885172300431366),(1401,127007620407462),(1402,134156727935186),(1403,511822898926746058105587992600947309428764),(1404,100617193595030),(1405,16926990787607296603275286),(1406,65289927079803932852248712),(1407,29319698144468883111936022),(1408,100059920646177),(1409,981886983751221391),(1410,549474892358475808),(1411,68916704768357243251392650),(1412,15168397517),(1414,549474892694020128),(1415,29319698112943136233275424),(1416,8929070911221921120426),(1417,102815746965565),(1419,24181431293125797785845777),(1420,1657384043480358991),(1421,195611453197918226425913270297),(1422,196819494387782),(1423,9866182799),(1424,1585320400450560032),(1425,4501442453731822264337),(1426,3579060207452397232153),(1427,7933054830278254051511),(1428,120960977617101),(1429,123616539322239865447612450),(1430,409860003831472150),(1431,3984960644565462278214),(1432,517946946456313882),(1433,302091827771971496485990187040),(1434,100616656593031),(1435,282270278373169389826809610246),(1436,67077122228280),(1437,67077189337144),(1438,188030850195478),(1439,3837359664879322398752),(1440,968367938397724810),(1441,3984965147614125834310),(1442,100059182391311),(1443,109413756493959),(1444,549492486759374880),(1445,4501442451531859689504),(1446,67077122162736),(1447,990895282450432033),(1449,824254950485975175),(1450,549469394464718870),(1451,13577290080341602082863),(1452,96768432914478),(1453,1089988770051088473),(1454,4501406418336794017809),(1455,31435871780642546117820438),(1456,549487538889867286),(1457,13873626945170107465812),(1459,289712427268365160154757873716),(1460,1693479915943264352),(1461,65288746528717261354746001),(1462,102266795671609),(1463,1040455771153162409),(1464,549492487027884111),(1465,23878056036510077672480790),(1466,1094502268303753416),(1468,1035911481474351136),(1469,10551893412126692392977),(1471,100953275899579284265820174),(1472,100953866267447237009530894),(1473,1040432681274703918),(1474,119860459298951),(1475,12618090910408166268998),(1476,129757540466892),(1477,1000352269497798007010963488797),(1478,3800425631689262620704),(1479,1932061834408574990),(1480,3837319119836950233120),(1481,9664077854),(1482,29319698112917294823981070),(1484,11806956639297712128032),(1485,120960976576539),(1488,96218878623889),(1489,8929206035155875692742),(1490,549474892694093856),(1492,1396146124410445865),(1494,1017924578943811722),(1495,37177383831479907757850655),(1496,564565645203929936007949082760),(1497,792729753094414482),(1498,2028466291749552967052931537059858),(1500,12322785372643577421855),(1501,8412701696994047139994),(1502,166074412009839068039427271965867809964063),(1503,2068998919981883390543564107759622),(1504,1062970472500002995),(1505,12986944727088460570656),(1506,2494966665602476773963215227011086),(1507,14027415752),(1508,3837283091039662768160),(1509,14353179240691772743718),(1510,118211594018951),(1511,304561360547177340571681546254),(1512,8117553796211801292946),(1513,122406174417886809864421391),(1514,950361788171845811),(1515,125359158263965),(1516,13651612998738408783922),(1517,2744641),(1518,12618036865563303231567),(1519,15089887047994768236578),(1520,1441205211435073561),(1521,93696068076206599713513494),(1522,235303676420127),(1523,10551803340134145040398),(1524,2398346975799809409046),(1525,133605831139541),(1526,8929061901823307538601),(1527,3367548648892260790728930442054176270729756678),(1528,133606502359242),(1529,972895730301067417),(1530,1044962121573015718),(1531,133605830860978),(1532,133605830877365),(1533,8929210537655118545042),(1534,16241279009),(1535,126456119214144),(1536,120960977428619),(1537,1094495118525128843),(1538,1094493471136735379),(1539,14508844018487257410486286),(1540,1040432130981806131),(1541,7564079388915934544008),(1542,986399381619294347),(1544,29319698108421941600968726),(1545,411078048925822023393198867443441444667426),(1546,851282596369686674),(1547,1094477525197996179),(1548,819754099772031030),(1549,3984965147614729855008),(1550,1089990971155439762),(1551,8377647825138995449960361045000223),(1553,549492487027875920),(1554,3837359667078278545440),(1555,2351226),(1556,12618090910408166268950),(1557,1504255607157899278),(1558,981886983817388059),(1559,549456198714441742),(1560,1094495115034763353),(1561,37887480728195765903539943364824760456),(1563,15638143153),(1564,916144242363741077015062536274),(1565,1094501718346498246),(1566,1035927976699158551),(1567,116009685147786),(1569,96768768565387),(1570,1089973376619864118),(1572,102816284008602),(1573,133606166577322),(1574,1094501717406695558),(1575,96768768483467),(1576,23878683266345928916992031),(1577,123615100291544634567647238),(1578,1022428727588733070),(1579,133056276414587),(1580,122407096840658888262115334),(1581,102816485294234),(1583,13557440685),(1584,120409073991837),(1585,1040432681274704047),(1587,1967611635298214628990811881299983),(1588,103366643802266),(1590,1094495670428696791),(1591,12654903332112488210463),(1592,120960977551507),(1593,1044962122311000233),(1594,6774572423738361095973112252006470),(1595,1017933375103950986),(1596,3579064710502537232398),(1597,1896079221710397527),(1598,100062068351030),(1599,601707171482019217629267410998),(1600,1040428282691272873),(1601,103366643761299),(1602,1950076232918024206),(1603,1819521877275213875),(1604,12618608874393092939858),(1605,1026941125658214554),(1606,1657451113958088752),(1607,1094501717474091146),(1608,69823878784448976383066262),(1609,564557181948514960797456326795),(1610,98416425255046),(1611,8966135548799832473746),(1613,1035946125889290374),(1614,5436465216),(1615,1094498968963571890),(1616,73450582456316567458594962),(1617,8929066404873044705419),(1618,1040432681274695830),(1619,788210208669253766),(1620,788224504065474699),(1621,7932924193449842917440),(1622,13651540941144370987058),(1624,11031603344631304355874),(1625,549502933931802674),(1627,11437499272096421175334),(1628,3984857051327128535054),(1629,128107534688406),(1631,118207567044679),(1632,127008760782983),(1633,1040450275608436886),(1634,118210788769881),(1636,517964540790104090),(1638,1035927976296177703),(1639,747771401068381957083908726798),(1640,8966144560948097646746),(1641,7932924208287813410846),(1642,7969961829221534875678),(1643,15168282794),(1644,6862837352253094101018),(1645,9664061455),(1646,12322888959833724805134),(1648,4243161007954963513358),(1649,12617969311018801094687),(1650,968374537145409671),(1651,133606166421685),(1652,102265051004955),(1654,1585320401323024416),(1655,5234892847),(1656,4295352335),(1657,26297162157915291007500302),(1658,1089970077414260850),(1659,837768498281513018),(1660,85767141957691),(1661,85221816000646),(1662,15827824379233628250182),(1663,98967590600768),(1665,104576584920183399508426778),(1666,986399381686542483),(1667,1040455773099180166),(1668,133606166544550),(1670,133606233923750),(1671,827014072463315075702471385119),(1672,101716571013289),(1673,24181431311140196295327758),(1674,599229476797202399425694245004),(1675,995415378779332754),(1676,289712427268365154106101604386),(1677,15168037037),(1678,73450656099160081296490635),(1680,981868288160776281),(1681,1914087023149891622),(1682,8412526041763293757582),(1683,103916131229862),(1684,698140964632444992),(1685,1094501167717859475),(1686,26599578134329822517215302),(1687,103916399427617),(1688,435806883542358030672054009992),(1689,102815478431790),(1690,124258371461295),(1691,1040455770549117063),(1692,792729753027223687),(1693,8043618185727237677083),(1694,788210208870621214),(1695,788223404620783751),(1696,3383418),(1697,1288114707726852110),(1698,96768768532615),(1699,120960977182859),(1700,15839543435),(1702,202317388111920),(1703,1657384043412987951),(1704,8966144558199049084992),(1705,102265051635847),(1706,102815679758382),(1707,11806208973589243486237),(1708,990912328639144093),(1709,15638143161),(1711,8523413685532976586923),(1712,120406858768467),(1713,101250895091998261088796686),(1715,549492486692274208),(1716,11806753962473153822752),(1717,1876186),(1718,129757540466897),(1719,101167351849095),(1720,126449676247070),(1722,127008760987814),(1723,3837283091039662759968),(1725,1026919682832425128),(1726,6510223390),(1727,8929061902373466005673),(1728,1062973769357050028),(1729,12214452281),(1730,562165413741641321675455296180960576946210),(1731,1585320401322901536),(1732,1540278906819698713),(1734,10551893420373029634070),(1735,103366643810479),(1737,981870491076845706),(1738,10588867995856011722784),(1739,103366643605651),(1740,66496823744058005826723980),(1741,968375087236792473),(1742,124806650757288),(1743,8412557571359201657000),(1744,1026919682631073959),(1746,819684821075894287),(1747,1099011914909573335),(1748,1094495120471548039),(1749,123615100178952994481725446),(1750,990912328102273181),(1751,120410617634955),(1752,136128400686889749762659555718424179056646),(1754,842269348726972551),(1755,1094498968963342483),(1756,1094478076094898346),(1757,12148154542),(1758,1094477526137757831),(1759,68915671629080378624761991),(1761,968390482211307670),(1764,819740898450939932),(1765,1094501714923724970),(1766,100953829121806994521063503),(1768,1089987120515678387),(1769,1040432681274720431),(1770,1585320401322639377),(1771,968375087236694151),(1772,8080516174183870578843),(1774,11437499272096421175318),(1775,8375664084311025746090),(1776,1585320401054588960),(1777,120410282090671),(1778,1094495120404078731),(1780,1026919682631098536),(1782,1035927975088218151),(1783,828762948898177171),(1786,2744442),(1787,98967590600800),(1790,1035926881885814886),(1791,8966144560948835467414),(1793,1094495120404390089),(1794,120409074032797),(1796,8296213649545309759541139105619982),(1797,91284893901607603404111910),(1798,1612415117013073984),(1800,1040432681274515591),(1801,6863017558368784269427),(1803,123314123386405015691821122),(1804,91300373395483912796995860484942934075223104395755526),(1806,10847144907794660253719),(1807,15052993570294656000066),(1809,1819486138248028170),(1810,4501469473131100495894),(1811,9664471121),(1813,100065759207481),(1814,10201014327),(1815,828762948495392865),(1816,83569393999950),(1817,824254950418817166),(1818,15167995979),(1820,57124143269711187126960142),(1821,65889888668765151050661916),(1823,819734301381173264),(1824,129757070311563),(1825,828762946549137542),(1826,166029410254886),(1831,4501523500381562552346),(1832,15436046432),(1833,68916815340722098231640220),(1834,123314123386407213708361757),(1835,123616354697178089867583522),(1837,25233760344),(1838,8412701698643314581658),(1839,6491138615640113003696900110884896),(1840,304552896885699772823753670670),(1843,8117346603139205382289),(1844,119857237680263),(1846,986391133134307406),(1849,66498483964537087903039633),(1851,8117382631936224346265),(1852,986374640459890766),(1854,1044962121572728967),(1855,166029410197518),(1860,842259452384034912),(1861,6826119564971933376608),(1863,62870046285209169762017416),(1865,824242854582894622),(1866,837748703783444496),(1867,13872419971122982297655),(1870,100060793151545),(1871,6715425585332478287929),(1877,534845109737661303627906728072),(1884,102262836715584),(1886,1026919682966642856),(1889,837753101829955608),(1891,102258474082319),(1892,133053390217246),(1893,10551974491763392094230),(1894,119859250683934),(1900,981886983549706264),(1902,981886985562972214),(1903,15435898944),(1905,837753100084912186),(1908,284753715345052498618726211606),(1914,119310770569368),(1915,1022435325195247754),(1916,29319698108436786014584863),(1922,119859250683982),(1930,1040455771018895529),(1934,981886983012835344),(1938,842273747645841542),(1940,1040455771018879144),(1941,1094495670428688586),(1942,94905178115550791935975453),(1943,1035947773545898086),(1945,963869287847886937),(1947,1035930177131929702),(1948,133053390217312),(1953,196825936879714),(1956,986407080079843475),(1962,126458199072832),(1965,8929174493463661822102),(1968,6510223424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2554808 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0445581c1109d 0x376415580310f1e 0xc4c4ea826f13ae 0x10c5fe80e711ee) (w 0xa1a073c1870286 0xb420e0c0e70752 0x2882160c28f03fe 0x151c2fd8a2507fe)) (q (w 0x63c468807b106a 0x2ff40c382c119ea 0x7041478395056a 0x70647580e708fe) (w 0x1ecc2b584090bad 0xd9c5fe83df162e 0x5ac418884f0296 0x10c0c381c118d2))) (q (q (w 0x36d2160c47f0286 0x61c3f888d1140a 0xb9c45582b517fa 0x23ac16087f1050e) (w 0x31a41c587c305a6 0x10c0c3826f0382 0x117a0c3c0e70286 0x1c5c4e581d30a1e)) (q (w 0x14c45fe890f11ba 0x61c01f88310086 0x23420e0c47f0286 0x54407583710786) (w 0xad45fe81c1109e 0xfc41888bf01ce 0x39e4758143030e 0x3ae12782430ba9)))) (q (q (q (w 0x377a0a1c22d1b69 0xdac2d14187851e 0x24220e0c953174a 0x19345d240e781ce) (w 0x374c0c3838a850f 0x2a2a0c3c22b0556 0x120c2ea846f0bb2 0x1b4421487e50066)) (q (w 0x367c1478c5f0596 0x261c03d88cd0496 0x8ac46182ab056a 0x28b46e642c184de) (w 0x1f940c4848316f6 0x31a404b8c93075e 0x35bc07e89731c86 0x230c41e82c1194a))) (q (q (w 0x8ac4c388cd05e6 0x2a0c42f418984de 0x31240c380dd16a6 0x62613781891416) (w 0xb42160c0631a51 0x344411582ab18be 0x28dc03380971ba6 0x7862ec81e08627)) (q (w 0x26a189c31310bd 0x271a199c00d0596 0xffe46384e502be 0x2b40cb81b50a95) (w 0x18dc26f809b0156 0xccc67f831d1a4e 0x38408c80d5107a 0x1ec1608313001a))))) (q (q (q (q (w 0x8ac51b82ab1a22 0x282c07e8dd30312 0x10dc3d489428157 0x17bc2ae85611192) (w 0x71c46280fd1a0e 0x46406e80e10456 0x2ac138883d10be 0x144446240ad9416)) (q (w 0x6d451583fe836b 0x3f40c488ad015a 0x20f4070822b038e 0x9c442f81191002) (w 0x2b603d8a0b0156 0x26042b08aa5126d 0x13940af87530e96 0x200428a883d118e))) (q (q (w 0x2a120dac0e7118a 0x341c2f7855d0ac2 0x145426f81b51186 0x37a418e8d2715ea) (w 0x200405682b10496 0x38406e811901aa 0x9c40e3885f118a 0x8ac46680ab04ca)) (q (w 0x282c07e8189115a 0x145459d40ab9ba6 0x200446284df0bb2 0x4746728d090baa) (w 0x374c1a280ab006e 0x2ae0c4822b1416 0x18241bd82830d01 0x24e43c886910db2)))) (q (q (q (w 0x2cec1ad87fb08c6 0xad42ea82570bb2 0x546a2803716a6 0xbfc518885f0602) (w 0x8ac46588c110ba 0x39c05582d3115a 0x24aa056c18909be 0x28d403d83e3036e)) (q (w 0xd9457c82530562 0x8ac17480df0bba 0x35609680ab0312 0x35451881290159) (w 0x4b446281890456 0x78430640ad907a 0x1fec3e7879113a2 0x230c15a80e70906))) (q (q (w 0x144405640d58fca 0xb2c06a40ad918a 0xba475e8cff146e 0x137c05588ad119a) (w 0x356441818917da 0x7bc070c2031951 0x8ac5f680d505fe 0x2b440084250156)) (q (w 0x35ea06ac8830312 0x318c155831106c2 0x2334056880101aa 0x2b644180ab0456) (w 0xaac69b825304c5 0x33fa06ac22b18c6 0x3541278ebd1b96 0x233468685ab05d6)))))) (q (q (q (q (q (w 0x325206ac0ab0456 0xc445188d6f1952 0x8ac46687c505d2 0x4a60c480d50156) (w 0x80c1658b1f05fd 0x2fb40558a370252 0x28c2094c18901aa 0x9c475e82e91956)) (q (w 0x8ac4668bed0252 0x4a606a80ab0312 0x24e4670879d0a81 0x32441f188c70efa) (w 0x94c46185a5146a 0x28c43e280e316de 0x95c132807b1eb6 0xaac15883350622))) (q (q (w 0x137c056812918c6 0x2ac16980d501ce 0x8ac4668189115a 0x9b44ab40ab9106) (w 0x3560af81b0815b 0x4a632983bd0c19 0x6260408b7f16f5 0xc2a0dacd0901cd)) (q (w 0x21a20dbc46d0b32 0x13820e3c5630aca 0x39a0f0c56508ee 0x2e6c6594263993e) (w 0x1f82132c2dd1c9e 0x1d04238426d9b4a 0x241c2ed82768583 0x27bc2c44277999a)))) (q (q (q (w 0x18e407342ff8dca 0xe7416c837c8623 0x17cc214804a85b3 0x24406a404b8be2) (w 0xc4e33888f481ab 0x39a18ecb8f0f81 0x34ac0734333982e 0x1a5439c8634866b)) (q (w 0x100c124435b85f2 0x179c129814886cb 0xef459d439d81f6 0x1e442f0847d0c1a) (w 0x24418e43ff9a82 0x57421784f4863b 0x6160ac8184885f 0x11ba264cb1d1179))) (q (q (w 0x2445dc84d7976a 0xb7414d8b5489bf 0x288c07344e59c9e 0x12be25780e68a23) (w 0x39a175c2eb01cd 0xbc407342ef85de 0x145632280e685e3 0x39a2a9c63501cd)) (q (w 0x18dc073455d8c66 0x16662d580e68abf 0x39a2d5c60f0c91 0x18b407345d79352) (w 0x179e31880e68bbb 0xbf2315c62b01cd 0x183c25e42fd8c1e 0x129e25380e6897b))))) (q (q (q (q (w 0x39a25dc60f0975 0x12cc07344b5896a 0x18b631780e68967 0x39a17ac2f501cd) (w 0x2ab407342f985f2 0x18c63078aa28c5f 0x39a2d6c60f0b59 0x183c5d146339592)) (q (w 0x18de5f580e68c6b 0x39a31cc94b01cd 0x2fc4073409f813e 0x192630787208c8b) (w 0x40232fc9dd01cd 0x301407341018c1e 0x19c661d80e68cc7 0x39a33acac501cd))) (q (q (w 0x183c518468d9942 0x1ae666880e68d4b 0x39a368c60f1945 0x2dd4073471198fe) (w 0x1c8e6d480e68e43 0x39a39ccda701cd 0x36e4073473d9b7a 0x1d2e42880e68e93)) (q (w 0x39a3c7cbf701cd 0x379407347a5992e 0x1eae43c80e68f53 0x39a3d9cad101cd) (w 0x380c073428d851a 0x1f1e6ff80e68f87 0x39a3e9c94501cd 0x36dc07345c58b8a)))) (q (q (q (w 0x1fc667380e68fb7 0x39a3f9cbf901cd 0x312c07344b98972 0x184630880e69023) (w 0x39a40ac60f1621 0x183c6bf481995ea 0x20963078f389043 0x39a413c83701cd)) (q (w 0x183c40341f983f2 0x20ae3078f5a900f 0xcfa1aec60f06b9 0x183c764433f8c1e) (w 0x20d668e80e69063 0x2d6a41bc60f122d 0x1a54073484f8c1e 0x1be03780e68d2b))) (q (q (w 0x39a428cf2b01cd 0x2a3c07347b18f62 0x21ee49980e690f3 0x39a441ca3901cd) (w 0x183c22748899596 0x223e68680e6889f 0x39a07cc0f901cd 0xa24073417382e6)) (q (w 0x225630789608513 0x10a455c60f1839 0x25dc07340438c1e 0x233650b80e6917f) (w 0x2fea330c60f0cc1 0x31b407348d18c1e 0x23ae3078c4491bb 0x39a01fc60f007d))))))) (q (q (q (q (q (q (w 0x2a9c07348f19862 0x24263078d1491ef 0x39a487caeb01cd 0x183c62b49119582) (w 0x245e6a880e69227 0x39a10ec21d01cd 0xa94073492b9366 0x24ce64780e6854b)) (q (w 0x39a492c92501cd 0x16c07342a7854e 0xe00180e680b7 0x16ba240c60f0901) (w 0x183c21245af8c1e 0x83e10780e6884b 0x39a49bcc0301cd 0x183c6e8469b8d36))) (q (q (w 0x1d663ac80e68c1f 0x39a017c02f01cd 0x313407341c38386 0xd6e1ad80e69273) (w 0x1f92073c7ad01cd 0xd3c76e47ad9c7e 0x13dc211803a928b 0x154a211cdc30a5e)) (q (w 0x3a4a5c9e30cca 0x23e24b0c2cd0596 0x27f40d849758a1e 0x25e62438a0892ef) (w 0x22c24bec47f161d 0x168a4bfc8b71692 0x2340d8498585ba 0x6ee0dd8838931f)))) (q (q (q (w 0x22724d4ca131465 0x26de28389b39692 0x228c4db8de30085 0x20e40dc88a7129a) (w 0x22724e2c8991036 0x284c45189c788be 0x139c44d88a50cb2 0x38ac40d88390372)) (q (w 0x228a4eac899138a 0x271471589d51696 0x206c28388990372 0x17fc49749c59072) (w 0x304c4a68257125f 0x26441d083a30272 0x280c44c888d057e 0x15fc3b880430e32))) (q (q (w 0x229c42a88a50492 0x2714519881b0a0e 0x121c59f49d58b7e 0x271c5c549d78bc2) (w 0x226415f89d70e4a 0x141c44d8855114a 0x159c2b5856909ce 0x2714519881b13aa)) (q (w 0x271e451881b0376 0xafc2ed8c7d167d 0x22a44518899039e 0x141c4e28a33138e) (w 0x15a44bc49c59036 0x2bb42bf896906aa 0x229445181cf174a 0x23ac283889b10aa))))) (q (q (q (q (w 0x271444b881b0736 0x271e1ea8ef4938b 0x22724e2c9c51131 0x262a4eac5071bc2) (w 0x183430583a30bc2 0xf9472a45e18786 0xd5403d86890982 0x28cc509826f055e)) (q (w 0xad415f82c70586 0x229444e847f0bc2 0x94283889b10aa 0x22a24ebc8990ad2) (w 0xabc640807b19ba 0xad415f8a3304de 0x295c4eb889693b3 0x1d943b587190ff6))) (q (q (w 0x206c4e289d50ee2 0x1a624ebc81b0376 0xb241ef859d02fe 0x1f8444e8e2704da) (w 0x7ba0bfc507039e 0x320c454816f0286 0xe542ed838b18d2 0x1dac52b859d0c1a)) (q (w 0xf7e13785070492 0x27646c783a91831 0x9bc33083df056a 0x229423f80a91466) (w 0x1d94512889b10aa 0x15fc475817f0492 0x141c4e28025039e 0x227440d89d71132)))) (q (q (q (w 0x6ec2bf417f9072 0x141c4eb817f0086 0x1db20bfc8a31036 0x1ff20ddcc2913de) (w 0x31e425d81bf129a 0x36b404880db0852 0x227441c84d30336 0x1aac1d785791466)) (q (w 0x10c0b58e0515a6 0x5fc28388a7007e 0x14c68140db9146 0x71c33c815d035a) (w 0x4444b4857f080e 0x1d7434781bb0216 0x4ec05c43df8f82 0x16764d988a289a7))) (q (q (w 0x2cac05246998a0e 0xa1c32687270732 0x1a62143c63d0c7e 0x36c4518899038a) (w 0x297c2fa40db9072 0x21443e18bc68c9b 0x1f8658088988d33 0x6222aec48f0ab9)) (q (w 0x194a0c4c6bb144a 0x73c45b49b38c76 0x32dc41d41cf903a 0x1b046b449c593ee) (w 0x276624284e093af 0x27761968e1d0655 0x279e38283b1169d 0x2ce24fdc11f10e1)))))) (q (q (q (q (q (w 0x139461749fd8a1e 0xe021800289cb 0x256c2d2863b0e71 0x21ec1f188a9163a) (w 0x2a22502c8a70cbe 0x2814153894d12be 0x248c45385710aea 0x9243b4893f0eca)) (q (w 0x2f72502c7e10ac2 0x27d423f8d85098e 0x1a5406f87c69413 0x29d2346c68d04c6) (w 0x20e43f0889912be 0x197c451850701fa 0x5bc388811f0296 0x1414453868d0ab2))) (q (q (w 0x36bc42b4a17895e 0x288e07e81aa9433 0x228c39185071409 0x98c17c84af1432) (w 0x228a17cc8a70d1a 0x141c50cc89d12fa 0x5bc1f187110e46 0x21442ac8a170852)) (q (w 0x229c3f0868d05f2 0xf8c50c42f9895e 0x10a425787e10a0a 0x1c46391850710a2) (w 0x1d9445189d50e45 0x1f8441c81ab0d76 0x15640a5871101fa 0x137452e4711895e)))) (q (q (q (w 0x14143d9855f082e 0x1c4442b80dd01c6 0x229c428855900d6 0x28144514417895e) (w 0x206a388c4170a0e 0x33b445149d58af2 0x206c2cf86bb0eca 0x36bc47b88971072)) (q (w 0x15843f080dd10ae 0x1ecc07e8723082e 0x215e2578711113a 0x23404386870a31) (w 0x11b4239824908ee 0x1afc35d89d10eca 0x225c2cf89d48a33 0x1464384887f041e))) (q (q (w 0x1f8444d8855114a 0x3f41f184170ac2 0x30c214865f113a 0x7c441c811b0ffa) (w 0x215c317843b05f2 0x228c38887230f66 0x1d9450787d08187 0xf4422184a319da)) (q (w 0x14c39a87470866 0x215448d84710fae 0x9429887e11136 0x3782029c47f0186) (w 0x14c5128765141e 0x2f72029c0c30fc2 0x42c02942f9898a 0x14e45180c3004a))))) (q (q (q (q (w 0x153c25a8c150ce5 0x18ec32288190aa6 0x11fc60d89a50bf6 0x166427587e11146) (w 0xfac45486390bb2 0x14c1f180c3004a 0x124c266899280a7 0xfce24c83f287a3)) (q (w 0x1ef220bc3df139d 0x8fc13f840f050e 0x4e45f08b3b0d26 0x944a687fd12be) (w 0x1c3c41c8899082e 0x35044b4856513de 0x141c450857f0eda 0x1f8444d8855114a))) (q (q (w 0x228c0bf817b114e 0x2cec207856c8273 0x226c452895f14e2 0x1db449f817f02f6) (w 0x228c2bf8969088e 0x229c4a687e10a0e 0x1ada09cc1390a62 0x4e429580db03b6)) (q (w 0x141c3f0896902fe 0xc241d240db9146 0x22342da82830482 0x1c6423f8b571322) (w 0x37843b58a570ee2 0x381443f88990273 0x23ac32d8043113a 0x2154452850701b6)))) (q (q (q (w 0x228c0bf817b0fc2 0x10c0b58e5c81b7 0xf540bf88a711d6 0x1f844db40db81b6) (w 0xbf206dc0db1146 0xe340cd831501b2 0x8fe3f0859c82ff 0xf12120c0fd01fd)) (q (w 0x31da143cca5068a 0xf0218ac14303e2 0x12646594417869e 0x118c38c83be8867) (w 0x6ee02181ba8927 0x1bda251c27d04bd 0x212a275c5bd0b6e 0x16dc44945198122))) (q (q (w 0x12a295c5b90402 0x1e2c51982bf0a32 0x80467f85bb0b6e 0x239c23f8205040e) (w 0x280c13a404b920a 0x284228cc5db1312 0x239c3908dfd0bee 0x291c3778f33091e)) (q (w 0x16dc02589130e72 0x8042dc85bd07b2 0x12e4828205040e 0xafc10a85f70329) (w 0x14ac1698a331bfa 0x13ac466878b114e 0x16dc025804311fa 0x81c1008cff0b76)))))))) (q (q (q (q (q (q (q (w 0x16dc3c5404b840a 0x2f5452341958b76 0x239a1ecc207119a 0x1ce43778f3317ba) (w 0x37f43b689ef1ad6 0xf64247880d1386 0x8042db8207148e 0x12c2dc82050b7a)) (q (w 0x27f41a28e1287b3 0x81c4e18dfd0c82 0x16e410282010b6e 0x13ae1ec804b120a) (w 0x14ae1a7850f1695 0x80467f84eb114e 0x12c4828205040e 0x4942d744eb8bee))) (q (q (w 0x270c2cfc05f0b3b 0x16d648285b90b6e 0x81c1008ba519fd 0x20b22dcc04b040a) (w 0xe541cd86730af2 0x23cc2da8e9f0b72 0x16ec2de85f709d6 0x814103820119fe)) (q (w 0x290a1ecc3d91176 0xf646b544eb92f2 0x8142dd85b71b02 0x33b44734195832a) (w 0x35043b285f7120a 0x158433943d98096 0x28cc586839507b2 0x16ec2de85f7032a)))) (q (q (q (w 0x814103820119fe 0x1ddc438404b8096 0x1840358198832b 0x80656c87c080c3) (w 0x2322102c7910c19 0x31bc27842079ace 0x6cc030870487b3 0x20f450a876280c3)) (q (w 0x16de25e806e8b6b 0x16da2dcc03f1309 0xf822bbc3db0aee 0x12c4bd43e18096) (w 0x16f6025894c8b77 0x28322fbc04b1569 0x12c56a46b78096 0x1bde0258b068ddf))) (q (q (w 0x3a008c04b0021 0x12c005400f8096 0x1c4602589208017 0x19c22b9c04b0ae5) (w 0x12c5eb46718096 0x1ce602587c48e43 0x2a4a35cc04b0d71 0x12c64547478096)) (q (w 0x1f160258d9e8f7b 0x2aca3e8c04b1b7d 0x12c4c647d78096 0x1f1e02587c68ffb) (w 0x2eea406c04b1bd1 0x12c43d482d8096 0x215e0258c329097 0x394a43dc04b1a49))))) (q (q (q (q (w 0x12c75e487f8096 0x22ee0258da0914f 0x245a365c04b0d95 0x12c15348cd8096) (w 0xc5e0258316854f 0x258241ac04b1069 0x12c11948e78096 0x23ce0258bb08467)) (q (w 0x4c2025c04b0d19 0x1a36223812f1b62 0x29226bc4d708e1 0x44c59e4327864e) (w 0x19bc2af48fd91aa 0xf2c1e483808cdf 0x274425688d28703 0xe0632e8380920b))) (q (q (w 0x1db2489c5d91365 0x71446c4917955e 0x25362bc87049243 0x1c541e483c71209) (w 0x20fc15f8921078a 0x241644288c1069e 0x236247ec8fd107d 0x25ee4e889619236)) (q (w 0x234c1e483c70f9e 0x263639f8960930b 0xf1c3c1cb1d0f06 0x234c46d83cd0792) (w 0xf241e3898c9327 0x2f6c509498d91a6 0x248446c834f1236 0xf241e3883f1182)))) (q (q (q (w 0x234c482865b115e 0x2af445d8d749243 0x166413787d3158e 0xf241e389609367) (w 0x23f43a789d111a6 0x22bc32e88d70096 0x241419185991366 0x26343e089931242)) (q (w 0x16644d9804a91fb 0x11fc2878d2c920b 0x23541e583c9078e 0x248646c88d30797) (w 0x1c343d4843b1021 0x236c3ca859903f2 0x246c39d8aaf163a 0x226c1e683c9078e))) (q (q (w 0x248425788d911fa 0x1604442479591a6 0x20fc1d78d2f106a 0x49409182890e1a) (w 0x226c1e483c70242 0x2b5a3d4c0fd11fa 0xf341e388db12e2 0x1ea43ac859911aa)) (q (w 0x23f444d80fd11a6 0xeb43d847598f2a 0x243c3f9870d1176 0xcf4122822f0b32) (w 0x226c3ac863305ea 0x1e0c46d470d91fa 0xf341e483c70e1a 0xf341e588d8879b)))))) (q (q (q (q (q (w 0x25ec3ad43cb91a6 0x235c1e483c70702 0x234c1e588af0f2a 0xe6c7964381907e) (w 0xf36092805e8797 0x1562386c2bf01fd 0x6ba3acc4350dee 0x1c644c083c5113e)) (q (w 0xf241e3891a8eb7 0x173435783c28f07 0x1d0403d82b50e32 0x9bc3c189870556) (w 0x7141e483c70456 0x234c46c88c1107e 0x261432d88af1326 0xe0647e889b0702))) (q (q (w 0x2443a080fd0e19 0xe0444284ad0b02 0x236441f81c511a6 0x226c46083c9078e) (w 0x3f4604438191fa 0x7a40b681ea878f 0x26921e4c229101e 0x1ffa2c0ca110c26)) (q (w 0xfac2128831164a 0x209423f865b004a 0x11fc2ed85808b9b 0x203c73681e88b03) (w 0x21c0ae81ac8c27 0x13742bd86728d5f 0x6ac49383c089bb 0xaac57c82d08af7)))) (q (q (q (w 0x1c362d6826f1a36 0xd041e189731625 0x1aec1a2870f0676 0x1ec15a81ad127a) (w 0x2ac13789870556 0x247219dc22b052e 0x296c2ea86bf0bb2 0x33644018e9507c6)) (q (w 0x196c055822b0676 0x151c4124783852e 0xb2452d84830d76 0x1e5675c88031d2a) (w 0x261c386858b0135 0x16b440787950792 0x21c204dc0430f06 0x184c0f4816d1856))) (q (q (w 0x1afc4e8809b1b6a 0x34d403d8429035a 0x10c40783c9130e 0x16bc09285cc8137) (w 0x3cdc401882500be 0x26e2d6809b03d3 0x3f438c8193050d 0x2e544b1877100f6)) (q (w 0x8ac14b80ab1bc2 0x484352419388fe 0x141c4278ee31e92 0xcec40188250326) (w 0x196c021809b0456 0xafc2b485e08137 0x209440e80a908fe 0x196c45c8859007e))))) (q (q (q (q (w 0x1aec52b870f0702 0x200c76381ad0d7e 0x26c519865b1d72 0x1a2c53e86528137) (w 0x1dc37b4193927e 0x92430a86f2850f 0xd4c08181bf0322 0x16be25283e08677)) (q (w 0x5c22e6c45f1321 0x269a2f0c55b18e2 0x17c442d85ad07f2 0x1f5c3338cbb0962) (w 0x10c2f085750d6e 0x1f5a2f0c03f0cb6 0xf8c4be454f8a9e 0x2e2309c5050806))) (q (q (w 0x26c4020807703ba 0x184c25886f710b6 0x2043f187a309c6 0x196c41d807b1006) (w 0x10a401f8705104a 0x138e02185e1086a 0x178632d8ec71465 0x2443ba44e389c6)) (q (w 0x329c429461390ca 0x185603d88650eea 0x8d2379c5551129 0x37b211ac987031e) (w 0x2443f745eb8bd6 0x17bc44a470d943e 0x141c386822f0ba2 0x10dc281803b0aaa)))) (q (q (q (w 0x1dc1fc80411b86 0x23d403d83d71976 0x1e2466d84350a9e 0x1c32020c04319e2) (w 0x1c141fe85070b7a 0x1bdc6ac85050a02 0x18543c48cf10082 0x138c21a854f11ea)) (q (w 0x1bcc55840418086 0x28cc13789870452 0x153c47a86150082 0x138c03d8043086a) (w 0x34d411685ac8083 0x1e222a7c987194e 0x33c421b85070e1a 0x2c24379c6ef0a06))) (q (q (w 0x2a542a78a330b5a 0x1ec27180410086 0x77414846f78072 0x1c3637789490523) (w 0x21244208a150b99 0x1b8c4c845cd8702 0x17340488d83053a 0x1c342ff85f504ae)) (q (w 0x12943c480130e0a 0x8bc3e58ab119e2 0x82c01c802b0dee 0x336c17d84e70cb2) (w 0x10c54a854f1466 0x1b8e03d84e30082 0xff42ea80fb0075 0xfe42d785568def))))))) (q (q (q (q (q (q (w 0x2c242f886f30cce 0x28cc37186f70b5a 0x1040218a950a9e 0x28cc309807b09c6) (w 0x138c0208a950a9e 0x214a020c07b0086 0x1dd40f58865130e 0x19ac6cb41eb80f6)) (q (w 0x10402181eb11ea 0xcee290833a83d7 0x20ec7618561104a 0x48c08d855911d6) (w 0x10c42d84b101ba 0x48e02081eb0cb6 0x17345798091143d 0x724009848d19e2))) (q (q (w 0x139c32c81c98f12 0x47c2c58a3302d6 0x48c0208125006a 0x336c0b582910086) (w 0x47c03d858b1466 0x10c09180410052 0x138e497804283d7 0x724148454f83d6)) (q (w 0x49427386590393 0x336c08f80350052 0x1ec020858b1466 0x16b407582ce8523) (w 0x7740f58d311612 0xa40b5854f04d2 0x162c5198cdb023e 0x10c0208123006e)))) (q (q (q (w 0x113c1c6403780f6 0xdc569829083d7 0xa461d781230086 0xa440f585ed1129) (w 0x10409280090ab6 0x48c0218037037a 0x7ac2bc81c883d7 0x28cc66d803715a6)) (q (w 0x49427386590b16 0x48c08f80350052 0xa603d80430082 0x36ac34382df056d) (w 0x395419d40358702 0x101401a88b70702 0x6f4569808707c2 0x20ec7618803103a))) (q (q (w 0x22e401f8d5311d6 0x49408f802910b2 0x10c0208123002a 0x53457d40298cb6) (w 0xab44a086790416 0xe8415a82c70d02 0x117c20b83c504fe 0x200c0dc808d104a)) (q (w 0x28dc75c8b6d11d6 0x1784138880f0b5a 0x1ec27386591076 0x21640218029009a) (w 0x196c01f881d1172 0x9cc60640358702 0x10c014843b006a 0x2a7c62d887a8053))))) (q (q (q (q (w 0x7b201ac26f031e 0x12a407840378966 0x3c60fe8adc8083 0xcc44fb804f166d) (w 0x260437e874d1536 0x2e4c05241238702 0x24ec6ea418f907a 0xeec27541c983ae)) (q (w 0xe942b381d78702 0x2d9a0f5c2c3058e 0x7f61c085650ac6 0x11cc29f854519e5) (w 0x154a148c0911ac6 0x82c2cc888f1226 0x24fc196832f05a6 0x2c2415342ad8d16))) (q (q (w 0x330a15bc5990f66 0xda167c3e1054e 0x4fa01bc5010f96 0x6cc63982551ab6) (w 0x357c4be8d810e72 0x3c1417880d907c6 0x209c18885050c46 0x10a41ea84b3121e)) (q (w 0x1b401b89c70a0e 0xadc2ff864519ae 0xcee2cc8637059e 0xcec0f683fd0ce1) (w 0x17fc66b864500da 0x166431b82cf07aa 0xff4499867080db 0x884406433b800e)))) (q (q (q (w 0x22da110cd5f1b02 0x55646488f902aa 0xd921ddc3d51abd 0x1edc54089cb0ace) (w 0x4c0aa8651134a 0x4fc0d98665033e 0xeec406825504a6 0x18ec110888f0bb2)) (q (w 0xc4440c82f101b2 0x1a54259890f104e 0xdc0f689c70a0e 0x191422b843908a6) (w 0xf5466b85ff04ae 0x166431b82b7059e 0x1d8a01bc06d0676 0x2294536406d9b06))) (q (q (w 0x24415081e3064e 0x1f3c4f084630f1a 0x1d8c15f8a150702 0x22433c406d80da) (w 0x10ca06cc381011e 0x7c5df41558cb2 0x804286804f02b2 0x14c40dd854b12a6)) (q (w 0x67e1c084990cb2 0x13d4027896514d5 0x142c5788ce107ba 0x8861c084990a26) (w 0x171a129c43f07c1 0x20c46b34255922e 0xa16142854a856f 0x11ec3578941038d)))))) (q (q (q (q (q (w 0x1f044b4857f0d1e 0xe0455542cf8702 0xc466f78e1285e3 0x1d3403d814b0069) (w 0x27e40d543659536 0x32ec5fa43bb865a 0x10ce6fa8bb887bb 0x25a206ec0dd0669)) (q (w 0xaaa21fcb6108d2 0x46c3eb444f8bde 0x1f0439f84d688a7 0x92418381fc88af) (w 0x101c49f87650caa 0x258c43086bd0d76 0x7f6089874d0b22 0x3a2234c11b0a01))) (q (q (w 0xe043df40e98966 0x11ee1c0867e88e7 0x1a12002c3810009 0xe0434344a98702) (w 0x14fe1c0875e89d7 0xf4a2a7c3810ad9 0xe0439243d38702 0x159e1c088688aa7)) (q (w 0x1b322b6c3810e4d 0xe0433c45918702 0x17361c0867c8b5f 0x314a2f0c38118b1) (w 0xe0429646138702 0x19461c08daa8a5b 0x163a33cc38117dd 0xe045e9458f8702)))) (q (q (q (w 0x19fe1c089408cfb 0x1b6216dc38105b5 0xe044c546858702 0x1a561c08e548d0f) (w 0x103235ac3810d69 0xe04067440d8702 0x1b361c08b32819f 0x83236cc38114d9)) (q (w 0xe04267420d8702 0x1b8e1c08c1e899f 0x3822379c3811c31 0xe0405446f78702) (w 0x1c361c08bbc8153 0x385a245c3810915 0xe0470f47258702 0x12561c084948e4f))) (q (q (w 0x25e23afc38112d9 0xe0422f47838702 0x71e1c081c688bf 0x28221efc38107bd) (w 0xe0434647958702 0x1a3621a87468703 0x5ec54847a98b7a 0x16de2db8d168f63)) (q (w 0x24aa0ddc5310375 0x73405347bf84e6 0x7361b783c2814f 0xdbe4568b311131) (w 0x15623ebc2df0661 0x16bc2b347ef895e 0xb7e1968a7105be 0x6623f9c03d1815))))) (q (q (q (q (w 0x10c6a0480381ca 0x2ce465f8a3e904f 0x1cf4144833c906b 0x111c068428985ea) (w 0x2f8c32a483f880e 0x29e41be484f869e 0x18ec2ae48538782 0xdf22aec95b17ba)) (q (w 0x9221bdc37b00aa 0x27d44e584f11ac2 0x133a1bec70f0e2e 0x74c20880170aca) (w 0x272c098812f0492 0xeec02786fb0d62 0x40c0df8887065a 0x5c0ae83808823))) (q (q (w 0x6ac4dd824903a6 0x1ac434789cb0262 0x1d5a00bc103037e 0xb940ae85650c36) (w 0x1bb42d783d3190e 0x3b434f86a10d46 0x104c00c80c709a2 0xc1c0df8131025e)) (q (w 0x103c16f80ce8033 0x74c0ae801d0aca 0x1dc40d589bb0492 0x6435686b30d76) (w 0x29cc32b832f060e 0x104400b87b70df6 0x5e29081bf0206 0x1e9200cc5af0d01)))) (q (q (q (w 0xecc0d0401d8b32 0x11fc2e140c780e6 0x30a42cb8cc881db 0x2662097c1a7034a) (w 0x9c4720413187d6 0x69608183ba82bb 0x6920dfc26f1465 0xed465241a586a6)) (q (w 0x69616e81a483a7 0x92653f89bf082d 0x38e2137c67f038d 0x110c52142df81fa) (w 0x1f0439f847708de 0xc1e3cd860c85cb 0xd4e463815f1159 0x7c20485af038d))) (q (q (w 0x56429d846d08de 0x173435443818d5e 0xb3c28b8566876b 0x1f0434786af0cfe) (w 0x103e18e8a328813 0x2cc2208c6d908c5 0x46c4fd4413872a 0x47c01e831a88ef)) (q (w 0x134607b83e0899f 0x66402380f51019 0x6cc6218677055e 0x1c144d08071012e) (w 0x14ee1b385b8855f 0x13962728ec7185d 0x2da2cbc3f707c1 0x16f205bc0bf08ba))))))))) (q (q (q (q (q (q (q (q (w 0x214421b89a10fe6 0x170e0e187230366 0x170c2b98527086d 0x2eb22e1c7050e46) (w 0xc400385d50b5a 0x170c5e685550066 0x1d405c809902d6 0xf40d987050b7a)) (q (w 0x30461b89a1086e 0x6cc38285bd00ea 0x2b4c4d08437007a 0x2a2aac4370b7a) (w 0x3040ce824b051e 0x2c1fc8a648b87 0xfe603a807307c2 0xfe430dc96f0171))) (q (q (w 0x133c0a0814701ee 0x268408f803d0aaa 0x15560d984370e0a 0x26840d9803d0c35) (w 0x3dc1fc461b886e 0xf426781470282 0x186c21b811f1342 0x241a1fcc7050366)) (q (w 0x170c1a04385870a 0x2400388bf02f2 0x2640608dbb0062 0x1c1403a81b30172) (w 0x220c37240319342 0x280410a80030542 0xe12001c07b0bb6 0xc43f08003006e)))) (q (q (q (w 0x245e688070aee 0x30415a811f0aaa 0xf405c80991466 0x1c142de80750366) (w 0xe21b83f91342 0xc64d0803d086d 0xac4159824b114d 0x92c45385368563)) (q (w 0xf8405b84cf028e 0x50407b896f00ee 0x1c1421b8031023e 0x5060d989a10006) (w 0x16ac316834306c5 0x166c1b743638ce6 0x34e42ea803f1466 0xd8412582450d32))) (q (q (w 0xc641d7800b02f2 0x6640d0814b072a 0x6cc09e8d5b018e 0x1c1423a8009000e) (w 0x26842de845d0e22 0x31e21b81410006 0x26840038d3914a5 0x2bc121803a827b)) (q (w 0xebc1d9800b027a 0x4fc07a89a108b6 0x2be21b87050366 0x19cc2d5862b0be1) (w 0x31c09f80f5015e 0x1c1401881b309ee 0x116c2dd8711023e 0x50400185250b7a))))) (q (q (q (q (w 0x295c30640af886e 0x18ec4ad85db0f6a 0x116c28384750ce6 0x2f3405b82b50e22) (w 0xe140d985bd0062 0x47c057850507fa 0xc4d084370282 0x28042cd8cf0818f)) (q (w 0x157c166803f1466 0x3d40c6802d0016 0x6cc5a3813f0fc2 0x268438284370012) (w 0x2a016c385056a 0xecc01683190496 0xff40638665075e 0x2bc5e68505016e))) (q (q (w 0x1c1401884750366 0x11744d08711023e 0xc21b81410b7a 0xb619c86228007) (w 0x1c1425881651369 0x5a42bc855a8063 0x1c140018031032a 0xc421d8194815f)) (q (w 0xf82057c0af0006 0xee429d40c795b6 0x366425e411f9662 0x4f61ed845908ba) (w 0x12f40a0c3db0919 0x2bf4072823282cb 0x5960b2803682d3 0x5e61d983b1001d)))) (q (q (q (w 0x6cc27b816902c9 0x100405789a10e0a 0x10dc09084150006 0x1a94174890882cb) (w 0xdc6b685cf0686 0x17dc2de845d08b6 0x6cc09081650a02 0x10040578705086e)) (q (w 0x12f20b2c4150006 0x1402119c13d01ca 0x393c07e814b027a 0x123429b82570b72) (w 0x1fe40d98d6d0b32 0x105400184010fc2 0x4f605784370e0a 0x4f2121c45b0919))) (q (q (w 0x5943f08243069e 0x1504236413d882a 0x1db4727873f0f3e 0x16f429b82570f82) (w 0x16942cc82dd027a 0x5943f082431ada 0xc1f184150802 0x1b9c3fc843708ea)) (q (w 0x146a09ec6a7015e 0x5960e9822b11ce 0x124c02382b50c99 0x18ec339839502f2) (w 0x10dc0d9834f0d26 0x19ca121c9a10e0a 0x179c315899f02f2 0xef41f342e99122)))))) (q (q (q (q (q (w 0xe1402f8b391262 0x1f8417485070006 0x8cc25981950486 0x11d400181b30a0a) (w 0x1c442dd85070e0a 0x10dc2de845b0a4a 0x124c15a86768467 0x6641a783951606)) (q (w 0x46c09a87e100ba 0x6cc11981370242 0x1c4409e8705015e 0x4d621b85bd08ba) (w 0x47a09bc4a709f9 0x13f407e84d512ba 0x3dc09b81b30a06 0x166c3348644826f))) (q (q (w 0x25c0318a33169e 0x1c1403884750816 0x35443940639342 0x1a9c37387f90b36) (w 0x239c03489e68467 0x8cc519851b0566 0xd3c197820b00c6 0x1c1403887e108ea)) (q (w 0x1f0434780fd1342 0x10dc5f984630dfa 0x18d42818003032a 0x4f409a84fd0b6e) (w 0xb1c3404063815e 0x90e03488108467 0x654038813700c5 0x1fe44d087050006)))) (q (q (q (w 0x4f409a8bf30fc2 0x46c2814063886e 0x10dc09e813500c6 0x1164135819880c7) (w 0x2bf422a80b307c2 0x2ce077811b0366 0x24941b784330155 0x11d400183e30802)) (q (w 0x20f405783530d4e 0xe540cc852700c6 0x16f422e87110342 0x1c1421b80ef0366) (w 0x11740cc80e50a0a 0x3bc05985bd0e22 0x1c1421b81b30236 0x3d42d540b39342))) (q (q (w 0xdbc1ca805d0ce6 0x1c140d988ab164e 0x149c41e80af06a6 0x14441c24135886e) (w 0x1a433b82b5169a 0x1745a7813b1606 0x1c1403884370366 0x263c16d40699342)) (q (w 0x8f4192868f04f2 0x1f044ed872d07ce 0x17c2ed8b390fc2 0x1a41ca8671070a) (w 0x23243fc8475026a 0x20f405783531196 0x65402686a700c6 0x149c28380030166))))) (q (q (q (q (w 0x10dc2de845b0e22 0x28cc138853680d3 0x16f403483e30866 0x20f4353843708ea) (w 0xc059819500c6 0x222c11d833080d3 0x9ec23183090dfa 0xb742728e4f0b72)) (q (w 0x3f409087e106de 0xd4c46584bd0a02 0x116c322883d015e 0x105420083e108a2) (w 0x18c3fc8705086e 0xc0598195009a 0x9c471a413580d2 0x33c427a8a330b32))) (q (q (w 0x1b9c3e08c2f0eba 0x18c41e80af06a6 0x3f400180b3032a 0x1a427e848f0a06) (w 0x16947064137826a 0x9c4214846b0bf2 0x2abc67884f51466 0x1f043b68c2f0eba)) (q (w 0x13f407e848f026e 0x2bc1a986e70a06 0x6543538063107a 0x1a409a80030166) (w 0x2bc03481350c6a 0x18c1eb814080c7 0x10040b484fe80c7 0x10e41ea81951682)))) (q (q (q (w 0x6cc2f88b890be6 0x1a64d087050006 0x132c29185910ea9 0x11e423e8b390ca6) (w 0x181c48188c9077a 0x1a42fd8b191a9a 0x16b409684e70bb6 0xe1441387af0f22)) (q (w 0x1a605784370d4e 0x2d0407788031935 0x17fc6a485f3032a 0x149c2de872100ea) (w 0x16b438289a100d2 0x1a621b80030366 0x1192059c11b0669 0x16f421c812d8bfe))) (q (q (w 0x3a09ac9a100e2 0xc6c1258b031cce 0x106c0a380c10172 0x6cc09a85030802) (w 0x1c4057806f00c6 0xc21b80b3032a 0x4d64d080690e0a 0x239c03d8a011465)) (q (w 0x4cc06080b9056a 0x5e209bc07101ea 0x2c0c09dc0b9008e 0x1f8409b81990342) (w 0x65403881350242 0xc0d989a1070a 0x2bc037870500c6 0x1a621b80690166))))))) (q (q (q (q (q (q (w 0x14041f080e51ce5 0x4d608d80ef149a 0x93209bc52708a9 0x2cc43f08a0b0142) (w 0xe5400181b3052a 0x1d740db87888143 0x4f64aa8ce10e7e 0x28cc5058b310fc1)) (q (w 0x2842328429027a 0x141435383e3124a 0x38c1ca87f90dce 0x6640d0814b01ca) (w 0x4dc1f0872100ea 0x3403180af0366 0x3bc0348a4d0236 0x1c82050c7051342))) (q (q (w 0x1a4057806f0c92 0x5e402e40e38e0a 0x2dac28084bd01ee 0x1c1405781b30242) (w 0xc05081951342 0x52c20940e581c6 0x67209bc19900ba 0x19c58184650cd2)) (q (w 0xf8428081330172 0x18c0d980f7097a 0xc050819500e2 0x192407189a10e0a) (w 0x1f8409b8069015e 0x1fe405781b301ca 0xc050819500e2 0x39607189a10e0a)))) (q (q (q (w 0x6cc0cc80610485 0x2840ca807100d2 0x38c4d087050006 0x194408406181ca) (w 0x6cc09980b900ce 0x654038806900c6 0x3944d080030142 0x51a032c70500c2)) (q (w 0x5e402380c10496 0x1c403181b300ca 0x268400180a1032a 0xa4c04140658e0a) (w 0x11c024800f07c2 0x2d3c58180b9017a 0x18407a80f700ca 0x26840ca807101c6))) (q (q (w 0x2bc00181b30e0a 0x134a030c0a100c6 0x6cc5a781a11606 0x18c39089a10e0a) (w 0x65403880af0a4e 0x268438280030142 0x1c84382406580c2 0x26843828071025a)) (q (w 0x149c1f0806300ce 0xc05081950a4a 0x1c4032813b00c2 0x28438289a1032a) (w 0x10dc03180030366 0x196c0e78eb880c3 0x23dc0ca4063807e 0x18c382802d0062))))) (q (q (q (q (w 0x3a3a018c00300c2 0x65402487c300ce 0x18bc57184530ae6 0x6cc0b584af0fde) (w 0x268438284370006 0x1bc0ce40498062 0xc40d9816700e2 0x58c07780e880c3)) (q (w 0xc400181950bae 0x182032c705086e 0x1944d08049075e 0x65a024c0310e0a) (w 0xe42030c0f5074e 0x99c226806585fa 0xeac1c1819502ce 0xc0d9820300e6))) (q (q (w 0x268438284370062 0x1c4406040698092 0x1940908b6b15f2 0x6cc0188061033a) (w 0xebc0184065808e 0x1a400780650e0a 0x1844d08049001a 0xc421b870502ce)) (q (w 0x3601882730366 0x11c50d824b10ad 0x3bc03081990022 0x340ca81630236) (w 0x10dc01880030366 0x3603489a10e0a 0xf8400882ed0081 0x46c0778455008e)))) (q (q (q (w 0x6542de88f302c6 0x1a4006807100ea 0x6cc21b87051342 0x2da001c0310006) (w 0xafc208400d849e 0x1b7c5d4825c801f 0xe7c33f84a90d02 0x393c59882d900a2)) (q (w 0x2f9c0a8810f0212 0x33b2018c2dd1d96 0x2f0c20440418a7e 0x11e6a08765165a) (w 0x1a1a024c40912a5 0x1704104406184b2 0x15941d280d3196e 0x1d142a9877b0d2a))) (q (q (w 0x231a032c1f50d12 0x28ca034c3531992 0x10fc2a540718e12 0x2324062883c80e7) (w 0x20e24a8afe80eb 0x6bc1b9818302c1 0x1ee4262898115ca 0x18ec32a87cd0322)) (q (w 0xd640be848f1032 0x15e441440a1820a 0x2e61568768815f 0xd9205ec3651465) (w 0x28ca062ca13124e 0xd940384035806a 0x27bc42784f080e3 0x28ca069c93f0d16)))))) (q (q (q (q (q (w 0xf7c67e40e39366 0x218c41f40e597ca 0x1cc2bf896911ca 0x254c2a5804f003e) (w 0x13bc3e0875109e2 0x1f04712875111c6 0xfcc39481c6803f 0x25a43a88b87080e)) (q (w 0x23e2074c7c10afe 0x56c61740f5928e 0x86436a85cd010e 0xb746ee833106a2) (w 0x18a207bc4630dfa 0x20dc794411b94de 0x4ce2878b48825b 0x4de41e8a151695))) (q (q (w 0x13aa09dc1110b5d 0x2944392810b0222 0x25a2074c0e9033e 0x283c11f413d890e) (w 0x5861588ca48283 0x1b320b4c50f0d99 0x3c20bcc8a9114a 0x14c44e40f18596)) (q (w 0xb243d640538226 0x27720bec3c30782 0x13ac3bd41919492 0x74c0b041978b4e) (w 0x3f403d81618456 0x1a3c4a981ad0333 0x2c84204419d8f82 0x272c5e188b9112e)))) (q (q (q (w 0x145c2b6419f8f82 0x67e0cf88b68343 0x100a0dbcb1f0d49 0x80e09081cf9056) (w 0x44c11ec0370049 0x80c718424381fa 0x28cc1c0819c8407 0x2704521868f0e7e)) (q (w 0x22dc23f8b4912aa 0x22d445c88591162 0x57c0ce424b8086 0x2e52126c15f081e) (w 0x8ac10189630332 0x1e841e383d88333 0x942d284990a1e 0x270451981990e3a))) (q (q (w 0x666323815f049a 0x66447185930fd9 0x2b3451b419982be 0x20ac514425d82c2) (w 0x97403d80971dee 0x3292133c22b0e3a 0x2d2c04b83451dee 0x25e115820304ba)) (q (w 0x143c3d083c71dd1 0x169404b80250932 0xc7a04bc297025a 0xed4397825d8862) (w 0xd5c1cc80e90d02 0x214045835906aa 0x1d8c5868b2d14a2 0x218c04b8a33001e))))) (q (q (q (q (w 0xc8c2df824d11ca 0x674519409782be 0x25c47180e9863a 0x73a04bc15f0332) (w 0x28cc01281210456 0x2d244e08d671a42 0x10c47088f908fe 0x25e021824b012e)) (q (w 0x2e942d182d703d5 0x22dc28b89df033e 0x25fc458889716da 0x1a020ccc8b910b2) (w 0x1474167419f8cfe 0x136402e4047808e 0x14043248135097a 0xb84578405d83b6))) (q (q (w 0x1a1c58c85b10c96 0xf8c247891b03ce 0x9416185030a02 0x1e443ce808d01fa) (w 0x147428b89a30e7e 0x2cb45218d670a0e 0x25546a0877d0b1a 0x4d6021847f1692)) (q (w 0x24f40e4807d04dd 0x1c8402e87e70592 0x141c28e80fd0c92 0x20141ca8cf9004a) (w 0x9242958b4b0776 0x22746c182dd034a 0x57c09a88e510c6 0x1f602180970332)))) (q (q (q (w 0x277c04382c70de5 0xeec1cc810f0b1a 0x21bc48182dd0492 0x1f447188a30d82) (w 0x25c021819902be 0x3f41ca805c80fb 0x265c01287eb0ac2 0x141c69085a3174a)) (q (w 0x14ac38c82c91486 0x11fc5a482dd069e 0x23e4450846313be 0x25c03e88e1116a) (w 0x12242a3407d8086 0x17bc51b40978592 0x2db45a588b6826b 0x1e246678d8c8333))) (q (q (w 0x276c1698dd31466 0x7141a283b9077a 0x69623189811406 0xf4407e82f10401) (w 0x9409685a51872 0x13ac08d41cf8006 0x19b414f811106d2 0x28cc3c482bf1b1a)) (q (w 0x942df81a5039e 0x1c640e2890310de 0xc23189811406 0x1f84089811e8237) (w 0x13d4217842b0236 0x1d443ae879d030a 0x1f043be8cc91302 0x1c1407a849908c6)))))))) (q (q (q (q (q (q (w 0x10c35387f90dce 0x1f400181c5004a 0x226402388c880fb 0x10c4618b2d01d2) (w 0xd4c46388cb10ba 0x158c26b411b915a 0xc012847f025e 0x120c1e884d6823f)) (q (w 0x1b143bc81d90412 0x35408880050952 0x47c24c842f0122 0x1d742318981030a) (w 0x1cfc3a88003004a 0x263c07b40058f82 0x1405587e10226 0x1d443ae81851b12))) (q (q (w 0x118c3e080691302 0x217402185bf1186 0x126445683531196 0x5ec4638003004a) (w 0x1603e811b0e0a 0x15b2023c0471659 0x166438e40699cae 0xe0206aca3300fb)) (q (w 0x2d2452189810e7e 0x11fc07484630f82 0x3b1c5e780a88237 0x11fc08d807d1466) (w 0x46e45c8859116e 0x46e08d865d0499 0x7d4399825d0cf9 0x2141aa83570732)))) (q (q (q (w 0x29445198763161a 0x238c782858d033a 0x239443188b11586 0x594436411b8236) (w 0x2aa433181210fd6 0x34845ae80251466 0x2d246b389c10a0e 0x352090ca8111c2)) (q (w 0x22d447c8121175e 0x378206ac11b11c2 0x1cec0d58ced0702 0x90c15686bd0ed2) (w 0x225c5b688b708fe 0x46e00288b910b2 0x3f423f8d670479 0x8ca090c65d165a))) (q (q (w 0x29433f8399072e 0x240c36088a3174a 0x2cb4043812110de 0x35408d865d0b1a) (w 0x90c596411b800a 0x35408d889d1162 0xf8c4b2411b800a 0x3f41cd85031c76)) (q (w 0x141c28e8517004a 0x290c0e08ba50e7e 0x22d43e08b490a56 0xdcc0d54121869e) (w 0xab438986bd082e 0x2a041a781210486 0x238445a88f91142 0x35600280d50236))))) (q (q (q (q (w 0x46e2d885b30c11 0x6ac3898373082d 0x4862958d95055a 0x4be37f835301d1) (w 0x4bc44c80471191 0x231c465885d1186 0x35606a88ad0dfe 0x335c5c2412f8ff2)) (q (w 0x82c12b89391022 0x118c50182a1053e 0x1a9c51982bf0122 0x1974001859900fa) (w 0x1b9c06a8005025e 0x2449c412f81aa 0xb4c4fb84b90416 0x1b0423185a30dfa))) (q (q (w 0x44c0028599005a 0x35400180250fc2 0x1606a81c5025e 0x223c3b384d10739) (w 0x1442097c2a70b32 0xa7445d82570c02 0x5963f8820b044a 0x69c04382f109dd)) (q (w 0x784270856308ae 0x35043b2847f0a1e 0x1f043a8875d030a 0xc01284631302) (w 0x232c42e88c31192 0x140bdc6ff118e 0x2d4570400581aa 0x1f8c07480811646)))) (q (q (q (w 0x1f0439f88b1116e 0x8ac0db8160816b 0x58625486de81ab 0x1b5c3128a6313b9) (w 0x351c3ac882c833b 0x73e1338a32836f 0x2d2405a89c11166 0x2d645888b708fe)) (q (w 0x8c1d183a10031 0x2dec4ab8b99058a 0x29c35d8a250e2e 0x53c04082c9012e) (w 0x57464a4019829a 0x17ec6528dd31c22 0xf14305834502ea 0x1a0409d875a8103))) (q (q (w 0x9404082c7076e 0x1c6452b822b04ce 0x2a43b8876b1466 0xe8c1d0818319da) (w 0x1f8c0a6814f08fe 0x26c01f881d0032 0x256200cc8b910b2 0x20638b845f1396)) (q (w 0xfc40e80191732 0x11fc45c8531016a 0x128200cc8b1116e 0x189c196819d019a) (w 0x2c643258065060a 0x1e7416182c70d0e 0x147428b87910dfa 0x290c6b389df174a)))))) (q (q (q (q (w 0x6646a084630efa 0x11fc42c88b9160a 0x1965b68897116e 0x3212040c47f0101) (w 0x19fc2d78771011a 0x60c0a7814d19da 0x258c28e8694812f 0x14740d0409b8b0e)) (q (w 0x21c6898b95085a 0x1a0404b809b0cfe 0xe8c1d082c717be 0x20404bc417078a) (w 0x2db4032803f103a 0x14c42df8019112e 0x11fc42c88b9000a 0x4b200cc8b1116e))) (q (q (w 0x1ec0488a33026a 0x8ac227855a80cb 0x15840a582b5025a 0x290c07489a31466) (w 0x1423f8b491382 0x1b1a04dc0190cb6 0x222c395826510aa 0x2594043808d07ea)) (q (w 0x355c1cb854f05ca 0x16c4327864b174a 0xb0c16386871632 0x158438787910e7e) (w 0x359c28e85171346 0x270452187fb0f82 0x16fc04d847f1692 0x6432d80050a62)))) (q (q (q (w 0x29e21288048137 0xd141ac83111c86 0x143c1018024816b 0x384c41080e0826b) (w 0x4d45a58345016a 0x18f417040b58456 0x16bc2b68953019a 0x1e7434086890d0a)) (q (w 0x121c04580850732 0x1df41aa8357090a 0x1d8c4e0800f161a 0x39e40db40cd8cb6) (w 0x208c3e583dd0af2 0x37741e5820b01fa 0x196c4f28701196e 0x51473c40e185ba))) (q (q (w 0x1e74314848f0ab2 0x1b4c10489dd0dea 0x33e434085790e36 0x105c16182c7072e) (w 0x141c070870f078a 0xb742958b4b004a 0x28cc05a889d1b06 0x26c4728863019a)) (w 0x6432d80050b7e 0x137 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1761313),(2,127008224264223),(5,98967590600839),(6,70427492918818678030581896),(7,302087595129411570263327498254),(8,98967590600851),(9,1277980),(11,16617317566365621263935386220306333721),(12,69822328789489949960568863),(14,8523341620242357043314),(15,36876037923889972108320790),(18,1753174),(20,118205755318287),(22,119859250683937),(23,78624142016576),(24,28685426637428042833548296793978912697435499520029),(26,102814673125422),(27,127008022642802),(31,102265118482547),(32,61151627469332490358889753218055208992),(33,14630740083),(34,7140235161609678654624763700576270),(35,20272755416868205827436764801534263327),(36,1360481586175871730802599879683387240822857754),(37,8338914727845095194738),(41,66195551632414177451302935),(45,120406120742976),(46,2576035555139021816679612796717091170876006515),(47,126456119214177),(48,32946660057238310064873515),(49,102262836715553),(50,571989657998204146812994183183),(52,2028448957264014182872991519875106),(54,819722206753185824),(55,121510666362994),(56,708158222963393784590958321686),(57,302086689283777255406192287766),(58,100065759617088),(59,118210990121095),(62,127005875363954),(63,56523849400633970967961614),(64,97019986809787380360544285),(65,155185875094005305429377127048888541528096),(74,663616),(75,3568255360830180315305670684001161021214679069),(77,69822328789507542616375327),(78,11678122127),(79,968391028410359922),(80,172874271308976066349945939643734872352022389005213721),(82,549474892425592864),(83,56221802908615393862598680),(84,247617327702758439407713533983),(85,127005874454574),(86,3837278590188277342222),(87,121510732496924),(88,842269347316768798),(89,1035946122064060530),(91,7563957791725995540616),(92,13024441710228787355670),(93,62870636576515928840306823),(94,86445095576572960602062879),(97,986406528108871734),(98,463042468407366596429923745823),(99,968390482211733654),(102,2332724721746648642931472271147039),(103,34456525915544701768908806),(104,2028471242300489109506482273075206),(105,127243685661941274161635350),(106,69822329095795203936223347),(107,55315034689386229911437448),(108,14351922699557398528015),(109,119309226369078),(110,1035946122198278258),(113,127006143299630),(114,20273059660441714669787307353869385759),(115,824258247879999602),(116,69822218140558399931408410),(117,127006882013353),(118,66196436693304502038814734),(120,1035927981598810257),(121,2398324453952106733582),(122,981886979790856219),(123,1360502003948411046036786891386168318433050630),(124,102816619053134),(125,1908873),(127,1072111387911702669827462397966),(128,8117553798412569755763),(131,117659959230487),(139,3800421136337515970574),(141,24696889392),(143,3813882065300623851546804237466057814866911250),(144,2575891255308277437145155122460780676371439638),(145,71946777681972486200700469567958466566),(148,113652604369888129401233441),(149,963870385950072966),(150,8523413677836462317683),(151,69822993102012417947410546),(152,4501469472580807770126),(153,549492486692266016),(155,6715164335317035778078),(156,16617317558944328220830992646759776284),(158,549492486759325728),(160,117659958984758),(161,1040434330005020807),(162,115457781407833),(169,8338838092425132892174),(170,522480784801194034),(176,1346594981489491974),(178,91282422600917105183825967),(180,36876443819820739317129248),(185,842273745968218226),(187,14362542169),(188,569507428697586409755917074464),(189,981886977643388959),(190,11806735941475494232096),(191,544750443698991235197847158899),(192,1040455771018674311),(194,7018560560293046684669151216394259),(195,69823841746828046554751146),(196,1022603762376443580140264611857),(197,534852967607865303783185719431),(199,648585420309004318),(200,421967084667289578646179748031015021772834),(201,127243980931452988698320918),(202,80273610948641),(203,4206303523861793161222),(207,2028377149487147582856308617043978),(210,38385170361328162354697660512719855642),(213,1288047087694594070),(214,1288047087694594062),(215,1288047087694561294),(216,1288046537603203086),(218,127006881923186),(221,517963990832963606),(222,120410953392282),(223,12550758446),(224,302077016807169557315052625942),(225,986406525491798130),(227,14315123814493904920648),(228,3579082717203257491473),(229,1540279456911474758),(230,6491118808599484406086204083363854),(231,314456633810315176015635724176911082307616),(232,10201727009),(233,1040432131384664214),(234,4501469454986473979918),(235,20272755416868508243386134093430661154),(244,8486340044054143656051),(246,94018043199622),(247,98416089710726),(248,124804368777350),(250,14905419600110310195234),(251,1040455768535548038),(252,1017933924591100018),(253,99515601338502),(254,155185376633514314028650106132539979849754),(256,549486988798509078),(258,226506375299120),(259,549486988664242208),(260,23757373539),(262,71946493673768975580257750110984880142),(263,6899870498173819601010),(267,1040455773099180175),(268,10847144907794660253702),(269,10847144912192706764806),(270,842273747377660018),(271,824242854582894678),(272,31608697297805834958542991662367510551562576609286),(280,8523413684433464967302),(282,8486344547104015368326),(287,100063746129974),(288,1072111384775679615552410804238),(289,1040394189776609303),(297,14228717645),(298,549496336056860710),(303,1342104577746755594),(304,846779546028318867),(305,1017933926738837618),(310,819734300642762767),(314,130568526935393222082887718),(315,8486322012607902048303),(322,826980822059192476722534801422),(323,64987548249131358253826183),(324,846779546632380530),(325,83569393999902),(326,1049459124130234482),(328,304560755936689072120994717718),(334,1360122824748253222),(338,842273747042017394),(339,127008157302898),(340,8043627195683057139855),(342,15533198904253286375446),(343,66497414120943053429628961),(344,833264898855452814),(347,56219293800114207800426526),(349,117269494144196338226946082),(352,1945599024791339022),(362,36875152331533656114061337),(367,57127316186261854995341326),(369,11289920813158069854226),(373,100617462112370),(375,102816485367922),(376,2028456387322359838346022978994186),(378,102816619585650),(379,29319698108431838816362528),(380,103366958025213128301256783),(381,120410080764061),(382,819754100241612915),(383,412439344547089440561368749610893110755334),(387,237501491576880),(389,12765696388745191309338),(391,26297162157928485549760526),(392,6863017558367844589683),(393,8744743097466906697875),(394,69823509705430319588581514),(395,64987289868598143590998151),(397,7969808679346279465096),(398,4501361364196363853850),(400,12618036870511105531926),(403,36874635822700142472200215),(409,842266599142613106),(410,1035946121862733938),(413,127008022519922),(415,576949881779781130929118003315),(422,11437274089914821189654),(429,124257364500594),(430,69521278376613707965841523),(433,39216688530718176048950521532924608662),(445,11585104750433446281227),(446,794823699591872109683300106262),(447,100949106403997718168469518),(448,30512035821975053840924863109280808301809214152731),(450,15435874337),(451,8080525187430506422427),(477,16926990841650492131721238),(484,8338914712451731021991),(486,1035946124077359201),(488,4501523521824589799509),(489,1805998431794724936),(492,240186967199498103152007438358),(496,14228750536),(499,67077189271600),(503,1612415117013213214),(504,15053002578592818323462),(509,6775141875249405942271769353379850),(511,4501401914187947974689),(518,284756435760206032662715162653),(523,1441187618913443872),(524,29319845682374531277381654),(526,257522661221303457866307723295),(527,15638077643),(528,1585386372356235296),(529,537330964634826493988304961671),(530,6863013050369298194547),(531,549489738181656602),(537,4501365885390727536671),(539,1245217),(544,7859263322892843270280),(546,8043613682685285965914),(550,6936818045460960985222),(560,8486321996113079820330),(561,3539066),(564,972895731106128019),(566,1504246261309063238),(567,1504246261309063182),(568,1504246261309030414),(569,1824012830639841356),(571,968358042658750560),(573,1787947744971800582),(576,1666451723256750181),(581,247617025176164644919093821456),(585,549474892694093872),(586,155185875094005305429377127042839549837335),(591,4381461043096104420541146531512456),(593,1342132616232787978),(596,1823976541990764550),(597,3800466171782423117849),(598,12322780866295170981919),(599,120410953375858),(602,120410684416114),(603,542264285352494175162378485782),(605,963886882650996851),(607,103367400792108542871592982),(608,3579064710502268796942),(609,2877944303468249530382),(612,13208904686951492796474),(619,55497297290311987246705503494408912910),(621,3579082724901046706193),(622,1062968823366779037),(623,454633859402235799525011484633345714020370),(624,1585320401323098192),(625,112711351361651),(629,1841990940500246534),(630,45942981607029039908118560),(631,1540279456911376406),(632,1540279456911474710),(633,1540278906820018198),(634,12765696388194831515674),(650,16443154546),(652,2495021138590097237746066364121126),(655,1445708812606111776),(660,14564376781),(662,113643233369846693596069960),(671,111224975884236163906142280),(676,19647258394216945615552526),(677,549456748805799950),(678,14508844000472858901004302),(679,30226576990133590396829724),(680,3288719390),(681,1824012830304206920),(686,931034281038624805823571484751),(691,1747451636638908488),(694,1837523629186318408),(701,19647258430245742634549270),(702,19647110820264355939139598),(704,304568010081983644946330673184),(705,29319845722928921377816598),(706,3579078221848289452046),(708,465523393786755840861655188370248951742470),(709,102816082485383),(710,409860003831472142),(711,465561775529117575924051373723523234783266),(714,127008760848519),(715,1040449725651321031),(716,15504007282),(717,8486051757045760516129),(718,7932937721842857205875),(719,69521167565563020402647137),(720,3800466172332850020377),(721,549469944556175382),(723,23757471843),(724,1035883992542601231),(726,15436898419),(727,1751918947952836614),(730,819722205545103390),(732,56220843407665797922218006),(734,119311441690777),(738,986391135013462130),(740,116010826260627),(741,13208332681418425950255),(742,1769933346462318598),(747,842271545871089778),(750,134705409581170),(751,32946918298133546993516578),(752,14942272545964605792262),(755,124808731189362),(757,8486321985116822626319),(766,4243215057748501389391),(769,6936818045460759527558),(775,950359589014364275),(776,990912327095312498),(777,15089702383366206349318),(778,80273610948623),(785,119859250684000),(786,67133518580783732666232003181521731618),(791,986406529451376754),(792,1103499570611110003),(793,842273746773524594),(795,124259244089458),(796,127558852591730),(800,100617059360865),(801,3837283091039662637073),(803,1179729),(808,15089589791726120427526),(815,986407080079966322),(816,842273197487636595),(822,1441187618913452079),(823,995410979054829682),(826,990912325082046578),(828,411077715827796721407849408258558233034758),(829,3837319114888812216342),(830,14942074387581001416719),(831,14351814606019314769930),(832,14315123789751604543522),(833,2312442300355490579888528234397714),(834,14351832620417824284678),(835,490943492311810092),(837,3449143),(838,120410617782472),(839,3514655),(840,3547451),(841,67077994643512),(842,15052993577442286829597),(845,968391028141899890),(846,981870487184056384),(850,6863013045421294633075),(851,639009),(853,120410617389210),(855,10551947481160811274251),(858,222846737750257574251306500102),(859,14832853192),(860,986400482003206258),(861,3383583),(864,12214599737),(865,7018560508610361091499881717309471),(867,14499591230488700059682),(868,14647165183078376472610),(869,8043618184635646017659),(870,36876443819820739317137440),(871,1783493080054972474),(872,6899902034917157068915),(873,3186983),(876,8782530966035846037480816169443342),(877,3186987),(880,15089887043596923011106),(881,1022662088029581465168818470943),(883,14630469665),(885,3837283081693209870350),(887,968386083359498375),(889,11145065110391280854014566905227059609106540216326),(891,1012721392360838498943123038222),(894,3547447),(895,119859250683968),(897,3416379),(898,1277985),(899,2069053383298060412922936460328966),(900,10551893420373096783894),(901,206715971493944),(902,20272755372294505657447798620347957279),(908,3547457),(911,1801507478564454458),(913,986407080079450226),(915,1837523629186359375),(920,1657451112078770224),(923,1837536275583418426),(924,98968060395688),(926,842274297670066290),(927,3514703),(929,2028466291749516060052333485178886),(931,120410617757896),(932,846779546565165170),(933,842274297670320242),(934,10551929453568162258970),(936,3514711),(942,3514715),(943,8782530970267713599941270992846879),(945,549474892425584672),(947,127008761258150),(950,3440762),(951,3252579),(953,3285347),(954,80273610948638),(955,657601420891791393),(958,3407994),(959,3800389610589764501518),(960,31435871654542306642878486),(961,247617327407619541427951116322),(964,6442835983),(965,129757540212911),(966,4501361364196363853846),(967,124256962101362),(970,68623768606601371560094143344089358370),(971,3579082729849184927758),(974,3416435),(975,3449203),(977,96218878451854),(980,8080651303615517491353),(981,8080642281020750618738),(984,981886975428763675),(985,986407080079573106),(989,4501401918585793077279),(990,120410617741466),(991,127006143504498),(992,3506298),(994,842273747646120104),(995,986406526230118514),(996,1035946124077547667),(997,1040450275608019079),(999,3473530),(1000,6899911046515666509959),(1001,124257364779122),(1002,1693417238478725207),(1003,11437499269896189689875),(1004,2332724718724998253256490438705158),(1005,1017933924859535474),(1007,100953423491586954449510414),(1008,12214255649),(1012,12987210442765882359836),(1015,990912328974418034),(1018,83567246254110),(1019,56523849463694262362439711),(1020,12482723873),(1021,27716902971),(1022,6899911046515666370695),(1028,1022419930287661190),(1031,124259512213643),(1034,6936818044912748806259),(1035,176478864670768),(1042,102262836715616),(1045,7785363769252576936051),(1046,986399382491603098),(1048,102262836715550),(1050,108206793631068027470938150),(1061,69823546729544850863652978),(1065,435613605569727790081648939642937078448154),(1069,837749804301860922),(1071,80273610948672),(1074,80273610948686),(1075,1035948325248360595),(1080,80273610948704),(1081,15503081502),(1082,2398328957002448109582),(1084,102816619536498),(1085,810744151738220686),(1086,1396207697397170198),(1087,8043622688235273388188),(1088,14698561675),(1089,127243648840519516873482278),(1092,842273747041992818),(1093,30225064158939170161885194),(1094,1441187618913378336),(1095,127558852329586),(1097,8560329705972183711912),(1098,6899902032168378056819),(1113,117660227149882),(1117,98967590600871),(1126,963880279071055936),(1128,8080637785666051260531),(1134,990912329042026610),(1142,12987345550754703687712),(1143,1292586425543942176),(1144,986362543080218713),(1152,93468018352177),(1154,8523382168581922218098),(1158,120960977617035),(1159,1017931725836279922),(1160,69520134538887693346193522),(1162,200118431744044),(1164,118761685434439),(1167,196819561537571),(1169,3383655),(1172,97318390079534),(1174,19647110851799450009255968),(1176,15435898976),(1178,549474892694028320),(1179,986391135013396594),(1180,1040449172807925874),(1182,19647110820264355939172366),(1183,3449209),(1185,1585320401323089952),(1186,8043618185731868467257),(1188,119311240405144),(1189,851283145856974962),(1190,14832853025),(1191,3383599),(1192,837748699890663473),(1193,549456748805832726),(1194,28723535963),(1196,1585320400987488288),(1199,12215058489),(1201,29319698112917294823981078),(1202,1504253408134668358),(1203,6715164317722970685470),(1205,3837386686476415598630),(1207,118761685377159),(1209,6899906540717217112215),(1210,119852807954519),(1211,16624574865262352122691598),(1216,3547423),(1217,842259452384034894),(1220,11142297321521979711530),(1223,10551893411576601034759),(1224,1441187618644942880),(1226,14206428078128464511811598),(1229,1040450275608043655),(1230,12618090908207934595091),(1232,1179681),(1233,4501406418336794148896),(1236,11806758416042317692960),(1237,12148154512),(1238,1396151622304153638),(1239,792729752825061391),(1242,120410617364513),(1244,5312873985502729199642),(1246,127008761127078),(1247,2629947),(1248,4501442447133813104672),(1250,93698613726890970654892070),(1252,120409074057373),(1253,3514721),(1254,100617461899411),(1256,3481935),(1257,3837359664877174784017),(1259,11806753976770831843360),(1260,1585320401323098189),(1263,549474892358484000),(1264,3481903),(1265,124807254859944),(1266,3383607),(1268,240186664156269352916145717279),(1269,797222904139358268),(1270,195611453197918226425913270294),(1271,3449175),(1272,29319366044502370287796238),(1273,26599578080260235488083990),(1274,3383639),(1275,11437373169657520111647),(1278,549495785898303544),(1279,549465545972727846),(1280,4501469454986541129742),(1281,3547439),(1283,69521130230665477202558990),(1285,1040432131183337622),(1287,117659958714422),(1288,31133418919791602369683488),(1290,12214280222),(1294,121509793718447),(1295,69518842874931634420178976),(1296,129755929600175),(1297,1288112508703596570),(1298,3383631),(1299,604181233670409089257314836512),(1303,2941271),(1305,1425454),(1310,28991971419),(1311,196819494158374),(1312,3288653839),(1313,549492487027818528),(1317,783693409666990102),(1319,1035930179346415643),(1320,4501442453181932240922),(1322,842274297670213779),(1323,3481969),(1328,12416630957),(1331,226506375364664),(1332,1585315452647899166),(1336,1693416687716180024),(1338,240186966387724243927914725398),(1339,19647258394225192691040270),(1344,119853277724753),(1345,15167873163),(1347,15167774859),(1355,968358042658750528),(1356,19647258430258388293386262),(1357,10551929453568162258958),(1358,990912328639144083),(1360,1017933375103951017),(1364,1040450275608289415),(1367,3449191),(1368,118211594215559),(1372,91269531901977),(1373,86446239315251122252668960),(1375,1914056233065988110),(1377,119859250315291),(1379,15168135341),(1383,3984965147614998290464),(1385,14698520730),(1389,118211594494102),(1391,304559849242337851056201089046),(1396,124807925784691),(1399,12322888965331752706122),(1403,511822898926746058105587992600947309428764),(1404,100617193595030),(1407,29319698144468883111936022),(1410,549474892358475808),(1412,15168397517),(1414,549474892694020128),(1415,29319698112943136233275424),(1420,1657384043480358991),(1421,195611453197918226425913270297),(1422,196819494387782),(1423,9866182799),(1424,1585320400450560032),(1428,120960977617101),(1430,409860003831472150),(1431,3984960644565462278214),(1434,100616656593031),(1436,67077122228280),(1437,67077189337144),(1439,3837359664879322398752),(1441,3984965147614125834310),(1442,100059182391311),(1444,549492486759374880),(1445,4501442451531859689504),(1446,67077122162736),(1451,13577290080341602082863),(1452,96768432914478),(1454,4501406418336794017809),(1455,31435871780642546117820438),(1457,13873626945170107465812),(1460,1693479915943264352),(1462,102266795671609),(1464,549492487027884111),(1465,23878056036510077672480790),(1468,1035911481474351136),(1471,100953275899579284265820174),(1472,100953866267447237009530894),(1473,1040432681274703918),(1475,12618090910408166268998),(1478,3800425631689262620704),(1480,3837319119836950233120),(1482,29319698112917294823981070),(1484,11806956639297712128032),(1488,96218878623889),(1490,549474892694093856),(1492,1396146124410445865),(1495,37177383831479907757850655),(1497,792729753094414482),(1504,1062970472500002995),(1505,12986944727088460570656),(1506,2494966665602476773963215227011086),(1508,3837283091039662768160),(1509,14353179240691772743718),(1510,118211594018951),(1512,8117553796211801292946),(1516,13651612998738408783922),(1518,12618036865563303231567),(1519,15089887047994768236578),(1524,2398346975799809409046),(1529,972895730301067417),(1535,126456119214144),(1536,120960977428619),(1539,14508844018487257410486286),(1544,29319698108421941600968726),(1548,819754099772031030),(1549,3984965147614729855008),(1553,549492487027875920),(1554,3837359667078278545440),(1555,2351226),(1557,1504255607157899278),(1558,981886983817388059),(1559,549456198714441742),(1566,1035927976699158551),(1567,116009685147786),(1575,96768768483467),(1576,23878683266345928916992031),(1578,1022428727588733070),(1581,102816485294234),(1584,120409073991837),(1587,1967611635298214628990811881299983),(1592,120960977551507),(1594,6774572423738361095973112252006470),(1595,1017933375103950986),(1596,3579064710502537232398),(1597,1896079221710397527),(1598,100062068351030),(1600,1040428282691272873),(1601,103366643761299),(1604,12618608874393092939858),(1606,1657451113958088752),(1610,98416425255046),(1613,1035946125889290374),(1614,5436465216),(1620,788224504065474699),(1622,13651540941144370987058),(1624,11031603344631304355874),(1627,11437499272096421175334),(1628,3984857051327128535054),(1631,118207567044679),(1632,127008760782983),(1634,118210788769881),(1638,1035927976296177703),(1641,7932924208287813410846),(1642,7969961829221534875678),(1643,15168282794),(1646,12322888959833724805134),(1649,12617969311018801094687),(1650,968374537145409671),(1652,102265051004955),(1654,1585320401323024416),(1655,5234892847),(1656,4295352335),(1659,837768498281513018),(1660,85767141957691),(1661,85221816000646),(1663,98967590600768),(1665,104576584920183399508426778),(1666,986399381686542483),(1667,1040455773099180166),(1671,827014072463315075702471385119),(1673,24181431311140196295327758),(1676,289712427268365154106101604386),(1677,15168037037),(1680,981868288160776281),(1681,1914087023149891622),(1686,26599578134329822517215302),(1689,102815478431790),(1692,792729753027223687),(1693,8043618185727237677083),(1694,788210208870621214),(1695,788223404620783751),(1696,3383418),(1697,1288114707726852110),(1699,120960977182859),(1702,202317388111920),(1703,1657384043412987951),(1706,102815679758382),(1708,990912328639144093),(1715,549492486692274208),(1719,101167351849095),(1720,126449676247070),(1722,127008760987814),(1723,3837283091039662759968),(1726,6510223390),(1729,12214452281),(1731,1585320401322901536),(1734,10551893420373029634070),(1735,103366643810479),(1737,981870491076845706),(1738,10588867995856011722784),(1741,968375087236792473),(1742,124806650757288),(1754,842269348726972551),(1764,819740898450939932),(1771,968375087236694151),(1772,8080516174183870578843),(1775,8375664084311025746090),(1776,1585320401054588960),(1782,1035927975088218151),(1787,98967590600800),(1797,91284893901607603404111910),(1798,1612415117013073984),(1800,1040432681274515591),(1809,1819486138248028170),(1810,4501469473131100495894),(1813,100065759207481),(1814,10201014327),(1815,828762948495392865),(1817,824254950418817166),(1825,828762946549137542),(1826,166029410254886),(1831,4501523500381562552346),(1832,15436046432),(1837,25233760344),(1839,6491138615640113003696900110884896),(1840,304552896885699772823753670670),(1843,8117346603139205382289),(1844,119857237680263),(1846,986391133134307406),(1851,8117382631936224346265),(1854,1044962121572728967),(1855,166029410197518),(1860,842259452384034912),(1861,6826119564971933376608),(1865,824242854582894622),(1867,13872419971122982297655),(1870,100060793151545),(1877,534845109737661303627906728072),(1884,102262836715584),(1891,102258474082319),(1894,119859250683934),(1900,981886983549706264),(1902,981886985562972214),(1903,15435898944),(1916,29319698108436786014584863),(1922,119859250683982),(1930,1040455771018895529),(1934,981886983012835344),(1938,842273747645841542),(1940,1040455771018879144),(1943,1035947773545898086),(1953,196825936879714),(1962,126458199072832),(1968,6510223424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2554808 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28ca05ac47f1381 0x1942d2800f025a 0x15e4247855b0c52 0x52c1b588290d56) (w 0x196c5cc80e90736 0x1fec387890310de 0xe5c163819080cb 0x2c1420b870d0732)) (q (w 0x19445186c105ba 0x1df438786fd0f3a 0x240c47187fb08c6 0x6432d809b10de) (w 0x30aa00cc0050b7e 0x54c36c84290e82 0x216445c8ec7057e 0x2e44ac406588fe))) (q (q (w 0x225c5b680250486 0x194519807d120a 0x166400288b708fe 0xdcc3a640658032) (w 0x26e38986bd082e 0x4ca05cc6371095 0xa9c05c8025175e 0x28cc00285991612)) (q (w 0x2e6032801900fa 0xb1c043808d0de5 0x386386854b0586 0x1c6435584171035) (w 0x123c0a5815106e6 0x37841ec89630ee2 0x94287807308fe 0x14c00285990096)))) (q (q (q (w 0x1405c804b004a 0x1ce03280190b32 0x28cc0488baf001d 0x2e6481886f00fa) (w 0x384156809b0049 0x228c360804b0486 0x1cc43789030172 0x642cc800500ca)) (q (w 0x223c541828c80cb 0xcec1318337192a 0x4ba039c599006e 0x2c2440281db02ca) (w 0x118c1ac8cf91406 0x270432380a5126a 0x28cc15f88e30b32 0x8bc432409b80fa))) (q (q (w 0x15e40ed8d47025e 0xdcc1b88cf91372 0x2c2403e8a3303f2 0x62c0b840b98b32) (w 0x191c00386b91e2a 0x24e43b38d7508ea 0x253c4e5816512b2 0x2e45cc870f0e2e)) (q (w 0xa9c03e8a3303f2 0x1cc012809b1612 0x142cc88b111c6 0x201203ec01900ca) (w 0x143c04d807d0142 0x142988073004a 0x6403288e31162 0x94287812080fb))))) (q (q (q (q (w 0x22746c1804b0486 0x19445888e300fa 0x6600280190b32 0x10ca032c4b110bd) (w 0x1f60558bf307c6 0x2a5c28087cb00c9 0x2264018881f1a8e 0x94348880100fa)) (q (w 0x14842b0868f0d16 0x1db410384630a0e 0x3ae45a48a430f82 0x22b4465885d000a) (w 0x6446188c91ec2 0x6d41058e448063 0x1dc41f183771406 0x81c4ac84c1172a))) (q (q (w 0x1cc67880250a1e 0x3d8445680050156 0xc400c88c31192 0x1bf443e81b480cb) (w 0x258c3b883e306ea 0x143c103895915fe 0x22640258243004a 0x3d84018859900ca)) (q (w 0x6446488ad000a 0xc615687128033 0x804278850b05e1 0x56c0ab8559091e) (w 0x1d443478d8d0296 0x273474540658f82 0x10940f88ba10622 0x1f7a039c12d0456)))) (q (q (q (w 0x3634032814b08f2 0x1963e0873f0d1e 0x18a42f184e91675 0x1b5c1b482090436) (w 0x69425483bf0ef2 0x1940d1810b0222 0xafc14f82a104b6 0x351c0398a330f12)) (q (w 0x1c3c3cf8a03129a 0xc8c3fd876d08c6 0x10dc01280050b7e 0xc4d087050ff2) (w 0x18c0e2890310de 0x16e2039c0190d4e 0x1cc3f086c10226 0xc38287f9004a))) (q (q (w 0x1102039c019038a 0x2c24097407d807a 0x3aaa04dc599045e 0x127c61f82270f1e) (w 0x166458482a7025e 0x7601e809b003a 0x25346a3867510e2 0x1c1421b81b3000a)) (q (w 0x1cc00c81c51342 0x155c03e877680e7 0x3f4214810118e2 0x6cc678806508de) (w 0x268421b88cb10ba 0x230c3e0873f1192 0x3da032c003004a 0x1eec67183ed093a)))))) (q (q (q (q (q (w 0x19405587e10226 0x351c7b087c10ea2 0x142df88c30af2 0x143c38288ad10ba) (w 0x1cc00180251192 0x1dda032c01900c6 0x15e46a38675003a 0x10dc38281b3000a)) (q (w 0x1cc00c88c91342 0x11fc521400580ca 0x33200cc8b1116e 0x3a00ec8e510c6) (w 0x16cc58c40658f12 0xc4472140738b62 0x43c0d7409b8456 0x2e63e380248143))) (q (q (w 0x3a066c1e30539 0x1a1415d40f78122 0x4860d681cd1cfe 0x158c4d182810d0d) (w 0x378458c8b2108fe 0x1d9445b88b10032 0x22d42ed8d410f22 0x4b60218005117a)) (q (w 0x7209ac0b51585 0x4d60218135063a 0x2a045a4886301c9 0x942408d670a1e) (w 0x396021876d0f3e 0x2c8428b847f0a7d 0x2274452823f19da 0x28cc072859f1152)))) (q (q (q (w 0x35043c88765026a 0x1a02072c043000a 0x4d6561868500e6 0x4d40d689af1c9d) (w 0x82c0f180210472 0xad40e083970732 0x277c1a78417135a 0xc8c16e806d1466)) (q (w 0x35043c8870f01ca 0x1db434587c10d1e 0xd1441a40218086 0xd7441585c90416) (w 0x396021859d1936 0x12645ee83eb0441 0x397c44541358216 0x393c4ef863f04f2))) (q (q (w 0x9407288a316d2 0x28cc04680fd026a 0x2aec2c68b2d0d5e 0x21bc481890711c6) (w 0x1c3c01088f901ea 0x1cfc3478d410f5e 0x1a2c3e0875d0ea2 0x14021876d155e)) (q (w 0x1a1447d86808043 0x8409640e582be 0x145c28e853e8043 0x645a4812d8f22) (w 0x22c423f88b91a82 0x1bac10586a48033 0x2408e8ec7057e 0x176c0f4805f1466))))) (q (q (q (q (w 0x22c423f85a10ffe 0x2db404b4135917a 0x20740408135112e 0x22c423f8019007e) (w 0x216445c80210a62 0x72200cc005117a 0x4cc012403f8592 0x7c08280a6812f)) (q (w 0x9404b850f11d2 0x7200fc05f0b3e 0x7632d89c108fe 0xb1c08783970e0d) (w 0x38420b89ad0586 0x21dc45482dd13be 0x1fec38788e91216 0x25e32d876d0d16))) (q (q (w 0x33b459085170a7d 0x29e039847f1692 0x14740eb87830a7d 0x105c5a583970a2e) (w 0x239444e8d8313be 0x25c2ed891f014e 0x1c3c00e8a33003e 0x2abc3fd87910eca)) (q (w 0x1400c865b0eda 0x219c2ce88708033 0x8040d48130803b 0x1aac2ad848f0852) (w 0x52c0a888290af2 0x11e448a401f87d6 0xf9c6a683990f0e 0x21c52088530b5e)))) (q (q (q (w 0x254c0d680fd0222 0x267451f820b003e 0x203c00e802507d6 0x241c2ed886f0b5a) (w 0x22dc3fd87910e1e 0x2abc3e087510d1e 0x209423186910eda 0x21bc032401d91c6)) (q (w 0x1c9c30340659206 0xe543398bdf0bf6 0x15e431d863f0c7a 0x275c5b489df082e) (w 0x194519801d1146 0x2094481886f11c6 0x1c3c01089070bb6 0x22dc3fd87af0f22))) (q (q (w 0x177a00cc0050032 0xedc6a6860d0506 0x762ed835506ae 0x2324010c0a71185) (w 0x35043c88765119e 0x6600c80051d72 0x1d9445e80a71161 0x25e45b8d410f22)) (q (w 0x38623f838119d9 0x26b204bc005012d 0xdac08780e50422 0x105c0e0827f072e) (w 0x57c43589df069e 0x1db43458d410e1e 0x1a6c03b825281cb 0x3484012821f0ace))))))) (q (q (q (q (q (q (w 0x1b3428785170a3a 0x17c00380150d0a 0x39469d88fb10d6 0x25c07a815f11fe) (w 0x23b2003c019000a 0x1b3445987ef0ac2 0x35043b288b71172 0x39600c8005117a)) (q (w 0x1fa2082c6ab1051 0x12bc3f786ab0ac2 0x5e209acd410eca 0xd540908a331c5e) (w 0x153c2668693068a 0x156424781cb080e 0x3f40d481130222 0x396c25b8561088e))) (q (q (w 0x942878d671286 0x1c3c0a88531026a 0x1a3c6a087af0eca 0x118c50187c10ea2) (w 0x64003814b01ca 0x7c4714121800a 0x12bc0128005120e 0x52c0a881050032)) (q (w 0x1c0a580e50242 0x38bc73b82b0800f 0x1ffc0ed80990c82 0x2a42d08f1d1466) (w 0x1bc092847f09b6 0x22e4797805f1162 0x2bdc20b40e590b2 0x1da41618719127e)))) (q (q (q (w 0x22e46768c250ee2 0x1b2c11b88b110b2 0x76c0378e771cce 0x5c01f87ff1e3a) (w 0x64072889716da 0x216445c87b10296 0x22d429e85450bb6 0x140038f2f185a)) (q (w 0x22cc50888b0802f 0x147978017004a 0x22dc00388b50a86 0x18041d98362802f) (w 0x111404f8361179a 0xd041758ed90562 0x19040928ce50b42 0x28cc07a805f1502))) (q (q (w 0x30b4561806f175e 0x197400c80051e5e 0x169c7a18502807f 0x184c32b877b0a0e) (w 0x3f40878923127e 0x105c54c870f0e26 0x176c01f8d3b128a 0xdd40028f2f0032)) (q (w 0xfe32e886b06e6 0x3d44ba8a810105 0xfc0128ac307d6 0x3cbc00b865d10d6) (w 0x5e0038019000a 0x22c423d808d13e1 0x20740a7814d0d9e 0x1aac07e8429116e))))) (q (q (q (q (w 0x14c425787c70c5e 0x130201fc8590296 0x27e287847f18ce 0x22f445883eb116e) (w 0x1c00b803f004a 0x1f1a01fc0050032 0x6a41be40e5879a 0x4160a583c314ee)) (q (w 0x293c67483eb013d 0x11fc0d483d88243 0x474402413598f2 0x4ee1a283591c5e) (w 0x7d451982c30209 0x2e441aa83570276 0x239443185db0952 0x123c214813511d2))) (q (q (w 0x4842bc86ab0ab6 0x3944788015004a 0x55c0ad814b00be 0x141bb83731ca2) (w 0xfc00b80070032 0x3f408980b881cb 0x2e66e4881b1532 0x2562082c9d115dd)) (q (w 0x1d9420b812198fa 0x32243a989f50e32 0x2fa445141358a1e 0x123c012813500a6) (w 0x2e42bc86ab0fde 0x5441ba837301ca 0x52c0038017007e 0x2a2003c019000a)))) (q (q (q (w 0x216445c8ec7178a 0x254200bc8b108fe 0xd7c1588bc90132 0x28cc7178641068a) (w 0x16843ff811d002e 0x176c458805f08fe 0x741e1403f917a 0xfc72840b98e1e)) (q (w 0x1454339403f916a 0xc5c69c85ff19ee 0x3960788c4f10b6 0x147452b89cb0081) (w 0x2e4438a87170a2e 0x10623f85db082e 0x1be03780b301c9 0x1bc01288b303f9))) (q (q (w 0xb2478e8041072a 0x1ffc5e48a33056a 0x22e4255847f002e 0x176c01f8897116a) (w 0x2db445b88b1117a 0x25c00c8007007e 0x141c5ca4017800a 0xac201fc07b12de)) (q (w 0x8a4672834105d6 0xb0c379406f824a 0x25e3868087058e 0x13d4480846707cd) (w 0x238c498848f04e2 0x17c64d861511f2 0x39619a807b00de 0x23a447288630039)))))) (q (q (q (q (q (w 0x1c3c18e888d1322 0x28ca0a6cd410f22 0x1f043ae814d01ca 0x309c0d581ad01fa) (w 0x38bc32082b081cb 0x1c00280e4829f 0xbac1a140e58032 0x2c720a7c641029e)) (q (w 0x21bc1f58087032e 0x28cc0a7890711c6 0x3f43b68aaf029a 0x1ec4a9810b0222) (w 0x943e0868f035a 0x6400280e502a7 0x11c47f40e5800e 0x29c03988771152))) (q (q (w 0x11e6a087910eca 0x29428b851d00d1 0x218c3668a51174a 0x23a44708d8311ca) (w 0x240c04b4047808e 0x2abc48385db123e 0x1a3c0d6801b0eda 0x228c47189530f82)) (q (w 0x6400280e5008e 0x53a023c007002e 0x17c1e6847f007e 0x3c145d78a331ca2) (w 0x2a0424a89f2807f 0x941f58e5112ea 0x21ac7978f05007e 0xe5c68c403f8cba)))) (q (q (q (w 0x195c20b86530996 0x1aec49f870f0bb6 0x21ac0d6893d0d7a 0xeea034c65d11f6) (w 0xe5c1cc82c7033e 0x2a040208bc906da 0x176c32e88fb10d6 0x1a478280870c46)) (q (w 0x3cbc01f8edd128a 0x1c00b8047000a 0xdb41dd40178032 0x534519403f8af6) (w 0x1a3c0d6807b00de 0x3f42578c9b0f82 0x64002815312a6 0x31a023c017000e))) (q (q (w 0x2f4421a85e909ba 0x105c35b8747072a 0x1f1c3d98adb01ba 0x1a625780c30096) (w 0x30f445281691145 0x5c03480250e9a 0x3f46a0870f0032 0x11c4a987c10d1e)) (q (w 0x22da023c007000a 0x17c45b409781da 0x1ec7638a3300de 0x29645884af012e) (w 0x13242d387730e3d 0x3760d686bd155e 0x11ec459810b13e5 0x23401288590d9e))))) (q (q (q (q (w 0x941f580dd010e 0x14c445e88b1014a 0x17c0e1806e814b 0x1a34063406f9ca2) (w 0x17c1e6869b00ee 0x2ebc7308789143e 0x31e257806f1466 0x394402f88f11bc1)) (q (w 0x6b406ec6bb0eca 0x23c409d8d9481cb 0x39845198e5100be 0x53a072c1ad01ca) (w 0x28cc72880dd1446 0x29d206ec07b0122 0x17c47880fd0276 0x2e209dce51029e))) (q (q (w 0x2e635f86bb14ae 0x96444689bf06f1 0x1bc40fa82e30732 0x2e40d5810b0cfa) (w 0x23c45c6835506ae 0x28cc15f878900be 0x23a447288630276 0x94072807b01ba)) (q (w 0x140528323018e 0x5c00c8047000e 0x3f401f8096814b 0x1aec387834f00d2) (w 0x25e06184af035a 0x33b4283856111b9 0xfc45b80b99bc2 0x1c3c3b2806901fa)))) (q (q (q (w 0x3152034c0c3069e 0x141464d87470072 0x1aec0d580fd15b6 0x1ec0488a3300d2) (w 0xe6257804b012e 0xfa034c50f1bc1 0x1a445b88a30d82 0x14c0d586bb0eca)) (q (w 0x1c0028039004a 0x6400b80a5008e 0x2b6c3d488048073 0xfc07e81030f66) (w 0x12bc061834f1162 0x360c029803e80d3 0x9400c889d1162 0x11c003803900d2))) (q (q (w 0x1e00c8017014a 0x233a00bc0991465 0x35043c887650042 0x1c46486ff000a) (w 0x947aa809e8043 0x12bc35540399186 0x52c0a8881f0072 0x4b45214039915a)) (q (w 0x383201fcd411692 0x12c28285a507c6 0x28cc0d5806f01fa 0x1d9467889811246) (w 0x12bc05c80ed0ee2 0xfc00c80210072 0x1446788c31ec2 0x258a023c0071196)))))))) (q (q (q (q (q (q (q (w 0x92025c50f092a 0x3d8401c804b008e 0x22b442e80191186 0x23240108005119e) (w 0x4441104007800e 0x17f41f58185097e 0x1d743a8873f0d1e 0xe1403186a70f82)) (q (w 0x714481886f000a 0x1b9c0038003004a 0x144c3a14019800e 0x69c04680871c4a) (w 0xc01284f50262 0x10ac2398b628043 0x1ebc213830b0922 0x1de43e0875d1a82))) (q (q (w 0x2f7201cc7730f4e 0x259401084730a66 0x1d4439f87790072 0x941f587c10eba) (w 0x176c58e85a70006 0xc01288e307d6 0x714481886f0dce 0x14fa010c76d155e)) (q (w 0x1d8201cc3cf088e 0x82023c56f07a6 0xb400283850032 0x6600381c501ea) (w 0xc012851307fd 0x9400f86a68043 0x7e0e283850006 0x1f6430b84790251)))) (q (q (q (w 0x6c44c784f3010e 0x1ebc3c88003004a 0x1f043a8868f1a82 0x1f40ca402d8042) (w 0x10a40808c710aae 0xb407e81a70262 0x1c1421b81b31a8e 0x2bc481886f1342)) (q (w 0x2c742ed81c50372 0xe141f5876d155e 0x169a016c003004a 0x11e4025c4730ef2) (w 0x123c2ab842908da 0x1d4439f8e2509e6 0x1db45578b1d0f82 0x14e001802507d6))) (q (q (w 0x337423c804b0ab9 0x16940168053034e 0x9447183eb163a 0x1d4439f8d410f5e) (w 0xc3b68aaf0f82 0x22dc00f8903070a 0x7140dc80af000a 0x7147288019000e)) (q (w 0x5ec00cc005000e 0x69c1bf401f800e 0x233c3e08e250e7e 0x230c01288c90a1e) (w 0x1e5463d402d8006 0x12e28787910f26 0x281c3a78a411a45 0x230c28788cf0642))))) (q (q (q (q (w 0x82c3bf40539eaa 0x14c07e81a70076 0x2fc05b848d082a 0x176c0258731056a) (w 0x351c42f803d1ec2 0x18c02d85790cea 0x6cc4618f55005a 0x14467870510ba)) (q (w 0x6446489a1086e 0x14c40038003004a 0x39fc36c4007803e 0xb1c1e240199406) (w 0x234050401f8696 0x26045bf81ae805b 0xee3b28a250ee2 0x14e3d18e3310f5))) (q (q (w 0xa12034c22f1cf9 0x165a03ec7c10e7e 0x21e2808503094a 0x14a4153408d8b7a) (w 0x93c20f80be812f 0x174c6ba882d007a 0x2663b38d07042e 0xfb4671844301a1)) (q (w 0x1d443dd8b7107ca 0x137c28480570f82 0x30bc39f81591856 0x290a02bc1130f82) (w 0x4f201cc4850072 0xc0c067409f8a3a 0x8540458331065e 0x12a471140a1809e)))) (q (q (q (w 0x754500805504f2 0x296084810f0352 0xe66a087910071 0x1bf40d580a1035d) (w 0x173434b40a19302 0x1cc63a40938126 0x142423f8ced07d6 0x35f415b40af8a1a)) (q (w 0x2e62588468816f 0x156c2478bd91505 0x2e43ba843b0aae 0x2134424803e817f) (w 0xe42b340c790e6 0x33e04f86cd0a2e 0x94426899b017d 0x141c42480b7007e))) (q (q (w 0x1db43cf88411692 0x20c46be8a430ac2 0x20e1f58082817f 0x28ca068c1f103ed) (w 0xaac51940dd845a 0x3d61598a3281cb 0x28ca080c22b1465 0xa5c4494111859a)) (q (w 0x4b65108a328253 0x8c209dc6d11465 0x3204519413d852e 0x53e5d98a32829b) (w 0x2720a8cc771465 0x1eac519409d852e 0x55e1308a3282a7 0x28ca0adcddf1465)))))) (q (q (q (q (q (w 0xa5c525415d9bb2 0x5966da8a3282bf 0x28ca0b4cf291465 0x313c5194171901e) (w 0x5e650e8a3282eb 0x28ca0bdc2970f91 0x34fc51941839742 0x6465058a328317)) (q (w 0x28ca0cac78b1465 0x363c51941979a36 0x6764b98a328333 0x28ca0cfc3871465) (w 0x2a8451940b18162 0x68e69e8a328343 0x24420d2cca91465 0x87451941a7852e))) (q (q (w 0x6ae2128a328353 0x28ca0dbc20f1465 0x50c51941c18b16 0x61e0c38a328287) (w 0x28ca0e1c6411465 0xf2451941c9862a 0x75611a8a32839b 0x28ca0e9c1d31465)) (q (w 0x31451941d7855e 0x7662cf8a32818b 0x28ca037c06f1465 0x14c51940d581aa) (w 0x26e04d8a3280a7 0x92078c0f11465 0xc340fa41db8006 0x105c01c85530586)))) (q (q (q (w 0x14741e2801f0ca6 0x1c3c3d781db0a2e 0x20c43fd89fd1672 0x20f442488331076) (w 0x76c01f40398bb6 0xbe42c7403f93fa 0x272c6f084e103b6 0x1ebc3db8a2513ea)) (q (w 0x204a0f0c5db0cae 0x10446e839b0af2 0x141c28781db1086 0xfc766865d03c2) (w 0x20ec01c88411afa 0x213442388491066 0xc8c0038a15107a 0x33c5578bca8073))) (q (q (w 0x1fb201fc5db0eda 0x9d2067c6470c86 0x7862ed89910e32 0x9ec12f80cb02c1) (w 0xcbc028801b03ca 0x28044c48cb70656 0x6e15f866d042a 0x4da065c0071075)) (q (w 0x211a0b0c8470a1e 0x1441d4137826e 0x158405f805c83cf 0x141c14580fd1026) (w 0x168c1ca839b1486 0x259c6be8137031e 0xc8c50a8847107a 0x196c16e8039000a))))) (q (q (q (q (w 0x230a02ec03903ce 0x9205fc8c90266 0xc8c0f3865b02c2 0x17602e8039000a) (w 0x1734363839906f5 0x18fc4e282190daa 0x1bf408a810d0bc6 0x168c59d86930e06)) (q (w 0x143c16e877d08c6 0x1740ed85bf108e 0x20f441d8323142a 0x1441888491066) (w 0x13c727405d8072 0x8340fa829b0952 0xe641cb8cb71752 0x124c37e8115021a))) (q (q (w 0xb7423185a303b6 0x21244188763057e 0x285441d883d1066 0x17401c80050646) (w 0x223c1238128809f 0x22ea02ec59901f6 0xc6c53080fb848a 0x13c4394129828e)) (q (w 0x12ea002c039000a 0x1aac0cd84d901de 0x1f545b440398af2 0x35043c8801c809f) (w 0x20f44268b0d0ec6 0x3be00388331092 0x4ce483817709d9 0x2d740ec81cf0fb9)))) (q (q (q (w 0x2dc5a4847f004a 0x20f442088471062 0x2de00280071072 0x1bc47880830049) (w 0x17c42680c71d9a 0x2104423887308fe 0x1c41c883b1066 0x20e2037c0b7000a)) (q (w 0x1ce2041c005000e 0x3540c881d30306 0x140c01240b78202 0x1f407e850707c6) (w 0x20f40af8b490866 0x23247b08cf11186 0x31e03780cb0cb6 0x210206acb810541))) (q (q (w 0x32c32d8847016a 0x31e03780c7000e 0x2cfa065c0071079 0x17c2ed8ecd11e2) (w 0x2134420847f01de 0x1c4238873057e 0x1bc06380830196 0x20e07f82c080df)) (q (w 0x35c00481a300a5 0x143f0811d007a 0x1974025403d8366 0xafc2cd860d00c6) (w 0x26846be805f007a 0x76c42384370e0a 0x20ec03780050fc2 0x176c420883d1066))))))) (q (q (q (q (q (q (w 0x2da01ec007109a 0x6ac749809b06c2 0x692025c0050fc2 0x60c02581d70222) (w 0x10dc00287e10202 0x182002c87300de 0x82c2d289ff07a2 0x72c1f185d50ba2)) (q (w 0x354044808f0fb2 0x2d5c1f3844b0bb2 0x1d442b08005057e 0x308c3c889e113a2) (w 0x1fec3e787c10042 0x20cc41d887300c6 0x35f4420883d1092 0x1bc0ed88470a1e))) (q (q (w 0x1bc4d0803d000e 0x1e02f8870800b 0x1dd201ec3670009 0x12e00288951a86) (w 0x9402583131905 0x75403d813103b6 0x17e42148171032a 0x12e00281bf0b5a)) (q (w 0x22540ae82b51a99 0x17ec0df804b0012 0x142d688c3032a 0x118c3c88981119e) (w 0xa437b404b9a82 0x1e6c7aa86951302 0x2c645a18acf0a3a 0x230c465885d1836)))) (q (q (q (w 0x2264382881f1dbe 0x10a4025883d1192 0x6542fc85fb18c2 0x12e00281bf0b5a) (w 0x3d4105803f119d 0x232c464805b0e0a 0x12c00281bf18c2 0x248c7b0820480a7)) (q (w 0x169c10582b50b8e 0x1dbc2ed80f516b2 0x1b3c46488cf00b6 0xf400281bf0a62) (w 0x622025c04b00a6 0x274c3c88f550a0e 0x1ec15a860d015a 0x230c7b089a10fca))) (q (q (w 0x70c0b28d3301ca 0x232446785db00be 0x140df804b107a 0x2c643278b488097) (w 0x1e444d48d830d82 0x14e0028d410e1e 0x181c31f863d0f05 0x24fc52b870b191a)) (q (w 0x26a42ed87130e2a 0x3a7443188e511c6 0x142d681950bf6 0x940148c2a80b7) (w 0x2d0c3c883eb144a 0x1c9a030c5db1632 0x1bdc237870b0c7a 0xa435d8a25127e))))) (q (q (q (q (w 0x26a4012870f0e26 0x21bc41486c1018a 0x18445188471206 0x14c02d80050e0a) (w 0x6542fd85f90852 0x6fc2d68c610e0a 0x26a2029c0050096 0x20bc1a7805b8102)) (q (w 0x242c474890700c3 0x318438280531152 0x1402581bf0a62 0x1b040538d8280a7) (w 0x6fc63087051352 0x35043c887650e1e 0x5ac4f54063800a 0xe2c1c98395033e))) (q (q (w 0x26a2037c005037e 0x18c38288a9069e 0x1c3c02581bf18c2 0x752031c0051a82) (w 0x1aec37b815300f6 0x26a4062870f11be 0x227442088631046 0x92047c0051b06)) (q (w 0xf8c1f585070cbe 0x26e2ed8b2f1836 0x30c1a7805b0025 0x2c3a02dc0050a62) (w 0x16c012850f07d6 0x17ec2d9812d0852 0x3184002809b08fe 0x18202dc005037e)))) (q (q (q (w 0x394402d88a91216 0x1c143b785a7011e 0x14c463086cf0e6e 0x18c029804b037e) (w 0x191a029c03d000a 0x1e443e2860b0222 0x1415a8d4100de 0x7041a287fc80b7)) (q (w 0x394438c805f1352 0x17ec0cb8d4d0f36 0x18600285ad032a 0x241c474847f1971) (w 0xad4382805b00c2 0x394630842900f6 0x17e40cb85fb1a66 0x6fc2d68195039a))) (q (q (w 0x12e00280530096 0x1d240d482f51295 0x140df80530096 0x1aac2f68bc08097) (w 0xebc17d89c90af2 0x12029c00502d6 0xbbc002405b85ce 0x18e1d4800480c3)) (q (w 0x12037c3a70009 0x9cc002408f84d2 0x2b60df80048137 0x1205bc5d70009) (w 0x5b400240c582de 0x32e0b58004818f 0x1206bc3890009 0x58c00240ef82ce)))))) (q (q (q (q (q (w 0x4de1c580048263 0x120a9c38f0009 0xe3400241618722 0x5961d7800482c7) (w 0x97a0b3c3930009 0xbd4002416b807a 0x5be179800482db 0x120b8c3ad0009)) (q (w 0x295400241838756 0x63e31980048313 0x1cda0c8cc010009 0x4b40024195807a) (w 0x65e54e8004825b 0x120cdc3330009 0x544002413b8276 0x67e699800482a3))) (q (q (w 0x120d1cd590009 0x1f1400241a598c2 0x6fe3e880048357 0x120e1c7490009) (w 0x341400241cb8e96 0x73e01e8e0a839b 0x120e9c7fd0009 0x1f4c002415782ae)) (q (w 0x56e0ad800483af 0x120ecc5c50009 0x57400241e78fb6 0x7a6308800482bb) (w 0x120f5c03d0d69 0x3a2400241f19cda 0x7e6301800483ef 0x120fec9830009)))) (q (q (q (w 0x5e400242019012 0x80e444800482f3 0x12102c87f0009 0x6640024207902a) (w 0x8366aa80048333 0x12107c9a90009 0x3e4002419d833a 0x8464f1800481f3)) (q (w 0x1210ccac70009 0x2254002417382e6 0x87e01e8682843b 0x1203fc07f0009) (w 0x198400242218fee 0x2c60588004844b 0x120d0c1a10009 0x243c00242298552))) (q (q (w 0x69e0d380048457 0x120d4c1a90009 0x6dc002422d8f7e 0x8c649b8004836f) (w 0x120e0c1c10009 0xd6c00241438286 0x61e0c380048467 0x1211acc5b0009)) (q (w 0x1cf4002423790f2 0x5fe0bf80048473 0x128a09cc03d0271 0x724002423d807a) (w 0x38e07180048393 0x1211fcf250009 0x7540024243854a 0x91e17d800483ab))))) (q (q (q (q (w 0x48a01ac0350009 0x11340024123807a 0x2f605e80048493 0x12125c2890009) (w 0xf4052400580e2 0xf601e80a080e3 0x286012850f1911 0x16b4025813b02a1)) (q (w 0x3845e18048814b 0x217441e88cf0d9a 0x226446588c3118e 0x35043b284631302) (w 0x12604f87c10e7e 0x514323851f02f9 0x19c0f78017005e 0x6842f38669025a))) (q (q (w 0x59c0cd8395006a 0x12c0b282050e0a 0x2b40a98171046a 0x5d40db402f814a) (w 0x2324067818b0222 0x81401786c11262 0x54c0b281710e0a 0x29402580ad046a)) (q (w 0x1ce03988e4805f 0x20f204fca8302a1 0x27a052c83913be 0x33e017804b0b5a) (w 0x360c1a780a71151 0x118c38c8049041e 0x12c6a087910eca 0x179c09b4049819e)))) (q (q (q (w 0x7541068ab10422 0x2f403d8025033e 0x361a070c0ad035a 0xe540b284170d3a) (w 0x1ac0bc843c8277 0x32342fd812d0ce6 0x66409b82b50bba 0x295c38787650276)) (q (w 0x52c07086bf0d76 0x4da035c09f015a 0x3c41088c1900c2 0x2b403d826d041a) (w 0x6b429c88ee80f7 0x228444e807b1a26 0x27c0a5806b18fa 0xe5415a819880d7))) (q (q (w 0x20f42ed80411792 0x21044268d7d142a 0x12403588391092 0x106067802f0096) (w 0x160c3a785390209 0x2c43dd81130642 0x2684287847f07d6 0x76c1c286e70d4e)) (q (w 0x10602580410fc2 0x232435d870f041d 0x27c2d680e10d82 0x37da024c8a30296) (w 0x83409b85ad00c2 0x5c056809f01e2 0x1c144d081f702ca 0xbc02088470092))))))))) (q (q (q (q (q (q (q (q (w 0x19442a740178096 0x704100402f8ada 0x2bc6f040419b26 0x27c54380348093) (w 0x18602585ad02a2 0x6a40e18211013d 0x12c05680610406 0x5c40ab4017802e)) (q (w 0xb46c140118022 0x44c37e89f70246 0x9c015819e805b 0x4fc08881d0804f) (w 0x6340c1815b1b3a 0x6aa015c1b300de 0x2c7a025c1111252 0x5c008814d0222))) (q (q (w 0x2b410e8235006a 0x89411a87388023 0x5c00880e2806b 0xd601a81668023) (w 0x18625a866f03d1 0x3bc0fd8165040d 0x34400b406b8262 0x1be00880c5018e)) (q (w 0x57411280eb05a1 0x3d401981430022 0x1bc00b80ad01ba 0x44467d820c80df) (w 0x32b4282407b829a 0x254c3be80fd0f3a 0x9405e8140815f 0x1f0434780a5015e)))) (q (q (q (w 0xad4169819f15d2 0x8440cc81370452 0x27c2d280430296 0x2b403d806b00de) (w 0x81a03dc0170022 0x39a40a781651356 0x1bc03d80090286 0x1be0568011002e)) (q (w 0x9c4d5802b040d 0x27c0a781c90082 0x32c09880ef00d6 0x2b40088705002e) (w 0x38c00b401180de 0x3c545c140118022 0x9e0808169137a 0x325403386690259))) (q (q (w 0x36740ad8af91ade 0x12c4d58153051e 0x67c056818701ca 0x5c0088101004e) (w 0x17542ec8bc88057 0xcc1a289a10c8e 0xac0ce8cfb0682 0x3940c382b50096)) (q (w 0x40405580ad033e 0x4600b8011004e 0x44586801788c2 0xae15f8a76804f) (w 0x2a6c3c4813519e1 0x1c644c0888d107a 0xce01280a10ea6 0x106258828703d9))))) (q (q (q (q (w 0x22a45078a111139 0x1d2019c0250066 0xcc01480410056 0x39442f88559091e) (w 0x26c2d686690cd6 0x9c12b839515a6 0x95c1ca81650e0a 0x1b400b40278022)) (q (w 0x1e5a015c011002f 0x18741f7850f0122 0x248c72280a11bda 0x1dc43b28a0313ea) (w 0x940158e511286 0x65c21485611936 0x37c00481cd136a 0x440b182fd0c1e))) (q (q (w 0x2262004c02704ae 0x33c47aa883d061e 0x95c00b4027804a 0x5e00880090086) (w 0x118415f89890709 0x443e789e104ae 0x5c00480430fc2 0xa7c4c485ea8013)) (q (w 0x6b200bc2bf053a 0x233c44c803380e2 0x794036815f19e2 0x1f0434785b50056) (w 0x33c4019854a8057 0x16f448c8a3e8067 0x20040128aaf0083 0x3f408181130dca)))) (q (q (q (w 0x33c410a89951c8a 0x4441e88cf1132 0x1c3c1a789908097 0x72033c017129e) (w 0x1d7c6288a770f36 0x2294454889d168a 0x19e15f806710aa 0x20e450a82150a31)) (q (w 0x12c15f8067109a 0x24008802b09c6 0xf8c23f877e80cf 0x3f42de85031192) (w 0x10744f68801004a 0x4444c82151636 0x154689406b8bb6 0x183c0b3405980b2))) (q (q (w 0x33c446188c901da 0x440158043107a 0x204483406f8012 0x42402a81eb1216) (w 0x24f46f682150426 0xd3c4c888750afa 0x1c600882bf03ca 0x1d66c189e911c5)) (q (w 0xa414d8091004a 0x19c015865900e2 0x1ee008806f057e 0x1e6c3068c7d1145) (w 0x2d1436c80818bb6 0x79403d88a51152 0x4403782bf00ce 0x285410a81e080cf)))))) (q (q (q (q (q (w 0x1bc033884d1072 0x13a015c0110056 0x176c19882550c32 0x20f44678113042a) (w 0x1db43458d410f5e 0x1b0400d404f8022 0x1f8400881c5120e 0x213450a801a80cf)) (q (w 0x2784345804f00ce 0x35043e7876d0e1e 0x6e3f081db0022 0x183c0b081650e09) (w 0x10c00d404f936a 0x26004802b009e 0x6e13d8cb1039d 0x1cd41f183fb08e1))) (q (q (w 0x3f402a86e30a06 0x26442be893d0e1e 0x248c2e5402b857e 0x2644496870f0c3e) (w 0x32c411e404f842a 0x2174019406784fa 0xce3e0868f119e 0x1be3e789e1002d)) (q (w 0x1ee44c8b45001d 0x27e16b83470655 0x76c08984bf0d4d 0x1b9c1c287c10ea2) (w 0xc38281650072 0xe2050c1b3086e 0x6cc382843702ca 0x16a400840398006)))) (q (q (q (w 0xaec33f832e814b 0x2394431809f13be 0x1db43458cf11b06 0xca055c0850122) (w 0x2411a825700de 0x6c14e40338022 0xafc58689910696 0x2124426883d042a)) (q (w 0x2418080331066 0x1f3c4f08d410e1e 0x1ec41c40338022 0x440198855114a) (w 0x1be10a89fe8067 0x1f5a03dcabf0f9d 0x1c414f40ad8212 0xd3c4c8870f129e))) (q (q (w 0x21340528011119e 0x29415f88ce814b 0x10440040a58022 0xd60ff80348083) (w 0x94020834f0789 0x40c0898aaf0e1e 0x1534372894f01fa 0x4410a8ad30542)) (q (w 0x1d446140418086 0x1040148091004a 0x21d2020c011042a 0x4410a883d142a) (w 0x20f450a804e80eb 0x1d401480251ae2 0x196405280110082 0x25402c40418066))))) (q (q (q (q (w 0x1b74461804b02d6 0x232c15e82b90d92 0x44569830110ba 0x33ba025c011057e) (w 0xcc021804b0122 0x154402080110012 0x202019c0110082 0x42020c8a50032)) (q (w 0x10444c404b968a 0xafc44c40418022 0x22a441c804b0082 0xce00880330083) (w 0x154201ac0350011 0xd412b806f0142 0xcc1c287e10022 0x25340bf8704806b))) (q (q (w 0x2403180350086 0x5aa004c0330366 0x33c4722888d04f6 0x37b4431867d0dbe) (w 0x278408481ad010a 0x1f3c4a9868f0e1e 0x4418e87c11a82 0x5a019c0090296)) (q (w 0x278400888cf00e2 0xafc01340358d7e 0x8544bb82a10c42 0xcc32c8011006a) (w 0x1d3435f89e10226 0x12e004814b004a 0x7c04f80ad0cf1 0x2394431888d057e)))) (q (q (q (w 0x2440458cf11bda 0x1a2c4f0870f0096 0x1d3435e86bf0d76 0x240a58011004a) (w 0x1ac3778e2c8097 0x12b41f182bf10be 0x95c2fc842919de 0xd410a82a10546)) (q (w 0x6b435f89e113a2 0x44584804b0052 0x31406386590296 0x16b400480330086) (w 0xa7400d888c8013 0x27c00dc2bf003e 0x1db438789e10d16 0x21244198d410f9e))) (q (q (w 0x6c0338816803f 0x12200dc2bf053a 0x253c39f89cb0f22 0x211c6be801b0dd2) (w 0x35c4027834b068e 0x1d40148089004a 0x20f400f86591082 0x20cc424884d042a)) (q (w 0x4402080110012 0x794066885c8013 0x2ac14c89de8037 0xa8200fc0911186) (w 0x16d40084033864e 0x1062838a68806b 0x1adc3de890d19a9 0x17642ea83f709f6))))))) (q (q (q (q (q (q (w 0x10404380fd0326 0x1c5c4e587130086 0x126008883d1322 0x12e4238d7d12b1) (w 0x95c27180491086 0x82c4a789cb053e 0x264443a870f0e2e 0x20f458282bf142a)) (q (w 0x12642080110012 0x17644a78a2501a9 0xafc4c88d770e1e 0x1c5c4e5804a809f) (w 0x210c41e8a151322 0x12400880350052 0x10ec04d85f4806b 0x12e569808c8093))) (q (q (w 0x152c50182bf0065 0x232019c01108c6 0x11fc12b880b09c6 0x3f4081804f18a2) (w 0x15f202cc0430022 0x4402c8063857e 0x138c06b822080b3 0x162033c04315a6)) (q (w 0x12a02cc033069e 0x130c402814b01fa 0x33bc6c180f3127a 0xcc021801100b2) (w 0x2642019c009006a 0xd3c54d86bb0e1e 0x4401a8033004a 0x189416b86808067)))) (q (q (q (w 0x1c9a02cc2bd0572 0xca43058629092e 0x16403d82a1047a 0x13ac3bc86df0412) (w 0x231c35785e10cfe 0x1e7c0a588010096 0x260407e8109021e 0xc7416a87911406)) (q (w 0x3504231854b0eda 0x232c42e85bf0022 0x23243b2842080b3 0x6b406886bb1336) (w 0x12c0a580c7018a 0x1ae07e81031002 0x82c2ec86051a1d 0x15b2037c9ed0326))) (q (q (w 0x27c459085170886 0x1b8446484191822 0x217400882b900de 0x1afc4e886bd1196) (w 0x1be0d786bb0eca 0x64c2ec8c9d01a9 0x1afc4e889e10d7a 0xd402c8011035e)) (q (w 0x33b446440758012 0x23454b81910ac2 0x95c27180751c5a 0x1aec3b2806f180e) (w 0x164021806b035e 0xcc4618011006a 0x3d844ac40598012 0x2a6c35d87651192))))) (q (q (q (q (w 0xd40198059004a 0x34c28788e28067 0xf1401287130226 0x7c6778d830052) (w 0xd4019809119e2 0x1340b5401f8022 0x2e434080d10db6 0x38ac1aa827b1336)) (q (w 0x15f42a48c070476 0x19c04380fd16e6 0x440078043057e 0x86c000816a801f) (w 0x9ec34086d30db6 0x1524603823b06aa 0x5aa000cb730afa 0x1b5c36f821b03e6))) (q (q (w 0x21d449e80550952 0x228a019c2bf18a2 0x1dc400780250242 0x215406d82bf0db2) (w 0x4444e8899114a 0x2441c8011168a 0x1b7c0b54009803e 0x33b42b08190801f)) (q (w 0x11fc554803b01a2 0xfc200fc0ed0962 0x4c2978651080a 0x280c123804b0036) (w 0x1dc401184290296 0x37842608ef9172a 0x7c28384f91822 0x4423f80ed094a)))) (q (q (q (w 0x12200fc0250b7e 0x1a2011c1910cce 0x8bc0928aa9067e 0x232201ac16f047e) (w 0xd403f88c3003e 0x8c00880250052 0x234433581cc8077 0x2e54214814b0ab6)) (q (w 0x143c23f80911df2 0x2012024c4e70022 0x230c1a283591c22 0x29c4017893c8097) (w 0x256424284870096 0x1dc43dc80151286 0x239403f8019047e 0x4467788c310c6))) (q (q (w 0x14c0d240198a1e 0x13ac0858ade805f 0x121c2b687d90ca2 0x250c4ac856b0ad2) (w 0x7c40fc404d8a1e 0x2234025839500a7 0x1343b887191322 0x230c00c80850116)) (q (w 0x4402488e510c6 0x4e01780130a62 0x42c1a083450065 0x400a822f01fa) (w 0x240c03f82bf047e 0x238c43787891192 0x16fc19180110026 0x6004803b0046)))))) (q (q (q (q (q (w 0x4e0088091003d 0xd141ac8d9b1009 0x232200ac8c30ec6 0x54009801980ca) (w 0x9401a80250022 0x12c02940138046 0x2c340328395016a 0x4c05f80110ec6)) (q (w 0x600480230002 0x21744658381118d 0x2d24521868f0e7e 0x11fc3e080e9016a) (w 0x7f412440138086 0x103402583951046 0x230c4708763161a 0x4400988e510c6))) (q (q (w 0x2400880190086 0x32fa000c0010086 0x1e345a4843301fa 0x9043c6401388fe) (w 0x334a00ac09108c6 0xa4011804f006a 0x211c6be89c10086 0x2441e88410022)) (q (w 0x6243ba40198002 0x8c1a287f51c22 0x2d4287804305ee 0x210c41e8841108e) (w 0x4400480010032 0x230c00988c88003 0xd140df8ab88033 0xf8403b8b791002)))) (q (q (q (w 0x17c1e680ed094a 0x27200fc8c31192 0x6f44a484230182 0x31440a581e30056) (w 0xd14128893d10ea 0x2be46eb81dd0e82 0x4941118b3501fe 0xbc0bd800700f2)) (q (w 0x287a015c011057e 0x1fc0d5802b166a 0x39445848219003e 0x10c0148023000e) (w 0x40bd85ad0cb2 0x23a200fc0090022 0x6c08d801d803a 0xafc5018791002a))) (q (q (w 0x118c6a08763161a 0x24008801f0032 0x1f446240158002 0x664618cf11192) (w 0x231400fc50f0b01 0xae46788c31192 0x18c425d8571144d 0x2440bb813301da)) (q (w 0x5bc11f8739166a 0x16b410c822100b6 0xce00880430046 0x4745c6834503a5) (w 0x237c50f805f0a1e 0x4401988e911c6 0x2401585ad0432 0x72015c0150002))))) (q (q (q (q (w 0x2c3415f811b01ee 0x6c6a087910ec6 0xac23180191406 0x5600080150022) (w 0x1dc41f18cc51bc1 0x1dd409280ff0106 0x20f415f817b0052 0x6400f88428033)) (q (w 0x4400480430046 0x35f44208001109a 0x44268b4d002a 0x35f4008883d057e) (w 0x600a8847002a 0x401c80cb0e09 0x135c28486c28013 0x230c0ed8f61023e))) (q (q (w 0x33c446381851192 0x1d4439f868f1186 0x280c00d87c10eba 0x1db43cf848108c6) (w 0x240ed80110086 0x11a00ac0010006 0x109c0aa842b099a 0x4dc0a582d309ea)) (q (w 0x1f043ae816502a6 0x1ec12b80210932 0x1a9c3738789057e 0x1db43cf84810e0a) (w 0x71400181db0086 0x400480150372 0x17bc0b040158022 0x11ac0648d028033)))) (q (q (q (w 0x71c5c380d501b2 0x1d443ae8a030bb2 0xf9c0108c230e7e 0x10c4aa8a3d0376) (w 0x76c2878009108a 0xafc42488330002 0x35f44208011107a 0x10a00ec015108e)) (q (w 0x35f42cd40098012 0x44238009107a 0x600e8011002a 0x266f6834d1009) (w 0x325411580610031 0x18bc3e38881024e 0x4f200ac001095e 0x4008859907ee))) (q (q (w 0xdc11581268033 0x244022401d8b32 0x11fc17b828b1a42 0x1b400fce51143e) (w 0x1c3c38b8a251396 0x5400e8b791322 0x421b895f0022 0x243718040802b)) (q (w 0x30c391819501fa 0xafc00085310f8e 0x6c00f89e50022 0x1c5c4a78a251396) (w 0x2de403689910e1e 0x257c00880150676 0x24f2004c001086e 0x287c17b828b0122)))))))) (q (q (q (q (q (w 0x2de403682bf1ca2 0x257c008801d002b 0x240a58001086e 0x7419d8014803b) (w 0x257c00080090296 0x6ba004c011086e 0x1d4c4c0802d168a 0x4f410583e309de)) (q (w 0x442cc88731272 0x287a00ac0250002 0x257c5bc827705ee 0x27d4533401d886e) (w 0x6d42ec83e309de 0x8640058227111e 0x742cc801503ae 0x24012810702ee))) (q (q (w 0x10dc4af80010022 0x3442ca81808013 0x42cc822d0466 0x2de41a28238802b) (w 0xa2c17b401d97fe 0x52c101401f908e 0x244628893d04ae 0xafc00080f9003e)) (q (w 0x24416f401f8022 0xd143fa81a70496 0x3e400882bf003e 0x421b801d0002) (w 0x3f40a58172803b 0x3e40088709035a 0x3e400880910002 0x5400e401f8002)))) (q (q (q (w 0xab435e40098012 0x21cc44c88c3000a 0x24403140058002 0xc44c8401d8022) (w 0x44002801d113a 0x72a002c00110e6 0x264415083450416 0x1c3c0008011057e)) (q (w 0x24435f86bb13c2 0x407c8011003e 0x241c4988882803b 0x400888a3199a) (w 0x3be42a28b948043 0xcec44080b68047 0x42cc84af04c6 0x1dd420c88648053))) (q (q (w 0xae07e84770ac2 0x33343c482bf0a99 0x37b2016c8471192 0xc64f4857d0122) (w 0x230c013848f01d9 0x2372013c01119e2 0x443d987230056 0x425788810012)) (q (w 0xafc1a780308057 0x44089802d004e 0x143c5c64027804a 0x20f450a8847109a) (w 0x51c05d81de805b 0x1d9c4de824f091a 0x16546608227111e 0x75c06880790016))))) (q (q (w 0x8b40f382191612 0x1664014805d012e 0xbc00480010022 0x16f42ba8b288053) (w 0x425780b30056 0x31f408b402b8012 0x22744548b45057e 0xb2017c8991146)) (q (w 0xac012802f004e 0x2a013c0110052 0x1c11c8b3506be 0x240008237002a) (w 0x401381d90462 0xf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,115),(1,1761313),(2,8523215465018508443670),(3,1794080),(4,152),(6,70427492918818678030581896),(7,222104301953034),(8,46),(9,64984264246732900989665311),(10,1892535),(11,91282385702869279084765226),(12,1040449724912943238),(13,20267261987),(14,100609676279839),(15,157242443956255),(16,1896141899174772801),(17,20438848054256322227732750313430704142),(18,1753174),(27,127008022642802),(30,1072090532207275337998464704534),(31,36876443819820739316727840),(34,7140235161609678654624763700576270),(43,1360481586175871750610849692323510447277072398),(46,1040431578675560495),(47,126456119214177),(54,819722206753185824),(56,4665404846217413341708290902712334),(57,24696889441),(71,1417387),(73,193128923104871765245213884422),(75,127008157384818),(76,38386042745142291970998878744997994641),(77,1400971),(83,111234162461869561495543840),(84,247617327702758439407713533983),(101,14698127515),(104,127003392032902),(115,824258247879999602),(124,12281856078),(125,101716906573991),(148,65288709626221914680901768),(149,963870385950072966),(151,69822993102012417947410546),(156,2028481147332071316013360095690780),(182,12282388594),(199,100616455241842),(209,120960977617053),(216,1288046537603203086),(235,15168086130),(237,704545),(244,120960977100914),(246,94018043199622),(250,14905419600110310195234),(267,1040455773099180175),(268,1851565),(271,282280554021248159845097685010),(277,124259243548786),(284,101167351783538),(289,100616723734642),(291,14698496157),(328,304560755936689072120994717718),(383,412439344547089440561368749610893110755334),(387,237501491576880),(413,127008022519922),(450,15435874337),(496,14228750536),(524,29319845682374531277381654),(526,257522661221303457866307723295),(581,247617025176164644919093821456),(662,113643233369846693596069960),(702,19647110820264355939139598),(706,3579078221848289452046),(708,465523393786755840861655188370248951742470),(716,15504007282),(723,23757471843),(795,124259244089458),(796,127558852591730),(829,3837319114888812216342),(830,14942074387581001416719),(851,639009),(861,3383583),(880,15089887043596923011106),(883,14630469665),(885,3837283081693209870350),(898,1277985),(943,8782530970267713599941270992846879),(955,657601420891791393),(959,3800389610589764501518),(960,31435871654542306642878486),(1002,1693417238478725207),(1008,12214255649),(1081,15503081502),(1082,2398328957002448109582),(1089,127243648840519516873482278),(1095,127558852329586),(1126,963880279071055936),(1176,15435898976),(1182,19647110820264355939172366),(1183,3449209),(1185,1585320401323089952),(1191,3383599),(1205,3837386686476415598630),(1216,3547423),(1220,11142297321521979711530),(1224,1441187618644942880),(1232,1179681),(1253,3514721),(1256,3481935),(1260,1585320401323098189),(1266,3383607),(1271,3449175),(1272,29319366044502370287796238),(1274,3383639),(1281,3547439),(1287,117659958714422),(1290,12214280222),(1303,2941271),(1323,3481969),(1442,100059182391311),(1455,31435871780642546117820438),(1508,3837283091039662768160),(1544,29319698108421941600968726),(1598,100062068351030),(1606,1657451113958088752),(1638,1035927976296177703),(1643,15168282794),(1649,12617969311018801094687),(1656,4295352335),(1663,98967590600768),(1686,26599578134329822517215302),(1696,3383418),(1699,120960977182859),(1702,202317388111920),(1703,1657384043412987951),(1726,6510223390),(1782,1035927975088218151),(1787,98967590600800),(1867,13872419971122982297655),(1962,126458199072832),(1968,6510223424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2554808 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x2e20c853913e1 0x4401b801301fa 0x143c60840138002 0x230c00980250226) (w 0x4439801119e2 0x1c46488c71132 0xf8404d8cd68027 0x8ac31b801901a2)) (q (w 0x6600085990676 0x21cc089834f0009 0x1600c80250002 0x283c63e85850271) (w 0x228c44e88a1168a 0x440028855114a 0x4c0008873000e 0x141c01140058032))) (q (q (w 0xf8c00580fd0a06 0x33c44618f610efe 0x233c4658215007e 0x250a005c0110002) (w 0x1d4c3b88ce30a6a 0x94089850f007a 0x231c10a803f0016 0x232c44c88c9119e)) (q (w 0x1400880070002 0x27946f6832e8017 0x26442be870f0122 0x4e00882bf069e) (w 0x44470809100e1 0x37b429e80a88033 0x1cc15f8875127a 0x8e4c8871514ae)))) (q (q (q (w 0x8c042867d001d 0x5c646827d0032 0x253c0108a570036 0x264438787130e2a) (w 0x4415f806d069e 0x1400380130212 0x1d7c183400f8016 0x215415f889d18fa)) (q (w 0x228c45485db114a 0x14008800b001e 0x176c44187128017 0x28544268991042a) (w 0x4005883d1072 0x29a002c011000a 0x233c4638f61008a 0x44048801d1192))) (q (q (w 0x274452b800101f2 0x7c35d87650d7e 0x8e41a28bc88017 0x35f415f805f0bb6) (w 0x2c41e8847109a 0x40028007002a 0x89c3bb40058022 0x15e46a3809903d2)) (q (w 0xc0d980090196 0x166400287051342 0x179431c40078002 0x15c14883e3119a) (w 0x33c467f80070dce 0x8640eb86a71ec2 0x400180110b32 0x217400281db0226))))) (q (q (q (q (w 0x34b2003c8c91196 0x10a43538f611eaa 0x15e40d18247091e 0x76c464850f0006) (w 0x6c2005c0050e0a 0x1e1410f898102b2 0x1dec2d385c716be 0x3e1a483510dc2)) (q (w 0x1f5429684c719c5 0x1214372893f13de 0xae437582a1090e 0x176c33d8001001e) (w 0x44c2878011042a 0x171c5178ce2801f 0x1dec33e85a70936 0xd4400086e103ea))) (q (q (w 0x4410a867b0692 0x14d44ec40138226 0x27d44e58ce30b12 0x350408987910f32) (w 0xbfc4c440158f22 0x3534306827d0892 0x21400982b9002a 0x44c2ed800f0116)) (q (w 0x2c37380110a1e 0x232c4648007070a 0x1e00281db10ba 0x223c10b800d025d) (w 0x2e00085990012 0x914094812b0291 0x75c6fb800b044e 0x166404b805d0432)))) (q (q (q (w 0xc0d980090022 0x400287051342 0x1834224848a8007 0x1be42858a571a9e) (w 0xcbc33d841d07d2 0xe1466689310f02 0xd3c15f89030006 0x28c0898007038a)) (q (w 0x140ed87e11342 0x14404940038022 0xfac50182a11312 0x25ac3dc8115021a) (w 0x8542ed8e970cf6 0x213450a82bf0a1e 0x20cc41e8873108e 0x28c00080110006))) (q (w 0x140ed87e11342 0x46408e81ec8007 0x39c07d40078012 0x23c003818f067a) (w 0x40b682430136 0x1438280030012 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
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
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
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
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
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
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h31 h55 h56 h59 h60 h79 h95 h97 h103 h112 h117 h123 h125 h126 h128
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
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
  have u120 := (R u56 Z2859 56)
  have u124 := (R u60 Z3071 60)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u64 := (R u128 Z3264 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2554808 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3925 u96 96),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z909 82),(R (R Z1795 u97 97) u103 103),(R u126 (R u117 Z2788 117) 126)⟩,⟨⟨Z309,Z4018,Z309,Z309⟩,(R u18 Z1089 18),Z2020,Z3323⟩,⟨⟨Z516,Z4130,Z516,Z516⟩,Z1288,(R (R Z2219 u111 111) u123 123),Z3589⟩,⟨Z680,(R Z1473 u31 31),(R u63 Z2385 63),Z3789⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3947,(R u1 Z102 1),(R u1 Z102 1)⟩,Z950,(R u98 Z1839 98),Z2931⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z4040,(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,(R (R Z1154 u31 31) u55 55),Z2086,Z3417⟩,⟨Z548,(R u82 Z1334 82),(R u60 Z2242 60),Z3635⟩,⟨Z723,Z1512,(R Z2459 u64 64),Z3840⟩⟩,⟨⟨⟨Z174,(R (R Z3969 u79 79) u103 103),Z174,Z174⟩,(R u18 Z985 18),(R u34 Z1906 34),(R Z2990 u62 62)⟩,⟨⟨Z405,(R Z4065 u96 96),Z405,Z405⟩,(R u56 Z1192 56),Z2117,Z3465⟩,⟨Z613,(R (R Z1392 u95 95) u123 123),Z2294,Z3688⟩,⟨Z785,(R (R Z1629 u31 31) u64 64),Z2598,Z3869⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3991,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1051,(R u98 Z1949 98),(R u128 (R u126 Z3214 126) 128)⟩,⟨⟨(R u65 Z447 65),(R Z4104 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1254,(R u98 Z2160 98),Z3525⟩,⟨Z643,Z1428,Z2329,Z3746⟩,⟨Z830,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u60 (R u56 Z2664 56) 60),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3930,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 (R Z916 u66 66) 82),(R u34 Z1801 34),(R (R u56 (R Z2881 u55 55) 56) u64 64)⟩,⟨⟨Z316,Z4023,Z316,Z316⟩,(R u82 Z1107 82),(R u56 Z2031 56),Z3328⟩,⟨⟨Z524,(R Z4138 u112 112),Z524,Z524⟩,(R u18 Z1299 18),Z2224,Z3596⟩,⟨Z701,Z1490,(R u63 Z2394 63),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3952 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,Z960,Z1852,(R Z2938 u59 59)⟩,⟨⟨Z381,Z4044,Z381,Z381⟩,(R Z1176 u95 95),Z2094,Z3424⟩,⟨(R Z560 u79 79),Z1355,(R (R Z2270 u112 112) u124 124),Z3642⟩,⟨Z735,(R u126 Z1533 126),(R Z2513 u53 53),Z3848⟩⟩,⟨⟨⟨Z185,(R Z3973 u79 79),Z185,Z185⟩,(R u82 Z1000 82),(R u34 Z1917 34),(R Z3015 u124 124)⟩,⟨⟨(R u1 Z417 1),(R (R Z4070 u96 96) u112 112),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u56 Z1202 56),(R u34 Z2128 34),Z3489⟩,⟨Z617,(R u60 Z1398 60),Z2299,Z3716⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),(R (R Z2619 u55 55) u59 59),Z3875⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3996,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u117 Z1058 117),Z1965,(R u128 (R u126 Z3218 126) 128)⟩,⟨⟨Z455,(R Z4108 u103 103),Z455,Z455⟩,Z1264,Z2174,Z3542⟩,⟨Z653,Z1452,Z2342,Z3760⟩,⟨(R u18 (R u1 Z840 1) 18),Z1754,(R u117 Z2732 117),Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3937,(R u65 Z31 65),(R u65 Z31 65)⟩,Z926,(R u34 Z1812 34),Z2917⟩,⟨⟨Z320,Z4027,Z320,Z320⟩,(R u82 Z1114 82),Z2065,Z3339⟩,⟨⟨Z530,Z4148,Z530,Z530⟩,(R u82 Z1316 82),Z2230,Z3615⟩,⟨Z706,(R Z1498 u125 125),(R u63 Z2401 63),Z3826⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3958,(R u65 Z126 65),(R u65 Z126 65)⟩,Z964,(R Z1875 u53 53),Z2958⟩,⟨⟨Z391,(R Z4053 u103 103),Z391,Z391⟩,(R (R Z1180 u95 95) u119 119),Z2103,Z3437⟩,⟨Z590,(R (R Z1367 u31 31) u59 59),Z2276,Z3665⟩,⟨(R Z750 u31 31),(R u126 Z1545 126),(R u34 (R u18 Z2557 18) 34),Z3860⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3981,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1010 82),(R u98 Z1932 98),(R (R u60 (R Z3092 u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z424 1),(R Z4076 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,(R (R Z1234 u96 96) u120 120),(R u34 Z2137 34),Z3496⟩,⟨Z621,(R u60 Z1403 60),Z2309,Z3722⟩,⟨Z794,(R u34 Z1723 34),(R (R Z2641 u119 119) u123 123),Z3883⟩⟩,⟨⟨⟨Z275,(R Z4000 u112 112),Z275,Z275⟩,(R u117 Z1065 117),(R Z1983 u55 55),(R u126 Z3223 126)⟩,⟨⟨Z489,Z4116,Z489,Z489⟩,Z1271,(R Z2193 u59 59),Z3560⟩,⟨(R Z665 u79 79),Z1456,(R u126 Z2361 126),Z3764⟩,⟨(R u82 (R u65 Z866 65) 82),Z1768,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3943,(R u1 Z91 1),(R u1 Z91 1)⟩,Z940,(R u98 Z1828 98),Z2921⟩,⟨⟨Z332,(R Z4035 u96 96),Z332,Z332⟩,Z1135,Z2076,Z3395⟩,⟨Z541,(R u82 Z1325 82),Z2236,Z3619⟩,⟨Z719,Z1502,Z2450,Z3831⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3964 u79 79),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),(R u117 Z1888 117),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z401,Z4057,Z401,Z401⟩,(R u56 Z1186 56),(R Z2112 u97 97),Z3452⟩,⟨Z604,(R Z1388 u95 95),Z2284,Z3680⟩,⟨Z780,Z1618,(R u98 (R u82 Z2583 82) 98),Z3864⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3985,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1025,(R u98 Z1942 98),(R u63 Z3136 63)⟩,⟨⟨(R u65 Z440 65),(R Z4085 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1242,(R u98 Z2152 98),Z3506⟩,⟨Z631,(R u60 Z1413 60),(R (R Z2325 u111 111) u125 125),Z3735⟩,⟨Z803,(R u98 Z1737 98),Z2647,Z3895⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4006,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z1077 18),(R u56 Z2014 56),Z3317⟩,⟨⟨Z504,(R Z4124 u112 112),Z504,Z504⟩,Z1280,Z2200,Z3577⟩,⟨(R Z670 u79 79),(R Z1468 u31 31),(R u126 Z2365 126),Z3773⟩,⟨(R u82 Z902 82),Z1781,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3921⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3926,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z910 82),(R (R Z1798 u97 97) u103 103),(R u56 Z2872 56)⟩,⟨⟨Z310,(R Z4019 u96 96),Z310,Z310⟩,(R u18 Z1094 18),(R u56 Z2021 56),Z3324⟩,⟨⟨Z518,(R Z4133 u112 112),Z518,Z518⟩,(R u18 Z1290 18),(R (R Z2221 u111 111) u123 123),Z3591⟩,⟨Z681,Z1478,(R u63 Z2388 63),Z3791⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z3949 u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,Z951,(R u98 Z1840 98),(R Z2933 u59 59)⟩,⟨⟨Z353,(R Z4041 u112 112),Z353,Z353⟩,(R (R Z1155 u31 31) u55 55),Z2089,Z3418⟩,⟨Z554,Z1341,Z2245,Z3637⟩,⟨Z725,Z1514,(R Z2460 u64 64),Z3841⟩⟩,⟨⟨⟨Z175,(R Z3970 u79 79),Z175,Z175⟩,(R u82 Z997 82),(R u34 Z1910 34),(R u126 Z2997 126)⟩,⟨⟨Z406,(R (R Z4067 u96 96) u103 103),Z406,Z406⟩,(R u56 Z1197 56),(R u34 Z2119 34),Z3467⟩,⟨Z614,(R (R Z1393 u95 95) u123 123),Z2295,Z3691⟩,⟨Z786,(R (R Z1630 u31 31) u64 64),Z2604,Z3870⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z3993 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1052,(R u98 Z1950 98),(R u128 (R u126 Z3215 126) 128)⟩,⟨⟨(R u65 Z449 65),(R (R Z4105 u103 103) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1259,(R u98 Z2163 98),Z3536⟩,⟨Z650,(R (R Z1442 u96 96) u124 124),Z2330,Z3756⟩,⟨(R u18 (R u1 Z833 1) 18),Z1746,(R u60 (R u56 Z2665 56) 60),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3931 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,(R u34 Z1802 34),(R (R u56 (R Z2883 u55 55) 56) u64 64)⟩,⟨⟨Z317,Z4024,Z317,Z317⟩,(R u82 Z1108 82),Z2033,Z3333⟩,⟨⟨Z525,Z4141,Z525,Z525⟩,(R u18 Z1303 18),(R u60 Z2226 60),Z3602⟩,⟨Z702,(R (R Z1495 u95 95) u125 125),(R u63 Z2396 63),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3953,(R u65 Z117 65),(R u65 Z117 65)⟩,Z961,Z1854,Z2946⟩,⟨⟨Z382,Z4047,Z382,Z382⟩,(R (R Z1177 u95 95) u119 119),Z2096,Z3427⟩,⟨(R Z564 u79 79),(R (R Z1363 u31 31) u59 59),(R (R Z2272 u112 112) u124 124),Z3644⟩,⟨(R Z747 u31 31),Z1534,(R u117 Z2525 117),Z3849⟩⟩,⟨⟨⟨Z186,(R Z3974 u79 79),Z186,Z186⟩,(R u82 Z1007 82),(R u34 Z1922 34),(R u60 Z3085 60)⟩,⟨⟨(R u1 Z420 1),(R Z4071 u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1211,(R u34 Z2131 34),Z3491⟩,⟨Z618,Z1399,Z2300,Z3718⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),(R (R Z2620 u55 55) u59 59),Z3880⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3997,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u117 Z1059 117),Z1971,(R u128 (R u126 Z3219 126) 128)⟩,⟨⟨(R Z483 u2 2),(R Z4111 u103 103),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1265,Z2179,Z3543⟩,⟨Z654,Z1453,Z2344,Z3761⟩,⟨(R u82 (R u65 Z859 65) 82),Z1763,(R u117 Z2733 117),Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3940 u79 79),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z934,(R u34 Z1815 34),Z2918⟩,⟨⟨Z322,Z4028,Z322,Z322⟩,(R u82 Z1115 82),Z2067,Z3341⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,(R u82 Z1319 82),(R u60 Z2231 60),Z3616⟩,⟨Z711,(R (R Z1499 u95 95) u125 125),(R u63 Z2402 63),Z3828⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3961 u79 79),(R u65 Z127 65),(R u65 Z127 65)⟩,Z966,(R Z1877 u53 53),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z392,Z4054,Z392,Z392⟩,(R (R Z1181 u95 95) u119 119),Z2106,Z3439⟩,⟨Z593,Z1369,Z2281,Z3668⟩,⟨Z777,(R u126 Z1546 126),(R u34 (R u18 Z2560 18) 34),Z3861⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3982,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1011 82),(R u98 Z1936 98),(R (R u60 (R Z3093 u59 59) 60) u64 64)⟩,⟨⟨(R u1 Z426 1),(R Z4079 u103 103),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1235,(R u98 Z2145 98),Z3498⟩,⟨Z622,(R u60 Z1404 60),Z2311,Z3724⟩,⟨Z795,(R u34 (R Z1729 u2 2) 34),(R (R Z2642 u119 119) u123 123),Z3884⟩⟩,⟨⟨⟨Z287,Z4003,Z287,Z287⟩,(R u117 Z1069 117),(R Z1984 u55 55),(R u126 (R Z3228 u125 125) 126)⟩,⟨⟨Z492,Z4117,Z492,Z492⟩,Z1273,(R Z2195 u59 59),Z3572⟩,⟨(R Z666 u79 79),Z1457,Z2362,Z3765⟩,⟨(R u18 Z890 18),Z1769,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3944,(R u1 Z99 1),(R u1 Z99 1)⟩,Z941,(R u98 Z1829 98),Z2922⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4036,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,Z1141,Z2077,Z3397⟩,⟨Z542,(R u82 Z1328 82),(R u60 Z2239 60),Z3620⟩,⟨Z720,Z1503,Z2453,Z3832⟩⟩,⟨⟨⟨Z139,(R Z3965 u79 79),Z139,Z139⟩,(R u18 Z972 18),(R u117 Z1898 117),Z2965⟩,⟨⟨Z402,Z4058,Z402,Z402⟩,Z1187,(R Z2114 u97 97),Z3460⟩,⟨Z606,(R (R Z1389 u95 95) u123 123),Z2285,Z3683⟩,⟨Z781,Z1620,(R u98 (R u82 Z2586 82) 98),Z3865⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3986,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1037,(R u98 Z1943 98),(R u63 Z3137 63)⟩,⟨⟨(R u65 Z441 65),Z4091,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1247,(R u98 Z2154 98),Z3517⟩,⟨Z632,(R u60 Z1414 60),(R (R Z2326 u111 111) u125 125),Z3738⟩,⟨Z814,(R u98 Z1739 98),(R u60 (R u56 Z2652 56) 60),Z3896⟩⟩,⟨⟨⟨Z300,Z4011,Z300,Z300⟩,(R u18 Z1081 18),Z2016,Z3318⟩,⟨⟨(R Z510 u66 66),Z4125,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1282,Z2211,Z3578⟩,⟨Z671,(R Z1469 u31 31),(R u126 Z2374 126),Z3774⟩,⟨(R u82 Z903 82),Z1782,Z2753,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3928 u103 103),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z912 82),Z1799,(R u56 Z2878 56)⟩,⟨⟨Z314,Z4020,Z314,Z314⟩,(R u18 Z1095 18),(R u56 Z2025 56),Z3325⟩,⟨⟨Z519,(R Z4134 u112 112),Z519,Z519⟩,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3593⟩,⟨Z692,Z1479,(R u63 Z2390 63),Z3792⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3950,(R u1 Z104 1),(R u1 Z104 1)⟩,Z952,(R u98 Z1841 98),(R Z2934 u59 59)⟩,⟨⟨Z361,Z4042,Z361,Z361⟩,Z1161,Z2091,Z3420⟩,⟨Z558,Z1344,Z2253,Z3639⟩,⟨Z726,(R Z1525 u62 62),Z2488,Z3842⟩⟩,⟨⟨⟨Z177,(R Z3971 u79 79),Z177,Z177⟩,(R u82 Z998 82),(R u34 Z1911 34),(R u126 Z2998 126)⟩,⟨⟨(R u1 Z411 1),(R Z4068 u96 96),(R u1 Z411 1),(R u1 Z411 1)⟩,Z1199,(R u34 Z2122 34),Z3472⟩,⟨Z615,Z1394,Z2296,Z3704⟩,⟨Z787,(R (R Z1631 u31 31) u64 64),(R (R Z2615 u55 55) u59 59),Z3871⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3994 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u117 Z1053 117),Z1955,(R u128 (R u126 Z3216 126) 128)⟩,⟨⟨(R u65 Z450 65),(R Z4106 u103 103),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1260,Z2166,Z3539⟩,⟨Z651,(R (R Z1446 u96 96) u124 124),Z2331,Z3758⟩,⟨(R u18 (R u1 Z836 1) 18),Z1751,Z2683,(R Z3903 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3932,(R u65 Z28 65),(R u65 Z28 65)⟩,Z922,(R u34 Z1810 34),(R (R u56 (R Z2884 u55 55) 56) u64 64)⟩,⟨⟨Z318,(R Z4025 u112 112),Z318,Z318⟩,(R u82 Z1109 82),(R (R (R Z2058 u103 103) u112 112) u120 120),Z3335⟩,⟨⟨Z528,Z4142,Z528,Z528⟩,(R u18 Z1306 18),Z2228,Z3613⟩,⟨Z703,(R (R Z1496 u95 95) u125 125),(R u63 Z2398 63),Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3954,(R u65 Z118 65),(R u65 Z118 65)⟩,Z962,Z1856,Z2947⟩,⟨⟨Z387,(R Z4050 u96 96),Z387,Z387⟩,(R Z1178 u119 119),Z2097,Z3432⟩,⟨Z565,(R (R Z1364 u31 31) u59 59),(R (R Z2274 u112 112) u124 124),Z3651⟩,⟨(R Z748 u31 31),(R u126 Z1535 126),(R Z2538 u97 97),Z3854⟩⟩,⟨⟨⟨Z194,(R Z3975 u79 79),Z194,Z194⟩,(R u82 Z1008 82),(R u34 Z1923 34),(R u60 Z3086 60)⟩,⟨⟨(R u1 Z421 1),(R Z4072 u96 96),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1214,(R u34 Z2134 34),Z3493⟩,⟨Z619,Z1400,Z2302,Z3719⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),Z2623,Z3881⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3998,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1063,(R Z1979 u55 55),(R u126 Z3220 126)⟩,⟨⟨(R Z484 u2 2),Z4114,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1267,Z2185,Z3553⟩,⟨Z663,Z1454,(R Z2354 u62 62),Z3762⟩,⟨(R u82 (R u65 Z862 65) 82),Z1764,(R u117 Z2736 117),(R Z3909 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3941,Z88,Z88⟩,Z935,(R u98 Z1826 98),Z2919⟩,⟨⟨Z323,Z4031,Z323,Z323⟩,(R u82 Z1120 82),Z2068,Z3382⟩,⟨Z532,(R u82 Z1322 82),(R u60 Z2233 60),Z3617⟩,⟨Z714,Z1500,Z2446,Z3829⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3962 u79 79),(R u65 Z128 65),(R u65 Z128 65)⟩,Z967,(R u117 Z1886 117),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z393,Z4055,Z393,Z393⟩,Z1182,Z2109,Z3445⟩,⟨Z595,Z1370,Z2282,Z3670⟩,⟨Z778,(R Z1547 u96 96),(R u34 (R u18 Z2561 18) 34),Z3862⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3983,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1012 82),(R u98 Z1937 98),(R (R u60 (R Z3094 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z434 65),Z4081,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1236,(R u98 Z2148 98),Z3500⟩,⟨Z628,(R u60 Z1407 60),Z2320,Z3726⟩,⟨Z796,(R u98 Z1735 98),(R (R Z2645 u119 119) u123 123),Z3885⟩⟩,⟨⟨⟨Z288,Z4004,Z288,Z288⟩,Z1070,Z2011,(R u63 Z3239 63)⟩,⟨⟨Z497,Z4118,Z497,Z497⟩,Z1274,(R Z2196 u59 59),Z3574⟩,⟨(R Z667 u79 79),Z1466,(R u126 Z2363 126),Z3769⟩,⟨(R u18 (R Z900 u2 2) 18),Z1770,(R (R (R u117 Z2750 117) u119 119) u125 125),(R Z3919 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3945,(R u1 Z100 1),(R u1 Z100 1)⟩,Z948,(R u98 Z1836 98),Z2929⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R Z4038 u103 103),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,(R (R Z1151 u31 31) u55 55),Z2080,Z3399⟩,⟨Z546,(R u82 Z1329 82),(R u60 Z2240 60),Z3632⟩,⟨Z721,Z1506,(R Z2456 u64 64),Z3835⟩⟩,⟨⟨⟨Z172,(R (R Z3966 u79 79) u96 96),Z172,Z172⟩,(R u18 Z981 18),(R (R Z1900 u97 97) u103 103),(R u60 Z2968 60)⟩,⟨⟨Z403,Z4059,Z403,Z403⟩,(R u56 Z1189 56),(R Z2115 u97 97),Z3463⟩,⟨Z607,(R (R Z1390 u95 95) u123 123),Z2286,Z3684⟩,⟨Z783,Z1623,(R u98 (R u82 Z2587 82) 98),Z3866⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3987 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1046 u53 53),(R u98 Z1944 98),(R u63 Z3140 63)⟩,⟨⟨(R u65 Z443 65),Z4097,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1248,(R u98 Z2157 98),Z3521⟩,⟨Z633,Z1415,(R Z2327 u125 125),Z3739⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R u98 Z1740 98),(R u56 Z2653 56),(R Z3897 u79 79)⟩⟩,⟨⟨⟨Z302,Z4012,Z302,Z302⟩,(R u18 Z1083 18),(R u56 Z2017 56),Z3319⟩,⟨⟨Z512,Z4126,Z512,Z512⟩,Z1285,(R (R Z2217 u111 111) u123 123),Z3579⟩,⟨Z677,(R Z1470 u31 31),(R u126 Z2375 126),Z3784⟩,⟨(R u82 Z906 82),Z1792,(R (R Z2778 u53 53) u62 62),Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3929,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z914 82),(R u34 Z1800 34),(R (R u56 (R Z2880 u55 55) 56) u64 64)⟩,⟨⟨Z315,(R Z4022 u103 103),Z315,Z315⟩,(R u82 Z1103 82),(R u56 Z2028 56),Z3327⟩,⟨⟨Z522,(R Z4135 u112 112),Z522,Z522⟩,(R u18 Z1297 18),Z2223,Z3594⟩,⟨Z700,Z1481,(R u63 Z2392 63),Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3951,(R u65 Z115 65),(R u65 Z115 65)⟩,Z953,Z1850,(R Z2935 u59 59)⟩,⟨⟨Z377,Z4043,Z377,Z377⟩,Z1167,Z2093,Z3422⟩,⟨(R Z559 u79 79),Z1349,Z2258,Z3641⟩,⟨Z729,Z1532,(R Z2511 u53 53),Z3847⟩⟩,⟨⟨⟨Z184,(R (R Z3972 u79 79) u112 112),Z184,Z184⟩,(R u82 Z999 82),(R u34 Z1916 34),(R u126 Z3010 126)⟩,⟨⟨(R u1 Z414 1),(R Z4069 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u56 Z1200 56),(R u34 Z2125 34),Z3488⟩,⟨Z616,Z1395,Z2297,Z3706⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R (R Z2616 u55 55) u59 59),Z3872⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3995,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1057,Z1962,(R u128 (R u126 Z3217 126) 128)⟩,⟨⟨(R u65 Z452 65),(R Z4107 u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1262,Z2170,Z3540⟩,⟨Z652,Z1447,Z2333,Z3759⟩,⟨(R u18 (R u1 Z838 1) 18),Z1752,(R (R Z2699 u120 120) u124 124),(R Z3906 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3934,(R u65 Z29 65),(R u65 Z29 65)⟩,Z924,(R u34 Z1811 34),Z2912⟩,⟨⟨Z319,Z4026,Z319,Z319⟩,(R u82 Z1113 82),Z2064,Z3337⟩,⟨⟨Z529,Z4147,Z529,Z529⟩,(R u18 Z1308 18),(R u60 Z2229 60),Z3614⟩,⟨Z705,(R (R Z1497 u95 95) u125 125),(R u63 Z2399 63),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3955,(R u65 Z125 65),(R u65 Z125 65)⟩,Z963,Z1867,Z2948⟩,⟨⟨Z389,Z4051,Z389,Z389⟩,(R (R Z1179 u95 95) u119 119),Z2102,Z3434⟩,⟨Z588,(R (R Z1366 u31 31) u59 59),(R (R Z2275 u112 112) u124 124),Z3661⟩,⟨(R Z749 u31 31),(R u126 Z1536 126),(R u34 (R u18 Z2551 18) 34),Z3858⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z3978 u79 79),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1009 82),Z1929,(R u60 Z3091 60)⟩,⟨⟨(R u1 Z423 1),(R Z4073 u96 96),(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1230 u96 96) u120 120),(R u34 Z2135 34),Z3495⟩,⟨Z620,(R u60 Z1401 60),Z2307,Z3721⟩,⟨Z793,(R u34 Z1719 34),Z2636,Z3882⟩⟩,⟨⟨⟨Z256,(R Z3999 u112 112),Z256,Z256⟩,(R u117 Z1064 117),(R Z1982 u55 55),(R u126 Z3222 126)⟩,⟨⟨Z486,(R Z4115 u112 112),Z486,Z486⟩,Z1268,(R Z2191 u59 59),Z3559⟩,⟨Z664,Z1455,(R Z2355 u62 62),Z3763⟩,⟨(R u82 (R u65 Z864 65) 82),Z1765,(R u117 Z2745 117),Z3912⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3942,(R u1 Z89 1),(R u1 Z89 1)⟩,Z938,(R u98 Z1827 98),Z2920⟩,⟨⟨Z329,Z4034,Z329,Z329⟩,Z1129,Z2070,Z3384⟩,⟨Z536,(R u82 Z1323 82),(R u60 Z2235 60),Z3618⟩,⟨Z718,Z1501,Z2448,Z3830⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z3963 u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,Z1887,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z400,(R Z4056 u112 112),Z400,Z400⟩,Z1184,(R Z2111 u97 97),Z3449⟩,⟨Z600,Z1381,Z2283,Z3672⟩,⟨Z779,Z1617,(R u98 (R u82 Z2577 82) 98),Z3863⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3984,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1023,(R u98 Z1938 98),(R (R u60 (R Z3096 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z437 65),Z4083,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1239,(R u98 Z2151 98),Z3505⟩,⟨Z630,(R u60 Z1412 60),(R (R Z2323 u111 111) u125 125),Z3733⟩,⟨Z797,(R u98 Z1736 98),(R (R Z2646 u119 119) u123 123),Z3886⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4005,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1076,Z2013,(R (R u63 (R (R (R Z3247 u31 31) u55 55) u59 59) 63) u64 64)⟩,⟨⟨Z498,Z4121,Z498,Z498⟩,Z1277,Z2198,Z3575⟩,⟨(R Z668 u79 79),Z1467,Z2364,Z3771⟩,⟨(R u82 Z901 82),Z1780,(R (R u117 Z2751 117) u125 125),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z3946 u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,Z949,(R u98 Z1837 98),Z2930⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z4039,(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,(R (R Z1153 u31 31) u55 55),Z2083,Z3412⟩,⟨Z547,(R u82 Z1332 82),Z2241,Z3633⟩,⟨Z722,Z1508,(R Z2458 u64 64),Z3837⟩⟩,⟨⟨⟨Z173,(R Z3967 u79 79),Z173,Z173⟩,(R u18 Z983 18),Z1905,(R u60 Z2969 60)⟩,⟨⟨Z404,Z4062,Z404,Z404⟩,(R u56 Z1191 56),(R Z2116 u97 97),Z3464⟩,⟨Z612,(R Z1391 u123 123),Z2293,Z3686⟩,⟨Z784,(R (R Z1628 u31 31) u64 64),Z2594,Z3868⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z3988 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1048 u53 53),(R u98 Z1948 98),(R (R Z3149 u53 53) u62 62)⟩,⟨⟨(R u65 Z446 65),(R Z4103 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1251,(R u98 Z2158 98),Z3524⟩,⟨Z634,Z1423,(R (R Z2328 u111 111) u125 125),Z3745⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R u98 Z1742 98),(R u56 Z2654 56),Z3900⟩⟩,⟨⟨⟨Z308,Z4017,Z308,Z308⟩,(R u18 Z1087 18),(R u56 Z2019 56),Z3321⟩,⟨⟨Z513,Z4127,Z513,Z513⟩,Z1286,(R Z2218 u111 111),Z3582⟩,⟨Z679,(R Z1471 u31 31),(R Z2377 u112 112),Z3787⟩,⟨(R u82 Z907 82),(R (R Z1794 u97 97) u103 103),(R u126 (R u117 Z2787 117) 126),Z3924⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
