import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2457762 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 136901614297257) (lf 15638077617) (lf 141838208024582)) (node (lf 7748434236364146507923) (lf 12953518256) (lf 2056415) (lf 7748434236364146507923)) (node (lf 35736342732825) (lf 5973385237) (lf 3342701) (lf 35736342732825)) (node (lf 1450033) (lf 68725718605853) (lf 1572928) (lf 1450033))) (node (node (lf 84122371432583) (lf 1414163272303001642) (lf 1099011914909499570) (lf 84122371432583)) (node (lf 14429659287) (lf 14564270279) (lf 3195173) (lf 14429659287)) (node (lf 161630893957126) (lf 119311441748119) (lf 3539325) (lf 161630893957126)) (node (lf 1466419) (lf 8265136760400524181660) (lf 2031736) (lf 1466419))) (node (node (lf 95117487743115) (lf 68723839311931) (lf 1135043461982617780) (lf 95117487743115)) (node (lf 972878684850667656) (lf 14027432139) (lf 3375425) (lf 972878684850667656)) (node (lf 12416524425) (lf 123709622509769) (lf 117657945423896) (lf 12416524425)) (node (lf 3825639445) (lf 1013431976714764496) (lf 3825639445) (lf 3825639445))) (node (node (lf 114908697059465) (lf 139100905971869) (lf 16846119099) (lf 114908697059465)) (node (lf 846763051944411276) (lf 123709085524113) (lf 3391835) (lf 846763051944411276)) (node (lf 12684992683) (lf 9150593986187843141784) (lf 105565330604086) (lf 12684992683)) (node (lf 101167352135846) (lf 197919140020264) (lf 101167352135846) (lf 101167352135846)))) (node (node (node (lf 9799024774) (lf 136901614280857) (lf 15570960560) (lf 9799024774)) (node (lf 99516339658901) (lf 1745101) (lf 3285391) (lf 99516339658901)) (node (lf 53330676293661) (lf 14295916693) (lf 3506547) (lf 53330676293661)) (node (lf 12953460905) (lf 139103322218715) (lf 123159664394326) (lf 12953460905))) (node (node (lf 1138699) (lf 103916399583387) (lf 66528306159701) (lf 1138699)) (node (lf 12282159239) (lf 15638077641) (lf 3326251) (lf 12282159239)) (node (lf 1499303) (lf 972895731106496662) (lf 100065222246416) (lf 1499303)) (node (lf 102816619602099) (lf 15101321435) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 918828891648401546) (lf 106115557187765) (lf 1693419988130136120) (lf 918828891648401546)) (node (lf 10537361547) (lf 14027432077) (lf 3522881) (lf 10537361547)) (node (lf 163830185680906) (lf 119311441666201) (lf 136349643374616) (lf 163830185680906)) (node (lf 12685090997) (lf 2900067) (lf 12685090997) (lf 12685090997))) (node (node (lf 936845489248256136) (lf 9298010295745849426076) (lf 1711436585663037500) (lf 936845489248256136)) (node (lf 8117414155484147122316) (lf 1728595) (lf 3318163) (lf 8117414155484147122316)) (node (lf 11879686285) (lf 1558296054712582170) (lf 1490998) (lf 11879686285)) (node (lf 1515577) (lf 16712016073) (lf 1515577) (lf 1515577)))) (node (node (node (lf 13355786375) (lf 136901614182553) (lf 1666395641519816786) (lf 13355786375)) (node (lf 954862087250813074) (lf 5839052807) (lf 3514795) (lf 954862087250813074)) (node (lf 53330676293649) (lf 16443482325) (lf 3424633) (lf 53330676293649)) (node (lf 1581233) (lf 139103322218709) (lf 1785946) (lf 1581233))) (node (node (lf 11476770955) (lf 846779546229620890) (lf 139104664576213) (lf 11476770955)) (node (lf 1253401) (lf 15638012041) (lf 3506487) (lf 1253401)) (node (lf 3825606697) (lf 66526426882133) (lf 123154966773776) (lf 3825606697)) (node (lf 133603213631667) (lf 1827035) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 9731956871) (lf 139100906021045) (lf 136905574121656) (lf 9731956871)) (node (lf 12550627475) (lf 614471) (lf 3342661) (lf 12550627475)) (node (lf 102266125508746) (lf 136903762026649) (lf 105563585773596) (lf 102266125508746)) (node (lf 16443220149) (lf 15235342503) (lf 16443220149) (lf 16443220149))) (node (node (lf 10403094675) (lf 1441187618913452064) (lf 139105067245789) (lf 10403094675)) (node (lf 14966513807) (lf 118211795902611) (lf 3490145) (lf 14966513807)) (node (lf 8707709976289488486540) (lf 9224371956933029675210) (lf 117660227125306) (lf 8707709976289488486540)) (node (lf 66524279136297) (lf 1941613) (lf 66524279136297) (lf 66524279136297)))) (node (node (node (lf 11208417415) (lf 9150418326558640242840) (lf 138005152948435) (lf 11208417415)) (node (lf 47832446984199) (lf 1646665) (lf 3490073) (lf 47832446984199)) (node (lf 1482921) (lf 1540279456911474758) (lf 3375485) (lf 1482921)) (node (lf 11879686289) (lf 139103322218653) (lf 133055940280416) (lf 11879686289))) (node (node (lf 13624369291) (lf 1126002723126591642) (lf 139104664330421) (lf 13624369291)) (node (lf 101715094462601) (lf 14631403723) (lf 3440955) (lf 101715094462601)) (node (lf 11342766217) (lf 66526426882073) (lf 85772107743256) (lf 11342766217)) (node (lf 1089971177462849682) (lf 1585320401323098144) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 1171591) (lf 139101174472885) (lf 16980599003) (lf 1171591)) (node (lf 14698373275) (lf 15101206733) (lf 3424599) (lf 14698373275)) (node (lf 3288702989) (lf 9150593986187843240136) (lf 1277980) (lf 3288702989)) (node (lf 1396146674501828646) (lf 15570878630) (lf 1396146674501828646) (lf 1396146674501828646))) (node (node (lf 14161207443) (lf 106115490054320) (lf 1139548161054703804) (lf 14161207443)) (node (lf 14899429518) (lf 1089990970954121427) (lf 3342691) (lf 14899429518)) (node (lf 11812552870) (lf 9224371956382669815962) (lf 136351925076026) (lf 11812552870)) (node (lf 101717107974297) (lf 15906480301) (lf 101717107974297) (lf 101717107974297))))) (node (node (node (node (lf 1138823) (lf 136901614297241) (lf 15839592656) (lf 1138823)) (node (lf 1220629) (lf 178126521466952) (lf 2048222) (lf 1220629)) (node (lf 53328528777241) (lf 14564368595) (lf 3359091) (lf 53328528777241)) (node (lf 12953460909) (lf 68725987057693) (lf 136352327729216) (lf 12953460909))) (node (node (lf 110512261177481) (lf 1414163272303001626) (lf 1126033512673722546) (lf 110512261177481)) (node (lf 100615582834823) (lf 15638012103) (lf 3227941) (lf 100615582834823)) (node (lf 12282306727) (lf 119311441649815) (lf 3383707) (lf 12282306727)) (node (lf 32439284441139) (lf 9298167940976811344028) (lf 2064508) (lf 32439284441139))) (node (node (lf 112709673787531) (lf 68723570860077) (lf 2039929) (lf 112709673787531)) (node (lf 1269787) (lf 14832738507) (lf 3408193) (lf 1269787)) (node (lf 15637881001) (lf 136904298930391) (lf 119856968712216) (lf 15637881001)) (node (lf 12416622771) (lf 123709958095064) (lf 12416622771) (lf 12416622771))) (node (node (lf 792713258540826760) (lf 139100905906333) (lf 1135045111048782010) (lf 792713258540826760)) (node (lf 990878240020267148) (lf 14027399313) (lf 3440987) (lf 990878240020267148)) (node (lf 11611234445) (lf 9150593986187708924056) (lf 117659958689846) (lf 11611234445)) (node (lf 101167352135830) (lf 2040041) (lf 101167352135830) (lf 101167352135830)))) (node (node (node (lf 2617434119) (lf 106115288604825) (lf 129757943038128) (lf 2617434119)) (node (lf 117108525703317) (lf 14228750536) (lf 3326211) (lf 117108525703317)) (node (lf 35736342700049) (lf 14832836821) (lf 3252619) (lf 35736342700049)) (node (lf 11879653521) (lf 123709890977949) (lf 1753174) (lf 11879653521))) (node (node (lf 2885787659) (lf 138001394393259) (lf 139104933028083) (lf 2885787659)) (node (lf 14429642887) (lf 14027399305) (lf 3359031) (lf 14429642887)) (node (lf 1368199) (lf 999917878962077846) (lf 102264245534736) (lf 1368199)) (node (lf 133602945179827) (lf 15101321431) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 918828892453707914) (lf 106115557187757) (lf 1693419987324829752) (lf 918828892453707914)) (node (lf 12550643867) (lf 15906611405) (lf 3547567) (lf 12550643867)) (node (lf 12550774955) (lf 136903762043033) (lf 138548666662936) (lf 12550774955)) (node (lf 12416622741) (lf 1982691) (lf 12416622741) (lf 12416622741))) (node (node (lf 936845489248239752) (lf 9298023808193998979228) (lf 1711436585662906428) (lf 936845489248239752)) (node (lf 990895282651824268) (lf 50033618231379) (lf 3375457) (lf 990895282651824268)) (node (lf 15906250925) (lf 1558295504352788506) (lf 136351656640566) (lf 15906250925)) (node (lf 66524279136309) (lf 16712016041) (lf 66524279136309) (lf 66524279136309)))) (node (node (node (lf 10134610055) (lf 7084382990303170461848) (lf 1666395641519816754) (lf 10134610055)) (node (lf 1237015) (lf 14430052551) (lf 3547567) (lf 1237015)) (node (lf 10625612834976674545680) (lf 14832803989) (lf 3449251) (lf 10625612834976674545680)) (node (lf 1450129) (lf 123709890928797) (lf 136354072559706) (lf 1450129))) (node (node (lf 10403045515) (lf 1126003273486450858) (lf 139104664576181) (lf 10403045515)) (node (lf 48932092846101) (lf 6107537483) (lf 3522871) (lf 48932092846101)) (node (lf 7046832169) (lf 66526963769431) (lf 1179664) (lf 7046832169)) (node (lf 133602945163411) (lf 1827031) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 9731956871) (lf 103916399599773) (lf 136905573990584) (lf 9731956871)) (node (lf 14698111123) (lf 1712209) (lf 3424585) (lf 14698111123)) (node (lf 1417261) (lf 136904298930377) (lf 117658213859356) (lf 1417261)) (node (lf 9002857885867424759956) (lf 15571108038) (lf 9002857885867424759956) (lf 9002857885867424759956))) (node (node (lf 12013707411) (lf 1441187618913386528) (lf 139105067180253) (lf 12013707411)) (node (lf 10335993998) (lf 133605361377491) (lf 3514795) (lf 10335993998)) (node (lf 11879669927) (lf 8191345281055680184474) (lf 119859250413626) (lf 11879669927)) (node (lf 66524279136281) (lf 200118431744044) (lf 66524279136281) (lf 66524279136281)))) (node (node (node (lf 13355901063) (lf 9150449853405433495704) (lf 134706483716307) (lf 13355901063)) (node (lf 10268893331) (lf 7047094345) (lf 3522845) (lf 10268893331)) (node (lf 1482925) (lf 1540279456911474710) (lf 3391869) (lf 1482925)) (node (lf 106114751733905) (lf 139103053717661) (lf 136354475212896) (lf 106114751733905))) (node (node (lf 7453250302387237781643) (lf 1548349) (lf 1135043461982863540) (lf 7453250302387237781643)) (node (lf 828746454143238280) (lf 13691871370) (lf 3506491) (lf 828746454143238280)) (node (lf 12416589993) (lf 66526963769369) (lf 100065759117336) (lf 12416589993)) (node (lf 1089973376486105234) (lf 1585320401323032608) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 1187857) (lf 106115557073053) (lf 16980598971) (lf 1187857)) (node (lf 8043618171440365453450) (lf 123709085556881) (lf 3490135) (lf 8043618171440365453450)) (node (lf 7315267629) (lf 8265118743802991411352) (lf 136349911810076) (lf 7315267629)) (node (lf 1396146674501828630) (lf 15168225446) (lf 1396146674501828630) (lf 1396146674501828630))) (node (node (lf 12013756563) (lf 106115490054320) (lf 1139548161054572732) (lf 12013756563)) (node (lf 14899396750) (lf 981902380739747986) (lf 3211625) (lf 14899396750)) (node (lf 11812552846) (lf 1810525) (lf 138550948364346) (lf 11812552846)) (node (lf 136901614297269) (lf 139104127393965) (lf 136901614297269) (lf 136901614297269))))) (node (node (node (node (lf 1204359) (lf 106115288703129) (lf 15839592624) (lf 1204359)) (node (lf 10182981059645284720658) (lf 1679561) (lf 3162371) (lf 10182981059645284720658)) (node (lf 35736342732817) (lf 14832804051) (lf 3391859) (lf 35736342732817)) (node (lf 11879686289) (lf 123709890978005) (lf 138551351017536) (lf 11879686289))) (node (node (lf 900812294115631238) (lf 1414163272302936090) (lf 2007157) (lf 900812294115631238)) (node (lf 12282159251) (lf 13490512009) (lf 3260709) (lf 12282159251)) (node (lf 1384615) (lf 999917878962176198) (lf 83572547584016) (lf 1384615)) (node (lf 32439284424723) (lf 9298167940976811278492) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 95118293049483) (lf 68723570860061) (lf 1693419988130267224) (lf 95118293049483)) (node (lf 50031738724379) (lf 14832771277) (lf 3440961) (lf 50031738724379)) (node (lf 15637749897) (lf 123709622509721) (lf 123155503644696) (lf 15637749897)) (node (lf 12685058227) (lf 123709958095056) (lf 12685058227) (lf 12685058227))) (node (node (lf 936828446616682632) (lf 9298023808194401697948) (lf 2072701) (lf 936828446616682632)) (node (lf 990895282651873428) (lf 15101206673) (lf 3490139) (lf 990895282651873428)) (node (lf 15906218155) (lf 1558296054712647754) (lf 119858981978166) (lf 15906218155)) (node (lf 101167352037526) (lf 1908937) (lf 101167352037526) (lf 101167352037526)))) (node (node (node (lf 9597689991) (lf 136902151184553) (lf 1990771) (lf 9597689991)) (node (lf 117110136316053) (lf 1630279) (lf 3350935) (lf 117110136316053)) (node (lf 53328528744465) (lf 16443449557) (lf 3375481) (lf 53328528744465)) (node (lf 1450153) (lf 139103053766869) (lf 136353804124246) (lf 1450153))) (node (node (lf 9597722763) (lf 102816351084699) (lf 136905641320661) (lf 9597722763)) (node (lf 14429905047) (lf 15638143177) (lf 3408183) (lf 14429905047)) (node (lf 12282290311) (lf 999917328870719638) (lf 105562780467216) (lf 12282290311)) (node (lf 102816485367955) (lf 1843423) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 9731956875) (lf 139101174472891) (lf 136904835801273) (lf 9731956875)) (node (lf 14698127515) (lf 663627) (lf 3178821) (lf 14698127515)) (node (lf 11611234443) (lf 136904298930389) (lf 100066027552796) (lf 11611234443)) (node (lf 16443187381) (lf 15638225063) (lf 16443187381) (lf 16443187381))) (node (node (lf 5570207763) (lf 1581121) (lf 1711436585126035516) (lf 5570207763)) (node (lf 14966546583) (lf 63228026216531) (lf 3408225) (lf 14966546583)) (node (lf 12684992653) (lf 121510733439131) (lf 138550679928886) (lf 12684992653)) (node (lf 35737953558553) (lf 16712016073) (lf 35737953558553) (lf 35737953558553)))) (node (node (node (lf 11208351879) (lf 9150449853405433594024) (lf 1666395641519685682) (lf 11208351879)) (node (lf 47832447000599) (lf 14430036103) (lf 3383707) (lf 47832447000599)) (node (lf 160532187676712) (lf 16443416725) (lf 3539321) (lf 160532187676712)) (node (lf 106114751766673) (lf 139103322218701) (lf 138553095848026) (lf 106114751766673))) (node (node (lf 11476787339) (lf 1126003273486450842) (lf 139104933028053) (lf 11476787339)) (node (lf 48932092911641) (lf 6107521035) (lf 3359035) (lf 48932092911641)) (node (lf 11879653543) (lf 53332287348761) (lf 136349106503696) (lf 11879653543)) (node (lf 133603213598867) (lf 1843297) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1187983) (lf 139100906021037) (lf 136904768684216) (lf 1187983)) (node (lf 12550627467) (lf 5436416017) (lf 3359063) (lf 12550627467)) (node (lf 3020251149) (lf 123709622395033) (lf 119857237147676) (lf 3020251149)) (node (lf 1499191) (lf 15571108006) (lf 1499191) (lf 1499191))) (node (node (lf 10403111059) (lf 1441187618644951072) (lf 139104664395965) (lf 10403111059)) (node (lf 122056126677134) (lf 120410953375891) (lf 3539297) (lf 122056126677134)) (node (lf 11879637135) (lf 9224371956933029675162) (lf 123157785346106) (lf 11879637135)) (node (lf 66524816023577) (lf 16980484301) (lf 66524816023577) (lf 66524816023577)))) (node (node (node (lf 13356032135) (lf 9150449853405299277976) (lf 1126034063570518194) (lf 13356032135)) (node (lf 10268893319) (lf 99135754527527676485877768) (lf 3244321) (lf 10268893319)) (node (lf 12081004712) (lf 1540279456911376406) (lf 3416479) (lf 12081004712)) (node (lf 12953460905) (lf 139103053652125) (lf 138553498501216) (lf 12953460905))) (node (node (lf 42333143965709) (lf 35738222026797) (lf 1117027414004367540) (lf 42333143965709)) (node (lf 972861642219094152) (lf 6241787981) (lf 3522875) (lf 972861642219094152)) (node (lf 11879653513) (lf 123709622509781) (lf 102264782405656) (lf 11879653513)) (node (lf 1089973376620322962) (lf 1585320401054597152) (lf 1089973376620322962) (lf 1089973376620322962))) (node (node (lf 114908697059469) (lf 139101174472877) (lf 16846315739) (lf 114908697059469)) (node (lf 85837127663781805736280084) (lf 14027432081) (lf 3539287) (lf 85837127663781805736280084)) (node (lf 7315365933) (lf 9150593986187843240088) (lf 138548935098396) (lf 7315365933)) (node (lf 1396146674501730326) (lf 1908841) (lf 1396146674501730326) (lf 1396146674501730326))) (node (node (lf 14161240211) (lf 12953551032) (lf 1139548160517701820) (lf 14161240211)) (node (lf 122056126677134) (lf 1089988771796639890) (lf 3244397) (lf 122056126677134)) (node (lf 11812520078) (lf 68725987057755) (lf 119859653066816) (lf 11812520078)) (node (lf 106115288719529) (lf 138554371571884) (lf 106115288719529) (lf 106115288719529))))) (node (node (node (node (lf 1204363) (lf 136902151184565) (lf 15839396016) (lf 1204363)) (node (lf 86321931657363) (lf 1745097) (lf 3219847) (lf 86321931657363)) (node (lf 53328528777233) (lf 16443416787) (lf 3424627) (lf 53328528777233)) (node (lf 1450157) (lf 123709890977997) (lf 119861129461846) (lf 1450157))) (node (node (lf 900812294652502150) (lf 1414162721943142426) (lf 68727597867123) (lf 900812294652502150)) (node (lf 14429642899) (lf 14564335817) (lf 3326247) (lf 14429642899)) (node (lf 12282290311) (lf 999917878962176150) (lf 85771570872336) (lf 12282290311)) (node (lf 63225878470707) (lf 9298154428528259072156) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 112711552966797) (lf 68723839311901) (lf 1693419988130267192) (lf 112711552966797)) (node (lf 10537361555) (lf 15906513101) (lf 3506497) (lf 10537361555)) (node (lf 1400875) (lf 136903762043081) (lf 1245208) (lf 1400875)) (node (lf 16443154611) (lf 123709958062288) (lf 16443154611) (lf 16443154611))) (node (node (lf 936845489248256140) (lf 9298023808194401632412) (lf 68727329235005) (lf 936845489248256140)) (node (lf 990895282651873420) (lf 1008921229187940496) (lf 3539291) (lf 990895282651873420)) (node (lf 12685025453) (lf 1558296054712647706) (lf 123157516910646) (lf 12685025453)) (node (lf 100617260679318) (lf 1908905) (lf 100617260679318) (lf 100617260679318)))) (node (node (node (lf 11208302727) (lf 136902151184537) (lf 64329148424243) (lf 11208302727)) (node (lf 117110136348821) (lf 5839069255) (lf 3449251) (lf 117110136348821)) (node (lf 53330676293657) (lf 14564368533) (lf 3408249) (lf 53330676293657)) (node (lf 12953460881) (lf 139103053766861) (lf 123159932829786) (lf 12953460881))) (node (node (lf 10403029131) (lf 138001260044443) (lf 136905641320629) (lf 10403029131)) (node (lf 7896026202252887867526) (lf 14564270217) (lf 3424567) (lf 7896026202252887867526)) (node (lf 7046766631) (lf 1777753) (lf 119856431841296) (lf 7046766631)) (node (lf 133603213615283) (lf 14967070935) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 9731956875) (lf 103916399665309) (lf 136905574121688) (lf 9731956875)) (node (lf 120409073885339) (lf 663623) (lf 3293509) (lf 120409073885339)) (node (lf 12550758539) (lf 123709622493337) (lf 102265050841116) (lf 12550758539)) (node (lf 12685058197) (lf 15637995687) (lf 12685058197) (lf 12685058197))) (node (node (lf 10134659219) (lf 1441187618913452080) (lf 139105067245805) (lf 10134659219)) (node (lf 14966546575) (lf 120410953392339) (lf 3440993) (lf 14966546575)) (node (lf 15906349229) (lf 138003407855771) (lf 105565599039546) (lf 15906349229)) (node (lf 66524816023607) (lf 16712016041) (lf 66524816023607) (lf 66524816023607)))) (node (node (node (lf 13355835527) (lf 9150449853405433594008) (lf 1666395090623021106) (lf 13355835527)) (node (lf 47832446984211) (lf 117661167575174) (lf 3277077) (lf 47832446984211)) (node (lf 1417385) (lf 1761367) (lf 3187075) (lf 1417385)) (node (lf 12953460909) (lf 123709890863261) (lf 1835104) (lf 12953460909))) (node (node (lf 11476885643) (lf 1126003273486385306) (lf 139104933028021) (lf 11476885643)) (node (lf 84628054252200188107210772) (lf 120410282221707) (lf 3391803) (lf 84628054252200188107210772)) (node (lf 12416524455) (lf 66526426882121) (lf 138548129792016) (lf 12416524455)) (node (lf 1089973376620331187) (lf 1585320401323098192) (lf 1089973376620331187) (lf 1089973376620331187))) (node (node (lf 1171595) (lf 106115557138589) (lf 16980599027) (lf 1171595)) (node (lf 14698111115) (lf 6510223377) (lf 3408215) (lf 14698111115)) (node (lf 7315234859) (lf 136903761928345) (lf 123155772080156) (lf 7315234859)) (node (lf 11437233557518980268054) (lf 127558517047462) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 12013723795) (lf 106115557171377) (lf 1139548161054703836) (lf 12013723795)) (node (lf 14899429526) (lf 133605092909203) (lf 3228003) (lf 14899429526)) (node (lf 11476983951) (lf 9224371956933029609626) (lf 1523770) (lf 11476983951)) (node (lf 106115288719541) (lf 16980484269) (lf 106115288719541) (lf 106115288719541)))) (node (node (node (lf 40134926016521) (lf 1531963) (lf 1126034063570387122) (lf 40134926016521)) (node (lf 12282175639) (lf 14027399367) (lf 3178789) (lf 12282175639)) (node (lf 1368103) (lf 1540278906820018198) (lf 3441021) (lf 1368103)) (node (lf 12953460881) (lf 9298167940976811344076) (lf 1982578) (lf 12953460881))) (node (node (lf 86321394720907) (lf 35738222026781) (lf 1135041812513849524) (lf 86321394720907)) (node (lf 972878684850667668) (lf 7315628109) (lf 3350935) (lf 972878684850667668)) (node (lf 15637815465) (lf 136903762043093) (lf 105563317338136) (lf 15637815465)) (node (lf 1482805) (lf 123709890961617) (lf 1482805) (lf 1482805))) (node (node (lf 97316511015049) (lf 139101174472861) (lf 16846315707) (lf 97316511015049)) (node (lf 85837127663781805736280076) (lf 15101206729) (lf 3359067) (lf 85837127663781805736280076)) (node (lf 11879686315) (lf 9150562459341049888920) (lf 102266795671606) (lf 11879686315)) (node (lf 1396146124410372118) (lf 66527500509225) (lf 1396146124410372118) (lf 1396146124410372118))) (node (node (lf 14161436819) (lf 12953551024) (lf 1139544861982818492) (lf 14161436819)) (node (lf 18143888220177) (lf 1089990970819895442) (lf 3309933) (lf 18143888220177)) (node (lf 11409866894) (lf 53332555816989) (lf 123158187999296) (lf 11409866894)) (node (lf 101717107875993) (lf 15906709681) (lf 101717107875993) (lf 101717107875993))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13222d2c2a70515 0x144c28844c98926 0x111c2d4c4c50b4f 0x144c27745ab84ea) (w 0xef4288c5110b5b 0x148c28645af8892 0x16ce29184ea8b63 0x12aa25ac5230969)) (q (w 0xb042d245b18b62 0x28c09381e48583 0x49e0f781d88147 0x1012220c1cd0881) (w 0x9a2dac409058e 0xa9c195400f801e 0xeb407d45b7853e 0x122425281148b73))) (q (q (w 0xc0c1604489892e 0xddc1ba83c3078a 0x53c00442c18752 0x146c28e84ec892f) (w 0x16ee05080fa894b 0x222dec0a101ed 0x125428c45bf80ae 0x13c627984f0892b)) (q (w 0x6741404519898e 0x170e16f83c68b83 0x6742e2c2590239 0x171e140827d02ce) (w 0x130a247c48f095d 0x137a257c51b0a3a 0x172627584df8a46 0x12da2e5c4910975)))) (q (q (q (w 0x172c27244b78a3a 0x172e064800889cb 0x122404245cd818e 0xa040b38268810b) (w 0x1234268448984fa 0xe541c8828a891b 0x173e094817889a3 0x174606980d70011)) (q (w 0x11222e9c5230955 0x174c26045d58b52 0x88a2ecc1dd0baf 0x124425845db8342) (w 0x177628984d88923 0x143426ac52309a9 0x17860c1827e8bbf 0x4a40f345e384ba))) (q (q (w 0x179e1c7828a8bcb 0x146a2f4c4d509d5 0x4fc08e451b8a3a 0x15fc0f7859a827f) (w 0x80c0f145eb8ace 0x17be0c4811c8bdb 0x4722f8c3850515 0xeb424145f38306)) (q (w 0x35406880088beb 0x17e602b80f88bef 0x3442fdc09b01ed 0x17fe2b780090bfb) (w 0x4522f9c1890be5 0x6e2243c4870942 0x128611b823108be 0x3f2300c2c30575))))) (q (q (q (q (w 0x12dc256460380ae 0x181601b8008896f 0x3da303c4590905 0xb7c268460981a6) (w 0x183628e84e08c17 0x182c2b644d789ae 0x183e215844e8adb 0x184609283e707b1)) (q (w 0x114c22a81d1027d 0x178c08e413f82ce 0x185609483d88c27 0x157230bc12902fd) (w 0x168a30cc241047e 0x5ea30dc559048e 0x98c074461d829e 0xab4204461f873a))) (q (q (w 0xe042c74621854e 0x85a2cec5570b3a 0x86210bc21b0232 0x6e210dc1170236) (w 0x188e119823700f6 0x18a283c5130a0d 0x140a312c031006a 0xb1c1fe45238a46)) (q (w 0x18a620484050c4f 0x18061ba860106f1 0x1414315c51d0959 0x125624a85028c5b) (w 0x22134c1c904d1 0x18be0558503814e 0x18c60e181c90469 0x17da287c51b0a1d)))) (q (q (q (w 0x18ce07d80f90156 0x127c242c5170909 0x112224fc1150002 0xcec22444298852) (w 0x141628e85048a2f 0x160228ec2af0049 0x105231ac5a103de 0x16c42254637884e)) (q (w 0x57c0a845b183ba 0x18ee0bf817d0c73 0x18f60f681ef0a91 0x145a249c4930979) (w 0xaa417344bd83e6 0x112a28bc405080e 0x8ec23d463f8a22 0x12dc0ec4641884a))) (q (q (w 0xe361c685e6896f 0x5ea2f3c30d0879 0x5ea321c16102ce 0x74421e4645826a) (w 0x88a323c47d08ee 0xf942014649834e 0x1936188847c8c97 0x160a327c0590011)) (q (w 0xe1c145465183e6 0x1956185828a8ca7 0x195e19e83410515 0x138232cc3530515) (w 0x73421f44e18c56 0x194a315c44f08aa 0xce42244653870a 0xa040e4827e8cb7)))))) (q (q (q (q (q (w 0x424284cc8cbb 0xc141e144858506 0xb7e16f828a899b 0xf0a32fc04d01f1) (w 0xd7c330c3c7058a 0x9f21afc2850512 0xa9c1e1413f827e 0x8c1454663878a)) (q (w 0x199615082968047 0xe8e1d182890749 0xde61bc82c306e9 0x76a1d2c2db0789) (w 0xbb40d3836709c2 0xaa414f83d889c3 0xdc401c82ba8ccf 0x1754138403986ea))) (q (q (w 0x175616583fc86e3 0x158a334c0d90469 0xec41d9856505da 0x19ae1f184088ac7) (w 0x19b61aa834f0515 0xb7a32cc34d0cb1 0x5ac2ea42df85b2 0x472337c4090806)) (q (w 0x19ce0048671829a 0x120a33ac12b024a 0x115c23b467788be 0x1916322817e8cf3) (w 0x19ee1b385c90771 0x3ca33ec0cd01f1 0x124426d467f809a 0x13642d683b88923)))) (q (q (q (w 0x16b612f827c89b3 0x11b2255c5b30955 0x13cc26d44af895e 0x12ce26584b289b7) (w 0x77a2d9c2450445 0x4dc22a46818966 0x1072341c3eb07aa 0xa5a20ec42f0356)) (q (w 0x1a161e983d5003a 0x19e2343c3e3089d 0x133c14146898856 0xa0c24684a6899f) (w 0x123628884448507 0x10c621883910cf1 0x129e1e2830b078d 0x3a345c3e30805))) (q (q (w 0x11c30f400f8272 0x4e61d6865e808f 0x452000c48b0001 0x134c14e41158946) (w 0x13cc24c429d8a26 0x1266265849a8917 0x45224dc50b09ed 0x13a426741158a16)) (q (w 0x12a625f84a88947 0x16ca000c4bf0001 0x8fc13844bf818a 0x11242ef831a8997) (w 0x10240b583fc899f 0x10b434343fd8806 0xa44147848489a7 0xa4612d827e851f))))) (q (q (q (q (w 0xbea242c4af04e5 0x73c04844af80f2 0x3dc07180e700de 0x600084f880df) (w 0x112a048c3970749 0x6041ee82750b52 0x107a274c4070806 0x47c1ec44f385d2)) (q (w 0x36a27bc28d07ba 0x2940f144f9800a 0xf340f0450b8366 0xf8c33743cd88a2) (w 0xfc40c084848a27 0x12161f184030812 0x134a2d9c2950011 0x25426745df869a))) (q (q (w 0x81c106811c899f 0x1a3604a831a8c3f 0x133a347c0150011 0x190422444cf83e6) (w 0x1354264850d04e2 0x128c27f464189ba 0x13ec1f044a387e6 0x41e443e1890e)) (q (w 0x121e02880fa8003 0x9fa27dc2570239 0x1a1227fc1970496 0x5c196469187c6) (w 0x1a560b3811c8d27 0x1a5e1ee811f07a9 0x1a661d980a1064d 0x1a6e1cd839d0515)))) (q (q (q (w 0xbfa34ec0c70011 0x1a7e195832500f2 0xf4a350c4fd07e5 0x1a9614986a387ca) (w 0x100a353c19f04fd 0x1012354c2a3053e 0xff2355c4070552 0x22356c28507ca)) (q (w 0x66c08e407980f2 0x11ac25283b88d5f 0x9c428c83b88d63 0xf6c15183d48d67) (w 0x1ad616984028547 0x6e235bc2950655 0x1ae611c8237038a 0x176a35dc2df0789))) (q (q (w 0x11741ba841f0186 0x1aec19e83c28bb7 0xa7c34f46bd8756 0xa4c34f46bf850e) (w 0xaec1bb4293850e 0xe417e800700fa 0xbf612a811c8577 0x11421bbc19f0501)) (q (w 0x9c423581e9084a 0x13d427684c90a36 0xf8c24282d30776 0xeec252846c890b) (w 0x6ea252c383048a 0x6ee0f381e50386 0xa2a096c0a9025a 0xcfc14546c187da))))))) (q (q (q (q (q (q (w 0xa84342433f868e 0xd44145434787a6 0x83c140435786ae 0x1a1c188862a8d87) (w 0xb142d246c587c6 0xfb431545a58616 0x90413846c7850e 0x1b2e12082728d93)) (q (w 0x1b3614382a90c55 0x472100c2010239 0x1022367c26104c6 0x66420546d185a6) (w 0x121612084848da7 0x11e236ac1b10469 0xcd434646d787ee 0x1b6603b82348d1b))) (q (q (w 0x11aa36dc13d0049 0x14441dc46dd884e 0x171612e85c48a23 0x472207c40f03b5) (w 0xbdc19346df82d6 0xa1414483588dc3 0x1b9615683588dc7 0x92373c3e9089d)) (q (w 0xc0c17f405f80be 0x123624683bc8dd3 0x1bae14483f50c8d 0x1bb61f5821108a9) (w 0xc62377c2ed0635 0x29407b46f185da 0x1bd622d84828de7 0x13422e2c5c504f9)))) (q (q (q (w 0xd4e1e383c506a6 0x1bde14582cb0805 0xf4a270c09509c1 0x3141b346f987c6) (w 0x1e600c80788df7 0x21237ec04d0011 0x2cc18081c100da 0x3741b3813102b2)) (q (w 0x137c138827301be 0x13d427584c90932 0x7d42b5406d847e 0x2ce122846c810b) (w 0x37619d81f50d65 0x94c098c24f0239 0xe5c1c9828a82b3 0x9ce0e282388383))) (q (q (w 0xdfc33d4301846e 0x14e029817c872f 0xeda2b5c18702f5 0x4941ea46b386fa) (w 0x1c0606580f88dff 0xd92257c303095d 0xd822e4c3b90b92 0xa021aec35d050e)) (q (w 0x1c0e0cd83618416 0x9f227dc25b09f5 0x1c1e12b8705840a 0x8d2148c1950521) (w 0x95c13e4709836a 0x1c3609281788e17 0x1c3e11b807b0465 0x122388c167080d))))) (q (q (q (q (w 0x12607180e502da 0x1d40b6c0330011 0xc9403c832a8e27 0xf7408f85b080f3) (w 0x9d22d8c3d307b6 0x1ba419545d98bb2 0x1c5605580088dd3 0x47238bc0770011)) (q (w 0x29c304471982ca 0x1c6e0a786b88c13 0x15da38ec12903c9 0x594202471f8c32) (w 0x17660f685d88e43 0x24391c0ab01f5 0x12de25b82228e4b 0xf62393c0a701ed))) (q (q (w 0x35c07c4729855a 0x1cb622b84828e57 0x762397c1a70829 0x5c1ed4731834e) (w 0xc2c1934015802a 0x1c05742f185e2 0x143c23447338006 0x1cd61f183d48a1f)) (q (w 0xf2a1fdc3fb08f9 0x5c408e4737881a 0x1ce61c183b882e3 0x36606c84610471) (w 0x27439dc05901f5 0x1cfe06985fa8e7b 0x5ec0bc80330d1d 0x1d0602b864e8d1f)))) (q (q (q (w 0x1a3a3a1c14b0239 0x52c387c2370e1e 0x143e28784468e8b 0x193a3a3c1870d1d) (w 0x61c0bc817d029a 0x1d2603e87408c9f 0x8d2288c5110891 0xa5a3a5c23902c2)) (q (w 0x724119474d8546 0x4ec09b81788e9f 0x1d4e12a86228ea3 0x10f217dc30505f5) (w 0x1ec0f3464d8c9a 0x52c32182368eab 0x1d3e0e1874e8eaf 0x157221dc64d0875))) (q (q (w 0x15d22aec37d06fe 0xb7c204464d8bee 0x1d6e1e583d48eb3 0x1d762ba837f0a9d) (w 0x1c9a3afc0c70e4d 0x472393c3b301a2 0x16407e476184a6 0x1d0431947638156)) (q (w 0x22319c7270766 0x117c3844765802e 0x15541c185948e13 0xb5c29a43838aba) (w 0xf0c33083a68abb 0x4ec0af811c874f 0x1986215847882bf 0x1de11880770941)))))) (q (q (q (q (q (w 0x12a250c4d90ddd 0x136603180690592 0x8be241822f02fd 0x3e23b3c13d0175) (w 0x26c07947698bee 0x8ac3a8476b81a2 0x13ce21284f28457 0xa021c1c3830b39)) (q (w 0x1f420f459d841a 0xbea384c70908be 0x4ac0be436d86da 0x1d6e22f875a8edb) (w 0x1dbe16d82e10515 0x1dc60c681870239 0xb14268838d0741 0xb9a3b9c3110d36))) (q (q (w 0xd40a847758512 0x45c3a8877782fa 0x1ab23a8c13b026e 0x11f2356c28705be) (w 0x10123b9c4790ee6 0xb7c1e0477987c6 0x11fc0e484508783 0xb8c145477b886e)) (q (w 0xf0c18883a68efb 0x98423d477f8902 0xfae1f583d48f03 0x99a267c339099d) (w 0x11fa132c2650236 0x472133c69b04c6 0x1e227dc4fb0bc2 0x151200ec003003a)))) (q (q (q (w 0x166a03cc3330672 0x1e603c8549066a 0x15062c4833b0a81 0x6260c481fd0501) (w 0x7f605287550de5 0x150603c85410b19 0xade1c382b706e5 0xdce2cb83350a8d)) (q (w 0xd40bc43878b16 0x19b42e1458d82fa 0xfbc3144755850a 0x198622b86608f07) (w 0x1c5a3c2c1250239 0x1e1e11a8237029e 0xb02357c1950d5d 0x195c1e342c18716))) (q (q (w 0x10e621c828a8f13 0x12ba3c5c28906b5 0xecc2dd43218642 0x16ee1d8867c895f) (w 0x121a304c3b30c11 0xec439f467d813a 0xade1d482b68e7f 0x4b235fc2a70d7d)) (q (w 0x45c3c1412d800a 0x6d60da87088f07 0x372384c0070e35 0x31403640dd821e) (w 0x1a4e009869280db 0x9ea27cc00309f1 0x5940a8471b8436 0xb9a3c6c1790b1a))))) (q (q (q (q (w 0x4c0f242e78f16 0x1e3e3bb81788f17 0x7940f0878b0e2d 0x80238bc17d0b1a) (w 0x31c379420183f6 0x2940d981e68de7 0x6ac0d98672814b 0x79e08185508367)) (q (w 0x9fa339c0370d1d 0x17442fc478b82c2 0xdc07947918012 0x16e23c9c05702f6) (w 0x1174241479580aa 0x74422847978762 0x1e6e02a80fa8f33 0x16223a6c74d07b5))) (q (q (w 0x16262cc858f0dde 0x8ca2ccc307064d 0x10ec36b423388be 0xc1c21f479d87ee) (w 0xc2418381d2887f 0x1e7e0c9817a8613 0x11e2119c1b10465 0x4c38947a188b6)) (q (w 0x10ee21d87a08e27 0xc9c19682a10ca9 0x1e8e19c86ee8f43 0x1e9615482a708a9) (w 0x78217ec25105f9 0x125436e47a78252 0xd9c279846a892b 0x4b4094874c86cf)))) (q (q (q (w 0x69c0ed446b8796 0x1ea622c847a89e7 0x7960ff812303c9 0x187c2e2819d0b39) (w 0x47c0a381788b3b 0x16762f1859c8b8b 0x149230fc1cd0239 0x1eae2ac81070206)) (q (w 0x1eb62a3833b0b41 0x5ea00ec4810039 0x1e841ba47af82a2 0xdd61d782f306f2) (w 0x3da1bcc30d0881 0xbb439744418026 0xaac03080248e5f 0x3dc03880bd00c3))) (q (q (w 0x1e86240809b01f6 0xd601a802d02e1 0x12041e184710efd 0x11c602a879e82e3) (w 0x3e20cac19504fd 0x5bc387477f875a 0x6140c5811c8f3f 0x2e00581208f63)) (q (w 0x3e2090c0c70bf5 0x13c30e45fb80aa 0x5600a874c809f 0x2430ec0c90cbd) (w 0x1ed61f184508f67 0x1a821f5c12507d5 0x59431446a1822a 0xe4c3b741658ef2)))))))) (q (q (q (q (q (q (q (w 0x31c07947b78786 0x177c16f47b98136 0x146c30683668bbf 0x18363bb870c86cf) (w 0xfdc23e86ab0d35 0xac415584088eef 0x18e600186388f77 0xf0a3dec37f0df5)) (q (w 0x1dba1a6c6bb069a 0x1efe1e183c5069e 0x1f0622b842b08f5 0x1f0e26084b50c91) (w 0x1f1627a84930c91 0x101c31082cb0515 0x1f2617283c48f8f 0xf0a3e5c30b0f8d))) (q (q (w 0xfe436047cd89a2 0x1df21fcc4070812 0xfe61fc86c185ba 0x1c5a338c67102f5) (w 0x72423c477d8252 0x1aac3b947cf839a 0xb8c2044773880e 0x1f1c1e347d187ca)) (q (w 0x7bc2a644a7894e 0x1f4e0b3826a8f8f 0x11223eac3330b41 0x119e286827108ce) (w 0x10523ebc14b0c51 0x7bc2b4441585da 0x6c60d8859e8fb3 0x1de23edc3b10b21)))) (q (q (q (w 0xfe23eec16f02ce 0x60431443f98332 0xac615880248fbf 0xd6a3f0c1ef0b41) (w 0x114c228830b055a 0x52c0c2817a8fc7 0x18f4042853a8fcb 0x18f4328853e810b)) (q (w 0x18f604a85468a77 0x167a328c1ed0a8d 0x7bc294442b8856 0xf7436847e78a6a) (w 0x1fa61be85a28da3 0x11523f5c23f0ab1 0x82408e47ed87c6 0x1a0634084dc8fdf))) (q (q (w 0xfea3f8c0890175 0xe761318481073a 0xfee044826101c9 0x1dda35ac3dd0d69) (w 0x4dc1ea477784c6 0x32c2ac41378286 0x1fd61d885648fe7 0x1fde08481110a4d)) (q (w 0x114e104842f08a5 0x1fe60f783330895 0x1fee04e805101e5 0x156a3fec5a501c5) (w 0x22c05f47c78f8e 0xbb420b408b86a2 0x5bc3144417834e 0xdf42c847ff880a))))) (q (q (q (q (w 0x68425b48018b46 0x201621784509007 0x1a2a403c37f0aa1 0x5bc202480987ea) (w 0x20361d9858a9017 0x1682407c25d0f39 0x184a408c5a30b3a 0x171e2e3820b040a)) (q (w 0x1c12409c1070a65 0x1f542c548158492 0x1c1612c8704902f 0x203a0cac25d0329) (w 0xa4408e480f8236 0x1d763ae85728523 0x16662f385990879 0x45c0ce83e70c51))) (q (q (w 0x206e383811c9033 0x154e29c83350aa5 0x121a395c04d0e55 0x1ece37987b30152) (w 0x35e22e80d706e9 0x202e0cb880b04fd 0x18c03382ab004d 0x207612d85e08557)) (q (w 0x1f22030c00d00c1 0x167440747c9875a 0x1cae1d8872a901f 0x10ea3cec11b0f39) (w 0x143d0443b88b6 0xdd622e83748f43 0x1dd2366c2a70d99 0x5c3744775850e)))) (q (q (q (w 0x3141cb46e98d26 0x15641bf8590872f 0x20861fb8406903f 0x1aea411c3390a8d) (w 0x209e1e18825869e 0x162a414c1d10f69 0xccc2ba48239046 0x1eec01245718ae2)) (q (w 0x20ae3d585968f77 0x165a416c65d0239 0x1e2c08e482f8666 0x5e40c4877d03ee) (w 0x15e20c4c1910252 0x17cc33841f78ae2 0x58e0b182aa8ae3 0x43429645f382f6))) (q (q (w 0x15bc087853c8ce3 0x19c6338853e8f17 0x2ea403c8070af9 0xde228ec0bf0a3a) (w 0xde6211842108ae 0x196a210c18d0239 0x43c292442383ea 0x41c296465b8222)) (q (w 0x120a3fbc7f70aa2 0x1164375436f86de 0x1ba600286e88dd7 0xff224ac4950c6d) (w 0x5b2239c2cb08e6 0x7cc2a3416d80fa 0x7d60fa84e88c6f 0x121a274c1050a49)))))) (q (q (q (q (q (w 0x2843cd44878156 0x40408585268a4b 0x20c639380088a4f 0x14e2370c0a70dc1) (w 0x5a402544e989d2 0xd1a419c06500d2 0x4d43c1483587c6 0x1e0e1a184d2826b)) (q (w 0x9a241bc0ab0d6d 0x86e140827f0436 0xbc241cc481078d 0xbc61d380db014e) (w 0x1c542dbc5b70515 0xb141788393018e 0x157c25f854c8e2b 0x12d40eb856d0aca))) (q (q (w 0x68413a84c10ba6 0x5fc08e811f03a6 0xdc00387470c8a 0x9b406482650066) (w 0x15b60c0817a83af 0x75c274c52709d1 0xdc06482e50ada 0x21413682170066)) (q (w 0x14f4080854e83af 0x24c05681d68adb 0x5c407d84af0626 0x1c540648033074e) (w 0x20e422f84570902 0x1c56240872483af 0x31c38a87130b6d 0xb1424082f10726)))) (q (q (q (w 0x74c122880285e3 0x161410b856104ca 0x47408f856f0aa2 0x1a3c322817f0322) (w 0x32400380c30e8e 0x1582132c033006e 0x18dc2b443938a76 0xc4c05682650b42)) (q (w 0xe9c0b880fb095e 0x75c17880c90066 0x20e422f84570902 0x113c20c832482e3) (w 0x75e24082a9053e 0x5c40eb87830515 0x1d920b8c839058a 0xc9c19580fd05ee))) (q (q (w 0x75e0b884810c5e 0x17e2132c2c30571 0x5c60b881d70902 0x75e00b80130655) (w 0x372154c6cb0b01 0x16042d085470482 0x75c2e640dd8b2e 0x120405080fb01ee)) (q (w 0x115c1d1837b01ba 0x37622b851302e2 0x20742ea8191080d 0x115c0b883a301ba) (w 0xae6240883681bb 0xc1430e8503064d 0x374162839f0eea 0x5c41d184810572))))) (q (q (q (q (w 0x37622b85a308ae 0x14ca0a1c1430239 0xae62c081718222 0x37622f80dd0aed) (w 0x16842a382cb03e9 0xefc1a183450cae 0x37419785970b02 0x151c080855883eb)) (q (w 0xd040e085810587 0x7d42cb80dd068a 0xefc0c887ca83eb 0x11341b142cb81ba) (w 0x67408e870b0e0e 0xa14162866f0f96 0xb2c1d1839f103a 0x67606e830b08ae))) (q (q (w 0x132415441f583ea 0xcbc1bd83b909ea 0x44433e85328553 0x32406385810012) (w 0x151a165c0a101ee 0xcae2c082f1821e 0xe8c24082a90596 0x1f2c0c085a3076a)) (q (w 0xc2c1da839f058a 0x37622b81f501ba 0x4720fac2070e15 0x372154c6af06c2) (w 0x37622f8577033a 0x120a0cec1f30b61 0x37606e82cb8766 0x14c21a1c1710b2d)))) (q (q (q (w 0xd8e32d85450216 0x17021cfc6fd01e9 0x207408e83a38416 0xb841e343a78e0e) (w 0xefe195859685c3 0x1f4220cc19302f9 0x19c42bf444d8326 0xd04268458586c6)) (q (w 0x16de1d9872c8b63 0x14922e0c1af0e85 0x170411a45258766 0x4ac0294235846e) (w 0x17061d985bc80a7 0xd141e345d58196 0xa5409583da8c6f 0x156408485808cb7))) (q (q (w 0x126e24d84fc8cdf 0x1d4a009c0130dd1 0xfc07144fd88b6 0x19c61e5868281c7) (w 0x1d6a33ec1cd0425 0x202209ac3e3026a 0xfdc38842d985b2 0x1a2c0b5866a8d5f)) (q (w 0x1a2e31080bc82d7 0x19ca374c0570ad5 0x191408e4673800e 0xf6a37ec14f0eae) (w 0x8bc07e470b8252 0x78e0fc81e2845f 0x11ea388c4db0de1 0x1c842b547138392))))))) (q (q (q (q (q (q (w 0x58423f4715830e 0x1d3c311472187ee 0x14fc04a85608c47 0x5740ab82248e4b) (w 0x576042839282af 0x12da15dc3890575 0xe641e14393834e 0x1d3e17087cc8e8f)) (q (w 0x19c22e1c5c30f99 0xfe21f7c3ef0c1e 0x10d61fb8267086a 0x155a338c38d0f51) (w 0x1d4e2bf85750996 0x1d3a3a2c1870e89 0x48c38b474f875a 0x1a1414f83d28247))) (q (q (w 0x1d2e240874a8e2f 0x12040e881c5083d 0x1b5622f86d483a3 0x1d5e3aa81c1104d) (w 0x1ff23adc37d0771 0xf9c204405d80ba 0x1e0e0e487988ecb 0x52c12581830e1d)) (q (w 0x1c3e10388048497 0x11523ccc017052d 0x1d12227c44f0cfa 0x1fc0dc44558fba) (w 0x13441aa82e080ff 0xf943ac41b98f7e 0xf82170c4d10722 0xa7c3cc41338266)))) (q (q (q (w 0x4943b2817d07ae 0x1e7c314435587ce 0xf742d543d7880a 0xf8620384030302) (w 0x6bc11a836d083d 0x6be0da845f0232 0xf5a0dac63f0e71 0x199c3cc436d8fae)) (q (w 0x4743c2861102fa 0xef42f486ee87af 0xe042ac43e5866a 0x7bc2b743818b46) (w 0x124427945ab8af2 0x254333c31d0c23 0x13cc2eb86c88cfb 0x1ac016804a8baf))) (q (q (w 0x1d436c402d80d2 0x2fc157865480d3 0x1354346406b8176 0x1b662d287ca8cab) (w 0x10600180410555 0x84a0f1c1ab03c5 0x10b426987b506a2 0xd4608b811b07f2)) (q (w 0xd6a1fcc5df02d5 0x19ac186862105be 0xc72186c7b50fda 0x1ce619a842d812a) (w 0xf0227ec11b09f9 0xa8a1e0c3890cae 0xccc1dc42a38256 0x1d6639580088e8b))))) (q (q (q (q (w 0x1d960cd820b04f1 0x19a2370c3b30dc1 0xe3c375466988c2 0x1ba60a686e8871f) (w 0x8d2331c3ad0cc5 0x116c09a423588be 0x10608b8040826b 0x1bf222fc3ab0f11)) (q (w 0x6341aa46eb81aa 0xf061d583c086ab 0xaea2f9c1170be5 0xeb43a342bb88b2) (w 0x1bae02b86ea8dfb 0xaea2f9c1850be5 0xd4431342bb8752 0x3da1a8c7790cd6))) (q (q (w 0xc6a313c3b1019a 0xccc28846418c82 0x1d1e2d085970a23 0x16ca3c4c2fd08f5) (w 0x35c1ba832d01a6 0xc92069c2f3075e 0xbbc1e040d78836 0xebe062855686eb)) (q (w 0x20b40c1864304fd 0x9fc0b784068783 0x6441404197832e 0x16ce3c585748837) (w 0xa0231fc63f0eb5 0xca23c5c11d0ea2 0x6614a83db0032 0xa562bb86190b01)))) (q (q (q (w 0x168a194c16102f1 0x16ac2af46198d62 0x1f040b786888b57 0x1a260f786c882df) (w 0x1832358c37d0b2d 0x1e02306c1170f0a 0x139411347818866 0xdae17681a706d6)) (q (w 0x1bde18585a50ded 0x155c2bf81050a61 0x3407d45318fee 0x634091400d813a) (w 0x26404b849e8247 0x33c160449f83e2 0x117c32b87b6819f 0x11cc20140918122))) (q (q (w 0xf8c37b86c48583 0x1bec272864888e7 0x1b1617684ce89cb 0xf0a330c6610b3d) (w 0x72c05e4785875a 0x8c01640bd8182 0xfdc32540238336 0x192e1aa811c805b)) (q (w 0xf9c0c683d70811 0x15f21ebc1170232 0x150a1f3c54303da 0x161c2be85930846) (w 0x12040e687128813 0x1bbc26b86fa8847 0x6e42cd44d785da 0x41408485490a6a)))))) (q (q (q (q (q (w 0x44429a45498202 0x64433545878b36 0x1b1e20686c68e27 0x13542e9840f0635) (w 0x1de4163866a881f 0x155e0808556858f 0x18123ccc1c10789 0x17ec238873d0136)) (q (w 0x17dc32f46058f36 0xac22ffc56f0bfe 0x1643b64145828a 0xec422085ba8563) (w 0x6242c04441819a 0x18de1d586368b77 0x119a0dcc3ad0371 0x119e26e84d50992))) (q (q (w 0x3d6064804d01e9 0x9ca32fc5190d91 0x9ce3c386eb029e 0xa2c14f80d70d49) (w 0x1a1c30783b307fa 0xf8c163833f09a6 0xa7e252855881af 0x5c00d822f0259)) (q (w 0x5e094870b0e9a 0x6c0a785030e99 0x1bca00dc3db02fe 0x13e4079412d875a) (w 0x1d7a0a7c059013a 0xecc391422f8766 0x25440680fc87fb 0x13fc31444a58126)))) (q (q (q (w 0x13e6095800889a7 0x50a281c33b0c7d 0x50e140865d09fe 0x6d2232c46509a6) (w 0x8bc00441b583e6 0x18fe243861d09a7 0xea43aa8653104d 0x129e25383c48753)) (q (w 0x1192329c0c90bf1 0x7cc0ee44658322 0xfcc25485008d4b 0x554015803d0292) (w 0x10b2015c0df08da 0xf8c38b403d8672 0x70c2f240df82d6 0x55604f871c8293))) (q (q (w 0x206a0b2c3e302c9 0x8ac10c442d903a 0x9fc32e82810436 0x6ac3b8422b8312) (w 0x1542254c7a70efa 0xbcc2ed4501818a 0x1c6c31442f38b3e 0x1bae0c481910ffe)) (q (w 0x1a0c0e686e90239 0x9ca341c7ed0d0e 0x1714110427381aa 0x69c25984930e62) (w 0x120412780688443 0xcbc227807880d3 0x474034815080f3 0x93e2e680f280d3))))) (q (q (q (q (w 0x9360c8824d04fd 0x16262a280950b11 0x1af22e2c3ad0b2d 0x1bce1d685c30b62) (w 0x2092385c72d0b3d 0x1c5e3aa85c309a2 0x139233bc6770b3d 0x1802272c0c5048a)) (q (w 0x120412546018762 0x1c6e08785808497 0xf8c0c8880b0c51 0x5ea195c32b0e47) (w 0x79408e81850366 0x27c02a81e30bda 0x61619582030146 0x142c3a085cb01e5))) (q (q (w 0x28c0c28531013e 0xcac1da81890406 0x5c439185808147 0x6160c786c282e3) (w 0x6141a8819302e1 0x28e19580a302e2 0x18a20b8c3cb0d21 0x50e27f81910286)) (q (w 0x167a091c1ff0245 0x6ac2cf418588ba 0x6ce217859e8357 0x167a0f1c4330b3d) (w 0x103421e41e5883e 0x80e20682fe83ff 0xbe217fc4570b3d 0xbdc2cf42f9881a)))) (q (q (q (w 0xcae206846285ef 0x6da0dec40d0379 0x10342f341b7881a 0xf2e206862a86a3) (w 0x167a20fc6790b3d 0x1034323442f8862 0x10ce206869e8863 0x167a149c40d0525)) (q (w 0x1034366443d8bb6 0x117620686be88af 0x1c220ddc40d0375 0x1e5c2cf4463881a) (w 0x142e206879c89ff 0x11aa119c2330b3d 0x103421d446b881a 0x172e3e0859e8877))) (q (q (w 0x167a20ec41d0b3d 0x10342cc436786ce 0x176e206880e8b33 0xe3a1bcc3790b3d) (w 0x1034009438f881a 0x37606e859e8027 0x167a11ac2350b3d 0x103415d45e78dc2)) (q (w 0x17b620686228577 0x10fa307c60f0b3d 0x1c3c2cf443f881a 0x6be0d7859e8c47) (w 0x167a314c6d50b3d 0xfe42cf41d183a2 0x18ae20686b887f3 0x13f2069c0d30b3d))))))))) (q (q (q (q (q (q (q (q (w 0x5bc2cf44fd881a 0x191e3c0859e82df 0x11ca2dbc5b70b3d 0x103400b4473881a) (w 0x177e2ef859e802f 0x167a03fc40d00fd 0x2942cf40d781ae 0x12a6254859e814b)) (q (w 0x167a2c4c40d0b11 0x28c2cf445388a6 0x5c620681708147 0xff2206c7e70a59) (w 0xc2408e43fd80b2 0xff400442038406 0xff605082c28613 0xff42cfc6530011))) (q (q (w 0x2ae1d980a70156 0xc9a1fec22f0e81 0x149c2a383450e92 0x3ec02a83fd0a62) (w 0x2ae1d980ab01ee 0xff60d387eb096d 0x3a40ce86f90ab5 0x168c2db86d90e6e)) (q (w 0x2dc04180090062 0x3f43b1832f0646 0x80a041c17b0766 0x2de19286f9042e) (w 0xa2c0e9808f0ab1 0x10142da821708de 0x19d405b83cf0d06 0x6f414987370596)))) (q (q (q (w 0x240a685a30b6e 0x1b24265823b0106 0x122c260817b04e2 0x176425885d30302) (w 0x2c431984a503ba 0x47c1d9876303da 0xecc3b185bf024a 0x15e421383e08107)) (q (w 0xf8c20083ff0bae 0x23e2c683d50b46 0x15e429e84270979 0x165c2d181650d92) (w 0x9d40c0817b0efe 0x7742e984c10a1a 0x28402b808f023e 0x18cc1d986030126))) (q (q (w 0x1cc42bb408f8156 0x47c05bc4c10ba6 0xdc38f817f04e2 0x18cc055808f0192) (w 0x2dc13a408f80ae 0x15dc04185468157 0x19cc30180a10c0e 0x18cc1d980ab0302)) (q (w 0x47c04781d5000e 0x30c1fe856c8107 0x3ec07c86530142 0x15c31983b30106) (w 0x174c2794083823e 0x17e2047c5770982 0xecc041817f006e 0x284328408380ae))))) (q (q (q (q (w 0x2ac04180088157 0x20e13680a70cb6 0x11f423d83f50871 0x1cd40b981648157) (w 0xe5c03683ba816f 0x166c2c1855b06fe 0x17a4378406d8af2 0xdfc199874501d3)) (q (w 0x59641785a081fb 0x13f20dec3950dc5 0x1ba0e9c11d0296 0x122037c28b0592) (w 0xcf4187873300ba 0x1dfc07b806f0512 0x3341c58663078a 0x1540be4049875a))) (q (q (w 0x7fa02ec1250316 0x1541e040cd862a 0x1e620c5c703031e 0xeac0484203875a) (w 0x123416b840c8123 0xf8210bc3330a22 0xf7410b857f0bd6 0xb8c36942178806)) (q (w 0xa4e238853084db 0xb2622c83b10905 0x15dc397862d09e5 0x162c05f80930b22) (w 0x45c0ea811b042a 0x143437784088597 0x13cc25885d309b6 0xb2c2d985410c7a)))) (q (q (q (w 0x61c35542e38b16 0xb24171432387ee 0x101a171c5c30bc6 0x99c29882dd0332) (w 0xfdc08d81ff0516 0x15242ad42dd8bc6 0x99c14943258b06 0xb7418983150e42)) (q (w 0x178c1fb82e30646 0x1c8423842e38b86 0x14c02a81628627 0x14c40cc860508e2) (w 0x178c1fb811704ce 0xc8c17184250b86 0x142c160847e82c7 0x99c13182ad054e))) (q (q (w 0x99e08d835107ee 0xb0420581670a15 0xc2c0de828b055a 0x1b920dec3f70b4a) (w 0xc4c29842a785be 0x13a42c042ad8bc6 0xab4172866d0583 0x101435782a70512)) (q (w 0x99c0de847f02ce 0xfdc08d816306a2 0x95421d41638bc6 0xfdc0b181bd8236) (w 0x98c0b0829282c7 0x12041d6850b054f 0xa9a0b1c5e302c6 0x1dca156c5e3075a)))))) (q (q (q (q (q (w 0xb8e1fb82ff0332 0x14c41ce81870a2d 0xeb42f182ad05c6 0x161c2c142ad87ee) (w 0xbfc1fb877285c7 0x58c156870a8617 0xc4e1ca828a82c7 0xa9a191c2df080d)) (q (w 0x58a153c6f304ba 0x1aa4219433d8de6 0x3aa1cec39b0d36 0x99c1ce847f019a) (w 0x6640b485310766 0x3361fb85b70236 0x29c00480350081 0xd608b811b0d32))) (q (q (w 0xc1c2cc80190eea 0x10608d847f06a2 0x14c400c8035064d 0x1041cd86d9060a) (w 0x1204355873705ba 0x16dc28580cd1042 0xcf42f1801987ee 0xd61648163054e)) (q (w 0xb8a00cc6f30031 0x135a020c32501ea 0x17fc089830b100e 0x178c02d819901ea) (w 0x32407b405b8162 0x15f402d8530819b 0x45424f849d019a 0x7bc0f881eb0666)))) (q (q (q (w 0x54c00480290082 0xb2400c858b0a76 0x7542f180350bd6 0xd4302853a8033) (w 0x1ac07240298bc6 0x14c404380c7008e 0xd429d81e90052 0x1cf429d40298bc6)) (q (w 0xa400c80350bc6 0x26c37480088033 0xd429d8019013a 0x142c15640198bc6) (w 0x1c5c00c40298902 0xd42f1853b0052 0x1c5c30285308033 0xd412e853b04c6))) (q (q (w 0xeb414940298032 0x98c12e81610052 0x4242ba40198032 0xd4a014c56f0a9e) (w 0x1de201ac34d0c16 0x642ce85310332 0xfb4136404187ee 0x1041a183f7086a)) (q (w 0x642ce85810032 0x11e0c387768083 0x6402083ad0069 0xd60c387788033) (w 0x16e133804187ee 0x1cdc34d86a90d45 0x20c2c0406b87ee 0x16ba072c3270e6e))))) (q (q (q (q (w 0x1d5c169857503ee 0x15bc2d5853d07c2 0xef435a844481d7 0x143428484f10666) (w 0xb2c2a240f58a46 0x3d437e81d50bd6 0x75436280eb0e5e 0x12040de82c90032)) (q (w 0x1094285805b0bc6 0x10408d81ff062a 0xfdc131806b08fe 0x3ae1648591062e) (w 0x120407580e50b15 0xc1c02d850b0bc6 0x11fc020811b03fe 0x16841fb826300d6))) (q (q (w 0xbfc023405b8082 0xbb433d404780b6 0x145422585a080b7 0x132c11f87c280d7) (w 0x15642c08577018a 0xf7422540e58b22 0xb2431a80e481d7 0x116c2f180470032)) (q (w 0xd61fb803505fe 0x15d207ac5010af9 0x11dc1bd82e10776 0x169c2788447084a) (w 0x15bc13884c5098e 0x10141ee85790b56 0x4561d7858e8227 0x12d427886490776)))) (q (q (q (w 0x1f120a9c4c1098e 0x15f42a883bb018a 0x54e0a982710ea6 0x1f1c0f780c50b25) (w 0x13d4249864901ea 0x7540a985eb0776 0xb4c089837b05c2 0x142c11d81670d5e)) (q (w 0xb240238041037a 0xfdc00c85e3006a 0x16a4138411383aa 0xd42fa4153888e) (w 0x584238877482c7 0xfdc218850b0d5e 0x58c01a81130082 0x16040f781528083))) (q (q (w 0xf742f180190b42 0xfdc3bc83f7080a 0x6410b85a08227 0x162c1bd85e30332) (w 0x10433082c501ba 0xb2423c83110742 0xfdc089816708fa 0x44e0ea8047006a)) (q (w 0x54e26384f10775 0x16ac203827105a6 0xfdc2b785750fba 0x3d20b4c16704aa) (w 0x124c2d382230ff2 0xeec27a84ef0b42 0x642f1837b02d2 0xc140f281a105a6))))))) (q (q (q (q (q (q (w 0x3742c5840507ba 0x11c20382c50742 0xfdc20f86d702ce 0x10408984250592) (w 0x1f742cb81d5006a 0xd408984250dae 0x11c01684d0808f 0x11c1fb842f05be)) (q (w 0x59c191402d8082 0x10bc01a802d08fa 0xb6020804707ee 0x8ec33085e30c69) (w 0x11e02083f7005a 0xdec06e87470b15 0x19842128163008e 0xb411d847d08f2))) (q (q (w 0xb2400c80350082 0x2c0ec401987ee 0x964353400b83b6 0xd63838546805b) (w 0x14ca020c2a10e51 0x97c3538597021a 0xe641df83990a8e 0x3d61d9863e808f)) (q (w 0x155a089c58106c6 0x79c2bf4163821e 0x20ca0b1c54702c6 0x5a63ca80550e66) (w 0x20cc032802f01f1 0xabc3b783ad00aa 0x134427481630e9e 0x58c1c883950b02)))) (q (q (q (w 0x195c0b441bd808e 0x13443a7876f055e 0xe440de8189008e 0x2d426b4169872a) (w 0x2d6062809509c2 0x14bc2aa80ff0a85 0x93405a852a83cf 0x3fc0c485690b16)) (q (w 0x7ae22e845e816b 0x6f41bd84d1016a 0xe240f38395075a 0xeb40f540b5808e) (w 0x7ae2688389072a 0x156c23a83e908a1 0x7c60f481f304fa 0x156c19784250dcd))) (q (q (w 0x14143d186ef082a 0x13cc25884ad09b6 0x2542a781a703e2 0x13440f5858b049a) (w 0x6f40c48569016a 0x11c1c4816903ce 0x1b0401140b58a8e 0xa1c142802d023a)) (q (w 0x8e0de8047032a 0x5a61d980a70f35 0x66c03181410501 0x3e4017802d023a) (w 0x121c0b48009009a 0xa02017c1950766 0x474279819b03d2 0x1bbc26e802d0966))))) (q (q (q (q (w 0x9342a980950a9e 0xe342aa802f0b16 0x6242b481030046 0x165c0de8047032a) (w 0x2d44158547016a 0x41c2954023808e 0x204c2ac402d8a9e 0xc4a023c597005f)) (q (w 0xe441d680230eaa 0x1cdc1e94023808e 0x18e39b874c808f 0x158c2b383970a99) (w 0x86a05ac55f0fea 0x1c8c0c481910286 0x5a621384ce8283 0xe8c40a824b0239))) (q (q (w 0x15a42728576832b 0x164417685a30ab2 0xeb41c18141032a 0xec41d981890b16) (w 0x5a40fa85a08283 0xbb42b48547023a 0x162c1d885910312 0xe9c40c85a30766)) (q (w 0x184a0a0c141103a 0x16b413f813b006a 0x12042ed403584be 0xbb42a0867a82d3) (w 0x81c1bf80c50f56 0x15142a1853d0d4e 0x964382827d0a72 0xd40b483d7023a)))) (q (q (q (w 0x9342c583b1075a 0x197201ac3b30282 0x83430941698322 0x66c1eb82188337) (w 0x2c41d981690312 0x17ba01ac141006a 0xd413e828104ba 0x4da01ac14102d2)) (q (w 0xb3c1db41378e6e 0x137c2ee84eb0de2 0x3a4359414189c6 0x5041b282cd05a2) (w 0x5063ea80e985da 0x166c0d382410929 0x8240a085670afe 0xbb401a83ad03f2))) (q (q (w 0xeb40a0859682d3 0x1cdc06f811c8283 0x50410883b301bf 0x1ac41d9858b02d2) (w 0xec42c885a3075a 0x520a0c5770a8e 0x5a60be80158e6e 0x151c104821101bd)) (q (w 0xccc33340df8766 0x24c2d085970ad2 0xd1c14682a5017a 0xffc39b83d30d0a) (w 0x61c08e81f90f9e 0xeb40f483b30902 0x4a40b4413b8276 0x66c3a882148337)))))) (q (q (q (q (q (w 0xbe20dec0350766 0x3bc0bd41e7860a 0x1c04d808102a2 0x3bc33987ae800f) (w 0x7c6072856883d7 0x5ea0fac17701e5 0x46c0f581f50e82 0x38429881f083ff)) (q (w 0x5ec0a886250062 0x7ac0ff80f10172 0x72c0f3878d000e 0x72421181c30f9e) (w 0x4ec0de811b03f2 0xd41d883ad0902 0x151c1d9858b03d2 0x1e0a0857701be))) (q (q (w 0xc61bd84230705 0x2f4197853100b5 0xf6c2c880110b2e 0xc42fb812b0832) (w 0x32c07680ef0e6e 0x1204318858b0186 0xeb401a83b10766 0x179411686168063)) (q (w 0x5ec3e985ec80b7 0x3bc02d81d30e86 0xd424080cb01da 0x9aa02dc031026e) (w 0x85411b82fd08aa 0x120401a8031026e 0xc409b876100b6 0x2e6240805b046e)))) (q (q (q (w 0x8dc05c86950b9d 0x16c01881370902 0x151c09b80310e86 0xdf40744007800e) (w 0x135416886f08063 0xbb41dc85c909d6 0x1fb439b883480b7 0x1cdc1aa40b98766)) (q (w 0x37e06a8462817b 0x2ec060808d06b1 0x4ac15183db0022 0xeb439b83b3013a) (w 0x26c0fa83008023 0x443a6800901a2 0x55405c848101be 0x193a008c7370766))) (q (q (w 0x16002811d0256 0x1d2c31580730175 0x15ac3dd80ef01e2 0x4740a5818708e2) (w 0x5542408011000a 0x1c2a383b3017a 0x26404b80008023 0x136c283831f082e)) (q (w 0x12ec25c82b505a2 0x69c176822706d6 0x15d42b381150003 0x69c11f856080e7) (w 0x139c2498227044a 0x15642bb80c50f7a 0x1cc0a3858b05da 0x5541d88147011b))))) (q (q (q (q (w 0x1f6c01a8007075a 0xecc05880110b16 0xccc16885c8812f 0x2661bf82ed01fa) (w 0x16a05cc55d00d9 0x2e402dc7ed065e 0x2e61bf82ed0132 0x32406384f902fd)) (q (w 0xcbc3f640bd81de 0x77c25884db0dde 0x71c3da40df8126 0x22c17c40e9836e) (w 0xec404d80870102 0x47c06f40818766 0x2043a0817f01e6 0x3a43ed83b30b16))) (q (q (w 0x2c4003801102aa 0x2e42ac4081817a 0x4400383b30b16 0x14c42e287db0162) (w 0x1b6a045c035075a 0x21c05f80bb0082 0x16407881750e82 0x136c3ea86ee8083)) (q (w 0x3cc04981df0962 0x5fc08f812b0b9a 0x69c04580810082 0x2c42c587db000e) (w 0x15a2040c5c50766 0x204058800702aa 0x26402d806c8103 0xb5c176854f0eba)))) (q (q (q (w 0x16e2b7852b0222 0x128419787ed03ed 0x15bc29581110b16 0xfec36f847c80db) (w 0xdec1be857b0d9e 0x324079809300da 0x19143dc812b0012 0x20402d804102fe)) (q (w 0x162c1d884810b8a 0xd400383ad0766 0x1063ed80b10022 0x2c4008863900c5) (w 0x10602081730766 0x15a437781a70d01 0x594377405b865e 0x69c0ef84b109b6))) (q (q (w 0x162c02d87ed0ad2 0x1c0aa80930fb6 0x274031811f0162 0x442bb83ad0766) (w 0x84060405b8162 0x164095817d0082 0x36a036c0b1000e 0x2fc01b80710b9a)) (q (w 0x2061d8805501e6 0x1e4c00480870119 0x5541d88041017e 0x162c01a8007075a) (w 0x1f6c1d980b10022 0x20402d806d028e 0x2c4003801100da 0x1d7433d406d80b6)))))))) (q (q (q (q (q (q (q (w 0x31c03980010052 0xbb406180370012 0x5141ec4001828e 0x21c02a81770176) (w 0x15407940298f72 0x1e4c0148008806f 0x401b8041012e 0x162c01a83b10cca)) (q (w 0x16c3ed83b30022 0x5540368569065e 0x60588007075a 0x1ec401087f1029d) (w 0x164095817d0082 0x1c1d8805b0002 0x5fa000c0b10022 0x102008c0590256))) (q (q (w 0x86000817b0326 0xa61ac82c70515 0x11a02dc30f0c42 0x3040a28025054a) (w 0x104386851d00b6 0x44010805501e2 0xeb405880070002 0xfbc1e540018766)) (q (w 0xf8c33580790eea 0x66a003c58b0a82 0xf8c22740218766 0xecc0008169024a) (w 0x15a2012c0350042 0x13ac26a82ed0d1a 0x103a020c2d7077a 0x162c2b28409012a)))) (q (q (q (w 0x13bc2d384eb02ba 0x162c16b83bd0082 0x12841bd86408083 0xbb401880950a6e) (w 0x14bc29a85290a5a 0x162c24085470082 0xec4003802502ba 0xecc1d680010b0a)) (q (w 0xeb42cb80350042 0x19ac3ba8028800f 0xecc003835d0c42 0x1a1a003c3ad0002) (w 0x6340c387ed0c3e 0xeb419785410043 0x9600380010766 0xb5c16786f10a5d))) (q (q (w 0x131c26a84f1077a 0x152a014c2750982 0x47421b81ed0062 0x5743da856907ce) (w 0xf92018c02903d2 0x14fc296872505ae 0x16142cb80310afa 0x4740d4846a8063)) (q (w 0x165a020c3b30f4e 0x16ec02081e90052 0x42c283b10062 0x940c083ad006a) (w 0x162c0038187031a 0x960c980078766 0x1622014c055049d 0xc626d84f10772))))) (q (q (q (q (w 0x136c018881f0b11 0x5742bb87310962 0xc60b1858b0a82 0x2d2020c44d02e1) (w 0x47c1d885410062 0xeb40b1805502fa 0x1c01280530052 0xc601a83b30002)) (q (w 0xc402787e509b1 0xa422680270082 0xecc000802500a6 0xa6003805d00aa) (w 0x13640258285001d 0x14c0be85f30556 0x1c02e80550326 0x41d980290e66))) (q (q (w 0x2bc2f98068801f 0x3c012805302f6 0x15402e80290e66 0x600380010766) (w 0xc32007c3ef089d 0x15420c40258332 0x600080070252 0x7bc13840078dea)) (q (w 0x17dc095801a8053 0x407c80fb0e6e 0xc609587688037 0x47402c812500c5) (w 0x9fa01ac01b0492 0x16439b874d02ea 0x111a00dc01b006a 0x1d0201ac42707ba)))) (q (q (q (w 0x1642fb8231035a 0x724414404182ee 0x169c3ec8446808f 0xf741c086dd0a3e) (w 0x168c2c887ff084e 0x11c2d0823b0b02 0x1040ac81c501b2 0x4a40bb8175023a)) (q (w 0x6c0038015024a 0x4600880088083 0x3e406880d50452 0x10840be40478002) (w 0x1642025c11d024a 0x10440d082ed0cd2 0x1f7c137404f8826 0x143c29083dd0992))) (q (q (w 0x18e2d185a108d2 0x1124197878502c9 0xfca034c5a1084e 0x13c0ad83c90936) (w 0x1434264852304de 0xdec15f80690a2a 0x4ca027c5a1084e 0x1124223815b066e)) (q (w 0x147c26485a704de 0x18c02786dd0a42 0x160421385690c6a 0x12c0df85a10b46) (w 0x186a023c0470b16 0x11c00085810e02 0x1e003801b0082 0x1b1a00dc7370e69)))))) (q (q (q (q (q (w 0x6a023c691106a 0x10400380010062 0x1c39b8016800f 0x1c4c2d040078002) (w 0xa428c87448037 0xc61a286988053 0xa2414281c10d75 0x16840b2844a8083)) (q (w 0x1a92025c4ef0b4e 0x19743c5404f812a 0x8d2034c81d00c7 0xeb41df406d8262) (w 0x1e61d983d680e7 0x5a040c3a50cad 0xbf411a40178002 0x2361d988168117))) (q (q (w 0x20041b684850aed 0x183c01080a30b46 0xcbc1d8848107c6 0x1714000808d0b02) (w 0xec13280e68043 0x11402b80c90c86 0x91c3f9403b829a 0xdf424080c306ce)) (q (w 0x7a43d3404589da 0x114314823b04e2 0xbc427a84c90362 0x6043be40458b76) (w 0x15dc36486cb03d2 0x13242dd82f1008a 0xe1c1dc404589ea 0xecc2dd82f1008a)))) (q (q (q (w 0xef2022c37d076a 0xcd41de408d8666 0x26609480a4812f 0x2761be81530d91) (w 0x17ea051c1a103b5 0xeb42e140a5875a 0x2d617f8646815f 0x33a05cc3b3090d)) (q (w 0x116c3c440bd88c2 0x32608c860c818f 0x86a067c00304e5 0xeb430e40d98312) (w 0x90c0ab846c81bf 0x64440e882c81cf 0xed42c287ab024a 0x95c35340e98162))) (q (q (w 0x49427d40ed8b02 0x3a408780ed0e36 0xefa074c1030ab2 0x14cc02a817d031e) (w 0x43405883b501d2 0x3a41d3854681d3 0xa2a017c2b9005e 0x3b604d80870d16)) (q (w 0x143402786970895 0xc7426e84d50966 0x25439b819d051a 0x1a411540ef83e6) (w 0x2c431984830322 0x3bc2c586070886 0xb1c19f86868163 0x3ce0a4871c81df))))) (q (q (q (q (w 0x5e40f4811f03b1 0x89c11d814704f6 0x69c25884bb0c92 0x98434d80aa81f3) (w 0x3a6074854681f7 0x3f60e681c303c9 0x202086c0e90b2d 0x2061d9874f0b62)) (q (w 0x14ca087c45d0381 0xc22088c55901fe 0x4441d98653045e 0x5840bd41118a8e) (w 0x154048808104d2 0x4441bb86a7031e 0x1d9a040c10d0c66 0x1c408e83610416))) (q (q (w 0x178c39e80718012 0x16f425780330142 0x24604087050766 0x12ba038c03300e1) (w 0x1c4257405980b2 0xecc05085bd00e3 0x9fa086c08100b2 0xde41e881830652)) (q (w 0x179c244832d0696 0x1c9c09082f700f6 0xcc02c810d0012 0x28404885bd095e) (w 0x17a03dc3b30102 0x2fc05d8349001a 0xecc32e827d039e 0x81408c80a1095e)))) (q (q (q (w 0x17e03d800d8102 0x9f4140816700e1 0x1c61d985bd0142 0x47c1c9802d0c99) (w 0x9dc0b0852502f2 0x1c9c0f480c30476 0x34038820b023a 0xc40c4856900be)) (q (w 0xecc09085bd00fa 0x82c08e85e10102 0x24040800d00e2 0x2042de84af0066) (w 0xdbc349400d8766 0x12bc1d985bd0766 0x12bc02f800d0026 0x14ca006c3b30102))) (q (q (w 0x2e42a385810216 0x5fa009c059001a 0x22016c17d02be 0xecc07b40598026) (w 0xe2c02483c280bf 0xe143b782c080e3 0x341d983c3078e 0x195c15b800880f7)) (q (w 0x1c4304801300f6 0x17c05083b3015a 0x174202fc0130ba2 0x182402c40718026) (w 0x1ee2e082c280b3 0x151c07f872b0a59 0x1ec2a880090b82 0x1ee3048013001a))))))) (q (q (q (q (q (q (w 0xe2c331806f0405 0x1c403d83b30b82 0x189a02fc05f05de 0x1cac2c2406f8142) (w 0x17c006805900de 0x14c4050839e80b3 0x341d9805902c6 0x174402f86090026)) (q (w 0x3433740598026 0x1be07a805f8b2e 0x194033813d004d 0x33400984d2804f) (w 0x342c280a10766 0x372032c05f00de 0xecc32b83c3021e 0x4c1d9859e80cf))) (q (q (w 0x34160406f845e 0x36c03e803080e3 0x28425780f70066 0x1641d9806f00e2) (w 0x4042c0403180ca 0x18bc3ca40338ab2 0xca02cc03100ca 0x16406f8547001a)) (q (w 0x1a62019c0650062 0x1dbc32b8033099a 0xc403283b305b6 0x195c02180268067) (w 0xecc31b83c70682 0x164019804d0026 0x20c4013c0650062 0x19c22f40138026)))) (q (q (q (w 0x2840388041017a 0x4c06a813901ee 0x17c009c0270766 0xc42ea81128063) (w 0x3600680270026 0x33a009c4410eb1 0x32c30e867f0902 0x2402a876a804f)) (q (w 0x9e06587fb004e 0x38c07082fb03a1 0x401d811d0112 0x2430e803f00ba) (w 0x173401b809b0026 0x144095863a8027 0x156401380130006 0x16041df83430212))) (q (q (w 0xaa2009c00d076a 0x9e009825b04ae 0x4c013819f04f1 0xc410282908063) (w 0x3a400980270eca 0x62c2a34027805e 0x156408381030a66 0x882013c013004e)) (q (w 0x13d42ac81e9048a 0xef41d3841b0322 0x15a401382d709fe 0xbe0c585330312) (w 0x81400480570ae1 0xe8c1d3841b029e 0x892017c21f005e 0x156412280c50056))))) (q (q (q (q (w 0x1264249851b074e 0x20043ad84f509da 0x9c017873f0b22 0x171c2d1818b0a66) (w 0x16f435b816c8057 0xecc25780a10d32 0x83c09f86c2805f 0xbc2c583330b42)) (q (w 0x1cf2015c02b065e 0xbe0158577032a 0x17f400480d50bf1 0xac2bb802f032a) (w 0xbe37a81428057 0xc617a80a7064d 0xc00e81d70c75 0xc01887908007))) (q (q (w 0xcbc1c3848308c2 0x120a001c02b076a 0x1164391401d830a 0x28c0f240318906) (w 0x144427a84250966 0x2c400e40338772 0x151c00180310b42 0xec40c485690056)) (q (w 0xee4255804e8007 0x1a43c7881f023e 0x760c8824d0032 0x168c37583dd0a05) (w 0x164422181f3003a 0xac2a3858b0006 0xc601381890ad2 0xfc42bb8069053d)))) (q (q (q (w 0x6c3bc846505a6 0x64401885a11022 0xf740da401b804e 0x35c2d186eb0b42) (w 0xee427880f90b6e 0x15a42ac881f018a 0x164401585470312 0xecc01785770322)) (q (w 0x1a400180270036 0x6c1d98191005e 0xbc19580d68037 0xecc0c8859d0906) (w 0xe1c2a3833b0b42 0xed4001801b0056 0x6e1b9880c8007 0xbe0fd87190465))) (q (q (w 0x1bba00dc3ad0035 0x197c3ad40318c22 0x3f417d8422806f 0xf5c04c84a9043a) (w 0xee0c483b30902 0x164201fc0450b45 0x401d85a3008a 0x195201dc5970762)) (q (w 0xee401984eb05d2 0x2d440f40338902 0x254019404186f6 0x15a400c811d0082) (w 0xf5c2bb80370b46 0x6c04285a10b22 0xecc01d858b0002 0xcc00e87e88083)))))) (q (q (q (q (q (w 0x15a42c0809503e6 0x6c02085910b42 0xecc01d858b0002 0x32c04585a2803b) (w 0x254019881f06fa 0x16442d083d70ad2 0x162c000801b010a 0x10600e83b30076)) (q (w 0xdf42c0824d0b45 0x2542d081f30066 0x162c000801b0ad2 0x10400e83b30076) (w 0x8d200ec5970b22 0x72019c06d04a6 0xeb42cb80270762 0x6ac1e6401d8a8e))) (q (q (w 0x80408e81b3083a 0x1e94173403b8902 0xecc0b580250fda 0x7b40ed4025803a) (w 0xba40f281a10ad2 0x120424785dd0636 0x10600e81b30036 0x1324138823b0dad)) (q (w 0x1f8c1dc81e909ea 0x1204215816f06f6 0x163c00e801b0766 0x15cc01787788037) (w 0x132413a86c90302 0xb4c0f4809709ea 0x1e40b580250fba 0x16542c7880d003a)))) (q (q (q (w 0x172a00dc3ad0036 0x165c01f860f0b4a 0x6c1f1816b0fba 0x1e41d685bb0076) (w 0x188200dc01d0762 0x13141ad82750302 0x7b407e80410606 0x15a42278451012a)) (q (w 0x12040d983e30b02 0x1e41d6880d0766 0x76000801b003a 0x7408e82130049) (w 0x41d680790036 0xeb42cb800300e6 0xac2cb401b8a8e 0x7e40d581e0803b))) (q (q (w 0x96000801b0252 0x6c10481b30f69 0x48c00d402b8002 0xb6016871c805f) (w 0x47201dc42d0035 0x9401780990c9e 0xa2012c0010252 0x15dc2d0881f0fd6)) (q (w 0xecc2c585810ad2 0x165a017c597004a 0x9d2017c02f0026 0x8f402584c90266) (w 0xee401481ef09ea 0x16042d085690aee 0x191c07d837b0532 0x162c010802f037e))))) (q (q (q (q (w 0x120400080250766 0x16440f78036807f 0x16842d185690aee 0x94010803f0b02) (w 0x4e2cb80130b2e 0x147201fc18d0191 0x26c3dc808700aa 0x85400286e90012)) (q (w 0xbc009803f023a 0x6c00e801b004a 0x171200ec02b0027 0x14c41c182950c32) (w 0x1dd434380ed084a 0xb1c02a83f706ae 0x1014010800900c2 0x140b581870e2a))) (q (q (w 0x47400d83e30dd2 0x760098079003a 0x7440e783210a39 0x9f40c1811d08a6) (w 0x83c01d86c3029e 0x4c03c801d0316 0x31a009c01b0002 0xecc12881e3035e)) (q (w 0x186c014401d8002 0x862c085a10ad2 0x64c029876b092d 0x6c298805508e2) (w 0xe0c010402f8026 0x162c0098119003a 0x7601780250766 0x3c4060805b0175)))) (q (q (q (w 0x61c238856b0f76 0x85408e80050296 0x6c01280130766 0xecc00e802187ae) (w 0x408c8032803b 0x41d980208003 0x6009801d0196 0x120401584550239)) (q (w 0x165c009800100f2 0xec400d8013032a 0x3cc0164001875a 0x438540138252) (w 0x7604782708037 0x120a010c0010ead 0x10fc19340258002 0x416380ef067e))) (q (q (w 0xe00185968057 0x165a016c3370945 0x64406c4027804e 0xb6198802c805f) (w 0x18a019c1910561 0x407b403b8322 0x10600085fc807f 0xe2021c00106bd)) (q (w 0x433b40398002 0x12e00086f4808b 0x1aea026c0010879 0x40fe40518002) (w 0x156000860480a7 0xd3202bc0010ca5 0x441340598002 0x17600084a680b7)))))))))) (q (q (q (w 0x1eca02fc00105e5 0x439d40618002 0x168401e85468003 0x156425f8590807b) (w 0x13dc02740638b46 0x19606e86bc809f 0xf7c16a801f0539 0x1a8414784a3005a)) (q (w 0xda417582b50566 0x31437d80b301ce 0x156429981a50346 0x16842c885a300c6) (w 0x1b643d08008803f 0xec0c881970dd2 0xb6001805b0066 0xf8c1fc86230239))) (q (w 0xcc23980588067 0xce2ce88190d5a 0x178c017802d0049 0x64401d8069022e) (w 0x134a001c0030066 0x1d406d402d80ae 0x13a43ca80a50e66 0x2f801a))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1228935),(1,1581242),(2,12080971911),(3,117660294938739),(5,11438305414780385902632),(6,1761313),(7,76473745614127876349018264),(8,11409703050),(9,12282151054),(10,117658885415027),(11,124259176734835),(12,16979959863),(13,2072690),(14,460548453629822359201147781142),(15,38459999444860076982826044600560628424340475961399),(16,15100780697),(17,9335047882586253582369),(18,250),(19,1835041),(20,299610809352780439751368302624),(21,76171514082643233106739315),(22,14429692038),(23,557138910998598657318870065185),(24,284753715345052498620337020950),(26,13873000950870357991480),(27,309514329630174497402702463008),(28,1126020867820241100),(30,12618689922693643943991),(31,1261718),(32,12550611091),(33,1117016417008984216),(34,1532018),(35,1135044010463379571),(36,8302021240796919079064),(37,2072763),(38,777500097263769101223275757627),(39,93696215605125393146109977),(40,15101296852),(41,12282282131),(42,1253521),(43,1286283),(44,16711950556),(46,15101198512),(47,777500097263769103972054827067),(48,12282208401),(50,123709689618546),(53,1945691385445941304),(59,56826413423925238221193367),(63,950359589014364275),(65,8338896678257447936055),(70,12987052816778589241376),(76,12282126450),(78,309514329630138468605683499040),(85,9335178522163578110133),(87,16980386008),(91,138555177058475),(105,120410952876146),(114,539799892430658722243904200736),(117,1693481561116835896),(147,11437526296992653131814),(150,123707340333203),(154,138005420925097),(178,136354474958935),(181,16711811245),(220,139103321661585),(221,6863013045421294633075),(256,136901614297260),(321,162183602864200),(330,1135012671697158205),(349,76472860111864444965453939),(364,139104932864205),(384,1126002723327918234),(415,136903762043084),(427,136903761952921),(440,36574286084320138514333728),(442,9335065931624144855244),(448,138548934844507),(455,1139547059865100403),(468,15101288601),(501,16711958697),(532,13872496542212319518776),(550,1646737),(555,1135044009322422387),(561,9224214310050988122227),(563,849264650346164774728439889952),(569,1135044010127720563),(578,75260244393928839265738784),(584,2810167),(596,12349530226),(601,3547447),(602,3383611),(612,3547457),(618,3383639),(623,3383643),(628,702645114417717281),(632,3514721),(638,9334894774494520754291),(639,1794162),(649,138555177017552),(653,3416445),(723,3449209),(732,15100723342),(733,1499200),(744,14698111110),(745,3383607),(751,136904298864754),(760,1013431426891743432),(768,1126020317459988618),(778,15570878647),(779,12282314894),(793,1761467),(805,124259176710316),(807,11611193490),(812,136904298930380),(813,15168364679),(824,1139544860841803964),(830,284752808613717738307371589657),(835,16712106200),(836,96718677800160054364004384),(839,96768433021074),(840,136904366014664),(844,118761685926041),(846,86322065784966),(854,16913277129),(866,36574286205931623916429337),(868,11806479192865622130720),(872,11812020305),(884,1417355),(886,136903694557337),(889,16980386007),(891,127558181658824),(894,139103322177693),(895,15571108009),(904,15827824379233628250182),(920,11437499272096421175334),(922,16711958694),(923,1859699),(924,12618009843414642122777),(928,1196175),(941,12987070831177367224352),(957,9335174027362191507637),(961,136904768463029),(967,102266393952422),(982,136349643186265),(986,16712106168),(996,15101296785),(1006,16711655597),(1008,136343804387383),(1014,16711876792),(1015,1121498023584923801),(1041,117657945710681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457762,get4 s2457762 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457762 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x24c01f80010d39 0x11342f8400180ae 0x13a401780430f92 0x12440ee400d801a) (w 0xce1be8484805f 0xd5c3f686ed0fdd 0x10e00185808077 0x151c01e804f0895)) (q (w 0x156201ec58b1046 0xe2027c533020a 0x11641c4838f06ea 0x116401680e48073) (w 0x1cdc001865b004a 0x1b44046402d83de 0x12c425984f100d6 0x643c7811f0e62))) (q (q (w 0x16e02181ef0aee 0xa6c15e82830015 0x10a41dc808d025e 0x169c278806b024e) (w 0x131426384c90ba6 0x16c0c082750982 0x165c0f781a702ca 0x162a005c0430aee)) (q (w 0x1684021800b005a 0x4018400b804e 0x1bcc19785910b16 0x75401086fd0092) (w 0xc1d480e48003 0x392016c1ef0002 0x72018c1ef0006 0x2ac11d8547012a)))) (q (q (q (w 0xaec2c5864b050e 0x11641c4838f0072 0x7bc000802d0062 0x15dc00587370032) (w 0x14200ec5a10086 0x340dc834f0046 0x168405781ef0002 0x7542bb800b003a)) (q (w 0x1ed2000c01b0086 0x47c21b873103d2 0x1cdc1f583d5023a 0x1ce2005c3e30032) (w 0x15d429e8095005e 0x12c43888542801b 0x162c006800b0cfa 0x1bdc3bd83f5067e))) (q (q (w 0xa840f482090ce2 0x1e0c34387b5065e 0x47c146811d086e 0x1cdc1ea83d30dfe) (w 0x6c00083e30032 0x196401d800e8017 0xc00583e305b2 0x6000801903aa)) (q (w 0x64c02e400b8b46 0x11cc2ef400d85ca 0x3e35680590a26 0x47c2d0803507a9) (w 0x13142e985a70e62 0x1f8439b86c90982 0x15dc02180010b46 0xd9200ec0270033))))) (q (q (q (q (w 0xcbc34c82e9059a 0x16441be875b013a 0x17a011c0a101a6 0xee42c8842506f6) (w 0x8c3d6803706e2 0x131c25a84df09e2 0x16840f786890982 0xc62011c2410b2e)) (q (w 0x13404682e9059e 0x164421284b509e2 0x1304263837b08ce 0x1a24014803706e2) (w 0x165c2d0816503de 0x2c12080230b16 0x9c00e80430aee 0x8e27f8064803b))) (q (q (w 0x8402a8381003d 0x16442bb801d0002 0x8c2c5803d0a36 0x12d426a84df0b4e) (w 0x130426184c50ba6 0x2c2d081ef0d12 0x642bb84ff0086 0x42c2a3400b803a)) (q (w 0x13c01080198a66 0x74001800d0b02 0x20c01f400b8016 0x1cd4023812b0ba2) (w 0xcc2c884ff0e6e 0x168c2c085970aee 0x9c00580010006 0x6000800b001e)))) (q (q (q (w 0x4a40dd400b8ad2 0x1d04009400f815a 0x2405485b88027 0x7609680570e82) (w 0x10a00fc04f0085 0x14c00740198032 0x2c0948737002e 0xda00bc4ff001f)) (q (w 0x168c2bb809f0f5a 0x4c0f485910b2e 0x6c25480990b76 0x5e00b800b001e) (w 0x7600b801d0015 0x169c30a833901d5 0x131414b85470b16 0x9c4054809f015a))) (q (q (w 0x2640f480130b42 0x10c00b86ad0952 0x3c00d801d052a 0x9c001c0030016) (w 0x8403080188027 0x400185690026 0x4c006801e8003 0x802000c0010006)) (q (w 0x12a404c81290c9e 0x60058001001e 0x1fc30040038096 0x1184180823908c6) (w 0x354000400b8002 0x3e0688000801b 0x2009c14b0001 0x11400040178082)))))) (q (q (q (w 0x6e03b80008033 0x200ec1350001 0x18cc000401f89fa 0x600380008043) (w 0xac00d80750d1d 0x1f740c384570d22 0x2dc00e811d02d6 0x9400180190e6e)) (q (w 0x3400980108007 0x5c2a34007801e 0x168c2c884270d8a 0x7c2c5800b0ad2) (w 0x8400080130b42 0x1c00180050012 0x408d81170dd2 0x185a001c0190042))) (q (w 0x840008013002a 0xc80030252 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  intro h53 h55 h59 h61 h79 h80 h95 h103 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u39 := (R (R (R Z4109 u53 53) u103 103) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u56 := (R u63 (R u55 (R u39 Z2814 39) 55) 63)
  have u51 := (R u63 (R u55 (R u39 Z2823 39) 55) 63)
  have u23 := (R u63 (R u55 (R u39 Z2826 39) 55) 63)
  have u87 := (R (R (R Z4029 u23 23) u53 53) u117 117)
  have u115 := (R (R (R Z4153 u51 51) u53 53) u117 117)
  have u120 := (R (R (R Z4158 u53 53) u56 56) u117 117)
  have good : Claims4 f s2457762 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1429,(R u120 Z2904 120),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨Z455,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u127 Z3255 127),Z455⟩,⟨Z789,(R u34 Z2132 34),Z3817,Z789⟩,⟨Z1182,Z2339,(R (R Z4074 u53 53) u117 117),Z1182⟩⟩,⟨⟨Z172,(R (R Z1469 u31 31) u61 61),(R Z2962 u123 123),Z172⟩,⟨(R u79 Z545 79),(R u98 Z1827 98),Z3489,(R u79 Z545 79)⟩,⟨(R (R (R Z940 u17 17) u23 23) u51 51),Z2200,Z3879,(R (R (R Z940 u17 17) u23 23) u51 51)⟩,⟨Z1235,Z2377,(R (R Z4160 u53 53) u117 117),Z1235⟩⟩,⟨⟨Z276,Z1504,(R Z3017 u114 114),Z276⟩,⟨(R Z616 u80 80),(R u98 Z1932 98),Z3614,(R Z616 u80 80)⟩,⟨(R u82 Z1010 82),Z2254,Z3929,(R u82 Z1010 82)⟩,⟨(R u18 Z1302 18),(R Z2482 u128 128),(R u18 Z1302 18),(R u18 Z1302 18)⟩⟩,⟨⟨Z386,Z1545,(R u127 Z3166 127),Z386⟩,⟨(R Z718 u80 80),Z2055,Z3735,(R Z718 u80 80)⟩,⟨(R u82 Z1107 82),Z2274,Z4035,(R u82 Z1107 82)⟩,⟨(R (R Z1389 u95 95) u123 123),(R (R (R Z2670 u50 50) u51 51) u56 56),(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1436,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z497,(R u98 Z1739 98),Z3324,Z497⟩,⟨Z793,(R u98 Z2152 98),Z3840,Z793⟩,⟨(R u87 Z1213 87),Z2358,Z4115,(R u87 Z1213 87)⟩⟩,⟨⟨Z194,Z1481,Z2968,Z194⟩,⟨(R u79 Z555 79),(R u98 Z1837 98),Z3525,(R u79 Z555 79)⟩,⟨(R u115 (R u87 Z961 87) 115),(R Z2220 u123 123),Z3901,(R u115 (R u87 Z961 87) 115)⟩,⟨Z1262,(R u127 Z2411 127),Z1262,Z1262⟩⟩,⟨⟨(R Z296 u66 66),Z1527,(R (R Z3094 u59 59) u64 64),(R Z296 u66 66)⟩,⟨(R u79 Z646 79),(R u98 Z1944 98),Z3619,(R u79 Z646 79)⟩,⟨(R (R (R Z1046 u17 17) u23 23) u53 53),Z2258,Z3938,(R (R (R Z1046 u17 17) u23 23) u53 53)⟩,⟨(R u82 Z1325 82),(R (R (R (R (R Z2511 u17 17) u33 33) u50 50) u51 51) u53 53),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R Z404 u80 80),Z1551,(R (R Z3199 u61 61) u64 64),(R Z404 u80 80)⟩,⟨Z722,Z2064,Z3756,Z722⟩,⟨(R u82 Z1114 82),(R (R Z2300 u47 47) u61 61),(R (R Z4045 u53 53) u117 117),(R u82 Z1114 82)⟩,⟨Z1394,(R u115 Z2681 115),Z1394,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1440,(R (R Z2933 u59 59) u61 61),(R u65 Z118 65)⟩,⟨(R Z509 u66 66),(R u39 Z1764 39),Z3337,(R Z509 u66 66)⟩,⟨Z797,(R u98 Z2160 98),Z3860,Z797⟩,⟨(R u120 (R u87 Z1217 87) 120),Z2367,(R (R Z4128 u53 53) u117 117),(R u120 (R u87 Z1217 87) 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1494 u95 95),Z2997,(R u65 Z226 65)⟩,⟨Z565,(R u98 Z1841 98),Z3578,Z565⟩,⟨(R u18 Z981 18),Z2226,Z3909,(R u18 Z981 18)⟩,⟨Z1274,(R u127 (R u79 Z2424 79) 127),Z1274,Z1274⟩⟩,⟨⟨(R u79 Z331 79),Z1533,(R (R Z3119 u123 123) u128 128),(R u79 Z331 79)⟩,⟨(R u79 Z656 79),(R u55 (R u39 Z1970 39) 55),Z3641,(R u79 Z656 79)⟩,⟨(R (R Z1074 u81 81) u117 117),Z2265,Z3946,(R (R Z1074 u81 81) u117 117)⟩,⟨(R u82 Z1332 82),(R u115 Z2636 115),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1629 u31 31) u64 64),Z3209,(R u65 Z437 65)⟩,⟨(R u79 Z768 79),Z2094,Z3762,(R u79 Z768 79)⟩,⟨Z1126,Z2323,Z4054,Z1126⟩,⟨Z1403,Z2753,Z1403,Z1403⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1444,Z2944,(R u65 Z128 65)⟩,⟨Z532,Z1799,Z3437,Z532⟩,⟨(R u82 Z907 82),(R (R Z2191 u47 47) u59 59),Z3873,(R u82 Z907 82)⟩,⟨(R u120 Z1224 120),Z2371,Z4138,(R u120 Z1224 120)⟩⟩,⟨⟨(R u65 Z238 65),(R Z1499 u95 95),Z3010,(R u65 Z238 65)⟩,⟨Z599,(R (R (R Z1899 u97 97) u103 103) u117 117),Z3593,Z599⟩,⟨(R u82 Z999 82),Z2233,Z3918,(R u82 Z999 82)⟩,⟨(R Z1285 u81 81),(R (R Z2458 u47 47) u64 64),(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z1539,(R u127 Z3153 127),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u79 Z660 79),(R u120 Z2051 120),Z3719,(R u79 Z660 79)⟩,⟨(R u18 Z1088 18),Z2270,(R (R Z3956 u53 53) u117 117),(R u18 Z1088 18)⟩,⟨(R (R Z1363 u31 31) u59 59),(R (R (R u115 Z2645 115) u119 119) u123 123),(R (R Z1363 u31 31) u59 59),(R (R Z1363 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1653 u80 80) u95 95),(R Z3225 u128 128),(R u65 Z447 65)⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R Z2111 u97 97),Z3774,(R (R (R u79 Z774 79) u80 80) u95 95)⟩,⟨(R (R (R u87 Z1177 87) u95 95) u119 119),Z2328,Z4063,(R (R (R u87 Z1177 87) u95 95) u119 119)⟩,⟨Z1423,(R u120 Z2795 120),Z1423,Z1423⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1430,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R u65 Z24 65)⟩,⟨Z459,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),Z459⟩,⟨Z790,(R u98 Z2145 98),Z3833,Z790⟩,⟨(R u87 Z1210 87),Z2345,Z4077,(R u87 Z1210 87)⟩⟩,⟨⟨Z186,(R (R Z1470 u31 31) u61 61),(R Z2964 u123 123),Z186⟩,⟨Z546,(R u98 Z1828 98),Z3491,Z546⟩,⟨(R u87 Z948 87),Z2205,Z3881,(R u87 Z948 87)⟩,⟨Z1236,Z2378,(R (R Z4161 u53 53) u117 117),Z1236⟩⟩,⟨⟨Z277,Z1509,Z3071,Z277⟩,⟨Z618,(R u98 Z1936 98),Z3615,Z618⟩,⟨(R u82 Z1011 82),Z2255,Z3930,(R u82 Z1011 82)⟩,⟨(R u82 Z1316 82),(R (R Z2484 u80 80) u128 128),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R Z400 u80 80),Z1546,(R Z3175 u117 117),(R Z400 u80 80)⟩,⟨(R Z719 u80 80),(R u120 Z2056 120),Z3737,(R Z719 u80 80)⟩,⟨(R u82 Z1108 82),Z2275,Z4039,(R u82 Z1108 82)⟩,⟨(R (R Z1390 u95 95) u123 123),(R u120 (R u115 Z2678 115) 120),(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1437,(R (R u120 Z2911 120) u128 128),(R u1 Z102 1)⟩,⟨Z498,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3327,Z498⟩,⟨Z794,(R u98 Z2154 98),Z3854,Z794⟩,⟨(R u87 Z1214 87),Z2359,(R (R Z4119 u53 53) u117 117),(R u87 Z1214 87)⟩⟩,⟨⟨(R u1 Z200 1),Z1482,Z2992,(R u1 Z200 1)⟩,⟨(R u79 Z556 79),(R u98 Z1838 98),Z3572,(R u79 Z556 79)⟩,⟨(R u115 (R u87 Z962 87) 115),(R Z2221 u123 123),Z3902,(R u115 (R u87 Z962 87) 115)⟩,⟨Z1265,(R u127 Z2414 127),Z1265,Z1265⟩⟩,⟨⟨(R Z298 u66 66),Z1528,(R (R Z3096 u59 59) u64 64),(R Z298 u66 66)⟩,⟨(R u79 Z647 79),(R u98 Z1948 98),Z3620,(R u79 Z647 79)⟩,⟨(R u87 Z1051 87),Z2259,Z3939,(R u87 Z1051 87)⟩,⟨(R u82 Z1328 82),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R Z405 u80 80),Z1552,(R (R Z3200 u61 61) u64 64),(R Z405 u80 80)⟩,⟨(R Z723 u80 80),Z2065,Z3758,(R Z723 u80 80)⟩,⟨(R u82 Z1115 82),(R (R Z2302 u47 47) u61 61),Z4048,(R u82 Z1115 82)⟩,⟨Z1398,(R u115 Z2682 115),Z1398,Z1398⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1441,(R (R Z2934 u59 59) u61 61),(R u65 Z125 65)⟩,⟨Z512,(R u115 Z1780 115),Z3339,Z512⟩,⟨(R Z798 u15 15),(R u98 Z2161 98),Z3861,(R Z798 u15 15)⟩,⟨(R u120 (R u87 Z1218 87) 120),Z2368,Z4131,(R u120 (R u87 Z1218 87) 120)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1495 u95 95),Z2998,(R u65 Z231 65)⟩,⟨Z581,(R u39 Z1854 39),Z3579,Z581⟩,⟨(R u18 Z983 18),Z2229,(R (R Z3913 u53 53) u117 117),(R u18 Z983 18)⟩,⟨Z1277,(R u127 (R u79 Z2427 79) 127),Z1277,Z1277⟩⟩,⟨⟨(R u87 Z332 87),Z1534,(R (R Z3120 u123 123) u128 128),(R u87 Z332 87)⟩,⟨(R u79 Z657 79),Z2011,Z3654,(R u79 Z657 79)⟩,⟨Z1076,Z2266,Z3950,Z1076⟩,⟨Z1337,(R (R (R u115 Z2641 115) u119 119) u123 123),Z1337,Z1337⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1630 u31 31) u64 64),Z3211,(R u65 Z440 65)⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),Z2102,Z3763,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u87 Z1156 87),Z2324,Z4055,(R u87 Z1156 87)⟩,⟨Z1404,(R (R (R Z2776 u50 50) u53 53) u56 56),Z1404,Z1404⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1445,Z2946,(R u65 Z129 65)⟩,⟨(R u79 Z539 79),(R u34 Z1811 34),Z3458,(R u79 Z539 79)⟩,⟨(R u82 Z910 82),(R (R Z2193 u47 47) u59 59),Z3874,(R u82 Z910 82)⟩,⟨Z1225,Z2374,Z4139,Z1225⟩⟩,⟨⟨Z244,Z1500,(R Z3013 u114 114),Z244⟩,⟨(R Z612 u80 80),(R (R (R Z1901 u97 97) u103 103) u117 117),Z3595,(R Z612 u80 80)⟩,⟨(R u82 Z1007 82),Z2242,Z3923,(R u82 Z1007 82)⟩,⟨(R Z1286 u81 81),(R (R Z2459 u47 47) u64 64),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z353,Z1540,(R u127 Z3154 127),Z353⟩,⟨Z669,Z2052,Z3722,Z669⟩,⟨(R u18 Z1089 18),Z2271,Z3959,(R u18 Z1089 18)⟩,⟨(R (R Z1364 u31 31) u59 59),(R (R (R u115 Z2646 115) u119 119) u123 123),(R (R Z1364 u31 31) u59 59),(R (R Z1364 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z1654 u95 95) u128 128),(R Z3226 u128 128),(R u65 Z449 65)⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R Z2112 u97 97),Z3794,(R (R (R u79 Z775 79) u80 80) u95 95)⟩,⟨(R (R (R u87 Z1179 87) u95 95) u119 119),Z2329,Z4064,(R (R (R u87 Z1179 87) u95 95) u119 119)⟩,⟨Z1424,Z2799,Z1424,Z1424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1432,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R u65 Z25 65)⟩,⟨(R Z483 u2 2),(R u98 Z1735 98),Z3317,(R Z483 u2 2)⟩,⟨Z791,(R u98 Z2148 98),Z3835,Z791⟩,⟨(R u87 Z1211 87),Z2356,Z4078,(R u87 Z1211 87)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1471 u31 31) u61 61),Z2965,(R Z190 u66 66)⟩,⟨(R u79 Z550 79),(R u98 Z1829 98),Z3493,(R u79 Z550 79)⟩,⟨(R u115 (R u87 Z950 87) 115),(R Z2217 u123 123),Z3895,(R u115 (R u87 Z950 87) 115)⟩,⟨Z1247,Z2379,Z1247,Z1247⟩⟩,⟨⟨Z281,Z1510,(R (R Z3092 u59 59) u64 64),Z281⟩,⟨Z628,(R u98 Z1942 98),Z3616,Z628⟩,⟨(R u82 Z1012 82),Z2256,Z3931,(R u82 Z1012 82)⟩,⟨(R u82 Z1319 82),(R (R Z2485 u80 80) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R Z401 u80 80),Z1549,Z3177,(R Z401 u80 80)⟩,⟨(R Z720 u80 80),(R u120 Z2057 120),Z3739,(R Z720 u80 80)⟩,⟨(R u82 Z1109 82),(R (R Z2297 u47 47) u61 61),Z4040,(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),(R u120 (R u115 Z2679 115) 120),(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1438,Z2912,(R u65 Z115 65)⟩,⟨Z501,Z1746,Z3328,Z501⟩,⟨Z795,(R u98 Z2157 98),Z3858,Z795⟩,⟨(R u120 (R u87 Z1215 87) 120),Z2361,Z4122,(R u120 (R u87 Z1215 87) 120)⟩⟩,⟨⟨(R u65 Z221 65),Z1490,Z2994,(R u65 Z221 65)⟩,⟨(R u79 Z557 79),(R u98 Z1839 98),Z3574,(R u79 Z557 79)⟩,⟨(R u115 Z963 115),(R Z2222 u123 123),Z3903,(R u115 Z963 115)⟩,⟨Z1267,(R u127 (R u79 Z2418 79) 127),Z1267,Z1267⟩⟩,⟨⟨(R u79 Z328 79),Z1530,Z3117,(R u79 Z328 79)⟩,⟨(R u79 Z648 79),(R u55 (R u39 Z1961 39) 55),Z3632,(R u79 Z648 79)⟩,⟨(R u87 Z1052 87),Z2261,Z3944,(R u87 Z1052 87)⟩,⟨(R u82 Z1329 82),(R u115 Z2624 115),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u1 Z415 1),Z1606,(R (R Z3201 u61 61) u64 64),(R u1 Z415 1)⟩,⟨(R u79 Z763 79),Z2076,Z3759,(R u79 Z763 79)⟩,⟨(R u82 Z1119 82),Z2309,Z4049,(R u82 Z1119 82)⟩,⟨Z1400,(R u120 Z2690 120),Z1400,Z1400⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1442,(R (R Z2935 u59 59) u61 61),(R u65 Z126 65)⟩,⟨Z522,(R u115 Z1792 115),Z3341,Z522⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z2163 98),Z3864,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1222,Z2369,Z4132,Z1222⟩⟩,⟨⟨(R u65 Z232 65),(R Z1496 u95 95),Z3003,(R u65 Z232 65)⟩,⟨Z584,(R u39 Z1867 39),Z3589,Z584⟩,⟨(R u82 Z997 82),Z2230,Z3916,(R u82 Z997 82)⟩,⟨Z1280,Z2435,Z1280,Z1280⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z1535,(R (R Z3122 u123 123) u128 128),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u79 Z658 79),(R u39 Z2018 39),Z3716,(R u79 Z658 79)⟩,⟨(R u18 Z1082 18),Z2267,Z3951,(R u18 Z1082 18)⟩,⟨Z1341,(R (R (R u115 Z2642 115) u119 119) u123 123),Z1341,Z1341⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1631 u31 31) u64 64),Z3222,(R u65 Z443 65)⟩,⟨(R (R u79 Z772 79) u80 80),Z2103,Z3764,(R (R u79 Z772 79) u80 80)⟩,⟨(R u87 Z1161 87),Z2325,Z4056,(R u87 Z1161 87)⟩,⟨Z1413,(R u120 Z2793 120),Z1413,Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1446,(R Z2960 u123 123),(R u65 Z130 65)⟩,⟨(R u79 Z543 79),Z1824,Z3471,(R u79 Z543 79)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2195 u47 47) u59 59),Z3875,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u120 Z1226 120),Z2375,Z4140,(R u120 Z1226 120)⟩⟩,⟨⟨Z262,Z1502,(R Z3015 u114 114),Z262⟩,⟨(R Z613 u80 80),(R u34 Z1916 34),Z3596,(R Z613 u80 80)⟩,⟨(R u82 Z1008 82),Z2250,Z3924,(R u82 Z1008 82)⟩,⟨(R Z1287 u81 81),(R (R Z2460 u47 47) u64 64),(R Z1287 u81 81),(R Z1287 u81 81)⟩⟩,⟨⟨Z383,Z1541,(R u127 Z3162 127),Z383⟩,⟨Z694,(R u120 Z2053 120),Z3724,Z694⟩,⟨(R u18 Z1094 18),Z2272,Z3960,(R u18 Z1094 18)⟩,⟨(R (R Z1366 u31 31) u59 59),Z2647,(R (R Z1366 u31 31) u59 59),(R (R Z1366 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z3227 u128 128),(R u65 Z450 65)⟩,⟨(R (R u79 Z776 79) u95 95),(R Z2114 u97 97),Z3813,(R (R u79 Z776 79) u95 95)⟩,⟨(R (R (R u87 Z1180 87) u95 95) u119 119),Z2332,Z4069,(R (R (R u87 Z1180 87) u95 95) u119 119)⟩,⟨Z1425,(R (R Z2804 u114 114) u117 117),Z1425,Z1425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1433,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R u65 Z28 65)⟩,⟨Z486,(R u98 Z1736 98),Z3320,Z486⟩,⟨Z792,(R u98 Z2151 98),Z3837,Z792⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2357,Z4114,(R u120 (R u87 Z1212 87) 120)⟩⟩,⟨⟨(R Z191 u66 66),(R (R Z1473 u31 31) u61 61),Z2966,(R Z191 u66 66)⟩,⟨(R u79 Z551 79),(R u98 Z1836 98),Z3506,(R u79 Z551 79)⟩,⟨(R u87 Z960 87),(R Z2219 u123 123),Z3896,(R u87 Z960 87)⟩,⟨Z1248,Z2380,Z1248,Z1248⟩⟩,⟨⟨Z293,Z1516,(R (R Z3093 u59 59) u64 64),Z293⟩,⟨(R u79 Z645 79),(R u98 Z1943 98),Z3618,(R u79 Z645 79)⟩,⟨Z1023,Z2257,(R (R Z3935 u53 53) u117 117),Z1023⟩,⟨(R u82 Z1323 82),(R (R Z2486 u80 80) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R Z403 u80 80),Z1550,Z3196,(R Z403 u80 80)⟩,⟨(R Z721 u80 80),(R Z2059 u103 103),Z3741,(R Z721 u80 80)⟩,⟨(R u82 Z1113 82),(R (R Z2299 u47 47) u61 61),Z4041,(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),(R u120 (R u115 Z2680 115) 120),(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1439,Z2922,(R u65 Z117 65)⟩,⟨Z504,(R u39 Z1751 39),Z3333,Z504⟩,⟨Z796,(R u98 Z2158 98),Z3859,Z796⟩,⟨(R u87 Z1216 87),Z2363,Z4124,(R u87 Z1216 87)⟩⟩,⟨⟨(R u65 Z225 65),Z1493,Z2995,(R u65 Z225 65)⟩,⟨Z562,(R u98 Z1840 98),Z3575,Z562⟩,⟨(R u18 Z974 18),Z2223,Z3908,(R u18 Z974 18)⟩,⟨Z1268,(R u127 Z2420 127),Z1268,Z1268⟩⟩,⟨⟨(R u87 Z329 87),Z1532,(R (R Z3118 u123 123) u128 128),(R u87 Z329 87)⟩,⟨Z654,(R u55 (R u39 Z1964 39) 55),Z3639,Z654⟩,⟨(R u87 Z1063 87),Z2262,Z3945,(R u87 Z1063 87)⟩,⟨(R u82 Z1331 82),(R u115 Z2630 115),(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1628 u31 31) u64 64),Z3208,(R u65 Z434 65)⟩,⟨(R u79 Z765 79),Z2091,Z3760,(R u79 Z765 79)⟩,⟨(R u82 Z1120 82),Z2321,Z4050,(R u82 Z1120 82)⟩,⟨Z1401,(R u120 Z2691 120),Z1401,Z1401⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1443,(R (R Z2938 u59 59) u61 61),(R u65 Z127 65)⟩,⟨Z528,(R (R Z1794 u97 97) u103 103),Z3417,Z528⟩,⟨(R u82 Z906 82),Z2170,Z3866,(R u82 Z906 82)⟩,⟨(R u120 Z1223 120),Z2370,(R (R Z4136 u53 53) u117 117),(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1497 u95 95),Z3004,(R u65 Z237 65)⟩,⟨Z588,Z1887,Z3591,Z588⟩,⟨(R u82 Z998 82),Z2231,Z3917,(R u82 Z998 82)⟩,⟨(R Z1283 u81 81),(R (R Z2456 u47 47) u64 64),(R Z1283 u81 81),(R Z1283 u81 81)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z1538,(R u127 Z3151 127),(R u87 (R u79 Z340 79) 87)⟩,⟨(R u79 Z659 79),(R u39 Z2020 39),Z3718,(R u79 Z659 79)⟩,⟨(R u18 Z1083 18),Z2269,Z3952,(R u18 Z1083 18)⟩,⟨(R Z1362 u31 31),(R (R u115 Z2643 115) u119 119),(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩,⟨⟨(R u65 Z446 65),Z1643,(R Z3224 u128 128),(R u65 Z446 65)⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),Z2106,Z3769,(R (R (R u79 Z773 79) u80 80) u95 95)⟩,⟨(R u87 Z1167 87),Z2326,(R (R Z4060 u53 53) u117 117),(R u87 Z1167 87)⟩,⟨Z1421,(R u120 Z2794 120),Z1421,Z1421⟩⟩⟩,⟨⟨⟨Z160,Z1447,(R Z2961 u123 123),Z160⟩,⟨(R u79 Z544 79),(R u98 Z1826 98),Z3488,(R u79 Z544 79)⟩,⟨Z917,(R (R Z2196 u47 47) u59 59),Z3876,Z917⟩,⟨(R u120 Z1228 120),Z2376,(R (R Z4159 u53 53) u117 117),(R u120 Z1228 120)⟩⟩,⟨⟨Z275,Z1503,(R Z3016 u114 114),Z275⟩,⟨(R Z614 u80 80),(R u34 Z1922 34),Z3613,(R Z614 u80 80)⟩,⟨(R u82 Z1009 82),Z2252,Z3925,(R u82 Z1009 82)⟩,⟨Z1288,Z2472,Z1288,Z1288⟩⟩,⟨⟨Z385,Z1542,(R u127 Z3163 127),Z385⟩,⟨Z695,(R u120 Z2054 120),Z3733,Z695⟩,⟨(R u82 Z1103 82),Z2273,Z4034,(R u82 Z1103 82)⟩,⟨(R (R Z1367 u31 31) u59 59),Z2667,(R (R Z1367 u31 31) u59 59),(R (R Z1367 u31 31) u59 59)⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3229 u128 128),(R u65 Z452 65)⟩,⟨Z788,(R Z2115 u97 97),Z3816,Z788⟩,⟨(R (R (R u87 Z1181 87) u95 95) u119 119),Z2333,Z4070,(R (R (R u87 Z1181 87) u95 95) u119 119)⟩,⟨Z1428,(R u120 Z2898 120),Z1428,Z1428⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
