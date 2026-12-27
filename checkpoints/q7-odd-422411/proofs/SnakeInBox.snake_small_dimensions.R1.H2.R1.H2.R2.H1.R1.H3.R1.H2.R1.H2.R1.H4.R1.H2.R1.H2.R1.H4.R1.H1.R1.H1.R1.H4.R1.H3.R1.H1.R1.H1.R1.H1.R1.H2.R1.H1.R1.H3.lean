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
private def s2526287 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 131951596797976) (lf 141838208024582) (lf 141838208024582)) (lf 11879686285) (lf 15906611405) (lf 132507057856689)) (node (node (lf 11745239183) (lf 1785946) (lf 11745239183) (lf 11745239183)) (lf 133602945179827) (lf 16443416787) (lf 138554707230906)) (node (lf 118209782145171) (lf 136901614280857) (lf 12765570287405265141786) (lf 3457327)) (node (lf 10625612834976674545680) (lf 12953551032) (lf 57731273482311) (lf 3211625))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (lf 97318524510351) (lf 62127843418129) (lf 16443662515)) (node (node (lf 114908697059469) (lf 1982578) (lf 114908697059469) (lf 114908697059469)) (lf 12148170901) (lf 12617996333166656897046) (lf 909407)) (node (lf 972878684850667656) (lf 12685107379) (lf 68725987057749) (lf 3277117)) (node (lf 127005875314855) (lf 13490512007) (lf 66528037642343) (lf 3252619))) (node (node (node (lf 2885902347) (lf 131953610063926) (lf 2885902347) (lf 2885902347)) (lf 62126769446957) (lf 132505178579089) (lf 136905641320661)) (node (lf 12013707411) (lf 101717107957911) (lf 53332287348761) (lf 3219847)) (node (lf 14698111115) (lf 68723570745373) (lf 139103322218709) (lf 3211591)) (node (lf 15637749927) (lf 99135754527527676485877768) (lf 1117020816129196200) (lf 3359103))) (node (node (node (lf 42333143965709) (lf 126456722931776) (lf 42333143965709) (lf 42333143965709)) (lf 106114751733905) (lf 120410819158163) (lf 13872528070709319761976)) (node (lf 954862087519248530) (lf 66524816023605) (lf 136903762043033) (lf 3375389)) (node (lf 10335993998) (lf 4362592303) (lf 53332287299617) (lf 3244381)) (node (lf 102266259734699) (lf 14698504331) (lf 7449927727) (lf 126453501706256)))) (node (node (node (node (lf 9799024774) (lf 95667980976156) (lf 9799024774) (lf 9799024774)) (lf 15906218125) (lf 14027415751) (lf 132506990739632)) (node (node (lf 1171595) (lf 126458870415456) (lf 1171595) (lf 1171595)) (lf 133602945163411) (lf 14564368533) (lf 14020102025498824900700)) (node (lf 118209782145159) (lf 136901614182553) (lf 121510733373595) (lf 3277107)) (node (lf 1482921) (lf 178126521466952) (lf 61029808365639) (lf 3375473))) (node (node (node (lf 13356032135) (lf 123156980039726) (lf 13356032135) (lf 13356032135)) (lf 96768768688294) (lf 62128917192721) (lf 133605898215603)) (node (node (lf 936828446616682632) (lf 136355548954736) (lf 936828446616682632) (lf 936828446616682632)) (lf 16443187381) (lf 119311441748119) (lf 8658067577)) (node (lf 50031738707987) (lf 846779546229620890) (lf 68725987057693) (lf 3440961)) (node (lf 127005875298439) (lf 15503777927) (lf 66528037642281) (lf 3449251))) (node (node (node (lf 10403029131) (lf 117660227125306) (lf 10403029131) (lf 10403029131)) (lf 91882494582086001678942224) (lf 132506252353681) (lf 139104933028021)) (node (lf 14161207443) (lf 101167352135846) (lf 53332287332377) (lf 3350935)) (node (lf 85837127663781805736280084) (lf 106115557187757) (lf 139103322218653) (lf 3293515)) (node (lf 12416524425) (lf 13490512009) (lf 68727060930605) (lf 3473791))) (node (node (node (lf 95118293049483) (lf 136352327729216) (lf 95118293049483) (lf 95118293049483)) (lf 7084346957107568115856) (lf 133605092909203) (lf 136904835801273)) (node (lf 47832446984211) (lf 66524279021593) (lf 136904298930377) (lf 3244321)) (node (lf 1228942) (lf 1581121) (lf 106390194929471083827036192) (lf 3440993)) (node (lf 1417261) (lf 6241787981) (lf 62129856913489) (lf 136349106503696)))) (node (node (node (node (lf 2617434119) (lf 117658213859356) (lf 2617434119) (lf 2617434119)) (lf 61026184060971) (lf 114362766901390) (lf 1990771)) (node (node (lf 11745222791) (lf 136354475212896) (lf 11745222791) (lf 11745222791)) (lf 1482805) (lf 9003002018649834406036) (lf 16980549853)) (node (lf 48932092911641) (lf 9150449853405299277976) (lf 14698504347) (lf 3506487)) (node (lf 30239724216359) (lf 14228750536) (lf 128108608413863) (lf 3506545))) (node (node (node (lf 40133852274697) (lf 136351119769646) (lf 40133852274697) (lf 40133852274697)) (lf 1450033) (lf 15101206729) (lf 66528306159701)) (node (node (lf 936845489248239752) (lf 138555109113976) (lf 936845489248239752) (lf 936845489248239752)) (lf 34638441930803) (lf 118761685926038) (lf 8658034801)) (node (lf 12550643867) (lf 35738222026781) (lf 123709890978005) (lf 3547567)) (node (lf 1384489) (lf 5436416071) (lf 132506789404873) (lf 3187075))) (node (node (node (lf 11476787339) (lf 1523770) (lf 11476787339) (lf 11476787339)) (lf 106114751783081) (lf 63227623530515) (lf 1135043461982617780)) (node (lf 7748434236364146507923) (lf 1515577) (lf 123709622509781) (lf 3514795)) (node (lf 103914386186381) (lf 139101174472885) (lf 9298167940976811344028) (lf 3408215)) (node (lf 32438747504683) (lf 15638143177) (lf 139104396091597) (lf 85771570872336))) (node (node (node (lf 918820095555379338) (lf 126458199326806) (lf 918820095555379338) (lf 918820095555379338)) (lf 63225610018867) (lf 1089990970954113170) (lf 136904768684216)) (node (lf 118207768879251) (lf 106115288719529) (lf 9150593986187843240136) (lf 3260709)) (node (lf 53328528777241) (lf 35737953509409) (lf 15101296856) (lf 3539297)) (node (lf 7315234859) (lf 7315496973) (lf 62129722695729) (lf 100065759117336)))) (node (node (node (node (lf 10134560903) (lf 1277980) (lf 10134560903) (lf 10134560903)) (lf 91277957943850287122169870) (lf 13557612686) (lf 1666395641519685682)) (node (node (lf 44533509529617) (lf 133056342933606) (lf 44533509529617) (lf 44533509529617)) (lf 7852204085) (lf 48934106488855) (lf 139104664395965)) (node (lf 119307280507017) (lf 11584834534455804051498) (lf 53332555817037) (lf 3440955)) (node (lf 56628540137479) (lf 56630687883271) (lf 1044962122311188646) (lf 3424627))) (node (node (node (lf 900812294652502150) (lf 119858981978166) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695688745) (lf 15101206673) (lf 13724918087124272185396)) (node (lf 3422773267) (lf 11437260579666835947542) (lf 1777753) (lf 8657969217)) (node (lf 120407060603019) (lf 68723839311925) (lf 139103053766869) (lf 3260741)) (node (lf 7046832169) (lf 5436416009) (lf 136905372803273) (lf 3416479))) (node (node (node (lf 13624500363) (lf 138550948364346) (lf 13624500363) (lf 13624500363)) (lf 132503030849681) (lf 120410953392339) (lf 66527500640313)) (node (lf 99516339626131) (lf 35737953558553) (lf 136904298930391) (lf 3522833)) (node (lf 990895282651873428) (lf 139100905906333) (lf 6510338135) (lf 3359067)) (node (lf 102816082665643) (lf 181424519471114) (lf 131957301805228) (lf 105562780467216))) (node (node (node (lf 25839664226311) (lf 136353804124246) (lf 25839664226311) (lf 25839664226311)) (lf 11289920813158069854226) (lf 5973385237) (lf 2072763)) (node (lf 100615582834823) (lf 136901614297257) (lf 1794139) (lf 3326247)) (node (lf 35736342700049) (lf 96718788228421268019740704) (lf 23757471843) (lf 3359079)) (node (lf 11879686315) (lf 13758980237) (lf 111225898279995991999184944) (lf 119856968712216))))) (node (node (node (node (node (lf 1138823) (lf 133051108442136) (lf 1138823) (lf 1138823)) (lf 15906250925) (lf 14832738445) (lf 132507057660081)) (node (node (lf 1187983) (lf 131956025983066) (lf 1187983) (lf 1187983)) (lf 102816485367955) (lf 14295916693) (lf 2072701)) (node (lf 12282159239) (lf 106115288604825) (lf 14832853203) (lf 3522863)) (node (lf 368681) (lf 12953551024) (lf 57731273482279) (lf 3309929))) (node (node (node (lf 13355835527) (lf 100067235512366) (lf 13355835527) (lf 13355835527)) (lf 97318524477583) (lf 62128917192777) (lf 134706483716307)) (node (node (lf 97316511015049) (lf 2031736) (lf 97316511015049) (lf 97316511015049)) (lf 16443154611) (lf 12617996333166656798742) (lf 909375)) (node (lf 972878684850651272) (lf 12685107371) (lf 53332555767837) (lf 3350935)) (node (lf 100617059360903) (lf 127008023060679) (lf 66527500755017) (lf 3375481))) (node (node (node (lf 5033385995) (lf 136351656640566) (lf 5033385995) (lf 5033385995)) (lf 35737416572945) (lf 132506252353737) (lf 136905641320629)) (node (lf 14161191059) (lf 101717107859607) (lf 66526426882121) (lf 3285391)) (node (lf 14698373275) (lf 95509714816837451367415836) (lf 123709890928797) (lf 3342663)) (node (lf 12416589993) (lf 14027399367) (lf 1117024664621220008) (lf 3383707))) (node (node (node (lf 86321394720907) (lf 1572928) (lf 86321394720907) (lf 86321394720907)) (lf 132504104607913) (lf 133604958691475) (lf 136905641238745)) (node (lf 1237015) (lf 66524279119897) (lf 136904298930389) (lf 3391773)) (node (lf 10335993998) (lf 4228341815) (lf 106390194929471084095537232) (lf 3318163)) (node (lf 95669055742090) (lf 119860459298954) (lf 1974385) (lf 1179664)))) (node (node (node (node (lf 1105927) (lf 100066027552796) (lf 1105927) (lf 1105927)) (lf 8707709976289488486540) (lf 14027382927) (lf 132506990543024)) (node (node (lf 11745222795) (lf 1835104) (lf 11745222795) (lf 11745222795)) (lf 837769598330101906) (lf 16443482325) (lf 14020102025498824900668)) (node (lf 7896026202252887867526) (lf 7084382990303170461848) (lf 14832853147) (lf 3359031)) (node (lf 1482925) (lf 1679561) (lf 13208364209916567371814) (lf 3441009))) (node (node (node (lf 7305658333200028598407) (lf 126455514972206) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 96768768688270) (lf 15101206733) (lf 1099011914909499570)) (node (node (lf 7674638247921714299016) (lf 138554572243056) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 12685058197) (lf 119311441649815) (lf 8658067569)) (node (lf 50031738707979) (lf 1548349) (lf 68725718556701) (lf 3473729)) (node (lf 819750800968704134) (lf 127008023044231) (lf 13282160193960348811304) (lf 3473785))) (node (node (node (lf 11476770955) (lf 119859250413626) (lf 11476770955) (lf 11476770955)) (lf 106114751783085) (lf 8855446076609772716176) (lf 136905641074869)) (node (lf 12013756563) (lf 101167352135830) (lf 66526963769417) (lf 3416479)) (node (lf 85837127663781805736280076) (lf 106115557187741) (lf 139103053717661) (lf 3342667)) (node (lf 15637881001) (lf 14564335817) (lf 68726792233005) (lf 3506559))) (node (node (node (lf 95118293082253) (lf 138551351017536) (lf 95118293082253) (lf 95118293082253)) (lf 8855234388183685070992) (lf 981902380739747986) (lf 136905574121688)) (node (lf 47832446984199) (lf 106115288719541) (lf 123709622395033) (lf 3178789)) (node (lf 10335993998) (lf 35738222010417) (lf 123709890961617) (lf 3473761)) (node (lf 3288703019) (lf 7315529805) (lf 62129856913457) (lf 138548129792016)))) (node (node (node (node (lf 4764917767) (lf 119857237147676) (lf 4764917767) (lf 4764917767)) (lf 61026184060967) (lf 114362766901390) (lf 64329148424243)) (node (node (lf 1433743) (lf 138553498501216) (lf 1433743) (lf 1433743)) (lf 3825639475) (lf 1761367) (lf 16980549821)) (node (lf 84628054252200188107210772) (lf 1531963) (lf 990912328639266970) (lf 3522871)) (node (lf 30239724199943) (lf 1630279) (lf 127008828350631) (lf 3539313))) (node (node (node (lf 84122371432583) (lf 102266795671606) (lf 84122371432583) (lf 84122371432583)) (lf 35737416622125) (lf 16174948553) (lf 66528306159669)) (node (lf 1204243) (lf 31339772796967) (lf 972895731106496662) (lf 8658034785)) (node (lf 14698127515) (lf 68723839311931) (lf 123709890977997) (lf 3178821)) (node (lf 3288670247) (lf 7047028807) (lf 132506789404841) (lf 3219847))) (node (node (node (lf 13624270987) (lf 131953878499386) (lf 13624270987) (lf 13624270987)) (lf 132503030849705) (lf 63228026216531) (lf 2039929)) (node (lf 10182981059645553156114) (lf 35737953558581) (lf 136903762043093) (lf 3547567)) (node (lf 121508719730837) (lf 106115557073053) (lf 9298167940976811278492) (lf 3424599)) (node (lf 32438747488267) (lf 14564270217) (lf 139104396091565) (lf 95667175669776))) (node (node (node (lf 918828891648401546) (lf 1753174) (lf 918828891648401546) (lf 918828891648401546)) (lf 32439284424723) (lf 5973385299) (lf 1121530463204868280)) (node (lf 10268893319) (lf 106115288719513) (lf 8265118743802991411352) (lf 3309861)) (node (lf 35736342732817) (lf 96718788228421268288241712) (lf 15101296848) (lf 3162467)) (node (lf 4094042157) (lf 14027432139) (lf 62129722499121) (lf 102264782405656)))) (node (node (node (node (lf 11208302727) (lf 131951865233436) (lf 11208302727) (lf 11208302727)) (lf 91277957943850287122137102) (lf 1712209) (lf 1666395090623021106)) (node (node (lf 82209907429036952849072140) (lf 136354877866086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 7852236853) (lf 52232641470487) (lf 1139544861982818492)) (node (lf 828746454143238280) (lf 11584834534455804051482) (lf 68725987057755) (lf 3506491)) (node (lf 10847144907794660253702) (lf 1468229558448218118) (lf 127558852591782) (lf 3506547))) (node (node (node (lf 1138699) (lf 123157516910646) (lf 1138699) (lf 1138699)) (lf 35737416622097) (lf 16174948497) (lf 13724936101522781667380)) (node (lf 5570453523) (lf 11437260579666835849238) (lf 53332287348821) (lf 8657838145)) (node (lf 12550627475) (lf 68723839311917) (lf 121510733455517) (lf 3293509)) (node (lf 7046766601) (lf 7047159881) (lf 136905372803241) (lf 3441021))) (node (node (node (lf 7453250302387237781643) (lf 117660629778496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 106114751766673) (lf 133605092925651) (lf 13872528070710125199448)) (node (lf 99516339658901) (lf 66524816023607) (lf 123709622509721) (lf 3277077)) (node (lf 990895282651873420) (lf 9298010295745849426076) (lf 6376087639) (lf 3391835)) (node (lf 96218878664843) (lf 14698520779) (lf 138554371571884) (lf 117657408552976))) (node (node (node (lf 9731956875) (lf 138552827412566) (lf 9731956875) (lf 9731956875)) (lf 11289920815357093109778) (lf 7852499029) (lf 1990875)) (node (lf 118209782161559) (lf 136901614297241) (lf 12765570287955625001034) (lf 3162411)) (node (lf 53328528744465) (lf 106115557171377) (lf 1884387) (lf 3424615)) (node (lf 12684992683) (lf 14832771277) (lf 111225898279995991998988336) (lf 123155503644696))))) (node (node (node (node (node (lf 1204359) (lf 136349643374616) (lf 1204359) (lf 1204359)) (lf 12684992653) (lf 15906480269) (lf 132506789224625)) (node (node (lf 11745239183) (lf 136354072559706) (lf 11745239183) (lf 11745239183)) (lf 102816619585683) (lf 14832836821) (lf 68727329235005)) (node (lf 14429642887) (lf 136902151184553) (lf 121510733439131) (lf 3211569)) (node (lf 160532187676712) (lf 12953518256) (lf 61029942616103) (lf 3244397))) (node (node (node (lf 11208417415) (lf 102266258800686) (lf 11208417415) (lf 11208417415)) (lf 96218744414351) (lf 53331750363153) (lf 16309313715)) (node (node (lf 114908697059465) (lf 2064508) (lf 114908697059465) (lf 114908697059465)) (lf 12685090997) (lf 12617996332616565440534) (lf 778303)) (node (lf 1269787) (lf 12550824091) (lf 68725987057741) (lf 3375425)) (node (lf 127005875364007) (lf 15503909063) (lf 66527500754985) (lf 3408249))) (node (node (node (lf 5033517067) (lf 138550679928886) (lf 5033517067) (lf 5033517067)) (lf 62126769446953) (lf 123709085524113) (lf 134706483601589)) (node (lf 10403111059) (lf 100617327796375) (lf 66526426882073) (lf 3293443)) (node (lf 8043618171440365453450) (lf 95509714830349899516968988) (lf 139103322218701) (lf 3424585)) (node (lf 11879653513) (lf 14564270279) (lf 1941613) (lf 3408255))) (node (node (node (lf 95117487743115) (lf 131954281152576) (lf 95117487743115) (lf 95117487743115)) (lf 132503030800529) (lf 133605361377491) (lf 136905641238713)) (node (lf 47830433718291) (lf 66524816023593) (lf 123709622493337) (lf 3490077)) (node (lf 1261718) (lf 4228341807) (lf 106390194929471084095537184) (lf 3375457)) (node (lf 102266125508746) (lf 5436448843) (lf 62129856946257) (lf 131951059927056)))) (node (node (node (node (lf 2617319431) (lf 102265050841116) (lf 2617319431) (lf 2617319431)) (lf 1433647) (lf 13624729743) (lf 132506722107568)) (node (node (lf 11745222791) (lf 131956428636256) (lf 11745222791) (lf 11745222791)) (lf 1089971177462849682) (lf 14832803989) (lf 14020102025498824769596)) (node (lf 1253401) (lf 9150449853405433594024) (lf 120410684874907) (lf 3408183)) (node (lf 12081004712) (lf 1745097) (lf 13208364209916567142438) (lf 3457393))) (node (node (node (lf 40133315338247) (lf 1425454) (lf 40133315338247) (lf 40133315338247)) (lf 96768768655502) (lf 16174948557) (lf 2007157)) (node (node (lf 936845489248256140) (lf 136355683172466) (lf 936845489248256140) (lf 936845489248256140)) (lf 16443220149) (lf 118211661586583) (lf 8658067553)) (node (lf 10537361555) (lf 35738222026805) (lf 68725718491165) (lf 3506497)) (node (lf 1035923583082487942) (lf 1035945575462789254) (lf 13282196222757367775272) (lf 3506553))) (node (node (node (lf 13624254603) (lf 123157785346106) (lf 13624254603) (lf 13624254603)) (lf 97318524526737) (lf 1728595) (lf 1117027414004367540)) (node (lf 14161240211) (lf 101167352037526) (lf 53332287234073) (lf 3449251)) (node (lf 103914386186389) (lf 139101174472891) (lf 139103053652125) (lf 3293523)) (node (lf 15637749897) (lf 15638077641) (lf 1639371844329504812) (lf 3539327))) (node (node (node (lf 112710479126669) (lf 119861129461846) (lf 112710479126669) (lf 112710479126669)) (lf 1466419) (lf 1089988771796639890) (lf 136905574121656)) (node (lf 10268893331) (lf 101717107974297) (lf 136904298930329) (lf 3195173)) (node (lf 18143888220177) (lf 35738222010401) (lf 123709823844560) (lf 3490145)) (node (lf 4094009387) (lf 5436448781) (lf 62129856716849) (lf 85772107743256)))) (node (node (node (node (lf 4765048839) (lf 123155772080156) (lf 4765048839) (lf 4765048839)) (lf 61026049810447) (lf 13960298638) (lf 1666395641519816786)) (node (node (lf 1187857) (lf 1884262) (lf 1187857) (lf 1187857)) (lf 4094107701) (lf 52232775721043) (lf 16980484317)) (node (lf 84628054252200188107210760) (lf 33539064487979) (lf 1810525) (lf 3359035)) (node (lf 56628540203047) (lf 47833655336967) (lf 127558852821190) (lf 3359091))) (node (node (node (lf 110512261177481) (lf 105565330604086) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688749) (lf 14027399313) (lf 68727597867093)) (node (lf 1812127763) (lf 31339772698647) (lf 118761685827734) (lf 8658034753)) (node (lf 102814874558611) (lf 68723570860077) (lf 139103322218715) (lf 3195205)) (node (lf 7046766631) (lf 5973352521) (lf 136904835915977) (lf 3375485))) (node (node (node (lf 11476885643) (lf 133053390143546) (lf 11476885643) (lf 11476885643)) (lf 106114751783057) (lf 50033618214931) (lf 66528306077785)) (node (lf 86321931657363) (lf 66524279136309) (lf 119311441764505) (lf 3383707)) (node (lf 846763051944411276) (lf 139101174472877) (lf 9298154428528259072156) (lf 3490135)) (node (lf 1342097980676988938) (lf 15638012041) (lf 132507057627309) (lf 100065222246416))) (node (node (node (lf 918828892453707914) (lf 131955757547606) (lf 918828892453707914) (lf 918828892453707914)) (lf 63225878470707) (lf 7852433491) (lf 2072819)) (node (lf 12282175639) (lf 136902151184567) (lf 9150562459341049888920) (lf 3326245)) (node (lf 53328528777233) (lf 96718788228421268288241696) (lf 15101264080) (lf 3309923)) (node (lf 3288702989) (lf 14832738507) (lf 62129454063665) (lf 105563317338136)))) (node (node (node (node (lf 13355786375) (lf 133051376877596) (lf 13355786375) (lf 13355786375)) (lf 91277957943849737030778894) (lf 62128917192781) (lf 16443662563)) (node (node (lf 82209907429036952849072136) (lf 138553901154406) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 12416622771) (lf 12617996333166656897094) (lf 1056863)) (node (lf 972861642219094152) (lf 11584834534455803985946) (lf 53332555816989) (lf 3522875)) (node (lf 100617059377319) (lf 14430052551) (lf 127008761233574) (lf 3309941))) (node (node (node (lf 2885787659) (lf 126456051843126) (lf 2885787659) (lf 2885787659)) (lf 62126769446959) (lf 132506252353741) (lf 13724936103172250435636)) (node (lf 10134659219) (lf 11437260579116744491030) (lf 53332287348809) (lf 3162371)) (node (lf 14698111123) (lf 68723839311901) (lf 139103053766861) (lf 3342661)) (node (lf 11879653543) (lf 5973286921) (lf 1117024664621465768) (lf 3506557))) (node (node (node (lf 15944059559947) (lf 119859653066816) (lf 15944059559947) (lf 15944059559947)) (lf 132504104607917) (lf 118211795902611) (lf 13872528070710125199416)) (node (lf 117108525703317) (lf 66524279136297) (lf 136903762043081) (lf 3375385)) (node (lf 8117414155484147122316) (lf 4362592315) (lf 1843297) (lf 3490139)) (node (lf 102815948431499) (lf 13758980235) (lf 7584211047) (lf 119856431841296))) (node (node (node (lf 9731956875) (lf 123159932829786) (lf 9731956875) (lf 9731956875)) (lf 102816619602099) (lf 14564368595) (lf 1990843)) (node (lf 12282159251) (lf 106115288703129) (lf 12765570287955625000986) (lf 3309867)) (node (lf 53330676293657) (lf 106115490054320) (lf 1982691) (lf 3457383)) (node (lf 15906218155) (lf 15906513101) (lf 111225898279995991730552880) (lf 126454038577176))))) (node (node (node (node (node (lf 1204363) (lf 138548666662936) (lf 1204363) (lf 1204363)) (lf 15906349229) (lf 8707854109071898132620) (lf 132506990739664)) (node (node (lf 11745222795) (lf 138553095848026) (lf 11745222795) (lf 11745222795)) (lf 133603213631667) (lf 16443449557) (lf 68726792364093)) (node (lf 14429905047) (lf 136902151184537) (lf 14832853195) (lf 3162419)) (node (lf 1417385) (lf 630857) (lf 57731273252903) (lf 3309933))) (node (node (node (lf 13355901063) (lf 105564793733166) (lf 13355901063) (lf 13355901063)) (lf 792729753094504590) (lf 62127843385361) (lf 16309182643)) (node (node (lf 792713258540826760) (lf 133057014022256) (lf 792713258540826760) (lf 792713258540826760)) (lf 12416622741) (lf 119311441748167) (lf 1720445433782452286)) (node (lf 50031738724379) (lf 12550758555) (lf 53332555702301) (lf 3408193)) (node (lf 127005338427527) (lf 14430036103) (lf 66528037642313) (lf 3424633))) (node (node (node (lf 9597722763) (lf 105565599039546) (lf 9597722763) (lf 9597722763)) (lf 62126769446929) (lf 132505178546321) (lf 139104933028053)) (node (lf 12013723795) (lf 828762948696850582) (lf 66526963769429) (lf 3326211)) (node (lf 1286173) (lf 106115557187765) (lf 123709890863261) (lf 3162443)) (node (lf 15637815465) (lf 15638012103) (lf 68727060930637) (lf 3441023))) (node (node (node (lf 112709673787531) (lf 133053792796736) (lf 112709673787531) (lf 112709673787531)) (lf 132504104607889) (lf 120410953375891) (lf 136905641107641)) (node (lf 47832447000599) (lf 66524816023577) (lf 136903762026649) (lf 3522845)) (node (lf 1261710) (lf 4228309039) (lf 106390194929471084095471648) (lf 3408225)) (node (lf 102266259726474) (lf 7315497035) (lf 62129856946225) (lf 133050571571216)))) (node (node (node (node (lf 1543626759) (lf 105563585773596) (lf 1543626759) (lf 1543626759)) (lf 26941189349415) (lf 13960298694) (lf 1085497268139327664)) (node (node (lf 1171591) (lf 133055940280416) (lf 1171591) (lf 1171591)) (lf 1089973376486105234) (lf 16443416725) (lf 14020102025498287898684)) (node (lf 31337759301641) (lf 9150418326558640242840) (lf 14698569883) (lf 3424567)) (node (lf 1368103) (lf 1745101) (lf 128108608643239) (lf 3482023))) (node (node (node (lf 22541666230281) (lf 131953073193006) (lf 22541666230281) (lf 22541666230281)) (lf 96218677297294) (lf 14027432081) (lf 68727597867123)) (node (node (lf 936845489248256136) (lf 138554706460786) (lf 936845489248256136) (lf 936845489248256136)) (lf 1499191) (lf 118761685926086) (lf 8658067521)) (node (lf 10537361547) (lf 35738222026797) (lf 105181121517887267174711324) (lf 3522881)) (node (lf 1035927981128999046) (lf 1646665) (lf 136905372803303) (lf 3539321))) (node (node (node (lf 10403045515) (lf 126456320278586) (lf 10403045515) (lf 10403045515)) (lf 132503030849709) (lf 50033618231379) (lf 1135041812513849524)) (node (lf 14161436819) (lf 100617260679318) (lf 66526963769369) (lf 3482023)) (node (lf 121506572230805) (lf 106115557138589) (lf 8265136760400524181660) (lf 3359063)) (node (lf 1400875) (lf 14027399305) (lf 1639378441399271468) (lf 83572547584016))) (node (node (node (lf 112711552966797) (lf 123159664394326) (lf 112711552966797) (lf 112711552966797)) (lf 32439284441139) (lf 1089990970819895442) (lf 136905573990584)) (node (lf 100615582834835) (lf 136901614297269) (lf 136903761928345) (lf 3227941)) (node (lf 35736342732825) (lf 35738221944865) (lf 123709823844560) (lf 3514795)) (node (lf 3020251149) (lf 7315628109) (lf 62129722695761) (lf 95667712540696)))) (node (node (node (node (lf 9597689991) (lf 126454307012636) (lf 9597689991) (lf 9597689991)) (lf 91277957943850287122169894) (lf 13960265870) (lf 1666395641519816754)) (node (node (lf 44532435656719) (lf 131956831289446) (lf 44532435656719) (lf 44532435656719)) (lf 3825639445) (lf 52232775720983) (lf 16980484285)) (node (lf 101715094462601) (lf 32439015923739) (lf 53332555817045) (lf 3391803)) (node (lf 56628003266567) (lf 56629748359175) (lf 127558852821158) (lf 3391859))) (node (node (node (lf 900812294115631238) (lf 117659958689846) (lf 900812294115631238) (lf 900812294115631238)) (lf 35737416622121) (lf 16175079633) (lf 68727597867061)) (node (lf 3422740499) (lf 11437260579666835947558) (lf 118211594469526) (lf 8657969249)) (node (lf 120407060603027) (lf 68723570860061) (lf 123709890977949) (lf 3227973)) (node (lf 3825606697) (lf 7047094345) (lf 136904835915945) (lf 3391869))) (node (node (node (lf 13624369291) (lf 136351925076026) (lf 13624369291) (lf 13624369291)) (lf 132504104607919) (lf 12470404365078758055954) (lf 66528306077753)) (node (lf 99516071190675) (lf 35737953558569) (lf 123709622509769) (lf 3490065)) (node (lf 990878240020267148) (lf 139101174472861) (lf 6510338139) (lf 3539287)) (node (lf 1342104577746755594) (lf 1663051) (lf 138554573168812) (lf 102264245534736))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 11289668611578937106450) (lf 6241853525) (lf 2072795)) (node (lf 14429659287) (lf 101717107875993) (lf 9150593986187708924056) (lf 3162407)) (node (lf 53330676293661) (lf 96718788228421268288176160) (lf 23757373539) (lf 3342691)) (node (lf 7315365933) (lf 15906480331) (lf 111225898279995991999184976) (lf 117657945423896)))) (node (node (node (node (lf 10134610055) (lf 136349911810076) (lf 10134610055) (lf 10134610055)) (lf 97318524510375) (lf 53331750395921) (lf 16443662547)) (node (node (lf 82209907429036952849055752) (lf 1966192) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12685058227) (lf 103366625961301253300994070) (lf 1056831)) (node (lf 972878684850667668) (lf 11584834533905444192282) (lf 68725718605853) (lf 3244349)) (node (lf 127005338443943) (lf 15503794375) (lf 1908841) (lf 3342709))) (node (node (node (lf 2885804043) (lf 1490998) (lf 2885804043) (lf 2885804043)) (lf 62125695688721) (lf 123709085556881) (lf 139104933028083)) (node (lf 10403094675) (lf 101717107957927) (lf 66526963769431) (lf 3187075)) (node (lf 12550627467) (lf 68723570810909) (lf 139103053766813) (lf 3162439)) (node (lf 12416524455) (lf 7047028745) (lf 1080992019110232232) (lf 3539325))) (node (node (node (lf 24740957921293) (lf 123158187999296) (lf 24740957921293) (lf 24740957921293)) (lf 132503030833297) (lf 133605361361107) (lf 13872528070710125068344)) (node (lf 954862087250813074) (lf 66524279136281) (lf 119311441666201) (lf 3522841)) (node (lf 990895282651824268) (lf 4362592311) (lf 53332555800609) (lf 3539291)) (node (lf 102816082649227) (lf 120410282221707) (lf 7584210991) (lf 123154966773776))) (node (node (node (lf 9731956871) (lf 126458467762266) (lf 9731956871) (lf 9731956871)) (lf 100617462112403) (lf 14832804051) (lf 1794235)) (node (lf 14429642899) (lf 136902151184565) (lf 12765570287955624935450) (lf 3326251)) (node (lf 53330676293649) (lf 106115490054320) (lf 1892455) (lf 3178857)) (node (lf 12685025453) (lf 14027432077) (lf 132507057856721) (lf 1245208))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x22ce11f8247104d 0x22cc3e9823d0fb1 0x22d61e583909167 0x22de20c83c30829) (w 0x22e644b85df1055 0x22e42ee85e1105d 0x1de63e187789173 0x1c9245dc4cf0ff9)) (q (w 0x133c40048bd8f86 0x1cba45fc8a9111a 0x22ec444472f8da6 0x1ea43d348bb9136) (w 0x1974461c7291183 0x1ea43c548c586f2 0x23262fe88c78f4e 0x208a465c4df0721))) (q (q (w 0x1da2466c36106be 0x1e9e3d388cf8f52 0x234e32f88d18ad2 0x1a9a46ac5a10cb5) (w 0x1e8a46bc6d50f82 0x1f0c3b248d98f86 0x23763e187c091b7 0x15a446fc6a70eca)) (q (w 0x238e3bc87a291c3 0x1d9438ac7c30e29 0x225c21487e091cb 0x1df6367877c91cf) (w 0x1a9c46ec8dd0f45 0x236646c870a91d3 0x170a475c3cd0b85 0x7c20b48ed8382)))) (q (q (q (w 0x23c61f988b491df 0x1f0c3c448f3882e 0x10d41c848f58f82 0x1e843c2442f885e) (w 0x1b5a21ac5cf0dde 0x1e163c886d78ede 0x235247bc195042d 0x177412384291192)) (q (w 0x8f41bc48f98b42 0x220c28e881a91f7 0x23fe3e586a691fb 0x2406214817b0ad1) (w 0x20ca481c365104d 0x1062482c35d06be 0xd7441248f391e6 0x19642fe482586c2))) (q (q (w 0x1d943c483790ad2 0xe943f049078e4a 0x1ec438349098fb6 0x61413c86eb0e0f) (w 0x242e083816a84f3 0x1702486c2db056d 0x103a487c3c70b22 0xdca488c42d07ba)) (q (w 0xaa432849138666 0x18341fe8608922b 0xf0c1e584b4922f 0x246e14e828a9233) (w 0x247636186f10309 0x75248fc47d11e1 0xe22490c6bf0df6 0x63239cc6c30e72))))) (q (q (q (q (w 0xc0c125892385fa 0x249e2758574924b 0x24a63db87b90ecd 0x5a2495c4370ae9) (w 0x3dc0b2492d81ee 0x24c60498166925f 0x24ce41180870011 0x1db249ac35d06ed)) (q (w 0x24e639689378ede 0x98c1c2493b8ace 0x24fe2218574927b 0x98c4a0c3510319) (w 0x250e1c2838103fe 0x1c9a387c6cd0e1d 0x1d624a2c7b70f72 0x251e3b287598f86))) (q (q (w 0x1c5a4a4c6d10e35 0x25243ae47178f72 0x252e3ac87b49293 0x2249dc93b06ed) (w 0x253e096894d825e 0x24860c289210dd5 0xe144a8c1ff06b5 0x1b2439e49538702)) (q (w 0x255e37a838912ab 0x15044acc4310721 0x256e2b885750a8a 0x25624aec3a5081d) (w 0x1f1c353495f8a66 0x151421585728f8f 0x256c27584e50722 0x15142a0839092c3)))) (q (q (q (w 0x2596181892292c7 0x8a2465c4d51195 0x1d1c1ec4967834a 0x25a61c487330d7e) (w 0x224b5c6cf0e01 0x10ac1c8496d8112 0x15cc27584e512df 0x50400449718ae2)) (q (w 0x1c2a4bac13d12e7 0x25de392870b8f86 0x1d4a4bcc6d10e21 0x1f0c3a7497b8f52) (w 0x1f224bec7a30e9f 0x1c0635387010f1e 0x3d408d478f8436 0x1b4c381497f85e6))) (q (q (w 0x260612583828e07 0x14f41c8498386aa 0x20dc25f88428a7b 0x1d3c3b248379076) (w 0x261e3dc87b6930b 0x6324c4c4e10cdd 0xb6c448498b838e 0xb2a4c6c83b10be)) (q (w 0x1db42b3498f85f6 0x9440c646d18da2 0x264e29883909323 0x6324cac08902cd) (w 0x24c11549978496 0x266e09f80089333 0x1b0c384499d82ce 0xe2213dc6f104f6)))))) (q (q (q (q (q (w 0xd541c146c38e66 0x177c2f085aa8de3 0x61436486f48e13 0xe2414b873d0d93) (w 0x1bd609d8008852f 0x21c0b3499f827e 0x268e07681649343 0x211c00489a58276)) (q (w 0x265e1288996934f 0x6124d4c3470319 0xdda360c6c10dda 0x21c0b546ed9272) (w 0x26b61b388269357 0xdfa4d7c09302d5 0x10d40c249b184ae 0xc6c38b870c886b))) (q (q (w 0xf8400449b3857a 0x26de02a8008936b 0x5924dcc2850011 0x110c4b149bb827a) (w 0x26fe3dc875a937b 0x1dec2c649c18ea2 0x271631f866a9387 0x2242366c6cd1385)) (q (w 0x262a4e1c6ad0d52 0x7fc3378671055a 0x10541fa85729317 0xe0a4e3c0930856) (w 0x272e1aa89c984ba 0xbc417589cd831a 0x70448749cf9286 0x27461168417121f)))) (q (q (q (w 0xe041c284ed1315 0x54c07049d385e6 0xe420a9c2ab091a 0x27562b9840f07ea) (w 0x27524ebc29f0591 0x2f40a949d98856 0x48c090857102a7 0x6944eb899693b7)) (q (w 0x2fc0a680e093af 0x276c0b284890556 0xbcc1c080f512fe 0x5360d2859a81c3) (w 0x1644bfc1a5045d 0x22c20b8415075a 0xccc198882093b7 0xddc45e87c093bb))) (q (q (w 0xcc440b48bd8d4e 0xcf445249df909e 0x7f411449e19032 0x278e21b824f0c16) (w 0x5724f2c5a10b19 0x12c20aec54d06b2 0x27a626a89e788ba 0x182c30483cd0b81)) (q (w 0x27b62ee889e93d7 0xb2a3e5c76f0f95 0x27c607789ef850a 0x27ce1e583d10c19) (w 0x20b24fac6cf0f19 0x21f24fbc89f0bbe 0x27e640a88930a3e 0x112e1c6838f0895))))) (q (q (q (q (w 0x105a463c8c70cc1 0x62c18749fb8752 0x8ec1bc49fd830e 0x28062ac888a93ff) (w 0x1c643ccc7a90f31 0x280e1f983e28e33 0x176a3e1c7c30f29 0x2816306860907fa)) (q (w 0xff4503c5c10c19 0x28264f585db0716 0x9a2500ca0110e5 0x23c0044a0b8386) (w 0x283e4a28374941b 0x284641c819510fd 0x1e5c509c7b90e19 0x285e047896c942b))) (q (q (w 0x198250cc2a506b5 0x3fc0044a1b8f46 0x25ca50fc105143b 0x4144cf4a21820a) (w 0x632511c16902ce 0x1ec435e4a258386 0x61400086eb144f 0x28ae318865e9453)) (q (w 0x197a516c0830fad 0x1ee43cb4a2f899e 0x28ce049882c9463 0x1c3432f84970571) (w 0x1e5c36a86cb0f46 0x125e352869d0f2a 0x125415c88d90cbd 0x1a7424b86190936)))) (q (q (q (w 0xf4c01b44958d4a 0x126e16d8862892f 0x9b416346cb9146 0x1af400046d5831e) (w 0xf0c1d646bd8d7e 0x1e5607e80088d7f 0x9c20b47978206 0xaec46c8660946b)) (q (w 0x106435f8414946f 0x79251cc3e10d7f 0x28ee117822d03f2 0x28f616c82db1009) (w 0x98c51fc35b06fd 0x290e0c381891483 0x291644585571101 0x22523c4330721))) (q (q (w 0x1b4c38e4a49818a 0x1c7616f8a2e8da7 0x5a2517c7150f69 0x18bc24a4a4b811e) (w 0x293616d8378892b 0x1982527c7a70cc1 0x1b3c3954a518b42 0x63c0e7822e8d9f)) (q (w 0x1b3e367878c8e57 0x14f23c6c8c70bf9 0x121c32645398a72 0xdd44bb82b88a7b) (w 0x294e1d38008918f 0x29560fd81ff0455 0xc6a52bc1bd0455 0x10cc20b4a5984ea))))))) (q (q (q (q (q (q (w 0xa36151828c94b7 0x181a301c6030bb1 0x17143034a5d8b62 0x1d1e3d8874694bf) (w 0x15d44afc53112bd 0x10dc2b64a618ae2 0x2996046800894c7 0x299e417823b0fc9)) (q (w 0x299a534c20d047a 0x1a745284a679166 0x29ae16f886894a3 0x29b6047802502d5) (w 0x12c41ce84d10721 0xe7425a4a6f896e 0x1ea43bd4a7189ae 0x29ce14782ca8ef7))) (q (q (w 0xe4253ac3a50831 0x1540b34a778a66 0x29ee242839094f3 0x12d253ec0930829) (w 0x71c2e0491f923e 0xe4253fc6070c16 0x12da540c4d109ae 0x13a41c84a83874e)) (q (w 0x1d6e509875a950b 0xe42509c1870621 0xaa43274a8788fe 0x29da544c66b0ce2) (w 0x131432f4a8b8a62 0x19bc0e585be951b 0x71c3384a8f8cd6 0x25be218896e9523)))) (q (q (q (w 0x104621c80830821 0x103a549c0930831 0x6fc0d64a95886e 0x2a6616782cb152f) (w 0x2a6e218842b150d 0x2a761c282a50705 0x2a7e0c4818b04d6 0x2b413080390151)) (q (w 0x289c3994aa180f6 0xe02399c3890002 0x246c1458a27853e 0x9bc1398a288517) (w 0x1a6415686509547 0x2a9e23f8570954b 0xe0c1c081c3061d 0x110e22183909553))) (q (q (w 0x15c2555c07b02cd 0x13d4556c57507f6 0x2202557c38b071e 0x3140b44ab18ab6) (w 0x2255ac1671567 0x255c0c24ab7803e 0x262e4c5838092af 0x2ae61c281ff0701)) (q (w 0x2aee2b983cb0ae1 0x159201ac0350721 0xe3c2a946ed8dda 0x10a42b445518aa2) (w 0x2af604481688aa7 0x19ba3c8c76f0f21 0x12c255fc66b0396 0x612560c4b7078a))))) (q (q (q (q (w 0xbac4cb427b84f6 0x2b1613f82ca9587 0x197a563c43f0ae5 0x18bc46ec6a711ba) (w 0x237e46f85649593 0x13ec565c9bf0f89 0x155c356851b0d4e 0xbc1748114959b)) (q (w 0x13f43ad82b8805f 0x1d6e1b1845304ea 0x2b3e1e683c30b35 0x176a568c4d90961) (w 0x12ac2484ad38802 0x98c3044ad5895a 0x741e4803895af 0x183256cc1c9003b))) (q (q (w 0x26142b44adb8b5e 0x13941c84add8946 0x167c3064adf89d6 0xde43308ae18462) (w 0x138c5424ae385ce 0x110e21e8442950b 0x1834303820315a5 0x133c468866095a7)) (q (w 0x5c01c48d18b42 0x12da572c0b1015a 0x295c1174ae7874a 0x15c027841494af) (w 0x13f44a3856495d3 0x1b1c391874a95d7 0x1db2576c00107b2 0x4cc0b3476d8f22)))) (q (q (q (w 0x2bbe03d81608f23 0xae44bcc9790ea9 0x1d4c467856495e3 0x6842d985968ea7) (w 0x2bce0de81ac919f 0x1d5257ac3570701 0x1a9a3e5c6a70f96 0x14a446f4af78f8a)) (q (w 0x2bee28d88de95f3 0x1a9c3db87b90f89 0xe223e2c6890f6f 0x45c053473d8e7a) (w 0x25164a2868e95fb 0x158a57fc5ff0cd5 0x1d523e0c7c111b6 0x1b4c3e647558ede))) (q (q (w 0x2c06353831f11b7 0x1f34389c7310e25 0x12c2581c6a70572 0x103a582c4af004e) (w 0xc6a583c4150046 0x2c1c1d64b09866e 0x13645474b0b881e 0xb2c01281ac961b)) (q (w 0xff42b64b0f8592 0x23d43534b118802 0x1cec3b1879c91eb 0xb22589c3890c76) (w 0x3241654b1585e2 0x165c0df8670962f 0x6842cb4b198b6e 0x1cde39b83889637)))))) (q (q (q (q (q (w 0x167258ec3a90b39 0x19aa476c59511da 0x7042df4b1f8b5e 0x2c8e316868c9643) (w 0x2c9625189850ac5 0x1be239dc73b0711 0x196a37cc38912aa 0x1f0435349558f4e)) (q (w 0x2c9e03f80088f83 0x1d72594c4e70cdd 0x236c353475d8ede 0x37606e849091b7) (w 0x13f246dc8db0635 0x15d2565c6a71596 0x12ba595c573090a 0x16bc3034b2d874a))) (q (q (w 0x2cc60278168965f 0x19ba599c2d906f1 0xda45334b3585ea 0x2a962458aa494cf) (w 0x27a246ac6b111a9 0x1bc0ae49e981e2 0x576359871c80df 0x244a38ec6b71201)) (q (w 0xd7c486490186ba 0x154e35b8552921b 0x275a47cc6b511f1 0xd8c4d9491386f6) (w 0x275e2ac8adc9367 0x2bea376c6bb0dd9 0x15645924add8aae 0x2bae2ab8aea95f7)))) (q (q (q (w 0x23424ecc38b13b1 0x1ad448348d18d66 0x1b163628000920f 0x612000c6c70001) (w 0x1bbc0c246c78dd6 0x61637981848dd7 0xf021c4c7350711 0x1f3435343c18e8a)) (q (w 0x1a9e3e486a68ddf 0xf02371c7b90dc5 0x1dbc37243c18f52 0x1b6639886d88dcb) (w 0x1b9a36fc7310dbd 0x1ec43b946e78e62 0x1cc63d8873e8de7 0x1bea37bc7b10ded))) (q (q (w 0x1ecc1c446fb8f62 0x1bae3d086ea8713 0x1d2239ac7a10e6d 0x1d8c3a647378ec6) (w 0x1b163b186c48e7f 0x1bfa39dc7630e75 0x1c8c00046ff8e46 0x180e1fe86028003)) (q (w 0x276a391c6af1201 0x1ab456e47458006 0x1d362ad875a8e93 0x281a3adc393081d) (w 0x1d8e2ed8203030e 0x49c584476f94fe 0x1e86160891a8ee7 0xdd23d4c021059d))))) (q (q (q (q (w 0x16944ab47b18662 0x32454c45a38b46 0x235c39247b3800a 0x197c4be84a08f73) (w 0x103c02983e28f93 0x80c2ed47cd882e 0x1b22480c6070c1a 0x252c27f491b8676)) (q (w 0xcdc28f81270d1e 0x276e3208b1e92fb 0x4bc0b3804702ad 0x2b761a98382940f) (w 0xdda584c9bf15ed 0x3242354b25928a 0x2f415580de966f 0x2f60b2815702b6))) (q (q (w 0x2b1a59cc0010eed 0x1ee41bc4ac78a8e 0xde446186609677 0x181c118859f167b) (w 0x9740c64b3f8c16 0x167c0c7859a9683 0x140a24b438726 0xa2407e82ca968b)) (q (w 0x2d262d78ad2968f 0x18342e282311649 0x22592c5af0c0e 0xb225a5c1010212) (w 0x11a425b4b4d837a 0x2d461d584b6969f 0xdd25a9c4e313b5 0x252c27e4b558e5e)))) (q (q (q (w 0x2d5e3da868c9297 0x6323e4c0e70f91 0x2d6e17f8b59860a 0xcdc093894b0d19) (w 0xc1d684169297 0x2d7e1f18b5d80a6 0x39c2504b619616 0x2d96010800896c7)) (q (w 0x6323e4c2df0f91 0xd1c1c28b6784c6 0x2dae178818c96d3 0x2db62e6873b0f0d) (w 0x1e0636087810b55 0x185259ccb390aed 0x1fc0b445898b12 0x2dc6583800896df))) (q (q (w 0x252a5b9c3e715d9 0xd3c0c6494b8a3e 0x17242e3895696eb 0xe1411885fc8b93) (w 0x9aa32bc2d10cae 0x2dde1c2838103fe 0x1e243d186570cc1 0xe0a32bc7a30cb6)) (q (w 0x2dee12e8b798692 0x17f25bec44d0961 0x1eca367c3790d9e 0x8c41c147b3819e) (w 0x2e061c984b696ff 0xe140ff81c504d5 0x2e0e07082f30702 0x181a5c2c023096d)))))))) (q (q (q (q (q (q (q (w 0x5dc3764b878b3e 0x2e2e0ff818c9713 0x2e362cf818f0b2d 0xe425c7c0f70961) (w 0xdd25c8c54b0a9a 0x4b40044b9382fa 0x12bc064846e972b 0x16c42ca4b97896a)) (q (w 0xe0a5cdc3a31733 0xf0c3034b9d84ce 0xf343044b9f878e 0x3dc25a4ba18c16) (w 0x198414c863a9747 0x16c448042998cb6 0xa040c645b18716 0x2e960de818c8c77))) (q (q (w 0x6325d3c0c90011 0x1d842974ba984c2 0x2ec22b452f8e6a 0x15da05dc6170c2a) (w 0x4245a844578eea 0x1a3449485648213 0x16741e385968e6b 0x1dd61988b888ec3)) (q (w 0x12d25a8c41b0c0d 0x6fc0c64b898756 0x2eb639283789757 0x15ca5d7c0cb0595) (w 0x1ee449a4bb18886 0x54c0914bb38666 0x17da0a9c3810242 0x13442b845f78b8e)))) (q (q (q (w 0xf0c5cb4bb59762 0xe8c5cb4bb7871a 0x38c5be43a3871a 0xa1e14382c896fb) (w 0x19b25dcc2670709 0x1a341688bbb8c5a 0x1d9c397898706ea 0x2c9420d85670ee2)) (q (w 0x2ef608284b4964b 0x23fa592c5af1649 0xbd41bf46d18da2 0x165401481aa977f) (w 0xa741474bc18b2e 0x6a45e1c2cf059a 0x16e41c84bc58206 0x13742698390978f))) (q (q (w 0x2f2e2da85949793 0x13be27784e70721 0x2a225e6c3070709 0x2f3e2d78b1f0916) (w 0x22d624283fb1169 0x2f461c685b91511 0x24d25e9c33306e9 0xbbc3364bd58666)) (q (w 0xa141674bd78c92 0x2f6e2cf858c97b3 0x193a5eec2ef0cdd 0x19240c64bdf855a) (w 0x16fc0c4864e97c3 0x1bb619986ec97c7 0x2f725f2c41b0c19 0x283c3464bdd8c86))))) (q (q (q (q (w 0x2f9e25482ca941f 0x2c925f4c25f0c1d 0xf2c2d84beb8666 0x2fbe3b6856697db) (w 0x1d6a5f8c34906fd 0x20c0b3475b87ae 0x12743ad84fa97e7 0x223adc74f0eb2)) (q (w 0x71c2df4bf5819e 0x2fe61d2859497ef 0x2fee20783c51615 0x2bb43a183870735) (w 0x4c02180b50002 0x128424e84fb09fa 0x2d64fb88de8003 0x255a1c3c57d0b39))) (q (q (w 0x1b0438247438366 0x23bc25a42498492 0x16bc0d64705874e 0x191c1c848ef8b76) (w 0x2ffe035815497fb 0x159a5b1c4c116c5 0x19ca600c42902ea 0x4c1cd4c038c5a)) (q (w 0x2009c4a1093a 0xe745cb400188a6 0x14420a4c05871a 0x19842f58378980f) (w 0x3026317868c8bd7 0x25023d3c7a70ac9 0xe342a74c0b86aa 0x90412286c88a9f)))) (q (q (q (w 0x303e30982b8981b 0x9e23adc4530eb5 0x840d542798526 0x304617a83808527) (w 0x166a609c3f514f5 0x1d7427f4c158b3e 0x4042584c1791fe 0x181a60dc4691833)) (q (w 0x16bc4ae8c1d87ee 0x10b45234c1f885a 0x3086160862a948f 0xe4421985b91201) (w 0x309623484b09847 0x13c2613c1c30c19 0x59a614c38b071e 0x30b620c8c2b80ae))) (q (q (w 0x1f32278c3d109e1 0xfdc3b14c2f873a 0x30c610383828ec7 0x29fa60ecc1d1201) (w 0xf1c48047638ec6 0x10cc1c5867b0f9a 0x30d61fa8a869867 0x1d943a787590001)) (q (w 0x96c49140018aca 0x30e62da866a986f 0x2fe23cec73b0f39 0x28c01b4c3b8b5e) (w 0x30fe1d4859a987b 0x2cb2620c47d08dd 0x310e1d284b50192 0x311606680c515cd)))))) (q (q (q (q (q (w 0x311e2ca83d111d9 0x1e6a4aac9550ad1 0x174c0c64c498eaa 0x16dc18486709897) (w 0x2f2e1cf8bca8613 0x1b22626c1bd0355 0x17d41bc4c4f85c2 0x230439285690cc2)) (q (w 0x23fc3e388d7126e 0x154c3b685fc98a3 0xd4c0c6476d8852 0x315622984a098a7) (w 0x12725d1c8cb1745 0xf143e6449d88a6 0x59262cc38b18af 0x9b41644c5b81fa))) (q (q (w 0x317e605838098bb 0xe42630c6490cdd 0x13a44b14c638916 0xc72632c5750ae6) (w 0x10043034c678da6 0x39c3a64c698722 0x31ae2d785948e9b 0x19c2636c42b1509)) (q (w 0x14d45314c6f860a 0x31ce331860698e3 0x19bc1c0848b17bd 0x31d6243864e97bf) (w 0x5d439a4c778cda 0x3d40b44c798a52 0x1144158827698f7 0x1c1c2bb86150c2e)))) (q (q (q (w 0x172436486c70eee 0xac6041816884ef 0x114631b86350b91 0x9da383c0250011) (w 0xcfc19b85a90b4e 0x197c32d88d50682 0x1a7c317868d0d12 0x1d9c4c387650f86)) (q (w 0x78a13bc7691182 0x49c27e433f83f2 0x1a34228868e8683 0x31f60128ba68d13) (w 0x1bee36386fb03ad 0x2263fc94d02cd 0x146c3764c8180f6 0xfb423c82968ddb))) (q (q (w 0x52c0a481b703ea 0x7d617388428293 0x20dc26780f70fe1 0x1a3a14bc55d1086) (w 0x11f447943ed866e 0x11e654183a7096a 0x20de2d385a90b91 0xdd2421c94517a9)) (q (w 0x1b1a4a2c2e10672 0xe42641c233046e 0x1dd2642c5470a86 0x8dc0c247758a3a) (w 0x7343384c878466 0x313200ec01d15b2 0x2baa0e6c0210446 0x18141164ad98a3a))))) (q (q (q (q (w 0x3136127822a95d7 0x322609e80ed02d5 0x11aa645c08b0831 0x6bc1174c8d88fa) (w 0x121453b4c8f94ae 0x32460cf859694ef 0x2cda649c093082d 0x251c27d4b3788fa)) (q (w 0x1e7414c49478aca 0x1e7621c85728533 0x98464ac3030709 0x2dd61a98b74992f) (w 0xe0a64cc25b0319 0xe0261bc381186e 0x32761a78c9b85fa 0xe0264fc25b15b9))) (q (q (w 0x168459e4ca1869e 0x238c2c64ca3847a 0x177417385a10cc2 0x32960e081ae91c7) (w 0x182a4d4c3491351 0x8140394ca783fe 0xe42654c15702b2 0x13c0044cab873e)) (q (w 0x2a245f18a8e995b 0x2f8e0458a649513 0x32be2578c7d0969 0x16742cf818f146d) (w 0x31c55b4a378b2a 0x61c12789ea956f 0x1a7416c88c69963 0x12d2463c26d0d4a)))) (q (q (q (w 0x31c0044cb39882 0x6bc0c381e4996b 0x323c02a8a3b191e 0x280e5018416996f) (w 0x7f40c64cb99526 0x32f602a8a3a9977 0x59a48fc91f082d 0x26ea510c1691442)) (q (w 0x7b451449bb81fe 0x33060d282cc997f 0x323a661c3fb0a25 0x105c20a83a500b2) (w 0x30b60448c2c998b 0x16542ce81c10355 0x33260828168998f 0xe9c541847d0969))) (q (q (w 0x223421d87de9997 0x592666c23d0476 0xe942ce4ccf81fe 0x334e0a0816699a3) (w 0x285a66ac3a5198d 0x28845228a011376 0x28065228a011376 0x6b40c481bf14e5)) (q (w 0x32cc25b4a219786 0x29ce13a8618948b 0x85a66bca310c31 0x9d415b4cd98e06) (w 0x2cce11e8b3299b7 0xe9453a891f15cd 0x33761d2859a923f 0x337e1e883c70969))))))) (q (q (q (q (q (q (w 0x338651080211785 0x338e01080230b39 0x30ba672c62f0cb9 0xdda617c38b1232) (w 0x20b2673c23b0666 0x1c0854ce98436 0x9d424a4ceb8006 0xc640c78c5c892b)) (q (w 0x317638186d3042e 0xb3416481031969 0x33be0ca888899db 0x105a1d0c3a114b5) (w 0x296e2198901078e 0x28fa678c5af0b2d 0x6b40c48187037a 0x28fe16582c90206))) (q (q (w 0x15c42ba854312dd 0x33d604789fa99e7 0x106267bcc130ae5 0xe7c4b14cf987c6) (w 0x33ee6368572873f 0xf8a67eca010ae2 0x18442be4cff87ea 0xf1e1e383ac9a03)) (q (w 0xeb2681c20b0319 0x25fc1d64d05878a 0xc616805519d6 0x28a2683c16702d2) (w 0x181a02fc05d00be 0x26b441a4d098b72 0x33bc41d48cd919a 0x33be0988164935b)))) (q (q (q (w 0x79237ec6c50df9 0x5a2685c22903f6 0x268a686c0f3011a 0xbcc41f4d0f827a) (w 0x34441b188509a23 0x8a40278b649a23 0x2de40c64b658456 0x6325bcc30305fa)) (q (w 0x2de46884d138692 0xd9c41f4925924a 0xbcc4928b79905a 0x34460ed8b64924b) (w 0x1416282847f08dd 0xb3a492c92510c5 0x299207cc1a301f2 0x93c114822d03b6))) (q (q (w 0x34563d3865e94cb 0x292c68bc0930359 0x8468b4d1982d2 0x240e48188469a2f) (w 0x8a24a5c4531295 0x167268dc1c3037e 0x14745f74d1d8726 0x32f665e822e9a3f)) (q (w 0xb3a690c47f08d5 0x174c6584d238196 0x24941af883e9a4b 0x3b449981669a4f) (w 0xd840b280f501e6 0x2082499c92506be 0x8ba694c51b0a3a 0x2142695cd270346))))) (q (q (q (q (w 0x4ec4284d2d827e 0x34b669680091a5f 0x17f2698c99f1099 0x10a40bf851d17de) (w 0x1f5c406884b0b42 0x4f442b8853109e 0x1a8c34f813b025a 0x212a5f7c35d0d4a)) (q (w 0x5042fe880d1a3e 0x1684214817f025e 0x214c42787d70012 0x1a94351869f10ae) (w 0x34b25f7cbef06ba 0x24cc492835d1a56 0xd7469789329a3f 0x2340438009124a))) (q (q (w 0xd8441649339a3e 0x24ce49989251a3f 0x6341b081d91059 0x349c17682f71266) (w 0x24941ae8851124a 0xbde232814483b3 0x345a492c10702d1 0x5c43f7493395ce)) (q (w 0x5c440648099012 0xd944164d178fe6 0x6fc49989249a4f 0x2406580cd059e) (w 0x11f427b4933820e 0x207c26787ec9a57 0x209641289029a5b 0x240e0838b311265)))) (q (q (q (w 0x1832499ccdf0b81 0x240c0b24b318886 0x10a44684903820e 0x20a44178cdf82f6) (w 0x20c43f787d31056 0x20ae56e818c8fa7 0x20c60838a4b1205 0x241442383631069)) (q (w 0x24161b1883e9207 0x203256ec83110a2 0x333a697c84d0a3a 0xffc0af4d33825a) (w 0x2b7269ac5470ae6 0x4ec6674d379446 0x333c5f18d36999f 0xd7c4314d3795ba))) (q (q (w 0x5aa69dc83f1a73 0x288a69ec105011a 0x2fe2511cccf17c6 0xe4269fcc430cd2) (w 0x1ec5934d4188ba 0x350e09f8a0c964f 0x6326a2c36110c5 0xbac0c64d4785fe)) (q (w 0x221a6a5c2f11a93 0x353669488130a52 0x1f9a6a7c62f1141 0x34526a8c7eb0c5e) (w 0x29126a9c6a50d3e 0x59401181430cfa 0x2b74667810502d2 0x15c45568554948b)))))) (q (q (q (q (q (w 0x5940838b789aab 0x29146678009027e 0xca2522cadd1a6e 0x63255bc167156e) (w 0x315256ec1c303f2 0xc9c11747538ea6 0x355e0e2811a9a6f 0x59a6acc13f02cd)) (q (w 0x2f8c5bc4d5b933e 0xd1c14183289abb 0x8841258251031a 0x357e150818c8507) (w 0x5540ac840300e5 0x35766ae81668807 0x94193808d045d 0x2de4004808d02d2))) (q (q (w 0xe12193cd5d027e 0x59a5d5c3471756 0x15526aec3270276 0xe0a6b0c38b071a) (w 0x35344fc42218442 0x358e6b08aba93f3 0xd241418bab0451 0x2de46ae8007156e)) (q (w 0xc9c09d81651a76 0xa0c19182208507 0x8865bc8d5d1a76 0xe42141c3050709) (w 0x8b2191c43f088a 0xc9e65a801f004a 0x19b433783d11641 0xe345908670956f)))) (q (q (q (w 0x2c8655b864f090e 0x7925d5c5df0bf9 0x346c69dc22d00a2 0x346e0e181bf030e) (w 0x8f46aec5a10bf1 0x110c2d84d658bc2 0x16bc30445b1871a 0x35a620d86d09acf)) (q (w 0x192434d82a50cd9 0x35b622383909ad7 0x35be2b8848b1aa9 0x1bb62ae8a010dd9) (w 0x19a40e583d10b85 0x35ce2db85969ae3 0x10523e4c4c50f91 0x2fc26bac439010a))) (q (q (w 0xfd43e64bf185ea 0x35e658583ad1aef 0x270c44986b31161 0x2e441ac869a9387) (w 0x1aec16c8b3a9af7 0x49c60b4d7d82fa 0x76408f4c1786ca 0x215c26287f29aff)) (q (w 0xc0148cae9b03 0xb3411183849b07 0x20c6083883102d2 0x89e1c282c3044d) (w 0x24c0b48d070f2d 0x361608180089a0f 0x341a6c3c79702d1 0x89a683c9051062))))) (q (q (q (q (w 0x88c0b3422783b6 0xd441648d610a16 0xbac1c0829f069e 0x358617a86708a17) (w 0xe140ff850b0319 0x68c015450b8702 0x358a015c08d0206 0x4b409e824b0de2)) (q (w 0x89a378cc5b031a 0x21c0c681690496 0xbac01586f10012 0x341c1e183cf0a16) (w 0x241425c85750ae2 0xe141568b8a8057 0x89e17a866f0702 0x142e25f84c50ff5))) (q (q (w 0x142c40284c11121 0x1bc641888788a17 0x1fde43784cf0fed 0x89c28586f11062) (w 0xae48284b90056 0x944378c2f10709 0xae482802b1063 0x3f4683cd2318b5)) (q (w 0x15c41e68c629a47 0x318e3388575155a 0xac4314d898cde 0xd74431402b86ba) (w 0x16fc302822a9b17 0x1fdc43c43cd879a 0xf7c289450b8a16 0x13043ff43df8a66)))) (q (q (q (w 0x363643987f79116 0x12c4165808717e9 0x2fd6083890b1a7a 0x34f6125835506fd) (w 0xa3a6c7c0510451 0x364616682c9018e 0x81c11481a513d5 0x20b26c9c18703f6)) (q (w 0x632015c3650056 0xe140ff82ab038a 0x3d46bf81210702 0x76425c88251046) (w 0x12fc5d1885a9047 0xf541e4867110d2 0x6740d180370716 0xf2607a84b9059a))) (q (q (w 0x24577824d1a21 0xa8406083c9031a 0x6740d18d7f0242 0x217c07a82cd0596) (w 0x3060ec84b91206 0x3d46bf8d5f0595 0xe1412582510972 0x19bc14b42a183b2)) (q (w 0x63415582ad1afe 0xe0425c82a11076 0x7641c2824b04a2 0xd7418988230182) (w 0x306015836306ca 0x94412a83cf006d 0x2f8a14bc38502a6 0x5a46bf8165017e))))))))) (q (q (q (q (q (q (q (q (w 0x15c2150c90301ea 0x34341508575052e 0x12e4060882d03b2 0xae01583650626) (w 0x3312060c8370bf5 0x363c11642978116 0xe2c56f893e8543 0x364419082c886c7)) (q (w 0x3154624861a8643 0xf3420b43c988a6 0xe2c52d43d5878e 0xe2c1f188b69047) (w 0x296e2dd8a04916f 0x1d2a4f7c0fd13dd 0x177447446ff8dfe 0x192c1c8474b91aa))) (q (q (w 0x2e8e12d8ba891d3 0x31262b984d112dd 0x2eaa662ca810ae9 0x24ea060c5df0182) (w 0x13ca49dc33102ee 0x180a688c38b071e 0x12a459b46038406 0x14160668504966f)) (q (w 0x34225eac6af17a9 0x1aa46044d5f8866 0x31562ad8c549813 0x2eda6bfc0f316dd) (w 0xf2c62c4bb78796 0x2516354894498b3 0x2e4a6b2c6b11ac9 0xe3c4ec4b938d76)))) (q (q (q (w 0x2f160028bc493b3 0xa5a3bac35d0ee9 0xd8467342978006 0x2cce1af8b3299cf) (w 0x1d2a52dc18714b5 0xc550474b8d62 0x2b263548ac89543 0x31e2507c6af141d)) (q (w 0xd745d94c798d5a 0x238e35a88e29767 0x25523e9ca010fa5 0xd7c6be49558d66) (w 0x328e1b08ca29afb 0x2cfa32bc6b10cad 0xd9462e4b3f8d6a 0x2b8e35a8ae298bb))) (q (q (w 0x21aec35d17d5 0x15645b140018aae 0x12762ad849c8ab3 0x1dd25b1c4dd1809) (w 0x1abc67347758aae 0x2cce35c8b3297d7 0x2eca673c0931971 0x1ae46514bb38d5e)) (q (w 0xf5652b83d49947 0xd723adc55b0eb5 0x1aec592435d8d76 0x2c9619888bc94af) (w 0xf8a2ecc1fd0bb1 0x2e12284c0570a12 0xcf45074b85803e 0x147c6044d8f90b2))))) (q (q (q (q (w 0xe041288b749b2b 0x940b44d97870a 0x36409684029b33 0x255a06cc007069e) (w 0x1640f2440383ee 0x2d160018b449b37 0x32926cec9fd06fd 0xdfa6cfc0290b22)) (q (w 0x36860c682eb06a2 0x8a415081fd03c9 0x3696175837e9b47 0xb2a6d3c0fd1589) (w 0xb0c0b44da9853e 0x36b6065828e9b57 0xe0c6d7c3531a95 0x140d64db1870a))) (q (q (w 0x102c2ce4db3851e 0x36de00f82cc9b6b 0x32d269dcd3b0451 0x32d616682c91b6e) (w 0x2ada6dcc12d18b5 0xa241674dbb834a 0x36b26dfc0fd1b7b 0x36b60b582cb0546)) (q (w 0x339c45bc8b70759 0x370e02c86be9b83 0x203a6e2cdbb0599 0x1545b24dc782e2) (w 0x165c3b085c29b93 0x372e0fd83828ec3 0x24146a582291b16 0x8b44828cb51b16)))) (q (q (q (w 0x16844584cb58542 0x2ebc62d4dcd913a 0x25d44d04dcf81fa 0x4bc0b34dd18012) (w 0x37561c28d8a9ba7 0x5a26ebcbe302d1 0x376e0b28dd9995a 0x6746ea82c31a31)) (q (w 0x32d64828cb5034a 0x15d268cc08102d1 0x3756557857314f6 0x1f726eecdcf0011) (w 0x1a8c4f24ddf8a3a 0xcdc3178c789bc3 0xd9465a882c9bc7 0x32d607a816486cb))) (q (q (w 0xc8202fc05f013d 0x124550409f837a 0x3796650818c9543 0x221d0c08f0741) (w 0x348a6f3cced0346 0x24146c38be30446 0x29f26c3cd2706ca 0x21c20d816700ae)) (q (w 0xab43364de99a4e 0x361e6f48d869bd7 0xb2a048c0911469 0x15f26f4c66d0546) (w 0x30226f6c2c90502 0x16844564def866e 0x16844514df19132 0x1a7c3c64df3912a)))))) (q (q (q (q (q (w 0xd94118802b0d46 0x2b0c6c5478d9b0e 0x37d66938365120a 0x26bc5d7c0fd175d) (w 0x5aa6f3cde70f2e 0x21c6694df781fa 0x19b415683809bf3 0x21f462a886e9bf7)) (q (w 0x16fc48983809bfb 0x944125818d1bf6 0x178c6c58df506ca 0x37aa6ffc9051a4e) (w 0x37fc113838107a2 0x92c6fa8905031a 0xd946938d8b04a2 0x289c16542279146))) (q (q (w 0x92c0c6890505d6 0x362c1b28d2704a2 0x3f461680089beb 0x128c1c989050206) (w 0x37d407187890e9e 0x2252015c02b0d4a 0xac2fe8dff8b42 0x361c11886a30d3e)) (q (w 0x349c1b281a5044e 0xe4c616402b920a 0x17f43c487791bc2 0xac00488710b42) (w 0x1a8c34f818f034a 0x3f41138d870462 0x24146fa81070206 0x21ea015c3651a4e)))) (q (q (q (w 0x362a3bcc8770c5e 0x1e3416882c9144e 0x6340158905044e 0x349c6c582510496) (w 0x1e361138dff06ca 0x1d840c682eb1bd9 0x92c128802b0f1a 0x178c11386531b16)) (q (w 0xae6938365120a 0x227a113c51b10d5 0xd946938d8b04ae 0x1e9c330402b8056) (w 0x1e3624084b086cb 0x2142202c40500e9 0x9745f847a78056 0x289e07d82ca920b))) (q (q (w 0x2fc626785291aa5 0x352a693c4270b91 0xe141c18d538692 0x1c6038820a9b0f) (w 0x1d823c2c7850139 0x9f40c64d8b834a 0x22ac31788a684fb 0x207c28f88849bc3)) (q (w 0x1c8648e87209bdb 0x2476182825106fd 0x105a6fac5a10cb9 0x1740a54dff8052) (w 0x1a7c600405d8086 0xd1c5d44c018d4a 0x2ea61c083850692 0x8aa591cb230cdd))))) (q (q (q (q (w 0x9dc2b2425984b2 0xd2c09a83289c03 0x380e606873c826b 0x12c425b83c514f5) (w 0x381e2628c549c0b 0x246dbc0211b6d 0xb2a705c04f1c13 0x1d3c7034e0d8202)) (q (w 0x18cc087805e9c1f 0x1b64460865b0cc2 0x17e2fe87930f16 0x43e35487b71811) (w 0x2d5a3c5cc771ac1 0x31d4338479391ae 0xc142db87b78cda 0x15c40e2815296af))) (q (q (w 0x9d415c4c75870a 0x310e62180089c23 0x22524e8c09313a1 0x16bc5e04e138bc2) (w 0x2eee2cf8bba9c2b 0x20ca31fc63f0cd9 0xa0a70bc02b06ce 0x2d6c62f8e1984c6)) (q (w 0x2a1e5438b0498bf 0x1c2582c9cb18bd 0xaa40c6407183ce 0x2b5c304869b04ba) (w 0x1acc26788de98bf 0x385c500888b0ffe 0x15f45e089231c26 0x386e6a4882d1146)))) (q (q (q (w 0x222c70ec51d1031 0x248c3fd4e1f9102 0x248e3ef881502da 0x20640ba81710f9d) (w 0x248c0c682fd1c43 0x1ca491ce1f1c36 0x1ce0af81590092 0x248c03982a70319)) (q (w 0x99c12b86030ae6 0x1acc47040738386 0x1ffc26788a29247 0x336e0158cda9c37) (w 0xc01081e50455 0x174403983829c3f 0x19e45828c5f0ba6 0x1822039c6750cee))) (q (q (w 0x388e1bd8c5f8d2e 0x389626786b30ac5 0x1a54304825d1a95 0x336a713ce2300e6) (w 0x200c3f887fd032a 0x1c4c49b8e250fe6 0x228c35986ef11fe 0x28044168e171c26)) (q (w 0x222a70bc2d10aba 0x63417e8e17137a 0x97420d8e271782 0x2b5c304860704ae) (w 0x388c03985150d2a 0x19d42be8679160a 0x1cc62f837e80e7 0x25064a0838095af))))))) (q (q (q (q (q (q (w 0x250262fc3510701 0x2b5c12e826300e6 0x250666c86ee80e7 0x2b5e01586ab0d4d) (w 0x86c10b803f197d 0x236e01588da997f 0x59248ac4871229 0x8f41bb4cd9803e)) (q (w 0x388e13982bc9c2f 0x29ca712c2f50591 0x13b46c44a7388a6 0xf3c05280369b13) (w 0x59405f811d014b 0x340a713c0ed02d2 0x2192028c051008e 0x2252534ca691166))) (q (q (w 0x86c41f8d03832a 0x229439188629c53 0x15c43488d6e9c57 0x38b62a38ade9adf) (w 0xe0a59dc2db1675 0x20412c4e2f84aa 0x38c612d838284b3 0x1cea509c18b1425)) (q (w 0xb9c5c94e338a42 0xce619c891a9727 0x1cf22fbc41d0bed 0x38ca48dc5250a42) (w 0x18446c84e338a4a 0x2c760d38b1c9c6b 0x1b22008c0110335 0x2fca71bc2dd05aa)))) (q (q (q (w 0x4b44d14e398262 0x38ee04081669347 0x159a0cdc6f70335 0x22c11546f78a36) (w 0x38fe0978aaa9c7b 0xf8463e4e418012 0x390e1f0841498fb 0x19ba722c5af0cd9)) (q (w 0x67c6b94e4789da 0x359c0fe8a049ae7 0x319e63386ee9c93 0xc8a725c4390ae9) (w 0x582726c5710a86 0x110a727c0ed025a 0x38cc0c24b5396a6 0x394621b8ada9c67))) (q (q (w 0x394e32182ff0cdd 0x1bde35584290ded 0x21bc21485290da1 0x26ca437c6ab1402) (w 0x15d272ac18f01c6 0x8c449a4e578646 0xa7c14e89b0926b 0x380e20e8e029cb3)) (q (w 0x47c08d801b092d 0x329200dc2a50556 0xac46b44978042 0x397628e83409cb7) (w 0x2cc231ec4750c79 0x7ac4904b318b72 0x2ec4271857083d7 0x393c6868c7e9cbf))))) (q (q (q (q (w 0xac52c4c7f8126 0x15cc272832294b3 0x1c5452c4e4f8ae2 0x180c34d4e618e4a) (w 0x147436846038ae6 0x10041c84e638056 0x391a732c60b13e6 0x39942b94c6398c6)) (q (w 0x399e1338e479656 0x162a734c5331509 0x6445514e6b8af2 0x39b60e881d30326) (w 0x31e2737c53315bd 0xbfc1c04e71866e 0x1dc10d4e73831a 0x292c0044e7582d2))) (q (q (w 0x39e6542893e9cef 0x15cc2ba85471509 0x39f637985769cf7 0x186a73fc647148d) (w 0x1e7c2bb86170c7a 0x185e36386c90de6 0x2b3c52e41918322 0x1bce0e882168c7b)) (q (w 0x17ec2fc83b70b59 0x15ca2d6c1f303ee 0x12147324a5d8892 0x399625c856c959f) (w 0x15c2740c4370c19 0x17545e34e8392c6 0x35b25e3c60b0c1a 0x2c3a5e3cbc70882)))) (q (q (q (w 0x2e413c4d6d8502 0x9e6015831d0632 0x330416482a1064d 0xa8c5904327834a) (w 0xf443374e85956e 0x16fe5eb86490b7e 0x1932743c1cb1635 0xb22744c15f091e)) (q (w 0x2eca745c29f054a 0x3642746c5df047a 0x2a142b84e8f833a 0x15cc73485749d23) (w 0x46608c80a89cd3 0xa7c0c4801b058d 0x16bc12b8b0e8037 0x18bc4104e9385ea))) (q (q (w 0x27b444a481d903a 0x21ac3a4885c9d2b 0x3a6622986189d2f 0x104a74dc04312d1) (w 0x90c1bc4e9d8726 0x1c841a1424385ae 0x81c0ff8d668687 0x2f1e12f8bc68e43)) (q (w 0x1b4274fc5bb0319 0x3002750c4290bbe 0x228a13bc52904ee 0x1aac4464ea385b6) (w 0x1f5416c87ce9d4b 0x1e4e28d87929d4f 0x10ec2dd82650c19 0x28f40fa87f084cb)))))) (q (q (q (q (q (w 0x28f453587f483eb 0x28f607387fe8fe3 0x1fbe3fa83610fdd 0x19ba535c23d1179) (w 0x2eaa754c6490602 0x6543c748f591ea 0x6f45e0478f8bc2 0x1fa416d87d49d57)) (q (w 0x2f962cf8be49d5b 0x3abe3f5851b0fb9 0x3ac640d833d1155 0x148e29385230e79) (w 0x2062293c6bb1115 0x8ec3f14eb38662 0x35b66b6818c9d6b 0xdd275bc1a11b21))) (q (q (w 0xb32627c523189e 0x86c1bc818f05a2 0x3aee2d786709d73 0x13fa75ec3010319) (w 0x2bdc36889bf07ca 0x9f45874ebf8a32 0xdd447d8eb084fb 0xce619c891a9d63)) (q (w 0x19c2474c8e90cdd 0x48a48dc3910b72 0xf9474d4ec1806e 0x2d462cf8b5087cb) (w 0x1ad42ef823d1675 0x3b0e0e88aa29d37 0x236a535c6b914d5 0x5fc3e84ec584ea)))) (q (q (q (w 0x190c3374ec782ee 0x8f444f4ec98602 0xb6c25f86609d97 0x1fc0b04ecd8d76) (w 0x3b3e45a815682c3 0x186a577c12f15dd 0x2c9230dc27508a6 0x2812592c6bb02ee)) (q (w 0x2202768c609040e 0x3912769c8a50a36 0x4ac3624ed58c86 0x190c336412b8252) (w 0x34760c78d1c8d8b 0x2cba76bc51d101d 0x81c3044ed98ba2 0x3b765d183829db7))) (q (q (w 0x227c76fcb051145 0x1acc3568ee1914a 0x3b965a083829dc7 0x250c18182fd1399) (w 0x227c6fa88a29287 0x302c61b4df5912a 0x8fc3f14c37992e 0x5d43f14c97913e)) (q (w 0x1adc35688aa9dcf 0x3bae1a38c9a9dd3 0x3bac1c18c951a25 0x326e1a88c9a9dd7) (w 0x9aa776c0f50599 0x182a777c1890316 0xd247184ef1885a 0x3bd621488e09de7))))) (q (q (q (q (w 0x21ec43a886f0fb5 0x2dd41c0486f9022 0xe141a98b669def 0x20040be886496cf) (w 0x3bee10689f69df3 0x318277ec4cf10ad 0xbac62f4eff85de 0x3c06178838098bf)) (q (w 0x634718c3551c61 0x201c26788b09e07 0x3bf677e87f29e0b 0x206a783c529103d) (w 0x21ea784c8ab0a52 0x22c2785c8070982 0x9841414f079e0e 0x71c143878a9e1b))) (q (q (w 0xa1e1788189037a 0xbac772cb751dc9 0x24f2788cef71e1f 0x18ec165493d85e2) (w 0x1f0620d87c09e27 0x3c5640081711035 0x364278bc9a90701 0x1de43464f199d16)) (q (w 0x37a3bcc87b10f2 0x3c6e0aa815b091a 0x196a78ec82b1031 0x1f1c46087c50bde) (w 0x230423d82988bdf 0x16843a5842307d2 0xa6649188df0f8e 0x2cd23e2c4870961)))) (q (q (q (w 0x187e30f862717ce 0x2f9e336858f0c55 0x3c7e25786630b29 0x3c7c25585911ac1) (w 0xb2c7128be70c3a 0x12ac2ce4f218c3e 0x164425b4f23858a 0x19b479182cd1e4b)) (q (w 0x3c843128621166a 0x3b6c1bf461f8c3e 0x121c3154f2184ba 0x3c9e62384b49e47) (w 0x2aa64fcc9f0319 0x4e42894f2980ca 0xbd46f4878a8273 0x25743028bf89bd3))) (q (q (w 0x3cae0d4800907c2 0x3cac0d68ce108f1 0xa7c13f8da510e6 0x229a6d2c57d041a) (w 0x3c9a795c8ab1592 0x235440b4f27874a 0x31f44ae481d903a 0x23b44758b2d0746)) (q (w 0x1d841d28bf9188e 0x33846ff8a208747 0xa451048eb9786 0x12c425a87b31786) (w 0x37fe0c48eb698fb 0x9f617a890504f9 0x2352482cf2b1151 0x1fa447387e51aa2)))))))) (q (q (q (q (q (q (q (w 0x6240d083209aa3 0xc86178826306fe 0xe945968481172d 0x3cae1d284b49d6f) (w 0x13da50dc8d71435 0x3cb625884b7078a 0x1f5a797c5a11435 0x215c427885319be)) (q (w 0x3cc61d288f299bf 0x1932697cd2f1095 0x187a3c6c53d0f1a 0x16cc502461f85ea) (w 0x3cd60c382631e67 0x23fc49b85ef0ac5 0x3cde64e8c528bdf 0x63279cc6210cd9))) (q (q (w 0x80c1354c9d993a 0x18bc28d85ee9e77 0x200440187f90bbe 0x20622f7c807100a) (w 0x228445187e31bc6 0x2b126f1c8a510a2 0x16bc6b040ef81de 0x3bbc1568bbe958b)) (q (w 0x3c1c75087e89e7b 0x2c846c84ea19152 0x3c1e14f8b0e9643 0x1684214823f1755) (w 0x23d62d088f49e7f 0x36ce5878db31b21 0x35b27a0cf3f113d 0x8fc3b64d6d841a)))) (q (q (q (w 0xd24143818c9e87 0x71c2cb4287868e 0x10a478443498342 0x1e8c46f88e11aa2) (w 0x12fc4374f0991ae 0x21be329855d1e12 0x13ca7a2cf351ded 0x391430f8bed0c82)) (q (w 0x41c789461f958a 0x27e428588de9e27 0x189c7924f478aba 0x3c4c16582cd1e42) (w 0x109404e4627820e 0x2db410a82110062 0x113c18e81ef07e2 0xd04093814b0d1e))) (q (q (w 0x1b4c3ac8987066e 0x1f8c44086d90dce 0x1ffc42888a51032 0x21cc3b887650ece) (w 0x38844fc8f470aca 0x142c33d85e31e8a 0x157430f8f350c4e 0x2d9c1c040318f4e)) (q (w 0x27e46b442159942 0x2efc103867b0c16 0x384c2ae818d04ba 0x85451f82811c42) (w 0x3c4a1f8c031041a 0x19ec2e08f471e42 0x388470983f11866 0x29021f8c031042a))))) (q (q (q (q (w 0x1e9c1f84425830e 0x85451f8281084a 0x13ca018c20d0062 0x2fb46f484870956) (w 0x2b142d78e4518d6 0x25b420a42158afa 0x142c6f143f1936a 0x8541908ef7084b)) (q (w 0xa3a10ac55d0062 0xc845738da508ce 0x41c16582cd0926 0x8560188681042a) (w 0x32841c282631b65 0x23ac08183f08c3f 0x19b4302868107e3 0xa7c1bf82a31b4e))) (q (q (w 0x187c51f8a431b66 0x14a46964627841a 0x106c36888e11e0a 0x1e9c710868107e2) (w 0x290c6d98da70c4e 0x384c018820d0c3e 0x18941a44031842a 0x2ddc0d08b15042b)) (q (w 0xd260188385041a 0x8fc2fe8bbb18f1 0x227c3f18819066e 0x8344fb8851114a) (w 0x2004260887487e3 0x1f8c21483f08c3f 0x10a440d43f1913e 0x27d41f846258fa2)))) (q (q (q (w 0x4bc4ca43f18ed6 0x235c3c48f408c4f 0x22543f188a30f4e 0x71c0de8b151e72) (w 0xd2445c838516ee 0x21221a4c20d0062 0x189236cc7f30982 0x22aa475c8e115f2)) (q (w 0x23ac4b6c7eb1dea 0x26d610688b911d7 0x29063f684c11021 0x38842ae850b1369) (w 0x2ddc0de8d90936b 0xc41068ca1070a 0xa7c1bf4ac58692 0x2d9e5908a3f1dde))) (q (q (w 0x27d42678f3f0f9d 0x19b25b6c8bb117e 0x9da5ddc78b1e7a 0x2eec01588571dfa) (w 0x1dac4fa8bab0b3e 0x14a4214823f1802 0x1f5c406885510a6 0x1dae106802b10b2)) (q (w 0x30063e88f431035 0xfc629483f10ac9 0xfc43f58f431155 0xfc610689f71802) (w 0x10a43e784c10fb5 0x1a343de89370ace 0x187c5208529066e 0x120478f86d91e16)))))) (q (q (q (q (q (w 0x3cf46c8864f0b22 0xfc425c866f0c5a 0x38841068bbb0b3e 0xd240188ac50afa) (w 0x2384294862487e3 0x83471089f7016a 0x22ac2148922816b 0x388405a87eb1162)) (q (w 0x3caa05ac20d13ee 0x2d425c850b020e 0x2b143b5855d07e2 0x1a9a05ac0310692) (w 0x2d9c78488a316da 0x38843b589f7016a 0x8340188349158a 0x4bc70440318aba))) (q (q (w 0x1f9205ac16502d2 0x214c40d8de11ce2 0x3a8447585df1156 0x2d1c6c280b48693) (w 0x16d427940b59c7e 0x2f743368be708fa 0x1f0457443f18502 0x27dc0418167028a)) (q (w 0x15744fc850b041a 0xfc433d864f8f4e 0xab451f82cb020e 0x99c1ad82811d16) (w 0x8341c0838504b6 0xc405a8b470aba 0xfc603d8cd2816b 0x1dae00481a919d9)))) (q (q (q (w 0x2dba3dec07b1855 0x36e472087c18206 0x1f96317874a8fb7 0x1f0400483f10d01) (w 0xc601880b51b9e 0x5a205acb271249 0x36e407a81651c16 0x2b166e78e08947f)) (q (w 0xe041c2801b12a1 0x377251fc0f5147e 0x35fc0b28169009e 0xc601880f5147e) (w 0x3c6a51fcdb90011 0x4bc0b380471b5e 0x2d9e6dc82f305d6 0x28fc5b6c1031495))) (q (q (w 0x1fca5b3c03116ce 0xac4754bbb99be 0x388410689f710a2 0xbcc2ae850b16ce) (w 0x3c8a5f3c03105ea 0x300625b8f2d0b26 0x1662615c089123d 0x3b6c1c145998c52)) (q (w 0x167c0c6862984ba 0x1da446088a30cc2 0x15744fc850b0aca 0x13c622814498f3) (w 0x31e4083816502d2 0xbd417582d10cf6 0xbcc5b38e2105e2 0x225f3cbe70062))))) (q (q (q (q (w 0x42266fc04f188a 0x13c66f800505ee 0x2f9c083816502d2 0x19ec63c410996ce) (w 0x6b46914be79c42 0x13c0a24c79800a 0x19ec0b281691a5b 0xb445f38d69820e)) (q (w 0x2d9c17a82f305d6 0xc4178810918f2 0x35a44da4be7841a 0x31e45f38bbb0056) (w 0xb441068b670212 0xc417882f505e6 0x230433088a28213 0x182c20d85630ed2))) (q (q (w 0x27e431482070b3e 0x15742858b751432 0x2d9e1338b9d05a2 0x63425b890f0c51) (w 0x41c05a84691a46 0xbcc175867b16ce 0x42401882f105ea 0x2f9e09e8c5a96cf)) (q (w 0x1f046b4c3f10012 0x2b41e780389b0b 0x1e541584da5814e 0x193a6d3c1090f82) (w 0x36141798da7000e 0xbd45b381090fb6 0x3004691464f8062 0x2d414484691836)))) (q (q (q (w 0xbcc2ae864f020e 0x2d6084803105ea 0x3692327c02b1435 0x1ec0b380491932) (w 0x2d463c87db8012 0xbac10681090f82 0x2d601882f105e6 0x215c406862f17e1)) (q (w 0xac3f9885910aa 0x10962ae84248213 0x3c3a4e4c3531391 0x2d42124b6785e2) (w 0x109601882f305ea 0x41c0b28cdf02d1 0xc45b3842497e3 0x2d45e28bf1084b))) (q (q (w 0x11c6298f1a96cf 0x36e4004812f02ce 0x388408483489803 0x2fc42858b671802) (w 0xbac168855d178a 0xc417882f505e6 0x33840b44349816a 0x314e0838c7916cf)) (q (w 0xac4da8b6d1801 0xd2462984251776 0xbcc17582d1041a 0x2d401882f105ea) (w 0xac68b8108816b 0x8140418da48213 0x2d407e82b08693 0xbc405a87c10fb6))))))) (q (q (q (q (q (q (w 0xc601882f305d6 0x5aa05ac08902d5 0x6a467182cf064a 0xfd61fa8508864b) (w 0x292104c2090809 0x19d461940a5802e 0x10961068a68880b 0xc7218dc02b0635)) (q (w 0xac18f431d8056 0xc660158318863f 0x3972284c02b0ee5 0x62c06c47738aae) (w 0x1f6e0c48b5681b3 0x23ea4dac30318e9 0x1aac2fb48fb8d72 0x29a62dd8e928bef))) (q (q (w 0x1bda5abc6b11ab9 0xd844ff46f78aae 0x90e1af824293ff 0x36a2376c02b0dd9) (w 0x147134c01854a 0x6e152801a9867 0x1e3a598c38d1661 0xd9c74d478f86ce)) (q (w 0x2c060158b0098eb 0x24ea469c6b311a5 0xac714493b8d76 0x1db635b876c9933) (w 0x16b21afc35f1675 0x1ab43c941838306 0x1e4e0158c668b5b 0x1e2a3a9c5570ea5)))) (q (q (q (w 0x1aa4060478b85ea 0x2cee0158e108183 0x2d5a47dc36111f5 0xac49d4b578bba) (w 0xf262ad83c89277 0xd7a2adce131931 0x155c2d6435f8d6a 0x17e358805e8aaf)) (q (w 0x333c0b283251335 0x2da41c04325820e 0x16b65bd8d4b16f6 0x350c0b44b698062) (w 0x3542633cccf02ca 0x9dc4504c998852 0x227c4518819114a 0x8344fb88eb0fc6))) (q (q (w 0x2a32475c55d0a16 0x200445488751bc2 0x2ddc1a3809e9a2f 0x8341a3c381070a) (w 0x1e526a1cb690062 0x1f040b3816500f6 0x350c6a5c7c1133e 0x350e018867d0062)) (q (w 0x9aa475ce2111d5 0x36e478d83830402 0xbac17881310696 0x8344758d5185e6) (w 0x350c17982f516d2 0x19f40188d4b0062 0x8c65948eb8062 0x319c0184b69970a))))) (q (q (q (q (w 0x377a018c8eb020e 0x238447e86250852 0x19e4018462591be 0x23f60938ad891d7) (w 0x220256cc7a711bd 0x2b6656c88190a3a 0x182a3b6c5a10ed9 0x27c1c24c678ba6)) (q (w 0x63404fc38106a2 0xe041a88cb386aa 0x3a2434d4d438062 0x9ac79d82011a97) (w 0x19dc31283570706 0x27dc3d388df0a2a 0x15742858f03041a 0x1f5c0bd87f28c4b))) (q (q (w 0x158c20d8b709abb 0x1d946a5851507ea 0x4bc6ae802b11ae 0x9ac79d82011e36) (w 0x38841ab8db90706 0x142c3128f0313ee 0x350c17882eb05e6 0x23ac018855d041a)) (q (w 0x3642135c031139e 0xe141a88355174a 0x23ac13582f51822 0x16847a1426b8062) (w 0x1bc613086f08c4b 0x23ae4e5893d0319 0x9ae018867504d5 0x373a4e7c7731031)))) (q (q (q (w 0x5a46298ce105e2 0x2f1466f4b71820e 0x5940b4867916e2 0x13c5624ba5820e) (w 0x41c0b28169158b 0x337e79d838298a7 0x6325d2c6751749 0x2e941354d4398be)) (q (w 0x222c018c20d0062 0x196c41b868a84d7 0xb8c46089870a56 0x2b243e38af7021e) (w 0xb8e317802b066e 0x18dc31a82e91a4d 0x196c33085f90bfa 0x196c2c0861485d3))) (q (q (w 0x1d3c3e188c1093a 0x14ae22987b50f76 0x1fe22c0c62f1149 0x13143ff46159296) (w 0x1dae6e7876a9297 0x261c40c8d951101 0x1e9631788d50f4a 0x220c28f852b1811)) (q (w 0x225431787a51036 0x228c3d2c94b0a57 0x2e9633f88a10656 0x31541cc80e500bd) (w 0x106c32b874f093a 0x5b41c884c51656 0x22ac4438dcd113a 0x22c445787eb100e)))))) (q (q (q (q (q (w 0x6c46b18ba51042 0xe145bb834b0462 0x83445c867f0702 0x1d6a02fc26b155e) (w 0x17f444086870836 0x27d444a85a116ae 0x18bc32f87a30f56 0x22e43d2889f1296)) (q (w 0xe0c11888a3041a 0x17c33f8d5105a2 0xbac1788d13041a 0x106c46440e580be) (w 0x13140d8cb2b0cc2 0x22ac6e68391047e 0x22e445887eb100e 0x37c40d84399841a))) (q (q (w 0x229c1c884c5047e 0x39440188ad0fce 0xb446a88d630732 0x83445c867f00be) (w 0x17e439826b155e 0x1654161840b02d1 0x358c2e18dd50b2e 0x15f41a382f11aa2)) (q (w 0x8345c1867f00be 0x383c425405f84d6 0x302401587b50fe6 0x281c00440e5821e) (w 0x15c455d84f50912 0x381c01587ca8363 0x3944038859110e 0x145445088730a6e)))) (q (q (q (w 0x228c07181030362 0xd6c6dc828f058e 0xcac0ff8eef037a 0x2e0c1c0838516ee) (w 0x83445c805f04d6 0x345c72d87a281cb 0x131432741b190a6 0xb1e40388591b9a)) (q (w 0x2144015894b11b9 0x22e443982c70c5e 0x22e40d888a3041a 0x360442441b1841a) (w 0x9ac5c181b0858f 0x394168805f041a 0xac6f88a1a8363 0x22b442a88a7098a))) (q (q (w 0xb440d8880310ee 0x9ac5c188b901ca 0x2dda072c05f041a 0xb0c3b041b19bfe) (w 0x2f9c4b982f102ca 0x1a0410681b1178a 0x18543f641b18afa 0xd1e31784c51b02)) (q (w 0x2c221ccc51f021d 0xac1cc45c38056 0x21b45ba88110bbe 0x21ec43c88751092) (w 0x6c407243998656 0x35245d4405f80be 0x39602f8ef30de2 0x3840b480a30709))))) (q (q (q (q (w 0x14aa0d8c0f505e6 0x6c40c68ca1068e 0xe641c281ff0656 0x20821a3c6f10702) (w 0xd1c4524399824e 0x9ac02f80e51146 0x38fc3b543479142 0x27d4060452b86b6)) (q (w 0x170c1a0461595ae 0x22146f6885708a6 0x358c21c8dd48b87 0x3941a3852b1942) (w 0xe140ff805f0362 0x1f046b4826b0702 0xd240c640e580be 0xbac76e837b0f82))) (q (q (w 0x17c0d886f101ca 0x6c401b405f84d6 0xd8c0708169002e 0x2d02070c93d01ea) (w 0x3961c0838305d6 0x22c20d8c05f127a 0x5a21a3c81f0b86 0x37521a4c1031b6e)) (q (w 0x24f45ba8d63086e 0x6c4135805f01c2 0xdee1e88ad28363 0x15d4295c5731baa) (w 0x193e23e85128b87 0x14c40b3857100a6 0x1d6e00484430282 0x2f9c07083490b86)))) (q (q (q (w 0x183c1e88dd48b87 0x2d9a307c75b0aea 0x81c3078103178a 0xbac0c6825d0706) (w 0x16b40d88be70b86 0x9ac02f893d01c2 0xa1409a405f841a 0x286c5648dcc81c3)) (q (w 0x13962728bb08363 0x71c3c545c38ae2 0x3bdc1ad460f8312 0xc8c5508aaa8eb7) (w 0x16d42718dcf0012 0x2c3c336866f0352 0x1d6c14f82ad1d16 0x83413589d316ee))) (q (q (w 0x183c608828703fe 0x9ae02f82f5070a 0xa7c1568a690cd9 0x16bc6d9475b85ea) (w 0x183c135875b0f16 0xbd46088385050e 0x27c02fc20d00be 0x27e02f83811816)) (q (w 0x180a135c6790f4d 0x30b2301c5710a7a 0x244b1895b078a 0x83463c8b670206) (w 0x19e4018888b0c06 0x17c62f82f10706 0xb0c73a4603813e 0x1d84301460f831e)))))))))) (q (q (q (q (q (q (w 0x9ac353896b0c1e 0xbc41c182310afa 0x27dc605809f00be 0x17c106809f05e2) (w 0x27e02f8c5f11d6 0x27c17a8cb31821 0x375202fc05f18be 0x1cea04fc57518ae)) (q (w 0x169c0c280c10842 0x286c31b86350b52 0x1f8c3ff84c5151a 0x1e2445188a510e6) (w 0x30644f88d70f46 0x35240f4825b0f4e 0xb44179867d0462 0x17c78083830702))) (q (q (w 0x27e557809e84d7 0x39410689f704d5 0x131417440e59e02 0x22943ff87890f46) (w 0x1684428802b11ae 0x228c1188873112a 0x17c33e86f10fc6 0x17c0de8b15042a)) (q (w 0x1bc4445889f1706 0x214210ac20d0062 0x1052135c05f0cfa 0xf5c31a86150836) (w 0x147c09384ff0d1a 0x19ec10d888100ee 0xd3c7458819031e 0x228c452818d0522)))) (q (q (q (w 0x1a9c3da89bf12d6 0x9ac01588d715ee 0x7fc10a82310656 0x85644f805f01ca) (w 0xebc55d85150d11 0xe146a9885085d3 0x3021d7c0e5042a 0xba457240c18056)) (q (w 0x286c30a85a90836 0x2a3426286370c6a 0x1ed43d188730ffe 0x228c445802b11ae) (w 0x7a416880310182 0xbc46a488a5040a 0x8541c282f3075e 0x30644f80e50656))) (q (q (w 0x20dc39d852d07d9 0x18d450d81850b4e 0x1ffc54684c50c6e 0x1ed43d188731e3a) (w 0x228c452802b11ae 0xb4454e8239046a 0x227c1c282f305e2 0x30610a83af0182)) (q (w 0x8560c2852d0e75 0x30610689f70181 0x305c1f6845516e5 0x86c28f80790682) (w 0x206433d818f1102 0x6343f1834f1d16 0x317445281d310e6 0x1bbc3da89bf12d6))))) (q (q (q (q (w 0x17c46b8af70d4e 0x7fc118802b0656 0x3941c28267070a 0x8e613580c1127a) (w 0x286c174c94b10e5 0x63431488a30b3e 0x9ac01580c1127a 0x8e417982eb05a2)) (q (w 0x243c745818c8473 0x2b3c56989d503fe 0x24ac21b85731656 0x8e44458e130b62) (w 0xc407280c1127a 0x30433a805e8183 0x30629a857280bf 0x213c3eb876d1099))) (q (q (w 0x39601586a310a6 0x1e8c28d8c991105 0x235c46f896d11c2 0x212425f884c8473) (w 0xebe01580e504d7 0x6c650d81b11be1 0x108643884c50ff9 0x1fb44018def100d)) (q (w 0x204419b877888ab 0x145422a84c510f6 0x1ed42fe841b0ada 0x17742d088d70f12) (w 0x2032296c4b90056 0x214c42687d704ee 0x9de015885910aa 0x1fec40a82e31099)))) (q (q (q (w 0x21bc449888f111a 0x142c74a89a904ee 0xac084884c84ef 0x27ac1038a088213) (w 0x180e0ce8d3a85c7 0x290c171460f831a 0x26a4561838085c7 0x17c4168d8704a2)) (q (w 0x1a26710888a8c2b 0x2b0c1c088a304ee 0xe0213bc25504a2 0x9440c6891305d6) (w 0x3d400d476b8496 0xbcc1c0801b86b6 0x954125876b04ee 0x24140d888a284ef))) (q (q (w 0x259c28581091d2a 0xd6c16882f303f6 0x9dc54e8383070a 0x4245618de48213) (w 0x4246d8824b04a2 0x42602f882d0c2a 0x37542ba83c51925 0x227c2d086570836)) (q (w 0x302213bc8951d2a 0x15c445388ab0a2a 0x225413b84b90a5a 0x214401588d70f6a) (w 0x8c4084832b1d2a 0x20b43b58ac30702 0x374213bc05f0c2a 0x17741a38be70692)))))) (q (q (q (q (q (w 0x22b443c88a91136 0x20b43b58ac304ee 0xe045ba805f0c2a 0x17c41682511586) (w 0x92c12a801a84ef 0x94479b82f30702 0xe0402f8615105a 0x241200dc27705e6)) (q (w 0x9de74a81b18362 0x1de46c084c508a9 0x23042ee8d16868f 0xd1c3da87bb11ae) (w 0x9dc25c85710a2a 0x2b2213bc32b0f4e 0x227444c84211d2a 0xd4c45187a704ee))) (q (q (w 0x2a7430a810916d6 0xe1417982d10706 0x15f46c541098036 0x6c1c282f10212) (w 0x63200dc05f105a 0x20b412b8109953a 0x364c4164277927a 0x6c13b825d0706)) (q (w 0x1774797401b80be 0x1e9a22ac2e9068f 0x222a296c01b0cfa 0x12fc43d4615897e) (w 0xa6444e46579126 0x59c02b86be8edb 0xd245f180090ef3 0xd2602f882d1b9e)))) (q (q (q (w 0x6341f681e90429 0x18d4427881708a2 0xd1c2d485a70c6e 0xbac17886610cbe) (w 0x1ed43d1834905a2 0x14b400d867d11ae 0xb4422a8420842b 0x14b44518349042a)) (q (w 0xd241688454842b 0x14b410a88b1113a 0xbc4561882a842b 0x20b410a8d9705d6) (w 0x260210ac89f00be 0xa84685434986a6 0x10863b581a50706 0x11ac646838d1d81))) (q (q (w 0x3bc07c862b0cf6 0xe0415682810556 0xbcc1c2825504a2 0xe14128824b031a) (w 0x3a542bd821505e6 0x17c33e882d0842 0xb8c4d840ef8036 0x30c44f540f984ae)) (q (w 0x3e417582f1031a 0x70469d421584ae 0x852171ca051412 0x20b412b82e31392) (w 0x6c077805f0cfa 0x1e5c6de8a64842b 0x215c1b2884c8843 0xa8421081e486cb))))) (w 0x20b412b81a50452 0x3bc02f82150cfa 0x1b8036 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2596433186307636934633017974644768),(8,10847144907794660253719),(9,846849518089057878094811643976),(13,76171477184658633355427934),(14,1121515067826962569),(21,516155),(23,693282995252667918627511648273),(24,7121267441558950232111),(26,954875282531164297),(40,71333560143779537324466315),(46,703177750375228977241928114187),(47,74961296891865898507026479),(55,9334975834338937225364),(56,39216363952735839507381492535377657994),(57,139104396050625),(72,114360954577031),(79,9150598490337226391704),(82,114910240563337),(90,10335993995),(93,916177787583101432530488442964),(94,8117522241875204046988),(96,139103322202320),(108,869294244422115472),(110,73752592536779443454320793),(112,7121285486198928941203),(114,326709292092700049694567985593163018797088),(124,5111781311225973498803366472835228),(132,106114684649640),(135,309521584070634995852744572988),(140,65591900248762061748813964),(149,1824007880823758854),(154,7121285483450149871763),(156,8117553796212875042955),(164,386576056749472643801173466243810168381466),(166,1044962120432017583),(169,8154433764214355206280),(174,13872496542762679066649),(176,84672462856327),(193,7464818089662154145023577603678253),(194,222104838832168),(200,503638508511097501598698292581171825311783),(205,14352026281799475060742),(216,2810231495336859307078945888316284844470943800),(230,100067437764751),(236,12416393279),(245,1918682085339187970058),(250,1116992773347090489),(260,130302598029450),(272,12550848575),(275,9298023757610624966720),(284,188591443229077925427720690697387962603135798373498912),(289,96718788228417418722279441),(292,33851841631294956146851856),(300,132502896590993),(306,136905372278929),(309,8265105217604838694970),(315,1085473625350701102),(316,6368958884011645846577117779017768),(317,34456525915544702910005266),(318,616566985831122729758635704488),(321,136902151110825),(323,76171513983568989845381297),(325,869296994879168658),(326,1103514961828012178),(329,819750800968704143),(331,968388281309192331),(332,1427416492866838577285530810354717527284105248),(336,96768768655499),(344,1228945),(355,9150548933144977547322),(369,623996742093014339266683461804),(372,117657945710681),(379,601703846640862854327546560650),(388,1121523315305160857),(396,1414163272303001642),(397,1414163272303001626),(398,1414163272302936090),(399,1414162721943142426),(400,8929309626192165789865),(401,123709286916241),(402,1040455773166461111),(403,1040432681274704047),(412,37782510950181813489213480),(415,97318457401482),(416,104575551798932480008347677),(417,37478951172067865624117276),(419,316949224232528776009641082936),(420,106114617548957),(430,41377110001486067257503549450413891616),(431,36574064750412851428327456),(433,132506252288153),(434,337597330142298063764916385620328890957856),(445,9298244502170409500873),(451,133056410730662),(452,216059672625224),(460,9297861642867312123931),(463,1139537714419048647),(464,16174882951),(465,614091408353112912568786419863),(471,326709292092769387031337744670042817429536),(480,127243279833567804797796360),(483,1049465171377447046),(484,34760233285634986286137366),(486,70428415436174596618125454),(490,70428415458692594754764934),(495,8302021236950171861131),(498,378346903953801243),(502,114852675792881974466011165),(504,14698029195),(506,14832722075),(513,32946327979816186408239144),(514,16309428425),(520,123708615737489),(530,1080969473349263407),(535,14228791441),(538,4575283464424284061736),(545,132506252378321),(549,1080987070167130256),(552,37783396502006285545832488),(555,27112816739),(572,118207567478919),(586,309521584070567438007828676663),(587,1049465169229701263),(589,105561236906039),(590,12618090910408166268998),(626,1085491220020142233),(631,136903761952921),(632,9150634522432981614804),(642,133055739748507),(644,11585118278274758623261),(645,1117015867252736089),(657,1837521980522823709),(659,15033442369),(661,623996742092991838313527247000),(663,37480131907821365445066780),(668,139103053766856),(670,1117027414004408500),(679,8265136760399987286172),(680,1135030266232520860),(681,106389641527148872540094481),(683,37783212003031553757659196),(684,12618009843415447429145),(685,91282385702865980080119822),(704,138546586230899),(708,111829918476953286232129607),(716,73450803871286449283686566),(721,36573880323514957748928556),(726,132504104689847),(728,1135039612752502985),(735,626472924366146514227314466984),(737,132506252443801),(740,37783101318056363772248104),(748,131957301805227),(757,511837851565370890597002415801707560108064),(759,23021416409799551200261232710293227591418721460248),(763,111225787599531549473382477),(769,6863013050920530706601),(775,6863013053119621095596),(778,123153423212631),(779,7504798598752878630140239046606888),(781,111829881506892948957519927),(783,8855401009271242760281),(786,174244678729141403300525957467116807651345),(787,1286283),(788,132506721984685),(797,1094475326778867880),(798,1085497268072161446),(799,1139547611231748280),(807,8117553800061904306330),(811,9298167937122211668057),(836,1008892088639684641),(851,1909596618132013118),(862,213856219643910),(863,1035945575596540038),(864,216057524879400),(865,213310893555784),(866,1121529913448792245),(867,213308745809960),(868,224853617901608),(869,136352327213111),(870,15532653963203970646054),(871,21269940117222110271084279698156814368),(872,316945899096188491924010156064),(873,3547451),(874,828762946816860199),(875,3514641),(876,7896044216647773003834),(879,3547417),(881,3416349),(882,3514653),(883,3547421),(885,218256548134952),(886,309514329630174497402702397472),(887,1945625415150977086),(888,106115154387089),(889,747749031476071092250808262694),(890,102814740201606),(891,106390084321065885076029457),(892,162183602864200),(893,2140056523923073073162),(894,164378196393990),(895,2711851),(896,1364661063220183102),(897,3547439),(898,118761685909639),(899,91819355553930),(900,13282155690358707970088),(901,3383607),(903,3449143),(905,3547447),(906,3383611),(907,3416379),(908,3039547),(910,106389641527148872540037137),(912,1121528813870096557),(913,11806479192865622130736),(917,96216797241383),(919,3547457),(920,3187015),(921,3099395317538511470598),(922,2596457949339663019897467078934560),(923,3318091),(924,220457719136328),(925,222656742391880),(926,224306009833544),(927,3318099),(929,25390246441294180282368039),(930,7896143322233626288267),(931,3187019),(932,37782990583552575351013408),(933,36574286196931022201487422),(934,2332704912893443004169322554933273),(935,3383639),(937,2596433184796295188168745448374294),(938,3514711),(940,3383643),(941,75264524470952838343073969),(942,3514715),(944,9150666051479267508390),(945,76171477306276165937881288),(950,23021215547904729335278318739182932846285295173664),(951,76171477306276165937889480),(953,12765583798204147130397),(954,29319808829428677921341469),(956,1035945571569983622),(957,3449191),(958,3481959),(960,33853797224871843798024232),(962,111526358554691710335696904),(966,9150688575523980214422),(967,38689426680315922522431502),(968,14698127502),(969,38689684934735703973380122),(970,100615448510598),(971,12282159242),(972,3449203),(974,15101296785),(976,837771247530205330),(979,1523775),(980,824256598411174023),(984,792320313167227029267520159773),(985,1035943925054292115),(987,9298280542513306992820),(988,1445725856512852030),(990,13624287371),(993,3383667),(994,1103500120501665942),(995,1891582219622531134),(996,316949224343168704206558650393),(998,119860727742662),(1001,5030631862445970800566977033601070),(1005,9298280542513239957673),(1010,309521584070648511599563440190),(1015,864786796167815192),(1016,1116998270905163831),(1019,123155503587415),(1028,6420169582762187407393),(1038,7626810005901326202649757012918300),(1041,138554639982734),(1042,105565599940671),(1048,106115154436265),(1051,37783396483989687744757812),(1057,2596457946921626782605488307961888),(1113,864786795631353905),(1114,14832836817),(1115,69521278372137046104948870),(1116,131956831797359),(1117,9150621011629736509529),(1118,316945898985377406598542393376),(1119,9150666047626010296409),(1120,3449209),(1121,3088705),(1122,2596448045819606860651415803920416),(1123,443211248450728961655387136022),(1125,119311441690777),(1126,105565331505215),(1127,1085494518957400233),(1128,2454451367624149564049094705676313),(1129,299616551934922587820161171488),(1130,13872496542763753201752),(1131,1860057022230937662),(1132,3088695),(1133,38689684934735703973445658),(1134,316949224343240765649289986104),(1135,316945899096188491924547026976),(1136,316945899096188489724986900512),(1137,299615645461891774238419107865),(1138,2892091),(1139,8855473062466563088465),(1140,9187451438390478045365),(1142,9150666051479267770566),(1143,9187564044322335940742),(1144,119311240405195),(1145,119311240315022),(1146,21270102383928393957570216545164329007),(1147,747749032988717620942231429162),(1148,299616552525258935523852427281),(1149,11806425149669892284448),(1150,316941969865886788397945847837),(1151,1927611016641495102),(1152,1135039612819472588),(1153,105565600006207),(1155,560805447551327495981420038560181316354080),(1156,896295497529737232),(1157,118209782169742),(1158,11437526296992653131814),(1159,136355079839911),(1160,132504910086283),(1162,1135043461982658745),(1163,132506722082992),(1164,118211527385238),(1165,9187564034979037544632),(1166,1121502422705234089),(1167,127008022642830),(1168,1918668573440794230794),(1169,299614738546193165876399161376),(1170,14429905038),(1171,123709018415257),(1172,3121505),(1173,16175079640),(1174,14429659278),(1175,14429667481),(1176,1433754),(1177,9150634525731381903510),(1178,96720596293068917616107552),(1179,3514721),(1180,2892097),(1181,240188780772685950386870550557),(1182,132504104657065),(1183,132506252411081),(1184,316945898985363888102206423078),(1185,139104395731097),(1186,96718677800160054565314592),(1187,2596388618048186549767876863672352),(1188,2842939),(1190,86322065850502),(1191,10537361542),(1192,9298010295745849467036),(1193,9298028310144627409052),(1194,299616552193190518950048956448),(1195,3099395317540793450536),(1196,123709286916300),(1197,16980386008),(1198,127008023118026),(1199,123709890978001),(1200,16980385945),(1201,139103322218696),(1202,106115288629401),(1204,378344155174731786),(1205,3481903),(1207,15101231313),(1208,15101296793),(1209,120406926311558),(1210,14698111110),(1211,2629943),(1212,2810167),(1213,3449175),(1214,316950432973840415854866948125),(1215,1040432130981970062),(1217,139101174358189),(1218,2892119),(1219,3416445),(1220,1121530462063755417),(1221,1121515067424571569),(1222,9150593972441799458873),(1223,1121496924475826326),(1224,869293696008708268),(1225,1013431426891743432),(1226,1261707),(1227,106114953126063),(1228,11812593834),(1229,102814740267142),(1230,102814136254598),(1231,12550627462),(1232,11745312907),(1233,10537345171),(1234,12550611091),(1235,7084238850922750935098),(1236,106115557187752),(1237,96217603424395),(1238,8486511180284925698087),(1239,11745312918),(1240,1085473625686343855),(1241,18136064257745605194104854),(1242,1013428676367556761),(1243,94018647244934),(1244,842273747645841542),(1245,14698602643),(1246,1139543211977187537),(1247,3416411),(1248,2842967),(1249,138555109933185),(1250,1139547611231748312),(1251,15101173935),(1252,132504104575133),(1253,139104395731117),(1254,1139543209829367976),(1255,12765849513881301041211),(1256,1117020814652604591),(1258,1013426478351188166),(1259,316941969755201819257287737366),(1260,15101173958),(1261,9187573055923462799573),(1262,1134992872366907451),(1263,8486340029205837258813),(1264,138548934615101),(1265,1085491216999882918),(1266,108203325476542386792874022),(1267,972895731307430035),(1268,118211795427475),(1269,9150670557827942449320),(1270,16107036775),(1271,102816686727315),(1272,842274297670213779),(1273,132505715417264),(1274,3481969),(1275,16107552879),(1276,1135030266030686301),(1277,127007552815239),(1278,1116994424628682904),(1279,96718788228417968880746513),(1280,1835103),(1281,981896332485705866),(1282,1135039612819210412),(1284,76171477306276163790143656),(1285,7084382987553988771984),(1286,9799065738),(1287,309520072064607570598071566368),(1288,8486484158686758821927),(1289,1116998273120706712),(1290,3039543),(1291,1196175),(1292,9298010295746184970396),(1293,316949224121852815167011143736),(1294,118207634555014),(1295,14429642890),(1296,599232499111764944048062873734),(1297,14429937839),(1298,101716906614956),(1299,968375087236792473),(1300,1918659564040838266886),(1301,113643749955256794804297784),(1302,102264178425872),(1303,3121467),(1304,3416435),(1305,1171502),(1306,114359343890567),(1307,38386042693122816755359914631568482326),(1308,8486488679882062651526),(1309,837765749099577482),(1310,83568722632727),(1311,100615851163782),(1312,7895909108658951888924),(1314,14429921343),(1315,16174973137),(1316,85222285721734),(1317,1228935),(1318,792320315233275877971072516128),(1319,13023977843318680387640),(1320,113643491664804369251631160),(1321,118210855846026),(1322,103915594293390),(1323,338961285132173862973469077097790801674272),(1324,11585073225236054728730),(1325,1135044011469701289),(1326,132506252443793),(1327,132506722107501),(1328,15101288664),(1329,132506252443864),(1331,1080959577744744497),(1333,279807697806815998351568658464),(1334,11208441991),(1335,1013428127752880278),(1336,123709488177302),(1337,111829918476942290041921591),(1338,127008023068814),(1339,1013431426891849928),(1340,11476779147),(1341,121510599164104),(1342,13960298671),(1343,9150670557827942711496),(1344,123709622509772),(1345,118211594076295),(1346,136904298930380),(1347,8154433776310325674119),(1348,623997044361407791259610415304),(1349,123709890977992),(1350,113643749955257344492765209),(1351,9187577558973267247304),(1352,1121515066820534441),(1353,13557612719),(1354,132506252296390),(1355,1035929630799093894),(1356,8486326530506415587462),(1357,123709890912465),(1358,12953493680),(1359,1080970025589129360),(1361,17833685210871661313736710),(1362,136355885326525),(1363,123709555384531),(1364,9150454358654328406168),(1365,10335953035),(1366,15101264077),(1368,14630510679),(1369,10403078286),(1370,1204366),(1371,9187577558973266985127),(1372,12953518253),(1373,15101296841),(1374,1228939),(1375,136905573990569),(1376,118211594494102),(1378,101167351947407),(1379,123708816728209),(1380,309521584070634995852476137528),(1381,316945898985499019732876509210),(1382,37782990583552574948458558),(1383,1085489020795486384),(1384,1121520016703504534),(1385,1135039612819579088),(1386,73752592532275843088703636),(1387,15643401986588910796859),(1388,4422025854443508140785462346973216),(1389,1121528813870252208),(1390,101716906614955),(1391,123709622419609),(1392,132505110650929),(1393,62480206769714182103696266515259326489),(1395,127008023134358),(1396,13959913611),(1397,8892380097151891718286),(1398,342314804574240774),(1399,86321730297995),(1400,12654745688531666354198),(1401,1035925232752582790),(1402,139101174431901),(1403,1873567821113049150),(1404,2596457947526274290473322548559901),(1405,316941969902780279295553617942),(1406,55919313100224310939861132),(1407,9187577559523492823249),(1408,38689684934735153613586458),(1409,316945898985363892500789870614),(1410,139104932995265),(1411,13960298631),(1413,1035945575999684808),(1414,75264635363109005894017224),(1415,8486331036855090659496),(1416,130307229155533),(1417,37481017459623294560436276),(1419,950360688727310483),(1420,1121523315976634537),(1421,1044962122311065769),(1422,127008761045127),(1423,1121530463808970968),(1424,5111783787408652625982233968566452),(1425,940909693458982192140555878460),(1426,272376128562189969157289017373),(1427,9799082127),(1428,1121530461929537689),(1429,15101239504),(1430,127008090284242),(1431,1121528814205984976),(1432,1121528813467541680),(1433,96718234826095207838384153),(1434,1121530462130938039),(1435,119861331779735),(1436,459421589025406982),(1437,11437499272096421175318),(1438,2596448042192239105997169574150176),(1439,4888645085047202400040100240490528),(1440,1085473625149415592),(1441,127000640020519),(1442,981886983818403975),(1443,133603012305043),(1444,9298280541963484373200),(1445,118209782145162),(1446,828762948696940713),(1447,1094492920239800467),(1448,132506989699153),(1449,9187573055923462873297),(1450,130870942632534542473691168),(1451,13577348635934797389872),(1452,1121502422503948460),(1453,136902151184556),(1454,8486466158589485056139),(1455,69521278372141998068555976),(1456,8486484176286864998600),(1457,1121529362753708233),(1458,792729753094414482),(1460,73148055835457595490033799),(1462,1499271),(1463,10067517575),(1464,73148498557339006703952046),(1466,106115557032093),(1467,8855306451275415355536),(1468,12215238719),(1469,132504104689837),(1470,118761684885527),(1471,12953550897),(1472,118211594076231),(1474,118211594018951),(1475,132506990542953),(1476,1040450275608019079),(1477,103915929870504),(1478,127008760471591),(1479,118761685926041),(1480,139103053611165),(1481,96718530118121073832067097),(1482,86322065784966),(1483,8929206035155875692742),(1484,1085494518957547718),(1485,1085494518957662409),(1486,132504104698001),(1487,132506990485703),(1488,132506990485680),(1489,106114953126033),(1491,116008611299462),(1493,111225898279992691584794671),(1494,124524082079557739037982752),(1495,101167351947411),(1497,37782990570027480871469088),(1498,132506252443863),(1499,1089990971021205705),(1500,132504104665233),(1501,41210936217145907191265543005888004152),(1502,118761685827719),(1503,1121502422705299632),(1504,8560329705972183711912),(1505,8929061901822569136274),(1506,1089998115900416135),(1507,1121528812594897041),(1508,136903762043084),(1509,136904701657289),(1510,136902151110809),(1511,76171514204273961841959128),(1512,9298280542513911234761),(1513,792320315380849830561017430048),(1514,11806479192865622065184),(1515,1139547610493149365),(1516,842273746773524627),(1517,13208918155969268596774),(1518,1121529912375042229),(1519,76171514204262965718819000),(1520,1139547611365474472),(1521,11745247375),(1522,132502963167313),(1523,14698340499),(1524,8892393620597372199057),(1525,96718677547955175890878481),(1526,1135039612752437449),(1527,337599989490859272617541859650042361012272),(1528,127008022913158),(1529,1261713),(1530,7969961814929763066010),(1531,1080992019110232241),(1532,127558852821207),(1533,1035947225669828810),(1534,1139547611365736648),(1535,6936754980772325261457),(1536,103916131229846),(1537,1121523865061097589),(1538,1089990971088363721),(1539,114362766680203),(1541,139101174472872),(1542,1842034374364004401),(1543,767558189680284468151704805398),(1544,136902151209143),(1545,121510599155912),(1546,127006881923177),(1547,2596420804489207969647326115782685),(1548,972895731106373779),(1549,1094493471136735379),(1550,1135039612819472587),(1551,1121528813870309581),(1552,73753441132041179422449815),(1553,1135044011469996236),(1554,1094493471136465043),(1555,1085495067505270953),(1556,1117015867454570701),(1557,127008022642827),(1558,1622155),(1559,119861197480086),(1560,130305081344173),(1561,972892429752672403),(1562,121510196502728),(1563,139101174177937),(1564,1121530463137759433),(1565,1121528813870399703),(1566,7379494858986439647366),(1567,127558852329607),(1568,1089990971155439762),(1569,1040450275607920774),(1570,127008022683795),(1571,9150666051479267909830),(1572,123709823852759),(1573,1139543212782157992),(1574,1085463729074946190),(1575,29231460159023548689580239514122057975550246649885),(1576,174244678729141401487026520546489647169568),(1577,14429913271),(1578,12618090910408166268950),(1580,14631510217),(1581,12282183827),(1583,139101174423733),(1584,1139547609419415733),(1585,1121520016770400409),(1586,139104932864208),(1587,1139543210835968173),(1588,8892375600151817486536),(1589,1121528813870399686),(1590,136904298930385),(1591,1121523865061171369),(1592,1139543211977171160),(1593,9187582063123053093072),(1594,36574175430877293685628960),(1595,76171514204269013099806900),(1596,1035928531287474323),(1597,12282175630),(1598,599232500218713710257996415126),(1599,11745337497),(1600,80274080784518),(1601,1747432393037717551),(1602,123709890822301),(1603,1819489987075645487),(1604,120406792102030),(1605,111063963394187),(1606,981904030141407378),(1607,8486322025257252274310),(1608,1044962122311000233),(1609,13960265903),(1610,106114684625049),(1611,131951059410991),(1613,139101174407321),(1614,869289297358069913),(1615,869293695404581009),(1616,106115221594269),(1617,299615645461891771489036132384),(1618,1049465169229701254),(1619,1085497266528559277),(1620,66498447057536491931697290),(1621,127007821758663),(1622,85221950218374),(1623,972895730300936330),(1624,9150670557827942441133),(1626,12282183833),(1627,69520097636387947350704262),(1628,981893582163132554),(1629,130304208887976),(1630,837765749099683982),(1631,411079377383096146286012089915352784453638),(1632,1040432681274695830),(1633,8080619775119255486618),(1634,123709488234700),(1635,8523413684433464967302),(1636,14429569159),(1637,118211795402887),(1638,8265082650124920168495),(1639,14429937811),(1640,127008761372838),(1641,14698004619),(1642,8523413693779313803398),(1643,1878064824006098994),(1644,10335936647),(1645,11437499272096421175334),(1646,127558852731046),(1647,72544293802866782663671952),(1648,599232499111764944048062873743),(1649,127008760782983),(1650,113643749973274493660758072),(1651,119860056416394),(1652,91280319343272200707031054),(1653,963870386017198219),(1654,101167352037514),(1655,12550643862),(1656,1121528813870399654),(1657,15101264029),(1658,15503851655),(1659,1013429227130282184),(1660,981896882241519754),(1661,136904298954969),(1662,16711909471),(1663,121510666264714),(1664,1859699),(1665,126447528566823),(1666,1035947225669755014),(1667,100616455241875),(1668,1121528814205796553),(1670,11745304711),(1671,14698094739),(1672,1008925627905581208),(1674,2596448045819348736855267885908000),(1676,11745280145),(1677,102266997956777),(1678,127008760193063),(1679,11677474879),(1680,995415378779332754),(1681,12282282131),(1682,9335169526511208620205),(1684,1134992874514653275),(1685,9150593986187641815192),(1686,8043618171440365453455),(1687,8265123232005697019962),(1688,1008891537675518010),(1689,14429692051),(1690,1013422628717961364),(1691,842269348727054478),(1692,12885418039),(1693,837766299459616934),(1694,1139516820946280621),(1695,9187519004480523149459),(1696,968389932053233811),(1697,1139516820879147176),(1698,12885418031),(1699,1121502422503882920),(1702,1135026963334570077),(1703,133049296560245),(1706,9298172442927037055132),(1707,6789199049178161004692),(1708,12550520971),(1709,12550520966),(1710,6862873421734660751393),(1711,136905372827849),(1712,1121523865061171383),(1713,1135030815786868892),(1714,111225640025577860217970735),(1715,1121528814205984944),(1717,9335174027362191507637),(1718,73450729872625577051357231),(1719,1103505618395398300),(1720,131957033476281),(1721,1121523315976298665),(1722,123708615549073),(1723,995415378376614086),(1724,69521389070624137638641798),(1725,9335151509361906786461),(1726,33249039131126704749543449),(1727,10268844167),(1729,118761685573767),(1731,106115422937264),(1732,136904298659993),(1733,74962256293718160435437736),(1734,123159664853081),(1735,41874454682641026013584121483919360029),(1736,8929061902373466046630),(1740,11208343687),(1741,111612913877163),(1742,74960522106096258035064984),(1743,128106460790951),(1744,9334921796642242134184),(1745,1067455378080784550),(1746,53198934853679317580349574),(1749,101717107859598),(1750,74055635513298410416554126),(1753,599232499111769452597506064552),(1754,1040455772763635855),(1755,101167351849095),(1756,12282208403),(1757,75264635363083714307678375),(1759,133602945056915),(1760,69521278372123851965415558),(1761,8486466138244425801862),(1762,75264635363083714307678358),(1763,7084252339176946802713),(1764,792729752087707787),(1765,106114684657835),(1767,12349530259),(1768,120408268488838),(1769,10537255051),(1770,9150598488137800417432),(1771,11745280146),(1772,85222218678406),(1773,10067525766),(1776,9298249016208954138736),(1779,101167352111242),(1781,1121523863249158325),(1783,114852565094406981989916701),(1785,136354877808745),(1786,113648177709826065356980280),(1787,100615649910926),(1788,14698274955),(1789,1121523863517593781),(1790,846818694760842776950768074774),(1791,8929264565456276480169),(1792,1427417853996326543445058974545909031668809757),(1793,279803768429039432424491483185),(1794,995413729243398294),(1795,103367622207080622914215958),(1798,968375087236792467),(1801,15435948079),(1802,75264524642109965081100456),(1803,792320314938127972792055226400),(1804,136905372475561),(1805,136349643186265),(1806,85768417288283),(1807,6862981525173181931655),(1808,702645114417979425),(1809,93694038682141518159069203),(1810,1121502422369714342),(1813,11807051219837286547504),(1814,1013431426757140633),(1815,106115489980561),(1816,139101174341777),(1817,37782510950181812616658984),(1818,6863017558368784269427),(1819,1842038771873669164),(1820,12550643857),(1821,11745312913),(1822,96768768688267),(1823,10537279627),(1824,86321461862534),(1825,120410483048587),(1826,1121530463808970936),(1827,1085491219818741936),(1828,76171514199765414411894955),(1829,15101264017),(1830,1013428677441200273),(1831,123709823328401),(1832,1121528813870391472),(1833,1121529912375124149),(1834,50478224155869445255217178),(1835,123709555376273),(1836,1085473625216540847),(1839,136905372737756),(1840,11843327642267988451354),(1841,2596420805395976121337891369779229),(1842,123709823778905),(1843,8892344072755134079121),(1844,136904298946768),(1845,108211921663784335138676774),(1846,2176963526717933445159),(1847,1013431426891849881),(1849,1121502422705209512),(1851,10067525770),(1852,1121528813467566281),(1853,136904298856605),(1854,26106183779),(1855,1139547611366039761),(1856,132506722246832),(1857,139103322177736),(1858,623997044361407791257462661287),(1859,1040455771153162409),(1861,103916131229862),(1862,37783101250491923128770592),(1863,73146875104243433854066857),(1864,136904298954956),(1866,16108011631),(1867,5111707020009847434730526491525152),(1868,13651113095329869389874),(1870,114362766442567),(1871,1121528814004240556),(1873,136343804387383),(1874,1080987064529297504),(1875,6715299469142836846608),(1876,1139547609419391129),(1877,70126220951324129169359015),(1878,9150404794861318774800),(1879,9298140877039728304144),(1880,53174231592875126823705870541974265888),(1881,85766269542459),(1882,79169199677487),(1883,9039994594235728462039),(1884,3568530323273273278275974938840425835614437390),(1885,1121528813870317752),(1886,1121498023584923801),(1887,2596420805395976121336242303664154),(1889,146093549247474161932293980166),(1890,316947410733078338533331492890),(1891,702640713217089569),(1892,1121529912375025817),(1893,131945757810735),(1894,113643491624268673533354039),(1895,8006828266634064593036),(1896,1135039612819316912),(1897,138553095626845),(1898,9187573055923462537397),(1899,7084252339178893434944),(1900,9335174030110903369933),(1903,139104395731064),(1904,106111194562672),(1905,106111530041441),(1906,1085473625149341853),(1907,79171347030045),(1908,138554572284001),(1909,106115422879897),(1910,101167352037529),(1911,1080963428250927248),(1912,132506990518448),(1916,8855301930079440609313),(1917,16107036719),(1918,9150422813660022513722),(1919,1139547609419407541),(1922,9298275989428407902297),(1923,69520208325863988654358696),(1925,9298122867041077305433),(1926,136902151053457),(1928,1085473625350668445),(1930,8855139800492855271457),(1931,106115422945448),(1932,8929075414271926919334),(1933,56826155056903920744022156),(1936,1085495066498629805),(1939,9150666051479267893398),(1940,62870636653077122505597064),(1941,127008090284182),(1944,1040450825364340878),(1945,9298244507665215881385),(1946,1135039612752240809),(1947,869298643206906009),(1949,8855504605810728960144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2526287,get4 s2526287 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2526287 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26c407c835305c5 0x3be33e882d04ae 0x15c207ccc530035 0x358c0048aad150e) (w 0x6c40a1813f0972 0x31e40838a4502ca 0x222c00d82d113ee 0x3e445182f10062)) (q (w 0x14dc5db839081f3 0x2ab42ba85710a86 0x38406f8d34842b 0x135c0c681f90722) (w 0xbac178821509a2 0x3e4445834b0702 0x37e00d882d0062 0x361a070cd4f0cb9))) (q (q (w 0x8fc3f040df81be 0x19f406f40f9912e 0x7e6049816881bf 0x37c00d8215820e) (w 0xe140de8f1681bf 0x37c17980fb059a 0x6f46d940df8036 0x624783423f9b22)) (q (w 0x8fe1c28381047e 0x16842fe841b1c85 0x3a5446b8789112a 0x68c11180090d02) (w 0x9fc44f81071786 0x37c4cb82310036 0x88e08382ca8347 0x6c3d3823f0346)))) (q (q (q (w 0x16320d1c8a301be 0x63c16280cf1702 0x88c14f8d91051e 0x1e9c3e3877b0b42) (w 0x228c44a889f1d2a 0x68c00d80df06fe 0x235c3d180e08347 0x1e9c2d088a51d2a)) (q (w 0x227c0d182d101be 0x1e9a070c8a3112a 0x151c1ad41a381be 0x15d42b981ff1502) (w 0x8c45d5841b0702 0x35b211fc0311116 0xe140ff823f0312 0x235c3c485a10702))) (q (q (w 0x10a4757423f9d2a 0x265c140822284ff 0x68c11f882d070a 0x225407080df0036) (w 0x15d444541a3913e 0xd1c2fe84b90836 0x225446b87890b42 0x265c4168a450062)) (q (w 0xbac1688e950036 0x12c2111c1a30462 0x9b4315423f9842 0x155440c845b0a12) (w 0xe0c556857106a6 0x222c316867b1102 0x1e8c25c84cf0cba 0x1bbc46b83470da6))))) (q (q (q (q (w 0x21443ff818d0056 0x37c2bd8e950036 0xbcc17582d101c2 0x168411181a305e2) (w 0x155422d823e86b7 0xe0c556857106a6 0x1974449862d0cf6 0xd1c3d184b91e0a)) (q (w 0x21640c6802b11ae 0x3a5400d85a106b6 0xb4407080df0af6 0x68c17882f305d6) (w 0x228c44f88950446 0x133c214895481bf 0x21343eb862f0b42 0x38642a884f0fe6))) (q (q (w 0xe8a0d1c1891d1d 0x2fe46688f270382 0x6c06f857d0447 0xbce5e28bf0847f) (w 0x13c00282f71709 0x164c48a862a85ef 0x348c60d8289096e 0x13c17b800908d2)) (q (w 0xbde083816502d2 0x6c11f867d18a6 0x25340b2435b81be 0x166416743a39b72) (w 0x2e240d483ab1ae2 0x4bc0b48009170a 0x41c6298db902ca 0xd6c11f80df0036)))) (q (q (q (w 0xbc4128832681bf 0x8fe2d680de8353 0x37ba1adc01b16e2 0x15f419244218a3e) (w 0x399c2ba432585e6 0x14cc2d8839088ab 0xc941ad452d8a62 0x19ec69643258036)) (q (w 0x41c0b2816918f2 0xc9406f867d127a 0x37c49e8f110036 0xbac77282f686b7) (w 0xd6c33e8f3518a6 0xbde06f801b064a 0x9da0d1c2f10345 0x8fc0d189eb1862))) (q (q (w 0x37c17b8257041a 0x116c3e2862a847f 0x24cc30689190722 0x17546d182c3057e) (w 0x15ec17182f11962 0x6c11f867d01de 0x37c17b8257041a 0xbac6e5818c8037)) (q (w 0x69411481a9064e 0x37c17b82570036 0x17a06fc6790037 0x37e06f882d16e2) (w 0x15ca077cb4d161d 0x19d406f41a992c6 0x9ac42b40df8036 0x9de1288384847f)))))) (q (q (q (q (q (w 0x260c62f88310319 0xe4c0c789e4857f 0xb8e0c78a3a8587 0x37e00d82bf01bd) (w 0x17a15fcc5f1399 0x19e406f882d05e6 0x17e00d86750036 0x19e42be81a31b15)) (q (w 0x6c06f805f0cea 0x19d419082be80bf 0x6e06f805f0036 0x59a02fc5291c01) (w 0x38442940df92ea 0x2152070c85710b2 0x2164429884f0fca 0xafe0ce82a08347))) (q (q (w 0x3392179c2891c19 0x22fc3d188030b42 0x235c26788bb1e0a 0x18943ec42f78362) (w 0xc861b0886110ca 0xc8441382e70fa5 0xc863f788b90aba 0x21ac433805f101d)) (q (w 0xc8471f8d1f10ca 0x59c03d87d88643 0x4fc190817b02fa 0x8e2190c0090fde) (w 0x8e62ae850b0cfe 0x38fc46f867f1a99 0x21ac3f28866864b 0x8e4192800886b7)))) (q (q (q (w 0x157428583211172 0x5ec3ec42398036 0x32040d882e7064b 0x8e433f8d5b0bde) (w 0x142c00d8321105a 0x8e64f788b90aba 0x21922aac13b18b5 0x200a1adc86106b6)) (q (w 0x200440387fd0fca 0x20940d8835b05ce 0x3f45ec45999172 0xbdc54b801b0642) (w 0x22e42cc823905a2 0x8e62ae850b0036 0xc8600480871ab1 0xb9c3ff45558aaa))) (q (q (w 0x200c31788d48b33 0x1e8c40088070ffa 0x8e62aa82388bab 0x17c4068e3f147d) (w 0x2164429885501c2 0x8e42ae850b0056 0x235c17385d480bf 0x3862ae850b05ee)) (q (w 0x142c02f835b1d2a 0x1fca02fc01b0aba 0x1ff217bc84702fa 0xd6c0be80e10bba) (w 0x17c77c82f70056 0x1574285801b0472 0x212a070c67d00bf 0xd9428d82398cf6))))) (q (q (q (q (w 0x213c3f982e70b42 0xac423885910a6 0x2e4a1b2c01b0aba 0x38fc4fc45d58666) (w 0x105a2f7c55d11be 0x22312c085116e 0x9fc2f7863598b6 0xd9449188df0cf6)) (q (w 0x142c02f8e9501c2 0x1754400476b8aba 0x175643288ab10a6 0x27e413f85ef1729) (w 0x1c942ea876b0cf6 0x3a5446b892311be 0x142c00d80e106ca 0x3a72070c05f0aba))) (q (q (w 0x38c2b184a30836 0x59c0b48d4d00ae 0x1d943aa80891ba6 0x157428588d711fe) (w 0x21cc74a867b06cb 0x373c54b8d228bab 0xac2ea80090bdf 0x38402f867d05ee)) (q (w 0x334c1b245d58036 0x2047104365810e 0x2407e8db902d2 0xbdc01585d506ca) (w 0x38474a867d10e6 0x2a6202fc01b00be 0x376a070c2850202 0x85402f85ef020e)))) (q (q (q (w 0x4fc0b2405f80be 0xd9607a8dd6842b 0x17564f88a9717b1 0x3d42ea82150011) (w 0x26941b2421580be 0x17e210ac21500be 0x107432c82e50806 0x29ac48388fb052a)) (q (w 0x289c1688df48bab 0x1134450861904da 0x353c43980fb0962 0x235c3d184bf0972) (w 0xe8a136caf71462 0x8f4592881d01ea 0xc740928cb48747 0x14842d181d10cb3))) (q (q (w 0xccc346865b0a4a 0xe8c45588971bc2 0x68c1ad81b105c2 0x1ed43d1882d00be) (w 0x22e437786d311ae 0xe8e10a801b104a 0x235c3c487250ba9 0x175611e84cb098e)) (q (w 0x12fc43980fb18f9 0x85402f83a30972 0x2fbc25c8bf48747 0x5fc12388f9075e) (w 0x18bc07a8d190fae 0x2164429884f10aa 0x157401581d9108e 0x18bc2f9868a875f))))))) (q (q (q (q (q (q (w 0x227444c83331766 0x303419788bc8ed7 0x11ec39d873d030a 0x1074211876b0e96) (w 0x237c3da82e505c2 0x1dae46b81b11246 0x5dc40e8db906c9 0x3a5446b876b0f46)) (q (w 0xe8c1d7835b0346 0x1dae00d805f042a 0x1a2c2d181f10cb1 0xb8429285210cb6) (w 0x43c3d187b50da6 0x225c46b86ef0362 0x22ac19988a71bc2 0x1dac74a801b06b6))) (q (q (w 0x8541d183af0346 0x2f0a0d1c01b00be 0x22720d8c2cf019e 0x1f1c3bd89e504da) (w 0x6c40c784b50726 0x21cc07d84b90962 0x17c1d78e95097e 0xe8c10a801b0346)) (q (w 0x91c07241a3913e 0x2d1c1b240e58fae 0x213a136c82503b2 0x1db474686871aca) (w 0x235c53588df0f12 0xd6e00d88630c22 0x2d5c2fe842308a1 0x235c3c485a10e96)))) (q (q (q (w 0x1f842f78e408747 0x20c63d43af902e 0xb941d187eb08a3 0x5fc1d783a3868e) (w 0x218c11e835b02ee 0x9b445c882d0036 0x85402f81a30036 0x8e63a4823886b7)) (q (w 0x914120894512ad 0x1c9429285210846 0x235c46f89231766 0xdc41d142398472) (w 0x34621d1c17f068e 0x5fc1d187e101ea 0xe8c11c876c8747 0x18441ad8e9510c6))) (q (q (w 0x17c10a81a304da 0x1af211cc89f0036 0x13f436181970252 0x1df43ae85f713ca) (w 0xec28d88ff13ea 0x2442e85a115ae 0x4a6430886b108e 0x5dc0bf88f5075d)) (q (w 0x17540cbc23d0ac2 0x131c45c882d0252 0xe4c2268c1b0996 0x3ec2588465096a) (w 0x12e425f88730f4e 0x17c10a81a30472 0x21cc60d83650036 0x68c11c84b9097e))))) (q (q (q (q (w 0x19e402fc89f00be 0x8bc1268d9a8253 0xe4c471818f045a 0x20420d8c9314fa) (w 0x1fcc1738bbb11a2 0x3920d1c02b109e 0x15740d180f51a32 0xac0948847104a)) (q (w 0x91c5f740e58036 0x3d45fa8d190fae 0x12e477e823f03b2 0x20320d1c02b0aba) (w 0x5dc65a8365025a 0x211c0d180e505ee 0xac00d8129104a 0xd842aa882e81cb))) (q (q (w 0xac072886510a6 0x166465140e58036 0x41c2858863112a 0x3d4416855d0036) (w 0xb9417084028347 0x241c47d8d65083a 0x235c53587250f12 0x68c05a41d9847a)) (q (w 0x32d455587ce8347 0x8e619287f4842b 0x852126ccb51556 0x68c431817f02fa) (w 0x18c43a541a38036 0x108c0ec84c70532 0x18d20ecc23d11ea 0x12c443941a38346)))) (q (q (q (w 0x1fd210ac4b9097e 0x5a440780f502e2 0x2252136c04f025e 0x20b445c868303b2) (w 0x6c02f80e510c6 0x4bc07a87ec83b3 0xa660be817702d2 0x13c00d886303b2)) (q (w 0x65c41643258346 0x86c36a831a832f 0xdb438186d3145a 0x8f41a386ef05a2) (w 0x205a1adc07702fe 0x5a41ad8009025a 0xc945248177024a 0x76441688b9032e))) (q (q (w 0x39409481a310c6 0x324a094c89f0036 0x1d5420d84a30726 0x21cc74a88ff1246) (w 0x242c07180f50a16 0x3942ae808702d6 0x2c9440b41978252 0x8ac0c7823113ca)) (q (w 0x105c02c8393045e 0x1574697808b082a 0x106c46f87c70ef6 0x7dc5ab41a39246) (w 0x1cf460686c9117a 0x1d2c17282e108f6 0x76646b8789068e 0x68e00d81a310c5)))))) (q (q (q (q (q (w 0x68c25f892510e5 0x13c09f812f0282 0x107421181d88347 0x68a0ecc92311be) (w 0x3a540cb812901ca 0x9042118c4e832f 0x22f449188df0e4a 0xb8c4f241a391ae)) (q (w 0x1f6404284170726 0x1d9449185530836 0xb8e3e3877b11ae 0x85425a82c30361) (w 0x21cc161c1011836 0x2417184b9097e 0x22171c7c70ef6 0x12e425f88730586))) (q (q (w 0x1f1c3bd82e303b2 0x128c07189ae83b3 0x239c04284170726 0x23fc49187550836) (w 0x4044d742c390e6 0x2ffc3f042c38586 0x63440b82470656 0xbb43b9837906ea)) (q (w 0x21fc392875d05a2 0x235c47f819d1c1a 0x113406180cf08ce 0x3ec60d82150362) (w 0x12e425f88bb10e6 0x2184004884f0586 0x157400d867903b2 0x65c09480e500be)))) (q (q (q (w 0x1cbc46085ea80bf 0x2cf207dc7710ed2 0x3ec2b485ed0bd2 0x17e74a805e81f7) (w 0x1bd20d8ced710b9 0x762161c05f032e 0x189447341d98bba 0x85474a89230836)) (q (w 0x17c00480cd018a 0x4a40cb82c303b2 0x68a171c01b01ca 0x277c74a8b25048a) (w 0x8541718137102e 0x17c00480cd018a 0x65c0ec884f10c2 0xb0c00d80e50252))) (q (q (w 0x3ee07d8c508347 0x21840d18e0d05a2 0x334161821503b2 0x6c00480cb018a) (w 0x17c0cb812901ca 0x316c4d0800880bf 0x5f43f640e58252 0xd94136812f02ee)) (q (w 0x1e5c0fc4197800e 0x17c07281970347 0x228c44f801b0252 0x18ac33a891480bf) (w 0xd843dc89fe81cb 0x65e02c8c068253 0xafa0ecc9950c69 0x117400441f984a6))))) (q (q (q (q (w 0xe2c1fb8a7e842b 0x2a3215fc7cd081e 0x18bc39a42c385ce 0xbb60678b1685c7) (w 0x762192ca47081d 0xd6e0ec813f0dea 0x203a1b2c10710e5 0x2b621d1c86b0a52)) (q (w 0x8c45b243af86b6 0x214440c882d0eea 0x218c1d788811c26 0x76400d814500aa) (w 0xd6e0ec894d06b6 0x12fc43981071bb1 0x2a621adc1d906b6 0x31406580070346))) (q (q (w 0x7620d1c1d906b6 0x76409e81a312e6 0x13c35f41a38346 0x39470641d980ae) (w 0x5fc0be87ce86b7 0x93407a8aab075f 0x93662d81650012 0x9b6027829904d9)) (q (w 0x1e5c00480cb1531 0x68a14cc01b04da 0xa64126c01b049a 0x5d43ec42998346) (w 0x204201cec7101e 0x24062812d02d2 0x68c00d824d04da 0x21ca0d1c8a30532)))) (q (q (q (w 0xf6c542424d9562 0x332c2378a8284db 0x145b44299800a 0x1a946c7880c88cb) (w 0x244ba89948a4b 0x283a2cccb6d0aab 0x103a292c52513ba 0x134425585a392de)) (q (w 0x12b42d145d59402 0x1b3a2d1ca0108b6 0x1a9434e85a105ce 0x116c53745dd8d42) (w 0x29ba2f4c42b12de 0x14922f5ca711a82 0x3012292c6a505ce 0x22451c45f789ae))) (q (q (w 0x18965b68be70012 0x1894083897502c9 0x17ba312c24d16da 0x245b681690126) (w 0x2af4312810716da 0x3ca2312c625020e 0x14d4296463584be 0x19662b98a008a5b)) (q (w 0x18942838cab081d 0x196450085310a66 0x1a544804659849a 0x2d2c5a7469d8802) (w 0x23b2350c57d0012 0x135c60986a1176a 0x105c0298c4309b2 0x2db4500895d074a)))))))) (q (q (q (q (q (q (q (w 0x32b232cc6590c4a 0x2db45f846a1819a 0x102c06f46a58c4a 0x2db41c884e311da) (w 0x10ac2188625086e 0x189650086590afa 0x15c2367ce871bfd 0x10c44c98a010c4a)) (q (w 0x93450086590856 0x1a9633d86258d4a 0x280443981070bd1 0x1a9455886250cb2) (w 0x196638c8a588c4b 0x1ffa352c12514b1 0x5cc3e746d585be 0x1c660828b6e8deb))) (q (q (w 0x243239ac5751401 0x2a2c2b6474b84e2 0x5bc0bc87d08ed7 0x18ac31685250edb) (w 0x20c04481450196 0x1054253857b02ca 0x2754642895d0baa 0x1ffc59585151826)) (q (w 0x19f4500857509b6 0x2a941c04525914a 0x514065862b01ca 0x129c2bd81650112) (w 0x27544ae85d5082a 0x2cac39a8c851826 0x1494431867d1402 0x15cc50089631146)))) (q (q (q (w 0x333c00440e59402 0x2c1c0448681094f 0x15d42b98c13082a 0x2802072c0e51402) (w 0x3092072c0e50352 0x1bd43f641a981fe 0x280407f85ea8a4b 0x3943b58a008bab)) (q (w 0x280453b85728deb 0x39612686f501ca 0x15ca37ac00307c5 0x3960728a011516) (w 0x15d23bac0f31495 0x21cc0728a0109ae 0x91c2ee478b9562 0x2bc10080748bbb))) (q (q (w 0x39c43947a58152 0x1ee63ba80088f57 0x1cd41e28507081d 0x28042b9878b01ca) (w 0xb443168a0e81cb 0x2ef239ac6710cd6 0x6f452d478b874e 0x1f0670a85af0b2e)) (q (w 0x28042ba84d90499 0x39a407247c581ca 0x1772072c7c51402 0x1a6a2eec0e50836) (w 0x30d42d147c595fe 0x10c45968c43157a 0x394500856b0f16 0x18ac19e88c68b47))))) (q (q (q (q (w 0x122c3b687d101c6 0x25bc64285e908fe 0x10e431287d50fd6 0x1f2e0728a010862) (w 0x228c44f85dd1129 0x280421b87cb02f2 0x17762d1857b01ca 0x1f2e23f848b0c55)) (q (w 0x218c33e828b0722 0x6a42d1857b0bba 0x15ac218842b0c4a 0x1a022d1c0e51402) (w 0x12bc20581671336 0x168c4b785d508fe 0x28042b5878b0856 0x2a6c5c745a381ca))) (q (q (w 0x28042b585a30ffe 0x28042b5895b01ca 0x15c450045a381ca 0x177654085708bab) (w 0x17723c5c437113d 0x168c50080e50856 0x256a2d1cab110e6 0x2cb458645dd9502)) (q (w 0x15c426c847f0916 0x39421b843112de 0x122e50085a309b2 0x5a22d1c1df191d) (w 0x9323e9cab50216 0xf0c257424d8916 0x28042b58a8b0a06 0x414541448b81ca)))) (q (q (q (w 0x144c0a085038012 0x12a40b247e59376 0x134447887e50a1e 0x394500848b0baa) (w 0x27f450c448b849a 0x25622eac3850706 0xfec500824d0a62 0x1e2c50043fb81ca)) (q (w 0x1254428478b81ca 0x1b5424588731142 0x19ec072842b15be 0x28042b8824d0cfe) (w 0x228c312883f07f6 0x102c1d480de892b 0x1e8c528889d188e 0xb7c0738b3b0e16))) (q (q (w 0x22bc42c8adf100e 0x12e424a88b1108a 0x19fc2be88730ae2 0x122c12686250cf6) (w 0x280421b842b07f6 0x5a21fdc78b01ca 0x19dc1fd448b81e6 0x257c67e43fb849a)) (q (w 0x39450083fb049a 0x9360e98ec281cb 0x20d21fdc76d0a49 0x1aa445544958fe2) (w 0xe6444345258d62 0x189636a88a28733 0x12d236ac55b10a1 0x22a2011c023003e)))))) (q (q (q (q (q (w 0x6323b6c6a90d56 0x5fc42e41cb8396 0x5fc3f1478b8fba 0x1f9e0158bd28fcb) (w 0x1fbe3ff816f1031 0x200e431817d0ffd 0x632408c2ff1941 0x28da40ecba3192a)) (q (w 0x3945d9482585be 0x1f963f2888a904f 0x1f7a415c643163d 0xebe1d787fb02f2) (w 0x87213cc6d304f1 0x1c0607281950e02 0x58a417c2d11645 0x31c3d048319902))) (q (q (w 0xc1454882828f43 0x2126355889e8507 0x228a292c5251161 0xc0c13b48558d52) (w 0x219e222857484ef 0x21be43186b51145 0x153a401c8031115 0x8f41b9454f8716)) (q (w 0xebc11c885e90e3 0x228c358889e8473 0x21e626b896290ef 0x385a43dc0e51179) (w 0x1db4292488f86c2 0x218c35788a48a4b 0x1f840ca87d48edb 0x225e0c38f328fab)))) (q (q (q (w 0x167244cc4db0ae9 0x224a44dc3ab034e 0x218a453cee91d4a 0x2aa2456c81902ee) (w 0x39456548af953e 0x22f659b82ca9177 0x10862108a2f0a11 0x15a245fc0e51a29)) (q (w 0x3942b2456981ca 0x1c76072871c8acb 0x13f227fc0e509fd 0x39427d44fd81ca) (w 0x159e072856689f7 0x128a2b1c0e50ac5 0x39425244a381ca 0x128607284a0894b))) (q (q (w 0x127a280c0e50a01 0x39446f449f81ca 0x154e0728552918f 0x2c0a464c0e51591) (w 0x39446b48d181ca 0x235e07288dc91ab 0x1f1a377c0e50ddd 0x39457b47c781ca)) (q (w 0x237e07288fe91bb 0x1f22353c0e50d4d 0x39458047c981ca 0x239e072897c91c7) (w 0x295a1aec0e506b9 0x39400948eb81ca 0x238607288e08027 0xd02478c0e5182d))))) (q (q (q (q (w 0x394469434181ca 0x23d60728d7c91a7 0x1b4247cc0e51275 0x39408746d181ca) (w 0x236e07288da821f 0x248a1afc0e506bd 0x39474648fb81ca 0x24160728e6291ff)) (q (w 0x1e3a483c0e51281 0x39475f478f81ca 0x1e4e07287929227 0x31d248ac0e51649) (w 0x394535491981ca 0x24ce0728ec49247 0xd1a018c0e50061 0x39450d434781ca))) (q (q (w 0x25060728af89277 0xb8a00dc0e50035 0x39409442e381ca 0x17e072805e8253) (w 0x251a07dc0e501f5 0x3940d1494581ca 0x2c2c1fb8b5e81cb 0x31ba0d1c4370c16)) (q (w 0xc1463b89478b76 0xc1658281890b76 0x2fea4a5c7550945 0x9b626c843704da) (w 0x63245ec8bd0c55 0x190c512482b9056 0x16e4101866b0ce2 0x33fa4aacb311a12)))) (q (q (q (w 0x25666bc8b0b0006 0x110c4b18a8512a9 0x5924aac5410a8a 0x18ac14587a10196) (w 0x2c7c337847f0af6 0x1db46b78d55166a 0x228433e8e5f12aa 0x397c4aa876d1392)) (q (w 0x394c4a3818d1142 0x228472f89550eda 0x251e49f8e5f1516 0x25545a48c1317f5) (w 0x15ac27484d91142 0x36ca2b5ce5f128e 0x9f613e8b0f053e 0x298a010c021035d))) (q (q (w 0x2cc4728826d1516 0x8a424b822a928f 0x212642488a4892f 0x11924afc3db12b9) (w 0x28c5e64465803e 0x3dc496812116ee 0x1cf2051c30709c2 0x2c62090c4c9099a)) (q (w 0xaa4185473d8afa 0x259e21e8ed88553 0xa1a4b6cb8b0709 0x2f244744973869a) (w 0x25f608089e691d3 0x1e242b383ef0bf5 0x2b9a1f7c41d0eca 0x174c653498188ce))))))) (q (q (q (q (q (q (w 0x266e3238b1e9327 0x2736597820315b5 0x274e39787031d71 0x12fc46f89370ac5) (w 0x2bf45dc49e58d66 0xe4c25149ef84ce 0x27f66b0801a93e3 0x1982043c0871899)) (q (w 0x280639488c1170e 0x3722503c98711b9 0x73c1944a0f800e 0x18c09781569433) (w 0x248e1b089229437 0x248a512c33d111d 0x1ea454c49238bbe 0x289e3a784a08f53))) (q (q (w 0x2732516cd3702d5 0x114c45d4a2f886e 0x149e2938862946f 0x140251cc7550939) (w 0x1ae444f450188a6 0x29ca522c8631487 0x94c41646598cb2 0x2ac02682089493)) (q (w 0x17dc4b140ab882a 0x826531853512aa 0x794001808b1b85 0xe7c3e641e183c2) (w 0x17de2dd8c26873f 0x18342e885b916c1 0x1a6a4aac60b15b6 0x16bc300866512b2)))) (q (q (q (w 0x19ca332c9550b72 0x1bd45fd46738602 0x1bd63e68bc91a0a 0x245e34d8663122d) (w 0x10f42938a8510dd 0x7c418e443d8a4e 0x7d424a41f183ee 0x10f4632876c892b)) (q (w 0x218c521852710de 0x21be2a48570887b 0x3a0a4acc8671d05 0x2914293893f927e) (w 0x1cf221ec76d087a 0x2f1a293c5bb138a 0x1cf62e98d7b0c8e 0x192452389cd0319))) (q (q (w 0x1db658f899b0a4e 0x2f824cdc8d51759 0x19c433585d30bee 0x16ec62545f78c0e) (w 0x3a7c2fb4a438bee 0xc2c23f8b8e948b 0xe44323866f0d36 0x10545ae83dd1216)) (q (w 0x264c004808915d2 0x16e42dd8a43148a 0x30643324a518bee 0x19e433b8d910f66) (w 0x1ece3058af30cea 0x3c425880c30239 0x19dc2dd830b0cca 0x1034066816a8187))))) (q (q (q (q (w 0x20ca08ecb970962 0x156e2ad884f0f1e 0x105c1e380ff0239 0x191c3488391080e) (w 0x80433b80c30cde 0x1dc2dc85bb006e 0x384c353896b0ab6 0x29443d988cd105a)) (q (w 0x19d42fb825f049e 0x182c1188a451326 0x30e33c843d1486 0x218441e88f50ff9) (w 0x65441f411d9112 0x9c52546918b1a 0x25ac2ad8077082e 0x20b470986790d4e))) (q (q (w 0x93c118843d119a 0x290c52280c30c16 0x19dc33280ee8ab7 0x182c382824f1326) (w 0x1ecc33c828e8f67 0x19d406180050ab6 0x30e2fb8a43148a 0x242adcae90169)) (q (w 0x1f342488ad508ba 0xa9c33b869512aa 0x16e42e883910c02 0x17dc06186490cde) (w 0xa5c0498a3a8f67 0xe4c3bd8690852f 0x384c20b87c7023a 0xa5c134882d0106)))) (q (q (q (w 0x6bc3d9860b0462 0x10f433282090e0a 0x3aa40c585bb0b3e 0xa9433b82ef1206) (w 0x17dc06186490cde 0x22472140c38cf2 0x30e3b680c2823b 0x217c42687b11029)) (q (w 0x191c3e24209887a 0xa5e2198a471722 0x24b4219c0030ef1 0x1dd400485f78112) (w 0x1996152830b1866 0x62c03885f70615 0x38841d7885e80e3 0x1c6038818d0602))) (q (q (w 0x145403886d10411 0xb4433287c5052e 0x19ac3378abf0c0a 0x235473f872515fe) (w 0x106c21e820d1c26 0x240c21684370876 0xc65c40718cf2 0x8b46528d9f052f)) (q (w 0x24c73f866b0c0a 0x1c633b8071105a 0x17de0498dab0459 0x23bc014800319f1) (w 0x140818bc28ccb 0x1afc4be80088d23 0x41c3bc46bf87c6 0x1a4435f80071442)))))) (q (q (q (q (q (w 0x3382348c66b0cca 0x22404787950bde 0x10b452385f70d22 0x181433a86770cf2) (w 0x39fc038866f0cd6 0x1a9a038c76d0186 0x1bfc0ea40c393ea 0x335c46e41d587b2)) (q (w 0x1bc47188d428bef 0x1afe21d860a8d23 0x170a37fcb550ddd 0x15923b6c363190a) (w 0x28476747798a36 0x16ce2d9860c8143 0x1b12152c2a51bd5 0xaa433846c585fe))) (q (q (w 0x8411442a98cd6 0x35fc4ce40218456 0x105c1ed8caa8cd7 0x159a3cac42f082a) (w 0x13ac43347b38852 0x13fa3e2ce4f12c6 0x6e43c0483d8a3a 0x8c42cf88c48f03)) (q (w 0x21ea433c60b0c0e 0x20c20b48898476 0x38644d48e72918b 0x178447b48cd96f6) (w 0x23de503868e91eb 0x2b8a481cc970435 0xe024bec7250f46 0x31524cec38315ba)))) (q (q (q (w 0x26a62608569130a 0x27d635685290da1 0x237a41ec1271079 0xccc47b494b9296) (w 0x105c1e28c1291ef 0x39ec2924a43882a 0x10f2522c5730a92 0x13a42ba4a519572)) (q (w 0x29965218e4a94af 0x2294534c51f1031 0x215c16d884694d7 0x10e42758cf694df) (w 0x13ac67f856e89d7 0x2b7c72544eb8872 0x13ae27583dd0adf 0x13ae27583db0add))) (q (q (w 0x15be21c80830829 0x174c4f544eb89d6 0x9d447149eb830e 0x85e11e821691c7) (w 0xbd460882870709 0x29c64bc8b3a850f 0x29fe0738a778946 0x25de59d89770fcd)) (q (w 0x24c57480550799 0xf540ef81e09507 0x379c0018a831216 0x62c0c4809305de) (w 0x65c6528aea83bf 0x28b21eac0930006 0x324c1e381e501fe 0x3294004822d0c0a))))) (q (q (q (q (w 0x7921e3c3d50126 0x324c0488d9f145a 0x14441f140918126 0x8b46cf8a6d0832) (w 0xf1c048842d0c0a 0x324a048c09307aa 0x24411783cd1b3e 0x62404985af03be)) (q (w 0x20c49640918316 0x1a2c23d8638878f 0x23543da833311ee 0x2c40238074879b) (w 0xf4c53d4075815e 0x2b3a057c11b023e 0x13043e740b1916a 0x32145638e9087ab))) (q (q (w 0x18e622988808a23 0x28b64ad8c6d18c9 0x29ee29a854507c5 0x3692541c1031371) (w 0x128c4394a8780ca 0x10f46a288de951b 0x2a5e018888a9523 0x265230fc61f1119)) (q (w 0x2a0e5418a9b827e 0x11ba31cc6390c31 0x2a7e620866f0902 0x1f42543c003150d) (w 0x20244144aa1867a 0x20a635988be9013 0x273245fc2550709 0xbbc76a4aa596a6)))) (q (q (q (w 0x190c45e8bdc955b 0x22f2140c2ef0502 0x110c27946638cc6 0x3aec56d848713e6) (w 0x39c25148bd9c8a 0x1e9a558c4c1155f 0x2acc49842218442 0xbd456247a78126)) (q (w 0x2ace34f801b02d2 0x6b477785910821 0x624745875b054a 0x28b4097805712a6) (w 0x30441c289730012 0x2ebc55981031a62 0x1a7c00d82f50056 0x25ce4ca80088823))) (q (q (w 0xa1e608834d050d 0x104408180fd12e5 0x1a7c018841102ca 0x10464168b791a8a) (w 0x19b4682848711e5 0x265600181d88d3f 0x24c0ef869f13f9 0x6c17a8de70006)) (q (w 0x95450789308d3f 0x1544bf81d893fb 0x41c3cb893103b3 0x24c0b480930206) (w 0x20b2110c2210822 0x12ac6824411834a 0x34f43108e8492ff 0x33040ce82a3031a))))))))) (q (q (q (q (q (q (q (q (w 0xbd416682cb1b8a 0x7ec4cc42a38036 0x15ec140860f0c43 0xbd41bf83270cf6) (w 0xab45904ab38036 0x2acc78c8dbb0d26 0x6c17a832706fe 0x2c84083869e9567)) (q (w 0x1a7e00d82f5034a 0x1a7c55ecf191821 0x2af234fc01b05ea 0x265a55ec01b05ea) (w 0x1a7c55e8dbb0c92 0x265a34fc01b05ea 0x18ec7128dbb0c86 0x2acc128824b0d3e))) (q (q (w 0x94600d82f50546 0xa8e20c83f3082d 0x6f40c681ff1821 0x6c17a83850036) (w 0x1a7e17a8b7687e7 0x2eaa559c1890036 0x105c20d80c38186 0xa94118859f0b22)) (q (w 0x177c00d8c11153a 0x10e4532879c957b 0x6b45598abd111a 0x20b401883f30312) (w 0x2bcc1c24031804a 0x2dda1f9c02505ea 0x20c1f982f50342 0x25b2018c01b0062)))) (q (q (q (w 0x18ec78c43f38de2 0xe14130825b1822 0x18ee00d8e2505ea 0x281c346851519f5) (w 0x27dc3168a97114a 0x3c640e3866d0c7e 0xe145bb82830656 0xbd4018863b1822)) (q (w 0x2e2a018c82d0036 0x304414f8385037a 0x6c17a82cb059a 0x6f45bb40318062) (w 0x2cac4ea463b870a 0xa7c5c5496d8872 0xbd460883850de2 0x8841288030853f))) (q (q (w 0x317c1f98c108063 0xa942c8896c84a3 0x392c1f980ef09d2 0xbd445f8c11070a) (w 0xbd412840ef9c4a 0x3be01880ef114e 0x3ba128c6910a49 0x3be0188251053e)) (q (w 0xbc4077819d0c75 0x18fc0e38384833b 0xbc40c4819d1b22 0x138c4b78a44833b) (w 0x674453828312a6 0x21dc17881890062 0x21dc018419d8062 0x674077869e84a3))))) (q (q (q (q (w 0x317c6c840ef84a2 0xa7e33a82f5034a 0x34f414f85bf0319 0x94417a819d01de) (w 0xc444f86ab114a 0x3be7458c108063 0xbd40778a510319 0x67642a88a481df)) (q (w 0x9461758e8b0701 0xe12077c0ef0339 0x6c17a82511682 0x1992077c03101de) (w 0x182c6db867b085a 0x1c8410388ef04fa 0xbd45df818d1e42 0x1d6c1c242519682))) (q (q (w 0x94617a82511822 0x3bc128819d0035 0x270c00d40ef8062 0xc449e80ee84a3) (w 0x6c3598ede81df 0xc4077888b160a 0x15cc62c896284fb 0x30621b895b0182)) (q (w 0x3be01880ef04fa 0xafc28389f314c5 0x243c0d28a950b82 0xbd421b8e8113c6) (w 0x95c17582f1031a 0x15f46da822c84fb 0x19d44f58c67034a 0x6c0c6827d1386)))) (q (q (q (w 0x95c17582f505e2 0xa7e69e8da084fb 0xc9c4d881df0549 0x77e128825704fa) (w 0xa7c0ef86210319 0x77e12b827d1362 0x77c0c481870c1d 0x95c30141df84ae)) (q (w 0x2cd4331868084a3 0xab42bd8a09128e 0x94414f818d1cb2 0x10dc740860b040e) (w 0x9f44d8832703be 0xc601880ef04ae 0xc400d86790a49 0x3be54182cc8037))) (q (q (w 0x6e01882870035 0x6e00d85ad0061 0xe942348101096d 0x40625f85648063) (w 0x5aa077c0ef0591 0x16ec30641df811e 0x9f61f8800884a3 0xdf2143cd0f1afe)) (q (w 0x1c214fc2610606 0x10c452b42a5960a 0x38600280e08593 0x223a166c6af0fcd) (w 0x76c04342eb8d72 0xbc61b388f4810f 0x1de217ac6b70f65 0x1ae451243278d5a)))))) (q (q (q (q (q (w 0xfbe35b83ee86fb 0x85a1f9c02b0f61 0x61c543421786c2 0x141e5ae8b0a89c7) (w 0x17ba292c02b1229 0x17843804005800a 0x17be06784b08b5b 0x25da301c02b11ed)) (q (w 0x13c0ec460f8d5e 0x18860498dc083b3 0xb8a31dc6ad1281 0x174448b42e38d52) (w 0x19961b08eb08cc7 0x274a07dc6bb01f5 0x1ad4433436186c2 0xda421e83768d23))) (q (q (w 0xdde2db8b1a86d3 0x85a2dbc02712fd 0x1ac41a342178bbe 0xd9e1b385ac868f) (w 0x180a2d6c0c70bdd 0xc0ec45ef8d5e 0xbbe17785be83b3 0x20b22dfc13302c9)) (q (w 0x161c1cd46039332 0xc7988cae8d3f 0x33546688ce3074a 0x188e31184ae8d5f) (w 0xe0a358c1271029 0x182a125c24b14aa 0x97612e8383040e 0x18e235ac0471e35)))) (q (q (q (w 0x146c3fc46399462 0x15a42b384c11e16 0xbdc42646b98926 0x1aee527832685ef) (w 0x1bc63f982e710ad 0x1c060c68d1b0709 0xeac2ce80250965 0x12ce16f88d68757)) (q (w 0x167642889dd10c5 0x20ca3adc923113d 0x121c328477994de 0x194616d82cc890f) (w 0x210a3d8c24710f5 0x1cc43bf47b38666 0x15bc67b8e4a8eff 0x65a3f3cd630872))) (q (q (w 0x25e42524833886e 0x22d46344843857a 0x11342504855890a 0x217c0b987de90cf) (w 0x5a2201c403102a 0x94200bc0f3002e 0x299c43d425184a6 0xc6402081ea911f)) (q (w 0xed40a441eb8636 0x3ac0748a288293 0x111428848a785ba 0x2a0472644459cf6) (w 0x1daa288cac7198a 0x1a74303476b84da 0xbcc333862a8d3b 0x15ec1ad8c1b0512))))) (q (q (q (q (w 0x306c14484690062 0x16bc42a8bce8063 0xd6e4a48a5885e7 0x1f22210c2750841) (w 0x1364495466788a6 0x22fe0608e948f93 0x228a47aca7d1059 0x23de431883f149a)) (q (w 0x1d233ac6751141 0x25f201ac261006a 0xd5c5544075898a 0xb6442e490f8036) (w 0xb0c3fc49158ff2 0x10f4436885d110a 0x245e5b680088587 0x257420b80531885))) (q (q (w 0x27041a047058e0a 0x224249ec45318aa 0x5dc40287e90f8a 0x1fa23e2c16f02e6) (w 0x2f42402c89102fe 0x1bcc36349418c22 0x1bce16982d71906 0x12824a3c0e91c45)) (q (w 0x25263a7870b181e 0x254e6b383fd15b5 0xeec1de87850bf9 0x116c26a84b08777) (w 0x1e1679a8b40877b 0xa5a40ac16f1029 0x24c1178c8f0052 0x25b66428572852f)))) (q (q (q (w 0x96468680ed136d 0x2aaa12ccd191c76 0x25de42389a7133e 0x33c46b381bd1c29) (w 0x24ec24c82ba92fb 0x162c2bc87771c6e 0x1bbc38986a70efa 0x10e421b84248933)) (q (w 0x236c73687928af3 0x4cc66c87908b17 0x236e00d88628efb 0x30a0efc10303bd) (w 0xcf440b40c38bbe 0xf44495497f913a 0x23722dec5bd0b82 0x23fc44945c18c72))) (q (q (w 0x128231cc84d111a 0x7c51a49a78eaa 0xccc2f08888936f 0x130478587fd0f9e) (w 0x10f23fec8730db2 0x22c2d148899dc6 0x3294150408b8006 0x7ec0f28a050006)) (q (w 0x26c412b8a5b0042 0x168e6bb840e8543 0xf74033819700b5 0x17ba02dc07d15d2) (w 0x1f641386d10be6 0xf7611e85df1335 0x17b434789290acd 0xb322f3c6ad0bce))))))) (q (q (q (q (q (q (w 0x91c43145ed9272 0x188c5cd45ef8fc6 0x271448083910786 0x254c5e489db163e) (w 0x9423c43c38b5e 0x966688cd50526 0x19c223cc2a30721 0x2b9a2f9c5bb184e)) (q (w 0x224004846901fe 0x11e2311cf31011e 0x13044a24479874a 0x7ec39084969253) (w 0x1aee26786ba9273 0x72a4a2c18f19a1 0x72e1c28a9d16f6 0x22824a9c41b13a1))) (q (q (w 0x146c368462b8c56 0x24e44ce46ad8d5a 0x16bc5ad82ff092e 0xf3224bc3850036) (w 0xf360158c0d0f3e 0x38fc3cfcd330011 0x2c9c33549398e32 0xa9c0aa466b934a)) (q (w 0x26d627689b49383 0xecc34f877f0b55 0x2ac415d86bb0326 0x12fc07382df005e) (w 0x1d3c3b887130dbe 0xbe28d81010eca 0x170a34fc08f1991 0x2a2a2e1c3631516)))) (q (q (q (w 0x14ce72f85331cf2 0x5223bfce471255 0x18ec4fa86ff0dca 0x10d2372c52911be) (w 0x4bc4d0443587d6 0x274e16f82ba9387 0x7bc01e806103a9 0x26fc0a5831d09fe)) (q (w 0x2aba030c6e30e2e 0x290c2ba414b898a 0x7be325849083ab 0x16620c80591971) (w 0x255a248c5af1c91 0x7cc1da84c70536 0x23041ba893b0cba 0xa6e46a87250f8e))) (q (q (w 0x192e1168d9f082d 0x1832371c3f71195 0x102c2ca48cb8c96 0x59a4eacadb0b5e) (w 0x19ec45046b58d6a 0x182c39789348cf7 0x49c27f85c50ebe 0x1d7e199851f11ce)) (q (w 0x95c7688d9d1409 0x15ec3e548e78036 0x1c161d287048f97 0x20be199882f0599) (w 0x24d628b85190d85 0x9d466d820f0631 0x1c644dd800893bb 0x22be00d88ae93c7))))) (q (q (q (q (w 0xe7a359c6b30ad1 0x1314442439f8a6a 0x128c25284530ff2 0x1ade35b888893eb) (w 0x15ac3088b0517bd 0x222c276843d060e 0x222c27685710d6e 0x110c73d48898d6e)) (q (w 0x1eac4d945438a86 0x206409383370f92 0x22540ca8e5f0a86 0x222444087c10ffe) (w 0x184413a85330afa 0x194c582856b1dc2 0x10f400d883f041a 0x15ae44f86b71116))) (q (q (w 0x1eae49f88791769 0x1f2635b80c11115 0xd8c49f896309c9 0x1aa43e488a486c7) (w 0x227c428856b1146 0x1aa446688a289cb 0x227c2728679114a 0x28b443b44e5887a)) (q (w 0x222c35588a50bc6 0x2282272c4e50d6e 0xe0c21e456b8cfa 0x1f04362857c8cfb) (w 0x1dfa2bec01b0b5e 0x10dc20a46a9886e 0x1ade55183188d57 0x19b23e4ceab0b2d)))) (q (q (q (w 0x5140b346938d26 0x98c64a4879956a 0x19f412b88769113 0x19f621e84e5105a) (w 0x20b243bc2ff18c1 0x39cc21e84e51306 0x19f4272882d123a 0x2644416467d887a)) (q (w 0x19f41a8835509ca 0x302c33e48cd887a 0x346c416491d887a 0x10f433e834d09ca) (w 0x233421e8385123a 0x21220cec19d069b 0x20b412b834d869a 0x8233ec43d09ca))) (q (q (w 0xe0c70c8b5b0e42 0x67421e801b070a 0x1394416834d0cfa 0xe0c0fd8b5a8cfb) (w 0x95c33e819d070a 0xd34272882d087a 0xd362a2839e833b 0x20b21cfc9cd1055)) (q (w 0x18a4502425184a2 0x139612a8bcc887b 0x237a33ec19d10e1 0x72c502482b833a) (w 0x227a0e5cb7b04ae 0xb4c0f548499be6 0x19c20dbc1b704ea 0x184414741eb97b6)))))) (q (q (q (q (q (w 0x190e32188a0851f 0x1932322c6451141 0x1874450464d8c22 0xde60ce83788c3b) (w 0x11ba1b9c19d06e5 0x6742b4446f8c22 0x15960ce85648ad3 0x198232fc19d0cbd)) (q (w 0x67432d4661833a 0x19760ce865c8cb7 0x228222dc45b1141 0x118c450445f88be) (w 0x11b6308846c88c7 0x2282238c61108e1 0x6742fd446988d2 0x1a3e0ce868e8bf7))) (q (q (w 0x1a2a2fcc19d0bf1 0x6742b3468b833a 0x158e0ce85628acf 0x1a02346c19d0d19) (w 0x190445046818c22 0xa2614488a08c83 0x17f21bac19d06e9 0x184429e45fd833a)) (q (w 0x21c60ce8a2a8a7b 0x231a466c19d13ad 0x67446848c7833a 0x237e0ce8afa91a3) (w 0x228248ec611172d 0x67446a499193b6 0x235e0ce88d691ab 0x1f1a377c19d0ddd)))) (q (q (q (w 0x67446e47c7833a 0x1a9e0ce86a691bb 0x2f124d9cb471141 0x18445db49d78c22) (w 0x28163088b6293b7 0x2202c4051141 0x18445104001833a 0x23860ce88e0940f)) (q (w 0x1412504c6111511 0x67447845058c22 0x1b460ce86d091e3 0x1f6a510c6111b59) (w 0x18fc45047db8c22 0x21ee0ce887a8c7f 0x60a482c19d1209 0x6744834183833a))) (q (q (w 0x27fe0ce89fe920f 0x244a3c7c19d0f1d 0x6743c94913833a 0x90e0ce82428f27) (w 0x24ca3a9c19d0ea5 0x18441114933833a 0x1e36308878c8447 0x23f2512c6111d6d)) (q (w 0x67449d48fd833a 0xfb60ce83ec9277 0x17a094c19d0251 0x1844232405f833a) (w 0xa66308829888cb 0x3922f4c5e91141 0x184436740e5833a 0xd9e0ce83668d9f))))) (q (q (q (q (w 0x22ea412c19d1049 0x6a445048bb833a 0xc1630883048353 0x266a514c19d146d) (w 0x6741b0499b833a 0x27164e288a086c3 0xa32515ce531141 0x674500428d8c22)) (q (w 0x238e0ce88e29403 0x26a21f9c19d07e5 0x1b1445049a9833a 0x4060ce81008d8b) (w 0x1ae24a5c19d1295 0x2ab445046b9833a 0x1ede30887b6946b 0x228251bc611153d))) (q (q (w 0x18446204a45954a 0x17de0ce85f6949b 0x2282332c19d0cc9 0x67444742818502) (w 0x1ec60ce87b0911f 0x1eca37fc19d0dfd 0x67425947b3833a 0x199e0ce86668967)) (q (w 0xeea018c0311141 0x67447b43bb833a 0x1ff60ce87fc91ef 0x162a179c61105e5) (w 0x188c450458b833a 0xf760ce83dc8c47 0xba03ec19d00f9 0x6742e0402f833a)))) (q (q (q (w 0x1aee0ce86ba8b83 0x2282061c19d0185 0xef44504a4f96a6 0x24a60ce8928877b) (w 0xf321e1c3c31141 0x67437243cd833a 0x29466df88a08dcb 0xa6a24cc19d0931)) (q (w 0x6743af429b833a 0x1f2e3e588a08ebf 0xe1a0cec19d105d 0xe7c45043878c22) (w 0x184676488a0873f 0x1f62417c8b319d1 0x18e442f48a19d5a 0x20c09684028c73))) (q (q (w 0x3322459c16902ca 0x1c9447b408d811a 0xb6437f4a5591aa 0x299609789aa94af) (w 0x2cea533ccdb10a1 0x266a537c7250e16 0x12fc44241f583ea 0x23942b34a7d90fa)) (q (w 0x33c410f8490950f 0x28d42bd8280843f 0x105404981e2946b 0x176c21683f7032e) (w 0x2a1c18e45db83fa 0x214409383310a3a 0x218c201888b1032 0x17fc039815b1102)))))))) (q (q (q (q (q (q (q (w 0x65c419841b0876 0x1a540f280550096 0x176c33c86770d2e 0x792025c1fd039e) (w 0x175c1fe8679032e 0x12e0fe804b0bb2 0x207a039c6771101 0x228a0fec8910ee6)) (q (w 0x19e469d43fd8c2a 0xbbe0c482ee8baf 0x1a4a2ecc4231c05 0x176e1c0838517ee) (w 0x18ea2ffc5451851 0xffc05e461582e2 0x28465440bd8722 0xe3c268848919d6))) (q (q (w 0x15cc0b38165017a 0x28609985371576 0xffe62a897b0f8d 0x202a268cc730d35) (w 0x1932349c84106fa 0x2942454695891e 0x15d40a983cf006e 0x2964da84ed060e)) (q (w 0x15c20a9c4ed0c21 0x10c466243cf9892 0xf3e1e78c850a8e 0x122e73d8c6d19e5) (w 0x2fa22a3c2d113fd 0x4944994447888e 0x215c13588d68c23 0x2cea135c8d104ea)))) (q (q (q (w 0x22044288a73142a 0xc34439811f01c6 0xc360c382af0316 0x1d543d18c550585) (w 0x28f459d87110e16 0x21cc18682f70a16 0x5541fa83248587 0x7fc10084030d36)) (q (w 0x174c5d08b9f04be 0xb0a17bc38d1396 0xb0e49f89cb0cee 0x38c31e8e1304d5) (w 0x53c0b381650526 0x7fc201882d0d36 0x19345d0825f049e 0x61c0c582af071a))) (q (q (w 0x9ae4e58d390ba6 0x100c220825f0c15 0x62c32683911af6 0x207a192c9cb0ba6) (w 0x100a1fac8690f8a 0x35ec0ff84418d7e 0xc94246848f0d36 0x272c2e982c304d6)) (q (w 0x97c35f426b927e 0x100a246c5d30587 0x174c6bd82c38586 0x9ac316893f1396) (w 0x1e3c31e88948d2f 0x53c0b380770526 0x7fc201882d0d36 0xbdc118825f049e))))) (q (q (q (q (w 0x9ac31686971742 0xabc2e98187127e 0x1a7434d414f9396 0x35ec1ac83d10796) (w 0x9ae0c5853d0ba6 0x17fc1c883d10d39 0x13c2149c8b5090a 0x123420142f78886)) (q (w 0xfec43143cb9396 0xf2c2248adf07a3 0x18244c982f7071e 0x9ac149869b03fe) (w 0x174c0c5814f0a7a 0x21a20a7c6791396 0x1dc3c74293900a 0x53e0a7867485ef))) (q (q (w 0x7fc1ac85d30881 0x53a1e5c7ab06aa 0x2e7c48e44438f56 0x57a246c54b1722) (w 0x9ac246869b0d2a 0x62c12f82010806 0x138a246c5d30cea 0x2e3c07f800900a2)) (q (w 0x2892028c1870316 0x138e0c5869b0a7a 0x100c1d580510961 0x138c2a580b108fe) (w 0x2e844f58d01064a 0x1462e98675091a 0x53c1e584431396 0x1eac028414f8cee)))) (q (q (q (w 0xfd4577829280a3 0x19d40d8893c864b 0x25457789770302 0x5920c0c10d1396) (w 0x60420143ab825e 0x229c37483ab10ba 0xb7416a84bf0dd6 0x2401d832505b6)) (q (w 0x14443987f103d2 0x272c0a7898d0cee 0x126c1fa4181855e 0x9640f3820b00d6) (w 0x269400385d304be 0x79e4e5814f0fe2 0x4b403780af02b1 0xb440f3840301aa))) (q (q (w 0x1be4e5814f0fe2 0x1a6c31686590ce9 0xe845c840af8ba6 0x1c7c0958345015e) (w 0xb543bc86eb030a 0x5d40bf867905ba 0x228420182930f16 0x14443981e90d06)) (q (w 0x272c005898d0cee 0x6046bf814f055e 0x53c4e587f100de 0x19453c820a8017) (w 0x1962e9825f00f6 0x1c0c04b80990da9 0x21842f086ef13ca 0x56c28a8b910c7a)))))) (q (q (q (q (q (w 0x5fc33c812f00d2 0x19445084030526 0x24043882d0356 0x61c00580f301da) (w 0x21cc3f88d390ba6 0x53c4c6867700a2 0x1fc41b182af1396 0x1102005c14f1396)) (q (w 0x7fc1ac85d306c6 0x2c0a783550fe2 0x397c4de8c648017 0x2c58282c280a3) (w 0x16e422340658ba6 0x1943f285d30e7a 0x2c58288630016 0x1342005c00b00a2))) (q (q (w 0x174c34d8647148e 0x359c1278e1480a3 0x1441524065830e 0x357c5c8405186b2) (w 0x9ac028c5d300a2 0x2e445cf8b9880d3 0x234a037c5d31a02 0x1db420d884d047e)) (q (w 0x211c3bc87f30d22 0x1acc5a8865a812f 0x1e8c3cd8937097e 0xc343fd40998f86) (w 0x26443782af131a 0xabc333809714e6 0x34e433c86770016 0x123c31680691396)))) (q (q (q (w 0x1a6c028818b0c9a 0x124c2e9835900de 0x21ca04bc6771102 0x12040348097165a) (w 0x1a6c028818b0c9a 0x228c2e9835900de 0x384c52a406980a2 0x34944f5882d0462)) (q (w 0xabc4e58d3900d2 0x14633a80510016 0x1a63d786611145 0x3982037c1fd1109) (w 0x214409383f30662 0x25e440881910c6 0x25a04cc1db1c79 0x14400586770d96))) (q (q (w 0x2be33a86791396 0x13bc05881fb0cc5 0x20b4152824f0042 0xb6449987ff1c26) (w 0x214404b81270662 0x61c440881910c6 0x272c028800b0cee 0x340405780650cf2)) (q (w 0x2e15785d30cea 0x159a028c6b110f9 0x2bb2032c72d126e 0x172c347407980f2) (w 0x1d041c486c1066a 0x6d41d980150736 0x2be20e8562802b 0x4615c8011056d))))) (q (q (q (q (w 0x2e72058c5d11de1 0xcc091414f86a2 0x9d4425403392ca 0x1f8a091c8d107fe) (w 0xd5c5ce888b02f6 0x2bc20acc5490ffe 0x2bd413a8c5505a2 0x19e442988830c3e)) (q (w 0x315438e87dc82b7 0x6063aa89371bfa 0x142a0d5cd5d1099 0x2cec38881811a8e) (w 0xe040e182d10356 0x20b41a48e2f0706 0xd5c351815b0bbe 0x6c41f80e70cf2))) (q (q (w 0x38bc0d5415b90e6 0x60600d802b16f2 0x21320d5c2d115e9 0x6ac0918b3b0982) (w 0x56c0c086ef0e26 0x19e441f80e702b2 0x21cc3ff801b06ae 0x152440185490a7e)) (q (w 0x104c3de83e28247 0xe441ce8083085e 0x34cc237850282b3 0x56e091853f0a96) (w 0x374c02389c10d69 0x34cc57a815b025e 0x2772023c3570246 0x5641d7415b86de)))) (q (q (q (w 0x1534091804710c6 0x11e2a4854b0a7e 0x217a091c17d1029 0x48e3ff81231b8e) (w 0x2a4675804902c5 0x59a0acc0830f4a 0x20c3d280a90092 0x48c4ac83d30646)) (q (w 0x1514431896307f6 0x58e02381230a82 0xc8c1e98a8102b1 0x6c023896312b2) (w 0x5662a2854102c6 0x39c3a681111279 0x5b43fc4181824e 0x1f5a0d5c7dd1026))) (q (q (w 0x20fc43986790302 0x33120c0c16d0036 0x258c0c081c393b6 0x6ac2a281630a2a) (w 0x70a0c0c0470a6a 0x70e4b185350a8a 0x39c468811107fd 0x1a642da866c8223)) (q (w 0xb4416f8381103e 0x12e43168c3883b7 0x381c62a8e99103e 0x1c4438687551462) (w 0x44445f81db1676 0x39c406802b04ea 0x258c0e188730cf2 0x58c00d883f0302))))))) (q (q (q (q (q (q (w 0x11c29a81590356 0x177c46841118ffe 0xe0478a880905a2 0x20fc1a8814f1c5e) (w 0x10bc01a414f8036 0xac13a814f031a 0x21cc33c80e7101a 0xe2c0b8801b107e)) (q (w 0x153c1f889e3071a 0x58c02381111c62 0x56607f82b0806b 0x98405381c90709) (w 0xac13a814f031a 0x4fc02480e3101a 0x2403d816702d2 0x6c41f871902b2))) (q (q (w 0xe12053c1711c62 0x63459d826105a2 0x9d43ab814f0e26 0x39c4068c550056) (w 0x29c43986791482 0x5c401a85391026 0x444718801b107e 0x4444458163008e)) (q (w 0x11c08886890ffe 0xd677388188057 0xae01589611116 0x24d439884530025) (w 0x11e0738b3a8027 0x186c07580e91671 0x3a61978616814f 0x44642988fd1035)))) (q (q (q (w 0xaa20a7c3d50fbd 0xb6c1ba41598a4e 0xc846808b1c82c7 0x167c32e41818f4e) (w 0x1cbc1b941ab8c5e 0x60441641c38dde 0x72626d8b8e8303 0x76e16d84bf01f5)) (q (w 0x17ea0f3c5d90da1 0x11c20fec429048e 0x55a105c56b0cfe 0x22c2026c04d00ae) (w 0x3abc2b341578cae 0x11f4553424f8fbe 0x2a2c646425992de 0x42c49385750ae6))) (q (q (w 0x12a42ba425f8192 0x26dc12f426184b2 0x19ea12fc25904c2 0x323423e826188da) (w 0x97c08380c90aea 0x2640d281e084bf 0x96412f4099845a 0x24c04c8998834b)) (q (w 0x786130846a8133 0x24c00481d902cd 0x76608381030192 0x220a12cc6b91115) (w 0xbac666861f0222 0x2172088c22106d2 0x1cbc3ac811109fa 0x96409187710eca))))) (q (q (q (q (w 0x11c433a859d13f2 0x48c0b381250282 0x6c0d2844d1c7e 0x764416836501ea) (w 0x324083820b0836 0x44422581e08223 0x22408381a50192 0x261424f41118f2e)) (q (w 0x2ba40b341d98ad2 0x44412fc08904b3 0x2c7c3fe41118f2e 0x11f4240850b00e2) (w 0x88420d8a470ad2 0x9860bf80950036 0x1d943a78d8d0941 0x82c226825f04c2))) (q (q (w 0x15a4513876484bf 0x106c21d8239029e 0x6940718259089a 0x4441b280f50036) (w 0xa02130c7970112 0xf842bd80e508e2 0x142a0a6c419029a 0xe4c1d681d9163e)) (q (w 0x1d1420d8605029a 0x7841c6847d0902 0x7e40438099031a 0x38c0bf825f105a) (w 0x40c07a81a5089a 0x82c044811106ca 0x98406481070f2e 0x19d41138928810f)))) (q (q (q (w 0xf5c1f0847110ba 0x76204cc01b089a 0x105420c841b0726 0x8e43fa84c10132) (w 0x2241308095010e 0x32422680e30f2e 0x41c07a801b034a 0x21e0d2888b06ca)) (q (w 0x59a04ace130251 0x215a04cc3e30a1a 0x1294439406f80de 0x11340718393095a) (w 0x13f433a89f88223 0x21f44268051029b 0x1064151809880a3 0x2665d3808f004e))) (q (q (w 0x21c67584ad1859 0x53444040878132 0x22450d8167024a 0x1bc25f8562829b) (w 0x19d46e9805113f2 0x53422589910ad6 0x1d443a789bf0eca 0x120c6168111075a)) (q (w 0x11c42358d21071a 0x694064844d166e 0x21cc04c80890006 0x14620d808701ee) (w 0x962037c08919a5 0x264044806f00a2 0x12ac26a88f280a3 0x2662bd862a810f)))))) (q (q (w 0x228c452817b0d75 0x222c3ff88810fc6 0x44607389d28193 0x6ba0a6ca9d0e01) (w 0x6c5828a5b0922 0x5361a4814c82ff 0x1c144ae86e30c15 0x2cb40288f2a834b)) (q (w 0x307c0f0cbc903b3 0x82e0f686fa83f3 0x15b2113c2530459 0x12e40ce4253869a) (w 0x33b 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,284757040223120367769810034720),(2,126456119541907),(5,139104395567159),(8,6288274916705013683695291581448232),(9,6936868841489094409861329377222728),(10,63140865360982199674643110510377467943),(11,10268778631),(13,1581239),(14,1121515067826962569),(16,8486322025807343861928),(17,118761685377159),(18,8523413693779313803432),(21,9335047882586253582369),(23,11419330889195640156312102913308994926443543863313),(24,118209782112370),(25,65289115477105685801607303),(26,85771571437601),(35,93695994163116321169399833),(37,1941675),(38,990903528989032587),(40,1728663),(44,981893582163370126),(45,114362967793803),(46,703177750375228977241928114187),(47,9150666050926625734753),(48,69287875487295499042946359508211023889),(50,1445708812874547232),(52,1945691385445941304),(55,1794187),(56,1139547611097399488),(57,2072666),(58,8356949506672030891834229574074393),(60,22972357795968089984196618),(62,2535581008154376421055039577481248),(67,977399326908276878),(69,1035930730847658123),(70,14429839495),(72,1121528814004248751),(74,8485795038671652782097),(75,539799892430658722243904200736),(76,1099004767009914994),(79,9150598490337226391704),(80,8302021240796919079064),(81,75264487676546081145290905),(82,9187491980132503199888),(83,7504776310391119793763775733227530),(85,71636529450420747830935688),(87,12987016787981905887309),(88,139104395829424),(90,10335993995),(93,916177787583101432530488442964),(94,66498742439654141279289496),(96,16980517089),(97,4169432579004231450671),(100,623996741465770978871184523320),(108,869294244422115472),(110,73752592536779443454320793),(111,14698004614),(112,8486470650642897944723),(114,1117019163707097185),(116,503638508511097501599067267999990800597032),(119,102816686727334),(124,8855473062466562695215),(125,299615645240530842604924239904),(128,12987052816778924843040),(132,106114684649640),(135,37783396492997435882717244),(136,93696215524046854884212761),(140,65591900248762061748813964),(142,14698545291),(144,1837521980254421017),(145,1008911880117485601),(148,4058576460981360394257),(149,1824007880823758854),(154,7121285483450149871763),(156,8117553796212875042955),(164,47189460052425859396275059923991371802),(165,12618117929805699014681),(166,869296994476482717),(167,8264825971336050040848),(169,1121520014421336178),(171,9298276029016866521177),(172,5132066196709777698117437411999896),(173,52178486666280936286480084231508058145),(174,13872496542762679066649),(176,84672462856327),(177,96718529974004236354510880),(191,75264524470945690712072326),(192,127006143307822),(193,911232676665532743879649370157),(194,222104838832168),(200,503638508511097501598698292581171825311783),(203,13960044683),(205,14352026281799475060742),(206,7708108006273021775885082789634080),(209,72846267147485091458515120),(210,8892371093253386535065),(212,118761685409906),(213,13873000950870357991480),(216,8043645193034236928064),(219,6368961361402918594352950725189678),(225,4058576464280767889456),(228,123709488251033),(229,1135039610202054831),(230,100067437764751),(234,123709890887822),(236,15503917271),(237,299615645240526339005296861216),(239,12282183815),(240,136904701567180),(243,18777576745706514403073591172883947552),(245,886440331730425450147913187366),(247,75263749811297729922900116),(248,1414190210337841178),(250,614073271218646712082418237472),(252,136905372786903),(254,111225344864161881580380177),(260,6490925728341436618938218147414048),(261,2250764014361141116938),(266,968391032034115718),(267,11142342363015744405542),(271,76171514199764864320528555),(272,63),(273,9150666051479267893363),(275,1085463728806477966),(284,1008911879848984609),(287,9150593984536695742522),(289,11806208971389213605905),(292,33851841631294956146851856),(293,106114617548942),(294,17833685210873310782750726),(295,871585958248666644077842006032),(296,1121528812326428718),(297,1139537714419007696),(302,132505111371949),(306,136905372278929),(310,9187564042676491477209),(315,106114617516185),(316,8782565626846194627026840682053672),(317,34456525915544702910005266),(318,120406322323590),(319,76170370064718250629636177),(321,136903694753961),(323,14698094737),(324,100617327632498),(325,869296994879168658),(326,1103481976277581939),(327,837768498751094899),(331,1035947773277888682),(332,981902926334189683),(333,1349344826034479452491553753263376552874541088),(335,869298093518168209),(336,5111783787106052069563916271141039),(337,13758939278),(338,139104932995288),(340,75264192533143952200892568),(344,1228945),(351,9150670554528602521798),(355,9150548933144977547322),(356,16711950537),(358,11806479192865622130720),(369,309521584070576447957808676896),(372,117657945710681),(374,116010826260627),(375,9335174029561080242357),(376,11142297321521979711530),(377,76171514199764863985188979),(378,12987016787981905428497),(379,644071375254192175),(386,1121528811319795827),(388,1121523315305160857),(396,1414163272303001642),(397,1414163272303001626),(398,1414163272302936090),(399,1414162721943142426),(401,123709286916241),(403,12987070831177367224352),(412,37782510950181813489213480),(415,97318457401482),(416,12765561280206010277917),(417,37478951172067865624117276),(419,4464621029226359275576),(429,12802558334100885135386),(430,5050916748228279694518374927654944),(431,4464607497534541529120),(432,8782736489774328554754950251675662),(435,463901001343385614),(442,11806208975238779568160),(443,1121523315976364201),(444,11806208975238511067168),(445,9298244502170409500873),(446,96718677764131256539545629),(451,127006881923187),(460,9298140883638609731611),(463,75264524642104469267742834),(465,9298023790046486437952),(469,10537320587),(477,2292184658922832835832973092855822),(478,968391028141899890),(480,127243279833567804797796360),(481,9187564043225575850098),(483,14429659281),(484,34760233285634986286137366),(486,20771621605576233884813795652165599281),(487,15101255837),(488,864776900563828769),(494,4169256928722756689952),(495,8302021236950171861131),(498,378346903953801243),(502,14020088505352482938909),(503,124523528879916753845878816),(504,14698029195),(505,11806208973589243494429),(510,136354474958935),(511,34760676007492755315474454),(513,1008911880117420065),(514,16174882930),(520,127005875298350),(528,37783396492986988307603485),(530,1080969473349263407),(537,126458199654539),(538,4575283467173063131176),(542,1135039612819349680),(546,136904298438801),(552,12282175633),(554,1085491219214639249),(555,27112816739),(557,118211795902578),(559,120410819158130),(561,117112149532786),(562,981902925864427635),(564,118211661160562),(572,1040449725651288206),(579,1135043461982658740),(581,16711950493),(586,1116998272919207993),(587,9187564044323611082927),(588,164715609319996730430367203314150274334758),(590,12618090910408166268998),(592,1540279456911474710),(593,1540279456911376406),(595,118210050474118),(601,36574286183411974834413593),(626,1121502421832638609),(629,15100747921),(631,136903761952921),(637,1558296054712647754),(638,1558296054712647706),(639,1558296054712582170),(640,12765664862997775466522),(642,121510196109427),(643,1035945575999668363),(644,11585118278274758623261),(645,1117015867252736089),(648,123709487816849),(657,1837521980522823709),(658,4058720581118044012573),(659,9335174030110903435433),(661,623996742092991838313527247000),(662,1085494518890602715),(663,37480131907821365445066780),(665,136905372737755),(673,1121528813467705501),(675,11806749408842458857489),(680,1135030266232520860),(681,12987016787981636993041),(682,14698037382),(683,37783212003031553757659196),(684,12618009843415447429145),(685,13959872651),(689,1585320401323098192),(690,1585320401323098144),(691,1585320401323032608),(692,1585320401054597152),(693,1532018),(695,15101149329),(700,1013424828008767535),(702,76171514199764862105985198),(704,138546586230899),(708,111829918476953286232129607),(709,33247673914433765189672986),(716,14698340498),(718,1135012671697158205),(721,121510666305734),(726,118761685672083),(728,1135039612752502985),(729,1085494517749383337),(731,126458401448087),(734,1117020816129401000),(735,14698127510),(736,65890737331596826763575346),(737,132506252435609),(740,37783101318056363772248104),(746,623996740321928747607938793624),(747,1139507474493440166),(749,76473745650164370486337720),(750,139103322169548),(755,309519166071363266107903713312),(756,1013428127685329010),(757,1013428127349784723),(758,13023964301730452537376),(759,105562780868657),(761,1121528812863619241),(763,4280162599536406544434),(764,13577312605488510992432),(766,13577312605488242360368),(769,11812552750),(775,309519768837001462063827255318),(776,5719008637284275150903),(778,37782990583550924338470937),(779,7504798598752878630140239046606888),(781,111829881506892948957519927),(782,16443531378),(783,8855446079355061403737),(784,8486484176284649865350),(785,1040450825364340850),(786,136349642858551),(787,1286283),(788,132506721984685),(789,1099002567986659442),(794,72845455256518530608226440),(796,623994323614014674710999457824),(797,37782990583550924338495517),(799,1139547610493157490),(800,136905641074802),(801,136905640812658),(802,134704470073458),(805,8597119587138514837646),(807,8117553800061904306330),(808,96718677800160054364004384),(813,1693419988130267224),(814,1693419988130267192),(815,1693419988130136120),(816,1693419987324829752),(818,792357796324418850233786949664),(821,12550611089),(825,9187577554574280925337),(826,2072690),(829,1794162),(830,96718234826099057001693231),(832,138553096355955),(837,1711436585663037500),(838,1711436585662906428),(839,1711436585126035516),(841,6490965339399272257797387993866272),(846,132506722214096),(847,1761415),(848,116008879775878),(850,11585253399457786454071),(851,28455059518),(852,16175079600),(853,132506252296334),(854,37782990583552574814142496),(855,8523413693781327134894),(857,12987052816778656350240),(859,6368825186185023938097789209231366),(860,871585958027008451779867836448),(862,213856219643910),(863,132506990280849),(865,213310893555784),(866,1121523863517569138),(867,213308745809960),(868,224853617901608),(869,136352327213111),(870,15532653963203970646054),(871,8523413677836462268531),(872,4058720595962860388384),(873,3547451),(874,91282385720947998554710030),(875,3514641),(876,7896044216647773003834),(879,3547417),(882,20771418739375727151467638626850152474),(883,3547421),(886,309514329630174497402702397472),(887,28991930430),(888,9150422813657874776121),(889,64473683355635178615317081553153417254),(890,9187514496482983674060),(891,106390084321065885076029457),(892,162183602864200),(894,164378196393990),(895,4058576464280767889440),(897,3547439),(899,91819355553930),(900,13282155690358707970088),(901,3383607),(903,3449143),(905,3547447),(906,3383611),(907,3416379),(908,14429593735),(910,12987016787981636935697),(912,1121528813870096557),(913,11806479192865622130736),(917,96216797241383),(919,3547457),(921,3099395317538511470598),(922,5050894460774100711585725593124896),(923,3318091),(924,220457719136328),(925,222656742391880),(927,3318099),(929,25390246441294180282368039),(931,3187019),(932,37782990583552575351013408),(933,93696215650149293718151206),(935,3383639),(937,284755528881373903497283764246),(938,3514711),(940,3383643),(941,1080899648723738656),(942,3514715),(943,4888575735318684794046332956573725),(944,9150666051479267508390),(945,76171477306276165937881288),(949,75264524637605818181222600),(950,132506251927705),(951,76171477306276165937889480),(953,12765583798204147130397),(954,1253511),(957,3449191),(958,14698127495),(959,132506252345520),(960,33853797224871843798065196),(962,9298244507666356797617),(966,9150688560678224183411),(967,463901001410535438),(968,14698127502),(969,495428948319354906),(970,1040451924674093198),(971,12282159242),(972,3449203),(974,15101296785),(975,118208037208198),(976,102266997989527),(979,1433747),(980,8486326530506415587471),(984,34156212980577554953142289),(985,37782916774043986778521632),(987,9298280537012527595635),(988,10268852362),(990,13624287371),(992,76171514199764864320585902),(993,3383667),(995,28186624062),(996,8560329705972183736494),(997,1035949424625729650),(998,119860727742662),(1001,963870386017124486),(1002,8486322008206566809616),(1005,9298280536463375671411),(1010,123154966519841),(1011,1135030815786500241),(1015,85772108046369),(1019,123155503587415),(1025,123158188458017),(1032,136902151151773),(1038,869293695672983697),(1041,138554639982734),(1042,4685796227187585439156907070922774),(1043,4612181450124486377504),(1044,36574286124867380446691360),(1045,28723494974),(1047,6125763121871476378554463796117518),(1048,693636815786221702),(1051,37783396483989687744757812),(1054,12765583798203610259485),(1057,215426352397781691466688806934),(1060,136355549855849),(1066,1085495068377948360),(1075,1540347076943732758),(1080,13872496542212319518776),(1083,1139547609419489461),(1084,981886983818297482),(1085,4058576464280767823904),(1092,132504104542361),(1095,594263812443293493246330109984),(1099,1135039612752101545),(1100,123709488234649),(1101,1040455773166362759),(1110,105563586043937),(1111,74962256122560483270262928),(1113,1008911879714791457),(1114,14832836817),(1115,69521278372137046104948870),(1116,131956831797359),(1117,4058698077415101939738),(1118,75264524642103368145567896),(1119,139103657795695),(1120,3449209),(1121,3088705),(1122,13960265873),(1123,4058720595963397259296),(1124,37783396492997435614281784),(1125,8892267492317867663502),(1126,29319698144468883111936022),(1127,1085494518957400233),(1128,4058562950183015301142),(1129,36574286124865180886564896),(1130,27716862014),(1131,4464634543873532084280),(1132,3088695),(1133,1499200),(1134,27918188606),(1135,29319845722928921377816598),(1136,4058720593763837132832),(1137,4243246565351491977242),(1138,2892091),(1139,76171477306277264442646680),(1140,9187446934790850674869),(1141,41377110001486067257494527407550857248),(1142,9150666051479267770566),(1143,9187564044322335940742),(1144,33248854650180116842668061),(1145,119311240315022),(1146,13960298542),(1147,96723216019022082088501280),(1148,29319845686888028321480733),(1149,36574064763936296371994656),(1151,4612194960923368480800),(1152,1135039612819472588),(1153,747788324590704287064929910798),(1154,33249039117624152472944669),(1155,4058562945784431853606),(1156,896295497529737232),(1157,118209782169742),(1158,11437526296992653131814),(1159,9335169500119573962904),(1160,132504910086283),(1161,33249039117622503406829594),(1162,8043645190834743615543),(1163,12282118282),(1164,4464621008333423632416),(1165,9187564034979037544632),(1167,127008022642830),(1168,1918668573440794230794),(1169,508942496047685664),(1170,14429905038),(1173,16175079640),(1174,14429659278),(1175,14429667481),(1176,1433754),(1177,4243246565901516333082),(1178,1747449987975569480),(1179,3514721),(1180,14429692049),(1181,4464607518977232977976),(1184,9298280541962477576307),(1185,139104395731097),(1186,127008761372711),(1187,93694961032858202682998803),(1188,8376924879037196996799359030321174),(1189,4058680060816763895830),(1190,86322065850502),(1191,10537361542),(1192,9298010295745849467036),(1193,1117020812505112657),(1194,76473745654661373983588528),(1195,3099395317540793450536),(1197,16980386008),(1198,127008023118026),(1199,1040451924875935949),(1200,16980385945),(1202,106115288629401),(1203,9335174030110903509197),(1204,378344155174731786),(1205,3481903),(1206,123709018407069),(1207,15101231313),(1208,15101296793),(1209,10335961222),(1210,14698111110),(1212,2810167),(1213,3449175),(1214,75264524664630714949877934),(1215,9298194926832661831741),(1216,1040451924875460755),(1217,139101174358189),(1219,3416445),(1220,1121530462063755417),(1221,1121515067424571569),(1223,1121496924475826326),(1224,9187564043225643262066),(1226,126458199761035),(1227,106114953126063),(1228,11812593834),(1229,4058576464280499388448),(1230,106115490021547),(1231,12550627462),(1232,11745312907),(1233,10537345171),(1234,12550611091),(1235,1932092624492707862),(1236,284755528844462396549617623062),(1237,96217603424395),(1238,8486511180284925698087),(1239,11745312918),(1240,1085473625686343855),(1241,101167351881842),(1244,842273747645841542),(1245,14698602643),(1249,11745337483),(1250,1139547610493419634),(1251,15101173935),(1252,132504104575133),(1253,139104395731117),(1254,1121528813870252205),(1255,12765849513881301041211),(1256,1117020814652604591),(1258,9187564043226314047631),(1259,1040433780785995891),(1260,15101173958),(1262,6369444173129812637842476311650351),(1263,8486340029205837258813),(1264,138548934615101),(1267,972895731307430035),(1268,118211795427475),(1270,16107036775),(1271,72844901764127625510502540),(1272,1540340479873966102),(1273,132505715417264),(1274,846825948315481241548315213846),(1275,16107552879),(1276,1135030266030686301),(1277,127007552815239),(1278,106114617319563),(1279,11806208971939372072977),(1280,97025189417681388663668792),(1281,981896332485705866),(1282,1121516168412733555),(1283,569508639874179046496250413171),(1284,623997044287575771271648575603),(1285,7084382987553988771984),(1286,9799065738),(1287,96768768565387),(1288,8486484158686758821927),(1289,1116998273120706712),(1291,1196175),(1292,846779546229489707),(1294,118207634555014),(1295,14429642890),(1296,74053569468954403721560179),(1297,14429937839),(1300,34760676011998004210286618),(1301,1121515067424546930),(1302,16980582625),(1303,1121528813870391469),(1304,3416435),(1305,1171502),(1306,9187564036076602826866),(1307,9187460449436949430387),(1308,15827824379233628250182),(1309,837765749099577482),(1311,100615851163782),(1313,121510599196814),(1314,9187564043226246914162),(1315,16174973137),(1316,132503030800430),(1317,1228935),(1318,981904029939548275),(1319,9187564043226247209074),(1320,100616455217266),(1321,118210855846026),(1323,33247858395388050483183641),(1324,11585073225236054728730),(1325,1135044011469701289),(1326,132506252443793),(1327,132506722107501),(1328,15101288664),(1329,132506252443864),(1330,96217804750987),(1331,11437819058456290058278),(1332,85770296336475),(1333,138548934844507),(1334,11208441991),(1335,11843327641718031310870),(1336,12654984380961251581974),(1338,127008023068814),(1339,284752808613717738307371589654),(1341,1139534415615582346),(1342,9150593986729276547159),(1343,284752808613717738307371589657),(1344,123709622509772),(1345,102816619585687),(1346,136904298930380),(1349,123709890977992),(1350,1540348726211035158),(1351,9187577558973267247304),(1352,235308374147119),(1353,13557612719),(1354,132506252296390),(1356,8486326530506415587462),(1357,1532043),(1358,12953493680),(1360,5756032738067560767504),(1363,123709555384531),(1368,12618009843414642122777),(1371,9187577558973266985127),(1372,12953518253),(1373,15101296841),(1376,118211594494102),(1382,37782990583552574948458558),(1384,1121520016703504534),(1385,1135039612819579088),(1389,1121528813870252208),(1390,101716906614955),(1391,123709622419609),(1392,132505110650929),(1395,127008023134358),(1396,13959913611),(1398,342314804574240774),(1401,1035925232752582790),(1402,139101174431901),(1410,139104932995265),(1411,13960298631),(1413,1035945575999684808),(1416,130307229155533),(1417,37481017459623294560436276),(1422,127008761045127),(1423,1121530463808970968),(1428,1121530461929537689),(1433,96718234826095207838384153),(1437,11437499272096421175318),(1439,4888645085047202400040100240490528),(1441,127000640020519),(1442,981886983818403975),(1444,9298280541963484373200),(1451,13577348635934797389872),(1452,1121502422503948460),(1453,136902151184556),(1462,1499271),(1466,106115557032093),(1467,8855306451275415355536),(1470,118761684885527),(1471,12953550897),(1474,118211594018951),(1476,1040450275608019079),(1478,127008760471591),(1479,118761685926041),(1486,132504104698001),(1495,101167351947411),(1498,132506252443863),(1500,132504104665233),(1504,8560329705972183711912),(1508,136903762043084),(1509,136904701657289),(1510,136902151110809),(1514,11806479192865622065184),(1515,1139547610493149365),(1521,11745247375),(1522,132502963167313),(1525,96718677547955175890878481),(1526,1135039612752437449),(1529,1261713),(1532,127558852821207),(1533,1035947225669828810),(1534,1139547611365736648),(1536,103916131229846),(1537,1121523865061097589),(1542,1842034374364004401),(1545,121510599155912),(1546,127006881923177),(1550,1135039612819472587),(1553,1135044011469996236),(1557,127008022642827),(1558,1622155),(1559,119861197480086),(1563,139101174177937),(1565,1121528813870399703),(1566,7379494858986439647366),(1567,127558852329607),(1570,127008022683795),(1571,9150666051479267909830),(1578,12618090910408166268950),(1580,14631510217),(1585,1121520016770400409),(1589,1121528813870399686),(1591,1121523865061171369),(1592,1139543211977171160),(1597,12282175630),(1599,11745337497),(1600,80274080784518),(1603,1819489987075645487),(1604,120406792102030),(1605,111063963394187),(1607,8486322025257252274310),(1608,1044962122311000233),(1609,13960265903),(1610,106114684625049),(1613,139101174407321),(1614,869289297358069913),(1615,869293695404581009),(1618,1049465169229701254),(1626,12282183833),(1627,69520097636387947350704262),(1628,981893582163132554),(1629,130304208887976),(1630,837765749099683982),(1631,411079377383096146286012089915352784453638),(1633,8080619775119255486618),(1635,8523413684433464967302),(1639,14429937811),(1640,127008761372838),(1642,8523413693779313803398),(1645,11437499272096421175334),(1646,127558852731046),(1647,72544293802866782663671952),(1651,119860056416394),(1653,963870386017198219),(1654,101167352037514),(1655,12550643862),(1656,1121528813870399654),(1657,15101264029),(1658,15503851655),(1660,981896882241519754),(1661,136904298954969),(1664,1859699),(1665,126447528566823),(1666,1035947225669755014),(1667,100616455241875),(1670,11745304711),(1671,14698094739),(1672,1008925627905581208),(1676,11745280145),(1678,127008760193063),(1684,1134992874514653275),(1685,9150593986187641815192),(1689,14429692051),(1691,842269348727054478),(1693,837766299459616934),(1695,9187519004480523149459),(1707,6789199049178161004692),(1713,1135030815786868892),(1717,9335174027362191507637),(1719,1103505618395398300),(1721,1121523315976298665),(1722,123708615549073),(1724,69521389070624137638641798),(1727,10268844167),(1729,118761685573767),(1732,136904298659993),(1734,123159664853081),(1740,11208343687),(1743,128106460790951),(1745,1067455378080784550),(1768,120408268488838),(1769,10537255051),(1770,9150598488137800417432),(1787,100615649910926),(1788,14698274955),(1789,1121523863517593781),(1790,846818694760842776950768074774),(1794,995413729243398294),(1801,15435948079),(1802,75264524642109965081100456),(1804,136905372475561),(1805,136349643186265),(1806,85768417288283),(1807,6862981525173181931655),(1808,702645114417979425),(1813,11807051219837286547504),(1814,1013431426757140633),(1815,106115489980561),(1816,139101174341777),(1817,37782510950181812616658984),(1818,6863017558368784269427),(1820,12550643857),(1821,11745312913),(1823,10537279627),(1826,1121530463808970936),(1832,1121528813870391472),(1834,50478224155869445255217178),(1835,123709555376273),(1839,136905372737756),(1842,123709823778905),(1845,108211921663784335138676774),(1847,1013431426891849881),(1851,10067525770),(1854,26106183779),(1855,1139547611366039761),(1866,16108011631),(1867,5111707020009847434730526491525152),(1873,136343804387383),(1875,6715299469142836846608),(1879,9298140877039728304144),(1881,85766269542459),(1882,79169199677487),(1885,1121528813870317752),(1886,1121498023584923801),(1893,131945757810735),(1894,113643491624268673533354039),(1897,138553095626845),(1904,106111194562672),(1909,106115422879897),(1910,101167352037529),(1911,1080963428250927248),(1917,16107036719),(1919,1139547609419407541),(1925,9298122867041077305433),(1926,136902151053457),(1941,127008090284182),(1946,1135039612752240809),(1947,869298643206906009),(1949,8855504605810728960144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2526287 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x89a12cc0f5131d 0x18cc3c04227833e 0x39da12fc6610cbe 0x9ae3138261943e) (w 0x2aa140c4cf118d 0x190427940ab8106 0x231c13f88aa8527 0x23543b285690e92)) (q (w 0xb0e69d882c84ff 0x1ae430f8429029d 0x53e46a876504fe 0x2c4a0f3c36f03cd) (w 0xfca13fc5190a2e 0x5e44ff42d582de 0xbae511882c85bb 0x20aa186c4bf0d65))) (q (q (w 0x88437743218442 0xd162608568864b 0xb8e294833705c5 0x295a1a4c3a5188d) (w 0xdc40ad434d8442 0xd6653783f282b7 0xd6216ec2d905b9 0x194166435985b2)) (q (w 0xb6416a40658a36 0xcac50c821c86c7 0x88437786ff0e06 0x33cc7168970843b) (w 0x86e110821a86cb 0xde210cc2210431 0x88415c43698442 0xaee11082ba8573)))) (q (q (q (w 0xada1b7c22106e9 0x88415e42b78442 0xdc611088c6857b 0x23221b9c2211599) (w 0x8843a443758442 0xe2611088d086f3 0x235a1c6c22111a9 0x8843e3439b8442)) (q (w 0xebe11088dc8743 0x2cfa1d9c2210d4d 0x88447543cb8442 0xf5611088e087a7) (w 0x32fa1f0c2210da1 0x88408743f38442 0xfd611088fa821f 0x241a1fdc22110f5))) (q (q (w 0x8842ab441d8442 0x11061108912885f 0x24ea1a3c221068d 0x88431d44438442) (w 0x3ee11080fa888f 0x2092225c2211d2d 0x88445d446b8442 0x11be110873488db)) (q (w 0x266a238c2211451 0x884104447f8442 0x120611089028413 0x17da241c2211295) (w 0x884447448d8442 0x124611087b0891f 0x2522249c2210dfd 0x884259449b8442))))) (q (q (q (q (w 0x12961108842893f 0x23da254c221128d 0x88437944ab8442 0xf7611083dc8967) (w 0xba03ec22100f9 0x8842e0402f8442 0x30e11080c289a3 0x126226ac2210dc9)) (q (w 0x88414d44998442 0x138e110882e8537 0x1d2278c2210cf9 0x8840fa40758442) (w 0x76e11081da83eb 0x18520b1c22102c5 0x8841ff45038442 0x143611086ac87ff))) (q (q (w 0x420e1c2210385 0x88408840118442 0xa0611082808223 0x79a0a7c221029d) (w 0x6c14541e78442 0x1c600d80708443 0x15f2145c7850af5 0x6c3e94535960a)) (q (w 0x14f62a18e5e8a73 0x175229fce1f1a75 0x6c15045418036 0x7645268ae68543) (w 0x228c17d8eba8a87 0x152e0c381ae8a8b 0x228a2a7c8b50c9d 0x20fc43188510ca2)))) (q (q (q (w 0x15b63978557914a 0xe241908613134d 0x127e16f80e7093e 0xb6c32f86130571) (w 0x4fc097859c8af7 0x16e651d882c8afb 0x10618c80410635 0x7c619a81f10d1d)) (q (w 0x189c19acd990011 0x43471080930f4e 0x172e38382b08b83 0x5c440787a713fa) (w 0x189c2e5417d82fa 0x5f62e0817d0f4e 0x20411682551005 0x4342ae817d0fc6))) (q (q (w 0x225c187408182f6 0x2ee454e835716b2 0x43413389c9173a 0x2b20bec9f70036) (w 0x20c5f9843b02a2 0x5f445c8267173a 0x200c04081711032 0x5ec3f1855d021a)) (q (w 0x1ffc4d180088103 0x1ffa086c6270102 0xd4040810d0eea 0x4361c988de806b) (w 0x5460f2854b1475 0x5f619e84d507f5 0x1e8c0888b8d0cc1 0x128c3ab874f0e26)))))) (q (q (q (q (q (w 0x39c680846b0726 0x19fc428430f85be 0x160432f446b9676 0xb7c235870b0f46) (w 0x2604004446b8cee 0x226c23580e300de 0xc3e18788731a02 0x11ae486872b063d)) (q (w 0x8a4168818f056d 0xc7c19581cf06fe 0x9d4388871b14b2 0x1c4c0ca82ba8453) (w 0x20b453a8325102e 0x3fc00489fd0f7a 0x1c6415882df01c6 0x204710881f0106))) (q (q (w 0xc7e00d883f02e2 0xc7c135cd3304d5 0x3c344088c9e863f 0x1f8c0b88819063e) (w 0xc7e44587ff02f6 0x25d4288808310f1 0x59226ac719063e 0x135638c84d5143a)) (q (w 0x129e26a8719094d 0x129c26ac7bd0add 0x65407c44a7863e 0x25742de40f98902) (w 0x136442a8c1304c6 0x24ac5da877f09ae 0xb7c1a34263886e 0x150477789508a23)))) (q (q (q (w 0x5b43f14541915e 0x1ffc253854b9032 0xc6c1268792894f 0x129a126c3250da6) (w 0x43a18dc31f079e 0x32dc498410f94d2 0x108440c431f8126 0x1f2c2b582208843)) (q (w 0x17a44b781d901e2 0x3c626d85750ae2 0x762253c18f0579 0x355a043c91f010e) (w 0x2fc0c68c950606 0x24b402787b8817f 0x24bc07b80bf125e 0x1e3479d869a8b03))) (q (q (w 0xd544e580a30706 0x28e07b8581030e 0x1414015854d1c09 0x326c07b892f0146) (w 0x22015c6750636 0x260c68680a3817e 0x24b402780f70056 0xae18d8c9b125e)) (q (w 0xac38c8e310145 0x24b402780f71936 0x28a015c31b125e 0x3dc52540a3809e) (w 0x28e051892c817f 0x138424386230131 0x2423480cb0352 0x24bc496804f017e))))) (q (q (q (q (w 0xc6c07b83bd0056 0x137c00b8c3c817f 0xe04155811f0236 0x62407b892d153a) (w 0x2fc00bc31b05fa 0xe140ff80a2817f 0x28e49780f70702 0x47e206840b080d)) (q (w 0x6344968207040a 0x12dc00b80a30606 0x3dc56089e90722 0x24bc06681c90aa2) (w 0x26ec015831b1346 0x80c100811e830f 0xe442a881870706 0x27a40e48ac1096e))) (q (q (w 0x26ec4d1818d019a 0x28c181892f125a 0xc6c07b802b002e 0x24bc496804f0012) (w 0x143c5c240178636 0x5c232892d125e 0x5e18d892d017e 0x1ffc43181790fc5)) (q (w 0x8b456e822e8057 0x119c09b85128147 0x14dc0508570817f 0x14c419183d08143) (w 0x47e00b85710aea 0x47c54083df0011 0x41c05089bb0d3e 0x1a7c4ba816501ee)))) (q (q (q (w 0x47e34f89748143 0x1fba09bc9bb04c1 0xfc43ec4187925e 0x2449787ff02da) (w 0x1a7c00b8187101e 0x2f44b6416d9376 0x5b449785371576 0x2860508459023e)) (q (w 0x8e205ec0f70b7d 0x5c09b80bd07e2 0x3dc41840bd8142 0x5c05e81230806) (w 0x25d405089bb0d3e 0x5c45640a18d3e 0x47e2ce8932817b 0x76205ec0bd1115))) (q (q (w 0x24e405e41378972 0x2b40e2803882db 0x1a7c3cf40398152 0x8e407b80ad8756) (w 0x2f605e816d002e 0x7220b6c01707a1 0x5940278145019a 0x9ac0b680f7125a)) (q (w 0x2e3a027c0bd0142 0x136c34f8323042a 0x218a050c4db0aea 0xe2066c81902de) (w 0x1a7c26b8a8107f2 0x284041856f0aea 0x2407f89e68143 0x10fc540869f0646))))))) (q (q (q (q (q (q (w 0x28602780bd0142 0x38fc3ff80170199 0x2e3a00bc04f0142 0xc8c5408017154e) (w 0x5e02780bd087e 0x135c54080670071 0x1ec34f88990aea 0x2f402780a1002e)) (q (w 0x116c3208098802f 0x13e042882c8073 0x333c033ca9b0011 0xe8200bc69f002e) (w 0x9f2050c4990d9a 0x253c5f940bd8efa 0x5dc40c80cd8eea 0x157443188030fca))) (q (q (w 0x5be00f8c8082db 0x5b41a9834f1039 0xa7c0358c9c82ef 0x4620c3c16d02ee) (w 0x253208cc2b102de 0x462019cab90066 0x5540af8033116a 0xa7c55c818d01b6)) (q (w 0xce0c3816d02ee 0xa7c01982fd193d 0x552019c16d02ee 0x61c01980d5025a) (w 0x4b45f9403382ee 0x158c33a8ed281ab 0xac2054c0a90836 0x2403f80a90032)))) (q (q (q (w 0xc8449b8bf3025e 0x35405e888107fe 0x5b400d883f01ce 0x157400b8d8d10e6) (w 0x6601987ff0102 0x3b4c2b1841b0825 0x24dc2ae8d8d15ea 0xc843aa8ab10726)) (q (w 0x21cc00d883f0102 0x5b405e83e3002e 0x18c004807f00da 0x18e01987ff0032) (w 0x3b4c13785870029 0x19d44288443114a 0xe2415d81311146 0x18c1688bf316b6))) (q (q (w 0x2f444083ff089e 0x261c073855d1b1a 0x2ac41928713075e 0x20419087550ab2) (w 0x6c41f801710e6 0x1ac01987ff02da 0x305422140158032 0x35400a4019831e)) (q (w 0xce1c0816c802b 0x38c02988670271 0x1e443be85bf0012 0x10a42b185151da6) (w 0xd4c0c68889113e 0x1d544398033069e 0x5c01a8321126e 0x5ec3ff89a315ea))))) (q (q (q (q (w 0xce00a87e302da 0xcac0e38c030d19 0x228c5e683811e6e 0xcc25c84bf0abe) (w 0x1ffc4398af5114a 0xd41d7898702f6 0x5b400a87e3002e 0x14e31b8e328067)) (q (w 0x22944c18cdf0d35 0x16a42b1851500a6 0x18b444f84290b4e 0x110c0f483531392) (w 0x228c0c684bf0cbe 0xb44183830305fa 0x1ffc49b87a30066 0xd40bd8321071a))) (q (q (w 0x5b443980150fc6 0x108c4b44015802e 0x24dc23a8563015e 0xc8423688f1085e) (w 0x227c4fe882d13ee 0xec14388810a3a 0x1ffc61b88a5066e 0x5b40ba87e302e2)) (q (w 0x21444f780151032 0x5a40928049027e 0x1f8c0b6807b02ce 0x20640b887ff02ea) (w 0x3b41584033802a 0x35fc01980358012 0x5d43f181710ffe 0x19ca019c0151032)))) (q (q (q (w 0x30c0c6859f055a 0x8c412d8381113e 0x2f34786882d1772 0x12fc45184e5060e) (w 0x1ffc01984b90ac2 0x20640ba81710fc6 0x5c439816d002a 0xac408b80aa802b)) (q (w 0x99c5dc843b0d7e 0x3b40a2403393ee 0x95468c8eeb141e 0xf82019c0331c76) (w 0x126440851d002a 0x11cc01a803b12d1 0x1d7441e87730882 0x5402483b50642))) (q (q (w 0x214409380331afe 0x206414388810cd6 0xcc1b84035819a 0x33440c851d006a) (w 0xce00a82871102 0xe041a88ed30219 0x37c02b8c8b01c6 0x5a44398965031a)) (q (w 0x1dd4043824b0012 0x3a5449887a717c6 0x227c214801507aa 0xd613b80330fc6) (w 0x250c7698d0f0aa9 0xdc4214889f0eea 0xcc3f1801507aa 0x1263ba85548077)))))) (q (q (q (q (q (w 0x24b41c980e31519 0x240448c2d02d2 0xc9c3b2874f0eea 0x12600a80491102) (w 0xf642e687370f0d 0x20f40f8805d07ce 0x2064092833707da 0x1f8c00a89a302ca)) (q (w 0x343c44080ed0066 0x1b9c3698759130e 0xc9c3b887650ece 0x12468788811da6) (w 0xce45280150bc6 0xd601d803513ed 0xce01a89430065 0x5a201ac7a71059))) (q (q (w 0xc7a024c09300a2 0x176709882d0eea 0x2e3c4978b890d41 0x2f32031c92d01ee) (w 0x228c035c3071316 0x12e40318873097e 0xc4c00d803300ba 0x24bc01186a08067)) (q (w 0x12fc439892d171e 0xec25c806b1146 0x269403340338066 0xce01988510eea) (w 0x12c201dc6790395 0x28ea02ec46701fe 0xe0018d830046 0x19fc001805d1ba1)))) (q (q (q (w 0xcc2ae84b91b1a 0xe4c20d8c928047 0x17600a848307aa 0x1c4420d89370689) (w 0xb4402582b90c16 0x95c18282a10042 0x18e073801b1d2a 0x95c10f89d50455)) (q (w 0x89420d864a80cf 0x24dc1c38595068a 0xae453b87110726 0x7940fd837f05a2) (w 0x37e401180151332 0xcc3ff887301ce 0x19fc42882751a02 0xe1a035c01b107e))) (q (q (w 0x1dc41c98713094e 0x1f8c214871d119a 0x19c44f806b04aa 0x214413a805d00c6) (w 0x8c00a86770cfe 0xcc3ff887301ce 0x19ec680801b107e 0x1f8c21483d480bb)) (q (w 0x95c12a889f1d2a 0x9540a64063802a 0x111c21488190fc6 0x330a035c01507aa) (w 0x257c1ed8467188a 0x3a5458e81e10012 0x19fc6fc889f00d6 0x19dc452867b1a02))))) (q (q (q (q (w 0x12ba035c02300ba 0xc22c81510816 0x18243058669148e 0x30ec15080210096) (w 0x340433f86770036 0x1ac33d830504ae 0x110a001c05d1bf2 0x239a02ec3d517ca)) (q (w 0x22541a3889f0cee 0x20fc01987ff05be 0x8c00188a30036 0x24dc4a9856880d7) (w 0x1ac2cf86610f5a 0x228c16f801500c6 0x6c41f80330ffe 0x19ec18780230006))) (q (q (w 0x1ffc00188a30046 0xe00d883f0066 0xde477082df00b9 0x1ffc00d883f002a) (w 0x8e44f88810066 0x1b143048cbb1331 0x296c76984970ea6 0x220400a8257160a)) (q (w 0xcc3ff80e70006 0x1ae451801b107e 0x2a4c67580571355 0x2ac402bc39319ce) (w 0xc9c3b2874f00db 0x1ffc00d883f002a 0x21cc00188810066 0xf2473e893480f7)))) (q (q (q (w 0x26a413a87530846 0x229433c88510cea 0x1ac44f89ed00f6 0x39c0018881002a) (w 0x20fc01987ff10e6 0x16140cd406b8036 0xee400681bb126a 0x45408881010cc2)) (q (w 0x1b7c38987650f46 0x52c46687570e9e 0x1ac02b82df01ce 0xc440820d002a) (w 0x20fc01987ff10e6 0x1d5403640578036 0x20fc43980570642 0xc01987ff0036))) (q (q (w 0x227c12b802280af 0xd5c71787e30852 0xf54452851d1032 0x220400a837906e2) (w 0xd5c4d840238006 0x5fc0d788e7037e 0x1641d383a51b3e 0x6c12b822d0456)) (q (w 0x12240268cb880b3 0xe9453a88f3090a 0x24c02c8e9503b2 0x8c02b80030066) (w 0x8a433a88e6809b 0x323c116817f194a 0xf5c53a80631d2a 0x288c4288127107a)))))))) (q (q (q (q (q (q (q (w 0x24dc3ac8093011a 0x206428e85650eca 0x20fc00a8023009a 0xc44080330036) (w 0x32ec010402380ae 0x125c1e18a2b0c12 0x2c1452d803b0d02 0xee451801b04ae)) (q (w 0x360c6528c6f035d 0x1bdc452404d8036 0x9544cb87e310ee 0x1d94049804d045a) (w 0x227c0ec8e95071a 0x363426788a30076 0x542ae80230972 0xc44080330ffe))) (q (q (w 0x1abc68086228007 0xc00d81d909a6 0x336c16885da8047 0x19e44288675140a) (w 0x20fc44a8195160a 0x20b470983250e26 0xee00d80230006 0x12bc168839303d5)) (q (w 0x13607180510576 0x113423683e506e5 0x1324266804d0962 0x3b4c1bc850d0972) (w 0x1c4c3bd803b114a 0x5444083250742 0x65470980330ffe 0xc4168023112a)))) (q (q (q (w 0x294a01dc01b107e 0x1bc25884b508ce 0x1c4c3bd804c80af 0x13602b83250742) (w 0x145458380bf0011 0x140c1b8841b1032 0x12e45e483db07aa 0xcc3ff8015009a)) (q (w 0x8c44a81951c26 0x6c41f8003105a 0x2292011c03b00de 0xec011804d8cee) (w 0x1b545ba8b7e8047 0x16bc2dd88190cfe 0x2c1460e85031da6 0x1f8c214889f1dc2))) (q (q (w 0x103c20b88c500ee 0x1c0c20d8ab10726 0xc941ea83710eaa 0x1ffc41f80150642) (w 0x21cc3298003105a 0xcc0118d8d0036 0xa2c21e40238aba 0x2c143e085350b5e)) (q (w 0x20b401189f71c26 0x632011c01b0006 0x27dc70989c91e6a 0x5448788a506f2) (w 0x228c2678003105a 0x206401987ff0046 0x1c2c59d867a8077 0x574317867a80af))))) (q (q (q (q (w 0x19fc42880570f46 0x59448780e3114a 0xb7c01d88810266 0x8c451801b107e) (w 0xee40c80330ffe 0x34c1c480b90f25 0x1a1436d81d10e12 0x14bc39c80530f06)) (q (w 0xfa423d81bb0e76 0x15940ae86610772 0x1e8c08981150d66 0x133c16f86dd0eca) (w 0x20b400a84f900ae 0x8c45182df0006 0x6c41f80330ffe 0x21ca029c03b0522))) (q (q (w 0x324017859f19ba 0x19d45ce88a50fc6 0x178470985df031e 0xe3459d82bb13ee) (w 0x20b400a855d0e16 0x8c45182df0006 0x6c41f80330ffe 0x220440c803b069e)) (q (w 0x1c241c4402f80a6 0x6ec39d82750f06 0xefc1f4851704fe 0xc9c2b2815d0cc2) (w 0x1d943d181150d66 0x14c440802f0dba 0xb7c001882d002a 0x228c267801b107e)))) (q (q (q (w 0xa4401987ff0046 0x18bc414402f8076 0x19e44528ed30ad6 0x6c41f82df002a) (w 0x1ffc01188a3099e 0x214433f88510066 0x2b4439402f805e 0x206401780e301ce)) (q (w 0xcc3ff801b107e 0x2b9c6178d2a805f 0x14741b88e131e56 0x20b400a855d1102) (w 0x8c45184cf0006 0x39c43980e3005e 0x6c41f80330ffe 0x11f45f684f68077))) (q (q (w 0x384c7958ae70cee 0x132029c82d13ee 0x157401d8053088e 0x228c2678003002a) (w 0x21cc071802f0046 0x1ffc00d883f01ce 0x19ec440403b8066 0x15e017851d00a7)) (q (w 0x166c43983930295 0x19840c7859f19ba 0x1c4c3a788c10576 0x384c3b887650ed2) (w 0x20b402b83710aca 0xec26782df0006 0xcc3ff80231146 0x15e00a801b107e)))))) (q (q (q (q (q (w 0x126c15d894510e5 0x384c3b887650e26 0x20b41b885651052 0xec26782df0006) (w 0xcc3ff80231146 0x340400a801b107e 0x134440400380ae 0xbc001851d0a52)) (q (w 0x12ac57086608007 0xc00a87250f46 0x16142d540238ca6 0x19e44288cdb036a) (w 0xfa4452873b0f06 0x21c4359862f076e 0x230449b865f0cc2 0x1c94394872d0e16))) (q (q (w 0xc431801501f6 0x84c6d1882c805f 0x1aca019c231031e 0x1c2c49b80230836) (w 0x20b2011c0150e22 0x336c0c782130bae 0x3ec44f80230462 0xabc0018863002a)) (q (w 0x2744416403b8316 0x19e4428404d9c26 0x155a01dc03b00af 0xec02cced30cfe) (w 0x194c157802f0956 0x16201dc003002a 0x194c017818d0016 0x218c00a80fb113e)))) (q (q (q (w 0xee01d82af0006 0x8c430685b30099 0x5432982af0956 0xcc533404d8006) (w 0x18bc452869b0cf2 0x13420d88d30c5a 0x227c28a80230076 0x194c15784ab01f6)) (q (w 0x5401781630656 0x255a011c00310c6 0x18c41db81b903e6 0x124c23f83e90c66) (w 0x8c1fa839b0886 0x8e0018863002a 0x214428c874319b5 0x229433b86791102))) (q (q (w 0xc9438986330c5e 0x15da017c4c70996 0xd0c05d8cdb0b06 0x1cec3bb85230a32) (w 0xce0c286c90e7e 0x9c415c8b7d0c31 0x19740dc83390066 0x28c41c687a3005e)) (q (w 0x12e41928713075e 0xc43184c70996 0xbe0f984bf10e6 0x167c2fa860d113d) (w 0xce20d82310cba 0xc943898cdb00ad 0x225201dc62f114a 0x107c124819503b2))))) (q (q (q (q (w 0x79c01d81b30536 0xf8401986550c66 0x21cc24981f3005e 0x12fc26388630956) (w 0x1e8c39282af0006 0xbe25c8653071a 0x1d2019c3330699 0x29c462a403b8e9e)) (q (w 0x15e2f68326809b 0x18bc00085890939 0x1d3c28d837908a6 0x16619387650f86) (w 0x1c3c4bd857b0941 0x63c15d40639182 0x12741d8801280d7 0xc841b883d50eaa))) (q (q (w 0x106c1188ada8027 0x1d61b581b680db 0x115a03dc32b0c21 0x236466d407f8256) (w 0x162040c59f0cc2 0x1d41664059897e 0x1c5c1c68725104e 0x23647f8087875e)) (q (w 0xc92054c23b0435 0x3b2c10d40ab8ada 0x2be17382d4815b 0xf2a05cc13710e5) (w 0x1f3453183f70972 0x2ee21b85a3152a 0x167c5ea88c30cb5 0x18bc30586070462)))) (q (q (q (w 0x2f54570865a817b 0x1efc3dd872f1182 0xccc05e85c50d16 0x63c04040bd8c5e) (w 0x7646688bf90972 0xc341db825e8103 0xb6c43e8a7d1d9a 0x76443940bf910a)) (q (w 0x32625c84bf0187 0xdb41c440cd81f6 0x762069c2751266 0x76c44540d58692) (w 0x20fc16d808081b7 0x37e47f88a48103 0x222a042c0850f29 0x17207dc881139e))) (q (q (w 0x1c54235402f805e 0x7dc21a410d8e16 0xb941b58b570bfa 0x2f2089c5a105c2) (w 0x44c1ee40bd9cca 0xb441b741139246 0x208c3b186aa822b 0x17cc1cf4117886e)) (q (w 0x190c180866c8233 0xb5c1228368825f 0x4e6025860a826f 0x22920a2c4dd1281) (w 0x18b44c44087810e 0xe001888a829b 0x5460ec84d308f1 0x13da0aac6411651))))))) (q (q (q (q (q (q (w 0x2b9c23e8a47034a 0x27a0aec1d913e6 0x1f020afc4370eda 0x2c1400d8d0100ce) (w 0x5600a888a80cf 0x58e5308a8b19f5 0x11520b6c49f0fe5 0x304295416f8892)) (q (w 0x170c1318a610a66 0x144442b4171886e 0x5d642788530fe6 0x57e29e83cf02bd) (w 0x168c0ea840d17f5 0x10dc131892b0ae6 0xdc408080b882ef 0x32f205cc321126e))) (q (q (w 0x24c404987a7066a 0xe0403d81648203 0x336c15e82d101c6 0x1fc30d407b84ea) (w 0x1dc07c86d480ff 0xa5c02a810081f3 0x16dc47940559262 0x2645bb86410506)) (q (w 0x31415d822105a2 0x59c0b480e300a2 0x266416848100ee 0x11f46168a1d096d) (w 0x7641d2869f0c46 0x216437b8852818b 0x4220bdc84b0fae 0x24c12b824b044e)))) (q (q (q (w 0x63417f8dfa8127 0x42670c85af0c52 0x22143fc82df008d 0x5fe58e8008808f) (w 0x1ea0c3c4c5093d 0x62e19287131a06 0x62c0ba84b912b5 0x1544168e9512c2)) (q (w 0x5d633a801b0cee 0x62e74a818b10a1 0x52e451814b0ffd 0x15c20bac1750005) (w 0x5d2052c4ed014a 0x7520bac003145a 0x66e21c879d0106 0x110c20d84b90ae9))) (q (q (w 0x1e242d082df0bfa 0x62c41641a5871a 0x39bc4b841a98202 0x227c0d287fe835f) (w 0x6a433d41a59146 0x265443c41a980de 0x1f9c07880f902ce 0x3a54192870306ca)) (q (w 0x3c600d8055105a 0x28207cc7e70a81 0x228c44f8849046a 0x225474a8195034a) (w 0x3c407c83cf10e6 0x6a402a882d0316 0x2860ba80030036 0x3c653084e902c5))))) (q (q (q (q (w 0x1c0c04c807b10a1 0x15474a83250e26 0x1f9c4168d030036 0x3c400d848b00aa) (w 0x206428488808133 0x2d1429c40f9914a 0x264050416382ce 0x28600181750133)) (q (w 0xc0bac17102ed 0x5b442b40a18142 0x20b20b6c873058e 0x8340f14177834e) (w 0x69610682688317 0x20b20d3c20d1171 0x8340d6419f833e 0x6b61068a0a8353))) (q (q (w 0x2f020d9c20d16ed 0x83450341b7841a 0x6ee1068a988373 0x331a0e2cce71059) (w 0x83466a41c7841a 0x72e69b882c8393 0x20b20eccd751059 0x83447741db935e)) (q (w 0x796649882c83c7 0x20b20f3c6211059 0x83470a41e98a7e 0x38610680e083d7) (w 0x20b2002c20d0009 0x83457941f19342 0x7de10687c083e7 0x20b20fdcd731059)))) (q (q (q (w 0x8343d442019136 0x81665c882c8407 0x20b2103c9311059 0x83419f40218042) (w 0x246048882c8427 0x20b210acc911059 0x834247421f8496 0x8a6106897c844b)) (q (w 0x20b2012c20d0049 0x270c416408b8116 0x8b610688ae8457 0x20b2117c20d0f91) (w 0x83427142359196 0x8e6532882c841b 0x20b2122ccbd1059 0x28c4164227844e))) (q (q (w 0x9264e3882c8147 0x20b2024c0491059 0x24c416424b98fe 0x406080882c8127) (w 0x20b20bfc17f1059 0x214416405580aa 0x436086882c810b 0x40212ac01710e5)) (q (w 0x19ba02ac05500de 0x30a12bc5b517fa 0x228a061c4b90982 0x12e40d7862506ea) (w 0x19ec4528a6101e2 0x12720d7c0030cee 0x5b4023807b1a3a 0x256c11184b910e6)))))) (q (q (q (q (q (w 0x6bc4b08a2d0182 0x1c4c19087551a02 0xc0508675064a 0x1ee5a18110808f) (w 0x1a0208dc0ed0235 0x12020b6c047035e 0x162c2e381d300f2 0x1841f6879309fe)) (q (w 0x29ac19b812704e6 0x1ed41d7881901f2 0x1c0c190875d071a 0x229444083250da6) (w 0x6203cc89f0fc6 0x52c17481110726 0x661b287ff0c4a 0x11c0cd88a300f2))) (q (q (w 0xc9438983210eaa 0x21440b680c510e6 0x44600180a1035e 0x86a0b1cdd302c5) (w 0x1dc22184a3056a 0x12e4118859f0726 0x2b4c2d181d51146 0x24c49586a90ae6)) (q (w 0x11c0888093886e 0xc9438183210eaa 0x6bc0b680c510e6 0x1e2062c0030142) (w 0x214406281090916 0xc050819b035e 0x5d404c4079808e 0xe541e040998006)))) (q (q (q (w 0x2bb401684c3084e 0x171c41b804512d2 0xfb427f831d089e 0x49c139826f0682) (w 0x206407c8a6b066e 0x227c00c88a51102 0x1ed41d087e31146 0xc843ae8755071a)) (q (w 0x6bc19286d30e26 0x66c12a801710a2 0xc03c80470132 0x640b880928033) (w 0xc9438183210eaa 0x11c04c82550006 0x152c3ff401980f2 0x66c00c848b014a))) (q (q (w 0x63200cc0790006 0xb62d78a450d8a 0x16c401682f31cbd 0xb60ba8b051e6a) (w 0x4042ee896102c5 0x3bec33b82491466 0x1292023c0030032 0x63c440839308a6)) (q (w 0x30b4439807981c6 0x88c0b482450282 0x340451982070202 0x3a5442882751df6) (w 0x191431540938032 0x67c0c6859312de 0x87c1108c2d15d2 0xd40248101048a))))) (q (q (q (q (w 0xc77d8a33040e 0x3c434040359d2a 0xc02380350126 0x108445240198032) (w 0x57c44088511146 0xc00c80c102e2 0xbf406b811a806b 0x290c0c680890012)) (q (w 0x15cc04f825d006e 0x10dc131892b19ea 0x16c479a817502de 0xd40ba86750cf6) (w 0x6401680190006 0x6600d883f0006 0x434071812503b5 0x24e411f402d9676))) (q (q (w 0x5ac03b8366806b 0x70a01bc125062e 0x2dc13d833b0466 0x169431b890d0576) (w 0x110c1ba839b0e26 0x213c0ca85e1064a 0xdc126404785b6 0xaec07180eb006f)) (q (w 0xc943898195121a 0x178416d81c3046e 0x3ac11b80368127 0xaec0e182b701c6) (w 0xde2f083250e26 0x10dc51981d50ae5 0x12a407583f28133 0xc54050c195057a)))) (q (q (q (w 0xbc401f820a814b 0x185a062c84f0f1e 0x31413a832f0142 0x248c09b83dd052a) (w 0x1c0c1c68725047a 0xe843cc83250e26 0x75c05b86fc8143 0xaec01f800f03da)) (q (w 0x1e3c1788cdb056e 0xcb40c8403f832a 0x213c13a832f19b6 0x2de11e84f1007e) (w 0xfe11e803f09e1 0x12a415e800f0d79 0x185c36381950f1e 0xb4c020831903a2))) (q (q (w 0x8f405b836d05ae 0x300a007c27504aa 0x11342c6848d0b3e 0x38c25a84b10726) (w 0x1dec1928713057a 0x1a940ed40c58742 0x183c39280e30e2a 0x31206bc333059a)) (q (w 0x3c643980c589c2 0x22740508807032a 0xf7447f8b3305a2 0x9d41c687250ca6) (w 0x3ac02086bc81f3 0x42625982bd0952 0x1c9428d819d06f1 0x292086c38d0f6a))))))))) (q (q (q (q (q (q (q (q (w 0x11fc178829505ae 0xc94389870307f6 0x13bc0aa891a814b 0x46e2ce834c8223) (w 0x8e20a0c4bf0025 0x8ac3cf415f99d6 0x5b6123847e82c7 0x23e42b388e500e9)) (q (w 0x1b4c4ee872282df 0x5c6199872f0e26 0xaf20c8c43b1189 0xaea0cdc0eb0326) (w 0x95c338419d92f2 0x8f42fc419f89de 0x70e09e81da835f 0x248c09b82d301d1))) (q (q (w 0x146c1ae40e987ba 0x3aec1848ebc826f 0x6443141d189de 0x21e043886283a7) (w 0x47a0eac2af00a9 0x47e00c81250266 0x59c071812501a5 0xd8c40c413382d2)) (q (w 0xb4407841d78ffe 0x2dc3ff80a1032a 0xe34392889f112a 0x218c3cc82750e26) (w 0x1c0c1d081d510a2 0x194c00c8e95064a 0x227c48c8b331146 0x754431838d0e4a)))) (q (q (q (w 0x28634180191d2a 0x225400782db007d 0x1c0c1c68725113e 0x1e6419286d30e26) (w 0x74c0ea8e950742 0x3e05088510d06 0x6444f80f90aad 0x3a541c68725055e)) (q (w 0x214400781d303aa 0x6540848254807f 0x225401f81710666 0x3c4288275114a) (w 0x1c4c36981d503a6 0x3e74a83250e06 0x57a01fcd890ffd 0x36c44f40a18496))) (q (q (w 0x340411188731146 0x1e4444040b7801e 0x39c1ac804d1032 0x21cc16d87ff05d2) (w 0x88c51980b712c2 0x74c0078d011146 0x28cc0a840b790a2 0xd6a06dcd011796)) (q (w 0x206407d8331024e 0xb64073804c81e3 0x3c412587ff1b1a 0x1cc33b887308a6) (w 0x74c42880b701b6 0x13605b8a2d001e 0x34c2808045014d 0x954190875d11c6))))) (q (q (q (q (w 0x30b2022c3a10f32 0x5a4122806f00f2 0x9d451982070202 0x136026825510a2) (w 0x5a40928e550489 0xccc13a8a33040e 0x134452885110c6 0x8f4255404d8032)) (q (w 0xe3439282af113e 0x3a444f40799df6 0x1e6413a838d0e4a 0x1e43298efb0742) (w 0x640e986830afe 0x1e6428804d001e 0x74c44f808d1149 0x13477d885100f2))) (q (q (w 0x220403f804480f3 0x19dc12a83a10f32 0xc9438982750336 0x15fc0e9885104aa) (w 0x1e40268efb001e 0x11600a8078801f 0x3a8c01fc2d9007d 0x1c9400c8e2b05a2)) (q (w 0x3c0268efb071a 0x56c022885103a6 0x1b4c03c81d310a2 0x13477d83250e26) (w 0xe9415181e0801f 0x912026ca33008b 0x222a035c0e300d6 0x3c33a4079819a)))) (q (q (q (w 0xabc74a80aa80ff 0x228a046c01900fe 0x74c751889f00f2 0x1ac0b34079811a) (w 0x5403c406b82d2 0x139c22f80dc80f3 0x21604286410a76 0x1632046c07f1149)) (q (w 0x17c444a8199072e 0x148449086b70b92 0x1b4c03e8241079a 0x209c1d0877b064a) (w 0xb3416b82d30666 0x39aa053c38d0e4a 0x17c43bb88950566 0x29c1e68c0d0082))) (q (q (w 0xe843bd83250da6 0xb341698333104e 0x23444f838d0e4a 0x194c428800f1d2a) (w 0x1f8a053c1d300f2 0x3b4c40c87ff010a 0xccc03e84910a52 0x1fc0078033113e)) (q (w 0x214404680a700f2 0x179447c407d83a6 0xccc29485e70f66 0x20640508100810b) (w 0x2144157804d010a 0x23405381d300f2 0x136445889f00fa 0x214403cc0df113d)))))) (q (q (q (q (q (w 0x13403ec1d300fe 0x8ac080404d802a 0x1ae519806a810b 0x1ffc0a5807b0cc1) (w 0x1aa03dc87305d2 0x228c32887250e16 0x74c4288ea3114a 0xcc3ff406b80fe)) (q (w 0x124c1688c62811b 0x64276824b0b3a 0xb640b687ea8143 0x46c4558807088a) (w 0x64050808d100e 0x1fc0e9804d10a2 0x163c315408d80d6 0x1246b780a30f42))) (q (q (w 0x13b46c4816908de 0x126519867b02a6 0x13fc3f183d70add 0x1c94393875900c2) (w 0x147c024812703ae 0x21419988811032 0x23474a88a50cf6 0x3c03f81d310a2)) (q (w 0x395a007c04d00d6 0x1e40e9404982aa 0x3e03e800e80c3 0x1ae3f181731031) (w 0x40403587bd03b1 0x74c007804d010a 0x1262768048801f 0x214400c823d1c55)))) (q (q (q (w 0x3bec03f838d0e4a 0x227c007c1d3001e 0xfa03cc1d31d46 0x74c026800f05a2) (w 0x76a007c89f00f2 0x5fa01fca33048a 0x136519806f1912 0x1e60c782310585)) (q (w 0x7a4652804b0c11 0x2c15786030586 0x1c2c016404b801e 0xb651982db04ea) (w 0x1c941b482310095 0x74c45182db005a 0x58c04b402d90a2 0x340400c82010cee))) (q (q (w 0x2f94186404b85b6 0x1c44389893700d2 0x2c161818f19b6 0x74c16d8851001e) (w 0xfa437c801080fb 0x159418681b5076e 0x24dc034890d10e2 0x1cb4397870b1182)) (q (w 0x8c41b487250e52 0x15fc13a83fd00fa 0x2144016888b05b6 0x12c439401183a6) (w 0x228c01681d30022 0x19d40078099002a 0xb6060800e8023 0x1d2a025c54914b9))))) (q (q (q (q (w 0x1a64278343032a 0x83c471812502c9 0x1a459d8cdb01c6 0x1c4c16d84930d06) (w 0xd7c11b8233064a 0x1a60a381d30022 0x21343eb803500b9 0x21cc33b80be806b)) (q (w 0x15fc2f182af0102 0x83c0c288e30256 0xd41968cdb0326 0x2a4449b812900d2) (w 0x1c4c1c687a30032 0x8dc1198231064a 0x3c249801106be 0xd668081d305b6))) (q (q (w 0xb6c01a802f0411 0x3c1c687250032 0x19d40e9835f0462 0x4039402f9146) (w 0x3404011808110e6 0x228c3658675055e 0x222c42888a30192 0x640178e130bc2)) (q (w 0x30400a801103a6 0x2f2445e4011801e 0x174429381bf033e 0x165c11481eb045e) (w 0x1b423f402f8b5e 0x1e423f403587aa 0xc94389800b19b6 0x92c40c405d801e)))) (q (q (q (w 0x222c03a87ff0a4a 0x17416c83250da6 0x1a633a885103a6 0x192466d82d11c89) (w 0x7ec2cb818d031e 0x1b62d7800b1a02 0x238c095867710fd 0x64c196820f190e)) (q (w 0x336c249847f032a 0x1a443183250e26 0x10203cc01910a2 0x12a405286bd06d6) (w 0x12cc062887301d6 0x1c0c0ca82bd0ffe 0x9d419286d30e26 0x225403ec2d905a2))) (q (q (w 0x64431807900ff 0x19d4034801110a2 0x218c01a888a80f3 0x271431f84b905a2) (w 0x1e42d7802f1a02 0x3c157801900d2 0x38c01f40358022 0xfe66d8b3b031e)) (q (w 0xda420d82310469 0x1c2c49b87250ad2 0x218c519803f0e22 0x12e44288e130032) (w 0x3c0088675054a 0x2440c6403f855e 0x2c42168a490c0e 0xb643ff84ef0ba2))))))) (q (q (q (q (q (q (w 0x384c44582a5007e 0x3c005801910c6 0x2ac201ac0350022 0x21343f980e7033a) (w 0x1c4451c87f8807f 0x21cc01f806d14fe 0x21546b585d11792 0xf1416883010cee)) (q (w 0x192458f8e450972 0x8540c78393031a 0x34042cb802f0b2a 0x442d7800b055e) (w 0xd601a8675001e 0xfe428805d03a5 0x124c3f0804b13bd 0xfc43189ff032a))) (q (q (w 0xd4007801919b6 0xc94389838d0e4a 0x1db4759403f90a2 0x1b4c03a87ff07f6) (w 0xd400782d9064a 0x64428803f10c6 0x214401f886300fe 0xd445f80110032)) (q (w 0x7440ac403f8cea 0xfc2d78967150a 0x2c1578019006a 0xb400a8011001e) (w 0xabc00c85568017 0x2c1c687250023 0x2c0438850805b 0x1f40b840358032)))) (q (q (q (w 0x214443188a5112a 0x64192802d006a 0x384c06b403f8016 0x64431800b114a) (w 0x474440404b90a2 0x30746cf875f0b72 0x106c47a81e507ae 0x92c40c852902de)) (q (w 0x12c51982d90ffe 0x218c428800f055e 0x384c00588a50032 0x12e00a803f1116) (w 0x5940718ea31675 0xc943898681023e 0x17642881d30016 0x174034c53d00d5))) (q (q (w 0xd44288133009e 0xd6025800f03a6 0x12cc02084a90d79 0x22540b88333032a) (w 0x9d4431819b114a 0xd401f825510a2 0xc9438187130da6 0x26201ac00b0032)) (q (w 0x3c02580351c26 0x94409c8020806b 0x1a2c0a68b0a8043 0x10b430585c507ee) (w 0x1faa01fc1110716 0x48449c86c90486 0xf841ea85191e16 0x92c01088070836))))) (q (q (q (q (w 0xcbc2ce832d0462 0xabc00c836f08fe 0x74c428838d0e4a 0xb433d88871126) (w 0x86005800f006a 0xfec482814906e1 0x16744108d290732 0x8416c88070496)) (q (w 0x1b8400c8893110e 0x74c428800b071a 0xfa010c0350cf6 0x1c9416682d10f6a) (w 0x3c0168035071a 0x8419988270462 0x1fe201fc1d310a2 0xcc01f87fb021a))) (q (q (w 0x74c016867b0042 0x2292010c851006a 0x2c008403f8016 0x4405087fe8023) (w 0x840e9803f0066 0x2144005838d0e4a 0x8608688808023 0x222a020c0350cf5)) (q (w 0xb401f80410042 0x1ffa010c1d310a2 0x2fac16887e30092 0xb401f8033059a) (w 0x214400881d30042 0x461c68725006a 0x8612a8195006d 0x264016c0150021)))) (q (q (q (w 0x12e44954033801e 0x3c42c8857008e 0x74c019802d0016 0x228c1998092806f) (w 0xdc44a8255114a 0xcc008800b03a6 0x841688048806f 0x14f444a806903ae)) (q (w 0x6429e859d10a2 0xe343928035001e 0xcc01b81d30016 0x152008c011005a) (w 0x4600882af1c26 0x293a010c4090a25 0x16c472f8b4905e6 0x228c0d58596805b))) (q (q (w 0x1c2c4608cdb031e 0x4416687250e52 0x2c4528ea31a02 0xce00a885103a6) (w 0x13f427d804307b1 0x2e3c361844d0e8e 0x12e426384cb07d6 0x146c19380650d1e)) (q (w 0xd6199867b1102 0x386c01bc05700a5 0x1d644c38937006a 0x194439287270e5a) (w 0xd644588a305b6 0x228c1fe82db006d 0xfc01a88731116 0x5401981d310a2)))))) (q (q (q (q (q (w 0x25c54580bc8067 0x218c00780110b62 0x2c45288510032 0x19ec1d280ba806b) (w 0x2b7c2008a00806f 0x1ec49589710972 0x1d3c4608035006e 0x1c94394896d0e16)) (q (w 0x155c45186cb086e 0x16c400c82af10c6 0x3c00580110066 0x1f8c0bc87fe806b) (w 0x3754275806a806f 0x5c431843712da 0x6401985b1006a 0xce00780110016))) (q (q (w 0x8201ac177187d 0x1052010ca4708c2 0x16bc56d8c1d039a 0x1ae42738990807f) (w 0x3442020c41b148e 0x944480818d025e 0x10e2d789cd0232 0xaa427984090a9d)) (q (w 0x16540268975007e 0x64680868119e2 0x16bc01a81f9055e 0x28cc4118011044e) (w 0xd6005800f0066 0x440e285930b71 0x33ac0b4403f9466 0xc2c14e862b007e)))) (q (q (q (w 0x1904273847d1c8a 0x19ec0218a471322 0x7e45198227006a 0x3c00582af0032) (w 0x14a01ac0110066 0x214445281371a02 0x222c00a81f710c6 0x2c1578019006a)) (q (w 0xb4008800f0066 0x3c00580110066 0x81a007c83f0017 0x28cc0078411048a) (w 0xb651989248023 0x1bc3cb81c30011 0x79c4ca81f08067 0xb65b68033005a))) (q (q (w 0x812008c011001e 0x5144744033916e 0xfe47f8112806b 0x242c0dd80cb0371) (w 0xa240dd4043820e 0xfc44a404781fa 0xe343c48851113e 0x440e988a3034e)) (q (w 0xdc26a8008807f 0xde0b48c7b01fa 0x20c0448a3f00d5 0x17c01bc88b006e) (w 0x2db40e9800f007e 0x38c2ad403f801e 0x298c6388a7b13ea 0xe4c02188731a0a))))) (q (q (q (q (w 0x1aac20b867512c2 0xfc4458437022e 0x39470983210eaa 0x1f42024c011001e) (w 0x1c9417380af012a 0x3412025ce13071a 0x170c49582bf09b6 0x228c51f804b0ffe)) (q (w 0x20c044888b086e 0xfc42880e50092 0x12600881d3001e 0x1260248b6d001d) (w 0x2db400480fd1165 0x13604484328097 0x15cc5fd837b1825 0x12c21b892b0182))) (q (q (w 0x12400b883f009a 0x5e0058019007e 0x1c0c03b80830901 0xc940c789751bee) (w 0x4477d87610012 0x5c68086cf13ae 0x16fc40c403f80de 0x2445280fd05c6)) (q (w 0x275c064867710a2 0x228c037800f002e 0x21cc00988808093 0x15fc0088efb01aa) (w 0x5c06480491a02 0x181416883ca8097 0x150c0ae860105da 0xe940838bf9096e)))) (q (q (q (w 0x13e3138a3e809b 0x21cc000851d1032 0x275c680857f009a 0x3c0e9804b0192) (w 0x228c0248881002e 0x12e33d80499116 0x8cc11b821104f1 0xccc37680570ee2)) (q (w 0x3b4c45280b90aca 0x218c00588511102 0x13600c80110192 0x156c20b80e313e1) (w 0x19d402640538112 0x228c0258049002e 0x283448f40499116 0x12e08380311856))) (q (q (w 0xf7403b8c7b0de1 0x644238853015a 0x13677d83250e06 0x1564768431082d) (w 0xe4c24e8c7b05d1 0x74c056807700aa 0x63c3aa87031102 0x1d84190832510e6)) (q (w 0x4477d803f01aa 0x5c68086cf0092 0x2f4452403f801e 0x5c21b86770a5a) (w 0x12401f885103a6 0x1ffc17380ba80ab 0xec24e4057874a 0x1f341c988810ffe)))))))) (q (q (q (q (q (q (w 0x15c43984f5071e 0x258412984b918b2 0x10dc0e980550d02 0xee00b8049007e) (w 0x63c1688eed0de1 0x211c429804d07ba 0x19d400880610032 0x297a01fc00f0076)) (q (w 0x8ec52887b30b22 0x15bc04487e30012 0x1d7c1eb86ab152a 0x22045358819114a) (w 0x33d44b6885110c6 0xfc21b867b0b62 0x64007803b0cea 0x228c02480170022))) (q (q (w 0x100c2288122802f 0x74a01dcb6d009e 0xec2ae8b6d006e 0x5c41f8019006f) (w 0x18400840178016 0x1c8473f869a8077 0xfe0c685d3139a 0xe422d82c10961)) (q (w 0x308c5e486410cde 0x12660e84148073 0x9b43b580711281 0x3f4510404d886e) (w 0x2adc05680770012 0xf741688e35031e 0xbbc5b6806f113e 0x69c1928703001e)))) (q (q (q (w 0x21ca027c0170022 0xc5403b84d10086 0x2adc10b80ad0c5a 0x248c1688e35031e) (w 0x3c1778b6d07ba 0x440d383250e06 0x74c44f804f002e 0xec428404390a2)) (q (w 0xea021c0430077 0x37da01dc0430cea 0xd841688077175e 0xa3c12c404387ba) (w 0x12e42608eff0fea 0x285c02288730026 0x3bec2bf801910be 0x3c03986750022))) (q (q (w 0x2b9a027c0170076 0x60c2e74055820e 0x167c3c18787035e 0x12f425d86710e76) (w 0x15443980130972 0x248c1f782d1146e 0x194c008823d07ba 0x5c1c687890afe)) (q (w 0x19dc33a8683113e 0x13c01d800f00e6 0x4e44580111df6 0x5ec0a788ff110d) (w 0x16742be8e3f196a 0x114439806f1246 0xec5b680090112 0x3bec0e98321126e))))) (q (q (q (q (w 0x640088639002e 0x4e44f800f0026 0x8f407e80430649 0x4477d81d30087) (w 0x4e009889f001e 0x1546808d3f05d9 0x140dc40458096 0x19d45b68011020e)) (q (w 0x344417d8cec800b 0x255437a850703e6 0x384c00283d50836 0x316425c8b6d0022) (w 0x5c0078677054a 0x215401f40058026 0x142d7837717ae 0x19d433b8c591a02))) (q (q (w 0x5c0078013054a 0x3c2cc8680800b 0x20c75a8360807f 0x3f409e8df700ee) (w 0x384c19281d3007e 0x1400786810022 0x27544e681a4807f 0xbcc6fb80210106)) (q (w 0x31ac5e589750012 0x1a04037803f06ee 0x2db400880191a02 0x1400b8013001e) (w 0xe4216855a8043 0x2db408380310012 0x106c65a86b88063 0x21cc00489950a0e)))) (q (q (q (w 0x8433d84050062 0x4c0078b6d000a 0x384c00b8321126e 0x2db400880470022) (w 0x391201cc021001e 0x27fc1688ebb0526 0x1b642b287710e5e 0x15f45f98cb50fae)) (q (w 0x212c004851b07a6 0x2db4008801910b2 0x84202867b000a 0x4c01c81f9001e) (w 0x151a01fc1d3002e 0x19043b88e450e5e 0x10ec52380410fd6 0x39143978114808f))) (q (q (w 0x11c32087710666 0x2240248a470082 0x440e9803f0012 0x8433d800516da) (w 0x7e443985af001e 0xfe00b80130072 0x4b42ce836f10c5 0x12243b880d10e5e)) (q (w 0x291c02084631322 0xb4417c818d139a 0xfc07e89b30512 0x28d401c81f910e6) (w 0x6400280210cf6 0x222c00b800f0026 0x1340608680800b 0x1401d8017001e)))))) (q (w 0x7cc3348cec8027 0x35e40d18c1d14c6 0x10140188b0b0a0e 0x3c5b686750cf6) (w 0x4401d84370026 0x7c017000a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,284757040223120367769810034720),(1,1835201),(2,15033909280),(5,1523767),(7,15436562464),(8,1523758),(10,1835041),(11,2031802),(12,1581242),(13,1581239),(14,1121515067826962569),(17,36574249231379782783402039),(18,8523413693779313754159),(21,105563317993505),(22,15436537902),(23,76473745654668521614262319),(25,69521278372105709755088942),(26,623997044324401698825708150899),(27,105565600014369),(33,55313780099094190745837600),(34,1121523315238166675),(40,1728663),(41,1540345431098851415),(44,37783396492990288990232608),(45,114362967793803),(47,9150666050926625734753),(49,1042382087327481035551121268758),(51,1121528813870129267),(55,1794187),(69,1035930730847363118),(79,9150598490337226391704),(84,91277957957360535644282894),(90,10335993995),(97,127000103297049),(108,869294244422115472),(112,8486470650642897723439),(119,102816686727334),(135,47152719195987749414592572),(140,9187564043225643221106),(148,4058576460981360394257),(154,7121285483450149871763),(160,299616250183119063824875577376),(167,2810220603309908593913947155881702321113718816),(171,9298276029016866521177),(176,84672462856327),(186,132506588029121),(190,37782990583538277941485594),(192,127006143307822),(195,4464630040273837547545),(197,94569476735023),(200,16174858385),(203,13960044683),(210,7084346956007787855919),(212,1035920284480225327),(214,7084382987553854324783),(216,8043645193034236928064),(217,8855306451275012505647),(219,8560329705972183662639),(226,119860056113198),(227,8523413684433464639535),(228,8523413693779313475631),(229,842264400186425390),(233,1523776),(237,10335993902),(239,12282183815),(241,9187564044321865908271),(247,75263749811297729922900116),(250,74960116115557459970883616),(251,76171514199764864320585775),(254,111225344864161881580380177),(257,8486326530504804917295),(262,747773817480882448701994614798),(265,97318255804463),(267,11142342363015744405542),(268,11142328842871013457934),(269,11142328842871013425166),(270,31074315051700638484727436618464755726),(274,72540862334602675998810144),(278,74962256122560481793802287),(295,871585958248666644077842006032),(306,136905372278929),(320,4464607515129210470425),(326,1103481976277581939),(332,981902926334189683),(356,16711950537),(366,11806208971389616201745),(372,117657945710681),(373,14429937710),(378,12987016787981905428497),(379,644071375254192175),(400,3506286),(402,3539054),(403,12987070831177367224352),(432,8782736489774328554754950251675662),(440,495449291499438112),(442,4612231017211601027128),(443,1121523315976364201),(444,4612181467718820233248),(446,96718677764131256539545629),(451,127006881923187),(454,3383406),(465,9298023790046486437952),(473,3473518),(477,2292184658922832835832973092855822),(483,14429659281),(490,495449291230937120),(494,508942495779250208),(503,124523528879916753845878816),(509,495431697165582368),(526,495422350444281894),(530,1080969473349263407),(549,623987673341045829434878722080),(568,4243246583495850123290),(575,495431696897146912),(581,16711950493),(585,495431697165647904),(586,1116998272919207993),(645,1117015867252736089),(674,8892371093801464438904),(680,1135030266232520860),(681,12987016787981636993041),(693,1532018),(700,1013424828008767535),(718,1135012671697158205),(726,118761685672083),(731,126458401448087),(757,1013428127349784723),(759,105562780868657),(761,1121528812863619241),(782,16443531378),(794,72845455256518530608226440),(818,792357796324418850233786949664),(841,6490965339399272257797387993866272),(846,132506722214096),(860,871585958027008451779867836448),(869,136352327213111),(875,3514641),(890,9187514496482983674060),(897,3547439),(919,3547457),(921,3099395317538511470598),(938,3514711),(941,1080899648723738656),(951,76171477306276165937889480),(959,132506252345520),(967,463901001410535438),(971,12282159242),(987,9298280537012527595635),(998,119860727742662),(1002,8486322008206566809616),(1005,9298280536463375671411),(1019,123155503587415),(1041,138554639982734),(1066,1085495068377948360),(1127,1085494518957400233),(1133,1499200),(1156,896295497529737232),(1157,118209782169742),(1160,132504910086283),(1162,8043645190834743615543),(1163,12282118282),(1169,508942496047685664),(1179,3514721),(1184,9298280541962477576307),(1205,3481903),(1209,10335961222),(1215,9298194926832661831741),(1230,106115490021547),(1231,12550627462),(1234,12550611091),(1238,8486511180284925698087),(1244,842273747645841542),(1260,15101173958),(1264,138548934615101),(1276,1135030266030686301),(1277,127007552815239),(1281,981896332485705866),(1282,1121516168412733555),(1284,623997044287575771271648575603),(1288,8486484158686758821927),(1289,1116998273120706712),(1295,14429642890),(1302,16980582625),(1303,1121528813870391469),(1305,1171502),(1317,1228935),(1326,132506252443793),(1334,11208441991),(1345,102816619585687),(1346,136904298930380),(1351,9187577558973267247304),(1357,1532043),(1360,5756032738067560767504),(1384,1121520016703504534),(1389,1121528813870252208),(1413,1035945575999684808),(1416,130307229155533),(1462,1499271),(1508,136903762043084),(1529,1261713),(1532,127558852821207),(1536,103916131229846),(1550,1135039612819472587),(1578,12618090910408166268950),(1626,12282183833),(1640,127008761372838),(1655,12550643862),(1656,1121528813870399654),(1660,981896882241519754),(1664,1859699),(1667,100616455241875),(1713,1135030815786868892),(1719,1103505618395398300),(1787,100615649910926),(1790,846818694760842776950768074774),(1801,15435948079),(1806,85768417288283),(1820,12550643857),(1826,1121530463808970936),(1832,1121528813870391472),(1875,6715299469142836846608),(1879,9298140877039728304144),(1882,79169199677487),(1893,131945757810735),(1897,138553095626845),(1917,16107036719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2526287 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x4e00b8a2d0009 0x122c009859d0eb5 0x14008801903a6 0x1a7452e4013802e) (w 0x340441f8377034a 0x16bc008800b0032 0x1421b8adb145e 0x860098017001e)) (q (w 0x39140de861d19e1 0x215452e81ad034a 0x28bc56d80210232 0xb2400984370b5e) (w 0x4400c8005001e 0xdc41f4005802e 0x1600c80050016 0x19fc002400b8cf2))) (q (q (w 0xbd434381fc801f 0x1d942f787e307f6 0x46431838d0f12 0x12009c1430009) (w 0x4c40024017827e 0x8609d80048033 0x12018c34b0009 0x15ac00240378652)) (q (w 0xee14280048073 0x1201fc1dd0009 0x267c0024041934a 0x1260e58004808f) (w 0x12025c1350009 0x3bc002404d81c2 0x1565418004809f 0x1202bc08b0009)))) (q (q (q (w 0xbac002405d9c72 0x19654d800480c3 0x12034c1810009 0x26e4002406b99de) (w 0x1610e800480db 0x2234455817d1035 0x1240ed407190ca 0xcc0e28029004e)) (q (w 0x18400780571466 0xce02080088053 0xe4034802d0051 0x229408788808053) (w 0xecc4b58218805b 0x221c0ab8c548093 0x2fe40e0802480af 0x10ec31a402599a2))) (q (q (w 0x6a40c487b680c3 0x22c2034c04f03c6 0x1ce4488885064e 0x1dc0838ecb06c1) (w 0x1e6032800880eb 0x1ee0148d010391 0xe8c3fa80c306e1 0x217c008805d0082)) (q (w 0x2782008c89f10d6 0x227c11e83fb00ba 0x53c48a883880fb 0x3c445804110e6) (w 0x1f611e847f00fa 0x1e444f807b0022 0xe1a008c00b0052 0x4600883a914da))))) (q (q (q (q (w 0x201c400837d0fd9 0x211203dc66505b2 0x1cca03dc07b0d26 0xeec23b800d007a) (w 0xbd42a9809d0136 0x26b43ea83ef0852 0x1b5c49b8703041a 0xc84192838d0092)) (q (w 0x5ac03b8083084a 0x3644f80b301fe 0x34005807d10c5 0x1e444f80110052) (w 0x465018418801b 0x23c0b3403d801e 0xa62006c00d00fb 0x6c4238407f820a))) (q (q (w 0x204a040c85f10ba 0x11c44918887067a 0x2c4fc80710102 0x64092807f10e6) (w 0xa400680470026 0x24022804c801b 0x2db40148107016a 0x130465a87f4808b)) (q (w 0x13642d885f0896 0xb1410b81cf006d 0x2402780b5031e 0xf74021832b05a2) (w 0x1c0c5b680291246 0x114026889f064a 0x11c006800b001e 0xa477d800d16da)))) (q (q (q (w 0x9c01e4045802a 0x13646d800c804f 0x22038c0751215 0x3872021c0290086) (w 0x14c484886d00ba 0x17c20d857f082e 0x37f41ea83710aa6 0x22407180f50a16)) (q (w 0x24dc0388043016a 0xa419083250eaa 0x34026800f008a 0x17c2bf81408087) (w 0x2234454888310ea 0x3c192804300e2 0x340228029009a 0x1dc1b083248087))) (q (q (w 0x5ac4318161084a 0x3401480430206 0x5c01089168087 0xa477d800d0086) (w 0xbc0fb400d802a 0x41c0b240218052 0x10e6008036805f 0x11641d82dd0ff5)) (q (w 0x63401a82a703dd 0x1dbc132801d00c2 0x1bc02d85510722 0x16dc25680ff0012) (w 0x10ec0c8816b073a 0x72402e8083078e 0xd200ec0291a02 0xfc0cb818d085a)))))) (q (q (q (q (q (w 0x19c414685bb006e 0xfec168832b0cde 0x243f1823b0252 0xa468081c90b6e) (w 0x244450f403581fe 0x218c01a84af1792 0x144006800b003a 0x1f3c7578280806b)) (q (w 0x218c09487e90fbe 0x3c07b8035092a 0x34014800b003a 0xde43c7889c806b) (w 0xdc2d684b9107e 0x86c19581cf1422 0xc9438183fb0092 0x26b4054403f9d6a))) (q (q (w 0x24431803f0fbe 0x34040e483250e06 0xd40b58077016a 0xa4005801d001e) (w 0xeb401e4009801a 0x7fc01b401d9046 0xd63058213034a 0x2c2c60e83f70b76)) (q (w 0x114127403d8f9a 0xeb401e403f8d72 0xe2c37a8940807b 0x218c01f841b007a) (w 0x25cc00380ed018e 0x24dc68080290042 0x21cc192872f0642 0x34004800b17e6)))) (q (q (q (w 0xdd4039403d801e 0x1e4076850b092a 0x38c007803d00ae 0x21cc19089370eaa) (w 0x1f40b2800b0012 0x2403287968013 0x1dc00288da807b 0xb3c0c7802902d6)) (q (w 0x2d403682cb05a2 0x240ef8009007a 0x221c0be8812800b 0x264fc847110fa) (w 0x4201ec0470009 0x5c01e808f074e 0x33e2008c0050026 0xf64fd83a9085a))) (q (q (w 0x21cc040800b0011 0x140098019024a 0x72470940058022 0x2600280291a02) (w 0x8c000800f1101 0x8436588a3097e 0x3404709888b107e 0x1784006800910e6)) (q (w 0x1fda004c029000a 0x402c84b90a8a 0x22040058ed3114a 0x384c445800f10e6) (w 0x17840068009005e 0x603e8029000a 0x11c047803d1c25 0x1400080170026))))) (q (q (q (q (w 0xc00a800d0052 0x3644ce804a8003 0x61c43440038062 0x124c55087ea800b) (w 0x125443180098252 0x5ac02a8036801b 0x86c20e8077039e 0xcac168804f031e)) (q (w 0xc94112847f0e06 0xd2008c42510c6 0x10ac5888a090be6 0x28142f5845d019e) (w 0x3400384d915a2 0x1ac709800f0016 0x340401480ff004a 0x3603c800117e6))) (q (q (w 0xfec00e82f712fd 0x7dc753823b107e 0x122c431807b0012 0x45f98d010052) (w 0x1cbc0058079000e 0x1fd2009c00d064a 0x1dfa002c835000a 0x7d411884250af2)) (q (w 0x2fcc0148013000a 0x1600688730002 0x228c39482e900c5 0x20fc0fb80e705ba) (w 0x384c43187ff0fc6 0x21cc00580051df6 0x2fcc6808029001a 0x28bc46781a4800b)))) (q (q (q (w 0xb44004400d9ca2 0x4446d800d00d2 0xa40058bf31a02 0x384a004c0010916) (w 0xa40048efb001a 0x260008bf31a02 0x284c188818b0085 0x341c16582030342)) (q (w 0x1c01d8df701fa 0xa4002800900f2 0x3cc03c400580fa 0x16002804102ca) (w 0x59c00f80ff00f1 0x19a42ba400782ca 0x71c0db81b30816 0x2a3a004c01b0fb6))) (q (q (w 0xeb44ec8a851ade 0x2c6b180290012 0x19c0ba40098002 0x2668080010012) (w 0x8b4195802d1145 0x2404f84371df6 0x42c0638003001e 0xa45f980070016)) (q (w 0x5940b3801f0036 0x10403c40018002 0x5940b3801f0002 0x145f9802a8003) (w 0x7c03280330002 0x11c000c16502ce 0x23c0138a4a8007 0xe400080170006))))))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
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
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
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
  intro h53 h59 h61 h79 h80 h95 h103 h117 h119 h123 h128
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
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
  have u39 := (R u103 Z1958 103)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4007 u53 53) u117 117)
  have u81 := (R (R Z4008 u53 53) u117 117)
  have u33 := (R (R Z4093 u53 53) u117 117)
  have u97 := (R (R Z4094 u53 53) u117 117)
  have u50 := (R (R Z4143 u53 53) u117 117)
  have u114 := (R (R Z4144 u53 53) u117 117)
  have u111 := (R u127 (R u103 (R u79 Z2428 79) 103) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have good : Claims4 f s2526287 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3936,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u82 Z1114 82),(R u98 Z1948 98),Z2898⟩,⟨⟨(R u79 Z334 79),(R (R Z4128 u53 53) u117 117),(R u79 Z334 79),(R u79 Z334 79)⟩,Z1265,(R u98 Z2151 98),(R u125 (R Z3175 u117 117) 125)⟩,⟨Z554,Z1436,(R Z2302 u61 61),Z3540⟩,⟨(R Z798 u15 15),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2597,Z3794⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3960,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1158,Z2027,(R u125 Z2945 125)⟩,⟨⟨Z383,(R (R Z4159 u53 53) u117 117),Z383,Z383⟩,(R u82 Z1322 82),(R Z2193 u59 59),(R u63 Z3244 63)⟩,⟨(R Z616 u80 80),(R u125 Z1480 125),Z2341,Z3602⟩,⟨Z952,(R u103 Z1779 103),Z2652,Z3854⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4046,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1197,Z2053,Z2994⟩,⟨(R u65 Z440 65),Z1370,Z2230,Z3320⟩,⟨(R u79 Z659 79),Z1520,Z2367,Z3644⟩,⟨(R u82 Z1000 82),Z1824,(R Z2697 u114 114),Z3880⟩⟩,⟨⟨⟨Z262,Z4073,Z262,Z262⟩,Z1225,Z2097,(R Z3096 u59 59)⟩,⟨(R Z510 u66 66),Z1407,Z2259,Z3451⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u63 Z1562 63),Z2453,Z3745⟩,⟨(R (R Z1071 u81 81) u117 117),(R u103 Z1893 103),(R u63 Z2824 63),Z3912⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3943,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1121 82),(R u103 Z1985 103),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u103 (R u79 Z341 79) 103),Z4135,(R u103 (R u79 Z341 79) 103),(R u103 (R u79 Z341 79) 103)⟩,Z1277,(R u98 Z2158 98),(R Z3198 u61 61)⟩,⟨Z558,Z1440,Z2311,Z3559⟩,⟨(R u82 Z907 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2606,Z3826⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4025,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R Z1177 u95 95) u119 119),Z2031,Z2958⟩,⟨⟨(R Z401 u80 80),Z4163,(R Z401 u80 80),(R Z401 u80 80)⟩,(R u82 Z1329 82),Z2200,(R u63 Z3265 63)⟩,⟨Z637,(R Z1494 u95 95),Z2345,Z3616⟩,⟨Z963,(R u103 Z1791 103),Z2665,Z3861⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4054,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1205,Z2057,Z3004⟩,⟨(R u65 Z447 65),(R (R Z1389 u95 95) u123 123),Z2236,Z3328⟩,⟨Z694,Z1528,Z2371,Z3668⟩,⟨(R u82 Z1010 82),(R u98 Z1829 98),Z2768,Z3884⟩⟩,⟨⟨⟨Z281,Z4077,Z281,Z281⟩,Z1229,Z2106,Z3117⟩,⟨Z528,Z1414,Z2266,Z3471⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),Z1606,Z2460,Z3760⟩,⟨Z1076,(R u34 Z1916 34),Z2865,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3950,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1133,(R (R u103 Z2006 103) u111 111),Z2912⟩,⟨⟨(R u103 Z345 103),Z4139,(R u103 Z345 103),(R u103 Z345 103)⟩,Z1288,Z2166,(R u125 Z3209 125)⟩,⟨Z584,Z1446,(R u125 Z2322 125),Z3578⟩,⟨Z922,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2630,Z3831⟩⟩,⟨⟨⟨Z159,Z4032,Z159,Z159⟩,Z1182,(R u103 Z2042 103),Z2968⟩,⟨⟨(R Z405 u80 80),Z4167,(R Z405 u80 80),(R Z405 u80 80)⟩,Z1342,(R (R Z2219 u111 111) u123 123),(R u63 Z3269 63)⟩,⟨(R u79 Z647 79),Z1503,Z2356,Z3620⟩,⟨Z970,(R u34 Z1800 34),Z2679,Z3866⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4060 u53 53) u117 117),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1213,Z2074,(R Z3017 u114 114)⟩,⟨Z455,Z1394,Z2250,Z3337⟩,⟨Z705,Z1539,Z2378,Z3718⟩,⟨Z1025,(R u98 Z1839 98),Z2793,Z3896⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4118,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1239,(R Z2116 u97 97),(R (R Z3122 u123 123) u128 128)⟩,⟨Z542,Z1425,Z2270,Z3493⟩,⟨Z790,Z1623,(R (R (R Z2484 u80 80) u111 111) u128 128),Z3764⟩,⟨(R u18 Z1083 18),(R u34 Z1924 34),Z2872,Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),(R (R Z3956 u53 53) u117 117),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1153,(R (R (R u103 Z2010 103) u111 111) u119 119),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨Z373,Z4155,Z373,Z373⟩,(R u18 Z1303 18),Z2179,Z3222⟩,⟨Z600,(R Z1469 u61 61),Z2331,Z3593⟩,⟨Z937,Z1766,(R Z2644 u123 123),Z3837⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4040,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1189,(R u103 Z2046 103),(R Z2989 u50 50)⟩,⟨(R u1 Z423 1),(R Z1364 u59 59),Z2223,(R u63 Z3273 63)⟩,⟨Z653,Z1513,Z2361,Z3637⟩,⟨(R u18 Z983 18),(R u34 Z1812 34),Z2690,Z3875⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4064,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1218,Z2091,Z3091⟩,⟨Z491,Z1400,Z2255,Z3399⟩,⟨(R Z720 u80 80),Z1546,(R u63 Z2388 63),Z3733⟩,⟨Z1051,(R (R (R Z1875 u33 33) u39 39) u53 53),(R (R Z2802 u114 114) u117 117),Z3903⟩⟩,⟨⟨⟨Z306,Z4122,Z306,Z306⟩,(R Z1259 u17 17),(R u34 Z2132 34),(R u127 (R u125 Z3154 125) 127)⟩,⟨Z546,Z1429,Z2276,Z3506⟩,⟨Z794,Z1631,(R (R (R (R Z2513 u17 17) u33 33) u50 50) u53 53),Z3784⟩,⟨(R u82 Z1103 82),(R u98 Z1938 98),Z2881,Z3930⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3937,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1115 82),(R u98 Z1949 98),Z2901⟩,⟨⟨(R u103 (R u79 Z335 79) 103),Z4129,(R u103 (R u79 Z335 79) 103),(R u103 (R u79 Z335 79) 103)⟩,Z1267,(R u98 Z2152 98),Z3177⟩,⟨(R u79 Z555 79),Z1437,(R u125 Z2308 125),Z3543⟩,⟨(R u18 Z890 18),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2598,Z3799⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4017,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1161,Z2028,Z2946⟩,⟨⟨Z385,(R (R Z4160 u53 53) u117 117),Z385,Z385⟩,(R u82 Z1323 82),(R Z2195 u59 59),(R u63 Z3245 63)⟩,⟨(R Z617 u80 80),(R u125 Z1482 125),Z2342,Z3613⟩,⟨Z960,Z1780,Z2655,Z3858⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4048,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1199,Z2054,Z2995⟩,⟨(R u65 Z441 65),Z1375,Z2231,Z3324⟩,⟨(R u79 Z660 79),Z1525,Z2368,Z3651⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),(R Z2699 u114 114),Z3881⟩⟩,⟨⟨⟨Z275,(R (R Z4074 u53 53) u117 117),Z275,Z275⟩,Z1226,Z2100,Z3111⟩,⟨Z512,Z1410,Z2261,Z3452⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),(R u63 Z1566 63),Z2456,Z3756⟩,⟨(R (R Z1072 u81 81) u117 117),(R (R Z1903 u97 97) u117 117),Z2859,(R (R Z3913 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨Z88,Z3944,Z88,Z88⟩,Z1126,(R u103 Z1991 103),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u103 Z342 103),(R (R Z4136 u53 53) u117 117),(R u103 Z342 103),(R u103 Z342 103)⟩,(R Z1282 u81 81),(R u98 Z2160 98),(R Z3199 u61 61)⟩,⟨Z562,Z1441,(R u125 Z2312 125),Z3572⟩,⟨(R u82 Z910 82),(R u98 Z1735 98),(R Z2616 u59 59),Z3828⟩⟩,⟨⟨⟨Z139,Z4028,Z139,Z139⟩,(R (R Z1179 u95 95) u119 119),(R u103 Z2039 103),(R Z2962 u123 123)⟩,⟨⟨Z402,Z4164,Z402,Z402⟩,(R u82 Z1331 82),Z2205,(R u63 Z3266 63)⟩,⟨Z638,Z1500,Z2348,Z3617⟩,⟨(R Z964 u81 81),Z1792,(R Z2670 u50 50),Z3862⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4055,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1210,Z2063,Z3007⟩,⟨(R u65 Z449 65),(R (R Z1390 u95 95) u123 123),Z2240,Z3331⟩,⟨Z695,Z1529,Z2374,Z3670⟩,⟨(R u82 Z1011 82),(R u98 Z1836 98),Z2773,Z3885⟩⟩,⟨⟨⟨Z287,Z4078,Z287,Z287⟩,Z1231,(R Z2112 u97 97),(R (R Z3118 u123 123) u128 128)⟩,⟨Z532,Z1421,Z2267,Z3488⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1617,Z2472,Z3761⟩,⟨(R u18 Z1077 18),(R u34 Z1917 34),Z2866,Z3917⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3951,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1136,(R (R u103 Z2007 103) u119 119),Z2922⟩,⟨⟨(R u103 (R u79 Z346 79) 103),Z4140,(R u103 (R u79 Z346 79) 103),(R u103 (R u79 Z346 79) 103)⟩,(R u18 Z1290 18),Z2170,(R u125 Z3210 125)⟩,⟨Z588,Z1447,(R Z2324 u111 111),Z3579⟩,⟨Z934,Z1746,Z2636,Z3832⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,Z1184,(R u103 Z2043 103),Z2969⟩,⟨Z406,Z1343,(R Z2220 u123 123),(R u63 Z3270 63)⟩,⟨(R u79 Z648 79),Z1504,Z2357,Z3632⟩,⟨(R u18 Z971 18),(R u34 Z1802 34),Z2680,Z3868⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4061,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1215,Z2076,Z3071⟩,⟨(R Z484 u2 2),Z1395,Z2252,Z3339⟩,⟨Z716,Z1540,Z2379,Z3719⟩,⟨Z1037,(R u98 Z1840 98),Z2794,Z3900⟩⟩,⟨⟨⟨(R Z296 u66 66),(R (R Z4119 u53 53) u117 117),(R Z296 u66 66),(R Z296 u66 66)⟩,Z1247,(R u34 Z2119 34),(R Z3123 u128 128)⟩,⟨(R u79 Z543 79),Z1426,Z2271,Z3495⟩,⟨Z791,Z1628,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3765⟩,⟨(R u18 Z1087 18),(R u98 Z1932 98),Z2875,Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3957,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1154,Z2011,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨Z377,Z4156,Z377,Z377⟩,(R u18 Z1306 18),Z2183,(R Z3229 u128 128)⟩,⟨(R Z612 u80 80),(R Z1470 u61 61),Z2332,Z3595⟩,⟨(R Z940 u17 17),(R (R Z1769 u33 33) u39 39),(R (R Z2645 u119 119) u123 123),Z3840⟩⟩,⟨⟨⟨Z194,Z4041,Z194,Z194⟩,Z1190,(R u103 Z2047 103),(R Z2990 u50 50)⟩,⟨(R u1 Z426 1),(R Z1366 u59 59),Z2224,(R u63 Z3274 63)⟩,⟨(R u79 Z656 79),Z1515,Z2362,Z3639⟩,⟨(R u18 Z986 18),(R u34 Z1813 34),Z2691,Z3876⟩⟩,⟨⟨⟨Z244,Z4068,Z244,Z244⟩,Z1222,Z2093,(R Z3092 u59 59)⟩,⟨Z497,Z1401,Z2256,Z3417⟩,⟨(R Z721 u80 80),Z1551,(R u63 Z2394 63),Z3735⟩,⟨Z1052,(R u103 Z1880 103),(R (R Z2804 u114 114) u117 117),Z3907⟩⟩,⟨⟨⟨(R u79 Z328 79),Z4123,(R u79 Z328 79),(R u79 Z328 79)⟩,(R Z1260 u17 17),(R u34 Z2134 34),(R u127 (R u125 Z3162 125) 127)⟩,⟨Z548,Z1430,(R Z2297 u61 61),Z3517⟩,⟨Z795,Z1643,(R (R (R (R Z2537 u81 81) u97 97) u114 114) u117 117),Z3787⟩,⟨(R u82 Z1107 82),(R u98 Z1942 98),Z2883,Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1119 82),(R u98 Z1950 98),Z2904⟩,⟨⟨(R u103 Z336 103),Z4131,(R u103 Z336 103),(R u103 Z336 103)⟩,Z1273,(R u98 Z2154 98),Z3196⟩,⟨(R u79 Z556 79),Z1438,Z2309,Z3546⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2601,Z3813⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4018,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1167,Z2029,(R u125 Z2956 125)⟩,⟨⟨Z386,(R (R Z4161 u53 53) u117 117),Z386,Z386⟩,(R u82 Z1325 82),(R Z2196 u59 59),(R u63 Z3246 63)⟩,⟨Z618,(R u125 Z1492 125),Z2343,Z3614⟩,⟨Z961,(R u103 Z1789 103),Z2656,Z3859⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4049,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1200,Z2055,Z3001⟩,⟨(R u65 Z443 65),Z1381,Z2233,Z3325⟩,⟨Z669,Z1526,Z2369,Z3654⟩,⟨(R u82 Z1008 82),(R u98 Z1827 98),Z2753,Z3882⟩⟩,⟨⟨⟨Z276,Z4075,Z276,Z276⟩,Z1227,Z2102,Z3112⟩,⟨Z516,Z1412,Z2262,Z3456⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),(R u63 Z1568 63),Z2458,Z3758⟩,⟨(R (R Z1074 u81 81) u117 117),(R u34 Z1906 34),Z2862,Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3945,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1129,(R u103 Z1997 103),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u79 Z343 79),Z4137,(R u79 Z343 79),(R u79 Z343 79)⟩,(R Z1285 u81 81),(R u98 Z2161 98),(R Z3200 u61 61)⟩,⟨Z565,Z1442,Z2320,Z3574⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1736 98),(R Z2619 u59 59),Z3829⟩⟩,⟨⟨⟨Z148,(R (R Z4029 u53 53) u117 117),Z148,Z148⟩,(R (R Z1180 u95 95) u119 119),(R u103 Z2040 103),Z2965⟩,⟨⟨(R Z403 u80 80),Z4165,(R Z403 u80 80),(R Z403 u80 80)⟩,(R u82 Z1332 82),Z2211,(R u63 Z3267 63)⟩,⟨(R u79 Z645 79),Z1501,Z2349,Z3618⟩,⟨(R Z966 u81 81),(R Z1796 u97 97),(R Z2671 u50 50),Z3863⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4056,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1211,Z2064,(R Z3015 u114 114)⟩,⟨(R u65 Z450 65),(R (R Z1392 u95 95) u123 123),Z2241,Z3333⟩,⟨Z703,Z1530,Z2375,Z3704⟩,⟨(R u82 Z1012 82),(R u98 Z1837 98),(R (R Z2776 u50 50) u53 53),Z3886⟩⟩,⟨⟨⟨Z288,Z4114,Z288,Z288⟩,Z1235,(R Z2114 u97 97),(R (R Z3119 u123 123) u128 128)⟩,⟨(R u79 Z539 79),Z1423,Z2268,Z3489⟩,⟨Z788,Z1618,(R (R Z2482 u111 111) u128 128),Z3762⟩,⟨(R u18 Z1081 18),(R u34 Z1918 34),Z2869,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3952,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1145,(R (R (R u103 Z2008 103) u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z353,(R (R Z4153 u53 53) u117 117),Z353,Z353⟩,(R u18 Z1299 18),Z2171,(R u125 Z3211 125)⟩,⟨Z590,Z1452,Z2329,Z3589⟩,⟨Z935,Z1755,(R (R Z2641 u119 119) u123 123),Z3833⟩⟩,⟨⟨⟨Z186,Z4035,Z186,Z186⟩,Z1186,(R u103 Z2044 103),Z2977⟩,⟨(R u1 Z417 1),Z1349,(R (R Z2221 u111 111) u123 123),(R u63 Z3271 63)⟩,⟨Z650,Z1509,Z2358,Z3633⟩,⟨(R u18 Z974 18),(R u34 Z1810 34),Z2681,Z3873⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4062,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1216,Z2077,Z3085⟩,⟨Z486,Z1398,Z2253,Z3341⟩,⟨(R Z718 u80 80),Z1541,Z2380,Z3722⟩,⟨(R (R Z1046 u17 17) u53 53),(R u98 Z1841 98),Z2795,Z3901⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4120,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1248,(R u34 Z2125 34),(R u127 (R u125 Z3151 125) 127)⟩,⟨(R u79 Z544 79),Z1427,Z2273,Z3496⟩,⟨Z792,Z1629,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3773⟩,⟨(R u18 Z1088 18),(R u98 Z1936 98),Z2878,Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3958,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1155,Z2025,(R u125 Z2943 125)⟩,⟨⟨Z378,Z4157,Z378,Z378⟩,(R u82 Z1316 82),(R Z2191 u59 59),(R u63 Z3235 63)⟩,⟨(R Z613 u80 80),(R Z1471 u61 61),Z2333,Z3596⟩,⟨Z948,(R u103 Z1777 103),(R (R Z2646 u119 119) u123 123),Z3848⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4044,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1191,Z2051,(R Z2991 u50 50)⟩,⟨(R u65 Z434 65),(R Z1367 u59 59),Z2228,Z3317⟩,⟨(R u79 Z657 79),Z1516,Z2363,Z3641⟩,⟨(R u82 Z997 82),(R u34 Z1814 34),(R Z2695 u114 114),Z3878⟩⟩,⟨⟨⟨Z249,Z4069,Z249,Z249⟩,Z1223,Z2094,(R Z3093 u59 59)⟩,⟨Z498,Z1403,Z2257,Z3432⟩,⟨Z722,(R u63 Z1557 63),Z2435,Z3739⟩,⟨Z1057,(R u103 Z1882 103),(R u63 Z2811 63),Z3908⟩⟩,⟨⟨⟨(R u103 Z330 103),Z4124,(R u103 Z330 103),(R u103 Z330 103)⟩,Z1262,(R u98 Z2145 98),(R u127 (R u125 Z3163 125) 127)⟩,⟨(R u79 Z550 79),Z1432,(R Z2299 u61 61),Z3524⟩,⟨Z796,(R (R Z1653 u80 80) u95 95),(R (R (R (R Z2539 u81 81) u97 97) u114 114) u117 117),Z3789⟩,⟨(R u82 Z1109 82),(R u98 Z1943 98),Z2884,Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3939,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1120 82),Z1955,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u79 Z340 79),Z4132,(R u79 Z340 79),(R u79 Z340 79)⟩,Z1274,(R u98 Z2157 98),Z3197⟩,⟨(R u79 Z557 79),Z1439,(R u125 Z2310 125),Z3553⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),Z2604,Z3816⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4019,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1176 u95 95),Z2030,(R u125 Z2957 125)⟩,⟨⟨(R Z400 u80 80),Z4162,(R Z400 u80 80),(R Z400 u80 80)⟩,(R u82 Z1328 82),Z2198,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨Z628,(R u125 Z1493 125),Z2344,Z3615⟩,⟨Z962,(R u103 Z1790 103),Z2664,Z3860⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4050,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1202,Z2056,Z3003⟩,⟨(R u65 Z446 65),(R Z1388 u95 95),Z2235,Z3327⟩,⟨Z671,Z1527,Z2370,Z3661⟩,⟨(R u82 Z1009 82),(R u98 Z1828 98),Z2767,Z3883⟩⟩,⟨⟨⟨Z277,Z4076,Z277,Z277⟩,Z1228,Z2103,Z3113⟩,⟨Z522,Z1413,Z2265,Z3458⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u63 Z1571 63),Z2459,Z3759⟩,⟨(R (R Z1075 u81 81) u117 117),(R u34 Z1911 34),Z2863,Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3946,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1130,(R (R (R u103 Z2005 103) u111 111) u119 119),(R Z2911 u128 128)⟩,⟨⟨(R u103 (R u79 Z344 79) 103),Z4138,(R u103 (R u79 Z344 79) 103),(R u103 (R u79 Z344 79) 103)⟩,(R Z1286 u81 81),(R u98 Z2163 98),(R Z3201 u61 61)⟩,⟨Z573,Z1444,(R u125 Z2321 125),Z3575⟩,⟨Z917,(R u98 Z1739 98),Z2624,Z3830⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,(R (R Z1181 u95 95) u119 119),(R u103 Z2041 103),Z2966⟩,⟨⟨(R Z404 u80 80),Z4166,(R Z404 u80 80),(R Z404 u80 80)⟩,Z1341,(R (R Z2217 u111 111) u123 123),(R u63 Z3268 63)⟩,⟨(R u79 Z646 79),Z1502,Z2354,Z3619⟩,⟨(R Z967 u81 81),Z1799,Z2678,Z3864⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4059,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1212,Z2065,(R Z3016 u114 114)⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),Z2242,Z3335⟩,⟨Z704,Z1538,Z2377,Z3716⟩,⟨Z1023,(R u98 Z1838 98),(R (R Z2778 u50 50) u53 53),Z3895⟩⟩,⟨⟨⟨Z293,Z4115,Z293,Z293⟩,Z1236,(R Z2115 u97 97),(R (R Z3120 u123 123) u128 128)⟩,⟨Z541,Z1424,Z2269,Z3491⟩,⟨Z789,Z1620,(R (R Z2483 u80 80) u111 111),Z3763⟩,⟨(R u18 Z1082 18),(R u34 Z1922 34),Z2871,Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3955,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1151,(R (R (R u103 Z2009 103) u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨Z362,Z4154,Z362,Z362⟩,(R u18 Z1302 18),Z2177,(R u125 Z3212 125)⟩,⟨Z599,Z1464,Z2330,Z3591⟩,⟨Z936,Z1756,(R (R Z2642 u119 119) u123 123),Z3835⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4039,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1187,(R u103 Z2045 103),Z2978⟩,⟨(R u1 Z420 1),(R Z1363 u59 59),(R (R Z2222 u111 111) u123 123),(R u63 Z3272 63)⟩,⟨Z651,Z1510,Z2359,Z3635⟩,⟨(R u18 Z981 18),(R u34 Z1811 34),Z2682,Z3874⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4063,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1217,(R Z2086 u33 33),Z3086⟩,⟨Z488,Z1399,Z2254,Z3397⟩,⟨(R Z719 u80 80),Z1542,(R u63 Z2385 63),Z3724⟩,⟨(R (R Z1048 u17 17) u53 53),Z1852,(R (R Z2801 u114 114) u117 117),Z3902⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,(R Z1256 u17 17),(R u34 Z2128 34),(R u127 (R u125 Z3153 125) 127)⟩,⟨(R u79 Z545 79),Z1428,Z2275,Z3498⟩,⟨Z793,Z1630,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3774⟩,⟨(R u18 Z1094 18),(R u98 Z1937 98),Z2880,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z3959,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1156,Z2026,(R u125 Z2944 125)⟩,⟨⟨Z379,(R (R Z4158 u53 53) u117 117),Z379,Z379⟩,(R u82 Z1319 82),Z2192,(R u63 Z3236 63)⟩,⟨(R Z614 u80 80),(R Z1473 u61 61),Z2339,Z3601⟩,⟨Z950,(R u103 Z1778 103),Z2647,Z3849⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4045 u53 53) u117 117),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1192,Z2052,Z2992⟩,⟨(R u65 Z437 65),Z1369,Z2229,Z3318⟩,⟨(R u79 Z658 79),Z1519,Z2365,Z3642⟩,⟨(R u82 Z998 82),(R u34 Z1815 34),(R Z2696 u114 114),Z3879⟩⟩,⟨⟨⟨Z261,Z4070,Z261,Z261⟩,Z1224,Z2096,(R Z3094 u59 59)⟩,⟨(R Z509 u66 66),Z1404,Z2258,Z3439⟩,⟨(R Z723 u80 80),(R u63 Z1560 63),Z2448,Z3741⟩,⟨Z1063,Z1887,(R u63 Z2815 63),Z3909⟩⟩,⟨⟨⟨(R u79 Z331 79),Z4127,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1264,(R u98 Z2148 98),(R u127 (R u125 Z3166 125) 127)⟩,⟨(R u79 Z551 79),Z1433,(R Z2300 u61 61),Z3525⟩,⟨Z797,(R (R Z1654 u95 95) u128 128),Z2594,Z3793⟩,⟨(R u82 Z1113 82),(R u98 Z1944 98),Z2897,(R (R Z3935 u53 53) u117 117)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
